module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajavardhan Talashila, "Uniqueness Theorem:
   With Normal Components Specified on External Spherical Surface", arXiv:2512.18486 (v1),
   https://arxiv.org/abs/2512.18486v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_18486.PuncturedGaussGreen

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Conventional Electromagnetic Uniqueness on Punctured Spherical Volumes

This module formalizes the conventional time-harmonic uniqueness theorems of classical
electromagnetism on punctured spherical volumes
$V = B(0, r_0) \setminus \bigcup_{j \in S} \overline{V_j} \subset \mathbb{R}^3$ bounded externally
by $S_e = \partial B(0, r_0)$ and internally by disjoint obstacle surfaces
$S_i = \bigcup_{j \in S} \partial V_j$. Uniqueness is first proved for general symmetric coercive
lossy media and specialized to homogeneous isotropic lossy materials (including interior perfect
electric conductor obstacles). Where the prose of `arXiv:2512.18486v1` invokes the lossless
($\sigma = 0$) limit as dissipation approaches zero, we formalize both boundary-preserving
dissipation-limit solutions (`IsLosslessDissipationLimit`) and lossy approximants with asymptotic
$o(\sigma_n)$ boundary Poynting flux mismatch via Fatou's lemma.

## Main declarations

* Simple isotropic media and magnetic induction:
  `Papers.arxiv_2512_18486.simpleScalarTensor`, `Papers.arxiv_2512_18486.magneticInductionOf`,
  `Papers.arxiv_2512_18486.matchesTangentialOn_magnetic_iff_induction`,
  `Papers.arxiv_2512_18486.integral_poynting_dissipation_simple`.
* Conventional uniqueness in lossy media (anisotropic, simple isotropic, and interior PEC):
  `Papers.arxiv_2512_18486.conventional_uniqueness_lossy_anisotropic`,
  `Papers.arxiv_2512_18486.conventional_uniqueness_lossy`,
  `Papers.arxiv_2512_18486.conventional_uniqueness_lossy_pec`.
* Lossless $\sigma \to 0^+$ dissipation-limit uniqueness:
  `Papers.arxiv_2512_18486.IsLosslessDissipationLimit`,
  `Papers.arxiv_2512_18486.exists_isLosslessDissipationLimit_nonzero`,
  `Papers.arxiv_2512_18486.conventional_uniqueness_lossless_dissipation_limit`,
  `Papers.arxiv_2512_18486.conventional_uniqueness_lossless_asymptotic_dissipation`.

## Source correspondence

Corresponds to `Unique_J_Sphere.tex` (`arXiv:2512.18486v1`):
* `\label{sec:Uniqueness-conventional}` (lines 119--137): `simpleScalarTensor`,
  `magneticInductionOf`, `integral_poynting_dissipation_simple`,
  `conventional_uniqueness_lossy_anisotropic`, `conventional_uniqueness_lossy`,
  `conventional_uniqueness_lossy_pec`.
* `\label{sec:Uniqueness-conventional}` (lines 138--140): `IsLosslessDissipationLimit`,
  `exists_isLosslessDissipationLimit_nonzero`,
  `conventional_uniqueness_lossless_dissipation_limit`,
  `conventional_uniqueness_lossless_asymptotic_dissipation`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2512_18486

open Electromagnetism Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Matrix Topology

/-! ### Simple Isotropic Media and Integral Poynting Dissipation -/

/-- Spatially homogeneous isotropic scalar material tensor $c I_3$ on $\mathbb{R}^3$. -/
def simpleScalarTensor (c : ℝ) : Vec3R → Mat3R := fun _ ↦ c • (1 : Mat3R)
lemma simpleScalarTensor_def (c : ℝ) : simpleScalarTensor c = fun _ ↦ c • (1 : Mat3R) := by rfl
@[simp] lemma simpleScalarTensor_apply (c : ℝ) (x : Vec3R) :
    simpleScalarTensor c x = c • (1 : Mat3R) := by rfl

/-- Magnetic induction field $B(x) = \mu_0 H(x)$ in a homogeneous isotropic medium. -/
def magneticInductionOf (μ₀ : ℝ) (H : Vec3R → Vec3C) (x : Vec3R) : Vec3C := (μ₀ : ℂ) • H x
lemma magneticInductionOf_def (μ₀ : ℝ) (H : Vec3R → Vec3C) (x : Vec3R) :
    magneticInductionOf μ₀ H x = (μ₀ : ℂ) • H x := by rfl
@[simp] lemma magneticInductionOf_apply (μ₀ : ℝ) (H : Vec3R → Vec3C) (x : Vec3R) :
    magneticInductionOf μ₀ H x = (μ₀ : ℂ) • H x := by rfl

/-- For $\mu_0 \ne 0$, agreement of tangential magnetic field $\nu \times H$ on $\Gamma$ is
equivalent to agreement of tangential magnetic induction $\nu \times B$ for $B = \mu_0 H$. -/
theorem matchesTangentialOn_magnetic_iff_induction {Γ : Set (EuclideanSpace ℝ (Fin 3))}
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} {μ₀ : ℝ} (hμ₀ : μ₀ ≠ 0)
    {E₁ H₁ E₂ H₂ : Vec3R → Vec3C} :
    MatchesTangentialOn .magnetic Γ ν E₁ H₁ E₂ H₂ ↔
      MatchesTangentialOn .magnetic Γ ν E₁ (magneticInductionOf μ₀ H₁)
        E₂ (magneticInductionOf μ₀ H₂) := by
  have hμC : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀
  simp only [matchesTangentialOn_magnetic_iff, magneticInductionOf_apply, LinearMap.map_smul]
  exact ⟨fun h x hx ↦ congrArg ((μ₀ : ℂ) • ·) (h x hx),
    fun h x hx ↦ smul_right_injective Vec3C hμC (h x hx)⟩

private lemma continuous_div3DC {F : Vec3R → Vec3C} (hF : ContDiff ℝ 1 F) :
    Continuous (div3DC F) := by
  have hfn : div3DC F = fun y ↦ ∑ j : Fin 3, fderiv ℝ (fun z ↦ F z j) y (stdBasisR j) := by
    ext y; rfl
  rw [hfn]; refine continuous_finsetSum _ fun j _ ↦ ?_
  exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.comp
    hF).continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma re_hermitianDot_realToComplexMat (A : Mat3R) (u : Vec3C) :
    (hermitianDot u (realToComplexMat A *ᵥ u)).re =
      quadFormR A (fun i ↦ (u i).re) + quadFormR A (fun i ↦ (u i).im) := by
  simp only [hermitianDot_def, Matrix.mulVec, dotProduct, quadFormR_def, realToComplexMat_apply,
    Fin.sum_univ_three, Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma isSymm_simpleScalarTensor (c : ℝ) (x : Vec3R) :
    (simpleScalarTensor c x).IsSymm := by
  rw [Matrix.IsSymm, simpleScalarTensor_apply, Matrix.transpose_smul, Matrix.transpose_one]

private lemma normSqR_re_add_im_eq_complexVecNormSq (u : Vec3C) :
    normSqR (fun i ↦ (u i).re) + normSqR (fun i ↦ (u i).im) = complexVecNormSq u := by
  rw [normSqR_eq_sum_sq, normSqR_eq_sum_sq, complexVecNormSq_def, Fin.sum_univ_three,
    ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, sq]
  ring

private lemma eqOn_zero_of_setIntegral_eq_zero_of_isOpen
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hg_cont : Continuous g)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_int : IntegrableOn g U volume)
    (hg_zero : (∫ x in U, g x) = 0) :
    ∀ x ∈ U, g x = 0 := by
  have hae : g =ᵐ[volume.restrict U] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hg_nn) hg_int).mp hg_zero
  have hnull : volume ({x | g x ≠ 0} ∩ U) = 0 := by
    rw [← Measure.restrict_apply' hU.measurableSet]
    exact ae_iff.mp hae
  intro x₀ hx₀
  by_contra hne
  have hopen_nz : IsOpen ({x | g x ≠ 0} ∩ U) :=
    (isOpen_ne_fun hg_cont continuous_const).inter hU
  exact hopen_nz.measure_ne_zero volume ⟨x₀, hne, hx₀⟩ hnull

private lemma continuous_euclid3ToVec3R : Continuous euclid3ToVec3R := by
  rw [funext euclid3ToVec3R_def]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).continuous

private lemma continuous_complexVecNormSq {u : Vec3R → Vec3C} (hu : Continuous u) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ complexVecNormSq (u (euclid3ToVec3R x))) := by
  simp only [complexVecNormSq_def]
  refine continuous_finsetSum _ fun i _ ↦ ?_
  have hui : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ u (euclid3ToVec3R x) i) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) i).continuous.comp hu).comp
      continuous_euclid3ToVec3R
  exact hui.norm.pow 2

private lemma zero_magnetic_of_zero_electric_of_maxwell
    {U : Set Vec3R} (hU : IsOpen U) {ε μ σ : Vec3R → Mat3R} {angFreq c_μ : ℝ}
    (hangFreq : angFreq ≠ 0) (hc_μ : 0 < c_μ)
    (hμ_coerc : ∀ y ∈ U, ∀ ξ : Vec3R, c_μ * normSqR ξ ≤ quadFormR (μ y) ξ)
    {dE dH : Vec3R → Vec3C}
    (hMax : SatisfiesMaxwellEquations U ε μ σ 0 angFreq dE dH)
    (hdE : ∀ y ∈ U, dE y = 0) :
    ∀ y ∈ U, dH y = 0 := by
  intro y hy
  have hdE_nhds : dE =ᶠ[𝓝 y] 0 :=
    Filter.eventuallyEq_of_mem (hU.mem_nhds hy) fun z hz ↦ hdE z hz
  have hcurl0 : curl3DC dE y = 0 := (curl3DC_congr_nhds hdE_nhds).trans (curl3DC_zero y)
  have hfaraday := (satisfiesMaxwellEquations_iff.mp hMax y hy).1
  rw [hcurl0] at hfaraday
  have hcoeff : Complex.I * (angFreq : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hangFreq)
  have hμH : realToComplexMat (μ y) *ᵥ dH y = 0 :=
    (smul_eq_zero.mp hfaraday.symm).resolve_left hcoeff
  have hre0 : (hermitianDot (dH y) (realToComplexMat (μ y) *ᵥ dH y)).re = 0 := by
    rw [hμH, hermitianDot_zero_right, Complex.zero_re]
  rw [re_hermitianDot_realToComplexMat] at hre0
  have hlow1 := hμ_coerc y hy (fun i ↦ (dH y i).re)
  have hlow2 := hμ_coerc y hy (fun i ↦ (dH y i).im)
  have hnsq_le : c_μ * complexVecNormSq (dH y) ≤ 0 := by
    rw [← normSqR_re_add_im_eq_complexVecNormSq, mul_add]
    linarith
  have hnsq0 : complexVecNormSq (dH y) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hnsq_le hc_μ) (complexVecNormSq_nonneg _)
  exact (complexVecNormSq_eq_zero_iff _).mp hnsq0

/-- **Integral Poynting dissipation identity** on a punctured spherical volume for homogeneous
isotropic conductivity $\sigma_0$:
$\sigma_0 \int_V \|E\|^2 = -\mathrm{Re}\,\Phi_{\partial V}(E, H)$. -/
theorem integral_poynting_dissipation_simple {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε₀ μ₀ σ₀ angFreq : ℝ} (hangFreq : angFreq ≠ 0) {E H : Vec3R → Vec3C}
    (hE : ContDiff ℝ 1 E) (hH : ContDiff ℝ 1 H)
    (hMax : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) 0 angFreq E H) :
    σ₀ * (∫ x in puncturedSphericalVolume r₀ S holes, complexVecNormSq (E (euclid3ToVec3R x))) =
      -(boundaryPoyntingFlux r₀ S holes holeBundles E H).re := by
  let V := puncturedSphericalVolume r₀ S holes
  let P := complexPoyntingVector E H
  have hP : ContDiff ℝ 1 P := contDiff_complexPoyntingVector hE hH
  have hdiv_int : (∫ x in V, div3DC P (euclid3ToVec3R x)) =
      boundaryPoyntingFlux r₀ S holes holeBundles E H :=
    (integral_div3DC_puncturedSphericalVolume hV hP).trans
      (boundaryPoyntingFlux_def r₀ S holes holeBundles E H).symm
  have hV_sub : V ⊆ closedBall 0 r₀ := by
    dsimp only [V]
    rw [puncturedSphericalVolume_def]
    exact sdiff_subset.trans ball_subset_closedBall
  have hP_int : IntegrableOn (fun x ↦ div3DC P (euclid3ToVec3R x)) V volume :=
    (((continuous_div3DC hP).comp continuous_euclid3ToVec3R).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r₀)).mono_set hV_sub
  have hre_int : (∫ x in V, (div3DC P (euclid3ToVec3R x)).re) =
      (boundaryPoyntingFlux r₀ S holes holeBundles E H).re := by
    simpa [hdiv_int] using Complex.reCLM.integral_comp_comm hP_int.integrable
  have hpt : ∀ x ∈ V, (div3DC P (euclid3ToVec3R x)).re =
      -σ₀ * complexVecNormSq (E (euclid3ToVec3R x)) := by
    intro x hx
    have hxR : euclid3ToVec3R x ∈ puncturedSphericalVolumeR r₀ S holes := by
      simpa [V] using hx
    rw [re_div3DC_complexPoyntingVector_of_maxwell hangFreq hMax hxR
      (hE.differentiable one_ne_zero _) (hH.differentiable one_ne_zero _)
      (isSymm_simpleScalarTensor ε₀ _) (isSymm_simpleScalarTensor μ₀ _)]
    simp only [simpleScalarTensor_apply, quadFormR_smul, quadFormR_one]
    rw [← mul_add, normSqR_re_add_im_eq_complexVecNormSq]
    ring
  rw [setIntegral_congr_fun (isOpen_puncturedSphericalVolume r₀ S holes).measurableSet hpt,
    integral_const_mul] at hre_int
  linarith

/-! ### Conventional Uniqueness in Lossy Media -/

/-- **Conventional time-harmonic uniqueness theorem in general symmetric coercive lossy media**:
on any punctured spherical domain $V$ satisfying `IsPuncturedSphericalDomain`, two $C^1$ Maxwell
solutions sharing the same impressed current $J$ and matching tangential electric or magnetic
boundary data on $S_e$ and every interior obstacle boundary $\partial V_j$ coincide throughout
$V$. -/
theorem conventional_uniqueness_lossy_anisotropic {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε μ σ : Vec3R → Mat3R} {J : Vec3R → Vec3C} {angFreq c_μ c_σ : ℝ}
    (hangFreq : angFreq ≠ 0) (hc_μ : 0 < c_μ) (hc_σ : 0 < c_σ)
    (hsym : ∀ y ∈ puncturedSphericalVolumeR r₀ S holes, (ε y).IsSymm ∧ (μ y).IsSymm)
    (hcoerc : ∀ y ∈ puncturedSphericalVolumeR r₀ S holes, ∀ ξ : Vec3R,
      c_μ * normSqR ξ ≤ quadFormR (μ y) ξ ∧ c_σ * normSqR ξ ≤ quadFormR (σ y) ξ)
    {outerComp : TangentialComponent} {holeComp : ι → TangentialComponent}
    {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes) ε μ σ J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes) ε μ σ J angFreq E₂ H₂)
    (hOuter : MatchesTangentialOn outerComp
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ H₁ E₂ H₂)
    (hHoles : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ H₁ E₂ H₂) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) := by
  let V := puncturedSphericalVolume r₀ S holes
  let VR := puncturedSphericalVolumeR r₀ S holes
  let dE : Vec3R → Vec3C := fun y ↦ E₁ y - E₂ y
  let dH : Vec3R → Vec3C := fun y ↦ H₁ y - H₂ y
  have hdE_cd : ContDiff ℝ 1 dE := hE₁.sub hE₂
  have hdH_cd : ContDiff ℝ 1 dH := hH₁.sub hH₂
  have hdMax := satisfiesMaxwellEquations_sub hE₁ hH₁ hE₂ hH₂ hM₁ hM₂
  let P := complexPoyntingVector dE dH
  have hP_cd : ContDiff ℝ 1 P := contDiff_complexPoyntingVector hdE_cd hdH_cd
  have hdiv_zero : (∫ x in V, div3DC P (euclid3ToVec3R x)) = 0 := by
    rw [integral_div3DC_puncturedSphericalVolume hV hP_cd, ← boundaryPoyntingFlux_def]
    exact boundaryPoyntingFlux_sub_eq_zero hOuter hHoles
  have hV_sub : V ⊆ closedBall 0 r₀ := by
    dsimp only [V]
    rw [puncturedSphericalVolume_def]
    exact sdiff_subset.trans ball_subset_closedBall
  have hP_int : IntegrableOn (fun x ↦ div3DC P (euclid3ToVec3R x)) V volume :=
    (((continuous_div3DC hP_cd).comp continuous_euclid3ToVec3R).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 r₀)).mono_set hV_sub
  have hre_zero : (∫ x in V, -(div3DC P (euclid3ToVec3R x)).re) = 0 := by
    rw [integral_neg, neg_eq_zero]
    simpa [hdiv_zero] using Complex.reCLM.integral_comp_comm hP_int.integrable
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ complexVecNormSq (dE (euclid3ToVec3R x))
  have hg_cont : Continuous g := continuous_complexVecNormSq hdE_cd.continuous
  have hg_int : IntegrableOn g V volume :=
    (hg_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₀)).mono_set hV_sub
  have hle : ∀ x ∈ V, c_σ * g x ≤ -(div3DC P (euclid3ToVec3R x)).re := by
    intro x hx
    have hxR : euclid3ToVec3R x ∈ VR := by simpa [VR, V] using hx
    rw [re_div3DC_complexPoyntingVector_of_maxwell hangFreq hdMax hxR
      (hdE_cd.differentiable one_ne_zero _) (hdH_cd.differentiable one_ne_zero _)
      (hsym _ hxR).1 (hsym _ hxR).2, neg_neg]
    have h1 := (hcoerc _ hxR (fun i ↦ (dE (euclid3ToVec3R x) i).re)).2
    have h2 := (hcoerc _ hxR (fun i ↦ (dE (euclid3ToVec3R x) i).im)).2
    have hsum : g x =
        normSqR (fun i ↦ (dE (euclid3ToVec3R x) i).re) +
          normSqR (fun i ↦ (dE (euclid3ToVec3R x) i).im) :=
      (normSqR_re_add_im_eq_complexVecNormSq _).symm
    rw [hsum, mul_add]; linarith
  have hmono : (∫ x in V, c_σ * g x) ≤ ∫ x in V, -(div3DC P (euclid3ToVec3R x)).re :=
    setIntegral_mono_on (hg_int.const_mul c_σ)
      ((Complex.reCLM.integrable_comp hP_int).neg)
      (isOpen_puncturedSphericalVolume r₀ S holes).measurableSet hle
  rw [integral_const_mul, hre_zero] at hmono
  have hg_int_nonneg : 0 ≤ ∫ x in V, g x :=
    setIntegral_nonneg (isOpen_puncturedSphericalVolume r₀ S holes).measurableSet
      fun _ _ ↦ complexVecNormSq_nonneg _
  have hg_int_zero : (∫ x in V, g x) = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hmono hc_σ) hg_int_nonneg
  have hg0 := eqOn_zero_of_setIntegral_eq_zero_of_isOpen
    (isOpen_puncturedSphericalVolume r₀ S holes) hg_cont (fun _ ↦ complexVecNormSq_nonneg _)
    hg_int hg_int_zero
  have hdE0 : ∀ y ∈ VR, dE y = 0 := fun y hy ↦
    (complexVecNormSq_eq_zero_iff _).mp
      (by simpa [g] using hg0 (vec3RToEuclid3 y) (mem_puncturedSphericalVolumeR.mp hy))
  have hdH0 : ∀ y ∈ VR, dH y = 0 :=
    zero_magnetic_of_zero_electric_of_maxwell (isOpen_puncturedSphericalVolumeR r₀ S holes)
      hangFreq hc_μ (fun y hy ξ ↦ (hcoerc y hy ξ).1) hdMax hdE0
  exact ⟨fun y hy ↦ sub_eq_zero.mp (hdE0 y hy), fun y hy ↦ sub_eq_zero.mp (hdH0 y hy)⟩

/-- **Conventional uniqueness theorem for homogeneous lossy simple materials**: on a punctured
spherical domain $V$ satisfying `IsPuncturedSphericalDomain` filled with a homogeneous lossy
medium ($\mu_0 > 0$, $\sigma_0 > 0$), any two $C^1$ time-harmonic solutions ($\omega \ne 0$)
with identical impressed current $J$ and matching tangential electric or magnetic ($E$ or $B$)
components on $S_e$ and each interior obstacle surface $\partial V_j$ satisfy $E_1 = E_2$,
$H_1 = H_2$, and $B_1 = B_2$ throughout $V$. -/
theorem conventional_uniqueness_lossy {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε₀ μ₀ σ₀ angFreq : ℝ} (hμ₀ : 0 < μ₀) (hσ₀ : 0 < σ₀) (hangFreq : angFreq ≠ 0)
    {J : Vec3R → Vec3C} {outerComp : TangentialComponent} {holeComp : ι → TangentialComponent}
    {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₂ H₂)
    (hOuter : MatchesTangentialOn outerComp
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hHoles : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂)) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes) := by
  have hOuterH : MatchesTangentialOn outerComp
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ H₁ E₂ H₂ := by
    cases outerComp with
    | electric => simpa using hOuter
    | magnetic => exact (matchesTangentialOn_magnetic_iff_induction hμ₀.ne').mpr hOuter
  have hHolesH : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ H₁ E₂ H₂ := by
    intro j hj
    cases hcomp : holeComp j with
    | electric =>
        have hj' := hHoles j hj
        rw [hcomp, matchesTangentialOn_electric_iff] at hj'
        exact matchesTangentialOn_electric_iff.mpr hj'
    | magnetic =>
        have hj' := hHoles j hj
        rw [hcomp] at hj'
        exact (matchesTangentialOn_magnetic_iff_induction hμ₀.ne').mpr hj'
  rcases conventional_uniqueness_lossy_anisotropic hV hangFreq hμ₀ hσ₀
    (fun y _ ↦ ⟨isSymm_simpleScalarTensor ε₀ y, isSymm_simpleScalarTensor μ₀ y⟩)
    (fun _ _ ξ ↦ by simp [simpleScalarTensor_apply])
    hE₁ hH₁ hE₂ hH₂ hM₁ hM₂ hOuterH hHolesH with ⟨hEqE, hEqH⟩
  exact ⟨hEqE, hEqH, fun y hy ↦ by simp [magneticInductionOf_apply, hEqH hy]⟩

/-- **Conventional uniqueness theorem for homogeneous lossy media with interior PEC conductors**:
on a punctured spherical domain $V$ satisfying `IsPuncturedSphericalDomain` whose interior
obstacle boundaries $\partial V_j$ ($j \in S$) are perfect electric conductors
($\nu \times E = 0$), any two $C^1$ time-harmonic solutions ($\mu_0, \sigma_0 > 0$,
$\omega \ne 0$) sharing impressed current $J$, satisfying `IsPECBoundaryOn` on each
$\partial V_j$, and matching tangential electric or magnetic induction ($E$ or $B$) trace on
$S_e$ coincide throughout $V$. -/
theorem conventional_uniqueness_lossy_pec {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε₀ μ₀ σ₀ angFreq : ℝ} (hμ₀ : 0 < μ₀) (hσ₀ : 0 < σ₀) (hangFreq : angFreq ≠ 0)
    {J : Vec3R → Vec3C} {outerComp : TangentialComponent} {E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor σ₀) J angFreq E₂ H₂)
    (hOuter : MatchesTangentialOn outerComp
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hPEC₁ : ∀ j ∈ S, IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E₁)
    (hPEC₂ : ∀ j ∈ S, IsPECBoundaryOn (frontier (holes j)) (holeBundles j).outwardNormal E₂) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes) := by
  exact conventional_uniqueness_lossy hV hμ₀ hσ₀ hangFreq hE₁ hH₁ hE₂ hH₂ hM₁ hM₂ hOuter
    (holeComp := fun _ ↦ .electric) fun j hj ↦
      matchesTangentialOn_of_pec (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (hPEC₁ j hj) (hPEC₂ j hj)

/-! ### Lossless Media via the Vanishing-Dissipation Limit -/

/-- A lossless ($\sigma = 0$) Maxwell field pair $(E, H)$ on $V$ satisfies
`IsLosslessDissipationLimit` along a vanishing positive conductivity sequence $\sigma_n > 0$
($\sigma_n \to 0$) if it solves the lossless Maxwell equations and is the pointwise limit on $V$
of $C^1$ lossy solutions $(E_n, H_n)$ at conductivity $\sigma_n$ sharing its tangential boundary
traces on $S_e$ and each $\partial V_j$. -/
def IsLosslessDissipationLimit (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) (holeBundles : ι → GaussGreenBundle 3)
    (outerComp : TangentialComponent) (holeComp : ι → TangentialComponent)
    (ε₀ μ₀ : ℝ) (σSeq : ℕ → ℝ) (J : Vec3R → Vec3C) (angFreq : ℝ)
    (E H : Vec3R → Vec3C) : Prop :=
  (∀ n, 0 < σSeq n) ∧ Tendsto σSeq atTop (𝓝 0) ∧
  SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
    (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E H ∧
  ∃ ESeq HSeq : ℕ → Vec3R → Vec3C,
    (∀ n, ContDiff ℝ 1 (ESeq n) ∧ ContDiff ℝ 1 (HSeq n) ∧
      SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
        (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor (σSeq n))
        J angFreq (ESeq n) (HSeq n) ∧
      MatchesTangentialOn outerComp (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
        (ballGaussGreenBundle3 0 r₀).outwardNormal (ESeq n) (HSeq n) E H ∧
      ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
        (holeBundles j).outwardNormal (ESeq n) (HSeq n) E H) ∧
    ∀ y ∈ puncturedSphericalVolumeR r₀ S holes,
      Tendsto (fun n ↦ ESeq n y) atTop (𝓝 (E y)) ∧
      Tendsto (fun n ↦ HSeq n y) atTop (𝓝 (H y))

lemma isLosslessDissipationLimit_def (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) (holeBundles : ι → GaussGreenBundle 3)
    (outerComp : TangentialComponent) (holeComp : ι → TangentialComponent)
    (ε₀ μ₀ : ℝ) (σSeq : ℕ → ℝ) (J : Vec3R → Vec3C) (angFreq : ℝ)
    (E H : Vec3R → Vec3C) :
    IsLosslessDissipationLimit r₀ S holes holeBundles outerComp holeComp
        ε₀ μ₀ σSeq J angFreq E H ↔
      (∀ n, 0 < σSeq n) ∧ Tendsto σSeq atTop (𝓝 0) ∧
      SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
        (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E H ∧
      ∃ ESeq HSeq : ℕ → Vec3R → Vec3C,
        (∀ n, ContDiff ℝ 1 (ESeq n) ∧ ContDiff ℝ 1 (HSeq n) ∧
          SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
            (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor (σSeq n))
            J angFreq (ESeq n) (HSeq n) ∧
          MatchesTangentialOn outerComp (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
            (ballGaussGreenBundle3 0 r₀).outwardNormal (ESeq n) (HSeq n) E H ∧
          ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
            (holeBundles j).outwardNormal (ESeq n) (HSeq n) E H) ∧
        ∀ y ∈ puncturedSphericalVolumeR r₀ S holes,
          Tendsto (fun n ↦ ESeq n y) atTop (𝓝 (E y)) ∧
          Tendsto (fun n ↦ HSeq n y) atTop (𝓝 (H y)) := by rfl

@[simp] lemma isLosslessDissipationLimit_iff {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    {outerComp : TangentialComponent} {holeComp : ι → TangentialComponent}
    {ε₀ μ₀ : ℝ} {σSeq : ℕ → ℝ} {J : Vec3R → Vec3C} {angFreq : ℝ} {E H : Vec3R → Vec3C} :
    IsLosslessDissipationLimit r₀ S holes holeBundles outerComp holeComp
        ε₀ μ₀ σSeq J angFreq E H ↔
      (∀ n, 0 < σSeq n) ∧ Tendsto σSeq atTop (𝓝 0) ∧
      SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
        (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E H ∧
      ∃ ESeq HSeq : ℕ → Vec3R → Vec3C,
        (∀ n, ContDiff ℝ 1 (ESeq n) ∧ ContDiff ℝ 1 (HSeq n) ∧
          SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
            (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor (σSeq n))
            J angFreq (ESeq n) (HSeq n) ∧
          MatchesTangentialOn outerComp (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
            (ballGaussGreenBundle3 0 r₀).outwardNormal (ESeq n) (HSeq n) E H ∧
          ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
            (holeBundles j).outwardNormal (ESeq n) (HSeq n) E H) ∧
        ∀ y ∈ puncturedSphericalVolumeR r₀ S holes,
          Tendsto (fun n ↦ ESeq n y) atTop (𝓝 (E y)) ∧
          Tendsto (fun n ↦ HSeq n y) atTop (𝓝 (H y)) := by rfl

/-- Non-vacuity witness for `IsLosslessDissipationLimit`: on any punctured spherical domain and
for any parameters $\varepsilon_0 > 0$, $\mu_0 \in \mathbb{R}$, $\omega \ne 0$, there exists a
non-vanishing impressed current $J \ne 0$ and non-vanishing lossless electric field $E \ne 0$
satisfying `IsLosslessDissipationLimit` along $\sigma_n = (n + 1)^{-1}$. -/
theorem exists_isLosslessDissipationLimit_nonzero (r₀ : ℝ) {ι : Type*} (S : Finset ι)
    (holes : ι → Set (EuclideanSpace ℝ (Fin 3))) (holeBundles : ι → GaussGreenBundle 3)
    {ε₀ μ₀ angFreq : ℝ} (hε₀ : 0 < ε₀) (hangFreq : angFreq ≠ 0) :
    ∃ (σSeq : ℕ → ℝ) (J E H : Vec3R → Vec3C),
      J 0 ≠ 0 ∧ E 0 ≠ 0 ∧
      IsLosslessDissipationLimit r₀ S holes holeBundles .magnetic (fun _ ↦ .magnetic)
        ε₀ μ₀ σSeq J angFreq E H := by
  let σSeq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let J₀ : Vec3C := realToComplexVec (stdBasisR 0)
  let J : Vec3R → Vec3C := fun _ ↦ J₀
  let α₀ : ℂ := Complex.I * (angFreq : ℂ) * (ε₀ : ℂ)
  have hα₀_ne : α₀ ≠ 0 := mul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr hangFreq)) (Complex.ofReal_ne_zero.mpr hε₀.ne')
  let E : Vec3R → Vec3C := fun _ ↦ α₀⁻¹ • J₀
  let H : Vec3R → Vec3C := fun _ ↦ 0
  let ESeq : ℕ → Vec3R → Vec3C := fun n _ ↦ (α₀ - (σSeq n : ℂ))⁻¹ • J₀
  let HSeq : ℕ → Vec3R → Vec3C := fun _ _ ↦ 0
  have hJ0 : J 0 ≠ 0 := fun h ↦ by have := congr_fun h 0; simp [J, J₀] at this
  have hE0 : E 0 ≠ 0 := fun h ↦ hJ0 (by simpa [E, J, inv_eq_zero.not.mpr hα₀_ne] using h)
  have hσ_pos : ∀ n, 0 < σSeq n := fun n ↦ inv_pos.mpr (by positivity)
  have hσ_lim : Tendsto σSeq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hMax0 : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E H := by
    rw [satisfiesMaxwellEquations_iff]
    intro x _
    refine ⟨by simp [E, H], ?_⟩
    simp only [H, E, J, curl3DC_const, relPermittivity_zero_conductivity,
      simpleScalarTensor_apply, realToComplexMat_smul, realToComplexMat_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, smul_smul]
    have hmul : (-Complex.I * (angFreq : ℂ)) * ((ε₀ : ℂ) * α₀⁻¹) = -1 := by
      rw [show (-Complex.I * (angFreq : ℂ)) * ((ε₀ : ℂ) * α₀⁻¹) = -(α₀ * α₀⁻¹) by
        dsimp [α₀]; ring, mul_inv_cancel₀ hα₀_ne]
    rw [hmul, neg_one_smul, neg_add_cancel]
  refine ⟨σSeq, J, E, H, hJ0, hE0, isLosslessDissipationLimit_iff.mpr
    ⟨hσ_pos, hσ_lim, hMax0, ESeq, HSeq, fun n ↦ ?_, fun _ _ ↦ ?_⟩⟩
  · have hαn_ne : α₀ - (σSeq n : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [α₀, Complex.sub_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre
      linarith [hσ_pos n]
    refine ⟨contDiff_const, contDiff_const, ?_,
      matchesTangentialOn_magnetic_iff.mpr fun _ _ ↦ rfl,
      fun _ _ ↦ matchesTangentialOn_magnetic_iff.mpr fun _ _ ↦ rfl⟩
    rw [satisfiesMaxwellEquations_iff]
    intro x _
    refine ⟨by simp [ESeq, HSeq], ?_⟩
    rw [curl3DC_const, ← Matrix.smul_mulVec,
      neg_I_mul_omega_smul_relPermittivity _ _ hangFreq x]
    simp only [ESeq, J, simpleScalarTensor_apply, realToComplexMat_smul, realToComplexMat_one,
      Matrix.smul_mulVec, Matrix.one_mulVec, smul_smul, ← add_smul]
    have hcalc : (-Complex.I * (angFreq : ℂ) * (ε₀ : ℂ) + (σSeq n : ℂ)) *
        (α₀ - (σSeq n : ℂ))⁻¹ = -1 := by
      rw [show -Complex.I * (angFreq : ℂ) * (ε₀ : ℂ) + (σSeq n : ℂ) = -(α₀ - (σSeq n : ℂ)) by
        dsimp [α₀]; ring, neg_mul, mul_inv_cancel₀ hαn_ne]
    rw [hcalc, neg_one_smul, neg_add_cancel]
  · refine ⟨?_, tendsto_const_nhds⟩
    have hsub : Tendsto (fun n ↦ α₀ - (σSeq n : ℂ)) atTop (𝓝 α₀) := by
      simpa using tendsto_const_nhds.sub
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hσ_lim)
    exact (hsub.inv₀ hα₀_ne).smul_const J₀

/-- **Conventional uniqueness theorem for lossless simple media via the $\sigma \to 0^+$
dissipation limit**: any two lossless dissipation-limit solutions $(E_1, H_1)$ and $(E_2, H_2)$
along $\sigma_n \to 0^+$ ($\mu_0 > 0$, $\omega \ne 0$) sharing the same impressed current $J$ and
matching tangential electric or magnetic ($E$ or $B$) boundary data on $S_e$ and each interior
obstacle surface $\partial V_j$ coincide throughout $V$. -/
theorem conventional_uniqueness_lossless_dissipation_limit {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {outerComp : TangentialComponent} {holeComp : ι → TangentialComponent}
    {ε₀ μ₀ angFreq : ℝ} (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0)
    {σSeq : ℕ → ℝ} {J E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hLim₁ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp holeComp
      ε₀ μ₀ σSeq J angFreq E₁ H₁)
    (hLim₂ : IsLosslessDissipationLimit r₀ S holes holeBundles outerComp holeComp
      ε₀ μ₀ σSeq J angFreq E₂ H₂)
    (hOuter : MatchesTangentialOn outerComp
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂))
    (hHoles : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ (magneticInductionOf μ₀ H₁)
      E₂ (magneticInductionOf μ₀ H₂)) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes) := by
  rcases isLosslessDissipationLimit_iff.mp hLim₁ with ⟨hσ_pos, _, _, ESeq₁, HSeq₁, hSeq₁, hTend₁⟩
  rcases isLosslessDissipationLimit_iff.mp hLim₂ with ⟨_, _, _, ESeq₂, HSeq₂, hSeq₂, hTend₂⟩
  have hOuterH : MatchesTangentialOn outerComp
      (frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) r₀))
      (ballGaussGreenBundle3 0 r₀).outwardNormal E₁ H₁ E₂ H₂ := by
    cases outerComp with
    | electric => simpa using hOuter
    | magnetic => exact (matchesTangentialOn_magnetic_iff_induction hμ₀.ne').mpr hOuter
  have hHolesH : ∀ j ∈ S, MatchesTangentialOn (holeComp j) (frontier (holes j))
      (holeBundles j).outwardNormal E₁ H₁ E₂ H₂ := by
    intro j hj
    cases hcomp : holeComp j with
    | electric =>
        have hj' := hHoles j hj
        rw [hcomp, matchesTangentialOn_electric_iff] at hj'
        exact matchesTangentialOn_electric_iff.mpr hj'
    | magnetic =>
        have hj' := hHoles j hj
        rw [hcomp] at hj'
        exact (matchesTangentialOn_magnetic_iff_induction hμ₀.ne').mpr hj'
  have hEq_n : ∀ n, EqOn (ESeq₁ n) (ESeq₂ n) (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (HSeq₁ n) (HSeq₂ n) (puncturedSphericalVolumeR r₀ S holes) := by
    intro n
    rcases hSeq₁ n with ⟨hE1n, hH1n, hM1n, hOut1n, hHole1n⟩
    rcases hSeq₂ n with ⟨hE2n, hH2n, hM2n, hOut2n, hHole2n⟩
    exact conventional_uniqueness_lossy_anisotropic hV hangFreq hμ₀ (hσ_pos n)
      (fun y _ ↦ ⟨isSymm_simpleScalarTensor ε₀ y, isSymm_simpleScalarTensor μ₀ y⟩)
      (fun _ _ ξ ↦ by simp [simpleScalarTensor_apply])
      hE1n hH1n hE2n hH2n hM1n hM2n
      (hOut1n.trans (hOuterH.trans hOut2n.symm))
      (fun j hj ↦ (hHole1n j hj).trans ((hHolesH j hj).trans (hHole2n j hj).symm))
  have hEqE : EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) := fun y hy ↦
    tendsto_nhds_unique (hTend₁ y hy).1
      ((hTend₂ y hy).1.congr' (Eventually.of_forall fun n ↦ (hEq_n n).1 hy |>.symm))
  have hEqH : EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) := fun y hy ↦
    tendsto_nhds_unique (hTend₁ y hy).2
      ((hTend₂ y hy).2.congr' (Eventually.of_forall fun n ↦ (hEq_n n).2 hy |>.symm))
  exact ⟨hEqE, hEqH, fun y hy ↦ by simp [magneticInductionOf_apply, hEqH hy]⟩

/-- **Asymptotic-flux lossless uniqueness theorem via Fatou's lemma**: if two $C^1$ lossless
($\sigma = 0$) solutions $(E_1, H_1)$ and $(E_2, H_2)$ on $V$ are pointwise electric limits of
$C^1$ lossy Maxwell solutions $(E_{1,n}, H_{1,n})$ and $(E_{2,n}, H_{2,n})$ at conductivities
$\sigma_n > 0$ whose boundary Poynting flux mismatch satisfies
$\mathrm{Re}\,\Phi_{\partial V}(E_{1,n} - E_{2,n}, H_{1,n} - H_{2,n}) / \sigma_n \to 0$, then
$E_1 = E_2$, $H_1 = H_2$, and $B_1 = B_2$ throughout $V$. -/
theorem conventional_uniqueness_lossless_asymptotic_dissipation
    {r₀ : ℝ} {ι : Type*} {S : Finset ι}
    {holes : ι → Set (EuclideanSpace ℝ (Fin 3))} {holeBundles : ι → GaussGreenBundle 3}
    (hV : IsPuncturedSphericalDomain r₀ S holes holeBundles)
    {ε₀ μ₀ angFreq : ℝ} (hμ₀ : 0 < μ₀) (hangFreq : angFreq ≠ 0)
    {σSeq : ℕ → ℝ} (hσ_pos : ∀ n, 0 < σSeq n)
    {J E₁ H₁ E₂ H₂ : Vec3R → Vec3C}
    (hE₁ : ContDiff ℝ 1 E₁) (hH₁ : ContDiff ℝ 1 H₁)
    (hE₂ : ContDiff ℝ 1 E₂) (hH₂ : ContDiff ℝ 1 H₂)
    (hM₁ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E₁ H₁)
    (hM₂ : SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
      (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (fun _ ↦ 0) J angFreq E₂ H₂)
    {ESeq₁ HSeq₁ ESeq₂ HSeq₂ : ℕ → Vec3R → Vec3C}
    (hSeq : ∀ n, ContDiff ℝ 1 (ESeq₁ n) ∧ ContDiff ℝ 1 (HSeq₁ n) ∧
      ContDiff ℝ 1 (ESeq₂ n) ∧ ContDiff ℝ 1 (HSeq₂ n) ∧
      SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
        (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor (σSeq n))
        J angFreq (ESeq₁ n) (HSeq₁ n) ∧
      SatisfiesMaxwellEquations (puncturedSphericalVolumeR r₀ S holes)
        (simpleScalarTensor ε₀) (simpleScalarTensor μ₀) (simpleScalarTensor (σSeq n))
        J angFreq (ESeq₂ n) (HSeq₂ n))
    (hTendE₁ : ∀ y ∈ puncturedSphericalVolumeR r₀ S holes,
      Tendsto (fun n ↦ ESeq₁ n y) atTop (𝓝 (E₁ y)))
    (hTendE₂ : ∀ y ∈ puncturedSphericalVolumeR r₀ S holes,
      Tendsto (fun n ↦ ESeq₂ n y) atTop (𝓝 (E₂ y)))
    (hFlux : Tendsto (fun n ↦
      (boundaryPoyntingFlux r₀ S holes holeBundles
        (fun y ↦ ESeq₁ n y - ESeq₂ n y) (fun y ↦ HSeq₁ n y - HSeq₂ n y)).re / σSeq n)
      atTop (𝓝 0)) :
    EqOn E₁ E₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn H₁ H₂ (puncturedSphericalVolumeR r₀ S holes) ∧
      EqOn (magneticInductionOf μ₀ H₁) (magneticInductionOf μ₀ H₂)
        (puncturedSphericalVolumeR r₀ S holes) := by
  let V := puncturedSphericalVolume r₀ S holes
  let VR := puncturedSphericalVolumeR r₀ S holes
  let dE : Vec3R → Vec3C := fun y ↦ E₁ y - E₂ y
  let dH : Vec3R → Vec3C := fun y ↦ H₁ y - H₂ y
  let dEn : ℕ → Vec3R → Vec3C := fun n y ↦ ESeq₁ n y - ESeq₂ n y
  let dHn : ℕ → Vec3R → Vec3C := fun n y ↦ HSeq₁ n y - HSeq₂ n y
  have hV_sub : V ⊆ closedBall 0 r₀ := by
    dsimp only [V]
    rw [puncturedSphericalVolume_def]
    exact sdiff_subset.trans ball_subset_closedBall
  have hInt_n : ∀ n, (∫ x in V, complexVecNormSq (dEn n (euclid3ToVec3R x))) =
      -((boundaryPoyntingFlux r₀ S holes holeBundles (dEn n) (dHn n)).re / σSeq n) := by
    intro n
    rcases hSeq n with ⟨hE1n, hH1n, hE2n, hH2n, hM1n, hM2n⟩
    have hdMn := satisfiesMaxwellEquations_sub hE1n hH1n hE2n hH2n hM1n hM2n
    have hpoy :=
      integral_poynting_dissipation_simple hV hangFreq (hE1n.sub hE2n) (hH1n.sub hH2n) hdMn
    rw [← neg_div]
    exact eq_div_of_mul_eq (hσ_pos n).ne' (by rw [mul_comm]; exact hpoy)
  have hL2_lim : Tendsto (fun n ↦ ∫ x in V, complexVecNormSq (dEn n (euclid3ToVec3R x)))
      atTop (𝓝 0) := by
    simp_rw [hInt_n]; simpa using hFlux.neg
  let gn : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun n x ↦ ENNReal.ofReal (complexVecNormSq (dEn n (euclid3ToVec3R x)))
  let g : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞ :=
    fun x ↦ ENNReal.ofReal (complexVecNormSq (dE (euclid3ToVec3R x)))
  have hgn_meas : ∀ n, Measurable (gn n) := fun n ↦
    ENNReal.measurable_ofReal.comp
      (continuous_complexVecNormSq ((hSeq n).1.sub (hSeq n).2.2.1).continuous).measurable
  have hliminf_pt : ∀ᵐ x ∂volume.restrict V, liminf (fun n ↦ gn n x) atTop = g x := by
    filter_upwards [ae_restrict_mem (isOpen_puncturedSphericalVolume r₀ S holes).measurableSet]
      with x hx
    have hxR : euclid3ToVec3R x ∈ VR := by simpa [VR, V] using hx
    have htd : Tendsto (fun n ↦ dEn n (euclid3ToVec3R x)) atTop (𝓝 (dE (euclid3ToVec3R x))) :=
      (hTendE₁ _ hxR).sub (hTendE₂ _ hxR)
    have hcont_norm : Continuous (fun u : Vec3C ↦ ENNReal.ofReal (complexVecNormSq u)) := by
      simp only [complexVecNormSq_def]
      exact ENNReal.continuous_ofReal.comp
        (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).norm.pow 2)
    exact (hcont_norm.continuousAt.tendsto.comp htd).liminf_eq
  have hl_eq_n : ∀ n, (∫⁻ x in V, gn n x) =
      ENNReal.ofReal (∫ x in V, complexVecNormSq (dEn n (euclid3ToVec3R x))) := by
    intro n
    have hint_n : IntegrableOn (fun x ↦ complexVecNormSq (dEn n (euclid3ToVec3R x))) V volume :=
      ((continuous_complexVecNormSq
        ((hSeq n).1.sub (hSeq n).2.2.1).continuous).continuousOn.integrableOn_compact
          (isCompact_closedBall 0 r₀)).mono_set hV_sub
    exact (ofReal_integral_eq_lintegral_ofReal hint_n
      (Eventually.of_forall fun _ ↦ complexVecNormSq_nonneg _)).symm
  have hlint_lim : Tendsto (fun n ↦ ∫⁻ x in V, gn n x) atTop (𝓝 0) := by
    simp_rw [hl_eq_n]
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hL2_lim
  have hlint_g_zero : (∫⁻ x in V, g x) = 0 := by
    refine nonpos_iff_eq_zero.mp ?_
    calc (∫⁻ x in V, g x)
      _ = ∫⁻ x in V, liminf (fun n ↦ gn n x) atTop := (lintegral_congr_ae hliminf_pt).symm
      _ ≤ liminf (fun n ↦ ∫⁻ x in V, gn n x) atTop := lintegral_liminf_le hgn_meas
      _ = 0 := hlint_lim.liminf_eq
  let gR : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ complexVecNormSq (dE (euclid3ToVec3R x))
  have hgR_cont : Continuous gR := continuous_complexVecNormSq (hE₁.sub hE₂).continuous
  have hgR_int : IntegrableOn gR V volume :=
    (hgR_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 r₀)).mono_set hV_sub
  have hgR_int_nn : 0 ≤ ∫ x in V, gR x :=
    setIntegral_nonneg (isOpen_puncturedSphericalVolume r₀ S holes).measurableSet
      fun _ _ ↦ complexVecNormSq_nonneg _
  have hofReal_zero : ENNReal.ofReal (∫ x in V, gR x) = 0 := by
    rw [ofReal_integral_eq_lintegral_ofReal hgR_int
      (Eventually.of_forall fun _ ↦ complexVecNormSq_nonneg _)]
    exact hlint_g_zero
  have hgR_zero : (∫ x in V, gR x) = 0 :=
    le_antisymm (ENNReal.ofReal_eq_zero.mp hofReal_zero) hgR_int_nn
  have hg0 := eqOn_zero_of_setIntegral_eq_zero_of_isOpen
    (isOpen_puncturedSphericalVolume r₀ S holes) hgR_cont (fun _ ↦ complexVecNormSq_nonneg _)
    hgR_int hgR_zero
  have hdE0 : ∀ y ∈ VR, dE y = 0 := fun y hy ↦
    (complexVecNormSq_eq_zero_iff _).mp
      (by simpa [gR] using hg0 (vec3RToEuclid3 y) (mem_puncturedSphericalVolumeR.mp hy))
  have hdMax := satisfiesMaxwellEquations_sub hE₁ hH₁ hE₂ hH₂ hM₁ hM₂
  have hdH0 : ∀ y ∈ VR, dH y = 0 :=
    zero_magnetic_of_zero_electric_of_maxwell (isOpen_puncturedSphericalVolumeR r₀ S holes)
      hangFreq hμ₀ (fun _ _ ξ ↦ by simp [simpleScalarTensor_apply]) hdMax hdE0
  have hEqH : EqOn H₁ H₂ VR := fun y hy ↦ sub_eq_zero.mp (hdH0 y hy)
  exact ⟨fun y hy ↦ sub_eq_zero.mp (hdE0 y hy), hEqH,
    fun y hy ↦ by simp [magneticInductionOf_apply, hEqH hy]⟩

end Papers.arxiv_2512_18486

end
