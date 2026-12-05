module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carfagnini, "A note on small
   probabilities for spherical random fields at a critical regime", arXiv:2508.08562 (v1),
   https://arxiv.org/abs/2508.08562. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.FunkHecke
public import PaperLib.Analysis.MvPolynomial.SphericalHarmonic
public import Papers.arxiv_2508_08562.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Real Spherical Harmonics, Addition Formula, and Legendre Derivative Integrals

Develops the surface area measure $\mu_{\mathbb{S}^2}$, orthonormal real spherical harmonics
$Y_{\ell m}$ on $\mathbb{S}^2$, the addition and reproducing-kernel duplication formulas for
Legendre polynomials, and parametric geodesic differentiation for directional Legendre-derivative
kernels.

## Main declarations

* `Papers.arxiv_2508_08562.μS2`, `Papers.arxiv_2508_08562.μS2_def`,
  `Papers.arxiv_2508_08562.μS2_univ`, `Papers.arxiv_2508_08562.μS2_real_univ`,
  `Papers.arxiv_2508_08562.realSphericalHarmonic`,
  `Papers.arxiv_2508_08562.sphericalHarmonic_addition`,
  `Papers.arxiv_2508_08562.legendre_kernel_duplication`,
  `Papers.arxiv_2508_08562.integral_legendrePoly_inner_mul_of_ne`:
  real spherical harmonics on $\mathbb{S}^2$, $L^2(\mathbb{S}^2)$ orthonormality, addition
  theorem, and Legendre kernel duplication.
* `Papers.arxiv_2508_08562.deriv_legendrePoly_eval_one`,
  `Papers.arxiv_2508_08562.exists_tangent_frame`,
  `Papers.arxiv_2508_08562.integral_legendrePoly_mul_deriv_legendrePoly`,
  `Papers.arxiv_2508_08562.integral_deriv_legendrePoly_mul_deriv_legendrePoly`:
  Legendre endpoint derivative, orthonormal tangent frames on $\mathbb{S}^2$, and first-order
  derivative kernel integrals.

## Source correspondence

* `Final_Paper.tex` (Section 2.2, lines 163–198):
  - Equation `\label{addition}`: `sphericalHarmonic_addition`.
  - Equation `\label{duplication}`: `legendre_kernel_duplication`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace Papers.arxiv_2508_08562

/-! ### 1. Sphere Surface Measure and Real Spherical Harmonics -/

/-- Surface area measure on $\mathbb{S}^2 \subset \mathbb{R}^3$. -/
def μS2 : Measure Sphere2 := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- Definitional unfolding of `μS2`. -/
theorem μS2_def : μS2 = (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere := by rfl

private lemma compactSpace_sphere2 : CompactSpace Sphere2 :=
  isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)

/-- Total surface area $\mu_{\mathbb{S}^2}(\mathbb{S}^2) = 4\pi$ in `ℝ≥0∞`. -/
theorem μS2_univ : μS2 Set.univ = ENNReal.ofReal (4 * Real.pi) :=
  MvPolynomial.toSphere_volume_fin_three_univ

/-- Surface measure `μS2` is a finite measure. -/
scoped instance instIsFiniteMeasureμS2 : IsFiniteMeasure μS2 :=
  ⟨by rw [μS2_univ]; exact ENNReal.ofReal_lt_top⟩

/-- Total surface area $\mu_{\mathbb{S}^2}(\mathbb{S}^2) = 4\pi$ as a real number. -/
theorem μS2_real_univ : μS2.real Set.univ = 4 * Real.pi :=
  MvPolynomial.toSphere_volume_fin_three_real_univ

/-- Every unit sphere element $x \in \mathbb{S}^2$ satisfies $\langle x, x\rangle = 1$. -/
theorem inner_self_sphere2 (x : Sphere2) : @inner ℝ _ _ x.1 x.1 = 1 := by
  rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp x.2, one_pow]

/-- Absolute inner product bound $|\langle x, y\rangle| \le 1$ on $\mathbb{S}^2$. -/
theorem abs_inner_le_one_sphere2 (x y : Sphere2) : |@inner ℝ _ _ x.1 y.1| ≤ 1 := by
  have h := abs_real_inner_le_norm x.1 y.1
  rwa [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2, mul_one] at h

/-- Membership $\langle x, y\rangle \in [-1, 1]$ on $\mathbb{S}^2$. -/
theorem inner_mem_Icc_sphere2 (x y : Sphere2) : @inner ℝ _ _ x.1 y.1 ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (abs_inner_le_one_sphere2 x y)

/-- Orthonormal basis of the degree-$\ell$ spherical harmonic subspace in
$L^2(\mathbb{S}^2, \mathrm{uniformSphereMeasure})$. -/
def sphericalHarmonicBasis (ℓ : ℕ) :
    OrthonormalBasis (Fin (2 * ℓ + 1)) ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ) :=
  (stdOrthonormalBasis ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin 3) ℓ)).reindex
    (finCongr (by rw [MvPolynomial.finrank_sphericalHarmonicLpSubmodule,
      MvPolynomial.finrank_harmonicSubmodule_fin_three]))

private abbrev shFun (ℓ : ℕ) (m : Fin (2 * ℓ + 1)) : C(Sphere2, ℝ) :=
  ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm (sphericalHarmonicBasis ℓ m) : C(Sphere2, ℝ))

private def realSphericalHarmonicMap (ℓ : ℕ) (m : Fin (2 * ℓ + 1)) : C(Sphere2, ℝ) :=
  (Real.sqrt (4 * Real.pi))⁻¹ • shFun ℓ m

/-- Orthonormal $L^2(\mathbb{S}^2, \mu_{\mathbb{S}^2})$ real spherical harmonic basis function
$Y_{\ell m}$ of degree $\ell$ and index $m \in \{0, \dots, 2\ell\}$. -/
def realSphericalHarmonic (ℓ : ℕ) (m : Fin (2 * ℓ + 1)) (x : Sphere2) : ℝ :=
  realSphericalHarmonicMap ℓ m x

/-- Definitional unfolding of `realSphericalHarmonic`. -/
theorem realSphericalHarmonic_def (ℓ : ℕ) (m : Fin (2 * ℓ + 1)) (x : Sphere2) :
    realSphericalHarmonic ℓ m x = (Real.sqrt (4 * Real.pi))⁻¹ *
      ((MvPolynomial.sphericalHarmonicEquivLp ℓ).symm (sphericalHarmonicBasis ℓ m) :
        C(Sphere2, ℝ)) x := by rfl

/-- Every real spherical harmonic $Y_{\ell m}$ is continuous on $\mathbb{S}^2$. -/
@[fun_prop]
theorem continuous_realSphericalHarmonic (ℓ : ℕ) (m : Fin (2 * ℓ + 1)) :
    Continuous (realSphericalHarmonic ℓ m) :=
  (realSphericalHarmonicMap ℓ m).continuous

/-- Orthonormality of $\{Y_{\ell m}\}$ in $L^2(\mathbb{S}^2, \mu_{\mathbb{S}^2})$. -/
theorem integral_realSphericalHarmonic_mul (ℓ₁ ℓ₂ : ℕ) (m₁ : Fin (2 * ℓ₁ + 1))
    (m₂ : Fin (2 * ℓ₂ + 1)) :
    ∫ z : Sphere2, realSphericalHarmonic ℓ₁ m₁ z * realSphericalHarmonic ℓ₂ m₂ z ∂μS2 =
      if (⟨ℓ₁, m₁⟩ : Σ ℓ : ℕ, Fin (2 * ℓ + 1)) = ⟨ℓ₂, m₂⟩ then 1 else 0 := by
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hsq : (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt (4 * Real.pi))⁻¹ = (4 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h4pi.le]
  simp_rw [realSphericalHarmonic_def]
  rw [show (fun z : Sphere2 ↦ ((Real.sqrt (4 * Real.pi))⁻¹ * shFun ℓ₁ m₁ z) *
      ((Real.sqrt (4 * Real.pi))⁻¹ * shFun ℓ₂ m₂ z)) =
      fun z ↦ (4 * Real.pi)⁻¹ * (shFun ℓ₁ m₁ z * shFun ℓ₂ m₂ z) from funext fun z ↦ by
        rw [← hsq]; ring, integral_const_mul]
  by_cases hℓ : ℓ₁ = ℓ₂
  · subst hℓ
    have hmeas : μS2 = ENNReal.ofReal (4 * Real.pi) •
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) := by
      rw [μS2_def, MvPolynomial.toSphere_volume_fin_three_eq_smul_uniformSphereMeasure]
    rw [hmeas, integral_smul_measure, ENNReal.toReal_ofReal h4pi.le, smul_eq_mul,
      ← MvPolynomial.inner_sphericalHarmonicEquivLp_eq_integral, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply, orthonormal_iff_ite.mp (sphericalHarmonicBasis ℓ₁).orthonormal]
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, mul_ite, mul_one, mul_zero]
    split_ifs
    · exact inv_mul_cancel₀ h4pi.ne'
    · rfl
  · have hsig : (⟨ℓ₁, m₁⟩ : Σ ℓ : ℕ, Fin (2 * ℓ + 1)) ≠ ⟨ℓ₂, m₂⟩ := fun h ↦
      hℓ (congrArg Sigma.fst h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsig]
    obtain ⟨p₁, hp₁, hpeq₁⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      ((MvPolynomial.sphericalHarmonicEquivLp ℓ₁).symm (sphericalHarmonicBasis ℓ₁ m₁)).2
    obtain ⟨p₂, hp₂, hpeq₂⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp
      ((MvPolynomial.sphericalHarmonicEquivLp ℓ₂).symm (sphericalHarmonicBasis ℓ₂ m₂)).2
    dsimp only [shFun]
    rw [← hpeq₁, ← hpeq₂, μS2_def,
      MvPolynomial.integral_sphereEval_mul_toSphere_eq_zero_of_ne hp₁ hp₂ hℓ, mul_zero]

/-- **Spherical harmonic addition formula**:
$\sum_{m=0}^{2\ell} Y_{\ell m}(x) Y_{\ell m}(y) =
\frac{2\ell + 1}{4\pi} P_\ell(\langle x, y\rangle)$. -/
theorem sphericalHarmonic_addition (ℓ : ℕ) (x y : Sphere2) :
    ∑ m : Fin (2 * ℓ + 1), realSphericalHarmonic ℓ m x * realSphericalHarmonic ℓ m y =
      ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 y.1) := by
  have h4pi : (0 : ℝ) < 4 * Real.pi := by positivity
  have hsq : (Real.sqrt (4 * Real.pi))⁻¹ * (Real.sqrt (4 * Real.pi))⁻¹ = (4 * Real.pi)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt h4pi.le]
  simp_rw [realSphericalHarmonic_def, show ∀ m : Fin (2 * ℓ + 1),
      ((Real.sqrt (4 * Real.pi))⁻¹ * shFun ℓ m x) * ((Real.sqrt (4 * Real.pi))⁻¹ * shFun ℓ m y) =
      (4 * Real.pi)⁻¹ * (shFun ℓ m x * shFun ℓ m y) from fun m ↦ by rw [← hsq]; ring,
    ← Finset.mul_sum]
  rw [← MvPolynomial.zonalHarmonic_apply_eq_sum_orthonormalBasis ℓ (sphericalHarmonicBasis ℓ) y x,
    MvPolynomial.zonalHarmonic_fin_three_apply, real_inner_comm y.1 x.1]; ring

/-- Reproducing-kernel orthogonality and duplication for normalized Legendre zonal kernels. -/
theorem integral_legendreKernel_mul (ℓ₁ ℓ₂ : ℕ) (x y : Sphere2) :
    ∫ z : Sphere2,
      (((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ x.1 z.1)) *
      (((2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ₂).eval (@inner ℝ _ _ z.1 y.1)) ∂μS2 =
      if ℓ₁ = ℓ₂ then
        ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
          (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ x.1 y.1)
      else 0 := by
  have : CompactSpace Sphere2 := compactSpace_sphere2
  have h1 (z : Sphere2) : ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
      (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ x.1 z.1) =
      ∑ m₁ : Fin (2 * ℓ₁ + 1), realSphericalHarmonic ℓ₁ m₁ x * realSphericalHarmonic ℓ₁ m₁ z :=
    (sphericalHarmonic_addition ℓ₁ x z).symm
  have h2 (z : Sphere2) : ((2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi)) *
      (Polynomial.legendre ℓ₂).eval (@inner ℝ _ _ z.1 y.1) =
      ∑ m₂ : Fin (2 * ℓ₂ + 1), realSphericalHarmonic ℓ₂ m₂ z * realSphericalHarmonic ℓ₂ m₂ y :=
    (sphericalHarmonic_addition ℓ₂ z y).symm
  have hint (m₁ : Fin (2 * ℓ₁ + 1)) (m₂ : Fin (2 * ℓ₂ + 1)) :
      Integrable (fun z : Sphere2 ↦ (realSphericalHarmonic ℓ₁ m₁ x *
        realSphericalHarmonic ℓ₁ m₁ z) * (realSphericalHarmonic ℓ₂ m₂ z *
        realSphericalHarmonic ℓ₂ m₂ y)) μS2 :=
    (((continuous_const.mul (continuous_realSphericalHarmonic ℓ₁ m₁)).mul
      ((continuous_realSphericalHarmonic ℓ₂ m₂).mul
        continuous_const))).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp_rw [h1, h2, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum Finset.univ fun m₁ _ ↦ integrable_finsetSum Finset.univ fun m₂ _ ↦
    hint m₁ m₂]
  have hinner (m₁ : Fin (2 * ℓ₁ + 1)) :
      ∫ z : Sphere2, ∑ m₂ : Fin (2 * ℓ₂ + 1),
        (realSphericalHarmonic ℓ₁ m₁ x * realSphericalHarmonic ℓ₁ m₁ z) *
        (realSphericalHarmonic ℓ₂ m₂ z * realSphericalHarmonic ℓ₂ m₂ y) ∂μS2 =
      ∑ m₂ : Fin (2 * ℓ₂ + 1), (realSphericalHarmonic ℓ₁ m₁ x * realSphericalHarmonic ℓ₂ m₂ y) *
        ∫ z : Sphere2, realSphericalHarmonic ℓ₁ m₁ z * realSphericalHarmonic ℓ₂ m₂ z ∂μS2 := by
    rw [integral_finsetSum Finset.univ fun m₂ _ ↦ hint m₁ m₂]
    exact Finset.sum_congr rfl fun m₂ _ ↦ by
      rw [← integral_const_mul]; congr 1 with z; ring
  simp_rw [hinner, integral_realSphericalHarmonic_mul]
  split_ifs with hℓ
  · subst hℓ; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
    simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · refine Finset.sum_eq_zero fun m₁ _ ↦ Finset.sum_eq_zero fun m₂ _ ↦ ?_
    have hsig : (⟨ℓ₁, m₁⟩ : Σ ℓ : ℕ, Fin (2 * ℓ + 1)) ≠ ⟨ℓ₂, m₂⟩ := fun h ↦
      hℓ (congrArg Sigma.fst h)
    simp [hsig]

/-- **Legendre reproducing kernel duplication formula**. -/
theorem legendre_kernel_duplication (ℓ : ℕ) (x y : Sphere2) :
    ∫ z : Sphere2,
      (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 z.1)) *
      (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ z.1 y.1)) ∂μS2 =
      ((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ).eval (@inner ℝ _ _ x.1 y.1) := by
  simpa using integral_legendreKernel_mul ℓ ℓ x y

/-- $L^2(\mathbb{S}^2, \mu_{\mathbb{S}^2})$ orthogonality of Legendre zonal kernels of distinct
degrees $\ell_1 \ne \ell_2$. -/
theorem integral_legendrePoly_inner_mul_of_ne {ℓ₁ ℓ₂ : ℕ} (h : ℓ₁ ≠ ℓ₂) (x y : Sphere2) :
    ∫ z : Sphere2, (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ x.1 z.1) *
      (Polynomial.legendre ℓ₂).eval (@inner ℝ _ _ z.1 y.1) ∂μS2 = 0 := by
  have hk := integral_legendreKernel_mul ℓ₁ ℓ₂ x y
  rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h] at hk
  have hc₁ : (2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi) ≠ 0 := by positivity
  have hc₂ : (2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi) ≠ 0 := by positivity
  rw [show ∫ z : Sphere2,
      (((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ x.1 z.1)) *
      (((2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ₂).eval (@inner ℝ _ _ z.1 y.1)) ∂μS2 =
      (((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) * ((2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi))) *
      ∫ z : Sphere2, (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ x.1 z.1) *
        (Polynomial.legendre ℓ₂).eval (@inner ℝ _ _ z.1 y.1) ∂μS2 by
    rw [← integral_const_mul]; congr 1 with z; ring] at hk
  exact (mul_eq_zero.mp hk).resolve_left (mul_ne_zero hc₁ hc₂)

/-! ### 2. Legendre Endpoint Derivative, Tangent Frame, and Derivative Kernel Integrals -/

/-- Endpoint derivative $P_\ell'(1) = \frac{\ell(\ell + 1)}{2}$. -/
theorem deriv_legendrePoly_eval_one (ℓ : ℕ) :
    deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ).eval t) 1 = (ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2 := by
  have hode := Polynomial.legendre_eval_ode ℓ 1
  simp only [one_pow, sub_self, zero_mul, Polynomial.legendre_eval_one, mul_one, zero_sub] at hode
  linarith

/-- Existence of an orthonormal tangent frame $(v_0, v_1)$ at any $x \in \mathbb{S}^2$ such that
$(x, v_0, v_1)$ is an orthonormal basis of $\mathbb{R}^3$. -/
theorem exists_tangent_frame (x : Sphere2) :
    ∃ v₀ v₁ : Sphere2,
      @inner ℝ _ _ x.1 v₀.1 = 0 ∧ @inner ℝ _ _ x.1 v₁.1 = 0 ∧ @inner ℝ _ _ v₀.1 v₁.1 = 0 ∧
      ∀ y : EuclideanSpace ℝ (Fin 3),
        y = (@inner ℝ _ _ y x.1) • x.1 + (@inner ℝ _ _ y v₀.1) • v₀.1 +
          (@inner ℝ _ _ y v₁.1) • v₁.1 := by
  let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := fun i ↦ if i = 0 then x.1 else 0
  have hu : Orthonormal ℝ (({0} : Set (Fin 3)).domRestrict u) := by
    rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.mem_singleton_iff] at hi hj; subst hi hj
    simp [Set.domRestrict_apply, u]
  obtain ⟨b, hb⟩ := hu.exists_orthonormalBasis_extension_of_card_eq
    (by rw [finrank_euclideanSpace_fin, Fintype.card_fin])
  have hb0 : b 0 = x.1 := by simpa [u] using hb 0 (Set.mem_singleton 0)
  let v₀ : Sphere2 := ⟨b 1, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 1)⟩
  let v₁ : Sphere2 := ⟨b 2, mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 2)⟩
  refine ⟨v₀, v₁, ?_, ?_, b.orthonormal.2 (by decide), fun y ↦ ?_⟩
  · rw [← hb0]; exact b.orthonormal.2 (by decide)
  · rw [← hb0]; exact b.orthonormal.2 (by decide)
  · have hrepr := (b.sum_repr' y).symm; rw [Fin.sum_univ_three, hb0] at hrepr
    simpa only [v₀, v₁, real_inner_comm] using hrepr

private lemma differentiable_deriv_legendre_eval (ℓ : ℕ) :
    Differentiable ℝ (deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ).eval t)) := by
  rw [show deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ).eval t) =
      fun t : ℝ ↦ (Polynomial.derivative (Polynomial.legendre ℓ)).eval t from
    funext (Polynomial.deriv_legendre_eval_eq ℓ)]
  exact (Polynomial.derivative (Polynomial.legendre ℓ)).differentiable

/-- Continuity of the degree-$\ell$ Legendre polynomial evaluation
`t ↦ (Polynomial.legendre ℓ).eval t`. -/
@[fun_prop]
theorem continuous_legendrePoly (ℓ : ℕ) :
    Continuous (fun t : ℝ ↦ (Polynomial.legendre ℓ).eval t) :=
  (Polynomial.legendre ℓ).continuous

/-- Continuity of the derivative of `t ↦ (Polynomial.legendre ℓ).eval t`. -/
@[fun_prop]
theorem continuous_deriv_legendrePoly (ℓ : ℕ) :
    Continuous (deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ).eval t)) :=
  (differentiable_deriv_legendre_eval ℓ).continuous

private def sphereGeodesic (x v : Sphere2) (hxv : @inner ℝ _ _ x.1 v.1 = 0) (t : ℝ) : Sphere2 :=
  ⟨Real.cos t • x.1 + Real.sin t • v.1, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖Real.cos t • x.1 + Real.sin t • v.1‖ ^ 2 = 1 := by
      rw [norm_add_sq_real, norm_smul, norm_smul, mem_sphere_zero_iff_norm.mp x.2,
        mem_sphere_zero_iff_norm.mp v.2, real_inner_smul_left, real_inner_smul_right, hxv]
      simp only [Real.norm_eq_abs, sq_abs, mul_one, mul_zero]; linarith [Real.cos_sq_add_sin_sq t]
    nlinarith [norm_nonneg (Real.cos t • x.1 + Real.sin t • v.1)]⟩

private lemma sphereGeodesic_zero (x v : Sphere2) (hxv : @inner ℝ _ _ x.1 v.1 = 0) :
    sphereGeodesic x v hxv 0 = x := by ext i; simp [sphereGeodesic]

private lemma sphereGeodesic_inner (x v : Sphere2) (hxv : @inner ℝ _ _ x.1 v.1 = 0)
    (t : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    @inner ℝ _ _ (sphereGeodesic x v hxv t).1 w =
      Real.cos t * @inner ℝ _ _ x.1 w + Real.sin t * @inner ℝ _ _ v.1 w := by
  simp [sphereGeodesic, inner_add_left, real_inner_smul_left]

private lemma hasDerivAt_sphereGeodesic_inner (x v : Sphere2) (hxv : @inner ℝ _ _ x.1 v.1 = 0)
    (w : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ @inner ℝ _ _ (sphereGeodesic x v hxv s).1 w)
      (-Real.sin t * @inner ℝ _ _ x.1 w + Real.cos t * @inner ℝ _ _ v.1 w) t := by
  simp_rw [sphereGeodesic_inner]
  exact ((Real.hasDerivAt_cos t).mul_const _).add ((Real.hasDerivAt_sin t).mul_const _)

private lemma abs_geodesic_deriv_inner_le_two (x v z : Sphere2) (t : ℝ) :
    |-Real.sin t * @inner ℝ _ _ x.1 z.1 + Real.cos t * @inner ℝ _ _ v.1 z.1| ≤ 2 := by
  have h1 : |-Real.sin t * @inner ℝ _ _ x.1 z.1| ≤ 1 := by
    rw [abs_mul, abs_neg]; exact (mul_le_mul (Real.abs_sin_le_one t)
      (abs_inner_le_one_sphere2 x z) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  have h2 : |Real.cos t * @inner ℝ _ _ v.1 z.1| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul (Real.abs_cos_le_one t)
      (abs_inner_le_one_sphere2 v z) (abs_nonneg _) zero_le_one).trans_eq (mul_one _)
  exact (abs_add_le _ _).trans (by linarith)

private lemma hasDerivAt_integral_sphereGeodesic_legendrePoly
    (x v : Sphere2) (hxv : @inner ℝ _ _ x.1 v.1 = 0) (ℓ : ℕ) (g : C(Sphere2, ℝ)) :
    HasDerivAt (fun t : ℝ ↦ ∫ z : Sphere2,
        g z * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
          (Polynomial.legendre ℓ).eval (@inner ℝ _ _ (sphereGeodesic x v hxv t).1 z.1)) ∂μS2)
      (∫ z : Sphere2, g z * (((2 * (ℓ : ℝ) + 1) / (4 * Real.pi)) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ x.1 z.1) *
          @inner ℝ _ _ v.1 z.1) ∂μS2) 0 := by
  have : CompactSpace Sphere2 := compactSpace_sphere2
  let c : ℝ := (2 * (ℓ : ℝ) + 1) / (4 * Real.pi)
  let γ : ℝ → Sphere2 := sphereGeodesic x v hxv
  let F : ℝ → Sphere2 → ℝ := fun t z ↦
    g z * (c * (Polynomial.legendre ℓ).eval (@inner ℝ _ _ (γ t).1 z.1))
  let F' : ℝ → Sphere2 → ℝ := fun t z ↦
    g z * (c * deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ (γ t).1 z.1) *
      (-Real.sin t * @inner ℝ _ _ x.1 z.1 + Real.cos t * @inner ℝ _ _ v.1 z.1))
  let M : ℝ := ‖g‖ * (c * ((ℓ : ℝ) * ((ℓ : ℝ) + 1) / 2) * 2)
  have hF_cont (t : ℝ) : Continuous (F t) := g.continuous.mul (continuous_const.mul
    ((continuous_legendrePoly ℓ).comp (continuous_const.inner continuous_subtype_val)))
  have hF'_cont : Continuous (F' 0) := g.continuous.mul ((continuous_const.mul
    ((continuous_deriv_legendrePoly ℓ).comp (continuous_const.inner continuous_subtype_val))).mul
    ((continuous_const.mul (continuous_const.inner continuous_subtype_val)).add
      (continuous_const.mul (continuous_const.inner continuous_subtype_val))))
  have hdiff : ∀ z : Sphere2, ∀ t ∈ (Set.univ : Set ℝ), HasDerivAt (F · z) (F' t z) t :=
    fun z t _ ↦ by
      have hd_leg : HasDerivAt (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s)
          (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ (γ t).1 z.1))
          (@inner ℝ _ _ (γ t).1 z.1) := by
        rw [Polynomial.deriv_legendre_eval_eq]
        exact (Polynomial.legendre ℓ).hasDerivAt _
      simpa [F, F', mul_assoc] using
        ((hd_leg.comp t
          (hasDerivAt_sphereGeodesic_inner x v hxv z.1 t)).const_mul c).const_mul (g z)
  have hbound : ∀ z : Sphere2, ∀ t ∈ (Set.univ : Set ℝ), ‖F' t z‖ ≤ M := fun z t _ ↦ by
    have hc : 0 ≤ c := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc]
    have hA : |g z| ≤ ‖g‖ := by simpa [Real.norm_eq_abs] using ContinuousMap.norm_coe_le_norm g z
    have hC := mul_le_mul (mul_le_mul_of_nonneg_left
      (Polynomial.abs_deriv_legendre_eval_le (ℓ := ℓ) (inner_mem_Icc_sphere2 (γ t) z)) hc)
      (abs_geodesic_deriv_inner_le_two x v z t) (abs_nonneg _) (by positivity)
    exact (mul_le_mul hA hC (by positivity) (norm_nonneg g)).trans_eq (by dsimp [M])
  have hparam := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μS2)
    (s := Set.univ) (x₀ := (0 : ℝ)) Filter.univ_mem
    (Filter.Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable)
    ((hF_cont 0).integrable_of_hasCompactSupport (.of_compactSpace _))
    hF'_cont.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
    (integrable_const (μ := μS2) M) (Filter.Eventually.of_forall hdiff)).2
  rwa [show ∫ z : Sphere2, F' 0 z ∂μS2 = ∫ z : Sphere2, g z * (c *
      deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ).eval s) (@inner ℝ _ _ x.1 z.1) *
        @inner ℝ _ _ v.1 z.1) ∂μS2 from
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by
      simp [F', γ, sphereGeodesic_zero, Real.sin_zero, Real.cos_zero])] at hparam

/-- Cross-integral between a Legendre zonal kernel and a directional Legendre-derivative
kernel at tangent vector $v \perp x$. -/
theorem integral_legendrePoly_mul_deriv_legendrePoly {ℓ₁ ℓ₂ : ℕ} {x v : Sphere2}
    (hxv : @inner ℝ _ _ x.1 v.1 = 0) (y : Sphere2) :
    ∫ z : Sphere2,
      (((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
        (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ y.1 z.1)) *
      (((2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi)) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₂).eval s) (@inner ℝ _ _ x.1 z.1) *
          @inner ℝ _ _ v.1 z.1) ∂μS2 =
      if ℓ₁ = ℓ₂ then
        ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
          deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ y.1 x.1) *
            @inner ℝ _ _ v.1 y.1
      else 0 := by
  let c₁ : ℝ := (2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)
  let g : C(Sphere2, ℝ) := ⟨fun z ↦ c₁ * (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ y.1 z.1),
    continuous_const.mul ((continuous_legendrePoly ℓ₁).comp
      (continuous_const.inner continuous_subtype_val))⟩
  have hparam := hasDerivAt_integral_sphereGeodesic_legendrePoly x v hxv ℓ₂ g
  rw [show (fun t : ℝ ↦ ∫ z : Sphere2, g z * (((2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi)) *
      (Polynomial.legendre ℓ₂).eval (@inner ℝ _ _ (sphereGeodesic x v hxv t).1 z.1)) ∂μS2) =
      fun t ↦ if ℓ₁ = ℓ₂ then c₁ * (Polynomial.legendre ℓ₁).eval
        (@inner ℝ _ _ y.1 (sphereGeodesic x v hxv t).1) else 0 from funext fun t ↦ by
      simpa [g, c₁, real_inner_comm (sphereGeodesic x v hxv t).1 _] using
        integral_legendreKernel_mul ℓ₁ ℓ₂ y (sphereGeodesic x v hxv t)] at hparam
  split_ifs with hℓ
  · subst hℓ; simp only [↓reduceIte] at hparam
    have hinn : HasDerivAt (fun s : ℝ ↦ @inner ℝ _ _ y.1 (sphereGeodesic x v hxv s).1)
        (@inner ℝ _ _ v.1 y.1) 0 := by
      simpa [real_inner_comm y.1 _, Real.sin_zero, Real.cos_zero] using
        hasDerivAt_sphereGeodesic_inner x v hxv y.1 0
    have hd_leg : HasDerivAt (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s)
        (deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s)
          (@inner ℝ _ _ y.1 (sphereGeodesic x v hxv 0).1))
        (@inner ℝ _ _ y.1 (sphereGeodesic x v hxv 0).1) := by
      rw [Polynomial.deriv_legendre_eval_eq]
      exact (Polynomial.legendre ℓ₁).hasDerivAt _
    have hleg := hd_leg.comp 0 hinn
    rw [sphereGeodesic_zero] at hleg
    exact hparam.unique (by simpa [mul_assoc] using hleg.const_mul c₁)
  · simp only [hℓ, ↓reduceIte] at hparam; exact hparam.unique (hasDerivAt_const 0 0)

/-- Orthogonality and exact covariance formula for directional Legendre-derivative kernels at
tangent vectors $v_1, v_2 \perp x$. -/
theorem integral_deriv_legendrePoly_mul_deriv_legendrePoly {ℓ₁ ℓ₂ : ℕ}
    {x v₁ v₂ : Sphere2} (hx₁ : @inner ℝ _ _ x.1 v₁.1 = 0)
    (hx₂ : @inner ℝ _ _ x.1 v₂.1 = 0) :
    ∫ z : Sphere2,
      (((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ x.1 z.1) *
          @inner ℝ _ _ v₁.1 z.1) *
      (((2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi)) *
        deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₂).eval s) (@inner ℝ _ _ x.1 z.1) *
          @inner ℝ _ _ v₂.1 z.1) ∂μS2 =
      if ℓ₁ = ℓ₂ then
        ((2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)) *
          ((ℓ₁ : ℝ) * ((ℓ₁ : ℝ) + 1) / 2) * @inner ℝ _ _ v₁.1 v₂.1
      else 0 := by
  let c₁ : ℝ := (2 * (ℓ₁ : ℝ) + 1) / (4 * Real.pi)
  let c₂ : ℝ := (2 * (ℓ₂ : ℝ) + 1) / (4 * Real.pi)
  let g : C(Sphere2, ℝ) := ⟨fun z ↦ c₂ *
      deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₂).eval s) (@inner ℝ _ _ x.1 z.1) *
      @inner ℝ _ _ v₂.1 z.1,
    (continuous_const.mul ((continuous_deriv_legendrePoly ℓ₂).comp
      (continuous_const.inner continuous_subtype_val))).mul
      (continuous_const.inner continuous_subtype_val)⟩
  have hparam := hasDerivAt_integral_sphereGeodesic_legendrePoly x v₁ hx₁ ℓ₁ g
  rw [show (fun s : ℝ ↦ ∫ z : Sphere2, g z * (c₁ *
      (Polynomial.legendre ℓ₁).eval (@inner ℝ _ _ (sphereGeodesic x v₁ hx₁ s).1 z.1)) ∂μS2) =
      fun s ↦ if ℓ₁ = ℓ₂ then c₁ *
        deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ₁).eval t)
          (@inner ℝ _ _ (sphereGeodesic x v₁ hx₁ s).1 x.1) *
        @inner ℝ _ _ v₂.1 (sphereGeodesic x v₁ hx₁ s).1 else 0 from funext fun s ↦ by
      rw [integral_congr_ae (Filter.Eventually.of_forall fun z ↦ mul_comm (g z) _)]
      exact integral_legendrePoly_mul_deriv_legendrePoly hx₂ (sphereGeodesic x v₁ hx₁ s)] at hparam
  rw [show ∫ z : Sphere2, g z * (c₁ *
      deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ x.1 z.1) *
      @inner ℝ _ _ v₁.1 z.1) ∂μS2 = ∫ z : Sphere2, (c₁ *
      deriv (fun s : ℝ ↦ (Polynomial.legendre ℓ₁).eval s) (@inner ℝ _ _ x.1 z.1) *
      @inner ℝ _ _ v₁.1 z.1) * g z ∂μS2 from
    integral_congr_ae (Filter.Eventually.of_forall fun z ↦ mul_comm _ _)] at hparam
  split_ifs with hℓ
  · subst hℓ; simp only [↓reduceIte] at hparam
    rw [show (fun s : ℝ ↦ c₁ *
        deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ₁).eval t)
          (@inner ℝ _ _ (sphereGeodesic x v₁ hx₁ s).1 x.1) *
        @inner ℝ _ _ v₂.1 (sphereGeodesic x v₁ hx₁ s).1) = fun s : ℝ ↦ c₁ *
        deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ₁).eval t) (Real.cos s) *
          (Real.sin s * @inner ℝ _ _ v₁.1 v₂.1) from
      funext fun s ↦ by
        simp only [sphereGeodesic_inner, inner_self_sphere2, real_inner_comm x.1 v₁.1, hx₁,
          real_inner_comm _ v₂.1, hx₂, mul_one, mul_zero, add_zero, zero_add]] at hparam
    have hcos_d : HasDerivAt
        (fun s : ℝ ↦ c₁ * deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ₁).eval t) (Real.cos s))
        (c₁ * (deriv (deriv (fun t : ℝ ↦ (Polynomial.legendre ℓ₁).eval t)) (Real.cos 0) *
          (-Real.sin 0))) 0 :=
      ((differentiable_deriv_legendre_eval ℓ₁ (Real.cos 0)).hasDerivAt.comp
        0 (Real.hasDerivAt_cos 0)).const_mul c₁
    have hprod := hcos_d.mul ((Real.hasDerivAt_sin 0).mul_const (@inner ℝ _ _ v₁.1 v₂.1))
    simp only [Real.cos_zero, Real.sin_zero, neg_zero, mul_zero, zero_mul, zero_add,
      one_mul, deriv_legendrePoly_eval_one] at hprod
    exact hparam.unique hprod
  · simp only [hℓ, ↓reduceIte] at hparam; exact hparam.unique (hasDerivAt_const 0 0)

end Papers.arxiv_2508_08562
