module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Plumridge, Cory Hauck, Steffen
   Schotthofer, "Data-Driven Filtering of the Spherical Harmonics Method", arXiv:2510.05452,
   https://arxiv.org/abs/2510.05452. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_05452.DiscretizationAndOptimization
public import Papers.arxiv_2510_05452.FluxAndReductions

import PaperLib.Analysis.Approximation.LegendreProjection
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Orthogonality

/-!
# Dimensional Reductions to 1-D Slab Geometry and 2-D Planar Geometry

Formalizes Appendix B.1 (`\label{subsec:reduction-1D}`, Eqs. (47)–(48)) and Appendix B.2
(`\label{subsec:reduction-2D}`, Eq. (51)) of Plumridge, Hauck, and Schotthofer,
*Data-Driven Filtering of the Spherical Harmonics Method* (`arXiv:2510.05452v1`) under standard
Lean axioms:

* **1-D slab reduction** (Appendix B.1): orthonormal Legendre basis `orthonormalLegendre`
  ($\tilde{P}_\ell = \sqrt{2\pi}\,r_\ell^0$), vanishing of $m \ne 0$ zonal moments, reduced
  $(N+1) \times (N+1)$ matrices `slabFluxMatrix`, `slabScatteringMatrix`, `slabFilterMatrix`,
  agreement with the $m=0$ block of $\mathbf{A}^{(2)}$, and PDE reductions
  `satisfiesPN_slabLiftMoment_iff` / `satisfiesFPN_slabLiftMoment_iff`.
* **2-D planar parity reduction** (Appendix B.2): polar reflection `polarReflect`
  ($\mu \mapsto -\mu$), harmonic parity `realSphereHarmonic_polarReflect`, vanishing of
  $\mathrm{Odd}(\ell+m)$ moments, `PlanarHarmonicIndex N` of size $\frac{1}{2}(N+1)(N+2)$,
  horizontal flux decoupling, Hermitian `planarFluxMatrix`, PDE reductions
  `satisfiesPN_planarLiftMoment_iff` / `satisfiesFPN_planarLiftMoment_iff`, and `fvHeunStepPlanar`.

## Main declarations (`Papers.«arxiv-2510.05452»`)

* `orthonormalLegendre`, `orthonormalLegendre_coord_two`, `integral_orthonormalLegendre_mul`,
  `momentVec_eq_zero_of_zonal`, `slabFluxCoeff`, `slabFluxMatrix`, `slabScatteringMatrix`,
  `slabFilterMatrix`, `slabFluxMatrix_eq_fluxMatrix_two`,
  `integral_mul_orthonormalLegendre_eq_slabFluxMatrix`, `slabDomain`, `slabLiftMoment`,
  `pnExpansion_slabLiftMoment`, `SatisfiesSlabPN`, `SatisfiesSlabFPN`,
  `satisfiesPN_slabLiftMoment_iff`, `satisfiesFPN_slabLiftMoment_iff`
* `polarReflectMatrix`, `polarReflect`, `realSphereHarmonic_polarReflect`,
  `momentVec_eq_zero_of_polarReflect_even`, `PlanarHarmonicIndex`,
  `two_mul_card_planarHarmonicIndex`, `card_planarHarmonicIndex`,
  `fluxMatrix_eq_zero_of_planar_parity_mismatch`, `planarFluxMatrix`,
  `isHermitian_planarFluxMatrix`, `planarScatteringMatrix`, `planarFilterMatrix`, `planarDomain`,
  `planarLiftMoment`, `SatisfiesPlanarPN`, `SatisfiesPlanarFPN`,
  `satisfiesPN_planarLiftMoment_iff`, `satisfiesFPN_planarLiftMoment_iff`, `fvHeunStepPlanar`

## Source correspondence & errata

`NN_FPN.tex` (`arXiv:2510.05452v1`), Appendix B.1 (lines 1704–1730)
and Appendix B.2 (lines 1733–1746). Source discrepancies: none in Appendices B.1 and B.2.
-/

public section

noncomputable section

namespace Papers.arxiv_2510_05452

open MeasureTheory Metric Set Real SphericalHarmonic
open scoped Matrix RealInnerProductSpace Topology

/-! ### Appendix B.1: Orthonormal Legendre basis and 1-D slab moment vanishing -/

section SlabReduction

/-- $L^2([-1, 1])$-orthonormal Legendre polynomial
$\tilde{P}_\ell(\mu) = \sqrt{(2\ell + 1)/2}\, P_\ell(\mu)$ (`NN_FPN.tex` Eq. (47) & Footnote 5). -/
@[expose] def orthonormalLegendre (ℓ : ℕ) (μ : ℝ) : ℝ :=
  Real.sqrt ((2 * (ℓ : ℝ) + 1) / 2) * (Polynomial.legendre ℓ).eval μ

lemma orthonormalLegendre_def (ℓ : ℕ) (μ : ℝ) :
    orthonormalLegendre ℓ μ = Real.sqrt ((2 * (ℓ : ℝ) + 1) / 2) * (Polynomial.legendre ℓ).eval μ :=
  rfl

@[simp, grind =]
theorem orthonormalLegendre_apply (ℓ : ℕ) (μ : ℝ) :
    orthonormalLegendre ℓ μ = Real.sqrt ((2 * (ℓ : ℝ) + 1) / 2) * (Polynomial.legendre ℓ).eval μ :=
  rfl

@[fun_prop]
theorem continuous_orthonormalLegendre (ℓ : ℕ) : Continuous (orthonormalLegendre ℓ) := by
  unfold orthonormalLegendre; fun_prop

/-- Exact proportionality $\tilde{P}_\ell(\Omega^{(2)}) = \sqrt{2\pi}\, r_\ell^0(\bm{\Omega})$ on
$\mathbb{S}^2$ (`NN_FPN.tex`, Eq. (47), line 1712). -/
theorem orthonormalLegendre_coord_two (ℓ : ℕ) (ω : Sphere2) :
    orthonormalLegendre ℓ ((ω : Space3) 2) = Real.sqrt (2 * π) * realSphereHarmonic ℓ 0 ω := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_colatSpherePoint_eq ω
  rw [coe_colatSpherePoint, polarPoint3D_two, one_mul, orthonormalLegendre_apply,
    realSphereHarmonic_colatSpherePoint ℓ 0 hθ φ]
  simp only [lt_irrefl, ↓reduceIte, one_mul, realTesseralHarmonic_zero_right,
    sphericalHarmonicRe_zero_right]
  rw [← mul_assoc, ← Real.sqrt_mul (by positivity)]
  congr 2; field_simp [Real.pi_ne_zero]; ring

/-- Orthonormality on $[-1, 1]$: $\int_{-1}^1 \tilde{P}_{\ell_1}(\mu) \tilde{P}_{\ell_2}(\mu)\,d\mu
= \delta_{\ell_1, \ell_2}$ (`NN_FPN.tex` line 1709). -/
theorem integral_orthonormalLegendre_mul (ℓ₁ ℓ₂ : ℕ) :
    (∫ μ in (-1 : ℝ)..1, orthonormalLegendre ℓ₁ μ * orthonormalLegendre ℓ₂ μ) =
      if ℓ₁ = ℓ₂ then 1 else 0 := by
  have hfun : (fun μ : ℝ ↦ orthonormalLegendre ℓ₁ μ * orthonormalLegendre ℓ₂ μ) =
      fun μ ↦ (Real.sqrt ((2 * (ℓ₁ : ℝ) + 1) / 2) * Real.sqrt ((2 * (ℓ₂ : ℝ) + 1) / 2)) *
        ((Polynomial.legendre ℓ₁).eval μ * (Polynomial.legendre ℓ₂).eval μ) := by
    ext μ; simp only [orthonormalLegendre_apply]; ring
  rw [hfun, intervalIntegral.integral_const_mul, Polynomial.integral_legendre_mul_legendre]
  split_ifs with h
  · subst h
    have hpos : (0 : ℝ) < (2 * (ℓ₁ : ℝ) + 1) / 2 := by positivity
    rw [Real.mul_self_sqrt hpos.le]
    field_simp [show (2 * (ℓ₁ : ℝ) + 1) ≠ 0 by positivity]
  · simp

private lemma northPole_mem_sphere :
    (WithLp.toLp 2 ![0, 0, 1] : Space3) ∈ Metric.sphere (0 : Space3) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, EuclideanSpace.norm_eq]; simp [Fin.sum_univ_three]

private def northPoleSphere : Sphere2 := ⟨WithLp.toLp 2 ![0, 0, 1], northPole_mem_sphere⟩

private lemma inner_northPoleSphere (ω : Sphere2) :
    ⟪(northPoleSphere : Space3), (ω : Space3)⟫ = (ω : Space3) 2 := by
  have h0 : (northPoleSphere : Space3) 0 = 0 := rfl
  have h1 : (northPoleSphere : Space3) 1 = 0 := rfl
  have h2 : (northPoleSphere : Space3) 2 = 1 := rfl
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial, h0, h1, h2]; ring

private lemma integral_cos_int_mul_two_pi (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * φ) = if k = 0 then 2 * π else 0 := by
  have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := π)
    (fun u ↦ Real.cos ((k : ℝ) * u)) (by norm_num : (2 : ℝ) ≠ 0)
  have hcos : (fun u : ℝ ↦ Real.cos ((k : ℝ) * (2 * u))) =
      fun u ↦ Real.cos (((2 * k : ℤ) : ℝ) * u) := by
    ext u; congr 1; push_cast; ring
  rw [hcos, mul_zero, smul_eq_mul, TauCeti.integral_cos_int_mul (2 * k)] at hsub
  simp only [show (2 * k = (0 : ℤ)) ↔ k = 0 by omega] at hsub
  split_ifs at hsub ⊢ with hk <;> linarith

private lemma integral_sin_int_mul_two_pi (k : ℤ) :
    ∫ φ in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * φ) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hsub := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π) Real.sin
      (Int.cast_ne_zero.mpr hk)
    rw [mul_zero, integral_sin, Real.cos_zero,
      show (k : ℝ) * (2 * π) = ((2 * k : ℤ) : ℝ) * π by push_cast; ring,
      Real.cos_int_mul_pi, show (-1 : ℝ) ^ (2 * k) = 1 by rw [zpow_mul]; norm_num,
      sub_self, smul_zero] at hsub; exact hsub

private lemma integrable_realSphereHarmonic_mul_zonal (ℓ : ℕ) (m : ℤ) {ψ_zonal : ℝ → ℝ}
    (hint : IntervalIntegrable ψ_zonal volume (-1) 1) :
    Integrable (fun ω : Sphere2 ↦ realSphereHarmonic ℓ m ω * ψ_zonal ((ω : Space3) 2))
      sphereSurfaceMeasure := by
  have hbound : ∃ C : ℝ, ∀ ω : Sphere2, |realSphereHarmonic ℓ m ω| ≤ C := by
    obtain ⟨ω₀, _, hmax⟩ := isCompact_univ.exists_isMaxOn
      ⟨colatSpherePoint 0 0, Set.mem_univ _⟩ (realSphereHarmonic ℓ m).continuous.abs.continuousOn
    exact ⟨|realSphereHarmonic ℓ m ω₀|, fun ω ↦ hmax (Set.mem_univ ω)⟩
  obtain ⟨C, hC⟩ := hbound
  have h_aesm : AEStronglyMeasurable
      (fun ω : Sphere2 ↦ realSphereHarmonic ℓ m ω * ψ_zonal ((ω : Space3) 2))
      sphereSurfaceMeasure := by
    have hz : AEStronglyMeasurable (fun ω : Sphere2 ↦ ψ_zonal ((ω : Space3) 2))
        sphereSurfaceMeasure := by
      have hz' := (MvPolynomial.integrable_toSphere_comp_inner_fin_three northPoleSphere
        hint).aestronglyMeasurable
      simpa only [inner_northPoleSphere] using hz'
    exact (realSphereHarmonic ℓ m).continuous.aestronglyMeasurable.mul hz
  have hdom : Integrable (fun ω : Sphere2 ↦ C * |ψ_zonal ((ω : Space3) 2)|)
      sphereSurfaceMeasure := by
    have hint' := (MvPolynomial.integrable_toSphere_comp_inner_fin_three northPoleSphere
      hint.abs).const_mul C
    simpa only [inner_northPoleSphere] using hint'
  refine hdom.mono h_aesm (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, Real.norm_of_nonneg (mul_nonneg (le_trans (abs_nonneg _) (hC ω))
    (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hC ω) (abs_nonneg _)

/-- In 1-D slab geometry where $\psi(\bm{\Omega}) = \psi_{\mathrm{zonal}}(\Omega^{(2)})$ depends
only on $\mu = \Omega^{(2)} = \cos\theta$, all moments with $m \ne 0$ vanish identically
(`NN_FPN.tex`, Appendix B.1, line 1709). -/
theorem momentVec_eq_zero_of_zonal {N : ℕ} (ψ_zonal : ℝ → ℝ)
    (hint : IntervalIntegrable ψ_zonal volume (-1) 1)
    {idx : HarmonicIndex N} (hm : idx.2.1 ≠ 0) :
    momentVec N (fun ω ↦ ψ_zonal ((ω : Space3) 2)) idx = 0 := by
  rw [momentVec_apply, angularIntegral_def]
  simp_rw [harmonicVec_apply]
  have hint_prod := integrable_realSphereHarmonic_mul_zonal idx.1.1 idx.2.1 hint
  change (∫ ω : Sphere2, realSphereHarmonic idx.1.1 idx.2.1 ω * ψ_zonal ((ω : Space3) 2)
      ∂(volume : Measure Space3).toSphere) = 0
  rw [integral_unitSphere3D_real hint_prod]
  have hθ_zero : ∀ θ ∈ Set.uIcc (0 : ℝ) π,
      (∫ φ in (0 : ℝ)..(2 * π),
        realSphereHarmonic idx.1.1 idx.2.1 (colatSpherePoint θ φ) *
          ψ_zonal ((colatSpherePoint θ φ : Space3) 2)) * Real.sin θ = 0 := by
    intro θ hθ
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hphi : ∀ φ : ℝ,
        realSphereHarmonic idx.1.1 idx.2.1 (colatSpherePoint θ φ) *
            ψ_zonal ((colatSpherePoint θ φ : Space3) 2) =
          ((if idx.2.1 < 0 then -((-1 : ℝ) ^ idx.2.1) else 1) *
            (Real.sqrt 2 * (-1 : ℝ) ^ idx.2.1) *
            normFactor idx.1.1 (if idx.2.1 < 0 then -idx.2.1 else idx.2.1) *
            Real.assocLegendre idx.1.1 (if idx.2.1 < 0 then -idx.2.1 else idx.2.1) (Real.cos θ) *
            ψ_zonal (Real.cos θ)) *
          (if idx.2.1 < 0 then Real.sin (((-idx.2.1 : ℤ) : ℝ) * φ) else
            Real.cos ((idx.2.1 : ℝ) * φ)) := by
      intro φ
      rw [coe_colatSpherePoint, polarPoint3D_two, one_mul,
        realSphereHarmonic_colatSpherePoint idx.1.1 idx.2.1 hθ φ]
      rcases lt_or_gt_of_ne hm with hneg | hpos
      · simp only [hneg, ↓reduceIte, realTesseralHarmonic_of_neg idx.1.1 hneg,
          sphericalHarmonicIm_eq]; ring
      · simp only [not_lt.mpr hpos.le, ↓reduceIte, realTesseralHarmonic_of_pos idx.1.1 hpos,
          sphericalHarmonicRe_eq]; ring
    simp_rw [hphi, intervalIntegral.integral_const_mul]
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have hfn : (fun φ : ℝ ↦
          if idx.2.1 < 0 then Real.sin (((-idx.2.1 : ℤ) : ℝ) * φ) else
            Real.cos ((idx.2.1 : ℝ) * φ)) =
          fun φ ↦ Real.sin (((-idx.2.1 : ℤ) : ℝ) * φ) := by
        ext φ; simp [hneg]
      rw [hfn, integral_sin_int_mul_two_pi, mul_zero, zero_mul]
    · have hfn : (fun φ : ℝ ↦
          if idx.2.1 < 0 then Real.sin (((-idx.2.1 : ℤ) : ℝ) * φ) else
            Real.cos ((idx.2.1 : ℝ) * φ)) =
          fun φ ↦ Real.cos ((idx.2.1 : ℝ) * φ) := by
        ext φ; simp [not_lt.mpr hpos.le]
      rw [hfn, integral_cos_int_mul_two_pi, ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        mul_zero, zero_mul]
  rw [intervalIntegral.integral_congr hθ_zero, intervalIntegral.integral_zero]

/-! ### Appendix B.1: 1-D slab matrices and PDE reduction -/

/-- Coupling coefficient $a_\ell = (\ell + 1) / \sqrt{(2\ell + 1)(2\ell + 3)}$ of the 1-D slab
flux matrix $\tilde{\mathbf{A}}$ (`NN_FPN.tex` line 1725). -/
def slabFluxCoeff (ℓ : ℕ) : ℝ :=
  ((ℓ : ℝ) + 1) / Real.sqrt ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 3))

@[simp, grind =] theorem slabFluxCoeff_apply (ℓ : ℕ) :
    slabFluxCoeff ℓ = ((ℓ : ℝ) + 1) / Real.sqrt ((2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 3)) := by rfl

/-- Reduced $(N + 1) \times (N + 1)$ tridiagonal flux matrix
$\tilde{\mathbf{A}}_{\ell, \ell'} = a_\ell \delta_{\ell', \ell + 1} +
a_{\ell'} \delta_{\ell, \ell' + 1}$ (`NN_FPN.tex` Eq. (48a), line 1723). -/
def slabFluxMatrix (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.of fun ℓ ℓ' ↦
    (if ℓ'.1 = ℓ.1 + 1 then slabFluxCoeff ℓ.1 else 0) +
      (if ℓ.1 = ℓ'.1 + 1 then slabFluxCoeff ℓ'.1 else 0)

@[simp, grind =] theorem slabFluxMatrix_apply (N : ℕ) (ℓ ℓ' : Fin (N + 1)) :
    slabFluxMatrix N ℓ ℓ' =
      (if ℓ'.1 = ℓ.1 + 1 then slabFluxCoeff ℓ.1 else 0) +
        (if ℓ.1 = ℓ'.1 + 1 then slabFluxCoeff ℓ'.1 else 0) := by rfl

/-- Symmetry $\tilde{\mathbf{A}}^\top = \tilde{\mathbf{A}}$ of the 1-D slab flux matrix. -/
theorem slabFluxMatrix_transpose (N : ℕ) : (slabFluxMatrix N)ᵀ = slabFluxMatrix N := by
  ext ℓ ℓ'; simp [slabFluxMatrix_apply, add_comm]

/-- Reduced $(N + 1) \times (N + 1)$ diagonal scattering matrix
$\tilde{\mathbf{G}}_{\ell, \ell'} = (1 - g_\ell) \delta_{\ell, \ell'}$ (`NN_FPN.tex` line 1726). -/
def slabScatteringMatrix (N : ℕ) (g : ℝ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun ℓ ↦ 1 - scatteringEigenvalue g ℓ.1

@[simp, grind =] theorem slabScatteringMatrix_apply (N : ℕ) (g : ℝ → ℝ) (ℓ ℓ' : Fin (N + 1)) :
    slabScatteringMatrix N g ℓ ℓ' = if ℓ = ℓ' then 1 - scatteringEigenvalue g ℓ.1 else 0 := by
  simp [slabScatteringMatrix, Matrix.diagonal_apply]

/-- Reduced $(N + 1) \times (N + 1)$ diagonal filter matrix
$\tilde{\mathbf{F}}_{\ell, \ell'} = -\log(f(\ell / (N + 1))) \delta_{\ell, \ell'}$
(`NN_FPN.tex` line 1728). -/
def slabFilterMatrix (N : ℕ) (f : ℝ → ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  Matrix.diagonal fun ℓ ↦ -Real.log (f ((ℓ.1 : ℝ) / ((N : ℝ) + 1)))

@[simp, grind =] theorem slabFilterMatrix_apply (N : ℕ) (f : ℝ → ℝ) (ℓ ℓ' : Fin (N + 1)) :
    slabFilterMatrix N f ℓ ℓ' =
      if ℓ = ℓ' then -Real.log (f ((ℓ.1 : ℝ) / ((N : ℝ) + 1))) else 0 := by
  simp [slabFilterMatrix, Matrix.diagonal_apply]

private lemma slabFluxCoeff_eq_recCoeffB (ℓ : ℕ) :
    slabFluxCoeff ℓ = recCoeffB ((ℓ : ℤ) + 1) 0 := by
  have h1 : (1 : ℤ) ≤ (ℓ : ℤ) + 1 := by omega
  have h0 : |(0 : ℤ)| ≤ (ℓ : ℤ) + 1 := by simp; omega
  rw [slabFluxCoeff_apply, recCoeffB_apply_of_abs_le h1 h0]
  push_cast
  have hnum : ((ℓ : ℝ) + 1 - 0) * ((ℓ : ℝ) + 1 + 0) = ((ℓ : ℝ) + 1) ^ 2 := by ring
  have hden : (2 * ((ℓ : ℝ) + 1) + 1) * (2 * ((ℓ : ℝ) + 1) - 1) =
      (2 * (ℓ : ℝ) + 1) * (2 * (ℓ : ℝ) + 3) := by ring
  rw [hnum, hden, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]

private lemma slabFluxCoeff_pred_eq_recCoeffA {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    slabFluxCoeff (ℓ - 1) = recCoeffA ((ℓ : ℤ) - 1) 0 := by
  have h0 : (0 : ℤ) ≤ (ℓ : ℤ) - 1 := by omega
  have hℓr : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by rw [Nat.cast_sub hℓ, Nat.cast_one]
  rw [slabFluxCoeff_apply, recCoeffA_apply_of_abs_le h0 (by simp; omega), hℓr]
  simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, Int.cast_zero]
  have hnum : (((ℓ : ℝ) - 1) - 0 + 1) * (((ℓ : ℝ) - 1) + 0 + 1) = (ℓ : ℝ) ^ 2 := by ring
  have hden : (2 * ((ℓ : ℝ) - 1) + 3) * (2 * ((ℓ : ℝ) - 1) + 1) =
      (2 * ((ℓ : ℝ) - 1) + 1) * (2 * ((ℓ : ℝ) - 1) + 3) := by ring
  rw [hnum, hden, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg ℓ)]
  ring_nf

private lemma continuous_realSphereHarmonicZ_local (d m : ℤ) :
    Continuous (fun ω : Sphere2 ↦ realSphereHarmonicZ d m ω) := by
  have hfun : (fun ω : Sphere2 ↦ realSphereHarmonicZ d m ω) =
      if 0 ≤ d then fun ω ↦ realSphereHarmonic d.toNat m ω else fun _ ↦ 0 := by
    ext ω; rw [realSphereHarmonicZ_def]; split_ifs <;> rfl
  rw [hfun]; split_ifs <;> fun_prop

private lemma realSphereHarmonicZ_mul_eq_of_one_le {d : ℤ} (hd : 0 ≤ d) (m : ℤ) (ℓ' : ℕ) :
    (fun ω : Sphere2 ↦ realSphereHarmonicZ d m ω * realSphereHarmonic ℓ' 0 ω) =
      fun ω ↦ realSphereHarmonic d.toNat m ω * realSphereHarmonic ℓ' 0 ω := by
  ext ω; rw [realSphereHarmonicZ_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h]

private lemma integral_realSphereHarmonicZ_mul_zero {d : ℤ} {m : ℤ} {ℓ' : ℕ} (j_m : ℤ)
    (hm2 : |j_m| ≤ (ℓ' : ℤ)) (hij : m ≠ j_m) :
    (∫ ω : Sphere2, realSphereHarmonicZ d m ω * realSphereHarmonic ℓ' j_m ω
      ∂sphereSurfaceMeasure) = 0 := by
  by_cases hd : 0 ≤ d
  · have hf : (fun ω : Sphere2 ↦
        realSphereHarmonicZ d m ω * realSphereHarmonic ℓ' j_m ω) =
        fun ω ↦ realSphereHarmonic d.toNat m ω * realSphereHarmonic ℓ' j_m ω := by
      ext ω; rw [realSphereHarmonicZ_def, ite_eq_left_iff.mpr fun h ↦ absurd hd h]
    rw [hf]
    by_cases hm' : |m| ≤ (d.toNat : ℤ)
    · rw [integral_realSphereHarmonic_mul hm' hm2,
        ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext_iff.mp h).2 hij]
    · rw [realSphereHarmonic_eq_zero_of_abs_gt (not_le.mp hm')]; simp
  · have hf : (fun ω : Sphere2 ↦ realSphereHarmonicZ d m ω * realSphereHarmonic ℓ' j_m ω) =
        fun _ ↦ 0 := by
      ext ω; rw [realSphereHarmonicZ_def, ite_eq_right_iff.mpr fun h ↦ absurd h hd, zero_mul]
    rw [hf, integral_zero]

/-- Exact entrywise identification of the 1-D slab flux matrix $\tilde{\mathbf{A}}$ with the
$m = m' = 0$ submatrix of $\mathbf{A}^{(2)}$ (`NN_FPN.tex` line 1723). -/
theorem slabFluxMatrix_eq_fluxMatrix_two (N : ℕ) (ℓ ℓ' : Fin (N + 1)) :
    slabFluxMatrix N ℓ ℓ' = fluxMatrix N 2 ⟨ℓ, ⟨0, by simp⟩⟩ ⟨ℓ', ⟨0, by simp⟩⟩ := by
  rw [fluxMatrix_apply, angularIntegral_def]
  simp only [harmonicVec_apply]
  have hmul : (fun ω : Sphere2 ↦
      ((ω : Space3) 2 * realSphereHarmonic ℓ.1 0 ω) * realSphereHarmonic ℓ'.1 0 ω) =
      fun ω ↦
        recCoeffA ((ℓ.1 : ℤ) - 1) 0 *
            (realSphereHarmonicZ ((ℓ.1 : ℤ) - 1) 0 ω * realSphereHarmonic ℓ'.1 0 ω) +
          recCoeffB ((ℓ.1 : ℤ) + 1) 0 *
            (realSphereHarmonic (ℓ.1 + 1) 0 ω * realSphereHarmonic ℓ'.1 0 ω) := by
    ext ω; rw [mul_realSphereHarmonic_two (by simp : |(0 : ℤ)| ≤ (ℓ.1 : ℤ)) ω]; ring
  have h1 : Integrable (fun ω : Sphere2 ↦ recCoeffA ((ℓ.1 : ℤ) - 1) 0 *
      (realSphereHarmonicZ ((ℓ.1 : ℤ) - 1) 0 ω * realSphereHarmonic ℓ'.1 0 ω))
      sphereSurfaceMeasure :=
    (continuous_const.mul ((continuous_realSphereHarmonicZ_local ((ℓ.1 : ℤ) - 1) 0).mul
      (realSphereHarmonic ℓ'.1 0).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun ω : Sphere2 ↦ recCoeffB ((ℓ.1 : ℤ) + 1) 0 *
      (realSphereHarmonic (ℓ.1 + 1) 0 ω * realSphereHarmonic ℓ'.1 0 ω))
      sphereSurfaceMeasure :=
    (continuous_const.mul ((realSphereHarmonic (ℓ.1 + 1) 0).continuous.mul
      (realSphereHarmonic ℓ'.1 0).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hmul, integral_add h1 h2, integral_const_mul, integral_const_mul]
  have ha : recCoeffA ((ℓ.1 : ℤ) - 1) 0 *
      (∫ ω : Sphere2, realSphereHarmonicZ ((ℓ.1 : ℤ) - 1) 0 ω * realSphereHarmonic ℓ'.1 0 ω
        ∂sphereSurfaceMeasure) =
      if ℓ.1 = ℓ'.1 + 1 then slabFluxCoeff ℓ'.1 else 0 := by
    rcases Nat.eq_zero_or_pos ℓ.1 with h0 | hpos
    · have hc : ¬(ℓ.1 = ℓ'.1 + 1) := by omega
      simp [h0]
    · have hd : 0 ≤ (ℓ.1 : ℤ) - 1 := by omega
      rw [realSphereHarmonicZ_mul_eq_of_one_le hd 0 ℓ'.1,
        show ((ℓ.1 : ℤ) - 1).toNat = ℓ.1 - 1 by omega,
        integral_realSphereHarmonic_mul (by simp) (by simp)]
      by_cases hpred : ℓ.1 = ℓ'.1 + 1
      · have heq_idx : ℓ.1 - 1 = ℓ'.1 := by omega
        rw [← slabFluxCoeff_pred_eq_recCoeffA hpos, heq_idx]
        simp [hpred]
      · have hpair : (ℓ.1 - 1, (0 : ℤ)) ≠ (ℓ'.1, 0) := fun h ↦
          hpred (by have := (Prod.ext_iff.mp h).1; omega)
        simp [hpair, hpred]
  have hb : recCoeffB ((ℓ.1 : ℤ) + 1) 0 *
      (∫ ω : Sphere2, realSphereHarmonic (ℓ.1 + 1) 0 ω * realSphereHarmonic ℓ'.1 0 ω
        ∂sphereSurfaceMeasure) =
      if ℓ'.1 = ℓ.1 + 1 then slabFluxCoeff ℓ.1 else 0 := by
    rw [integral_realSphereHarmonic_mul (by simp; omega) (by simp)]
    by_cases hsucc : ℓ'.1 = ℓ.1 + 1
    · have hpair : (ℓ.1 + 1, (0 : ℤ)) = (ℓ'.1, 0) := Prod.ext hsucc.symm rfl
      rw [← slabFluxCoeff_eq_recCoeffB]
      simp [hpair, hsucc]
    · have hpair : (ℓ.1 + 1, (0 : ℤ)) ≠ (ℓ'.1, 0) := fun h ↦
        hsucc ((Prod.ext_iff.mp h).1.symm)
      simp [hpair, hsucc]
  rw [ha, hb, slabFluxMatrix_apply, add_comm]

/-- Galerkin integral identity $\int_{-1}^1 \mu\, \tilde{P}_\ell(\mu) \tilde{P}_{\ell'}(\mu)\,d\mu
= \tilde{\mathbf{A}}_{\ell, \ell'}$ (`NN_FPN.tex` Appendix B.1, line 1723). -/
theorem integral_mul_orthonormalLegendre_eq_slabFluxMatrix (N : ℕ) (ℓ ℓ' : Fin (N + 1)) :
    (∫ μ in (-1 : ℝ)..1, μ * orthonormalLegendre ℓ.1 μ * orthonormalLegendre ℓ'.1 μ) =
      slabFluxMatrix N ℓ ℓ' := by
  have hz : ∀ ω : Sphere2,
      ((ω : Space3) 2 * realSphereHarmonic ℓ.1 0 ω) * realSphereHarmonic ℓ'.1 0 ω =
        (1 / (2 * π)) * (((ω : Space3) 2) * orthonormalLegendre ℓ.1 ((ω : Space3) 2) *
          orthonormalLegendre ℓ'.1 ((ω : Space3) 2)) := by
    intro ω
    rw [orthonormalLegendre_coord_two ℓ.1 ω, orthonormalLegendre_coord_two ℓ'.1 ω]
    have hsq : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π := Real.mul_self_sqrt (by positivity)
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    calc ((ω : Space3) 2 * realSphereHarmonic ℓ.1 0 ω) * realSphereHarmonic ℓ'.1 0 ω
        = (1 / (2 * π)) * ((Real.sqrt (2 * π) * Real.sqrt (2 * π)) *
            ((ω : Space3) 2 * realSphereHarmonic ℓ.1 0 ω * realSphereHarmonic ℓ'.1 0 ω)) := by
            rw [hsq]; field_simp [hpi]
      _ = _ := by ring
  have hint : IntervalIntegrable
      (fun μ : ℝ ↦ μ * orthonormalLegendre ℓ.1 μ * orthonormalLegendre ℓ'.1 μ) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) (-1) 1
  have hflux : fluxMatrix N 2 ⟨ℓ, ⟨0, by simp⟩⟩ ⟨ℓ', ⟨0, by simp⟩⟩ =
      ∫ μ in (-1 : ℝ)..1, μ * orthonormalLegendre ℓ.1 μ * orthonormalLegendre ℓ'.1 μ := by
    rw [fluxMatrix_apply, angularIntegral_def]
    simp only [harmonicVec_apply]
    simp_rw [hz, integral_const_mul]
    have hproj := MvPolynomial.integral_toSphere_comp_inner_fin_three northPoleSphere hint
    simp only [inner_northPoleSphere] at hproj
    change (1 / (2 * π)) * ∫ y : Sphere2,
        ((y : Space3) 2 * orthonormalLegendre ℓ.1 ((y : Space3) 2) *
          orthonormalLegendre ℓ'.1 ((y : Space3) 2)) ∂(volume : Measure Space3).toSphere = _
    rw [hproj]
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp [hpi]
  rw [slabFluxMatrix_eq_fluxMatrix_two, hflux]

/-- Slab spatial domain $\mathbb{R}^2 \times (z_L, z_R) \subset \mathbb{R}^3$
(`NN_FPN.tex` line 1706). -/
def slabDomain (z_L z_R : ℝ) : Set Space3 := { x : Space3 | x 2 ∈ Set.Ioo z_L z_R }

@[simp, grind =] theorem mem_slabDomain_iff (z_L z_R : ℝ) (x : Space3) :
    x ∈ slabDomain z_L z_R ↔ x 2 ∈ Set.Ioo z_L z_R := by rfl

/-- Canonical lifting of a 1-D slab moment vector $\mathbf{v}(z, t) \in \mathbb{R}^{N+1}$ to a
3-D moment vector $\mathbf{u}(\bm{x}, t) \in \mathbb{R}^{(N+1)^2}$ via
$u_\ell^m(\bm{x}, t) = \delta_{m, 0} \sqrt{2\pi}\, v_\ell(x_2, t)$ (`NN_FPN.tex` Eq. (47)). -/
def slabLiftMoment (N : ℕ) (v : ℝ → ℝ → (Fin (N + 1) → ℝ)) (x : Space3) (t : ℝ)
    (idx : HarmonicIndex N) : ℝ :=
  if idx.2.1 = 0 then Real.sqrt (2 * π) * v (x 2) t idx.1 else 0

@[simp, grind =] theorem slabLiftMoment_apply (N : ℕ) (v : ℝ → ℝ → (Fin (N + 1) → ℝ))
    (x : Space3) (t : ℝ) (idx : HarmonicIndex N) :
    slabLiftMoment N v x t idx =
      if idx.2.1 = 0 then Real.sqrt (2 * π) * v (x 2) t idx.1 else 0 := by rfl

/-- Exact reconstruction identity
$\psi_{FP_N}(z, \mu) = \tilde{\mathbf{p}}^\top(\mu) \mathbf{v}(z, t)$
(`NN_FPN.tex`, Appendix B.1, Eq. (47), line 1715). -/
theorem pnExpansion_slabLiftMoment (N : ℕ) (v : ℝ → ℝ → (Fin (N + 1) → ℝ))
    (x : Space3) (t : ℝ) (ω : Sphere2) :
    pnExpansion N (slabLiftMoment N v x t) ω =
      ∑ ℓ : Fin (N + 1), v (x 2) t ℓ * orthonormalLegendre ℓ.1 ((ω : Space3) 2) := by
  rw [pnExpansion_apply, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [Finset.sum_eq_single ⟨0, by simp⟩]
  · simp only [slabLiftMoment_apply, harmonicVec_apply, ↓reduceIte, orthonormalLegendre_coord_two]
    ring
  · intro m _ hm
    have hm0 : m.1 ≠ 0 := fun h ↦ hm (Subtype.ext h)
    simp [slabLiftMoment_apply, hm0]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Classical solution predicate for the reduced 1-D slab $P_N$ system on $(z_L, z_R)$ and
$t > 0$ (`NN_FPN.tex` Eq. (48) with $\sigma_f = 0$). -/
def SatisfiesSlabPN (N : ℕ) (z_L z_R : ℝ) (σ_a σ_s : ℝ → ℝ) (g : ℝ → ℝ)
    (s v : ℝ → ℝ → (Fin (N + 1) → ℝ)) : Prop :=
  ∀ z ∈ Set.Ioo z_L z_R, ∀ t > (0 : ℝ),
    (∀ ℓ : Fin (N + 1), DifferentiableAt ℝ (fun τ ↦ v z τ ℓ) t) ∧
    DifferentiableAt ℝ (fun ζ ↦ v ζ t) z ∧
    (fun ℓ ↦ deriv (fun τ ↦ v z τ ℓ) t) + slabFluxMatrix N *ᵥ deriv (fun ζ ↦ v ζ t) z +
      σ_a z • v z t + σ_s z • (slabScatteringMatrix N g *ᵥ v z t) = s z t

lemma satisfiesSlabPN_def (N : ℕ) (z_L z_R : ℝ) (σ_a σ_s : ℝ → ℝ) (g : ℝ → ℝ)
    (s v : ℝ → ℝ → (Fin (N + 1) → ℝ)) :
    SatisfiesSlabPN N z_L z_R σ_a σ_s g s v ↔
      ∀ z ∈ Set.Ioo z_L z_R, ∀ t > (0 : ℝ),
        (∀ ℓ : Fin (N + 1), DifferentiableAt ℝ (fun τ ↦ v z τ ℓ) t) ∧
        DifferentiableAt ℝ (fun ζ ↦ v ζ t) z ∧
        (fun ℓ ↦ deriv (fun τ ↦ v z τ ℓ) t) + slabFluxMatrix N *ᵥ deriv (fun ζ ↦ v ζ t) z +
          σ_a z • v z t + σ_s z • (slabScatteringMatrix N g *ᵥ v z t) = s z t := by rfl

/-- Classical solution predicate for the reduced 1-D slab $FP_N$ system on $(z_L, z_R)$ and
$t > 0$ (`NN_FPN.tex`, Appendix B.1, Eq. (48), line 1718). -/
def SatisfiesSlabFPN (N : ℕ) (z_L z_R : ℝ) (σ_a σ_s : ℝ → ℝ) (g f : ℝ → ℝ)
    (σ_f : ℝ → ℝ → ℝ) (s v : ℝ → ℝ → (Fin (N + 1) → ℝ)) : Prop :=
  ∀ z ∈ Set.Ioo z_L z_R, ∀ t > (0 : ℝ),
    (∀ ℓ : Fin (N + 1), DifferentiableAt ℝ (fun τ ↦ v z τ ℓ) t) ∧
    DifferentiableAt ℝ (fun ζ ↦ v ζ t) z ∧
    (fun ℓ ↦ deriv (fun τ ↦ v z τ ℓ) t) + slabFluxMatrix N *ᵥ deriv (fun ζ ↦ v ζ t) z +
      σ_a z • v z t + σ_s z • (slabScatteringMatrix N g *ᵥ v z t) +
      σ_f z t • (slabFilterMatrix N f *ᵥ v z t) = s z t

lemma satisfiesSlabFPN_def (N : ℕ) (z_L z_R : ℝ) (σ_a σ_s : ℝ → ℝ) (g f : ℝ → ℝ)
    (σ_f : ℝ → ℝ → ℝ) (s v : ℝ → ℝ → (Fin (N + 1) → ℝ)) :
    SatisfiesSlabFPN N z_L z_R σ_a σ_s g f σ_f s v ↔
      ∀ z ∈ Set.Ioo z_L z_R, ∀ t > (0 : ℝ),
        (∀ ℓ : Fin (N + 1), DifferentiableAt ℝ (fun τ ↦ v z τ ℓ) t) ∧
        DifferentiableAt ℝ (fun ζ ↦ v ζ t) z ∧
        (fun ℓ ↦ deriv (fun τ ↦ v z τ ℓ) t) + slabFluxMatrix N *ᵥ deriv (fun ζ ↦ v ζ t) z +
          σ_a z • v z t + σ_s z • (slabScatteringMatrix N g *ᵥ v z t) +
          σ_f z t • (slabFilterMatrix N f *ᵥ v z t) = s z t := by rfl

private lemma space3_proj_differentiableAt (m : Fin 3) (x : Space3) :
    DifferentiableAt ℝ (fun y : Space3 ↦ y m) x := (EuclideanSpace.proj (𝕜 := ℝ) m).differentiableAt

private lemma space3_single_apply (m k : Fin 3) :
    (EuclideanSpace.single m (1 : ℝ) : Space3) k = if k = m then 1 else 0 := by
  simp [EuclideanSpace.single, PiLp.single_apply]

private lemma differentiableAt_slabLift_space {N : ℕ} {v : ℝ → ℝ → (Fin (N + 1) → ℝ)}
    {t : ℝ} {x : Space3} (hw : DifferentiableAt ℝ (fun ζ ↦ v ζ t) (x 2)) :
    DifferentiableAt ℝ (fun y : Space3 ↦ slabLiftMoment N v y t) x := by
  rw [differentiableAt_pi]; intro idx
  by_cases hm : idx.2.1 = 0
  · have hfn : (fun y : Space3 ↦ slabLiftMoment N v y t idx) =
        fun y ↦ Real.sqrt (2 * π) * v (y 2) t idx.1 := by ext y; simp [slabLiftMoment_apply, hm]
    rw [hfn]
    exact ((differentiableAt_pi.mp hw idx.1).comp x (space3_proj_differentiableAt 2 x)).const_mul _
  · have hfn : (fun y : Space3 ↦ slabLiftMoment N v y t idx) = fun _ ↦ 0 := by
      ext y; simp [slabLiftMoment_apply, hm]
    rw [hfn]; exact differentiableAt_const _

private lemma differentiableAt_slabLift_time_iff {N : ℕ} {v : ℝ → ℝ → (Fin (N + 1) → ℝ)}
    {x : Space3} {t : ℝ} :
    (∀ idx : HarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ slabLiftMoment N v x τ idx) t) ↔
      (∀ ℓ : Fin (N + 1), DifferentiableAt ℝ (fun τ ↦ v (x 2) τ ℓ) t) := by
  have hsq : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor
  · intro h ℓ
    have hfn : (fun τ ↦ v (x 2) τ ℓ) =
        fun τ ↦ (Real.sqrt (2 * π))⁻¹ * slabLiftMoment N v x τ ⟨ℓ, ⟨0, by simp⟩⟩ := by
      ext τ; rw [slabLiftMoment_apply]
      simp only [↓reduceIte, ← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
    rw [hfn]; exact (h ⟨ℓ, ⟨0, by simp⟩⟩).const_mul _
  · intro h idx
    by_cases hm : idx.2.1 = 0
    · have hfn : (fun τ ↦ slabLiftMoment N v x τ idx) =
          fun τ ↦ Real.sqrt (2 * π) * v (x 2) τ idx.1 := by ext τ; simp [slabLiftMoment_apply, hm]
      rw [hfn]; exact (h idx.1).const_mul _
    · have hfn : (fun τ ↦ slabLiftMoment N v x τ idx) = fun _ ↦ 0 := by
        ext τ; simp [slabLiftMoment_apply, hm]
      rw [hfn]; exact differentiableAt_const _

private lemma differentiableAt_slabLift_space_iff {N : ℕ} {v : ℝ → ℝ → (Fin (N + 1) → ℝ)}
    {t : ℝ} {x : Space3} :
    DifferentiableAt ℝ (fun y : Space3 ↦ slabLiftMoment N v y t) x ↔
      DifferentiableAt ℝ (fun ζ ↦ v ζ t) (x 2) := by
  have hsq : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  constructor
  · intro h
    rw [differentiableAt_pi] at h ⊢; intro ℓ
    let line : ℝ → Space3 := fun ζ ↦ (ζ - x 2) • (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) + x
    have hline_at : line (x 2) = x := by simp [line]
    have hline_diff : DifferentiableAt ℝ line (x 2) :=
      ((differentiableAt_id.sub_const (x 2)).smul_const _).add_const x
    have hx_diff : DifferentiableAt ℝ
        (fun y : Space3 ↦ slabLiftMoment N v y t ⟨ℓ, ⟨0, by simp⟩⟩) (line (x 2)) := by
      simpa only [hline_at] using h ⟨ℓ, ⟨0, by simp⟩⟩
    have hcomp := hx_diff.comp (x 2) hline_diff
    have hslice : (fun ζ : ℝ ↦ slabLiftMoment N v (line ζ) t ⟨ℓ, ⟨0, by simp⟩⟩) =
        fun ζ ↦ Real.sqrt (2 * π) * v ζ t ℓ := by
      ext ζ; simp [slabLiftMoment_apply, line]
    change DifferentiableAt ℝ (fun ζ ↦ slabLiftMoment N v (line ζ) t ⟨ℓ, ⟨0, by simp⟩⟩)
      (x 2) at hcomp
    rw [hslice] at hcomp
    have hfun : (fun ζ ↦ v ζ t ℓ) =
        fun ζ ↦ (Real.sqrt (2 * π))⁻¹ * (Real.sqrt (2 * π) * v ζ t ℓ) := by
      ext ζ; field_simp [hsq]
    rw [hfun]; exact hcomp.const_mul _
  · exact differentiableAt_slabLift_space

private lemma spatialPartial_slabLift {N : ℕ} {v : ℝ → ℝ → (Fin (N + 1) → ℝ)} {t : ℝ} {x : Space3}
    (hw : DifferentiableAt ℝ (fun ζ ↦ v ζ t) (x 2)) (m : Fin 3) (idx : HarmonicIndex N) :
    spatialPartial m (fun y : Space3 ↦ slabLiftMoment N v y t) x idx =
      if m = 2 ∧ idx.2.1 = 0 then
        Real.sqrt (2 * π) * deriv (fun ζ ↦ v ζ t) (x 2) idx.1 else 0 := by
  rw [spatialPartial_apply]
  have hf := differentiableAt_slabLift_space (N := N) (t := t) (x := x) hw
  rw [fderiv_pi (differentiableAt_pi.mp hf), ContinuousLinearMap.pi_apply]
  by_cases hidx : idx.2.1 = 0
  · have hfn : (fun y : Space3 ↦ slabLiftMoment N v y t idx) =
        (fun ζ ↦ Real.sqrt (2 * π) * v ζ t idx.1) ∘ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) := by
      ext y; simp [slabLiftMoment_apply, hidx]
    have hw_idx : HasDerivAt (fun ζ ↦ Real.sqrt (2 * π) * v ζ t idx.1)
        (Real.sqrt (2 * π) * deriv (fun ζ ↦ v ζ t idx.1) (x 2)) (x 2) :=
      ((differentiableAt_pi.mp hw idx.1).hasDerivAt).const_mul _
    have hcomp := (hw_idx.comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt).fderiv
    have hproj2 : EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3) (EuclideanSpace.single m (1 : ℝ)) =
        if (2 : Fin 3) = m then 1 else 0 := space3_single_apply m 2
    rw [hfn, hcomp, smul_apply, smul_eq_mul, hproj2]
    have hderiv_idx : deriv (fun ζ ↦ v ζ t idx.1) (x 2) = deriv (fun ζ ↦ v ζ t) (x 2) idx.1 := by
      simp only [← fderiv_apply_one_eq_deriv (𝕜 := ℝ), fderiv_pi (differentiableAt_pi.mp hw),
        ContinuousLinearMap.pi_apply]
    by_cases hm : m = 2
    · subst hm; simp [hidx, hderiv_idx, mul_comm]
    · simp [hm, Ne.symm hm]
  · have hfn : (fun y : Space3 ↦ slabLiftMoment N v y t idx) = fun _ ↦ 0 := by
      ext y; simp [slabLiftMoment_apply, hidx]
    rw [hfn]; simp [hidx]

private lemma advectionOp_slabLift {N : ℕ} {v : ℝ → ℝ → (Fin (N + 1) → ℝ)} {t : ℝ} {x : Space3}
    (hw : DifferentiableAt ℝ (fun ζ ↦ v ζ t) (x 2)) (idx : HarmonicIndex N) :
    advectionOp N (fun y : Space3 ↦ slabLiftMoment N v y t) x idx =
      ∑ jℓ : Fin (N + 1),
        fluxMatrix N 2 idx ⟨jℓ, ⟨0, by simp⟩⟩ *
          (Real.sqrt (2 * π) * deriv (fun ζ ↦ v ζ t) (x 2) jℓ) := by
  rw [advectionOp_apply, Finset.sum_apply, Fin.sum_univ_three]
  have hm01 (m : Fin 3) (hm2 : m ≠ 2) :
      (fluxMatrix N m *ᵥ spatialPartial m (fun y : Space3 ↦ slabLiftMoment N v y t) x) idx = 0 := by
    rw [Matrix.mulVec]
    exact Finset.sum_eq_zero fun j _ ↦ by
      rw [spatialPartial_slabLift hw m j, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hm2, mul_zero]
  rw [hm01 0 (by decide), hm01 1 (by decide), zero_add, zero_add]
  change ∑ j : HarmonicIndex N, fluxMatrix N 2 idx j *
      spatialPartial 2 (fun y : Space3 ↦ slabLiftMoment N v y t) x j = _
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun jℓ _ ↦ ?_
  rw [Finset.sum_eq_single ⟨0, by simp⟩]
  · rw [spatialPartial_slabLift hw 2 ⟨jℓ, ⟨0, by simp⟩⟩]; simp
  · intro jm _ hjm
    rw [spatialPartial_slabLift hw 2 ⟨jℓ, jm⟩,
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 (fun hh ↦ hjm (Subtype.ext hh)), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

private lemma fluxMatrix_two_eq_zero_of_ne_order (N : ℕ) {i j : HarmonicIndex N}
    (hij : i.2.1 ≠ j.2.1) : fluxMatrix N 2 i j = 0 := by
  have hm₁ : |i.2.1| ≤ (i.1.1 : ℤ) := abs_le.mpr (Finset.mem_Icc.mp i.2.2)
  have hm₂ : |j.2.1| ≤ (j.1.1 : ℤ) := abs_le.mpr (Finset.mem_Icc.mp j.2.2)
  rw [fluxMatrix_apply, angularIntegral_def]; simp only [harmonicVec_apply]
  have hfun : (fun ω : Sphere2 ↦
      ((ω : Space3) 2 * realSphereHarmonic i.1.1 i.2.1 ω) * realSphereHarmonic j.1.1 j.2.1 ω) =
      fun ω ↦
        recCoeffA ((i.1.1 : ℤ) - 1) i.2.1 *
            (realSphereHarmonicZ ((i.1.1 : ℤ) - 1) i.2.1 ω * realSphereHarmonic j.1.1 j.2.1 ω) +
          recCoeffB ((i.1.1 : ℤ) + 1) i.2.1 *
            (realSphereHarmonic (i.1.1 + 1) i.2.1 ω * realSphereHarmonic j.1.1 j.2.1 ω) := by
    ext ω; rw [mul_realSphereHarmonic_two hm₁ ω]; ring
  have h1 : Integrable (fun ω : Sphere2 ↦ recCoeffA ((i.1.1 : ℤ) - 1) i.2.1 *
      (realSphereHarmonicZ ((i.1.1 : ℤ) - 1) i.2.1 ω * realSphereHarmonic j.1.1 j.2.1 ω))
      sphereSurfaceMeasure :=
    (continuous_const.mul ((continuous_realSphereHarmonicZ_local ((i.1.1 : ℤ) - 1) i.2.1).mul
      (realSphereHarmonic j.1.1 j.2.1).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable (fun ω : Sphere2 ↦ recCoeffB ((i.1.1 : ℤ) + 1) i.2.1 *
      (realSphereHarmonic (i.1.1 + 1) i.2.1 ω * realSphereHarmonic j.1.1 j.2.1 ω))
      sphereSurfaceMeasure :=
    (continuous_const.mul ((realSphereHarmonic (i.1.1 + 1) i.2.1).continuous.mul
      (realSphereHarmonic j.1.1 j.2.1).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hfun, integral_add h1 h2, integral_const_mul, integral_const_mul,
    integral_realSphereHarmonicZ_mul_zero j.2.1 hm₂ hij,
    integral_realSphereHarmonic_mul (by omega) hm₂,
    ite_eq_right_iff.mpr fun h ↦ absurd (Prod.ext_iff.mp h).2 hij]
  ring

private lemma slabLift_point_eval (z : ℝ) : (WithLp.toLp 2 ![0, 0, z] : Space3) 2 = z := rfl

private lemma slab_diag_mulVec {N : ℕ} (M3 : Matrix (HarmonicIndex N) (HarmonicIndex N) ℝ)
    (M1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) (d3 : HarmonicIndex N → ℝ)
    (d1 : Fin (N + 1) → ℝ) (hM3 : M3 = Matrix.diagonal d3) (hM1 : M1 = Matrix.diagonal d1)
    (hd : ∀ ℓ : Fin (N + 1), d3 ⟨ℓ, ⟨0, by simp⟩⟩ = d1 ℓ)
    (v : ℝ → ℝ → (Fin (N + 1) → ℝ)) (x : Space3) (t : ℝ) (idx : HarmonicIndex N) :
    (M3 *ᵥ slabLiftMoment N v x t) idx =
      if idx.2.1 = 0 then Real.sqrt (2 * π) * (M1 *ᵥ v (x 2) t) idx.1 else 0 := by
  rw [hM3, hM1]; simp only [Matrix.mulVec_diagonal]
  by_cases hm : idx.2.1 = 0
  · obtain ⟨ℓ, m⟩ := idx; obtain rfl : m = ⟨0, by simp⟩ := Subtype.ext hm
    simp [slabLiftMoment_apply, hd ℓ, mul_left_comm]
  · simp [slabLiftMoment_apply, hm]

private lemma scatteringMatrix_mulVec_slabLift (N : ℕ) (g : ℝ → ℝ)
    (v : ℝ → ℝ → (Fin (N + 1) → ℝ)) (x : Space3) (t : ℝ) (idx : HarmonicIndex N) :
    (scatteringMatrix N g *ᵥ slabLiftMoment N v x t) idx =
      if idx.2.1 = 0 then Real.sqrt (2 * π) * (slabScatteringMatrix N g *ᵥ v (x 2) t) idx.1
      else 0 := by
  refine slab_diag_mulVec (scatteringMatrix N g) (slabScatteringMatrix N g)
    (fun j ↦ 1 - scatteringEigenvalue g j.1.1) (fun ℓ ↦ 1 - scatteringEigenvalue g ℓ.1)
    ?_ rfl (fun _ ↦ rfl) v x t idx
  ext i j; simp [scatteringMatrix_apply, Matrix.diagonal_apply]

private lemma filterMatrix_mulVec_slabLift (N : ℕ) (f : ℝ → ℝ)
    (v : ℝ → ℝ → (Fin (N + 1) → ℝ)) (x : Space3) (t : ℝ) (idx : HarmonicIndex N) :
    (filterMatrix N f *ᵥ slabLiftMoment N v x t) idx =
      if idx.2.1 = 0 then Real.sqrt (2 * π) * (slabFilterMatrix N f *ᵥ v (x 2) t) idx.1
      else 0 := by
  refine slab_diag_mulVec (filterMatrix N f) (slabFilterMatrix N f)
    (fun j ↦ -Real.log (f ((j.1.1 : ℝ) / ((N : ℝ) + 1))))
    (fun ℓ ↦ -Real.log (f ((ℓ.1 : ℝ) / ((N : ℝ) + 1))))
    ?_ rfl (fun _ ↦ rfl) v x t idx
  ext i j; simp [filterMatrix_apply, Matrix.diagonal_apply]

private lemma slabLift_pde_row {N : ℕ} {σ_a σ_s g f : ℝ → ℝ} {σ_f : ℝ → ℝ → ℝ}
    {s v : ℝ → ℝ → (Fin (N + 1) → ℝ)} {x : Space3} {t : ℝ}
    (hdt : ∀ ℓ : Fin (N + 1), DifferentiableAt ℝ (fun τ ↦ v (x 2) τ ℓ) t)
    (hdz : DifferentiableAt ℝ (fun ζ ↦ v ζ t) (x 2)) (idx : HarmonicIndex N) :
    ((fun j ↦ deriv (fun τ ↦ slabLiftMoment N v x τ j) t) +
        transportOp N (fun y ↦ σ_a (y 2)) (fun y ↦ σ_s (y 2)) g (fun y ↦ slabLiftMoment N v y t) x +
        σ_f (x 2) t • (filterMatrix N f *ᵥ slabLiftMoment N v x t)) idx -
      slabLiftMoment N s x t idx =
      if idx.2.1 = 0 then
        Real.sqrt (2 * π) *
          (((fun ℓ ↦ deriv (fun τ ↦ v (x 2) τ ℓ) t) +
              slabFluxMatrix N *ᵥ deriv (fun ζ ↦ v ζ t) (x 2) +
              σ_a (x 2) • v (x 2) t + σ_s (x 2) • (slabScatteringMatrix N g *ᵥ v (x 2) t) +
              σ_f (x 2) t • (slabFilterMatrix N f *ᵥ v (x 2) t)) idx.1 -
            s (x 2) t idx.1)
      else 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, transportOp_apply]
  by_cases hm : idx.2.1 = 0
  · obtain ⟨ℓ, m⟩ := idx; obtain rfl : m = ⟨0, by simp⟩ := Subtype.ext hm
    have hdt0 : deriv (fun τ ↦ slabLiftMoment N v x τ ⟨ℓ, ⟨0, by simp⟩⟩) t =
        Real.sqrt (2 * π) * deriv (fun τ ↦ v (x 2) τ ℓ) t := by
      have hfn : (fun τ ↦ slabLiftMoment N v x τ ⟨ℓ, ⟨0, by simp⟩⟩) =
          fun τ ↦ Real.sqrt (2 * π) * v (x 2) τ ℓ := by ext τ; simp [slabLiftMoment_apply]
      rw [hfn, deriv_const_mul _ (hdt ℓ)]
    have hadv0 : advectionOp N (fun y ↦ slabLiftMoment N v y t) x ⟨ℓ, ⟨0, by simp⟩⟩ =
        Real.sqrt (2 * π) * (slabFluxMatrix N *ᵥ deriv (fun ζ ↦ v ζ t) (x 2)) ℓ := by
      rw [advectionOp_slabLift hdz, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun jℓ _ ↦ ?_
      rw [← slabFluxMatrix_eq_fluxMatrix_two]; ring
    rw [hdt0, hadv0, scatteringMatrix_mulVec_slabLift, filterMatrix_mulVec_slabLift]
    simp only [slabLiftMoment_apply, ↓reduceIte]; ring
  · have hdt0 : deriv (fun τ ↦ slabLiftMoment N v x τ idx) t = 0 := by
      have hfn : (fun τ ↦ slabLiftMoment N v x τ idx) = fun _ ↦ 0 := by
        ext τ; simp [slabLiftMoment_apply, hm]
      rw [hfn, deriv_const]
    have hadv0 : advectionOp N (fun y ↦ slabLiftMoment N v y t) x idx = 0 := by
      rw [advectionOp_slabLift hdz]
      exact Finset.sum_eq_zero fun jℓ _ ↦ by
        rw [fluxMatrix_two_eq_zero_of_ne_order N (by simpa using hm), zero_mul]
    rw [hdt0, hadv0, scatteringMatrix_mulVec_slabLift, filterMatrix_mulVec_slabLift]
    simp only [slabLiftMoment_apply, hm, ↓reduceIte]; ring

/-- Exact 3-D to 1-D slab reduction for the $FP_N$ system (`NN_FPN.tex` Appendix B.1, Eq. (48)). -/
theorem satisfiesFPN_slabLiftMoment_iff (N : ℕ) (z_L z_R : ℝ) (σ_a σ_s : ℝ → ℝ)
    (g f : ℝ → ℝ) (σ_f : ℝ → ℝ → ℝ) (s v : ℝ → ℝ → (Fin (N + 1) → ℝ)) :
    SatisfiesFPN N (slabDomain z_L z_R) (fun x ↦ σ_a (x 2)) (fun x ↦ σ_s (x 2)) g f
        (fun x t ↦ σ_f (x 2) t) (slabLiftMoment N s) (slabLiftMoment N v) ↔
      SatisfiesSlabFPN N z_L z_R σ_a σ_s g f σ_f s v := by
  have hsq : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [satisfiesFPN_def, satisfiesSlabFPN_def]
  constructor
  · intro h z hz t ht
    rcases h (WithLp.toLp 2 ![0, 0, z]) (by simpa [slabDomain] using hz) t ht with ⟨hdt, hdx, hpde⟩
    have hdt' : ∀ ℓ : Fin (N + 1), DifferentiableAt ℝ (fun τ ↦ v z τ ℓ) t := by
      simpa [slabLift_point_eval] using differentiableAt_slabLift_time_iff.mp hdt
    have hdz' : DifferentiableAt ℝ (fun ζ ↦ v ζ t) z := by
      simpa [slabLift_point_eval] using differentiableAt_slabLift_space_iff.mp hdx
    refine ⟨hdt', hdz', ?_⟩; ext ℓ
    have hrow := slabLift_pde_row (σ_a := σ_a) (σ_s := σ_s) (g := g) (f := f) (σ_f := σ_f)
      (s := s) (v := v) (x := WithLp.toLp 2 ![0, 0, z]) (t := t)
      (by simpa [slabLift_point_eval] using hdt')
      (by simpa [slabLift_point_eval] using hdz') ⟨ℓ, ⟨0, by simp⟩⟩
    have hvec : (![0, 0, z] : Fin 3 → ℝ) 2 = z := rfl
    have hpde0 := congrFun hpde ⟨ℓ, ⟨0, by simp⟩⟩
    simp only [hvec, ↓reduceIte] at hrow
    simp only [hvec] at hpde0
    have hzero : Real.sqrt (2 * π) *
        (((fun ℓ ↦ deriv (fun τ ↦ v z τ ℓ) t) + slabFluxMatrix N *ᵥ deriv (fun ζ ↦ v ζ t) z +
            σ_a z • v z t + σ_s z • (slabScatteringMatrix N g *ᵥ v z t) +
            σ_f z t • (slabFilterMatrix N f *ᵥ v z t)) ℓ - s z t ℓ) = 0 := by
      rw [← hrow]; exact sub_eq_zero.mpr hpde0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hsq)
  · intro h x hx t ht
    obtain ⟨hdt, hdz, hpde⟩ := h (x 2) (mem_slabDomain_iff _ _ _ |>.mp hx) t ht
    refine ⟨differentiableAt_slabLift_time_iff.mpr hdt, differentiableAt_slabLift_space hdz, ?_⟩
    ext idx; apply sub_eq_zero.mp; rw [slabLift_pde_row hdt hdz idx]
    split_ifs with hm
    · rw [congrFun hpde idx.1, sub_self, mul_zero]
    · rfl

/-- Exact 3-D to 1-D slab reduction for the unfiltered $P_N$ system (`NN_FPN.tex` Appendix B.1). -/
theorem satisfiesPN_slabLiftMoment_iff (N : ℕ) (z_L z_R : ℝ) (σ_a σ_s : ℝ → ℝ)
    (g : ℝ → ℝ) (s v : ℝ → ℝ → (Fin (N + 1) → ℝ)) :
    SatisfiesPN N (slabDomain z_L z_R) (fun x ↦ σ_a (x 2)) (fun x ↦ σ_s (x 2)) g
        (slabLiftMoment N s) (slabLiftMoment N v) ↔
      SatisfiesSlabPN N z_L z_R σ_a σ_s g s v := by
  have heq := satisfiesFPN_slabLiftMoment_iff N z_L z_R σ_a σ_s g (fun _ ↦ 1) (fun _ _ ↦ 0) s v
  rw [satisfiesFPN_def, satisfiesSlabFPN_def] at heq
  rw [satisfiesPN_def, satisfiesSlabPN_def]
  simpa only [zero_smul, add_zero] using heq

end SlabReduction

/-! ### Appendix B.2: Polar reflection parity and 2-D planar reduction -/

section PlanarReduction

private def polarReflectRaw : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, -1]

private lemma polarReflectRaw_mem_orthogonalGroup :
    polarReflectRaw ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]; ext i j
  fin_cases i <;> fin_cases j <;> simp [polarReflectRaw]

/-- Orthogonal reflection matrix $\mathrm{diag}(1, 1, -1) \in \mathrm{O}(3)$ reversing
$\Omega^{(2)} = \mu$ while fixing $(\Omega^{(0)}, \Omega^{(1)})$ (`NN_FPN.tex` line 1735). -/
def polarReflectMatrix : Matrix.orthogonalGroup (Fin 3) ℝ :=
  ⟨polarReflectRaw, polarReflectRaw_mem_orthogonalGroup⟩

/-- Reflection equivalence $\bm{\Omega} = (\Omega^{(0)}, \Omega^{(1)}, \mu) \mapsto
(\Omega^{(0)}, \Omega^{(1)}, -\mu)$ on $\mathbb{S}^2$. -/
def polarReflect : Sphere2 ≃ Sphere2 :=
  orthSphere polarReflectMatrix

private lemma polarReflect_coord_eq (ω : Sphere2) :
    (polarReflect ω : Space3) 0 = (ω : Space3) 0 ∧
    (polarReflect ω : Space3) 1 = (ω : Space3) 1 ∧
    (polarReflect ω : Space3) 2 = -((ω : Space3) 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [polarReflect, coe_orthSphere, orthAct_coord, polarReflectMatrix,
    polarReflectRaw, Matrix.mulVec_diagonal]

@[simp, grind =] theorem polarReflect_coord_zero (ω : Sphere2) :
    (polarReflect ω : Space3) 0 = (ω : Space3) 0 := (polarReflect_coord_eq ω).1
@[simp, grind =] theorem polarReflect_coord_one (ω : Sphere2) :
    (polarReflect ω : Space3) 1 = (ω : Space3) 1 := (polarReflect_coord_eq ω).2.1
@[simp, grind =] theorem polarReflect_coord_two (ω : Sphere2) :
    (polarReflect ω : Space3) 2 = -((ω : Space3) 2) := (polarReflect_coord_eq ω).2.2

@[simp, grind =] theorem polarReflect_colatSpherePoint (θ φ : ℝ) :
    polarReflect (colatSpherePoint θ φ) = colatSpherePoint (π - θ) φ := by
  apply Subtype.ext; ext i
  fin_cases i <;> simp [coe_colatSpherePoint, Real.sin_pi_sub, Real.cos_pi_sub]

private lemma neg_one_pow_add_natAbs_eq_zpow (ℓ : ℕ) (m : ℤ) :
    (-1 : ℝ) ^ (ℓ + m.natAbs) = (-1 : ℝ) ^ ((ℓ : ℤ) + m) := by
  have hev : Even (((ℓ + m.natAbs : ℕ) : ℤ) - ((ℓ : ℤ) + m)) := by
    obtain ⟨k, hk⟩ : ∃ k : ℤ, (m.natAbs : ℤ) - m = 2 * k := by
      rcases le_or_gt 0 m with hm0 | hm0
      · exact ⟨0, by rw [Int.ofNat_natAbs_of_nonneg hm0]; omega⟩
      · exact ⟨-m, by rw [Int.ofNat_natAbs_of_nonpos hm0.le]; omega⟩
    exact ⟨k, by omega⟩
  obtain ⟨r, hr⟩ := hev
  rw [← zpow_natCast, show (((ℓ + m.natAbs : ℕ) : ℤ)) = ((ℓ : ℤ) + m) + 2 * r by omega,
    zpow_add₀ (by norm_num), zpow_mul]
  norm_num

/-- Parity of real spherical harmonics under polar reflection $\mu \mapsto -\mu$:
$r_\ell^m(\Omega^{(0)}, \Omega^{(1)}, -\mu) = (-1)^{\ell + m} r_\ell^m(\bm{\Omega})$
(`NN_FPN.tex`, Appendix B.2, line 1735). -/
theorem realSphereHarmonic_polarReflect {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ)) (ω : Sphere2) :
    realSphereHarmonic ℓ m (polarReflect ω) =
      (-1 : ℝ) ^ ((ℓ : ℤ) + m) * realSphereHarmonic ℓ m ω := by
  obtain ⟨θ, hθ, φ, _, rfl⟩ := exists_colatSpherePoint_eq ω
  have hθ' : π - θ ∈ Set.Icc (0 : ℝ) π := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  rw [polarReflect_colatSpherePoint, realSphereHarmonic_colatSpherePoint ℓ m hθ' φ,
    realSphereHarmonic_colatSpherePoint ℓ m hθ φ]
  have hneg := neg_one_pow_add_natAbs_eq_zpow ℓ m
  rcases lt_trichotomy m 0 with hlt | rfl | hgt
  · simp only [hlt, ↓reduceIte, realTesseralHarmonic_of_neg ℓ hlt, sphericalHarmonicIm_eq,
      Real.cos_pi_sub, Real.assocLegendre_neg, Int.natAbs_neg, hneg]; ring
  · simp only [lt_irrefl, ↓reduceIte, one_mul, realTesseralHarmonic_zero_right,
      sphericalHarmonicRe_zero_right, Real.cos_pi_sub, Polynomial.legendre_eval_neg]
    rw [show ((ℓ : ℤ) + 0) = (ℓ : ℤ) by omega, zpow_natCast]; ring
  · simp only [not_lt.mpr hgt.le, ↓reduceIte, one_mul, realTesseralHarmonic_of_pos ℓ hgt,
      sphericalHarmonicRe_eq, Real.cos_pi_sub, Real.assocLegendre_neg, hneg]; ring

/-- Whenever $\ell + m$ is odd, $r_\ell^m$ is odd under polar reflection $\mu \mapsto -\mu$
(`NN_FPN.tex`, Appendix B.2, line 1735). -/
theorem realSphereHarmonic_polarReflect_of_odd {ℓ : ℕ} {m : ℤ} (hm : |m| ≤ (ℓ : ℤ))
    (hodd : Odd ((ℓ : ℤ) + m)) (ω : Sphere2) :
    realSphereHarmonic ℓ m (polarReflect ω) = -realSphereHarmonic ℓ m ω := by
  rw [realSphereHarmonic_polarReflect hm ω]
  obtain ⟨k, hk⟩ := hodd
  rw [hk, zpow_add₀ (by norm_num), zpow_mul]; norm_num

/-- For any $\mu$-even integrable distribution $\psi(\bm{\Omega}) = \psi(\Omega^{(0)},
\Omega^{(1)}, -\mu)$, every moment $u_\ell^m$ with $\ell + m$ odd vanishes identically
(`NN_FPN.tex`, Appendix B.2, line 1735). -/
theorem momentVec_eq_zero_of_polarReflect_even {N : ℕ} {ψ : Sphere2 → ℝ}
    (heven : ∀ ω : Sphere2, ψ (polarReflect ω) = ψ ω)
    {idx : HarmonicIndex N} (hodd : Odd ((idx.1.1 : ℤ) + idx.2.1)) :
    momentVec N ψ idx = 0 := by
  have hm : |idx.2.1| ≤ (idx.1.1 : ℤ) := abs_le.mpr (Finset.mem_Icc.mp idx.2.2)
  have h1 : momentVec N ψ idx = -momentVec N ψ idx := by
    calc momentVec N ψ idx
        = ∫ ω : Sphere2, harmonicVec N ω idx * ψ ω ∂sphereSurfaceMeasure := by
            rw [momentVec_apply, angularIntegral_def]
      _ = ∫ ω : Sphere2,
            harmonicVec N (orthSphere polarReflectMatrix ω) idx *
              ψ (orthSphere polarReflectMatrix ω) ∂sphereSurfaceMeasure := by
            rw [← integral_orthSphere_eq polarReflectMatrix]
      _ = ∫ ω : Sphere2, -(harmonicVec N ω idx * ψ ω) ∂sphereSurfaceMeasure := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            simp only [harmonicVec_apply]
            change realSphereHarmonic idx.1.1 idx.2.1 (polarReflect ω) * ψ (polarReflect ω) =
              -(realSphereHarmonic idx.1.1 idx.2.1 ω * ψ ω)
            rw [realSphereHarmonic_polarReflect_of_odd hm hodd ω, heven ω]; ring
      _ = -momentVec N ψ idx := by
            rw [integral_neg, ← angularIntegral_def, ← momentVec_apply]
  linarith

/-- Parity-even harmonic index $(\ell, m)$ with $0 \le \ell \le N$, $-\ell \le m \le \ell$, and
$\mathrm{Even}(\ell + m)$, indexing the $n_2 = \frac{1}{2}(N + 1)(N + 2)$ active 2-D planar
moments (`NN_FPN.tex`, Appendix B.2, line 1745). -/
abbrev PlanarHarmonicIndex (N : ℕ) : Type :=
  { idx : HarmonicIndex N // Even ((idx.1.1 : ℤ) + idx.2.1) }

private lemma card_planar_harmonicOrder (ℓ : ℕ) :
    Fintype.card { m : HarmonicOrder ℓ // Even ((ℓ : ℤ) + m.1) } = ℓ + 1 := by
  let f : Fin (ℓ + 1) → { m : HarmonicOrder ℓ // Even ((ℓ : ℤ) + m.1) } := fun k ↦
    ⟨⟨2 * (k.1 : ℤ) - (ℓ : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩,
      ⟨(k.1 : ℤ), by ring⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h ↦ ?_, fun ⟨⟨m, hm⟩, hev⟩ ↦ ?_⟩
    · have := congrArg (fun x ↦ x.1.1) h
      ext; dsimp only [f] at this; omega
    · obtain ⟨k, hk⟩ := hev
      dsimp only at hk
      have hm' := Finset.mem_Icc.mp hm
      have hk_nn : 0 ≤ k := by omega
      have hk_lt : k.toNat < ℓ + 1 := by omega
      refine ⟨⟨k.toNat, hk_lt⟩, Subtype.ext (Subtype.ext ?_)⟩
      dsimp only [f]; omega
  rw [← Fintype.card_fin (ℓ + 1)]
  exact (Fintype.card_of_bijective hf_bij).symm

/-- Exact mode count formula $2 n_2 = (N + 1)(N + 2)$ for 2-D planar $P_N$ moments
(`NN_FPN.tex` line 1745). -/
theorem two_mul_card_planarHarmonicIndex (N : ℕ) :
    2 * Fintype.card (PlanarHarmonicIndex N) = (N + 1) * (N + 2) := by
  let e : PlanarHarmonicIndex N ≃
      Σ ℓ : Fin (N + 1), { m : HarmonicOrder ℓ.1 // Even ((ℓ.1 : ℤ) + m.1) } :=
    { toFun := fun ⟨⟨ℓ, m⟩, h⟩ ↦ ⟨ℓ, ⟨m, h⟩⟩
      invFun := fun ⟨ℓ, ⟨m, h⟩⟩ ↦ ⟨⟨ℓ, m⟩, h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp_rw [card_planar_harmonicOrder]
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      linarith

/-- Exact reduced dimension $n_2 = \frac{1}{2}(N + 1)(N + 2)$ of the 2-D planar $P_N$ moment vector
(`NN_FPN.tex`, Appendix B.2, line 1745). -/
theorem card_planarHarmonicIndex (N : ℕ) :
    Fintype.card (PlanarHarmonicIndex N) = (N + 1) * (N + 2) / 2 := by
  have h := two_mul_card_planarHarmonicIndex N
  omega

/-- Decoupling of horizontal flux matrices $\mathbf{A}^{(0)}$ and $\mathbf{A}^{(1)}$ across
polar-reflection parity: whenever $\ell + m$ and $\ell' + m'$ have opposite parity,
$\mathbf{A}_{(\ell, m), (\ell', m')}^{(k)} = 0$ for $k \in \{0, 1\}$ (`NN_FPN.tex` line 1745). -/
theorem fluxMatrix_eq_zero_of_planar_parity_mismatch (N : ℕ) (k : Fin 2) {i j : HarmonicIndex N}
    (h : Even ((i.1.1 : ℤ) + i.2.1) ↔ Odd ((j.1.1 : ℤ) + j.2.1)) :
    fluxMatrix N ⟨k.1, by omega⟩ i j = 0 := by
  have hm₁ : |i.2.1| ≤ (i.1.1 : ℤ) := abs_le.mpr (Finset.mem_Icc.mp i.2.2)
  have hm₂ : |j.2.1| ≤ (j.1.1 : ℤ) := abs_le.mpr (Finset.mem_Icc.mp j.2.2)
  have hk_coord : ∀ ω : Sphere2,
      (polarReflect ω : Space3) ⟨k.1, by omega⟩ = (ω : Space3) ⟨k.1, by omega⟩ := by
    intro ω
    fin_cases k
    · exact polarReflect_coord_zero ω
    · exact polarReflect_coord_one ω
  have hpow : (-1 : ℝ) ^ ((i.1.1 : ℤ) + i.2.1) * (-1 : ℝ) ^ ((j.1.1 : ℤ) + j.2.1) = -1 := by
    have hodd : Odd (((i.1.1 : ℤ) + i.2.1) + ((j.1.1 : ℤ) + j.2.1)) := by
      rcases Int.even_or_odd ((i.1.1 : ℤ) + i.2.1) with hi | hi
      · exact hi.add_odd (h.mp hi)
      · have hj : Even ((j.1.1 : ℤ) + j.2.1) := by
          rcases Int.even_or_odd ((j.1.1 : ℤ) + j.2.1) with hj | hj
          · exact hj
          · exact False.elim (Int.not_even_iff_odd.mpr hi (h.mpr hj))
        exact hi.add_even hj
    obtain ⟨r, hr⟩ := hodd
    rw [← zpow_add₀ (by norm_num), hr, zpow_add₀ (by norm_num), zpow_mul]
    norm_num
  have hneg : fluxMatrix N ⟨k.1, by omega⟩ i j = -fluxMatrix N ⟨k.1, by omega⟩ i j := by
    calc fluxMatrix N ⟨k.1, by omega⟩ i j
        = ∫ ω : Sphere2, ((ω : Space3) ⟨k.1, by omega⟩ * harmonicVec N ω i) *
            harmonicVec N ω j ∂sphereSurfaceMeasure := by
              rw [fluxMatrix_apply, angularIntegral_def]
      _ = ∫ ω : Sphere2,
            (((orthSphere polarReflectMatrix ω : Space3) ⟨k.1, by omega⟩ *
              harmonicVec N (orthSphere polarReflectMatrix ω) i) *
              harmonicVec N (orthSphere polarReflectMatrix ω) j) ∂sphereSurfaceMeasure := by
              rw [← integral_orthSphere_eq polarReflectMatrix]
      _ = ∫ ω : Sphere2,
            -(((ω : Space3) ⟨k.1, by omega⟩ * harmonicVec N ω i) * harmonicVec N ω j)
            ∂sphereSurfaceMeasure := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              simp only [harmonicVec_apply]
              change ((polarReflect ω : Space3) ⟨k.1, by omega⟩ *
                  realSphereHarmonic i.1.1 i.2.1 (polarReflect ω)) *
                  realSphereHarmonic j.1.1 j.2.1 (polarReflect ω) =
                -(((ω : Space3) ⟨k.1, by omega⟩ * realSphereHarmonic i.1.1 i.2.1 ω) *
                  realSphereHarmonic j.1.1 j.2.1 ω)
              rw [hk_coord ω, realSphereHarmonic_polarReflect hm₁ ω,
                realSphereHarmonic_polarReflect hm₂ ω]
              linear_combination (((ω : Space3) ⟨k.1, by omega⟩ *
                realSphereHarmonic i.1.1 i.2.1 ω) * realSphereHarmonic j.1.1 j.2.1 ω) * hpow
      _ = -fluxMatrix N ⟨k.1, by omega⟩ i j := by
            rw [integral_neg, ← angularIntegral_def, ← fluxMatrix_apply]
  linarith

/-! ### Appendix B.2: Reduced $n_2 \times n_2$ matrices and 2-D planar PDE reduction -/

/-- Reduced $n_2 \times n_2$ planar flux matrix $\tilde{\mathbf{A}}^{(m + 1)}$ for $m \in \{0, 1\}$,
obtained by restricting $\mathbf{A}^{(m)}$ to `PlanarHarmonicIndex N` (`NN_FPN.tex` line 1745). -/
def planarFluxMatrix (N : ℕ) (m : Fin 2) :
    Matrix (PlanarHarmonicIndex N) (PlanarHarmonicIndex N) ℝ :=
  Matrix.of fun i j ↦ fluxMatrix N ⟨m.1, by omega⟩ i.1 j.1

@[simp, grind =]
theorem planarFluxMatrix_apply (N : ℕ) (m : Fin 2) (i j : PlanarHarmonicIndex N) :
    planarFluxMatrix N m i j = fluxMatrix N ⟨m.1, by omega⟩ i.1 j.1 := by rfl

/-- Symmetry $\tilde{\mathbf{A}}^{(m)\top} = \tilde{\mathbf{A}}^{(m)}$ of the reduced planar flux
matrices. -/
theorem planarFluxMatrix_transpose (N : ℕ) (m : Fin 2) :
    (planarFluxMatrix N m)ᵀ = planarFluxMatrix N m := by
  ext i j
  rw [Matrix.transpose_apply, planarFluxMatrix_apply, planarFluxMatrix_apply,
    ← Matrix.transpose_apply (fluxMatrix N ⟨m.1, by omega⟩), fluxMatrix_transpose]

/-- Real Hermitian property of the reduced $n_2 \times n_2$ planar flux matrices (`NN_FPN.tex`
lines 1745 & 1755). -/
theorem isHermitian_planarFluxMatrix (N : ℕ) (m : Fin 2) :
    (planarFluxMatrix N m).IsHermitian := by
  simpa [Matrix.IsHermitian] using planarFluxMatrix_transpose N m

private lemma planar_diagonal_apply {N : ℕ} (d : HarmonicIndex N → ℝ)
    (i j : PlanarHarmonicIndex N) :
    Matrix.diagonal (fun idx : PlanarHarmonicIndex N ↦ d idx.1) i j =
      if i.1 = j.1 then d i.1 else 0 := by
  simp only [Matrix.diagonal_apply]; split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (congrArg Subtype.val h1))
  · exact False.elim (h1 (Subtype.ext h2))
  · rfl

/-- Reduced $n_2 \times n_2$ planar scattering matrix $\tilde{\mathbf{G}}$ (`NN_FPN.tex`
line 1745). -/
def planarScatteringMatrix (N : ℕ) (g : ℝ → ℝ) :
    Matrix (PlanarHarmonicIndex N) (PlanarHarmonicIndex N) ℝ :=
  Matrix.diagonal fun idx ↦ 1 - scatteringEigenvalue g idx.1.1.1

@[simp, grind =] theorem planarScatteringMatrix_apply (N : ℕ) (g : ℝ → ℝ)
    (i j : PlanarHarmonicIndex N) :
    planarScatteringMatrix N g i j = scatteringMatrix N g i.1 j.1 := by
  rw [planarScatteringMatrix, scatteringMatrix_apply]
  exact planar_diagonal_apply (fun idx : HarmonicIndex N ↦ 1 - scatteringEigenvalue g idx.1.1) i j

/-- Reduced $n_2 \times n_2$ planar filter matrix $\tilde{\mathbf{F}}$ (`NN_FPN.tex` line 1745). -/
def planarFilterMatrix (N : ℕ) (f : ℝ → ℝ) :
    Matrix (PlanarHarmonicIndex N) (PlanarHarmonicIndex N) ℝ :=
  Matrix.diagonal fun idx ↦ -Real.log (f ((idx.1.1.1 : ℝ) / ((N : ℝ) + 1)))

@[simp, grind =] theorem planarFilterMatrix_apply (N : ℕ) (f : ℝ → ℝ)
    (i j : PlanarHarmonicIndex N) :
    planarFilterMatrix N f i j = filterMatrix N f i.1 j.1 := by
  rw [planarFilterMatrix, filterMatrix_apply]
  exact planar_diagonal_apply
    (fun idx : HarmonicIndex N ↦ -Real.log (f ((idx.1.1 : ℝ) / ((N : ℝ) + 1)))) i j

/-- Planar 2-D cylindrical spatial domain $D \times \mathbb{R} \subset \mathbb{R}^3$
(`NN_FPN.tex` line 1735). -/
def planarDomain (D : Set (ℝ × ℝ)) : Set Space3 := { x : Space3 | (x 0, x 1) ∈ D }

@[simp, grind =] theorem mem_planarDomain_iff (D : Set (ℝ × ℝ)) (x : Space3) :
    x ∈ planarDomain D ↔ (x 0, x 1) ∈ D := by rfl

/-- Canonical lifting of a 2-D planar moment vector $\mathbf{v}(x, y, t) \in \mathbb{R}^{n_2}$ to a
3-D moment vector $\mathbf{u}(\bm{x}, t) \in \mathbb{R}^{(N+1)^2}$ by zero-padding all
$\mathrm{Odd}(\ell + m)$ components (`NN_FPN.tex` line 1745). -/
def planarLiftMoment (N : ℕ) (v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ))
    (x : Space3) (t : ℝ) (idx : HarmonicIndex N) : ℝ :=
  if h : Even ((idx.1.1 : ℤ) + idx.2.1) then v (x 0, x 1) t ⟨idx, h⟩ else 0

@[simp, grind =]
theorem planarLiftMoment_apply_even (N : ℕ) (v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ))
    (x : Space3) (t : ℝ) {idx : HarmonicIndex N} (h : Even ((idx.1.1 : ℤ) + idx.2.1)) :
    planarLiftMoment N v x t idx = v (x 0, x 1) t ⟨idx, h⟩ := by
  simp [planarLiftMoment, h]

@[simp, grind =]
theorem planarLiftMoment_apply_odd (N : ℕ) (v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ))
    (x : Space3) (t : ℝ) {idx : HarmonicIndex N} (h : ¬Even ((idx.1.1 : ℤ) + idx.2.1)) :
    planarLiftMoment N v x t idx = 0 := by
  simp [planarLiftMoment, h]

/-- Classical solution predicate for the reduced 2-D planar $P_N$ system on $D \subseteq
\mathbb{R}^2$ and $t > 0$ (`NN_FPN.tex` Eq. (51) with $\sigma_f = 0$). -/
def SatisfiesPlanarPN (N : ℕ) (D : Set (ℝ × ℝ)) (σ_a σ_s : (ℝ × ℝ) → ℝ) (g : ℝ → ℝ)
    (s v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) : Prop :=
  ∀ p ∈ D, ∀ t > (0 : ℝ),
    (∀ idx : PlanarHarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ v p τ idx) t) ∧
    DifferentiableAt ℝ (fun q ↦ v q t) p ∧
    (fun idx ↦ deriv (fun τ ↦ v p τ idx) t) +
      planarFluxMatrix N 0 *ᵥ fderiv ℝ (fun q ↦ v q t) p (1, 0) +
      planarFluxMatrix N 1 *ᵥ fderiv ℝ (fun q ↦ v q t) p (0, 1) +
      σ_a p • v p t + σ_s p • (planarScatteringMatrix N g *ᵥ v p t) = s p t

lemma satisfiesPlanarPN_def (N : ℕ) (D : Set (ℝ × ℝ)) (σ_a σ_s : (ℝ × ℝ) → ℝ) (g : ℝ → ℝ)
    (s v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) :
    SatisfiesPlanarPN N D σ_a σ_s g s v ↔
      ∀ p ∈ D, ∀ t > (0 : ℝ),
        (∀ idx : PlanarHarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ v p τ idx) t) ∧
        DifferentiableAt ℝ (fun q ↦ v q t) p ∧
        (fun idx ↦ deriv (fun τ ↦ v p τ idx) t) +
          planarFluxMatrix N 0 *ᵥ fderiv ℝ (fun q ↦ v q t) p (1, 0) +
          planarFluxMatrix N 1 *ᵥ fderiv ℝ (fun q ↦ v q t) p (0, 1) +
          σ_a p • v p t + σ_s p • (planarScatteringMatrix N g *ᵥ v p t) = s p t := by rfl

/-- Classical solution predicate for the reduced 2-D planar $FP_N$ system on
$D \subseteq \mathbb{R}^2$ and $t > 0$ (`NN_FPN.tex`, Appendix B.2, Eq. (51), lines 1736–1744). -/
def SatisfiesPlanarFPN (N : ℕ) (D : Set (ℝ × ℝ)) (σ_a σ_s : (ℝ × ℝ) → ℝ) (g f : ℝ → ℝ)
    (σ_f : (ℝ × ℝ) → ℝ → ℝ) (s v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) : Prop :=
  ∀ p ∈ D, ∀ t > (0 : ℝ),
    (∀ idx : PlanarHarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ v p τ idx) t) ∧
    DifferentiableAt ℝ (fun q ↦ v q t) p ∧
    (fun idx ↦ deriv (fun τ ↦ v p τ idx) t) +
      planarFluxMatrix N 0 *ᵥ fderiv ℝ (fun q ↦ v q t) p (1, 0) +
      planarFluxMatrix N 1 *ᵥ fderiv ℝ (fun q ↦ v q t) p (0, 1) +
      σ_a p • v p t + σ_s p • (planarScatteringMatrix N g *ᵥ v p t) +
      σ_f p t • (planarFilterMatrix N f *ᵥ v p t) = s p t

lemma satisfiesPlanarFPN_def (N : ℕ) (D : Set (ℝ × ℝ)) (σ_a σ_s : (ℝ × ℝ) → ℝ) (g f : ℝ → ℝ)
    (σ_f : (ℝ × ℝ) → ℝ → ℝ) (s v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) :
    SatisfiesPlanarFPN N D σ_a σ_s g f σ_f s v ↔
      ∀ p ∈ D, ∀ t > (0 : ℝ),
        (∀ idx : PlanarHarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ v p τ idx) t) ∧
        DifferentiableAt ℝ (fun q ↦ v q t) p ∧
        (fun idx ↦ deriv (fun τ ↦ v p τ idx) t) +
          planarFluxMatrix N 0 *ᵥ fderiv ℝ (fun q ↦ v q t) p (1, 0) +
          planarFluxMatrix N 1 *ᵥ fderiv ℝ (fun q ↦ v q t) p (0, 1) +
          σ_a p • v p t + σ_s p • (planarScatteringMatrix N g *ᵥ v p t) +
          σ_f p t • (planarFilterMatrix N f *ᵥ v p t) = s p t := by rfl

private def planarProjCLM : Space3 →L[ℝ] (ℝ × ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).prod (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3))

private lemma planarProjCLM_apply (y : Space3) : planarProjCLM y = (y 0, y 1) := rfl

private lemma planarProjCLM_single (m : Fin 3) :
    planarProjCLM (EuclideanSpace.single m (1 : ℝ)) =
      match m with | 0 => (1, 0) | 1 => (0, 1) | 2 => (0, 0) := by
  ext <;> fin_cases m <;> simp [planarProjCLM_apply]

private lemma differentiableAt_planarLift_space {N : ℕ}
    {v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)} {t : ℝ} {x : Space3}
    (hw : DifferentiableAt ℝ (fun q ↦ v q t) (x 0, x 1)) :
    DifferentiableAt ℝ (fun y : Space3 ↦ planarLiftMoment N v y t) x := by
  rw [differentiableAt_pi]; intro idx
  by_cases h : Even ((idx.1.1 : ℤ) + idx.2.1)
  · have hfn : (fun y : Space3 ↦ planarLiftMoment N v y t idx) =
        (fun q : ℝ × ℝ ↦ v q t ⟨idx, h⟩) ∘ planarProjCLM := by
      ext y; simp [planarLiftMoment_apply_even, h, planarProjCLM_apply]
    rw [hfn]; exact (differentiableAt_pi.mp hw ⟨idx, h⟩).comp x planarProjCLM.differentiableAt
  · have hfn : (fun y : Space3 ↦ planarLiftMoment N v y t idx) = fun _ ↦ 0 := by
      ext y; simp [planarLiftMoment_apply_odd, h]
    rw [hfn]; exact differentiableAt_const _

private lemma differentiableAt_planarLift_time_iff {N : ℕ}
    {v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)} {x : Space3} {t : ℝ} :
    (∀ idx : HarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ planarLiftMoment N v x τ idx) t) ↔
      (∀ idx : PlanarHarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ v (x 0, x 1) τ idx) t) := by
  constructor
  · intro h ⟨idx, hev⟩
    have hfn : (fun τ ↦ v (x 0, x 1) τ ⟨idx, hev⟩) = fun τ ↦ planarLiftMoment N v x τ idx := by
      ext τ; simp [planarLiftMoment_apply_even, hev]
    rw [hfn]; exact h idx
  · intro h idx
    by_cases hev : Even ((idx.1.1 : ℤ) + idx.2.1)
    · have hfn : (fun τ ↦ planarLiftMoment N v x τ idx) = fun τ ↦ v (x 0, x 1) τ ⟨idx, hev⟩ := by
        ext τ; simp [planarLiftMoment_apply_even, hev]
      rw [hfn]; exact h ⟨idx, hev⟩
    · have hfn : (fun τ ↦ planarLiftMoment N v x τ idx) = fun _ ↦ 0 := by
        ext τ; simp [planarLiftMoment_apply_odd, hev]
      rw [hfn]; exact differentiableAt_const _

private lemma differentiableAt_planarLift_space_iff {N : ℕ}
    {v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)} {t : ℝ} {x : Space3} :
    DifferentiableAt ℝ (fun y : Space3 ↦ planarLiftMoment N v y t) x ↔
      DifferentiableAt ℝ (fun q ↦ v q t) (x 0, x 1) := by
  constructor
  · intro h; rw [differentiableAt_pi] at h ⊢; intro ⟨idx, hev⟩
    let slice : (ℝ × ℝ) → Space3 := fun q ↦
      (q.1 - x 0) • (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) +
        (q.2 - x 1) • (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) + x
    have hslice_at : slice (x 0, x 1) = x := by simp [slice]
    have hslice_diff : DifferentiableAt ℝ slice (x 0, x 1) :=
      ((((differentiableAt_fst.sub_const (x 0)).smul_const _).add
        ((differentiableAt_snd.sub_const (x 1)).smul_const _))).add_const x
    have hx_diff : DifferentiableAt ℝ (fun y : Space3 ↦ planarLiftMoment N v y t idx)
        (slice (x 0, x 1)) := by
      simpa only [hslice_at] using h idx
    have hcomp := hx_diff.comp (x 0, x 1) hslice_diff
    have hproj : ∀ q : ℝ × ℝ, (slice q 0, slice q 1) = q := fun q ↦ by ext <;> simp [slice]
    have hfun : (fun q : ℝ × ℝ ↦ planarLiftMoment N v (slice q) t idx) =
        fun q ↦ v q t ⟨idx, hev⟩ := by
      ext q; simp [planarLiftMoment_apply_even, hev, hproj q]
    change DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ planarLiftMoment N v (slice q) t idx) (x 0, x 1)
      at hcomp
    rwa [hfun] at hcomp
  · exact differentiableAt_planarLift_space

private lemma spatialPartial_planarLift {N : ℕ}
    {v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)} {t : ℝ} {x : Space3}
    (hw : DifferentiableAt ℝ (fun q ↦ v q t) (x 0, x 1)) (m : Fin 3) (idx : HarmonicIndex N) :
    spatialPartial m (fun y : Space3 ↦ planarLiftMoment N v y t) x idx =
      if h : Even ((idx.1.1 : ℤ) + idx.2.1) then
        match m with
        | 0 => fderiv ℝ (fun q ↦ v q t) (x 0, x 1) (1, 0) ⟨idx, h⟩
        | 1 => fderiv ℝ (fun q ↦ v q t) (x 0, x 1) (0, 1) ⟨idx, h⟩
        | 2 => 0
      else 0 := by
  rw [spatialPartial_apply]
  have hf := differentiableAt_planarLift_space (N := N) (t := t) (x := x) hw
  rw [fderiv_pi (differentiableAt_pi.mp hf), ContinuousLinearMap.pi_apply]
  by_cases h : Even ((idx.1.1 : ℤ) + idx.2.1)
  · have hfn : (fun y : Space3 ↦ planarLiftMoment N v y t idx) =
        (fun q : ℝ × ℝ ↦ v q t ⟨idx, h⟩) ∘ planarProjCLM := by
      ext y; simp [planarLiftMoment_apply_even, h, planarProjCLM_apply]
    have hcomp := ((differentiableAt_pi.mp hw ⟨idx, h⟩).hasFDerivAt.comp x
      planarProjCLM.hasFDerivAt).fderiv
    rw [hfn, hcomp, ContinuousLinearMap.comp_apply, planarProjCLM_single]
    have hw_pi : fderiv ℝ (fun q ↦ v q t) (x 0, x 1) =
        ContinuousLinearMap.pi fun j : PlanarHarmonicIndex N ↦
          fderiv ℝ (fun q : ℝ × ℝ ↦ v q t j) (x 0, x 1) := fderiv_pi (differentiableAt_pi.mp hw)
    have hcomp_val (dir : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ ↦ v q t ⟨idx, h⟩) (x 0, x 1) dir =
        fderiv ℝ (fun q ↦ v q t) (x 0, x 1) dir ⟨idx, h⟩ := by
      rw [hw_pi, ContinuousLinearMap.pi_apply]
    fin_cases m
    · simp [h, hcomp_val]
    · simp [h, hcomp_val]
    · rw [show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl, ContinuousLinearMap.map_zero]
      simp [h]
  · have hfn : (fun y : Space3 ↦ planarLiftMoment N v y t idx) = fun _ ↦ 0 := by
      ext y; simp [planarLiftMoment_apply_odd, h]
    rw [hfn]; simp [h]

private lemma sum_planar_subtype {N : ℕ}
    (g : ∀ j : HarmonicIndex N, Even ((j.1.1 : ℤ) + j.2.1) → ℝ) :
    (∑ j : HarmonicIndex N, if hj : Even ((j.1.1 : ℤ) + j.2.1) then g j hj else 0) =
      ∑ j : PlanarHarmonicIndex N, g j.1 j.2 := by
  let p := fun j : HarmonicIndex N ↦ Even ((j.1.1 : ℤ) + j.2.1)
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (HarmonicIndex N))) p (fun j ↦ if hj : p j then g j hj else 0)
  have hodd : ∑ j ∈ Finset.univ.filter (fun j : HarmonicIndex N ↦ ¬p j),
      (if hj : p j then g j hj else 0) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  rw [← hsplit, hodd, add_zero]
  refine Finset.sum_bij (fun j hj ↦ (⟨j, (Finset.mem_filter.mp hj).2⟩ : PlanarHarmonicIndex N))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h)
    (fun j _ ↦ ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Subtype.ext rfl⟩)
    (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])

private lemma spatialPartial_planarLift_two_mulVec_zero {N : ℕ}
    {v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)} {t : ℝ} {x : Space3}
    (hw : DifferentiableAt ℝ (fun q ↦ v q t) (x 0, x 1)) (idx : HarmonicIndex N) :
    (fluxMatrix N 2 *ᵥ spatialPartial 2 (fun y : Space3 ↦ planarLiftMoment N v y t) x) idx = 0 := by
  rw [Matrix.mulVec]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [spatialPartial_planarLift hw 2 j]; split_ifs <;> simp

private lemma advectionOp_planarLift_even {N : ℕ}
    {v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)} {t : ℝ} {x : Space3}
    (hw : DifferentiableAt ℝ (fun q ↦ v q t) (x 0, x 1)) {idx : HarmonicIndex N}
    (hidx : Even ((idx.1.1 : ℤ) + idx.2.1)) :
    advectionOp N (fun y : Space3 ↦ planarLiftMoment N v y t) x idx =
      (planarFluxMatrix N 0 *ᵥ fderiv ℝ (fun q ↦ v q t) (x 0, x 1) (1, 0)) ⟨idx, hidx⟩ +
        (planarFluxMatrix N 1 *ᵥ fderiv ℝ (fun q ↦ v q t) (x 0, x 1) (0, 1)) ⟨idx, hidx⟩ := by
  rw [advectionOp_apply, Finset.sum_apply, Fin.sum_univ_three]
  have hcol (m : Fin 2) (vdir : ℝ × ℝ) (hv : ∀ j : HarmonicIndex N,
      spatialPartial ⟨m.1, by omega⟩ (fun y : Space3 ↦ planarLiftMoment N v y t) x j =
      if hj : Even ((j.1.1 : ℤ) + j.2.1) then fderiv ℝ (fun q ↦ v q t) (x 0, x 1) vdir ⟨j, hj⟩
      else 0) :
      (fluxMatrix N ⟨m.1, by omega⟩ *ᵥ
        spatialPartial ⟨m.1, by omega⟩ (fun y : Space3 ↦ planarLiftMoment N v y t) x) idx =
      (planarFluxMatrix N m *ᵥ fderiv ℝ (fun q ↦ v q t) (x 0, x 1) vdir) ⟨idx, hidx⟩ := by
    rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
    change (∑ j : HarmonicIndex N, fluxMatrix N ⟨m.1, by omega⟩ idx j *
        spatialPartial ⟨m.1, by omega⟩ (fun y : Space3 ↦ planarLiftMoment N v y t) x j) =
      ∑ j : PlanarHarmonicIndex N, planarFluxMatrix N m ⟨idx, hidx⟩ j *
        fderiv ℝ (fun q ↦ v q t) (x 0, x 1) vdir j
    have hterm : ∀ j : HarmonicIndex N,
        fluxMatrix N ⟨m.1, by omega⟩ idx j *
          spatialPartial ⟨m.1, by omega⟩ (fun y : Space3 ↦ planarLiftMoment N v y t) x j =
        if hj : Even ((j.1.1 : ℤ) + j.2.1) then
          fluxMatrix N ⟨m.1, by omega⟩ idx j * fderiv ℝ (fun q ↦ v q t) (x 0, x 1) vdir ⟨j, hj⟩
        else 0 := by
      intro j; rw [hv j]; split_ifs <;> simp
    simp_rw [hterm]
    rw [sum_planar_subtype (fun j hj ↦
      fluxMatrix N ⟨m.1, by omega⟩ idx j * fderiv ℝ (fun q ↦ v q t) (x 0, x 1) vdir ⟨j, hj⟩)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [planarFluxMatrix_apply]
  have hc0 : (fluxMatrix N 0 *ᵥ spatialPartial 0 (fun y : Space3 ↦ planarLiftMoment N v y t) x)
      idx = (planarFluxMatrix N 0 *ᵥ fderiv ℝ (fun q ↦ v q t) (x 0, x 1) (1, 0)) ⟨idx, hidx⟩ :=
    hcol 0 (1, 0) fun j ↦ spatialPartial_planarLift hw 0 j
  have hc1 : (fluxMatrix N 1 *ᵥ spatialPartial 1 (fun y : Space3 ↦ planarLiftMoment N v y t) x)
      idx = (planarFluxMatrix N 1 *ᵥ fderiv ℝ (fun q ↦ v q t) (x 0, x 1) (0, 1)) ⟨idx, hidx⟩ :=
    hcol 1 (0, 1) fun j ↦ spatialPartial_planarLift hw 1 j
  rw [hc0, hc1, spatialPartial_planarLift_two_mulVec_zero hw idx, add_zero]

private lemma advectionOp_planarLift_odd {N : ℕ}
    {v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)} {t : ℝ} {x : Space3}
    (hw : DifferentiableAt ℝ (fun q ↦ v q t) (x 0, x 1)) {idx : HarmonicIndex N}
    (hidx : ¬Even ((idx.1.1 : ℤ) + idx.2.1)) :
    advectionOp N (fun y : Space3 ↦ planarLiftMoment N v y t) x idx = 0 := by
  rw [advectionOp_apply, Finset.sum_apply, Fin.sum_univ_three]
  have hcol (m : Fin 2) :
      (fluxMatrix N ⟨m.1, by omega⟩ *ᵥ
        spatialPartial ⟨m.1, by omega⟩ (fun y : Space3 ↦ planarLiftMoment N v y t) x) idx = 0 := by
    rw [Matrix.mulVec, dotProduct]; refine Finset.sum_eq_zero fun j _ ↦ ?_
    change fluxMatrix N ⟨m.1, by omega⟩ idx j *
        spatialPartial ⟨m.1, by omega⟩ (fun y : Space3 ↦ planarLiftMoment N v y t) x j = 0
    by_cases hj : Even ((j.1.1 : ℤ) + j.2.1)
    · have hpair : Even ((j.1.1 : ℤ) + j.2.1) ↔ Odd ((idx.1.1 : ℤ) + idx.2.1) :=
        ⟨fun _ ↦ Int.not_even_iff_odd.mp hidx, fun _ ↦ hj⟩
      have hsymm : fluxMatrix N ⟨m.1, by omega⟩ idx j = fluxMatrix N ⟨m.1, by omega⟩ j idx := by
        rw [← Matrix.transpose_apply (fluxMatrix N ⟨m.1, by omega⟩), fluxMatrix_transpose]
      rw [hsymm, fluxMatrix_eq_zero_of_planar_parity_mismatch N m hpair, zero_mul]
    · rw [spatialPartial_planarLift hw ⟨m.1, by omega⟩ j]; simp [hj]
  have hc0 : (fluxMatrix N 0 *ᵥ spatialPartial 0 (fun y : Space3 ↦ planarLiftMoment N v y t) x)
      idx = 0 := by simpa using hcol 0
  have hc1 : (fluxMatrix N 1 *ᵥ spatialPartial 1 (fun y : Space3 ↦ planarLiftMoment N v y t) x)
      idx = 0 := by simpa using hcol 1
  rw [hc0, hc1, spatialPartial_planarLift_two_mulVec_zero hw idx, add_zero, add_zero]

private lemma planarLift_point_eval (p : ℝ × ℝ) :
    ((WithLp.toLp 2 ![p.1, p.2, 0] : Space3) 0, (WithLp.toLp 2 ![p.1, p.2, 0] : Space3) 1) =
      p := by ext <;> simp

private lemma planar_diag_mulVec {N : ℕ}
    (M3 : Matrix (HarmonicIndex N) (HarmonicIndex N) ℝ)
    (M2 : Matrix (PlanarHarmonicIndex N) (PlanarHarmonicIndex N) ℝ)
    (d3 : HarmonicIndex N → ℝ) (d2 : PlanarHarmonicIndex N → ℝ)
    (hM3 : M3 = Matrix.diagonal d3) (hM2 : M2 = Matrix.diagonal d2)
    (hd : ∀ j : PlanarHarmonicIndex N, d3 j.1 = d2 j)
    (v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) (x : Space3) (t : ℝ) (idx : HarmonicIndex N) :
    (M3 *ᵥ planarLiftMoment N v x t) idx =
      if h : Even ((idx.1.1 : ℤ) + idx.2.1) then (M2 *ᵥ v (x 0, x 1) t) ⟨idx, h⟩ else 0 := by
  rw [hM3, hM2, Matrix.mulVec_diagonal]
  by_cases h : Even ((idx.1.1 : ℤ) + idx.2.1)
  · simp [h, Matrix.mulVec_diagonal, planarLiftMoment_apply_even, hd ⟨idx, h⟩]
  · simp [h, planarLiftMoment_apply_odd]

private lemma scatteringMatrix_mulVec_planarLift (N : ℕ) (g : ℝ → ℝ)
    (v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) (x : Space3) (t : ℝ) (idx : HarmonicIndex N) :
    (scatteringMatrix N g *ᵥ planarLiftMoment N v x t) idx =
      if h : Even ((idx.1.1 : ℤ) + idx.2.1) then
        (planarScatteringMatrix N g *ᵥ v (x 0, x 1) t) ⟨idx, h⟩
      else 0 := by
  refine planar_diag_mulVec (scatteringMatrix N g) (planarScatteringMatrix N g)
    (fun j ↦ 1 - scatteringEigenvalue g j.1.1)
    (fun j ↦ 1 - scatteringEigenvalue g j.1.1.1) ?_ rfl (fun _ ↦ rfl) v x t idx
  ext i j; simp [scatteringMatrix_apply, Matrix.diagonal_apply]

private lemma filterMatrix_mulVec_planarLift (N : ℕ) (f : ℝ → ℝ)
    (v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) (x : Space3) (t : ℝ) (idx : HarmonicIndex N) :
    (filterMatrix N f *ᵥ planarLiftMoment N v x t) idx =
      if h : Even ((idx.1.1 : ℤ) + idx.2.1) then
        (planarFilterMatrix N f *ᵥ v (x 0, x 1) t) ⟨idx, h⟩
      else 0 := by
  refine planar_diag_mulVec (filterMatrix N f) (planarFilterMatrix N f)
    (fun j ↦ -Real.log (f ((j.1.1 : ℝ) / ((N : ℝ) + 1))))
    (fun j ↦ -Real.log (f ((j.1.1.1 : ℝ) / ((N : ℝ) + 1)))) ?_ rfl (fun _ ↦ rfl) v x t idx
  ext i j; simp [filterMatrix_apply, Matrix.diagonal_apply]

private lemma planarLift_pde_row {N : ℕ} {σ_a σ_s : (ℝ × ℝ) → ℝ} {g f : ℝ → ℝ}
    {σ_f : (ℝ × ℝ) → ℝ → ℝ} {s v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)}
    {x : Space3} {t : ℝ}
    (hdp : DifferentiableAt ℝ (fun q ↦ v q t) (x 0, x 1)) (idx : HarmonicIndex N) :
    ((fun j ↦ deriv (fun τ ↦ planarLiftMoment N v x τ j) t) +
        transportOp N (fun y ↦ σ_a (y 0, y 1)) (fun y ↦ σ_s (y 0, y 1)) g
          (fun y ↦ planarLiftMoment N v y t) x +
        σ_f (x 0, x 1) t • (filterMatrix N f *ᵥ planarLiftMoment N v x t)) idx -
      planarLiftMoment N s x t idx =
      if hev : Even ((idx.1.1 : ℤ) + idx.2.1) then
        ((fun j ↦ deriv (fun τ ↦ v (x 0, x 1) τ j) t) +
            planarFluxMatrix N 0 *ᵥ fderiv ℝ (fun q ↦ v q t) (x 0, x 1) (1, 0) +
            planarFluxMatrix N 1 *ᵥ fderiv ℝ (fun q ↦ v q t) (x 0, x 1) (0, 1) +
            σ_a (x 0, x 1) • v (x 0, x 1) t +
            σ_s (x 0, x 1) • (planarScatteringMatrix N g *ᵥ v (x 0, x 1) t) +
            σ_f (x 0, x 1) t • (planarFilterMatrix N f *ᵥ v (x 0, x 1) t)) ⟨idx, hev⟩ -
          s (x 0, x 1) t ⟨idx, hev⟩
      else 0 := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, transportOp_apply]
  by_cases hev : Even ((idx.1.1 : ℤ) + idx.2.1)
  · have hdt0 : deriv (fun τ ↦ planarLiftMoment N v x τ idx) t =
        deriv (fun τ ↦ v (x 0, x 1) τ ⟨idx, hev⟩) t := by
      have hfn : (fun τ ↦ planarLiftMoment N v x τ idx) =
          fun τ ↦ v (x 0, x 1) τ ⟨idx, hev⟩ := by ext τ; simp [planarLiftMoment_apply_even, hev]
      rw [hfn]
    rw [hdt0, advectionOp_planarLift_even hdp hev, scatteringMatrix_mulVec_planarLift,
      filterMatrix_mulVec_planarLift, planarLiftMoment_apply_even _ _ _ _ hev,
      planarLiftMoment_apply_even _ _ _ _ hev]
    simp only [hev, ↓reduceDIte]; ring
  · have hdt0 : deriv (fun τ ↦ planarLiftMoment N v x τ idx) t = 0 := by
      have hfn : (fun τ ↦ planarLiftMoment N v x τ idx) = fun _ ↦ 0 := by
        ext τ; simp [planarLiftMoment_apply_odd, hev]
      rw [hfn, deriv_const]
    rw [hdt0, advectionOp_planarLift_odd hdp hev, scatteringMatrix_mulVec_planarLift,
      filterMatrix_mulVec_planarLift, planarLiftMoment_apply_odd _ _ _ _ hev,
      planarLiftMoment_apply_odd _ _ _ _ hev]
    simp only [hev, ↓reduceDIte]; ring

/-- Exact 3-D to 2-D planar reduction for the $FP_N$ system (`NN_FPN.tex` Appendix B.2,
Eq. (51), lines 1736–1745). -/
theorem satisfiesFPN_planarLiftMoment_iff (N : ℕ) (D : Set (ℝ × ℝ)) (σ_a σ_s : (ℝ × ℝ) → ℝ)
    (g f : ℝ → ℝ) (σ_f : (ℝ × ℝ) → ℝ → ℝ)
    (s v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) :
    SatisfiesFPN N (planarDomain D) (fun x ↦ σ_a (x 0, x 1)) (fun x ↦ σ_s (x 0, x 1)) g f
        (fun x t ↦ σ_f (x 0, x 1) t) (planarLiftMoment N s) (planarLiftMoment N v) ↔
      SatisfiesPlanarFPN N D σ_a σ_s g f σ_f s v := by
  rw [satisfiesFPN_def, satisfiesPlanarFPN_def]
  constructor
  · intro h p hp t ht
    rcases h (WithLp.toLp 2 ![p.1, p.2, 0]) (by simpa [planarDomain] using hp) t ht with
      ⟨hdt, hdx, hpde⟩
    have hdt' : ∀ idx : PlanarHarmonicIndex N, DifferentiableAt ℝ (fun τ ↦ v p τ idx) t := by
      simpa [planarLift_point_eval] using differentiableAt_planarLift_time_iff.mp hdt
    have hdp' : DifferentiableAt ℝ (fun q ↦ v q t) p := by
      simpa [planarLift_point_eval] using differentiableAt_planarLift_space_iff.mp hdx
    refine ⟨hdt', hdp', ?_⟩; ext ⟨idx, hev⟩
    have hrow := planarLift_pde_row (σ_a := σ_a) (σ_s := σ_s) (g := g) (f := f) (σ_f := σ_f)
      (s := s) (v := v) (x := WithLp.toLp 2 ![p.1, p.2, 0]) (t := t)
      (by simpa [planarLift_point_eval] using hdp') idx
    have hvec : ((![p.1, p.2, 0] : Fin 3 → ℝ) 0, (![p.1, p.2, 0] : Fin 3 → ℝ) 1) = p := by
      ext <;> rfl
    have hpde0 := congrFun hpde idx
    simp only [hvec, hev, ↓reduceDIte] at hrow
    simp only [hvec] at hpde0
    exact sub_eq_zero.mp (by rw [← hrow]; exact sub_eq_zero.mpr hpde0)
  · intro h x hx t ht
    obtain ⟨hdt, hdp, hpde⟩ := h (x 0, x 1) (mem_planarDomain_iff _ _ |>.mp hx) t ht
    refine ⟨differentiableAt_planarLift_time_iff.mpr hdt, differentiableAt_planarLift_space hdp, ?_⟩
    ext idx; apply sub_eq_zero.mp; rw [planarLift_pde_row hdp idx]
    split_ifs with hev
    · exact sub_eq_zero.mpr (congrFun hpde ⟨idx, hev⟩)
    · rfl

/-- Exact 3-D to 2-D planar reduction for the unfiltered $P_N$ system (`NN_FPN.tex`
Appendix B.2). -/
theorem satisfiesPN_planarLiftMoment_iff (N : ℕ) (D : Set (ℝ × ℝ)) (σ_a σ_s : (ℝ × ℝ) → ℝ)
    (g : ℝ → ℝ) (s v : (ℝ × ℝ) → ℝ → (PlanarHarmonicIndex N → ℝ)) :
    SatisfiesPN N (planarDomain D) (fun x ↦ σ_a (x 0, x 1)) (fun x ↦ σ_s (x 0, x 1)) g
        (planarLiftMoment N s) (planarLiftMoment N v) ↔
      SatisfiesPlanarPN N D σ_a σ_s g s v := by
  have heq := satisfiesFPN_planarLiftMoment_iff N D σ_a σ_s g (fun _ ↦ 1) (fun _ _ ↦ 0) s v
  rw [satisfiesFPN_def, satisfiesPlanarFPN_def] at heq
  rw [satisfiesPN_def, satisfiesPlanarPN_def]
  simpa only [zero_smul, add_zero] using heq

/-- Concrete instantiation of the 2-D MUSCL finite-volume + Heun RK2 step `fvHeunStep` on the
$n_2$-dimensional reduced planar harmonic matrices $\tilde{\mathbf{A}}^{(1)},
\tilde{\mathbf{A}}^{(2)}, \tilde{\mathbf{G}}, \tilde{\mathbf{F}}$ (`NN_FPN.tex`, Appendices B.2
and B.3). -/
def fvHeunStepPlanar {W : Type*} (G : RectGrid2D) (N : ℕ) (g f : ℝ → ℝ)
    (σ_a σ_s : Fin G.N_x → Fin G.N_y → ℝ)
    (filterAnsatz :
      Matrix (PlanarHarmonicIndex N) (Fin 3) ℝ → (PlanarHarmonicIndex N → ℝ) → W → ℝ)
    (dt : ℝ) (sSeq : ℕ → Fin G.N_x → Fin G.N_y → PlanarHarmonicIndex N → ℝ)
    (k : ℕ) (v_k : Fin G.N_x → Fin G.N_y → PlanarHarmonicIndex N → ℝ) (w : W) :
    Fin G.N_x → Fin G.N_y → PlanarHarmonicIndex N → ℝ :=
  fvHeunStep G
    (planarFluxMatrix N 0) (isHermitian_planarFluxMatrix N 0)
    (planarFluxMatrix N 1) (isHermitian_planarFluxMatrix N 1)
    (planarScatteringMatrix N g) (planarFilterMatrix N f)
    σ_a σ_s filterAnsatz dt sSeq k v_k w

end PlanarReduction

end Papers.arxiv_2510_05452
