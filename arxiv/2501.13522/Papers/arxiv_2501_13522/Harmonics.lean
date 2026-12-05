module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Grebík, Christian Ikenmeyer,
   and Oleg Pikhurko, "Fractional divisibility of spheres with partially generic sets of
   rotations", arXiv:2501.13522v2, https://arxiv.org/abs/2501.13522v2 (also published in
   Fundamenta Mathematicae, 2026, https://doi.org/10.4064/fm250401-28-4). Original paper
   copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement
   by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.MvPolynomial.CircleZonal
public import PaperLib.Analysis.MvPolynomial.ZonalHarmonicGeneral
public import Papers.arxiv_2501_13522.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import TauCeti.RingTheory.MvPolynomial.Harmonic.Orthogonal

/-!
# Spherical Harmonics and Gegenbauer Polynomials on $\mathbb{S}^{d-1}$

This module formalizes the spherical-harmonics preliminaries of Section 2 of Grebík, Ikenmeyer,
and Pikhurko (`arXiv:2501.13522v2`):
1. The pushforward of the spherical measure $\mu$ under inner products and coordinate projections
   has density $\rho(t) = \sigma_{d-1}(1 - t^2)^{(d-3)/2}$ on $(-1, 1)$.
2. The normalized Gegenbauer polynomials $P_n$ (Chebyshev $T_n$ for $d = 2$ and normalized
   ultraspherical polynomials for $d \ge 3$) satisfy $\deg P_n = n$, $P_n(1) = 1$, and
   $L^2([-1, 1], \rho(t)\,dt)$-orthogonality, and are uniquely determined by Gram–Schmidt
   orthogonalization together with the normalization $P_n(1) = 1$.
3. The degree-$n$ spherical harmonic spaces $\mathcal{H}_n \subseteq L^2(\mathbb{S}^{d-1}, \mu)$
   and zonal functions $P_n^{\mathbf{v}}(\mathbf{x}) = P_n(\langle \mathbf{v}, \mathbf{x} \rangle)$
   satisfy the unified zonal identity $Z_n(\mathbf{v}, \cdot) = N_n P_n^{\mathbf{v}}$ and all six
   parts (i)–(vi) of Lemma 2.1: $\mathrm{SO}(d)$-invariance, $\dim \mathcal{H}_n =
   N_n$, $P_n^{\mathbf{v}} \in \mathcal{H}_n$, existence of a basis $\{P_n^{\mathbf{v}_i}\}$,
   the $L^2(\mu)$-inner product $\langle P_n^{\mathbf{u}}, P_n^{\mathbf{v}} \rangle =
   \frac{\sigma_d}{N_n} P_n(\langle \mathbf{u}, \mathbf{v} \rangle)$, and pairwise orthogonality
   and $L^2(\mu)$-density of $\bigoplus_n \mathcal{H}_n$.

## Main declarations

- `Papers.arxiv_2501_13522.map_inner_sphereMeasure`,
  `Papers.arxiv_2501_13522.map_coordProj_sphereMeasure`: pushforward density $\rho$ under
  coordinate-axis projections (equation (2.1)).
- `Papers.arxiv_2501_13522.gegenbauerNormPoly`,
  `Papers.arxiv_2501_13522.eval_gegenbauerNormPoly_one`,
  `Papers.arxiv_2501_13522.natDegree_gegenbauerNormPoly`,
  `Papers.arxiv_2501_13522.integral_gegenbauerNormPoly_mul_axisDensity_eq_zero`,
  `Papers.arxiv_2501_13522.eq_gegenbauerNormPoly_of_orthogonal`: normalized Gegenbauer
  polynomials $P_n$ and their Gram–Schmidt characterization.
- `Papers.arxiv_2501_13522.gegenbauerHarmonic`,
  `Papers.arxiv_2501_13522.sphericalHarmonicLp`,
  `Papers.arxiv_2501_13522.zonalHarmonic_eq_sphericalHarmonicDim_smul_gegenbauerHarmonic`:
  zonal harmonics $P_n^{\mathbf{v}}$ and $L^2(\mathbb{S}^{d-1}, \mu)$ harmonic subspaces
  $\mathcal{H}_n$.
- `Papers.arxiv_2501_13522.rotActFun_mem_sphericalHarmonicSubmodule`,
  `Papers.arxiv_2501_13522.rotActLp_mem_sphericalHarmonicLp`: Lemma 2.1(i).
- `Papers.arxiv_2501_13522.finrank_sphericalHarmonicSubmodule_eq`,
  `Papers.arxiv_2501_13522.finrank_sphericalHarmonicLp_eq`: Lemma 2.1(ii).
- `Papers.arxiv_2501_13522.gegenbauerHarmonic_mem_sphericalHarmonicSubmodule`,
  `Papers.arxiv_2501_13522.toLp_gegenbauerHarmonic_mem_sphericalHarmonicLp`: Lemma 2.1(iii).
- `Papers.arxiv_2501_13522.exists_basis_gegenbauerHarmonic`,
  `Papers.arxiv_2501_13522.gegenbauerBasisVecs`,
  `Papers.arxiv_2501_13522.gegenbauerLpBasis`: Lemma 2.1(iv).
- `Papers.arxiv_2501_13522.inner_toLp_gegenbauerHarmonic`: Lemma 2.1(v).
- `Papers.arxiv_2501_13522.orthogonalFamily_sphericalHarmonicLp`,
  `Papers.arxiv_2501_13522.orthogonal_iSup_sphericalHarmonicLp_eq_bot`,
  `Papers.arxiv_2501_13522.sphericalHarmonicLp_zero_eq_span_one`: Lemma 2.1(vi) and description of
  $\mathcal{H}_0$.

## Source correspondence

- Section 2 (equation (2.1)): `map_inner_sphereMeasure`, `map_coordProj_sphereMeasure`.
- Section 2 (Gegenbauer polynomials $P_n$): `gegenbauerNormPoly`, `eval_gegenbauerNormPoly_one`,
  `natDegree_gegenbauerNormPoly`, `integral_gegenbauerNormPoly_mul_axisDensity_eq_zero`,
  `integral_gegenbauerNormPoly_sq_axisDensity`, `eq_gegenbauerNormPoly_of_orthogonal`.
- Section 2, Lemma 2.1:
  - (i): `rotActFun_mem_sphericalHarmonicSubmodule`, `rotActLp_mem_sphericalHarmonicLp`.
  - (ii): `finrank_sphericalHarmonicSubmodule_eq`, `finrank_sphericalHarmonicLp_eq`.
  - (iii) (equation (2.2)): `gegenbauerHarmonic`,
    `gegenbauerHarmonic_mem_sphericalHarmonicSubmodule`,
    `toLp_gegenbauerHarmonic_mem_sphericalHarmonicLp`.
  - (iv): `exists_basis_gegenbauerHarmonic`, `gegenbauerBasisVecs`, `gegenbauerLpBasis`.
  - (v): `inner_toLp_gegenbauerHarmonic`.
  - (vi): `orthogonalFamily_sphericalHarmonicLp`, `orthogonal_iSup_sphericalHarmonicLp_eq_bot`,
    `topologicalClosure_iSup_sphericalHarmonicLp`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal Topology Matrix
open MeasureTheory Metric Set

namespace Papers.arxiv_2501_13522

open Matrix.SpecialOrthogonalGroup

/-! ### 1. Coordinate-Axis Pushforward Density -/

section AxisDensityPushforward

private lemma axisDensity_eq_roundSphereVolume {d : ℕ} (hd : 2 ≤ d) (t : ℝ) :
    ENNReal.ofReal (axisDensity d t) =
      (Set.Ioo (-1 : ℝ) 1).indicator (fun u ↦
        ENNReal.ofReal (TauCeti.roundSphereVolume (d - 1 - 1) *
          (1 - u ^ 2) ^ ((((d - 1 : ℕ) : ℝ) - 2) / 2))) t := by
  rw [axisDensity_def, sphereSurfaceArea_def]
  by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
  · have hcond : -1 < t ∧ t < 1 := ⟨ht.1, ht.2⟩
    have hpow : (((d : ℝ) - 3) / 2) = (((d - 1 : ℕ) : ℝ) - 2) / 2 := by
      rw [Nat.cast_sub (by omega : 1 ≤ d)]; push_cast; ring
    simp [ht, hcond, hpow]
  · have hcond : ¬ (-1 < t ∧ t < 1) := fun h ↦ ht ⟨h.1, h.2⟩
    simp [ht, hcond]

/-- Pushforward of `sphereMeasure d` along the inner product `η ↦ ⟪ξ, η⟫` with a fixed unit
vector `ξ : 𝕊^{d-1}` has Lebesgue density `axisDensity d` for `2 ≤ d`. -/
theorem map_inner_sphereMeasure {d : ℕ} (hd : 2 ≤ d)
    (ξ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (sphereMeasure d).map
        (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          ⟪(ξ : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫_ℝ) =
      volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (axisDensity d t)) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rw [sphereMeasure_def, MvPolynomial.map_inner_toSphere_fin_succ hm ξ]
  ext s hs
  rw [withDensity_apply _ hs, withDensity_apply _ hs, ← lintegral_indicator hs,
    ← lintegral_indicator hs, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun t ↦ ?_
  by_cases hts : t ∈ s <;> by_cases ht : t ∈ Set.Ioo (-1 : ℝ) 1
  · simp [hts, ht, axisDensity_eq_roundSphereVolume hd]
  · simp [hts, ht, axisDensity_eq_roundSphereVolume hd]
  · simp [hts]
  · simp [hts]

/-- Pushing `sphereMeasure d` forward along the coordinate projection `η ↦ η i` yields
`volume.withDensity (fun t ↦ ENNReal.ofReal (axisDensity d t))` for `2 ≤ d`. -/
theorem map_coordProj_sphereMeasure {d : ℕ} (hd : 2 ≤ d) (i : Fin d) :
    (sphereMeasure d).map
        (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
          (η : EuclideanSpace ℝ (Fin d)) i) =
      volume.withDensity (fun t : ℝ ↦ ENNReal.ofReal (axisDensity d t)) := by
  let ei : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single i 1, by simp⟩
  have hei : (ei : EuclideanSpace ℝ (Fin d)) = EuclideanSpace.single i 1 := rfl
  have heq : (fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (η : EuclideanSpace ℝ (Fin d)) i) =
      fun η : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪(ei : EuclideanSpace ℝ (Fin d)), (η : EuclideanSpace ℝ (Fin d))⟫_ℝ :=
    funext fun η ↦ by
      rw [hei, EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  rw [heq]
  exact map_inner_sphereMeasure hd ei

end AxisDensityPushforward

/-! ### 2. Normalized Gegenbauer Polynomials $P_n$ and Gram–Schmidt Uniqueness -/

section GegenbauerPolynomials

/-- Normalized degree-$n$ Gegenbauer polynomial $P_n \in \mathbb{R}[X]$ for $\mathbb{S}^{d-1}$:
the Chebyshev polynomial $T_n$ for $d = 2$ and the normalized spherical Legendre polynomial
`MvPolynomial.sphericalLegendrePoly d n` for $d \ge 3$. -/
def gegenbauerNormPoly (d n : ℕ) : Polynomial ℝ :=
  if d = 2 then Polynomial.Chebyshev.T ℝ (n : ℤ)
  else MvPolynomial.sphericalLegendrePoly d n

/-- Definitional characterization of `gegenbauerNormPoly`. -/
theorem gegenbauerNormPoly_def (d n : ℕ) :
    gegenbauerNormPoly d n =
      if d = 2 then Polynomial.Chebyshev.T ℝ (n : ℤ)
      else MvPolynomial.sphericalLegendrePoly d n := rfl

/-- Normalization at $1$: `(gegenbauerNormPoly d n).eval 1 = 1` for every `2 ≤ d` and `n : ℕ`. -/
@[simp, grind =]
theorem eval_gegenbauerNormPoly_one {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (gegenbauerNormPoly d n).eval 1 = 1 := by
  rw [gegenbauerNormPoly_def]
  split_ifs with h2
  · simp
  · exact MvPolynomial.eval_sphericalLegendrePoly_one (by omega) n

/-- Exact degree: `(gegenbauerNormPoly d n).natDegree = n` for every `2 ≤ d` and `n : ℕ`. -/
@[simp, grind =]
theorem natDegree_gegenbauerNormPoly {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (gegenbauerNormPoly d n).natDegree = n := by
  rw [gegenbauerNormPoly_def]
  split_ifs with h2
  · simp
  · have hlam : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast (by omega : 3 ≤ d)
      linarith
    have hc : ((Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval 1)⁻¹ ≠ 0 :=
      inv_ne_zero (Polynomial.eval_one_gegenbauerPoly_pos hlam n).ne'
    rw [MvPolynomial.sphericalLegendrePoly_def, Polynomial.natDegree_C_mul hc,
      Polynomial.natDegree_gegenbauerPoly hlam n]

/-- At `n = 0`, `gegenbauerNormPoly d 0 = 1`. -/
@[simp, grind =]
theorem gegenbauerNormPoly_zero (d : ℕ) :
    gegenbauerNormPoly d 0 = 1 := by
  rw [gegenbauerNormPoly_def]
  split_ifs <;> simp

/-- At `n = 1` and `2 ≤ d`, `gegenbauerNormPoly d 1 = Polynomial.X`. -/
@[simp, grind =]
theorem gegenbauerNormPoly_one {d : ℕ} (hd : 2 ≤ d) :
    gegenbauerNormPoly d 1 = Polynomial.X := by
  rw [gegenbauerNormPoly_def]
  split_ifs with h2
  · simp
  · exact MvPolynomial.sphericalLegendrePoly_one (by omega)

/-- Leading coefficient of `gegenbauerNormPoly d n` is nonzero for `2 ≤ d`. -/
theorem leadingCoeff_gegenbauerNormPoly_ne_zero {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    (gegenbauerNormPoly d n).leadingCoeff ≠ 0 := by
  rw [Polynomial.leadingCoeff_ne_zero]
  intro h0
  have h1 := eval_gegenbauerNormPoly_one hd n
  rw [h0, Polynomial.eval_zero] at h1
  exact zero_ne_one h1

private lemma axisDensity_eqOn_Ioo {d : ℕ} :
    Set.EqOn (axisDensity d)
      (fun t ↦ sphereSurfaceArea (d - 1) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2))
      (Set.Ioo (-1 : ℝ) 1) := fun t ht ↦ by
  rw [axisDensity_def, ite_eq_left ⟨ht.1, ht.2⟩]

private lemma intervalIntegral_mul_axisDensity {d : ℕ} (f : ℝ → ℝ) :
    ∫ t in (-1 : ℝ)..1, f t * axisDensity d t =
      sphereSurfaceArea (d - 1) *
        ∫ t in (-1 : ℝ)..1, f t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) := by
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by norm_num),
    intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  rw [axisDensity_eqOn_Ioo ht]
  ring

private lemma axisDensity_integrable_poly {d : ℕ} (hd : 2 ≤ d) (P Q : Polynomial ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ P.eval t * Q.eval t * axisDensity d t) volume (-1) 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine IntegrableOn.congr_set_ae ?_ Ioo_ae_eq_Ioc.symm
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hc := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
        ((Polynomial.Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
          (P.continuous.continuousOn.mul Q.continuous.continuousOn)).const_mul
          (sphereSurfaceArea (2 - 1)))).congr_set_ae Ioo_ae_eq_Ioc
    refine hc.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    have hpos : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    dsimp only [Pi.mul_apply]
    rw [axisDensity_eqOn_Ioo ht, Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le,
      show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num]
    dsimp only
    ring
  · have hw : ContinuousOn (fun t : ℝ ↦
        P.eval t * Q.eval t * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)) (Set.uIcc (-1 : ℝ) 1) :=
      (P.continuous.continuousOn.mul Q.continuous.continuousOn).mul
        (ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr (by
          have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
          linarith))
    have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
      ((hw.intervalIntegrable (μ := volume)).const_mul
        (sphereSurfaceArea (d - 1)))).congr_set_ae (Ioo_ae_eq_Ioc (μ := volume))
    exact hi.congr_fun (fun t ht ↦ by rw [axisDensity_eqOn_Ioo ht]; ring) measurableSet_Ioo

private lemma finrank_harmonicSubmodule_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin d) ℝ n) =
      sphericalHarmonicDim d n := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  match n with
  | 0 => simp [MvPolynomial.finrank_harmonicSubmodule_of_le_one]
  | 1 =>
    rw [sphericalHarmonicDim_one (by omega),
      MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega),
      Fintype.card_fin, Nat.multichoose_one_right]
  | m + 2 =>
    rw [sphericalHarmonicDim_def, ite_eq_left (by omega : 2 ≤ m + 2),
      MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin,
      Nat.multichoose_eq, Nat.multichoose_eq,
      show d + (m + 2) - 1 = d + m + 1 by omega,
      show d + (m + 2) - 3 = d + m - 1 by omega,
      show m + 2 - 2 = m by omega]

private lemma integral_chebyshev_mul_weight_eq_cos (m n : ℕ) :
    ∫ t in (-1 : ℝ)..1,
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval t *
          (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval t *
          (1 - t ^ 2) ^ ((((2 : ℕ) : ℝ) - 3) / 2) =
      ∫ θ in (0 : ℝ)..Real.pi,
        (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cos θ) *
          (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) := by
  have hcos := (Polynomial.Chebyshev.integral_measureT_eq_integral_cos
    (f := fun t : ℝ ↦ (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval t *
      (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval t)).symm.trans
    (Polynomial.Chebyshev.integral_measureT _)
  rw [hcos]
  refine intervalIntegral.integral_congr_ae ?_
  have h1 : ∀ᵐ t : ℝ, t ≠ 1 := ae_iff.mpr (by simp)
  filter_upwards [h1] with t ht1 ht
  rw [Set.uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
  have hlt1 : t < 1 := lt_of_le_of_ne ht.2 ht1
  have hgt : -1 < t := ht.1
  have hpos : 0 < 1 - t ^ 2 := by nlinarith
  rw [Real.sqrt_inv, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  simp only [show (((2 : ℕ) : ℝ) - 3) / 2 = -(1 / 2 : ℝ) by norm_num]

private lemma gamma_sq_ratio_alg {pi sqrtPi lam nFac nPlusLam twoPow Gl Ghalf G2l Gn2l : ℝ}
    (hGl : Gl ≠ 0) (hGhalf : Ghalf ≠ 0) (hG2l : G2l ≠ 0) (hGn2l : Gn2l ≠ 0)
    (hnf : nFac ≠ 0) (hnl : nPlusLam ≠ 0) (hlam : lam ≠ 0)
    (hpi_sq : pi = sqrtPi * sqrtPi) (hdup : Gl * Ghalf = G2l * twoPow * sqrtPi)
    (piHalfPow : ℝ) :
    2 * piHalfPow / Ghalf * ((nFac * G2l / Gn2l) ^ 2 *
        (pi * twoPow * Gn2l / (nFac * nPlusLam * Gl ^ 2))) =
      2 * (piHalfPow * sqrtPi) / (lam * Gl) /
        (2 * nPlusLam / (2 * lam) * (Gn2l / (nFac * G2l))) := by
  calc 2 * piHalfPow / Ghalf * ((nFac * G2l / Gn2l) ^ 2 *
        (pi * twoPow * Gn2l / (nFac * nPlusLam * Gl ^ 2)))
    _ = 2 * piHalfPow * sqrtPi * nFac * G2l * (G2l * twoPow * sqrtPi) /
          (Ghalf * Gn2l * nPlusLam * Gl ^ 2) := by
        rw [hpi_sq]; field_simp [hGl, hGhalf, hG2l, hGn2l, hnf, hnl]
    _ = 2 * piHalfPow * sqrtPi * nFac * G2l * (Gl * Ghalf) /
          (Ghalf * Gn2l * nPlusLam * Gl ^ 2) := by rw [hdup]
    _ = 2 * (piHalfPow * sqrtPi) / (lam * Gl) /
          (2 * nPlusLam / (2 * lam) * (Gn2l / (nFac * G2l))) := by
        field_simp [hGl, hGhalf, hG2l, hGn2l, hnf, hnl, hlam]

/-- **$L^2([-1, 1], \rho(t)\,dt)$-orthogonality** of distinct normalized Gegenbauer polynomials
`gegenbauerNormPoly d m` and `gegenbauerNormPoly d n` for `2 ≤ d` and `m ≠ n`. -/
theorem integral_gegenbauerNormPoly_mul_axisDensity_eq_zero {d m n : ℕ} (hd : 2 ≤ d)
    (hmn : m ≠ n) :
    ∫ t in (-1 : ℝ)..1,
      (gegenbauerNormPoly d m).eval t * (gegenbauerNormPoly d n).eval t * axisDensity d t = 0 := by
  rw [intervalIntegral_mul_axisDensity]
  rcases eq_or_lt_of_le hd with rfl | hd3
  · have hT : ∫ t in (-1 : ℝ)..1,
        (gegenbauerNormPoly 2 m).eval t * (gegenbauerNormPoly 2 n).eval t *
          (1 - t ^ 2) ^ ((((2 : ℕ) : ℝ) - 3) / 2) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (Polynomial.Chebyshev.T ℝ (m : ℤ)).eval (Real.cos θ) *
            (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) := by
      have h2 (k : ℕ) : gegenbauerNormPoly 2 k = Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        rw [gegenbauerNormPoly_def]; simp
      simp_rw [h2]
      exact integral_chebyshev_mul_weight_eq_cos m n
    rw [hT, ← Polynomial.Chebyshev.T_natAbs ℝ m, ← Polynomial.Chebyshev.T_natAbs ℝ n,
      Int.natAbs_natCast, Int.natAbs_natCast,
      MvPolynomial.integral_chebyshevT_cos_mul_eq m n, ite_eq_right hmn, mul_zero]
  · set lam : ℝ := ((d : ℝ) - 2) / 2
    have hlam : 0 < lam := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      dsimp only [lam]; linarith
    have hlam_sub : (((d : ℝ) - 3) / 2) = lam - 1 / 2 := by dsimp only [lam]; ring
    have hd2 : d ≠ 2 := by omega
    have hc : ∫ t in (-1 : ℝ)..1,
        (gegenbauerNormPoly d m).eval t * (gegenbauerNormPoly d n).eval t *
          (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) =
        ((Polynomial.gegenbauerPoly ℝ lam m).eval 1 *
            (Polynomial.gegenbauerPoly ℝ lam n).eval 1)⁻¹ *
          ∫ t in (-1 : ℝ)..1, (1 - t ^ 2) ^ (lam - 1 / 2) *
            (Polynomial.gegenbauerPoly ℝ lam m).eval t *
            (Polynomial.gegenbauerPoly ℝ lam n).eval t := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [gegenbauerNormPoly_def, ite_eq_right hd2, gegenbauerNormPoly_def, ite_eq_right hd2,
        MvPolynomial.eval_sphericalLegendrePoly_eq_div,
        MvPolynomial.eval_sphericalLegendrePoly_eq_div, hlam_sub]
      ring
    rw [hc, Polynomial.integral_gegenbauerPoly_mul_eq_zero hlam hmn, mul_zero, mul_zero]

/-- Exact $L^2([-1, 1], \rho(t)\,dt)$-squared norm of `gegenbauerNormPoly d n`:
$\int_{-1}^1 P_n(t)^2\,\rho(t)\,dt = \sigma_d / N_n$ for every `2 ≤ d` and `n : ℕ`. -/
theorem integral_gegenbauerNormPoly_sq_axisDensity {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∫ t in (-1 : ℝ)..1, ((gegenbauerNormPoly d n).eval t) ^ 2 * axisDensity d t =
      sphereSurfaceArea d / (sphericalHarmonicDim d n : ℝ) := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [intervalIntegral_mul_axisDensity]
    have hT : ∫ t in (-1 : ℝ)..1,
        ((gegenbauerNormPoly 2 n).eval t) ^ 2 * (1 - t ^ 2) ^ ((((2 : ℕ) : ℝ) - 3) / 2) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) *
            (Polynomial.Chebyshev.T ℝ (n : ℤ)).eval (Real.cos θ) := by
      have h2 (k : ℕ) : gegenbauerNormPoly 2 k = Polynomial.Chebyshev.T ℝ (k : ℤ) := by
        rw [gegenbauerNormPoly_def]; simp
      simp_rw [h2, sq ((Polynomial.Chebyshev.T ℝ (n : ℤ)).eval _)]
      exact integral_chebyshev_mul_weight_eq_cos n n
    have hs1 : sphereSurfaceArea (2 - 1) = 2 := by
      change sphereSurfaceArea 1 = 2
      rw [sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma le_rfl]
      exact (MvPolynomial.sphereSurfaceArea_def 1).symm.trans MvPolynomial.sphereSurfaceArea_one
    have hs2 : sphereSurfaceArea 2 = 2 * Real.pi := by
      rw [sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma (by decide : 1 ≤ 2)]
      exact (MvPolynomial.sphereSurfaceArea_def 2).symm.trans MvPolynomial.sphereSurfaceArea_two
    rw [hT, ← Polynomial.Chebyshev.T_natAbs ℝ n, Int.natAbs_natCast,
      MvPolynomial.integral_chebyshevT_cos_mul_eq n n, ite_eq_left rfl, hs1, hs2]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [sphericalHarmonicDim_zero]
    · rw [ite_eq_right hn, sphericalHarmonicDim_fin_two (Nat.pos_of_ne_zero hn)]
      push_cast; ring
  · set lam : ℝ := ((d : ℝ) - 2) / 2
    have hlam : 0 < lam := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      dsimp only [lam]; linarith
    have hlam_sub : (((d : ℝ) - 3) / 2) = lam - 1 / 2 := by dsimp only [lam]; ring
    have hd2 : d ≠ 2 := by omega
    rw [intervalIntegral_mul_axisDensity]
    have hsq : ∫ t in (-1 : ℝ)..1,
        ((gegenbauerNormPoly d n).eval t) ^ 2 * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) =
        ((Polynomial.gegenbauerPoly ℝ lam n).eval 1)⁻¹ ^ 2 *
          ∫ t in (-1 : ℝ)..1,
            (1 - t ^ 2) ^ (lam - 1 / 2) * ((Polynomial.gegenbauerPoly ℝ lam n).eval t) ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      rw [gegenbauerNormPoly_def, ite_eq_right hd2, MvPolynomial.eval_sphericalLegendrePoly_eq_div,
        hlam_sub]
      ring
    rw [hsq, Polynomial.integral_gegenbauerPoly_sq hlam n,
      Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam]
    have hGn : Real.Gamma ((d : ℝ) / 2) = lam * Real.Gamma lam := by
      have harg : lam + 1 = (d : ℝ) / 2 := by dsimp only [lam]; ring
      rw [← harg, Real.Gamma_add_one hlam.ne']
    have hdup := Real.Gamma_mul_Gamma_add_half lam
    have hdim_eq : (sphericalHarmonicDim d n : ℝ) =
        ((2 * (n : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2)) *
          (Real.Gamma ((n : ℝ) + ((d : ℝ) - 2)) /
            ((n.factorial : ℝ) * Real.Gamma ((d : ℝ) - 2))) := by
      rw [← finrank_harmonicSubmodule_eq hd n, MvPolynomial.finrank_harmonicSubmodule_fin hd3 n,
        Polynomial.eval_one_gegenbauerPoly_eq_gamma hlam, show 2 * lam = (d : ℝ) - 2 by
          dsimp only [lam]; ring]
    rw [sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma (by omega : 1 ≤ d - 1),
      sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma (by omega : 1 ≤ d),
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one, hdim_eq, hGn]
    have hpi_rel : Real.pi ^ ((d : ℝ) / 2) = Real.pi ^ (((d : ℝ) - 1) / 2) * Real.sqrt Real.pi := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
    have hlam_half : ((d : ℝ) - 1) / 2 = lam + 1 / 2 := by dsimp only [lam]; ring
    have hd2_lam : (d : ℝ) - 2 = 2 * lam := by dsimp only [lam]; ring
    have h2n_lam : 2 * (n : ℝ) + (d : ℝ) - 2 = 2 * ((n : ℝ) + lam) := by dsimp only [lam]; ring
    rw [hpi_rel, hlam_half, hd2_lam, h2n_lam]
    have hG1 : Real.Gamma lam ≠ 0 := (Real.Gamma_pos_of_pos hlam).ne'
    have hG2 : Real.Gamma (2 * lam) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG3 : Real.Gamma (lam + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG4 : Real.Gamma ((n : ℝ) + 2 * lam) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])).ne'
    have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnl : (n : ℝ) + lam ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hpi_sq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
      (Real.mul_self_sqrt Real.pi_pos.le).symm
    have hinv_rw : ((Real.Gamma ((n : ℝ) + 2 * lam) /
        ((n.factorial : ℝ) * Real.Gamma (2 * lam)))⁻¹ ^ 2) =
        ((n.factorial : ℝ) * Real.Gamma (2 * lam) / Real.Gamma ((n : ℝ) + 2 * lam)) ^ 2 := by
      rw [inv_div]
    rw [hinv_rw]
    exact gamma_sq_ratio_alg hG1 hG3 hG2 hG4 hnf hnl hlam.ne' hpi_sq hdup
      (Real.pi ^ (lam + 1 / 2))

/-- Positivity of the $L^2([-1, 1], \rho(t)\,dt)$-squared norm of `gegenbauerNormPoly d n`. -/
theorem integral_gegenbauerNormPoly_sq_axisDensity_pos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    0 < ∫ t in (-1 : ℝ)..1, ((gegenbauerNormPoly d n).eval t) ^ 2 * axisDensity d t := by
  rw [integral_gegenbauerNormPoly_sq_axisDensity hd n]
  exact div_pos (sphereSurfaceArea_pos d) (Nat.cast_pos.mpr (sphericalHarmonicDim_pos hd n))

private lemma exists_gegenbauerNormPoly_expansion {d : ℕ} (hd : 2 ≤ d) :
    ∀ (m : ℕ) (R : Polynomial ℝ), R.natDegree ≤ m →
      ∃ c : ℕ → ℝ,
        R = ∑ k ∈ Finset.range (m + 1), Polynomial.C (c k) * gegenbauerNormPoly d k
  | 0, R, hR => ⟨fun _ ↦ R.coeff 0, by
      rw [Finset.range_one, Finset.sum_singleton, gegenbauerNormPoly_zero, mul_one]
      exact Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hR)⟩
  | m + 1, R, hR => by
    have hdeg := natDegree_gegenbauerNormPoly hd (m + 1)
    have hlc := leadingCoeff_gegenbauerNormPoly_ne_zero hd (m + 1)
    let a : ℝ := R.coeff (m + 1) / (gegenbauerNormPoly d (m + 1)).leadingCoeff
    let R' : Polynomial ℝ := R - Polynomial.C a * gegenbauerNormPoly d (m + 1)
    have hR'deg : R'.natDegree ≤ m := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]; intro k hk
      simp only [R', Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk) with rfl | hlt
      · rw [show (gegenbauerNormPoly d (m + 1)).coeff (m + 1) =
            (gegenbauerNormPoly d (m + 1)).leadingCoeff by rw [Polynomial.leadingCoeff, hdeg],
          div_mul_cancel₀ _ hlc, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR hlt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; omega), mul_zero, sub_zero]
    obtain ⟨c, hc⟩ := exists_gegenbauerNormPoly_expansion hd m R' hR'deg
    refine ⟨fun k ↦ if k = m + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]; simp only [↓reduceIte]
    rw [show ∑ k ∈ Finset.range (m + 1),
        Polynomial.C (if k = m + 1 then a else c k) * gegenbauerNormPoly d k = R' from by
      rw [hc]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_right (Nat.ne_of_lt (Finset.mem_range.mp hk))]]
    dsimp only [R']; ring

/-- **Gram–Schmidt uniqueness of `gegenbauerNormPoly`**: any sequence `(Q n)` of polynomials on
`ℝ` with `natDegree (Q n) = n`, `Q n` evaluated at `1` equal to `1`, and pairwise
`L²([-1, 1], ρ(t) dt)`-orthogonality agrees with `gegenbauerNormPoly d n`. -/
theorem eq_gegenbauerNormPoly_of_orthogonal {d : ℕ} (hd : 2 ≤ d) (Q : ℕ → Polynomial ℝ)
    (hdeg : ∀ k, (Q k).natDegree = k) (heval : ∀ k, (Q k).eval 1 = 1)
    (horth : ∀ i j, i < j →
      ∫ t in (-1 : ℝ)..1, (Q i).eval t * (Q j).eval t * axisDensity d t = 0)
    (n : ℕ) :
    Q n = gegenbauerNormPoly d n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    obtain ⟨c, hc⟩ := exists_gegenbauerNormPoly_expansion hd n (Q n) (hdeg n).le
    have hc_zero : ∀ k < n, c k = 0 := fun k hk ↦ by
      have hint0 : ∫ t in (-1 : ℝ)..1,
          (gegenbauerNormPoly d k).eval t * (Q n).eval t * axisDensity d t = 0 := by
        simpa only [← ih k hk] using horth k n hk
      have hexp : (fun t : ℝ ↦ (gegenbauerNormPoly d k).eval t * (Q n).eval t * axisDensity d t) =
          fun t ↦ ∑ j ∈ Finset.range (n + 1), c j * ((gegenbauerNormPoly d k).eval t *
            (gegenbauerNormPoly d j).eval t * axisDensity d t) := funext fun t ↦ by
        rw [hc, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by
          simp only [Polynomial.eval_mul, Polynomial.eval_C]; ring
      rw [hexp, intervalIntegral.integral_finsetSum fun j _ ↦
          (axisDensity_integrable_poly hd (gegenbauerNormPoly d k)
            (gegenbauerNormPoly d j)).const_mul (c j)] at hint0
      have hterm : ∀ j ∈ Finset.range (n + 1),
          ∫ t in (-1 : ℝ)..1, c j * ((gegenbauerNormPoly d k).eval t *
            (gegenbauerNormPoly d j).eval t * axisDensity d t) =
            if j = k then c k * ∫ t in (-1 : ℝ)..1,
              ((gegenbauerNormPoly d k).eval t) ^ 2 * axisDensity d t
            else 0 := fun j _ ↦ by
        rw [intervalIntegral.integral_const_mul]
        by_cases hjk : j = k
        · subst hjk; simp [sq]
        · rw [ite_eq_right hjk,
            integral_gegenbauerNormPoly_mul_axisDensity_eq_zero hd (Ne.symm hjk), mul_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
        ite_eq_left (Finset.mem_range.mpr (Nat.lt_succ_of_lt hk))] at hint0
      exact (mul_eq_zero.mp hint0).resolve_right
        (integral_gegenbauerNormPoly_sq_axisDensity_pos hd k).ne'
    have hQn_eq : Q n = Polynomial.C (c n) * gegenbauerNormPoly d n := by
      rw [hc, Finset.sum_range_succ, Finset.sum_eq_zero fun k hk ↦ by
        rw [hc_zero k (Finset.mem_range.mp hk), map_zero, zero_mul], zero_add]
    have hcn : c n = 1 := by
      have hev := congrArg (Polynomial.eval (1 : ℝ)) hQn_eq
      rw [heval n, Polynomial.eval_mul, Polynomial.eval_C, eval_gegenbauerNormPoly_one hd n,
        mul_one] at hev
      exact hev.symm
    rw [hQn_eq, hcn, map_one, one_mul]

end GegenbauerPolynomials

/-! ### 3. Spherical Harmonics $\mathcal{H}_n$, Zonal Kernels, and Lemma 2.1 -/

section SphericalHarmonicsLemma2_1

/-- Zonal spherical harmonic function $P_n^{\mathbf{v}}(\mathbf{x}) :=
P_n(\langle \mathbf{v}, \mathbf{x} \rangle)$ on $\mathbb{S}^{d-1}$. -/
def gegenbauerHarmonic {d : ℕ} (n : ℕ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
  ⟨fun x ↦ (gegenbauerNormPoly d n).eval
      ⟪(v : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫_ℝ, by fun_prop⟩

/-- Definitional formula for `gegenbauerHarmonic`. -/
theorem gegenbauerHarmonic_def (d n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gegenbauerHarmonic n v = ⟨fun x ↦ (gegenbauerNormPoly d n).eval
      ⟪(v : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫_ℝ, by fun_prop⟩ := rfl

/-- Pointwise evaluation of `gegenbauerHarmonic`. -/
@[simp, grind =]
theorem gegenbauerHarmonic_apply (d n : ℕ)
    (v x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gegenbauerHarmonic n v x = (gegenbauerNormPoly d n).eval
      ⟪(v : EuclideanSpace ℝ (Fin d)), (x : EuclideanSpace ℝ (Fin d))⟫_ℝ := rfl

/-- Rotation equivariance `γ · P_n^v = P_n^{γ · v}` for `g ∈ SO(d)`. -/
@[simp, grind =]
theorem rotActFun_gegenbauerHarmonic {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (n : ℕ) (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    rotActFun g (gegenbauerHarmonic n v) = gegenbauerHarmonic n (actSphere g v) := by
  ext x
  rw [rotActFun_apply, gegenbauerHarmonic_apply, gegenbauerHarmonic_apply,
    ← inner_actSphere g v (actSphere g⁻¹ x), actSphere_actSphere_inv]

/-- Degree-$n$ spherical harmonic subspace $\mathcal{H}_n \subseteq L^2(\mathbb{S}^{d-1}, \mu)$. -/
def sphericalHarmonicLp (d n : ℕ) : Submodule ℝ (MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :=
  MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) n

/-- Definitional characterization of `sphericalHarmonicLp`. -/
theorem sphericalHarmonicLp_def (d n : ℕ) :
    sphericalHarmonicLp d n = MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin d) n := rfl

/-- Membership in `sphericalHarmonicLp d n` via `ContinuousMap.toLp`. -/
@[grind =]
theorem mem_sphericalHarmonicLp_iff {d n : ℕ} {f : MeasureTheory.Lp ℝ 2 (sphereMeasure d)} :
    f ∈ sphericalHarmonicLp d n ↔
      ∃ Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) n,
        ContinuousMap.toLp 2 (sphereMeasure d) ℝ Y = f :=
  MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff

/-- Linear equivalence identifying `MvPolynomial.sphericalHarmonicSubmodule (Fin d) n` with
`sphericalHarmonicLp d n` via `ContinuousMap.toLp`. -/
def sphericalHarmonicLpEquiv (d n : ℕ) :
    MvPolynomial.sphericalHarmonicSubmodule (Fin d) n ≃ₗ[ℝ] sphericalHarmonicLp d n :=
  Submodule.equivMapOfInjective
    (ContinuousMap.toLp 2 (sphereMeasure d) ℝ).toLinearMap
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d))
    (MvPolynomial.sphericalHarmonicSubmodule (Fin d) n)

@[simp]
theorem coe_sphericalHarmonicLpEquiv (d n : ℕ)
    (Y : MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) :
    (sphericalHarmonicLpEquiv d n Y : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) =
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ (Y : C(_, ℝ)) := rfl

/-- Finite-dimensionality of `sphericalHarmonicLp d n`. -/
instance instFiniteDimensionalSphericalHarmonicLp (d n : ℕ) :
    FiniteDimensional ℝ (sphericalHarmonicLp d n) :=
  Module.Finite.equiv (sphericalHarmonicLpEquiv d n)

/-- Completeness of `sphericalHarmonicLp d n`. -/
instance instCompleteSpaceSphericalHarmonicLp (d n : ℕ) :
    CompleteSpace (sphericalHarmonicLp d n) :=
  FiniteDimensional.completeSpace ℝ _

/-- Unified zonal harmonic bridge: for every `2 ≤ d` and `n : ℕ`, the reproducing kernel
`MvPolynomial.zonalHarmonic n v` equals `sphericalHarmonicDim d n • gegenbauerHarmonic n v`. -/
theorem zonalHarmonic_eq_sphericalHarmonicDim_smul_gegenbauerHarmonic {d : ℕ} (hd : 2 ≤ d)
    (n : ℕ) (v x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (MvPolynomial.zonalHarmonic n v :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) x =
      (sphericalHarmonicDim d n : ℝ) * gegenbauerHarmonic n v x := by
  rcases eq_or_lt_of_le hd with rfl | hd3
  · rw [MvPolynomial.zonalHarmonic_fin_two_apply, gegenbauerHarmonic_apply,
      gegenbauerNormPoly_def, ite_eq_left rfl]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [hn, sphericalHarmonicDim_fin_two (Nat.pos_of_ne_zero hn)]
  · have hdim : (sphericalHarmonicDim d n : ℝ) =
        ((2 * (n : ℝ) + (d : ℝ) - 2) / ((d : ℝ) - 2)) *
          (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval 1 := by
      rw [← finrank_harmonicSubmodule_eq hd n, MvPolynomial.finrank_harmonicSubmodule_fin hd3 n]
    have hlam : (0 : ℝ) < ((d : ℝ) - 2) / 2 := by
      have : (3 : ℝ) ≤ d := by exact_mod_cast hd3
      linarith
    have hne : (Polynomial.gegenbauerPoly ℝ (((d : ℝ) - 2) / 2) n).eval 1 ≠ 0 :=
      (Polynomial.eval_one_gegenbauerPoly_pos hlam n).ne'
    rw [MvPolynomial.zonalHarmonic_fin_apply hd3 n v x, gegenbauerHarmonic_apply,
      gegenbauerNormPoly_def, ite_eq_right (by omega : d ≠ 2),
      MvPolynomial.eval_sphericalLegendrePoly_eq_div, hdim, mul_assoc,
      mul_div_cancel₀ _ hne]

/-- Rotation invariance (continuous form): $\mathcal{H}_n$ is invariant under `rotActFun g` for
every `g ∈ SO(d)`. -/
theorem rotActFun_mem_sphericalHarmonicSubmodule {d n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {Y : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)}
    (hY : Y ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) :
    ⟨rotActFun g Y, continuous_rotActFun g Y.continuous⟩ ∈
      MvPolynomial.sphericalHarmonicSubmodule (Fin d) n := by
  rcases MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hY with ⟨p, hp, rfl⟩
  let M : Matrix (Fin d) (Fin d) ℝ := (g⁻¹ : Matrix.specialOrthogonalGroup (Fin d) ℝ)
  have hMM : M * Mᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp (g⁻¹).2.1
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  refine MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mpr
    ⟨MvPolynomial.linearSubst M p, MvPolynomial.linearSubst_mem_harmonicSubmodule hMM hp, ?_⟩
  ext u
  rw [MvPolynomial.sphereEval_apply, ContinuousMap.coe_mk, rotActFun_apply,
    MvPolynomial.sphereEval_apply, MvPolynomial.eval_linearSubst]
  refine congrArg (fun v : Fin d → ℝ ↦ MvPolynomial.eval v p) (funext fun i ↦ ?_)
  rw [coe_actSphere, toLinearIsometryEquiv_apply, WithLp.ofLp_toLp]

/-- Rotation invariance ($L^2(\mu)$ form): $\mathcal{H}_n \subseteq L^2(\mathbb{S}^{d-1}, \mu)$
is invariant under `rotActLp g` for every `g ∈ SO(d)`. -/
theorem rotActLp_mem_sphericalHarmonicLp {d n : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {f : MeasureTheory.Lp ℝ 2 (sphereMeasure d)} (hf : f ∈ sphericalHarmonicLp d n) :
    rotActLp g f ∈ sphericalHarmonicLp d n := by
  rcases mem_sphericalHarmonicLp_iff.mp hf with ⟨Y, hY, rfl⟩
  rw [rotActLp_continuousMapToLp]
  exact mem_sphericalHarmonicLp_iff.mpr
    ⟨⟨rotActFun g Y, continuous_rotActFun g Y.continuous⟩,
      rotActFun_mem_sphericalHarmonicSubmodule g hY, rfl⟩

/-- Dimension formula: for `2 ≤ d` and `n : ℕ`, the dimension of $\mathcal{H}_n$ equals
`sphericalHarmonicDim d n` ($N_n = \binom{d+n-1}{n} - \binom{d+n-3}{n-2}$). -/
theorem finrank_sphericalHarmonicSubmodule_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Module.finrank ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) =
      sphericalHarmonicDim d n := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  rw [MvPolynomial.finrank_sphericalHarmonicSubmodule, finrank_harmonicSubmodule_eq hd n]

/-- Dimension formula ($L^2(\mu)$ form): for `2 ≤ d` and `n : ℕ`,
`Module.finrank ℝ (sphericalHarmonicLp d n) = sphericalHarmonicDim d n`. -/
theorem finrank_sphericalHarmonicLp_eq {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Module.finrank ℝ (sphericalHarmonicLp d n) = sphericalHarmonicDim d n := by
  rw [← (sphericalHarmonicLpEquiv d n).finrank_eq, finrank_sphericalHarmonicSubmodule_eq hd n]

/-- Zonal membership (continuous form): for every `2 ≤ d`, `n : ℕ`, and
`v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`,
`gegenbauerHarmonic n v ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) n`. -/
theorem gegenbauerHarmonic_mem_sphericalHarmonicSubmodule {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    gegenbauerHarmonic n v ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin d) n := by
  have hpos : (sphericalHarmonicDim d n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sphericalHarmonicDim_pos hd n).ne'
  have hsmul : ((sphericalHarmonicDim d n : ℝ)⁻¹ •
      (MvPolynomial.zonalHarmonic n v :
        C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))) = gegenbauerHarmonic n v := by
    ext x
    rw [ContinuousMap.smul_apply, smul_eq_mul,
      zonalHarmonic_eq_sphericalHarmonicDim_smul_gegenbauerHarmonic hd n v x,
      ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  rw [← hsmul]
  exact Submodule.smul_mem _ _ (MvPolynomial.zonalHarmonic n v).2

/-- Zonal membership ($L^2(\mu)$ form): `ContinuousMap.toLp 2 (sphereMeasure d) ℝ
(gegenbauerHarmonic n v)` belongs to `sphericalHarmonicLp d n` for `2 ≤ d`. -/
theorem toLp_gegenbauerHarmonic_mem_sphericalHarmonicLp {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ (gegenbauerHarmonic n v) ∈
      sphericalHarmonicLp d n :=
  mem_sphericalHarmonicLp_iff.mpr
    ⟨gegenbauerHarmonic n v, gegenbauerHarmonic_mem_sphericalHarmonicSubmodule hd n v, rfl⟩

/-- Zonal reproducing $L^2(\mathbb{S}^{d-1}, \mu)$-inner product formula:
$\langle P_n^{\mathbf{u}}, P_n^{\mathbf{v}} \rangle = \frac{\sigma_d}{N_n}
P_n(\langle \mathbf{u}, \mathbf{v} \rangle)$ for `2 ≤ d` and `n : ℕ`. -/
theorem inner_toLp_gegenbauerHarmonic {d : ℕ} (hd : 2 ≤ d) (n : ℕ)
    (u v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ⟪ContinuousMap.toLp 2 (sphereMeasure d) ℝ (gegenbauerHarmonic n u),
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ (gegenbauerHarmonic n v)⟫_ℝ =
      (sphereSurfaceArea d / (sphericalHarmonicDim d n : ℝ)) *
        (gegenbauerNormPoly d n).eval
          ⟪(u : EuclideanSpace ℝ (Fin d)), (v : EuclideanSpace ℝ (Fin d))⟫_ℝ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have hpos : (sphericalHarmonicDim d n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (sphericalHarmonicDim_pos hd n).ne'
  rw [L2.inner_def]
  have hmul : ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ⟪(ContinuousMap.toLp 2 (sphereMeasure d) ℝ (gegenbauerHarmonic n u) :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x,
        (ContinuousMap.toLp 2 (sphereMeasure d) ℝ (gegenbauerHarmonic n v) :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x⟫_ℝ ∂sphereMeasure d =
      ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        gegenbauerHarmonic n u x * gegenbauerHarmonic n v x ∂sphereMeasure d := by
    refine integral_congr_ae ?_
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d)
        (gegenbauerHarmonic n u),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d)
        (gegenbauerHarmonic n v)] with x hx1 hx2
    simp only [hx1, hx2, RCLike.inner_apply, starRingEnd_apply, star_trivial, mul_comm]
  rw [hmul, sphereMeasure_eq_smul_uniformSphereMeasure (by omega : 1 ≤ d),
    integral_smul_measure, ENNReal.toReal_ofReal (sphereSurfaceArea_pos d).le, smul_eq_mul]
  let Zv : MvPolynomial.sphericalHarmonicSubmodule (Fin d) n :=
    ⟨gegenbauerHarmonic n v, gegenbauerHarmonic_mem_sphericalHarmonicSubmodule hd n v⟩
  have hZ : ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      gegenbauerHarmonic n u x * gegenbauerHarmonic n v x
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
      (sphericalHarmonicDim d n : ℝ)⁻¹ *
        ∫ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
          (MvPolynomial.zonalHarmonic n u : C(_, ℝ)) x * (Zv : C(_, ℝ)) x
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only [Zv]
    rw [zonalHarmonic_eq_sphericalHarmonicDim_smul_gegenbauerHarmonic hd n u x,
      ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]
  rw [hZ, MvPolynomial.integral_zonalHarmonic_mul]
  change sphereSurfaceArea d * ((sphericalHarmonicDim d n : ℝ)⁻¹ * gegenbauerHarmonic n v u) = _
  rw [gegenbauerHarmonic_apply, real_inner_comm (v : EuclideanSpace ℝ (Fin d)) u]
  ring

private lemma span_gegenbauerHarmonic_eq_top {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Submodule.span ℝ (Set.range fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (⟨gegenbauerHarmonic n v,
        gegenbauerHarmonic_mem_sphericalHarmonicSubmodule hd n v⟩ :
          MvPolynomial.sphericalHarmonicSubmodule (Fin d) n)) = ⊤ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let eqv := MvPolynomial.sphericalHarmonicEquivLp (σ := Fin d) n
  let S : Submodule ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) :=
    Submodule.span ℝ (Set.range fun v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
      (⟨gegenbauerHarmonic n v,
        gegenbauerHarmonic_mem_sphericalHarmonicSubmodule hd n v⟩ :
          MvPolynomial.sphericalHarmonicSubmodule (Fin d) n))
  let W : Submodule ℝ (MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n) :=
    S.map eqv.toLinearMap
  suffices hW : W = ⊤ by
    refine eq_top_iff.mpr fun y _ ↦ ?_
    have hy : eqv y ∈ W := hW ▸ Submodule.mem_top
    rcases Submodule.mem_map.mp hy with ⟨z, hz, hzy⟩
    exact eqv.injective hzy ▸ hz
  rw [← Submodule.orthogonal_eq_bot_iff, eq_bot_iff]
  intro f hf
  rw [Submodule.mem_orthogonal] at hf
  have hf_zero : ∀ v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((eqv.symm f : MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) : C(_, ℝ)) v = 0 := by
    intro v
    have hmem : eqv ⟨gegenbauerHarmonic n v,
        gegenbauerHarmonic_mem_sphericalHarmonicSubmodule hd n v⟩ ∈ W :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨v, rfl⟩)
    have h0 := hf _ hmem
    have hZ : (eqv (MvPolynomial.zonalHarmonic n v) :
        MvPolynomial.sphericalHarmonicLpSubmodule (Fin d) n) =
        (sphericalHarmonicDim d n : ℝ) •
          eqv ⟨gegenbauerHarmonic n v,
            gegenbauerHarmonic_mem_sphericalHarmonicSubmodule hd n v⟩ := by
      rw [← map_smul]; congr 1; apply Subtype.ext; ext x
      exact zonalHarmonic_eq_sphericalHarmonicDim_smul_gegenbauerHarmonic hd n v x
    have hinner0 : ⟪eqv (MvPolynomial.zonalHarmonic n v), f⟫_ℝ = 0 := by
      rw [hZ, inner_smul_left, h0, mul_zero]
    rw [← eqv.apply_symm_apply f,
      MvPolynomial.inner_sphericalHarmonicEquivLp_zonalHarmonic] at hinner0
    exact hinner0
  have hY0 : eqv.symm f = 0 := Subtype.ext (ContinuousMap.ext hf_zero)
  simpa using congrArg eqv hY0

/-- Zonal basis existence: for `2 ≤ d` and `n : ℕ`, there exist $N_n$ vectors
$\mathbf{v}_1, \dots, \mathbf{v}_{N_n} \in \mathbb{S}^{d-1}$ such that the zonal functions
$P_n^{\mathbf{v}_i}$ form a basis of $\mathcal{H}_n$. -/
theorem exists_basis_gegenbauerHarmonic {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∃ (v : Fin (sphericalHarmonicDim d n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
      (b : Module.Basis (Fin (sphericalHarmonicDim d n)) ℝ
        (MvPolynomial.sphericalHarmonicSubmodule (Fin d) n)),
      ∀ i, (b i : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) =
        gegenbauerHarmonic n (v i) := by
  let gen : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 →
      MvPolynomial.sphericalHarmonicSubmodule (Fin d) n := fun v ↦
    ⟨gegenbauerHarmonic n v, gegenbauerHarmonic_mem_sphericalHarmonicSubmodule hd n v⟩
  obtain ⟨κ, a, _, hspan, hli⟩ := exists_linearIndependent' ℝ gen
  have hspan_top : Submodule.span ℝ (Set.range (gen ∘ a)) = ⊤ :=
    hspan.trans (span_gegenbauerHarmonic_eq_top hd n)
  let bκ : Module.Basis κ ℝ (MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) :=
    Module.Basis.mk hli hspan_top.ge
  have : Finite κ := Module.Basis.finite_index_of_rank_lt_aleph0 bκ (Module.rank_lt_aleph0 ℝ _)
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = sphericalHarmonicDim d n := by
    rw [← Module.finrank_eq_card_basis bκ, finrank_sphericalHarmonicSubmodule_eq hd n]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, bκ.reindex e, fun i ↦ ?_⟩
  rw [Module.Basis.reindex_apply]
  dsimp only [bκ]
  rw [Module.Basis.mk_apply]
  rfl

/-- Choice of `N_n` directions on $\mathbb{S}^{d-1}$ producing a basis $\{P_n^{\mathbf{v}_i}\}$
of $\mathcal{H}_n$. -/
def gegenbauerBasisVecs {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Fin (sphericalHarmonicDim d n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  (exists_basis_gegenbauerHarmonic hd n).choose

/-- Basis $\{P_n^{\mathbf{v}_i}\}_{i \in \mathrm{Fin}\,N_n}$ of
`MvPolynomial.sphericalHarmonicSubmodule (Fin d) n` indexed by `gegenbauerBasisVecs hd n`. -/
def gegenbauerBasis {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Module.Basis (Fin (sphericalHarmonicDim d n)) ℝ
      (MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) :=
  (exists_basis_gegenbauerHarmonic hd n).choose_spec.choose

@[simp, grind =]
theorem coe_gegenbauerBasis {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (i : Fin (sphericalHarmonicDim d n)) :
    ((gegenbauerBasis hd n i : MvPolynomial.sphericalHarmonicSubmodule (Fin d) n) :
      C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) =
      gegenbauerHarmonic n (gegenbauerBasisVecs hd n i) :=
  (exists_basis_gegenbauerHarmonic hd n).choose_spec.choose_spec i

/-- Basis $\{P_n^{\mathbf{v}_i}\}_{i \in \mathrm{Fin}\,N_n}$ transferred to
`sphericalHarmonicLp d n`. -/
def gegenbauerLpBasis {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    Module.Basis (Fin (sphericalHarmonicDim d n)) ℝ (sphericalHarmonicLp d n) :=
  (gegenbauerBasis hd n).map (sphericalHarmonicLpEquiv d n)

@[simp, grind =]
theorem coe_gegenbauerLpBasis {d : ℕ} (hd : 2 ≤ d) (n : ℕ) (i : Fin (sphericalHarmonicDim d n)) :
    (gegenbauerLpBasis hd n i : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) =
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (gegenbauerHarmonic n (gegenbauerBasisVecs hd n i)) := by
  rw [gegenbauerLpBasis, Module.Basis.map_apply, coe_sphericalHarmonicLpEquiv, coe_gegenbauerBasis]

/-- Pairwise orthogonality: the degree-$n$ spherical harmonic subspaces
`sphericalHarmonicLp d n` form an orthogonal family in $L^2(\mathbb{S}^{d-1}, \mu)$. -/
theorem orthogonalFamily_sphericalHarmonicLp (d : ℕ) :
    OrthogonalFamily ℝ (fun n ↦ sphericalHarmonicLp d n)
      (fun n ↦ (sphericalHarmonicLp d n).subtypeₗᵢ) := by
  intro a b hab x y
  exact MvPolynomial.orthogonalFamily_sphericalHarmonicToSphereLpSubmodule hab x y

/-- Orthogonal completeness: the orthogonal complement of $\bigoplus_{n \ge 0} \mathcal{H}_n$
in $L^2(\mathbb{S}^{d-1}, \mu)$ is trivial (`1 ≤ d`, in particular `2 ≤ d`). -/
theorem orthogonal_iSup_sphericalHarmonicLp_eq_bot {d : ℕ} (hd : 1 ≤ d) :
    (⨆ n : ℕ, sphericalHarmonicLp d n)ᗮ = ⊥ := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  exact MvPolynomial.orthogonal_iSup_sphericalHarmonicToSphereLpSubmodule_eq_bot

/-- Topological density: $\bigoplus_{n \ge 0} \mathcal{H}_n$ is dense in
$L^2(\mathbb{S}^{d-1}, \mu)$ (`1 ≤ d`, in particular `2 ≤ d`). -/
theorem topologicalClosure_iSup_sphericalHarmonicLp {d : ℕ} (hd : 1 ≤ d) :
    (⨆ n : ℕ, sphericalHarmonicLp d n).topologicalClosure = ⊤ := by
  rw [← Submodule.orthogonal_orthogonal_eq_closure, orthogonal_iSup_sphericalHarmonicLp_eq_bot hd]
  simp

/-- Degree-$0$ spherical harmonics $\mathcal{H}_0$ coincide with the $L^2(\mathbb{S}^{d-1}, \mu)$
span of the constant function $1$ (`1 ≤ d`, in particular `2 ≤ d`). -/
theorem sphericalHarmonicLp_zero_eq_span_one {d : ℕ} (hd : 1 ≤ d) :
    sphericalHarmonicLp d 0 =
      Submodule.span ℝ {ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1} := by
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  have : NeZero d := ⟨by omega⟩
  let v1 : MeasureTheory.Lp ℝ 2 (sphereMeasure d) :=
    ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1
  have hone : v1 ∈ sphericalHarmonicLp d 0 := by
    refine mem_sphericalHarmonicLp_iff.mpr ⟨1, ?_, rfl⟩
    simpa using MvPolynomial.sphereEval_one_mem_sphericalHarmonicSubmodule_zero (σ := Fin d)
  have hle : Submodule.span ℝ ({v1} : Set (MeasureTheory.Lp ℝ 2 (sphereMeasure d))) ≤
      sphericalHarmonicLp d 0 :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hone)
  have hne : v1 ≠ 0 := by
    intro h0
    have h0' : ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) =
        ContinuousMap.toLp 2 (sphereMeasure d) ℝ 0 :=
      h0.trans (map_zero _).symm
    have heq := ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) (sphereMeasure d) h0'
    have hpt : (1 : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ))
        (northPole d) = 0 := by rw [heq]; rfl
    simp at hpt
  have hfin1 : Module.finrank ℝ
      (Submodule.span ℝ ({v1} : Set (MeasureTheory.Lp ℝ 2 (sphereMeasure d)))) = 1 :=
    finrank_span_singleton hne
  have hfin0 : Module.finrank ℝ (sphericalHarmonicLp d 0) = 1 := by
    rw [← (sphericalHarmonicLpEquiv d 0).finrank_eq,
      MvPolynomial.finrank_sphericalHarmonicSubmodule,
      MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Nat.multichoose_zero_right]
  exact (Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin1, hfin0])).symm

end SphericalHarmonicsLemma2_1

end Papers.arxiv_2501_13522

end
