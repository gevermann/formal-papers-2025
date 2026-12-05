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

public import PaperLib.MeasureTheory.Group.SpecialOrthogonal
public import TauCeti.Topology.Baire.KuratowskiUlam

import Mathlib.Topology.Baire.LocallyCompactRegular
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.Topology.Algebra.OrthogonalGroup

/-!
# Fractional and Measurable Divisibility of Spheres under Rotations

This module develops the foundational measure-theoretic, topological, and operator-theoretic
definitions for fractional and measurable divisibility of the Euclidean unit sphere
$\mathbb{S}^{d-1}$ under $r$-tuples of rotations in $\mathrm{SO}(d)$, together with the Baire and
Haar genericity threshold functions $f^{\mathrm{top}}(d, r)$ and $f^{\mathrm{Haar}}(d, r)$ and
auxiliary formulas from the spherical-harmonics preliminaries of Grebík, Ikenmeyer, and Pikhurko
(`arXiv:2501.13522v2`).

## Main declarations

- `Papers.arxiv_2501_13522.sphereMeasure`,
  `Papers.arxiv_2501_13522.sphereSurfaceArea`,
  `Papers.arxiv_2501_13522.sphereMeasure_eq_comap_euclideanHausdorffMeasure`,
  `Papers.arxiv_2501_13522.measurePreserving_actSphere_sphereMeasure`: the $(d-1)$-dimensional
  spherical measure $\mu$ on $\mathbb{S}^{d-1}$, its total surface area
  $\sigma_d = 2\pi^{d/2}/\Gamma(d/2)$, identification with Hausdorff measure, and $\mathrm{SO}(d)$
  invariance.
- `Papers.arxiv_2501_13522.productHaarProbMeasure`,
  `Papers.arxiv_2501_13522.perfectSpace_soProd`,
  `Papers.arxiv_2501_13522.nullSingletonClass_productHaarProbMeasure`,
  `Papers.arxiv_2501_13522.not_isMeagre_univ_soProd`: normalized product Haar probability
  measure, perfect-space topology, atomlessness, and Baire non-meagerness on $\mathrm{SO}(d)^r$.
- `Papers.arxiv_2501_13522.rotActFun`, `Papers.arxiv_2501_13522.rotActLp`: the left shift
  action $(\gamma \cdot f)(v) = f(\gamma^{-1} v)$ on functions on $\mathbb{S}^{d-1}$ and its
  unitary action on $L^2(\mathbb{S}^{d-1}, \mu)$.
- `Papers.arxiv_2501_13522.IsFractionallyDivisible`,
  `Papers.arxiv_2501_13522.isFractionallyDivisible_iff_exists_not_ae_const`,
  `Papers.arxiv_2501_13522.isFractionallyDivisible_iff_exists_ae_sum_eq_one_lp`,
  `Papers.arxiv_2501_13522.IsMeasurablyDivisible`,
  `Papers.arxiv_2501_13522.IsMeasurablyDivisible.isFractionallyDivisible`: fractional and
  measurable $\gamma$-divisibility of $\mathbb{S}^{d-1}$ and the implication from measurable to
  fractional divisibility for $d, r \ge 2$.
- `Papers.arxiv_2501_13522.joinTuple`, `Papers.arxiv_2501_13522.divisibilitySection`,
  `Papers.arxiv_2501_13522.ftop`, `Papers.arxiv_2501_13522.fmeas`: tuple concatenation
  homeomorphism $\mathrm{SO}(d)^\ell \times \mathrm{SO}(d)^{r-\ell} \simeq \mathrm{SO}(d)^r$,
  fractional-divisibility sections $\mathcal{D}_{d,r}(\gamma')$, and the topological and Haar
  threshold functions $f^{\mathrm{top}}(d, r)$ and $f^{\mathrm{Haar}}(d, r)$, together with
  Kuratowski–Ulam and Fubini–Tonelli section monotonicity.
- `Papers.arxiv_2501_13522.axisDensity`,
  `Papers.arxiv_2501_13522.sphericalHarmonicDim`: coordinate-projection density $\rho(t)$ on
  $(-1, 1)$ and the dimension $N_n = \binom{d+n-1}{n} - \binom{d+n-3}{n-2}$ of degree-$n$ spherical
  harmonics on $\mathbb{S}^{d-1}$.

## Source correspondence

- Section 1 (equation (1.1) and definitions): `sphereMeasure`, `productHaarProbMeasure`,
  `rotActFun`, `rotActLp`, `IsFractionallyDivisible`,
  `isFractionallyDivisible_iff_exists_not_ae_const`,
  `isFractionallyDivisible_iff_exists_ae_sum_eq_one_lp`, `IsMeasurablyDivisible`,
  `IsMeasurablyDivisible.isFractionallyDivisible`, `joinTuple`, `divisibilitySection`, `ftop`,
  `fmeas`.
- Section 2 (equation (2.1) and Lemma 2.1(ii)): `sphereSurfaceArea`, `sphereMeasure_univ`,
  `sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma`, `axisDensity`, `sphericalHarmonicDim`,
  `sphericalHarmonicDim_pos`.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace ENNReal Topology
open MeasureTheory Metric Set

namespace Papers.arxiv_2501_13522

open Matrix.SpecialOrthogonalGroup

/-! ### 1. Spherical Measure and Surface Area on $\mathbb{S}^{d-1}$ -/

section SphericalMeasure

/-- The spherical surface measure $\mu$ on the Euclidean unit sphere
$\mathbb{S}^{d-1} \subseteq \mathbb{R}^d$, defined via `MeasureTheory.Measure.toSphere` of ambient
Lebesgue volume. -/
def sphereMeasure (d : ℕ) : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
  (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere

/-- Definitional characterization of `sphereMeasure`. -/
theorem sphereMeasure_def (d : ℕ) :
    sphereMeasure d = (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere := rfl

/-- `sphereMeasure d` is a finite measure on $\mathbb{S}^{d-1}$. -/
instance instIsFiniteMeasureSphereMeasure (d : ℕ) : IsFiniteMeasure (sphereMeasure d) := by
  rw [sphereMeasure_def]; infer_instance

/-- `sphereMeasure d` assigns positive measure to every nonempty open subset of
$\mathbb{S}^{d-1}$. -/
instance instIsOpenPosMeasureSphereMeasure (d : ℕ) : (sphereMeasure d).IsOpenPosMeasure := by
  rw [sphereMeasure_def]; infer_instance

/-- The total surface area $\sigma_d = |\mathbb{S}^{d-1}|$ of the unit sphere in $\mathbb{R}^d$,
defined via `TauCeti.roundSphereVolume (d - 1)`. -/
def sphereSurfaceArea (d : ℕ) : ℝ := TauCeti.roundSphereVolume (d - 1)

/-- Definitional characterization of `sphereSurfaceArea`. -/
theorem sphereSurfaceArea_def (d : ℕ) :
    sphereSurfaceArea d = TauCeti.roundSphereVolume (d - 1) := rfl

/-- Positivity of `sphereSurfaceArea d`: $0 < \sigma_d$. -/
theorem sphereSurfaceArea_pos (d : ℕ) : 0 < sphereSurfaceArea d :=
  TauCeti.roundSphereVolume_pos (d - 1)

/-- Explicit Gamma-function formula $\sigma_d = 2\pi^{d/2}/\Gamma(d/2)$ for `1 ≤ d`
(in particular for `2 ≤ d`). -/
theorem sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma {d : ℕ} (hd : 1 ≤ d) :
    sphereSurfaceArea d = 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
  rw [sphereSurfaceArea_def, TauCeti.roundSphereVolume_eq_two_mul_pi_rpow_div_Gamma]
  have hd' : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel hd
  rw [hd']

/-- Total spherical measure of $\mathbb{S}^{d-1}$ equals `ENNReal.ofReal (sphereSurfaceArea d)`
for `1 ≤ d` (in particular for `2 ≤ d`). -/
theorem sphereMeasure_univ {d : ℕ} (hd : 1 ≤ d) :
    sphereMeasure d Set.univ = ENNReal.ofReal (sphereSurfaceArea d) := by
  rw [sphereMeasure_def, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin,
    sphereSurfaceArea_eq_two_mul_pi_rpow_div_Gamma hd]

/-- `sphereMeasure d` agrees with the pullback to $\mathbb{S}^{d-1}$ of the normalized
$(d-1)$-dimensional Euclidean Hausdorff measure $\mu_{H,E}^{d-1}$ on $\mathbb{R}^d$. -/
theorem sphereMeasure_eq_comap_euclideanHausdorffMeasure (d : ℕ) :
    sphereMeasure d = (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).comap (↑) := by
  rw [sphereMeasure_def, TauCeti.toSphere_volume_eq_comap_euclideanHausdorffMeasure,
    finrank_euclideanSpace_fin]

/-- Scaling relation between `sphereMeasure d` and `uniformSphereMeasure` for `1 ≤ d`. -/
theorem sphereMeasure_eq_smul_uniformSphereMeasure {d : ℕ} (hd : 1 ≤ d) :
    sphereMeasure d = ENNReal.ofReal (sphereSurfaceArea d) •
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
  rw [← sphereMeasure_univ hd, TauCeti.Probability.uniformSphereMeasure_def, sphereMeasure_def,
    smul_smul, ENNReal.mul_inv_cancel
      (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _)) (measure_ne_top _ _),
    one_smul]

/-- Every rotation $g \in \mathrm{SO}(d)$ preserves the spherical measure `sphereMeasure d`. -/
theorem measurePreserving_actSphere_sphereMeasure {d : ℕ}
    (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    MeasurePreserving (actSphere g) (sphereMeasure d) (sphereMeasure d) where
  measurable := (continuous_actSphere_right g).measurable
  map_eq := by
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · have : IsEmpty (Metric.sphere (0 : EuclideanSpace ℝ (Fin 0)) 1) :=
        ⟨fun x ↦ by simpa [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0] using x.2⟩
      ext s
      simp [Set.eq_empty_of_isEmpty s]
    · rw [sphereMeasure_eq_smul_uniformSphereMeasure hd, Measure.map_smul,
        (measurePreserving_actSphere g).map_eq]
      exact (continuous_actSphere_right g).measurable.aemeasurable

end SphericalMeasure

/-! ### 2. Product Haar Probability Measure and Topology on $\mathrm{SO}(d)^r$ -/

section ProductHaar

/-- Normalized product Haar probability measure on $\mathrm{SO}(d)^r$, defined as the finite
product of `haarProbMeasure d` across `Fin r`. -/
def productHaarProbMeasure (d r : ℕ) :
    Measure (Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  Measure.pi fun _ ↦ haarProbMeasure d

/-- Definitional characterization of `productHaarProbMeasure`. -/
theorem productHaarProbMeasure_def (d r : ℕ) :
    productHaarProbMeasure d r = Measure.pi fun _ ↦ haarProbMeasure d := rfl

/-- `productHaarProbMeasure d r` is a probability measure on $\mathrm{SO}(d)^r$. -/
instance instIsProbabilityMeasureProductHaarProbMeasure (d r : ℕ) :
    IsProbabilityMeasure (productHaarProbMeasure d r) := by
  rw [productHaarProbMeasure_def]; infer_instance

/-- `productHaarProbMeasure d r` is a Haar measure on $\mathrm{SO}(d)^r$. -/
instance instIsHaarMeasureProductHaarProbMeasure (d r : ℕ) :
    (productHaarProbMeasure d r).IsHaarMeasure := by
  rw [productHaarProbMeasure_def]; infer_instance

/-- `productHaarProbMeasure d r` coincides with `Measure.haarMeasure ⊤` on $\mathrm{SO}(d)^r$. -/
theorem productHaarProbMeasure_eq_haarMeasure_top (d r : ℕ) :
    productHaarProbMeasure d r = Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts
        (Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)) :=
  Measure.isMulLeftInvariant_eq_of_measure_univ_eq _ _ <| by
    rw [measure_univ, ← TopologicalSpace.PositiveCompacts.coe_top
      (α := Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ), Measure.haarMeasure_self]

private lemma nontrivial_specialOrthogonalGroup_of_two_le {d : ℕ} (hd : 2 ≤ d) :
    Nontrivial (Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  ⟨1, stabilizerEmb hd (so2Rotation Real.pi), fun h ↦
    so2Rotation_pi_ne_one (stabilizerEmb_injective hd (by simpa using h.symm))⟩

/-- For `2 ≤ d` and `1 ≤ r`, $\mathrm{SO}(d)^r$ is a perfect topological space. -/
theorem perfectSpace_soProd {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    PerfectSpace (Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) := by
  have : Nontrivial (Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
    nontrivial_specialOrthogonalGroup_of_two_le hd
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  infer_instance

/-- For `2 ≤ d` and `1 ≤ r`, singletons in $\mathrm{SO}(d)^r$ have product Haar measure zero. -/
theorem nullSingletonClass_productHaarProbMeasure {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r) :
    NullSingletonClass (productHaarProbMeasure d r) := by
  have : PerfectSpace (Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
    perfectSpace_soProd hd hr
  infer_instance

/-- `Set.univ` is not meagre in the compact Hausdorff group $\mathrm{SO}(d)^r$. -/
theorem not_isMeagre_univ_soProd (d r : ℕ) :
    ¬ IsMeagre (Set.univ : Set (Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)) :=
  not_isMeagre_of_isOpen isOpen_univ Set.univ_nonempty

end ProductHaar

/-! ### 3. Left Shift Action on Functions and on $L^2(\mathbb{S}^{d-1}, \mu)$ -/

section ShiftAction

/-- Left shift action $(\gamma \cdot f)(v) = f(\gamma^{-1} \cdot v)$ of
$\gamma \in \mathrm{SO}(d)$ on real-valued functions on $\mathbb{S}^{d-1}$. -/
def rotActFun {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : ℝ :=
  f (actSphere g⁻¹ v)

/-- Definitional characterization of `rotActFun`. -/
theorem rotActFun_def {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    rotActFun g f = fun v ↦ f (actSphere g⁻¹ v) := rfl

@[simp, grind =]
theorem rotActFun_apply {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
    (v : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    rotActFun g f v = f (actSphere g⁻¹ v) := rfl

/-- The identity matrix acts trivially under `rotActFun`. -/
@[simp, grind =]
theorem rotActFun_one {d : ℕ} (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    rotActFun (1 : Matrix.specialOrthogonalGroup (Fin d) ℝ) f = f := by
  ext v; simp

/-- Left group action law `(g₁ * g₂) · f = g₁ · (g₂ · f)` for `rotActFun`. -/
theorem rotActFun_mul {d : ℕ} (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    rotActFun (g₁ * g₂) f = rotActFun g₁ (rotActFun g₂ f) := by
  ext v; simp [actSphere_mul]

@[simp, grind =]
theorem rotActFun_add {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f₁ f₂ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    rotActFun g (f₁ + f₂) = rotActFun g f₁ + rotActFun g f₂ := rfl

@[simp, grind =]
theorem rotActFun_smul {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) (c : ℝ)
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) :
    rotActFun g (c • f) = c • rotActFun g f := rfl

/-- `rotActFun g` preserves continuity of functions on $\mathbb{S}^{d-1}$. -/
@[continuity, fun_prop]
theorem continuous_rotActFun {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ} (hf : Continuous f) :
    Continuous (rotActFun g f) :=
  hf.comp (continuous_actSphere_right g⁻¹)

/-- Unitary left shift operator `f ↦ (v ↦ f (actSphere g⁻¹ v))` on $L^2(\mathbb{S}^{d-1}, \mu)$,
packaged as a linear isometric equivalence. -/
def rotActLp {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    MeasureTheory.Lp ℝ 2 (sphereMeasure d) ≃ₗᵢ[ℝ] MeasureTheory.Lp ℝ 2 (sphereMeasure d) :=
  LinearIsometryEquiv.ofLinearIsometry
    (Lp.compMeasurePreservingₗᵢ ℝ (actSphere g⁻¹)
      (measurePreserving_actSphere_sphereMeasure g⁻¹))
    (Lp.compMeasurePreservingₗ ℝ (actSphere g)
      (measurePreserving_actSphere_sphereMeasure g))
    (LinearMap.ext fun f ↦ by
      change Lp.compMeasurePreserving (actSphere g⁻¹)
          (measurePreserving_actSphere_sphereMeasure g⁻¹)
          (Lp.compMeasurePreserving (actSphere g)
            (measurePreserving_actSphere_sphereMeasure g) f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hcomp : actSphere g ∘ actSphere g⁻¹ = id := funext (actSphere_actSphere_inv g)
      simp_rw [hcomp]
      exact Lp.compMeasurePreserving_id_apply f)
    (LinearMap.ext fun f ↦ by
      change Lp.compMeasurePreserving (actSphere g)
          (measurePreserving_actSphere_sphereMeasure g)
          (Lp.compMeasurePreserving (actSphere g⁻¹)
            (measurePreserving_actSphere_sphereMeasure g⁻¹) f) = f
      rw [← Lp.compMeasurePreserving_comp_apply]
      have hcomp : actSphere g⁻¹ ∘ actSphere g = id := funext (actSphere_inv_actSphere g)
      simp_rw [hcomp]
      exact Lp.compMeasurePreserving_id_apply f)

/-- Definitional characterization of `rotActLp g` via `Lp.compMeasurePreserving`. -/
theorem rotActLp_def {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
    rotActLp g f = Lp.compMeasurePreserving (actSphere g⁻¹)
      (measurePreserving_actSphere_sphereMeasure g⁻¹) f := rfl

@[simp]
theorem rotActLp_symm {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    (rotActLp g).symm = rotActLp g⁻¹ := by
  apply LinearIsometryEquiv.ext; intro f
  apply (rotActLp g).injective
  rw [LinearIsometryEquiv.apply_symm_apply, rotActLp_def, rotActLp_def,
    ← Lp.compMeasurePreserving_comp_apply]
  have hcomp : actSphere g⁻¹⁻¹ ∘ actSphere g⁻¹ = id := funext fun v ↦ by simp
  simp_rw [hcomp]
  exact (Lp.compMeasurePreserving_id_apply f).symm

/-- The identity matrix acts as the identity isometric equivalence on
$L^2(\mathbb{S}^{d-1}, \mu)$. -/
@[simp]
theorem rotActLp_one {d : ℕ} :
    rotActLp (1 : Matrix.specialOrthogonalGroup (Fin d) ℝ) = LinearIsometryEquiv.refl ℝ _ := by
  apply LinearIsometryEquiv.ext; intro f
  rw [rotActLp_def]
  have hone : actSphere (1 : Matrix.specialOrthogonalGroup (Fin d) ℝ)⁻¹ = id :=
    funext fun v ↦ by simp
  simp_rw [hone]
  exact Lp.compMeasurePreserving_id_apply f

/-- Composition law for `rotActLp`: `rotActLp (g₁ * g₂)` applies `rotActLp g₂` followed by
`rotActLp g₁`. -/
theorem rotActLp_mul {d : ℕ} (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    rotActLp (g₁ * g₂) = (rotActLp g₂).trans (rotActLp g₁) := by
  apply LinearIsometryEquiv.ext; intro f
  rw [LinearIsometryEquiv.trans_apply, rotActLp_def, rotActLp_def, rotActLp_def,
    ← Lp.compMeasurePreserving_comp_apply]
  have hcomp : actSphere (g₁ * g₂)⁻¹ = actSphere g₂⁻¹ ∘ actSphere g₁⁻¹ :=
    funext fun v ↦ by simp [actSphere_mul]
  simp_rw [hcomp]

@[simp, grind =]
theorem rotActLp_mul_apply {d : ℕ} (g₁ g₂ : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
    rotActLp (g₁ * g₂) f = rotActLp g₁ (rotActLp g₂ f) := by
  rw [rotActLp_mul, LinearIsometryEquiv.trans_apply]

/-- Almost-everywhere agreement of `rotActLp g f` with the pointwise shift `rotActFun g f`. -/
theorem rotActLp_ae_eq {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
    (rotActLp g f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
      rotActFun g f :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_actSphere_sphereMeasure g⁻¹)

/-- Action of `rotActLp g` on `MemLp.toLp` representatives. -/
theorem rotActLp_toLp {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ}
    (hf : MemLp f 2 (sphereMeasure d)) :
    rotActLp g (hf.toLp f) =
      (hf.comp_measurePreserving (measurePreserving_actSphere_sphereMeasure g⁻¹)).toLp
        (rotActFun g f) := rfl

/-- Action of `rotActLp g` on `ContinuousMap.toLp` embeddings of continuous functions on
$\mathbb{S}^{d-1}$. -/
@[simp]
theorem rotActLp_continuousMapToLp {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ)) :
    rotActLp g (ContinuousMap.toLp 2 (sphereMeasure d) ℝ f) =
      ContinuousMap.toLp 2 (sphereMeasure d) ℝ
        ⟨rotActFun g f, continuous_rotActFun g f.continuous⟩ := by
  let fg : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1, ℝ) :=
    ⟨rotActFun g f, continuous_rotActFun g f.continuous⟩
  rw [Lp.ext_iff]
  refine (rotActLp_ae_eq g _).trans ?_
  have hcomp := (measurePreserving_actSphere_sphereMeasure g⁻¹).quasiMeasurePreserving.ae_eq_comp
    (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d) f)
  exact hcomp.trans (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d) fg).symm

/-- `rotActLp g` preserves the $L^2(\mathbb{S}^{d-1}, \mu)$ inner product. -/
theorem inner_rotActLp {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f₁ f₂ : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
    ⟪rotActLp g f₁, rotActLp g f₂⟫_ℝ = ⟪f₁, f₂⟫_ℝ :=
  (rotActLp g).inner_map_map f₁ f₂

/-- Adjoint identity $\langle \gamma \cdot f_1, f_2 \rangle =
\langle f_1, \gamma^{-1} \cdot f_2 \rangle$ on $L^2(\mathbb{S}^{d-1}, \mu)$. -/
theorem adjoint_rotActLp {d : ℕ} (g : Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (f₁ f₂ : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
    ⟪rotActLp g f₁, f₂⟫_ℝ = ⟪f₁, rotActLp g⁻¹ f₂⟫_ℝ := by
  rw [← inner_rotActLp g⁻¹, ← rotActLp_symm, LinearIsometryEquiv.symm_apply_apply, rotActLp_symm]

end ShiftAction

/-! ### 4. Fractional and Measurable Divisibility and Genericity Thresholds -/

section Divisibility

/-- An $r$-tuple $\gamma = (\gamma_1, \dots, \gamma_r) \in \mathrm{SO}(d)^r$ **fractionally
divides** $\mathbb{S}^{d-1}$ ($\gamma \in \mathcal{D}_{d,r}$) if there exists
$f \in L^2(\mathbb{S}^{d-1}, \mu)$ whose shifts $\sum_{i=1}^r \gamma_i \cdot f$ equal $1$
$\mu$-a.e. and which differs from $1/r$ on a set of positive spherical measure. -/
def IsFractionallyDivisible (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) : Prop :=
  ∃ f : MeasureTheory.Lp ℝ 2 (sphereMeasure d),
    (∀ᵐ x ∂sphereMeasure d,
      (∑ i : Fin r,
        (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x) = 1) ∧
    0 < sphereMeasure d
      {x | (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x ≠ 1 / (r : ℝ)}

/-- Definitional characterization of `IsFractionallyDivisible`. -/
theorem isFractionallyDivisible_def (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsFractionallyDivisible d r γ ↔
      ∃ f : MeasureTheory.Lp ℝ 2 (sphereMeasure d),
        (∀ᵐ x ∂sphereMeasure d,
          (∑ i : Fin r,
            (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x) = 1) ∧
        0 < sphereMeasure d
          {x | (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x ≠ 1 / (r : ℝ)} :=
  Iff.rfl

/-- For `2 ≤ d` and `1 ≤ r`, fractional $\gamma$-divisibility is equivalent to the existence of
$f \in L^2(\mathbb{S}^{d-1}, \mu)$ that is not $\mu$-a.e. constant and whose shifts sum to $1$
$\mu$-a.e. -/
theorem isFractionallyDivisible_iff_exists_not_ae_const {d r : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ r)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsFractionallyDivisible d r γ ↔
      ∃ f : MeasureTheory.Lp ℝ 2 (sphereMeasure d),
        (∀ᵐ x ∂sphereMeasure d,
          (∑ i : Fin r,
            (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x) = 1) ∧
        ¬ ∃ c : ℝ,
          (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
            fun _ ↦ c := by
  have : NeZero (sphereMeasure d) := ⟨by
    have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
      Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
    rw [sphereMeasure_def]; exact Measure.toSphere_ne_zero _⟩
  constructor
  · rintro ⟨f, hsum, hpos⟩
    refine ⟨f, hsum, fun ⟨c, hfc⟩ ↦ ?_⟩
    have hrot_c : ∀ i : Fin r,
        (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ)
          =ᵐ[sphereMeasure d] fun _ ↦ c := fun i ↦
      (rotActLp_ae_eq (γ i) f).trans <|
        (measurePreserving_actSphere_sphereMeasure (γ i)⁻¹).quasiMeasurePreserving.ae_eq_comp hfc
    have hsum_c : ∀ᵐ x ∂sphereMeasure d,
        (∑ i : Fin r,
          (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x) =
          (r : ℝ) * c := by
      filter_upwards [ae_all_iff.mpr hrot_c] with x hx; simp [hx]
    have hae_eq : ∀ᵐ x ∂sphereMeasure d, x = x ∧ (r : ℝ) * c = 1 := by
      filter_upwards [hsum, hsum_c] with x hx1 hx2; exact ⟨rfl, by linarith⟩
    obtain ⟨_, -, hrc⟩ := hae_eq.exists
    have hce : c = 1 / (r : ℝ) := by
      have hr0 : (r : ℝ) ≠ 0 := by positivity
      field_simp; linarith
    subst hce
    exact hpos.ne' (ae_iff.mp hfc)
  · rintro ⟨f, hsum, hnc⟩
    exact ⟨f, hsum, pos_iff_ne_zero.mpr fun h0 ↦ hnc ⟨1 / (r : ℝ), ae_iff.mpr h0⟩⟩

/-- Reformulation of `IsFractionallyDivisible` with the sum identity expressed directly in
$L^2(\mathbb{S}^{d-1}, \mu)$ against `ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1`. -/
theorem isFractionallyDivisible_iff_exists_ae_sum_eq_one_lp {d r : ℕ}
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsFractionallyDivisible d r γ ↔
      ∃ f : MeasureTheory.Lp ℝ 2 (sphereMeasure d),
        ∑ i : Fin r, rotActLp (γ i) f = ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1 ∧
        0 < sphereMeasure d
          {x | (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x ≠ 1 / (r : ℝ)} := by
  refine exists_congr fun f ↦ and_congr_left fun hpos ↦ ?_
  clear hpos
  rw [Lp.ext_iff]
  have hsum_coe :
      ((∑ i : Fin r, rotActLp (γ i) f : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
        fun x ↦ ∑ i : Fin r,
          (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) x := by
    refine (Lp.coeFn_finsetSum Finset.univ (fun i ↦ rotActLp (γ i) f)).trans ?_
    exact Filter.Eventually.of_forall fun x ↦ by simp
  have hone_coe :
      ((ContinuousMap.toLp 2 (sphereMeasure d) ℝ 1 : MeasureTheory.Lp ℝ 2 (sphereMeasure d)) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
        fun _ ↦ (1 : ℝ) :=
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) (sphereMeasure d) 1
  constructor
  · intro hae
    exact hsum_coe.trans (Filter.EventuallyEq.trans hae hone_coe.symm)
  · intro hlp
    exact hsum_coe.symm.trans (hlp.trans hone_coe)

/-- An $r$-tuple $\gamma = (\gamma_1, \dots, \gamma_r) \in \mathrm{SO}(d)^r$ **measurably divides**
$\mathbb{S}^{d-1}$ if there is a $\mu$-measurable subset $A \subseteq \mathbb{S}^{d-1}$ (in the
$\mu$-completion of the Borel $\sigma$-algebra, formalized via `NullMeasurableSet`) whose
translates $\gamma_1 \cdot A, \dots, \gamma_r \cdot A$ form a pairwise disjoint partition of
$\mathbb{S}^{d-1}$. -/
def IsMeasurablyDivisible (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) : Prop :=
  ∃ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
    NullMeasurableSet A (sphereMeasure d) ∧
    Pairwise (fun i j ↦ Disjoint (actSphere (γ i) '' A) (actSphere (γ j) '' A)) ∧
    (⋃ i : Fin r, actSphere (γ i) '' A) = Set.univ

/-- Definitional characterization of `IsMeasurablyDivisible`. -/
theorem isMeasurablyDivisible_def (d r : ℕ)
    (γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsMeasurablyDivisible d r γ ↔
      ∃ A : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1),
        NullMeasurableSet A (sphereMeasure d) ∧
        Pairwise (fun i j ↦ Disjoint (actSphere (γ i) '' A) (actSphere (γ j) '' A)) ∧
        (⋃ i : Fin r, actSphere (γ i) '' A) = Set.univ :=
  Iff.rfl

/-- For `2 ≤ d` and `2 ≤ r`, measurable $\gamma$-divisibility implies fractional
$\gamma$-divisibility via the indicator function $1_A \in L^2(\mathbb{S}^{d-1}, \mu)$. -/
theorem IsMeasurablyDivisible.isFractionallyDivisible {d r : ℕ} (hd : 2 ≤ d) (hr : 2 ≤ r)
    {γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ}
    (h : IsMeasurablyDivisible d r γ) :
    IsFractionallyDivisible d r γ := by
  obtain ⟨A, hA_meas, hdisj, hunion⟩ := h
  let f : MeasureTheory.Lp ℝ 2 (sphereMeasure d) :=
    (memLp_indicator_const 2 hA_meas (1 : ℝ) (.inr (measure_ne_top (sphereMeasure d) A))).toLp
      (A.indicator fun _ ↦ (1 : ℝ))
  have hf_ae : (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
      A.indicator (fun _ ↦ (1 : ℝ)) := MemLp.coeFn_toLp _
  have hrot_ae : ∀ i : Fin r,
      (rotActLp (γ i) f : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 → ℝ) =ᵐ[sphereMeasure d]
        (actSphere (γ i) '' A).indicator (fun _ ↦ (1 : ℝ)) := fun i ↦ by
    refine (rotActLp_ae_eq (γ i) f).trans ?_
    have hcomp :=
      (measurePreserving_actSphere_sphereMeasure (γ i)⁻¹).quasiMeasurePreserving.ae_eq_comp hf_ae
    refine hcomp.trans (Filter.Eventually.of_forall fun x ↦ ?_)
    have hmem : actSphere (γ i)⁻¹ x ∈ A ↔ x ∈ actSphere (γ i) '' A :=
      ⟨fun hx ↦ ⟨actSphere (γ i)⁻¹ x, hx, actSphere_actSphere_inv (γ i) x⟩,
        by rintro ⟨y, hy, rfl⟩; simpa using hy⟩
    by_cases hx : x ∈ actSphere (γ i) '' A
    · simp [Function.comp_apply, hx, hmem.mpr hx]
    · have hx' : actSphere (γ i)⁻¹ x ∉ A := fun h' ↦ hx (hmem.mp h')
      simp [Function.comp_apply, hx, hx']
  refine ⟨f, ?_, ?_⟩
  · filter_upwards [ae_all_iff.mpr hrot_ae] with x hx
    obtain ⟨i₀, hi₀⟩ := Set.mem_iUnion.mp (hunion.symm ▸ Set.mem_univ x)
    rw [Finset.sum_eq_single i₀ (fun j _ hj ↦ by
      rw [hx j, Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj hj.symm) hi₀)])
      (fun hi₀_u ↦ absurd (Finset.mem_univ i₀) hi₀_u), hx i₀, Set.indicator_of_mem hi₀]
  · have : NeZero (sphereMeasure d) := ⟨by
      have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
        Module.nontrivial_of_finrank_pos (by rw [finrank_euclideanSpace_fin]; omega)
      rw [sphereMeasure_def]; exact Measure.toSphere_ne_zero _⟩
    rw [pos_iff_ne_zero]; intro h0
    have hind_const : A.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[sphereMeasure d] fun _ ↦ 1 / (r : ℝ) :=
      hf_ae.symm.trans (ae_iff.mpr h0)
    obtain ⟨x, hx⟩ := hind_const.exists
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA] at hx
      have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hlt : 1 / (r : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    · rw [Set.indicator_of_notMem hxA] at hx
      have hrpos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
      linarith

/-- Canonical homeomorphism concatenating an $\ell$-tuple and an $(r - \ell)$-tuple of rotations
into an $r$-tuple in $\mathrm{SO}(d)^r$ for `ℓ ≤ r`. -/
def joinTuple {d ℓ r : ℕ} (hℓ : ℓ ≤ r) :
    (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) ×
      (Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ) ≃ₜ
      (Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  (Homeomorph.sumPiEquivProdPi (Fin ℓ) (Fin (r - ℓ))
    (fun _ ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)).symm.trans
    (Homeomorph.piCongrLeft (Y := fun _ ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)
      (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hℓ))))

/-- Definitional characterization of `joinTuple`. -/
theorem joinTuple_def {d ℓ r : ℕ} (hℓ : ℓ ≤ r) :
    joinTuple (d := d) hℓ =
      (Homeomorph.sumPiEquivProdPi (Fin ℓ) (Fin (r - ℓ))
        (fun _ ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)).symm.trans
        (Homeomorph.piCongrLeft (Y := fun _ ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)
          (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hℓ)))) := rfl

@[simp, grind =]
theorem joinTuple_apply_of_lt {d ℓ r : ℕ} (hℓ : ℓ ≤ r)
    (γ₁ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (γ₂ : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {i : Fin r} (hi : i.val < ℓ) :
    joinTuple hℓ (γ₁, γ₂) i = γ₁ ⟨i.val, hi⟩ := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hℓ))
  have he : e (.inl ⟨i.val, hi⟩) = i := by ext; simp [e]
  exact (congrArg (joinTuple hℓ (γ₁, γ₂)) he.symm).trans
    (Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)
      e ((Homeomorph.sumPiEquivProdPi (Fin ℓ) (Fin (r - ℓ))
        (fun _ ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)).symm (γ₁, γ₂)) (.inl ⟨i.val, hi⟩))

@[simp, grind =]
theorem joinTuple_apply_of_le {d ℓ r : ℕ} (hℓ : ℓ ≤ r)
    (γ₁ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (γ₂ : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    {i : Fin r} (hi : ℓ ≤ i.val) :
    joinTuple hℓ (γ₁, γ₂) i = γ₂ ⟨i.val - ℓ, by omega⟩ := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hℓ))
  have he : e (.inr ⟨i.val - ℓ, by omega⟩) = i := by ext; simp [e]; omega
  exact (congrArg (joinTuple hℓ (γ₁, γ₂)) he.symm).trans
    (Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)
      e ((Homeomorph.sumPiEquivProdPi (Fin ℓ) (Fin (r - ℓ))
        (fun _ ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)).symm (γ₁, γ₂))
      (.inr ⟨i.val - ℓ, by omega⟩))

/-- `joinTuple hℓ` is measure-preserving from the product of `productHaarProbMeasure d ℓ` and
`productHaarProbMeasure d (r - ℓ)` onto `productHaarProbMeasure d r`. -/
theorem measurePreserving_joinTuple {d ℓ r : ℕ} (hℓ : ℓ ≤ r) :
    MeasurePreserving (joinTuple (d := d) hℓ)
      ((productHaarProbMeasure d ℓ).prod (productHaarProbMeasure d (r - ℓ)))
      (productHaarProbMeasure d r) := by
  let e := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hℓ))
  have hmp1 : MeasurePreserving
      (MeasurableEquiv.sumPiEquivProdPi
        (fun _ : Fin ℓ ⊕ Fin (r - ℓ) ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ)).symm
      ((productHaarProbMeasure d ℓ).prod (productHaarProbMeasure d (r - ℓ)))
      (Measure.pi fun _ : Fin ℓ ⊕ Fin (r - ℓ) ↦ haarProbMeasure d) :=
    measurePreserving_sumPiEquivProdPi_symm (fun _ ↦ haarProbMeasure d)
  have hmp2 : MeasurePreserving
      (MeasurableEquiv.piCongrLeft
        (fun _ : Fin r ↦ Matrix.specialOrthogonalGroup (Fin d) ℝ) e)
      (Measure.pi fun _ : Fin ℓ ⊕ Fin (r - ℓ) ↦ haarProbMeasure d)
      (productHaarProbMeasure d r) :=
    measurePreserving_piCongrLeft (fun _ : Fin r ↦ haarProbMeasure d) e
  exact hmp2.comp hmp1

/-- Associativity of nested `joinTuple` concatenations for `ℓ ≤ ℓ' ≤ r`. -/
theorem joinTuple_assoc {d ℓ ℓ' r : ℕ} (hℓ : ℓ ≤ ℓ') (hℓ' : ℓ' ≤ r)
    (γ₁ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (γ₂ : Fin (ℓ' - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (γ₃ : Fin (r - ℓ') → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    joinTuple hℓ' (joinTuple hℓ (γ₁, γ₂), γ₃) =
      joinTuple (hℓ.trans hℓ')
        (γ₁, joinTuple (by omega : ℓ' - ℓ ≤ r - ℓ) (γ₂, fun i ↦ γ₃ ⟨i.val, by omega⟩)) := by
  funext i
  by_cases hi1 : i.val < ℓ
  · rw [joinTuple_apply_of_lt hℓ' _ _ (lt_of_lt_of_le hi1 hℓ), joinTuple_apply_of_lt hℓ _ _ hi1,
      joinTuple_apply_of_lt (hℓ.trans hℓ') _ _ hi1]
  · have hi1' : ℓ ≤ i.val := Nat.le_of_not_lt hi1
    rw [joinTuple_apply_of_le (hℓ.trans hℓ') _ _ hi1']
    by_cases hi2 : i.val < ℓ'
    · have hsub : i.val - ℓ < ℓ' - ℓ := by omega
      rw [joinTuple_apply_of_lt hℓ' _ _ hi2, joinTuple_apply_of_le hℓ _ _ hi1',
        joinTuple_apply_of_lt (by omega : ℓ' - ℓ ≤ r - ℓ) _ _ hsub]
    · have hsub : ℓ' - ℓ ≤ i.val - ℓ := by omega
      rw [joinTuple_apply_of_le hℓ' _ _ (Nat.le_of_not_lt hi2),
        joinTuple_apply_of_le (by omega : ℓ' - ℓ ≤ r - ℓ) _ _ hsub]
      congr 1; ext; dsimp; omega

/-- **Kuratowski–Ulam section monotonicity**: if `S ⊆ SO(d)^r` is Borel measurable and every
`ℓ`-section of `S` is meagre, then for any `ℓ' ∈ [ℓ, r]` every `ℓ'`-section of `S` is also
meagre. -/
theorem isMeagre_section_mono_of_measurableSet {d ℓ ℓ' r : ℕ} (hℓ : ℓ ≤ ℓ') (hℓ' : ℓ' ≤ r)
    {S : Set (Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)} (hS : MeasurableSet S)
    (h : ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      IsMeagre {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        joinTuple (hℓ.trans hℓ') (γ, γ') ∈ S})
    (γ₃ : Fin (r - ℓ') → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    IsMeagre {γ₁₂ : Fin ℓ' → Matrix.specialOrthogonalGroup (Fin d) ℝ |
      joinTuple hℓ' (γ₁₂, γ₃) ∈ S} := by
  let T : Set (Fin ℓ' → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
    (fun γ₁₂ ↦ joinTuple hℓ' (γ₁₂, γ₃)) ⁻¹' S
  have hT_meas : MeasurableSet T :=
    hS.preimage ((joinTuple hℓ').continuous.comp (continuous_id.prodMk continuous_const)).measurable
  let U := (joinTuple (d := d) hℓ) ⁻¹' T
  have hU_bm : BaireMeasurableSet U :=
    (hT_meas.preimage (joinTuple hℓ).continuous.measurable).baireMeasurableSet
  have hU_meagre : IsMeagre U := hU_bm.isMeagre_of_forall_isMeagre_curry_right fun γ₂ ↦ by
    let γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ :=
      joinTuple (by omega : ℓ' - ℓ ≤ r - ℓ) (γ₂, fun i ↦ γ₃ ⟨i.val, by omega⟩)
    have hsec : ((·, γ₂) ⁻¹' U) =
        {γ₁ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ |
          joinTuple (hℓ.trans hℓ') (γ₁, γ') ∈ S} := by
      ext γ₁
      change joinTuple hℓ' (joinTuple hℓ (γ₁, γ₂), γ₃) ∈ S ↔ joinTuple (hℓ.trans hℓ') (γ₁, γ') ∈ S
      rw [joinTuple_assoc]
    exact hsec ▸ h γ'
  have himg : T = (joinTuple (d := d) hℓ).symm ⁻¹' U := by ext γ₁₂; simp [U]
  rw [show {γ₁₂ | joinTuple hℓ' (γ₁₂, γ₃) ∈ S} = T from rfl, himg]
  exact hU_meagre.preimage_of_isOpenMap (joinTuple hℓ).symm.continuous (joinTuple hℓ).symm.isOpenMap

/-- **Fubini–Tonelli section monotonicity**: if `S ⊆ SO(d)^r` is Borel measurable and every
`ℓ`-section of `S` has product Haar measure zero, then for any `ℓ' ∈ [ℓ, r]` every `ℓ'`-section
of `S` also has product Haar measure zero. -/
theorem measure_section_zero_mono_of_measurableSet {d ℓ ℓ' r : ℕ} (hℓ : ℓ ≤ ℓ') (hℓ' : ℓ' ≤ r)
    {S : Set (Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ)} (hS : MeasurableSet S)
    (h : ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      productHaarProbMeasure d ℓ
        {γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ |
          joinTuple (hℓ.trans hℓ') (γ, γ') ∈ S} = 0)
    (γ₃ : Fin (r - ℓ') → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    productHaarProbMeasure d ℓ'
      {γ₁₂ : Fin ℓ' → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        joinTuple hℓ' (γ₁₂, γ₃) ∈ S} = 0 := by
  let T : Set (Fin ℓ' → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
    (fun γ₁₂ ↦ joinTuple hℓ' (γ₁₂, γ₃)) ⁻¹' S
  have hT_meas : MeasurableSet T :=
    hS.preimage ((joinTuple hℓ').continuous.comp (continuous_id.prodMk continuous_const)).measurable
  let U := (joinTuple (d := d) hℓ) ⁻¹' T
  have hU_meas : MeasurableSet U := hT_meas.preimage (joinTuple hℓ).continuous.measurable
  rw [show {γ₁₂ | joinTuple hℓ' (γ₁₂, γ₃) ∈ S} = T from rfl,
    ← (measurePreserving_joinTuple (d := d) hℓ).measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply_symm hU_meas,
    lintegral_eq_zero_iff (measurable_measure_prodMk_right hU_meas)]
  refine Filter.Eventually.of_forall fun γ₂ ↦ ?_
  let γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ :=
    joinTuple (by omega : ℓ' - ℓ ≤ r - ℓ) (γ₂, fun i ↦ γ₃ ⟨i.val, by omega⟩)
  have hsec : ((fun γ₁ ↦ (γ₁, γ₂)) ⁻¹' U) =
      {γ₁ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ |
        joinTuple (hℓ.trans hℓ') (γ₁, γ') ∈ S} := by
    ext γ₁
    change joinTuple hℓ' (joinTuple hℓ (γ₁, γ₂), γ₃) ∈ S ↔ joinTuple (hℓ.trans hℓ') (γ₁, γ') ∈ S
    rw [joinTuple_assoc]
  exact (congrArg (productHaarProbMeasure d ℓ) hsec).trans (h γ')

/-- The section $\mathcal{D}_{d,r}(\gamma') \subseteq \mathrm{SO}(d)^\ell$ of $\ell$-tuples
$\gamma = (\gamma_1, \dots, \gamma_\ell)$ whose concatenation with a fixed $(r - \ell)$-tuple
$\gamma' = (\gamma_{\ell+1}, \dots, \gamma_r)$ fractionally divides $\mathbb{S}^{d-1}$. -/
def divisibilitySection (d r : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ r)
    (γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    Set (Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :=
  {γ | IsFractionallyDivisible d r (joinTuple hℓ (γ, γ'))}

/-- Definitional characterization of `divisibilitySection`. -/
theorem divisibilitySection_def (d r : ℕ) {ℓ : ℕ} (hℓ : ℓ ≤ r)
    (γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    divisibilitySection d r hℓ γ' =
      {γ | IsFractionallyDivisible d r (joinTuple hℓ (γ, γ'))} := rfl

@[simp, grind =]
theorem mem_divisibilitySection_iff {d r ℓ : ℕ} (hℓ : ℓ ≤ r)
    (γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (γ : Fin ℓ → Matrix.specialOrthogonalGroup (Fin d) ℝ) :
    γ ∈ divisibilitySection d r hℓ γ' ↔
      IsFractionallyDivisible d r (joinTuple hℓ (γ, γ')) := Iff.rfl

/-- The topological genericity threshold $f^{\mathrm{top}}(d, r)$: the smallest integer
$\ell \le r$ such that for every $(r - \ell)$-tuple $\gamma' \in \mathrm{SO}(d)^{r-\ell}$, the
section $\mathcal{D}_{d,r}(\gamma')$ is a meagre subset of $\mathrm{SO}(d)^\ell$. -/
def ftop (d r : ℕ) : ℕ :=
  sInf {ℓ : ℕ | ∃ hℓ : ℓ ≤ r,
    ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      IsMeagre (divisibilitySection d r hℓ γ')}

/-- Definitional characterization of `ftop`. -/
theorem ftop_def (d r : ℕ) :
    ftop d r = sInf {ℓ : ℕ | ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        IsMeagre (divisibilitySection d r hℓ γ')} := rfl

/-- The Haar-measure genericity threshold $f^{\mathrm{Haar}}(d, r)$: the smallest integer
$\ell \le r$ such that for every $(r - \ell)$-tuple $\gamma' \in \mathrm{SO}(d)^{r-\ell}$, the
section $\mathcal{D}_{d,r}(\gamma')$ has product Haar measure zero in $\mathrm{SO}(d)^\ell$. -/
def fmeas (d r : ℕ) : ℕ :=
  sInf {ℓ : ℕ | ∃ hℓ : ℓ ≤ r,
    ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0}

/-- Definitional characterization of `fmeas`. -/
theorem fmeas_def (d r : ℕ) :
    fmeas d r = sInf {ℓ : ℕ | ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0} := rfl

/-- Upper-bound rule for `ftop`: if `ℓ ≤ r` and every section `divisibilitySection d r hℓ γ'` is
meagre, then `ftop d r ≤ ℓ`. -/
theorem ftop_le_of_forall_isMeagre {d r ℓ : ℕ} (hℓ : ℓ ≤ r)
    (h : ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      IsMeagre (divisibilitySection d r hℓ γ')) :
    ftop d r ≤ ℓ :=
  Nat.sInf_le ⟨hℓ, h⟩

/-- Upper-bound rule for `fmeas`: if `ℓ ≤ r` and every section `divisibilitySection d r hℓ γ'` has
product Haar measure zero, then `fmeas d r ≤ ℓ`. -/
theorem fmeas_le_of_forall_measure_zero {d r ℓ : ℕ} (hℓ : ℓ ≤ r)
    (h : ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
      productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0) :
    fmeas d r ≤ ℓ :=
  Nat.sInf_le ⟨hℓ, h⟩

/-- Lower-bound characterization `m ≤ ftop d r` when at least one valid `ℓ ≤ r` with meagre
sections exists. -/
theorem le_ftop_iff {d r m : ℕ}
    (hex : ∃ ℓ, ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        IsMeagre (divisibilitySection d r hℓ γ')) :
    m ≤ ftop d r ↔
      ∀ ℓ (hℓ : ℓ ≤ r),
        (∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
          IsMeagre (divisibilitySection d r hℓ γ')) → m ≤ ℓ := by
  obtain ⟨ℓ₀, hℓ₀, h₀⟩ := hex
  have hne : {ℓ : ℕ | ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        IsMeagre (divisibilitySection d r hℓ γ')}.Nonempty := ⟨ℓ₀, ⟨hℓ₀, h₀⟩⟩
  rw [ftop_def, le_csInf_iff (OrderBot.bddBelow _) hne]
  exact ⟨fun h ℓ hℓ hsec ↦ h ℓ ⟨hℓ, hsec⟩, fun h ℓ ⟨hℓ, hsec⟩ ↦ h ℓ hℓ hsec⟩

/-- Lower-bound characterization `m ≤ fmeas d r` when at least one valid `ℓ ≤ r` with Haar-null
sections exists. -/
theorem le_fmeas_iff {d r m : ℕ}
    (hex : ∃ ℓ, ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0) :
    m ≤ fmeas d r ↔
      ∀ ℓ (hℓ : ℓ ≤ r),
        (∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
          productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0) → m ≤ ℓ := by
  obtain ⟨ℓ₀, hℓ₀, h₀⟩ := hex
  have hne : {ℓ : ℕ | ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0}.Nonempty :=
    ⟨ℓ₀, ⟨hℓ₀, h₀⟩⟩
  rw [fmeas_def, le_csInf_iff (OrderBot.bddBelow _) hne]
  exact ⟨fun h ℓ hℓ hsec ↦ h ℓ ⟨hℓ, hsec⟩, fun h ℓ ⟨hℓ, hsec⟩ ↦ h ℓ hℓ hsec⟩

/-- Positivity rule `0 < ftop d r` whenever at least one valid `ℓ ≤ r` with meagre sections exists
and at least one $r$-tuple fractionally divides $\mathbb{S}^{d-1}$. -/
theorem zero_lt_ftop_of_exists {d r : ℕ}
    (hex : ∃ ℓ, ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        IsMeagre (divisibilitySection d r hℓ γ'))
    (hγ : ∃ γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ, IsFractionallyDivisible d r γ) :
    0 < ftop d r := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  obtain ⟨ℓ₀, hℓ₀, h₀⟩ := hex
  obtain ⟨h0r, hmeag⟩ : 0 ∈ {ℓ : ℕ | ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        IsMeagre (divisibilitySection d r hℓ γ')} := h0 ▸ Nat.sInf_mem ⟨ℓ₀, hℓ₀, h₀⟩
  obtain ⟨γ, hdiv⟩ := hγ
  let γ' : Fin (r - 0) → Matrix.specialOrthogonalGroup (Fin d) ℝ := γ
  have huniv : divisibilitySection d r h0r γ' = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    have hj : joinTuple h0r (x, γ') = γ := funext fun i ↦ joinTuple_apply_of_le h0r x γ' i.1.zero_le
    rwa [mem_divisibilitySection_iff, hj]
  exact not_isMeagre_univ_soProd d 0 (huniv ▸ hmeag γ')

/-- Positivity rule `0 < fmeas d r` whenever at least one valid `ℓ ≤ r` with Haar-null sections
exists and at least one $r$-tuple fractionally divides $\mathbb{S}^{d-1}$. -/
theorem zero_lt_fmeas_of_exists {d r : ℕ}
    (hex : ∃ ℓ, ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0)
    (hγ : ∃ γ : Fin r → Matrix.specialOrthogonalGroup (Fin d) ℝ, IsFractionallyDivisible d r γ) :
    0 < fmeas d r := by
  refine Nat.pos_of_ne_zero fun h0 ↦ ?_
  obtain ⟨ℓ₀, hℓ₀, h₀⟩ := hex
  obtain ⟨h0r, hnull⟩ : 0 ∈ {ℓ : ℕ | ∃ hℓ : ℓ ≤ r,
      ∀ γ' : Fin (r - ℓ) → Matrix.specialOrthogonalGroup (Fin d) ℝ,
        productHaarProbMeasure d ℓ (divisibilitySection d r hℓ γ') = 0} :=
    h0 ▸ Nat.sInf_mem ⟨ℓ₀, hℓ₀, h₀⟩
  obtain ⟨γ, hdiv⟩ := hγ
  let γ' : Fin (r - 0) → Matrix.specialOrthogonalGroup (Fin d) ℝ := γ
  have huniv : divisibilitySection d r h0r γ' = Set.univ := Set.eq_univ_of_forall fun x ↦ by
    have hj : joinTuple h0r (x, γ') = γ := funext fun i ↦ joinTuple_apply_of_le h0r x γ' i.1.zero_le
    rwa [mem_divisibilitySection_iff, hj]
  have hn := hnull γ'
  rw [huniv, measure_univ] at hn
  exact one_ne_zero hn

end Divisibility

/-! ### 5. Coordinate-Projection Density and Spherical-Harmonic Dimension Formulas -/

section HarmonicsFormulas

/-- Coordinate-axis pushforward density $\rho(t) = \sigma_{d-1}(1 - t^2)^{(d-3)/2}$ for
$t \in (-1, 1)$ (and $0$ outside $(-1, 1)$) of the spherical measure on $\mathbb{S}^{d-1}$. -/
def axisDensity (d : ℕ) (t : ℝ) : ℝ :=
  if -1 < t ∧ t < 1 then sphereSurfaceArea (d - 1) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2) else 0

/-- Definitional characterization of `axisDensity`. -/
theorem axisDensity_def (d : ℕ) (t : ℝ) :
    axisDensity d t =
      if -1 < t ∧ t < 1 then sphereSurfaceArea (d - 1) * (1 - t ^ 2) ^ (((d : ℝ) - 3) / 2)
      else 0 := rfl

/-- `axisDensity d t` is nonnegative for all `d : ℕ` and `t : ℝ`. -/
theorem axisDensity_nonneg (d : ℕ) (t : ℝ) : 0 ≤ axisDensity d t := by
  rw [axisDensity_def]
  split_ifs with ht
  · have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    exact mul_nonneg (sphereSurfaceArea_pos (d - 1)).le (Real.rpow_nonneg h1.le _)
  · exact le_rfl

/-- `axisDensity d t` is strictly positive on the open interval `Set.Ioo (-1) 1` for every
`d : ℕ` (in particular for `2 ≤ d`). -/
theorem axisDensity_pos_of_mem_Ioo {d : ℕ} {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    0 < axisDensity d t := by
  rw [axisDensity_def]
  have hcond : -1 < t ∧ t < 1 := ⟨ht.1, ht.2⟩
  simp only [hcond, and_self, ↓reduceIte]
  have h1 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  exact mul_pos (sphereSurfaceArea_pos (d - 1)) (Real.rpow_pos_of_pos h1 _)

/-- Dimension $N_n = \binom{d+n-1}{n} - \binom{d+n-3}{n-2}$ (with the second term equal to $0$
for $n \in \{0, 1\}$) of the space $\mathcal{H}_n$ of degree-$n$ spherical harmonics on
$\mathbb{S}^{d-1}$. -/
def sphericalHarmonicDim (d n : ℕ) : ℕ :=
  (d + n - 1).choose n - if 2 ≤ n then (d + n - 3).choose (n - 2) else 0

/-- Definitional characterization of `sphericalHarmonicDim`. -/
theorem sphericalHarmonicDim_def (d n : ℕ) :
    sphericalHarmonicDim d n =
      (d + n - 1).choose n - if 2 ≤ n then (d + n - 3).choose (n - 2) else 0 := rfl

@[simp, grind =]
theorem sphericalHarmonicDim_zero {d : ℕ} :
    sphericalHarmonicDim d 0 = 1 := by
  simp [sphericalHarmonicDim_def]

@[simp, grind =]
theorem sphericalHarmonicDim_one {d : ℕ} (hd : 1 ≤ d) :
    sphericalHarmonicDim d 1 = d := by
  have h : d + 1 - 1 = d := by omega
  simp [sphericalHarmonicDim_def, h]

/-- In dimension $d = 2$, the degree-$n$ harmonic space on $\mathbb{S}^1$ has dimension $2$ for
every $n \ge 1$. -/
@[simp, grind =]
theorem sphericalHarmonicDim_fin_two {n : ℕ} (hn : 1 ≤ n) :
    sphericalHarmonicDim 2 n = 2 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  · have h2 : 2 ≤ n := hn2
    have hchoose2 : (n - 1).choose (n - 2) = n - 1 := by
      have hm : n - 1 = (n - 2) + 1 := by omega
      rw [hm]; exact Nat.choose_succ_self_right (n - 2)
    rw [sphericalHarmonicDim_def]
    simp only [h2, ↓reduceIte, show 2 + n - 1 = n + 1 by omega, show 2 + n - 3 = n - 1 by omega,
      Nat.choose_succ_self_right, hchoose2]
    omega

/-- In dimension $d = 3$, the degree-$n$ harmonic space on $\mathbb{S}^2$ has dimension
$2n + 1$ for every $n \ge 0$. -/
@[simp, grind =]
theorem sphericalHarmonicDim_fin_three (n : ℕ) :
    sphericalHarmonicDim 3 n = 2 * n + 1 := by
  rcases n with _ | _ | m
  · simp
  · simp
  · have h2 : 2 ≤ m + 2 := by omega
    rw [sphericalHarmonicDim_def]
    simp only [h2, ↓reduceIte, show 3 + (m + 2) - 1 = m + 4 by omega,
      show 3 + (m + 2) - 3 = m + 2 by omega, show m + 2 - 2 = m by omega]
    have p1 := Nat.choose_succ_succ (m + 3) (m + 1)
    have p2 := Nat.choose_succ_succ (m + 2) m
    have c1 := Nat.choose_succ_self_right (m + 2)
    have c2 := Nat.choose_succ_self_right (m + 1)
    change (m + 4).choose (m + 2) - (m + 2).choose m = 2 * (m + 2) + 1
    rw [p1, p2, c1, c2]; omega

/-- For `2 ≤ d` and every `n : ℕ`, the degree-$n$ spherical-harmonic dimension $N_n$ is strictly
positive. -/
theorem sphericalHarmonicDim_pos {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    0 < sphericalHarmonicDim d n := by
  rcases n with _ | _ | m
  · simp
  · rw [sphericalHarmonicDim_one (by omega)]; omega
  · have h2 : 2 ≤ m + 2 := by omega
    rw [sphericalHarmonicDim_def]
    simp only [h2, ↓reduceIte, show d + (m + 2) - 1 = (d + m) + 1 by omega,
      show d + (m + 2) - 3 = (d + m) - 1 by omega, show m + 2 - 2 = m by omega,
      Nat.sub_pos_iff_lt]
    have hpascal1 := Nat.choose_succ_succ (d + m) (m + 1)
    have hpascal2 : (d + m).choose (m + 1) =
        (d + m - 1).choose m + (d + m - 1).choose (m + 1) := by
      conv_lhs => rw [show d + m = (d + m - 1) + 1 by omega]
      exact Nat.choose_succ_succ (d + m - 1) m
    have hpos := Nat.choose_pos (by omega : m + 1 ≤ d + m - 1)
    change (d + m - 1).choose m < (d + m + 1).choose (m + 2)
    rw [hpascal1, hpascal2]; omega

end HarmonicsFormulas

end Papers.arxiv_2501_13522
