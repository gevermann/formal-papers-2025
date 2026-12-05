module

/- Source paper attribution (adapted work):
Patrick Maheux and Vittoria Pierfelice,
"Revisiting the Blow-up Criterion and the Maximal Existence Time for Solutions of the
Parabolic-Elliptic Keller-Segel System in 2D-Euclidean Space", arXiv:2506.19582 (v1),
https://arxiv.org/abs/2506.19582 (DOI: https://doi.org/10.1016/j.na.2025.114035).
Copyright (c) 2025–2026 Patrick Maheux and Vittoria Pierfelice.
Licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/, legal code:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors is implied. -/

public import PaperLib.Analysis.ParabolicCauchyRegularity.DivergenceSystem
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Papers.arxiv_2506_19582.BesselConv

import Mathlib.MeasureTheory.Function.L2Space

/-!
# Patlak–Keller–Segel PDE Model, Moments, and Maximal Existence Time

Formalization of total mass `M`, second moment `I`, center of mass `B₀`, and variance `V₂` for
densities on `ℝ²` (`EuclideanSpace ℝ (Fin 2)`), their algebraic and scaling identities, the
classical decaying solution predicate `IsPKSSolution` for the two-dimensional parabolic–elliptic
Patlak–Keller–Segel (PKS) equation `∂_t n = Δ n - ∇ · (n ∇(B_α * n))`, the maximal existence time
`pksMaximalTime`, slice integrability, and time continuity of moments, using standard Lean axioms.

## Main declarations

* `totalMass`, `secondMoment`, `barycenter`, `variance2D` and their `_def`, `_zero`, `_smul`,
  `_nonneg` APIs.
* `integrable_mul_id_of_secondMoment`, `integrable_norm_sq_sub_barycenter`,
  `variance2D_eq_secondMoment_div_sub_norm_sq`, `secondMoment_ge_mass_mul_norm_sq_barycenter`,
  `variance2D_pos`, `double_integral_norm_sq_sub`, `double_integral_norm_sq_sub_eq_variance2D`:
  moment integrability, variance–moment decomposition `V₂(f) = I(f) / M(f) - ‖B₀(f)‖²`, strict
  positivity of variance, and the pairwise distance identity `∬ ‖x - y‖² f(x) f(y) = 2 M² V₂(f)`.
* `IsPKSSolution`, `isPKSSolution_def`, `IsPKSSolution.mono`, `pksMaximalTime`,
  `pksMaximalTime_def`, `le_pksMaximalTime`, `pksMaximalTime_le`: classical decaying PDE solution
  predicate and maximal existence time `T*`.
* `exists_gt_of_ofReal_lt`, `IsPKSSolution.aestronglyMeasurable`, `IsPKSSolution.integrable`,
  `IsPKSSolution.integrable_secondMoment`, `IsPKSSolution.continuousOn_weighted`,
  `IsPKSSolution.continuousOn_totalMass`, `IsPKSSolution.continuousOn_secondMoment`: slice
  measurability, moment integrability, and continuity in time on `[0, T)`.

## Source correspondence

* `arXiv:2506.19582v1` (`Vitt-Pat-art2-KS-Nonlinear-Arxiv.tex`):
  - `\label{ks}` (Section 1.1): `IsPKSSolution`, `pksMaximalTime`.
  - `\label{bary}`, `\label{varzero}`, `\label{varmom}`, `\label{lower}` (Sections 2.1–2.2):
    `totalMass`, `secondMoment`, `barycenter`, `variance2D`,
    `variance2D_eq_secondMoment_div_sub_norm_sq`, `secondMoment_ge_mass_mul_norm_sq_barycenter`,
    `double_integral_norm_sq_sub`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_19582

open Filter InnerProductSpace MeasureTheory Real Set
open scoped Topology

/-! ### Moments, center of mass, and variance on `ℝ²` -/

/-- Total mass `M(f) = ∫_{ℝ²} f(x) dx` of a density `f` on `ℝ²`. -/
def totalMass (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x, f x

/-- Unfolds `totalMass` to the Lebesgue integral on `ℝ²`. -/
theorem totalMass_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    totalMass f = ∫ x, f x := by rfl

/-- Second moment `I(f) = ∫_{ℝ²} ‖x‖² f(x) dx` of a density `f` on `ℝ²`. -/
def secondMoment (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x, ‖x‖ ^ 2 * f x

/-- Unfolds `secondMoment` to its defining weighted integral on `ℝ²`. -/
theorem secondMoment_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    secondMoment f = ∫ x, ‖x‖ ^ 2 * f x := by rfl

/-- Center of mass `B₀(f) = M(f)⁻¹ • ∫_{ℝ²} f(x) • x dx` of a density `f` on `ℝ²`. -/
def barycenter (f : EuclideanSpace ℝ (Fin 2) → ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (totalMass f)⁻¹ • ∫ x, f x • x

/-- Unfolds `barycenter` to its defining normalized first-moment integral. -/
theorem barycenter_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    barycenter f = (totalMass f)⁻¹ • ∫ x, f x • x := by rfl

/-- Variance `V₂(f) = M(f)⁻¹ ∫_{ℝ²} ‖x - B₀(f)‖² f(x) dx` of a density `f` on `ℝ²`. -/
def variance2D (f : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  (totalMass f)⁻¹ * ∫ x, ‖x - barycenter f‖ ^ 2 * f x

/-- Unfolds `variance2D` to its defining normalized centered second-moment integral. -/
theorem variance2D_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    variance2D f = (totalMass f)⁻¹ * ∫ x, ‖x - barycenter f‖ ^ 2 * f x := by rfl

@[simp]
theorem totalMass_zero : totalMass 0 = 0 := by simp [totalMass_def]

@[simp]
theorem secondMoment_zero : secondMoment 0 = 0 := by simp [secondMoment_def]

@[simp]
theorem barycenter_zero : barycenter 0 = 0 := by simp [barycenter_def]

@[simp]
theorem variance2D_zero : variance2D 0 = 0 := by simp [variance2D_def]

@[simp]
theorem totalMass_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    totalMass (c • f) = c * totalMass f := by
  simp [totalMass_def, integral_const_mul]

@[simp]
theorem secondMoment_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    secondMoment (c • f) = c * secondMoment f := by
  simp only [secondMoment_def, Pi.smul_apply, smul_eq_mul,
    show ∀ x : EuclideanSpace ℝ (Fin 2), ‖x‖ ^ 2 * (c * f x) = c * (‖x‖ ^ 2 * f x) from
      fun _ ↦ by ring, integral_const_mul]

@[simp]
theorem barycenter_smul {c : ℝ} (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    barycenter (c • f) = barycenter f := by
  rw [barycenter_def, barycenter_def, totalMass_smul]
  have h1 : (∫ x, (c • f) x • x) = c • ∫ x, f x • x := by
    simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, integral_smul]
  rw [h1, smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hc, mul_one]

@[simp]
theorem variance2D_smul {c : ℝ} (hc : c ≠ 0) (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    variance2D (c • f) = variance2D f := by
  simp only [variance2D_def, totalMass_smul, barycenter_smul hc, Pi.smul_apply, smul_eq_mul,
    show ∀ x : EuclideanSpace ℝ (Fin 2), ‖x - barycenter f‖ ^ 2 * (c * f x) =
      c * (‖x - barycenter f‖ ^ 2 * f x) from fun _ ↦ by ring,
    integral_const_mul, mul_inv_rev]
  calc ((totalMass f)⁻¹ * c⁻¹) * (c * ∫ x, ‖x - barycenter f‖ ^ 2 * f x)
      = (totalMass f)⁻¹ * (c⁻¹ * c) * ∫ x, ‖x - barycenter f‖ ^ 2 * f x := by ring
    _ = (totalMass f)⁻¹ * ∫ x, ‖x - barycenter f‖ ^ 2 * f x := by
        rw [inv_mul_cancel₀ hc, mul_one]

/-- Total mass of a nonnegative density is nonnegative. -/
theorem totalMass_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) :
    0 ≤ totalMass f :=
  integral_nonneg hf_nn

/-- Second moment of a nonnegative density is nonnegative. -/
theorem secondMoment_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) :
    0 ≤ secondMoment f :=
  integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf_nn x)

/-- Variance of a nonnegative density is nonnegative. -/
theorem variance2D_nonneg {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf_nn : ∀ x, 0 ≤ f x) :
    0 ≤ variance2D f :=
  mul_nonneg (inv_nonneg.mpr (totalMass_nonneg hf_nn))
    (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf_nn x))

/-- Finiteness of the second moment of a nonnegative integrable density implies integrability of
the first moment `x ↦ f(x) • x`. -/
theorem integrable_mul_id_of_secondMoment {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x)) :
    Integrable (fun x ↦ f x • x) := by
  refine (hf_int.add hf_mom).mono'
    (hf_int.aestronglyMeasurable.smul continuous_id.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nn x)]
  have h1 : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by nlinarith [sq_nonneg (‖x‖ - 1)]
  nlinarith [hf_nn x]

/-- For a nonnegative integrable density with finite second moment, `x ↦ ‖x - B₀(f)‖² f(x)` is
integrable on `ℝ²`. -/
theorem integrable_norm_sq_sub_barycenter {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x)) :
    Integrable (fun x ↦ ‖x - barycenter f‖ ^ 2 * f x) := by
  refine ((hf_mom.const_mul 2).add (hf_int.const_mul (2 * ‖barycenter f‖ ^ 2))).mono'
    (((continuous_id.sub continuous_const).norm.pow 2).aestronglyMeasurable.mul
      hf_int.aestronglyMeasurable)
    (Eventually.of_forall fun x ↦ ?_)
  dsimp only [Pi.add_apply]
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (hf_nn x))]
  have htri : ‖x - barycenter f‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖barycenter f‖ ^ 2 := by
    have h0 := norm_sub_le x (barycenter f)
    nlinarith [sq_nonneg (‖x‖ - ‖barycenter f‖), norm_nonneg (x - barycenter f)]
  nlinarith [hf_nn x]

/-- Algebraic decomposition of the variance in terms of second moment and center of mass:
`V₂(f) = I(f) / M(f) - ‖B₀(f)‖²` when `M(f) ≠ 0`. -/
theorem variance2D_eq_secondMoment_div_sub_norm_sq {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x)) (hM : totalMass f ≠ 0) :
    variance2D f = secondMoment f / totalMass f - ‖barycenter f‖ ^ 2 := by
  set b : EuclideanSpace ℝ (Fin 2) := barycenter f
  have hf1 : Integrable (fun x ↦ f x • x) := integrable_mul_id_of_secondMoment hf_nn hf_int hf_mom
  have hexpand : ∀ x : EuclideanSpace ℝ (Fin 2),
      ‖x - b‖ ^ 2 * f x =
        ‖x‖ ^ 2 * f x - 2 * inner ℝ b (f x • x) + ‖b‖ ^ 2 * f x := fun x ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm b x]; ring
  have hinner_int : Integrable (fun x ↦ 2 * inner ℝ b (f x • x)) :=
    (hf1.const_inner b).const_mul 2
  have hsub_int : Integrable (fun x ↦ ‖x‖ ^ 2 * f x - 2 * inner ℝ b (f x • x)) :=
    hf_mom.sub hinner_int
  have hconst_int : Integrable (fun x ↦ ‖b‖ ^ 2 * f x) := hf_int.const_mul (‖b‖ ^ 2)
  have hint_eq : (∫ x, ‖x - b‖ ^ 2 * f x) =
      secondMoment f - 2 * inner ℝ b (∫ x, f x • x) + ‖b‖ ^ 2 * totalMass f := by
    simp_rw [hexpand]
    rw [integral_add hsub_int hconst_int, integral_sub hf_mom hinner_int,
      integral_const_mul, integral_const_mul, integral_inner hf1 b,
      secondMoment_def, totalMass_def]
  have hfirst : ∫ x, f x • x = totalMass f • b := by
    simp only [b, barycenter_def, smul_smul, mul_inv_cancel₀ hM, one_smul]
  rw [variance2D_def, hint_eq, hfirst, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hM]; ring

/-- Lower bound on the second moment in terms of mass and center of mass:
`M(f) ‖B₀(f)‖² ≤ I(f)`. -/
theorem secondMoment_ge_mass_mul_norm_sq_barycenter {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x)) :
    totalMass f * ‖barycenter f‖ ^ 2 ≤ secondMoment f := by
  rcases eq_or_lt_of_le (totalMass_nonneg hf_nn) with hM0 | hMpos
  · rw [← hM0, zero_mul]; exact secondMoment_nonneg hf_nn
  · have hv := variance2D_nonneg hf_nn
    rw [variance2D_eq_secondMoment_div_sub_norm_sq hf_nn hf_int hf_mom hMpos.ne'] at hv
    have hmul := mul_le_mul_of_nonneg_left (sub_nonneg.mp hv) hMpos.le
    rwa [mul_div_cancel₀ _ hMpos.ne'] at hmul

/-- Any nonnegative integrable density on `ℝ²` with positive total mass and finite second moment has
strictly positive variance `V₂(f) > 0`. -/
theorem variance2D_pos {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x)) (hM : 0 < totalMass f) :
    0 < variance2D f := by
  rw [variance2D_def]
  refine mul_pos (inv_pos.mpr hM) (lt_of_le_of_ne
    (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg _) (hf_nn x)) fun hzero ↦ ?_)
  have hae : (fun x ↦ ‖x - barycenter f‖ ^ 2 * f x) =ᵐ[volume] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ mul_nonneg (sq_nonneg _) (hf_nn x))
      (integrable_norm_sq_sub_barycenter hf_nn hf_int hf_mom)).mp hzero.symm
  have hne : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume, x ≠ barycenter f := by
    rw [ae_iff]
    simpa only [not_not, ofPred_eq_eq_singleton] using measure_singleton (barycenter f)
  have hf0 : f =ᵐ[volume] 0 := (hae.and hne).mono fun x ⟨h1, h2⟩ ↦ by
    dsimp only [Pi.zero_apply] at h1 ⊢
    exact (mul_eq_zero.mp h1).resolve_left
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr h2)))
  exact hM.ne' (by rw [totalMass_def, integral_eq_zero_of_ae hf0])

/-- Pairwise squared-distance moment identity: for a nonnegative integrable density `f` with finite
second moment and positive total mass `M`,
`∬ ‖x - y‖² f(x) f(y) dx dy = 2 M (I(f) - M ‖B₀(f)‖²)`. -/
theorem double_integral_norm_sq_sub {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x)) (hM : 0 < totalMass f) :
    (∫ x, ∫ y, ‖x - y‖ ^ 2 * (f x * f y)) =
      2 * totalMass f * (secondMoment f - totalMass f * ‖barycenter f‖ ^ 2) := by
  have hf1 : Integrable (fun x ↦ f x • x) := integrable_mul_id_of_secondMoment hf_nn hf_int hf_mom
  have hinner : ∀ x : EuclideanSpace ℝ (Fin 2),
      (∫ y, ‖x - y‖ ^ 2 * (f x * f y)) =
        ‖x‖ ^ 2 * f x * totalMass f - 2 * inner ℝ (∫ y, f y • y) (f x • x) +
          f x * secondMoment f := fun x ↦ by
    have hexp : ∀ y : EuclideanSpace ℝ (Fin 2),
        ‖x - y‖ ^ 2 * (f x * f y) =
          (‖x‖ ^ 2 * f x) * f y - 2 * inner ℝ (f x • x) (f y • y) + f x * (‖y‖ ^ 2 * f y) :=
      fun y ↦ by rw [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]; ring
    simp_rw [hexp]
    have h1 : Integrable (fun y ↦ (‖x‖ ^ 2 * f x) * f y) := hf_int.const_mul _
    have h2 : Integrable (fun y ↦ 2 * inner ℝ (f x • x) (f y • y)) :=
      (hf1.const_inner (f x • x)).const_mul 2
    have h12 : Integrable (fun y ↦ (‖x‖ ^ 2 * f x) * f y - 2 * inner ℝ (f x • x) (f y • y)) :=
      h1.sub h2
    have h3 : Integrable (fun y ↦ f x * (‖y‖ ^ 2 * f y)) := hf_mom.const_mul _
    rw [integral_add h12 h3, integral_sub h1 h2, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_inner hf1 (f x • x), real_inner_comm (f x • x),
      totalMass_def, secondMoment_def]
  simp_rw [hinner]
  have hA : Integrable (fun x ↦ ‖x‖ ^ 2 * f x * totalMass f) := hf_mom.mul_const _
  have hB : Integrable (fun x ↦ 2 * inner ℝ (∫ y, f y • y) (f x • x)) :=
    (hf1.const_inner _).const_mul 2
  have hAB : Integrable
      (fun x ↦ ‖x‖ ^ 2 * f x * totalMass f - 2 * inner ℝ (∫ y, f y • y) (f x • x)) :=
    hA.sub hB
  have hC : Integrable (fun x ↦ f x * secondMoment f) := hf_int.mul_const _
  rw [integral_add hAB hC, integral_sub hA hB, integral_mul_const, integral_const_mul,
    integral_mul_const, integral_inner hf1 _, real_inner_self_eq_norm_sq,
    ← secondMoment_def, ← totalMass_def]
  have hfirst : ∫ x, f x • x = totalMass f • barycenter f := by
    simp only [barycenter_def, smul_smul, mul_inv_cancel₀ hM.ne', one_smul]
  rw [hfirst, norm_smul, Real.norm_eq_abs, abs_of_pos hM]; ring

/-- Pairwise squared-distance identity in terms of variance:
`∬ ‖x - y‖² f(x) f(y) dx dy = 2 M(f)² V₂(f)`. -/
theorem double_integral_norm_sq_sub_eq_variance2D {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f)
    (hf_mom : Integrable (fun x ↦ ‖x‖ ^ 2 * f x)) (hM : 0 < totalMass f) :
    (∫ x, ∫ y, ‖x - y‖ ^ 2 * (f x * f y)) = 2 * totalMass f ^ 2 * variance2D f := by
  rw [double_integral_norm_sq_sub hf_nn hf_int hf_mom hM,
    variance2D_eq_secondMoment_div_sub_norm_sq hf_nn hf_int hf_mom hM.ne']
  field_simp [hM.ne']

/-! ### Classical 2D Patlak–Keller–Segel PDE solution predicate and maximal time -/

/-- Classical nonnegative decaying solution predicate for the two-dimensional
parabolic–elliptic Patlak–Keller–Segel equation
`∂_t n = Δ n - ∇ · (n ∇(B_α * n))` on `[0, T) × ℝ²` with initial datum `n₀`. -/
def IsPKSSolution (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) (T : ENNReal)
    (n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  (∀ x, n 0 x = n₀ x) ∧
  (∀ t, 0 ≤ t → ENNReal.ofReal t < T → ∀ x, 0 ≤ n t x) ∧
  (∀ t, 0 < t → ENNReal.ofReal t < T →
    ContDiff ℝ 2 (n t) ∧
    ∃ C, ∀ x, ‖n t x‖ ≤ C ∧ ‖fderiv ℝ (n t) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (n t)) x‖ ≤ C) ∧
  (∀ t, 0 < t → ENNReal.ofReal t < T → ∀ x,
    HasDerivAt (fun s ↦ n s x)
      (Laplacian.laplacian (n t) x -
        TauCeti.PDE.pointwiseDiv (fun y ↦ n t y • gradient (besselConv α (n t)) y) x) t) ∧
  (∀ x, ContinuousOn (fun t ↦ n t x) {t | 0 ≤ t ∧ ENNReal.ofReal t < T}) ∧
  (∀ T₁ : ℝ, 0 ≤ T₁ → ENNReal.ofReal T₁ < T →
    ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable h ∧
      (∀ t ∈ Icc 0 T₁, ∀ x, (1 + ‖x‖ ^ 2) * n t x ≤ h x) ∧
      ∃ C, ∀ t ∈ Icc 0 T₁, ∀ x, n t x ≤ C) ∧
  (∀ a b : ℝ, 0 < a → a ≤ b → ENNReal.ofReal b < T →
    (∃ h₁ : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable h₁ ∧
      ∀ t ∈ Icc a b, ∀ x, (1 + ‖x‖ ^ 2) * |deriv (fun s ↦ n s x) t| ≤ h₁ x) ∧
    (∀ t ∈ Icc a b, Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |Laplacian.laplacian (n t) x|)))

/-- Unfolding characterization of `IsPKSSolution`. -/
theorem isPKSSolution_def {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPKSSolution α n₀ T n ↔
      (∀ x, n 0 x = n₀ x) ∧
      (∀ t, 0 ≤ t → ENNReal.ofReal t < T → ∀ x, 0 ≤ n t x) ∧
      (∀ t, 0 < t → ENNReal.ofReal t < T →
        ContDiff ℝ 2 (n t) ∧
        ∃ C, ∀ x, ‖n t x‖ ≤ C ∧ ‖fderiv ℝ (n t) x‖ ≤ C ∧ ‖fderiv ℝ (fderiv ℝ (n t)) x‖ ≤ C) ∧
      (∀ t, 0 < t → ENNReal.ofReal t < T → ∀ x,
        HasDerivAt (fun s ↦ n s x)
          (Laplacian.laplacian (n t) x -
            TauCeti.PDE.pointwiseDiv (fun y ↦ n t y • gradient (besselConv α (n t)) y) x) t) ∧
      (∀ x, ContinuousOn (fun t ↦ n t x) {t | 0 ≤ t ∧ ENNReal.ofReal t < T}) ∧
      (∀ T₁ : ℝ, 0 ≤ T₁ → ENNReal.ofReal T₁ < T →
        ∃ h : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable h ∧
          (∀ t ∈ Icc 0 T₁, ∀ x, (1 + ‖x‖ ^ 2) * n t x ≤ h x) ∧
          ∃ C, ∀ t ∈ Icc 0 T₁, ∀ x, n t x ≤ C) ∧
      (∀ a b : ℝ, 0 < a → a ≤ b → ENNReal.ofReal b < T →
        (∃ h₁ : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable h₁ ∧
          ∀ t ∈ Icc a b, ∀ x, (1 + ‖x‖ ^ 2) * |deriv (fun s ↦ n s x) t| ≤ h₁ x) ∧
        (∀ t ∈ Icc a b, Integrable (fun x ↦ (1 + ‖x‖ ^ 2) * |Laplacian.laplacian (n t) x|))) :=
  Iff.rfl

/-- Restriction of a classical PKS solution to a shorter time horizon `T' ≤ T`. -/
theorem IsPKSSolution.mono {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T T' : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hT : T' ≤ T) (h : IsPKSSolution α n₀ T n) :
    IsPKSSolution α n₀ T' n :=
  ⟨h.1,
    fun t ht0 htT ↦ h.2.1 t ht0 (lt_of_lt_of_le htT hT),
    fun t ht0 htT ↦ h.2.2.1 t ht0 (lt_of_lt_of_le htT hT),
    fun t ht0 htT ↦ h.2.2.2.1 t ht0 (lt_of_lt_of_le htT hT),
    fun x ↦ (h.2.2.2.2.1 x).mono fun _ ht ↦ ⟨ht.1, lt_of_lt_of_le ht.2 hT⟩,
    fun T₁ hT₁0 hT₁T ↦ h.2.2.2.2.2.1 T₁ hT₁0 (lt_of_lt_of_le hT₁T hT),
    fun a b ha hab hbT ↦ h.2.2.2.2.2.2 a b ha hab (lt_of_lt_of_le hbT hT)⟩

/-- Maximal existence time `T* = sup {T | ∃ n, IsPKSSolution α n₀ T n}` of classical PKS solutions
with initial datum `n₀`. -/
def pksMaximalTime (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) : ENNReal :=
  sSup {T : ENNReal | ∃ n, IsPKSSolution α n₀ T n}

/-- Unfolds `pksMaximalTime` to the supremum of classical existence horizons. -/
theorem pksMaximalTime_def (α : ℝ) (n₀ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    pksMaximalTime α n₀ = sSup {T : ENNReal | ∃ n, IsPKSSolution α n₀ T n} := by rfl

/-- Any existence horizon `T` of a classical PKS solution satisfies `T ≤ pksMaximalTime α n₀`. -/
theorem le_pksMaximalTime {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n) :
    T ≤ pksMaximalTime α n₀ :=
  le_sSup ⟨n, h⟩

/-- If every classical PKS solution for `n₀` has horizon at most `B`, then
`pksMaximalTime α n₀ ≤ B`. -/
theorem pksMaximalTime_le {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {B : ENNReal}
    (hB : ∀ T n, IsPKSSolution α n₀ T n → T ≤ B) :
    pksMaximalTime α n₀ ≤ B :=
  sSup_le fun T ⟨n, hn⟩ ↦ hB T n hn

/-! ### Slice measurability, integrability, and time continuity -/

/-- Whenever `ENNReal.ofReal t < T`, there exists a strictly larger real time `T₁ > t` with
`ENNReal.ofReal T₁ < T`. -/
theorem exists_gt_of_ofReal_lt {t : ℝ} {T : ENNReal} (ht : ENNReal.ofReal t < T) :
    ∃ T₁ : ℝ, t < T₁ ∧ ENNReal.ofReal T₁ < T := by
  by_cases htop : T = ⊤
  · subst htop; exact ⟨t + 1, by linarith, ENNReal.ofReal_lt_top⟩
  · have hmax : ENNReal.ofReal (max t 0) < T := by
      rcases le_total t 0 with h | h
      · rw [max_eq_right h, ENNReal.ofReal_zero]; exact lt_of_le_of_lt bot_le ht
      · rw [max_eq_left h]; exact ht
    have hlt : max t 0 < T.toReal :=
      (ENNReal.ofReal_lt_iff_lt_toReal (le_max_right t 0) htop).mp hmax
    refine ⟨(max t 0 + T.toReal) / 2, by linarith [le_max_left t 0], ?_⟩
    exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith [le_max_right t 0]) htop).mpr (by linarith)

/-- Every time slice `n t` (`0 ≤ t < T`) of a classical PKS solution is a.e. strongly
measurable on `ℝ²`. -/
theorem IsPKSSolution.aestronglyMeasurable {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T : ENNReal} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    AEStronglyMeasurable (n t) volume := by
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · obtain ⟨T₁, hT₁pos, hT₁T⟩ := exists_gt_of_ofReal_lt htT
    let seq : ℕ → ℝ := fun k ↦ T₁ / ((k : ℝ) + 2)
    have hseq_pos : ∀ k, 0 < seq k := fun k ↦ div_pos hT₁pos (by positivity)
    have hseq_lt : ∀ k, ENNReal.ofReal (seq k) < T := fun k ↦
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal (div_le_self hT₁pos.le (by linarith))) hT₁T
    have hseq_lim : Tendsto seq atTop (𝓝 0) := by
      dsimp only [seq]
      simpa only [div_eq_mul_inv, mul_zero, Function.comp_apply] using
        (tendsto_const_nhds (x := T₁)).mul
          (tendsto_inv_atTop_zero.comp
            ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
              (tendsto_const_nhds (x := (2 : ℝ)))))
    have htend_seq : Tendsto seq atTop (𝓝[{s | 0 ≤ s ∧ ENNReal.ofReal s < T}] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall fun k ↦ ⟨(hseq_pos k).le, hseq_lt k⟩)
    exact aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (h.2.2.1 (seq k) (hseq_pos k) (hseq_lt k)).1.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦
        (h.2.2.2.2.1 x 0 ⟨le_rfl, htT⟩).tendsto.comp htend_seq)
  · exact (h.2.2.1 t htpos htT).1.continuous.aestronglyMeasurable

/-- Every time slice `n t` of a classical PKS solution is integrable on `ℝ²`. -/
theorem IsPKSSolution.integrable {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ} {T : ENNReal}
    {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    Integrable (n t) := by
  obtain ⟨dom, hdom_int, hdom_le, -⟩ := h.2.2.2.2.2.1 t ht0 htT
  refine hdom_int.mono' (h.aestronglyMeasurable ht0 htT) (Eventually.of_forall fun x ↦ ?_)
  have hnn := h.2.1 t ht0 htT x
  rw [Real.norm_eq_abs, abs_of_nonneg hnn]
  exact le_trans (by nlinarith [sq_nonneg ‖x‖]) (hdom_le t ⟨ht0, le_rfl⟩ x)

/-- Every time slice `n t` of a classical PKS solution has integrable second moment on `ℝ²`. -/
theorem IsPKSSolution.integrable_secondMoment {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T : ENNReal} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : ENNReal.ofReal t < T) :
    Integrable (fun x ↦ ‖x‖ ^ 2 * n t x) := by
  obtain ⟨dom, hdom_int, hdom_le, -⟩ := h.2.2.2.2.2.1 t ht0 htT
  refine hdom_int.mono'
    (((continuous_norm.pow 2).aestronglyMeasurable).mul (h.aestronglyMeasurable ht0 htT))
    (Eventually.of_forall fun x ↦ ?_)
  have hnn := h.2.1 t ht0 htT x
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
  exact le_trans (by nlinarith) (hdom_le t ⟨ht0, le_rfl⟩ x)

/-- Continuity in time on `[0, T)` of weighted integrals `t ↦ ∫ n_t(x) • φ(x) dx` for any
continuous weight `φ` of at most quadratic growth `‖φ(x)‖ ≤ A (1 + ‖x‖²)`. -/
theorem IsPKSSolution.continuousOn_weighted {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T : ENNReal} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n)
    {φ : EuclideanSpace ℝ (Fin 2) → E} (hφ_cont : Continuous φ)
    {A : ℝ} (hA : 0 ≤ A) (hφ_le : ∀ x, ‖φ x‖ ≤ A * (1 + ‖x‖ ^ 2)) :
    ContinuousOn (fun t ↦ ∫ x, n t x • φ x) {t | 0 ≤ t ∧ ENNReal.ofReal t < T} := by
  intro t₀ ht₀
  obtain ⟨T₁, ht₀_lt, hT₁T⟩ := exists_gt_of_ofReal_lt ht₀.2
  have hT₁0 : 0 ≤ T₁ := ht₀.1.trans ht₀_lt.le
  obtain ⟨dom, hdom_int, hdom_le, -⟩ := h.2.2.2.2.2.1 T₁ hT₁0 hT₁T
  have hmem : Icc 0 T₁ ∈ 𝓝[{t | 0 ≤ t ∧ ENNReal.ofReal t < T}] t₀ := by
    refine mem_nhdsWithin.mpr ⟨Iio T₁, isOpen_Iio, ht₀_lt, fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
  refine continuousWithinAt_of_dominated (bound := fun x ↦ A * dom x)
    (Eventually.mono hmem fun t ht ↦
      (h.aestronglyMeasurable ht.1 (lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hT₁T)).smul
        hφ_cont.aestronglyMeasurable)
    (Eventually.mono hmem fun t ht ↦ Eventually.of_forall fun x ↦ ?_)
    (hdom_int.const_mul A)
    (Eventually.of_forall fun x ↦ (h.2.2.2.2.1 x t₀ ht₀).smul continuousWithinAt_const)
  have htT : ENNReal.ofReal t < T := lt_of_le_of_lt (ENNReal.ofReal_le_ofReal ht.2) hT₁T
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.2.1 t ht.1 htT x)]
  calc n t x * ‖φ x‖ ≤ n t x * (A * (1 + ‖x‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hφ_le x) (h.2.1 t ht.1 htT x)
    _ = A * ((1 + ‖x‖ ^ 2) * n t x) := by ring
    _ ≤ A * dom x := mul_le_mul_of_nonneg_left (hdom_le t ht x) hA

/-- Total mass `t ↦ M(n_t)` is continuous on `[0, T)`. -/
theorem IsPKSSolution.continuousOn_totalMass {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T : ENNReal} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n) :
    ContinuousOn (fun t ↦ totalMass (n t)) {t | 0 ≤ t ∧ ENNReal.ofReal t < T} := by
  simpa only [totalMass_def, smul_eq_mul, mul_one] using
    h.continuousOn_weighted (φ := fun _ ↦ (1 : ℝ)) continuous_const zero_le_one
      fun x ↦ by rw [norm_one]; nlinarith [sq_nonneg ‖x‖]

/-- Second moment `t ↦ I(n_t)` is continuous on `[0, T)`. -/
theorem IsPKSSolution.continuousOn_secondMoment {α : ℝ} {n₀ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {T : ENNReal} {n : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (h : IsPKSSolution α n₀ T n) :
    ContinuousOn (fun t ↦ secondMoment (n t)) {t | 0 ≤ t ∧ ENNReal.ofReal t < T} := by
  have hcont := h.continuousOn_weighted (φ := fun x ↦ ‖x‖ ^ 2) (continuous_norm.pow 2) zero_le_one
    fun x ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; linarith
  exact hcont.congr fun t _ ↦ by
    simp only [secondMoment_def, smul_eq_mul]; exact integral_congr_ae
      (Eventually.of_forall fun _ ↦ mul_comm _ _)

end Papers.arxiv_2506_19582

end
