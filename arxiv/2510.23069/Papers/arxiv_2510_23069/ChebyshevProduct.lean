module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Rinaldi, Alvise Sommariva, Marco
   Vianello, "Effective numerical integration on complex shaped elements by discrete signed
   measures", arXiv:2510.23069v1, https://arxiv.org/abs/2510.23069. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.ChebyshevBasis
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.MvPolynomial.PolynomialSpace
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Order.Interval.Set.Infinite
import TauCeti.MeasureTheory.Measure.Support
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# Multidimensional Product-Chebyshev Infrastructure on Boxes

This module builds the reusable multidimensional product-Chebyshev infrastructure on bounding
boxes `∏ k, [a k, b k]` in `EuclideanSpace ℝ (Fin d)` required by the applications in
Rinaldi, Sommariva, and Vianello (arXiv:2510.23069):

1. **Box domains and affine coordinate bijections**: compact closed convex boxes `boxSet a b`,
   coordinatewise and multidimensional affine maps `boxAffine` / `boxAffineInv`, and the
   homeomorphism `boxHomeomorph a b hab` onto `boxSet a b` from `[-1, 1]^d`.
2. **Product Chebyshev measure**: `unitChebyshevMeasure d` and `boxChebyshevMeasure a b`,
   finiteness and total mass `π^d`, topological support equal to `boxSet a b`, and
   polynomial determination on `boxSet a b`.
3. **Orthonormal multivariate Chebyshev basis**: `chebMode1D`, `boxChebBasisPoly`,
   orthonormality under `boxChebyshevMeasure a b`, membership in `TauCeti.polynomialsDegLE`,
   the basis `boxChebBasis` of `TauCeti.polynomialsDegLE (Fin d) n`, and Fourier expansion.
4. **Tensorial Gauss–Chebyshev quadrature**: `(n + 1)^d`-point nodes `gaussChebBoxNode` and
   constant positive weights `gaussChebBoxWeight`, exactness on `TauCeti.polynomialsDegLE` up to
   total degree `2 * n + 1` (and `2 * n`), and discrete basis orthogonality.
5. **Bivariate Christoffel polynomial bound**: sharp uniform bound
   `√(K_n(x, x)) ≤ √(2 n^2 + 2 n + 1) / π` on `[-1, 1]^2` (and arbitrary 2D boxes) with corner
   attainment.

Planar Green antiderivatives, `ℂ ≃ᵐ EuclideanSpace ℝ (Fin 2)` bridges, and the weighted Lebesgue
density representation of `boxChebyshevMeasure` live in `Papers.arxiv_2510_23069.ChebyshevGreen`.

## Main declarations

* `Papers.arxiv_2510_23069.boxSet`, `Papers.arxiv_2510_23069.boxAffine`,
  `Papers.arxiv_2510_23069.boxHomeomorph`.
* `Papers.arxiv_2510_23069.unitChebyshevMeasure`, `Papers.arxiv_2510_23069.boxChebyshevMeasure`,
  `Papers.arxiv_2510_23069.support_boxChebyshevMeasure`,
  `Papers.arxiv_2510_23069.eq_zero_of_eq_zero_on_boxSet`.
* `Papers.arxiv_2510_23069.chebMode1D`, `Papers.arxiv_2510_23069.boxChebBasisPoly`,
  `Papers.arxiv_2510_23069.integral_boxChebBasisPoly_mul`,
  `Papers.arxiv_2510_23069.boxChebBasis`, `Papers.arxiv_2510_23069.card_boundedDegree_fin_two`.
* `Papers.arxiv_2510_23069.gaussChebBoxNode`, `Papers.arxiv_2510_23069.gaussChebBoxWeight`,
  `Papers.arxiv_2510_23069.card_gaussChebBox_fin_two`,
  `Papers.arxiv_2510_23069.integral_poly_eq_sum_gaussChebBox`,
  `Papers.arxiv_2510_23069.integral_poly_eq_sum_gaussChebBox_odd`.
* `Papers.arxiv_2510_23069.boxChristoffelDiag`,
  `Papers.arxiv_2510_23069.sqrt_boxChristoffelDiag_unitSquare_le`,
  `Papers.arxiv_2510_23069.boxChristoffelDiag_corner_eq`.

## Source correspondence

* `main_arxiv.tex` (arXiv:2510.23069v1):
  - Section 2, Remark 2.1 (L196–199): `boxChristoffelDiag`, `sqrt_boxChristoffelDiag_unitSquare_le`.
  - Section 3.1 (L292–302): `boxSet`, `gaussChebBoxNode`, `gaussChebBoxWeight`,
    `card_gaussChebBox_fin_two`, `card_boundedDegree_fin_two`,
    `integral_poly_eq_sum_gaussChebBox`.
  - Section 3.2 (L540–555): `boxSet_inter`, `card_gaussChebBox_fin_three`,
    `card_boundedDegree_fin_three`, `boxChebBasisPoly`, `integral_boxChebBasisPoly_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_23069

open MeasureTheory Polynomial
open scoped BigOperators ENNReal Polynomial

noncomputable section

/-! ### Section 1: Box Domains and Affine Coordinate Bijections -/

section BoxDomains

/-- The 1D affine map sending `[-1, 1]` onto `[a, b]`: `t ↦ ((a + b) + (b - a) * t) / 2`. -/
@[expose] def boxCoordAffine (a b t : ℝ) : ℝ := ((a + b) + (b - a) * t) / 2

theorem boxCoordAffine_def (a b t : ℝ) :
    boxCoordAffine a b t = ((a + b) + (b - a) * t) / 2 := rfl

/-- The 1D inverse affine map sending `[a, b]` onto `[-1, 1]`:
`x ↦ (2 * x - (a + b)) / (b - a)`. -/
@[expose] def boxCoordAffineInv (a b x : ℝ) : ℝ := (2 * x - (a + b)) / (b - a)

theorem boxCoordAffineInv_def (a b x : ℝ) :
    boxCoordAffineInv a b x = (2 * x - (a + b)) / (b - a) := rfl

@[simp]
theorem boxCoordAffine_neg_one_one (t : ℝ) : boxCoordAffine (-1) 1 t = t := by
  rw [boxCoordAffine_def]; ring

@[simp]
theorem boxCoordAffineInv_neg_one_one (x : ℝ) : boxCoordAffineInv (-1) 1 x = x := by
  rw [boxCoordAffineInv_def]; ring

theorem boxCoordAffine_boxCoordAffineInv {a b : ℝ} (hab : a ≠ b) (x : ℝ) :
    boxCoordAffine a b (boxCoordAffineInv a b x) = x := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [boxCoordAffine_def, boxCoordAffineInv_def]; field_simp [hba]; ring

theorem boxCoordAffineInv_boxCoordAffine {a b : ℝ} (hab : a ≠ b) (t : ℝ) :
    boxCoordAffineInv a b (boxCoordAffine a b t) = t := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  rw [boxCoordAffine_def, boxCoordAffineInv_def]; field_simp [hba]; ring

theorem boxCoordAffine_mem_Icc_of_mem {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    boxCoordAffine a b t ∈ Set.Icc a b := by
  rw [boxCoordAffine_def, Set.mem_Icc]; constructor <;> nlinarith [ht.1, ht.2]

theorem boxCoordAffine_mem_Icc_iff {a b t : ℝ} (hab : a < b) :
    boxCoordAffine a b t ∈ Set.Icc a b ↔ t ∈ Set.Icc (-1 : ℝ) 1 := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [boxCoordAffine_def, Set.mem_Icc, Set.mem_Icc]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩, fun ⟨_, _⟩ ↦ ⟨by nlinarith, by nlinarith⟩⟩

theorem boxCoordAffineInv_mem_Icc_iff {a b x : ℝ} (hab : a < b) :
    boxCoordAffineInv a b x ∈ Set.Icc (-1 : ℝ) 1 ↔ x ∈ Set.Icc a b := by
  have hba : 0 < b - a := sub_pos.mpr hab
  rw [boxCoordAffineInv_def, Set.mem_Icc, Set.mem_Icc, le_div_iff₀ hba, div_le_iff₀ hba]
  exact ⟨fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨_, _⟩ ↦ ⟨by linarith, by linarith⟩⟩

@[fun_prop]
theorem continuous_boxCoordAffine (a b : ℝ) : Continuous (boxCoordAffine a b) := by
  change Continuous fun t ↦ ((a + b) + (b - a) * t) / 2; fun_prop

@[fun_prop]
theorem continuous_boxCoordAffineInv (a b : ℝ) : Continuous (boxCoordAffineInv a b) := by
  change Continuous fun x ↦ (2 * x - (a + b)) / (b - a); fun_prop

@[fun_prop]
theorem measurable_boxCoordAffine (a b : ℝ) : Measurable (boxCoordAffine a b) :=
  (continuous_boxCoordAffine a b).measurable

@[fun_prop]
theorem measurable_boxCoordAffineInv (a b : ℝ) : Measurable (boxCoordAffineInv a b) :=
  (continuous_boxCoordAffineInv a b).measurable

/-- Closed Cartesian bounding box `∏ k, [a k, b k]` in `EuclideanSpace ℝ (Fin d)`. -/
@[expose] def boxSet {d : ℕ} (a b : Fin d → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ k, x k ∈ Set.Icc (a k) (b k)}

theorem boxSet_def {d : ℕ} (a b : Fin d → ℝ) :
    boxSet a b = {x | ∀ k, x k ∈ Set.Icc (a k) (b k)} := rfl

@[simp, grind =]
theorem mem_boxSet_iff {d : ℕ} {a b : Fin d → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ boxSet a b ↔ ∀ k, x k ∈ Set.Icc (a k) (b k) := Iff.rfl

theorem boxSet_mono {d : ℕ} {a a' b b' : Fin d → ℝ}
    (ha : ∀ k, a' k ≤ a k) (hb : ∀ k, b k ≤ b' k) :
    boxSet a b ⊆ boxSet a' b' := fun _ hx k ↦
  ⟨(ha k).trans (hx k).1, (hx k).2.trans (hb k)⟩

theorem boxSet_inter {d : ℕ} (a₁ b₁ a₂ b₂ : Fin d → ℝ) :
    boxSet a₁ b₁ ∩ boxSet a₂ b₂ =
      boxSet (fun k ↦ max (a₁ k) (a₂ k)) (fun k ↦ min (b₁ k) (b₂ k)) := by
  ext x
  simp only [Set.mem_inter_iff, mem_boxSet_iff, Set.mem_Icc, max_le_iff, le_min_iff]
  exact ⟨fun ⟨h1, h2⟩ k ↦ ⟨⟨(h1 k).1, (h2 k).1⟩, ⟨(h1 k).2, (h2 k).2⟩⟩,
    fun h ↦ ⟨fun k ↦ ⟨(h k).1.1, (h k).2.1⟩, fun k ↦ ⟨(h k).1.2, (h k).2.2⟩⟩⟩

/-- Every box `boxSet a b` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_boxSet {d : ℕ} (a b : Fin d → ℝ) : IsClosed (boxSet a b) := by
  rw [show boxSet a b = ⋂ k : Fin d, {x : EuclideanSpace ℝ (Fin d) | x k ∈ Set.Icc (a k) (b k)}
    by ext x; simp]
  exact isClosed_iInter fun k ↦
    isClosed_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k)

/-- Every box `boxSet a b` is Borel measurable in `EuclideanSpace ℝ (Fin d)`. -/
theorem measurableSet_boxSet {d : ℕ} (a b : Fin d → ℝ) : MeasurableSet (boxSet a b) :=
  (isClosed_boxSet a b).measurableSet

/-- Every box `boxSet a b` is contained in an explicit closed ball centered at `0`. -/
theorem boxSet_subset_closedBall {d : ℕ} (a b : Fin d → ℝ) :
    boxSet a b ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d))
      (Real.sqrt (∑ k : Fin d, (max |a k| |b k|) ^ 2)) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ ∑ k : Fin d, (max |a k| |b k|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk := mem_boxSet_iff.mp hx k
    have habs : |x k| ≤ max |a k| |b k| := abs_le.mpr
      ⟨le_trans (neg_le_neg (le_max_left _ _)) (le_trans (neg_abs_le (a k)) hk.1),
       le_trans hk.2 (le_trans (le_abs_self (b k)) (le_max_right _ _))⟩
    nlinarith [abs_nonneg (x k), sq_abs (x k)]
  calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ ≤ Real.sqrt (∑ k : Fin d, (max |a k| |b k|) ^ 2) := Real.sqrt_le_sqrt hsq

/-- Every box `boxSet a b` is contained in an explicit open ball centered at `0`. -/
theorem boxSet_subset_ball {d : ℕ} (a b : Fin d → ℝ) :
    boxSet a b ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d))
      (Real.sqrt (∑ k : Fin d, (max |a k| |b k|) ^ 2) + 1) :=
  (boxSet_subset_closedBall a b).trans (Metric.closedBall_subset_ball (by linarith))

/-- Every box `boxSet a b` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_boxSet {d : ℕ} (a b : Fin d → ℝ) : IsCompact (boxSet a b) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_boxSet a b)
    (boxSet_subset_closedBall a b)

/-- Every box `boxSet a b` is bounded in `EuclideanSpace ℝ (Fin d)`. -/
theorem isBounded_boxSet {d : ℕ} (a b : Fin d → ℝ) : Bornology.IsBounded (boxSet a b) :=
  (isCompact_boxSet a b).isBounded

/-- Every box `boxSet a b` is convex in `EuclideanSpace ℝ (Fin d)`. -/
theorem convex_boxSet {d : ℕ} (a b : Fin d → ℝ) : Convex ℝ (boxSet a b) := by
  intro x hx y hy u v hu hv huv k
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Set.mem_Icc]
  constructor
  · calc a k = u * a k + v * a k := by linear_combination -a k * huv
      _ ≤ u * x k + v * y k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx k).1 hu) (mul_le_mul_of_nonneg_left (hy k).1 hv)
  · calc u * x k + v * y k ≤ u * b k + v * b k :=
        add_le_add (mul_le_mul_of_nonneg_left (hx k).2 hu) (mul_le_mul_of_nonneg_left (hy k).2 hv)
      _ = b k := by linear_combination b k * huv

/-- Whenever `a k ≤ b k` for all coordinates `k`, `boxSet a b` is nonempty. -/
theorem nonempty_boxSet {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) :
    (boxSet a b).Nonempty :=
  ⟨WithLp.toLp 2 a, fun k ↦ ⟨le_rfl, hab k⟩⟩

theorem toLp_image_pi_Icc_eq_boxSet {d : ℕ} (a b : Fin d → ℝ) :
    (WithLp.toLp 2) '' (Set.univ.pi fun k ↦ Set.Icc (a k) (b k)) = boxSet a b := by
  ext x
  simp only [Set.mem_image, Set.mem_univ_pi, mem_boxSet_iff]
  exact ⟨fun ⟨_, hy, rfl⟩ k ↦ hy k, fun hx ↦ ⟨WithLp.ofLp x, hx, rfl⟩⟩

/-- Multidimensional affine map sending `[-1, 1]^d` onto `boxSet a b`. -/
@[expose] def boxAffine {d : ℕ} (a b : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ boxCoordAffine (a k) (b k) (y k)

theorem boxAffine_def {d : ℕ} (a b : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    boxAffine a b y = WithLp.toLp 2 fun k ↦ ((a k + b k) + (b k - a k) * y k) / 2 := rfl

@[simp, grind =]
theorem boxAffine_apply {d : ℕ} (a b : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    boxAffine a b y k = ((a k + b k) + (b k - a k) * y k) / 2 := rfl

/-- Inverse multidimensional affine map sending `boxSet a b` onto `[-1, 1]^d`. -/
@[expose] def boxAffineInv {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ boxCoordAffineInv (a k) (b k) (x k)

theorem boxAffineInv_def {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    boxAffineInv a b x = WithLp.toLp 2 fun k ↦ (2 * x k - (a k + b k)) / (b k - a k) := rfl

@[simp, grind =]
theorem boxAffineInv_apply {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    boxAffineInv a b x k = (2 * x k - (a k + b k)) / (b k - a k) := rfl

theorem boxAffine_boxAffineInv {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≠ b k)
    (x : EuclideanSpace ℝ (Fin d)) : boxAffine a b (boxAffineInv a b x) = x := by
  ext k; exact boxCoordAffine_boxCoordAffineInv (hab k) (x k)

theorem boxAffineInv_boxAffine {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≠ b k)
    (y : EuclideanSpace ℝ (Fin d)) : boxAffineInv a b (boxAffine a b y) = y := by
  ext k; exact boxCoordAffineInv_boxCoordAffine (hab k) (y k)

@[fun_prop]
theorem continuous_boxAffine {d : ℕ} (a b : Fin d → ℝ) : Continuous (boxAffine a b) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun k ↦
    (continuous_boxCoordAffine (a k) (b k)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k))

@[fun_prop]
theorem continuous_boxAffineInv {d : ℕ} (a b : Fin d → ℝ) : Continuous (boxAffineInv a b) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun k ↦
    (continuous_boxCoordAffineInv (a k) (b k)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k))

@[fun_prop]
theorem measurable_boxAffine {d : ℕ} (a b : Fin d → ℝ) : Measurable (boxAffine a b) :=
  (continuous_boxAffine a b).measurable

@[fun_prop]
theorem measurable_boxAffineInv {d : ℕ} (a b : Fin d → ℝ) : Measurable (boxAffineInv a b) :=
  (continuous_boxAffineInv a b).measurable

/-- Homeomorphism `EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d)` mapping `[-1, 1]^d` onto
`boxSet a b` whenever `a k < b k` for every coordinate `k`. -/
@[expose] def boxHomeomorph {d : ℕ} (a b : Fin d → ℝ) (hab : ∀ k, a k < b k) :
    EuclideanSpace ℝ (Fin d) ≃ₜ EuclideanSpace ℝ (Fin d) where
  toFun := boxAffine a b
  invFun := boxAffineInv a b
  left_inv := boxAffineInv_boxAffine (fun k ↦ (hab k).ne)
  right_inv := boxAffine_boxAffineInv (fun k ↦ (hab k).ne)
  continuous_toFun := continuous_boxAffine a b
  continuous_invFun := continuous_boxAffineInv a b

@[simp, grind =]
theorem boxHomeomorph_apply {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (y : EuclideanSpace ℝ (Fin d)) : boxHomeomorph a b hab y = boxAffine a b y := rfl

@[simp, grind =]
theorem boxHomeomorph_symm_apply {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (x : EuclideanSpace ℝ (Fin d)) : (boxHomeomorph a b hab).symm x = boxAffineInv a b x := rfl

theorem boxAffine_mem_boxSet_of_mem {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ boxSet (fun _ ↦ -1) (fun _ ↦ 1)) :
    boxAffine a b y ∈ boxSet a b := fun k ↦ boxCoordAffine_mem_Icc_of_mem (hab k) (hy k)

theorem boxAffine_mem_boxSet_iff {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (y : EuclideanSpace ℝ (Fin d)) :
    boxAffine a b y ∈ boxSet a b ↔ y ∈ boxSet (fun _ ↦ -1) (fun _ ↦ 1) :=
  forall_congr' fun k ↦ boxCoordAffine_mem_Icc_iff (hab k)

theorem boxHomeomorph_image_unitBox {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    boxHomeomorph a b hab '' boxSet (fun _ ↦ -1) (fun _ ↦ 1) = boxSet a b := by
  ext x
  simp only [Set.mem_image, boxHomeomorph_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (boxAffine_mem_boxSet_iff hab y).mpr hy
  · intro hx
    refine ⟨boxAffineInv a b x, (boxAffine_mem_boxSet_iff hab _).mp ?_,
      boxAffine_boxAffineInv (fun k ↦ (hab k).ne) x⟩
    rwa [boxAffine_boxAffineInv (fun k ↦ (hab k).ne) x]

end BoxDomains

/-! ### Section 2: Product Chebyshev Measure and Polynomial Determination -/

section ProductMeasure

/-- Product Chebyshev measure on `EuclideanSpace ℝ (Fin d)` supported on `[-1, 1]^d`. -/
@[expose] def unitChebyshevMeasure (d : ℕ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT).map (WithLp.toLp 2)

theorem unitChebyshevMeasure_def (d : ℕ) :
    unitChebyshevMeasure d =
      (Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT).map (WithLp.toLp 2) := rfl

/-- Product Chebyshev measure on `EuclideanSpace ℝ (Fin d)` supported on `boxSet a b`. -/
@[expose] def boxChebyshevMeasure {d : ℕ} (a b : Fin d → ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (unitChebyshevMeasure d).map (boxAffine a b)

theorem boxChebyshevMeasure_def {d : ℕ} (a b : Fin d → ℝ) :
    boxChebyshevMeasure a b = (unitChebyshevMeasure d).map (boxAffine a b) := rfl

private lemma measurable_boxAffine_comp_toLp {d : ℕ} (a b : Fin d → ℝ) :
    Measurable ((boxAffine a b ∘ WithLp.toLp 2) : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
  (measurable_boxAffine a b).comp (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable

private lemma boxChebyshevMeasure_eq_map_comp {d : ℕ} (a b : Fin d → ℝ) :
    (Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT).map
        (boxAffine a b ∘ WithLp.toLp 2) =
      boxChebyshevMeasure a b := by
  rw [boxChebyshevMeasure_def, unitChebyshevMeasure_def, Measure.map_map
    (measurable_boxAffine a b) (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable]

/-- Characterization of `boxChebyshevMeasure a b` as the `WithLp.toLp 2` pushforward of the
product of affine-scaled 1D Chebyshev measures. -/
theorem boxChebyshevMeasure_eq_map_pi {d : ℕ} (a b : Fin d → ℝ) :
    boxChebyshevMeasure a b =
      (Measure.pi fun k : Fin d ↦
        Polynomial.Chebyshev.measureT.map (boxCoordAffine (a k) (b k))).map (WithLp.toLp 2) := by
  rw [← boxChebyshevMeasure_eq_map_comp a b]
  have hcomp : (boxAffine a b ∘ WithLp.toLp 2) =
      (WithLp.toLp 2) ∘ (fun (y : Fin d → ℝ) k ↦ boxCoordAffine (a k) (b k) (y k)) := rfl
  have h2 :
      (Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT).map
        ((WithLp.toLp 2) ∘ (fun (y : Fin d → ℝ) k ↦ boxCoordAffine (a k) (b k) (y k))) =
      ((Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT).map
        (fun (y : Fin d → ℝ) k ↦ boxCoordAffine (a k) (b k) (y k))).map (WithLp.toLp 2) :=
    (Measure.map_map (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
      (Measurable.of_eval fun k ↦
        (measurable_boxCoordAffine (a k) (b k)).comp (measurable_pi_apply k))).symm
  rw [hcomp, h2, Measure.pi_map_pi fun k ↦ (measurable_boxCoordAffine (a k) (b k)).aemeasurable]

/-- Total mass of `unitChebyshevMeasure d` equals `π^d`. -/
theorem unitChebyshevMeasure_univ (d : ℕ) :
    unitChebyshevMeasure d Set.univ = ENNReal.ofReal (Real.pi ^ d) := by
  rw [unitChebyshevMeasure_def,
    Measure.map_apply (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.pi_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    TauCeti.chebyshevMeasureT_univ, ← ENNReal.ofReal_pow Real.pi_pos.le]

instance isFiniteMeasure_unitChebyshevMeasure (d : ℕ) :
    IsFiniteMeasure (unitChebyshevMeasure d) where
  measure_univ_lt_top := by rw [unitChebyshevMeasure_univ]; exact ENNReal.ofReal_lt_top

/-- Total mass of `boxChebyshevMeasure a b` equals `π^d`. -/
theorem boxChebyshevMeasure_univ {d : ℕ} (a b : Fin d → ℝ) :
    boxChebyshevMeasure a b Set.univ = ENNReal.ofReal (Real.pi ^ d) := by
  rw [boxChebyshevMeasure_def, Measure.map_apply (measurable_boxAffine a b) MeasurableSet.univ,
    Set.preimage_univ, unitChebyshevMeasure_univ]

instance isFiniteMeasure_boxChebyshevMeasure {d : ℕ} (a b : Fin d → ℝ) :
    IsFiniteMeasure (boxChebyshevMeasure a b) where
  measure_univ_lt_top := by rw [boxChebyshevMeasure_univ]; exact ENNReal.ofReal_lt_top

/-- Real-valued total mass of `boxChebyshevMeasure a b` equals `π^d`. -/
theorem boxChebyshevMeasure_real_univ {d : ℕ} (a b : Fin d → ℝ) :
    (boxChebyshevMeasure a b).real Set.univ = Real.pi ^ d := by
  rw [Measure.real, boxChebyshevMeasure_univ, ENNReal.toReal_ofReal (by positivity)]

theorem boxChebyshevMeasure_univ_pos {d : ℕ} (a b : Fin d → ℝ) :
    0 < boxChebyshevMeasure a b Set.univ := by
  rw [boxChebyshevMeasure_univ]; exact ENNReal.ofReal_pos.mpr (pow_pos Real.pi_pos d)

theorem boxChebyshevMeasure_ne_zero {d : ℕ} (a b : Fin d → ℝ) :
    boxChebyshevMeasure a b ≠ 0 :=
  Measure.measure_univ_pos.mp (boxChebyshevMeasure_univ_pos a b)

/-- The topological support of the 1D Chebyshev orthogonality measure `measureT` is `[-1, 1]`. -/
theorem support_measureT : Polynomial.Chebyshev.measureT.support = Set.Icc (-1 : ℝ) 1 := by
  have hmeas : Polynomial.Chebyshev.measureT =
      (volume : Measure ℝ).withDensity
        ((Set.Ioc (-1 : ℝ) 1).indicator fun x ↦ ENNReal.ofReal (Real.sqrt (1 - x ^ 2)⁻¹)) := by
    rw [TauCeti.chebyshevMeasureT_eq_withDensity, withDensity_indicator measurableSet_Ioc]
  rw [hmeas]
  have hf : Measurable ((Set.Ioc (-1 : ℝ) 1).indicator
      fun x : ℝ ↦ ENNReal.ofReal (Real.sqrt (1 - x ^ 2)⁻¹)) :=
    TauCeti.measurable_chebyshevWeight.ennreal_ofReal.indicator measurableSet_Ioc
  have hU : Set.Ioo (-1 : ℝ) 1 ⊆ Function.support
      ((Set.Ioc (-1 : ℝ) 1).indicator fun x : ℝ ↦ ENNReal.ofReal (Real.sqrt (1 - x ^ 2)⁻¹)) := by
    intro x hx
    rw [Function.mem_support, Set.indicator_of_mem (Set.Ioo_subset_Ioc_self hx), ne_eq,
      ENNReal.ofReal_eq_zero, not_le]
    exact Real.sqrt_pos.mpr (inv_pos.mpr (by nlinarith [hx.1, hx.2]))
  have hsupp : Function.support
      ((Set.Ioc (-1 : ℝ) 1).indicator fun x : ℝ ↦ ENNReal.ofReal (Real.sqrt (1 - x ^ 2)⁻¹)) ⊆
      closure (Set.Ioo (-1 : ℝ) 1) := fun x hx ↦ by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact Set.Ioc_subset_Icc_self (Function.mem_support.mp hx |> fun h ↦
      by_contra fun hx_not ↦ h (Set.indicator_of_notMem hx_not _))
  rw [Measure.support_withDensity_eq_closure_of_subset hf isOpen_Ioo hU hsupp,
    closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]

/-- The topological support of `unitChebyshevMeasure d` is `[-1, 1]^d`. -/
theorem support_unitChebyshevMeasure (d : ℕ) :
    (unitChebyshevMeasure d).support = boxSet (fun _ ↦ -1) (fun _ ↦ 1) := by
  let e : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
    (PiLp.homeomorph 2 (fun _ : Fin d ↦ ℝ)).symm
  have he : (e : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) = WithLp.toLp 2 := rfl
  rw [unitChebyshevMeasure_def, ← he, Measure.support_map_homeomorph, Measure.support_pi,
    support_measureT, he, toLp_image_pi_Icc_eq_boxSet]

/-- Whenever `a k < b k` for every `k`, the topological support of `boxChebyshevMeasure a b` is
`boxSet a b`. -/
theorem support_boxChebyshevMeasure {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    (boxChebyshevMeasure a b).support = boxSet a b := by
  have he : (boxHomeomorph a b hab : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) =
      boxAffine a b := rfl
  rw [boxChebyshevMeasure_def, ← he, Measure.support_map_homeomorph,
    support_unitChebyshevMeasure, boxHomeomorph_image_unitBox]

/-- Almost every point under `boxChebyshevMeasure a b` lies in `boxSet a b` whenever `a k ≤ b k`
for every `k`. -/
theorem ae_mem_boxSet_boxChebyshevMeasure {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) :
    ∀ᵐ x ∂boxChebyshevMeasure a b, x ∈ boxSet a b := by
  have hpi : ∀ᵐ y : Fin d → ℝ ∂(Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT),
      ∀ k, y k ∈ Set.Icc (-1 : ℝ) 1 :=
    ae_all_iff.mpr fun _ ↦ Measure.tendsto_eval_ae_ae.eventually TauCeti.ae_mem_Icc_measureT
  rw [← boxChebyshevMeasure_eq_map_comp a b, ae_map_iff (p := fun x ↦ x ∈ boxSet a b)
    (measurable_boxAffine_comp_toLp a b).aemeasurable (measurableSet_boxSet a b)]
  exact hpi.mono fun y hy k ↦ boxCoordAffine_mem_Icc_of_mem (hab k) (hy k)

/-- A multivariate polynomial vanishing on a non-degenerate box `boxSet a b` (`∀ k, a k < b k`)
is identically zero as a formal polynomial. -/
theorem eq_zero_of_eq_zero_on_boxSet_mvPoly {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {P : MvPolynomial (Fin d) ℝ}
    (hvan : ∀ x ∈ boxSet a b, MvPolynomial.eval (fun k ↦ x k) P = 0) :
    P = 0 := by
  refine MvPolynomial.funext_set (fun k ↦ Set.Icc (a k) (b k))
    (fun k ↦ Set.Icc_infinite (hab k)) fun y hy ↦ ?_
  simpa using hvan (WithLp.toLp 2 y) fun k ↦ hy k (Set.mem_univ k)

/-- Polynomial determination on `boxSet a b`: any polynomial function in
`TauCeti.polynomialsDegLE (Fin d) n` vanishing on `boxSet a b` (`∀ k, a k < b k`) vanishes
everywhere on `EuclideanSpace ℝ (Fin d)`. -/
theorem eq_zero_of_eq_zero_on_boxSet {d n : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : p ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hvan : ∀ x ∈ boxSet a b, p x = 0) :
    ∀ x, p x = 0 := by
  obtain ⟨P, _, rfl⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin d)).mp hp
  have hP0 := eq_zero_of_eq_zero_on_boxSet_mvPoly hab fun x hx ↦ by
    simpa [TauCeti.polynomialEvalₗ_apply] using hvan x hx
  intro x
  simp [TauCeti.polynomialEvalₗ_apply, hP0]

/-- Support of `boxChebyshevMeasure a b` is `ℙ_n`-determining whenever `∀ k, a k < b k`. -/
theorem eq_zero_of_eq_zero_on_support_boxChebyshevMeasure {d n : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) {p : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp : p ∈ TauCeti.polynomialsDegLE (Fin d) n)
    (hvan : ∀ x ∈ (boxChebyshevMeasure a b).support, p x = 0) :
    ∀ x, p x = 0 := by
  rw [support_boxChebyshevMeasure hab] at hvan
  exact eq_zero_of_eq_zero_on_boxSet hab hp hvan

/-- Change-of-variables integral formula reducing integrals against `boxChebyshevMeasure a b`
to `Measure.pi` over `[-1, 1]^d`. -/
theorem integral_boxChebyshevMeasure_eq_pi {d : ℕ} (a b : Fin d → ℝ)
    {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : AEStronglyMeasurable g (boxChebyshevMeasure a b)) :
    ∫ x, g x ∂boxChebyshevMeasure a b =
      ∫ y : Fin d → ℝ, g (boxAffine a b (WithLp.toLp 2 y))
        ∂(Measure.pi fun _ : Fin d ↦ Polynomial.Chebyshev.measureT) := by
  rw [← boxChebyshevMeasure_eq_map_comp a b,
    integral_map (measurable_boxAffine_comp_toLp a b).aemeasurable
      (by rwa [boxChebyshevMeasure_eq_map_comp a b])]; rfl

/-- Fubini factorization for integrals of separable products `∏ k, f k (x k)` against
`boxChebyshevMeasure a b`. -/
theorem integral_prod_boxChebyshevMeasure {d : ℕ} (a b : Fin d → ℝ) (f : Fin d → ℝ → ℝ)
    (hf : ∀ k, Continuous (f k)) :
    ∫ x, (∏ k : Fin d, f k (x k)) ∂boxChebyshevMeasure a b =
      ∏ k : Fin d, ∫ t, f k (boxCoordAffine (a k) (b k) t) ∂Polynomial.Chebyshev.measureT := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, f k (x k)) :=
    continuous_finsetProd Finset.univ fun k _ ↦
      (hf k).comp (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k)
  rw [integral_boxChebyshevMeasure_eq_pi a b hcont.aestronglyMeasurable]
  simp_rw [boxAffine_apply, ← boxCoordAffine_def]
  exact MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun k t ↦ f k (boxCoordAffine (a k) (b k) t))

end ProductMeasure

/-! ### Section 3: Orthonormal Multivariate Chebyshev Basis on Boxes -/

section OrthonormalBasis

/-- 1D normalized Chebyshev mode transplanted to `[a, b]`. -/
@[expose] def chebMode1D (a b : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  TauCeti.normalizedChebyshevT m (boxCoordAffineInv a b x)

theorem chebMode1D_def (a b : ℝ) (m : ℕ) (x : ℝ) :
    chebMode1D a b m x = TauCeti.normalizedChebyshevT m ((2 * x - (a + b)) / (b - a)) := rfl

@[simp]
theorem chebMode1D_neg_one_one (m : ℕ) (x : ℝ) :
    chebMode1D (-1) 1 m x = TauCeti.normalizedChebyshevT m x := by
  rw [chebMode1D, boxCoordAffineInv_neg_one_one]

@[simp]
theorem chebMode1D_zero (a b x : ℝ) :
    chebMode1D a b 0 x = 1 / Real.sqrt Real.pi := by
  rw [chebMode1D_def, TauCeti.normalizedChebyshevT_def, Nat.cast_zero, Chebyshev.T_zero,
    Polynomial.eval_one, TauCeti.chebyshevTNormSq_zero]

theorem chebMode1D_boxCoordAffine {a b : ℝ} (hab : a ≠ b) (m : ℕ) (t : ℝ) :
    chebMode1D a b m (boxCoordAffine a b t) = TauCeti.normalizedChebyshevT m t := by
  rw [chebMode1D, boxCoordAffineInv_boxCoordAffine hab]

@[fun_prop]
theorem continuous_chebMode1D (a b : ℝ) (m : ℕ) : Continuous (chebMode1D a b m) :=
  (TauCeti.continuous_normalizedChebyshevT m).comp (continuous_boxCoordAffineInv a b)

@[fun_prop]
theorem measurable_chebMode1D (a b : ℝ) (m : ℕ) : Measurable (chebMode1D a b m) :=
  (continuous_chebMode1D a b m).measurable

theorem chebMode1D_sq_le {a b : ℝ} (hab : a < b) (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc a b) :
    chebMode1D a b m x ^ 2 ≤ (if m = 0 then 1 else 2) / Real.pi := by
  have ht : boxCoordAffineInv a b x ∈ Set.Icc (-1 : ℝ) 1 :=
    (boxCoordAffineInv_mem_Icc_iff hab).mpr hx
  have hT : |(Chebyshev.T ℝ m).eval (boxCoordAffineInv a b x)| ≤ 1 :=
    Chebyshev.abs_eval_T_real_le_one m (abs_le.mpr ht)
  have hTsq : ((Chebyshev.T ℝ m).eval (boxCoordAffineInv a b x)) ^ 2 ≤ 1 := by
    nlinarith [sq_abs ((Chebyshev.T ℝ m).eval (boxCoordAffineInv a b x)),
      abs_nonneg ((Chebyshev.T ℝ m).eval (boxCoordAffineInv a b x))]
  rw [chebMode1D, TauCeti.normalizedChebyshevT_def, div_pow,
    Real.sq_sqrt (TauCeti.chebyshevTNormSq_pos m).le]
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte, TauCeti.chebyshevTNormSq_zero]
    exact div_le_div_of_nonneg_right hTsq Real.pi_pos.le
  · simp only [hm, ↓reduceIte, TauCeti.chebyshevTNormSq_of_ne_zero hm]
    calc ((Chebyshev.T ℝ m).eval (boxCoordAffineInv a b x)) ^ 2 / (Real.pi / 2)
        ≤ 1 / (Real.pi / 2) := div_le_div_of_nonneg_right hTsq (by positivity)
      _ = 2 / Real.pi := by ring

theorem chebMode1D_right_sq {a b : ℝ} (hab : a < b) (m : ℕ) :
    chebMode1D a b m b ^ 2 = (if m = 0 then 1 else 2) / Real.pi := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  have harg : boxCoordAffineInv a b b = 1 := by
    rw [boxCoordAffineInv_def]; field_simp [hba]; ring
  rw [chebMode1D, harg, TauCeti.normalizedChebyshevT_def, Chebyshev.T_eval_one, one_div, inv_pow,
    Real.sq_sqrt (TauCeti.chebyshevTNormSq_pos m).le]
  by_cases hm : m = 0
  · subst hm; simp [TauCeti.chebyshevTNormSq_zero]
  · simp [hm]

/-- Tensor-product normalized Chebyshev basis polynomial on `boxSet a b`, indexed by
multi-index `α : Fin d → ℕ`. -/
@[expose] def boxChebBasisPoly {d : ℕ} (a b : Fin d → ℝ) (α : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, chebMode1D (a k) (b k) (α k) (x k)

theorem boxChebBasisPoly_def {d : ℕ} (a b : Fin d → ℝ) (α : Fin d → ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boxChebBasisPoly a b α x = ∏ k : Fin d, chebMode1D (a k) (b k) (α k) (x k) := rfl

@[simp]
theorem boxChebBasisPoly_zero {d : ℕ} (a b : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    boxChebBasisPoly a b 0 x = (1 / Real.sqrt Real.pi) ^ d := by
  simp [boxChebBasisPoly_def]

theorem boxChebBasisPoly_boxAffine {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≠ b k)
    (α : Fin d → ℕ) (y : EuclideanSpace ℝ (Fin d)) :
    boxChebBasisPoly a b α (boxAffine a b y) =
      ∏ k : Fin d, TauCeti.normalizedChebyshevT (α k) (y k) := by
  rw [boxChebBasisPoly_def]
  exact Finset.prod_congr rfl fun k _ ↦ chebMode1D_boxCoordAffine (hab k) (α k) (y k)

@[fun_prop]
theorem continuous_boxChebBasisPoly {d : ℕ} (a b : Fin d → ℝ) (α : Fin d → ℕ) :
    Continuous (boxChebBasisPoly a b α) :=
  continuous_finsetProd Finset.univ fun k _ ↦
    (continuous_chebMode1D (a k) (b k) (α k)).comp
      (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k)

@[fun_prop]
theorem measurable_boxChebBasisPoly {d : ℕ} (a b : Fin d → ℝ) (α : Fin d → ℕ) :
    Measurable (boxChebBasisPoly a b α) :=
  (continuous_boxChebBasisPoly a b α).measurable

theorem integrable_boxChebBasisPoly_boxChebyshevMeasure {d : ℕ} (a b : Fin d → ℝ)
    (α : Fin d → ℕ) :
    Integrable (boxChebBasisPoly a b α) (boxChebyshevMeasure a b) := by
  rw [← boxChebyshevMeasure_eq_map_comp a b, integrable_map_measure
    (continuous_boxChebBasisPoly a b α).aestronglyMeasurable
    (measurable_boxAffine_comp_toLp a b).aemeasurable]
  refine (Integrable.fintype_prod (f := fun k t ↦
      chebMode1D (a k) (b k) (α k) (boxCoordAffine (a k) (b k) t)) fun k ↦
    Chebyshev.integrable_measureT (((continuous_chebMode1D (a k) (b k) (α k)).comp
      (continuous_boxCoordAffine (a k) (b k))).continuousOn)).congr ?_
  filter_upwards with y
  simp [boxChebBasisPoly_def, boxAffine_def, boxCoordAffine_def]

theorem integrable_boxChebBasisPoly_mul_boxChebyshevMeasure {d : ℕ} (a b : Fin d → ℝ)
    (α β : Fin d → ℕ) :
    Integrable (fun x ↦ boxChebBasisPoly a b α x * boxChebBasisPoly a b β x)
      (boxChebyshevMeasure a b) := by
  have hcont : Continuous (fun x ↦ boxChebBasisPoly a b α x * boxChebBasisPoly a b β x) :=
    (continuous_boxChebBasisPoly a b α).mul (continuous_boxChebBasisPoly a b β)
  rw [← boxChebyshevMeasure_eq_map_comp a b, integrable_map_measure hcont.aestronglyMeasurable
    (measurable_boxAffine_comp_toLp a b).aemeasurable]
  refine (Integrable.fintype_prod (f := fun k t ↦
      chebMode1D (a k) (b k) (α k) (boxCoordAffine (a k) (b k) t) *
        chebMode1D (a k) (b k) (β k) (boxCoordAffine (a k) (b k) t)) fun k ↦
    Chebyshev.integrable_measureT ((((continuous_chebMode1D (a k) (b k) (α k)).comp
      (continuous_boxCoordAffine (a k) (b k))).mul
      ((continuous_chebMode1D (a k) (b k) (β k)).comp
        (continuous_boxCoordAffine (a k) (b k)))).continuousOn)).congr ?_
  filter_upwards with y
  simp [boxChebBasisPoly_def, boxAffine_def, boxCoordAffine_def, Finset.prod_mul_distrib]

private lemma totalDegree_aeval_linear_le {d : ℕ} (k : Fin d) (c₀ c₁ : ℝ) (q : ℝ[X]) :
    (q.aeval (MvPolynomial.C c₁ * MvPolynomial.X k - MvPolynomial.C c₀)).totalDegree ≤
      q.natDegree := by
  let L : MvPolynomial (Fin d) ℝ := MvPolynomial.C c₁ * MvPolynomial.X k - MvPolynomial.C c₀
  have hL : L.totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans
    (max_le ((MvPolynomial.totalDegree_mul _ _).trans (by simp)) (by simp))
  rw [Polynomial.aeval_eq_sum_range]
  refine MvPolynomial.totalDegree_finsetSum_le fun m hm ↦ ?_
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ((MvPolynomial.totalDegree_pow L m).trans ?_)
  exact (Nat.mul_le_mul_left m hL).trans
    (by simpa using Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))

/-- Every tensor-product Chebyshev basis polynomial `boxChebBasisPoly a b α` with `∑ k, α k ≤ n`
belongs to `TauCeti.polynomialsDegLE (Fin d) n`. -/
theorem boxChebBasisPoly_mem_polynomialsDegLE {d n : ℕ} (a b : Fin d → ℝ)
    {α : Fin d → ℕ} (hα : ∑ k : Fin d, α k ≤ n) :
    boxChebBasisPoly a b α ∈ TauCeti.polynomialsDegLE (Fin d) n := by
  let L : Fin d → MvPolynomial (Fin d) ℝ := fun k ↦
    MvPolynomial.C (2 / (b k - a k)) * MvPolynomial.X k -
      MvPolynomial.C ((a k + b k) / (b k - a k))
  let Q : Fin d → ℝ[X] := fun k ↦
    Polynomial.C (Real.sqrt (TauCeti.chebyshevTNormSq (α k)))⁻¹ * Chebyshev.T ℝ (α k)
  let P : MvPolynomial (Fin d) ℝ := ∏ k : Fin d, (Q k).aeval (L k)
  have hP_deg : P.totalDegree ≤ n := by
    refine (MvPolynomial.totalDegree_finsetProd Finset.univ _).trans
      ((Finset.sum_le_sum fun k _ ↦ ?_).trans hα)
    exact (totalDegree_aeval_linear_le k _ _ (Q k)).trans ((Polynomial.natDegree_C_mul_le _ _).trans
      (Polynomial.natDegree_le_of_degree_le (Chebyshev.degree_T_le (α k))))
  refine (TauCeti.mem_polynomialsDegLE_iff (Fin d)).mpr ⟨P, hP_deg, ?_⟩
  ext x
  rw [TauCeti.polynomialEvalₗ_apply, boxChebBasisPoly_def, map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hLk : MvPolynomial.eval (fun i ↦ x i) (L k) = boxCoordAffineInv (a k) (b k) (x k) := by
    simp only [L, boxCoordAffineInv_def, map_sub, map_mul, MvPolynomial.eval_C,
      MvPolynomial.eval_X]
    ring
  have haev : MvPolynomial.eval (fun i ↦ x i) ((Q k).aeval (L k)) =
      (Q k).eval (MvPolynomial.eval (fun i ↦ x i) (L k)) := by
    have h := Polynomial.aeval_algHom_apply
      (MvPolynomial.aeval (R := ℝ) (fun i ↦ x i)) (L k) (Q k)
    simpa [MvPolynomial.aeval_def, Polynomial.aeval_def] using h.symm
  rw [haev, hLk, chebMode1D, TauCeti.normalizedChebyshevT_def]
  simp [Q, div_eq_inv_mul]

/-- **Orthonormality** of `boxChebBasisPoly a b` with respect to `boxChebyshevMeasure a b`
whenever `a k < b k` for every coordinate `k`. -/
theorem integral_boxChebBasisPoly_mul {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (α β : Fin d → ℕ) :
    ∫ x, boxChebBasisPoly a b α x * boxChebBasisPoly a b β x ∂boxChebyshevMeasure a b =
      if α = β then 1 else 0 := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦
      boxChebBasisPoly a b α x * boxChebBasisPoly a b β x) :=
    (continuous_boxChebBasisPoly a b α).mul (continuous_boxChebBasisPoly a b β)
  rw [integral_boxChebyshevMeasure_eq_pi a b hcont.aestronglyMeasurable]
  have hrew : (fun y : Fin d → ℝ ↦
      boxChebBasisPoly a b α (boxAffine a b (WithLp.toLp 2 y)) *
        boxChebBasisPoly a b β (boxAffine a b (WithLp.toLp 2 y))) =
      fun y ↦ ∏ k : Fin d,
        (TauCeti.normalizedChebyshevT (α k) (y k) *
          TauCeti.normalizedChebyshevT (β k) (y k)) := by
    ext y
    rw [boxChebBasisPoly_boxAffine (fun k ↦ (hab k).ne),
      boxChebBasisPoly_boxAffine (fun k ↦ (hab k).ne), Finset.prod_mul_distrib]
  rw [hrew, MeasureTheory.integral_fintype_prod_eq_prod
    (f := fun k t ↦ TauCeti.normalizedChebyshevT (α k) t * TauCeti.normalizedChebyshevT (β k) t)]
  simp_rw [TauCeti.integral_normalizedChebyshevT_mul_normalizedChebyshevT_measureT_eq_ite]
  by_cases hαβ : α = β
  · subst hαβ; simp
  · rw [ite_eq_right hαβ]
    obtain ⟨k, hk⟩ : ∃ k, α k ≠ β k := Function.ne_iff.mp hαβ
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Equivalence between `Fin ((n + d).choose d)` and bounded-degree multi-indices
`{α : Fin d → ℕ // ∑ k, α k ≤ n}`. -/
@[expose] def boundedDegreeFinEquiv (d n : ℕ) :
    Fin ((n + d).choose d) ≃ {α : Fin d → ℕ // ∑ k : Fin d, α k ≤ n} :=
  (Finset.equivFinOfCardEq (Chebyshev.card_boundedDegreeMultiIndices d n)).symm.trans
    (Equiv.subtypeEquivRight fun _ ↦ Chebyshev.mem_boundedDegreeMultiIndices_iff)

/-- Orthonormal Chebyshev basis function on `boxSet a b` indexed by `Fin ((n + d).choose d)`. -/
@[expose] def boxChebBasisFun (d n : ℕ) (a b : Fin d → ℝ) (j : Fin ((n + d).choose d)) :
    EuclideanSpace ℝ (Fin d) → ℝ :=
  boxChebBasisPoly a b (boundedDegreeFinEquiv d n j).1

theorem boxChebBasisFun_def (d n : ℕ) (a b : Fin d → ℝ) (j : Fin ((n + d).choose d)) :
    boxChebBasisFun d n a b j = boxChebBasisPoly a b (boundedDegreeFinEquiv d n j).1 := rfl

theorem boxChebBasisFun_mem_polynomialsDegLE (d n : ℕ) (a b : Fin d → ℝ)
    (j : Fin ((n + d).choose d)) :
    boxChebBasisFun d n a b j ∈ TauCeti.polynomialsDegLE (Fin d) n :=
  boxChebBasisPoly_mem_polynomialsDegLE a b (boundedDegreeFinEquiv d n j).2

theorem integral_boxChebBasisFun_mul {d n : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    (i j : Fin ((n + d).choose d)) :
    ∫ x, boxChebBasisFun d n a b i x * boxChebBasisFun d n a b j x ∂boxChebyshevMeasure a b =
      if i = j then 1 else 0 := by
  rw [boxChebBasisFun_def, boxChebBasisFun_def, integral_boxChebBasisPoly_mul hab]
  congr 1
  exact propext ((Subtype.coe_injective.comp (boundedDegreeFinEquiv d n).injective).eq_iff)

/-- Linear independence of the product Chebyshev family `boxChebBasisFun d n a b` in
`TauCeti.polynomialsDegLE (Fin d) n` whenever `∀ k, a k < b k`. -/
theorem linearIndependent_boxChebBasisFun {d n : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) :
    LinearIndependent ℝ (fun j : Fin ((n + d).choose d) ↦
      (⟨boxChebBasisFun d n a b j, boxChebBasisFun_mem_polynomialsDegLE d n a b j⟩ :
        TauCeti.polynomialsDegLE (Fin d) n)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hfn : (fun x : EuclideanSpace ℝ (Fin d) ↦
      (∑ j : Fin ((n + d).choose d), c j * boxChebBasisFun d n a b j x) *
        boxChebBasisFun d n a b i x) = fun _ ↦ 0 := by
    have h0 : (∑ j : Fin ((n + d).choose d), c j • boxChebBasisFun d n a b j) = 0 := by
      simpa [Submodule.coe_sum, Submodule.coe_smul] using congrArg Subtype.val hc
    ext x
    have hx := congrFun h0 x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx ⊢
    rw [hx, zero_mul]
  have hint :
      ∫ x, (∑ j : Fin ((n + d).choose d), c j * boxChebBasisFun d n a b j x) *
        boxChebBasisFun d n a b i x ∂boxChebyshevMeasure a b = 0 := by
    rw [hfn, integral_zero]
  simp_rw [Finset.sum_mul, mul_assoc] at hint
  rw [integral_finsetSum Finset.univ (f := fun j x ↦
      c j * (boxChebBasisFun d n a b j x * boxChebBasisFun d n a b i x)) fun j _ ↦ by
    simpa only [boxChebBasisFun_def] using
      (integrable_boxChebBasisPoly_mul_boxChebyshevMeasure a b _ _).const_mul (c j)] at hint
  simp_rw [integral_const_mul, integral_boxChebBasisFun_mul hab, mul_ite, mul_one, mul_zero] at hint
  simpa using hint

/-- The orthonormal tensor-product Chebyshev basis of `TauCeti.polynomialsDegLE (Fin d) n` on
`boxSet a b` (`∀ k, a k < b k`). -/
def boxChebBasis (d n : ℕ) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k) :
    Module.Basis (Fin ((n + d).choose d)) ℝ (TauCeti.polynomialsDegLE (Fin d) n) :=
  have : Nonempty (Fin ((n + d).choose d)) := ⟨⟨0, Nat.choose_pos (Nat.le_add_left d n)⟩⟩
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_boxChebBasisFun hab) (by
    rw [Fintype.card_fin, TauCeti.finrank_polynomialsDegLE, Fintype.card_fin])

@[simp, grind =]
theorem coe_boxChebBasis_apply (d n : ℕ) (a b : Fin d → ℝ) (hab : ∀ k, a k < b k)
    (j : Fin ((n + d).choose d)) :
    (boxChebBasis d n a b hab j : EuclideanSpace ℝ (Fin d) → ℝ) = boxChebBasisFun d n a b j := by
  have : Nonempty (Fin ((n + d).choose d)) := ⟨⟨0, Nat.choose_pos (Nat.le_add_left d n)⟩⟩
  change ((basisOfLinearIndependentOfCardEqFinrank (linearIndependent_boxChebBasisFun hab)
    (by rw [Fintype.card_fin, TauCeti.finrank_polynomialsDegLE, Fintype.card_fin]) j :
      TauCeti.polynomialsDegLE (Fin d) n) : EuclideanSpace ℝ (Fin d) → ℝ) = _
  rw [coe_basisOfLinearIndependentOfCardEqFinrank]

/-- Orthonormal Fourier expansion of any polynomial `q ∈ TauCeti.polynomialsDegLE (Fin d) n` in
terms of `boxChebBasisPoly a b` under `boxChebyshevMeasure a b`. -/
theorem poly_eq_sum_integral_boxChebBasisPoly {d n : ℕ} {a b : Fin d → ℝ}
    (hab : ∀ k, a k < b k) {q : EuclideanSpace ℝ (Fin d) → ℝ}
    (hq : q ∈ TauCeti.polynomialsDegLE (Fin d) n) :
    q = fun x ↦ ∑ α ∈ Chebyshev.boundedDegreeMultiIndices d n,
      (∫ y, q y * boxChebBasisPoly a b α y ∂boxChebyshevMeasure a b) *
        boxChebBasisPoly a b α x := by
  let B := boxChebBasis d n a b hab
  have hrep : (⟨q, hq⟩ : TauCeti.polynomialsDegLE (Fin d) n) =
      ∑ j : Fin ((n + d).choose d), (B.repr ⟨q, hq⟩ j) • B j := (B.sum_repr ⟨q, hq⟩).symm
  have hqeq : q = fun x ↦ ∑ j : Fin ((n + d).choose d),
      B.repr ⟨q, hq⟩ j * boxChebBasisFun d n a b j x := by
    ext x; have hx := congrFun (congrArg Subtype.val hrep) x
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, B, coe_boxChebBasis_apply] at hx; exact hx
  have hcoeff : ∀ i : Fin ((n + d).choose d), B.repr ⟨q, hq⟩ i =
      ∫ y, q y * boxChebBasisFun d n a b i y ∂boxChebyshevMeasure a b := fun i ↦ by
    have hmul : (fun y ↦ q y * boxChebBasisFun d n a b i y) =
        fun y ↦ ∑ j : Fin ((n + d).choose d), B.repr ⟨q, hq⟩ j *
          (boxChebBasisFun d n a b j y * boxChebBasisFun d n a b i y) := by
      ext y; nth_rw 1 [hqeq]; rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hmul, integral_finsetSum Finset.univ (f := fun j y ↦
        B.repr ⟨q, hq⟩ j * (boxChebBasisFun d n a b j y * boxChebBasisFun d n a b i y))
      fun j _ ↦ by
        simpa only [boxChebBasisFun_def] using
          (integrable_boxChebBasisPoly_mul_boxChebyshevMeasure a b _ _).const_mul _]
    simp_rw [integral_const_mul, integral_boxChebBasisFun_mul hab, mul_ite, mul_one, mul_zero]
    simp
  have hqfun : q = fun x ↦ ∑ j : Fin ((n + d).choose d),
      (∫ y, q y * boxChebBasisFun d n a b j y ∂boxChebyshevMeasure a b) *
        boxChebBasisFun d n a b j x := by
    ext x; nth_rw 1 [hqeq]; exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]
  nth_rw 1 [hqfun]; ext x
  exact Finset.sum_bij (fun j _ ↦ (boundedDegreeFinEquiv d n j).1)
    (fun j _ ↦ Chebyshev.mem_boundedDegreeMultiIndices_iff.mpr (boundedDegreeFinEquiv d n j).2)
    (fun _ _ _ _ h ↦ (boundedDegreeFinEquiv d n).injective (Subtype.ext h))
    (fun α hα ↦ ⟨(boundedDegreeFinEquiv d n).symm
      ⟨α, Chebyshev.mem_boundedDegreeMultiIndices_iff.mp hα⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)

theorem card_boundedDegree_fin_two (n : ℕ) :
    (n + 2).choose 2 = (n + 1) * (n + 2) / 2 := by
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm]

theorem card_boundedDegree_fin_three (n : ℕ) :
    (n + 3).choose 3 = (n + 1) * (n + 2) * (n + 3) / 6 := by
  rw [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ, Nat.descFactorial_succ,
    Nat.descFactorial_one, show n + 3 - 2 = n + 1 by omega, show n + 3 - 1 = n + 2 by omega]
  norm_num [Nat.factorial]; ring_nf

/-- The number of basis elements `(n + d).choose d` never exceeds the `(n + 1)^d` tensorial
Gauss–Chebyshev node count. -/
theorem choose_add_le_succ_pow (d n : ℕ) : (n + d).choose d ≤ (n + 1) ^ d := by
  rw [← Chebyshev.card_boundedDegreeMultiIndices d n]
  calc (Chebyshev.boundedDegreeMultiIndices d n).card
      ≤ Fintype.card (Fin d → Fin (n + 1)) := by
        refine Finset.card_le_card_of_injOn
          (fun α k ↦ if h : α k < n + 1 then ⟨α k, h⟩ else 0)
          (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _))
          fun α₁ h₁ α₂ h₂ h ↦ funext fun k ↦ ?_
        have hk₁ : α₁ k < n + 1 := Nat.lt_succ_of_le <|
          (Finset.single_le_sum (f := α₁) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans
            (Chebyshev.mem_boundedDegreeMultiIndices_iff.mp (Finset.mem_coe.mp h₁))
        have hk₂ : α₂ k < n + 1 := Nat.lt_succ_of_le <|
          (Finset.single_le_sum (f := α₂) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)).trans
            (Chebyshev.mem_boundedDegreeMultiIndices_iff.mp (Finset.mem_coe.mp h₂))
        simpa [hk₁, hk₂] using congr_arg Fin.val (congr_fun h k)
    _ = (n + 1) ^ d := by simp

end OrthonormalBasis

/-! ### Section 4: Tensorial Gauss–Chebyshev Quadrature on Boxes -/

section TensorGaussChebyshev

/-- Tensorial `(n + 1)^d`-point Gauss–Chebyshev quadrature node on `boxSet a b`, indexed by
`j : Fin d → Fin (n + 1)`. -/
@[expose] def gaussChebBoxNode {d : ℕ} (a b : Fin d → ℝ) (n : ℕ) (j : Fin d → Fin (n + 1)) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ Chebyshev.affineChebyshevZeroNode (a k) (b k) n (j k)

theorem gaussChebBoxNode_def {d : ℕ} (a b : Fin d → ℝ) (n : ℕ) (j : Fin d → Fin (n + 1)) :
    gaussChebBoxNode a b n j =
      WithLp.toLp 2 fun k ↦ Chebyshev.affineChebyshevZeroNode (a k) (b k) n (j k) := rfl

@[simp, grind =]
theorem gaussChebBoxNode_apply {d : ℕ} (a b : Fin d → ℝ) (n : ℕ) (j : Fin d → Fin (n + 1))
    (k : Fin d) :
    gaussChebBoxNode a b n j k = Chebyshev.affineChebyshevZeroNode (a k) (b k) n (j k) := rfl

/-- Constant positive tensorial Gauss–Chebyshev quadrature weight `(π / (n + 1))^d` on
`Fin d → Fin (n + 1)`. -/
@[expose] def gaussChebBoxWeight (d n : ℕ) : (Fin d → Fin (n + 1)) → ℝ :=
  fun _ ↦ (Real.pi / (n + 1 : ℝ)) ^ d

theorem gaussChebBoxWeight_def (d n : ℕ) (j : Fin d → Fin (n + 1)) :
    gaussChebBoxWeight d n j = (Real.pi / (n + 1 : ℝ)) ^ d := rfl

theorem gaussChebBoxWeight_pos (d n : ℕ) (j : Fin d → Fin (n + 1)) :
    0 < gaussChebBoxWeight d n j := by rw [gaussChebBoxWeight_def]; positivity

theorem gaussChebBoxNode_mem_boxSet {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k ≤ b k) (n : ℕ)
    (j : Fin d → Fin (n + 1)) : gaussChebBoxNode a b n j ∈ boxSet a b := fun k ↦
  Chebyshev.affineChebyshevZeroNode_mem_Icc (hab k) n (j k)

theorem gaussChebBoxNode_injective {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k) (n : ℕ) :
    Function.Injective (gaussChebBoxNode a b n) := by
  intro i j hij; ext k
  exact congr_arg Fin.val (Chebyshev.injective_affineChebyshevZeroNode (hab k) n
    (congr_fun (congr_arg WithLp.ofLp hij) k))

theorem sum_gaussChebBoxWeight (d n : ℕ) :
    ∑ j : Fin d → Fin (n + 1), gaussChebBoxWeight d n j = Real.pi ^ d := by
  simp only [gaussChebBoxWeight_def, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul]
  push_cast; rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero d (by positivity))]

theorem card_gaussChebBox_fin_two (n : ℕ) :
    Fintype.card (Fin 2 → Fin (n + 1)) = (n + 1) ^ 2 := by simp

theorem card_gaussChebBox_fin_three (n : ℕ) :
    Fintype.card (Fin 3 → Fin (n + 1)) = (n + 1) ^ 3 := by simp

/-- Separable tensor-product exactness of the `(n + 1)^d`-point Gauss–Chebyshev rule for any
product `∏ k, (f k).eval (x k)` of univariate polynomials with `∀ k, (f k).natDegree ≤ 2 * n + 1`.
-/
theorem integral_prod_eval_eq_sum_gaussChebBox {d n : ℕ} (a b : Fin d → ℝ)
    (f : Fin d → ℝ[X]) (hf : ∀ k, (f k).natDegree ≤ 2 * n + 1) :
    ∫ x, (∏ k : Fin d, (f k).eval (x k)) ∂boxChebyshevMeasure a b =
      ∑ j : Fin d → Fin (n + 1),
        gaussChebBoxWeight d n j * ∏ k : Fin d, (f k).eval (gaussChebBoxNode a b n j k) := by
  rw [integral_prod_boxChebyshevMeasure a b (fun k t ↦ (f k).eval t) fun k ↦ (f k).continuous]
  let g : Fin d → ℝ[X] := fun k ↦
    (f k).comp (Polynomial.C ((a k + b k) / 2) + Polynomial.C ((b k - a k) / 2) * Polynomial.X)
  have hg_deg : ∀ k, (g k).natDegree ≤ 2 * n + 1 := fun k ↦ by
    have hlin : (Polynomial.C ((a k + b k) / 2) +
        Polynomial.C ((b k - a k) / 2) * Polynomial.X).natDegree ≤ 1 :=
      Polynomial.natDegree_add_le_of_degree_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_le))
    exact Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul (hf k) hlin).trans (by simp))
  have hg_eval : ∀ k t, (g k).eval t = (f k).eval (boxCoordAffine (a k) (b k) t) := fun k t ↦ by
    simp only [g, boxCoordAffine_def, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]; ring_nf
  calc ∏ k : Fin d, ∫ t, (f k).eval (boxCoordAffine (a k) (b k) t) ∂Chebyshev.measureT
      = ∏ k : Fin d, ∫ t, (g k).eval t ∂Chebyshev.measureT :=
        Finset.prod_congr rfl fun k _ ↦ by simp_rw [hg_eval]
    _ = ∏ k : Fin d, ((Real.pi / (n + 1 : ℝ)) *
          ∑ m : Fin (n + 1), (g k).eval (Chebyshev.chebyshevZeroNode n m)) :=
        Finset.prod_congr rfl fun k _ ↦
          Chebyshev.integral_eval_eq_sum_chebyshevZeroNode n (hg_deg k)
    _ = (Real.pi / (n + 1 : ℝ)) ^ d * ∏ k : Fin d, ∑ m : Fin (n + 1),
          (f k).eval (Chebyshev.affineChebyshevZeroNode (a k) (b k) n m) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        congr 1; refine Finset.prod_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hg_eval, boxCoordAffine_def, Chebyshev.affineChebyshevZeroNode_def]
    _ = (Real.pi / (n + 1 : ℝ)) ^ d *
          ∑ j : Fin d → Fin (n + 1), ∏ k : Fin d, (f k).eval (gaussChebBoxNode a b n j k) := by
        rw [Fintype.prod_sum]; rfl
    _ = ∑ j : Fin d → Fin (n + 1),
          gaussChebBoxWeight d n j * ∏ k : Fin d, (f k).eval (gaussChebBoxNode a b n j k) := by
        rw [Finset.mul_sum]; rfl

/-- **Tensorial Gauss–Chebyshev quadrature exactness (odd degree `2 * n + 1`)**: the
`(n + 1)^d`-point Gauss–Chebyshev rule integrates every polynomial
`q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n + 1)` exactly against `boxChebyshevMeasure a b`. -/
theorem integral_poly_eq_sum_gaussChebBox_odd {d n : ℕ} (a b : Fin d → ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n + 1)) :
    ∫ x, q x ∂boxChebyshevMeasure a b =
      ∑ j : Fin d → Fin (n + 1), gaussChebBoxWeight d n j * q (gaussChebBoxNode a b n j) := by
  obtain ⟨P, hP, rfl⟩ := (TauCeti.mem_polynomialsDegLE_iff (Fin d)).mp hq
  have hsum : ∀ x : EuclideanSpace ℝ (Fin d),
      TauCeti.polynomialEvalₗ (Fin d) P x =
        ∑ s ∈ P.support, P.coeff s * ∏ k : Fin d, (x k) ^ (s k) := fun x ↦ by
    rw [TauCeti.polynomialEvalₗ_apply]; nth_rw 1 [MvPolynomial.as_sum P]; rw [map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ by simp)]
  simp_rw [hsum]
  have hint_term : ∀ s ∈ P.support,
      Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ P.coeff s * ∏ k : Fin d, (x k) ^ (s k))
        (boxChebyshevMeasure a b) := fun s _ ↦ by
    have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ ∏ k : Fin d, (x k) ^ (s k)) :=
      continuous_finsetProd Finset.univ fun k _ ↦
        (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) k).pow (s k)
    refine Integrable.const_mul ?_ (P.coeff s)
    rw [← boxChebyshevMeasure_eq_map_comp a b, integrable_map_measure hcont.aestronglyMeasurable
      (measurable_boxAffine_comp_toLp a b).aemeasurable]
    refine (Integrable.fintype_prod (f := fun k t ↦ (boxCoordAffine (a k) (b k) t) ^ (s k))
      fun k ↦ Chebyshev.integrable_measureT
        (((continuous_boxCoordAffine (a k) (b k)).pow (s k)).continuousOn)).congr ?_
    filter_upwards with y; simp [boxAffine_def, boxCoordAffine_def]
  rw [integral_finsetSum P.support hint_term]
  have hrhs :
      ∑ j : Fin d → Fin (n + 1),
        gaussChebBoxWeight d n j * ∑ s ∈ P.support,
          P.coeff s * ∏ k : Fin d, (gaussChebBoxNode a b n j k) ^ (s k) =
      ∑ s ∈ P.support, P.coeff s * ∑ j : Fin d → Fin (n + 1),
        gaussChebBoxWeight d n j * ∏ k : Fin d, (gaussChebBoxNode a b n j k) ^ (s k) := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hrhs]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [integral_const_mul]
  congr 1
  have hdeg : ∀ k : Fin d, ((Polynomial.X : ℝ[X]) ^ (s k)).natDegree ≤ 2 * n + 1 := fun k ↦ by
    refine (Polynomial.natDegree_X_pow_le (s k)).trans ?_
    have hsdeg : s.sum (fun _ e ↦ e) ≤ 2 * n + 1 := (MvPolynomial.le_totalDegree hs).trans hP
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)] at hsdeg
    exact (Finset.single_le_sum (f := fun i ↦ s i) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ k)).trans hsdeg
  simpa using integral_prod_eval_eq_sum_gaussChebBox a b
    (fun k ↦ (Polynomial.X : ℝ[X]) ^ (s k)) hdeg

/-- **Tensorial Gauss–Chebyshev quadrature exactness (ADE `2 * n`)**: the `(n + 1)^d`-point
Gauss–Chebyshev rule integrates every polynomial `q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n)`
exactly against `boxChebyshevMeasure a b`. -/
theorem integral_poly_eq_sum_gaussChebBox {d n : ℕ} (a b : Fin d → ℝ)
    {q : EuclideanSpace ℝ (Fin d) → ℝ} (hq : q ∈ TauCeti.polynomialsDegLE (Fin d) (2 * n)) :
    ∫ x, q x ∂boxChebyshevMeasure a b =
      ∑ j : Fin d → Fin (n + 1), gaussChebBoxWeight d n j * q (gaussChebBoxNode a b n j) :=
  integral_poly_eq_sum_gaussChebBox_odd a b
    (TauCeti.polynomialsDegLE_mono (Fin d) (Nat.le_succ (2 * n)) hq)

/-- Discrete orthogonality of `boxChebBasisPoly a b` on the tensorial Gauss–Chebyshev nodes for
total degrees `≤ n` (`∀ k, a k < b k`). -/
theorem sum_gaussChebBox_mul_boxChebBasisPoly {d n : ℕ} {a b : Fin d → ℝ} (hab : ∀ k, a k < b k)
    {α β : Fin d → ℕ} (hα : ∑ k : Fin d, α k ≤ n) (hβ : ∑ k : Fin d, β k ≤ n) :
    ∑ j : Fin d → Fin (n + 1),
        gaussChebBoxWeight d n j *
          (boxChebBasisPoly a b α (gaussChebBoxNode a b n j) *
            boxChebBasisPoly a b β (gaussChebBoxNode a b n j)) =
      if α = β then 1 else 0 := by
  obtain ⟨P₁, hP₁, hP₁eq⟩ :=
    (TauCeti.mem_polynomialsDegLE_iff (Fin d)).mp (boxChebBasisPoly_mem_polynomialsDegLE a b hα)
  obtain ⟨P₂, hP₂, hP₂eq⟩ :=
    (TauCeti.mem_polynomialsDegLE_iff (Fin d)).mp (boxChebBasisPoly_mem_polynomialsDegLE a b hβ)
  have hprod_mem : (fun x ↦ boxChebBasisPoly a b α x * boxChebBasisPoly a b β x) ∈
      TauCeti.polynomialsDegLE (Fin d) (2 * n) := by
    refine (TauCeti.mem_polynomialsDegLE_iff (Fin d)).mpr
      ⟨P₁ * P₂, (MvPolynomial.totalDegree_mul P₁ P₂).trans (by omega), ?_⟩
    ext x; simp [← hP₁eq, ← hP₂eq]
  rw [← integral_poly_eq_sum_gaussChebBox a b hprod_mem, integral_boxChebBasisPoly_mul hab α β]

end TensorGaussChebyshev

/-! ### Section 5: Bivariate Christoffel Polynomial Bound -/

section ChristoffelBound

/-- Diagonal of the degree-`n` Christoffel reproducing kernel (reciprocal Christoffel function)
for the orthonormal Chebyshev basis on `boxSet a b`: `K_n(x, x) = ∑_{‖α‖₁ ≤ n} p_α(x)^2`. -/
@[expose] def boxChristoffelDiag {d : ℕ} (a b : Fin d → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α ∈ Chebyshev.boundedDegreeMultiIndices d n, boxChebBasisPoly a b α x ^ 2

theorem boxChristoffelDiag_def {d : ℕ} (a b : Fin d → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boxChristoffelDiag a b n x =
      ∑ α ∈ Chebyshev.boundedDegreeMultiIndices d n, boxChebBasisPoly a b α x ^ 2 := rfl

theorem boxChristoffelDiag_eq_sum_fin {d : ℕ} (a b : Fin d → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    boxChristoffelDiag a b n x =
      ∑ j : Fin ((n + d).choose d), boxChebBasisFun d n a b j x ^ 2 := by
  rw [boxChristoffelDiag_def]; symm
  exact Finset.sum_bij (fun j _ ↦ (boundedDegreeFinEquiv d n j).1)
    (fun j _ ↦ Chebyshev.mem_boundedDegreeMultiIndices_iff.mpr (boundedDegreeFinEquiv d n j).2)
    (fun _ _ _ _ h ↦ (boundedDegreeFinEquiv d n).injective (Subtype.ext h))
    (fun α hα ↦ ⟨(boundedDegreeFinEquiv d n).symm
      ⟨α, Chebyshev.mem_boundedDegreeMultiIndices_iff.mp hα⟩, Finset.mem_univ _, by simp⟩)
    (fun _ _ ↦ rfl)

theorem boxChristoffelDiag_nonneg {d : ℕ} (a b : Fin d → ℝ) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ boxChristoffelDiag a b n x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[fun_prop]
theorem continuous_boxChristoffelDiag {d : ℕ} (a b : Fin d → ℝ) (n : ℕ) :
    Continuous (boxChristoffelDiag a b n) :=
  continuous_finsetSum _ fun α _ ↦ (continuous_boxChebBasisPoly a b α).pow 2

private lemma boundedDegreeMultiIndices_two_succ (n : ℕ) :
    Chebyshev.boundedDegreeMultiIndices 2 (n + 1) =
      Chebyshev.boundedDegreeMultiIndices 2 n ∪
        (Finset.range (n + 2)).image (fun i ↦ ![i, n + 1 - i]) := by
  ext α
  simp only [Finset.mem_union, Chebyshev.mem_boundedDegreeMultiIndices_iff,
    Fin.sum_univ_two, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hα
    by_cases hle : α 0 + α 1 ≤ n
    · exact Or.inl hle
    · refine Or.inr ⟨α 0, by omega, ?_⟩
      ext k; fin_cases k <;> simp [show α 1 = n + 1 - α 0 by omega]
  · rintro (hle | ⟨i, _, rfl⟩)
    · omega
    · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; omega

private lemma disjoint_boundedDegreeMultiIndices_two_succ (n : ℕ) :
    Disjoint (Chebyshev.boundedDegreeMultiIndices 2 n)
      ((Finset.range (n + 2)).image (fun i ↦ ![i, n + 1 - i])) := by
  rw [Finset.disjoint_left]; rintro α h1 h2
  simp only [Chebyshev.mem_boundedDegreeMultiIndices_iff, Fin.sum_univ_two, Finset.mem_image,
    Finset.mem_range] at h1 h2
  obtain ⟨i, _, rfl⟩ := h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1; omega

private lemma sum_diag_two_chebWeightFactor (n : ℕ) :
    ∑ i ∈ Finset.range (n + 2),
        ((if i = 0 then (1 : ℝ) else 2) * (if n + 1 - i = 0 then (1 : ℝ) else 2)) =
      4 * (n : ℝ) + 4 := by
  have h1 : ∀ i ∈ Finset.range (n + 2),
      (if i = 0 then (1 : ℝ) else 2) * (if n + 1 - i = 0 then (1 : ℝ) else 2) =
        4 - (if i = 0 then (2 : ℝ) else 0) - (if i = n + 1 then (2 : ℝ) else 0) := by
    intro i hi
    have hi_lt : i < n + 2 := Finset.mem_range.mp hi
    by_cases hi0 : i = 0
    · subst hi0; simp; norm_num
    · by_cases hin : i = n + 1
      · subst hin; simp; norm_num
      · have hsub : n + 1 - i ≠ 0 := by omega
        simp [hi0, hin, hsub]; norm_num
  have hlt : n + 1 < n + 2 := by omega
  rw [Finset.sum_congr rfl h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp only [Finset.mem_range, Nat.zero_lt_succ, ↓reduceIte, hlt]
  push_cast; ring

private lemma sum_boundedDegreeMultiIndices_two_chebWeightFactor (n : ℕ) :
    ∑ α ∈ Chebyshev.boundedDegreeMultiIndices 2 n,
        ((if α 0 = 0 then (1 : ℝ) else 2) * (if α 1 = 0 then (1 : ℝ) else 2)) =
      2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1 := by
  induction n with
  | zero =>
    have h0 : Chebyshev.boundedDegreeMultiIndices 2 0 = {![0, 0]} := by
      ext α
      simp only [Chebyshev.mem_boundedDegreeMultiIndices_iff, Fin.sum_univ_two,
        Finset.mem_singleton, Nat.le_zero, Nat.add_eq_zero_iff]
      refine ⟨fun ⟨h0, h1⟩ ↦ by ext k; fin_cases k <;> simp [h0, h1], fun h ↦ by simp [h]⟩
    rw [h0, Finset.sum_singleton]; norm_num
  | succ n ih =>
    rw [boundedDegreeMultiIndices_two_succ,
      Finset.sum_union (disjoint_boundedDegreeMultiIndices_two_succ n), ih, Finset.sum_image]
    · have hdiag : ∑ i ∈ Finset.range (n + 2),
          ((if (![i, n + 1 - i] : Fin 2 → ℕ) 0 = 0 then (1 : ℝ) else 2) *
            (if (![i, n + 1 - i] : Fin 2 → ℕ) 1 = 0 then (1 : ℝ) else 2)) =
          4 * (n : ℝ) + 4 := by
        rw [Finset.sum_congr rfl fun i _ ↦ by
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; split_ifs <;> rfl]
        exact sum_diag_two_chebWeightFactor n
      rw [hdiag]; push_cast; ring
    · intro i₁ _ i₂ _ h; simpa using congrFun h 0

/-- Exact quadratic upper bound for the bivariate Chebyshev Christoffel diagonal on any rectangle
`boxSet a b` (`a k < b k`). -/
theorem boxChristoffelDiag_le {a b : Fin 2 → ℝ} (hab : ∀ k, a k < b k) (n : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ boxSet a b) :
    boxChristoffelDiag a b n x ≤ (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi ^ 2 := by
  rw [boxChristoffelDiag_def]
  have hterm : ∀ α ∈ Chebyshev.boundedDegreeMultiIndices 2 n,
      boxChebBasisPoly a b α x ^ 2 ≤
        ((if α 0 = 0 then (1 : ℝ) else 2) * (if α 1 = 0 then (1 : ℝ) else 2)) / Real.pi ^ 2 := by
    intro α _
    rw [boxChebBasisPoly_def, Fin.prod_univ_two, mul_pow]
    calc chebMode1D (a 0) (b 0) (α 0) (x 0) ^ 2 * chebMode1D (a 1) (b 1) (α 1) (x 1) ^ 2
        ≤ ((if α 0 = 0 then 1 else 2) / Real.pi) * ((if α 1 = 0 then 1 else 2) / Real.pi) :=
          mul_le_mul (chebMode1D_sq_le (hab 0) (α 0) (hx 0))
            (chebMode1D_sq_le (hab 1) (α 1) (hx 1)) (sq_nonneg _) (by positivity)
      _ = ((if α 0 = 0 then 1 else 2) * (if α 1 = 0 then 1 else 2)) / Real.pi ^ 2 := by ring
  calc ∑ α ∈ Chebyshev.boundedDegreeMultiIndices 2 n, boxChebBasisPoly a b α x ^ 2
      ≤ ∑ α ∈ Chebyshev.boundedDegreeMultiIndices 2 n,
          ((if α 0 = 0 then (1 : ℝ) else 2) * (if α 1 = 0 then (1 : ℝ) else 2)) / Real.pi ^ 2 :=
        Finset.sum_le_sum hterm
    _ = (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi ^ 2 := by
        rw [← Finset.sum_div, sum_boundedDegreeMultiIndices_two_chebWeightFactor]

/-- Square-root Christoffel bound on any bivariate rectangle `boxSet a b` (`a k < b k`):
`√(K_n(x, x)) ≤ √(2 n^2 + 2 n + 1) / π`. -/
theorem sqrt_boxChristoffelDiag_le {a b : Fin 2 → ℝ} (hab : ∀ k, a k < b k) (n : ℕ)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ boxSet a b) :
    Real.sqrt (boxChristoffelDiag a b n x) ≤
      Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi := by
  calc Real.sqrt (boxChristoffelDiag a b n x)
      ≤ Real.sqrt ((2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi ^ 2) :=
        Real.sqrt_le_sqrt (boxChristoffelDiag_le hab n hx)
    _ = Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_sq Real.pi_pos.le]

/-- Christoffel polynomial bound on the unit square `[-1, 1]^2`:
`√(K_n(x, x)) ≤ √(2 n^2 + 2 n + 1) / π` for every `x ∈ [-1, 1]^2`. -/
theorem sqrt_boxChristoffelDiag_unitSquare_le (n : ℕ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ boxSet (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))) :
    Real.sqrt (boxChristoffelDiag (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) n x) ≤
      Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi :=
  sqrt_boxChristoffelDiag_le (fun _ ↦ by norm_num) n hx

/-- Corner sharpness: `boxChristoffelDiag a b n` attains `(2 n^2 + 2 n + 1) / π^2` at the
upper-right corner `WithLp.toLp 2 b`. -/
theorem boxChristoffelDiag_corner_eq {a b : Fin 2 → ℝ} (hab : ∀ k, a k < b k) (n : ℕ) :
    boxChristoffelDiag a b n (WithLp.toLp 2 b) =
      (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi ^ 2 := by
  rw [boxChristoffelDiag_def]
  have hterm : ∀ α ∈ Chebyshev.boundedDegreeMultiIndices 2 n,
      boxChebBasisPoly a b α (WithLp.toLp 2 b) ^ 2 =
        ((if α 0 = 0 then (1 : ℝ) else 2) * (if α 1 = 0 then (1 : ℝ) else 2)) / Real.pi ^ 2 := by
    intro α _
    rw [boxChebBasisPoly_def, Fin.prod_univ_two, mul_pow]
    change chebMode1D (a 0) (b 0) (α 0) (b 0) ^ 2 *
        chebMode1D (a 1) (b 1) (α 1) (b 1) ^ 2 = _
    rw [chebMode1D_right_sq (hab 0), chebMode1D_right_sq (hab 1)]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_div,
    sum_boundedDegreeMultiIndices_two_chebWeightFactor]

/-- Attainment of the maximum of `√(K_n(x, x))` on `[-1, 1]^2` and upper bound
`≤ √(2 n^2 + 2 n + 1) / π`. -/
theorem exists_isMaxOn_boxChristoffelDiag_unitSquare (n : ℕ) :
    ∃ x₀ ∈ boxSet (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)),
      IsMaxOn (fun x ↦ Real.sqrt (boxChristoffelDiag
        (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) n x))
        (boxSet (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ))) x₀ ∧
      Real.sqrt (boxChristoffelDiag
        (fun _ : Fin 2 ↦ (-1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) n x₀) ≤
        Real.sqrt (2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) + 1) / Real.pi := by
  let a : Fin 2 → ℝ := fun _ ↦ -1; let b : Fin 2 → ℝ := fun _ ↦ 1
  obtain ⟨x₀, hx₀, hmax⟩ := (isCompact_boxSet a b).exists_isMaxOn
    (nonempty_boxSet (a := a) (b := b) fun _ ↦ by norm_num)
    ((continuous_boxChristoffelDiag a b n).sqrt.continuousOn)
  exact ⟨x₀, hx₀, hmax, sqrt_boxChristoffelDiag_unitSquare_le n hx₀⟩

end ChristoffelBound

end

end Papers.arxiv_2510_23069

end
