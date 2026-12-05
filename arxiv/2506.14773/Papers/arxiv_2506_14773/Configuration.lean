module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Colangelo, "Configurations in the
   Euclidean plane associated to a system of equations", arXiv:2506.14773,
   https://arxiv.org/abs/2506.14773. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Planar Point Configurations and Rational Distance-Squared Systems

This module formalizes the geometric configuration hypotheses, the real and complex forms of the
four-point inverse-squared-distance system, and the rational auxiliary functions $\Gamma_T(Y)$
from Sections 1 and 3 of Francesco Colangelo, *"Configurations in the Euclidean plane associated
to a system of equations"* (`arXiv:2506.14773v1`).

Given four points $A, B, C, D$ in the Euclidean plane `EuclideanSpace ℝ (Fin 2)` (indexed as
`P : Fin 4 → EuclideanSpace ℝ (Fin 2)`) and four real parameters `k : Fin 4 → ℝ`, System (*) asks
for pairs `(X, Y)` (in `EuclideanSpace ℝ (Fin 2)` or in the complexified plane `Fin 2 → ℂ`) with
non-vanishing squared distances to each `P i` satisfying
$$
  \frac{1}{\|X - P_i\|^2} + \frac{1}{\|Y - P_i\|^2} = k_i \qquad (i \in \mathrm{Fin}\,4).
$$

## Main declarations

- `embedRealPlane`: coordinatewise inclusion of `EuclideanSpace ℝ (Fin 2)` into
  `Fin 2 → ℂ`, characterized by vanishing imaginary parts (`mem_range_embedRealPlane_iff`).
- `complexDistSq`, `complexNormSq`: complex bilinear
  squared-distance and squared-norm forms on `Fin 2 → ℂ`, extending the Euclidean squared norm via
  `complexDistSq_embedRealPlane` and `complexNormSq_embedRealPlane`.
- `IsRealSystemSolution`, `IsComplexSystemSolution`: real and
  complex solutions `(X, Y)` of System (*) with explicit non-zero denominator guards.
- `planarDet`, `NoThreeCollinear`: planar signed-area
  determinant characterizing collinearity of triples (`collinear_triple_iff_planarDet_eq_zero`)
  and general-position Condition $(i)$ for four-point planar configurations, alongside
  `coplanar_subset_euclideanPlane` and the complex-conjugate collinearity criterion
  `collinear_of_notMem_range_embedRealPlane_of_im_complexDistSq_eq_zero`.
- `configCircle`, `NoThreeCirclesCommonPoint`: locus
  $\{Q \mid k_T \|Q - T\|^2 = 1\}$ (matching `Metric.sphere T (1 / √kT)` for `0 < kT` and `∅` for
  `kT ≤ 0`) and Condition $(ii)$ excluding triple circle intersections in the real plane.
- `gammaVal`: rational function
  $\Gamma_T(Y) = \frac{\|Y - T\|^2}{k_T \|Y - T\|^2 - 1} - \|T\|^2$, rewriting System (*) as
  $\|X - P_i\|^2 = \Gamma_{P_i}(Y) + \|P_i\|^2$
  (`IsComplexSystemSolution.complexDistSq_eq_gammaVal_add_normSq`) and yielding the real
  circle-intersection collinearity criterion `collinear_of_isRealSystemSolution_ne_of_gammaVal_eq`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.14773v1`):

- Section 1, Equations `\label{egy2}` and `\label{egy}`: `IsRealSystemSolution`,
  `IsComplexSystemSolution`.
- Section 1, Conditions $(i)$ and $(ii)$ of `\label{main}`: `NoThreeCollinear`, `configCircle`,
  `NoThreeCirclesCommonPoint`.
- Section 3, Equations `\label{eq241}` and `\label{eq242}`, and lines 163–164: `gammaVal`,
  `IsComplexSystemSolution.mul_complexDistSq_sub_one_ne_zero`,
  `IsComplexSystemSolution.complexDistSq_eq_gammaVal_add_normSq`,
  `collinear_of_isRealSystemSolution_ne_of_gammaVal_eq`.
- Section 5.1, line 326 (complex-point collinearity step):
  `collinear_of_notMem_range_embedRealPlane_of_im_complexDistSq_eq_zero`.

## Formalization Notes

- **Statement phrasing in Condition $(i)$ (`arXiv:2506.14773v1`, Abstract line 65 and Section 1
  `\label{main}` line 111)**: Condition $(i)$ is printed as *"no three of the fixed points
  $A, B, C, D$ are coplanar"* (carried over from the three-dimensional Condition (I) of
  Korchmáros cited at line 85). In the two-dimensional Euclidean plane every subset is coplanar
  (`coplanar_subset_euclideanPlane`); throughout the proofs and examples (Section 4 line 183,
  Section 5.1 lines 319 and 326, and Section 6.0.2 line 597) the author consistently uses the
  intended planar general-position condition that no three of $A, B, C, D$ are collinear,
  formalized here as `NoThreeCollinear`.
-/

@[expose] public section

namespace Papers.arxiv_2506_14773

/-! ### Complexification of the real Euclidean plane -/

/-- Coordinatewise inclusion of the real Euclidean plane `EuclideanSpace ℝ (Fin 2)` into the
complex affine plane `Fin 2 → ℂ`. -/
def embedRealPlane (T : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℂ :=
  fun j ↦ (T j : ℂ)

theorem embedRealPlane_def (T : EuclideanSpace ℝ (Fin 2)) :
    embedRealPlane T = fun j ↦ (T j : ℂ) :=
  rfl

@[simp, grind =]
theorem embedRealPlane_apply (T : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    embedRealPlane T j = (T j : ℂ) :=
  rfl

@[simp]
theorem embedRealPlane_zero : embedRealPlane 0 = 0 := by
  ext j
  simp

@[simp]
theorem embedRealPlane_add (A B : EuclideanSpace ℝ (Fin 2)) :
    embedRealPlane (A + B) = embedRealPlane A + embedRealPlane B := by
  ext j
  simp

@[simp]
theorem embedRealPlane_sub (A B : EuclideanSpace ℝ (Fin 2)) :
    embedRealPlane (A - B) = embedRealPlane A - embedRealPlane B := by
  ext j
  simp

@[simp]
theorem embedRealPlane_neg (A : EuclideanSpace ℝ (Fin 2)) :
    embedRealPlane (-A) = -embedRealPlane A := by
  ext j
  simp

/-- The coordinatewise inclusion of `EuclideanSpace ℝ (Fin 2)` into `Fin 2 → ℂ` is injective. -/
theorem embedRealPlane_injective : Function.Injective embedRealPlane := by
  intro A B h
  ext j
  exact Complex.ofReal_injective (congr_fun h j)

@[simp]
theorem embedRealPlane_inj {A B : EuclideanSpace ℝ (Fin 2)} :
    embedRealPlane A = embedRealPlane B ↔ A = B :=
  embedRealPlane_injective.eq_iff

/-- A point `Z : Fin 2 → ℂ` lies in the image of `embedRealPlane` if and only if both of its
coordinates have zero imaginary part. -/
theorem mem_range_embedRealPlane_iff {Z : Fin 2 → ℂ} :
    Z ∈ Set.range embedRealPlane ↔ ∀ j, (Z j).im = 0 := by
  constructor
  · rintro ⟨T, rfl⟩ j
    simp
  · intro him
    refine ⟨WithLp.toLp 2 (fun j ↦ (Z j).re), ?_⟩
    ext j
    exact Complex.ext rfl (him j).symm

/-! ### Complexified squared distance and squared norm -/

private lemma real_norm_sq_fin2 (T : EuclideanSpace ℝ (Fin 2)) :
    ‖T‖ ^ 2 = T 0 ^ 2 + T 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

/-- Algebraic squared-distance polynomial $(X_0 - Z_0)^2 + (X_1 - Z_1)^2$ on `Fin 2 → ℂ`. -/
def complexDistSq (X Z : Fin 2 → ℂ) : ℂ :=
  (X 0 - Z 0) ^ 2 + (X 1 - Z 1) ^ 2

theorem complexDistSq_def (X Z : Fin 2 → ℂ) :
    complexDistSq X Z = (X 0 - Z 0) ^ 2 + (X 1 - Z 1) ^ 2 :=
  rfl

/-- Algebraic squared-norm polynomial $Z_0^2 + Z_1^2$ on `Fin 2 → ℂ`. -/
def complexNormSq (Z : Fin 2 → ℂ) : ℂ :=
  Z 0 ^ 2 + Z 1 ^ 2

theorem complexNormSq_def (Z : Fin 2 → ℂ) :
    complexNormSq Z = Z 0 ^ 2 + Z 1 ^ 2 :=
  rfl

@[simp]
theorem complexDistSq_self (X : Fin 2 → ℂ) : complexDistSq X X = 0 := by
  simp [complexDistSq_def]

/-- Symmetry of the algebraic squared-distance form `complexDistSq`. -/
theorem complexDistSq_comm (X Z : Fin 2 → ℂ) :
    complexDistSq X Z = complexDistSq Z X := by
  rw [complexDistSq_def, complexDistSq_def]
  ring

@[simp]
theorem complexDistSq_zero_right (X : Fin 2 → ℂ) :
    complexDistSq X 0 = complexNormSq X := by
  simp [complexDistSq_def, complexNormSq_def]

@[simp]
theorem complexDistSq_zero_left (Z : Fin 2 → ℂ) :
    complexDistSq 0 Z = complexNormSq Z := by
  rw [complexDistSq_comm, complexDistSq_zero_right]

@[simp]
theorem complexNormSq_zero : complexNormSq 0 = 0 := by
  simp [complexNormSq_def]

/-- On embedded real points, `complexDistSq` coincides with the cast of the squared Euclidean
distance `‖X - T‖ ^ 2`. -/
@[simp]
theorem complexDistSq_embedRealPlane (X T : EuclideanSpace ℝ (Fin 2)) :
    complexDistSq (embedRealPlane X) (embedRealPlane T) = ((‖X - T‖ ^ 2 : ℝ) : ℂ) := by
  rw [complexDistSq_def, real_norm_sq_fin2]
  push_cast
  simp

/-- On embedded real points, `complexNormSq` coincides with the cast of the squared Euclidean
norm `‖T‖ ^ 2`. -/
@[simp]
theorem complexNormSq_embedRealPlane (T : EuclideanSpace ℝ (Fin 2)) :
    complexNormSq (embedRealPlane T) = ((‖T‖ ^ 2 : ℝ) : ℂ) := by
  rw [complexNormSq_def, real_norm_sq_fin2]
  push_cast
  simp

/-- Difference of two algebraic squared distances from `X`, isolating the linear dot-product term
`2 * ((A 0 - T 0) * X 0 + (A 1 - T 1) * X 1)`. -/
theorem complexDistSq_sub_complexDistSq (X A T : Fin 2 → ℂ) :
    complexDistSq X T - complexDistSq X A =
      2 * ((A 0 - T 0) * X 0 + (A 1 - T 1) * X 1) + complexNormSq T - complexNormSq A := by
  rw [complexDistSq_def, complexDistSq_def, complexNormSq_def, complexNormSq_def]
  ring

/-! ### Real and complex solutions of System (*) -/

/-- A pair `(X, Y)` of points in `EuclideanSpace ℝ (Fin 2)` is a real solution of System (*) for
centers `P : Fin 4 → EuclideanSpace ℝ (Fin 2)` and parameters `k : Fin 4 → ℝ` if `X` and `Y`
avoid every center `P i` and satisfy `1 / ‖X - P i‖ ^ 2 + 1 / ‖Y - P i‖ ^ 2 = k i` for all `i`. -/
def IsRealSystemSolution (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ)
    (X Y : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i : Fin 4, X ≠ P i ∧ Y ≠ P i ∧ 1 / ‖X - P i‖ ^ 2 + 1 / ‖Y - P i‖ ^ 2 = k i

theorem isRealSystemSolution_def (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ)
    (X Y : EuclideanSpace ℝ (Fin 2)) :
    IsRealSystemSolution P k X Y =
      (∀ i : Fin 4, X ≠ P i ∧ Y ≠ P i ∧ 1 / ‖X - P i‖ ^ 2 + 1 / ‖Y - P i‖ ^ 2 = k i) :=
  rfl

@[simp, grind =]
theorem isRealSystemSolution_iff {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    {X Y : EuclideanSpace ℝ (Fin 2)} :
    IsRealSystemSolution P k X Y ↔
      ∀ i : Fin 4, X ≠ P i ∧ Y ≠ P i ∧ 1 / ‖X - P i‖ ^ 2 + 1 / ‖Y - P i‖ ^ 2 = k i :=
  Iff.rfl

/-- Swapping `X` and `Y` preserves real solutions of System (*). -/
theorem IsRealSystemSolution.symm {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    {X Y : EuclideanSpace ℝ (Fin 2)} (h : IsRealSystemSolution P k X Y) :
    IsRealSystemSolution P k Y X := by
  intro i
  obtain ⟨hX, hY, heq⟩ := h i
  exact ⟨hY, hX, by rw [add_comm, heq]⟩

/-- A pair `(X, Y)` in `Fin 2 → ℂ` is a complex solution of System (*) for real centers `P` and
real parameters `k` if both `complexDistSq X (embedRealPlane (P i))` and
`complexDistSq Y (embedRealPlane (P i))` are non-zero and their reciprocals sum to `(k i : ℂ)`
for every `i : Fin 4`. -/
def IsComplexSystemSolution (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ)
    (X Y : Fin 2 → ℂ) : Prop :=
  ∀ i : Fin 4,
    complexDistSq X (embedRealPlane (P i)) ≠ 0 ∧
      complexDistSq Y (embedRealPlane (P i)) ≠ 0 ∧
      1 / complexDistSq X (embedRealPlane (P i)) +
          1 / complexDistSq Y (embedRealPlane (P i)) = (k i : ℂ)

theorem isComplexSystemSolution_def (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ)
    (X Y : Fin 2 → ℂ) :
    IsComplexSystemSolution P k X Y =
      (∀ i : Fin 4,
        complexDistSq X (embedRealPlane (P i)) ≠ 0 ∧
          complexDistSq Y (embedRealPlane (P i)) ≠ 0 ∧
          1 / complexDistSq X (embedRealPlane (P i)) +
              1 / complexDistSq Y (embedRealPlane (P i)) = (k i : ℂ)) :=
  rfl

@[simp, grind =]
theorem isComplexSystemSolution_iff {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    {X Y : Fin 2 → ℂ} :
    IsComplexSystemSolution P k X Y ↔
      ∀ i : Fin 4,
        complexDistSq X (embedRealPlane (P i)) ≠ 0 ∧
          complexDistSq Y (embedRealPlane (P i)) ≠ 0 ∧
          1 / complexDistSq X (embedRealPlane (P i)) +
              1 / complexDistSq Y (embedRealPlane (P i)) = (k i : ℂ) :=
  Iff.rfl

/-- Swapping `X` and `Y` preserves complex solutions of System (*). -/
theorem IsComplexSystemSolution.symm {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    {X Y : Fin 2 → ℂ} (h : IsComplexSystemSolution P k X Y) :
    IsComplexSystemSolution P k Y X := by
  intro i
  obtain ⟨hX, hY, heq⟩ := h i
  exact ⟨hY, hX, by rw [add_comm, heq]⟩

/-- Embedded real points `(embedRealPlane X, embedRealPlane Y)` form a complex solution of
System (*) if and only if `(X, Y)` is a real solution of System (*). -/
theorem isComplexSystemSolution_embedRealPlane_iff {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {k : Fin 4 → ℝ} {X Y : EuclideanSpace ℝ (Fin 2)} :
    IsComplexSystemSolution P k (embedRealPlane X) (embedRealPlane Y) ↔
      IsRealSystemSolution P k X Y := by
  refine forall_congr' fun i ↦ ?_
  have hXiff : (((‖X - P i‖ ^ 2 : ℝ) : ℂ) ≠ 0) ↔ X ≠ P i := by
    rw [ ne_eq, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  have hYiff : (((‖Y - P i‖ ^ 2 : ℝ) : ℂ) ≠ 0) ↔ Y ≠ P i := by
    rw [ne_eq, Complex.ofReal_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  rw [complexDistSq_embedRealPlane, complexDistSq_embedRealPlane, hXiff, hYiff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  norm_cast

/-! ### Planar determinant, collinearity, and coplanarity -/

/-- Planar $2 \times 2$ signed-area determinant
$(A_0 - B_0)(A_1 - C_1) - (A_1 - B_1)(A_0 - C_0)$ associated to three points $A, B, C$ in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarDet (A B C : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (A 0 - B 0) * (A 1 - C 1) - (A 1 - B 1) * (A 0 - C 0)

theorem planarDet_def (A B C : EuclideanSpace ℝ (Fin 2)) :
    planarDet A B C = (A 0 - B 0) * (A 1 - C 1) - (A 1 - B 1) * (A 0 - C 0) :=
  rfl

private lemma planarDet_eq_zero_of_linear {A B C : EuclideanSpace ℝ (Fin 2)} {u₀ u₁ : ℝ}
    (hu : u₀ ≠ 0 ∨ u₁ ≠ 0)
    (hAB : (A 0 - B 0) * u₀ + (A 1 - B 1) * u₁ = 0)
    (hAC : (A 0 - C 0) * u₀ + (A 1 - C 1) * u₁ = 0) :
    planarDet A B C = 0 := by
  rcases hu with hu₀ | hu₁
  · have hmul : planarDet A B C * u₀ = 0 := by
      rw [planarDet_def]
      linear_combination (A 1 - C 1) * hAB - (A 1 - B 1) * hAC
    exact (mul_eq_zero.mp hmul).resolve_right hu₀
  · have hmul : planarDet A B C * u₁ = 0 := by
      rw [planarDet_def]
      linear_combination (A 0 - B 0) * hAC - (A 0 - C 0) * hAB
    exact (mul_eq_zero.mp hmul).resolve_right hu₁

/-- Three points `A, B, C` in `EuclideanSpace ℝ (Fin 2)` are collinear over `ℝ` if and only if
`planarDet A B C = 0`. -/
theorem collinear_triple_iff_planarDet_eq_zero {A B C : EuclideanSpace ℝ (Fin 2)} :
    Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ↔ planarDet A B C = 0 := by
  rw [collinear_iff_of_mem (Set.mem_insert A {B, C})]
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨rB, hrB⟩ := hv B (by simp)
    obtain ⟨rC, hrC⟩ := hv C (by simp)
    have hB0 : B 0 = rB * v 0 + A 0 := by
      simpa using congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) hrB
    have hB1 : B 1 = rB * v 1 + A 1 := by
      simpa using congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 1) hrB
    have hC0 : C 0 = rC * v 0 + A 0 := by
      simpa using congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) hrC
    have hC1 : C 1 = rC * v 1 + A 1 := by
      simpa using congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 1) hrC
    rw [planarDet_def, hB0, hB1, hC0, hC1]
    ring
  · intro hdet
    by_cases hBA : B = A
    · refine ⟨C - A, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | hpC
      · exact ⟨0, by simp⟩
      · exact ⟨0, by simp [hBA]⟩
      · rw [Set.mem_singleton_iff.mp hpC]
        exact ⟨1, by simp⟩
    · have hcoord : B 0 ≠ A 0 ∨ B 1 ≠ A 1 := by
        by_contra h
        push Not at h
        apply hBA
        ext j
        fin_cases j
        · exact h.1
        · exact h.2
      refine ⟨B - A, fun p hp ↦ ?_⟩
      rcases hp with rfl | rfl | hpC
      · exact ⟨0, by simp⟩
      · exact ⟨1, by simp⟩
      · rw [Set.mem_singleton_iff.mp hpC]
        rcases hcoord with h0 | h1
        · have hsub : B 0 - A 0 ≠ 0 := sub_ne_zero.mpr h0
          refine ⟨(C 0 - A 0) / (B 0 - A 0), ?_⟩
          refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp
            ring
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            rw [planarDet_def] at hdet
            apply mul_left_cancel₀ hsub
            field_simp
            linear_combination hdet
        · have hsub : B 1 - A 1 ≠ 0 := sub_ne_zero.mpr h1
          refine ⟨(C 1 - A 1) / (B 1 - A 1), ?_⟩
          refine PiLp.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            rw [planarDet_def] at hdet
            apply mul_left_cancel₀ hsub
            field_simp
            linear_combination -hdet
          · simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
            field_simp
            ring

/-- Three points `A, B, C` in `EuclideanSpace ℝ (Fin 2)` are non-collinear if and only if
`planarDet A B C ≠ 0`. -/
theorem not_collinear_triple_iff_planarDet_ne_zero {A B C : EuclideanSpace ℝ (Fin 2)} :
    ¬ Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) ↔ planarDet A B C ≠ 0 :=
  collinear_triple_iff_planarDet_eq_zero.not

/-- General-position property that no three of the four planar points `P 0, P 1, P 2, P 3` are
collinear. -/
def NoThreeCollinear (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ ⦃i₁ i₂ i₃ : Fin 4⦄, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    ¬ Collinear ℝ ({P i₁, P i₂, P i₃} : Set (EuclideanSpace ℝ (Fin 2)))

theorem noThreeCollinear_def (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) :
    NoThreeCollinear P =
      (∀ ⦃i₁ i₂ i₃ : Fin 4⦄, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        ¬ Collinear ℝ ({P i₁, P i₂, P i₃} : Set (EuclideanSpace ℝ (Fin 2)))) :=
  rfl

/-- Any four-point planar configuration with no three points collinear consists of pairwise
distinct points. -/
theorem NoThreeCollinear.injective {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h : NoThreeCollinear P) : Function.Injective P := by
  intro i₁ i₂ heq
  by_contra h₁₂
  have hex : ∀ a b : Fin 4, a ≠ b → ∃ c : Fin 4, a ≠ c ∧ b ≠ c := by decide
  obtain ⟨i₃, h₁₃, h₂₃⟩ := hex i₁ i₂ h₁₂
  apply h h₁₂ h₁₃ h₂₃
  have hset : ({P i₁, P i₂, P i₃} : Set (EuclideanSpace ℝ (Fin 2))) = {P i₁, P i₃} := by
    rw [heq, Set.insert_eq_of_mem (Set.mem_insert _ _)]
  rw [hset]
  exact collinear_pair ℝ (P i₁) (P i₃)

/-- Under `NoThreeCollinear P`, the planar determinant of any three distinct-indexed points of `P`
is non-zero. -/
theorem NoThreeCollinear.planarDet_ne_zero {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    (h : NoThreeCollinear P) {i₁ i₂ i₃ : Fin 4} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    planarDet (P i₁) (P i₂) (P i₃) ≠ 0 :=
  not_collinear_triple_iff_planarDet_ne_zero.mp (h h₁₂ h₁₃ h₂₃)

/-- Equivalence of `NoThreeCollinear P` with non-collinearity of the image of every
three-element subset `s : Finset (Fin 4)`. -/
theorem noThreeCollinear_iff_finset_card_three {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} :
    NoThreeCollinear P ↔
      ∀ s : Finset (Fin 4), s.card = 3 → ¬ Collinear ℝ (P '' (s : Set (Fin 4))) := by
  constructor
  · intro h s hs
    obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hs
    simpa [Set.image_insert_eq] using h h₁₂ h₁₃ h₂₃
  · intro h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
    have hcard : ({i₁, i₂, i₃} : Finset (Fin 4)).card = 3 :=
      Finset.card_eq_three.mpr ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩
    simpa [Set.image_insert_eq] using h {i₁, i₂, i₃} hcard

/-- Every subset of the Euclidean plane `EuclideanSpace ℝ (Fin 2)` is coplanar over `ℝ`, since
`Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2`. -/
theorem coplanar_subset_euclideanPlane (s : Set (EuclideanSpace ℝ (Fin 2))) :
    Coplanar ℝ s := by
  rw [coplanar_iff_finrank_le_two]
  exact (Submodule.finrank_le (vectorSpan ℝ s)).trans (by simp)

/-- If a non-real point `Z : Fin 2 → ℂ` (`Z ∉ Set.range embedRealPlane`) has real-valued algebraic
squared distances to three planar points `A, B, C`, then `A, B, C` are collinear. -/
theorem collinear_of_notMem_range_embedRealPlane_of_im_complexDistSq_eq_zero {Z : Fin 2 → ℂ}
    {A B C : EuclideanSpace ℝ (Fin 2)} (hZ : Z ∉ Set.range embedRealPlane)
    (hA : (complexDistSq Z (embedRealPlane A)).im = 0)
    (hB : (complexDistSq Z (embedRealPlane B)).im = 0)
    (hC : (complexDistSq Z (embedRealPlane C)).im = 0) :
    Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [mem_range_embedRealPlane_iff] at hZ
  push Not at hZ
  obtain ⟨j, hj⟩ := hZ
  have him : (Z 0).im ≠ 0 ∨ (Z 1).im ≠ 0 := by
    fin_cases j
    · exact Or.inl hj
    · exact Or.inr hj
  have expand_im : ∀ T : EuclideanSpace ℝ (Fin 2),
      (complexDistSq Z (embedRealPlane T)).im =
        2 * (((Z 0).re - T 0) * (Z 0).im + ((Z 1).re - T 1) * (Z 1).im) := by
    intro T
    simp only [complexDistSq_def, embedRealPlane_apply, sq, Complex.add_im, Complex.sub_im,
      Complex.mul_im, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [expand_im] at hA hB hC
  rw [collinear_triple_iff_planarDet_eq_zero]
  refine planarDet_eq_zero_of_linear him ?_ ?_
  · linarith
  · linarith

/-! ### Configuration circles and triple intersections -/

/-- Real planar locus $\{Q \mid k_T \|Q - T\|^2 = 1\}$ associated to center `T` and parameter
`kT`. When `0 < kT` this is the Euclidean circle of center `T` and radius `1 / √kT`; when
`kT ≤ 0` it is empty. -/
def configCircle (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {Q : EuclideanSpace ℝ (Fin 2) | kT * ‖Q - T‖ ^ 2 = 1}

theorem configCircle_def (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    configCircle T kT = {Q : EuclideanSpace ℝ (Fin 2) | kT * ‖Q - T‖ ^ 2 = 1} :=
  rfl

@[simp, grind =]
theorem mem_configCircle_iff {T Q : EuclideanSpace ℝ (Fin 2)} {kT : ℝ} :
    Q ∈ configCircle T kT ↔ kT * ‖Q - T‖ ^ 2 = 1 :=
  Iff.rfl

/-- For `0 < kT`, `configCircle T kT` equals the Euclidean sphere of center `T` and radius
`1 / Real.sqrt kT`. -/
theorem configCircle_eq_sphere_of_pos {T : EuclideanSpace ℝ (Fin 2)} {kT : ℝ} (hk : 0 < kT) :
    configCircle T kT = Metric.sphere T (1 / Real.sqrt kT) := by
  ext Q
  have hsqrt_pos : 0 < Real.sqrt kT := Real.sqrt_pos.mpr hk
  have hr_nonneg : 0 ≤ 1 / Real.sqrt kT := div_nonneg zero_le_one hsqrt_pos.le
  rw [mem_configCircle_iff, Metric.mem_sphere, dist_eq_norm,
    ← sq_eq_sq₀ (norm_nonneg _) hr_nonneg, div_pow, one_pow, Real.sq_sqrt hk.le]
  constructor
  · intro h
    exact eq_one_div_of_mul_eq_one_right h
  · intro h
    rw [h, mul_one_div_cancel hk.ne']

/-- For `kT ≤ 0`, `configCircle T kT` has no real points. -/
theorem configCircle_eq_empty_of_nonpos {T : EuclideanSpace ℝ (Fin 2)} {kT : ℝ} (hk : kT ≤ 0) :
    configCircle T kT = ∅ := by
  ext Q
  simp only [mem_configCircle_iff, Set.mem_empty_iff_false, iff_false]
  intro h
  have hle : kT * ‖Q - T‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hk (sq_nonneg _)
  linarith

/-- General-position property that no three of the four configuration circles
`configCircle (P i) (k i)` share a common point in the real Euclidean plane. -/
def NoThreeCirclesCommonPoint (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) : Prop :=
  ∀ ⦃i₁ i₂ i₃ : Fin 4⦄, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
    configCircle (P i₁) (k i₁) ∩ configCircle (P i₂) (k i₂) ∩ configCircle (P i₃) (k i₃) = ∅

theorem noThreeCirclesCommonPoint_def (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) :
    NoThreeCirclesCommonPoint P k =
      (∀ ⦃i₁ i₂ i₃ : Fin 4⦄, i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
        configCircle (P i₁) (k i₁) ∩ configCircle (P i₂) (k i₂) ∩
          configCircle (P i₃) (k i₃) = ∅) :=
  rfl

/-- Pointwise form of `NoThreeCirclesCommonPoint`: no point `Q` of `EuclideanSpace ℝ (Fin 2)` can
belong simultaneously to three distinct configuration circles. -/
theorem NoThreeCirclesCommonPoint.not_mem_three {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {k : Fin 4 → ℝ} (h : NoThreeCirclesCommonPoint P k) {i₁ i₂ i₃ : Fin 4}
    (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) {Q : EuclideanSpace ℝ (Fin 2)}
    (h₁ : Q ∈ configCircle (P i₁) (k i₁)) (h₂ : Q ∈ configCircle (P i₂) (k i₂))
    (h₃ : Q ∈ configCircle (P i₃) (k i₃)) : False := by
  have hmem : Q ∈ configCircle (P i₁) (k i₁) ∩ configCircle (P i₂) (k i₂) ∩
      configCircle (P i₃) (k i₃) := ⟨⟨h₁, h₂⟩, h₃⟩
  rw [h h₁₂ h₁₃ h₂₃] at hmem
  exact hmem

/-- Equivalence of `NoThreeCirclesCommonPoint P k` with emptiness of the intersection over every
three-element `Finset (Fin 4)`. -/
theorem noThreeCirclesCommonPoint_iff_finset_card_three {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {k : Fin 4 → ℝ} :
    NoThreeCirclesCommonPoint P k ↔
      ∀ s : Finset (Fin 4), s.card = 3 → (⋂ i ∈ s, configCircle (P i) (k i)) = ∅ := by
  constructor
  · intro h s hs
    obtain ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩ := Finset.card_eq_three.mp hs
    simpa [Set.inter_assoc] using h h₁₂ h₁₃ h₂₃
  · intro h i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
    have hcard : ({i₁, i₂, i₃} : Finset (Fin 4)).card = 3 :=
      Finset.card_eq_three.mpr ⟨i₁, i₂, i₃, h₁₂, h₁₃, h₂₃, rfl⟩
    simpa [Set.inter_assoc] using h {i₁, i₂, i₃} hcard

/-! ### Auxiliary rational function $\Gamma_T(Y)$ and circle-center collinearity -/

/-- Auxiliary rational function
$\Gamma_T(Y) = \frac{\|Y - T\|^2}{k_T \|Y - T\|^2 - 1} - \|T\|^2$ evaluated on `Y : Fin 2 → ℂ`. -/
noncomputable def gammaVal (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (Y : Fin 2 → ℂ) : ℂ :=
  complexDistSq Y (embedRealPlane T) / ((kT : ℂ) * complexDistSq Y (embedRealPlane T) - 1) -
    ((‖T‖ ^ 2 : ℝ) : ℂ)

theorem gammaVal_def (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (Y : Fin 2 → ℂ) :
    gammaVal T kT Y =
      complexDistSq Y (embedRealPlane T) / ((kT : ℂ) * complexDistSq Y (embedRealPlane T) - 1) -
        ((‖T‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Adding `‖T‖ ^ 2` to `gammaVal T kT Y` isolates the rational fraction
`complexDistSq Y (embedRealPlane T) / ((kT : ℂ) * complexDistSq Y (embedRealPlane T) - 1)`. -/
theorem gammaVal_add_normSq (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (Y : Fin 2 → ℂ) :
    gammaVal T kT Y + ((‖T‖ ^ 2 : ℝ) : ℂ) =
      complexDistSq Y (embedRealPlane T) / ((kT : ℂ) * complexDistSq Y (embedRealPlane T) - 1) :=
  sub_add_cancel _ _

/-- At any complex solution `(X, Y)` of System (*), the denominator
`(k i : ℂ) * complexDistSq Y (embedRealPlane (P i)) - 1` of `gammaVal (P i) (k i) Y` is
non-zero. -/
theorem IsComplexSystemSolution.mul_complexDistSq_sub_one_ne_zero
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) (i : Fin 4) :
    (k i : ℂ) * complexDistSq Y (embedRealPlane (P i)) - 1 ≠ 0 := by
  obtain ⟨hX, hY, heq⟩ := h i
  have hrel :
      (k i : ℂ) * complexDistSq Y (embedRealPlane (P i)) - 1 =
        complexDistSq Y (embedRealPlane (P i)) / complexDistSq X (embedRealPlane (P i)) := by
    rw [← heq]
    field_simp
    ring
  rw [hrel]
  exact div_ne_zero hY hX

/-- Reformulation of System (*) via `gammaVal`: at any complex solution `(X, Y)`,
`complexDistSq X (embedRealPlane (P i)) = gammaVal (P i) (k i) Y + ((‖P i‖ ^ 2 : ℝ) : ℂ)` for
every `i : Fin 4`. -/
theorem IsComplexSystemSolution.complexDistSq_eq_gammaVal_add_normSq
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) (i : Fin 4) :
    complexDistSq X (embedRealPlane (P i)) =
      gammaVal (P i) (k i) Y + ((‖P i‖ ^ 2 : ℝ) : ℂ) := by
  obtain ⟨hX, hY, heq⟩ := h i
  rw [gammaVal_add_normSq]
  have hrel :
      (k i : ℂ) * complexDistSq Y (embedRealPlane (P i)) - 1 =
        complexDistSq Y (embedRealPlane (P i)) / complexDistSq X (embedRealPlane (P i)) := by
    rw [← heq]
    field_simp
    ring
  rw [hrel, div_div_eq_mul_div, mul_div_cancel_left₀ _ hY]

/-- If two distinct points `X₁ ≠ X₂` in `EuclideanSpace ℝ (Fin 2)` have equal squared distances to
each of three points `A, B, C`, then `A, B, C` are collinear. -/
theorem collinear_of_norm_sub_sq_eq {X₁ X₂ A B C : EuclideanSpace ℝ (Fin 2)} (hne : X₁ ≠ X₂)
    (hA : ‖X₁ - A‖ ^ 2 = ‖X₂ - A‖ ^ 2) (hB : ‖X₁ - B‖ ^ 2 = ‖X₂ - B‖ ^ 2)
    (hC : ‖X₁ - C‖ ^ 2 = ‖X₂ - C‖ ^ 2) :
    Collinear ℝ ({A, B, C} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hdiff : X₂ 0 - X₁ 0 ≠ 0 ∨ X₂ 1 - X₁ 1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hne
    ext j
    fin_cases j
    · exact (sub_eq_zero.mp h.1).symm
    · exact (sub_eq_zero.mp h.2).symm
  simp only [real_norm_sq_fin2, PiLp.sub_apply] at hA hB hC
  rw [collinear_triple_iff_planarDet_eq_zero]
  refine planarDet_eq_zero_of_linear hdiff ?_ ?_
  · linarith
  · linarith

/-- If `(X₁, Y₁)` and `(X₂, Y₂)` are real solutions of System (*) with `X₁ ≠ X₂` and
`gammaVal (P i) (k i) (embedRealPlane Y₁) = gammaVal (P i) (k i) (embedRealPlane Y₂)` for
`i ∈ {i₁, i₂, i₃}`, then `P i₁, P i₂, P i₃` are collinear. -/
theorem collinear_of_isRealSystemSolution_ne_of_gammaVal_eq
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    {X₁ Y₁ X₂ Y₂ : EuclideanSpace ℝ (Fin 2)} {i₁ i₂ i₃ : Fin 4}
    (h₁ : IsRealSystemSolution P k X₁ Y₁) (h₂ : IsRealSystemSolution P k X₂ Y₂)
    (hne : X₁ ≠ X₂)
    (hg : ∀ i ∈ ({i₁, i₂, i₃} : Set (Fin 4)),
      gammaVal (P i) (k i) (embedRealPlane Y₁) = gammaVal (P i) (k i) (embedRealPlane Y₂)) :
    Collinear ℝ ({P i₁, P i₂, P i₃} : Set (EuclideanSpace ℝ (Fin 2))) := by
  have hc₁ : IsComplexSystemSolution P k (embedRealPlane X₁) (embedRealPlane Y₁) :=
    isComplexSystemSolution_embedRealPlane_iff.mpr h₁
  have hc₂ : IsComplexSystemSolution P k (embedRealPlane X₂) (embedRealPlane Y₂) :=
    isComplexSystemSolution_embedRealPlane_iff.mpr h₂
  have hsq : ∀ i ∈ ({i₁, i₂, i₃} : Set (Fin 4)), ‖X₁ - P i‖ ^ 2 = ‖X₂ - P i‖ ^ 2 := by
    intro i hi
    apply Complex.ofReal_injective
    rw [← complexDistSq_embedRealPlane, ← complexDistSq_embedRealPlane,
      hc₁.complexDistSq_eq_gammaVal_add_normSq, hc₂.complexDistSq_eq_gammaVal_add_normSq,
      hg i hi]
  exact collinear_of_norm_sub_sq_eq hne (hsq i₁ (by simp)) (hsq i₂ (by simp)) (hsq i₃ (by simp))

end Papers.arxiv_2506_14773
