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

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Papers.arxiv_2506_14773.Configuration

/-!
# Linear and Polynomial Relations for System (*) and Its Associated Variety

This module formalizes Section 4 (linear elimination of `X`, Cramer's formulas, uniqueness of `X`
from `Y`, the $4 \times 4$ linear syzygy determinant among the $\Gamma_T(Y)$, and the quadratic
compatibility relation among any three $\Gamma_T(Y)$) together with the Section 5 affine and
projective algebraic variety setup for System (*) from Francesco Colangelo, *"Configurations in the
Euclidean plane associated to a system of equations"* (`arXiv:2506.14773v1`).

## Main declarations

- `two_mul_sub_dot_eq_gammaVal_sub`: linear system
  $2 ((P_i - P_j) \cdot X) = \Gamma_{P_j}(Y) - \Gamma_{P_i}(Y)$ relating `X` and `Y`.
- `cramerDetX0`, `cramerDetX1`,
  `IsComplexSystemSolution.two_planarDet_mul_coord`,
  `IsComplexSystemSolution.coord_eq_cramer`: $2 \times 2$ Cramer numerators and
  coordinate recovery of `X` from `Y`.
- `eq_of_isComplexSystemSolution_of_not_collinear`,
  `eq_of_isComplexSystemSolution`,
  `eq_of_isRealSystemSolution`: uniqueness of `X` given `Y` under non-collinear
  triples or `NoThreeCollinear P`.
- `gammaMatrix`, `det_gammaMatrix_eq`,
  `IsComplexSystemSolution.det_gammaMatrix_eq_zero`: $4 \times 4$ matrix of
  $\Gamma_T(Y)$ and planar coordinates, its cofactor expansion in terms of `planarDet`, and its
  unconditional vanishing on solutions.
- `gammaQuadRel`,
  `IsComplexSystemSolution.gammaQuadRel_eq_zero`,
  `gammaQuadRel_eq_quad_in_third`: quadratic compatibility relation among three
  values $\Gamma_A(Y), \Gamma_B(Y), \Gamma_C(Y)$ and its degree-$2$ expansion in the third
  argument with leading coefficient $(a_0 - b_0)^2 + (a_1 - b_1)^2$.
- `distSqPoly2`, `systemPoly`,
  `systemIdeal`, `systemVariety`: polynomial generators and
  affine variety $\mathfrak{V} \subseteq \mathbb{C}^4$, together with full persistence of the
  non-vanishing denominators $k_i \|Y - P_i\|^2 - 1 \neq 0$, Cramer recovery, determinant syzygy,
  and quadratic relation across every point of `systemVariety P k`.
- `clearedGammaDetPoly`, `clearedGammaDetPoly_ne_zero`:
  two-variable polynomial in $\mathbb{C}[Y_0, Y_1]$ obtained by clearing denominators in
  `det_gammaMatrix_eq`, vanishing on the $Y$-projection of `systemVariety P k` and proved
  identically non-zero whenever `NoThreeCollinear P` and `∀ i, k i ≠ 0`.
- `homSystemPoly`, `homSystemPolyInfinity`,
  `homSystemPolyInfinity_eq_zero_iff`: projective homogenization of
  `systemPoly T kT` and characterization of its points at infinity by
  $(\xi_1^2 + \xi_2^2)(\eta_1^2 + \eta_2^2) = 0$ for `kT ≠ 0`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.14773v1`):

- Section 4, Equations `\label{eq243}`, `\label{eqB071224}`, `\label{eqD071224}`, and
  `\label{lemA18apr}`: `two_mul_sub_dot_eq_gammaVal_sub`, `cramerDetX0`, `cramerDetX1`,
  `IsComplexSystemSolution.two_planarDet_mul_coord`, `IsComplexSystemSolution.coord_eq_cramer`,
  `eq_of_isComplexSystemSolution_of_not_collinear`, `eq_of_isComplexSystemSolution`,
  `eq_of_isRealSystemSolution`.
- Section 4, `\label{lemB071224}` and Equations `\label{eqE071224}`, `\label{eqC071224}`:
  `gammaMatrix`, `det_gammaMatrix_eq`, `IsComplexSystemSolution.det_gammaMatrix_eq_zero`.
- Section 4, `\label{lemC071224}` and Equation `\label{eqG071224}` (and Section 5.1 Equation
  `\label{eqF071224}`): `gammaQuadRel`, `IsComplexSystemSolution.gammaQuadRel_eq_zero`,
  `gammaQuadLinearCoeff`, `gammaQuadConstCoeff`, `gammaQuadRel_eq_quad_in_third`.
- Section 5, Equations `\label{egybis}`, `\label{egybisA}`, `\label{egybisAA}`, and line 293:
  `distSqPoly2`, `systemPoly`, `systemIdeal`, `systemVariety`, `clearedGammaDetPoly`,
  `clearedGammaDetPoly_ne_zero`, `homSystemPoly`, `homSystemPolyInfinity`,
  `homSystemPolyInfinity_eq_zero_iff`.

## Formalization Notes

- **Inline dot-product expansion (`arXiv:2506.14773v1`, Section 4 line 181)**: following
  Equation `\label{eq243}` ($2(A - T) \cdot X = \Gamma_T(Y) - \Gamma_A(Y)$), line 181 writes
  `$(A - T) \cdot X = 2(a_1 - t_1)x_1 + 2(a_2 - t_2)x_2 + 2(a_3 - t_3)x_3$`, duplicating the factor
  `2` and retaining a third-coordinate term from the three-dimensional setting; Equations
  `\label{eqB071224}` and `\label{eqC071224}` immediately state the intended planar equations
  $2(a_1 - t_1)x_1 + 2(a_2 - t_2)x_2 = \Gamma_T(Y_P) - \Gamma_A(Y_P)$.
- **Projective homogenization display (`arXiv:2506.14773v1`, Section 5 Equation `\label{egybisAA}`,
  lines 289–290)**: the displayed homogenization omits squares on `Z` in several constant terms
  (`t_1^2 Z + t_2^2` with trailing `Z` on line 289, and `t_1^2 Z + t_2^2 Z` with a minus sign
  between the two quadratic factors on line 290); line 293 immediately uses the genuine degree-4
  homogenization (`homSystemPoly`), whose leading form at `Z = 0` (`homSystemPolyInfinity`) gives
  $(\xi_1^2 + \xi_2^2)(\eta_1^2 + \eta_2^2) = 0$.
-/

@[expose] public section

namespace Papers.arxiv_2506_14773

/-! ### Linear equations, Cramer formulas, and uniqueness of `X` -/

private lemma two_mul_sub_dot_eq_of_distSq_eq {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {X : Fin 2 → ℂ} {g : Fin 4 → ℂ}
    (hEq : ∀ i : Fin 4, complexDistSq X (embedRealPlane (P i)) = g i + ((‖P i‖ ^ 2 : ℝ) : ℂ))
    (i j : Fin 4) :
    2 * (((P i 0 - P j 0 : ℝ) : ℂ) * X 0 + ((P i 1 - P j 1 : ℝ) : ℂ) * X 1) = g j - g i := by
  have hsub := complexDistSq_sub_complexDistSq X (embedRealPlane (P i)) (embedRealPlane (P j))
  rw [hEq j, hEq i, complexNormSq_embedRealPlane, complexNormSq_embedRealPlane] at hsub
  simp only [embedRealPlane_apply] at hsub
  push_cast
  linear_combination -hsub

/-- Subtracting the squared-distance relation for `X` at `P i` from that at `P j` yields the
linear relation `2 * ((P i 0 - P j 0) * X 0 + (P i 1 - P j 1) * X 1) = gammaVal (P j) (k j) Y -
gammaVal (P i) (k i) Y`. -/
theorem two_mul_sub_dot_eq_gammaVal_sub {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    {X Y : Fin 2 → ℂ} (h : IsComplexSystemSolution P k X Y) (i j : Fin 4) :
    2 * (((P i 0 - P j 0 : ℝ) : ℂ) * X 0 + ((P i 1 - P j 1 : ℝ) : ℂ) * X 1) =
      gammaVal (P j) (k j) Y - gammaVal (P i) (k i) Y :=
  two_mul_sub_dot_eq_of_distSq_eq h.complexDistSq_eq_gammaVal_add_normSq i j

/-- First Cramer $2 \times 2$ determinant numerator
$\det \begin{pmatrix} g_B - g_A & A_1 - B_1 \\ g_C - g_A & A_1 - C_1 \end{pmatrix}$ for $X_0$. -/
def cramerDetX0 (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) : ℂ :=
  Matrix.det (Matrix.of ![![gB - gA, ((A 1 - B 1 : ℝ) : ℂ)], ![gC - gA, ((A 1 - C 1 : ℝ) : ℂ)]])

theorem cramerDetX0_def (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) :
    cramerDetX0 A B C gA gB gC = Matrix.det
      (Matrix.of ![![gB - gA, ((A 1 - B 1 : ℝ) : ℂ)], ![gC - gA, ((A 1 - C 1 : ℝ) : ℂ)]]) := rfl

@[simp, grind =]
theorem cramerDetX0_eq (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) :
    cramerDetX0 A B C gA gB gC =
      (gB - gA) * ((A 1 - C 1 : ℝ) : ℂ) - ((A 1 - B 1 : ℝ) : ℂ) * (gC - gA) := by
  rw [cramerDetX0_def, Matrix.det_fin_two]; rfl

/-- Second Cramer $2 \times 2$ determinant numerator
$\det \begin{pmatrix} A_0 - B_0 & g_B - g_A \\ A_0 - C_0 & g_C - g_A \end{pmatrix}$ for $X_1$. -/
def cramerDetX1 (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) : ℂ :=
  Matrix.det (Matrix.of ![![((A 0 - B 0 : ℝ) : ℂ), gB - gA], ![((A 0 - C 0 : ℝ) : ℂ), gC - gA]])

theorem cramerDetX1_def (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) :
    cramerDetX1 A B C gA gB gC = Matrix.det
      (Matrix.of ![![((A 0 - B 0 : ℝ) : ℂ), gB - gA], ![((A 0 - C 0 : ℝ) : ℂ), gC - gA]]) := rfl

@[simp, grind =]
theorem cramerDetX1_eq (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) :
    cramerDetX1 A B C gA gB gC =
      ((A 0 - B 0 : ℝ) : ℂ) * (gC - gA) - (gB - gA) * ((A 0 - C 0 : ℝ) : ℂ) := by
  rw [cramerDetX1_def, Matrix.det_fin_two]; rfl

private lemma two_planarDet_mul_coord_of_distSq_eq {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {X : Fin 2 → ℂ} {g : Fin 4 → ℂ}
    (hEq : ∀ i : Fin 4, complexDistSq X (embedRealPlane (P i)) = g i + ((‖P i‖ ^ 2 : ℝ) : ℂ))
    (i₀ i₁ i₂ : Fin 4) :
    2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ) * X 0 =
        cramerDetX0 (P i₀) (P i₁) (P i₂) (g i₀) (g i₁) (g i₂) ∧
      2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ) * X 1 =
        cramerDetX1 (P i₀) (P i₁) (P i₂) (g i₀) (g i₁) (g i₂) := by
  have h01 := two_mul_sub_dot_eq_of_distSq_eq hEq i₀ i₁
  have h02 := two_mul_sub_dot_eq_of_distSq_eq hEq i₀ i₂
  rw [cramerDetX0_eq, cramerDetX1_eq, planarDet_def]
  push_cast at h01 h02 ⊢
  exact ⟨by linear_combination ((P i₀ 1 : ℂ) - (P i₂ 1 : ℂ)) * h01 -
      ((P i₀ 1 : ℂ) - (P i₁ 1 : ℂ)) * h02,
    by linear_combination ((P i₀ 0 : ℂ) - (P i₁ 0 : ℂ)) * h02 -
      ((P i₀ 0 : ℂ) - (P i₂ 0 : ℂ)) * h01⟩

private lemma coord_eq_cramer_of_distSq_eq {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {X : Fin 2 → ℂ} {g : Fin 4 → ℂ}
    (hEq : ∀ i : Fin 4, complexDistSq X (embedRealPlane (P i)) = g i + ((‖P i‖ ^ 2 : ℝ) : ℂ))
    {i₀ i₁ i₂ : Fin 4}
    (hcol : ¬ Collinear ℝ ({P i₀, P i₁, P i₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    X 0 = cramerDetX0 (P i₀) (P i₁) (P i₂) (g i₀) (g i₁) (g i₂) /
        (2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ)) ∧
      X 1 = cramerDetX1 (P i₀) (P i₁) (P i₂) (g i₀) (g i₁) (g i₂) /
        (2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ)) := by
  have h2det : (2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.mpr (not_collinear_triple_iff_planarDet_ne_zero.mp hcol))
  obtain ⟨h0, h1⟩ := two_planarDet_mul_coord_of_distSq_eq hEq i₀ i₁ i₂
  exact ⟨by rw [← h0, mul_div_cancel_left₀ _ h2det],
    by rw [← h1, mul_div_cancel_left₀ _ h2det]⟩

section SolutionCramer

variable {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}

/-- Unconditional Cramer relation $2 \Delta X_0 = \mathrm{cramerDetX0}$ and
$2 \Delta X_1 = \mathrm{cramerDetX1}$ for any complex solution `(X, Y)` of System (*) and any
three indices `i₀, i₁, i₂ : Fin 4`. -/
theorem IsComplexSystemSolution.two_planarDet_mul_coord {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) (i₀ i₁ i₂ : Fin 4) :
    2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ) * X 0 =
        cramerDetX0 (P i₀) (P i₁) (P i₂) (gammaVal (P i₀) (k i₀) Y)
          (gammaVal (P i₁) (k i₁) Y) (gammaVal (P i₂) (k i₂) Y) ∧
      2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ) * X 1 =
        cramerDetX1 (P i₀) (P i₁) (P i₂) (gammaVal (P i₀) (k i₀) Y)
          (gammaVal (P i₁) (k i₁) Y) (gammaVal (P i₂) (k i₂) Y) :=
  two_planarDet_mul_coord_of_distSq_eq h.complexDistSq_eq_gammaVal_add_normSq i₀ i₁ i₂

/-- Cramer's formulas recovering `X 0` and `X 1` in terms of `gammaVal` at `Y` whenever
`P i₀, P i₁, P i₂` are not collinear. -/
theorem IsComplexSystemSolution.coord_eq_cramer {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) {i₀ i₁ i₂ : Fin 4}
    (hcol : ¬ Collinear ℝ ({P i₀, P i₁, P i₂} : Set (EuclideanSpace ℝ (Fin 2)))) :
    X 0 =
        cramerDetX0 (P i₀) (P i₁) (P i₂) (gammaVal (P i₀) (k i₀) Y)
          (gammaVal (P i₁) (k i₁) Y) (gammaVal (P i₂) (k i₂) Y) /
          (2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ)) ∧
      X 1 =
        cramerDetX1 (P i₀) (P i₁) (P i₂) (gammaVal (P i₀) (k i₀) Y)
          (gammaVal (P i₁) (k i₁) Y) (gammaVal (P i₂) (k i₂) Y) /
          (2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ)) :=
  coord_eq_cramer_of_distSq_eq h.complexDistSq_eq_gammaVal_add_normSq hcol

/-- If three centers `P i₀, P i₁, P i₂` are not collinear, any complex solution `(X, Y)` of
System (*) is uniquely determined by its second component `Y`. -/
theorem eq_of_isComplexSystemSolution_of_not_collinear {X₁ X₂ Y : Fin 2 → ℂ} {i₀ i₁ i₂ : Fin 4}
    (hcol : ¬ Collinear ℝ ({P i₀, P i₁, P i₂} : Set (EuclideanSpace ℝ (Fin 2))))
    (h₁ : IsComplexSystemSolution P k X₁ Y) (h₂ : IsComplexSystemSolution P k X₂ Y) :
    X₁ = X₂ := by
  obtain ⟨h₁0, h₁1⟩ := h₁.coord_eq_cramer hcol
  obtain ⟨h₂0, h₂1⟩ := h₂.coord_eq_cramer hcol
  exact funext (Fin.forall_fin_two.mpr ⟨h₁0.trans h₂0.symm, h₁1.trans h₂1.symm⟩)

/-- Under `NoThreeCollinear P`, every complex solution `(X, Y)` of System (*) is uniquely
determined by `Y`. -/
theorem eq_of_isComplexSystemSolution {X₁ X₂ Y : Fin 2 → ℂ} (hP : NoThreeCollinear P)
    (h₁ : IsComplexSystemSolution P k X₁ Y) (h₂ : IsComplexSystemSolution P k X₂ Y) :
    X₁ = X₂ :=
  eq_of_isComplexSystemSolution_of_not_collinear
    (hP (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)) h₁ h₂

/-- Under `NoThreeCollinear P`, every real solution `(X, Y)` of System (*) is uniquely determined
by `Y`. -/
theorem eq_of_isRealSystemSolution {X₁ X₂ Y : EuclideanSpace ℝ (Fin 2)} (hP : NoThreeCollinear P)
    (h₁ : IsRealSystemSolution P k X₁ Y) (h₂ : IsRealSystemSolution P k X₂ Y) :
    X₁ = X₂ :=
  embedRealPlane_injective <| eq_of_isComplexSystemSolution hP
    (isComplexSystemSolution_embedRealPlane_iff.mpr h₁)
    (isComplexSystemSolution_embedRealPlane_iff.mpr h₂)

end SolutionCramer

/-! ### Four-by-four syzygy determinant of `gammaVal` -/

/-- The $4 \times 4$ matrix whose rows are `g`, first planar coordinates of `P`, second planar
coordinates of `P`, and `1`. -/
def gammaMatrix (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → ℂ) :
    Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun r c ↦ match r with | 0 => g c | 1 => (P c 0 : ℂ) | 2 => (P c 1 : ℂ) | 3 => 1

theorem gammaMatrix_def (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → ℂ) :
    gammaMatrix P g =
      Matrix.of fun r c ↦ match r with
        | 0 => g c | 1 => (P c 0 : ℂ) | 2 => (P c 1 : ℂ) | 3 => 1 := rfl

@[simp]
theorem gammaMatrix_apply_zero (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → ℂ)
    (c : Fin 4) : gammaMatrix P g 0 c = g c := rfl

@[simp]
theorem gammaMatrix_apply_one (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → ℂ)
    (c : Fin 4) : gammaMatrix P g 1 c = (P c 0 : ℂ) := rfl

@[simp]
theorem gammaMatrix_apply_two (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → ℂ)
    (c : Fin 4) : gammaMatrix P g 2 c = (P c 1 : ℂ) := rfl

@[simp]
theorem gammaMatrix_apply_three (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → ℂ)
    (c : Fin 4) : gammaMatrix P g 3 c = 1 := rfl

/-- Cofactor expansion of `(gammaMatrix P g).det` along the first row in terms of the planar
determinants of the complementary three-point subsets of `P`. -/
theorem det_gammaMatrix_eq (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (g : Fin 4 → ℂ) :
    (gammaMatrix P g).det =
      (planarDet (P 1) (P 2) (P 3) : ℂ) * g 0 -
        (planarDet (P 0) (P 2) (P 3) : ℂ) * g 1 +
        (planarDet (P 0) (P 1) (P 3) : ℂ) * g 2 -
        (planarDet (P 0) (P 1) (P 2) : ℂ) * g 3 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, planarDet_def]
  have hsucc :
      (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧ (0 : Fin 4).succAbove 2 = 3 ∧
      (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧ (1 : Fin 4).succAbove 2 = 3 ∧
      (2 : Fin 4).succAbove 0 = 0 ∧ (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧
      (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧ (3 : Fin 4).succAbove 2 = 2 := by
    decide
  rcases hsucc with ⟨s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32⟩
  simp only [s00, s01, s02, s10, s11, s12, s20, s21, s22, s30, s31, s32,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  have h3 : (2 : Fin 3).succ = (3 : Fin 4) := rfl
  simp only [h3, gammaMatrix_apply_zero, gammaMatrix_apply_one, gammaMatrix_apply_two,
    gammaMatrix_apply_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [hv3]
  push_cast
  ring

private lemma det_gammaMatrix_eq_zero_of_distSq_eq {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {X : Fin 2 → ℂ} {g : Fin 4 → ℂ}
    (hEq : ∀ i : Fin 4, complexDistSq X (embedRealPlane (P i)) = g i + ((‖P i‖ ^ 2 : ℝ) : ℂ)) :
    (gammaMatrix P g).det = 0 := by
  have h01 := two_mul_sub_dot_eq_of_distSq_eq hEq 0 1
  have h02 := two_mul_sub_dot_eq_of_distSq_eq hEq 0 2
  have h03 := two_mul_sub_dot_eq_of_distSq_eq hEq 0 3
  rw [det_gammaMatrix_eq]
  simp only [planarDet_def]
  push_cast at h01 h02 h03 ⊢
  linear_combination
    (((P 0 0 : ℂ) - (P 2 0 : ℂ)) * ((P 0 1 : ℂ) - (P 3 1 : ℂ)) -
        ((P 0 1 : ℂ) - (P 2 1 : ℂ)) * ((P 0 0 : ℂ) - (P 3 0 : ℂ))) * h01 -
      (((P 0 0 : ℂ) - (P 1 0 : ℂ)) * ((P 0 1 : ℂ) - (P 3 1 : ℂ)) -
        ((P 0 1 : ℂ) - (P 1 1 : ℂ)) * ((P 0 0 : ℂ) - (P 3 0 : ℂ))) * h02 +
      (((P 0 0 : ℂ) - (P 1 0 : ℂ)) * ((P 0 1 : ℂ) - (P 2 1 : ℂ)) -
        ((P 0 1 : ℂ) - (P 1 1 : ℂ)) * ((P 0 0 : ℂ) - (P 2 0 : ℂ))) * h03

/-- Unconditional vanishing of the $4 \times 4$ determinant `(gammaMatrix P ...).det` at any
complex solution `(X, Y)` of System (*). -/
theorem IsComplexSystemSolution.det_gammaMatrix_eq_zero
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) :
    (gammaMatrix P (fun j ↦ gammaVal (P j) (k j) Y)).det = 0 :=
  det_gammaMatrix_eq_zero_of_distSq_eq h.complexDistSq_eq_gammaVal_add_normSq

/-! ### Quadratic compatibility relation among three `gammaVal` values -/

/-- Quadratic compatibility polynomial relating three values `gA, gB, gC` associated to planar
centers `A, B, C` via the eliminated Cramer expressions for `X - A`. -/
noncomputable def gammaQuadRel (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) : ℂ :=
  (cramerDetX0 A B C gA gB gC - 2 * (planarDet A B C : ℂ) * (A 0 : ℂ)) ^ 2 +
    (cramerDetX1 A B C gA gB gC - 2 * (planarDet A B C : ℂ) * (A 1 : ℂ)) ^ 2 -
    4 * (planarDet A B C : ℂ) ^ 2 * (gA + ((‖A‖ ^ 2 : ℝ) : ℂ))

theorem gammaQuadRel_def (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) :
    gammaQuadRel A B C gA gB gC =
      (cramerDetX0 A B C gA gB gC - 2 * (planarDet A B C : ℂ) * (A 0 : ℂ)) ^ 2 +
        (cramerDetX1 A B C gA gB gC - 2 * (planarDet A B C : ℂ) * (A 1 : ℂ)) ^ 2 -
        4 * (planarDet A B C : ℂ) ^ 2 * (gA + ((‖A‖ ^ 2 : ℝ) : ℂ)) :=
  rfl

private lemma gammaQuadRel_eq_zero_of_distSq_eq {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {X : Fin 2 → ℂ} {g : Fin 4 → ℂ}
    (hEq : ∀ i : Fin 4, complexDistSq X (embedRealPlane (P i)) = g i + ((‖P i‖ ^ 2 : ℝ) : ℂ))
    (i₀ i₁ i₂ : Fin 4) :
    gammaQuadRel (P i₀) (P i₁) (P i₂) (g i₀) (g i₁) (g i₂) = 0 := by
  obtain ⟨hc0, hc1⟩ := two_planarDet_mul_coord_of_distSq_eq hEq i₀ i₁ i₂
  have hdist := hEq i₀
  rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply] at hdist
  rw [gammaQuadRel_def, ← hc0, ← hc1, ← hdist]
  ring

/-- Unconditional quadratic relation `gammaQuadRel (P i₀) (P i₁) (P i₂) ... = 0` for any complex
solution `(X, Y)` of System (*) and any triple of indices `i₀, i₁, i₂ : Fin 4`. -/
theorem IsComplexSystemSolution.gammaQuadRel_eq_zero
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) (i₀ i₁ i₂ : Fin 4) :
    gammaQuadRel (P i₀) (P i₁) (P i₂) (gammaVal (P i₀) (k i₀) Y)
      (gammaVal (P i₁) (k i₁) Y) (gammaVal (P i₂) (k i₂) Y) = 0 :=
  gammaQuadRel_eq_zero_of_distSq_eq h.complexDistSq_eq_gammaVal_add_normSq i₀ i₁ i₂

/-- Coefficient of `gC` in the quadratic expansion of `gammaQuadRel A B C gA gB gC` with respect
to its third variable `gC`. -/
def gammaQuadLinearCoeff (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB : ℂ) : ℂ :=
  2 * (-((A 1 - B 1 : ℝ) : ℂ) *
      ((gB - gA) * ((A 1 - C 1 : ℝ) : ℂ) + ((A 1 - B 1 : ℝ) : ℂ) * gA -
        2 * (planarDet A B C : ℂ) * (A 0 : ℂ)) +
    ((A 0 - B 0 : ℝ) : ℂ) *
      (-((A 0 - B 0 : ℝ) : ℂ) * gA - (gB - gA) * ((A 0 - C 0 : ℝ) : ℂ) -
        2 * (planarDet A B C : ℂ) * (A 1 : ℂ)))

theorem gammaQuadLinearCoeff_def (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB : ℂ) :
    gammaQuadLinearCoeff A B C gA gB =
      2 * (-((A 1 - B 1 : ℝ) : ℂ) *
          ((gB - gA) * ((A 1 - C 1 : ℝ) : ℂ) + ((A 1 - B 1 : ℝ) : ℂ) * gA -
            2 * (planarDet A B C : ℂ) * (A 0 : ℂ)) +
        ((A 0 - B 0 : ℝ) : ℂ) *
          (-((A 0 - B 0 : ℝ) : ℂ) * gA - (gB - gA) * ((A 0 - C 0 : ℝ) : ℂ) -
            2 * (planarDet A B C : ℂ) * (A 1 : ℂ))) :=
  rfl

/-- Constant term (independent of `gC`) in the quadratic expansion of
`gammaQuadRel A B C gA gB gC` with respect to `gC`. -/
noncomputable def gammaQuadConstCoeff (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB : ℂ) : ℂ :=
  ((gB - gA) * ((A 1 - C 1 : ℝ) : ℂ) + ((A 1 - B 1 : ℝ) : ℂ) * gA -
      2 * (planarDet A B C : ℂ) * (A 0 : ℂ)) ^ 2 +
    (-((A 0 - B 0 : ℝ) : ℂ) * gA - (gB - gA) * ((A 0 - C 0 : ℝ) : ℂ) -
      2 * (planarDet A B C : ℂ) * (A 1 : ℂ)) ^ 2 -
    4 * (planarDet A B C : ℂ) ^ 2 * (gA + ((‖A‖ ^ 2 : ℝ) : ℂ))

theorem gammaQuadConstCoeff_def (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB : ℂ) :
    gammaQuadConstCoeff A B C gA gB =
      ((gB - gA) * ((A 1 - C 1 : ℝ) : ℂ) + ((A 1 - B 1 : ℝ) : ℂ) * gA -
          2 * (planarDet A B C : ℂ) * (A 0 : ℂ)) ^ 2 +
        (-((A 0 - B 0 : ℝ) : ℂ) * gA - (gB - gA) * ((A 0 - C 0 : ℝ) : ℂ) -
          2 * (planarDet A B C : ℂ) * (A 1 : ℂ)) ^ 2 -
        4 * (planarDet A B C : ℂ) ^ 2 * (gA + ((‖A‖ ^ 2 : ℝ) : ℂ)) :=
  rfl

/-- Expansion of `gammaQuadRel A B C gA gB gC` as a quadratic polynomial in `gC`, with leading
coefficient `((A 0 - B 0 : ℝ) : ℂ) ^ 2 + ((A 1 - B 1 : ℝ) : ℂ) ^ 2`. -/
theorem gammaQuadRel_eq_quad_in_third (A B C : EuclideanSpace ℝ (Fin 2)) (gA gB gC : ℂ) :
    gammaQuadRel A B C gA gB gC =
      (((A 0 - B 0 : ℝ) : ℂ) ^ 2 + ((A 1 - B 1 : ℝ) : ℂ) ^ 2) * gC ^ 2 +
        gammaQuadLinearCoeff A B C gA gB * gC +
        gammaQuadConstCoeff A B C gA gB := by
  rw [gammaQuadRel_def, cramerDetX0_eq, cramerDetX1_eq, gammaQuadLinearCoeff_def,
    gammaQuadConstCoeff_def]
  ring

/-- Because `A` and `B` are real planar points, the leading coefficient
`((A 0 - B 0 : ℝ) : ℂ) ^ 2 + ((A 1 - B 1 : ℝ) : ℂ) ^ 2` of `gammaQuadRel_eq_quad_in_third`
vanishes if and only if `A = B`. -/
theorem gammaQuadLeadCoeff_eq_zero_iff {A B : EuclideanSpace ℝ (Fin 2)} :
    (((A 0 - B 0 : ℝ) : ℂ) ^ 2 + ((A 1 - B 1 : ℝ) : ℂ) ^ 2 = 0) ↔ A = B := by
  have hcast :
      (((A 0 - B 0 : ℝ) : ℂ) ^ 2 + ((A 1 - B 1 : ℝ) : ℂ) ^ 2) =
        (((A 0 - B 0) ^ 2 + (A 1 - B 1) ^ 2 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [hcast, Complex.ofReal_eq_zero]
  constructor
  · intro h
    have h0 : A 0 - B 0 = 0 := by nlinarith [sq_nonneg (A 0 - B 0), sq_nonneg (A 1 - B 1)]
    have h1 : A 1 - B 1 = 0 := by nlinarith [sq_nonneg (A 0 - B 0), sq_nonneg (A 1 - B 1)]
    ext j
    fin_cases j
    · exact sub_eq_zero.mp h0
    · exact sub_eq_zero.mp h1
  · rintro rfl
    ring

/-! ### Affine variety, polynomial syzygy, and infinity locus -/

/-- Two-variable squared-distance polynomial `(X₀ - T₀)² + (X₁ - T₁)²` in
`MvPolynomial (Fin 2) ℂ`. -/
noncomputable def distSqPoly2 (T : EuclideanSpace ℝ (Fin 2)) : MvPolynomial (Fin 2) ℂ :=
  (MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
    (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ)) ^ 2

theorem distSqPoly2_def (T : EuclideanSpace ℝ (Fin 2)) :
    distSqPoly2 T =
      (MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ)) ^ 2 :=
  rfl

@[simp, grind =]
theorem eval_distSqPoly2 (T : EuclideanSpace ℝ (Fin 2)) (Z : Fin 2 → ℂ) :
    MvPolynomial.eval Z (distSqPoly2 T) = complexDistSq Z (embedRealPlane T) := by
  simp [distSqPoly2_def, complexDistSq_def]

/-- Four-variable cleared-denominator generator
`kT * ((X₀ - T₀)² + (X₁ - T₁)²) * ((X₂ - T₀)² + (X₃ - T₁)²) - ((X₀ - T₀)² + (X₁ - T₁)²) -
((X₂ - T₀)² + (X₃ - T₁)²)` in `MvPolynomial (Fin 4) ℂ`. -/
noncomputable def systemPoly (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.C (kT : ℂ) *
      ((MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ)) ^ 2) *
      ((MvPolynomial.X 2 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
        (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ)) ^ 2) -
    ((MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
      (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ)) ^ 2) -
    ((MvPolynomial.X 2 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
      (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ)) ^ 2)

theorem systemPoly_def (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    systemPoly T kT =
      MvPolynomial.C (kT : ℂ) *
          ((MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
            (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ)) ^ 2) *
          ((MvPolynomial.X 2 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
            (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ)) ^ 2) -
        ((MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
          (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ)) ^ 2) -
        ((MvPolynomial.X 2 - MvPolynomial.C (T 0 : ℂ)) ^ 2 +
          (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ)) ^ 2) :=
  rfl

@[simp, grind =]
theorem eval_systemPoly (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (v : Fin 4 → ℂ) :
    MvPolynomial.eval v (systemPoly T kT) =
      (kT : ℂ) * complexDistSq ![v 0, v 1] (embedRealPlane T) *
          complexDistSq ![v 2, v 3] (embedRealPlane T) -
        complexDistSq ![v 0, v 1] (embedRealPlane T) -
        complexDistSq ![v 2, v 3] (embedRealPlane T) := by
  simp [systemPoly_def, complexDistSq_def]

/-- Polynomial ideal in `MvPolynomial (Fin 4) ℂ` generated by the four equations
`systemPoly (P i) (k i)`. -/
noncomputable def systemIdeal (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) :
    Ideal (MvPolynomial (Fin 4) ℂ) :=
  Ideal.span (Set.range fun i : Fin 4 ↦ systemPoly (P i) (k i))

theorem systemIdeal_def (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) :
    systemIdeal P k = Ideal.span (Set.range fun i : Fin 4 ↦ systemPoly (P i) (k i)) :=
  rfl

/-- Affine algebraic set $\mathfrak{V} \subseteq \mathbb{C}^4$ cut out by the four polynomials
`systemPoly (P i) (k i)`. -/
def systemVariety (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) : Set (Fin 4 → ℂ) :=
  {v | ∀ i : Fin 4, MvPolynomial.eval v (systemPoly (P i) (k i)) = 0}

theorem systemVariety_def (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) :
    systemVariety P k = {v | ∀ i : Fin 4, MvPolynomial.eval v (systemPoly (P i) (k i)) = 0} :=
  rfl

section SystemVarietyProperties

variable {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}

@[simp, grind =]
theorem mem_systemVariety_iff {v : Fin 4 → ℂ} :
    v ∈ systemVariety P k ↔ ∀ i : Fin 4, MvPolynomial.eval v (systemPoly (P i) (k i)) = 0 :=
  Iff.rfl

/-- Membership in `systemVariety P k` is equivalent to vanishing of every polynomial in
`systemIdeal P k` at `v`. -/
theorem mem_systemVariety_iff_forall_mem_systemIdeal {v : Fin 4 → ℂ} :
    v ∈ systemVariety P k ↔ ∀ f ∈ systemIdeal P k, MvPolynomial.eval v f = 0 := by
  rw [systemIdeal_def, mem_systemVariety_iff]
  constructor
  · intro hv f hf
    refine Submodule.span_induction ?_ (by simp) (fun p q _ _ hp hq ↦ by simp [hp, hq])
      (fun a p _ hp ↦ by simp [hp]) hf
    rintro _ ⟨i, rfl⟩
    exact hv i
  · intro hf i
    exact hf (systemPoly (P i) (k i)) (Ideal.subset_span ⟨i, rfl⟩)

/-- Every complex solution `(X, Y)` of System (*) defines an affine point
`![X 0, X 1, Y 0, Y 1]` on `systemVariety P k`. -/
theorem mem_systemVariety_of_isComplexSystemSolution {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) :
    ![X 0, X 1, Y 0, Y 1] ∈ systemVariety P k := by
  intro i
  obtain ⟨hX, hY, heq⟩ := h i
  have hXeq : (![![X 0, X 1, Y 0, Y 1] 0, ![X 0, X 1, Y 0, Y 1] 1] : Fin 2 → ℂ) = X :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  have hYeq : (![![X 0, X 1, Y 0, Y 1] 2, ![X 0, X 1, Y 0, Y 1] 3] : Fin 2 → ℂ) = Y :=
    funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
  rw [eval_systemPoly, hXeq, hYeq, ← heq]
  field_simp
  ring

/-- Characterization of `IsComplexSystemSolution` as the open subset of `systemVariety P k` where
both squared-distance factors are non-zero for every `i : Fin 4`. -/
theorem isComplexSystemSolution_iff_mem_systemVariety {X Y : Fin 2 → ℂ} :
    IsComplexSystemSolution P k X Y ↔
      ![X 0, X 1, Y 0, Y 1] ∈ systemVariety P k ∧
        ∀ i : Fin 4,
          complexDistSq X (embedRealPlane (P i)) ≠ 0 ∧
            complexDistSq Y (embedRealPlane (P i)) ≠ 0 := by
  constructor
  · intro h
    exact ⟨mem_systemVariety_of_isComplexSystemSolution h, fun i ↦ ⟨(h i).1, (h i).2.1⟩⟩
  · rintro ⟨hv, hne⟩ i
    obtain ⟨hX, hY⟩ := hne i
    refine ⟨hX, hY, ?_⟩
    have hvi := hv i
    have hXeq : (![![X 0, X 1, Y 0, Y 1] 0, ![X 0, X 1, Y 0, Y 1] 1] : Fin 2 → ℂ) = X :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    have hYeq : (![![X 0, X 1, Y 0, Y 1] 2, ![X 0, X 1, Y 0, Y 1] 3] : Fin 2 → ℂ) = Y :=
      funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    rw [eval_systemPoly, hXeq, hYeq] at hvi
    apply mul_left_cancel₀ (mul_ne_zero hX hY)
    field_simp
    linear_combination -hvi

/-- At every point `v ∈ systemVariety P k` (including points with vanishing squared distances),
the denominator `(k i : ℂ) * complexDistSq ![v 2, v 3] (embedRealPlane (P i)) - 1` is non-zero. -/
theorem mul_complexDistSq_sub_one_ne_zero_of_mem_systemVariety {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k) (i : Fin 4) :
    (k i : ℂ) * complexDistSq ![v 2, v 3] (embedRealPlane (P i)) - 1 ≠ 0 := by
  intro hzero
  have hvi := hv i
  rw [eval_systemPoly] at hvi
  have hdy : complexDistSq ![v 2, v 3] (embedRealPlane (P i)) = 0 := by
    linear_combination complexDistSq ![v 0, v 1] (embedRealPlane (P i)) * hzero - hvi
  rw [hdy, mul_zero, zero_sub] at hzero
  exact neg_ne_zero.mpr one_ne_zero hzero

/-- At any point `v ∈ systemVariety P k`, the `X`-distance squared to `P i` vanishes if and only
if the `Y`-distance squared to `P i` vanishes. -/
theorem complexDistSq_eq_zero_iff_of_mem_systemVariety {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k) (i : Fin 4) :
    complexDistSq ![v 0, v 1] (embedRealPlane (P i)) = 0 ↔
      complexDistSq ![v 2, v 3] (embedRealPlane (P i)) = 0 := by
  have hvi := hv i
  rw [eval_systemPoly] at hvi
  have hprod :
      complexDistSq ![v 0, v 1] (embedRealPlane (P i)) *
          ((k i : ℂ) * complexDistSq ![v 2, v 3] (embedRealPlane (P i)) - 1) =
        complexDistSq ![v 2, v 3] (embedRealPlane (P i)) := by
    linear_combination hvi
  constructor
  · intro hX
    rw [hX, zero_mul] at hprod
    exact hprod.symm
  · intro hY
    rw [hY, mul_zero, zero_sub, mul_neg, mul_one, neg_eq_zero] at hprod
    exact hprod

/-- At every point `v ∈ systemVariety P k`, the squared distance from `![v 0, v 1]` to `P i`
equals `gammaVal (P i) (k i) ![v 2, v 3] + ((‖P i‖ ^ 2 : ℝ) : ℂ)`. -/
theorem complexDistSq_eq_gammaVal_add_normSq_of_mem_systemVariety {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k) (i : Fin 4) :
    complexDistSq ![v 0, v 1] (embedRealPlane (P i)) =
      gammaVal (P i) (k i) ![v 2, v 3] + ((‖P i‖ ^ 2 : ℝ) : ℂ) := by
  have hden := mul_complexDistSq_sub_one_ne_zero_of_mem_systemVariety hv i
  have hvi := hv i
  rw [eval_systemPoly] at hvi
  rw [gammaVal_add_normSq]
  apply mul_right_cancel₀ hden
  rw [div_mul_cancel₀ _ hden]
  linear_combination hvi

/-- Linear dot-product relation for every point `v ∈ systemVariety P k`. -/
theorem two_mul_sub_dot_eq_gammaVal_sub_of_mem_systemVariety {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k) (i j : Fin 4) :
    2 * (((P i 0 - P j 0 : ℝ) : ℂ) * v 0 + ((P i 1 - P j 1 : ℝ) : ℂ) * v 1) =
      gammaVal (P j) (k j) ![v 2, v 3] - gammaVal (P i) (k i) ![v 2, v 3] :=
  two_mul_sub_dot_eq_of_distSq_eq (complexDistSq_eq_gammaVal_add_normSq_of_mem_systemVariety hv)
    i j

/-- Unconditional Cramer relation for `v 0` and `v 1` at every point `v ∈ systemVariety P k`. -/
theorem two_planarDet_mul_coord_of_mem_systemVariety {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k) (i₀ i₁ i₂ : Fin 4) :
    2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ) * v 0 =
        cramerDetX0 (P i₀) (P i₁) (P i₂) (gammaVal (P i₀) (k i₀) ![v 2, v 3])
          (gammaVal (P i₁) (k i₁) ![v 2, v 3]) (gammaVal (P i₂) (k i₂) ![v 2, v 3]) ∧
      2 * (planarDet (P i₀) (P i₁) (P i₂) : ℂ) * v 1 =
        cramerDetX1 (P i₀) (P i₁) (P i₂) (gammaVal (P i₀) (k i₀) ![v 2, v 3])
          (gammaVal (P i₁) (k i₁) ![v 2, v 3]) (gammaVal (P i₂) (k i₂) ![v 2, v 3]) :=
  two_planarDet_mul_coord_of_distSq_eq
    (complexDistSq_eq_gammaVal_add_normSq_of_mem_systemVariety hv) i₀ i₁ i₂

/-- Cramer recovery of `v 0` and `v 1` from `![v 2, v 3]` at every `v ∈ systemVariety P k`
whenever `P 0, P 1, P 2` are not collinear. -/
theorem coord_eq_cramer_of_mem_systemVariety {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k)
    (hcol : ¬ Collinear ℝ ({P 0, P 1, P 2} : Set (EuclideanSpace ℝ (Fin 2)))) :
    v 0 =
        cramerDetX0 (P 0) (P 1) (P 2) (gammaVal (P 0) (k 0) ![v 2, v 3])
          (gammaVal (P 1) (k 1) ![v 2, v 3]) (gammaVal (P 2) (k 2) ![v 2, v 3]) /
          (2 * (planarDet (P 0) (P 1) (P 2) : ℂ)) ∧
      v 1 =
        cramerDetX1 (P 0) (P 1) (P 2) (gammaVal (P 0) (k 0) ![v 2, v 3])
          (gammaVal (P 1) (k 1) ![v 2, v 3]) (gammaVal (P 2) (k 2) ![v 2, v 3]) /
          (2 * (planarDet (P 0) (P 1) (P 2) : ℂ)) :=
  coord_eq_cramer_of_distSq_eq (complexDistSq_eq_gammaVal_add_normSq_of_mem_systemVariety hv) hcol

/-- Vanishing of `(gammaMatrix P ...).det` at every point `v ∈ systemVariety P k`. -/
theorem det_gammaMatrix_eq_zero_of_mem_systemVariety {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k) :
    (gammaMatrix P (fun j ↦ gammaVal (P j) (k j) ![v 2, v 3])).det = 0 :=
  det_gammaMatrix_eq_zero_of_distSq_eq
    (complexDistSq_eq_gammaVal_add_normSq_of_mem_systemVariety hv)

/-- Vanishing of `gammaQuadRel` at every point `v ∈ systemVariety P k` and every triple of indices
`i₀, i₁, i₂ : Fin 4`. -/
theorem gammaQuadRel_eq_zero_of_mem_systemVariety {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k) (i₀ i₁ i₂ : Fin 4) :
    gammaQuadRel (P i₀) (P i₁) (P i₂) (gammaVal (P i₀) (k i₀) ![v 2, v 3])
      (gammaVal (P i₁) (k i₁) ![v 2, v 3]) (gammaVal (P i₂) (k i₂) ![v 2, v 3]) = 0 :=
  gammaQuadRel_eq_zero_of_distSq_eq
    (complexDistSq_eq_gammaVal_add_normSq_of_mem_systemVariety hv) i₀ i₁ i₂

end SystemVarietyProperties

/-! ### Cleared-denominator planar curve polynomial for `Y` -/

/-- Two-variable denominator polynomial `kT * distSqPoly2 T - 1` of `gammaVal T kT`. -/
noncomputable def gammaDenomPoly2 (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (kT : ℂ) * distSqPoly2 T - 1

theorem gammaDenomPoly2_def (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    gammaDenomPoly2 T kT = MvPolynomial.C (kT : ℂ) * distSqPoly2 T - 1 := rfl

@[simp, grind =]
theorem eval_gammaDenomPoly2 (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (Y : Fin 2 → ℂ) :
    MvPolynomial.eval Y (gammaDenomPoly2 T kT) =
      (kT : ℂ) * complexDistSq Y (embedRealPlane T) - 1 := by
  simp [gammaDenomPoly2_def]

/-- Two-variable numerator polynomial `distSqPoly2 T - ‖T‖² * gammaDenomPoly2 T kT` of
`gammaVal T kT`. -/
noncomputable def gammaNumerPoly2 (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    MvPolynomial (Fin 2) ℂ :=
  distSqPoly2 T - MvPolynomial.C ((‖T‖ ^ 2 : ℝ) : ℂ) * gammaDenomPoly2 T kT

theorem gammaNumerPoly2_def (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    gammaNumerPoly2 T kT =
      distSqPoly2 T - MvPolynomial.C ((‖T‖ ^ 2 : ℝ) : ℂ) * gammaDenomPoly2 T kT := rfl

@[simp, grind =]
theorem eval_gammaNumerPoly2 (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (Y : Fin 2 → ℂ) :
    MvPolynomial.eval Y (gammaNumerPoly2 T kT) =
      complexDistSq Y (embedRealPlane T) -
        ((‖T‖ ^ 2 : ℝ) : ℂ) * ((kT : ℂ) * complexDistSq Y (embedRealPlane T) - 1) := by
  simp [gammaNumerPoly2_def]

/-- Two-variable polynomial in `MvPolynomial (Fin 2) ℂ` obtained by clearing the four denominators
`gammaDenomPoly2 (P j) (k j)` in `det_gammaMatrix_eq`. -/
noncomputable def clearedGammaDetPoly (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) :
    MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.C (planarDet (P 1) (P 2) (P 3) : ℂ) * gammaNumerPoly2 (P 0) (k 0) *
      gammaDenomPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 2) (k 2) * gammaDenomPoly2 (P 3) (k 3) -
    MvPolynomial.C (planarDet (P 0) (P 2) (P 3) : ℂ) * gammaDenomPoly2 (P 0) (k 0) *
      gammaNumerPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 2) (k 2) * gammaDenomPoly2 (P 3) (k 3) +
    MvPolynomial.C (planarDet (P 0) (P 1) (P 3) : ℂ) * gammaDenomPoly2 (P 0) (k 0) *
      gammaDenomPoly2 (P 1) (k 1) * gammaNumerPoly2 (P 2) (k 2) * gammaDenomPoly2 (P 3) (k 3) -
    MvPolynomial.C (planarDet (P 0) (P 1) (P 2) : ℂ) * gammaDenomPoly2 (P 0) (k 0) *
      gammaDenomPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 2) (k 2) * gammaNumerPoly2 (P 3) (k 3)

theorem clearedGammaDetPoly_def (P : Fin 4 → EuclideanSpace ℝ (Fin 2)) (k : Fin 4 → ℝ) :
    clearedGammaDetPoly P k =
      MvPolynomial.C (planarDet (P 1) (P 2) (P 3) : ℂ) * gammaNumerPoly2 (P 0) (k 0) *
          gammaDenomPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 2) (k 2) * gammaDenomPoly2 (P 3) (k 3) -
        MvPolynomial.C (planarDet (P 0) (P 2) (P 3) : ℂ) * gammaDenomPoly2 (P 0) (k 0) *
          gammaNumerPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 2) (k 2) * gammaDenomPoly2 (P 3) (k 3) +
        MvPolynomial.C (planarDet (P 0) (P 1) (P 3) : ℂ) * gammaDenomPoly2 (P 0) (k 0) *
          gammaDenomPoly2 (P 1) (k 1) * gammaNumerPoly2 (P 2) (k 2) * gammaDenomPoly2 (P 3) (k 3) -
        MvPolynomial.C (planarDet (P 0) (P 1) (P 2) : ℂ) * gammaDenomPoly2 (P 0) (k 0) *
          gammaDenomPoly2 (P 1) (k 1) * gammaDenomPoly2 (P 2) (k 2) *
          gammaNumerPoly2 (P 3) (k 3) := rfl

/-- Wherever all four denominators `(k j : ℂ) * complexDistSq Y (embedRealPlane (P j)) - 1` are
non-zero, `clearedGammaDetPoly P k` evaluates to `(gammaMatrix P ...).det` times the product of the
four denominators. -/
theorem eval_clearedGammaDetPoly_eq_det_mul {P : Fin 4 → EuclideanSpace ℝ (Fin 2)}
    {k : Fin 4 → ℝ} {Y : Fin 2 → ℂ}
    (hden : ∀ j : Fin 4, (k j : ℂ) * complexDistSq Y (embedRealPlane (P j)) - 1 ≠ 0) :
    MvPolynomial.eval Y (clearedGammaDetPoly P k) =
      (gammaMatrix P (fun j ↦ gammaVal (P j) (k j) Y)).det *
        ∏ j : Fin 4, ((k j : ℂ) * complexDistSq Y (embedRealPlane (P j)) - 1) := by
  have hnum : ∀ j : Fin 4,
      MvPolynomial.eval Y (gammaNumerPoly2 (P j) (k j)) =
        gammaVal (P j) (k j) Y * ((k j : ℂ) * complexDistSq Y (embedRealPlane (P j)) - 1) := by
    intro j
    rw [eval_gammaNumerPoly2, gammaVal_def, sub_mul, div_mul_cancel₀ _ (hden j)]
  rw [clearedGammaDetPoly_def, det_gammaMatrix_eq, Fin.prod_univ_four]
  simp only [map_sub, map_add, map_mul, MvPolynomial.eval_C, hnum, eval_gammaDenomPoly2]
  ring

/-- The two-variable polynomial `clearedGammaDetPoly P k` vanishes on the `Y`-projection
`![v 2, v 3]` of every point `v ∈ systemVariety P k`. -/
theorem eval_clearedGammaDetPoly_eq_zero_of_mem_systemVariety
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {v : Fin 4 → ℂ}
    (hv : v ∈ systemVariety P k) :
    MvPolynomial.eval ![v 2, v 3] (clearedGammaDetPoly P k) = 0 := by
  rw [eval_clearedGammaDetPoly_eq_det_mul
    (mul_complexDistSq_sub_one_ne_zero_of_mem_systemVariety hv),
    det_gammaMatrix_eq_zero_of_mem_systemVariety hv, zero_mul]

/-- The two-variable polynomial `clearedGammaDetPoly P k` vanishes at `Y` for every complex
solution `(X, Y)` of System (*). -/
theorem IsComplexSystemSolution.eval_clearedGammaDetPoly_eq_zero
    {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ} {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution P k X Y) :
    MvPolynomial.eval Y (clearedGammaDetPoly P k) = 0 := by
  rw [eval_clearedGammaDetPoly_eq_det_mul h.mul_complexDistSq_sub_one_ne_zero,
    h.det_gammaMatrix_eq_zero, zero_mul]

/-- Under `NoThreeCollinear P` and non-zero parameters `∀ i, k i ≠ 0`, the cleared-denominator
polynomial `clearedGammaDetPoly P k` is non-zero in `MvPolynomial (Fin 2) ℂ`. -/
theorem clearedGammaDetPoly_ne_zero {P : Fin 4 → EuclideanSpace ℝ (Fin 2)} {k : Fin 4 → ℝ}
    (hP : NoThreeCollinear P) (hk : ∀ i : Fin 4, k i ≠ 0) :
    clearedGammaDetPoly P k ≠ 0 := by
  intro hzero
  have hkC : ∀ i : Fin 4, (k i : ℂ) ≠ 0 := fun i ↦ Complex.ofReal_ne_zero.mpr (hk i)
  have hc0 : (planarDet (P 1) (P 2) (P 3) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (hP.planarDet_ne_zero (by decide) (by decide) (by decide))
  let δ : Fin 4 → ℂ := fun m ↦
    ((P 0 0 - P m 0 : ℝ) : ℂ) - Complex.I * ((P 0 1 - P m 1 : ℝ) : ℂ)
  let δbar : Fin 4 → ℂ := fun m ↦
    ((P 0 0 - P m 0 : ℝ) : ℂ) + Complex.I * ((P 0 1 - P m 1 : ℝ) : ℂ)
  have hδ_ne : ∀ m : Fin 4, 0 ≠ m → δ m ≠ 0 := by
    intro m hm hd
    have hre : P 0 0 - P m 0 = 0 := by
      simpa [δ] using congr_arg Complex.re hd
    have him : P 0 1 - P m 1 = 0 := by
      have h' := congr_arg Complex.im hd
      simp only [δ, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, mul_zero, one_mul, zero_add, zero_sub,
        Complex.zero_im] at h'
      linarith
    apply hm
    apply hP.injective
    ext j
    fin_cases j
    · exact sub_eq_zero.mp hre
    · exact sub_eq_zero.mp him
  let qPoly : Fin 4 → Polynomial ℂ := fun m ↦
    Polynomial.C ((k m : ℂ) * δ m) * Polynomial.X ^ 2 +
      Polynomial.C ((k m : ℂ) * δ m * δbar m + (k m : ℂ) / (k 0 : ℂ) - 1) *
        Polynomial.X +
      Polynomial.C ((k m : ℂ) * δbar m / (k 0 : ℂ))
  have hq_ne : ∀ m : Fin 4, 0 ≠ m → qPoly m ≠ 0 := by
    intro m hm hqm
    have hcoeff : (qPoly m).coeff 2 = (k m : ℂ) * δ m := by
      simp only [qPoly, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C, (by decide : (1 : ℕ) ≠ 2), ↓reduceIte,
        OfNat.ofNat_ne_zero, mul_one, mul_zero, add_zero]
    rw [hqm, Polynomial.coeff_zero] at hcoeff
    exact mul_ne_zero (hkC m) (hδ_ne m hm) hcoeff.symm
  let prodPoly : Polynomial ℂ :=
    Polynomial.C ((planarDet (P 1) (P 2) (P 3) : ℂ) / (k 0 : ℂ)) *
      qPoly 1 * qPoly 2 * qPoly 3 * Polynomial.X
  have hprod_ne : prodPoly ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero (Polynomial.C_ne_zero.mpr (div_ne_zero hc0 (hkC 0)))
            (hq_ne 1 (by decide)))
          (hq_ne 2 (by decide)))
        (hq_ne 3 (by decide)))
      Polynomial.X_ne_zero
  obtain ⟨t, ht_notMem⟩ := Infinite.exists_notMem_finset (insert (0 : ℂ) prodPoly.roots.toFinset)
  rw [Finset.mem_insert, not_or] at ht_notMem
  obtain ⟨ht0, htroots⟩ := ht_notMem
  have ht_eval_ne : prodPoly.eval t ≠ 0 := by
    intro hev
    apply htroots
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hprod_ne]
    exact hev
  let Yt : Fin 2 → ℂ :=
    ![(P 0 0 : ℂ) + (t + 1 / ((k 0 : ℂ) * t)) / 2,
      (P 0 1 : ℂ) - Complex.I * (t - 1 / ((k 0 : ℂ) * t)) / 2]
  have hD0 : complexDistSq Yt (embedRealPlane (P 0)) = 1 / (k 0 : ℂ) := by
    rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
    dsimp only [Yt, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    have hk0 : (k 0 : ℂ) ≠ 0 := hkC 0
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have hQ0 : MvPolynomial.eval Yt (gammaDenomPoly2 (P 0) (k 0)) = 0 := by
    rw [eval_gammaDenomPoly2, hD0, mul_one_div_cancel (hkC 0), sub_self]
  have hN0 : MvPolynomial.eval Yt (gammaNumerPoly2 (P 0) (k 0)) = 1 / (k 0 : ℂ) := by
    rw [gammaNumerPoly2_def, map_sub, map_mul, eval_distSqPoly2, MvPolynomial.eval_C, hQ0,
      mul_zero, sub_zero, hD0]
  have htQm : ∀ m : Fin 4,
      t * MvPolynomial.eval Yt (gammaDenomPoly2 (P m) (k m)) = (qPoly m).eval t := by
    intro m
    rw [eval_gammaDenomPoly2, complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
    dsimp only [Yt, qPoly, δ, δbar, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
      Polynomial.eval_X]
    push_cast
    have hk0 : (k 0 : ℂ) ≠ 0 := hkC 0
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  have heval_prod :
      prodPoly.eval t = t ^ 4 * MvPolynomial.eval Yt (clearedGammaDetPoly P k) := by
    rw [clearedGammaDetPoly_def]
    simp only [prodPoly, map_sub, map_add, map_mul, MvPolynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, hQ0, hN0, ← htQm]
    ring
  rw [hzero, map_zero, mul_zero] at heval_prod
  exact ht_eval_ne heval_prod

/-! ### Projective homogenization and points at infinity -/

/-- Degree-4 projective homogenization of `systemPoly T kT` in homogeneous coordinates
`(X₀ : X₁ : X₂ : X₃ : X₄)` (`MvPolynomial (Fin 5) ℂ`, with homogenizing variable `X 4`). -/
noncomputable def homSystemPoly (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    MvPolynomial (Fin 5) ℂ :=
  MvPolynomial.C (kT : ℂ) *
      ((MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2) *
      ((MvPolynomial.X 2 - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
        (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2) -
    (((MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2) +
      ((MvPolynomial.X 2 - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
        (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2)) *
      MvPolynomial.X 4 ^ 2

theorem homSystemPoly_def (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    homSystemPoly T kT =
      MvPolynomial.C (kT : ℂ) *
          ((MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
            (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2) *
          ((MvPolynomial.X 2 - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
            (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2) -
        (((MvPolynomial.X 0 - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
            (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2) +
          ((MvPolynomial.X 2 - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
            (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2)) *
          MvPolynomial.X 4 ^ 2 :=
  rfl

/-- `homSystemPoly T kT` is homogeneous of total degree `4`. -/
theorem isHomogeneous_homSystemPoly (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    (homSystemPoly T kT).IsHomogeneous 4 := by
  have hlin : ∀ (i : Fin 5) (c : ℂ),
      (MvPolynomial.X i - MvPolynomial.C c * MvPolynomial.X (4 : Fin 5)).IsHomogeneous 1 :=
    fun i c ↦ (MvPolynomial.isHomogeneous_X ℂ i).sub
      ((MvPolynomial.isHomogeneous_C (Fin 5) c).mul (MvPolynomial.isHomogeneous_X ℂ 4))
  have hqX :
      ((MvPolynomial.X (0 : Fin 5) - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
        (MvPolynomial.X 1 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2).IsHomogeneous 2 :=
    ((hlin 0 _).pow 2).add ((hlin 1 _).pow 2)
  have hqY :
      ((MvPolynomial.X (2 : Fin 5) - MvPolynomial.C (T 0 : ℂ) * MvPolynomial.X 4) ^ 2 +
        (MvPolynomial.X 3 - MvPolynomial.C (T 1 : ℂ) * MvPolynomial.X 4) ^ 2).IsHomogeneous 2 :=
    ((hlin 2 _).pow 2).add ((hlin 3 _).pow 2)
  have hZ2 : (MvPolynomial.X (4 : Fin 5) ^ 2 : MvPolynomial (Fin 5) ℂ).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℂ 4).pow 2
  rw [homSystemPoly_def]
  exact (((MvPolynomial.isHomogeneous_C (Fin 5) (kT : ℂ)).mul hqX).mul hqY).sub
    ((hqX.add hqY).mul hZ2)

/-- Dehomogenizing `homSystemPoly T kT` at `X 4 = 1` recovers `systemPoly T kT`. -/
@[simp]
theorem eval_homSystemPoly_one (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (v : Fin 4 → ℂ) :
    MvPolynomial.eval ![v 0, v 1, v 2, v 3, 1] (homSystemPoly T kT) =
      MvPolynomial.eval v (systemPoly T kT) := by
  let w : Fin 5 → ℂ := ![v 0, v 1, v 2, v 3, 1]
  have hw : w 0 = v 0 ∧ w 1 = v 1 ∧ w 2 = v 2 ∧ w 3 = v 3 ∧ w 4 = 1 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  rcases hw with ⟨hw0, hw1, hw2, hw3, hw4⟩
  change MvPolynomial.eval w (homSystemPoly T kT) = MvPolynomial.eval v (systemPoly T kT)
  simp only [homSystemPoly_def, systemPoly_def, map_sub, map_add, map_mul, map_pow,
    MvPolynomial.eval_C, MvPolynomial.eval_X, hw0, hw1, hw2, hw3, hw4]
  ring

/-- Homogeneous degree-4 leading form of `systemPoly T kT`, governing the projective closure at
infinity (`Z = 0`). -/
noncomputable def homSystemPolyInfinity (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.homogeneousComponent 4 (systemPoly T kT)

theorem homSystemPolyInfinity_def (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    homSystemPolyInfinity T kT = MvPolynomial.homogeneousComponent 4 (systemPoly T kT) := rfl

/-- Explicit formula for the degree-4 leading form `homSystemPolyInfinity T kT`:
`kT * (X₀² + X₁²) * (X₂² + X₃²)`. -/
theorem homSystemPolyInfinity_eq (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) :
    homSystemPolyInfinity T kT =
      MvPolynomial.C (kT : ℂ) * (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2) *
        (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2) := by
  let qX2 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2
  let qX1 : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.C (-2 * (T 0 : ℂ)) * MvPolynomial.X 0 +
      MvPolynomial.C (-2 * (T 1 : ℂ)) * MvPolynomial.X 1
  let qX0 : MvPolynomial (Fin 4) ℂ := MvPolynomial.C ((T 0 : ℂ) ^ 2 + (T 1 : ℂ) ^ 2)
  let qY2 : MvPolynomial (Fin 4) ℂ := MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2
  let qY1 : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.C (-2 * (T 0 : ℂ)) * MvPolynomial.X 2 +
      MvPolynomial.C (-2 * (T 1 : ℂ)) * MvPolynomial.X 3
  let qY0 : MvPolynomial (Fin 4) ℂ := MvPolynomial.C ((T 0 : ℂ) ^ 2 + (T 1 : ℂ) ^ 2)
  let p4 : MvPolynomial (Fin 4) ℂ := MvPolynomial.C (kT : ℂ) * (qX2 * qY2)
  let p3 : MvPolynomial (Fin 4) ℂ := MvPolynomial.C (kT : ℂ) * (qX2 * qY1 + qX1 * qY2)
  let p2 : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.C (kT : ℂ) * (qX2 * qY0 + qX1 * qY1 + qX0 * qY2) - qX2 - qY2
  let p1 : MvPolynomial (Fin 4) ℂ :=
    MvPolynomial.C (kT : ℂ) * (qX1 * qY0 + qX0 * qY1) - qX1 - qY1
  let p0 : MvPolynomial (Fin 4) ℂ := MvPolynomial.C (kT : ℂ) * (qX0 * qY0) - qX0 - qY0
  have hsplit : systemPoly T kT = p4 + p3 + p2 + p1 + p0 := by
    rw [systemPoly_def]
    dsimp only [p4, p3, p2, p1, p0, qX2, qX1, qX0, qY2, qY1, qY0]
    simp only [map_add, map_mul, map_neg, map_pow, map_ofNat]
    ring
  have hc := MvPolynomial.isHomogeneous_C (Fin 4) (R := ℂ)
  have hx := MvPolynomial.isHomogeneous_X ℂ (σ := Fin 4)
  have hqX2 : qX2.IsHomogeneous 2 := ((hx 0).pow 2).add ((hx 1).pow 2)
  have hqX1 : qX1.IsHomogeneous 1 := ((hc _).mul (hx 0)).add ((hc _).mul (hx 1))
  have hqY2 : qY2.IsHomogeneous 2 := ((hx 2).pow 2).add ((hx 3).pow 2)
  have hqY1 : qY1.IsHomogeneous 1 := ((hc _).mul (hx 2)).add ((hc _).mul (hx 3))
  have hp4 : p4.IsHomogeneous 4 := (hc _).mul (hqX2.mul hqY2)
  have hp3 : p3.IsHomogeneous 3 := (hc _).mul ((hqX2.mul hqY1).add (hqX1.mul hqY2))
  have hp2 : p2.IsHomogeneous 2 :=
    (((hc _).mul (((hqX2.mul (hc _)).add (hqX1.mul hqY1)).add ((hc _).mul hqY2))).sub hqX2).sub hqY2
  have hp1 : p1.IsHomogeneous 1 :=
    (((hc _).mul ((hqX1.mul (hc _)).add ((hc _).mul hqY1))).sub hqX1).sub hqY1
  have hp0 : p0.IsHomogeneous 0 := (((hc _).mul ((hc _).mul (hc _))).sub (hc _)).sub (hc _)
  rw [homSystemPolyInfinity_def, hsplit]
  simp only [map_add, MvPolynomial.homogeneousComponent_of_mem hp4,
    MvPolynomial.homogeneousComponent_of_mem hp3, MvPolynomial.homogeneousComponent_of_mem hp2,
    MvPolynomial.homogeneousComponent_of_mem hp1, MvPolynomial.homogeneousComponent_of_mem hp0,
    ↓reduceIte, (by decide : (4 : ℕ) ≠ 3), (by decide : (4 : ℕ) ≠ 2),
    (by decide : (4 : ℕ) ≠ 1), (by decide : (4 : ℕ) ≠ 0), add_zero]
  dsimp only [p4, qX2, qY2]
  rw [mul_assoc]

/-- Evaluating `homSystemPoly T kT` on the hyperplane at infinity `Z = 0` coincides with
evaluating `homSystemPolyInfinity T kT`. -/
@[simp]
theorem eval_homSystemPoly_zero (T : EuclideanSpace ℝ (Fin 2)) (kT : ℝ) (ξ₁ ξ₂ η₁ η₂ : ℂ) :
    MvPolynomial.eval ![ξ₁, ξ₂, η₁, η₂, 0] (homSystemPoly T kT) =
      MvPolynomial.eval ![ξ₁, ξ₂, η₁, η₂] (homSystemPolyInfinity T kT) := by
  rw [homSystemPoly_def, homSystemPolyInfinity_eq]
  simp

/-- For `kT ≠ 0`, the homogeneous degree-4 leading form `homSystemPolyInfinity T kT` vanishes at
`(ξ₁, ξ₂, η₁, η₂)` if and only if `(ξ₁ ^ 2 + ξ₂ ^ 2) * (η₁ ^ 2 + η₂ ^ 2) = 0`. -/
theorem homSystemPolyInfinity_eq_zero_iff (T : EuclideanSpace ℝ (Fin 2)) {kT : ℝ} (hk : kT ≠ 0)
    (ξ₁ ξ₂ η₁ η₂ : ℂ) :
    MvPolynomial.eval ![ξ₁, ξ₂, η₁, η₂] (homSystemPolyInfinity T kT) = 0 ↔
      (ξ₁ ^ 2 + ξ₂ ^ 2) * (η₁ ^ 2 + η₂ ^ 2) = 0 := by
  let u : Fin 4 → ℂ := ![ξ₁, ξ₂, η₁, η₂]
  have hu : u 0 = ξ₁ ∧ u 1 = ξ₂ ∧ u 2 = η₁ ∧ u 3 = η₂ := ⟨rfl, rfl, rfl, rfl⟩
  rcases hu with ⟨hu0, hu1, hu2, hu3⟩
  change MvPolynomial.eval u (homSystemPolyInfinity T kT) = 0 ↔ _
  rw [homSystemPolyInfinity_eq]
  simp only [map_mul, map_add, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    hu0, hu1, hu2, hu3, mul_assoc]
  exact mul_eq_zero_iff_left (Complex.ofReal_ne_zero.mpr hk)

end Papers.arxiv_2506_14773
