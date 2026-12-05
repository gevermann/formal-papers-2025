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

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2506_14773.Configuration
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Papers.arxiv_2506_14773.LinearRelations

/-!
# Explicit Planar Configurations, Exact Solution Counts, and Hypothesis Sharpness

This module formalizes Section 6 of Francesco Colangelo, *"Configurations in the Euclidean plane
associated to a system of equations"* (`arXiv:2506.14773v1`), together with complete algebraic
classifications of the solution sets and sharpness witnesses for both geometric hypotheses of the
main finiteness theorem:

1. **First Example (unit-square configuration)**: for centers
   $A = (-1, -1), B = (-1, 1), C = (1, -1), D = (1, 1)$ and common parameter $k_T = 11 / 10$,
   both `NoThreeCollinear` and `NoThreeCirclesCommonPoint` hold, and System (*) has **exact**
   solution counts: `16` distinct real solutions (`firstExampleRealSol`), `8` distinct non-real
   complex solutions (`firstExampleNonRealSol`), and `24` complex solutions in total.
2. **Second Example (collinear configuration, sharpness of Condition $(i)$)**: for collinear
   centers $(-1, 0), (1, 0), (-2, 0), (2, 0)$ and parameters $(-2/3, -2/3, 2/3, 2/3)$,
   `NoThreeCirclesCommonPoint` holds trivially while `NoThreeCollinear` fails, and System (*)
   admits infinitely many complex solutions along $2 x^2 y^2 + 5 (x^2 + y^2) + 8 = 0$.
3. **Common-origin circle configuration (sharpness of Condition $(ii)$ and curve witness)**: for
   the unit-square centers `firstExamplePoints` with $k_T = 1 / 2$, `NoThreeCollinear` holds while
   all four configuration circles meet at the origin (`¬ NoThreeCirclesCommonPoint`), and
   System (*) admits infinitely many complex solutions whose `Y`-components lie on the irreducible
   isotropic line $Y_1 - i Y_0 = 0$ (`isotropicLinePoly`).

## Main declarations

- `firstExampleA`, `firstExampleB`, `firstExampleC`, `firstExampleD`,
  `firstExamplePoints`, `firstExampleK`, `firstExampleXStar`, `firstExampleYStar`: unit-square
  configuration, parameters $11 / 10$, and base real solution
  (`isRealSystemSolution_firstExample_star`), satisfying `firstExample_injective`,
  `firstExample_k_ne_zero`, `firstExample_noThreeCollinear`, and
  `firstExample_noThreeCirclesCommonPoint` (with planar coplanarity witness
  `firstExample_coplanar_triple`).
- `firstExampleCoordX`, `firstExampleCoordY`,
  `firstExampleRealSol`, `firstExampleNonRealSol`: explicit
  `16`-element real solution family and `8`-element non-real complex solution family, proved
  injective, verified as solutions, and shown to exhaust all solutions in
  `firstExample_realSolutionSet_eq`,
  `ncard_firstExample_realSolutions`,
  `firstExample_nonRealSolutionSet_eq`,
  `ncard_firstExample_nonRealSolutions`, and
  `ncard_firstExample_allComplexSolutions`.
- `secondExamplePoints`, `secondExampleK`,
  `secondExampleXStar`, `secondExampleYStar`: collinear
  four-point configuration witnessing sharpness of `NoThreeCollinear` via
  `not_noThreeCollinear_secondExample`,
  `noThreeCirclesCommonPoint_secondExample`,
  `isComplexSystemSolution_secondExample_vertical_iff`,
  `isComplexSystemSolution_secondExample_star`, and
  `infinite_secondExample_solutions`.
- `unitSquareHalfK`, `isotropicLinePoly`: sharpness witness
  for `NoThreeCirclesCommonPoint` and irreducible curve witness via
  `not_noThreeCirclesCommonPoint_unitSquareHalfK`,
  `irreducible_isotropicLinePoly`,
  `infinite_unitSquareHalfK_on_isotropicLine`, and
  `infinite_unitSquareHalfK_solutions`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2506.14773v1`):

- Section 6 (`\label{exampl}`), Subsection 6.0.1 (`\label{seex}`, lines 556–584):
  `firstExampleA`, `firstExampleB`, `firstExampleC`, `firstExampleD`, `firstExamplePoints`,
  `firstExampleK`, `firstExampleXStar`, `firstExampleYStar`,
  `isRealSystemSolution_firstExample_star`, `firstExample_noThreeCollinear`,
  `firstExample_noThreeCirclesCommonPoint`, `firstExampleRealSol`, `firstExampleNonRealSol`,
  `firstExample_realSolutionSet_eq`, `ncard_firstExample_realSolutions`,
  `firstExample_nonRealSolutionSet_eq`, `ncard_firstExample_nonRealSolutions`,
  `ncard_firstExample_allComplexSolutions`.
- Section 6, Subsection 6.0.2 (`\label{seex2}`, lines 586–598): `secondExamplePoints`,
  `secondExampleK`, `secondExampleXStar`, `secondExampleYStar`,
  `isComplexSystemSolution_secondExample_star`, `not_noThreeCollinear_secondExample`,
  `noThreeCirclesCommonPoint_secondExample`, `isComplexSystemSolution_secondExample_vertical_iff`,
  `infinite_secondExample_solutions`.
- Section 1 (`\label{main}`, lines 110–114) and Section 5.1 (lines 300–314): `unitSquareHalfK`,
  `isotropicLinePoly`, `not_noThreeCirclesCommonPoint_unitSquareHalfK`,
  `irreducible_isotropicLinePoly`, `infinite_unitSquareHalfK_on_isotropicLine`,
  `infinite_unitSquareHalfK_solutions`.

## Formalization Notes

- **Statement phrasing in Condition $(i)$ (`arXiv:2506.14773v1`, Abstract line 65 and Section 1
  `\label{main}` line 111)**: `firstExample_coplanar_triple` provides a concrete witness on the
  paper's own non-degenerate unit-square configuration (`firstExampleA`, `firstExampleB`,
  `firstExampleC`) confirming that three non-collinear points in `EuclideanSpace ℝ (Fin 2)`
  satisfying all standing assumptions of the paper are still coplanar over `ℝ`.
-/

@[expose] public section

namespace Papers.arxiv_2506_14773

/-! ### Section 6.0.1: Unit-square configuration and general-position properties -/

/-- Lower-left vertex `A = (-1, -1)` of the unit-square configuration. -/
def firstExampleA : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, -1]

theorem firstExampleA_def : firstExampleA = WithLp.toLp 2 ![-1, -1] := rfl

@[simp, grind =] theorem firstExampleA_apply_zero : firstExampleA 0 = -1 := rfl
@[simp, grind =] theorem firstExampleA_apply_one : firstExampleA 1 = -1 := rfl

/-- Upper-left vertex `B = (-1, 1)` of the unit-square configuration. -/
def firstExampleB : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 1]

theorem firstExampleB_def : firstExampleB = WithLp.toLp 2 ![-1, 1] := rfl

@[simp, grind =] theorem firstExampleB_apply_zero : firstExampleB 0 = -1 := rfl
@[simp, grind =] theorem firstExampleB_apply_one : firstExampleB 1 = 1 := rfl

/-- Lower-right vertex `C = (1, -1)` of the unit-square configuration. -/
def firstExampleC : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]

theorem firstExampleC_def : firstExampleC = WithLp.toLp 2 ![1, -1] := rfl

@[simp, grind =] theorem firstExampleC_apply_zero : firstExampleC 0 = 1 := rfl
@[simp, grind =] theorem firstExampleC_apply_one : firstExampleC 1 = -1 := rfl

/-- Upper-right vertex `D = (1, 1)` of the unit-square configuration. -/
def firstExampleD : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]

theorem firstExampleD_def : firstExampleD = WithLp.toLp 2 ![1, 1] := rfl

@[simp, grind =] theorem firstExampleD_apply_zero : firstExampleD 0 = 1 := rfl
@[simp, grind =] theorem firstExampleD_apply_one : firstExampleD 1 = 1 := rfl

/-- The four-point planar configuration `![A, B, C, D] = ![(-1, -1), (-1, 1), (1, -1), (1, 1)]`. -/
def firstExamplePoints : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![firstExampleA, firstExampleB, firstExampleC, firstExampleD]

theorem firstExamplePoints_def :
    firstExamplePoints = ![firstExampleA, firstExampleB, firstExampleC, firstExampleD] := rfl

@[simp, grind =] theorem firstExamplePoints_zero : firstExamplePoints 0 = firstExampleA := rfl
@[simp, grind =] theorem firstExamplePoints_one : firstExamplePoints 1 = firstExampleB := rfl
@[simp, grind =] theorem firstExamplePoints_two : firstExamplePoints 2 = firstExampleC := rfl
@[simp, grind =] theorem firstExamplePoints_three : firstExamplePoints 3 = firstExampleD := rfl

/-- Constant parameter family `k_T = 11 / 10` for the unit-square example. -/
noncomputable def firstExampleK : Fin 4 → ℝ := fun _ ↦ 11 / 10

theorem firstExampleK_def : firstExampleK = fun _ ↦ (11 / 10 : ℝ) := rfl

@[simp, grind =] theorem firstExampleK_apply (i : Fin 4) : firstExampleK i = 11 / 10 := rfl

/-- First point `X* = (-√((2/11)(5 - √14)), 0)` of the distinguished real solution. -/
noncomputable def firstExampleXStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![-Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)), 0]

theorem firstExampleXStar_def :
    firstExampleXStar = WithLp.toLp 2 ![-Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)), 0] := rfl

@[simp, grind =] theorem firstExampleXStar_apply_zero :
    firstExampleXStar 0 = -Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) := rfl
@[simp, grind =] theorem firstExampleXStar_apply_one : firstExampleXStar 1 = 0 := rfl

/-- Second point `Y* = (√((2/11)(5 - √14)), 0)` of the distinguished real solution. -/
noncomputable def firstExampleYStar : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)), 0]

theorem firstExampleYStar_def :
    firstExampleYStar = WithLp.toLp 2 ![Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)), 0] := rfl

@[simp, grind =] theorem firstExampleYStar_apply_zero :
    firstExampleYStar 0 = Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) := rfl
@[simp, grind =] theorem firstExampleYStar_apply_one : firstExampleYStar 1 = 0 := rfl

private def firstExampleIntCoord : Fin 4 → Fin 2 → ℤ := ![![-1, -1], ![-1, 1], ![1, -1], ![1, 1]]

private lemma firstExamplePoints_coord_eq_intCast (i : Fin 4) (j : Fin 2) :
    firstExamplePoints i j = (firstExampleIntCoord i j : ℝ) := by
  fin_cases i <;> fin_cases j <;> simp [firstExampleIntCoord]

private lemma firstExamplePoints_coord_sq (i : Fin 4) (j : Fin 2) :
    firstExamplePoints i j ^ 2 = 1 := by
  rw [firstExamplePoints_coord_eq_intCast]
  exact_mod_cast (show ∀ a : Fin 4, ∀ b : Fin 2, firstExampleIntCoord a b ^ 2 = 1 by decide) i j

private lemma firstExamplePoints_coord_sq_complex (i : Fin 4) (j : Fin 2) :
    (firstExamplePoints i j : ℂ) ^ 2 = 1 := by
  rw [← Complex.ofReal_pow, firstExamplePoints_coord_sq]; norm_num

private lemma firstExamplePoints_norm_sq (i : Fin 4) : ‖firstExamplePoints i‖ ^ 2 = 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,
    firstExamplePoints_coord_sq, firstExamplePoints_coord_sq]
  norm_num

/-- All four parameters `firstExampleK i = 11 / 10` are non-zero. -/
theorem firstExample_k_ne_zero : ∀ i : Fin 4, firstExampleK i ≠ 0 := fun _ ↦ by norm_num

/-- No three of the four vertices `firstExamplePoints` of `[-1, 1]^2` are collinear. -/
theorem firstExample_noThreeCollinear : NoThreeCollinear firstExamplePoints := by
  rw [noThreeCollinear_def]
  intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  rw [not_collinear_triple_iff_planarDet_ne_zero, planarDet_def]
  simp only [firstExamplePoints_coord_eq_intCast]
  exact_mod_cast
    (show ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
        (firstExampleIntCoord a 0 - firstExampleIntCoord b 0) *
            (firstExampleIntCoord a 1 - firstExampleIntCoord c 1) -
          (firstExampleIntCoord a 1 - firstExampleIntCoord b 1) *
            (firstExampleIntCoord a 0 - firstExampleIntCoord c 0) ≠ 0 by
      decide) i₁ i₂ i₃ h₁₂ h₁₃ h₂₃

/-- The four points `firstExamplePoints` are pairwise distinct. -/
theorem firstExample_injective : Function.Injective firstExamplePoints :=
  firstExample_noThreeCollinear.injective

private lemma configCircle_firstExample_inter_eq_empty {i₁ i₂ : Fin 4} (hne : i₁ ≠ i₂) :
    configCircle (firstExamplePoints i₁) (firstExampleK i₁) ∩
      configCircle (firstExamplePoints i₂) (firstExampleK i₂) = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro Q ⟨h₁, h₂⟩
  rw [mem_configCircle_iff, firstExampleK_apply, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two] at h₁ h₂
  simp only [PiLp.sub_apply] at h₁ h₂
  have hdist : 4 ≤ (firstExamplePoints i₁ 0 - firstExamplePoints i₂ 0) ^ 2 +
      (firstExamplePoints i₁ 1 - firstExamplePoints i₂ 1) ^ 2 := by
    simp only [firstExamplePoints_coord_eq_intCast]
    exact_mod_cast
      (show ∀ a b : Fin 4, a ≠ b →
          (4 : ℤ) ≤ (firstExampleIntCoord a 0 - firstExampleIntCoord b 0) ^ 2 +
            (firstExampleIntCoord a 1 - firstExampleIntCoord b 1) ^ 2 by decide) i₁ i₂ hne
  nlinarith [sq_nonneg (2 * Q 0 - firstExamplePoints i₁ 0 - firstExamplePoints i₂ 0),
    sq_nonneg (2 * Q 1 - firstExamplePoints i₁ 1 - firstExamplePoints i₂ 1)]

/-- No three of the four configuration circles of `firstExamplePoints` with parameter `11 / 10`
share a common real point (in fact any two distinct circles are disjoint). -/
theorem firstExample_noThreeCirclesCommonPoint :
    NoThreeCirclesCommonPoint firstExamplePoints firstExampleK := by
  rw [noThreeCirclesCommonPoint_def]
  intro i₁ i₂ _ h₁₂ _ _
  rw [configCircle_firstExample_inter_eq_empty h₁₂, Set.empty_inter]

/-- The three non-collinear vertices `firstExampleA`, `firstExampleB`, `firstExampleC` of the
unit-square configuration are coplanar in `EuclideanSpace ℝ (Fin 2)`. -/
theorem firstExample_coplanar_triple :
    Coplanar ℝ ({firstExampleA, firstExampleB, firstExampleC} : Set (EuclideanSpace ℝ (Fin 2))) :=
  coplanar_subset_euclideanPlane _

/-! ### Section 6.0.1: Explicit 16 real solutions and 8 non-real complex solutions -/

/-- First-coordinate values `x₁, ..., x₈` for the eight horizontal (and eight vertical) real
solutions of the unit-square System (*). -/
noncomputable def firstExampleCoordX : Fin 8 → ℝ :=
  ![-Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)), Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)),
    -Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)), Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)),
    Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)), -Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)),
    -Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)), Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041))]

theorem firstExampleCoordX_def :
    firstExampleCoordX =
      ![-Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)), Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)),
        -Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)), Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)),
        Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)),
        -Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)),
        -Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)),
        Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041))] := rfl

/-- Second-point coordinate values `y₁, ..., y₈` paired with `firstExampleCoordX` in the real
solutions of the unit-square System (*). -/
noncomputable def firstExampleCoordY : Fin 8 → ℝ :=
  ![Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)), -Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)),
    Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)), -Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)),
    -Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)), Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)),
    Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)), -Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041))]

theorem firstExampleCoordY_def :
    firstExampleCoordY =
      ![Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)), -Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)),
        Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)), -Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)),
        -Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)),
        Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)),
        Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)),
        -Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041))] := rfl

/-- The `16` explicit real solutions of the unit-square System (*): indices `0..7` give the eight
horizontal pairs `((x_i, 0), (y_i, 0))` and indices `8..15` give the eight vertical pairs
`((0, x_i), (0, y_i))`. -/
noncomputable def firstExampleRealSol :
    Fin 16 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  @Fin.addCases 8 8 (fun _ ↦ EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
    (fun i ↦ (WithLp.toLp 2 ![firstExampleCoordX i, 0], WithLp.toLp 2 ![firstExampleCoordY i, 0]))
    (fun i ↦ (WithLp.toLp 2 ![0, firstExampleCoordX i], WithLp.toLp 2 ![0, firstExampleCoordY i]))

theorem firstExampleRealSol_def :
    firstExampleRealSol =
      @Fin.addCases 8 8 (fun _ ↦ EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))
        (fun i ↦
          (WithLp.toLp 2 ![firstExampleCoordX i, 0], WithLp.toLp 2 ![firstExampleCoordY i, 0]))
        (fun i ↦
          (WithLp.toLp 2 ![0, firstExampleCoordX i],
            WithLp.toLp 2 ![0, firstExampleCoordY i])) := rfl

@[simp, grind =]
theorem firstExampleRealSol_castAdd (i : Fin 8) :
    firstExampleRealSol (Fin.castAdd 8 i) =
      (WithLp.toLp 2 ![firstExampleCoordX i, 0], WithLp.toLp 2 ![firstExampleCoordY i, 0]) :=
  Fin.addCases_left i

/-- Evaluation of `firstExampleRealSol` on the right block `Fin.natAdd 8 i`. -/
@[grind =]
theorem firstExampleRealSol_natAdd (i : Fin 8) :
    firstExampleRealSol (Fin.natAdd 8 i) =
      (WithLp.toLp 2 ![0, firstExampleCoordX i], WithLp.toLp 2 ![0, firstExampleCoordY i]) :=
  Fin.addCases_right i

@[simp, grind =]
theorem firstExampleRealSol_addNat (i : Fin 8) :
    firstExampleRealSol (i.addNat 8) =
      (WithLp.toLp 2 ![0, firstExampleCoordX i], WithLp.toLp 2 ![0, firstExampleCoordY i]) := by
  rw [← Fin.natAdd_eq_addNat, firstExampleRealSol_natAdd]

/-- The `0`-th entry of `firstExampleRealSol` is `(firstExampleXStar, firstExampleYStar)`. -/
theorem firstExampleRealSol_zero :
    firstExampleRealSol 0 = (firstExampleXStar, firstExampleYStar) :=
  firstExampleRealSol_castAdd 0

private lemma fin16_eq_castAdd_or_natAdd (m : Fin 16) :
    (∃ i : Fin 8, m = Fin.castAdd 8 i) ∨ (∃ i : Fin 8, m = Fin.natAdd 8 i) :=
  @Fin.addCases 8 8
    (fun k ↦ (∃ i : Fin 8, k = Fin.castAdd 8 i) ∨ (∃ i : Fin 8, k = Fin.natAdd 8 i))
    (fun i ↦ Or.inl ⟨i, rfl⟩) (fun i ↦ Or.inr ⟨i, rfl⟩) m

/-- The `8` explicit non-real complex solutions of the unit-square System (*), with pure imaginary
coordinates formed from `(1/11) √(157/2) i` and `(1/11) √(107/2) i`. -/
noncomputable def firstExampleNonRealSol : Fin 8 → (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
  let α : ℂ := (1 / 11 : ℂ) * (Real.sqrt (157 / 2) : ℂ) * Complex.I
  let β : ℂ := (1 / 11 : ℂ) * (Real.sqrt (107 / 2) : ℂ) * Complex.I
  ![(![α, -β], ![-α, -β]), (![-α, -β], ![α, -β]),
    (![α, β], ![-α, β]), (![-α, β], ![α, β]),
    (![-β, α], ![-β, -α]), (![β, α], ![β, -α]),
    (![-β, -α], ![-β, α]), (![β, -α], ![β, α])]

theorem firstExampleNonRealSol_def :
    firstExampleNonRealSol =
      let α : ℂ := (1 / 11 : ℂ) * (Real.sqrt (157 / 2) : ℂ) * Complex.I
      let β : ℂ := (1 / 11 : ℂ) * (Real.sqrt (107 / 2) : ℂ) * Complex.I
      ![(![α, -β], ![-α, -β]), (![-α, -β], ![α, -β]),
        (![α, β], ![-α, β]), (![-α, β], ![α, β]),
        (![-β, α], ![-β, -α]), (![β, α], ![β, -α]),
        (![-β, -α], ![-β, α]), (![β, -α], ![β, α])] := rfl

private lemma ofReal_sqrt_sq {r : ℝ} (hr : 0 ≤ r) : (Real.sqrt r : ℂ) ^ 2 = (r : ℂ) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt hr]

private lemma sqrt14_bounds : 11 / 3 < Real.sqrt 14 ∧ Real.sqrt 14 < 15 / 4 :=
  ⟨(Real.lt_sqrt (by positivity)).mpr (by norm_num),
    (Real.sqrt_lt' (by positivity)).mpr (by norm_num)⟩

private lemma sqrt2041_bounds : 45 < Real.sqrt 2041 ∧ Real.sqrt 2041 < 46 :=
  ⟨(Real.lt_sqrt (by positivity)).mpr (by norm_num),
    (Real.sqrt_lt' (by positivity)).mpr (by norm_num)⟩

private lemma firstExample_radicals_strict_order :
    0 < Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) ∧
      Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) <
        Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)) ∧
      Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)) <
        Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) ∧
      Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) <
        Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)) := by
  obtain ⟨h14l, h14u⟩ := sqrt14_bounds
  obtain ⟨h2041l, h2041u⟩ := sqrt2041_bounds
  exact ⟨Real.sqrt_pos.mpr (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith),
    Real.sqrt_lt_sqrt (by linarith) (by linarith), Real.sqrt_lt_sqrt (by linarith) (by linarith)⟩

private lemma firstExampleCoordX_injective : Function.Injective firstExampleCoordX := by
  obtain ⟨ha0, hac, hcb, hbd⟩ := firstExample_radicals_strict_order
  let sorted : Fin 8 → ℝ :=
    ![-Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)),
      -Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)),
      -Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)),
      -Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)),
      Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)),
      Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)),
      Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)),
      Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041))]
  have hmono : StrictMono sorted :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> dsimp [sorted] <;> linarith
  let perm : Fin 8 → Fin 8 := ![3, 4, 1, 6, 5, 2, 0, 7]
  have heq : firstExampleCoordX = sorted ∘ perm := funext fun i ↦ by fin_cases i <;> rfl
  rw [heq]
  exact hmono.injective.comp (by decide : Function.Injective perm)

private lemma firstExampleCoordX_ne_zero (i : Fin 8) : firstExampleCoordX i ≠ 0 := by
  obtain ⟨ha0, hac, hcb, hbd⟩ := firstExample_radicals_strict_order
  fin_cases i <;> dsimp [firstExampleCoordX] <;> linarith

/-- All `16` real solution pairs `firstExampleRealSol m` (`m : Fin 16`) are pairwise distinct. -/
theorem firstExampleRealSol_injective : Function.Injective firstExampleRealSol := by
  intro m₁ m₂ h
  have h1 := congr_arg Prod.fst h
  rcases fin16_eq_castAdd_or_natAdd m₁ with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases fin16_eq_castAdd_or_natAdd m₂ with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [firstExampleRealSol_castAdd, firstExampleRealSol_castAdd] at h1
    exact congr_arg (Fin.castAdd 8)
      (firstExampleCoordX_injective (congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) h1))
  · rw [firstExampleRealSol_castAdd, firstExampleRealSol_natAdd] at h1
    exact absurd (congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) h1)
      (firstExampleCoordX_ne_zero i)
  · rw [firstExampleRealSol_natAdd, firstExampleRealSol_castAdd] at h1
    exact absurd (congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) h1).symm
      (firstExampleCoordX_ne_zero j)
  · rw [firstExampleRealSol_natAdd, firstExampleRealSol_natAdd] at h1
    exact congr_arg (Fin.natAdd 8)
      (firstExampleCoordX_injective (congr_arg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 1) h1))

private lemma sq_sqrt_five_sub_sqrt14 :
    Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) ^ 2 = (2 / 11) * (5 - Real.sqrt 14) :=
  Real.sq_sqrt (by linarith [sqrt14_bounds.2])

private lemma sq_sqrt_five_add_sqrt14 :
    Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) ^ 2 = (2 / 11) * (5 + Real.sqrt 14) :=
  Real.sq_sqrt (by linarith [sqrt14_bounds.1])

private lemma mul_radicals_2041 :
    Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)) *
        Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)) = 12 / 11 := by
  obtain ⟨h2041l, h2041u⟩ := sqrt2041_bounds
  rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow,
    Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
  have hsq : Real.sqrt 2041 ^ 2 = 2041 := Real.sq_sqrt (by positivity)
  linear_combination -(1 / 4356 : ℝ) * hsq

private lemma sub_sq_radicals_2041 :
    (Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)) -
        Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041))) ^ 2 = 13 / 33 := by
  obtain ⟨h2041l, h2041u⟩ := sqrt2041_bounds
  have h1 : Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041)) ^ 2 = (1 / 66) * (85 - Real.sqrt 2041) :=
    Real.sq_sqrt (by linarith)
  have h2 : Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041)) ^ 2 = (1 / 66) * (85 + Real.sqrt 2041) :=
    Real.sq_sqrt (by linarith)
  linear_combination h1 + h2 - 2 * mul_radicals_2041

private lemma firstExample_horizontal_poly_id {x y s₀ s₁ : ℂ}
    (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1) :
    11 * ((x - s₀) ^ 2 + (0 - s₁) ^ 2) * ((y - s₀) ^ 2 + (0 - s₁) ^ 2) -
        10 * (((x - s₀) ^ 2 + (0 - s₁) ^ 2) + ((y - s₀) ^ 2 + (0 - s₁) ^ 2)) =
      (11 * (x * y) ^ 2 + 12 * (x + y) ^ 2 + 20 * (x * y) + 4) -
        2 * s₀ * (x + y) * (11 * (x * y) + 12) := by
  have hx : (x - s₀) ^ 2 = x ^ 2 - 2 * s₀ * x + 1 := by linear_combination hs₀
  have hy : (y - s₀) ^ 2 = y ^ 2 - 2 * s₀ * y + 1 := by linear_combination hs₀
  rw [zero_sub, neg_sq, hs₁, hx, hy]
  linear_combination 44 * x * y * hs₀

private lemma firstExampleCoord_syzygy (i : Fin 8) :
    (firstExampleCoordX i + firstExampleCoordY i) *
        (11 * (firstExampleCoordX i * firstExampleCoordY i) + 12) = 0 ∧
      11 * (firstExampleCoordX i * firstExampleCoordY i) ^ 2 +
        12 * (firstExampleCoordX i + firstExampleCoordY i) ^ 2 +
        20 * (firstExampleCoordX i * firstExampleCoordY i) + 4 = 0 := by
  have h14 : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by positivity)
  have ha4 : 11 * (Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) ^ 2) ^ 2 -
      20 * Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) ^ 2 + 4 = 0 := by
    rw [sq_sqrt_five_sub_sqrt14]; linear_combination (4 / 11 : ℝ) * h14
  have hb4 : 11 * (Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) ^ 2) ^ 2 -
      20 * Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) ^ 2 + 4 = 0 := by
    rw [sq_sqrt_five_add_sqrt14]; linear_combination (4 / 11 : ℝ) * h14
  let c := Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041))
  let d := Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041))
  have hcd : c * d = 12 / 11 := mul_radicals_2041
  have hcd_sub : (c - d) ^ 2 = 13 / 33 := sub_sq_radicals_2041
  fin_cases i <;> dsimp [firstExampleCoordX, firstExampleCoordY]
  · exact ⟨by ring, by linear_combination ha4⟩
  · exact ⟨by ring, by linear_combination ha4⟩
  · exact ⟨by ring, by linear_combination hb4⟩
  · exact ⟨by ring, by linear_combination hb4⟩
  · exact ⟨by change (c + -d) * (11 * (c * -d) + 12) = 0; rw [mul_neg, hcd]; ring,
      by change 11 * (c * -d) ^ 2 + 12 * (c + -d) ^ 2 + 20 * (c * -d) + 4 = 0
         linear_combination (11 * (-c * d - 12 / 11) + 20) * (-hcd) + 12 * hcd_sub⟩
  · exact ⟨by change (-c + d) * (11 * (-c * d) + 12) = 0; rw [neg_mul, hcd]; ring,
      by change 11 * (-c * d) ^ 2 + 12 * (-c + d) ^ 2 + 20 * (-c * d) + 4 = 0
         linear_combination (11 * (-c * d - 12 / 11) + 20) * (-hcd) + 12 * hcd_sub⟩
  · exact ⟨by change (-d + c) * (11 * (-d * c) + 12) = 0; rw [neg_mul, mul_comm d c, hcd]; ring,
      by change 11 * (-d * c) ^ 2 + 12 * (-d + c) ^ 2 + 20 * (-d * c) + 4 = 0
         linear_combination (11 * (-c * d - 12 / 11) + 20) * (-hcd) + 12 * hcd_sub⟩
  · exact ⟨by change (d + -c) * (11 * (d * -c) + 12) = 0; rw [mul_neg, mul_comm d c, hcd]; ring,
      by change 11 * (d * -c) ^ 2 + 12 * (d + -c) ^ 2 + 20 * (d * -c) + 4 = 0
         linear_combination (11 * (-c * d - 12 / 11) + 20) * (-hcd) + 12 * hcd_sub⟩

private def swapComplexPlane (Z : Fin 2 → ℂ) : Fin 2 → ℂ := ![Z 1, Z 0]

private lemma swapComplexPlane_involutive (Z : Fin 2 → ℂ) :
    swapComplexPlane (swapComplexPlane Z) = Z :=
  funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)

private lemma isComplexSystemSolution_firstExample_swap {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution firstExamplePoints firstExampleK X Y) :
    IsComplexSystemSolution firstExamplePoints firstExampleK
      (swapComplexPlane X) (swapComplexPlane Y) := by
  rw [isComplexSystemSolution_iff] at h ⊢
  let σ : Fin 4 → Fin 4 := ![0, 2, 1, 3]
  have hdist : ∀ (Z : Fin 2 → ℂ) (i : Fin 4),
      complexDistSq (swapComplexPlane Z) (embedRealPlane (firstExamplePoints i)) =
        complexDistSq Z (embedRealPlane (firstExamplePoints (σ i))) := by
    intro Z i
    rw [complexDistSq_def, complexDistSq_def]
    fin_cases i <;> simp [swapComplexPlane, σ] <;> ring
  intro i
  rw [hdist X i, hdist Y i, firstExampleK_apply]
  simpa [firstExampleK_apply] using h (σ i)

/-- Every pair `(firstExampleRealSol m).1, (firstExampleRealSol m).2` (`m : Fin 16`) is a real
solution of the unit-square System (*). -/
theorem isRealSystemSolution_firstExampleRealSol (m : Fin 16) :
    IsRealSystemSolution firstExamplePoints firstExampleK
      (firstExampleRealSol m).1 (firstExampleRealSol m).2 := by
  have hhoriz : ∀ i : Fin 8,
      IsComplexSystemSolution firstExamplePoints firstExampleK
        ![(firstExampleCoordX i : ℂ), 0] ![(firstExampleCoordY i : ℂ), 0] := by
    intro i
    obtain ⟨hsyz1, hsyz2⟩ := firstExampleCoord_syzygy i
    have hsyz1C : (((firstExampleCoordX i : ℂ) + (firstExampleCoordY i : ℂ)) *
        (11 * ((firstExampleCoordX i : ℂ) * (firstExampleCoordY i : ℂ)) + 12)) = 0 := by
      exact_mod_cast hsyz1
    have hsyz2C : 11 * ((firstExampleCoordX i : ℂ) * (firstExampleCoordY i : ℂ)) ^ 2 +
        12 * ((firstExampleCoordX i : ℂ) + (firstExampleCoordY i : ℂ)) ^ 2 +
        20 * ((firstExampleCoordX i : ℂ) * (firstExampleCoordY i : ℂ)) + 4 = 0 := by
      exact_mod_cast hsyz2
    rw [isComplexSystemSolution_iff]
    intro j
    have hdX_pos : 0 < (firstExampleCoordX i - firstExamplePoints j 0) ^ 2 +
        (0 - firstExamplePoints j 1) ^ 2 := by
      nlinarith [firstExamplePoints_coord_sq j 1,
        sq_nonneg (firstExampleCoordX i - firstExamplePoints j 0)]
    have hdY_pos : 0 < (firstExampleCoordY i - firstExamplePoints j 0) ^ 2 +
        (0 - firstExamplePoints j 1) ^ 2 := by
      nlinarith [firstExamplePoints_coord_sq j 1,
        sq_nonneg (firstExampleCoordY i - firstExamplePoints j 0)]
    have hdX_ne : complexDistSq ![(firstExampleCoordX i : ℂ), 0]
        (embedRealPlane (firstExamplePoints j)) ≠ 0 := by
      rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
      dsimp; exact_mod_cast hdX_pos.ne'
    have hdY_ne : complexDistSq ![(firstExampleCoordY i : ℂ), 0]
        (embedRealPlane (firstExamplePoints j)) ≠ 0 := by
      rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
      dsimp; exact_mod_cast hdY_pos.ne'
    refine ⟨hdX_ne, hdY_ne, ?_⟩
    rw [firstExampleK_apply]
    push_cast
    rw [div_add_div _ _ hdX_ne hdY_ne,
      div_eq_div_iff (mul_ne_zero hdX_ne hdY_ne) (by norm_num : (10 : ℂ) ≠ 0)]
    rw [complexDistSq_def, complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
    dsimp
    have hid := firstExample_horizontal_poly_id
      (x := (firstExampleCoordX i : ℂ)) (y := (firstExampleCoordY i : ℂ))
      (firstExamplePoints_coord_sq_complex j 0) (firstExamplePoints_coord_sq_complex j 1)
    linear_combination -hid - hsyz2C + 2 * (firstExamplePoints j 0 : ℂ) * hsyz1C
  rw [← isComplexSystemSolution_embedRealPlane_iff]
  rcases fin16_eq_castAdd_or_natAdd m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [firstExampleRealSol_castAdd]
    have hX : embedRealPlane (WithLp.toLp 2 ![firstExampleCoordX i, 0]) =
        ![(firstExampleCoordX i : ℂ), 0] := funext (Fin.forall_fin_two.mpr ⟨rfl, by simp⟩)
    have hY : embedRealPlane (WithLp.toLp 2 ![firstExampleCoordY i, 0]) =
        ![(firstExampleCoordY i : ℂ), 0] := funext (Fin.forall_fin_two.mpr ⟨rfl, by simp⟩)
    rw [hX, hY]
    exact hhoriz i
  · rw [firstExampleRealSol_natAdd]
    have hX : embedRealPlane (WithLp.toLp 2 ![0, firstExampleCoordX i]) =
        swapComplexPlane ![(firstExampleCoordX i : ℂ), 0] :=
      funext (Fin.forall_fin_two.mpr ⟨by simp [swapComplexPlane], rfl⟩)
    have hY : embedRealPlane (WithLp.toLp 2 ![0, firstExampleCoordY i]) =
        swapComplexPlane ![(firstExampleCoordY i : ℂ), 0] :=
      funext (Fin.forall_fin_two.mpr ⟨by simp [swapComplexPlane], rfl⟩)
    rw [hX, hY]
    exact isComplexSystemSolution_firstExample_swap (hhoriz i)

/-- The distinguished pair `(firstExampleXStar, firstExampleYStar)` is a real solution of the
unit-square System (*). -/
theorem isRealSystemSolution_firstExample_star :
    IsRealSystemSolution firstExamplePoints firstExampleK firstExampleXStar firstExampleYStar := by
  simpa [firstExampleRealSol_zero] using isRealSystemSolution_firstExampleRealSol 0

/-- All `8` non-real complex solution pairs `firstExampleNonRealSol m` (`m : Fin 8`) are pairwise
distinct. -/
theorem firstExampleNonRealSol_injective : Function.Injective firstExampleNonRealSol := by
  let a : ℝ := (1 / 11) * Real.sqrt (157 / 2)
  let b : ℝ := (1 / 11) * Real.sqrt (107 / 2)
  have hb0 : 0 < b := by positivity
  have hba : b < a := by
    dsimp [a, b]
    have hlt : Real.sqrt (107 / 2) < Real.sqrt (157 / 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    linarith
  let r4 : Fin 4 → ℝ := ![-a, -b, b, a]
  have hmono : StrictMono r4 :=
    Fin.strictMono_iff_lt_succ.mpr fun i ↦ by fin_cases i <;> dsimp [r4] <;> linarith
  let p0 : Fin 8 → Fin 4 := ![3, 0, 3, 0, 1, 2, 1, 2]
  let p1 : Fin 8 → Fin 4 := ![1, 1, 2, 2, 3, 3, 0, 0]
  have hp : Function.Injective (fun m : Fin 8 ↦ (p0 m, p1 m)) := by decide
  have him0 : ∀ m : Fin 8, ((firstExampleNonRealSol m).1 0).im = r4 (p0 m) := fun m ↦ by
    fin_cases m <;> simp [firstExampleNonRealSol_def, a, b, r4, p0]
  have him1 : ∀ m : Fin 8, ((firstExampleNonRealSol m).1 1).im = r4 (p1 m) := fun m ↦ by
    fin_cases m <;> simp [firstExampleNonRealSol_def, a, b, r4, p1]
  intro m₁ m₂ h
  apply hp
  exact Prod.ext
    (hmono.injective (by rw [← him0 m₁, ← him0 m₂, h]))
    (hmono.injective (by rw [← him1 m₁, ← him1 m₂, h]))

/-- None of the `8` pairs `firstExampleNonRealSol m` (`m : Fin 8`) is an embedded real pair
`(embedRealPlane Xr, embedRealPlane Yr)`. -/
theorem not_exists_embedRealPlane_firstExampleNonRealSol (m : Fin 8) :
    ¬ ∃ Xr Yr : EuclideanSpace ℝ (Fin 2),
      firstExampleNonRealSol m = (embedRealPlane Xr, embedRealPlane Yr) := by
  rintro ⟨Xr, _, h⟩
  have hX : (firstExampleNonRealSol m).1 = embedRealPlane Xr := congr_arg Prod.fst h
  have him : ((firstExampleNonRealSol m).1 0).im = 0 := by
    rw [hX, embedRealPlane_apply, Complex.ofReal_im]
  fin_cases m <;> simp [firstExampleNonRealSol_def] at him

private noncomputable def nonRealAlpha : ℂ :=
  (1 / 11 : ℂ) * (Real.sqrt (157 / 2) : ℂ) * Complex.I

private noncomputable def nonRealBeta : ℂ :=
  (1 / 11 : ℂ) * (Real.sqrt (107 / 2) : ℂ) * Complex.I

private lemma sq_nonRealAlpha : nonRealAlpha ^ 2 = -(157 / 242 : ℂ) := by
  dsimp [nonRealAlpha]
  calc
    ((1 / 11 : ℂ) * (Real.sqrt (157 / 2) : ℂ) * Complex.I) ^ 2 =
        (1 / 121 : ℂ) * (Real.sqrt (157 / 2) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = -(157 / 242 : ℂ) := by rw [ofReal_sqrt_sq (by positivity), Complex.I_sq]; norm_num

private lemma sq_nonRealBeta : nonRealBeta ^ 2 = -(107 / 242 : ℂ) := by
  dsimp [nonRealBeta]
  calc
    ((1 / 11 : ℂ) * (Real.sqrt (107 / 2) : ℂ) * Complex.I) ^ 2 =
        (1 / 121 : ℂ) * (Real.sqrt (107 / 2) : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = -(107 / 242 : ℂ) := by rw [ofReal_sqrt_sq (by positivity), Complex.I_sq]; norm_num

/-- Every pair `(firstExampleNonRealSol m).1, (firstExampleNonRealSol m).2` (`m : Fin 8`) is a
complex solution of the unit-square System (*). -/
theorem isComplexSystemSolution_firstExampleNonRealSol (m : Fin 8) :
    IsComplexSystemSolution firstExamplePoints firstExampleK
      (firstExampleNonRealSol m).1 (firstExampleNonRealSol m).2 := by
  have hdist_ne : ∀ {z0 z1 : ℂ} (hre0 : z0.re = 0) (hre1 : z1.re = 0)
      (hsum : z0 ^ 2 + z1 ^ 2 = -(12 / 11 : ℂ)) (j : Fin 4),
      complexDistSq ![z0, z1] (embedRealPlane (firstExamplePoints j)) ≠ 0 := by
    intro z0 z1 hre0 hre1 hsum j h0
    have hexp : complexDistSq ![z0, z1] (embedRealPlane (firstExamplePoints j)) =
        (10 / 11 : ℂ) - 2 * ((firstExamplePoints j 0 : ℂ) * z0 +
          (firstExamplePoints j 1 : ℂ) * z1) := by
      rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
      dsimp; linear_combination hsum + firstExamplePoints_coord_sq_complex j 0 +
        firstExamplePoints_coord_sq_complex j 1
    rw [hexp] at h0
    have hre := congr_arg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, hre0, hre1, mul_zero, Complex.zero_re] at hre
    norm_num at hre
  have hsol_neg0 : ∀ {z0 z1 : ℂ} (hre0 : z0.re = 0) (hre1 : z1.re = 0)
      (hz0 : z0 ^ 2 = -(157 / 242 : ℂ)) (hz1 : z1 ^ 2 = -(107 / 242 : ℂ)),
      IsComplexSystemSolution firstExamplePoints firstExampleK ![-z0, z1] ![z0, z1] := by
    intro z0 z1 hre0 hre1 hz0 hz1
    have hsumY : z0 ^ 2 + z1 ^ 2 = -(12 / 11 : ℂ) := by linear_combination hz0 + hz1
    have hsumX : (-z0) ^ 2 + z1 ^ 2 = -(12 / 11 : ℂ) := by linear_combination hz0 + hz1
    rw [isComplexSystemSolution_iff]
    intro j
    have hdX := hdist_ne (by simp [hre0]) hre1 hsumX j
    have hdY := hdist_ne hre0 hre1 hsumY j
    refine ⟨hdX, hdY, ?_⟩
    have hs0 := firstExamplePoints_coord_sq_complex j 0
    have hs1 := firstExamplePoints_coord_sq_complex j 1
    have hdX_eq : complexDistSq ![-z0, z1] (embedRealPlane (firstExamplePoints j)) =
        (10 / 11 : ℂ) - 2 * (-(firstExamplePoints j 0 : ℂ) * z0 +
          (firstExamplePoints j 1 : ℂ) * z1) := by
      rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
      dsimp; linear_combination hsumX + hs0 + hs1
    have hdY_eq : complexDistSq ![z0, z1] (embedRealPlane (firstExamplePoints j)) =
        (10 / 11 : ℂ) - 2 * ((firstExamplePoints j 0 : ℂ) * z0 +
          (firstExamplePoints j 1 : ℂ) * z1) := by
      rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply]
      dsimp; linear_combination hsumY + hs0 + hs1
    have huv : (-(firstExamplePoints j 0 : ℂ) * z0 + (firstExamplePoints j 1 : ℂ) * z1) *
        ((firstExamplePoints j 0 : ℂ) * z0 + (firstExamplePoints j 1 : ℂ) * z1) = 25 / 121 := by
      calc
        (-(firstExamplePoints j 0 : ℂ) * z0 + (firstExamplePoints j 1 : ℂ) * z1) *
            ((firstExamplePoints j 0 : ℂ) * z0 + (firstExamplePoints j 1 : ℂ) * z1) =
          (firstExamplePoints j 1 : ℂ) ^ 2 * z1 ^ 2 -
            (firstExamplePoints j 0 : ℂ) ^ 2 * z0 ^ 2 := by ring
        _ = 25 / 121 := by rw [hs0, hs1, hz0, hz1]; norm_num
    rw [firstExampleK_apply]
    push_cast
    rw [div_add_div _ _ hdX hdY,
      div_eq_div_iff (mul_ne_zero hdX hdY) (by norm_num : (10 : ℂ) ≠ 0), hdX_eq, hdY_eq]
    linear_combination -44 * huv
  have hsol_neg1 : ∀ {z0 z1 : ℂ} (hre0 : z0.re = 0) (hre1 : z1.re = 0)
      (hz0 : z0 ^ 2 = -(107 / 242 : ℂ)) (hz1 : z1 ^ 2 = -(157 / 242 : ℂ)),
      IsComplexSystemSolution firstExamplePoints firstExampleK ![z0, -z1] ![z0, z1] :=
    fun h0 h1 s0 s1 ↦ by
      simpa [swapComplexPlane] using
        isComplexSystemSolution_firstExample_swap (hsol_neg0 h1 h0 s1 s0)
  have hα_re : nonRealAlpha.re = 0 := by simp [nonRealAlpha]
  have hβ_re : nonRealBeta.re = 0 := by simp [nonRealBeta]
  have hnα_re : (-nonRealAlpha).re = 0 := by simp [nonRealAlpha]
  have hnβ_re : (-nonRealBeta).re = 0 := by simp [nonRealBeta]
  have hα_sq := sq_nonRealAlpha
  have hβ_sq := sq_nonRealBeta
  have hnα_sq : (-nonRealAlpha) ^ 2 = -(157 / 242 : ℂ) := by linear_combination hα_sq
  have hnβ_sq : (-nonRealBeta) ^ 2 = -(107 / 242 : ℂ) := by linear_combination hβ_sq
  fin_cases m
  · simpa [firstExampleNonRealSol_def, nonRealAlpha, nonRealBeta] using
      hsol_neg0 hnα_re hnβ_re hnα_sq hnβ_sq
  · simpa [firstExampleNonRealSol_def, nonRealAlpha, nonRealBeta] using
      hsol_neg0 hα_re hnβ_re hα_sq hnβ_sq
  · simpa [firstExampleNonRealSol_def, nonRealAlpha, nonRealBeta] using
      hsol_neg0 hnα_re hβ_re hnα_sq hβ_sq
  · simpa [firstExampleNonRealSol_def, nonRealAlpha, nonRealBeta] using
      hsol_neg0 hα_re hβ_re hα_sq hβ_sq
  · simpa [firstExampleNonRealSol_def, nonRealAlpha, nonRealBeta] using
      hsol_neg1 hnβ_re hnα_re hnβ_sq hnα_sq
  · simpa [firstExampleNonRealSol_def, nonRealAlpha, nonRealBeta] using
      hsol_neg1 hβ_re hnα_re hβ_sq hnα_sq
  · simpa [firstExampleNonRealSol_def, nonRealAlpha, nonRealBeta] using
      hsol_neg1 hnβ_re hα_re hnβ_sq hα_sq
  · simpa [firstExampleNonRealSol_def, nonRealAlpha, nonRealBeta] using
      hsol_neg1 hβ_re hα_re hβ_sq hα_sq

/-! ### Section 6.0.1: Complete algebraic classification and exact solution counts -/

private lemma firstExample_gammaVal_sub {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution firstExamplePoints firstExampleK X Y) (i j : Fin 4) :
    gammaVal (firstExamplePoints i) (firstExampleK i) Y -
      gammaVal (firstExamplePoints j) (firstExampleK j) Y =
    (complexDistSq Y (embedRealPlane (firstExamplePoints j)) -
        complexDistSq Y (embedRealPlane (firstExamplePoints i))) /
      (((11 / 10 : ℂ) * complexDistSq Y (embedRealPlane (firstExamplePoints i)) - 1) *
        ((11 / 10 : ℂ) * complexDistSq Y (embedRealPlane (firstExamplePoints j)) - 1)) := by
  have hi := h.mul_complexDistSq_sub_one_ne_zero i
  have hj := h.mul_complexDistSq_sub_one_ne_zero j
  rw [gammaVal_def, gammaVal_def, firstExamplePoints_norm_sq i, firstExamplePoints_norm_sq j,
    sub_sub_sub_cancel_right]
  simp only [firstExampleK_apply] at hi hj ⊢
  push_cast at hi hj ⊢
  rw [div_sub_div _ _ hi hj]
  exact congr_arg (· / _) (by ring)

private lemma firstExample_Y_trichotomy {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution firstExamplePoints firstExampleK X Y) :
    Y 1 = 0 ∨ Y 0 = 0 ∨ (11 / 10 : ℂ) * (Y 0 ^ 2 + Y 1 ^ 2 + 2) - 1 = 0 := by
  have h01 := two_mul_sub_dot_eq_gammaVal_sub h 0 1
  have h23 := two_mul_sub_dot_eq_gammaVal_sub h 2 3
  have hg_eq : gammaVal (firstExamplePoints 0) (firstExampleK 0) Y -
      gammaVal (firstExamplePoints 1) (firstExampleK 1) Y =
      gammaVal (firstExamplePoints 2) (firstExampleK 2) Y -
      gammaVal (firstExamplePoints 3) (firstExampleK 3) Y := by
    simp only [firstExamplePoints_zero, firstExamplePoints_one, firstExamplePoints_two,
      firstExamplePoints_three, firstExampleA_apply_zero, firstExampleA_apply_one,
      firstExampleB_apply_zero, firstExampleB_apply_one, firstExampleC_apply_zero,
      firstExampleC_apply_one, firstExampleD_apply_zero, firstExampleD_apply_one] at h01 h23 ⊢
    push_cast at h01 h23
    linear_combination h01 - h23
  rw [firstExample_gammaVal_sub h 0 1, firstExample_gammaVal_sub h 2 3] at hg_eq
  have hq : ∀ i : Fin 4,
      (11 / 10 : ℂ) * complexDistSq Y (embedRealPlane (firstExamplePoints i)) - 1 ≠ 0 := by
    intro i
    simpa [firstExampleK_apply] using h.mul_complexDistSq_sub_one_ne_zero i
  have hcleared := (div_eq_div_iff (mul_ne_zero (hq 0) (hq 1)) (mul_ne_zero (hq 2) (hq 3))).mp hg_eq
  simp only [complexDistSq_def, embedRealPlane_apply,
    firstExamplePoints_zero, firstExamplePoints_one, firstExamplePoints_two,
    firstExamplePoints_three, firstExampleA_apply_zero, firstExampleA_apply_one,
    firstExampleB_apply_zero, firstExampleB_apply_one, firstExampleC_apply_zero,
    firstExampleC_apply_one, firstExampleD_apply_zero, firstExampleD_apply_one] at hcleared
  push_cast at hcleared
  have hfac : Y 1 * (Y 0 * ((11 / 10 : ℂ) * (Y 0 ^ 2 + Y 1 ^ 2 + 2) - 1)) = 0 := by
    linear_combination (5 / 176 : ℂ) * hcleared
  rcases mul_eq_zero.mp hfac with hY1 | hrest
  · exact Or.inl hY1
  · exact Or.inr (mul_eq_zero.mp hrest)

private lemma firstExample_classify_Y1_eq_zero {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution firstExamplePoints firstExampleK X Y) (hY1 : Y 1 = 0) :
    ∃ i : Fin 8,
      X = embedRealPlane (firstExampleRealSol (Fin.castAdd 8 i)).1 ∧
        Y = embedRealPlane (firstExampleRealSol (Fin.castAdd 8 i)).2 := by
  have hX1 : X 1 = 0 := by
    have h01 := two_mul_sub_dot_eq_gammaVal_sub h 0 1
    have hd01 : complexDistSq Y (embedRealPlane (firstExamplePoints 0)) =
        complexDistSq Y (embedRealPlane (firstExamplePoints 1)) := by
      rw [complexDistSq_def, complexDistSq_def, hY1]; simp
    have hg01 := firstExample_gammaVal_sub h 1 0
    rw [hd01, sub_self, zero_div] at hg01
    rw [hg01] at h01
    simp only [firstExamplePoints_zero, firstExamplePoints_one, firstExampleA_apply_zero,
      firstExampleA_apply_one, firstExampleB_apply_zero, firstExampleB_apply_one] at h01
    push_cast at h01
    linear_combination -(1 / 4 : ℂ) * h01
  have hpoly : ∀ idx : Fin 4,
      11 * ((X 0 - (firstExamplePoints idx 0 : ℂ)) ^ 2 +
          (0 - (firstExamplePoints idx 1 : ℂ)) ^ 2) *
        ((Y 0 - (firstExamplePoints idx 0 : ℂ)) ^ 2 +
          (0 - (firstExamplePoints idx 1 : ℂ)) ^ 2) -
      10 * (((X 0 - (firstExamplePoints idx 0 : ℂ)) ^ 2 +
          (0 - (firstExamplePoints idx 1 : ℂ)) ^ 2) +
        ((Y 0 - (firstExamplePoints idx 0 : ℂ)) ^ 2 +
          (0 - (firstExamplePoints idx 1 : ℂ)) ^ 2)) = 0 := by
    intro idx
    obtain ⟨hdX, hdY, heq⟩ := (isComplexSystemSolution_iff.mp h) idx
    rw [firstExampleK_apply] at heq
    push_cast at heq
    rw [div_add_div _ _ hdX hdY,
      div_eq_div_iff (mul_ne_zero hdX hdY) (by norm_num : (10 : ℂ) ≠ 0)] at heq
    have hclr : (11 : ℂ) * complexDistSq X (embedRealPlane (firstExamplePoints idx)) *
        complexDistSq Y (embedRealPlane (firstExamplePoints idx)) -
        10 * (complexDistSq X (embedRealPlane (firstExamplePoints idx)) +
          complexDistSq Y (embedRealPlane (firstExamplePoints idx))) = 0 := by
      linear_combination -heq
    simpa [complexDistSq_def, hX1, hY1] using hclr
  have hp0 := hpoly 0
  have hp2 := hpoly 2
  rw [firstExample_horizontal_poly_id
    (firstExamplePoints_coord_sq_complex 0 0) (firstExamplePoints_coord_sq_complex 0 1)] at hp0
  rw [firstExample_horizontal_poly_id
    (firstExamplePoints_coord_sq_complex 2 0) (firstExamplePoints_coord_sq_complex 2 1)] at hp2
  simp only [firstExamplePoints_zero, firstExamplePoints_two, firstExampleA_apply_zero,
    firstExampleC_apply_zero] at hp0 hp2
  push_cast at hp0 hp2
  have hlin : (X 0 + Y 0) * (11 * (X 0 * Y 0) + 12) = 0 := by
    linear_combination (1 / 4 : ℂ) * (hp0 - hp2)
  have hconst : 11 * (X 0 * Y 0) ^ 2 + 12 * (X 0 + Y 0) ^ 2 + 20 * (X 0 * Y 0) + 4 = 0 := by
    linear_combination (1 / 2 : ℂ) * (hp0 + hp2)
  have hmk : ∀ i : Fin 8,
      X 0 = (firstExampleCoordX i : ℂ) → Y 0 = (firstExampleCoordY i : ℂ) →
      X = embedRealPlane (firstExampleRealSol (Fin.castAdd 8 i)).1 ∧
        Y = embedRealPlane (firstExampleRealSol (Fin.castAdd 8 i)).2 := fun i hx0 hy0 ↦ by
    rw [firstExampleRealSol_castAdd]
    exact ⟨funext (Fin.forall_fin_two.mpr ⟨hx0, by simp [hX1]⟩),
      funext (Fin.forall_fin_two.mpr ⟨hy0, by simp [hY1]⟩)⟩
  rcases mul_eq_zero.mp hlin with hsum | hprod
  · have hy_eq : Y 0 = -X 0 := by linear_combination hsum
    rw [hsum, hy_eq] at hconst
    have h14 : (Real.sqrt 14 : ℂ) ^ 2 = 14 := by
      simpa using ofReal_sqrt_sq (by positivity : (0 : ℝ) ≤ 14)
    have ha : (Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) : ℂ) ^ 2 =
        (2 / 11 : ℂ) * (5 - (Real.sqrt 14 : ℂ)) := by
      rw [ofReal_sqrt_sq (by linarith [sqrt14_bounds.2])]; push_cast; ring
    have hb : (Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) : ℂ) ^ 2 =
        (2 / 11 : ℂ) * (5 + (Real.sqrt 14 : ℂ)) := by
      rw [ofReal_sqrt_sq (by linarith [sqrt14_bounds.1])]; push_cast; ring
    have hfac4 : (X 0 + (Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) : ℂ)) *
        (X 0 - (Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) : ℂ)) *
        (X 0 + (Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) : ℂ)) *
        (X 0 - (Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) : ℂ)) = 0 := by
      have hprod_ab : ((Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) : ℂ) ^ 2) *
          ((Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) : ℂ) ^ 2) = 4 / 11 := by
        rw [ha, hb]; linear_combination -(4 / 121 : ℂ) * h14
      have hsum_ab : (Real.sqrt ((2 / 11) * (5 - Real.sqrt 14)) : ℂ) ^ 2 +
          (Real.sqrt ((2 / 11) * (5 + Real.sqrt 14)) : ℂ) ^ 2 = 20 / 11 := by
        rw [ha, hb]; ring
      linear_combination (1 / 11 : ℂ) * hconst - X 0 ^ 2 * hsum_ab + hprod_ab
    rcases mul_eq_zero.mp hfac4 with hfac3 | hx3
    · rcases mul_eq_zero.mp hfac3 with hfac2 | hx2
      · rcases mul_eq_zero.mp hfac2 with hx0 | hx1
        · exact ⟨0, hmk 0 (by dsimp [firstExampleCoordX]; push_cast; linear_combination hx0)
            (by dsimp [firstExampleCoordY]; linear_combination hy_eq - hx0)⟩
        · exact ⟨1, hmk 1 (by dsimp [firstExampleCoordX]; linear_combination hx1)
            (by dsimp [firstExampleCoordY]; push_cast; linear_combination hy_eq - hx1)⟩
      · exact ⟨2, hmk 2 (by dsimp [firstExampleCoordX]; push_cast; linear_combination hx2)
          (by dsimp [firstExampleCoordY]; linear_combination hy_eq - hx2)⟩
    · exact ⟨3, hmk 3 (by dsimp [firstExampleCoordX]; linear_combination hx3)
        (by dsimp [firstExampleCoordY]; push_cast; linear_combination hy_eq - hx3)⟩
  · have hp_eq : X 0 * Y 0 = -(12 / 11 : ℂ) := by linear_combination (1 / 11 : ℂ) * hprod
    rw [hp_eq] at hconst
    let cr : ℝ := Real.sqrt ((1 / 66) * (85 - Real.sqrt 2041))
    let dr : ℝ := Real.sqrt ((1 / 66) * (85 + Real.sqrt 2041))
    have hcd : (cr : ℂ) * (dr : ℂ) = 12 / 11 := by
      rw [← Complex.ofReal_mul, show cr * dr = 12 / 11 from mul_radicals_2041]; norm_num
    have hcd_sub : ((cr : ℂ) - (dr : ℂ)) ^ 2 = 13 / 33 := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_pow,
        show (cr - dr) ^ 2 = 13 / 33 from sub_sq_radicals_2041]; norm_num
    have hs_fac : (X 0 + Y 0 - ((cr : ℂ) - (dr : ℂ))) *
        (X 0 + Y 0 + ((cr : ℂ) - (dr : ℂ))) = 0 := by
      linear_combination (1 / 12 : ℂ) * hconst - hcd_sub
    rcases mul_eq_zero.mp hs_fac with hs_neg | hs_pos
    · have hs_eq : X 0 + Y 0 = (cr : ℂ) - (dr : ℂ) := by linear_combination hs_neg
      have hx_fac : (X 0 - (cr : ℂ)) * (X 0 + (dr : ℂ)) = 0 := by
        linear_combination X 0 * hs_eq - hp_eq - hcd
      rcases mul_eq_zero.mp hx_fac with hxc | hxd
      · exact ⟨4, hmk 4 (by dsimp [firstExampleCoordX, cr]; linear_combination hxc)
          (by dsimp [firstExampleCoordY, dr]; push_cast; linear_combination hs_eq - hxc)⟩
      · exact ⟨6, hmk 6 (by dsimp [firstExampleCoordX, dr]; push_cast; linear_combination hxd)
          (by dsimp [firstExampleCoordY, cr]; linear_combination hs_eq - hxd)⟩
    · have hs_eq : X 0 + Y 0 = (dr : ℂ) - (cr : ℂ) := by linear_combination hs_pos
      have hx_fac : (X 0 + (cr : ℂ)) * (X 0 - (dr : ℂ)) = 0 := by
        linear_combination X 0 * hs_eq - hp_eq - hcd
      rcases mul_eq_zero.mp hx_fac with hxc | hxd
      · exact ⟨5, hmk 5 (by dsimp [firstExampleCoordX, cr]; push_cast; linear_combination hxc)
          (by dsimp [firstExampleCoordY, dr]; linear_combination hs_eq - hxc)⟩
      · exact ⟨7, hmk 7 (by dsimp [firstExampleCoordX, dr]; linear_combination hxd)
          (by dsimp [firstExampleCoordY, cr]; push_cast; linear_combination hs_eq - hxd)⟩

private lemma firstExample_classify_nonReal_branch {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution firstExamplePoints firstExampleK X Y)
    (hY0 : Y 0 ≠ 0) (hY1 : Y 1 ≠ 0)
    (hw : (11 / 10 : ℂ) * (Y 0 ^ 2 + Y 1 ^ 2 + 2) - 1 = 0) :
    (X, Y) ∈ Set.range firstExampleNonRealSol := by
  have hsumY : Y 0 ^ 2 + Y 1 ^ 2 = -(12 / 11 : ℂ) := by linear_combination (10 / 11 : ℂ) * hw
  have hq : ∀ i : Fin 4,
      (11 / 10 : ℂ) * complexDistSq Y (embedRealPlane (firstExamplePoints i)) - 1 ≠ 0 := fun i ↦
    by simpa [firstExampleK_apply] using h.mul_complexDistSq_sub_one_ne_zero i
  have hq0_eq : (11 / 10 : ℂ) * complexDistSq Y (embedRealPlane (firstExamplePoints 0)) - 1 =
      (11 / 5 : ℂ) * (Y 0 + Y 1) := by
    rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply,
      firstExamplePoints_zero, firstExampleA_apply_zero, firstExampleA_apply_one]
    push_cast; linear_combination hw
  have hq1_eq : (11 / 10 : ℂ) * complexDistSq Y (embedRealPlane (firstExamplePoints 1)) - 1 =
      (11 / 5 : ℂ) * (Y 0 - Y 1) := by
    rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply,
      firstExamplePoints_one, firstExampleB_apply_zero, firstExampleB_apply_one]
    push_cast; linear_combination hw
  have hq2_eq : (11 / 10 : ℂ) * complexDistSq Y (embedRealPlane (firstExamplePoints 2)) - 1 =
      (11 / 5 : ℂ) * (-Y 0 + Y 1) := by
    rw [complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply,
      firstExamplePoints_two, firstExampleC_apply_zero, firstExampleC_apply_one]
    push_cast; linear_combination hw
  have hX1_rel : 121 * (Y 0 ^ 2 - Y 1 ^ 2) * X 1 = -25 * Y 1 := by
    have h01 := two_mul_sub_dot_eq_gammaVal_sub h 0 1
    rw [firstExample_gammaVal_sub h 1 0] at h01
    have hclr := (eq_div_iff (mul_ne_zero (hq 1) (hq 0))).mp h01
    rw [hq0_eq, hq1_eq] at hclr
    simp only [complexDistSq_def, embedRealPlane_apply,
      firstExamplePoints_zero, firstExamplePoints_one, firstExampleA_apply_zero,
      firstExampleA_apply_one, firstExampleB_apply_zero, firstExampleB_apply_one] at hclr
    push_cast at hclr
    linear_combination -(25 / 4 : ℂ) * hclr
  have hX0_rel : 121 * (Y 0 ^ 2 - Y 1 ^ 2) * X 0 = 25 * Y 0 := by
    have h02 := two_mul_sub_dot_eq_gammaVal_sub h 0 2
    rw [firstExample_gammaVal_sub h 2 0] at h02
    have hclr := (eq_div_iff (mul_ne_zero (hq 2) (hq 0))).mp h02
    rw [hq0_eq, hq2_eq] at hclr
    simp only [complexDistSq_def, embedRealPlane_apply,
      firstExamplePoints_zero, firstExamplePoints_two, firstExampleA_apply_zero,
      firstExampleA_apply_one, firstExampleC_apply_zero, firstExampleC_apply_one] at hclr
    push_cast at hclr
    linear_combination (25 / 4 : ℂ) * hclr
  have hX0_ne : X 0 ≠ 0 := fun h0 ↦ mul_ne_zero (by norm_num : (25 : ℂ) ≠ 0) hY0
    (by rw [h0, mul_zero] at hX0_rel; exact hX0_rel.symm)
  have hX1_ne : X 1 ≠ 0 := fun h1 ↦ mul_ne_zero (by norm_num : (-25 : ℂ) ≠ 0) hY1
    (by rw [h1, mul_zero] at hX1_rel; exact hX1_rel.symm)
  have hsumX : X 0 ^ 2 + X 1 ^ 2 = -(12 / 11 : ℂ) := by
    rcases firstExample_Y_trichotomy h.symm with h1 | h0 | hwX
    · exact absurd h1 hX1_ne
    · exact absurd h0 hX0_ne
    · linear_combination (10 / 11 : ℂ) * hwX
  have hdiff_fac : (121 * (Y 0 ^ 2 - Y 1 ^ 2) + 25) * (121 * (Y 0 ^ 2 - Y 1 ^ 2) - 25) = 0 := by
    have hsq_sum : (121 * (Y 0 ^ 2 - Y 1 ^ 2)) ^ 2 * (X 0 ^ 2 + X 1 ^ 2) =
        625 * (Y 0 ^ 2 + Y 1 ^ 2) := by
      linear_combination
        (121 * (Y 0 ^ 2 - Y 1 ^ 2) * X 0 + 25 * Y 0) * hX0_rel +
          (121 * (Y 0 ^ 2 - Y 1 ^ 2) * X 1 - 25 * Y 1) * hX1_rel
    rw [hsumX, hsumY] at hsq_sum
    linear_combination -(11 / 12 : ℂ) * hsq_sum
  let tbl : Fin 8 → (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
    ![(![nonRealAlpha, -nonRealBeta], ![-nonRealAlpha, -nonRealBeta]),
      (![-nonRealAlpha, -nonRealBeta], ![nonRealAlpha, -nonRealBeta]),
      (![nonRealAlpha, nonRealBeta], ![-nonRealAlpha, nonRealBeta]),
      (![-nonRealAlpha, nonRealBeta], ![nonRealAlpha, nonRealBeta]),
      (![-nonRealBeta, nonRealAlpha], ![-nonRealBeta, -nonRealAlpha]),
      (![nonRealBeta, nonRealAlpha], ![nonRealBeta, -nonRealAlpha]),
      (![-nonRealBeta, -nonRealAlpha], ![-nonRealBeta, nonRealAlpha]),
      (![nonRealBeta, -nonRealAlpha], ![nonRealBeta, nonRealAlpha])]
  have hmk : ∀ (m : Fin 8),
      (tbl m).1 0 = X 0 → (tbl m).1 1 = X 1 → (tbl m).2 0 = Y 0 → (tbl m).2 1 = Y 1 →
      (X, Y) ∈ Set.range firstExampleNonRealSol := fun m hx0 hx1 hy0 hy1 ↦
    ⟨m, Prod.ext (funext (Fin.forall_fin_two.mpr ⟨hx0, hx1⟩))
      (funext (Fin.forall_fin_two.mpr ⟨hy0, hy1⟩))⟩
  have hα_sq := sq_nonRealAlpha
  have hβ_sq := sq_nonRealBeta
  rcases mul_eq_zero.mp hdiff_fac with hneg | hpos
  · have hX0_eq : X 0 = -Y 0 := by
      linear_combination -(1 / 25 : ℂ) * hX0_rel + (1 / 25 : ℂ) * X 0 * hneg
    have hX1_eq : X 1 = Y 1 := by
      linear_combination -(1 / 25 : ℂ) * hX1_rel + (1 / 25 : ℂ) * X 1 * hneg
    have hY0_fac : (Y 0 + nonRealAlpha) * (Y 0 - nonRealAlpha) = 0 := by
      linear_combination (1 / 2 : ℂ) * hsumY + (1 / 242 : ℂ) * hneg - hα_sq
    have hY1_fac : (Y 1 + nonRealBeta) * (Y 1 - nonRealBeta) = 0 := by
      linear_combination (1 / 2 : ℂ) * hsumY - (1 / 242 : ℂ) * hneg - hβ_sq
    rcases mul_eq_zero.mp hY0_fac with hy0 | hy0 <;>
      rcases mul_eq_zero.mp hY1_fac with hy1 | hy1
    · exact hmk 0 (by dsimp [tbl]; linear_combination hy0 - hX0_eq)
        (by dsimp [tbl]; linear_combination -hX1_eq - hy1)
        (by dsimp [tbl]; linear_combination -hy0) (by dsimp [tbl]; linear_combination -hy1)
    · exact hmk 2 (by dsimp [tbl]; linear_combination hy0 - hX0_eq)
        (by dsimp [tbl]; linear_combination -hX1_eq - hy1)
        (by dsimp [tbl]; linear_combination -hy0) (by dsimp [tbl]; linear_combination -hy1)
    · exact hmk 1 (by dsimp [tbl]; linear_combination hy0 - hX0_eq)
        (by dsimp [tbl]; linear_combination -hX1_eq - hy1)
        (by dsimp [tbl]; linear_combination -hy0) (by dsimp [tbl]; linear_combination -hy1)
    · exact hmk 3 (by dsimp [tbl]; linear_combination hy0 - hX0_eq)
        (by dsimp [tbl]; linear_combination -hX1_eq - hy1)
        (by dsimp [tbl]; linear_combination -hy0) (by dsimp [tbl]; linear_combination -hy1)
  · have hX0_eq : X 0 = Y 0 := by
      linear_combination (1 / 25 : ℂ) * hX0_rel - (1 / 25 : ℂ) * X 0 * hpos
    have hX1_eq : X 1 = -Y 1 := by
      linear_combination (1 / 25 : ℂ) * hX1_rel - (1 / 25 : ℂ) * X 1 * hpos
    have hY0_fac : (Y 0 + nonRealBeta) * (Y 0 - nonRealBeta) = 0 := by
      linear_combination (1 / 2 : ℂ) * hsumY + (1 / 242 : ℂ) * hpos - hβ_sq
    have hY1_fac : (Y 1 + nonRealAlpha) * (Y 1 - nonRealAlpha) = 0 := by
      linear_combination (1 / 2 : ℂ) * hsumY - (1 / 242 : ℂ) * hpos - hα_sq
    rcases mul_eq_zero.mp hY0_fac with hy0 | hy0 <;>
      rcases mul_eq_zero.mp hY1_fac with hy1 | hy1
    · exact hmk 4 (by dsimp [tbl]; linear_combination -hX0_eq - hy0)
        (by dsimp [tbl]; linear_combination hy1 - hX1_eq)
        (by dsimp [tbl]; linear_combination -hy0) (by dsimp [tbl]; linear_combination -hy1)
    · exact hmk 6 (by dsimp [tbl]; linear_combination -hX0_eq - hy0)
        (by dsimp [tbl]; linear_combination hy1 - hX1_eq)
        (by dsimp [tbl]; linear_combination -hy0) (by dsimp [tbl]; linear_combination -hy1)
    · exact hmk 5 (by dsimp [tbl]; linear_combination -hX0_eq - hy0)
        (by dsimp [tbl]; linear_combination hy1 - hX1_eq)
        (by dsimp [tbl]; linear_combination -hy0) (by dsimp [tbl]; linear_combination -hy1)
    · exact hmk 7 (by dsimp [tbl]; linear_combination -hX0_eq - hy0)
        (by dsimp [tbl]; linear_combination hy1 - hX1_eq)
        (by dsimp [tbl]; linear_combination -hy0) (by dsimp [tbl]; linear_combination -hy1)

private lemma firstExample_allComplex_dichotomy {X Y : Fin 2 → ℂ}
    (h : IsComplexSystemSolution firstExamplePoints firstExampleK X Y) :
    (∃ m : Fin 16,
        X = embedRealPlane (firstExampleRealSol m).1 ∧
          Y = embedRealPlane (firstExampleRealSol m).2) ∨
      (X, Y) ∈ Set.range firstExampleNonRealSol := by
  by_cases hY1 : Y 1 = 0
  · obtain ⟨i, hX, hY⟩ := firstExample_classify_Y1_eq_zero h hY1
    exact Or.inl ⟨Fin.castAdd 8 i, hX, hY⟩
  · by_cases hY0 : Y 0 = 0
    · obtain ⟨i, hXs, hYs⟩ :=
        firstExample_classify_Y1_eq_zero (isComplexSystemSolution_firstExample_swap h) hY0
      refine Or.inl ⟨Fin.natAdd 8 i, ?_, ?_⟩
      · rw [firstExampleRealSol_natAdd, ← swapComplexPlane_involutive X, hXs,
          firstExampleRealSol_castAdd]
        exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
      · rw [firstExampleRealSol_natAdd, ← swapComplexPlane_involutive Y, hYs,
          firstExampleRealSol_castAdd]
        exact funext (Fin.forall_fin_two.mpr ⟨rfl, rfl⟩)
    · rcases firstExample_Y_trichotomy h with h1 | h0 | hw
      · exact absurd h1 hY1
      · exact absurd h0 hY0
      · exact Or.inr (firstExample_classify_nonReal_branch h hY0 hY1 hw)

/-- Exact classification of real solutions of the unit-square System (*): the real solution set
equals `Set.range firstExampleRealSol`. -/
theorem firstExample_realSolutionSet_eq :
    {XY : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      IsRealSystemSolution firstExamplePoints firstExampleK XY.1 XY.2} =
      Set.range firstExampleRealSol := by
  ext ⟨X, Y⟩
  simp only [Set.mem_ofPred, Set.mem_range]
  constructor
  · intro h
    rcases firstExample_allComplex_dichotomy (isComplexSystemSolution_embedRealPlane_iff.mpr h) with
      ⟨m, hmX, hmY⟩ | ⟨m, hm⟩
    · exact ⟨m, Prod.ext (embedRealPlane_injective hmX.symm) (embedRealPlane_injective hmY.symm)⟩
    · exact absurd ⟨X, Y, hm⟩ (not_exists_embedRealPlane_firstExampleNonRealSol m)
  · rintro ⟨m, hm⟩
    have hsol := isRealSystemSolution_firstExampleRealSol m
    rwa [hm] at hsol

/-- The unit-square System (*) has `16` real solutions. -/
theorem ncard_firstExample_realSolutions :
    {XY : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
      IsRealSystemSolution firstExamplePoints firstExampleK XY.1 XY.2}.ncard = 16 := by
  rw [firstExample_realSolutionSet_eq, Set.ncard_range_of_injective firstExampleRealSol_injective,
    Nat.card_fin]

/-- Exact classification of non-real complex solutions of the unit-square System (*): the set of
complex solutions not lying in the embedded real plane equals `Set.range firstExampleNonRealSol`. -/
theorem firstExample_nonRealSolutionSet_eq :
    {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
      IsComplexSystemSolution firstExamplePoints firstExampleK XY.1 XY.2 ∧
        ¬ ∃ Xr Yr, XY = (embedRealPlane Xr, embedRealPlane Yr)} =
      Set.range firstExampleNonRealSol := by
  ext ⟨X, Y⟩
  simp only [Set.mem_ofPred, Set.mem_range]
  constructor
  · rintro ⟨h, hnot⟩
    rcases firstExample_allComplex_dichotomy h with ⟨m, hmX, hmY⟩ | ⟨m, hm⟩
    · exact absurd ⟨(firstExampleRealSol m).1, (firstExampleRealSol m).2, Prod.ext hmX hmY⟩ hnot
    · exact ⟨m, hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨?_, ?_⟩
    · have hsol := isComplexSystemSolution_firstExampleNonRealSol m
      rwa [hm] at hsol
    · rw [← hm]
      exact not_exists_embedRealPlane_firstExampleNonRealSol m

/-- The unit-square System (*) has `8` non-real complex solutions. -/
theorem ncard_firstExample_nonRealSolutions :
    {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
      IsComplexSystemSolution firstExamplePoints firstExampleK XY.1 XY.2 ∧
        ¬ ∃ Xr Yr, XY = (embedRealPlane Xr, embedRealPlane Yr)}.ncard = 8 := by
  rw [firstExample_nonRealSolutionSet_eq,
    Set.ncard_range_of_injective firstExampleNonRealSol_injective, Nat.card_fin]

/-- The unit-square System (*) has `24` complex solutions in total (`16` embedded real solutions
plus `8` non-real complex solutions). -/
theorem ncard_firstExample_allComplexSolutions :
    {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
      IsComplexSystemSolution firstExamplePoints firstExampleK XY.1 XY.2}.ncard = 24 := by
  let embSol : Fin 16 → (Fin 2 → ℂ) × (Fin 2 → ℂ) :=
    Prod.map embedRealPlane embedRealPlane ∘ firstExampleRealSol
  have hemb_inj : Function.Injective embSol :=
    (embedRealPlane_injective.prodMap embedRealPlane_injective).comp firstExampleRealSol_injective
  have hunion :
      {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
        IsComplexSystemSolution firstExamplePoints firstExampleK XY.1 XY.2} =
        Set.range embSol ∪ Set.range firstExampleNonRealSol := by
    ext ⟨X, Y⟩
    simp only [Set.mem_ofPred, Set.mem_union, Set.mem_range, embSol, Function.comp_apply]
    constructor
    · intro h
      rcases firstExample_allComplex_dichotomy h with ⟨m, hmX, hmY⟩ | ⟨m, hm⟩
      · exact Or.inl ⟨m, Prod.ext hmX.symm hmY.symm⟩
      · exact Or.inr ⟨m, hm⟩
    · rintro (⟨m, hm⟩ | ⟨m, hm⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hm.symm
        exact isComplexSystemSolution_embedRealPlane_iff.mpr
          (isRealSystemSolution_firstExampleRealSol m)
      · have hsol := isComplexSystemSolution_firstExampleNonRealSol m
        rwa [hm] at hsol
  have hdisj : Disjoint (Set.range embSol) (Set.range firstExampleNonRealSol) := by
    rw [Set.disjoint_iff_forall_ne]
    rintro _ ⟨m₁, rfl⟩ _ ⟨m₂, rfl⟩ heq
    exact not_exists_embedRealPlane_firstExampleNonRealSol m₂
      ⟨(firstExampleRealSol m₁).1, (firstExampleRealSol m₁).2, heq.symm⟩
  rw [hunion, Set.ncard_union_eq hdisj (Set.finite_range _) (Set.finite_range _),
    Set.ncard_range_of_injective hemb_inj,
    Set.ncard_range_of_injective firstExampleNonRealSol_injective, Nat.card_fin, Nat.card_fin]

/-! ### Section 6.0.2: Second Example — collinear configuration with infinitely many solutions -/

/-- The four collinear planar points `![(-1, 0), (1, 0), (-2, 0), (2, 0)]` of the second example. -/
def secondExamplePoints : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![-2, 0], WithLp.toLp 2 ![2, 0]]

theorem secondExamplePoints_def :
    secondExamplePoints =
      ![WithLp.toLp 2 ![-1, 0], WithLp.toLp 2 ![1, 0],
        WithLp.toLp 2 ![-2, 0], WithLp.toLp 2 ![2, 0]] := rfl

@[simp, grind =]
theorem secondExamplePoints_zero : secondExamplePoints 0 = WithLp.toLp 2 ![-1, 0] := rfl
@[simp, grind =]
theorem secondExamplePoints_one : secondExamplePoints 1 = WithLp.toLp 2 ![1, 0] := rfl
@[simp, grind =]
theorem secondExamplePoints_two : secondExamplePoints 2 = WithLp.toLp 2 ![-2, 0] := rfl
@[simp, grind =]
theorem secondExamplePoints_three : secondExamplePoints 3 = WithLp.toLp 2 ![2, 0] := rfl

/-- Parameter family `![-2/3, -2/3, 2/3, 2/3]` for the second example. -/
noncomputable def secondExampleK : Fin 4 → ℝ := ![-2 / 3, -2 / 3, 2 / 3, 2 / 3]

theorem secondExampleK_def : secondExampleK = ![-2 / 3, -2 / 3, 2 / 3, 2 / 3] := rfl

@[simp, grind =] theorem secondExampleK_zero : secondExampleK 0 = -2 / 3 := rfl
@[simp, grind =] theorem secondExampleK_one : secondExampleK 1 = -2 / 3 := rfl
@[simp, grind =] theorem secondExampleK_two : secondExampleK 2 = 2 / 3 := rfl
@[simp, grind =] theorem secondExampleK_three : secondExampleK 3 = 2 / 3 := rfl

/-- First point `X* = (0, 1)` of the distinguished complex solution of the second example. -/
def secondExampleXStar : Fin 2 → ℂ := ![0, 1]

theorem secondExampleXStar_def : secondExampleXStar = ![0, 1] := rfl

@[simp, grind =] theorem secondExampleXStar_zero : secondExampleXStar 0 = 0 := rfl
@[simp, grind =] theorem secondExampleXStar_one : secondExampleXStar 1 = 1 := rfl

/-- Second point `Y* = (0, i √(13/7))` of the distinguished complex solution of the second
example. -/
noncomputable def secondExampleYStar : Fin 2 → ℂ := ![0, Complex.I * Real.sqrt (13 / 7)]

theorem secondExampleYStar_def :
    secondExampleYStar = ![0, Complex.I * Real.sqrt (13 / 7)] := rfl

@[simp, grind =] theorem secondExampleYStar_zero : secondExampleYStar 0 = 0 := rfl
@[simp, grind =] theorem secondExampleYStar_one :
    secondExampleYStar 1 = Complex.I * Real.sqrt (13 / 7) := rfl

/-- The four points `secondExamplePoints` are pairwise distinct. -/
theorem secondExample_injective : Function.Injective secondExamplePoints := by
  let xs : Fin 4 → ℤ := ![-1, 1, -2, 2]
  have hxs : Function.Injective xs := by decide
  have hcoord : ∀ i : Fin 4, secondExamplePoints i 0 = (xs i : ℝ) := fun i ↦ by
    fin_cases i <;> simp [xs]
  intro i j hij
  apply hxs
  exact_mod_cast (hcoord i).symm.trans ((congr_arg (fun P ↦ P 0) hij).trans (hcoord j))

/-- All four parameters `secondExampleK i` are non-zero. -/
theorem secondExample_k_ne_zero : ∀ i : Fin 4, secondExampleK i ≠ 0 := fun i ↦ by
  fin_cases i <;> norm_num

/-- The configuration `secondExamplePoints` violates `NoThreeCollinear`, since all four points lie
on the horizontal axis. -/
theorem not_noThreeCollinear_secondExample : ¬ NoThreeCollinear secondExamplePoints := by
  rw [noThreeCollinear_def]
  intro h
  apply h (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)
  rw [collinear_triple_iff_planarDet_eq_zero, planarDet_def]
  simp

/-- The configuration `secondExamplePoints` with `secondExampleK` satisfies
`NoThreeCirclesCommonPoint`, because `secondExampleK 0` and `secondExampleK 1` are negative so
their real configuration circles are empty. -/
theorem noThreeCirclesCommonPoint_secondExample :
    NoThreeCirclesCommonPoint secondExamplePoints secondExampleK := by
  have hc0 : configCircle (secondExamplePoints 0) (secondExampleK 0) = ∅ :=
    configCircle_eq_empty_of_nonpos (by norm_num)
  have hc1 : configCircle (secondExamplePoints 1) (secondExampleK 1) = ∅ :=
    configCircle_eq_empty_of_nonpos (by norm_num)
  rw [noThreeCirclesCommonPoint_def]
  intro i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  have hhit : i₁ = 0 ∨ i₁ = 1 ∨ i₂ = 0 ∨ i₂ = 1 ∨ i₃ = 0 ∨ i₃ = 1 :=
    (show ∀ a b c : Fin 4, a ≠ b → a ≠ c → b ≠ c →
        a = 0 ∨ a = 1 ∨ b = 0 ∨ b = 1 ∨ c = 0 ∨ c = 1 by decide) i₁ i₂ i₃ h₁₂ h₁₃ h₂₃
  rcases hhit with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hc0]; simp
  · rw [hc1]; simp
  · rw [hc0]; simp
  · rw [hc1]; simp
  · rw [hc0]; simp
  · rw [hc1]; simp

/-- Along the vertical axis `X = (0, x)` and `Y = (0, y)` away from the four centers (`x² + 1 ≠ 0`,
`x² + 4 ≠ 0`, `y² + 1 ≠ 0`, `y² + 4 ≠ 0`), System (*) for `secondExamplePoints` and
`secondExampleK` reduces to the single algebraic curve `2 x² y² + 5 (x² + y²) + 8 = 0`. -/
theorem isComplexSystemSolution_secondExample_vertical_iff {x y : ℂ}
    (hx1 : x ^ 2 + 1 ≠ 0) (hx4 : x ^ 2 + 4 ≠ 0)
    (hy1 : y ^ 2 + 1 ≠ 0) (hy4 : y ^ 2 + 4 ≠ 0) :
    IsComplexSystemSolution secondExamplePoints secondExampleK ![0, x] ![0, y] ↔
      2 * x ^ 2 * y ^ 2 + 5 * (x ^ 2 + y ^ 2) + 8 = 0 := by
  have hd0 : ∀ z : ℂ, complexDistSq ![0, z] (embedRealPlane (secondExamplePoints 0)) =
      z ^ 2 + 1 := fun z ↦ by rw [complexDistSq_def]; simp; ring
  have hd1 : ∀ z : ℂ, complexDistSq ![0, z] (embedRealPlane (secondExamplePoints 1)) =
      z ^ 2 + 1 := fun z ↦ by rw [complexDistSq_def]; simp; ring
  have hd2 : ∀ z : ℂ, complexDistSq ![0, z] (embedRealPlane (secondExamplePoints 2)) =
      z ^ 2 + 4 := fun z ↦ by rw [complexDistSq_def]; simp; ring
  have hd3 : ∀ z : ℂ, complexDistSq ![0, z] (embedRealPlane (secondExamplePoints 3)) =
      z ^ 2 + 4 := fun z ↦ by rw [complexDistSq_def]; simp; ring
  have heq1 : (1 / (x ^ 2 + 1) + 1 / (y ^ 2 + 1) = ((-2 / 3 : ℝ) : ℂ)) ↔
      2 * x ^ 2 * y ^ 2 + 5 * (x ^ 2 + y ^ 2) + 8 = 0 := by
    rw [show ((-2 / 3 : ℝ) : ℂ) = (-2 : ℂ) / 3 by norm_num,
      div_add_div _ _ hx1 hy1, div_eq_div_iff (mul_ne_zero hx1 hy1) (by norm_num : (3 : ℂ) ≠ 0)]
    exact ⟨fun h ↦ by linear_combination h, fun h ↦ by linear_combination h⟩
  have heq4 : (1 / (x ^ 2 + 4) + 1 / (y ^ 2 + 4) = ((2 / 3 : ℝ) : ℂ)) ↔
      2 * x ^ 2 * y ^ 2 + 5 * (x ^ 2 + y ^ 2) + 8 = 0 := by
    push_cast
    rw [div_add_div _ _ hx4 hy4, div_eq_div_iff (mul_ne_zero hx4 hy4) (by norm_num : (3 : ℂ) ≠ 0)]
    exact ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  rw [isComplexSystemSolution_iff]
  constructor
  · intro h
    have h0 := (h 0).2.2
    rw [hd0, hd0, secondExampleK_zero] at h0
    exact heq1.mp h0
  · intro hcurve i
    rcases (by decide : ∀ j : Fin 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3) i with rfl | rfl | rfl | rfl
    · rw [hd0, hd0, secondExampleK_zero]; exact ⟨hx1, hy1, heq1.mpr hcurve⟩
    · rw [hd1, hd1, secondExampleK_one]; exact ⟨hx1, hy1, heq1.mpr hcurve⟩
    · rw [hd2, hd2, secondExampleK_two]; exact ⟨hx4, hy4, heq4.mpr hcurve⟩
    · rw [hd3, hd3, secondExampleK_three]; exact ⟨hx4, hy4, heq4.mpr hcurve⟩

/-- The distinguished pair `(secondExampleXStar, secondExampleYStar)` is a complex solution of the
second example. -/
theorem isComplexSystemSolution_secondExample_star :
    IsComplexSystemSolution secondExamplePoints secondExampleK
      secondExampleXStar secondExampleYStar := by
  rw [secondExampleXStar_def, secondExampleYStar_def]
  have hy2 : (Complex.I * (Real.sqrt (13 / 7) : ℂ)) ^ 2 = -(13 / 7 : ℂ) := by
    rw [mul_pow, Complex.I_sq, ofReal_sqrt_sq (by positivity)]; norm_num
  rw [isComplexSystemSolution_secondExample_vertical_iff]
  · rw [hy2]; norm_num
  · norm_num
  · norm_num
  · rw [hy2]; norm_num
  · rw [hy2]; norm_num

/-- System (*) for `secondExamplePoints` and `secondExampleK` has infinitely many complex
solutions. -/
theorem infinite_secondExample_solutions :
    {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
      IsComplexSystemSolution secondExamplePoints secondExampleK XY.1 XY.2}.Infinite := by
  let fam : ℕ → (Fin 2 → ℂ) × (Fin 2 → ℂ) := fun n ↦
    let r : ℝ := (n : ℝ) + 1
    (![0, (r : ℂ)], ![0, Complex.I * (Real.sqrt ((5 * r ^ 2 + 8) / (2 * r ^ 2 + 5)) : ℂ)])
  have hinj : Function.Injective fam := by
    intro m n h
    have hr : (m : ℝ) + 1 = (n : ℝ) + 1 := Complex.ofReal_injective
      (congr_arg (fun Z : (Fin 2 → ℂ) × (Fin 2 → ℂ) ↦ Z.1 1) h)
    exact Nat.cast_injective (R := ℝ) (by linarith)
  refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
  change IsComplexSystemSolution secondExamplePoints secondExampleK
    ![0, (((n : ℝ) + 1 : ℝ) : ℂ)]
    ![0, Complex.I *
      (Real.sqrt ((5 * ((n : ℝ) + 1) ^ 2 + 8) / (2 * ((n : ℝ) + 1) ^ 2 + 5)) : ℂ)]
  let r : ℝ := (n : ℝ) + 1
  let s : ℝ := (5 * r ^ 2 + 8) / (2 * r ^ 2 + 5)
  have hden_pos : 0 < 2 * r ^ 2 + 5 := by positivity
  have hy2 : (Complex.I * (Real.sqrt s : ℂ)) ^ 2 = -(s : ℂ) := by
    rw [mul_pow, Complex.I_sq, ofReal_sqrt_sq (by positivity)]; ring
  have hs1 : -(s : ℂ) + 1 ≠ 0 := by
    have hlt : 1 < s := (lt_div_iff₀ hden_pos).mpr (by nlinarith)
    have hne : -s + 1 ≠ 0 := by linarith
    exact_mod_cast hne
  have hs4 : -(s : ℂ) + 4 ≠ 0 := by
    have hlt : s < 4 := (div_lt_iff₀ hden_pos).mpr (by nlinarith)
    have hne : -s + 4 ≠ 0 := by linarith
    exact_mod_cast hne
  change IsComplexSystemSolution secondExamplePoints secondExampleK
    ![0, (r : ℂ)] ![0, Complex.I * (Real.sqrt s : ℂ)]
  rw [isComplexSystemSolution_secondExample_vertical_iff]
  · rw [hy2]
    have hrel : 2 * r ^ 2 * (-s) + 5 * (r ^ 2 + (-s)) + 8 = 0 := by
      dsimp [s]; field_simp [hden_pos.ne']; ring
    exact_mod_cast hrel
  · exact_mod_cast (by positivity : r ^ 2 + 1 ≠ 0)
  · exact_mod_cast (by positivity : r ^ 2 + 4 ≠ 0)
  · rwa [hy2]
  · rwa [hy2]

/-! ### Condition $(ii)$ sharpness and Section 5.1 isotropic-line curve witness -/

/-- Constant parameter family `k_T = 1 / 2`, for which all four unit-square circles have squared
radius `2` and intersect at the origin `(0, 0)`. -/
noncomputable def unitSquareHalfK : Fin 4 → ℝ := fun _ ↦ 1 / 2

theorem unitSquareHalfK_def : unitSquareHalfK = fun _ ↦ (1 / 2 : ℝ) := rfl

@[simp, grind =] theorem unitSquareHalfK_apply (i : Fin 4) : unitSquareHalfK i = 1 / 2 := rfl

/-- Two-variable linear polynomial `X₁ - i X₀ ∈ ℂ[X₀, X₁]` cutting out the isotropic line
`Y₁ = i Y₀`. -/
noncomputable def isotropicLinePoly : MvPolynomial (Fin 2) ℂ :=
  MvPolynomial.X 1 - MvPolynomial.C Complex.I * MvPolynomial.X 0

theorem isotropicLinePoly_def :
    isotropicLinePoly = MvPolynomial.X 1 - MvPolynomial.C Complex.I * MvPolynomial.X 0 := rfl

@[simp, grind =]
theorem eval_isotropicLinePoly (Y : Fin 2 → ℂ) :
    MvPolynomial.eval Y isotropicLinePoly = Y 1 - Complex.I * Y 0 := by
  simp [isotropicLinePoly_def]

/-- All four parameters `unitSquareHalfK i = 1 / 2` are non-zero. -/
theorem unitSquareHalfK_ne_zero : ∀ i : Fin 4, unitSquareHalfK i ≠ 0 := fun _ ↦ by norm_num

/-- For `firstExamplePoints` and `unitSquareHalfK`, `NoThreeCirclesCommonPoint` fails because the
origin `0` lies on all four configuration circles. -/
theorem not_noThreeCirclesCommonPoint_unitSquareHalfK :
    ¬ NoThreeCirclesCommonPoint firstExamplePoints unitSquareHalfK := by
  have hmem : ∀ i : Fin 4, (0 : EuclideanSpace ℝ (Fin 2)) ∈
      configCircle (firstExamplePoints i) (unitSquareHalfK i) := fun i ↦ by
    rw [mem_configCircle_iff, unitSquareHalfK_apply, zero_sub, norm_neg,
      firstExamplePoints_norm_sq]
    norm_num
  intro h
  exact h.not_mem_three (i₁ := 0) (i₂ := 1) (i₃ := 2)
    (by decide) (by decide) (by decide) (hmem 0) (hmem 1) (hmem 2)

/-- The linear polynomial `isotropicLinePoly = X₁ - i X₀` is irreducible in `ℂ[X₀, X₁]`. -/
theorem irreducible_isotropicLinePoly : Irreducible isotropicLinePoly := by
  have hne : isotropicLinePoly ≠ 0 := fun h0 ↦ by
    have hev := congr_arg (MvPolynomial.eval ![0, 1]) h0
    simp at hev
  have hdeg_le : isotropicLinePoly.totalDegree ≤ 1 := by
    rw [isotropicLinePoly_def]
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_X]
    · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  have hdeg_ne_zero : isotropicLinePoly.totalDegree ≠ 0 := fun h0 ↦ by
    rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at h0
    have hev0 := congr_arg (MvPolynomial.eval (0 : Fin 2 → ℂ)) h0
    have hev1 := congr_arg (MvPolynomial.eval ![0, 1]) h0
    simp only [eval_isotropicLinePoly, MvPolynomial.eval_C, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero] at hev0 hev1
    exact one_ne_zero (hev1.trans hev0.symm)
  have hdeg : isotropicLinePoly.totalDegree = 1 := by omega
  rw [irreducible_iff]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hu0 : IsUnit (MvPolynomial.eval (0 : Fin 2 → ℂ) isotropicLinePoly) :=
      hu.map (MvPolynomial.eval (0 : Fin 2 → ℂ))
    rw [eval_isotropicLinePoly] at hu0
    simp at hu0
  · have ha : a ≠ 0 := fun h0 ↦ hne (by rw [hab, h0, zero_mul])
    have hb : b ≠ 0 := fun h0 ↦ hne (by rw [hab, h0, mul_zero])
    have hsum : a.totalDegree + b.totalDegree = 1 := by
      rw [← MvPolynomial.totalDegree_mul_of_isDomain ha hb, ← hab, hdeg]
    rcases (by omega : a.totalDegree = 0 ∨ b.totalDegree = 0) with hda | hdb
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hda
      have hc : a.coeff 0 ≠ 0 := fun hc0 ↦ ha (by rw [hda, hc0, map_zero])
      rw [hda]; exact Or.inl ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)
    · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at hdb
      have hc : b.coeff 0 ≠ 0 := fun hc0 ↦ hb (by rw [hdb, hc0, map_zero])
      rw [hdb]; exact Or.inr ((isUnit_iff_ne_zero.mpr hc).map MvPolynomial.C)

private lemma unitSquareHalfK_isotropic_step {t s₀ s₁ : ℂ}
    (ht : t ≠ 0) (hs₀ : s₀ ^ 2 = 1) (hs₁ : s₁ ^ 2 = 1)
    (hu : 1 - t * (s₀ + Complex.I * s₁) ≠ 0) :
    ((1 / (2 * t) - s₀) ^ 2 + (-Complex.I / (2 * t) - s₁) ^ 2) ≠ 0 ∧
      ((t - s₀) ^ 2 + (Complex.I * t - s₁) ^ 2) ≠ 0 ∧
      1 / ((1 / (2 * t) - s₀) ^ 2 + (-Complex.I / (2 * t) - s₁) ^ 2) +
        1 / ((t - s₀) ^ 2 + (Complex.I * t - s₁) ^ 2) = (1 / 2 : ℂ) := by
  have hIs1 : Complex.I ^ 2 * s₁ ^ 2 = -1 := by rw [Complex.I_sq, hs₁]; ring
  have hIt : (Complex.I * t) ^ 2 = -t ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  have hv : s₀ - Complex.I * s₁ ≠ 0 := fun h0 ↦ by
    have hprod : (s₀ - Complex.I * s₁) * (s₀ + Complex.I * s₁) = 2 := by
      linear_combination hs₀ - hIs1
    rw [h0, zero_mul] at hprod
    exact (by norm_num : (2 : ℂ) ≠ 0) hprod.symm
  have hdY : (t - s₀) ^ 2 + (Complex.I * t - s₁) ^ 2 = 2 * (1 - t * (s₀ + Complex.I * s₁)) := by
    linear_combination hIt + hs₀ + hs₁
  have hdX : (1 / (2 * t) - s₀) ^ 2 + (-Complex.I / (2 * t) - s₁) ^ 2 =
      -(s₀ - Complex.I * s₁) * (1 - t * (s₀ + Complex.I * s₁)) / t := by
    have h2t : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht
    field_simp [ht, h2t]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination hI2 + 4 * t ^ 2 * hs₁ + 4 * t ^ 2 * hIs1
  rw [hdX, hdY]
  refine ⟨div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hv) hu) ht, mul_ne_zero two_ne_zero hu, ?_⟩
  field_simp [ht, hu, hv]
  linear_combination t * (hs₀ - hIs1)

/-- Along the irreducible isotropic line `isotropicLinePoly = 0`, there are infinitely many points
`Y : Fin 2 → ℂ` extending to complex solutions `(X, Y)` of System (*) for the non-collinear
unit-square centers `firstExamplePoints` and parameters `unitSquareHalfK`. -/
theorem infinite_unitSquareHalfK_on_isotropicLine :
    {Y : Fin 2 → ℂ |
      MvPolynomial.eval Y isotropicLinePoly = 0 ∧
        ∃ X, IsComplexSystemSolution firstExamplePoints unitSquareHalfK X Y}.Infinite := by
  let Yfam : ℕ → Fin 2 → ℂ := fun n ↦ ![((n : ℂ) + 2), Complex.I * ((n : ℂ) + 2)]
  have hinj : Function.Injective Yfam := fun m n h ↦
    Nat.cast_injective (add_right_cancel (congr_arg (fun Y : Fin 2 → ℂ ↦ Y 0) h))
  refine Set.infinite_of_injective_forall_mem hinj fun n ↦ ?_
  simp only [Set.mem_ofPred, eval_isotropicLinePoly, Yfam, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_self, true_and]
  let t : ℂ := (n : ℂ) + 2
  have ht_re : t.re = (n : ℝ) + 2 := by simp [t]
  have ht_im : t.im = 0 := by simp [t]
  have ht_ne : t ≠ 0 := fun h0 ↦ by
    have := congr_arg Complex.re h0; rw [ht_re, Complex.zero_re] at this; linarith
  refine ⟨![1 / (2 * t), -Complex.I / (2 * t)], isComplexSystemSolution_iff.mpr fun j ↦ ?_⟩
  have hu_ne : 1 - t * ((firstExamplePoints j 0 : ℂ) +
      Complex.I * (firstExamplePoints j 1 : ℂ)) ≠ 0 := fun h0 ↦ by
    have him := congr_arg Complex.im h0
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, ht_re, ht_im,
      Complex.zero_im] at him
    have hs1_sq := firstExamplePoints_coord_sq j 1
    have hs1_zero : firstExamplePoints j 1 = 0 := by nlinarith
    rw [hs1_zero] at hs1_sq; norm_num at hs1_sq
  rw [complexDistSq_def, complexDistSq_def, embedRealPlane_apply, embedRealPlane_apply,
    unitSquareHalfK_apply]
  push_cast
  simpa using unitSquareHalfK_isotropic_step ht_ne
    (firstExamplePoints_coord_sq_complex j 0) (firstExamplePoints_coord_sq_complex j 1) hu_ne

/-- System (*) for `firstExamplePoints` and `unitSquareHalfK` has infinitely many complex
solutions, showing that `NoThreeCirclesCommonPoint` cannot be omitted when `NoThreeCollinear`
holds. -/
theorem infinite_unitSquareHalfK_solutions :
    {XY : (Fin 2 → ℂ) × (Fin 2 → ℂ) |
      IsComplexSystemSolution firstExamplePoints unitSquareHalfK XY.1 XY.2}.Infinite := by
  intro hfin
  apply infinite_unitSquareHalfK_on_isotropicLine
  refine (hfin.image Prod.snd).subset ?_
  rintro Y ⟨_, X, hXY⟩
  exact ⟨(X, Y), hXY, rfl⟩

end Papers.arxiv_2506_14773
