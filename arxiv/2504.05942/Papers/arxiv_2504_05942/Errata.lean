module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaas Willems, Axel Klar, Giovanni Samaey,
   "Higher-Order Meshless Schemes for Hyperbolic Equations", arXiv:2504.05942,
   https://arxiv.org/abs/2504.05942, DOI: https://doi.org/10.1007/s10915-025-03124-4. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_05942.FirstOrder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formula Discrepancy Witnesses and Amended Identities

This module formalizes concrete counterexamples and repaired identities for three typographical
errors in `main.tex` (`arXiv:2504.05942`):

1. **Tangential midpoint flux in 2D Chandrashekar scheme (`main.tex:263`, eq. `(16)`, `eq:sFlux`)**:
   the printed numerical diffusion term omits the factor `(u_j - u_i)`, violating constant-state
   consistency; multiplying by `(u_j - u_i)` (`tangentMidpointFlux`) restores constant-state
   consistency and yields eq. `(17)` (`main.tex:266`).
2. **Cross-moment weight index in 2D MLS closed-form weights (`main.tex:96-97`, eqs. `(7)`–`(8)`,
   `eq:2Dalfaij`–`eq:2Dbetaij`)**: writing `w_{ij}` inside `\sum_{k \in \mathcal{C}_i}` instead
   of `w_{ik}` breaks cross-moment annihilation, affine reproduction, and the normal equations
   (`main.tex:85-92`) on a non-collinear two-neighbour stencil with unequal weights.
3. **Left-hand side subscript in 2D MUSCL neighbor reconstruction (`main.tex:333`, eq. `(39)`,
   `eq:2DMUSCLmidpointRec2`)**: eq. `(39)` prints `\bar{u}_{ij}` instead of `\bar{u}_{ji}` on its
   left-hand side despite expanding around the neighbour `j`.

## Main declarations

* `printedTangentMidpointFlux`, `erratum_eq17_sFlux_constant_state`,
  `erratum_eq17_sFlux_nonvanishing_const_divergence`.
* `printedMls2DSxy`, `printedMls2DAlpha`, `printedMls2DBeta`, `printedMls2DDerivX`,
  `printedMls2DDerivY`, `erratum_eq7_eq8_weight_index`, `erratum_eq7_alpha_dy_nonzero`.
* `muscl2DMidpointCenter`, `muscl2DMidpointNeighbor`, `muscl2DMidpointNeighbor_eq_center_swap`,
  `erratum_eq36_2d_muscl_rhs_label`, `muscl2DMidpoint_quadratic_exact`.

## Source correspondence

`main.tex` (`arXiv:2504.05942`):
* `main.tex:263` (`eq:sFlux`, eq. `(16)`) and `main.tex:266` (eq. `(17)`).
* `main.tex:96-97` (`eq:2Dalfaij`, `eq:2Dbetaij`, eqs. `(7)`–`(8)`) and `main.tex:85-92`.
* `main.tex:331-334` (`eq:2DMUSCLmidpointRec1`, `eq:2DMUSCLmidpointRec2`, eqs. `(38)`–`(39)`).
-/

@[expose] public section

namespace Papers.arxiv_2504_05942

/-! ### 1. Discrepancy in Tangential Midpoint Flux (`main.tex:263`, eq. `(16)`, `eq:sFlux`) -/

section ErratumEq17

/-- Printed tangential midpoint flux `(a · s) (u_i + u_j)/2 - sign(\bar{β}_{ij}) |a · s|/2`
from `main.tex:263` (`eq:sFlux`), omitting the `(u_j - u_i)` factor. -/
noncomputable def printedTangentMidpointFlux (as rbeta ui uj : ℝ) : ℝ :=
  as * ((ui + uj) / 2) - Real.sign rbeta * (|as| / 2)

/-- Definitional formula for `printedTangentMidpointFlux`. -/
theorem printedTangentMidpointFlux_def (as rbeta ui uj : ℝ) :
    printedTangentMidpointFlux as rbeta ui uj =
      as * ((ui + uj) / 2) - Real.sign rbeta * (|as| / 2) := rfl

/-- **Counterexample & repair for `eq:sFlux` (`main.tex:263`, eq. `(16)`)**: on the constant state
`u_i = u_j = 1` with `a · s = 1` and `\bar{β}_{ij} = 1`, the printed formula gives `1/2 ≠ 1`,
failing constant-state consistency `(a · s) u_{ij} = (a · s) u`, whereas `tangentMidpointFlux`
gives `1`. -/
theorem erratum_eq17_sFlux_constant_state :
    printedTangentMidpointFlux 1 1 1 1 = 1 / 2 ∧
      printedTangentMidpointFlux 1 1 1 1 ≠ 1 * 1 ∧
      tangentMidpointFlux 1 1 1 1 = 1 * 1 := by
  have hp : printedTangentMidpointFlux 1 1 1 1 = 1 / 2 := by
    rw [printedTangentMidpointFlux_def, Real.sign_of_pos zero_lt_one, abs_of_pos zero_lt_one]
    norm_num
  have hr : tangentMidpointFlux 1 1 1 1 = 1 * 1 :=
    tangentMidpointFlux_const 1 1 1
  refine ⟨hp, ?_, hr⟩
  rw [hp]
  norm_num

/-- **Divergence discrepancy on a constant state (`main.tex:260-266`)**: on a 1-neighbour stencil
with `θ = 0`, `(a_x, a_y) = (0, 1)`, `(α, β) = (0, 1)`, and constant `u ≡ 1`, the semi-discrete
scheme `chandrashekar2DRhs` (eq. `(17)`, `main.tex:266`) vanishes (`0`), whereas inserting
`printedTangentMidpointFlux` into the rotated divergence (eq. `(14)`, `main.tex:260`) yields
`1 ≠ 0`. -/
theorem erratum_eq17_sFlux_nonvanishing_const_divergence :
    let C : Finset (Fin 1) := {0}
    let α : Fin 1 → ℝ := fun _ ↦ 0
    let β : Fin 1 → ℝ := fun _ ↦ 1
    let θ : Fin 1 → ℝ := fun _ ↦ 0
    let u : Fin 1 → ℝ := fun _ ↦ 1
    chandrashekar2DRhs 0 1 α β θ u C 0 = 0 ∧
      -2 * ∑ j ∈ C,
        (rotAlpha (α j) (β j) (θ j) *
            (normalMidpointFlux (rotatedVelNormal 0 1 (θ j)) (u 0) (u j) -
              rotatedVelNormal 0 1 (θ j) * u 0) +
          rotBeta (α j) (β j) (θ j) *
            (printedTangentMidpointFlux (rotatedVelTangent 0 1 (θ j))
              (rotBeta (α j) (β j) (θ j)) (u 0) (u j) -
              rotatedVelTangent 0 1 (θ j) * u 0)) = 1 := by
  refine ⟨chandrashekar2DRhs_const 0 1 1 _ _ _ _ _, ?_⟩
  simp only [Finset.sum_singleton, rotAlpha_def, rotBeta_def, rotatedVelNormal_def,
    rotatedVelTangent_def, normalMidpointFlux_def, printedTangentMidpointFlux_def,
    Real.cos_zero, Real.sin_zero]
  have hval : (-(0 : ℝ) * 0 + 1 * 1) = 1 := by norm_num
  rw [hval, Real.sign_of_pos zero_lt_one, abs_of_pos zero_lt_one]
  norm_num

end ErratumEq17

/-! ### 2. Discrepancy in 2D MLS Cross-Moment Weight Index (`main.tex:96-97`, eqs. `(7)`–`(8)`) -/

section ErratumEq7Eq8

variable {ι : Type*}

/-- Printed cross-moment sum `\sum_{k \in \mathcal{C}_i} w_{ij} \Delta y_{ik} \Delta x_{ik}`
from `main.tex:96-97` (`eq:2Dalfaij`–`eq:2Dbetaij`), where the outer weight `w_{ij}` appears
inside the sum over `k`. -/
def printedMls2DSxy (x y w : ι → ℝ) (C : Finset ι) (i j : ι) : ℝ :=
  ∑ k ∈ C, w j * (y k - y i) * (x k - x i)

/-- Definitional formula for `printedMls2DSxy`. -/
theorem printedMls2DSxy_def (x y w : ι → ℝ) (C : Finset ι) (i j : ι) :
    printedMls2DSxy x y w C i j = ∑ k ∈ C, w j * (y k - y i) * (x k - x i) := rfl

/-- Printed 2D MLS `x`-derivative coefficient `α_{ij}` from `eq:2Dalfaij` (`main.tex:96`). -/
noncomputable def printedMls2DAlpha (x y w : ι → ℝ) (C : Finset ι) (i j : ι) : ℝ :=
  (mls2DSyy y w C i * (w j * (x j - x i)) -
      printedMls2DSxy x y w C i j * (w j * (y j - y i))) /
    mls2DDet x y w C i

/-- Definitional formula for `printedMls2DAlpha`. -/
theorem printedMls2DAlpha_def (x y w : ι → ℝ) (C : Finset ι) (i j : ι) :
    printedMls2DAlpha x y w C i j =
      (mls2DSyy y w C i * (w j * (x j - x i)) -
          printedMls2DSxy x y w C i j * (w j * (y j - y i))) /
        mls2DDet x y w C i := rfl

/-- Printed 2D MLS `y`-derivative coefficient `β_{ij}` from `eq:2Dbetaij` (`main.tex:97`). -/
noncomputable def printedMls2DBeta (x y w : ι → ℝ) (C : Finset ι) (i j : ι) : ℝ :=
  (mls2DSxx x w C i * (w j * (y j - y i)) -
      printedMls2DSxy x y w C i j * (w j * (x j - x i))) /
    mls2DDet x y w C i

/-- Definitional formula for `printedMls2DBeta`. -/
theorem printedMls2DBeta_def (x y w : ι → ℝ) (C : Finset ι) (i j : ι) :
    printedMls2DBeta x y w C i j =
      (mls2DSxx x w C i * (w j * (y j - y i)) -
          printedMls2DSxy x y w C i j * (w j * (x j - x i))) /
        mls2DDet x y w C i := rfl

/-- Printed 2D MLS `x`-derivative approximation built from `printedMls2DAlpha`. -/
noncomputable def printedMls2DDerivX (x y w u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ C, printedMls2DAlpha x y w C i j * (u j - u i)

/-- Printed 2D MLS `y`-derivative approximation built from `printedMls2DBeta`. -/
noncomputable def printedMls2DDerivY (x y w u : ι → ℝ) (C : Finset ι) (i : ι) : ℝ :=
  ∑ j ∈ C, printedMls2DBeta x y w C i j * (u j - u i)

/-- Counterexample stencil `x`-coordinates on `Fin 3`: `x₀ = 1`, `x₁ = 1`, `x₂ = 0`. -/
def errataStencilX : Fin 3 → ℝ := ![1, 1, 0]

/-- Counterexample stencil `y`-coordinates on `Fin 3`: `y₀ = 0`, `y₁ = 1`, `y₂ = 0`. -/
def errataStencilY : Fin 3 → ℝ := ![0, 1, 0]

/-- Counterexample stencil weights on `Fin 3`: `w₀ = 1`, `w₁ = 2`, `w₂ = 1`. -/
def errataStencilW : Fin 3 → ℝ := ![1, 2, 1]

/-- Evaluation of the 2D MLS moments and determinant on the counterexample stencil
`C = {0, 1}` around center `i = 2`. -/
theorem errataStencil_moments :
    let C : Finset (Fin 3) := {0, 1}
    mls2DSxx errataStencilX errataStencilW C 2 = 3 ∧
      mls2DSyy errataStencilY errataStencilW C 2 = 2 ∧
      mls2DSxy errataStencilX errataStencilY errataStencilW C 2 = 2 ∧
      mls2DDet errataStencilX errataStencilY errataStencilW C 2 = 2 := by
  have hnotmem : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  have hsxx : mls2DSxx errataStencilX errataStencilW {0, 1} 2 = 3 := by
    change ∑ k ∈ ({0, 1} : Finset (Fin 3)),
      errataStencilW k * (errataStencilX k - errataStencilX 2) ^ 2 = 3
    simp [Finset.sum_insert hnotmem, errataStencilX, errataStencilW]
    norm_num
  have hsyy : mls2DSyy errataStencilY errataStencilW {0, 1} 2 = 2 := by
    change ∑ k ∈ ({0, 1} : Finset (Fin 3)),
      errataStencilW k * (errataStencilY k - errataStencilY 2) ^ 2 = 2
    simp [Finset.sum_insert hnotmem, errataStencilY, errataStencilW]
  have hsxy : mls2DSxy errataStencilX errataStencilY errataStencilW {0, 1} 2 = 2 := by
    change ∑ k ∈ ({0, 1} : Finset (Fin 3)),
      errataStencilW k * (errataStencilX k - errataStencilX 2) *
        (errataStencilY k - errataStencilY 2) = 2
    simp [Finset.sum_insert hnotmem, errataStencilX, errataStencilY, errataStencilW]
  refine ⟨hsxx, hsyy, hsxy, ?_⟩
  rw [mls2DDet_def, hsxx, hsyy, hsxy]
  norm_num

/-- **Counterexample & repair for `eq:2Dalfaij`–`eq:2Dbetaij` (`main.tex:96-97`)**: on the
non-collinear stencil `C = {0, 1}` with `(x₂, y₂) = (0, 0)`, `(x₀, y₀) = (1, 0)`,
`(x₁, y₁) = (1, 1)`, and positive weights `w₀ = 1`, `w₁ = 2` (`mls2DDet = 2 > 0`):
1. `∑ j ∈ C, printedMls2DBeta ... * (x j - x 2) = 1 / 2 ≠ 0` (violating cross-moment annihilation),
2. On the linear function `u(x, y) = x`, `printedMls2DDerivY` gives `1 / 2 ≠ 0` and violates the
   second normal equation (`3 ≠ 2`),
3. The consistent weights `mls2DAlpha` and `mls2DBeta` satisfy cross-moment annihilation (`= 0`),
   exact linear derivative reproduction `(1, 0)`, and the normal equations (`main.tex:85-92`). -/
theorem erratum_eq7_eq8_weight_index :
    let C : Finset (Fin 3) := {0, 1}
    let u : Fin 3 → ℝ := fun k ↦ errataStencilX k
    (∑ j ∈ C,
        printedMls2DBeta errataStencilX errataStencilY errataStencilW C 2 j *
          (errataStencilX j - errataStencilX 2)) = 1 / 2 ∧
      (∑ j ∈ C,
        printedMls2DBeta errataStencilX errataStencilY errataStencilW C 2 j *
          (errataStencilX j - errataStencilX 2)) ≠ 0 ∧
      printedMls2DDerivY errataStencilX errataStencilY errataStencilW u C 2 = 1 / 2 ∧
      mls2DSxy errataStencilX errataStencilY errataStencilW C 2 *
          printedMls2DDerivX errataStencilX errataStencilY errataStencilW u C 2 +
        mls2DSyy errataStencilY errataStencilW C 2 *
          printedMls2DDerivY errataStencilX errataStencilY errataStencilW u C 2 ≠
        ∑ j ∈ C,
          errataStencilW j * (errataStencilY j - errataStencilY 2) * (u j - u 2) ∧
      (∑ j ∈ C,
        mls2DBeta errataStencilX errataStencilY errataStencilW C 2 j *
          (errataStencilX j - errataStencilX 2)) = 0 ∧
      mls2DDerivY errataStencilX errataStencilY errataStencilW u C 2 = 0 := by
  have hnotmem : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  obtain ⟨hsxx, hsyy, hsxy, hdet⟩ := errataStencil_moments
  have hdet_ne : mls2DDet errataStencilX errataStencilY errataStencilW {0, 1} 2 ≠ 0 := by
    rw [hdet]; norm_num
  have hbeta_dx :
      (∑ j ∈ ({0, 1} : Finset (Fin 3)),
        printedMls2DBeta errataStencilX errataStencilY errataStencilW {0, 1} 2 j *
          (errataStencilX j - errataStencilX 2)) = 1 / 2 := by
    simp only [Finset.sum_insert hnotmem, Finset.sum_singleton, printedMls2DBeta_def,
      printedMls2DSxy_def, hsxx, hdet]
    simp [errataStencilX, errataStencilY, errataStencilW]
    norm_num
  have hderivY_eq :
      printedMls2DDerivY errataStencilX errataStencilY errataStencilW
        (fun k ↦ errataStencilX k) {0, 1} 2 = 1 / 2 := by
    simp only [printedMls2DDerivY, Finset.sum_insert hnotmem, Finset.sum_singleton,
      printedMls2DBeta_def, printedMls2DSxy_def, hsxx, hdet]
    simp [errataStencilX, errataStencilY, errataStencilW]
    norm_num
  have hderivX_eq :
      printedMls2DDerivX errataStencilX errataStencilY errataStencilW
        (fun k ↦ errataStencilX k) {0, 1} 2 = 1 := by
    simp only [printedMls2DDerivX, Finset.sum_insert hnotmem, Finset.sum_singleton,
      printedMls2DAlpha_def, printedMls2DSxy_def, hsyy, hdet]
    simp [errataStencilX, errataStencilY, errataStencilW]
  have hrhs_eq :
      (∑ j ∈ ({0, 1} : Finset (Fin 3)),
        errataStencilW j * (errataStencilY j - errataStencilY 2) *
          (errataStencilX j - errataStencilX 2)) = 2 := by
    simp only [Finset.sum_insert hnotmem, Finset.sum_singleton]
    simp [errataStencilX, errataStencilY, errataStencilW]
  have hrep_y :
      mls2DDerivY errataStencilX errataStencilY errataStencilW
        (fun k ↦ errataStencilX k) {0, 1} 2 = 0 := by
    have haff := (mls2DDeriv_affine (x := errataStencilX) (y := errataStencilY)
      (w := errataStencilW) (C := {0, 1}) (i := 2) hdet_ne 0 1 0).2
    convert haff using 2 with k
    ring
  refine ⟨hbeta_dx, ?_, hderivY_eq, ?_,
    sum_mls2DBeta_mul_dx errataStencilX errataStencilY errataStencilW {0, 1} 2, hrep_y⟩
  · rw [hbeta_dx]; norm_num
  · rw [hsxy, hsyy, hderivX_eq, hderivY_eq, hrhs_eq]
    norm_num

/-- Transposed counterexample showing `∑ j ∈ C, printedMls2DAlpha ... * (y j - y i) = 1 / 2 ≠ 0`
when the stencil nodes are `(0, 1)` and `(1, 1)` with weights `w₀ = 1`, `w₁ = 2`. -/
theorem erratum_eq7_alpha_dy_nonzero :
    let C : Finset (Fin 3) := {0, 1}
    (∑ j ∈ C,
        printedMls2DAlpha errataStencilY errataStencilX errataStencilW C 2 j *
          (errataStencilX j - errataStencilX 2)) = 1 / 2 ∧
      (∑ j ∈ C,
        printedMls2DAlpha errataStencilY errataStencilX errataStencilW C 2 j *
          (errataStencilX j - errataStencilX 2)) ≠ 0 ∧
      (∑ j ∈ C,
        mls2DAlpha errataStencilY errataStencilX errataStencilW C 2 j *
          (errataStencilX j - errataStencilX 2)) = 0 := by
  have hnotmem : (0 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  obtain ⟨hsxx, hsyy, _, _⟩ := errataStencil_moments
  have hsxx_t : mls2DSxx errataStencilY errataStencilW {0, 1} 2 = 2 := hsyy
  have hsyy_t : mls2DSyy errataStencilX errataStencilW {0, 1} 2 = 3 := hsxx
  have hsxy_symm : mls2DSxy errataStencilY errataStencilX errataStencilW {0, 1} 2 = 2 := by
    change ∑ k ∈ ({0, 1} : Finset (Fin 3)),
      errataStencilW k * (errataStencilY k - errataStencilY 2) *
        (errataStencilX k - errataStencilX 2) = 2
    simp [Finset.sum_insert hnotmem, errataStencilX, errataStencilY, errataStencilW]
  have hdet_t : mls2DDet errataStencilY errataStencilX errataStencilW {0, 1} 2 = 2 := by
    rw [mls2DDet_def, hsxx_t, hsyy_t, hsxy_symm]
    norm_num
  have halpha_dy :
      (∑ j ∈ ({0, 1} : Finset (Fin 3)),
        printedMls2DAlpha errataStencilY errataStencilX errataStencilW {0, 1} 2 j *
          (errataStencilX j - errataStencilX 2)) = 1 / 2 := by
    simp only [Finset.sum_insert hnotmem, Finset.sum_singleton, printedMls2DAlpha_def,
      printedMls2DSxy_def, hsyy_t, hdet_t]
    simp [errataStencilX, errataStencilY, errataStencilW]
    norm_num
  refine ⟨halpha_dy, ?_,
    sum_mls2DAlpha_mul_dy errataStencilY errataStencilX errataStencilW {0, 1} 2⟩
  rw [halpha_dy]
  norm_num

end ErratumEq7Eq8

/-! ### 3. Discrepancy in 2D MUSCL Neighbor Reconstruction Label (`main.tex:333`, eq. `(39)`) -/

section ErratumEq36

/-- Second-order MUSCL midpoint reconstruction from the center node `i`
(`eq:2DMUSCLmidpointRec1`, eq. `(38)`, `main.tex:332`), defining `\bar{u}_{ij}`. -/
noncomputable def muscl2DMidpointCenter (xi yi xj yj ui uxi uyi uxxi uyyi uxyi : ℝ) : ℝ :=
  ui + ((xj - xi) / 2) * uxi + ((yj - yi) / 2) * uyi +
    ((xj - xi) ^ 2 / 8) * uxxi + ((yj - yi) ^ 2 / 8) * uyyi +
    ((xj - xi) * (yj - yi) / 4) * uxyi

/-- Definitional formula for `muscl2DMidpointCenter`. -/
theorem muscl2DMidpointCenter_def (xi yi xj yj ui uxi uyi uxxi uyyi uxyi : ℝ) :
    muscl2DMidpointCenter xi yi xj yj ui uxi uyi uxxi uyyi uxyi =
      ui + ((xj - xi) / 2) * uxi + ((yj - yi) / 2) * uyi +
        ((xj - xi) ^ 2 / 8) * uxxi + ((yj - yi) ^ 2 / 8) * uyyi +
        ((xj - xi) * (yj - yi) / 4) * uxyi := rfl

/-- Second-order MUSCL midpoint reconstruction from the neighbour node `j`
(`eq:2DMUSCLmidpointRec2`, eq. `(39)`, `main.tex:333`), which defines `\bar{u}_{ji}` (printed as
`\bar{u}_{ij}` on the left-hand side of eq. `(39)`). -/
noncomputable def muscl2DMidpointNeighbor (xi yi xj yj uj uxj uyj uxxj uyyj uxyj : ℝ) : ℝ :=
  uj - ((xj - xi) / 2) * uxj - ((yj - yi) / 2) * uyj +
    ((xj - xi) ^ 2 / 8) * uxxj + ((yj - yi) ^ 2 / 8) * uyyj +
    ((xj - xi) * (yj - yi) / 4) * uxyj

/-- Definitional formula for `muscl2DMidpointNeighbor`. -/
theorem muscl2DMidpointNeighbor_def (xi yi xj yj uj uxj uyj uxxj uyyj uxyj : ℝ) :
    muscl2DMidpointNeighbor xi yi xj yj uj uxj uyj uxxj uyyj uxyj =
      uj - ((xj - xi) / 2) * uxj - ((yj - yi) / 2) * uyj +
        ((xj - xi) ^ 2 / 8) * uxxj + ((yj - yi) ^ 2 / 8) * uyyj +
        ((xj - xi) * (yj - yi) / 4) * uxyj := rfl

/-- **Index-symmetry confirmation (`main.tex:332-333`)**: swapping `(xi, yi) ↔ (xj, yj)` and the
jet `(ui, uxi, uyi, uxxi, uyyi, uxyi) ↔ (uj, uxj, uyj, uxxj, uyyj, uxyj)` in
`muscl2DMidpointCenter` yields `muscl2DMidpointNeighbor`, confirming eq. `(39)` defines
`\bar{u}_{ji}` rather than `\bar{u}_{ij}`. -/
theorem muscl2DMidpointNeighbor_eq_center_swap (xi yi xj yj uj uxj uyj uxxj uyyj uxyj : ℝ) :
    muscl2DMidpointNeighbor xi yi xj yj uj uxj uyj uxxj uyyj uxyj =
      muscl2DMidpointCenter xj yj xi yi uj uxj uyj uxxj uyyj uxyj := by
  rw [muscl2DMidpointNeighbor_def, muscl2DMidpointCenter_def]
  ring

/-- **Distinctness witness for `eq:2DMUSCLmidpointRec1` vs. `eq:2DMUSCLmidpointRec2`
(`main.tex:332-333`, eqs. `(38)`–`(39)`)**: on cubic data `u(x, y) = x^3` with `(x_i, y_i) = (0,
0)` and
`(x_j, y_j) = (2, 0)` (so `(u_i, u_{x,i}, u_{xx,i}) = (0, 0, 0)` and
`(u_j, u_{x,j}, u_{xx,j}) = (8, 12, 12)`), the center reconstruction (`eq:2DMUSCLmidpointRec1`)
gives `0`, the neighbour reconstruction (`eq:2DMUSCLmidpointRec2`) gives `2`, and the exact
midpoint value is `u(1, 0) = 1` — all three pairwise distinct (`0 ≠ 2`, `0 ≠ 1`, `2 ≠ 1`),
confirming eq. `(39)` defines `\bar{u}_{ji}` rather than `\bar{u}_{ij}`. -/
theorem erratum_eq36_2d_muscl_rhs_label :
    let u_center := muscl2DMidpointCenter 0 0 2 0 0 0 0 0 0 0
    let u_neighbor := muscl2DMidpointNeighbor 0 0 2 0 8 12 0 12 0 0
    u_center = 0 ∧ u_neighbor = 2 ∧ u_center ≠ u_neighbor ∧ u_center ≠ 1 ∧ u_neighbor ≠ 1 := by
  have hc : muscl2DMidpointCenter 0 0 2 0 0 0 0 0 0 0 = 0 := by
    rw [muscl2DMidpointCenter_def]; norm_num
  have hn : muscl2DMidpointNeighbor 0 0 2 0 8 12 0 12 0 0 = 2 := by
    rw [muscl2DMidpointNeighbor_def]; norm_num
  refine ⟨hc, hn, ?_, ?_, ?_⟩
  · rw [hc, hn]; norm_num
  · rw [hc]; norm_num
  · rw [hn]; norm_num

/-- **Quadratic exactness of both midpoint reconstructions (`main.tex:332-333`)**: on quadratic
data `u(x, y) = x^2` with `(x_i, y_i) = (0, 0)` and `(x_j, y_j) = (2, 0)` (so
`(u_i, u_{x,i}, u_{xx,i}) = (0, 0, 2)` and `(u_j, u_{x,j}, u_{xx,j}) = (4, 4, 2)`), both
`muscl2DMidpointCenter` (`\bar{u}_{ij}`) and `muscl2DMidpointNeighbor` (`\bar{u}_{ji}`) equal the
exact midpoint value `u(1, 0) = 1`. -/
theorem muscl2DMidpoint_quadratic_exact :
    muscl2DMidpointCenter 0 0 2 0 0 0 0 2 0 0 = 1 ∧
      muscl2DMidpointNeighbor 0 0 2 0 4 4 0 2 0 0 = 1 := by
  constructor
  · rw [muscl2DMidpointCenter_def]; norm_num
  · rw [muscl2DMidpointNeighbor_def]; norm_num

end ErratumEq36

end Papers.arxiv_2504_05942
