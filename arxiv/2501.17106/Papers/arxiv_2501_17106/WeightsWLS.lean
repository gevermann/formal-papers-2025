module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Weighted Extrapolation for Boundary Conditions for Finite Difference Methods on
   Complex Domains with Cartesian Meshes", arXiv:2501.17106 (arXiv:2501.17106v1),
   https://arxiv.org/abs/2501.17106, DOI: https://doi.org/10.1007/s10915-016-0188-7. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2501_17106.WeightDefs

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Weighted Boundary Extrapolation and WLS Stencils: WLS Extrapolation and WLS-GAW

Full column rank and normal-equation invertibility of rectangular Vandermonde design matrices,
polynomial reproduction, affine stencil equivariance, operator-norm stability, $(r + 1)$-th order
Taylor error bounds for weighted least-squares (WLS) extrapolation, the five-step WLS-GAW
algorithm, WLS-$\lambda$-UW convex-hull bounds, and joint intended-domain non-vacuity
(`arXiv:2501.17106v1`, Baeza–Mulet–Zorío, Section 4.6), under standard Lean axioms.

## Source correspondence

- `weights_open.tex` (`arXiv:2501.17106v1`, Section 4.6, the five-step WLS-GAW algorithm, and
  parameter choices in `\label{srn}`).

## Formalization Notes

None.
-/

public section

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder Polynomial Nat

namespace Papers.arxiv_2501_17106

/-! ### 1. Rectangular Vandermonde Full Column Rank and Normal Equations -/

section VandermondeRank

private lemma injOn_of_strictMonoOn {x : ℕ → ℝ} {R : ℕ} (hx : StrictMonoOn x (Set.Icc 0 R)) :
    Set.InjOn x (Finset.Icc 0 R) := fun i hi j hj hij ↦ by
  simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
  exact hx.injOn ⟨Nat.zero_le i, hi.2⟩ ⟨Nat.zero_le j, hj.2⟩ hij

private noncomputable def coeffVecToPoly {r : ℕ} (a : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ j : Fin (r + 1), Polynomial.C (a j) * Polynomial.X ^ j.1

private lemma coeffVecToPoly_natDegree_le {r : ℕ} (a : Fin (r + 1) → ℝ) :
    (coeffVecToPoly a).natDegree ≤ r :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦
    (Polynomial.natDegree_C_mul_X_pow_le (a j) j.1).trans (Nat.lt_succ_iff.mp j.isLt)

private lemma coeffVecToPoly_coeff {r : ℕ} (a : Fin (r + 1) → ℝ) (j : Fin (r + 1)) :
    (coeffVecToPoly a).coeff j.1 = a j := by
  rw [coeffVecToPoly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow, Fin.val_inj, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

private lemma coeffVecToPoly_eval {r : ℕ} (a : Fin (r + 1) → ℝ) (t : ℝ) :
    (coeffVecToPoly a).eval t = ∑ j : Fin (r + 1), a j * t ^ j.1 := by
  simp [coeffVecToPoly, Polynomial.eval_finsetSum]

private lemma eval_eq_sum_fin_of_natDegree_le {P : ℝ[X]} {r : ℕ} (hP : P.natDegree ≤ r)
    (t : ℝ) : P.eval t = ∑ j : Fin (r + 1), P.coeff j.1 * t ^ j.1 := by
  rw [Polynomial.eval_eq_sum_range, Fin.sum_univ_eq_sum_range (fun k ↦ P.coeff k * t ^ k)]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hP)) fun k hk hkn ↦ ?_
  rw [Finset.mem_range] at hk hkn
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

private lemma vandermondeRect_mulVec_apply (R r : ℕ) (x : ℕ → ℝ) (a : Fin (r + 1) → ℝ)
    (i : Fin (R + 1)) : (vandermondeRect R r x *ᵥ a) i = (coeffVecToPoly a).eval (x i.1) := by
  simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply, coeffVecToPoly_eval]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Rectangular Vandermonde matrix `vandermondeRect R r x` has injective `mulVec` whenever
`r ≤ R` and `x` is injective on `Finset.Icc 0 R`. -/
theorem vandermondeRect_mulVec_injective_of_injOn {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : Set.InjOn x (Finset.Icc 0 R)) :
    Function.Injective (vandermondeRect R r x).mulVec := by
  intro a₁ a₂ h
  suffices h0 : a₁ - a₂ = 0 from sub_eq_zero.mp h0
  have hmul : vandermondeRect R r x *ᵥ (a₁ - a₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  let P := coeffVecToPoly (a₁ - a₂)
  have hdeg : P.natDegree < Fintype.card (Fin (r + 1)) := by
    rw [Fintype.card_fin]; exact Nat.lt_succ_of_le (coeffVecToPoly_natDegree_le _)
  have hf : Function.Injective (fun i : Fin (r + 1) ↦ x i.1) := fun i₁ i₂ heq ↦ Fin.ext <|
    hx (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.lt_succ_iff.mp i₁.isLt).trans hr⟩)
      (Finset.mem_Icc.mpr ⟨Nat.zero_le _, (Nat.lt_succ_iff.mp i₂.isLt).trans hr⟩) heq
  have heval : ∀ i : Fin (r + 1), P.eval (x i.1) = 0 := fun i ↦ by
    have hrow : (vandermondeRect R r x *ᵥ (a₁ - a₂))
        ⟨i.1, Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hr)⟩ = 0 := congrFun hmul _
    rwa [vandermondeRect_mulVec_apply] at hrow
  have hP0 : P = 0 := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hf heval hdeg
  ext j
  rw [← coeffVecToPoly_coeff (a₁ - a₂) j]
  change P.coeff j.1 = 0
  rw [hP0, Polynomial.coeff_zero]

/-- Rectangular Vandermonde matrix `vandermondeRect R r x` has injective `mulVec` whenever
`r ≤ R` and `StrictMonoOn x (Set.Icc 0 R)`. -/
theorem vandermondeRect_mulVec_injective {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) :
    Function.Injective (vandermondeRect R r x).mulVec :=
  vandermondeRect_mulVec_injective_of_injOn hr (injOn_of_strictMonoOn hx)

/-- Injectivity of `(vandermondeRect R r x).toEuclideanLin` when `r ≤ R` and
`StrictMonoOn x (Set.Icc 0 R)`. -/
theorem vandermondeRect_toEuclideanLin_injective {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) :
    Function.Injective (vandermondeRect R r x).toEuclideanLin := fun _ _ h ↦
  (WithLp.ofLp_injective 2) <|
    vandermondeRect_mulVec_injective hr hx (congrArg WithLp.ofLp h)

/-- Combined full-column-rank injectivity of both `toEuclideanLin` and `mulVec` for
`vandermondeRect R r x` when `r ≤ R` and `StrictMonoOn x (Set.Icc 0 R)`. -/
theorem vandermondeRect_injective_of_strictMonoOn {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) :
    Function.Injective (vandermondeRect R r x).toEuclideanLin ∧
      Function.Injective (vandermondeRect R r x).mulVec :=
  ⟨vandermondeRect_toEuclideanLin_injective hr hx, vandermondeRect_mulVec_injective hr hx⟩

/-- Positive definiteness of the normal matrix `Vᴴ * V` for `V = vandermondeRect R r x` when
`r ≤ R` and `StrictMonoOn x (Set.Icc 0 R)`. -/
theorem posDef_conjTranspose_mul_self_vandermondeRect {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) :
    ((vandermondeRect R r x)ᴴ * vandermondeRect R r x).PosDef :=
  Matrix.PosDef.conjTranspose_mul_self _ (vandermondeRect_mulVec_injective hr hx)

/-- Positive definiteness of the real normal matrix `Vᵀ * V` for `V = vandermondeRect R r x`
when `r ≤ R` and `StrictMonoOn x (Set.Icc 0 R)`. -/
theorem posDef_transpose_mul_self_vandermondeRect {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) :
    ((vandermondeRect R r x)ᵀ * vandermondeRect R r x).PosDef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    posDef_conjTranspose_mul_self_vandermondeRect hr hx

/-- Left-inverse property `V.pinv * V = 1` for `V = vandermondeRect R r x` when `r ≤ R` and
`StrictMonoOn x (Set.Icc 0 R)`. -/
theorem pinv_mul_vandermondeRect {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) :
    (vandermondeRect R r x).pinv * vandermondeRect R r x = 1 := by
  have hinj := vandermondeRect_mulVec_injective hr hx
  have hdet : IsUnit ((vandermondeRect R r x)ᴴ * vandermondeRect R r x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp
      (posDef_conjTranspose_mul_self_vandermondeRect hr hx).isUnit
  rw [Matrix.pinv_eq_of_mulVec_injective hinj, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet]

/-- Closed-form normal-equation expression for `wlsPolyCoeff R r x u` via `(Vᴴ * V)⁻¹ * Vᴴ`
when `r ≤ R` and `StrictMonoOn x (Set.Icc 0 R)`. -/
theorem wlsPolyCoeff_eq_normal_inv_mulVec {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) (u : ℕ → ℝ) :
    wlsPolyCoeff R r x u =
      WithLp.toLp 2 ((((vandermondeRect R r x)ᴴ * vandermondeRect R r x)⁻¹ *
        (vandermondeRect R r x)ᴴ) *ᵥ (fun i : Fin (R + 1) ↦ u i.1)) := by
  rw [wlsPolyCoeff_def,
    Matrix.pinv_eq_of_mulVec_injective (vandermondeRect_mulVec_injective hr hx)]
  rfl

private lemma wls_isLeastSquaresSol_iff_eq_of_injOn {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : Set.InjOn x (Finset.Icc 0 R)) (u : ℕ → ℝ) (a : EuclideanSpace ℝ (Fin (r + 1))) :
    (vandermondeRect R r x).IsLeastSquaresSol
        (WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)) a ↔
      a = wlsPolyCoeff R r x u := by
  let b : EuclideanSpace ℝ (Fin (R + 1)) := WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)
  rw [Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq, wlsPolyCoeff_def]
  have hcomp :
      (vandermondeRect R r x).toEuclideanLin ((vandermondeRect R r x).pinv.toEuclideanLin b) =
        (vandermondeRect R r x * (vandermondeRect R r x).pinv).toEuclideanLin b := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
  have hinj : Function.Injective (vandermondeRect R r x).toEuclideanLin := fun _ _ h ↦
    (WithLp.ofLp_injective 2) <|
      vandermondeRect_mulVec_injective_of_injOn hr hx (congrArg WithLp.ofLp h)
  rw [← hcomp]
  exact hinj.eq_iff

/-- Uniqueness of the Euclidean least-squares polynomial coefficient vector on strictly
increasing nodes: `a` is a least-squares solution iff `a = wlsPolyCoeff R r x u`. -/
theorem wls_isLeastSquaresSol_iff_eq {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) (u : ℕ → ℝ) (a : EuclideanSpace ℝ (Fin (r + 1))) :
    (vandermondeRect R r x).IsLeastSquaresSol
        (WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)) a ↔
      a = wlsPolyCoeff R r x u :=
  wls_isLeastSquaresSol_iff_eq_of_injOn hr (injOn_of_strictMonoOn hx) u a

/-- Normal-equation coordinate equivalence: `(Vᴴ * V) *ᵥ a.ofLp = Vᴴ *ᵥ u` holds if and only if
`a = wlsPolyCoeff R r x u`. -/
theorem wls_normal_mulVec_iff_eq {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) (u : ℕ → ℝ) (a : EuclideanSpace ℝ (Fin (r + 1))) :
    ((vandermondeRect R r x)ᴴ * vandermondeRect R r x) *ᵥ a.ofLp =
        (vandermondeRect R r x)ᴴ *ᵥ (fun i : Fin (R + 1) ↦ u i.1) ↔
      a = wlsPolyCoeff R r x u := by
  rw [← wls_isLeastSquaresSol_iff_eq hr hx u a, Matrix.isLeastSquaresSol_iff_normal_mulVec]

end VandermondeRank

/-! ### 2. Exact Polynomial Reproduction and Affine Equivariance -/

section WlsExactnessAndEquivariance

private lemma toEuclideanLin_polyCoeff {R r : ℕ} {x : ℕ → ℝ} {P : ℝ[X]} (hP : P.natDegree ≤ r) :
    (vandermondeRect R r x).toEuclideanLin
        (WithLp.toLp 2 (fun j : Fin (r + 1) ↦ P.coeff j.1)) =
      WithLp.toLp 2 (fun i : Fin (R + 1) ↦ P.eval (x i.1)) := by
  apply (WithLp.ofLp_injective 2)
  ext i
  change ((vandermondeRect R r x) *ᵥ (fun j : Fin (r + 1) ↦ P.coeff j.1)) i = P.eval (x i.1)
  simp only [Matrix.mulVec, dotProduct, vandermondeRect_apply,
    eval_eq_sum_fin_of_natDegree_le hP]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Exact coefficient recovery of `wlsPolyCoeff` for polynomials `P` with `P.natDegree ≤ r`. -/
theorem wlsPolyCoeff_poly_eq {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) {P : ℝ[X]} (hP : P.natDegree ≤ r) :
    wlsPolyCoeff R r x (fun j ↦ P.eval (x j)) =
      WithLp.toLp 2 (fun j : Fin (r + 1) ↦ P.coeff j.1) := by
  rw [wlsPolyCoeff_def, ← toEuclideanLin_polyCoeff (x := x) hP, Matrix.toEuclideanLin,
    ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, pinv_mul_vandermondeRect hr hx,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Exact polynomial reproduction of `wlsExtrap` when `r ≤ R`, `StrictMonoOn x (Set.Icc 0 R)`,
and `P.natDegree ≤ r`. -/
theorem wlsExtrap_poly_eq {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) {P : ℝ[X]} (hP : P.natDegree ≤ r) (xStar : ℝ) :
    wlsExtrap R r x (fun j ↦ P.eval (x j)) xStar = P.eval xStar := by
  rw [wlsExtrap_def, wlsPolyCoeff_poly_eq hr hx hP, eval_eq_sum_fin_of_natDegree_le hP]

/-- Constant reproduction of `wlsExtrap` when `r ≤ R` and `StrictMonoOn x (Set.Icc 0 R)`. -/
theorem wlsExtrap_const {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) (c xStar : ℝ) :
    wlsExtrap R r x (fun _ ↦ c) xStar = c := by
  simpa using wlsExtrap_poly_eq hr hx (P := Polynomial.C c) (by simp) xStar

/-- Scalar homogeneity of `wlsExtrap`. -/
theorem wlsExtrap_smul (R r : ℕ) (x u : ℕ → ℝ) (c xStar : ℝ) :
    wlsExtrap R r x (fun j ↦ c * u j) xStar = c * wlsExtrap R r x u xStar := by
  have hcoeff : wlsPolyCoeff R r x (fun j ↦ c * u j) = c • wlsPolyCoeff R r x u := by
    rw [wlsPolyCoeff_def, wlsPolyCoeff_def, ← map_smul]; congr 1
  rw [wlsExtrap_def, wlsExtrap_def, hcoeff, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp; ring

/-- Additivity of `wlsExtrap` in the nodal values `u`. -/
theorem wlsExtrap_add (R r : ℕ) (x u v : ℕ → ℝ) (xStar : ℝ) :
    wlsExtrap R r x (fun j ↦ u j + v j) xStar =
      wlsExtrap R r x u xStar + wlsExtrap R r x v xStar := by
  have hcoeff : wlsPolyCoeff R r x (fun j ↦ u j + v j) =
      wlsPolyCoeff R r x u + wlsPolyCoeff R r x v := by
    rw [wlsPolyCoeff_def, wlsPolyCoeff_def, wlsPolyCoeff_def, ← map_add]; congr 1
  rw [wlsExtrap_def, wlsExtrap_def, wlsExtrap_def, hcoeff, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by dsimp; ring

/-- Vertical shift equivariance of `wlsExtrap` when `r ≤ R` and `StrictMonoOn x (Set.Icc 0 R)`. -/
theorem wlsExtrap_add_const {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) (u : ℕ → ℝ) (c xStar : ℝ) :
    wlsExtrap R r x (fun j ↦ u j + c) xStar = wlsExtrap R r x u xStar + c := by
  rw [wlsExtrap_add, wlsExtrap_const hr hx c xStar]

/-- Combined WLS polynomial exactness: at unit weight `ω = 1`, `wlsCombinedExtrap` reproduces
every polynomial of degree at most `r` on strictly increasing nodes with `r ≤ R`. -/
theorem wlsCombinedExtrap_poly_eq {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) {P : ℝ[X]} (hP : P.natDegree ≤ r)
    (xStar vStar : ℝ) :
    wlsCombinedExtrap 1 (wlsExtrap R r x (fun j ↦ P.eval (x j)) xStar) vStar = P.eval xStar := by
  rw [wlsCombinedExtrap_one, wlsExtrap_poly_eq hr hx hP xStar]

/-- Exact error decomposition `wlsCombinedExtrap ω z v - target = (z - target) + (1 - ω) * (v -
z)`. -/
theorem wlsCombinedExtrap_sub_eq (ω z v target : ℝ) :
    wlsCombinedExtrap ω z v - target = (z - target) + (1 - ω) * (v - z) := by
  rw [wlsCombinedExtrap_def]; ring

/-- Error bound `|wlsCombinedExtrap ω z v - target| ≤ |z - target| + (1 - ω) * |v - z|` whenever
`ω ∈ Set.Icc 0 1`. -/
theorem wlsCombinedExtrap_error_le {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) (z v target : ℝ) :
    |wlsCombinedExtrap ω z v - target| ≤ |z - target| + (1 - ω) * |v - z| := by
  rw [wlsCombinedExtrap_sub_eq]
  exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hω.2)])

/-- Polynomial residual of `wlsCombinedExtrap` for arbitrary weight `ω`: equals
`(1 - ω) * (vStar - P.eval xStar)`. -/
theorem wlsCombinedExtrap_poly_sub_eq {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) {P : ℝ[X]} (hP : P.natDegree ≤ r)
    (ω xStar vStar : ℝ) :
    wlsCombinedExtrap ω (wlsExtrap R r x (fun j ↦ P.eval (x j)) xStar) vStar - P.eval xStar =
      (1 - ω) * (vStar - P.eval xStar) := by
  rw [wlsCombinedExtrap_sub_eq, wlsExtrap_poly_eq hr hx hP xStar, sub_self, zero_add]

/-- Affine grid invariance of `wlsExtrap`: on any nondegenerate uniform stencil
`x j = x₀ + j * h` (`h ≠ 0`, `r ≤ R`), `wlsExtrap R r x u xStar` equals `wlsExtrap` on the
canonical unit grid `fun j ↦ (j : ℝ)` evaluated at `τ = (xStar - x₀) / h`. -/
theorem wlsExtrap_unif_eq {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ} {x₀ h : ℝ} (hh : h ≠ 0)
    (hx : ∀ j ≤ R, x j = x₀ + (j : ℝ) * h) (u : ℕ → ℝ) (xStar : ℝ) :
    wlsExtrap R r x u xStar =
      wlsExtrap R r (fun j : ℕ ↦ (j : ℝ)) u ((xStar - x₀) / h) := by
  let y : ℕ → ℝ := fun j ↦ (j : ℝ)
  have hxinj : Set.InjOn x (Finset.Icc 0 R) := fun i hi j hj hij ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at hi hj
    rw [hx i hi.2, hx j hj.2] at hij
    exact Nat.cast_injective (mul_right_cancel₀ hh (add_left_cancel hij))
  let a₀ : EuclideanSpace ℝ (Fin (r + 1)) := wlsPolyCoeff R r y u
  let Q : ℝ[X] := coeffVecToPoly a₀.ofLp
  let P : ℝ[X] := Q.comp (Polynomial.C h⁻¹ * (Polynomial.X - Polynomial.C x₀))
  have hdeg_comp : ∀ (q t : ℝ[X]), q.natDegree ≤ r → t.natDegree ≤ 1 → (q.comp t).natDegree ≤ r :=
    fun q t hq ht ↦ (Polynomial.natDegree_comp_le).trans
      ((Nat.mul_le_mul_left q.natDegree ht).trans (by simpa using hq))
  have hPdeg : P.natDegree ≤ r :=
    hdeg_comp Q _ (coeffVecToPoly_natDegree_le _) (by compute_degree!)
  let a : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 (fun j : Fin (r + 1) ↦ P.coeff j.1)
  let b : EuclideanSpace ℝ (Fin (R + 1)) := WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)
  have hVa : (vandermondeRect R r x).toEuclideanLin a =
      (vandermondeRect R r y).toEuclideanLin a₀ := by
    rw [toEuclideanLin_polyCoeff hPdeg]; apply (WithLp.ofLp_injective 2); ext i
    change P.eval (x i.1) = ((vandermondeRect R r y) *ᵥ a₀.ofLp) i
    rw [vandermondeRect_mulVec_apply]
    simp only [P, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X, hx i.1 (Nat.lt_succ_iff.mp i.isLt)]
    congr 1; field_simp [hh]; ring
  have hLS : (vandermondeRect R r x).IsLeastSquaresSol b a := fun c ↦ by
    let S : ℝ[X] := (coeffVecToPoly c.ofLp).comp (Polynomial.C h * Polynomial.X + Polynomial.C x₀)
    have hSdeg : S.natDegree ≤ r :=
      hdeg_comp _ _ (coeffVecToPoly_natDegree_le c.ofLp) (by compute_degree!)
    let c₀ : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 (fun j : Fin (r + 1) ↦ S.coeff j.1)
    have hVc : (vandermondeRect R r x).toEuclideanLin c =
        (vandermondeRect R r y).toEuclideanLin c₀ := by
      rw [toEuclideanLin_polyCoeff hSdeg]; apply (WithLp.ofLp_injective 2); ext i
      change ((vandermondeRect R r x) *ᵥ c.ofLp) i = S.eval (y i.1)
      rw [vandermondeRect_mulVec_apply]
      simp only [S, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X, y, hx i.1 (Nat.lt_succ_iff.mp i.isLt)]
      congr 1; ring
    rw [hVa, hVc]; exact wlsPolyCoeff_isLeastSquaresSol R r y u c₀
  have ha_eq := (wls_isLeastSquaresSol_iff_eq_of_injOn hr hxinj u a).mp hLS
  rw [wlsExtrap_def, wlsExtrap_def, ← ha_eq]
  change (∑ j : Fin (r + 1), a j * xStar ^ j.1) =
    ∑ j : Fin (r + 1), a₀ j * ((xStar - x₀) / h) ^ j.1
  rw [show ∑ j : Fin (r + 1), a j * xStar ^ j.1 = P.eval xStar from
    (eval_eq_sum_fin_of_natDegree_le hPdeg xStar).symm,
    show ∑ j : Fin (r + 1), a₀ j * ((xStar - x₀) / h) ^ j.1 = Q.eval ((xStar - x₀) / h) from
      (coeffVecToPoly_eval a₀.ofLp _).symm]
  simp only [P, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, div_eq_inv_mul]

end WlsExactnessAndEquivariance

/-! ### 3. Operator-Norm Stability and $(r + 1)$-th Order Smooth Accuracy -/

section WlsSmoothAccuracy

private lemma norm_toLp_le_sqrt_card_mul {n : ℕ} {v : Fin n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hv : ∀ i : Fin n, |v i| ≤ C) :
    ‖WithLp.toLp 2 v‖ ≤ Real.sqrt (n : ℝ) * C := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hC)).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have hsum : ∑ i : Fin n, ‖(WithLp.toLp 2 v) i‖ ^ 2 ≤ ∑ _ : Fin n, C ^ 2 :=
    Finset.sum_le_sum fun i _ ↦ by
      rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hsum

/-- Operator-norm evaluation bound for `wlsExtrap`. -/
theorem abs_wlsExtrap_le_opNorm (R r : ℕ) (x e : ℕ → ℝ) (xStar : ℝ) :
    |wlsExtrap R r x e xStar| ≤
      Real.sqrt (r + 1 : ℝ) * ‖(vandermondeRect R r x).pinv‖ *
        (max 1 |xStar|) ^ r * ‖WithLp.toLp 2 (fun i : Fin (R + 1) ↦ e i.1)‖ := by
  let v : EuclideanSpace ℝ (Fin (r + 1)) := WithLp.toLp 2 (fun j : Fin (r + 1) ↦ xStar ^ j.1)
  let c : EuclideanSpace ℝ (Fin (r + 1)) := wlsPolyCoeff R r x e
  have hex : wlsExtrap R r x e xStar = ⟪c, v⟫_ℝ := by
    rw [wlsExtrap_def, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, c, v, mul_comm]
  have hvnorm : ‖v‖ ≤ Real.sqrt (r + 1 : ℝ) * (max 1 |xStar|) ^ r := by
    have hpow0 : 0 ≤ (max 1 |xStar|) ^ r := pow_nonneg (le_trans zero_le_one (le_max_left _ _)) r
    have hv_entry : ∀ j : Fin (r + 1), |xStar ^ j.1| ≤ (max 1 |xStar|) ^ r := fun j ↦ by
      rw [abs_pow]
      exact (pow_le_pow_left₀ (abs_nonneg _) (le_max_right 1 |xStar|) j.1).trans
        (pow_le_pow_right₀ (le_max_left 1 |xStar|) (Nat.lt_succ_iff.mp j.isLt))
    simpa [v, Nat.cast_add, Nat.cast_one] using norm_toLp_le_sqrt_card_mul hpow0 hv_entry
  have hcnorm : ‖c‖ ≤
      ‖(vandermondeRect R r x).pinv‖ * ‖WithLp.toLp 2 (fun i : Fin (R + 1) ↦ e i.1)‖ := by
    dsimp [c]; rw [wlsPolyCoeff_def, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    exact (vandermondeRect R r x).pinv.l2_opNorm_mulVec (WithLp.toLp 2 fun i ↦ e i.1)
  rw [hex]
  exact (abs_real_inner_le_norm c v).trans
    ((mul_le_mul hcnorm hvnorm (norm_nonneg _) (by positivity)).trans_eq (by ring))

/-- Pointwise residual bound for `wlsExtrap` when `∀ i ≤ R, |e i| ≤ C_e` (`0 ≤ C_e`). -/
theorem abs_wlsExtrap_le_of_entry_le (R r : ℕ) (x e : ℕ → ℝ) (xStar : ℝ) {C_e : ℝ}
    (hCe0 : 0 ≤ C_e) (hCe : ∀ i ≤ R, |e i| ≤ C_e) :
    |wlsExtrap R r x e xStar| ≤
      Real.sqrt (r + 1 : ℝ) * ‖(vandermondeRect R r x).pinv‖ *
        (max 1 |xStar|) ^ r * Real.sqrt (R + 1 : ℝ) * C_e := by
  have hb : ‖WithLp.toLp 2 (fun i : Fin (R + 1) ↦ e i.1)‖ ≤ Real.sqrt (R + 1 : ℝ) * C_e := by
    simpa [Nat.cast_add, Nat.cast_one] using
      norm_toLp_le_sqrt_card_mul hCe0 fun i ↦ hCe i.1 (Nat.lt_succ_iff.mp i.isLt)
  exact (abs_wlsExtrap_le_opNorm R r x e xStar).trans
    ((mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq (by ring))

private lemma taylor_rem_bound_on_Icc {f : ℝ → ℝ} {a b x₀ y M : ℝ} {r : ℕ}
    (hab : a < b) (hf : ContDiffOn ℝ (r + 1) f (Set.Icc a b))
    (hx₀ : x₀ ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) (hM0 : 0 ≤ M)
    (hM : ∀ ξ ∈ Set.Icc a b, |iteratedDeriv (r + 1) f ξ| ≤ M) :
    |f y - taylorWithinEval f r (Set.Icc a b) x₀ y| ≤
      M * |y - x₀| ^ (r + 1) / ((r + 1)! : ℝ) := by
  rcases eq_or_ne x₀ y with rfl | hne
  · simp only [taylorWithinEval_self, sub_self, abs_zero]; positivity
  · have hsub : Set.uIcc x₀ y ⊆ Set.Icc a b := Set.uIcc_subset_Icc hx₀ hy
    obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hne (hf.mono hsub)
    have htw : taylorWithinEval f r (Set.uIcc x₀ y) x₀ y =
        taylorWithinEval f r (Set.Icc a b) x₀ y := by
      simp only [taylor_within_apply]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk_le : (k : WithTop ℕ∞) ≤ (r : WithTop ℕ∞) + 1 := by
        norm_cast; exact Nat.le_succ_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
      have hid := iteratedFDerivWithin_subset hsub (uniqueDiffOn_uIcc hne)
        (uniqueDiffOn_Icc hab) (hf.of_le hk_le) Set.left_mem_uIcc
      rw [show iteratedDerivWithin k f (Set.uIcc x₀ y) x₀ =
          iteratedDerivWithin k f (Set.Icc a b) x₀ by
        rw [iteratedDerivWithin_eq_iteratedFDerivWithin,
          iteratedDerivWithin_eq_iteratedFDerivWithin, hid]]
    rw [← htw, hrem, abs_div, abs_mul, abs_pow, Nat.abs_cast]
    gcongr
    exact hM ξ (hsub (Set.uIoo_subset_uIcc_self hξ))

/-- **$(r + 1)$-th order smooth accuracy of WLS extrapolation** on uniform stencils
`x j = x₀ + j * h` (`0 < h`, `r ≤ R`) for `f` of class `C^{r+1}` on
`[min x₀ xStar, max (x₀ + R * h) xStar]`. -/
theorem wlsExtrap_smooth_error_le {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ} {x₀ h M : ℝ}
    (hh : 0 < h) (hx : ∀ j ≤ R, x j = x₀ + (j : ℝ) * h) {f : ℝ → ℝ} (xStar : ℝ)
    (hf : ContDiffOn ℝ (r + 1) f (Set.Icc (min x₀ xStar) (max (x₀ + (R : ℝ) * h) xStar)))
    (hM : ∀ ξ ∈ Set.Icc (min x₀ xStar) (max (x₀ + (R : ℝ) * h) xStar),
      |iteratedDeriv (r + 1) f ξ| ≤ M) :
    let V₀ := vandermondeRect R r (fun j : ℕ ↦ (j : ℝ))
    let τ := (xStar - x₀) / h
    |wlsExtrap R r x (fun j ↦ f (x j)) xStar - f xStar| ≤
      (1 + Real.sqrt (r + 1 : ℝ) * ‖V₀.pinv‖ * (max 1 |τ|) ^ r * Real.sqrt (R + 1 : ℝ)) *
        M * (max (R : ℝ) |τ| * h) ^ (r + 1) / ((r + 1)! : ℝ) := by
  intro V₀ τ
  let a := min x₀ xStar
  let b := max (x₀ + (R : ℝ) * h) xStar
  have hx₀I : x₀ ∈ Set.Icc a b :=
    ⟨min_le_left _ _, le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀I)
  rcases eq_or_lt_of_le (hx₀I.1.trans hx₀I.2) with hab_eq | hab_lt
  · dsimp [a, b] at hab_eq
    have hR0 : R = 0 := by
      by_contra hne
      have hpos : (0 : ℝ) < (R : ℝ) * h := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)) hh
      linarith [min_le_left x₀ xStar, le_max_left (x₀ + (R : ℝ) * h) xStar]
    subst hR0; obtain rfl : r = 0 := Nat.le_zero.mp hr
    simp only [Nat.cast_zero, zero_mul, add_zero] at hab_eq
    have hxStar_eq : xStar = x₀ := by
      have h1 : xStar ≤ x₀ := by linarith [le_max_right x₀ xStar, min_le_left x₀ xStar, hab_eq]
      have h2 : x₀ ≤ xStar := by linarith [le_max_left x₀ xStar, min_le_right x₀ xStar, hab_eq]
      linarith
    have hV1 : vandermondeRect 0 0 x = 1 := by ext i j; fin_cases i; fin_cases j; simp
    have hwls : wlsExtrap 0 0 x (fun j ↦ f (x j)) xStar = f x₀ := by
      rw [wlsExtrap_def, Fin.sum_univ_one, wlsPolyCoeff_def, hV1, Matrix.pinv_one]
      simp [hx 0 le_rfl]
    rw [hwls, hxStar_eq, sub_self, abs_zero]; positivity
  · let P_T : ℝ[X] := ∑ k ∈ Finset.range (r + 1),
      Polynomial.C ((k ! : ℝ)⁻¹ * iteratedDerivWithin k f (Set.Icc a b) x₀) *
        (Polynomial.X - Polynomial.C x₀) ^ k
    have hPT_deg : P_T.natDegree ≤ r :=
      Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk ↦
        (Polynomial.natDegree_C_mul_le _ _).trans
          (((Polynomial.natDegree_pow_le).trans (by simp)).trans
            (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have hPT_eval : ∀ t : ℝ, P_T.eval t = taylorWithinEval f r (Set.Icc a b) x₀ t := fun t ↦ by
      rw [taylor_within_apply]
      simp only [P_T, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    let e : ℕ → ℝ := fun j ↦ f (x j) - P_T.eval (x j)
    have hmono : StrictMonoOn x (Set.Icc 0 R) := fun i hi j hj hij ↦ by
      rw [hx i hi.2, hx j hj.2]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; nlinarith
    have hsplit : wlsExtrap R r x (fun j ↦ f (x j)) xStar - f xStar =
        (P_T.eval xStar - f xStar) + wlsExtrap R r x e xStar := by
      have hfun : (fun j ↦ f (x j)) = fun j ↦ P_T.eval (x j) + e j := by ext j; dsimp [e]; ring
      rw [hfun, wlsExtrap_add, wlsExtrap_poly_eq hr hmono hPT_deg xStar]; ring
    have hxStar_rem : |P_T.eval xStar - f xStar| ≤
        M * (max (R : ℝ) |τ| * h) ^ (r + 1) / ((r + 1)! : ℝ) := by
      rw [abs_sub_comm, hPT_eval]
      refine (taylor_rem_bound_on_Icc hab_lt hf hx₀I
        ⟨min_le_right _ _, le_max_right _ _⟩ hM0 hM).trans ?_
      rw [show |xStar - x₀| = |τ| * h by
        rw [show xStar - x₀ = τ * h by dsimp [τ]; field_simp [hh.ne'], abs_mul, abs_of_pos hh]]
      gcongr; exact le_max_right _ _
    have he_bd : ∀ j ≤ R, |e j| ≤ M * (max (R : ℝ) |τ| * h) ^ (r + 1) / ((r + 1)! : ℝ) := by
      intro j hj
      have hjI : x j ∈ Set.Icc a b := by
        rw [hx j hj]
        have hj0 : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh.le
        have hjR : (j : ℝ) * h ≤ (R : ℝ) * h :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj) hh.le
        exact ⟨le_trans (min_le_left _ _) (le_add_of_nonneg_right hj0),
          le_trans (add_le_add_right hjR x₀) (le_max_left _ _)⟩
      dsimp [e]; rw [hPT_eval]
      refine (taylor_rem_bound_on_Icc hab_lt hf hx₀I hjI hM0 hM).trans ?_
      rw [show |x j - x₀| = (j : ℝ) * h by
        rw [hx j hj, add_sub_cancel_left, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg j) hh.le)]]
      gcongr; exact (Nat.cast_le.mpr hj).trans (le_max_left _ _)
    have hwls_rem := abs_wlsExtrap_le_of_entry_le R r (fun j : ℕ ↦ (j : ℝ)) e τ
      (by positivity) he_bd
    rw [← wlsExtrap_unif_eq hr hh.ne' hx e xStar] at hwls_rem
    refine (hsplit ▸ abs_add_le _ _).trans ((add_le_add hxStar_rem hwls_rem).trans_eq ?_)
    dsimp [V₀]; ring

/-- Fixed-offset $\mathcal{O}(h^{r+1})$ accuracy corollary for uniform stencils when
`|(xStar - x₀) / h| ≤ B`. -/
theorem wlsExtrap_smooth_error_le_pow {R r : ℕ} (hr : r ≤ R) {x : ℕ → ℝ} {x₀ h M B : ℝ}
    (hh : 0 < h) (hx : ∀ j ≤ R, x j = x₀ + (j : ℝ) * h) {f : ℝ → ℝ} (xStar : ℝ)
    (hB : |(xStar - x₀) / h| ≤ B)
    (hf : ContDiffOn ℝ (r + 1) f (Set.Icc (min x₀ xStar) (max (x₀ + (R : ℝ) * h) xStar)))
    (hM : ∀ ξ ∈ Set.Icc (min x₀ xStar) (max (x₀ + (R : ℝ) * h) xStar),
      |iteratedDeriv (r + 1) f ξ| ≤ M) :
    let V₀ := vandermondeRect R r (fun j : ℕ ↦ (j : ℝ))
    |wlsExtrap R r x (fun j ↦ f (x j)) xStar - f xStar| ≤
      ((1 + Real.sqrt (r + 1 : ℝ) * ‖V₀.pinv‖ * (max 1 B) ^ r * Real.sqrt (R + 1 : ℝ)) *
        M * (max (R : ℝ) B) ^ (r + 1) / ((r + 1)! : ℝ)) * h ^ (r + 1) := by
  intro V₀
  have hx₀I : x₀ ∈ Set.Icc (min x₀ xStar) (max (x₀ + (R : ℝ) * h) xStar) :=
    ⟨min_le_left _ _, le_trans (le_add_of_nonneg_right (by positivity)) (le_max_left _ _)⟩
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x₀ hx₀I)
  refine (wlsExtrap_smooth_error_le hr hh hx xStar hf hM).trans ?_
  have hτ1 : max 1 |(xStar - x₀) / h| ≤ max 1 B := max_le_max_left 1 hB
  have hτ2 : max (R : ℝ) |(xStar - x₀) / h| ≤ max (R : ℝ) B := max_le_max_left (R : ℝ) hB
  have h0_max : 0 ≤ max (1 : ℝ) |(xStar - x₀) / h| := le_trans zero_le_one (le_max_left _ _)
  have hR_max : 0 ≤ max (R : ℝ) |(xStar - x₀) / h| :=
    le_trans (Nat.cast_nonneg R) (le_max_left _ _)
  have hpref : 1 + Real.sqrt (r + 1 : ℝ) * ‖V₀.pinv‖ * (max 1 |(xStar - x₀) / h|) ^ r *
      Real.sqrt (R + 1 : ℝ) ≤
      1 + Real.sqrt (r + 1 : ℝ) * ‖V₀.pinv‖ * (max 1 B) ^ r * Real.sqrt (R + 1 : ℝ) := by
    gcongr
  have hpow2 : (max (R : ℝ) |(xStar - x₀) / h| * h) ^ (r + 1) ≤
      (max (R : ℝ) B) ^ (r + 1) * h ^ (r + 1) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR_max hτ2 (r + 1)) (by positivity)
  have hnum := mul_le_mul (mul_le_mul hpref le_rfl hM0 (by positivity)) hpow2
    (by positivity) (by positivity)
  have hdiv := div_le_div_of_nonneg_right hnum (Nat.cast_nonneg ((r + 1)!))
  exact hdiv.trans_eq (by dsimp [V₀]; ring)

end WlsSmoothAccuracy

/-! ### 4. Five-Step WLS-GAW Algorithm, WLS-$\lambda$-UW, and Non-Vacuity -/

section WlsGawAndNonVacuity

/-- Step-one optimality of the closest-node index `greedyLeft x R xStar 0`. -/
theorem greedyLeft_zero_closest (x : ℕ → ℝ) (R : ℕ) (xStar : ℝ) :
    greedyLeft x R xStar 0 ≤ R ∧
      ∀ j ≤ R, |x (greedyLeft x R xStar 0) - xStar| ≤ |x j - xStar| := by
  refine ⟨greedyLeft_le_r x R xStar 0, fun j hj ↦ ?_⟩
  rw [greedyLeft_zero]
  exact greedyNextIdx_dist_le ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le R)⟩
    (Finset.mem_Icc.mpr ⟨Nat.zero_le j, hj⟩)

/-- Nonnegativity of `localSubSmoothInd x u r0 j` on strictly increasing nodes `x` on
`Set.Icc 0 R` when `j + r0 ≤ R`. -/
theorem localSubSmoothInd_nonneg_of_strictMonoOn {x : ℕ → ℝ} (u : ℕ → ℝ) {R r0 j : ℕ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) (hj : j + r0 ≤ R) :
    0 ≤ localSubSmoothInd x u r0 j := by
  rcases eq_or_lt_of_le (Nat.zero_le r0) with rfl | hr0
  · simp
  · have hR : 1 ≤ R := by omega
    exact localSubSmoothInd_nonneg u r0 j
      (hx.monotoneOn ⟨Nat.zero_le j, (Nat.le_add_right j r0).trans hj⟩ ⟨Nat.zero_le _, hj⟩
        (Nat.le_add_right j r0))
      (hx.monotoneOn ⟨le_rfl, Nat.zero_le R⟩ ⟨Nat.zero_le 1, hR⟩ (Nat.zero_le 1))

/-- Strict positivity and unit bound `gawRho ∈ (0, 1]` whenever `r0 ≤ R`, `x` is strictly
increasing on `[0, R]`, and `0 < ε`. -/
theorem gawRho_mem_Ioc_of_pos {x : ℕ → ℝ} (u : ℕ → ℝ) {R r0 m : ℕ} {ε : ℝ} (hr : r0 ≤ R)
    (hx : StrictMonoOn x (Set.Icc 0 R)) (hε : 0 < ε) :
    gawRho x u R r0 m ε ∈ Set.Ioc 0 1 := by
  have hpos : ∀ j ∈ Finset.Icc 0 (R - r0), 0 < (localSubSmoothInd x u r0 j + ε) ^ m :=
    fun j hj ↦ by
      have hjR : j + r0 ≤ R := by have := (Finset.mem_Icc.mp hj).2; omega
      exact pow_pos (add_pos_of_nonneg_of_pos
        (localSubSmoothInd_nonneg_of_strictMonoOn u hx hjR) hε) m
  refine ⟨?_, (gawRho_mem_Icc x u R r0 m ε).2⟩
  rw [gawRho_eq_of_pos hr hpos]
  have hsum_pos : 0 < ∑ j ∈ Finset.Icc 0 (R - r0), (localSubSmoothInd x u r0 j + ε) ^ m :=
    Finset.sum_pos (fun j hj ↦ hpos j hj) ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
  have hinv_pos :
      0 < ∑ j ∈ Finset.Icc 0 (R - r0), 1 / (localSubSmoothInd x u r0 j + ε) ^ m :=
    Finset.sum_pos (fun j hj ↦ div_pos zero_lt_one (hpos j hj))
      ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le _)⟩
  exact div_pos (pow_pos (Nat.cast_pos.mpr (Nat.succ_pos _) : (0 : ℝ) < _) 2)
    (mul_pos hsum_pos hinv_pos)

/-- Strict positivity and unit bound `gawWeight ρ s₁ s₂ ∈ (0, 1]` whenever `ρ ∈ (0, 1]` and
`0 < s₁`. -/
theorem gawWeight_mem_Ioc_of_pos {ρ : ℝ} (hρ : ρ ∈ Set.Ioc 0 1) {s₁ : ℕ} (hs₁ : 0 < s₁)
    (s₂ : ℕ) :
    gawWeight ρ s₁ s₂ ∈ Set.Ioc 0 1 := by
  refine ⟨?_, (gawWeight_mem_Icc hρ.1.le hρ.2 s₁ s₂).2⟩
  rw [gawWeight_def]
  exact pow_pos (sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hρ.2) (sub_lt_self 1 hρ.1) hs₁.ne')) s₂

/-- Convex-combination stability of `wlsCombinedExtrap`. -/
theorem wlsCombinedExtrap_mem_Icc {ω : ℝ} (hω : ω ∈ Set.Icc 0 1) {z v a b : ℝ}
    (hz : z ∈ Set.Icc a b) (hv : v ∈ Set.Icc a b) :
    wlsCombinedExtrap ω z v ∈ Set.Icc a b := by
  rw [wlsCombinedExtrap_def]
  have h1 : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2
  refine ⟨?_, ?_⟩
  · calc a = ω * a + (1 - ω) * a := by ring
      _ ≤ ω * z + (1 - ω) * v := add_le_add (mul_le_mul_of_nonneg_left hz.1 hω.1)
          (mul_le_mul_of_nonneg_left hv.1 h1)
  · calc ω * z + (1 - ω) * v ≤ ω * b + (1 - ω) * b :=
          add_le_add (mul_le_mul_of_nonneg_left hz.2 hω.1) (mul_le_mul_of_nonneg_left hv.2 h1)
      _ = b := by ring

/-- Unconditional convex-combination property of `wlsGawExtrap`. -/
theorem wlsGawExtrap_mem_Icc (R r r0 m s₁ s₂ : ℕ) (x u : ℕ → ℝ) (xStar ε : ℝ) :
    wlsGawExtrap R r r0 m s₁ s₂ x u xStar ε ∈
      Set.Icc (min (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0)))
        (max (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0))) := by
  rw [wlsGawExtrap_def]
  have hρ := gawRho_mem_Icc x u R r0 m ε
  exact wlsCombinedExtrap_mem_Icc (gawWeight_mem_Icc hρ.1 hρ.2 s₁ s₂)
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

/-- Constant reproduction of `wlsGawExtrap` when `r ≤ R` and `StrictMonoOn x (Set.Icc 0 R)`. -/
theorem wlsGawExtrap_const {R r : ℕ} (hr : r ≤ R) (r0 m s₁ s₂ : ℕ) {x : ℕ → ℝ}
    (hx : StrictMonoOn x (Set.Icc 0 R)) (c xStar ε : ℝ) :
    wlsGawExtrap R r r0 m s₁ s₂ x (fun _ ↦ c) xStar ε = c := by
  rw [wlsGawExtrap_def, wlsExtrap_const hr hx c xStar, wlsCombinedExtrap_self]

/-- Exact equivalence between the explicit WLS-GAW blend and `wlsGawExtrap`. -/
theorem wlsCombinedExtrap_eq_wlsGawExtrap (R r r0 m s₁ s₂ : ℕ) (x u : ℕ → ℝ) (xStar ε : ℝ) :
    wlsCombinedExtrap (gawWeight (gawRho x u R r0 m ε) s₁ s₂) (wlsExtrap R r x u xStar)
        (u (greedyLeft x R xStar 0)) =
      wlsGawExtrap R r r0 m s₁ s₂ x u xStar ε :=
  (wlsGawExtrap_def R r r0 m s₁ s₂ x u xStar ε).symm

/-- Bundled verification of the five-step WLS-GAW algorithm when `r ≤ R`, `r0 ≤ R`,
`StrictMonoOn x (Set.Icc 0 R)`, and `0 < ε`. -/
theorem wlsGaw_five_step_algorithm {R r r0 m s₁ s₂ : ℕ} (hr : r ≤ R) (hr0 : r0 ≤ R)
    {x : ℕ → ℝ} (hx : StrictMonoOn x (Set.Icc 0 R)) (u : ℕ → ℝ) (xStar : ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    let i₀ := greedyLeft x R xStar 0
    let zStar := wlsExtrap R r x u xStar
    let ω := gawWeight (gawRho x u R r0 m ε) s₁ s₂
    (i₀ ≤ R ∧ ∀ j ≤ R, |x i₀ - xStar| ≤ |x j - xStar|) ∧
      ((vandermondeRect R r x).IsLeastSquaresSol
        (WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)) (wlsPolyCoeff R r x u) ∧
        ∀ a : EuclideanSpace ℝ (Fin (r + 1)),
          (vandermondeRect R r x).IsLeastSquaresSol
            (WithLp.toLp 2 (fun i : Fin (R + 1) ↦ u i.1)) a → a = wlsPolyCoeff R r x u) ∧
      (∀ j ∈ Finset.Icc 0 (R - r0), 0 ≤ localSubSmoothInd x u r0 j) ∧
      (0 ≤ ω ∧ ω ≤ 1 ∧ (0 < s₁ → 0 < ω)) ∧
      wlsCombinedExtrap ω zStar (u i₀) = wlsGawExtrap R r r0 m s₁ s₂ x u xStar ε := by
  refine ⟨greedyLeft_zero_closest x R xStar,
    ⟨wlsPolyCoeff_isLeastSquaresSol R r x u,
      fun a ha ↦ (wls_isLeastSquaresSol_iff_eq hr hx u a).mp ha⟩,
    fun j hj ↦ localSubSmoothInd_nonneg_of_strictMonoOn u hx
      (by have := (Finset.mem_Icc.mp hj).2; omega),
    ?_, (wlsGawExtrap_def R r r0 m s₁ s₂ x u xStar ε).symm⟩
  have hρ := gawRho_mem_Ioc_of_pos u (m := m) hr0 hx hε
  have hω := gawWeight_mem_Icc hρ.1.le hρ.2 s₁ s₂
  exact ⟨hω.1, hω.2, fun hs₁ ↦ (gawWeight_mem_Ioc_of_pos hρ hs₁ s₂).1⟩

/-- General error decomposition for WLS-GAW in terms of `wlsExtrap` and the reference jump. -/
theorem wlsGawExtrap_error_le (R r r0 m s₁ s₂ : ℕ) (x u : ℕ → ℝ) (xStar ε target : ℝ) :
    let ω := gawWeight (gawRho x u R r0 m ε) s₁ s₂
    |wlsGawExtrap R r r0 m s₁ s₂ x u xStar ε - target| ≤
      |wlsExtrap R r x u xStar - target| +
        (1 - ω) * |u (greedyLeft x R xStar 0) - wlsExtrap R r x u xStar| := by
  have hρ := gawRho_mem_Icc x u R r0 m ε
  have hω := gawWeight_mem_Icc hρ.1 hρ.2 s₁ s₂
  simpa only [wlsGawExtrap_def] using
    wlsCombinedExtrap_error_le hω (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0)) target

/-- Convex-combination stability of `wlsTunedUwExtrap` when `r0 ≤ R`, `StrictMonoOn x
(Set.Icc 0 R)`, and `0 < ε`. -/
theorem wlsTunedUwExtrap_mem_Icc {R r r0 s₁ s₂ : ℕ} (hr0 : r0 ≤ R) (lam : ℝ)
    {x : ℕ → ℝ} (hx : StrictMonoOn x (Set.Icc 0 R)) (u : ℕ → ℝ) (xStar : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    wlsTunedUwExtrap R r r0 s₁ s₂ lam x u xStar ε ∈
      Set.Icc (min (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0)))
        (max (wlsExtrap R r x u xStar) (u (greedyLeft x R xStar 0))) := by
  have h0 : 0 ≤ minLocalSmoothInd x u R r0 := by
    rw [minLocalSmoothInd_def]; split_ifs
    exact Finset.le_inf' _ _ fun j hj ↦
      localSubSmoothInd_nonneg_of_strictMonoOn u hx (by have := (Finset.mem_Icc.mp hj).2; omega)
  have hle : minLocalSmoothInd x u R r0 ≤ avgLocalSmoothInd x u R r0 :=
    minLocalSmoothInd_le_avgLocalSmoothInd x u R r0
  have hω0 := uwWeight_mem_Icc (add_nonneg h0 hε.le) (add_le_add hle le_rfl)
    (add_pos_of_nonneg_of_pos (h0.trans hle) hε) s₁ s₂
  have hω := tunedWeight_mem_Icc lam hω0.1 hω0.2
  rw [wlsTunedUwExtrap_def]
  exact wlsCombinedExtrap_mem_Icc hω ⟨min_le_left _ _, le_max_left _ _⟩
    ⟨min_le_right _ _, le_max_right _ _⟩

/-- Joint intended-domain non-vacuity for the default WLS-GAW parameters `(R, r, r0, s₁, s₂, m) =
(8, 4, 2, 2, 1, 2)` on the smooth non-polynomial profile `Real.sin` and uniform mesh
`x j = j / 100` (`h = 1 / 100`, `xStar = -1 / 100`, `ε = 1 / 10^6`). -/
theorem wlsGaw_default_params_nonvacuous :
    let R := 8; let r := 4; let r0 := 2; let s₁ := 2; let s₂ := 1; let m := 2
    let x : ℕ → ℝ := fun j ↦ (j : ℝ) * (1 / 100 : ℝ)
    let u : ℕ → ℝ := fun j ↦ Real.sin (x j)
    let xStar : ℝ := -(1 / 100 : ℝ)
    let ε : ℝ := (1 / 1000000 : ℝ)
    let V₀ := vandermondeRect R r (fun j : ℕ ↦ (j : ℝ))
    (2 * r0 ≤ R ∧ r ≤ R ∧ 0 < s₁) ∧
      StrictMonoOn x (Set.Icc 0 R) ∧
      Function.Injective (vandermondeRect R r x).mulVec ∧
      ((vandermondeRect R r x)ᴴ * vandermondeRect R r x).PosDef ∧
      (vandermondeRect R r x).pinv * vandermondeRect R r x = 1 ∧
      greedyLeft x R xStar 0 = 0 ∧
      gawWeight (gawRho x u R r0 m ε) s₁ s₂ ∈ Set.Ioc 0 1 ∧
      wlsGawExtrap R r r0 m s₁ s₂ x u xStar ε ∈
        Set.Icc (min (wlsExtrap R r x u xStar) (u 0))
          (max (wlsExtrap R r x u xStar) (u 0)) ∧
      |wlsExtrap R r x u xStar - Real.sin xStar| ≤
        ((1 + Real.sqrt 5 * ‖V₀.pinv‖ * 3) * (4096 / 15 : ℝ)) * (1 / 100 : ℝ) ^ 5 := by
  intro R r r0 s₁ s₂ m x u xStar ε V₀
  have hh : (0 : ℝ) < (1 / 100 : ℝ) := by norm_num
  have hx : ∀ j ≤ R, x j = 0 + (j : ℝ) * (1 / 100 : ℝ) := fun j _ ↦ by dsimp [x]; ring
  have hmono : StrictMonoOn x (Set.Icc 0 R) := fun i _ j _ hij ↦ by
    dsimp [x]; have : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij; nlinarith
  have hleft : greedyLeft x R xStar 0 = 0 := by
    rw [greedyLeft_zero]
    refine le_antisymm (greedyNextIdx_le_of_eq ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le R)⟩
      (Finset.left_mem_Icc.mpr (Nat.zero_le R)) ?_) (Nat.zero_le _)
    have h0le := greedyNextIdx_dist_le (x := x) (xStar := xStar)
      ⟨0, Finset.left_mem_Icc.mpr (Nat.zero_le R)⟩ (Finset.left_mem_Icc.mpr (Nat.zero_le R))
    have hle0 : |x 0 - xStar| ≤ |x (greedyNextIdx x xStar (Finset.Icc 0 R)) - xStar| := by
      have hk0 : (0 : ℝ) ≤ (greedyNextIdx x xStar (Finset.Icc 0 R) : ℝ) := Nat.cast_nonneg _
      dsimp [x, xStar]; rw [abs_of_nonneg (by norm_num), abs_of_nonneg (by linarith)]; linarith
    exact le_antisymm hle0 h0le
  have hpow := wlsExtrap_smooth_error_le_pow (R := R) (r := r) (x := x) (x₀ := 0)
    (h := (1 / 100 : ℝ)) (M := 1) (B := 1) (by decide) hh hx xStar
    (by dsimp [xStar]; norm_num) Real.contDiff_sin.contDiffOn
    (fun ξ _ ↦ Real.abs_iteratedDeriv_sin_le_one (r + 1) ξ)
  have hnorm9 : Real.sqrt (R + 1 : ℝ) = 3 := by
    rw [show (R + 1 : ℝ) = 3 ^ 2 by dsimp [R]; norm_num, Real.sqrt_sq (by norm_num)]
  have hnorm5 : Real.sqrt (r + 1 : ℝ) = Real.sqrt 5 := by congr 1; dsimp [r]; norm_num
  have hmax1 : max (1 : ℝ) 1 = 1 := max_self 1
  have hmax8 : max (R : ℝ) 1 = 8 := max_eq_left (by dsimp [R]; norm_num)
  have hfac : ((r + 1)! : ℝ) = 120 := by dsimp [r]; norm_num
  rw [hnorm9, hnorm5, hmax1, hmax8, hfac] at hpow
  have hcalc : ((1 + Real.sqrt 5 * ‖V₀.pinv‖ * 1 ^ r * 3) * 1 * 8 ^ (r + 1) / 120) *
      (1 / 100 : ℝ) ^ (r + 1) =
      ((1 + Real.sqrt 5 * ‖V₀.pinv‖ * 3) * (4096 / 15 : ℝ)) * (1 / 100 : ℝ) ^ 5 := by
    dsimp [r]; norm_num; ring
  refine ⟨⟨by decide, by decide, by decide⟩, hmono,
    vandermondeRect_mulVec_injective (by decide) hmono,
    posDef_conjTranspose_mul_self_vandermondeRect (by decide) hmono,
    pinv_mul_vandermondeRect (by decide) hmono, hleft,
    gawWeight_mem_Ioc_of_pos (gawRho_mem_Ioc_of_pos u (by decide) hmono (by norm_num))
      (by decide) s₂,
    ?_, hpow.trans_eq hcalc⟩
  simpa [hleft] using wlsGawExtrap_mem_Icc R r r0 m s₁ s₂ x u xStar ε

end WlsGawAndNonVacuity

end Papers.arxiv_2501_17106
