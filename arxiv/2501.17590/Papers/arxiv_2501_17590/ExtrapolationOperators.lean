module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA
   Airfoil Profiles", arXiv:2501.17590 (v1), https://arxiv.org/abs/2501.17590v1, DOI:
   https://doi.org/10.1007/978-3-319-63082-3_6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteDifference.Stencil
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Scale-Invariant Weighted Least-Squares Boundary Extrapolation Operators

This module formalizes the Section 3 boundary extrapolation operators of
Antonio Baeza, Pep Mulet, and David Zorío, *High Order Extrapolation Techniques for WENO
Finite-Difference Schemes Applied to NACA Airfoil Profiles* (`arXiv:2501.17590v1`), proved under
standard Lean axioms.

On an `(R + 1)`-node uniform stencil `x_j = x₀ + j h` (`0 < h`), the extrapolation operator blends
a degree-`r` discrete least-squares polynomial `p` (`r ≤ R`) with a closest-node fallback `u_{j₀}`
via a scale- and translation-invariant global average weight `ω` assembled from substencil
smoothness indicators `I_k` (`0 ≤ k ≤ R - r₀`).

## Main declarations

* **Uniform stencil and closest node**: `uniformStencilNode`, `IsClosestStencilIndex`,
  `closestStencilIndex`, `isClosestStencilIndex_uniformStencilNode_left`,
  `isClosestStencilIndex_uniformStencilNode_right`, `closestStencilIndex_uniformStencilNode_affine`.
* **Substencil Lagrange polynomials and Erratum 1 counterexamples**: `substencilIndex`,
  `substencilNode`, `substencilPoly`, `existsUnique_substencilPoly`, `substencilPoly_eval_affine`,
  `not_exists_degreeLE_zero_interp_linear`, `not_exists_degreeLE_two_interp_all_substencils`.
* **Smoothness indicators**: `smoothnessIndicator`, `smoothnessIndicator_eq_sum_derivative`,
  `smoothnessIndicator_eq_zero_one`, `smoothnessIndicator_eq_zero_iff`,
  `exists_smoothnessIndicator_quadDiff_bounds`, `smoothnessIndicator_uniformStencilNode`.
* **Discrete least-squares polynomial**: `leastSquaresResidualSq`, `IsLeastSquaresPoly`,
  `stencilVandermonde`, `leastSquaresPoly`, `posDef_transpose_mul_stencilVandermonde`,
  `isLeastSquaresPoly_iff_normal_eq`, `existsUnique_isLeastSquaresPoly`,
  `leastSquaresPoly_poly_reproduction`, `leastSquaresPoly_eq_lagrange_interpolate`,
  `leastSquaresPoly_uniformStencilNode_eval_affine`.
* **Global average weight and blended extrapolation**: `critOrder`, `globalAverageWeight`,
  `globalAverageWeight_denom_eq_sq_add_dispersion`, `globalAverageWeight_pos`,
  `globalAverageWeight_le_one`, `globalAverageWeight_eq_one_iff`, `globalAverageWeight_mul_left`,
  `globalAverageWeight_le_card_sq_mul_div`, `one_sub_globalAverageWeight_le_dispersion`,
  `stencilGlobalWeight`, `weightedExtrapolation`, `weightedExtrapolation_mem_Icc`,
  `weightedExtrapolation_affine`, `weightedExtrapolation_affine_reproduction`.

## Source correspondence

* `BMZ18.tex`, Section 1 (line 126) and Section 3
  (lines 272–311): uniform stencil and closest index `j_0` (lines 272–277),
  substencil polynomials `p_k` and smoothness indicators `I_k` (lines 278–283), least-squares
  polynomial `p` (lines 285–288), critical exponent `c_s` (line 302), global average weight `ω`
  (lines 293–295), and blended extrapolation `u_* = ω p(x_*) + (1 - ω) u_{j_0}` (line 305, written
  `u_{i_0}`).

## Formalization Notes

* **Substencil polynomial degree and node-index typos (`BMZ18.tex`, Section 3, lines 282–283,
  `arXiv:2501.17590v1`)**: Lines 282–283 define `p_k` as *"the polynomial of degree at most `k`
  such that `p_k(x_{i+j}) = u_{i+j}` for `0 ≤ j ≤ r_0`, `0 ≤ i ≤ R - r_0`."* On `(R, r, r_0) =
  (8, 4, 2)` and any uniform stencil (`0 < h`), `k = 0` admits no degree-`0` interpolant of
  `u_j = x_j` (`not_exists_degreeLE_zero_interp_linear`), and simultaneous quantification over
  `0 ≤ i ≤ R - r_0` admits no degree-`2` interpolant of `u_m = x_m^3`
  (`not_exists_degreeLE_two_interp_all_substencils`). Repairing `"degree at most k"` to
  `"degree at most r_0"` and fixing `i = k` yields `substencilPoly` (`existsUnique_substencilPoly`).
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2501_17590

/-! ### 1. Uniform Stencil and Closest Stencil Node -/

/-- The `j`-th node `x₀ + j * h` of a uniform `(R + 1)`-point stencil starting at `x₀`. -/
def uniformStencilNode (R : ℕ) (x₀ h : ℝ) (j : Fin (R + 1)) : ℝ := x₀ + (j : ℝ) * h

/-- Definitional formula for `uniformStencilNode`. -/
theorem uniformStencilNode_def (R : ℕ) (x₀ h : ℝ) (j : Fin (R + 1)) :
    uniformStencilNode R x₀ h j = x₀ + (j : ℝ) * h := by unfold uniformStencilNode; rfl

/-- Evaluating `uniformStencilNode` at `0` yields the left endpoint `x₀`. -/
@[simp, grind =]
theorem uniformStencilNode_zero (R : ℕ) (x₀ h : ℝ) :
    uniformStencilNode R x₀ h 0 = x₀ := by simp [uniformStencilNode]

/-- Evaluating `uniformStencilNode` at `Fin.last R` yields the right endpoint `x₀ + R * h`. -/
@[simp, grind =]
theorem uniformStencilNode_last (R : ℕ) (x₀ h : ℝ) :
    uniformStencilNode R x₀ h (Fin.last R) = x₀ + (R : ℝ) * h := by simp [uniformStencilNode]

/-- On the canonical unit stencil `(x₀, h) = (0, 1)`, the `j`-th node is `(j : ℝ)`. -/
@[simp, grind =]
theorem uniformStencilNode_zero_one (R : ℕ) (j : Fin (R + 1)) :
    uniformStencilNode R 0 1 j = (j : ℝ) := by simp [uniformStencilNode]

/-- For `r ≤ R`, the node at index `⟨r, _⟩` equals `x₀ + r * h`. -/
theorem uniformStencilNode_of_le {R r : ℕ} (hr : r ≤ R) (x₀ h : ℝ) :
    uniformStencilNode R x₀ h ⟨r, Nat.lt_succ_of_le hr⟩ = x₀ + (r : ℝ) * h := by
  simp [uniformStencilNode]

/-- For positive spacing `0 < h`, `uniformStencilNode R x₀ h` is strictly increasing. -/
theorem strictMono_uniformStencilNode (R : ℕ) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    StrictMono (uniformStencilNode R x₀ h) := fun _ _ hij ↦ by
  simpa only [uniformStencilNode, add_comm] using
    add_lt_add_right (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh) x₀

/-- For positive spacing `0 < h`, `uniformStencilNode R x₀ h` is injective. -/
theorem injective_uniformStencilNode (R : ℕ) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    Function.Injective (uniformStencilNode R x₀ h) :=
  (strictMono_uniformStencilNode R x₀ hh).injective

/-- Predicate asserting that stencil index `j₀` minimizes `|x j - xStar|` over `Fin (R + 1)`. -/
def IsClosestStencilIndex {R : ℕ} (x : Fin (R + 1) → ℝ) (xStar : ℝ) (j₀ : Fin (R + 1)) : Prop :=
  ∀ j : Fin (R + 1), |x j₀ - xStar| ≤ |x j - xStar|

/-- Definitional characterization of `IsClosestStencilIndex`. -/
theorem isClosestStencilIndex_def {R : ℕ} (x : Fin (R + 1) → ℝ) (xStar : ℝ) (j₀ : Fin (R + 1)) :
    IsClosestStencilIndex x xStar j₀ ↔ ∀ j : Fin (R + 1), |x j₀ - xStar| ≤ |x j - xStar| := Iff.rfl

@[grind =]
theorem isClosestStencilIndex_iff {R : ℕ} {x : Fin (R + 1) → ℝ} {xStar : ℝ} {j₀ : Fin (R + 1)} :
    IsClosestStencilIndex x xStar j₀ ↔ ∀ j : Fin (R + 1), |x j₀ - xStar| ≤ |x j - xStar| := Iff.rfl

/-- Canonical deterministic selector returning the smallest stencil index `j₀ : Fin (R + 1)`
attaining the minimum distance `|x j₀ - xStar|`. -/
noncomputable def closestStencilIndex :
    {R : ℕ} → (x : Fin (R + 1) → ℝ) → (xStar : ℝ) → Fin (R + 1)
  | 0, _, _ => 0
  | R + 1, x, xStar =>
    let jPrev := (closestStencilIndex (fun i : Fin (R + 1) ↦ x i.castSucc) xStar).castSucc
    if |x jPrev - xStar| ≤ |x (Fin.last (R + 1)) - xStar| then jPrev else Fin.last (R + 1)

/-- Base-case characterization of `closestStencilIndex` on a single-node stencil `Fin 1`. -/
@[simp, grind =]
theorem closestStencilIndex_zero (x : Fin 1 → ℝ) (xStar : ℝ) :
    closestStencilIndex x xStar = 0 := by unfold closestStencilIndex; rfl

/-- Recursive characterization of `closestStencilIndex` on `Fin (R + 2)`. -/
theorem closestStencilIndex_succ (R : ℕ) (x : Fin (R + 2) → ℝ) (xStar : ℝ) :
    closestStencilIndex x xStar =
      let jPrev := (closestStencilIndex (fun i : Fin (R + 1) ↦ x i.castSucc) xStar).castSucc
      if |x jPrev - xStar| ≤ |x (Fin.last (R + 1)) - xStar| then jPrev else Fin.last (R + 1) := by
  conv_lhs => unfold closestStencilIndex

/-- `closestStencilIndex x xStar` always minimizes `j ↦ |x j - xStar|` over the stencil. -/
theorem isClosestStencilIndex_closestStencilIndex {R : ℕ} (x : Fin (R + 1) → ℝ) (xStar : ℝ) :
    IsClosestStencilIndex x xStar (closestStencilIndex x xStar) := by
  induction R with
  | zero => intro j; rw [closestStencilIndex_zero, Fin.eq_zero j]
  | succ R ih =>
    have ih' := ih (fun i : Fin (R + 1) ↦ x i.castSucc)
    rw [closestStencilIndex_succ]; dsimp only
    split_ifs with hle
    · exact Fin.lastCases hle (fun i ↦ ih' i)
    · exact Fin.lastCases le_rfl (fun i ↦ (le_of_not_ge hle).trans (ih' i))

/-- Deterministic tie-breaking: `closestStencilIndex x xStar` is at most any minimizer `j₀`. -/
theorem closestStencilIndex_le_of_isClosestStencilIndex {R : ℕ} {x : Fin (R + 1) → ℝ} {xStar : ℝ}
    {j₀ : Fin (R + 1)} (hj₀ : IsClosestStencilIndex x xStar j₀) :
    closestStencilIndex x xStar ≤ j₀ := by
  induction R with
  | zero => exact Fin.zero_le j₀
  | succ R ih =>
    rw [closestStencilIndex_succ]; dsimp only
    split_ifs with hle
    · refine Fin.lastCases (fun _ ↦ Fin.le_last _) (fun i hj_cast ↦ ?_) j₀ hj₀
      exact Fin.castSucc_le_castSucc_iff.mpr (ih fun k ↦ hj_cast k.castSucc)
    · refine Fin.lastCases (fun _ ↦ le_rfl) (fun i hj_cast ↦ False.elim ?_) j₀ hj₀
      exact hle ((isClosestStencilIndex_closestStencilIndex (fun k ↦ x k.castSucc) xStar i).trans
        (hj_cast (Fin.last (R + 1))))

/-- For `0 < h` and `xStar ≤ x₀`, `0` is the unique closest stencil index. -/
theorem isClosestStencilIndex_uniformStencilNode_left {R : ℕ} {x₀ h xStar : ℝ} (hh : 0 < h)
    (hxStar : xStar ≤ x₀) (j₀ : Fin (R + 1)) :
    IsClosestStencilIndex (uniformStencilNode R x₀ h) xStar j₀ ↔ j₀ = 0 := by
  refine ⟨fun hj₀ ↦ ?_, fun h0 ↦ h0 ▸ fun j ↦ ?_⟩
  · by_contra hne
    have hjh : 0 < (j₀ : ℝ) * h := mul_pos (Nat.cast_pos.mpr (Fin.pos_iff_ne_zero.mpr hne)) hh
    have hle := hj₀ 0
    rw [uniformStencilNode_zero, uniformStencilNode_def,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hle; linarith
  · have hjh : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh.le
    rw [uniformStencilNode_zero, uniformStencilNode_def,
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith

/-- For `0 < h` and `xStar ≤ x₀`, `closestStencilIndex` selects the left boundary index `0`. -/
theorem closestStencilIndex_uniformStencilNode_left {R : ℕ} {x₀ h xStar : ℝ} (hh : 0 < h)
    (hxStar : xStar ≤ x₀) : closestStencilIndex (uniformStencilNode R x₀ h) xStar = 0 :=
  (isClosestStencilIndex_uniformStencilNode_left hh hxStar _).mp
    (isClosestStencilIndex_closestStencilIndex _ _)

/-- For `0 < h` and `x₀ + R * h ≤ xStar`, `Fin.last R` is the unique closest stencil index. -/
theorem isClosestStencilIndex_uniformStencilNode_right {R : ℕ} {x₀ h xStar : ℝ} (hh : 0 < h)
    (hxStar : x₀ + (R : ℝ) * h ≤ xStar) (j₀ : Fin (R + 1)) :
    IsClosestStencilIndex (uniformStencilNode R x₀ h) xStar j₀ ↔ j₀ = Fin.last R := by
  refine ⟨fun hj₀ ↦ ?_, fun hlast ↦ hlast ▸ fun j ↦ ?_⟩
  · by_contra hne
    have hmul : (j₀ : ℝ) * h < (R : ℝ) * h := mul_lt_mul_of_pos_right
      (Nat.cast_lt.mpr (lt_of_le_of_ne (Fin.le_last j₀) (Fin.val_ne_of_ne hne))) hh
    have hle := hj₀ (Fin.last R)
    rw [uniformStencilNode_last, uniformStencilNode_def,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hle; linarith
  · have hmul : (j : ℝ) * h ≤ (R : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Fin.le_last j)) hh.le
    rw [uniformStencilNode_last, uniformStencilNode_def,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith

/-- For `0 < h` and `x₀ + R * h ≤ xStar`, `closestStencilIndex` selects `Fin.last R`. -/
theorem closestStencilIndex_uniformStencilNode_right {R : ℕ} {x₀ h xStar : ℝ} (hh : 0 < h)
    (hxStar : x₀ + (R : ℝ) * h ≤ xStar) :
    closestStencilIndex (uniformStencilNode R x₀ h) xStar = Fin.last R :=
  (isClosestStencilIndex_uniformStencilNode_right hh hxStar _).mp
    (isClosestStencilIndex_closestStencilIndex _ _)

/-- Affine invariance of `closestStencilIndex` on uniform stencils (`0 < h`). -/
theorem closestStencilIndex_uniformStencilNode_affine (R : ℕ) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (θ : ℝ) :
    closestStencilIndex (uniformStencilNode R x₀ h) (x₀ + θ * h) =
      closestStencilIndex (uniformStencilNode R 0 1) θ := by
  induction R with
  | zero => rfl
  | succ R ih =>
    have hcast_eq : (fun i : Fin (R + 1) ↦ uniformStencilNode (R + 1) x₀ h i.castSucc) =
        uniformStencilNode R x₀ h := by ext i; simp [uniformStencilNode, Fin.val_castSucc]
    have hcast_std : (fun i : Fin (R + 1) ↦ uniformStencilNode (R + 1) 0 1 i.castSucc) =
        uniformStencilNode R 0 1 := by ext i; simp [uniformStencilNode, Fin.val_castSucc]
    have hdist : ∀ j : Fin (R + 2),
        |uniformStencilNode (R + 1) x₀ h j - (x₀ + θ * h)| =
          h * |uniformStencilNode (R + 1) 0 1 j - θ| := fun j ↦ by
      rw [uniformStencilNode_def, uniformStencilNode_zero_one]
      rw [show x₀ + (j : ℝ) * h - (x₀ + θ * h) = h * ((j : ℝ) - θ) by ring, abs_mul, abs_of_pos hh]
    rw [closestStencilIndex_succ, closestStencilIndex_succ, hcast_eq, hcast_std, ih]; dsimp only
    exact if_congr (by rw [hdist, hdist, mul_le_mul_iff_right₀ hh]) rfl rfl

/-! ### 2. Substencil Lagrange Polynomials and Source-Discrepancy Counterexamples -/

/-- Embedding of the local node index `j : Fin (r₀ + 1)` of the `k`-th substencil into
`Fin (R + 1)`. -/
def substencilIndex {R r₀ : ℕ} (hr₀ : r₀ ≤ R) (k : Fin (R - r₀ + 1)) (j : Fin (r₀ + 1)) :
    Fin (R + 1) := ⟨k.1 + j.1, by omega⟩

/-- Definitional formula for `substencilIndex`. -/
theorem substencilIndex_def {R r₀ : ℕ} (hr₀ : r₀ ≤ R) (k : Fin (R - r₀ + 1)) (j : Fin (r₀ + 1)) :
    substencilIndex hr₀ k j = ⟨k.1 + j.1, by omega⟩ := by unfold substencilIndex; rfl

@[simp, grind =]
theorem val_substencilIndex {R r₀ : ℕ} (hr₀ : r₀ ≤ R) (k : Fin (R - r₀ + 1)) (j : Fin (r₀ + 1)) :
    (substencilIndex hr₀ k j : ℕ) = k.1 + j.1 := by unfold substencilIndex; rfl

/-- `substencilIndex hr₀ k` is injective in the local node index `j`. -/
theorem injective_substencilIndex {R r₀ : ℕ} (hr₀ : r₀ ≤ R) (k : Fin (R - r₀ + 1)) :
    Function.Injective (substencilIndex hr₀ k) := fun _ _ hij ↦
  Fin.ext (Nat.add_left_cancel (congrArg Fin.val hij))

/-- The `j`-th physical node `x_{k + j}` of the `k`-th substencil. -/
def substencilNode (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (k : Fin (R - r₀ + 1))
    (j : Fin (r₀ + 1)) : ℝ := uniformStencilNode R x₀ h (substencilIndex hr₀ k j)

/-- Definitional formula for `substencilNode`. -/
theorem substencilNode_def (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (k : Fin (R - r₀ + 1))
    (j : Fin (r₀ + 1)) :
    substencilNode R r₀ hr₀ x₀ h k j = uniformStencilNode R x₀ h (substencilIndex hr₀ k j) := by
  unfold substencilNode; rfl

@[simp, grind =]
theorem substencilNode_apply (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (k : Fin (R - r₀ + 1))
    (j : Fin (r₀ + 1)) :
    substencilNode R r₀ hr₀ x₀ h k j = x₀ + ((k.1 + j.1 : ℕ) : ℝ) * h := by
  unfold substencilNode uniformStencilNode substencilIndex; rfl

/-- For `0 < h`, `substencilNode R r₀ hr₀ x₀ h k` is injective. -/
theorem injective_substencilNode (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (k : Fin (R - r₀ + 1)) : Function.Injective (substencilNode R r₀ hr₀ x₀ h k) :=
  (injective_uniformStencilNode R x₀ hh).comp (injective_substencilIndex hr₀ k)

/-- The Lagrange interpolating polynomial `p_k` of degree at most `r₀` on the `k`-th substencil. -/
noncomputable def substencilPoly (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (u : Fin (R + 1) → ℝ)
    (k : Fin (R - r₀ + 1)) : ℝ[X] :=
  Lagrange.interpolate Finset.univ (substencilNode R r₀ hr₀ x₀ h k)
    (fun j ↦ u (substencilIndex hr₀ k j))

/-- Definitional characterization of `substencilPoly`. -/
theorem substencilPoly_def (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (u : Fin (R + 1) → ℝ)
    (k : Fin (R - r₀ + 1)) :
    substencilPoly R r₀ hr₀ x₀ h u k =
      Lagrange.interpolate Finset.univ (substencilNode R r₀ hr₀ x₀ h k)
        (fun j ↦ u (substencilIndex hr₀ k j)) := by
  unfold substencilPoly; rfl

private theorem mem_degreeLE_iff_degree_lt_succ {p : ℝ[X]} {n : ℕ} :
    p ∈ Polynomial.degreeLE ℝ n ↔ p.degree < ((n + 1 : ℕ) : WithBot ℕ) := by
  rw [Polynomial.mem_degreeLE]
  cases p.degree with
  | bot => simp
  | coe d =>
    exact Iff.trans WithBot.coe_le_coe (Iff.trans Nat.lt_succ_iff.symm WithBot.coe_lt_coe.symm)

private theorem comp_affine_mem_degreeLE {n : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n)
    (a b : ℝ) :
    p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b) ∈ Polynomial.degreeLE ℝ n := by
  by_cases hp0 : p = 0
  · subst hp0; simp
  · rw [Polynomial.mem_degreeLE]
    have hφ : (Polynomial.C a * Polynomial.X + Polynomial.C b).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
      exact Polynomial.natDegree_mul_le.trans (by simp)
    have hp_nat := Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
    refine Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr ?_)
    rw [Polynomial.natDegree_comp]; exact (Nat.mul_le_mul hp_nat hφ).trans (Nat.mul_one n).le

/-- `substencilPoly` always belongs to `Polynomial.degreeLE ℝ r₀`. -/
theorem substencilPoly_mem_degreeLE (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (u : Fin (R + 1) → ℝ)
    (k : Fin (R - r₀ + 1)) : substencilPoly R r₀ hr₀ x₀ h u k ∈ Polynomial.degreeLE ℝ r₀ := by
  rw [mem_degreeLE_iff_degree_lt_succ, substencilPoly_def]
  simpa using NumericalAnalysis.degree_lagrange_interpolate_lt
    (substencilNode R r₀ hr₀ x₀ h k) (fun j ↦ u (substencilIndex hr₀ k j))

/-- For `0 < h`, `substencilPoly` interpolates `u` at every node of the `k`-th substencil. -/
@[grind =]
theorem substencilPoly_eval_substencilNode (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) (j : Fin (r₀ + 1)) :
    (substencilPoly R r₀ hr₀ x₀ h u k).eval (substencilNode R r₀ hr₀ x₀ h k j) =
      u (substencilIndex hr₀ k j) :=
  Lagrange.eval_interpolate_at_node _ (injective_substencilNode R r₀ hr₀ x₀ hh k).injOn
    (Finset.mem_univ j)

/-- Characterization of `substencilPoly` by degree bound and substencil interpolation (`0 < h`). -/
theorem substencilPoly_eq_iff (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) (p : ℝ[X]) :
    (p ∈ Polynomial.degreeLE ℝ r₀ ∧
      ∀ j : Fin (r₀ + 1), p.eval (substencilNode R r₀ hr₀ x₀ h k j) =
        u (substencilIndex hr₀ k j)) ↔ p = substencilPoly R r₀ hr₀ x₀ h u k := by
  have hcard : ((Finset.univ : Finset (Fin (r₀ + 1))).card : WithBot ℕ) =
      ((r₀ + 1 : ℕ) : WithBot ℕ) := by simp
  rw [mem_degreeLE_iff_degree_lt_succ, ← hcard, substencilPoly_def]
  simpa using Lagrange.eq_interpolate_iff (s := Finset.univ)
    (fun j ↦ u (substencilIndex hr₀ k j))
    (injective_substencilNode R r₀ hr₀ x₀ hh k).injOn (f := p)

/-- Uniqueness helper: any `p ∈ Polynomial.degreeLE ℝ r₀` matching `u` on the `k`-th substencil
equals `substencilPoly` (`0 < h`). -/
theorem substencilPoly_eq_of_eval (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ r₀)
    (heval : ∀ j : Fin (r₀ + 1), p.eval (substencilNode R r₀ hr₀ x₀ h k j) =
      u (substencilIndex hr₀ k j)) : p = substencilPoly R r₀ hr₀ x₀ h u k :=
  (substencilPoly_eq_iff R r₀ hr₀ x₀ hh u k p).mp ⟨hp, heval⟩

/-- Existence and uniqueness of the degree-`≤ r₀` substencil interpolating polynomial (`0 < h`). -/
theorem existsUnique_substencilPoly (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) :
    ∃! p : ℝ[X], p ∈ Polynomial.degreeLE ℝ r₀ ∧
      ∀ j : Fin (r₀ + 1), p.eval (substencilNode R r₀ hr₀ x₀ h k j) =
        u (substencilIndex hr₀ k j) :=
  ⟨substencilPoly R r₀ hr₀ x₀ h u k, ⟨substencilPoly_mem_degreeLE R r₀ hr₀ x₀ h u k,
    substencilPoly_eval_substencilNode R r₀ hr₀ x₀ hh u k⟩,
    fun _ ⟨hp, heval⟩ ↦ substencilPoly_eq_of_eval R r₀ hr₀ x₀ hh u k hp heval⟩

/-- Exact polynomial reproduction of `substencilPoly` on `Polynomial.degreeLE ℝ r₀` (`0 < h`). -/
theorem substencilPoly_poly_reproduction (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ r₀) (k : Fin (R - r₀ + 1)) :
    substencilPoly R r₀ hr₀ x₀ h (fun i ↦ q.eval (uniformStencilNode R x₀ h i)) k = q :=
  (substencilPoly_eq_of_eval R r₀ hr₀ x₀ hh _ k hq (fun _ ↦ rfl)).symm

/-- Constant reproduction of `substencilPoly` for `0 < h`. -/
theorem substencilPoly_const (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (c : ℝ)
    (k : Fin (R - r₀ + 1)) : substencilPoly R r₀ hr₀ x₀ h (fun _ ↦ c) k = Polynomial.C c := by
  have hc : Polynomial.C c ∈ Polynomial.degreeLE ℝ r₀ :=
    Polynomial.mem_degreeLE.mpr
      (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
  simpa using substencilPoly_poly_reproduction R r₀ hr₀ x₀ hh hc k

/-- Additivity of `substencilPoly` in the nodal data vector. -/
@[simp, grind =]
theorem substencilPoly_add (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (u v : Fin (R + 1) → ℝ)
    (k : Fin (R - r₀ + 1)) :
    substencilPoly R r₀ hr₀ x₀ h (u + v) k =
      substencilPoly R r₀ hr₀ x₀ h u k + substencilPoly R r₀ hr₀ x₀ h v k :=
  (Lagrange.interpolate Finset.univ (substencilNode R r₀ hr₀ x₀ h k)).map_add _ _

/-- Scalar homogeneity of `substencilPoly` in the nodal data vector. -/
@[simp, grind =]
theorem substencilPoly_smul (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h c : ℝ) (u : Fin (R + 1) → ℝ)
    (k : Fin (R - r₀ + 1)) :
    substencilPoly R r₀ hr₀ x₀ h (c • u) k = c • substencilPoly R r₀ hr₀ x₀ h u k :=
  (Lagrange.interpolate Finset.univ (substencilNode R r₀ hr₀ x₀ h k)).map_smul c _

/-- Negation equivariance of `substencilPoly` in the nodal data vector. -/
@[simp, grind =]
theorem substencilPoly_neg (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (u : Fin (R + 1) → ℝ)
    (k : Fin (R - r₀ + 1)) :
    substencilPoly R r₀ hr₀ x₀ h (-u) k = -substencilPoly R r₀ hr₀ x₀ h u k :=
  (Lagrange.interpolate Finset.univ (substencilNode R r₀ hr₀ x₀ h k)).map_neg _

/-- Shifting all nodal values by `c` adds `Polynomial.C c` to `substencilPoly` (`0 < h`). -/
theorem substencilPoly_add_const (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin (R + 1) → ℝ) (c : ℝ) (k : Fin (R - r₀ + 1)) :
    substencilPoly R r₀ hr₀ x₀ h (fun i ↦ u i + c) k =
      substencilPoly R r₀ hr₀ x₀ h u k + Polynomial.C c := by
  change substencilPoly R r₀ hr₀ x₀ h (u + fun _ ↦ c) k = _
  rw [substencilPoly_add, substencilPoly_const R r₀ hr₀ x₀ hh c k]

/-- Exact affine composition representation of `substencilPoly` (`0 < h`). -/
theorem substencilPoly_eq_comp_zero_one (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) :
    substencilPoly R r₀ hr₀ x₀ h u k =
      (substencilPoly R r₀ hr₀ 0 1 u k).comp
        (Polynomial.C h⁻¹ * Polynomial.X + Polynomial.C (-h⁻¹ * x₀)) := by
  refine (substencilPoly_eq_of_eval R r₀ hr₀ x₀ hh u k
    (comp_affine_mem_degreeLE (substencilPoly_mem_degreeLE R r₀ hr₀ 0 1 u k) _ _) fun j ↦ ?_).symm
  rw [Polynomial.eval_comp]
  have harg : (Polynomial.C h⁻¹ * Polynomial.X + Polynomial.C (-h⁻¹ * x₀)).eval
      (substencilNode R r₀ hr₀ x₀ h k j) = substencilNode R r₀ hr₀ 0 1 k j := by
    simp only [substencilNode_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, zero_add, mul_one]
    field_simp [hh.ne']; ring
  rw [harg]; exact substencilPoly_eval_substencilNode R r₀ hr₀ 0 zero_lt_one u k j

/-- Affine rescaling identity for `substencilPoly`: evaluating `p_k` on `(x₀, h)` at `x₀ + τ * h`
equals evaluating `p_k` on `(0, 1)` at `τ`. -/
theorem substencilPoly_eval_affine (R r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) (τ : ℝ) :
    (substencilPoly R r₀ hr₀ x₀ h u k).eval (x₀ + τ * h) =
      (substencilPoly R r₀ hr₀ 0 1 u k).eval τ := by
  rw [substencilPoly_eq_comp_zero_one R r₀ hr₀ x₀ hh u k, Polynomial.eval_comp]; congr 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [hh.ne']; ring

/-- Counterexample to the literal `"degree at most k"` wording at `k = 0` on
`(R, r, r₀) = (8, 4, 2)` and smooth linear data `u_i = x_i` (`0 < h`). -/
theorem not_exists_degreeLE_zero_interp_linear (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ¬ ∃ p : ℝ[X], p ∈ Polynomial.degreeLE ℝ 0 ∧
      ∀ j : Fin 3, p.eval (uniformStencilNode 8 x₀ h ⟨j.1, by omega⟩) =
        uniformStencilNode 8 x₀ h ⟨j.1, by omega⟩ := by
  rintro ⟨p, hp, heval⟩
  have hpC := Polynomial.eq_C_of_degree_le_zero (Polynomial.mem_degreeLE.mp hp)
  have h0 := heval 0; have h1 := heval 1
  rw [hpC, Polynomial.eval_C] at h0 h1
  simp only [uniformStencilNode_def, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero,
    Fin.val_one, Nat.cast_one, one_mul] at h0 h1
  linarith

/-- Counterexample to simultaneous quantification over all `0 ≤ i ≤ R - r₀` on
`(R, r, r₀) = (8, 4, 2)` and smooth cubic data `u_m = x_m ^ 3` (`0 < h`). -/
theorem not_exists_degreeLE_two_interp_all_substencils (x₀ : ℝ) {h : ℝ} (hh : 0 < h) :
    ¬ ∃ p : ℝ[X], p ∈ Polynomial.degreeLE ℝ 2 ∧
      ∀ (i : Fin 7) (j : Fin 3),
        p.eval (uniformStencilNode 8 x₀ h ⟨i.1 + j.1, by omega⟩) =
          (uniformStencilNode 8 x₀ h ⟨i.1 + j.1, by omega⟩) ^ 3 := by
  rintro ⟨p, hp, heval⟩
  let v : Fin 4 → ℝ := fun m ↦ uniformStencilNode 8 x₀ h ⟨m.1, by omega⟩
  have hv_inj : Function.Injective v := fun a b hab ↦
    Fin.ext (congrArg (Fin.val : Fin 9 → ℕ) (injective_uniformStencilNode 8 x₀ hh hab))
  have hp_lt : p.degree < ((Finset.univ : Finset (Fin 4)).card : WithBot ℕ) := by
    have hp3 : p.degree < ((3 : ℕ) : WithBot ℕ) := mem_degreeLE_iff_degree_lt_succ.mp hp
    simpa only [Finset.card_univ, Fintype.card_fin] using
      hp3.trans (by exact_mod_cast (by decide : 3 < 4))
  have hX3_lt :
      (Polynomial.X ^ 3 : ℝ[X]).degree < ((Finset.univ : Finset (Fin 4)).card : WithBot ℕ) := by
    rw [Polynomial.degree_X_pow]; simpa only [Finset.card_univ, Fintype.card_fin] using
      (by exact_mod_cast (by decide : 3 < 4) : ((3 : ℕ) : WithBot ℕ) < ((4 : ℕ) : WithBot ℕ))
  have heq : p = (Polynomial.X ^ 3 : ℝ[X]) := by
    refine Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hv_inj.injOn hp_lt hX3_lt
      fun m _ ↦ ?_
    rw [Polynomial.eval_pow, Polynomial.eval_X]
    fin_cases m
    · exact heval 0 0
    · exact heval 0 1
    · exact heval 0 2
    · exact heval 1 2
  subst heq
  exact absurd (WithBot.coe_le_coe.mp (by simpa using Polynomial.mem_degreeLE.mp hp)) (by decide)

/-! ### 3. Substencil Smoothness Indicators and Quadratic-Difference Norm Equivalence -/

/-- The substencil smoothness indicator
`I_k = (1 / r) * ∑_{ℓ = 1}^{r₀} ∫_{x₀}^{x₀ + r h} h^{2 ℓ - 1} (p_k^{(ℓ)}(x))^2 dx`. -/
noncomputable def smoothnessIndicator (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) : ℝ :=
  (1 / (r : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 r₀, ∫ x in x₀..(x₀ + (r : ℝ) * h),
    h ^ (2 * ℓ - 1) * (iteratedDeriv ℓ (fun t ↦ (substencilPoly R r₀ hr₀ x₀ h u k).eval t) x) ^ 2

/-- Definitional formula for `smoothnessIndicator`. -/
theorem smoothnessIndicator_def (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (u : Fin (R + 1) → ℝ)
    (k : Fin (R - r₀ + 1)) : smoothnessIndicator R r r₀ hr₀ x₀ h u k =
      (1 / (r : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 r₀, ∫ x in x₀..(x₀ + (r : ℝ) * h),
        h ^ (2 * ℓ - 1) *
          (iteratedDeriv ℓ (fun t ↦ (substencilPoly R r₀ hr₀ x₀ h u k).eval t) x) ^ 2 := by
  unfold smoothnessIndicator; rfl

/-- Formal-derivative integral formula for `smoothnessIndicator` via `Polynomial.derivative^[ℓ]`. -/
theorem smoothnessIndicator_eq_sum_derivative (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) : smoothnessIndicator R r r₀ hr₀ x₀ h u k =
      (1 / (r : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 r₀, ∫ x in x₀..(x₀ + (r : ℝ) * h),
        h ^ (2 * ℓ - 1) *
          ((Polynomial.derivative^[ℓ] (substencilPoly R r₀ hr₀ x₀ h u k)).eval x) ^ 2 := by
  simp_rw [smoothnessIndicator_def, NumericalAnalysis.iteratedDeriv_polynomial_eval]

/-- Nonnegativity of `smoothnessIndicator` whenever `0 ≤ h`. -/
theorem smoothnessIndicator_nonneg (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) :
    0 ≤ smoothnessIndicator R r r₀ hr₀ x₀ h u k :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ intervalIntegral.integral_nonneg
    (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg r) hh))
    fun _ _ ↦ mul_nonneg (pow_nonneg hh _) (sq_nonneg _))

private theorem derivative_iterate_C_of_pos {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (c : ℝ) :
    Polynomial.derivative^[ℓ] (Polynomial.C c) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hℓ)
  rw [Function.iterate_succ_apply, Polynomial.derivative_C]; clear hℓ
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Polynomial.derivative_zero]

private theorem derivative_iterate_add {ℓ : ℕ} (p q : ℝ[X]) :
    Polynomial.derivative^[ℓ] (p + q) =
      Polynomial.derivative^[ℓ] p + Polynomial.derivative^[ℓ] q := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_add,
      Function.iterate_succ_apply', Function.iterate_succ_apply']

private theorem derivative_iterate_smul {ℓ : ℕ} (c : ℝ) (p : ℝ[X]) :
    Polynomial.derivative^[ℓ] (c • p) = c • Polynomial.derivative^[ℓ] p := by
  induction ℓ with
  | zero => rfl
  | succ ℓ ih =>
    rw [Function.iterate_succ_apply', ih, Polynomial.derivative_smul, Function.iterate_succ_apply']

private theorem derivative_iterate_comp_affine (a b : ℝ) :
    ∀ (ℓ : ℕ) (p : ℝ[X]),
      Polynomial.derivative^[ℓ] (p.comp (Polynomial.C a * Polynomial.X + Polynomial.C b)) =
        Polynomial.C (a ^ ℓ) *
          (Polynomial.derivative^[ℓ] p).comp (Polynomial.C a * Polynomial.X + Polynomial.C b)
  | 0, p => by simp
  | ℓ + 1, p => by
    rw [Function.iterate_succ_apply', derivative_iterate_comp_affine a b ℓ p,
      Polynomial.derivative_C_mul, Polynomial.derivative_comp, Polynomial.derivative_add,
      Polynomial.derivative_C_mul, Polynomial.derivative_X, Polynomial.derivative_C, mul_one,
      add_zero, Function.iterate_succ_apply', pow_succ, map_mul]; ring

/-- Constant-shift invariance of `smoothnessIndicator` for `0 < h`. -/
theorem smoothnessIndicator_add_const (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (u : Fin (R + 1) → ℝ) (c : ℝ) (k : Fin (R - r₀ + 1)) :
    smoothnessIndicator R r r₀ hr₀ x₀ h (fun i ↦ u i + c) k =
      smoothnessIndicator R r r₀ hr₀ x₀ h u k := by
  rw [smoothnessIndicator_eq_sum_derivative, smoothnessIndicator_eq_sum_derivative]
  refine congrArg ((1 / (r : ℝ)) * ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  rw [substencilPoly_add_const R r₀ hr₀ x₀ hh u c k, derivative_iterate_add,
    derivative_iterate_C_of_pos (Finset.mem_Icc.mp hℓ).1 c, add_zero]

/-- Quadratic homogeneity of `smoothnessIndicator` under scalar multiplication of `u`. -/
@[simp, grind =]
theorem smoothnessIndicator_smul (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h c : ℝ)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) :
    smoothnessIndicator R r r₀ hr₀ x₀ h (c • u) k =
      c ^ 2 * smoothnessIndicator R r r₀ hr₀ x₀ h u k := by
  rw [smoothnessIndicator_eq_sum_derivative, smoothnessIndicator_eq_sum_derivative, mul_left_comm]
  refine congrArg ((1 / (r : ℝ)) * ·) (Eq.trans (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    (Finset.mul_sum _ _ _).symm)
  rw [substencilPoly_smul, derivative_iterate_smul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_; rw [Polynomial.eval_smul, smul_eq_mul]; ring

/-- Negation invariance of `smoothnessIndicator`. -/
@[simp, grind =]
theorem smoothnessIndicator_neg (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) :
    smoothnessIndicator R r r₀ hr₀ x₀ h (-u) k = smoothnessIndicator R r r₀ hr₀ x₀ h u k := by
  rw [show (-u) = (-1 : ℝ) • u by ext i; simp, smoothnessIndicator_smul]; ring

/-- Exact scale and translation invariance of `smoothnessIndicator` for any `x₀ : ℝ` and `0 < h`. -/
theorem smoothnessIndicator_eq_zero_one (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) :
    smoothnessIndicator R r r₀ hr₀ x₀ h u k = smoothnessIndicator R r r₀ hr₀ 0 1 u k := by
  rw [smoothnessIndicator_eq_sum_derivative, smoothnessIndicator_eq_sum_derivative]
  refine congrArg ((1 / (r : ℝ)) * ·) (Finset.sum_congr rfl fun ℓ hℓ ↦ ?_)
  have hℓ1 : 1 ≤ ℓ := (Finset.mem_Icc.mp hℓ).1
  let p₀ := substencilPoly R r₀ hr₀ 0 1 u k
  let f : ℝ → ℝ := fun x ↦
    h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] (substencilPoly R r₀ hr₀ x₀ h u k)).eval x) ^ 2
  change ∫ x in x₀..(x₀ + (r : ℝ) * h), f x = _
  have hbounds : ∫ x in x₀..(x₀ + (r : ℝ) * h), f x =
      ∫ x in (x₀ + h * 0)..(x₀ + h * (r : ℝ)), f x := by congr 1 <;> ring
  have hchange := intervalIntegral.smul_integral_comp_add_mul (f := f) (a := (0 : ℝ))
    (b := (r : ℝ)) h x₀
  rw [smul_eq_mul] at hchange
  rw [hbounds, ← hchange, ← intervalIntegral.integral_const_mul]
  simp only [zero_add, mul_one]; refine intervalIntegral.integral_congr fun τ _ ↦ ?_; dsimp only [f]
  rw [substencilPoly_eq_comp_zero_one R r₀ hr₀ x₀ hh u k,
    derivative_iterate_comp_affine h⁻¹ (-h⁻¹ * x₀) ℓ p₀, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_comp]
  have harg : (Polynomial.C h⁻¹ * Polynomial.X + Polynomial.C (-h⁻¹ * x₀)).eval (x₀ + h * τ) =
      τ := by simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]; field_simp [hh.ne']; ring
  have hpow : h * (h ^ (2 * ℓ - 1) * (h⁻¹ ^ ℓ) ^ 2) = 1 := by
    calc h * (h ^ (2 * ℓ - 1) * (h⁻¹ ^ ℓ) ^ 2)
        = (h ^ (2 * ℓ - 1) * h) * h⁻¹ ^ (2 * ℓ) := by rw [← pow_mul]; ring
      _ = h ^ (2 * ℓ) * h⁻¹ ^ (2 * ℓ) := by rw [← pow_succ, show 2 * ℓ - 1 + 1 = 2 * ℓ by omega]
      _ = (h * h⁻¹) ^ (2 * ℓ) := by rw [← mul_pow]
      _ = 1 := by rw [mul_inv_cancel₀ hh.ne', one_pow]
  rw [harg, one_pow, one_mul]
  calc h * (h ^ (2 * ℓ - 1) * (h⁻¹ ^ ℓ * (Polynomial.derivative^[ℓ] p₀).eval τ) ^ 2)
      = (h * (h ^ (2 * ℓ - 1) * (h⁻¹ ^ ℓ) ^ 2)) * ((Polynomial.derivative^[ℓ] p₀).eval τ) ^ 2 := by
          ring
    _ = ((Polynomial.derivative^[ℓ] p₀).eval τ) ^ 2 := by rw [hpow, one_mul]

private theorem poly_eq_zero_of_integral_sq_eq_zero {b : ℝ} (hb : 0 < b) {q : ℝ[X]}
    (hint : ∫ x in (0 : ℝ)..b, (q.eval x) ^ 2 = 0) : q = 0 := by
  have hzero_on : ∀ c ∈ Set.Icc (0 : ℝ) b, q.eval c = 0 := fun c hc ↦ by
    by_contra hne
    have hpos : 0 < ∫ x in (0 : ℝ)..b, (q.eval x) ^ 2 := intervalIntegral.integral_pos hb
      ((q.continuous.pow 2).continuousOn) (fun x _ ↦ sq_nonneg _) ⟨c, hc, sq_pos_of_ne_zero hne⟩
    linarith
  let N := q.natDegree + 1; let v : Fin N → ℝ := fun m ↦ ((m : ℝ) / (N : ℝ)) * b
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hv_inj : Function.Injective v := fun _ _ hij ↦
    Fin.ext (Nat.cast_injective ((div_left_inj₀ hN_pos.ne').mp (mul_right_cancel₀ hb.ne' hij)))
  have hdeg : q.degree < ((Finset.univ : Finset (Fin N)).card : WithBot ℕ) := by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact Polynomial.degree_le_natDegree.trans_lt
      (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self q.natDegree))
  refine Polynomial.eq_zero_of_degree_lt_of_eval_index_eq_zero Finset.univ hv_inj.injOn hdeg
    fun m _ ↦ hzero_on (v m) ⟨by positivity, ?_⟩
  have hdiv_le : (m : ℝ) / (N : ℝ) ≤ 1 :=
    (div_le_one hN_pos).mpr (Nat.cast_le.mpr (Nat.le_of_lt m.isLt))
  nlinarith

/-- Exact vanishing characterization: for `0 < h`, `1 ≤ r`, `1 ≤ r₀`, `smoothnessIndicator`
vanishes iff `u` is constant across the `k`-th substencil. -/
theorem smoothnessIndicator_eq_zero_iff (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ} (hh : 0 < h)
    (hr : 1 ≤ r) (hr₀_pos : 1 ≤ r₀) (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)) :
    smoothnessIndicator R r r₀ hr₀ x₀ h u k = 0 ↔
      ∀ j : Fin (r₀ + 1), u (substencilIndex hr₀ k j) = u (substencilIndex hr₀ k 0) := by
  rw [smoothnessIndicator_eq_zero_one R r r₀ hr₀ x₀ hh u k]
  refine ⟨fun hzero ↦ ?_, fun hconst ↦ ?_⟩
  · rw [smoothnessIndicator_eq_sum_derivative] at hzero
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
    have hsum_zero := (mul_eq_zero.mp hzero).resolve_left (one_div_ne_zero hr_pos.ne')
    have h1_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ intervalIntegral.integral_nonneg
      (by positivity) fun _ _ ↦ by positivity)).mp hsum_zero 1
      (Finset.mem_Icc.mpr ⟨le_rfl, hr₀_pos⟩)
    simp only [zero_add, mul_one, one_pow, one_mul, Function.iterate_one] at h1_zero
    have hpC := Polynomial.eq_C_of_derivative_eq_zero
      (poly_eq_zero_of_integral_sq_eq_zero hr_pos h1_zero)
    intro j
    have hj := substencilPoly_eval_substencilNode R r₀ hr₀ 0 zero_lt_one u k j
    have h0 := substencilPoly_eval_substencilNode R r₀ hr₀ 0 zero_lt_one u k 0
    rw [hpC, Polynomial.eval_C] at hj h0; exact hj.symm.trans h0
  · have hp_eq : substencilPoly R r₀ hr₀ 0 1 u k =
        substencilPoly R r₀ hr₀ 0 1 (fun _ ↦ u (substencilIndex hr₀ k 0)) k :=
      Lagrange.interpolate_eq_of_values_eq_on _ _ fun j _ ↦ hconst j
    rw [smoothnessIndicator_eq_sum_derivative, hp_eq,
      substencilPoly_const R r₀ hr₀ 0 zero_lt_one _ k]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun ℓ hℓ ↦ ?_)
    rw [derivative_iterate_C_of_pos (Finset.mem_Icc.mp hℓ).1]; simp

private def cumSumStencil {R r₀ : ℕ} (k : Fin (R - r₀ + 1))
    (δ : EuclideanSpace ℝ (Fin r₀)) (i : Fin (R + 1)) : ℝ :=
  if k.1 ≤ i.1 ∧ i.1 ≤ k.1 + r₀ then ∑ m : Fin r₀, if m.1 < i.1 - k.1 then δ.ofLp m else 0
  else 0

private theorem cumSumStencil_substencilIndex {R r₀ : ℕ} (hr₀ : r₀ ≤ R) (k : Fin (R - r₀ + 1))
    (δ : EuclideanSpace ℝ (Fin r₀)) (j : Fin (r₀ + 1)) :
    cumSumStencil k δ (substencilIndex hr₀ k j) =
      ∑ m : Fin r₀, if m.1 < j.1 then δ.ofLp m else 0 := by
  have hcond : k.1 ≤ (substencilIndex hr₀ k j).1 ∧ (substencilIndex hr₀ k j).1 ≤ k.1 + r₀ := by
    rw [val_substencilIndex]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left (Nat.le_of_lt_succ j.isLt) _⟩
  unfold cumSumStencil
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h, val_substencilIndex, Nat.add_sub_cancel_left]

private theorem cumSumStencil_smul {R r₀ : ℕ} (k : Fin (R - r₀ + 1)) (c : ℝ)
    (δ : EuclideanSpace ℝ (Fin r₀)) :
    cumSumStencil (R := R) k (c • δ) = c • cumSumStencil (R := R) k δ := by
  ext i; simp only [cumSumStencil, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_; split_ifs <;> simp
  · simp

private theorem sum_ite_lt_succ {r₀ : ℕ} (g : Fin r₀ → ℝ) {n : ℕ} (hn : n < r₀) :
    (∑ m : Fin r₀, if m.1 < n + 1 then g m else 0) =
      (∑ m : Fin r₀, if m.1 < n then g m else 0) + g ⟨n, hn⟩ := by
  let m₀ : Fin r₀ := ⟨n, hn⟩
  have hsingle : g m₀ = ∑ m : Fin r₀, if m = m₀ then g m else 0 := by
    rw [Finset.sum_eq_single m₀]; · simp
    · intro m _ h; simp [h]
    · intro h; exact absurd (Finset.mem_univ m₀) h
  rw [hsingle, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun m _ ↦ ?_
  by_cases h1 : m.1 < n
  · have hne : m ≠ m₀ := fun h ↦ by simp [h, m₀] at h1
    simp [h1, hne, show m.1 < n + 1 by omega]
  · by_cases h2 : m = m₀
    · subst h2; simp [m₀]
    · have hnot : ¬ (m.1 < n + 1) := by have := Fin.val_ne_of_ne h2; simp only [m₀] at this; omega
      simp [h1, h2, hnot]

private theorem telescoping_substencil_sum {R r₀ : ℕ} (hr₀ : r₀ ≤ R) (u : Fin (R + 1) → ℝ)
    (k : Fin (R - r₀ + 1)) (j : Fin (r₀ + 1)) :
    (∑ m : Fin r₀,
        if m.1 < j.1 then u ⟨k.1 + m.1 + 1, by omega⟩ - u ⟨k.1 + m.1, by omega⟩ else 0) +
      u (substencilIndex hr₀ k 0) = u (substencilIndex hr₀ k j) := by
  rcases j with ⟨n, hn⟩
  induction n with
  | zero => simp [substencilIndex]
  | succ n ih =>
    have hn_lt : n < r₀ + 1 := by omega
    rw [sum_ite_lt_succ _ (by omega), add_right_comm, ih hn_lt]
    have hsub0 : u (substencilIndex hr₀ k ⟨n, hn_lt⟩) +
        (u ⟨k.1 + n + 1, by omega⟩ - u ⟨k.1 + n, by omega⟩) = u ⟨k.1 + n + 1, by omega⟩ := by
      simp [substencilIndex]
    rw [hsub0]; exact congrArg u (Fin.ext (Nat.add_assoc k.1 n 1))

private theorem continuous_smoothnessIndicator_cumSum (R r r₀ : ℕ) (hr₀ : r₀ ≤ R)
    (k : Fin (R - r₀ + 1)) :
    Continuous (fun δ : EuclideanSpace ℝ (Fin r₀) ↦
      smoothnessIndicator R r r₀ hr₀ 0 1 (cumSumStencil k δ) k) := by
  let B : Fin (r₀ + 1) → ℝ[X] :=
    fun j ↦ Lagrange.basis Finset.univ (substencilNode R r₀ hr₀ 0 1 k) j
  have hrep : ∀ δ : EuclideanSpace ℝ (Fin r₀),
      smoothnessIndicator R r r₀ hr₀ 0 1 (cumSumStencil k δ) k =
        (1 / (r : ℝ)) * ∑ ℓ ∈ Finset.Icc 1 r₀,
          ∑ p : Fin (r₀ + 1) × Fin (r₀ + 1),
            (cumSumStencil k δ (substencilIndex hr₀ k p.1) *
              cumSumStencil k δ (substencilIndex hr₀ k p.2)) *
            ∫ x in (0 : ℝ)..(0 + (r : ℝ) * 1),
              (Polynomial.derivative^[ℓ] (B p.1)).eval x *
                (Polynomial.derivative^[ℓ] (B p.2)).eval x := fun δ ↦ by
    rw [smoothnessIndicator_eq_sum_derivative]
    refine congrArg ((1 / (r : ℝ)) * ·) (Finset.sum_congr rfl fun ℓ _ ↦ ?_)
    have heval := NumericalAnalysis.lagrangeInterpLinearMap_derivative_iterate_eval
      (substencilNode R r₀ hr₀ 0 1 k) (fun j ↦ cumSumStencil k δ (substencilIndex hr₀ k j)) ℓ
    have hsq : ∀ x : ℝ, (1 : ℝ) ^ (2 * ℓ - 1) *
          ((Polynomial.derivative^[ℓ]
            (substencilPoly R r₀ hr₀ 0 1 (cumSumStencil k δ) k)).eval x) ^ 2 =
        ∑ p : Fin (r₀ + 1) × Fin (r₀ + 1),
          (cumSumStencil k δ (substencilIndex hr₀ k p.1) *
            cumSumStencil k δ (substencilIndex hr₀ k p.2)) *
          ((Polynomial.derivative^[ℓ] (B p.1)).eval x *
            (Polynomial.derivative^[ℓ] (B p.2)).eval x) := fun x ↦ by
      have hx : (Polynomial.derivative^[ℓ]
            (substencilPoly R r₀ hr₀ 0 1 (cumSumStencil k δ) k)).eval x =
          ∑ j : Fin (r₀ + 1), cumSumStencil k δ (substencilIndex hr₀ k j) *
            (Polynomial.derivative^[ℓ] (B j)).eval x := by
        rw [substencilPoly_def, ← NumericalAnalysis.lagrangeInterpLinearMap_apply]; exact heval x
      rw [one_pow, one_mul, hx, sq, Finset.sum_mul, ← Finset.univ_product_univ, Finset.sum_product]
      refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j₂ _ ↦ by ring
    simp_rw [hsq]
    rw [intervalIntegral.integral_finsetSum (fun p _ ↦
      (((Polynomial.derivative^[ℓ] (B p.1)).continuous.mul
        (Polynomial.derivative^[ℓ] (B p.2)).continuous).const_mul _).intervalIntegrable _ _)]
    refine Finset.sum_congr rfl fun p _ ↦ intervalIntegral.integral_const_mul _ _
  have hcont_coord : ∀ j : Fin (r₀ + 1),
      Continuous (fun δ : EuclideanSpace ℝ (Fin r₀) ↦
        cumSumStencil k δ (substencilIndex hr₀ k j)) := fun j ↦ by
    simp_rw [cumSumStencil_substencilIndex hr₀ k _ j]
    refine continuous_finsetSum _ fun m _ ↦ ?_
    by_cases hmj : m.1 < j.1
    · simpa [hmj] using PiLp.continuous_apply 2 (fun _ : Fin r₀ ↦ ℝ) m
    · simpa [hmj] using continuous_const
  rw [funext hrep]
  exact continuous_const.mul (continuous_finsetSum _ fun _ _ ↦ continuous_finsetSum _ fun p _ ↦
    ((hcont_coord p.1).mul (hcont_coord p.2)).mul continuous_const)

private theorem exists_quadDiff_bounds_single_k (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (hr : 1 ≤ r)
    (hr₀_pos : 1 ≤ r₀) (k : Fin (R - r₀ + 1)) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ δ : EuclideanSpace ℝ (Fin r₀),
      α * ‖δ‖ ^ 2 ≤ smoothnessIndicator R r r₀ hr₀ 0 1 (cumSumStencil k δ) k ∧
      smoothnessIndicator R r r₀ hr₀ 0 1 (cumSumStencil k δ) k ≤ β * ‖δ‖ ^ 2 := by
  let Q : EuclideanSpace ℝ (Fin r₀) → ℝ :=
    fun δ ↦ smoothnessIndicator R r r₀ hr₀ 0 1 (cumSumStencil k δ) k
  let S : Set (EuclideanSpace ℝ (Fin r₀)) := Metric.sphere 0 1
  have hS_ne : S.Nonempty := ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero (by omega)⟩ 1,
    by simp [S, PiLp.norm_single]⟩
  have hQ_cont : Continuous Q := continuous_smoothnessIndicator_cumSum R r r₀ hr₀ k
  have hQ_pos : ∀ δ ∈ S, 0 < Q δ := fun δ hδ ↦ by
    have hnorm : ‖δ‖ = 1 := by simpa [S] using hδ
    refine lt_of_le_of_ne (smoothnessIndicator_nonneg R r r₀ hr₀ 0 zero_le_one _ k) fun hzero ↦ ?_
    have hconst := (smoothnessIndicator_eq_zero_iff R r r₀ hr₀ 0 zero_lt_one hr hr₀_pos _ k).mp
      hzero.symm
    have hδ0 : δ = 0 := by
      ext m
      have hj1 := hconst ⟨m.1 + 1, by omega⟩; have hj0 := hconst ⟨m.1, by omega⟩
      rw [cumSumStencil_substencilIndex, cumSumStencil_substencilIndex] at hj1 hj0
      dsimp only [Fin.val_mk] at hj1 hj0; rw [sum_ite_lt_succ δ.ofLp m.isLt] at hj1
      have hval0 : δ.ofLp m = 0 := by linarith
      simpa using hval0
    rw [hδ0, norm_zero] at hnorm; exact zero_ne_one hnorm
  obtain ⟨δ_min, hδ_min_S, hmin⟩ := (isCompact_sphere 0 1).exists_isMinOn hS_ne hQ_cont.continuousOn
  obtain ⟨δ_max, hδ_max_S, hmax⟩ := (isCompact_sphere 0 1).exists_isMaxOn hS_ne hQ_cont.continuousOn
  refine ⟨Q δ_min, Q δ_max, hQ_pos δ_min hδ_min_S, hQ_pos δ_max hδ_max_S, fun δ ↦ ?_⟩
  change Q δ_min * ‖δ‖ ^ 2 ≤ Q δ ∧ Q δ ≤ Q δ_max * ‖δ‖ ^ 2
  by_cases hδ0 : δ = 0
  · subst hδ0
    have hQ0 : Q 0 = 0 := by
      dsimp only [Q]; rw [show (0 : EuclideanSpace ℝ (Fin r₀)) = (0 : ℝ) • 0 by simp,
        cumSumStencil_smul, smoothnessIndicator_smul]; ring
    rw [hQ0]; simp
  · have hnorm_pos : 0 < ‖δ‖ := norm_pos_iff.mpr hδ0
    let uδ : EuclideanSpace ℝ (Fin r₀) := ‖δ‖⁻¹ • δ
    have huδ_S : uδ ∈ S := by simp [S, uδ, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hscale : Q δ = ‖δ‖ ^ 2 * Q uδ := by
      have hδ_eq : δ = ‖δ‖ • uδ := by simp [uδ, smul_smul, mul_inv_cancel₀ hnorm_pos.ne']
      conv_lhs => rw [hδ_eq]; dsimp only [Q]; rw [cumSumStencil_smul, smoothnessIndicator_smul]
    have hlo := mul_le_mul_of_nonneg_left (hmin huδ_S) (sq_nonneg ‖δ‖)
    have hhi := mul_le_mul_of_nonneg_left (hmax huδ_S) (sq_nonneg ‖δ‖)
    rw [hscale]; exact ⟨by linarith, by linarith⟩

/-- Uniform two-sided quadratic-difference norm equivalence across all `x₀`, `h > 0`, `u`, and
substencil indices `k` (`1 ≤ r`, `1 ≤ r₀`, `r₀ ≤ R`). -/
theorem exists_smoothnessIndicator_quadDiff_bounds (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (hr : 1 ≤ r)
    (hr₀_pos : 1 ≤ r₀) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧
      ∀ (x₀ h : ℝ), 0 < h → ∀ (u : Fin (R + 1) → ℝ) (k : Fin (R - r₀ + 1)),
        α * (∑ j : Fin r₀, (u ⟨k.1 + j.1 + 1, by omega⟩ - u ⟨k.1 + j.1, by omega⟩) ^ 2) ≤
          smoothnessIndicator R r r₀ hr₀ x₀ h u k ∧
        smoothnessIndicator R r r₀ hr₀ x₀ h u k ≤
          β * (∑ j : Fin r₀, (u ⟨k.1 + j.1 + 1, by omega⟩ - u ⟨k.1 + j.1, by omega⟩) ^ 2) := by
  classical
  choose αk βk hαk_pos hβk_pos hbounds using exists_quadDiff_bounds_single_k R r r₀ hr₀ hr hr₀_pos
  let sα := (Finset.univ : Finset (Fin (R - r₀ + 1))).image αk
  let sβ := (Finset.univ : Finset (Fin (R - r₀ + 1))).image βk
  have hsα_ne : sα.Nonempty := Finset.univ_nonempty.image αk
  let α := sα.min' hsα_ne; let β := sβ.max' (Finset.univ_nonempty.image βk)
  have hα_pos : 0 < α := (Finset.lt_min'_iff sα hsα_ne).mpr fun y hy ↦ by
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact hαk_pos k
  have hβ_pos : 0 < β := lt_of_lt_of_le (hβk_pos 0)
    (Finset.le_max' sβ (βk 0) (Finset.mem_image_of_mem βk (Finset.mem_univ 0)))
  refine ⟨α, β, hα_pos, hβ_pos, fun x₀ h hh u k ↦ ?_⟩
  let δu : EuclideanSpace ℝ (Fin r₀) :=
    WithLp.toLp 2 fun j : Fin r₀ ↦ u ⟨k.1 + j.1 + 1, by omega⟩ - u ⟨k.1 + j.1, by omega⟩
  have hnorm_sq :
      ‖δu‖ ^ 2 = ∑ j : Fin r₀, (u ⟨k.1 + j.1 + 1, by omega⟩ - u ⟨k.1 + j.1, by omega⟩) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ by simp [δu]
  have hp_eq : substencilPoly R r₀ hr₀ 0 1 u k =
      substencilPoly R r₀ hr₀ 0 1
        (fun i ↦ cumSumStencil k δu i + u (substencilIndex hr₀ k 0)) k :=
    Lagrange.interpolate_eq_of_values_eq_on _ _ fun j _ ↦ by
      dsimp only; rw [cumSumStencil_substencilIndex]
      exact (telescoping_substencil_sum hr₀ u k j).symm
  have hI_eq : smoothnessIndicator R r r₀ hr₀ x₀ h u k =
      smoothnessIndicator R r r₀ hr₀ 0 1 (cumSumStencil k δu) k := by
    rw [smoothnessIndicator_eq_zero_one R r r₀ hr₀ x₀ hh u k,
      ← smoothnessIndicator_add_const R r r₀ hr₀ 0 zero_lt_one (cumSumStencil k δu)
          (u (substencilIndex hr₀ k 0)) k,
      smoothnessIndicator_eq_sum_derivative, smoothnessIndicator_eq_sum_derivative, hp_eq]
  have hα_le : α ≤ αk k := Finset.min'_le sα (αk k) (Finset.mem_image_of_mem αk (Finset.mem_univ k))
  have hβ_le : βk k ≤ β := Finset.le_max' sβ (βk k) (Finset.mem_image_of_mem βk (Finset.mem_univ k))
  have hk_bound := hbounds k δu; rw [hI_eq, ← hnorm_sq]
  exact ⟨(mul_le_mul_of_nonneg_right hα_le (sq_nonneg ‖δu‖)).trans hk_bound.1,
    hk_bound.2.trans (mul_le_mul_of_nonneg_right hβ_le (sq_nonneg ‖δu‖))⟩

/-! ### 4. Discrete Polynomial Least Squares -/

/-- Squared discrete `ℓ²` residual `∑_{i = 0}^R (q(x_i) - u_i) ^ 2` on stencil `x`. -/
def leastSquaresResidualSq {R : ℕ} (x u : Fin (R + 1) → ℝ) (q : ℝ[X]) : ℝ :=
  ∑ i : Fin (R + 1), (q.eval (x i) - u i) ^ 2

/-- Definitional formula for `leastSquaresResidualSq`. -/
theorem leastSquaresResidualSq_def {R : ℕ} (x u : Fin (R + 1) → ℝ) (q : ℝ[X]) :
    leastSquaresResidualSq x u q = ∑ i : Fin (R + 1), (q.eval (x i) - u i) ^ 2 := by
  unfold leastSquaresResidualSq; rfl

/-- `leastSquaresResidualSq` is always nonnegative. -/
theorem leastSquaresResidualSq_nonneg {R : ℕ} (x u : Fin (R + 1) → ℝ) (q : ℝ[X]) :
    0 ≤ leastSquaresResidualSq x u q := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Variational predicate asserting that `p ∈ Polynomial.degreeLE ℝ r` minimizes
`leastSquaresResidualSq x u` over `Polynomial.degreeLE ℝ r`. -/
def IsLeastSquaresPoly {R : ℕ} (r : ℕ) (x u : Fin (R + 1) → ℝ) (p : ℝ[X]) : Prop :=
  p ∈ Polynomial.degreeLE ℝ r ∧
    ∀ q ∈ Polynomial.degreeLE ℝ r, leastSquaresResidualSq x u p ≤ leastSquaresResidualSq x u q

/-- Definitional characterization of `IsLeastSquaresPoly`. -/
theorem isLeastSquaresPoly_def {R : ℕ} (r : ℕ) (x u : Fin (R + 1) → ℝ) (p : ℝ[X]) :
    IsLeastSquaresPoly r x u p ↔ p ∈ Polynomial.degreeLE ℝ r ∧
      ∀ q ∈ Polynomial.degreeLE ℝ r, leastSquaresResidualSq x u p ≤ leastSquaresResidualSq x u q :=
  Iff.rfl

@[grind =]
theorem isLeastSquaresPoly_iff {R : ℕ} {r : ℕ} {x u : Fin (R + 1) → ℝ} {p : ℝ[X]} :
    IsLeastSquaresPoly r x u p ↔ p ∈ Polynomial.degreeLE ℝ r ∧
      ∀ q ∈ Polynomial.degreeLE ℝ r, leastSquaresResidualSq x u p ≤ leastSquaresResidualSq x u q :=
  Iff.rfl

/-- Rectangular `(R + 1) × (r + 1)` Vandermonde design matrix with `(i, m)`-entry `(x i) ^ m`. -/
def stencilVandermonde {R : ℕ} (r : ℕ) (x : Fin (R + 1) → ℝ) :
    Matrix (Fin (R + 1)) (Fin (r + 1)) ℝ := Matrix.of fun i m ↦ (x i) ^ (m : ℕ)

/-- Definitional formula for `stencilVandermonde`. -/
theorem stencilVandermonde_def {R : ℕ} (r : ℕ) (x : Fin (R + 1) → ℝ) :
    stencilVandermonde r x = Matrix.of fun i (m : Fin (r + 1)) ↦ (x i) ^ (m : ℕ) := by
  unfold stencilVandermonde; rfl

@[simp, grind =]
theorem stencilVandermonde_apply {R : ℕ} (r : ℕ) (x : Fin (R + 1) → ℝ) (i : Fin (R + 1))
    (m : Fin (r + 1)) : stencilVandermonde r x i m = (x i) ^ (m : ℕ) := by
  unfold stencilVandermonde; rfl

/-- Canonical discrete least-squares polynomial of degree at most `r` on stencil `x`, constructed
from the normal-equation solution `c = ((Vᵀ * V)⁻¹ * Vᵀ) *ᵥ u`. -/
noncomputable def leastSquaresPoly {R : ℕ} (r : ℕ) (x u : Fin (R + 1) → ℝ) : ℝ[X] :=
  let V := stencilVandermonde r x; let c := ((Vᵀ * V)⁻¹ * Vᵀ) *ᵥ u
  ∑ m : Fin (r + 1), Polynomial.C (c m) * Polynomial.X ^ (m : ℕ)

/-- Definitional formula for `leastSquaresPoly`. -/
theorem leastSquaresPoly_def {R : ℕ} (r : ℕ) (x u : Fin (R + 1) → ℝ) :
    leastSquaresPoly r x u = let V := stencilVandermonde r x; let c := ((Vᵀ * V)⁻¹ * Vᵀ) *ᵥ u
      ∑ m : Fin (r + 1), Polynomial.C (c m) * Polynomial.X ^ (m : ℕ) := by
  unfold leastSquaresPoly; rfl

private noncomputable def coeffsToPoly {r : ℕ} (c : Fin (r + 1) → ℝ) : ℝ[X] :=
  ∑ m : Fin (r + 1), Polynomial.C (c m) * Polynomial.X ^ (m : ℕ)

private theorem coeffsToPoly_mem_degreeLE {r : ℕ} (c : Fin (r + 1) → ℝ) :
    coeffsToPoly c ∈ Polynomial.degreeLE ℝ r :=
  Polynomial.mem_degreeLE.mpr <| (Polynomial.degree_sum_le _ _).trans <|
    Finset.sup_le_iff.mpr fun m _ ↦ (Polynomial.degree_C_mul_X_pow_le (m : ℕ) (c m)).trans
      (WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ m.isLt))

private theorem coeff_coeffsToPoly {r : ℕ} (c : Fin (r + 1) → ℝ) (m : Fin (r + 1)) :
    (coeffsToPoly c).coeff (m : ℕ) = c m := by
  rw [coeffsToPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
  · simp
  · intro j _ hjm; simp [Fin.val_ne_of_ne hjm.symm]
  · intro hm; exact absurd (Finset.mem_univ m) hm

private theorem coeffsToPoly_coeff_eq {r : ℕ} {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ r) :
    coeffsToPoly (fun m : Fin (r + 1) ↦ q.coeff (m : ℕ)) = q := by
  ext k
  by_cases hk : k < r + 1
  · exact coeff_coeffsToPoly (fun m : Fin (r + 1) ↦ q.coeff (m : ℕ)) ⟨k, hk⟩
  · rw [coeffsToPoly, Polynomial.finsetSum_coeff]
    have hsum : (∑ m : Fin (r + 1),
        (Polynomial.C (q.coeff (m : ℕ)) * Polynomial.X ^ (m : ℕ)).coeff k) = 0 :=
      Finset.sum_eq_zero fun m _ ↦ by simp [show k ≠ (m : ℕ) by omega]
    have hlt_r : (r : WithBot ℕ) < (k : WithBot ℕ) :=
      WithBot.coe_lt_coe.mpr (Nat.lt_of_not_ge (fun hle ↦ hk (Nat.lt_succ_of_le hle)))
    rw [hsum, Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLE.mp hq).trans_lt hlt_r)]

private theorem eval_coeffsToPoly {R r : ℕ} (x : Fin (R + 1) → ℝ) (c : Fin (r + 1) → ℝ)
    (i : Fin (R + 1)) : (coeffsToPoly c).eval (x i) = (stencilVandermonde r x *ᵥ c) i := by
  simp only [coeffsToPoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Matrix.mulVec, dotProduct, stencilVandermonde_apply,
    mul_comm]

private theorem residualSq_coeffsToPoly_eq_norm_sq {R r : ℕ} (x u : Fin (R + 1) → ℝ)
    (c : Fin (r + 1) → ℝ) :
    leastSquaresResidualSq x u (coeffsToPoly c) =
      ‖(stencilVandermonde r x).toEuclideanLin (WithLp.toLp 2 c) - WithLp.toLp 2 u‖ ^ 2 := by
  rw [leastSquaresResidualSq_def, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [eval_coeffsToPoly]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]

/-- `leastSquaresPoly r x u` always belongs to `Polynomial.degreeLE ℝ r`. -/
theorem leastSquaresPoly_mem_degreeLE {R : ℕ} (r : ℕ) (x u : Fin (R + 1) → ℝ) :
    leastSquaresPoly r x u ∈ Polynomial.degreeLE ℝ r := coeffsToPoly_mem_degreeLE _

/-- For `r ≤ R` and injective `x`, multiplication by `stencilVandermonde r x` is injective. -/
theorem mulVec_stencilVandermonde_injective {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) : Function.Injective (stencilVandermonde r x).mulVec := by
  intro c₁ c₂ hmul
  let y : Fin (r + 1) → ℝ := fun m ↦ x ⟨m.1, by omega⟩
  have hy_inj : Function.Injective y := fun a b hab ↦
    Fin.ext (congrArg (Fin.val : Fin (R + 1) → ℕ) (hx hab))
  have hc₁ : (coeffsToPoly c₁).degree < ((Finset.univ : Finset (Fin (r + 1))).card : WithBot ℕ) :=
    by simpa using mem_degreeLE_iff_degree_lt_succ.mp (coeffsToPoly_mem_degreeLE c₁)
  have hc₂ : (coeffsToPoly c₂).degree < ((Finset.univ : Finset (Fin (r + 1))).card : WithBot ℕ) :=
    by simpa using mem_degreeLE_iff_degree_lt_succ.mp (coeffsToPoly_mem_degreeLE c₂)
  have hp_eq : coeffsToPoly c₁ = coeffsToPoly c₂ :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hy_inj.injOn hc₁ hc₂ fun m _ ↦ by
      simpa [y, eval_coeffsToPoly] using congrFun hmul ⟨m.1, by omega⟩
  ext m; rw [← coeff_coeffsToPoly c₁ m, ← coeff_coeffsToPoly c₂ m, hp_eq]

/-- For `r ≤ R` and injective `x`, `(stencilVandermonde r x)ᵀ * stencilVandermonde r x` is
symmetric positive definite. -/
theorem posDef_transpose_mul_stencilVandermonde {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) : ((stencilVandermonde r x)ᵀ * stencilVandermonde r x).PosDef := by
  let V := stencilVandermonde r x
  have hsymm : (Vᵀ * V).IsHermitian := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_conjTranspose_mul_self V
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm fun c hc ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp fun h0 ↦ hc <|
    (mulVec_stencilVandermonde_injective hr hx) (h0.trans (Matrix.mulVec_zero V).symm)
  have hquad : star c ⬝ᵥ ((Vᵀ * V) *ᵥ c) = ∑ j : Fin (R + 1), (V *ᵥ c) j ^ 2 := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.vecMul_conjTranspose, star_star,
      dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ by simp [sq]
  rw [hquad]
  exact Finset.sum_pos' (fun j _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩

/-- For `r ≤ R` and injective `x`, `(stencilVandermonde r x)ᵀ * stencilVandermonde r x` is
invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_stencilVandermonde {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) : IsUnit ((stencilVandermonde r x)ᵀ * stencilVandermonde r x) :=
  (posDef_transpose_mul_stencilVandermonde hr hx).isUnit

/-- Normal-equations characterization of `IsLeastSquaresPoly` via `(Vᵀ * V) *ᵥ c = Vᵀ *ᵥ u`. -/
theorem isLeastSquaresPoly_iff_normal_eq {R : ℕ} (r : ℕ) (x u : Fin (R + 1) → ℝ) (p : ℝ[X]) :
    IsLeastSquaresPoly r x u p ↔ p ∈ Polynomial.degreeLE ℝ r ∧
      ((stencilVandermonde r x)ᵀ * stencilVandermonde r x) *ᵥ
          (fun m : Fin (r + 1) ↦ p.coeff (m : ℕ)) = (stencilVandermonde r x)ᵀ *ᵥ u := by
  let V := stencilVandermonde r x; let b : EuclideanSpace ℝ (Fin (R + 1)) := WithLp.toLp 2 u
  refine ⟨fun ⟨hp, hmin⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hnorm⟩ ↦ ⟨hp, fun q hq ↦ ?_⟩⟩
  · let cp : Fin (r + 1) → ℝ := fun m ↦ p.coeff (m : ℕ)
    have hsol : V.IsLeastSquaresSol b (WithLp.toLp 2 cp) := fun y ↦
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
        rw [← residualSq_coeffsToPoly_eq_norm_sq x u cp,
          ← residualSq_coeffsToPoly_eq_norm_sq x u y.ofLp, coeffsToPoly_coeff_eq hp]
        exact hmin (coeffsToPoly y.ofLp) (coeffsToPoly_mem_degreeLE y.ofLp)
    simpa [V, b, cp, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.isLeastSquaresSol_iff_normal_mulVec (A := V) (b := b) (x := WithLp.toLp 2 cp)).mp hsol
  · let cp : Fin (r + 1) → ℝ := fun m ↦ p.coeff (m : ℕ)
    let cq : Fin (r + 1) → ℝ := fun m ↦ q.coeff (m : ℕ)
    have hsol : V.IsLeastSquaresSol b (WithLp.toLp 2 cp) := by
      rw [Matrix.isLeastSquaresSol_iff_normal_mulVec]
      simpa [V, b, cp, Matrix.conjTranspose_eq_transpose_of_trivial] using hnorm
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hsol (WithLp.toLp 2 cq)) 2
    rwa [← residualSq_coeffsToPoly_eq_norm_sq x u cp,
      ← residualSq_coeffsToPoly_eq_norm_sq x u cq,
      coeffsToPoly_coeff_eq hp, coeffsToPoly_coeff_eq hq] at hsq

/-- For `r ≤ R` and injective `x`, `leastSquaresPoly r x u` satisfies `IsLeastSquaresPoly r x u`. -/
theorem isLeastSquaresPoly_leastSquaresPoly {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) (u : Fin (R + 1) → ℝ) :
    IsLeastSquaresPoly r x u (leastSquaresPoly r x u) := by
  rw [isLeastSquaresPoly_iff_normal_eq]; refine ⟨leastSquaresPoly_mem_degreeLE r x u, ?_⟩
  let V := stencilVandermonde r x; let G := Vᵀ * V
  have hdet : IsUnit G.det :=
    (Matrix.isUnit_iff_isUnit_det G).mp (isUnit_transpose_mul_stencilVandermonde hr hx)
  have hcoeff : (fun m : Fin (r + 1) ↦ (leastSquaresPoly r x u).coeff (m : ℕ)) =
      (G⁻¹ * Vᵀ) *ᵥ u := funext (coeff_coeffsToPoly ((G⁻¹ * Vᵀ) *ᵥ u))
  rw [hcoeff, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv G hdet,
    Matrix.one_mul]

/-- Uniqueness characterization: for `r ≤ R` and injective `x`, `IsLeastSquaresPoly r x u p` holds
iff `p = leastSquaresPoly r x u`. -/
theorem isLeastSquaresPoly_iff_eq_leastSquaresPoly {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) (u : Fin (R + 1) → ℝ) (p : ℝ[X]) :
    IsLeastSquaresPoly r x u p ↔ p = leastSquaresPoly r x u := by
  refine ⟨fun hp ↦ ?_, fun h ↦ h ▸ isLeastSquaresPoly_leastSquaresPoly hr hx u⟩
  have hp_norm := (isLeastSquaresPoly_iff_normal_eq r x u p).mp hp
  have hls_norm := (isLeastSquaresPoly_iff_normal_eq r x u (leastSquaresPoly r x u)).mp
    (isLeastSquaresPoly_leastSquaresPoly hr hx u)
  rw [← coeffsToPoly_coeff_eq hp_norm.1, ← coeffsToPoly_coeff_eq hls_norm.1,
    (posDef_transpose_mul_stencilVandermonde hr hx).mulVec_injective
      (hp_norm.2.trans hls_norm.2.symm)]

/-- Existence and uniqueness of the discrete least-squares polynomial (`r ≤ R`, injective `x`). -/
theorem existsUnique_isLeastSquaresPoly {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) (u : Fin (R + 1) → ℝ) :
    ∃! p : ℝ[X], IsLeastSquaresPoly r x u p :=
  ⟨leastSquaresPoly r x u, isLeastSquaresPoly_leastSquaresPoly hr hx u,
    fun p hp ↦ (isLeastSquaresPoly_iff_eq_leastSquaresPoly hr hx u p).mp hp⟩

/-- Exact polynomial reproduction of `leastSquaresPoly` on `Polynomial.degreeLE ℝ r`. -/
theorem leastSquaresPoly_poly_reproduction {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ r) :
    leastSquaresPoly r x (fun i ↦ q.eval (x i)) = q := by
  refine ((isLeastSquaresPoly_iff_eq_leastSquaresPoly hr hx _ q).mp ⟨hq, fun q' _ ↦ ?_⟩).symm
  rw [show leastSquaresResidualSq x (fun i ↦ q.eval (x i)) q = 0 by simp [leastSquaresResidualSq]]
  exact leastSquaresResidualSq_nonneg x _ q'

/-- When `r = R` and `x` is injective, `leastSquaresPoly R x u` coincides with
`Lagrange.interpolate Finset.univ x u`. -/
theorem leastSquaresPoly_eq_lagrange_interpolate {R : ℕ} {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) (u : Fin (R + 1) → ℝ) :
    leastSquaresPoly R x u = Lagrange.interpolate Finset.univ x u := by
  have hdeg : Lagrange.interpolate Finset.univ x u ∈ Polynomial.degreeLE ℝ R := by
    rw [mem_degreeLE_iff_degree_lt_succ]
    simpa using NumericalAnalysis.degree_lagrange_interpolate_lt x u
  refine ((isLeastSquaresPoly_iff_eq_leastSquaresPoly le_rfl hx u _).mp ⟨hdeg, fun q _ ↦ ?_⟩).symm
  have hzero : leastSquaresResidualSq x u (Lagrange.interpolate Finset.univ x u) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Lagrange.eval_interpolate_at_node u hx.injOn (Finset.mem_univ i), sub_self]; ring
  rw [hzero]; exact leastSquaresResidualSq_nonneg x u q

/-- When `r = R` and `x` is injective, `leastSquaresPoly R x u` interpolates every node `x i`. -/
theorem leastSquaresPoly_eval_at_node {R : ℕ} {x : Fin (R + 1) → ℝ} (hx : Function.Injective x)
    (u : Fin (R + 1) → ℝ) (i : Fin (R + 1)) : (leastSquaresPoly R x u).eval (x i) = u i := by
  rw [leastSquaresPoly_eq_lagrange_interpolate hx u]
  exact Lagrange.eval_interpolate_at_node u hx.injOn (Finset.mem_univ i)

/-- Additivity of `leastSquaresPoly` in the nodal vector `u`. -/
@[simp, grind =]
theorem leastSquaresPoly_add {R : ℕ} (r : ℕ) (x u v : Fin (R + 1) → ℝ) :
    leastSquaresPoly r x (u + v) = leastSquaresPoly r x u + leastSquaresPoly r x v := by
  simp only [leastSquaresPoly_def, Matrix.mulVec_add, Pi.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

/-- Scalar homogeneity of `leastSquaresPoly` in the nodal vector `u`. -/
@[simp, grind =]
theorem leastSquaresPoly_smul {R : ℕ} (r : ℕ) (x : Fin (R + 1) → ℝ) (c : ℝ)
    (u : Fin (R + 1) → ℝ) : leastSquaresPoly r x (c • u) = c • leastSquaresPoly r x u := by
  rw [leastSquaresPoly_def, leastSquaresPoly_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Polynomial.C_mul, ← Polynomial.C_mul',
    mul_assoc]

/-- Negation equivariance of `leastSquaresPoly` in the nodal vector `u`. -/
@[simp, grind =]
theorem leastSquaresPoly_neg {R : ℕ} (r : ℕ) (x u : Fin (R + 1) → ℝ) :
    leastSquaresPoly r x (-u) = -leastSquaresPoly r x u := by
  rw [show (-u) = (-1 : ℝ) • u by ext i; simp, leastSquaresPoly_smul, neg_one_smul]

/-- Constant reproduction of `leastSquaresPoly` for `r ≤ R` and injective stencil `x`. -/
theorem leastSquaresPoly_const {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) (c : ℝ) : leastSquaresPoly r x (fun _ ↦ c) = Polynomial.C c := by
  have hc : Polynomial.C c ∈ Polynomial.degreeLE ℝ r := Polynomial.mem_degreeLE.mpr
    (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le _)))
  simpa using leastSquaresPoly_poly_reproduction hr hx hc

/-- Shifting all nodal values by `c` adds `Polynomial.C c` to `leastSquaresPoly`. -/
theorem leastSquaresPoly_add_const {R r : ℕ} (hr : r ≤ R) {x : Fin (R + 1) → ℝ}
    (hx : Function.Injective x) (u : Fin (R + 1) → ℝ) (c : ℝ) :
    leastSquaresPoly r x (fun i ↦ u i + c) = leastSquaresPoly r x u + Polynomial.C c := by
  rw [show (fun i ↦ u i + c) = u + fun _ ↦ c from rfl,
    leastSquaresPoly_add, leastSquaresPoly_const hr hx c]

/-- Exact affine composition representation of `leastSquaresPoly` on uniform stencils (`r ≤ R`,
`0 < h`). -/
theorem leastSquaresPoly_uniformStencilNode_eq_comp {R r : ℕ} (hr : r ≤ R) (x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (u : Fin (R + 1) → ℝ) :
    leastSquaresPoly r (uniformStencilNode R x₀ h) u =
      (leastSquaresPoly r (uniformStencilNode R 0 1) u).comp
        (Polynomial.C h⁻¹ * Polynomial.X + Polynomial.C (-h⁻¹ * x₀)) := by
  symm; rw [← isLeastSquaresPoly_iff_eq_leastSquaresPoly hr (injective_uniformStencilNode R x₀ hh)]
  let p₀ := leastSquaresPoly r (uniformStencilNode R 0 1) u
  let φ : ℝ[X] := Polynomial.C h⁻¹ * Polynomial.X + Polynomial.C (-h⁻¹ * x₀)
  let ψ : ℝ[X] := Polynomial.C h * Polynomial.X + Polynomial.C x₀
  have hp₀_ls :=
    isLeastSquaresPoly_leastSquaresPoly hr (injective_uniformStencilNode R 0 zero_lt_one) u
  have hres_φ : leastSquaresResidualSq (uniformStencilNode R x₀ h) u (p₀.comp φ) =
      leastSquaresResidualSq (uniformStencilNode R 0 1) u p₀ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Polynomial.eval_comp]
    have harg : φ.eval (uniformStencilNode R x₀ h i) = uniformStencilNode R 0 1 i := by
      simp only [φ, uniformStencilNode_def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; field_simp [hh.ne']; ring
    rw [harg]
  refine ⟨comp_affine_mem_degreeLE hp₀_ls.1 _ _, fun q hq ↦ ?_⟩
  have hres_ψ : leastSquaresResidualSq (uniformStencilNode R 0 1) u (q.comp ψ) =
      leastSquaresResidualSq (uniformStencilNode R x₀ h) u q := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Polynomial.eval_comp]
    have harg : ψ.eval (uniformStencilNode R 0 1 i) = uniformStencilNode R x₀ h i := by
      simp only [ψ, uniformStencilNode_def, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_X]; ring
    rw [harg]
  rw [hres_φ, ← hres_ψ]; exact hp₀_ls.2 (q.comp ψ) (comp_affine_mem_degreeLE hq _ _)

/-- Affine stencil invariance of `leastSquaresPoly` (`r ≤ R`, `0 < h`). -/
theorem leastSquaresPoly_uniformStencilNode_eval_affine {R r : ℕ} (hr : r ≤ R) (x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (u : Fin (R + 1) → ℝ) (θ : ℝ) :
    (leastSquaresPoly r (uniformStencilNode R x₀ h) u).eval (x₀ + θ * h) =
      (leastSquaresPoly r (uniformStencilNode R 0 1) u).eval θ := by
  rw [leastSquaresPoly_uniformStencilNode_eq_comp hr x₀ hh u, Polynomial.eval_comp]; congr 1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  field_simp [hh.ne']; ring

/-! ### 5. Global Average Weight and Blended Extrapolation -/

/-- Critical accuracy exponent `c_s := max(r₀ - s, 0)` near an `s`-th order derivative zero. -/
@[expose] def critOrder (r₀ s : ℕ) : ℤ := max ((r₀ : ℤ) - (s : ℤ)) 0

/-- Definitional formula for `critOrder`. -/
theorem critOrder_def (r₀ s : ℕ) : critOrder r₀ s = max ((r₀ : ℤ) - (s : ℤ)) 0 := rfl

/-- `critOrder r₀ s` is always nonnegative. -/
theorem critOrder_nonneg (r₀ s : ℕ) : 0 ≤ critOrder r₀ s := le_max_right _ _

/-- When `s ≤ r₀`, `critOrder r₀ s = r₀ - s`. -/
@[simp, grind =]
theorem critOrder_of_le {r₀ s : ℕ} (hs : s ≤ r₀) : critOrder r₀ s = (r₀ : ℤ) - (s : ℤ) :=
  max_eq_left (by omega)

/-- When `r₀ ≤ s`, `critOrder r₀ s = 0`. -/
@[simp, grind =]
theorem critOrder_of_ge {r₀ s : ℕ} (hs : r₀ ≤ s) : critOrder r₀ s = 0 := max_eq_right (by omega)

/-- Global harmonic-to-arithmetic average weight `ω = M^2 / ((∑_k I_k) * (∑_k I_k⁻¹))`. -/
noncomputable def globalAverageWeight {M : ℕ} (I : Fin M → ℝ) : ℝ :=
  ((M : ℝ) ^ 2) / ((∑ k : Fin M, I k) * (∑ k : Fin M, (I k)⁻¹))

/-- Definitional formula for `globalAverageWeight`. -/
theorem globalAverageWeight_def {M : ℕ} (I : Fin M → ℝ) :
    globalAverageWeight I = ((M : ℝ) ^ 2) / ((∑ k : Fin M, I k) * (∑ k : Fin M, (I k)⁻¹)) := by
  unfold globalAverageWeight; rfl

/-- Exact pairwise dispersion identity for `(∑_k I_k) * (∑_k I_k⁻¹)`. -/
theorem globalAverageWeight_denom_eq_sq_add_dispersion {M : ℕ} {I : Fin M → ℝ}
    (hI : ∀ k : Fin M, 0 < I k) :
    (∑ k : Fin M, I k) * (∑ k : Fin M, (I k)⁻¹) =
      (M : ℝ) ^ 2 + (1 / 2) * ∑ j : Fin M, ∑ k : Fin M, (I k - I j) ^ 2 / (I j * I k) := by
  have hterm : ∀ j k : Fin M,
      (I k - I j) ^ 2 / (I j * I k) = I k * (I j)⁻¹ + I j * (I k)⁻¹ - 2 := fun j k ↦ by
    field_simp [(hI j).ne', (hI k).ne']; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hsum1 : ∑ j : Fin M, ∑ k : Fin M, I k * (I j)⁻¹ =
      (∑ k : Fin M, I k) * (∑ j : Fin M, (I j)⁻¹) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hsum2 : ∑ j : Fin M, ∑ k : Fin M, I j * (I k)⁻¹ =
      (∑ j : Fin M, I j) * (∑ k : Fin M, (I k)⁻¹) := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
  have hsum3 : (∑ _j : Fin M, ∑ _k : Fin M, (2 : ℝ)) = 2 * (M : ℝ) ^ 2 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [hsum1, hsum2, hsum3]; ring

/-- Strict positivity of `globalAverageWeight I` for `[NeZero M]` and positive indicators `I`. -/
theorem globalAverageWeight_pos {M : ℕ} [NeZero M] {I : Fin M → ℝ} (hI : ∀ k : Fin M, 0 < I k) :
    0 < globalAverageWeight I := by
  have hM : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  exact div_pos (sq_pos_of_pos hM) (mul_pos (Finset.sum_pos (fun k _ ↦ hI k) hne)
    (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hI k)) hne))

/-- Nonnegativity of `globalAverageWeight I` whenever all `I k` are nonnegative. -/
theorem globalAverageWeight_nonneg {M : ℕ} {I : Fin M → ℝ} (hI : ∀ k : Fin M, 0 ≤ I k) :
    0 ≤ globalAverageWeight I := div_nonneg (sq_nonneg _)
  (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hI k)
    (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (hI k)))

/-- Upper bound `globalAverageWeight I ≤ 1` for positive indicators `I`. -/
theorem globalAverageWeight_le_one {M : ℕ} {I : Fin M → ℝ} (hI : ∀ k : Fin M, 0 < I k) :
    globalAverageWeight I ≤ 1 := by
  by_cases hM : M = 0
  · subst hM; simp [globalAverageWeight]
  · have hdisp : 0 ≤ (1 / 2 : ℝ) * ∑ j : Fin M, ∑ k : Fin M, (I k - I j) ^ 2 / (I j * I k) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦
        div_nonneg (sq_nonneg _) (mul_nonneg (hI j).le (hI k).le))
    have hdenom := globalAverageWeight_denom_eq_sq_add_dispersion hI
    have hM_pos : 0 < (M : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM))
    rw [globalAverageWeight_def, div_le_one (by linarith)]; linarith

/-- For `[NeZero M]` and positive `I`, `globalAverageWeight I = 1` iff all `I j` are equal. -/
theorem globalAverageWeight_eq_one_iff {M : ℕ} [NeZero M] {I : Fin M → ℝ}
    (hI : ∀ k : Fin M, 0 < I k) : globalAverageWeight I = 1 ↔ ∀ j k : Fin M, I j = I k := by
  have hdenom := globalAverageWeight_denom_eq_sq_add_dispersion hI
  have hne : (Finset.univ : Finset (Fin M)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne M)⟩⟩
  have hD_pos : 0 < (∑ k : Fin M, I k) * (∑ k : Fin M, (I k)⁻¹) := mul_pos
    (Finset.sum_pos (fun k _ ↦ hI k) hne) (Finset.sum_pos (fun k _ ↦ inv_pos.mpr (hI k)) hne)
  rw [globalAverageWeight_def, div_eq_one_iff_eq hD_pos.ne', hdenom]
  refine ⟨fun heq j k ↦ ?_, fun hall ↦ ?_⟩
  · have hsum_zero : ∑ a : Fin M, ∑ b : Fin M, (I b - I a) ^ 2 / (I a * I b) = 0 := by linarith
    have hja := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦
      div_nonneg (sq_nonneg _) (mul_nonneg (hI a).le (hI b).le)).mp hsum_zero j (Finset.mem_univ j)
    have hjk := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
      div_nonneg (sq_nonneg _) (mul_nonneg (hI j).le (hI b).le)).mp hja k (Finset.mem_univ k)
    have hsq : (I k - I j) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hjk).resolve_right (mul_ne_zero (hI j).ne' (hI k).ne')
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm
  · have hzero : ∑ j : Fin M, ∑ k : Fin M, (I k - I j) ^ 2 / (I j * I k) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ by rw [hall k j, sub_self]; ring
    rw [hzero, mul_zero, add_zero]

/-- Exact scale invariance of `globalAverageWeight` for any `c ≠ 0`. -/
theorem globalAverageWeight_mul_left {M : ℕ} (I : Fin M → ℝ) {c : ℝ} (hc : c ≠ 0) :
    globalAverageWeight (fun k ↦ c * I k) = globalAverageWeight I := by
  rw [globalAverageWeight_def, globalAverageWeight_def]; congr 1
  have h1 : (∑ k : Fin M, c * I k) = c * ∑ k : Fin M, I k := (Finset.mul_sum _ _ _).symm
  have h2 : (∑ k : Fin M, (c * I k)⁻¹) = c⁻¹ * ∑ k : Fin M, (I k)⁻¹ := by
    simp_rw [mul_inv]; exact (Finset.mul_sum _ _ _).symm
  rw [h1, h2, mul_mul_mul_comm, mul_inv_cancel₀ hc, one_mul]

/-- Positive-scale invariance specialization of `globalAverageWeight_mul_left` for `0 < c`. -/
theorem globalAverageWeight_pos_mul_left {M : ℕ} (I : Fin M → ℝ) {c : ℝ} (hc : 0 < c) :
    globalAverageWeight (fun k ↦ c * I k) = globalAverageWeight I :=
  globalAverageWeight_mul_left I hc.ne'

/-- Pairwise ratio upper bound: `globalAverageWeight I ≤ M^2 * (I a / I b)` (`0 < I`). -/
theorem globalAverageWeight_le_card_sq_mul_div {M : ℕ} {I : Fin M → ℝ}
    (hI : ∀ k : Fin M, 0 < I k) (a b : Fin M) :
    globalAverageWeight I ≤ (M : ℝ) ^ 2 * (I a / I b) := by
  have hb_le : I b ≤ ∑ k : Fin M, I k :=
    Finset.single_le_sum (fun k _ ↦ (hI k).le) (Finset.mem_univ b)
  have ha_le : (I a)⁻¹ ≤ ∑ k : Fin M, (I k)⁻¹ :=
    Finset.single_le_sum (fun k _ ↦ inv_nonneg.mpr (hI k).le) (Finset.mem_univ a)
  rw [globalAverageWeight_def]
  calc (M : ℝ) ^ 2 / ((∑ k : Fin M, I k) * (∑ k : Fin M, (I k)⁻¹))
      ≤ (M : ℝ) ^ 2 / (I b * (I a)⁻¹) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (hI b) (inv_pos.mpr (hI a)))
          (mul_le_mul hb_le ha_le (inv_nonneg.mpr (hI a).le)
            (Finset.sum_nonneg fun k _ ↦ (hI k).le))
    _ = (M : ℝ) ^ 2 * (I a / I b) := by field_simp [(hI a).ne', (hI b).ne']

/-- Nonnegativity of the smooth weight defect `1 - globalAverageWeight I` (`0 < I`). -/
theorem sub_globalAverageWeight_nonneg {M : ℕ} {I : Fin M → ℝ} (hI : ∀ k : Fin M, 0 < I k) :
    0 ≤ 1 - globalAverageWeight I := sub_nonneg.mpr (globalAverageWeight_le_one hI)

/-- Smooth defect upper bound via pairwise normalized squared differences (`[NeZero M]`,
`0 < I`). -/
theorem one_sub_globalAverageWeight_le_dispersion {M : ℕ} [NeZero M] {I : Fin M → ℝ}
    (hI : ∀ k : Fin M, 0 < I k) :
    1 - globalAverageWeight I ≤
      (1 / (2 * (M : ℝ) ^ 2)) * ∑ j : Fin M, ∑ k : Fin M, (I k - I j) ^ 2 / (I j * I k) := by
  let S := (1 / 2 : ℝ) * ∑ j : Fin M, ∑ k : Fin M, (I k - I j) ^ 2 / (I j * I k)
  have hS_nn : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun k _ ↦ div_nonneg (sq_nonneg _) (mul_nonneg (hI j).le (hI k).le))
  have hM_pos : 0 < (M : ℝ) ^ 2 :=
    sq_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
  have hdenom := globalAverageWeight_denom_eq_sq_add_dispersion hI
  rw [globalAverageWeight_def, hdenom, one_sub_div (by linarith : (M : ℝ) ^ 2 + S ≠ 0),
    add_sub_cancel_left]
  exact (div_le_div_of_nonneg_left hS_nn hM_pos (by linarith)).trans_eq (by dsimp only [S]; ring)

/-- Global average weight `ω` associated with the substencil smoothness indicators on `(x₀, h)`. -/
noncomputable def stencilGlobalWeight (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) : ℝ := globalAverageWeight (smoothnessIndicator R r r₀ hr₀ x₀ h u)

/-- Definitional formula for `stencilGlobalWeight`. -/
theorem stencilGlobalWeight_def (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (u : Fin (R + 1) → ℝ) :
    stencilGlobalWeight R r r₀ hr₀ x₀ h u =
      globalAverageWeight (smoothnessIndicator R r r₀ hr₀ x₀ h u) := by
  unfold stencilGlobalWeight; rfl

/-- Blended high-order / closest-node boundary extrapolation operator
`u_* = ω * p(x_*) + (1 - ω) * u_{j₀}`. -/
noncomputable def weightedExtrapolation (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (xStar : ℝ) : ℝ :=
  let ω := stencilGlobalWeight R r r₀ hr₀ x₀ h u
  ω * (leastSquaresPoly r (uniformStencilNode R x₀ h) u).eval xStar +
    (1 - ω) * u (closestStencilIndex (uniformStencilNode R x₀ h) xStar)

/-- Definitional formula for `weightedExtrapolation`. -/
theorem weightedExtrapolation_def (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (xStar : ℝ) :
    weightedExtrapolation R r r₀ hr₀ x₀ h u xStar =
      let ω := stencilGlobalWeight R r r₀ hr₀ x₀ h u
      ω * (leastSquaresPoly r (uniformStencilNode R x₀ h) u).eval xStar +
        (1 - ω) * u (closestStencilIndex (uniformStencilNode R x₀ h) xStar) := by
  unfold weightedExtrapolation; rfl

/-- Exact scale and translation invariance of `stencilGlobalWeight` for `0 < h`. -/
theorem stencilGlobalWeight_eq_zero_one (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (u : Fin (R + 1) → ℝ) :
    stencilGlobalWeight R r r₀ hr₀ x₀ h u = stencilGlobalWeight R r r₀ hr₀ 0 1 u :=
  congrArg globalAverageWeight (funext (smoothnessIndicator_eq_zero_one R r r₀ hr₀ x₀ hh u))

/-- Constant-shift invariance of `stencilGlobalWeight` for `0 < h`. -/
theorem stencilGlobalWeight_add_const (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (u : Fin (R + 1) → ℝ) (c : ℝ) :
    stencilGlobalWeight R r r₀ hr₀ x₀ h (fun i ↦ u i + c) =
      stencilGlobalWeight R r r₀ hr₀ x₀ h u :=
  congrArg globalAverageWeight (funext (smoothnessIndicator_add_const R r r₀ hr₀ x₀ hh u c))

/-- Nonzero scalar invariance of `stencilGlobalWeight` (`c ≠ 0`). -/
theorem stencilGlobalWeight_smul (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) {c : ℝ} (hc : c ≠ 0)
    (u : Fin (R + 1) → ℝ) :
    stencilGlobalWeight R r r₀ hr₀ x₀ h (c • u) = stencilGlobalWeight R r r₀ hr₀ x₀ h u := by
  rw [stencilGlobalWeight_def, stencilGlobalWeight_def,
    funext (smoothnessIndicator_smul R r r₀ hr₀ x₀ h c u)]
  exact globalAverageWeight_mul_left _ (pow_ne_zero 2 hc)

/-- Negation invariance of `stencilGlobalWeight`. -/
@[simp, grind =]
theorem stencilGlobalWeight_neg (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ) (u : Fin (R + 1) → ℝ) :
    stencilGlobalWeight R r r₀ hr₀ x₀ h (-u) = stencilGlobalWeight R r r₀ hr₀ x₀ h u := by
  rw [show (-u) = (-1 : ℝ) • u by ext i; simp]
  exact stencilGlobalWeight_smul R r r₀ hr₀ x₀ h (by norm_num) u

/-- Constant reproduction of `weightedExtrapolation` for `r ≤ R` and `0 < h`. -/
theorem weightedExtrapolation_const (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (hr : r ≤ R) (x₀ : ℝ) {h : ℝ}
    (hh : 0 < h) (c xStar : ℝ) :
    weightedExtrapolation R r r₀ hr₀ x₀ h (fun _ ↦ c) xStar = c := by
  rw [weightedExtrapolation_def]; dsimp only
  rw [leastSquaresPoly_const hr (injective_uniformStencilNode R x₀ hh) c, Polynomial.eval_C]; ring

/-- Convex bracketing property of `weightedExtrapolation` when all `I_k` are strictly positive. -/
theorem weightedExtrapolation_mem_Icc (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (xStar : ℝ)
    (hI : ∀ k : Fin (R - r₀ + 1), 0 < smoothnessIndicator R r r₀ hr₀ x₀ h u k) :
    let pVal := (leastSquaresPoly r (uniformStencilNode R x₀ h) u).eval xStar
    let uNear := u (closestStencilIndex (uniformStencilNode R x₀ h) xStar)
    weightedExtrapolation R r r₀ hr₀ x₀ h u xStar ∈ Set.Icc (min pVal uNear) (max pVal uNear) := by
  dsimp only; rw [weightedExtrapolation_def]; dsimp only
  let ω := stencilGlobalWeight R r r₀ hr₀ x₀ h u
  let pVal := (leastSquaresPoly r (uniformStencilNode R x₀ h) u).eval xStar
  let uNear := u (closestStencilIndex (uniformStencilNode R x₀ h) xStar)
  have hω_nn : 0 ≤ ω := globalAverageWeight_nonneg fun k ↦ (hI k).le
  have h1ω_nn : 0 ≤ 1 - ω := sub_nonneg.mpr (globalAverageWeight_le_one hI)
  refine ⟨?_, ?_⟩
  · calc min pVal uNear = ω * min pVal uNear + (1 - ω) * min pVal uNear := by ring
      _ ≤ ω * pVal + (1 - ω) * uNear :=
          add_le_add (mul_le_mul_of_nonneg_left (min_le_left _ _) hω_nn)
            (mul_le_mul_of_nonneg_left (min_le_right _ _) h1ω_nn)
  · calc ω * pVal + (1 - ω) * uNear ≤ ω * max pVal uNear + (1 - ω) * max pVal uNear :=
          add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hω_nn)
            (mul_le_mul_of_nonneg_left (le_max_right _ _) h1ω_nn)
      _ = max pVal uNear := by ring

/-- Exact 1-homogeneity of `weightedExtrapolation` under arbitrary scalar multiplication `c • u`. -/
@[simp, grind =]
theorem weightedExtrapolation_smul (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h c : ℝ)
    (u : Fin (R + 1) → ℝ) (xStar : ℝ) :
    weightedExtrapolation R r r₀ hr₀ x₀ h (c • u) xStar =
      c * weightedExtrapolation R r r₀ hr₀ x₀ h u xStar := by
  by_cases hc : c = 0
  · subst hc
    have hp0 : leastSquaresPoly r (uniformStencilNode R x₀ h) ((0 : ℝ) • u) = 0 := by
      rw [leastSquaresPoly_smul, zero_smul]
    rw [weightedExtrapolation_def]; dsimp only
    rw [hp0, Polynomial.eval_zero, mul_zero, zero_add, zero_smul ℝ u, Pi.zero_apply, mul_zero,
      zero_mul]
  · rw [weightedExtrapolation_def, weightedExtrapolation_def]; dsimp only
    rw [stencilGlobalWeight_smul R r r₀ hr₀ x₀ h hc u, leastSquaresPoly_smul,
      Polynomial.eval_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul]; ring

/-- Oddness of `weightedExtrapolation` under negation of `u`. -/
@[simp, grind =]
theorem weightedExtrapolation_neg (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (x₀ h : ℝ)
    (u : Fin (R + 1) → ℝ) (xStar : ℝ) :
    weightedExtrapolation R r r₀ hr₀ x₀ h (-u) xStar =
      -weightedExtrapolation R r r₀ hr₀ x₀ h u xStar := by
  rw [show (-u) = (-1 : ℝ) • u by ext i; simp, weightedExtrapolation_smul]; ring

/-- Constant-shift equivariance of `weightedExtrapolation` (`r ≤ R`, `0 < h`). -/
theorem weightedExtrapolation_add_const (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (hr : r ≤ R) (x₀ : ℝ)
    {h : ℝ} (hh : 0 < h) (u : Fin (R + 1) → ℝ) (c xStar : ℝ) :
    weightedExtrapolation R r r₀ hr₀ x₀ h (fun i ↦ u i + c) xStar =
      weightedExtrapolation R r r₀ hr₀ x₀ h u xStar + c := by
  rw [weightedExtrapolation_def, weightedExtrapolation_def]; dsimp only
  rw [stencilGlobalWeight_add_const R r r₀ hr₀ x₀ hh u c,
    leastSquaresPoly_add_const hr (injective_uniformStencilNode R x₀ hh) u c,
    Polynomial.eval_add, Polynomial.eval_C]; ring

/-- Full affine stencil invariance of `weightedExtrapolation` (`r ≤ R`, `0 < h`). -/
theorem weightedExtrapolation_affine (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (hr : r ≤ R) (x₀ : ℝ)
    {h : ℝ} (hh : 0 < h) (u : Fin (R + 1) → ℝ) (θ : ℝ) :
    weightedExtrapolation R r r₀ hr₀ x₀ h u (x₀ + θ * h) =
      weightedExtrapolation R r r₀ hr₀ 0 1 u θ := by
  rw [weightedExtrapolation_def, weightedExtrapolation_def]; dsimp only
  rw [stencilGlobalWeight_eq_zero_one R r r₀ hr₀ x₀ hh u,
    leastSquaresPoly_uniformStencilNode_eval_affine hr x₀ hh u θ,
    closestStencilIndex_uniformStencilNode_affine R x₀ hh θ]

/-- Smoothness indicator evaluation on linear stencil data `u_i = x_i` (`1 ≤ r`, `1 ≤ r₀`). -/
theorem smoothnessIndicator_uniformStencilNode (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (hr : 1 ≤ r)
    (hr₀_pos : 1 ≤ r₀) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (k : Fin (R - r₀ + 1)) :
    smoothnessIndicator R r r₀ hr₀ x₀ h (uniformStencilNode R x₀ h) k = h ^ 2 := by
  have hX_mem : (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ r₀ :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_le.trans (WithBot.coe_le_coe.mpr hr₀_pos))
  have hp_eq : substencilPoly R r₀ hr₀ x₀ h (uniformStencilNode R x₀ h) k = Polynomial.X := by
    simpa using substencilPoly_poly_reproduction R r₀ hr₀ x₀ hh hX_mem k
  rw [smoothnessIndicator_eq_sum_derivative, hp_eq]
  have hsum : ∑ ℓ ∈ Finset.Icc 1 r₀, ∫ x in x₀..(x₀ + (r : ℝ) * h),
        h ^ (2 * ℓ - 1) * ((Polynomial.derivative^[ℓ] (Polynomial.X : ℝ[X])).eval x) ^ 2 =
      (r : ℝ) * h ^ 2 := by
    rw [Finset.sum_eq_single 1]
    · simp only [show 2 * 1 - 1 = 1 from rfl, pow_one, Function.iterate_one,
        Polynomial.derivative_X, Polynomial.eval_one, one_pow, mul_one,
        intervalIntegral.integral_const, smul_eq_mul]; ring
    · intro ℓ hℓ hℓ1
      have hℓ_gt : (Polynomial.X : ℝ[X]).natDegree < ℓ := by
        rw [Polynomial.natDegree_X]; exact lt_of_le_of_ne (Finset.mem_Icc.mp hℓ).1 hℓ1.symm
      rw [Polynomial.iterate_derivative_eq_zero hℓ_gt]; simp
    · intro h1; exact absurd (Finset.mem_Icc.mpr ⟨le_rfl, hr₀_pos⟩) h1
  rw [hsum]; field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr)]

/-- Exact affine-linear reproduction of `weightedExtrapolation` (`1 ≤ r ≤ R`, `1 ≤ r₀ ≤ R`,
`0 < h`). -/
theorem weightedExtrapolation_affine_reproduction (R r r₀ : ℕ) (hr₀ : r₀ ≤ R) (hr_pos : 1 ≤ r)
    (hr : r ≤ R) (hr₀_pos : 1 ≤ r₀) (x₀ : ℝ) {h : ℝ} (hh : 0 < h) (a b xStar : ℝ) :
    weightedExtrapolation R r r₀ hr₀ x₀ h (fun i ↦ a * uniformStencilNode R x₀ h i + b) xStar =
      a * xStar + b := by
  rw [weightedExtrapolation_add_const R r r₀ hr₀ hr x₀ hh _ b xStar,
    show (fun i ↦ a * uniformStencilNode R x₀ h i) = a • uniformStencilNode R x₀ h by ext i; simp,
    weightedExtrapolation_smul]
  suffices weightedExtrapolation R r r₀ hr₀ x₀ h (uniformStencilNode R x₀ h) xStar = xStar by
    rw [this]
  have hI_eq := smoothnessIndicator_uniformStencilNode R r r₀ hr₀ hr_pos hr₀_pos x₀ hh
  have hω : stencilGlobalWeight R r r₀ hr₀ x₀ h (uniformStencilNode R x₀ h) = 1 :=
    (globalAverageWeight_eq_one_iff fun k ↦ by rw [hI_eq k]; exact sq_pos_of_pos hh).mpr
      fun j k ↦ by rw [hI_eq j, hI_eq k]
  have hX_mem : (Polynomial.X : ℝ[X]) ∈ Polynomial.degreeLE ℝ r :=
    Polynomial.mem_degreeLE.mpr (Polynomial.degree_X_le.trans (WithBot.coe_le_coe.mpr hr_pos))
  have hp_eq : leastSquaresPoly r (uniformStencilNode R x₀ h) (uniformStencilNode R x₀ h) =
      Polynomial.X := by
    simpa using leastSquaresPoly_poly_reproduction hr (injective_uniformStencilNode R x₀ hh) hX_mem
  rw [weightedExtrapolation_def]; dsimp only; rw [hω, hp_eq, Polynomial.eval_X]; ring

end Papers.arxiv_2501_17590
