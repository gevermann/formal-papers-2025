module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nazanin Tour-Savadkoohi, Jafar Fathali,
   "Inverse single facility location problem in the plane with variable coordinates",
   arXiv:2503.07016, https://arxiv.org/abs/2503.07016v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.SemiInfinite.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Foundational Models for Planar Inverse Single Facility Location with Variable Coordinates

This module formalizes the geometric carriers, coordinate modification costs, forward and
semi-infinite inverse optimization models, finite-cut subproblems, iterative row-generation
trajectories, and planar minisum objectives for the continuous inverse single facility location
problem in the plane (`arXiv:2503.07016v1`).

## Main declarations

- **Planar points and coordinate shifts**: `planePt`, `plane_ext`, `planePt_eta`,
  `plane_sum_apply`, `IsNonnegShift`, `modifiedPoints`, `modifiedPoints_modifiedPoints`,
  `modifiedPoints_iterate_eq_sum`, `posShift`, `negShift`, `modifiedPoints_posShift_negShift`.
- **Modification costs**: `modCost`, `minConfigCost`, `minConfigCost_eq_sum`,
  `minConfigCost_le_modCost`, `minConfigCost_le_modCost_of_nonneg`, `minConfigCost_triangle`.
- **Forward problem, semi-infinite inverse problem, and SIP bridge**: `IsForwardOptimal`,
  `IsInverseFeasible`, `IsInverseOptimal`, `IsConfigInverseFeasible`, `IsConfigInverseOptimal`,
  `isConfigInverseOptimal_iff_minConfigCost`, `inverseSIP`, `inverseSIP_isFeasible_iff`,
  `inverseSIP_isOptimal_iff`.
- **Finite-cut subproblems and algorithm trajectories**: `IsSubproblemA3Feasible`,
  `IsSubproblemA3Optimal`, `IsSubproblemA4Feasible`, `IsSubproblemA4Optimal`,
  `IsISFLP1Run`, `IsISFLP2Run`, `IsAnchoredISFLP1Run`, `IsAnchoredISFLP2Run`.
- **Planar distances and minisum objectives**: `sqEuclideanDist`, `rectilinearDist`,
  `sqEuclideanDist_eq_coords`, `dist_eq_sqrt_coords`, `rectilinearDist_eq_piLp_dist`,
  `minisumObj`, `minisumSqEuclidean`, `minisumEuclidean`, `minisumRectilinear`.

## Source correspondence

Anchored to `inverse-singl-cont-6-3-25.tex` (`arXiv:2503.07016v1`):

- , `\eqref{ahat}`, `\eqref{bhat}`: `planePt`, `plane_ext`, `IsNonnegShift`,
  `modifiedPoints`, `posShift`, `negShift`.
- , `\eqref{obj1}`, `\eqref{inf1}`: `modCost`, `minConfigCost`, `IsForwardOptimal`,
  `IsInverseFeasible`, `IsInverseOptimal`, `IsConfigInverseFeasible`, `IsConfigInverseOptimal`,
  `inverseSIP`.
- , `\eqref{titer}`, `\eqref{ahat1}`, `\eqref{bhat1}`, ,
  `\eqref{siter}`: `IsSubproblemA3Feasible`, `IsSubproblemA3Optimal`, `IsSubproblemA4Feasible`,
  `IsSubproblemA4Optimal`, `IsISFLP1Run`, `IsISFLP2Run`, `IsAnchoredISFLP1Run`,
  `IsAnchoredISFLP2Run`.
- , `\eqref{infms}`, `\eqref{minisum-sub}`, `\eqref{minisum-const1}`,
  `\eqref{minisum-const2}`, `\eqref{minisum-constse}`, `\eqref{minisum-conste}`,
  `\eqref{minisum-constr}`: `sqEuclideanDist`, `rectilinearDist`, `sqEuclideanDist_eq_coords`,
  `dist_eq_sqrt_coords`, `rectilinearDist_eq_piLp_dist`, `minisumObj`, `minisumSqEuclidean`,
  `minisumEuclidean`, `minisumRectilinear`.

## Formalization Notes

None in this foundational module; both the literal incremental trajectories and the
initial-location-anchored master trajectories for the two row-generation algorithms are defined
explicitly to support the exact stopping-condition analysis in `Optimality.lean` (see
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2503_07016

open PaperLib

/-! ### 1. Planar Points and Coordinate Shifts -/

/-- Constructs the planar point `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def planePt (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b]

/-- Definitional unfolding of `planePt`. -/
theorem planePt_def (a b : ℝ) :
    planePt a b = (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a, b] := by rfl

/-- First coordinate evaluation for `planePt`. -/
@[simp, grind =]
theorem planePt_zero (a b : ℝ) : planePt a b 0 = a := by rfl

/-- Second coordinate evaluation for `planePt`. -/
@[simp, grind =]
theorem planePt_one (a b : ℝ) : planePt a b 1 = b := by rfl

/-- Two points in `EuclideanSpace ℝ (Fin 2)` are equal whenever their two coordinates agree. -/
theorem plane_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

/-- Eta-reconstruction of a planar point from its two coordinates. -/
@[simp, grind =]
theorem planePt_eta (x : EuclideanSpace ℝ (Fin 2)) : planePt (x 0) (x 1) = x := by
  refine plane_ext ?_ ?_ <;> simp

/-- Coordinatewise equality criterion for `planePt`. -/
@[simp, grind =]
theorem planePt_eq_iff {a₁ b₁ a₂ b₂ : ℝ} :
    planePt a₁ b₁ = planePt a₂ b₂ ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h0, h1⟩ ↦ by rw [h0, h1]⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h

/-- The origin `(0, 0)` constructed via `planePt`. -/
@[simp, grind =]
theorem planePt_zero_zero : planePt 0 0 = 0 := by refine plane_ext ?_ ?_ <;> simp

/-- Criterion for `planePt a b` to equal `0`. -/
@[simp, grind =]
theorem planePt_eq_zero_iff {a b : ℝ} : planePt a b = 0 ↔ a = 0 ∧ b = 0 := by
  rw [← planePt_zero_zero, planePt_eq_iff]

/-- Coordinatewise addition for `planePt`. -/
@[simp, grind =]
theorem planePt_add (a₁ b₁ a₂ b₂ : ℝ) :
    planePt a₁ b₁ + planePt a₂ b₂ = planePt (a₁ + a₂) (b₁ + b₂) := by
  refine plane_ext ?_ ?_ <;> simp

/-- Coordinatewise subtraction for `planePt`. -/
@[simp, grind =]
theorem planePt_sub (a₁ b₁ a₂ b₂ : ℝ) :
    planePt a₁ b₁ - planePt a₂ b₂ = planePt (a₁ - a₂) (b₁ - b₂) := by
  refine plane_ext ?_ ?_ <;> simp

/-- Coordinatewise negation for `planePt`. -/
@[simp, grind =]
theorem planePt_neg (a b : ℝ) : -planePt a b = planePt (-a) (-b) := by
  refine plane_ext ?_ ?_ <;> simp

/-- Coordinatewise real scalar multiplication for `planePt`. -/
@[simp, grind =]
theorem planePt_smul (c a b : ℝ) : c • planePt a b = planePt (c * a) (c * b) := by
  refine plane_ext ?_ ?_ <;> simp

/-- Coordinate projection commutes with finite sums in `EuclideanSpace ℝ (Fin 2)`. -/
theorem plane_sum_apply {ι : Type*} (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin 2))
    (j : Fin 2) : (∑ i ∈ s, v i) j = ∑ i ∈ s, v i j :=
  map_sum (PiLp.projₗ 2 (𝕜 := ℝ) (β := fun _ : Fin 2 ↦ ℝ) j) v s

/-- Finite sum of planar points expressed via coordinate sums. -/
theorem sum_planePt {ι : Type*} (s : Finset ι) (a b : ι → ℝ) :
    ∑ i ∈ s, planePt (a i) (b i) = planePt (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  refine plane_ext ?_ ?_ <;> simp [plane_sum_apply]

section Shifts

variable {n : ℕ}

/-- Nonnegativity predicate for a family of planar coordinate shift vectors. -/
def IsNonnegShift (r : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop := ∀ i j, 0 ≤ r i j

/-- Definitional unfolding of `IsNonnegShift`. -/
theorem isNonnegShift_def (r : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsNonnegShift r = (∀ i j, 0 ≤ r i j) := by rfl

/-- Pointwise coordinate characterization of `IsNonnegShift`. -/
@[simp, grind =]
theorem isNonnegShift_iff {r : Fin n → EuclideanSpace ℝ (Fin 2)} :
    IsNonnegShift r ↔ ∀ i j, 0 ≤ r i j := by rfl

/-- The zero shift family has nonnegative coordinates. -/
theorem isNonnegShift_zero : IsNonnegShift (0 : Fin n → EuclideanSpace ℝ (Fin 2)) :=
  fun _ _ ↦ le_rfl

/-- Coordinatewise sum of two nonnegative shift families is nonnegative. -/
theorem IsNonnegShift.add {r₁ r₂ : Fin n → EuclideanSpace ℝ (Fin 2)}
    (h₁ : IsNonnegShift r₁) (h₂ : IsNonnegShift r₂) : IsNonnegShift (r₁ + r₂) :=
  fun i j ↦ add_nonneg (h₁ i j) (h₂ i j)

/-- Nonnegative scalar multiple of a nonnegative shift family is nonnegative. -/
theorem IsNonnegShift.smul {c : ℝ} (hc : 0 ≤ c) {r : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hr : IsNonnegShift r) : IsNonnegShift (c • r) :=
  fun i j ↦ mul_nonneg hc (hr i j)

/-- Finite sum of nonnegative shift families is nonnegative. -/
theorem isNonnegShift_sum {ι : Type*} {I : Finset ι} {r : ι → Fin n → EuclideanSpace ℝ (Fin 2)}
    (h : ∀ k ∈ I, IsNonnegShift (r k)) : IsNonnegShift (∑ k ∈ I, r k) := by
  intro i j
  rw [Finset.sum_apply, plane_sum_apply]
  exact Finset.sum_nonneg fun k hk ↦ h k hk i j

/-- Modified client configuration `P + r - s` obtained from shifts `r` and `s`. -/
def modifiedPoints (P r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Fin n → EuclideanSpace ℝ (Fin 2) := P + r - s

/-- Definitional unfolding of `modifiedPoints`. -/
theorem modifiedPoints_def (P r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    modifiedPoints P r s = P + r - s := by rfl

/-- Pointwise evaluation of `modifiedPoints` at client index `i`. -/
@[simp, grind =]
theorem modifiedPoints_apply (P r s : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) :
    modifiedPoints P r s i = P i + r i - s i := by rfl

/-- Coordinate evaluation of `modifiedPoints` at client `i` and axis `j`. -/
@[grind =]
theorem modifiedPoints_coord (P r s : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (j : Fin 2) :
    modifiedPoints P r s i j = P i j + r i j - s i j := by rfl

/-- Modifying a point configuration by zero shifts leaves it unchanged. -/
@[simp, grind =]
theorem modifiedPoints_zero_zero (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    modifiedPoints P 0 0 = P := funext fun i ↦ by simp

/-- Successive coordinate modifications compose by adding the positive and negative shift vectors.
-/
theorem modifiedPoints_modifiedPoints (P r₁ s₁ r₂ s₂ : Fin n → EuclideanSpace ℝ (Fin 2)) :
    modifiedPoints (modifiedPoints P r₁ s₁) r₂ s₂ = modifiedPoints P (r₁ + r₂) (s₁ + s₂) :=
  funext fun i ↦ by simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Iterating incremental updates `PSeq (k + 1) = modifiedPoints (PSeq k) (rSeq k) (sSeq k)`
expresses `PSeq t` relative to `PSeq 0` via cumulative shift sums over `Finset.range t`. -/
theorem modifiedPoints_iterate_eq_sum {PSeq rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)}
    (hstep : ∀ k, PSeq (k + 1) = modifiedPoints (PSeq k) (rSeq k) (sSeq k)) (t : ℕ) :
    PSeq t = modifiedPoints (PSeq 0) (∑ k ∈ Finset.range t, rSeq k)
      (∑ k ∈ Finset.range t, sSeq k) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [hstep t, ih, modifiedPoints_modifiedPoints, Finset.sum_range_succ, Finset.sum_range_succ]

/-- Canonical positive coordinate-shift family `max (Phat i j - P i j) 0` from `P` to `Phat`. -/
noncomputable def posShift (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Fin n → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ planePt (max (Phat i 0 - P i 0) 0) (max (Phat i 1 - P i 1) 0)

/-- Canonical negative coordinate-shift family `max (P i j - Phat i j) 0` from `P` to `Phat`. -/
noncomputable def negShift (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    Fin n → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ planePt (max (P i 0 - Phat i 0) 0) (max (P i 1 - Phat i 1) 0)

/-- Definitional unfolding of `posShift`. -/
theorem posShift_def (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    posShift P Phat = fun i ↦ planePt (max (Phat i 0 - P i 0) 0) (max (Phat i 1 - P i 1) 0) := by
  rfl

/-- Definitional unfolding of `negShift`. -/
theorem negShift_def (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    negShift P Phat = fun i ↦ planePt (max (P i 0 - Phat i 0) 0) (max (P i 1 - Phat i 1) 0) := by
  rfl

/-- Coordinate evaluation of `posShift`. -/
@[simp, grind =]
theorem posShift_coord (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (j : Fin 2) :
    posShift P Phat i j = max (Phat i j - P i j) 0 := by fin_cases j <;> simp [posShift_def]

/-- Coordinate evaluation of `negShift`. -/
@[simp, grind =]
theorem negShift_coord (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) (i : Fin n) (j : Fin 2) :
    negShift P Phat i j = max (P i j - Phat i j) 0 := by fin_cases j <;> simp [negShift_def]

/-- Every coordinate of `posShift P Phat` is nonnegative. -/
theorem isNonnegShift_posShift (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsNonnegShift (posShift P Phat) := fun i j ↦ by simp

/-- Every coordinate of `negShift P Phat` is nonnegative. -/
theorem isNonnegShift_negShift (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsNonnegShift (negShift P Phat) := fun i j ↦ by simp

/-- The positive shift from a configuration `P` to itself is zero. -/
@[simp, grind =]
theorem posShift_self (P : Fin n → EuclideanSpace ℝ (Fin 2)) : posShift P P = 0 :=
  funext fun i ↦ plane_ext (by simp) (by simp)

/-- The negative shift from a configuration `P` to itself is zero. -/
@[simp, grind =]
theorem negShift_self (P : Fin n → EuclideanSpace ℝ (Fin 2)) : negShift P P = 0 :=
  funext fun i ↦ plane_ext (by simp) (by simp)

/-- Reversing source and target configurations swaps `posShift` and `negShift`. -/
theorem posShift_swap (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    posShift Phat P = negShift P Phat :=
  funext fun i ↦ plane_ext (by simp) (by simp)

/-- Reversing source and target configurations swaps `negShift` and `posShift`. -/
theorem negShift_swap (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    negShift Phat P = posShift P Phat :=
  funext fun i ↦ plane_ext (by simp) (by simp)

/-- Difference between canonical positive and negative shifts recovers `Phat - P`. -/
@[simp, grind =]
theorem posShift_sub_negShift (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    posShift P Phat - negShift P Phat = Phat - P := by
  refine funext fun i ↦ PiLp.ext fun j ↦ ?_
  simp only [Pi.sub_apply, PiLp.sub_apply, posShift_coord, negShift_coord]
  rcases le_total 0 (Phat i j - P i j) with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]
    ring
  · rw [max_eq_right h, max_eq_left (by linarith)]
    ring

/-- Modifying `P` by `posShift P Phat` and `negShift P Phat` recovers `Phat`. -/
@[simp, grind =]
theorem modifiedPoints_posShift_negShift (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    modifiedPoints P (posShift P Phat) (negShift P Phat) = Phat := by
  refine funext fun i ↦ PiLp.ext fun j ↦ ?_
  have h := congrArg (fun v : Fin n → EuclideanSpace ℝ (Fin 2) ↦ v i j)
    (posShift_sub_negShift P Phat)
  simp only [Pi.sub_apply, PiLp.sub_apply] at h
  simp only [modifiedPoints_apply, PiLp.sub_apply, PiLp.add_apply]
  linarith

/-! ### 2. Modification Cost and Canonical Minimum Configuration Cost -/

/-- Linear coordinate modification cost
`∑ i, (cPlus i 0 * r i 0 + cPlus i 1 * r i 1 + cMinus i 0 * s i 0 + cMinus i 1 * s i 1)`. -/
def modCost (cPlus cMinus : Fin n → Fin 2 → ℝ) (r s : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin n,
    (cPlus i 0 * r i 0 + cPlus i 1 * r i 1 + cMinus i 0 * s i 0 + cMinus i 1 * s i 1)

/-- Definitional unfolding of `modCost`. -/
theorem modCost_def (cPlus cMinus : Fin n → Fin 2 → ℝ) (r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    modCost cPlus cMinus r s = ∑ i : Fin n,
      (cPlus i 0 * r i 0 + cPlus i 1 * r i 1 + cMinus i 0 * s i 0 + cMinus i 1 * s i 1) := by rfl

/-- Double-sum representation of `modCost` over clients `Fin n` and axes `Fin 2`. -/
theorem modCost_eq_sum_fin2 (cPlus cMinus : Fin n → Fin 2 → ℝ)
    (r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    modCost cPlus cMinus r s =
      ∑ i : Fin n, ∑ j : Fin 2, (cPlus i j * r i j + cMinus i j * s i j) := by
  rw [modCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_two]
  ring

/-- Zero shifts incur zero modification cost. -/
@[simp, grind =]
theorem modCost_zero_zero (cPlus cMinus : Fin n → Fin 2 → ℝ) : modCost cPlus cMinus 0 0 = 0 := by
  simp [modCost_def]

/-- Additivity of `modCost` with respect to the shift pairs `(r, s)`. -/
theorem modCost_add (cPlus cMinus : Fin n → Fin 2 → ℝ)
    (r₁ s₁ r₂ s₂ : Fin n → EuclideanSpace ℝ (Fin 2)) :
    modCost cPlus cMinus (r₁ + r₂) (s₁ + s₂) =
      modCost cPlus cMinus r₁ s₁ + modCost cPlus cMinus r₂ s₂ := by
  simp only [modCost_def, Pi.add_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Homogeneous scaling of `modCost` under real scalar multiplication. -/
theorem modCost_smul (cPlus cMinus : Fin n → Fin 2 → ℝ) (a : ℝ)
    (r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    modCost cPlus cMinus (a • r) (a • s) = a * modCost cPlus cMinus r s := by
  simp only [modCost_def, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Linearity of `modCost` across finite sums of shift families. -/
theorem modCost_sum {ι : Type*} (cPlus cMinus : Fin n → Fin 2 → ℝ) (I : Finset ι)
    (r s : ι → Fin n → EuclideanSpace ℝ (Fin 2)) :
    modCost cPlus cMinus (∑ k ∈ I, r k) (∑ k ∈ I, s k) =
      ∑ k ∈ I, modCost cPlus cMinus (r k) (s k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert k I hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, modCost_add, ih, Finset.sum_insert hk]

/-- Nonnegativity of `modCost` under nonnegative unit costs and nonnegative shifts. -/
theorem modCost_nonneg {cPlus cMinus : Fin n → Fin 2 → ℝ}
    (hcPlus : ∀ i j, 0 ≤ cPlus i j) (hcMinus : ∀ i j, 0 ≤ cMinus i j)
    {r s : Fin n → EuclideanSpace ℝ (Fin 2)} (hr : IsNonnegShift r) (hs : IsNonnegShift s) :
    0 ≤ modCost cPlus cMinus r s := by
  rw [modCost_eq_sum_fin2]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    add_nonneg (mul_nonneg (hcPlus i j) (hr i j)) (mul_nonneg (hcMinus i j) (hs i j))

/-- Under strictly positive unit modification costs, a nonnegative shift pair has zero cost if and
only if both shift vectors vanish. -/
theorem modCost_eq_zero_iff_of_pos {cPlus cMinus : Fin n → Fin 2 → ℝ}
    (hcPlus : ∀ i j, 0 < cPlus i j) (hcMinus : ∀ i j, 0 < cMinus i j)
    {r s : Fin n → EuclideanSpace ℝ (Fin 2)} (hr : IsNonnegShift r) (hs : IsNonnegShift s) :
    modCost cPlus cMinus r s = 0 ↔ r = 0 ∧ s = 0 := by
  refine ⟨fun hzero ↦ ?_, fun ⟨hr0, hs0⟩ ↦ by simp [hr0, hs0]⟩
  rw [modCost_eq_sum_fin2] at hzero
  have hterm : ∀ i : Fin n, ∀ j : Fin 2,
      cPlus i j * r i j + cMinus i j * s i j = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      add_nonneg (mul_nonneg (hcPlus i j).le (hr i j))
        (mul_nonneg (hcMinus i j).le (hs i j))).mp hzero
    intro i j
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      add_nonneg (mul_nonneg (hcPlus i j').le (hr i j'))
        (mul_nonneg (hcMinus i j').le (hs i j'))).mp (hi i (Finset.mem_univ i)) j
      (Finset.mem_univ j)
  refine ⟨funext fun i ↦ PiLp.ext fun j ↦ ?_, funext fun i ↦ PiLp.ext fun j ↦ ?_⟩
  · have hcr : cPlus i j * r i j ≤ 0 := by
      linarith [hterm i j, mul_nonneg (hcMinus i j).le (hs i j)]
    exact le_antisymm (nonpos_of_mul_nonpos_right hcr (hcPlus i j)) (hr i j)
  · have hcs : cMinus i j * s i j ≤ 0 := by
      linarith [hterm i j, mul_nonneg (hcPlus i j).le (hr i j)]
    exact le_antisymm (nonpos_of_mul_nonpos_right hcs (hcMinus i j)) (hs i j)

/-- Canonical minimum coordinate modification cost from `P` to `Phat`. -/
noncomputable def minConfigCost (cPlus cMinus : Fin n → Fin 2 → ℝ)
    (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  modCost cPlus cMinus (posShift P Phat) (negShift P Phat)

/-- Definitional unfolding of `minConfigCost`. -/
theorem minConfigCost_def (cPlus cMinus : Fin n → Fin 2 → ℝ)
    (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minConfigCost cPlus cMinus P Phat =
      modCost cPlus cMinus (posShift P Phat) (negShift P Phat) := by rfl

/-- Leaving a client configuration unchanged has zero canonical configuration cost. -/
@[simp, grind =]
theorem minConfigCost_self (cPlus cMinus : Fin n → Fin 2 → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) : minConfigCost cPlus cMinus P P = 0 := by
  simp [minConfigCost_def]

/-- Nonnegativity of `minConfigCost` under nonnegative unit costs. -/
theorem minConfigCost_nonneg {cPlus cMinus : Fin n → Fin 2 → ℝ}
    (hcPlus : ∀ i j, 0 ≤ cPlus i j) (hcMinus : ∀ i j, 0 ≤ cMinus i j)
    (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) : 0 ≤ minConfigCost cPlus cMinus P Phat :=
  modCost_nonneg hcPlus hcMinus (isNonnegShift_posShift P Phat) (isNonnegShift_negShift P Phat)

/-- Explicit coordinatewise formula for `minConfigCost`. -/
theorem minConfigCost_eq_sum (cPlus cMinus : Fin n → Fin 2 → ℝ)
    (P Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minConfigCost cPlus cMinus P Phat = ∑ i : Fin n,
      (cPlus i 0 * max (Phat i 0 - P i 0) 0 + cPlus i 1 * max (Phat i 1 - P i 1) 0 +
        cMinus i 0 * max (P i 0 - Phat i 0) 0 + cMinus i 1 * max (P i 1 - Phat i 1) 0) := by
  simp [minConfigCost_def, modCost_def]

/-- Whenever `0 ≤ cPlus i j + cMinus i j`, `(posShift, negShift)` achieves the minimum modification
cost among all nonnegative shift pairs transforming `P` into `Phat`. -/
theorem minConfigCost_le_modCost {cPlus cMinus : Fin n → Fin 2 → ℝ}
    (hc : ∀ i j, 0 ≤ cPlus i j + cMinus i j) {P Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hmod : modifiedPoints P r s = Phat) (hr : IsNonnegShift r) (hs : IsNonnegShift s) :
    minConfigCost cPlus cMinus P Phat ≤ modCost cPlus cMinus r s := by
  rw [minConfigCost_def, modCost_eq_sum_fin2, modCost_eq_sum_fin2]
  refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have hdiff : Phat i j - P i j = r i j - s i j := by
    have hij := congrArg (fun v : Fin n → EuclideanSpace ℝ (Fin 2) ↦ v i j) hmod
    simp only [modifiedPoints_apply, PiLp.sub_apply, PiLp.add_apply] at hij
    linarith
  have hr_ge : posShift P Phat i j ≤ r i j := by
    rw [posShift_coord, max_le_iff]
    exact ⟨by linarith [hs i j], hr i j⟩
  have hdelta_eq : s i j - negShift P Phat i j = r i j - posShift P Phat i j := by
    have hsub := congrArg (fun v : Fin n → EuclideanSpace ℝ (Fin 2) ↦ v i j)
      (posShift_sub_negShift P Phat)
    simp only [Pi.sub_apply, PiLp.sub_apply] at hsub
    linarith
  have hnonneg : 0 ≤ (cPlus i j + cMinus i j) * (r i j - posShift P Phat i j) :=
    mul_nonneg (hc i j) (sub_nonneg.mpr hr_ge)
  have hident : (cPlus i j * r i j + cMinus i j * s i j) -
      (cPlus i j * posShift P Phat i j + cMinus i j * negShift P Phat i j) =
      (cPlus i j + cMinus i j) * (r i j - posShift P Phat i j) := by
    linear_combination cMinus i j * hdelta_eq
  linarith

/-- Dominance of `minConfigCost` over `modCost` under nonnegative unit costs. -/
theorem minConfigCost_le_modCost_of_nonneg {cPlus cMinus : Fin n → Fin 2 → ℝ}
    (hcPlus : ∀ i j, 0 ≤ cPlus i j) (hcMinus : ∀ i j, 0 ≤ cMinus i j)
    {P Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hmod : modifiedPoints P r s = Phat) (hr : IsNonnegShift r) (hs : IsNonnegShift s) :
    minConfigCost cPlus cMinus P Phat ≤ modCost cPlus cMinus r s :=
  minConfigCost_le_modCost (fun i j ↦ add_nonneg (hcPlus i j) (hcMinus i j)) hmod hr hs

/-- Subadditivity (triangle inequality) of `minConfigCost` under nonnegative unit costs. -/
theorem minConfigCost_triangle {cPlus cMinus : Fin n → Fin 2 → ℝ}
    (hcPlus : ∀ i j, 0 ≤ cPlus i j) (hcMinus : ∀ i j, 0 ≤ cMinus i j)
    (P₁ P₂ P₃ : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minConfigCost cPlus cMinus P₁ P₃ ≤
      minConfigCost cPlus cMinus P₁ P₂ + minConfigCost cPlus cMinus P₂ P₃ := by
  rw [minConfigCost_def cPlus cMinus P₁ P₂, minConfigCost_def cPlus cMinus P₂ P₃, ← modCost_add]
  refine minConfigCost_le_modCost_of_nonneg hcPlus hcMinus ?_
    ((isNonnegShift_posShift P₁ P₂).add (isNonnegShift_posShift P₂ P₃))
    ((isNonnegShift_negShift P₁ P₂).add (isNonnegShift_negShift P₂ P₃))
  rw [← modifiedPoints_modifiedPoints, modifiedPoints_posShift_negShift,
    modifiedPoints_posShift_negShift]

end Shifts

/-! ### 3. Forward Problem, Semi-Infinite Inverse Problem, and `SemiInfiniteProgram` Bridge -/

section ForwardAndInverse

variable {n : ℕ}
  (f : EuclideanSpace ℝ (Fin 2) → (Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ)
  (cPlus cMinus : Fin n → Fin 2 → ℝ) (w : Fin n → ℝ)
  (P : Fin n → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2))

/-- Global optimality of a planar facility location `xStar` for minimizing `x ↦ f x w P`. -/
def IsForwardOptimal (xStar : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin 2), f xStar w P ≤ f x w P

/-- Definitional unfolding of `IsForwardOptimal`. -/
theorem isForwardOptimal_def (xStar : EuclideanSpace ℝ (Fin 2)) :
    IsForwardOptimal f w P xStar = (∀ x : EuclideanSpace ℝ (Fin 2), f xStar w P ≤ f x w P) := by rfl

/-- Feasibility of `(Phat, r, s)` for the semi-infinite inverse facility location problem. -/
def IsInverseFeasible (Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsForwardOptimal f w Phat xBar ∧
    modifiedPoints P r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s

/-- Definitional unfolding of `IsInverseFeasible`. -/
theorem isInverseFeasible_def (Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsInverseFeasible f w P xBar Phat r s =
      (IsForwardOptimal f w Phat xBar ∧
        modifiedPoints P r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s) := by rfl

/-- Global optimality of `(Phat, r, s)` for the semi-infinite inverse facility location problem. -/
def IsInverseOptimal (Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsInverseFeasible f w P xBar Phat r s ∧
    ∀ P' r' s', IsInverseFeasible f w P xBar P' r' s' →
      modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s'

/-- Definitional unfolding of `IsInverseOptimal`. -/
theorem isInverseOptimal_def (Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsInverseOptimal f cPlus cMinus w P xBar Phat r s =
      (IsInverseFeasible f w P xBar Phat r s ∧
        ∀ P' r' s', IsInverseFeasible f w P xBar P' r' s' →
          modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s') := by rfl

/-- Configuration-level inverse feasibility of `Phat` from `P`. -/
def IsConfigInverseFeasible (Phat : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ r s, IsInverseFeasible f w P xBar Phat r s

/-- Definitional unfolding of `IsConfigInverseFeasible`. -/
theorem isConfigInverseFeasible_def (Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsConfigInverseFeasible f w P xBar Phat = ∃ r s, IsInverseFeasible f w P xBar Phat r s := by rfl

/-- Configuration-level inverse optimality of `Phat` from `P`. -/
def IsConfigInverseOptimal (Phat : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∃ r s, IsInverseOptimal f cPlus cMinus w P xBar Phat r s

/-- Definitional unfolding of `IsConfigInverseOptimal`. -/
theorem isConfigInverseOptimal_def (Phat : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsConfigInverseOptimal f cPlus cMinus w P xBar Phat =
      ∃ r s, IsInverseOptimal f cPlus cMinus w P xBar Phat r s := by rfl

/-- Canonical `Optimization.SemiInfiniteProgram` representation of the inverse problem over shift
pairs `(r, s)` indexed by planar candidate locations `x : EuclideanSpace ℝ (Fin 2)`. -/
def inverseSIP :
    Optimization.SemiInfiniteProgram
      ((Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → EuclideanSpace ℝ (Fin 2)))
      (EuclideanSpace ℝ (Fin 2)) where
  baseSet := {rs | IsNonnegShift rs.1 ∧ IsNonnegShift rs.2}
  indexSet := Set.univ
  obj rs := modCost cPlus cMinus rs.1 rs.2
  constraint rs x :=
    f xBar w (modifiedPoints P rs.1 rs.2) - f x w (modifiedPoints P rs.1 rs.2)

/-- Base set of `inverseSIP`. -/
@[simp, grind =]
theorem inverseSIP_baseSet :
    (inverseSIP f cPlus cMinus w P xBar).baseSet =
      {rs | IsNonnegShift rs.1 ∧ IsNonnegShift rs.2} := by rfl

/-- Index set of `inverseSIP`. -/
@[simp, grind =]
theorem inverseSIP_indexSet : (inverseSIP f cPlus cMinus w P xBar).indexSet = Set.univ := by rfl

/-- Objective function of `inverseSIP`. -/
@[simp, grind =]
theorem inverseSIP_obj
    (rs : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → EuclideanSpace ℝ (Fin 2))) :
    (inverseSIP f cPlus cMinus w P xBar).obj rs = modCost cPlus cMinus rs.1 rs.2 := by rfl

/-- Parametric constraint function of `inverseSIP`. -/
@[simp, grind =]
theorem inverseSIP_constraint (x : EuclideanSpace ℝ (Fin 2))
    (rs : (Fin n → EuclideanSpace ℝ (Fin 2)) × (Fin n → EuclideanSpace ℝ (Fin 2))) :
    (inverseSIP f cPlus cMinus w P xBar).constraint rs x =
      f xBar w (modifiedPoints P rs.1 rs.2) - f x w (modifiedPoints P rs.1 rs.2) := by rfl

variable {f cPlus cMinus w P xBar}
variable {Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)}
  {xStar x₀ x₁ : EuclideanSpace ℝ (Fin 2)}

/-- Unfolding equivalence for `IsForwardOptimal`. -/
@[simp, grind =]
theorem isForwardOptimal_iff :
    IsForwardOptimal f w P xStar ↔ ∀ x : EuclideanSpace ℝ (Fin 2), f xStar w P ≤ f x w P := by rfl

/-- Any point achieving an objective value no larger than a forward-optimal point is optimal. -/
theorem IsForwardOptimal.of_obj_le (h₀ : IsForwardOptimal f w P x₀) (hle : f x₁ w P ≤ f x₀ w P) :
    IsForwardOptimal f w P x₁ := fun x ↦ hle.trans (h₀ x)

/-- Any point achieving the same objective value as a forward-optimal point is optimal. -/
theorem IsForwardOptimal.of_obj_eq (h₀ : IsForwardOptimal f w P x₀) (heq : f x₁ w P = f x₀ w P) :
    IsForwardOptimal f w P x₁ := h₀.of_obj_le heq.le

/-- Any two forward-optimal solutions achieve the same forward objective value. -/
theorem IsForwardOptimal.obj_eq_of_isForwardOptimal (h₀ : IsForwardOptimal f w P x₀)
    (h₁ : IsForwardOptimal f w P x₁) : f x₀ w P = f x₁ w P :=
  le_antisymm (h₀ x₁) (h₁ x₀)

/-- Given a known forward minimizer `x₀`, `x₁` is forward-optimal iff `f x₁ w P = f x₀ w P`. -/
theorem isForwardOptimal_iff_obj_eq_of_isForwardOptimal (h₀ : IsForwardOptimal f w P x₀) :
    IsForwardOptimal f w P x₁ ↔ f x₁ w P = f x₀ w P :=
  ⟨fun h₁ ↦ h₁.obj_eq_of_isForwardOptimal h₀, h₀.of_obj_eq⟩

/-- Unfolding equivalence for `IsInverseFeasible`. -/
@[simp, grind =]
theorem isInverseFeasible_iff :
    IsInverseFeasible f w P xBar Phat r s ↔
      IsForwardOptimal f w Phat xBar ∧
        modifiedPoints P r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s := by rfl

/-- Canonical shift witness `(posShift P Phat, negShift P Phat)` for inverse feasibility. -/
theorem IsInverseFeasible.posShift_negShift (hopt : IsForwardOptimal f w Phat xBar) :
    IsInverseFeasible f w P xBar Phat (posShift P Phat) (negShift P Phat) :=
  ⟨hopt, modifiedPoints_posShift_negShift P Phat,
    isNonnegShift_posShift P Phat, isNonnegShift_negShift P Phat⟩

/-- Zero-shift inverse feasibility when `xBar` is already forward-optimal for `P`. -/
theorem IsInverseFeasible.zero_zero (hopt : IsForwardOptimal f w P xBar) :
    IsInverseFeasible f w P xBar P 0 0 :=
  ⟨hopt, modifiedPoints_zero_zero P, isNonnegShift_zero, isNonnegShift_zero⟩

/-- Unfolding equivalence for `IsInverseOptimal`. -/
@[simp, grind =]
theorem isInverseOptimal_iff :
    IsInverseOptimal f cPlus cMinus w P xBar Phat r s ↔
      IsInverseFeasible f w P xBar Phat r s ∧
        ∀ P' r' s', IsInverseFeasible f w P xBar P' r' s' →
          modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s' := by rfl

/-- When `xBar` is already forward-optimal for `P` and unit costs are nonnegative, `(P, 0, 0)` is
optimal for the inverse problem. -/
theorem IsInverseOptimal.zero_zero (hcPlus : ∀ i j, 0 ≤ cPlus i j)
    (hcMinus : ∀ i j, 0 ≤ cMinus i j) (hopt : IsForwardOptimal f w P xBar) :
    IsInverseOptimal f cPlus cMinus w P xBar P 0 0 := by
  refine ⟨IsInverseFeasible.zero_zero hopt, fun P' r' s' hf' ↦ ?_⟩
  rw [modCost_zero_zero]
  exact modCost_nonneg hcPlus hcMinus hf'.2.2.1 hf'.2.2.2

/-- Existential characterization of `IsConfigInverseFeasible`. -/
theorem isConfigInverseFeasible_iff_exists :
    IsConfigInverseFeasible f w P xBar Phat ↔ ∃ r s, IsInverseFeasible f w P xBar Phat r s := by rfl

/-- Configuration inverse feasibility reduces to forward optimality of `xBar` at `Phat`. -/
@[simp, grind =]
theorem isConfigInverseFeasible_iff :
    IsConfigInverseFeasible f w P xBar Phat ↔ IsForwardOptimal f w Phat xBar :=
  ⟨fun ⟨_, _, hf⟩ ↦ hf.1, fun hopt ↦ ⟨_, _, IsInverseFeasible.posShift_negShift hopt⟩⟩

/-- Unfolding equivalence for `IsConfigInverseOptimal`. -/
@[simp, grind =]
theorem isConfigInverseOptimal_iff :
    IsConfigInverseOptimal f cPlus cMinus w P xBar Phat ↔
      ∃ r s, IsInverseOptimal f cPlus cMinus w P xBar Phat r s := by rfl

/-- Projecting an optimal inverse solution `(Phat, r, s)` to its configuration `Phat`. -/
theorem IsInverseOptimal.isConfigInverseOptimal
    (h : IsInverseOptimal f cPlus cMinus w P xBar Phat r s) :
    IsConfigInverseOptimal f cPlus cMinus w P xBar Phat := ⟨r, s, h⟩

/-- Under `0 ≤ cPlus i j + cMinus i j`, any optimal inverse solution `(Phat, r, s)` achieves the
canonical cost `minConfigCost cPlus cMinus P Phat`. -/
theorem IsInverseOptimal.modCost_eq_minConfigCost (hc : ∀ i j, 0 ≤ cPlus i j + cMinus i j)
    (h : IsInverseOptimal f cPlus cMinus w P xBar Phat r s) :
    modCost cPlus cMinus r s = minConfigCost cPlus cMinus P Phat :=
  le_antisymm
    (h.2 Phat (posShift P Phat) (negShift P Phat) (IsInverseFeasible.posShift_negShift h.1.1))
    (minConfigCost_le_modCost hc h.1.2.1 h.1.2.2.1 h.1.2.2.2)

/-- Under `0 ≤ cPlus i j + cMinus i j`, `Phat` is configuration-optimal iff `xBar` is
forward-optimal for `Phat` and `Phat` minimizes `minConfigCost` among forward-optimal configs. -/
theorem isConfigInverseOptimal_iff_minConfigCost (hc : ∀ i j, 0 ≤ cPlus i j + cMinus i j) :
    IsConfigInverseOptimal f cPlus cMinus w P xBar Phat ↔
      IsForwardOptimal f w Phat xBar ∧
        ∀ P', IsForwardOptimal f w P' xBar →
          minConfigCost cPlus cMinus P Phat ≤ minConfigCost cPlus cMinus P P' := by
  constructor
  · rintro ⟨r, s, hfeas, hmin⟩
    refine ⟨hfeas.1, fun P' hP' ↦ ?_⟩
    exact (minConfigCost_le_modCost hc hfeas.2.1 hfeas.2.2.1 hfeas.2.2.2).trans
      (hmin P' (posShift P P') (negShift P P') (IsInverseFeasible.posShift_negShift hP'))
  · rintro ⟨hopt, hmin⟩
    refine ⟨posShift P Phat, negShift P Phat, IsInverseFeasible.posShift_negShift hopt, ?_⟩
    intro P' r' s' hf'
    exact (hmin P' hf'.1).trans (minConfigCost_le_modCost hc hf'.2.1 hf'.2.2.1 hf'.2.2.2)

/-- Under `0 ≤ cPlus i j + cMinus i j`, configuration optimality of `Phat` is equivalent to
inverse optimality of `(Phat, posShift P Phat, negShift P Phat)`. -/
theorem isConfigInverseOptimal_iff_posShift_negShift (hc : ∀ i j, 0 ≤ cPlus i j + cMinus i j) :
    IsConfigInverseOptimal f cPlus cMinus w P xBar Phat ↔
      IsInverseOptimal f cPlus cMinus w P xBar Phat (posShift P Phat) (negShift P Phat) := by
  refine ⟨fun h ↦ ?_, IsInverseOptimal.isConfigInverseOptimal⟩
  rw [isConfigInverseOptimal_iff_minConfigCost hc] at h
  exact ⟨IsInverseFeasible.posShift_negShift h.1, fun P' r' s' hf' ↦
    (h.2 P' hf'.1).trans (minConfigCost_le_modCost hc hf'.2.1 hf'.2.2.1 hf'.2.2.2)⟩

/-- Characterization of `S`-relaxed feasibility in `inverseSIP`. -/
theorem inverseSIP_isFeasibleOn_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    (inverseSIP f cPlus cMinus w P xBar).IsFeasibleOn S (r, s) ↔
      (∀ x ∈ S, f xBar w (modifiedPoints P r s) ≤ f x w (modifiedPoints P r s)) ∧
        IsNonnegShift r ∧ IsNonnegShift s := by
  simp only [Optimization.SemiInfiniteProgram.isFeasibleOn_iff,
    Optimization.SemiInfiniteProgram.mem_feasibleOn_iff, inverseSIP_baseSet,
    inverseSIP_constraint, Set.mem_ofPred_eq, sub_nonpos]
  tauto

/-- Characterization of `S`-relaxed optimality in `inverseSIP`. -/
theorem inverseSIP_isOptimalOn_iff {S : Set (EuclideanSpace ℝ (Fin 2))} :
    (inverseSIP f cPlus cMinus w P xBar).IsOptimalOn S (r, s) ↔
      ((∀ x ∈ S, f xBar w (modifiedPoints P r s) ≤ f x w (modifiedPoints P r s)) ∧
        IsNonnegShift r ∧ IsNonnegShift s) ∧
        ∀ r' s', (∀ x ∈ S, f xBar w (modifiedPoints P r' s') ≤ f x w (modifiedPoints P r' s')) →
          IsNonnegShift r' → IsNonnegShift s' →
          modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s' := by
  rw [Optimization.SemiInfiniteProgram.isOptimalOn_iff, isMinOn_iff,
    ← Optimization.SemiInfiniteProgram.isFeasibleOn_iff, inverseSIP_isFeasibleOn_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin r' s' hcut hr' hs' ↦ ?_, fun hmin rs' hrs' ↦ ?_⟩
  · refine hmin (r', s') ?_
    rw [← Optimization.SemiInfiniteProgram.isFeasibleOn_iff, inverseSIP_isFeasibleOn_iff]
    exact ⟨hcut, hr', hs'⟩
  · rw [← Optimization.SemiInfiniteProgram.isFeasibleOn_iff, inverseSIP_isFeasibleOn_iff] at hrs'
    exact hmin rs'.1 rs'.2 hrs'.1 hrs'.2.1 hrs'.2.2

/-- Equivalence between full `SemiInfiniteProgram.IsFeasible` on `inverseSIP` and
`IsInverseFeasible`. -/
theorem inverseSIP_isFeasible_iff :
    (inverseSIP f cPlus cMinus w P xBar).IsFeasible (r, s) ↔
      IsInverseFeasible f w P xBar (modifiedPoints P r s) r s := by
  simp only [Optimization.SemiInfiniteProgram.isFeasible_iff,
    Optimization.SemiInfiniteProgram.mem_feasibleSet_iff, inverseSIP_baseSet,
    inverseSIP_indexSet, inverseSIP_constraint, Set.mem_ofPred_eq, Set.mem_univ,
    forall_true_left, sub_nonpos, isInverseFeasible_iff, isForwardOptimal_iff, true_and]
  tauto

/-- Equivalence between full `SemiInfiniteProgram.IsOptimal` on `inverseSIP` and
`IsInverseOptimal`. -/
theorem inverseSIP_isOptimal_iff :
    (inverseSIP f cPlus cMinus w P xBar).IsOptimal (r, s) ↔
      IsInverseOptimal f cPlus cMinus w P xBar (modifiedPoints P r s) r s := by
  rw [Optimization.SemiInfiniteProgram.isOptimal_iff, isMinOn_iff,
    ← Optimization.SemiInfiniteProgram.isFeasible_iff, inverseSIP_isFeasible_iff,
    isInverseOptimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin P' r' s' hf' ↦ ?_, fun hmin rs' hrs' ↦ ?_⟩
  · refine hmin (r', s') ?_
    rw [← Optimization.SemiInfiniteProgram.isFeasible_iff, inverseSIP_isFeasible_iff]
    rwa [hf'.2.1]
  · rw [← Optimization.SemiInfiniteProgram.isFeasible_iff, inverseSIP_isFeasible_iff] at hrs'
    exact hmin (modifiedPoints P rs'.1 rs'.2) rs'.1 rs'.2 hrs'

end ForwardAndInverse

/-! ### 4. Finite-Constraint Subproblems and Algorithm Trajectories -/

section SubproblemsAndRuns

variable {n : ℕ}
  (f : EuclideanSpace ℝ (Fin 2) → (Fin n → ℝ) → (Fin n → EuclideanSpace ℝ (Fin 2)) → ℝ)
  (cPlus cMinus : Fin n → Fin 2 → ℝ) (w : Fin n → ℝ)

/-- Feasibility for the cumulative-cut subproblem enforcing `f xBar w Phat ≤ f (xSeq k) w Phat`
for all `k ≤ t` relative to base configuration `Pbase`. -/
def IsSubproblemA3Feasible (xBar : EuclideanSpace ℝ (Fin 2))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ k ≤ t, f xBar w Phat ≤ f (xSeq k) w Phat) ∧
    modifiedPoints Pbase r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s

/-- Definitional unfolding of `IsSubproblemA3Feasible`. -/
theorem isSubproblemA3Feasible_def (xBar : EuclideanSpace ℝ (Fin 2))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsSubproblemA3Feasible f w xBar xSeq t Pbase Phat r s =
      ((∀ k ≤ t, f xBar w Phat ≤ f (xSeq k) w Phat) ∧
        modifiedPoints Pbase r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s) := by rfl

/-- Global optimality for the cumulative-cut subproblem minimizing `modCost cPlus cMinus r s`. -/
def IsSubproblemA3Optimal (xBar : EuclideanSpace ℝ (Fin 2))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsSubproblemA3Feasible f w xBar xSeq t Pbase Phat r s ∧
    ∀ P' r' s', IsSubproblemA3Feasible f w xBar xSeq t Pbase P' r' s' →
      modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s'

/-- Definitional unfolding of `IsSubproblemA3Optimal`. -/
theorem isSubproblemA3Optimal_def (xBar : EuclideanSpace ℝ (Fin 2))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ)
    (Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsSubproblemA3Optimal f cPlus cMinus w xBar xSeq t Pbase Phat r s =
      (IsSubproblemA3Feasible f w xBar xSeq t Pbase Phat r s ∧
        ∀ P' r' s', IsSubproblemA3Feasible f w xBar xSeq t Pbase P' r' s' →
          modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s') := by rfl

/-- Feasibility for the single-cut subproblem enforcing `f xBar w Phat ≤ f xt w Phat`. -/
def IsSubproblemA4Feasible (xBar xt : EuclideanSpace ℝ (Fin 2))
    (Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  f xBar w Phat ≤ f xt w Phat ∧
    modifiedPoints Pbase r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s

/-- Definitional unfolding of `IsSubproblemA4Feasible`. -/
theorem isSubproblemA4Feasible_def (xBar xt : EuclideanSpace ℝ (Fin 2))
    (Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsSubproblemA4Feasible f w xBar xt Pbase Phat r s =
      (f xBar w Phat ≤ f xt w Phat ∧
        modifiedPoints Pbase r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s) := by rfl

/-- Global optimality for the single-cut subproblem minimizing `modCost cPlus cMinus r s`. -/
def IsSubproblemA4Optimal (xBar xt : EuclideanSpace ℝ (Fin 2))
    (Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) : Prop :=
  IsSubproblemA4Feasible f w xBar xt Pbase Phat r s ∧
    ∀ P' r' s', IsSubproblemA4Feasible f w xBar xt Pbase P' r' s' →
      modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s'

/-- Definitional unfolding of `IsSubproblemA4Optimal`. -/
theorem isSubproblemA4Optimal_def (xBar xt : EuclideanSpace ℝ (Fin 2))
    (Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)) :
    IsSubproblemA4Optimal f cPlus cMinus w xBar xt Pbase Phat r s =
      (IsSubproblemA4Feasible f w xBar xt Pbase Phat r s ∧
        ∀ P' r' s', IsSubproblemA4Feasible f w xBar xt Pbase P' r' s' →
          modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s') := by rfl

/-- Trajectory predicate for the literal incremental cumulative-cut algorithm `ISFLP1`. -/
structure IsISFLP1Run (P : Fin n → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2))
    (PSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)) (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
    (rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- Initial configuration equals `P`. -/
  init_eq : PSeq 0 = P
  /-- At each iteration `k`, `xSeq k` is forward-optimal for `PSeq k`. -/
  forward_opt : ∀ k, IsForwardOptimal f w (PSeq k) (xSeq k)
  /-- At each iteration `k`, `(PSeq (k + 1), rSeq k, sSeq k)` solves the cumulative-cut subproblem
  anchored at `PSeq k`. -/
  step_opt : ∀ k, IsSubproblemA3Optimal f cPlus cMinus w xBar xSeq k
    (PSeq k) (PSeq (k + 1)) (rSeq k) (sSeq k)

/-- Trajectory predicate for the literal incremental single-cut algorithm `ISFLP2`. -/
structure IsISFLP2Run (P : Fin n → EuclideanSpace ℝ (Fin 2)) (xBar : EuclideanSpace ℝ (Fin 2))
    (PSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)) (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
    (rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- Initial configuration equals `P`. -/
  init_eq : PSeq 0 = P
  /-- At each iteration `k`, `xSeq k` is forward-optimal for `PSeq k`. -/
  forward_opt : ∀ k, IsForwardOptimal f w (PSeq k) (xSeq k)
  /-- At each iteration `k`, `(PSeq (k + 1), rSeq k, sSeq k)` solves the single-cut subproblem at
  `xSeq k` anchored at `PSeq k`. -/
  step_opt : ∀ k, IsSubproblemA4Optimal f cPlus cMinus w xBar (xSeq k)
    (PSeq k) (PSeq (k + 1)) (rSeq k) (sSeq k)

/-- Trajectory predicate for the master-problem row-generation formulation of `ISFLP1` anchored at
the initial configuration `P`. -/
structure IsAnchoredISFLP1Run (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (xBar : EuclideanSpace ℝ (Fin 2)) (PSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
    (rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- Initial configuration equals `P`. -/
  init_eq : PSeq 0 = P
  /-- At each iteration `k`, `xSeq k` is forward-optimal for `PSeq k`. -/
  forward_opt : ∀ k, IsForwardOptimal f w (PSeq k) (xSeq k)
  /-- At each iteration `k`, `(PSeq (k + 1), rSeq k, sSeq k)` solves the cumulative-cut master
  subproblem anchored at `P`. -/
  step_opt : ∀ k, IsSubproblemA3Optimal f cPlus cMinus w xBar xSeq k
    P (PSeq (k + 1)) (rSeq k) (sSeq k)

/-- Trajectory predicate for the single-cut formulation of `ISFLP2` anchored at the initial
configuration `P`. -/
structure IsAnchoredISFLP2Run (P : Fin n → EuclideanSpace ℝ (Fin 2))
    (xBar : EuclideanSpace ℝ (Fin 2)) (PSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2))
    (xSeq : ℕ → EuclideanSpace ℝ (Fin 2))
    (rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)) : Prop where
  /-- Initial configuration equals `P`. -/
  init_eq : PSeq 0 = P
  /-- At each iteration `k`, `xSeq k` is forward-optimal for `PSeq k`. -/
  forward_opt : ∀ k, IsForwardOptimal f w (PSeq k) (xSeq k)
  /-- At each iteration `k`, `(PSeq (k + 1), rSeq k, sSeq k)` solves the single-cut subproblem at
  `xSeq k` anchored at `P`. -/
  step_opt : ∀ k, IsSubproblemA4Optimal f cPlus cMinus w xBar (xSeq k)
    P (PSeq (k + 1)) (rSeq k) (sSeq k)

variable {f cPlus cMinus w}
variable {P Pbase Phat r s : Fin n → EuclideanSpace ℝ (Fin 2)}
  {xBar xt : EuclideanSpace ℝ (Fin 2)}
  {PSeq rSeq sSeq : ℕ → Fin n → EuclideanSpace ℝ (Fin 2)}
  {xSeq : ℕ → EuclideanSpace ℝ (Fin 2)} {t : ℕ}

/-- Unfolding equivalence for `IsSubproblemA3Feasible`. -/
@[simp, grind =]
theorem isSubproblemA3Feasible_iff :
    IsSubproblemA3Feasible f w xBar xSeq t Pbase Phat r s ↔
      (∀ k ≤ t, f xBar w Phat ≤ f (xSeq k) w Phat) ∧
        modifiedPoints Pbase r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s := by rfl

/-- Unfolding equivalence for `IsSubproblemA3Optimal`. -/
@[simp, grind =]
theorem isSubproblemA3Optimal_iff :
    IsSubproblemA3Optimal f cPlus cMinus w xBar xSeq t Pbase Phat r s ↔
      IsSubproblemA3Feasible f w xBar xSeq t Pbase Phat r s ∧
        ∀ P' r' s', IsSubproblemA3Feasible f w xBar xSeq t Pbase P' r' s' →
          modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s' := by rfl

/-- Unfolding equivalence for `IsSubproblemA4Feasible`. -/
@[simp, grind =]
theorem isSubproblemA4Feasible_iff :
    IsSubproblemA4Feasible f w xBar xt Pbase Phat r s ↔
      f xBar w Phat ≤ f xt w Phat ∧
        modifiedPoints Pbase r s = Phat ∧ IsNonnegShift r ∧ IsNonnegShift s := by rfl

/-- Unfolding equivalence for `IsSubproblemA4Optimal`. -/
@[simp, grind =]
theorem isSubproblemA4Optimal_iff :
    IsSubproblemA4Optimal f cPlus cMinus w xBar xt Pbase Phat r s ↔
      IsSubproblemA4Feasible f w xBar xt Pbase Phat r s ∧
        ∀ P' r' s', IsSubproblemA4Feasible f w xBar xt Pbase P' r' s' →
          modCost cPlus cMinus r s ≤ modCost cPlus cMinus r' s' := by rfl

/-- At iteration `t = 0`, cumulative-cut feasibility coincides with single-cut feasibility. -/
theorem isSubproblemA3Feasible_zero_iff :
    IsSubproblemA3Feasible f w xBar xSeq 0 Pbase Phat r s ↔
      IsSubproblemA4Feasible f w xBar (xSeq 0) Pbase Phat r s := by simp

/-- At iteration `t = 0`, cumulative-cut optimality coincides with single-cut optimality. -/
theorem isSubproblemA3Optimal_zero_iff :
    IsSubproblemA3Optimal f cPlus cMinus w xBar xSeq 0 Pbase Phat r s ↔
      IsSubproblemA4Optimal f cPlus cMinus w xBar (xSeq 0) Pbase Phat r s := by
  simp only [isSubproblemA3Optimal_iff, isSubproblemA4Optimal_iff,
    isSubproblemA3Feasible_zero_iff]

/-- Cumulative-cut feasibility at horizon `t` implies single-cut feasibility at `xSeq t`. -/
theorem IsSubproblemA3Feasible.isSubproblemA4Feasible
    (h : IsSubproblemA3Feasible f w xBar xSeq t Pbase Phat r s) :
    IsSubproblemA4Feasible f w xBar (xSeq t) Pbase Phat r s :=
  ⟨h.1 t le_rfl, h.2⟩

/-- Antitonicity of cumulative-cut feasibility in the horizon `t`. -/
theorem IsSubproblemA3Feasible.of_le {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂)
    (h : IsSubproblemA3Feasible f w xBar xSeq t₂ Pbase Phat r s) :
    IsSubproblemA3Feasible f w xBar xSeq t₁ Pbase Phat r s :=
  ⟨fun k hk ↦ h.1 k (hk.trans ht), h.2⟩

/-- Any inverse-feasible tuple relative to `P` is feasible for the cumulative-cut subproblem
anchored at `Pbase = P`. -/
theorem IsInverseFeasible.isSubproblemA3Feasible (h : IsInverseFeasible f w P xBar Phat r s)
    (xSeq : ℕ → EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    IsSubproblemA3Feasible f w xBar xSeq t P Phat r s :=
  ⟨fun k _ ↦ h.1 (xSeq k), h.2⟩

/-- Any inverse-feasible tuple relative to `P` is feasible for the single-cut subproblem anchored
at `Pbase = P`. -/
theorem IsInverseFeasible.isSubproblemA4Feasible (h : IsInverseFeasible f w P xBar Phat r s)
    (xt : EuclideanSpace ℝ (Fin 2)) :
    IsSubproblemA4Feasible f w xBar xt P Phat r s :=
  ⟨h.1 xt, h.2⟩

/-- Bridge between relaxed feasibility on `inverseSIP` over `xSeq '' Set.Iic t` and
`IsSubproblemA3Feasible` anchored at `P`. -/
theorem inverseSIP_isFeasibleOn_image_Iic_iff :
    (inverseSIP f cPlus cMinus w P xBar).IsFeasibleOn (xSeq '' Set.Iic t) (r, s) ↔
      IsSubproblemA3Feasible f w xBar xSeq t P (modifiedPoints P r s) r s := by
  rw [inverseSIP_isFeasibleOn_iff, isSubproblemA3Feasible_iff]
  simp [Set.mem_image, Set.mem_Iic]

/-- Bridge between relaxed optimality on `inverseSIP` over `xSeq '' Set.Iic t` and
`IsSubproblemA3Optimal` anchored at `P`. -/
theorem inverseSIP_isOptimalOn_image_Iic_iff :
    (inverseSIP f cPlus cMinus w P xBar).IsOptimalOn (xSeq '' Set.Iic t) (r, s) ↔
      IsSubproblemA3Optimal f cPlus cMinus w xBar xSeq t P (modifiedPoints P r s) r s := by
  rw [Optimization.SemiInfiniteProgram.isOptimalOn_iff, isMinOn_iff,
    ← Optimization.SemiInfiniteProgram.isFeasibleOn_iff,
    inverseSIP_isFeasibleOn_image_Iic_iff, isSubproblemA3Optimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin P' r' s' hf' ↦ ?_, fun hmin rs' hrs' ↦ ?_⟩
  · refine hmin (r', s') ?_
    rw [← Optimization.SemiInfiniteProgram.isFeasibleOn_iff,
      inverseSIP_isFeasibleOn_image_Iic_iff]
    rwa [hf'.2.1]
  · rw [← Optimization.SemiInfiniteProgram.isFeasibleOn_iff,
      inverseSIP_isFeasibleOn_image_Iic_iff] at hrs'
    exact hmin (modifiedPoints P rs'.1 rs'.2) rs'.1 rs'.2 hrs'

/-- Bridge between relaxed feasibility on `inverseSIP` over `{xt}` and `IsSubproblemA4Feasible`
anchored at `P`. -/
theorem inverseSIP_isFeasibleOn_singleton_iff :
    (inverseSIP f cPlus cMinus w P xBar).IsFeasibleOn {xt} (r, s) ↔
      IsSubproblemA4Feasible f w xBar xt P (modifiedPoints P r s) r s := by
  rw [inverseSIP_isFeasibleOn_iff, isSubproblemA4Feasible_iff]
  simp

/-- Bridge between relaxed optimality on `inverseSIP` over `{xt}` and `IsSubproblemA4Optimal`
anchored at `P`. -/
theorem inverseSIP_isOptimalOn_singleton_iff :
    (inverseSIP f cPlus cMinus w P xBar).IsOptimalOn {xt} (r, s) ↔
      IsSubproblemA4Optimal f cPlus cMinus w xBar xt P (modifiedPoints P r s) r s := by
  rw [Optimization.SemiInfiniteProgram.isOptimalOn_iff, isMinOn_iff,
    ← Optimization.SemiInfiniteProgram.isFeasibleOn_iff,
    inverseSIP_isFeasibleOn_singleton_iff, isSubproblemA4Optimal_iff]
  refine and_congr_right fun _ ↦ ⟨fun hmin P' r' s' hf' ↦ ?_, fun hmin rs' hrs' ↦ ?_⟩
  · refine hmin (r', s') ?_
    rw [← Optimization.SemiInfiniteProgram.isFeasibleOn_iff,
      inverseSIP_isFeasibleOn_singleton_iff]
    rwa [hf'.2.1]
  · rw [← Optimization.SemiInfiniteProgram.isFeasibleOn_iff,
      inverseSIP_isFeasibleOn_singleton_iff] at hrs'
    exact hmin (modifiedPoints P rs'.1 rs'.2) rs'.1 rs'.2 hrs'

/-- Unfolding equivalence for `IsISFLP1Run`. -/
theorem isISFLP1Run_iff :
    IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq ↔
      PSeq 0 = P ∧ (∀ k, IsForwardOptimal f w (PSeq k) (xSeq k)) ∧
        (∀ k, IsSubproblemA3Optimal f cPlus cMinus w xBar xSeq k
          (PSeq k) (PSeq (k + 1)) (rSeq k) (sSeq k)) :=
  ⟨fun h ↦ ⟨h.init_eq, h.forward_opt, h.step_opt⟩, fun ⟨h0, hf, hs⟩ ↦ ⟨h0, hf, hs⟩⟩

/-- Subproblem feasibility at iteration `k` along an `IsISFLP1Run`. -/
theorem IsISFLP1Run.step_feasible
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (k : ℕ) :
    IsSubproblemA3Feasible f w xBar xSeq k (PSeq k) (PSeq (k + 1)) (rSeq k) (sSeq k) :=
  (h.step_opt k).1

/-- Incremental update equation along an `IsISFLP1Run`. -/
theorem IsISFLP1Run.PSeq_succ_eq
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (k : ℕ) :
    PSeq (k + 1) = modifiedPoints (PSeq k) (rSeq k) (sSeq k) :=
  (h.step_feasible k).2.1.symm

/-- Cumulative shift representation of `PSeq t` from `P` along an `IsISFLP1Run`. -/
theorem IsISFLP1Run.PSeq_eq_modifiedPoints_sum
    (h : IsISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ) :
    PSeq t = modifiedPoints P (∑ k ∈ Finset.range t, rSeq k)
      (∑ k ∈ Finset.range t, sSeq k) := by
  rw [← h.init_eq]
  exact modifiedPoints_iterate_eq_sum h.PSeq_succ_eq t

/-- Unfolding equivalence for `IsISFLP2Run`. -/
theorem isISFLP2Run_iff :
    IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq ↔
      PSeq 0 = P ∧ (∀ k, IsForwardOptimal f w (PSeq k) (xSeq k)) ∧
        (∀ k, IsSubproblemA4Optimal f cPlus cMinus w xBar (xSeq k)
          (PSeq k) (PSeq (k + 1)) (rSeq k) (sSeq k)) :=
  ⟨fun h ↦ ⟨h.init_eq, h.forward_opt, h.step_opt⟩, fun ⟨h0, hf, hs⟩ ↦ ⟨h0, hf, hs⟩⟩

/-- Subproblem feasibility at iteration `k` along an `IsISFLP2Run`. -/
theorem IsISFLP2Run.step_feasible
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (k : ℕ) :
    IsSubproblemA4Feasible f w xBar (xSeq k) (PSeq k) (PSeq (k + 1)) (rSeq k) (sSeq k) :=
  (h.step_opt k).1

/-- Incremental update equation along an `IsISFLP2Run`. -/
theorem IsISFLP2Run.PSeq_succ_eq
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (k : ℕ) :
    PSeq (k + 1) = modifiedPoints (PSeq k) (rSeq k) (sSeq k) :=
  (h.step_feasible k).2.1.symm

/-- Cumulative shift representation of `PSeq t` from `P` along an `IsISFLP2Run`. -/
theorem IsISFLP2Run.PSeq_eq_modifiedPoints_sum
    (h : IsISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (t : ℕ) :
    PSeq t = modifiedPoints P (∑ k ∈ Finset.range t, rSeq k)
      (∑ k ∈ Finset.range t, sSeq k) := by
  rw [← h.init_eq]
  exact modifiedPoints_iterate_eq_sum h.PSeq_succ_eq t

/-- Unfolding equivalence for `IsAnchoredISFLP1Run`. -/
theorem isAnchoredISFLP1Run_iff :
    IsAnchoredISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq ↔
      PSeq 0 = P ∧ (∀ k, IsForwardOptimal f w (PSeq k) (xSeq k)) ∧
        (∀ k, IsSubproblemA3Optimal f cPlus cMinus w xBar xSeq k
          P (PSeq (k + 1)) (rSeq k) (sSeq k)) :=
  ⟨fun h ↦ ⟨h.init_eq, h.forward_opt, h.step_opt⟩, fun ⟨h0, hf, hs⟩ ↦ ⟨h0, hf, hs⟩⟩

/-- Subproblem feasibility at iteration `k` along an `IsAnchoredISFLP1Run`. -/
theorem IsAnchoredISFLP1Run.step_feasible
    (h : IsAnchoredISFLP1Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (k : ℕ) :
    IsSubproblemA3Feasible f w xBar xSeq k P (PSeq (k + 1)) (rSeq k) (sSeq k) :=
  (h.step_opt k).1

/-- Unfolding equivalence for `IsAnchoredISFLP2Run`. -/
theorem isAnchoredISFLP2Run_iff :
    IsAnchoredISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq ↔
      PSeq 0 = P ∧ (∀ k, IsForwardOptimal f w (PSeq k) (xSeq k)) ∧
        (∀ k, IsSubproblemA4Optimal f cPlus cMinus w xBar (xSeq k)
          P (PSeq (k + 1)) (rSeq k) (sSeq k)) :=
  ⟨fun h ↦ ⟨h.init_eq, h.forward_opt, h.step_opt⟩, fun ⟨h0, hf, hs⟩ ↦ ⟨h0, hf, hs⟩⟩

/-- Subproblem feasibility at iteration `k` along an `IsAnchoredISFLP2Run`. -/
theorem IsAnchoredISFLP2Run.step_feasible
    (h : IsAnchoredISFLP2Run f cPlus cMinus w P xBar PSeq xSeq rSeq sSeq) (k : ℕ) :
    IsSubproblemA4Feasible f w xBar (xSeq k) P (PSeq (k + 1)) (rSeq k) (sSeq k) :=
  (h.step_opt k).1

end SubproblemsAndRuns

/-! ### 5. Planar Distances and Minisum Objectives -/

/-- Squared Euclidean distance `dist x p ^ 2` between two planar points. -/
noncomputable def sqEuclideanDist (x p : EuclideanSpace ℝ (Fin 2)) : ℝ := dist x p ^ 2

/-- Definitional unfolding of `sqEuclideanDist`. -/
theorem sqEuclideanDist_def (x p : EuclideanSpace ℝ (Fin 2)) :
    sqEuclideanDist x p = dist x p ^ 2 := by rfl

/-- Squared Euclidean distance from a point to itself is zero. -/
@[simp, grind =]
theorem sqEuclideanDist_self (x : EuclideanSpace ℝ (Fin 2)) : sqEuclideanDist x x = 0 := by
  simp [sqEuclideanDist_def]

/-- Symmetry of `sqEuclideanDist`. -/
theorem sqEuclideanDist_comm (x p : EuclideanSpace ℝ (Fin 2)) :
    sqEuclideanDist x p = sqEuclideanDist p x := by
  rw [sqEuclideanDist_def, sqEuclideanDist_def, dist_comm]

/-- Nonnegativity of `sqEuclideanDist`. -/
theorem sqEuclideanDist_nonneg (x p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ sqEuclideanDist x p := by
  rw [sqEuclideanDist_def]
  exact sq_nonneg (dist x p)

/-- Squared Euclidean distance vanishes if and only if the two points coincide. -/
@[simp]
theorem sqEuclideanDist_eq_zero_iff {x p : EuclideanSpace ℝ (Fin 2)} :
    sqEuclideanDist x p = 0 ↔ x = p := by
  rw [sqEuclideanDist_def, sq_eq_zero_iff, dist_eq_zero]

/-- Coordinate formula `(x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2` for `sqEuclideanDist`. -/
theorem sqEuclideanDist_eq_coords (x p : EuclideanSpace ℝ (Fin 2)) :
    sqEuclideanDist x p = (x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2 := by
  rw [sqEuclideanDist_def, dist_eq_norm, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Evaluation of `sqEuclideanDist` on `planePt` pairs. -/
@[simp, grind =]
theorem sqEuclideanDist_planePt (a₁ b₁ a₂ b₂ : ℝ) :
    sqEuclideanDist (planePt a₁ b₁) (planePt a₂ b₂) = (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 := by
  simp [sqEuclideanDist_eq_coords]

/-- Coordinate square-root formula for Euclidean distance in `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_eq_sqrt_coords (x p : EuclideanSpace ℝ (Fin 2)) :
    dist x p = √((x 0 - p 0) ^ 2 + (x 1 - p 1) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Rectilinear (`ℓ₁`) distance `|x 0 - p 0| + |x 1 - p 1|` between two planar points. -/
def rectilinearDist (x p : EuclideanSpace ℝ (Fin 2)) : ℝ := |x 0 - p 0| + |x 1 - p 1|

/-- Definitional unfolding of `rectilinearDist`. -/
theorem rectilinearDist_def (x p : EuclideanSpace ℝ (Fin 2)) :
    rectilinearDist x p = |x 0 - p 0| + |x 1 - p 1| := by rfl

/-- Rectilinear distance from a point to itself is zero. -/
@[simp, grind =]
theorem rectilinearDist_self (x : EuclideanSpace ℝ (Fin 2)) : rectilinearDist x x = 0 := by
  simp [rectilinearDist_def]

/-- Symmetry of `rectilinearDist`. -/
theorem rectilinearDist_comm (x p : EuclideanSpace ℝ (Fin 2)) :
    rectilinearDist x p = rectilinearDist p x := by
  rw [rectilinearDist_def, rectilinearDist_def, abs_sub_comm (x 0) (p 0),
    abs_sub_comm (x 1) (p 1)]

/-- Nonnegativity of `rectilinearDist`. -/
theorem rectilinearDist_nonneg (x p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ rectilinearDist x p := by
  rw [rectilinearDist_def]
  exact add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Rectilinear distance vanishes if and only if the two points coincide. -/
@[simp]
theorem rectilinearDist_eq_zero_iff {x p : EuclideanSpace ℝ (Fin 2)} :
    rectilinearDist x p = 0 ↔ x = p := by
  rw [rectilinearDist_def]
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  have h0 : |x 0 - p 0| = 0 := by linarith [abs_nonneg (x 0 - p 0), abs_nonneg (x 1 - p 1)]
  have h1 : |x 1 - p 1| = 0 := by linarith [abs_nonneg (x 0 - p 0), abs_nonneg (x 1 - p 1)]
  exact plane_ext (sub_eq_zero.mp (abs_eq_zero.mp h0)) (sub_eq_zero.mp (abs_eq_zero.mp h1))

/-- Triangle inequality for `rectilinearDist`. -/
theorem rectilinearDist_triangle (x y z : EuclideanSpace ℝ (Fin 2)) :
    rectilinearDist x z ≤ rectilinearDist x y + rectilinearDist y z := by
  simp only [rectilinearDist_def]
  linarith [abs_sub_le (x 0) (y 0) (z 0), abs_sub_le (x 1) (y 1) (z 1)]

/-- Evaluation of `rectilinearDist` on `planePt` pairs. -/
@[simp, grind =]
theorem rectilinearDist_planePt (a₁ b₁ a₂ b₂ : ℝ) :
    rectilinearDist (planePt a₁ b₁) (planePt a₂ b₂) = |a₁ - a₂| + |b₁ - b₂| := by
  simp [rectilinearDist_def]

/-- Isometric identification of `rectilinearDist` with the `PiLp 1` metric on `Fin 2 → ℝ`. -/
theorem rectilinearDist_eq_piLp_dist (x p : EuclideanSpace ℝ (Fin 2)) :
    rectilinearDist x p =
      dist (WithLp.toLp 1 (WithLp.ofLp x)) (WithLp.toLp 1 (WithLp.ofLp p)) := by
  rw [PiLp.dist_eq_sum (p := 1) (by simp), Fin.sum_univ_two]
  simp [rectilinearDist_def, Real.dist_eq]

section Minisum

variable {n : ℕ}

/-- Weighted minisum objective `∑ i, w i * d x (P i)` for a general planar distance function `d`.
-/
def minisumObj (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ i : Fin n, w i * d x (P i)

/-- Definitional unfolding of `minisumObj`. -/
theorem minisumObj_def (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumObj d x w P = ∑ i : Fin n, w i * d x (P i) := by rfl

/-- Evaluation of `minisumObj` as a finite weighted sum. -/
@[simp, grind =]
theorem minisumObj_apply (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumObj d x w P = ∑ i : Fin n, w i * d x (P i) := by rfl

/-- Nonnegativity of `minisumObj` for nonnegative weights and a nonnegative distance kernel. -/
theorem minisumObj_nonneg {d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : ∀ x p, 0 ≤ d x p) {w : Fin n → ℝ} (hw : ∀ i, 0 ≤ w i)
    (x : EuclideanSpace ℝ (Fin 2)) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ minisumObj d x w P :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hd x (P i))

/-- Difference of minisum objective values expressed as a single weighted sum. -/
theorem minisumObj_sub (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumObj d x w P - minisumObj d y w P = ∑ i : Fin n, w i * (d x (P i) - d y (P i)) := by
  simp only [minisumObj_apply, ← Finset.sum_sub_distrib, mul_sub]

/-- Comparison inequality `minisumObj d x w P ≤ minisumObj d y w P` in cut-constraint form. -/
theorem minisumObj_le_iff_sum_nonpos
    (d : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ) (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumObj d x w P ≤ minisumObj d y w P ↔
      ∑ i : Fin n, w i * (d x (P i) - d y (P i)) ≤ 0 := by
  rw [← sub_nonpos, minisumObj_sub]

/-- Weighted squared-Euclidean minisum objective. -/
noncomputable def minisumSqEuclidean (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  minisumObj sqEuclideanDist x w P

/-- Definitional unfolding of `minisumSqEuclidean`. -/
theorem minisumSqEuclidean_def (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumSqEuclidean x w P = minisumObj sqEuclideanDist x w P := by rfl

/-- Sum evaluation of `minisumSqEuclidean`. -/
@[simp, grind =]
theorem minisumSqEuclidean_apply (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumSqEuclidean x w P = ∑ i : Fin n, w i * sqEuclideanDist x (P i) := by rfl

/-- Explicit coordinate formula for `minisumSqEuclidean`. -/
theorem minisumSqEuclidean_eq_coords (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumSqEuclidean x w P =
      ∑ i : Fin n, w i * ((x 0 - P i 0) ^ 2 + (x 1 - P i 1) ^ 2) := by
  simp [sqEuclideanDist_eq_coords]

/-- Cut-constraint comparison inequality for `minisumSqEuclidean` in planar coordinates. -/
theorem minisumSqEuclidean_le_iff_coords (x y : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumSqEuclidean x w P ≤ minisumSqEuclidean y w P ↔
      ∑ i : Fin n, w i * ((x 0 - P i 0) ^ 2 + (x 1 - P i 1) ^ 2 -
        (y 0 - P i 0) ^ 2 - (y 1 - P i 1) ^ 2) ≤ 0 := by
  rw [minisumSqEuclidean_def, minisumSqEuclidean_def, minisumObj_le_iff_sum_nonpos]
  refine Iff.of_eq (congrArg (· ≤ 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [sqEuclideanDist_eq_coords, sqEuclideanDist_eq_coords]
  ring

/-- Weighted Euclidean (`ℓ₂`, Fermat–Weber) minisum objective. -/
noncomputable def minisumEuclidean (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  minisumObj dist x w P

/-- Definitional unfolding of `minisumEuclidean`. -/
theorem minisumEuclidean_def (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumEuclidean x w P = minisumObj dist x w P := by rfl

/-- Sum evaluation of `minisumEuclidean`. -/
@[simp, grind =]
theorem minisumEuclidean_apply (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumEuclidean x w P = ∑ i : Fin n, w i * dist x (P i) := by rfl

/-- Explicit coordinate formula for `minisumEuclidean`. -/
theorem minisumEuclidean_eq_coords (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumEuclidean x w P =
      ∑ i : Fin n, w i * √((x 0 - P i 0) ^ 2 + (x 1 - P i 1) ^ 2) := by
  simp [dist_eq_sqrt_coords]

/-- Cut-constraint comparison inequality for `minisumEuclidean` in planar coordinates. -/
theorem minisumEuclidean_le_iff_coords (x y : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumEuclidean x w P ≤ minisumEuclidean y w P ↔
      ∑ i : Fin n, w i * (√((x 0 - P i 0) ^ 2 + (x 1 - P i 1) ^ 2) -
        √((y 0 - P i 0) ^ 2 + (y 1 - P i 1) ^ 2)) ≤ 0 := by
  rw [minisumEuclidean_def, minisumEuclidean_def, minisumObj_le_iff_sum_nonpos]
  simp [dist_eq_sqrt_coords]

/-- Weighted rectilinear (`ℓ₁`) minisum objective. -/
def minisumRectilinear (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  minisumObj rectilinearDist x w P

/-- Definitional unfolding of `minisumRectilinear`. -/
theorem minisumRectilinear_def (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumRectilinear x w P = minisumObj rectilinearDist x w P := by rfl

/-- Sum evaluation of `minisumRectilinear`. -/
@[simp, grind =]
theorem minisumRectilinear_apply (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumRectilinear x w P = ∑ i : Fin n, w i * rectilinearDist x (P i) := by rfl

/-- Explicit coordinate formula for `minisumRectilinear`. -/
theorem minisumRectilinear_eq_coords (x : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumRectilinear x w P =
      ∑ i : Fin n, w i * (|x 0 - P i 0| + |x 1 - P i 1|) := by
  simp [rectilinearDist_def]

/-- Cut-constraint comparison inequality for `minisumRectilinear` in planar coordinates. -/
theorem minisumRectilinear_le_iff_coords (x y : EuclideanSpace ℝ (Fin 2)) (w : Fin n → ℝ)
    (P : Fin n → EuclideanSpace ℝ (Fin 2)) :
    minisumRectilinear x w P ≤ minisumRectilinear y w P ↔
      ∑ i : Fin n, w i * (|x 0 - P i 0| + |x 1 - P i 1| -
        |y 0 - P i 0| - |y 1 - P i 1|) ≤ 0 := by
  rw [minisumRectilinear_def, minisumRectilinear_def, minisumObj_le_iff_sum_nonpos]
  refine Iff.of_eq (congrArg (· ≤ 0) (Finset.sum_congr rfl fun i _ ↦ ?_))
  rw [rectilinearDist_def, rectilinearDist_def]
  ring

end Minisum

end Papers.arxiv_2503_07016
