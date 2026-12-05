module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yurii Averboukh, "Proximal aiming in weak
   KAM theory with nonsmooth Lagrangian", arXiv:2506.21373, https://arxiv.org/abs/2506.21373v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.AubryMather.ViscosityCell
public import Mathlib.Topology.Instances.EReal.Lemmas

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Phase Space, Controlled Processes, and Nonsmooth Subdifferentials on the Torus

This module formalizes the phase space `UnitAddTorus (Fin d)`, admissible controlled processes
and extended-real action integrals, and Hadamard and proximal subdifferentials/superdifferentials,
under standard Lean axioms:

- **Phase space and Euclidean quotient distance**: action `torusShift` of
  `EuclideanSpace ℝ (Fin d)` on `UnitAddTorus (Fin d)`, Euclidean quotient metric `torusDist`,
  explicit minimal displacement `minDisp`, torus Lipschitz predicate `IsTorusLipschitz`, uniform
  supremum norm `supNorm`, and Riesz row-covector map `rowVec`.
- **Admissible trajectories and extended-real action**: controlled processes `IsControlledProcess`
  and totalization-free `EReal` Lebesgue integral `erealIntegral` and curve action
  `curveActionEReal`, matching the Bochner interval integral when integrable and evaluating to `⊤`
  when non-integrable for bounded-below integrands.
- **Nonsmooth subdifferentials and superdifferentials**: `EReal`-valued Hadamard directional
  derivatives, Hadamard and proximal subdifferentials and superdifferentials, inclusion of proximal
  into Hadamard subdifferentials and superdifferentials, Lipschitz subgradient bounds, and smooth
  test-function equivalence with `Dynamics.IsHJViscositySubsolution` and
  `Dynamics.IsHJViscositySupersolution`.

## Main declarations

- `Papers.arxiv_2506_21373.torusShift`, `Papers.arxiv_2506_21373.torusDist`,
  `Papers.arxiv_2506_21373.minDisp`, `Papers.arxiv_2506_21373.IsTorusLipschitz`,
  `Papers.arxiv_2506_21373.supNorm`, `Papers.arxiv_2506_21373.rowVec`
- `Papers.arxiv_2506_21373.IsControlledProcess`,
  `Papers.arxiv_2506_21373.erealIntegral`, `Papers.arxiv_2506_21373.curveActionEReal`
- `Papers.arxiv_2506_21373.hadamardSubdiff`, `Papers.arxiv_2506_21373.hadamardSuperdiff`,
  `Papers.arxiv_2506_21373.proximalSubdiff`, `Papers.arxiv_2506_21373.proximalSuperdiff`,
  `Papers.arxiv_2506_21373.hadamardSuperdiff_le_iff_isHJViscositySub`,
  `Papers.arxiv_2506_21373.hadamardSubdiff_ge_iff_isHJViscositySuper`

## Source correspondence

From `th49_aiming_weak_KAM_en_ba.tex`:
- `\label{notation:def:subsuper_diff}`: `hadamardLowerDeriv`, `hadamardUpperDeriv`,
  `hadamardSubdiff`, `hadamardSuperdiff`
- `\label{notation:def:proximal}`: `proximalSubdiff`, `proximalSuperdiff`
- `\label{notation:intro:diffs}`: `proximalSubdiff_subset_hadamardSubdiff`,
  `proximalSuperdiff_subset_hadamardSuperdiff`
-/

@[expose] public section

namespace Papers.arxiv_2506_21373

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

local instance instFactZeroLtOne : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩

/-! ### Phase space, torus translation, and Euclidean quotient metric -/

section PhaseSpace

variable {d : ℕ}

/-- Translate a point `x : UnitAddTorus (Fin d)` by a tangent vector `v : ℝ^d`. -/
noncomputable def torusShift (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    UnitAddTorus (Fin d) :=
  x + Dynamics.toUnitAddTorus v

lemma torusShift_def (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    torusShift x v = x + Dynamics.toUnitAddTorus v := rfl

@[simp, grind =]
lemma torusShift_apply (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    torusShift x v i = x i + (v i : UnitAddCircle) := rfl

@[simp, grind =]
lemma torusShift_zero (x : UnitAddTorus (Fin d)) : torusShift x 0 = x := by simp [torusShift_def]

@[simp, grind =]
lemma torusShift_add (x : UnitAddTorus (Fin d)) (v w : EuclideanSpace ℝ (Fin d)) :
    torusShift (torusShift x v) w = torusShift x (v + w) := by
  rw [torusShift_def, torusShift_def, torusShift_def, Dynamics.toUnitAddTorus_add, add_assoc]

lemma torusShift_neg_cancel (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    torusShift (torusShift x v) (-v) = x := by simp

lemma torusShift_sub_cancel (x : UnitAddTorus (Fin d)) (v w : EuclideanSpace ℝ (Fin d)) :
    torusShift (torusShift x w) (v - w) = torusShift x v := by
  rw [torusShift_add, add_sub_cancel]

@[simp, grind =]
lemma torusShift_intLatticeVec (x : UnitAddTorus (Fin d)) (k : Fin d → ℤ) :
    torusShift x (Dynamics.intLatticeVec k) = x := by
  have hk : Dynamics.toUnitAddTorus (Dynamics.intLatticeVec k) = 0 := by
    simpa [Dynamics.intShift_def] using Dynamics.toUnitAddTorus_intShift k 0
  rw [torusShift_def, hk, add_zero]

lemma toUnitAddTorus_add_eq_torusShift (x' v : EuclideanSpace ℝ (Fin d)) :
    Dynamics.toUnitAddTorus (x' + v) = torusShift (Dynamics.toUnitAddTorus x') v := by
  rw [Dynamics.toUnitAddTorus_add, torusShift_def]

/-- Euclidean quotient distance on `UnitAddTorus (Fin d)`. -/
noncomputable def torusDist (x y : UnitAddTorus (Fin d)) : ℝ :=
  sInf {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), torusShift x v = y ∧ r = ‖v‖}

lemma torusDist_def (x y : UnitAddTorus (Fin d)) :
    torusDist x y = sInf {r : ℝ | ∃ v : EuclideanSpace ℝ (Fin d), torusShift x v = y ∧ r = ‖v‖} :=
  rfl

/-- Equivalence of `torusDist` with the infimum of `‖y' - x'‖` over covering lifts `x', y'`. -/
theorem torusDist_eq_sInf_lifts (x y : UnitAddTorus (Fin d)) :
    torusDist x y =
      sInf {r : ℝ | ∃ x' y' : EuclideanSpace ℝ (Fin d),
        Dynamics.toUnitAddTorus x' = x ∧ Dynamics.toUnitAddTorus y' = y ∧ r = ‖y' - x'‖} := by
  rw [torusDist_def]; congr 1; ext r; constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨Dynamics.torusToFundamental x, Dynamics.torusToFundamental x + v,
      Dynamics.toUnitAddTorus_torusToFundamental x, ?_, by simp⟩
    rw [Dynamics.toUnitAddTorus_add, Dynamics.toUnitAddTorus_torusToFundamental, ← torusShift_def,
      hv]
  · rintro ⟨x', y', rfl, rfl, rfl⟩
    exact ⟨y' - x', by rw [torusShift_def, ← Dynamics.toUnitAddTorus_add, add_sub_cancel], rfl⟩

/-- Minimal Euclidean displacement vector from `x` to `y` on `UnitAddTorus (Fin d)` with
coordinates in `[-1 / 2, 1 / 2)`. -/
noncomputable def minDisp (x y : UnitAddTorus (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (y i - x i) : ℝ))

lemma minDisp_def (x y : UnitAddTorus (Fin d)) :
    minDisp x y = WithLp.toLp 2 (fun i ↦ (AddCircle.equivIco (1 : ℝ) (-1 / 2) (y i - x i) : ℝ)) :=
  rfl

@[simp, grind =]
lemma minDisp_apply (x y : UnitAddTorus (Fin d)) (i : Fin d) :
    minDisp x y i = (AddCircle.equivIco (1 : ℝ) (-1 / 2) (y i - x i) : ℝ) := rfl

/-- Each coordinate of `minDisp x y` has absolute value at most `1 / 2`. -/
theorem abs_minDisp_apply_le_half (x y : UnitAddTorus (Fin d)) (i : Fin d) :
    |minDisp x y i| ≤ 1 / 2 := by
  have hmem := (AddCircle.equivIco (1 : ℝ) (-1 / 2) (y i - x i)).2
  rw [minDisp_apply, abs_le]; exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩

/-- Each coordinate of `minDisp x y` realizes the `UnitAddCircle` distance `dist (x i) (y i)`. -/
theorem abs_minDisp_apply_eq_dist (x y : UnitAddTorus (Fin d)) (i : Fin d) :
    |minDisp x y i| = dist (x i) (y i) := by
  have hcoe : ((minDisp x y i : ℝ) : UnitAddCircle) = y i - x i := by
    rw [minDisp_apply]; exact AddCircle.coe_equivIco
  have hnorm : ‖((minDisp x y i : ℝ) : UnitAddCircle)‖ = |minDisp x y i| :=
    (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr
      (by simpa using abs_minDisp_apply_le_half x y i)
  rw [dist_comm, dist_eq_norm, ← hcoe, hnorm]

/-- Translating `x` by `minDisp x y` reaches `y`. -/
@[simp, grind =]
theorem torusShift_minDisp (x y : UnitAddTorus (Fin d)) : torusShift x (minDisp x y) = y := by
  ext i; rw [torusShift_apply, minDisp_apply, AddCircle.coe_equivIco, add_sub_cancel]

private lemma dist_coord_le_abs_of_torusShift {x y : UnitAddTorus (Fin d)}
    {v : EuclideanSpace ℝ (Fin d)} (hv : torusShift x v = y) (i : Fin d) :
    dist (x i) (y i) ≤ |v i| := by
  have hsub : (v i : UnitAddCircle) = y i - x i :=
    eq_sub_of_add_eq' (by simpa only [torusShift_apply] using congr_fun hv i)
  rw [dist_comm, dist_eq_norm, ← hsub, UnitAddCircle.norm_eq]
  simpa using round_le (v i) 0

/-- The Euclidean norm of `minDisp x y` equals `torusDist x y`. -/
@[simp]
theorem norm_minDisp_eq_torusDist (x y : UnitAddTorus (Fin d)) :
    ‖minDisp x y‖ = torusDist x y := by
  rw [torusDist_def]; apply le_antisymm
  · refine le_csInf ⟨‖minDisp x y‖, minDisp x y, torusShift_minDisp x y, rfl⟩ ?_
    rintro _ ⟨v, hv, rfl⟩
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_minDisp_apply_eq_dist]
    exact pow_le_pow_left₀ dist_nonneg (dist_coord_le_abs_of_torusShift hv i) 2
  · exact csInf_le ⟨0, by rintro _ ⟨v, -, rfl⟩; exact norm_nonneg v⟩
      ⟨minDisp x y, torusShift_minDisp x y, rfl⟩

/-- `torusDist` is always nonnegative. -/
theorem torusDist_nonneg (x y : UnitAddTorus (Fin d)) : 0 ≤ torusDist x y := by
  rw [← norm_minDisp_eq_torusDist]; exact norm_nonneg _

/-- Squared Euclidean torus distance equals the sum of squared `UnitAddCircle` coordinate
distances. -/
theorem torusDist_sq_eq_sum_dist_sq (x y : UnitAddTorus (Fin d)) :
    torusDist x y ^ 2 = ∑ i : Fin d, dist (x i) (y i) ^ 2 := by
  rw [← norm_minDisp_eq_torusDist, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, abs_minDisp_apply_eq_dist]

/-- Explicit coordinate-root formula for `torusDist`. -/
theorem torusDist_eq_sqrt_sum_dist_sq (x y : UnitAddTorus (Fin d)) :
    torusDist x y = Real.sqrt (∑ i : Fin d, dist (x i) (y i) ^ 2) := by
  rw [← Real.sqrt_sq (torusDist_nonneg x y), torusDist_sq_eq_sum_dist_sq]

/-- Distance from any torus point to itself is zero. -/
@[simp, grind =]
theorem torusDist_self (x : UnitAddTorus (Fin d)) : torusDist x x = 0 := by
  simp [torusDist_eq_sqrt_sum_dist_sq]

/-- Symmetry of `torusDist`. -/
theorem torusDist_comm (x y : UnitAddTorus (Fin d)) : torusDist x y = torusDist y x := by
  simp_rw [torusDist_eq_sqrt_sum_dist_sq, dist_comm]

/-- `torusDist x y = 0` holds if and only if `x = y`. -/
@[simp]
theorem torusDist_eq_zero_iff {x y : UnitAddTorus (Fin d)} : torusDist x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ torusDist_self x⟩
  have hdisp : minDisp x y = 0 := norm_eq_zero.mp ((norm_minDisp_eq_torusDist x y).trans h)
  have hshift := torusShift_minDisp x y; rwa [hdisp, torusShift_zero] at hshift

/-- Any displacement `v` from `x` bounds `torusDist x (torusShift x v)` by `‖v‖`. -/
theorem torusDist_torusShift_le (x : UnitAddTorus (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    torusDist x (torusShift x v) ≤ ‖v‖ :=
  csInf_le ⟨0, by rintro _ ⟨w, -, rfl⟩; exact norm_nonneg w⟩ ⟨v, rfl, rfl⟩

/-- Covering projection `Dynamics.toUnitAddTorus` is `1`-Lipschitz with respect to `torusDist`. -/
theorem torusDist_toUnitAddTorus_le (x' y' : EuclideanSpace ℝ (Fin d)) :
    torusDist (Dynamics.toUnitAddTorus x') (Dynamics.toUnitAddTorus y') ≤ ‖x' - y'‖ := by
  rw [show Dynamics.toUnitAddTorus y' = torusShift (Dynamics.toUnitAddTorus x') (y' - x') by
    rw [torusShift_def, ← Dynamics.toUnitAddTorus_add, add_sub_cancel], norm_sub_rev]
  exact torusDist_torusShift_le _ _

/-- Triangle inequality for `torusDist`. -/
theorem torusDist_triangle (x y z : UnitAddTorus (Fin d)) :
    torusDist x z ≤ torusDist x y + torusDist y z := by
  calc
    torusDist x z = torusDist x (torusShift x (minDisp x y + minDisp y z)) := by
      rw [← torusShift_add, torusShift_minDisp, torusShift_minDisp]
    _ ≤ ‖minDisp x y + minDisp y z‖ := torusDist_torusShift_le x _
    _ ≤ ‖minDisp x y‖ + ‖minDisp y z‖ := norm_add_le _ _
    _ = torusDist x y + torusDist y z := by
      rw [norm_minDisp_eq_torusDist, norm_minDisp_eq_torusDist]

/-- Translation invariance of `torusDist` under torus group addition. -/
@[simp]
theorem torusDist_add_right (x y z : UnitAddTorus (Fin d)) :
    torusDist (x + z) (y + z) = torusDist x y := by
  simp_rw [torusDist_eq_sqrt_sum_dist_sq, Pi.add_apply, dist_add_right]

/-- Simultaneous `torusShift` by the same vector preserves `torusDist`. -/
@[simp]
theorem torusDist_torusShift_right (x y : UnitAddTorus (Fin d)) (w : EuclideanSpace ℝ (Fin d)) :
    torusDist (torusShift x w) (torusShift y w) = torusDist x y :=
  torusDist_add_right x y (Dynamics.toUnitAddTorus w)

/-- Joint continuity of `torusDist` on `UnitAddTorus (Fin d) × UnitAddTorus (Fin d)`. -/
theorem continuous_torusDist :
    Continuous (fun p : UnitAddTorus (Fin d) × UnitAddTorus (Fin d) ↦ torusDist p.1 p.2) := by
  simp_rw [torusDist_eq_sqrt_sum_dist_sq]
  fun_prop

/-- Diameter bound on `UnitAddTorus (Fin d)`: `torusDist x y ≤ √d / 2`. -/
theorem torusDist_le_half_sqrt (x y : UnitAddTorus (Fin d)) :
    torusDist x y ≤ Real.sqrt d / 2 := by
  have hsum : ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ (d : ℝ) / 4 := by
    calc
      ∑ i : Fin d, dist (x i) (y i) ^ 2 ≤ ∑ _i : Fin d, ((1 : ℝ) / 2) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          rw [← abs_minDisp_apply_eq_dist]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_minDisp_apply_le_half x y i) 2
      _ = (d : ℝ) / 4 := by simp; ring
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by positivity)]
  rw [torusDist_eq_sqrt_sum_dist_sq,
    show Real.sqrt d / 2 = Real.sqrt ((d : ℝ) / 4) by
      rw [Real.sqrt_div (Nat.cast_nonneg d), h4]]
  exact Real.sqrt_le_sqrt hsum

/-- Lipschitz continuity with constant `K ≥ 0` on `UnitAddTorus (Fin d)` with respect to
`torusDist`. -/
def IsTorusLipschitz (K : ℝ) (φ : UnitAddTorus (Fin d) → ℝ) : Prop :=
  0 ≤ K ∧ ∀ x y : UnitAddTorus (Fin d), |φ x - φ y| ≤ K * torusDist x y

lemma isTorusLipschitz_def (K : ℝ) (φ : UnitAddTorus (Fin d) → ℝ) :
    IsTorusLipschitz K φ =
      (0 ≤ K ∧ ∀ x y : UnitAddTorus (Fin d), |φ x - φ y| ≤ K * torusDist x y) := rfl

@[simp, grind =]
lemma isTorusLipschitz_iff {K : ℝ} {φ : UnitAddTorus (Fin d) → ℝ} :
    IsTorusLipschitz K φ ↔
      0 ≤ K ∧ ∀ x y : UnitAddTorus (Fin d), |φ x - φ y| ≤ K * torusDist x y := Iff.rfl

/-- Characterization of `IsTorusLipschitz K φ` (`0 ≤ K`) via Euclidean covering lifts. -/
theorem isTorusLipschitz_iff_lift {K : ℝ} (hK : 0 ≤ K) {φ : UnitAddTorus (Fin d) → ℝ} :
    IsTorusLipschitz K φ ↔
      ∀ x' y' : EuclideanSpace ℝ (Fin d),
        |φ (Dynamics.toUnitAddTorus x') - φ (Dynamics.toUnitAddTorus y')| ≤ K * ‖x' - y'‖ := by
  refine ⟨fun h x' y' ↦ (h.2 _ _).trans
    (mul_le_mul_of_nonneg_left (torusDist_toUnitAddTorus_le x' y') hK), fun h ↦ ⟨hK, fun x y ↦ ?_⟩⟩
  set x' := Dynamics.torusToFundamental x
  set y' := x' + minDisp x y
  have hx' : Dynamics.toUnitAddTorus x' = x := Dynamics.toUnitAddTorus_torusToFundamental x
  have hy' : Dynamics.toUnitAddTorus y' = y := by
    rw [toUnitAddTorus_add_eq_torusShift, hx', torusShift_minDisp]
  simpa only [hx', hy', show x' - y' = -minDisp x y by simp [y'], norm_neg,
    norm_minDisp_eq_torusDist] using h x' y'

/-- Every `IsTorusLipschitz` function is continuous on `UnitAddTorus (Fin d)`. -/
theorem IsTorusLipschitz.continuous {K : ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsTorusLipschitz K φ) : Continuous φ := by
  refine Dynamics.isOpenQuotientMap_toUnitAddTorus.continuous_comp_iff.mp ?_
  have hlip := (isTorusLipschitz_iff_lift hφ.1).mp hφ
  refine Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / (K + 1), div_pos hε (by linarith [hφ.1]), fun y hy ↦ ?_⟩
  rw [Function.comp_apply, Function.comp_apply, Real.dist_eq]
  rw [dist_eq_norm] at hy
  calc
    |φ (Dynamics.toUnitAddTorus y) - φ (Dynamics.toUnitAddTorus x)| ≤ K * ‖y - x‖ := hlip y x
    _ ≤ (K + 1) * ‖y - x‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hy (by linarith [hφ.1])
    _ = ε := mul_div_cancel₀ ε (by linarith [hφ.1])

/-- Negation preserves `IsTorusLipschitz`. -/
theorem IsTorusLipschitz.neg {K : ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : IsTorusLipschitz K φ) : IsTorusLipschitz K (-φ) :=
  ⟨hφ.1, fun x y ↦ by simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hφ.2 x y⟩

/-- Uniform supremum norm `‖φ‖_{C(𝕋^d)} = sup_{x ∈ 𝕋^d} |φ x|` on `UnitAddTorus (Fin d)`. -/
noncomputable def supNorm (φ : UnitAddTorus (Fin d) → ℝ) : ℝ :=
  sSup (Set.range fun x ↦ |φ x|)

lemma supNorm_def (φ : UnitAddTorus (Fin d) → ℝ) : supNorm φ = sSup (Set.range fun x ↦ |φ x|) :=
  rfl

/-- `supNorm φ` is always nonnegative. -/
theorem supNorm_nonneg (φ : UnitAddTorus (Fin d) → ℝ) : 0 ≤ supNorm φ :=
  Real.sSup_nonneg (by rintro _ ⟨x, rfl⟩; exact abs_nonneg _)

/-- Pointwise bound `|φ x| ≤ supNorm φ` whenever `|φ|` is bounded above. -/
theorem abs_le_supNorm {φ : UnitAddTorus (Fin d) → ℝ}
    (hbdd : BddAbove (Set.range fun x ↦ |φ x|)) (x : UnitAddTorus (Fin d)) :
    |φ x| ≤ supNorm φ :=
  le_csSup hbdd (Set.mem_range_self x)

/-- Pointwise bound `|φ x| ≤ supNorm φ` for any continuous function on `UnitAddTorus (Fin d)`. -/
theorem abs_le_supNorm_of_continuous {φ : UnitAddTorus (Fin d) → ℝ}
    (hφ : Continuous φ) (x : UnitAddTorus (Fin d)) : |φ x| ≤ supNorm φ :=
  abs_le_supNorm (isCompact_range hφ.abs).bddAbove x

/-- Transpose row covector `v^⊤ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ` via the Riesz isomorphism. -/
noncomputable def rowVec (v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  toDual ℝ (EuclideanSpace ℝ (Fin d)) v

lemma rowVec_def (v : EuclideanSpace ℝ (Fin d)) :
    rowVec v = toDual ℝ (EuclideanSpace ℝ (Fin d)) v := rfl

@[simp, grind =]
lemma rowVec_apply (v w : EuclideanSpace ℝ (Fin d)) : rowVec v w = ⟪v, w⟫_ℝ := rfl

@[simp]
lemma norm_rowVec (v : EuclideanSpace ℝ (Fin d)) : ‖rowVec v‖ = ‖v‖ :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map v

@[simp]
lemma rowVec_neg (v : EuclideanSpace ℝ (Fin d)) : rowVec (-v) = -rowVec v := map_neg _ v

@[simp]
lemma rowVec_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin d)) : rowVec (c • v) = c • rowVec v :=
  map_smul _ c v

end PhaseSpace

/-! ### Admissible trajectories and extended-real action -/

section TrajectoriesAndAction

variable {d : ℕ}

/-- Controlled process `(x, v)` on `[0, r]`: `v ∈ L¹([0, r]; ℝ^d)`, `x ∈ C([0, r], 𝕋^d)`, and
`x s = torusShift (x 0) (∫ t in 0..s, v t)` for all `s ∈ [0, r]`. -/
def IsControlledProcess (r : ℝ) (x : ℝ → UnitAddTorus (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  IntegrableOn v (Set.Icc 0 r) volume ∧ ContinuousOn x (Set.Icc 0 r) ∧
    ∀ s ∈ Set.Icc 0 r, x s = torusShift (x 0) (∫ t in (0 : ℝ)..s, v t)

lemma isControlledProcess_def (r : ℝ) (x : ℝ → UnitAddTorus (Fin d))
    (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsControlledProcess r x v =
      (IntegrableOn v (Set.Icc 0 r) volume ∧ ContinuousOn x (Set.Icc 0 r) ∧
        ∀ s ∈ Set.Icc 0 r, x s = torusShift (x 0) (∫ t in (0 : ℝ)..s, v t)) := rfl

@[simp, grind =]
lemma isControlledProcess_iff {r : ℝ} {x : ℝ → UnitAddTorus (Fin d)}
    {v : ℝ → EuclideanSpace ℝ (Fin d)} :
    IsControlledProcess r x v ↔
      IntegrableOn v (Set.Icc 0 r) volume ∧ ContinuousOn x (Set.Icc 0 r) ∧
        ∀ s ∈ Set.Icc 0 r, x s = torusShift (x 0) (∫ t in (0 : ℝ)..s, v t) := Iff.rfl

/-- Increment identity along any subinterval `[s₁, s₂]` inside `[0, r]`. -/
theorem IsControlledProcess.x_eq_torusShift_interval {r s₁ s₂ : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (h : IsControlledProcess r x v) (hs₁ : s₁ ∈ Set.Icc 0 r) (hs₂ : s₂ ∈ Set.Icc 0 r) :
    x s₂ = torusShift (x s₁) (∫ t in s₁..s₂, v t) := by
  have hint_0s₁ : IntervalIntegrable v volume 0 s₁ := by
    rw [intervalIntegrable_iff, uIoc_of_le hs₁.1]
    exact h.1.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs₁.2))
  have hint_s₁s₂ : IntervalIntegrable v volume s₁ s₂ := by
    rw [intervalIntegrable_iff]
    exact h.1.mono_set (Ioc_subset_Icc_self.trans
      (uIcc_subset_Icc ⟨hs₁.1, hs₁.2⟩ ⟨hs₂.1, hs₂.2⟩))
  rw [h.2.2 s₂ hs₂, h.2.2 s₁ hs₁, torusShift_add,
    intervalIntegral.integral_add_adjacent_intervals hint_0s₁ hint_s₁s₂]

/-- Totalization-free `EReal` Lebesgue integral `(∫⁻ f⁺ ∂μ) - (∫⁻ f⁻ ∂μ)`. -/
noncomputable def erealIntegral {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    EReal :=
  ((∫⁻ a, ENNReal.ofReal (f a) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ a, ENNReal.ofReal (-f a) ∂μ : ℝ≥0∞) : EReal)

lemma erealIntegral_def {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ) :
    erealIntegral μ f =
      ((∫⁻ a, ENNReal.ofReal (f a) ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ a, ENNReal.ofReal (-f a) ∂μ : ℝ≥0∞) : EReal) := rfl

/-- Extended-real Lagrangian action `∫_0^r L(x(t), v(t)) dt` on `(0, r]`. -/
noncomputable def curveActionEReal
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (x : ℝ → UnitAddTorus (Fin d)) (v : ℝ → EuclideanSpace ℝ (Fin d)) : EReal :=
  erealIntegral (volume.restrict (Set.Ioc 0 r)) (fun t ↦ L (x t, v t))

lemma curveActionEReal_def
    (L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ) (r : ℝ)
    (x : ℝ → UnitAddTorus (Fin d)) (v : ℝ → EuclideanSpace ℝ (Fin d)) :
    curveActionEReal L r x v =
      erealIntegral (volume.restrict (Set.Ioc 0 r)) (fun t ↦ L (x t, v t)) := rfl

/-- When `f` is Bochner integrable with respect to `μ`, `erealIntegral μ f` agrees with the
coerced Bochner integral `(∫ a, f a ∂μ : EReal)`. -/
theorem erealIntegral_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) : erealIntegral μ f = ((∫ a, f a ∂μ : ℝ) : EReal) := by
  have hfin : (∫⁻ a, ENNReal.ofReal ‖f a‖ ∂μ) < ⊤ := (hasFiniteIntegral_iff_norm f).mp hf.2
  have hpos_lt : (∫⁻ a, ENNReal.ofReal (f a) ∂μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun a ↦ ENNReal.ofReal_le_ofReal (Real.le_norm_self _)) hfin
  have hneg_lt : (∫⁻ a, ENNReal.ofReal (-f a) ∂μ) < ⊤ :=
    lt_of_le_of_lt (lintegral_mono fun a ↦
      ENNReal.ofReal_le_ofReal (by rw [Real.norm_eq_abs]; exact neg_le_abs (f a))) hfin
  rw [erealIntegral_def, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hpos_lt.ne, EReal.coe_ennreal_toReal hneg_lt.ne]

/-- When `0 ≤ r` and `t ↦ L (x t, v t)` is integrable on `[0, r]`, `curveActionEReal L r x v`
equals the coerced interval integral `∫ t in 0..r, L (x t, v t)`. -/
theorem curveActionEReal_eq_intervalIntegral
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hr : 0 ≤ r) (hint : IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume) :
    curveActionEReal L r x v = ((∫ t in (0 : ℝ)..r, L (x t, v t) : ℝ) : EReal) := by
  rw [curveActionEReal_def, erealIntegral_eq_integral (hint.mono_set Ioc_subset_Icc_self),
    intervalIntegral.integral_of_le hr]

/-- For a finite measure `μ` and a bounded-below `μ`-a.e. strongly measurable function `f` that
is not `μ`-integrable, `erealIntegral μ f = ⊤`. -/
theorem erealIntegral_eq_top_of_not_integrable {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {f : α → ℝ} (hf_meas : AEStronglyMeasurable f μ)
    (hf_bdd : ∃ m : ℝ, ∀ a, m ≤ f a) (hnot : ¬ Integrable f μ) :
    erealIntegral μ f = ⊤ := by
  obtain ⟨m, hm⟩ := hf_bdd
  have hneg_lt : (∫⁻ a, ENNReal.ofReal (-f a) ∂μ) < ⊤ := by
    calc
      (∫⁻ a, ENNReal.ofReal (-f a) ∂μ) ≤ ∫⁻ _a, ENNReal.ofReal (-m) ∂μ :=
        lintegral_mono fun a ↦ ENNReal.ofReal_le_ofReal (neg_le_neg (hm a))
      _ = ENNReal.ofReal (-m) * μ Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)
  have hpos_top : (∫⁻ a, ENNReal.ofReal (f a) ∂μ) = ⊤ := by
    by_contra hpos_ne
    apply hnot
    refine ⟨hf_meas, (hasFiniteIntegral_iff_norm f).mpr ?_⟩
    have hbound : ∀ a, ENNReal.ofReal ‖f a‖ ≤ ENNReal.ofReal (f a) + ENNReal.ofReal (-f a) :=
      fun a ↦ by
        rw [Real.norm_eq_abs]
        rcases le_total 0 (f a) with h0 | h0
        · rw [abs_of_nonneg h0]; exact le_self_add
        · rw [abs_of_nonpos h0]; exact le_add_self
    refine lt_of_le_of_lt (lintegral_mono hbound) ?_
    have hm_pos : AEMeasurable (fun a ↦ ENNReal.ofReal (f a)) μ :=
      ENNReal.measurable_ofReal.comp_aemeasurable hf_meas.aemeasurable
    rw [lintegral_add_left' hm_pos]
    exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hpos_ne, hneg_lt⟩
  have hneg_ne_top : ((∫⁻ a, ENNReal.ofReal (-f a) ∂μ : ℝ≥0∞) : EReal) ≠ ⊤ := by
    rw [← EReal.coe_ennreal_top]
    exact EReal.coe_ennreal_strictMono.injective.ne hneg_lt.ne
  rw [erealIntegral_def, hpos_top, EReal.coe_ennreal_top, EReal.top_sub hneg_ne_top]

/-- Along any controlled process on `[0, r]`, if `L` is continuous and bounded below and
`t ↦ L (x t, v t)` fails to be integrable on `[0, r]`, then `curveActionEReal L r x v = ⊤`. -/
theorem curveActionEReal_eq_top_of_not_integrableOn
    {L : UnitAddTorus (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ} {r : ℝ}
    {x : ℝ → UnitAddTorus (Fin d)} {v : ℝ → EuclideanSpace ℝ (Fin d)}
    (hL_cont : Continuous L) (hL_bdd : ∃ m : ℝ, ∀ z, m ≤ L z)
    (hproc : IsControlledProcess r x v)
    (hnot : ¬ IntegrableOn (fun t ↦ L (x t, v t)) (Set.Icc 0 r) volume) :
    curveActionEReal L r x v = ⊤ := by
  have : Fact (volume (Set.Ioc 0 r) < ⊤) := ⟨measure_Ioc_lt_top⟩
  have hx_meas : AEStronglyMeasurable x (volume.restrict (Set.Ioc 0 r)) :=
    (hproc.2.1.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
  have hv_meas : AEStronglyMeasurable v (volume.restrict (Set.Ioc 0 r)) :=
    (hproc.1.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  have hcomp_meas : AEStronglyMeasurable (fun t ↦ L (x t, v t)) (volume.restrict (Set.Ioc 0 r)) :=
    hL_cont.comp_aestronglyMeasurable (hx_meas.prodMk hv_meas)
  have hnot_ioc : ¬ IntegrableOn (fun t ↦ L (x t, v t)) (Set.Ioc 0 r) volume := fun hint ↦
    hnot ((integrableOn_Icc_iff_integrableOn_Ioc (μ := volume)).mpr hint)
  obtain ⟨m, hm⟩ := hL_bdd
  exact erealIntegral_eq_top_of_not_integrable hcomp_meas ⟨m, fun t ↦ hm (x t, v t)⟩ hnot_ioc

end TrajectoriesAndAction

/-! ### Hadamard and proximal subdifferentials and superdifferentials -/

section NonsmoothAnalysis

variable {d : ℕ}

/-- Lower Hadamard directional derivative of `φ` at `x` in direction `w`, valued in `EReal`. -/
noncomputable def hadamardLowerDeriv (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : EReal :=
  Filter.liminf
    (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (((φ (torusShift x (hw.1 • hw.2)) - φ x) / hw.1 : ℝ) : EReal))
    ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w)

lemma hadamardLowerDeriv_def (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    hadamardLowerDeriv φ x w =
      Filter.liminf
        (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (((φ (torusShift x (hw.1 • hw.2)) - φ x) / hw.1 : ℝ) : EReal))
        ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w) := rfl

/-- Upper Hadamard directional derivative of `φ` at `x` in direction `w`, valued in `EReal`. -/
noncomputable def hadamardUpperDeriv (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : EReal :=
  Filter.limsup
    (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (((φ (torusShift x (hw.1 • hw.2)) - φ x) / hw.1 : ℝ) : EReal))
    ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w)

lemma hadamardUpperDeriv_def (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    hadamardUpperDeriv φ x w =
      Filter.limsup
        (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (((φ (torusShift x (hw.1 • hw.2)) - φ x) / hw.1 : ℝ) : EReal))
        ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w) := rfl

/-- Hadamard subdifferential `∂_D⁻ φ(x)` on `UnitAddTorus (Fin d)`. -/
def hadamardSubdiff (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  {p | ∀ w : EuclideanSpace ℝ (Fin d), (p w : EReal) ≤ hadamardLowerDeriv φ x w}

lemma hadamardSubdiff_def (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    hadamardSubdiff φ x =
      {p | ∀ w : EuclideanSpace ℝ (Fin d), (p w : EReal) ≤ hadamardLowerDeriv φ x w} := rfl

@[simp, grind =]
lemma mem_hadamardSubdiff_iff {φ : UnitAddTorus (Fin d) → ℝ} {x : UnitAddTorus (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} :
    p ∈ hadamardSubdiff φ x ↔
      ∀ w : EuclideanSpace ℝ (Fin d), (p w : EReal) ≤ hadamardLowerDeriv φ x w := Iff.rfl

/-- Canonical Hadamard superdifferential `∂_D⁺ φ(x)` on `UnitAddTorus (Fin d)` (`limsup`). -/
def hadamardSuperdiff (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  {p | ∀ w : EuclideanSpace ℝ (Fin d), hadamardUpperDeriv φ x w ≤ (p w : EReal)}

lemma hadamardSuperdiff_def (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    hadamardSuperdiff φ x =
      {p | ∀ w : EuclideanSpace ℝ (Fin d), hadamardUpperDeriv φ x w ≤ (p w : EReal)} := rfl

@[simp, grind =]
lemma mem_hadamardSuperdiff_iff {φ : UnitAddTorus (Fin d) → ℝ} {x : UnitAddTorus (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} :
    p ∈ hadamardSuperdiff φ x ↔
      ∀ w : EuclideanSpace ℝ (Fin d), hadamardUpperDeriv φ x w ≤ (p w : EReal) := Iff.rfl

private lemma hadamardFilter_neBot (w : EuclideanSpace ℝ (Fin d)) :
    ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w).NeBot :=
  Filter.prod_neBot.mpr ⟨inferInstance, inferInstance⟩

private lemma hadamardFilter_le_nhds (w : EuclideanSpace ℝ (Fin d)) :
    (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w ≤ 𝓝 ((0 : ℝ), w) := by
  rw [nhds_prod_eq]
  exact Filter.prod_mono nhdsWithin_le_nhds le_rfl

/-- Negation duality between upper and lower Hadamard directional derivatives. -/
theorem hadamardUpperDeriv_neg (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    hadamardUpperDeriv (-φ) x w = -hadamardLowerDeriv φ x w := by
  let g : ℝ × EuclideanSpace ℝ (Fin d) → EReal :=
    fun hw ↦ (((φ (torusShift x (hw.1 • hw.2)) - φ x) / hw.1 : ℝ) : EReal)
  have hfun :
      (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
        ((((-φ) (torusShift x (hw.1 • hw.2)) - (-φ) x) / hw.1 : ℝ) : EReal)) = -g := by
    funext hw
    simp only [Pi.neg_apply, g, ← EReal.coe_neg]
    congr 1; ring
  rw [hadamardUpperDeriv_def, hadamardLowerDeriv_def, hfun, EReal.limsup_neg]

/-- Negation duality for `hadamardLowerDeriv (-φ)`. -/
theorem hadamardLowerDeriv_neg (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    hadamardLowerDeriv (-φ) x w = -hadamardUpperDeriv φ x w := by
  have h := congrArg Neg.neg (hadamardUpperDeriv_neg (-φ) x w)
  rwa [neg_neg, neg_neg, eq_comm] at h

/-- Negation duality between `hadamardSuperdiff` and `hadamardSubdiff`. -/
theorem mem_hadamardSuperdiff_iff_neg {φ : UnitAddTorus (Fin d) → ℝ} {x : UnitAddTorus (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} :
    p ∈ hadamardSuperdiff φ x ↔ -p ∈ hadamardSubdiff (-φ) x := by
  simp only [mem_hadamardSuperdiff_iff, mem_hadamardSubdiff_iff, neg_apply, EReal.coe_neg,
    hadamardLowerDeriv_neg]
  exact forall_congr' fun w ↦ (EReal.neg_le_neg_iff).symm

/-- Proximal subdifferential `∂_P⁻ φ(x)` on `UnitAddTorus (Fin d)`. -/
def proximalSubdiff (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  {p | ∃ α > 0, ∃ σ ≥ 0, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α,
    φ (torusShift x w) - φ x ≥ p w - σ * ‖w‖ ^ 2}

lemma proximalSubdiff_def (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    proximalSubdiff φ x =
      {p | ∃ α > 0, ∃ σ ≥ 0, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α,
        φ (torusShift x w) - φ x ≥ p w - σ * ‖w‖ ^ 2} := rfl

@[simp, grind =]
lemma mem_proximalSubdiff_iff {φ : UnitAddTorus (Fin d) → ℝ} {x : UnitAddTorus (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} :
    p ∈ proximalSubdiff φ x ↔
      ∃ α > 0, ∃ σ ≥ 0, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α,
        φ (torusShift x w) - φ x ≥ p w - σ * ‖w‖ ^ 2 := Iff.rfl

/-- Proximal superdifferential `∂_P⁺ φ(x)` on `UnitAddTorus (Fin d)`. -/
def proximalSuperdiff (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    Set (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  {p | ∃ α > 0, ∃ σ ≥ 0, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α,
    φ (torusShift x w) - φ x ≤ p w + σ * ‖w‖ ^ 2}

lemma proximalSuperdiff_def (φ : UnitAddTorus (Fin d) → ℝ) (x : UnitAddTorus (Fin d)) :
    proximalSuperdiff φ x =
      {p | ∃ α > 0, ∃ σ ≥ 0, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α,
        φ (torusShift x w) - φ x ≤ p w + σ * ‖w‖ ^ 2} := rfl

@[simp, grind =]
lemma mem_proximalSuperdiff_iff {φ : UnitAddTorus (Fin d) → ℝ} {x : UnitAddTorus (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} :
    p ∈ proximalSuperdiff φ x ↔
      ∃ α > 0, ∃ σ ≥ 0, ∀ w ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α,
        φ (torusShift x w) - φ x ≤ p w + σ * ‖w‖ ^ 2 := Iff.rfl

/-- Negation duality between `proximalSuperdiff` and `proximalSubdiff`. -/
theorem mem_proximalSuperdiff_iff_neg {φ : UnitAddTorus (Fin d) → ℝ} {x : UnitAddTorus (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ} :
    p ∈ proximalSuperdiff φ x ↔ -p ∈ proximalSubdiff (-φ) x := by
  simp only [mem_proximalSuperdiff_iff, mem_proximalSubdiff_iff, Pi.neg_apply, neg_apply, ge_iff_le]
  refine exists_congr fun α ↦ and_congr_right fun _ ↦ exists_congr fun σ ↦ and_congr_right fun _ ↦
    forall₂_congr fun w _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Every proximal subgradient is a Hadamard subgradient: `∂_P⁻ φ(x) ⊆ ∂_D⁻ φ(x)`. -/
theorem proximalSubdiff_subset_hadamardSubdiff (φ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    proximalSubdiff φ x ⊆ hadamardSubdiff φ x := by
  rintro p ⟨α, hα, σ, hσ, hprox⟩ w
  have htend :
      Tendsto
        (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦ ((p hw.2 - σ * hw.1 * ‖hw.2‖ ^ 2 : ℝ) : EReal))
        ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w) (𝓝 (p w : EReal)) := by
    rw [EReal.tendsto_coe]
    have hc : Continuous (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
        p hw.2 - σ * hw.1 * ‖hw.2‖ ^ 2) := by fun_prop
    simpa using (hc.tendsto (0, w)).mono_left (hadamardFilter_le_nhds w)
  have hev :
      ∀ᶠ hw : ℝ × EuclideanSpace ℝ (Fin d) in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w,
        ((p hw.2 - σ * hw.1 * ‖hw.2‖ ^ 2 : ℝ) : EReal) ≤
          (((φ (torusShift x (hw.1 • hw.2)) - φ x) / hw.1 : ℝ) : EReal) := by
    have hmem :
        Ioo (0 : ℝ) (α / (‖w‖ + 1)) ×ˢ Metric.ball w 1 ∈ (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w :=
      Filter.prod_mem_prod (Ioo_mem_nhdsGT (div_pos hα (by positivity))) (ball_mem_nhds w one_pos)
    filter_upwards [hmem] with ⟨h, w'⟩ ⟨⟨hh0, hhα⟩, hw'⟩
    rw [EReal.coe_le_coe_iff]
    have hw'_norm : ‖w'‖ ≤ ‖w‖ + 1 := by
      have hd : ‖w' - w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw'
      linarith [norm_sub_norm_le w' w]
    have hball : h • w' ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) α := by
      rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hh0.le]
      calc
        h * ‖w'‖ ≤ h * (‖w‖ + 1) := mul_le_mul_of_nonneg_left hw'_norm hh0.le
        _ ≤ (α / (‖w‖ + 1)) * (‖w‖ + 1) := mul_le_mul_of_nonneg_right hhα.le (by positivity)
        _ = α := div_mul_cancel₀ α (by positivity)
    have hp_ineq := hprox (h • w') hball
    rw [map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hh0.le] at hp_ineq
    rw [le_div_iff₀ hh0]; nlinarith
  have _hne := hadamardFilter_neBot w
  rw [hadamardLowerDeriv_def, ← htend.liminf_eq]
  exact Filter.liminf_le_liminf hev

/-- Every proximal supergradient is a Hadamard supergradient: `∂_P⁺ φ(x) ⊆ ∂_D⁺ φ(x)`. -/
theorem proximalSuperdiff_subset_hadamardSuperdiff (φ : UnitAddTorus (Fin d) → ℝ)
    (x : UnitAddTorus (Fin d)) :
    proximalSuperdiff φ x ⊆ hadamardSuperdiff φ x := fun _p hp ↦
  mem_hadamardSuperdiff_iff_neg.mpr
    (proximalSubdiff_subset_hadamardSubdiff (-φ) x (mem_proximalSuperdiff_iff_neg.mp hp))

/-- Every Hadamard subgradient of a `K`-Lipschitz torus function has operator norm at most `K`. -/
theorem norm_le_of_mem_hadamardSubdiff {K : ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {x : UnitAddTorus (Fin d)} {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hφ : IsTorusLipschitz K φ) (hp : p ∈ hadamardSubdiff φ x) : ‖p‖ ≤ K := by
  refine p.opNorm_le_bound hφ.1 fun w ↦ ?_
  suffices hdir : ∀ u : EuclideanSpace ℝ (Fin d), p u ≤ K * ‖u‖ from
    abs_le.mpr ⟨by simpa [map_neg, norm_neg] using neg_le_neg (hdir (-w)), hdir w⟩
  intro u
  have _hne := hadamardFilter_neBot u
  have htend :
      Tendsto (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦ ((K * ‖hw.2‖ : ℝ) : EReal))
        ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 u) (𝓝 ((K * ‖u‖ : ℝ) : EReal)) := by
    rw [EReal.tendsto_coe]
    have hc : Continuous (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦ K * ‖hw.2‖) := by fun_prop
    exact (hc.tendsto (0, u)).mono_left (hadamardFilter_le_nhds u)
  have hev :
      ∀ᶠ hw : ℝ × EuclideanSpace ℝ (Fin d) in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 u,
        (((φ (torusShift x (hw.1 • hw.2)) - φ x) / hw.1 : ℝ) : EReal) ≤
          ((K * ‖hw.2‖ : ℝ) : EReal) := by
    filter_upwards [Filter.prod_mem_prod self_mem_nhdsWithin Filter.univ_mem] with ⟨h, w'⟩ hmem
    have hh0 : 0 < h := hmem.1
    rw [EReal.coe_le_coe_iff, div_le_iff₀ hh0]
    have h1 := (le_abs_self _).trans (hφ.2 (torusShift x (h • w')) x)
    have h2 : torusDist (torusShift x (h • w')) x ≤ h * ‖w'‖ := by
      rw [torusDist_comm]
      exact (torusDist_torusShift_le x (h • w')).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg hh0.le])
    nlinarith [hφ.1]
  exact EReal.coe_le_coe_iff.mp
    ((hp u).trans ((Filter.liminf_le_liminf hev).trans_eq htend.liminf_eq))

/-- Every Hadamard supergradient of a `K`-Lipschitz torus function has operator norm at most `K`. -/
theorem norm_le_of_mem_hadamardSuperdiff {K : ℝ} {φ : UnitAddTorus (Fin d) → ℝ}
    {x : UnitAddTorus (Fin d)} {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hφ : IsTorusLipschitz K φ) (hp : p ∈ hadamardSuperdiff φ x) : ‖p‖ ≤ K := by
  simpa only [norm_neg] using
    norm_le_of_mem_hadamardSubdiff hφ.neg (mem_hadamardSuperdiff_iff_neg.mp hp)

/-- Smooth lower test-function bridge: if `ψ` is differentiable at `x₀` and
`z ↦ φ (toUnitAddTorus z) - ψ z` has a local minimum at `x₀`, then
`fderiv ℝ ψ x₀ ∈ hadamardSubdiff φ (toUnitAddTorus x₀)`. -/
theorem fderiv_mem_hadamardSubdiff_of_isLocalMin {φ : UnitAddTorus (Fin d) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hψ : DifferentiableAt ℝ ψ x₀)
    (hmin : IsLocalMin (fun z ↦ φ (Dynamics.toUnitAddTorus z) - ψ z) x₀) :
    fderiv ℝ ψ x₀ ∈ hadamardSubdiff φ (Dynamics.toUnitAddTorus x₀) := by
  intro w
  set p := fderiv ℝ ψ x₀
  have _hne := hadamardFilter_neBot w
  obtain ⟨r₀, hr₀, hmin_ball⟩ := Metric.eventually_nhds_iff_ball.mp hmin
  have hlim_ψ :
      Tendsto (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
          (((ψ (x₀ + hw.1 • hw.2) - ψ x₀) / hw.1 : ℝ) : EReal))
        ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w) (𝓝 (p w : EReal)) := by
    rw [EReal.tendsto_coe, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ₁, hδ₁, hfd_ball⟩ := Metric.eventually_nhds_iff_ball.mp
      (Asymptotics.isLittleO_iff.mp hψ.hasFDerivAt.isLittleO
        (div_pos hε (by positivity : 0 < 2 * (‖w‖ + 1))))
    set δ₂ : ℝ := min 1 (ε / (2 * (‖p‖ + 1)))
    have hδ₂ : 0 < δ₂ := lt_min one_pos (div_pos hε (by positivity))
    have hmem :
        Ioo (0 : ℝ) (δ₁ / (‖w‖ + 1)) ×ˢ Metric.ball w δ₂ ∈ (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w :=
      Filter.prod_mem_prod (Ioo_mem_nhdsGT (div_pos hδ₁ (by positivity))) (ball_mem_nhds w hδ₂)
    filter_upwards [hmem] with ⟨h, w'⟩ ⟨⟨hh0, hhδ₁⟩, hw'⟩
    rw [Real.dist_eq]
    have hw'_sub : ‖w' - w‖ < δ₂ := by simpa [mem_ball, dist_eq_norm] using hw'
    have hw'_norm : ‖w'‖ ≤ ‖w‖ + 1 := by
      linarith [norm_sub_norm_le w' w, hw'_sub.trans_le (min_le_left _ _)]
    have hx_ball : x₀ + h • w' ∈ Metric.ball x₀ δ₁ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le]
      exact (mul_le_mul_of_nonneg_left hw'_norm hh0.le).trans_lt
        ((mul_lt_mul_of_pos_right hhδ₁ (by positivity)).trans_eq
          (div_mul_cancel₀ δ₁ (by positivity)))
    have hrem := hfd_ball (x₀ + h • w') hx_ball
    simp only [add_sub_cancel_left, map_smul, smul_eq_mul, Real.norm_eq_abs, norm_smul,
      Real.norm_of_nonneg hh0.le] at hrem
    have hdiv : |(ψ (x₀ + h • w') - ψ x₀) / h - p w'| ≤ ε / 2 := by
      rw [show (ψ (x₀ + h • w') - ψ x₀) / h - p w' =
          (ψ (x₀ + h • w') - ψ x₀ - h * p w') / h by field_simp [hh0.ne'],
        abs_div, abs_of_pos hh0, div_le_iff₀ hh0]
      exact hrem.trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hw'_norm hh0.le) (by positivity)).trans_eq (by field_simp))
    have hp_diff : |p w' - p w| < ε / 2 := by
      calc
        |p w' - p w| = ‖p (w' - w)‖ := by rw [← map_sub, Real.norm_eq_abs]
        _ ≤ (‖p‖ + 1) * ‖w' - w‖ :=
          (p.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
        _ < (‖p‖ + 1) * (ε / (2 * (‖p‖ + 1))) :=
          mul_lt_mul_of_pos_left (hw'_sub.trans_le (min_le_right _ _)) (by positivity)
        _ = ε / 2 := by field_simp
    calc
      |(ψ (x₀ + h • w') - ψ x₀) / h - p w|
        ≤ |(ψ (x₀ + h • w') - ψ x₀) / h - p w'| + |p w' - p w| := by
          simpa using abs_add_le ((ψ (x₀ + h • w') - ψ x₀) / h - p w') (p w' - p w)
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiv hp_diff
      _ = ε := add_halves ε
  have hev :
      ∀ᶠ hw : ℝ × EuclideanSpace ℝ (Fin d) in (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w,
        (((ψ (x₀ + hw.1 • hw.2) - ψ x₀) / hw.1 : ℝ) : EReal) ≤
          (((φ (torusShift (Dynamics.toUnitAddTorus x₀) (hw.1 • hw.2)) -
              φ (Dynamics.toUnitAddTorus x₀)) / hw.1 : ℝ) : EReal) := by
    have hmem :
        Ioo (0 : ℝ) (r₀ / (‖w‖ + 1)) ×ˢ Metric.ball w 1 ∈ (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 w :=
      Filter.prod_mem_prod (Ioo_mem_nhdsGT (div_pos hr₀ (by positivity))) (ball_mem_nhds w one_pos)
    filter_upwards [hmem] with ⟨h, w'⟩ ⟨⟨hh0, hhr₀⟩, hw'⟩
    rw [EReal.coe_le_coe_iff]
    have hw'_norm : ‖w'‖ ≤ ‖w‖ + 1 := by
      have hd : ‖w' - w‖ < 1 := by simpa [mem_ball, dist_eq_norm] using hw'
      linarith [norm_sub_norm_le w' w]
    have hx_ball : x₀ + h • w' ∈ Metric.ball x₀ r₀ := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hh0.le]
      exact (mul_le_mul_of_nonneg_left hw'_norm hh0.le).trans_lt
        ((mul_lt_mul_of_pos_right hhr₀ (by positivity)).trans_eq
          (div_mul_cancel₀ r₀ (by positivity)))
    have hm := hmin_ball (x₀ + h • w') hx_ball
    dsimp only at hm
    rw [toUnitAddTorus_add_eq_torusShift] at hm
    exact div_le_div_of_nonneg_right (by linarith) hh0.le
  rw [hadamardLowerDeriv_def, ← hlim_ψ.liminf_eq]
  exact Filter.liminf_le_liminf hev

/-- Smooth upper test-function bridge: if `ψ` is differentiable at `x₀` and
`z ↦ φ (toUnitAddTorus z) - ψ z` has a local maximum at `x₀`, then
`fderiv ℝ ψ x₀ ∈ hadamardSuperdiff φ (toUnitAddTorus x₀)`. -/
theorem fderiv_mem_hadamardSuperdiff_of_isLocalMax {φ : UnitAddTorus (Fin d) → ℝ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    (hψ : DifferentiableAt ℝ ψ x₀)
    (hmax : IsLocalMax (fun z ↦ φ (Dynamics.toUnitAddTorus z) - ψ z) x₀) :
    fderiv ℝ ψ x₀ ∈ hadamardSuperdiff φ (Dynamics.toUnitAddTorus x₀) := by
  rw [mem_hadamardSuperdiff_iff_neg]
  have hmin : IsLocalMin (fun z ↦ (-φ) (Dynamics.toUnitAddTorus z) - (-ψ) z) x₀ :=
    hmax.mono fun z hz ↦ by dsimp only [Pi.neg_apply] at hz ⊢; linarith
  have hmem := fderiv_mem_hadamardSubdiff_of_isLocalMin hψ.neg hmin
  rwa [fderiv_neg] at hmem

private lemma exists_frechet_upper_of_mem_hadamardSuperdiff
    {φ : UnitAddTorus (Fin d) → ℝ} {x₀ : EuclideanSpace ℝ (Fin d)}
    {p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ}
    (hp : p ∈ hadamardSuperdiff φ (Dynamics.toUnitAddTorus x₀)) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ z ∈ Metric.closedBall x₀ δ,
      φ (Dynamics.toUnitAddTorus z) - φ (Dynamics.toUnitAddTorus x₀) ≤
        p (z - x₀) + ε * ‖z - x₀‖ := by
  by_contra hnot; push Not at hnot
  choose z hz_ball hz_gt using fun n : ℕ ↦ hnot (1 / ((n : ℝ) + 1)) (by positivity)
  have hz_ne : ∀ n, z n ≠ x₀ := fun n heq ↦ by have h0 := hz_gt n; simp [heq] at h0
  set h : ℕ → ℝ := fun n ↦ ‖z n - x₀‖
  have hh_pos : ∀ n, 0 < h n := fun n ↦ norm_sub_pos_iff.mpr (hz_ne n)
  set u : ℕ → EuclideanSpace ℝ (Fin d) := fun n ↦ (h n)⁻¹ • (z n - x₀)
  have hu_sphere : ∀ n, u n ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 := fun n ↦ by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hh_pos n).le),
      inv_mul_cancel₀ (hh_pos n).ne']
  obtain ⟨u₀, _, ψ_sub, hψ_mono, hu_tendsto⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin d)) 1).tendsto_subseq hu_sphere
  have hh_tendsto_zero : Tendsto (h ∘ ψ_sub) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hh_pos (ψ_sub n)).le)
      (fun n ↦ by simpa [h, mem_closedBall, dist_eq_norm] using hz_ball (ψ_sub n))
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop)
  have hh_tendsto_gt : Tendsto (fun n ↦ h (ψ_sub n)) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hh_tendsto_zero, Eventually.of_forall fun n ↦ hh_pos (ψ_sub n)⟩
  have hprod_tendsto :
      Tendsto (fun n ↦ (h (ψ_sub n), u (ψ_sub n))) atTop ((𝓝[>] (0 : ℝ)) ×ˢ 𝓝 u₀) :=
    Tendsto.prodMk hh_tendsto_gt hu_tendsto
  have hp_tendsto :
      Tendsto (fun n ↦ ((p (u (ψ_sub n)) + ε : ℝ) : EReal)) atTop (𝓝 ((p u₀ + ε : ℝ) : EReal)) := by
    rw [EReal.tendsto_coe]
    exact (p.continuous.tendsto u₀ |>.comp hu_tendsto).add tendsto_const_nhds
  have hstep_gt : ∀ n,
      ((p (u (ψ_sub n)) + ε : ℝ) : EReal) ≤
        (((φ (torusShift (Dynamics.toUnitAddTorus x₀) (h (ψ_sub n) • u (ψ_sub n))) -
            φ (Dynamics.toUnitAddTorus x₀)) / h (ψ_sub n) : ℝ) : EReal) := fun n ↦ by
    rw [EReal.coe_le_coe_iff]
    set m := ψ_sub n
    have hz_eq : z m = x₀ + h m • u m := by simp [u, smul_smul, mul_inv_cancel₀ (hh_pos m).ne']
    have htor :
        torusShift (Dynamics.toUnitAddTorus x₀) (h m • u m) = Dynamics.toUnitAddTorus (z m) := by
      rw [← toUnitAddTorus_add_eq_torusShift, ← hz_eq]
    rw [htor, le_div_iff₀ (hh_pos m)]
    have hpu : h m * (p (u m) + ε) = p (z m - x₀) + ε * ‖z m - x₀‖ := by
      simp only [u, map_smul, smul_eq_mul, h]
      rw [mul_add, mul_inv_cancel_left₀ (hh_pos m).ne']
      ring
    linarith [hz_gt m]
  have hle_limsup :
      ((p u₀ + ε : ℝ) : EReal) ≤ hadamardUpperDeriv φ (Dynamics.toUnitAddTorus x₀) u₀ := by
    calc
      ((p u₀ + ε : ℝ) : EReal)
        = Filter.limsup (fun n ↦ ((p (u (ψ_sub n)) + ε : ℝ) : EReal)) atTop :=
          hp_tendsto.limsup_eq.symm
      _ ≤ Filter.limsup
            (fun n ↦ (((φ (torusShift (Dynamics.toUnitAddTorus x₀)
                (h (ψ_sub n) • u (ψ_sub n))) - φ (Dynamics.toUnitAddTorus x₀)) /
                  h (ψ_sub n) : ℝ) : EReal)) atTop :=
          Filter.limsup_le_limsup (Eventually.of_forall hstep_gt)
      _ = Filter.limsup
            (fun hw : ℝ × EuclideanSpace ℝ (Fin d) ↦
              (((φ (torusShift (Dynamics.toUnitAddTorus x₀) (hw.1 • hw.2)) -
                  φ (Dynamics.toUnitAddTorus x₀)) / hw.1 : ℝ) : EReal))
            (Filter.map (fun n ↦ (h (ψ_sub n), u (ψ_sub n))) atTop) :=
          Filter.limsup_comp _ _ _
      _ ≤ hadamardUpperDeriv φ (Dynamics.toUnitAddTorus x₀) u₀ :=
          Filter.limsup_le_limsup_of_le hprod_tendsto
  linarith [EReal.coe_le_coe_iff.mp (hle_limsup.trans (hp u₀))]

private lemma fderiv_penalized_test {x₀ z : EuclideanSpace ℝ (Fin d)}
    (p : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (c₀ ε : ℝ) {η : ℝ} (hη : 0 < η) :
    DifferentiableAt ℝ
        (fun q ↦ c₀ + p (q - x₀) + 2 * ε * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2)) z ∧
      fderiv ℝ (fun q ↦ c₀ + p (q - x₀) + 2 * ε * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2)) z =
        p + ((2 * ε) / Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2)) • rowVec (z - x₀) := by
  have hs : 0 < ‖z - x₀‖ ^ 2 + η ^ 2 := by positivity
  have hsq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ ‖q - x₀‖ ^ 2)
      (2 • innerSL ℝ (z - x₀)) z := by
    simpa [Function.comp_def] using
      (hasStrictFDerivAt_norm_sq (z - x₀)).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)
  have hrad : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦
      2 * ε * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2))
      (((2 * ε) / Real.sqrt (‖z - x₀‖ ^ 2 + η ^ 2)) • rowVec (z - x₀)) z := by
    have hd := (((Real.hasStrictDerivAt_sqrt hs.ne').hasDerivAt.comp (‖z - x₀‖ ^ 2)
      ((hasDerivAt_id _).add_const (η ^ 2))).const_mul (2 * ε)).comp_hasFDerivAt z hsq
    refine hd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [smul_apply, two_smul, add_apply, innerSL_apply_apply, rowVec_apply, smul_eq_mul]
    have hne := (Real.sqrt_pos.mpr hs).ne'
    field_simp [hne]
    ring
  have hlin : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin d) ↦ c₀ + p (q - x₀)) p z := by
    simpa using (p.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const x₀)).const_add c₀
  have htot := hlin.add hrad
  exact ⟨htot.differentiableAt, htot.fderiv⟩

/-- Equivalence between the Hadamard superdifferential subsolution condition on
`UnitAddTorus (Fin d)` and `Dynamics.IsHJViscositySubsolution` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hadamardSuperdiff_le_iff_isHJViscositySub
    {H : UnitAddTorus (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {c : ℝ}
    (hH : Continuous H) (hφ : Continuous φ) :
    (∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSuperdiff φ x, H (x, -p) ≤ c) ↔
      Dynamics.IsHJViscositySubsolution
        (Dynamics.hamToDual (fun xp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          H (Dynamics.toUnitAddTorus xp.1, rowVec (-xp.2))))
        Set.univ (φ ∘ Dynamics.toUnitAddTorus) c := by
  have hgrad_eq : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      rowVec (-gradient ψ x₀) = -fderiv ℝ ψ x₀ := fun ψ x₀ ↦ by
    rw [rowVec_neg, rowVec_def, gradient, LinearIsometryEquiv.apply_symm_apply]
  constructor
  · intro hsub
    rw [Dynamics.isHJViscositySubsolution_hamToDual_iff]
    intro x₀ _ ψ hψ hmax
    rw [hgrad_eq]
    exact hsub (Dynamics.toUnitAddTorus x₀) (fderiv ℝ ψ x₀)
      (fderiv_mem_hadamardSuperdiff_of_isLocalMax hψ hmax)
  · intro hvisc x p hp
    set x₀ := Dynamics.torusToFundamental x
    have hx₀ : Dynamics.toUnitAddTorus x₀ = x := Dynamics.toUnitAddTorus_torusToFundamental x
    rw [← hx₀] at hp ⊢
    refine le_of_forall_pos_le_add fun α hα ↦ ?_
    have hcont_at : ContinuousAt
        (fun zq : EuclideanSpace ℝ (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) ↦
          H (Dynamics.toUnitAddTorus zq.1, -zq.2)) (x₀, p) :=
      hH.continuousAt.comp
        ((Dynamics.continuous_toUnitAddTorus.continuousAt.comp continuous_fst.continuousAt).prodMk
          (continuous_neg.continuousAt.comp continuous_snd.continuousAt))
    obtain ⟨r₀, hr₀, hHr₀⟩ := Metric.continuousAt_iff.mp hcont_at α hα
    set ε : ℝ := r₀ / 4; have hε : 0 < ε := by positivity
    obtain ⟨δ₁, hδ₁, hfrechet⟩ := exists_frechet_upper_of_mem_hadamardSuperdiff hp hε
    set δ : ℝ := min δ₁ (r₀ / 2); have hδ : 0 < δ := lt_min hδ₁ (by positivity)
    set η : ℝ := δ / 4; have hη : 0 < η := by positivity
    set u : EuclideanSpace ℝ (Fin d) → ℝ := φ ∘ Dynamics.toUnitAddTorus
    have hu_cont : Continuous u := hφ.comp Dynamics.continuous_toUnitAddTorus
    set ψ : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun q ↦ u x₀ + p (q - x₀) + 2 * ε * Real.sqrt (‖q - x₀‖ ^ 2 + η ^ 2)
    have hψ_cont : Continuous ψ := by fun_prop
    obtain ⟨z_s, hz_s_ball, hz_s_max⟩ := (isCompact_closedBall x₀ δ).exists_isMaxOn
      ⟨x₀, mem_closedBall_self hδ.le⟩ (hu_cont.sub hψ_cont).continuousOn
    have hz_s_lt : ‖z_s - x₀‖ < δ := by
      by_contra hge
      have hnorm_eq : ‖z_s - x₀‖ = δ := le_antisymm
        (by simpa [mem_closedBall, dist_eq_norm] using hz_s_ball) (not_lt.mp hge)
      have hmax0 : u x₀ - ψ x₀ ≤ u z_s - ψ z_s :=
        hz_s_max (mem_closedBall_self hδ.le)
      have hψ_x₀ : ψ x₀ = u x₀ + 2 * ε * η := by simp [ψ, Real.sqrt_sq hη.le]
      have hfr := hfrechet z_s (closedBall_subset_closedBall (min_le_left _ _) hz_s_ball)
      change u z_s - u x₀ ≤ p (z_s - x₀) + ε * ‖z_s - x₀‖ at hfr
      have hsqrt_ge : δ ≤ Real.sqrt (‖z_s - x₀‖ ^ 2 + η ^ 2) := by
        rw [hnorm_eq]; exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η])
      have hdiff_upper : u z_s - ψ z_s ≤ -ε * δ := by
        dsimp only [ψ]; rw [hnorm_eq] at hfr; nlinarith
      have hquarter : η = δ / 4 := rfl
      nlinarith
    have hlocal_max : IsLocalMax (fun q ↦ u q - ψ q) z_s :=
      Filter.eventually_of_mem
        (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_eq_norm] using hz_s_lt))
        fun q hq ↦ hz_s_max (ball_subset_closedBall hq)
    have hfd := fderiv_penalized_test (x₀ := x₀) (z := z_s) p (u x₀) ε hη
    have hpde := (Dynamics.isHJViscositySubsolution_hamToDual_iff.mp hvisc)
      z_s (mem_univ _) ψ hfd.1 hlocal_max
    rw [hgrad_eq] at hpde
    have hfd_close : ‖fderiv ℝ ψ z_s - p‖ < r₀ := by
      rw [hfd.2, add_sub_cancel_left, norm_smul, norm_rowVec,
        Real.norm_of_nonneg (div_nonneg (by positivity) (Real.sqrt_nonneg _))]
      have hle_one : ‖z_s - x₀‖ / Real.sqrt (‖z_s - x₀‖ ^ 2 + η ^ 2) ≤ 1 := by
        rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
        exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg η])
      have h2ε : (2 * ε) / Real.sqrt (‖z_s - x₀‖ ^ 2 + η ^ 2) * ‖z_s - x₀‖ ≤ 2 * ε := by
        calc
          (2 * ε) / Real.sqrt (‖z_s - x₀‖ ^ 2 + η ^ 2) * ‖z_s - x₀‖
            = (2 * ε) * (‖z_s - x₀‖ / Real.sqrt (‖z_s - x₀‖ ^ 2 + η ^ 2)) := by ring
          _ ≤ (2 * ε) * 1 := mul_le_mul_of_nonneg_left hle_one (by positivity)
          _ = 2 * ε := mul_one _
      have hε_eq : ε = r₀ / 4 := rfl
      linarith
    have hz_close : ‖z_s - x₀‖ < r₀ := hz_s_lt.trans_le (by linarith [min_le_right δ₁ (r₀ / 2)])
    have hH_diff := hHr₀ (show dist (z_s, fderiv ℝ ψ z_s) (x₀, p) < r₀ by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]; exact max_lt hz_close hfd_close)
    rw [Real.dist_eq] at hH_diff
    linarith [(abs_lt.mp hH_diff).1]

/-- Equivalence between the Hadamard subdifferential supersolution condition on
`UnitAddTorus (Fin d)` and `Dynamics.IsHJViscositySupersolution` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hadamardSubdiff_ge_iff_isHJViscositySuper
    {H : UnitAddTorus (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ}
    {φ : UnitAddTorus (Fin d) → ℝ} {c : ℝ}
    (hH : Continuous H) (hφ : Continuous φ) :
    (∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSubdiff φ x, c ≤ H (x, -p)) ↔
      Dynamics.IsHJViscositySupersolution
        (Dynamics.hamToDual (fun xp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
          H (Dynamics.toUnitAddTorus xp.1, rowVec (-xp.2))))
        Set.univ (φ ∘ Dynamics.toUnitAddTorus) c := by
  let H_dual : UnitAddTorus (Fin d) × (EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) → ℝ :=
    fun xq ↦ -H (xq.1, -xq.2)
  have hHd_cont : Continuous H_dual :=
    (hH.comp (continuous_fst.prodMk (continuous_neg.comp continuous_snd))).neg
  have hiff := hadamardSuperdiff_le_iff_isHJViscositySub (H := H_dual) (φ := -φ) (c := -c)
    hHd_cont hφ.neg
  have hrow_grad_neg : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ, ∀ x₀ : EuclideanSpace ℝ (Fin d),
      rowVec (-gradient (-ψ) x₀) = -rowVec (-gradient ψ x₀) := fun ψ x₀ ↦ by
    rw [rowVec_neg, rowVec_neg, rowVec_def, rowVec_def, gradient, gradient, fderiv_neg]
    simp
  have hlhs :
      (∀ x : UnitAddTorus (Fin d), ∀ p ∈ hadamardSubdiff φ x, c ≤ H (x, -p)) ↔
        ∀ x : UnitAddTorus (Fin d), ∀ q ∈ hadamardSuperdiff (-φ) x, H_dual (x, -q) ≤ -c := by
    refine forall_congr' fun x ↦ ⟨fun h q hq ↦ ?_, fun h p hp ↦ ?_⟩
    · rw [mem_hadamardSuperdiff_iff_neg, neg_neg] at hq
      have h1 := h (-q) hq
      dsimp only [H_dual]; rw [neg_neg] at h1 ⊢; linarith
    · have hq : -p ∈ hadamardSuperdiff (-φ) x := by
        rw [mem_hadamardSuperdiff_iff_neg, neg_neg, neg_neg]; exact hp
      have h1 := h (-p) hq
      dsimp only [H_dual] at h1; rw [neg_neg] at h1; linarith
  have hrhs :
      Dynamics.IsHJViscositySubsolution
          (Dynamics.hamToDual (fun xp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            H_dual (Dynamics.toUnitAddTorus xp.1, rowVec (-xp.2))))
          Set.univ ((-φ) ∘ Dynamics.toUnitAddTorus) (-c) ↔
        Dynamics.IsHJViscositySupersolution
          (Dynamics.hamToDual (fun xp : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
            H (Dynamics.toUnitAddTorus xp.1, rowVec (-xp.2))))
          Set.univ (φ ∘ Dynamics.toUnitAddTorus) c := by
    rw [Dynamics.isHJViscositySubsolution_hamToDual_iff,
      Dynamics.isHJViscositySupersolution_hamToDual_iff]
    refine forall₂_congr fun x₀ _ ↦ ⟨fun h ψ hψ hmin ↦ ?_, fun h ψ hψ hmax ↦ ?_⟩
    · have hmax_neg : IsLocalMax (fun x ↦ ((-φ) ∘ Dynamics.toUnitAddTorus) x - (-ψ) x) x₀ :=
        hmin.mono fun x hx ↦ by dsimp only [Function.comp_apply, Pi.neg_apply] at hx ⊢; linarith
      have h1 := h (-ψ) hψ.neg hmax_neg
      dsimp only [H_dual] at h1
      rw [hrow_grad_neg, neg_neg] at h1; linarith
    · have hmin_neg : IsLocalMin (fun x ↦ (φ ∘ Dynamics.toUnitAddTorus) x - (-ψ) x) x₀ :=
        hmax.mono fun x hx ↦ by dsimp only [Function.comp_apply, Pi.neg_apply] at hx ⊢; linarith
      have h1 := h (-ψ) hψ.neg hmin_neg
      dsimp only [H_dual]
      rw [hrow_grad_neg] at h1; linarith
  exact hlhs.trans (hiff.trans hrhs)

end NonsmoothAnalysis


end Papers.arxiv_2506_21373
