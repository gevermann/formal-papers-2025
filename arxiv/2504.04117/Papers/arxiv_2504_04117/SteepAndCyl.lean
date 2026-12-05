module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Dymond and Olga Maleva, "Extreme non-differentiability of typical Lipschitz mappings",
arXiv:2504.04117, https://arxiv.org/abs/2504.04117 (published in Forum of Mathematics, Sigma 14
(2026) e93, DOI: 10.1017/fms.2026.10236). Original paper copyright (c) 2025 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.IntermediateValue

/-!
# Cylindrical Projection Constants and One-Direction Steep Functions

This file formalizes two foundational ingredients from Dymond and Maleva, *Extreme
non-differentiability of typical Lipschitz mappings* (`arXiv:2504.04117`):

1. **The cylindrical projection constant** `cylConstant T` associated to a bounded
   linear operator `T : X →L[ℝ] Y` of finite rank, together with its attainment by an ordered
   basis of `LinearMap.range T.toLinearMap`, the lower bound `‖T‖ ≤ cylConstant T`, and equality
   `cylConstant T = ‖T‖` when `Y` is a real inner product space.
2. **One-direction steep Lipschitz functions**: given a norm-attaining functional
   `P : StrongDual ℝ X` and a set `G ⊆ X` whose intersection with every Lipschitz curve in the
   `α`-cone of `P` has uniformly bounded `1`-dimensional Hausdorff measure, there exists a bounded
   Lipschitz function `g : X → ℝ` with controlled variation on `ker P`, directional derivative
   approximating `P` along segments contained in `G`, and explicit Lipschitz constant
   `(1 + 2 * α / (1 - α)) * ‖P‖`.

## Main declarations

- `cylCoordFunc`, `cylPartialSum`, `cylBasisVal`,
  `cylConstant`: cylindrical projection partial sums and the cylindrical projection
  constant of a finite-rank bounded linear operator.
- `cylConstant_zero`, `cylConstant_nonneg`,
  `cylPartialSum_last`, `norm_le_cylConstant`,
  `exists_basis_cylBasisVal_eq_cylConstant`,
  `cylConstant_eq_norm_of_innerProductSpace`: attainment and basic properties of
  `cylConstant`.
- `coneCurveLengthSup`, `coneCurveLengthSup_le_iff`,
  `exists_one_direction_steep_function`: the one-direction steep Lipschitz function
  construction and its cone-curve length supremum interface.

## Source correspondence

- `td25.tex` (`arXiv:2504.04117v1`):
  - `\label{def:cyl_constant}`: `cylCoordFunc`, `cylPartialSum`,
    `cylBasisVal`, `cylConstant`.
  - `\label{rem:cyl_constant}`: `norm_le_cylConstant`,
    `cylConstant_eq_norm_of_innerProductSpace`.
  - `\label{lemma:cyl_constant}`: `exists_basis_cylBasisVal_eq_cylConstant`.
  - `\label{lemma:one_direction_steep_function}`: `coneCurveLengthSup`,
    `exists_one_direction_steep_function`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2504_04117

/-! ### Part 1: The Cylindrical Projection Constant -/

section CylConstant

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The `i`-th coordinate functional `b.coord i ∘ T` on `X` associated to an ordered basis `b`
of the finite-dimensional range of `T : X →L[ℝ] Y`. -/
noncomputable def cylCoordFunc (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (i : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) : StrongDual ℝ X :=
  (b.coord i).toContinuousLinearMap.comp
    (T.codRestrict (LinearMap.range T.toLinearMap) fun x ↦ ⟨x, rfl⟩)

/-- Definitional unfolding of `cylCoordFunc`. -/
theorem cylCoordFunc_def (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (i : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) :
    cylCoordFunc T b i =
      (b.coord i).toContinuousLinearMap.comp
        (T.codRestrict (LinearMap.range T.toLinearMap) fun x ↦ ⟨x, rfl⟩) := rfl

@[simp]
theorem cylCoordFunc_apply (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (i : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) (x : X) :
    cylCoordFunc T b i x = b.coord i ⟨T x, ⟨x, rfl⟩⟩ := rfl

/-- The `j`-th cylindrical partial sum `∑_{i ≤ j} (b.coord i ∘ T)(·) • b i` of a finite-rank
bounded linear operator `T : X →L[ℝ] Y` with respect to a basis `b` of
`LinearMap.range T.toLinearMap`. -/
noncomputable def cylPartialSum (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (j : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) : X →L[ℝ] Y :=
  ∑ i ∈ Finset.univ.filter (· ≤ j), (cylCoordFunc T b i).smulRight (b i : Y)

/-- Definitional unfolding of `cylPartialSum`. -/
theorem cylPartialSum_def (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (j : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) :
    cylPartialSum T b j =
      ∑ i ∈ Finset.univ.filter (· ≤ j), (cylCoordFunc T b i).smulRight (b i : Y) := rfl

@[simp]
theorem cylPartialSum_apply (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (j : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) (x : X) :
    cylPartialSum T b j x =
      ∑ i ∈ Finset.univ.filter (· ≤ j), cylCoordFunc T b i x • (b i : Y) := by
  simp [cylPartialSum]

/-- The maximum operator norm among the cylindrical partial sums of `T` with respect to an ordered
basis `b` of `LinearMap.range T.toLinearMap` (and `0` when the range has dimension `0`). -/
noncomputable def cylBasisVal (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap)) : ℝ :=
  if h : 0 < Module.finrank ℝ (LinearMap.range T.toLinearMap) then
    Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ ‖cylPartialSum T b j‖)
  else 0

/-- Definitional unfolding of `cylBasisVal`. -/
theorem cylBasisVal_def (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap)) :
    cylBasisVal T b =
      if h : 0 < Module.finrank ℝ (LinearMap.range T.toLinearMap) then
        Finset.univ.sup' ⟨⟨0, h⟩, Finset.mem_univ _⟩ (fun j ↦ ‖cylPartialSum T b j‖)
      else 0 := rfl

/-- The cylindrical projection constant of a finite-rank bounded linear operator `T : X →L[ℝ] Y`,
defined as the infimum of `cylBasisVal T b` over all ordered bases `b` of
`LinearMap.range T.toLinearMap`. -/
noncomputable def cylConstant (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)] : ℝ :=
  sInf (Set.range (cylBasisVal T))

/-- Definitional unfolding of `cylConstant`. -/
theorem cylConstant_def (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)] :
    cylConstant T = sInf (Set.range (cylBasisVal T)) := rfl

/-- Every `cylBasisVal T b` is nonnegative. -/
theorem cylBasisVal_nonneg (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap)) :
    0 ≤ cylBasisVal T b := by
  unfold cylBasisVal; split_ifs with h
  · exact (norm_nonneg _).trans
      (Finset.le_sup' (fun j ↦ ‖cylPartialSum T b j‖) (Finset.mem_univ ⟨0, h⟩))
  · exact le_rfl

/-- Each cylindrical partial sum has operator norm at most `cylBasisVal T b`. -/
theorem norm_cylPartialSum_le_cylBasisVal (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (j : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) :
    ‖cylPartialSum T b j‖ ≤ cylBasisVal T b := by
  have hpos : 0 < Module.finrank ℝ (LinearMap.range T.toLinearMap) :=
    Nat.pos_of_ne_zero (Fin.pos j).ne'
  rw [cylBasisVal, dite_eq_left_of_eq_true (eq_true hpos)]
  exact Finset.le_sup' (fun k ↦ ‖cylPartialSum T b k‖) (Finset.mem_univ j)

/-- The cylindrical projection constant is always nonnegative. -/
theorem cylConstant_nonneg (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)] :
    0 ≤ cylConstant T :=
  Real.sInf_nonneg fun _ ⟨b, hb⟩ ↦ hb ▸ cylBasisVal_nonneg T b

/-- The final cylindrical partial sum reproduces `T`. -/
theorem cylPartialSum_last (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (h : 0 < Module.finrank ℝ (LinearMap.range T.toLinearMap)) :
    cylPartialSum T b
      ⟨Module.finrank ℝ (LinearMap.range T.toLinearMap) - 1, Nat.sub_lt h Nat.one_pos⟩ = T := by
  ext x; rw [cylPartialSum_apply]
  have hfilt : Finset.univ.filter
      (· ≤ (⟨Module.finrank ℝ (LinearMap.range T.toLinearMap) - 1, Nat.sub_lt h Nat.one_pos⟩ :
        Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)))) = Finset.univ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, iff_true]
    exact Nat.le_sub_one_of_lt i.2
  rw [hfilt]
  have hval := congrArg Subtype.val (b.sum_repr ⟨T x, ⟨x, rfl⟩⟩)
  push_cast at hval
  simpa [cylCoordFunc_apply, Module.Basis.coord_apply] using hval

/-- The cylindrical projection constant of the zero operator is `0`. -/
@[simp]
theorem cylConstant_zero [FiniteDimensional ℝ (LinearMap.range (0 : X →L[ℝ] Y).toLinearMap)] :
    cylConstant (0 : X →L[ℝ] Y) = 0 := by
  have hrange : Set.range (cylBasisVal (0 : X →L[ℝ] Y)) = {0} := by
    ext r; simp only [Set.mem_range, Set.mem_singleton_iff]
    exact ⟨by rintro ⟨b, rfl⟩; simp [cylBasisVal],
      by rintro rfl; exact ⟨Module.finBasis ℝ _, by simp [cylBasisVal]⟩⟩
  rw [cylConstant, hrange, csInf_singleton]

/-- The operator norm of `T` is bounded above by `cylConstant T`. -/
theorem norm_le_cylConstant (T : X →L[ℝ] Y) [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)] :
    ‖T‖ ≤ cylConstant T := by
  by_cases h0 : Module.finrank ℝ (LinearMap.range T.toLinearMap) = 0
  · have hT : T = 0 := by
      ext x
      have hx : T x ∈ (⊥ : Submodule ℝ Y) := (Submodule.finrank_eq_zero.mp h0) ▸ ⟨x, rfl⟩
      simpa using hx
    subst hT; simp [cylConstant_zero]
  · have hpos : 0 < Module.finrank ℝ (LinearMap.range T.toLinearMap) := Nat.pos_of_ne_zero h0
    refine le_csInf ⟨_, Module.finBasis ℝ (LinearMap.range T.toLinearMap), rfl⟩ ?_
    rintro _ ⟨b, rfl⟩
    let last : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)) :=
      ⟨Module.finrank ℝ (LinearMap.range T.toLinearMap) - 1, Nat.sub_lt hpos Nat.one_pos⟩
    calc
      ‖T‖ = ‖cylPartialSum T b last‖ := by rw [cylPartialSum_last T b hpos]
      _ ≤ cylBasisVal T b := norm_cylPartialSum_le_cylBasisVal T b last

private lemma cylBasisVal_unitsSMul (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (c : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)) → ℝˣ) :
    cylBasisVal T (b.unitsSMul c) = cylBasisVal T b := by
  have hpsum : ∀ j, cylPartialSum T (b.unitsSMul c) j = cylPartialSum T b j := fun j ↦ by
    ext x
    simp only [cylPartialSum_apply, cylCoordFunc_apply, Module.Basis.coord_apply,
      Module.Basis.unitsSMul_apply, Module.Basis.repr_unitsSMul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (((c i)⁻¹ : ℝˣ) • b.repr ⟨T x, ⟨x, rfl⟩⟩ i) • ((c i : ℝ) • (b i : Y)) =
      b.repr ⟨T x, ⟨x, rfl⟩⟩ i • (b i : Y)
    rw [Units.smul_def, smul_eq_mul, smul_smul]
    have hc : (c i : ℝ) ≠ 0 := (c i).ne_zero
    have hmul : ((c i : ℝ)⁻¹ * b.repr ⟨T x, ⟨x, rfl⟩⟩ i) * (c i : ℝ) =
        b.repr ⟨T x, ⟨x, rfl⟩⟩ i := by field_simp [hc]
    simpa [Units.val_inv_eq_inv_val] using congrArg (· • (b i : Y)) hmul
  unfold cylBasisVal; split_ifs with h
  · congr 1; funext j; rw [hpsum]
  · rfl

private lemma exists_unit_basis_cylBasisVal_eq (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap)) :
    ∃ b' : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap),
      (∀ i, ‖b' i‖ = 1) ∧ cylBasisVal T b' = cylBasisVal T b := by
  have hne : ∀ i, ‖b i‖ ≠ 0 := fun i ↦ norm_ne_zero_iff.mpr (b.ne_zero i)
  let c : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)) → ℝˣ :=
    fun i ↦ Units.mk0 (‖b i‖⁻¹) (inv_ne_zero (hne i))
  refine ⟨b.unitsSMul c, fun i ↦ ?_, cylBasisVal_unitsSMul T b c⟩
  rw [Module.Basis.unitsSMul_apply, Units.smul_def]
  change ‖‖b i‖⁻¹ • b i‖ = 1
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (norm_pos_iff.mpr (b.ne_zero i)),
    inv_mul_cancel₀ (hne i)]

private lemma exists_section_norm_bound (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)] :
    ∃ C > 0, ∀ φ : StrongDual ℝ (LinearMap.range T.toLinearMap),
      ‖φ‖ ≤ C * ‖φ.comp (T.codRestrict (LinearMap.range T.toLinearMap) fun x ↦ ⟨x, rfl⟩)‖ := by
  let Z := LinearMap.range T.toLinearMap
  let b := Module.finBasis ℝ Z
  choose xs hxs using fun i ↦ (b i).2
  let Slin : Z →ₗ[ℝ] X := b.constr ℝ xs
  let S : Z →L[ℝ] X := Slin.toContinuousLinearMap
  have hTS : ∀ z : Z, T.codRestrict Z (fun x ↦ ⟨x, rfl⟩) (S z) = z := fun z ↦ by
    apply Subtype.ext; change T (Slin z) = (z : Y)
    have hsum : z = ∑ i, b.repr z i • b i := (b.sum_repr z).symm
    conv_lhs => rw [hsum]
    rw [map_sum, map_sum]
    conv_rhs => rw [hsum]
    push_cast
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Slin, map_smul, Module.Basis.constr_basis]
    exact congrArg (b.repr z i • ·) (hxs i)
  refine ⟨‖S‖ + 1, by positivity, fun φ ↦ ?_⟩
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  have hEq : φ z = (φ.comp (T.codRestrict Z fun x ↦ ⟨x, rfl⟩)) (S z) := by simp [hTS z]
  rw [hEq]
  calc
    ‖(φ.comp (T.codRestrict Z fun x ↦ ⟨x, rfl⟩)) (S z)‖
        ≤ ‖φ.comp (T.codRestrict Z fun x ↦ ⟨x, rfl⟩)‖ * ‖S z‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖φ.comp (T.codRestrict Z fun x ↦ ⟨x, rfl⟩)‖ * (‖S‖ * ‖z‖) := by
      gcongr; exact ContinuousLinearMap.le_opNorm S z
    _ ≤ (‖S‖ + 1) * ‖φ.comp (T.codRestrict Z fun x ↦ ⟨x, rfl⟩)‖ * ‖z‖ := by
      have h1 : 0 ≤ ‖φ.comp (T.codRestrict Z fun x ↦ ⟨x, rfl⟩)‖ * ‖z‖ := by positivity
      nlinarith

private lemma tendsto_coord_of_tendsto_basis {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {l : ℕ}
    (bn : ℕ → Module.Basis (Fin l) ℝ Z) (b : Module.Basis (Fin l) ℝ Z)
    (hlim : ∀ i, Tendsto (fun n ↦ bn n i) atTop (𝓝 (b i))) :
    ∀ i, Tendsto (fun n ↦ ((bn n).coord i).toContinuousLinearMap) atTop
      (𝓝 ((b.coord i).toContinuousLinearMap)) := by
  let An : ℕ → (Z →L[ℝ] Z) := fun n ↦ (b.constr ℝ (bn n)).toContinuousLinearMap
  let Bn : ℕ → (Z →L[ℝ] Z) := fun n ↦ ((bn n).constr ℝ b).toContinuousLinearMap
  have hAn_apply : ∀ n i, An n (b i) = bn n i := fun n i ↦ by simp [An]
  have hBn_apply : ∀ n i, Bn n (bn n i) = b i := fun n i ↦ by simp [Bn]
  have hAn_mul_Bn : ∀ n, An n * Bn n = 1 := fun n ↦ by
    apply ContinuousLinearMap.coe_injective; apply (bn n).ext; intro i
    change An n (Bn n (bn n i)) = bn n i; rw [hBn_apply, hAn_apply]
  have hBn_mul_An : ∀ n, Bn n * An n = 1 := fun n ↦ by
    apply ContinuousLinearMap.coe_injective; apply b.ext; intro i
    change Bn n (An n (b i)) = b i; rw [hAn_apply, hBn_apply]
  have hAn_tendsto : Tendsto An atTop (𝓝 (1 : Z →L[ℝ] Z)) := by
    have hAn_eq : ∀ n, An n =
        ∑ i : Fin l, ((b.coord i).toContinuousLinearMap).smulRight (bn n i) := fun n ↦ by
      apply ContinuousLinearMap.coe_injective; apply b.ext; intro j
      change An n (b j) =
        (∑ i : Fin l, ((b.coord i).toContinuousLinearMap).smulRight (bn n i)) (b j)
      rw [hAn_apply, sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [ContinuousLinearMap.smulRight_apply, Module.Basis.coord_apply,
          Finsupp.single_eq_of_ne hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    have h1_eq : (1 : Z →L[ℝ] Z) =
        ∑ i : Fin l, ((b.coord i).toContinuousLinearMap).smulRight (b i) := by
      apply ContinuousLinearMap.coe_injective; apply b.ext; intro j
      change b j = (∑ i : Fin l, ((b.coord i).toContinuousLinearMap).smulRight (b i)) (b j)
      rw [sum_apply, Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [ContinuousLinearMap.smulRight_apply, Module.Basis.coord_apply,
          Finsupp.single_eq_of_ne hij]
      · intro h; exact (h (Finset.mem_univ j)).elim
    rw [funext hAn_eq, h1_eq]
    exact tendsto_finsetSum _ fun i _ ↦ (ContinuousLinearMap.smulRightL ℝ Z Z
      ((b.coord i).toContinuousLinearMap)).continuous.continuousAt.tendsto.comp (hlim i)
  have hBn_tendsto : Tendsto Bn atTop (𝓝 (1 : Z →L[ℝ] Z)) := by
    have hinv_eq : ∀ n, Ring.inverse (An n) = Bn n := fun n ↦ by
      let u : (Z →L[ℝ] Z)ˣ := ⟨An n, Bn n, hAn_mul_Bn n, hBn_mul_An n⟩
      simpa [u] using Ring.inverse_unit u
    have hlim' := (NormedRing.inverse_continuousAt (1 : (Z →L[ℝ] Z)ˣ)).tendsto.comp hAn_tendsto
    simp only [Function.comp_def, hinv_eq, Units.val_one, Ring.inverse_one] at hlim'
    exact hlim'
  intro i
  have hcoord_eq : ∀ n, ((bn n).coord i).toContinuousLinearMap =
      ((b.coord i).toContinuousLinearMap).comp (Bn n) := fun n ↦ by
    apply ContinuousLinearMap.coe_injective; apply (bn n).ext; intro j
    change (bn n).coord i (bn n j) = b.coord i (Bn n (bn n j))
    rw [hBn_apply]; simp [Module.Basis.coord_apply]
  simp_rw [hcoord_eq]
  have hcomp_cont : Continuous fun A : Z →L[ℝ] Z ↦ ((b.coord i).toContinuousLinearMap).comp A :=
    (ContinuousLinearMap.compL ℝ Z Z ℝ ((b.coord i).toContinuousLinearMap)).continuous
  have hid : ((b.coord i).toContinuousLinearMap).comp (1 : Z →L[ℝ] Z) =
      (b.coord i).toContinuousLinearMap := by ext z; rfl
  simpa [Function.comp_def, hid] using hcomp_cont.continuousAt.tendsto.comp hBn_tendsto

private lemma exists_min_dep_prefix_unit {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {l : ℕ} (hpos : 0 < l) {u : Fin l → Z} (hu_norm : ∀ i, ‖u i‖ = 1)
    (hnot : ¬ LinearIndependent ℝ u) :
    ∃ k : ℕ, 0 < k ∧ ∃ (hk_lt : k < l) (a : Fin k → ℝ),
      ∑ i : Fin k, a i • u ⟨i.1, by omega⟩ = u ⟨k, hk_lt⟩ := by
  have hex_dep : ∃ k : ℕ, ∃ hk : k < l,
      ¬ LinearIndependent ℝ (fun i : Fin (k + 1) ↦ u ⟨i.1, by omega⟩) := by
    refine ⟨l - 1, Nat.sub_lt hpos Nat.one_pos, fun hli' ↦ hnot ?_⟩
    have heq : u = (fun j : Fin (l - 1 + 1) ↦ u ⟨j.1, by omega⟩) ∘ finCongr (by omega) := rfl
    rw [heq]; exact hli'.comp _ (finCongr _).injective
  classical
  let k := Nat.find hex_dep
  obtain ⟨hk_lt, hk_dep⟩ := Nat.find_spec hex_dep
  have hk_pos : 0 < k := by
    by_contra h0
    apply hk_dep; rw [Fintype.linearIndependent_iff]; intro g hg i
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (by omega)
    subst hi0
    have hsum : g ⟨0, by omega⟩ • u ⟨0, hpos⟩ = 0 := by
      have hg1 : ∑ j : Fin (k + 1), g j • u ⟨j.1, by omega⟩ = g ⟨0, by omega⟩ • u ⟨0, hpos⟩ := by
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · intro j _ hj; exact (hj (Fin.ext (by omega))).elim
        · intro h; exact (h (Finset.mem_univ _)).elim
      rwa [hg1] at hg
    exact (smul_eq_zero.mp hsum).resolve_right fun hu0 ↦ by
      have := hu_norm ⟨0, hpos⟩; simp [hu0] at this
  have hprev_li : LinearIndependent ℝ (fun i : Fin k ↦ u ⟨i.1, by omega⟩) := by
    have hnot_dep := Nat.find_min hex_dep (Nat.sub_lt hk_pos Nat.one_pos)
    push Not at hnot_dep
    have hli' := hnot_dep (by omega)
    have heq : (fun i : Fin k ↦ u ⟨i.1, by omega⟩) =
        (fun j : Fin (k - 1 + 1) ↦ u ⟨j.1, by omega⟩) ∘ finCongr (by omega) := rfl
    rw [heq]; exact hli'.comp _ (finCongr _).injective
  rw [Fintype.linearIndependent_iff] at hk_dep; push Not at hk_dep
  obtain ⟨g, hg_sum, j₀, hj₀⟩ := hk_dep
  have hsplit : ∑ i : Fin k, g i.castSucc • u ⟨i.1, by omega⟩ +
      g (Fin.last k) • u ⟨k, hk_lt⟩ = 0 := by
    rwa [Fin.sum_univ_castSucc] at hg_sum
  have hgk : g (Fin.last k) ≠ 0 := fun hg0 ↦ by
    have hsum' : ∑ i : Fin k, g i.castSucc • u ⟨i.1, by omega⟩ = 0 := by simpa [hg0] using hsplit
    have hall := Fintype.linearIndependent_iff.mp hprev_li (fun i ↦ g i.castSucc) hsum'
    by_cases hj : j₀.1 < k
    · exact hj₀ (hall ⟨j₀.1, hj⟩)
    · have hjk : j₀ = Fin.last k := Fin.ext (by have := j₀.2; simp [Fin.last]; omega)
      exact hj₀ (hjk ▸ hg0)
  refine ⟨k, hk_pos, hk_lt, fun i ↦ -(g (Fin.last k))⁻¹ * g i.castSucc, ?_⟩
  have h1 : g (Fin.last k) • u ⟨k, hk_lt⟩ = -(∑ i : Fin k, g i.castSucc • u ⟨i.1, by omega⟩) :=
    eq_neg_of_add_eq_zero_right hsplit
  symm
  calc
    u ⟨k, hk_lt⟩ = (g (Fin.last k))⁻¹ • (g (Fin.last k) • u ⟨k, hk_lt⟩) := by
      rw [inv_smul_smul₀ hgk]
    _ = (g (Fin.last k))⁻¹ • (-(∑ i : Fin k, g i.castSucc • u ⟨i.1, by omega⟩)) := by rw [h1]
    _ = ∑ i : Fin k, (-(g (Fin.last k))⁻¹ * g i.castSucc) • u ⟨i.1, by omega⟩ := by
      rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, ← neg_smul, neg_mul]

private lemma linearIndependent_of_tendsto_unit_basis_cylBasisVal (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)]
    (hpos : 0 < Module.finrank ℝ (LinearMap.range T.toLinearMap))
    (bn : ℕ → Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap))
    (hbn_norm : ∀ n i, ‖bn n i‖ = 1)
    (hbn_bdd : ∀ n, cylBasisVal T (bn n) ≤ cylConstant T + 1)
    (u : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)) → LinearMap.range T.toLinearMap)
    (hu_norm : ∀ i, ‖u i‖ = 1)
    (hlim_i : ∀ i, Tendsto (fun n ↦ bn n i) atTop (𝓝 (u i))) :
    LinearIndependent ℝ u := by
  by_contra hnot
  obtain ⟨k, hk_pos, hk_lt, a, ha⟩ := exists_min_dep_prefix_unit hpos hu_norm hnot
  let fn : ℕ → Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)) →
      StrongDual ℝ (LinearMap.range T.toLinearMap) :=
    fun n i ↦ ((bn n).coord i).toContinuousLinearMap
  have hk_unbdd : Tendsto (fun n ↦ ‖fn n ⟨k, hk_lt⟩‖) atTop atTop := by
    let A : ℝ := ∑ i : Fin k, |a i|
    have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine tendsto_atTop.mpr fun M ↦ ?_
    let δ : ℝ := (max M 1 * (A + 1) + 1)⁻¹
    have hδ_pos : 0 < δ := inv_pos.mpr (by positivity)
    have hev : ∀ᶠ n in atTop,
        ∀ i : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)), ‖bn n i - u i‖ < δ :=
      eventually_all.mpr fun i ↦ by
        simpa [dist_eq_norm] using Metric.tendsto_nhds.mp (hlim_i i) δ hδ_pos
    filter_upwards [hev] with n hn
    have h1 : (1 : ℝ) ≤ (A + 1) * δ * ‖fn n ⟨k, hk_lt⟩‖ := by
      have hcoord_self : fn n ⟨k, hk_lt⟩ (bn n ⟨k, hk_lt⟩) = 1 := by simp [fn]
      have hcoord_prev : ∀ i : Fin k, fn n ⟨k, hk_lt⟩ (bn n ⟨i.1, by omega⟩) = 0 := by
        intro i
        simp only [fn, LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply,
          Module.Basis.repr_self]
        exact Finsupp.single_eq_of_ne fun h ↦ Nat.ne_of_gt i.2 (congrArg Fin.val h)
      have hdiff_k : fn n ⟨k, hk_lt⟩ (bn n ⟨k, hk_lt⟩ - u ⟨k, hk_lt⟩) ≤
          ‖fn n ⟨k, hk_lt⟩‖ * δ := by
        calc
          fn n ⟨k, hk_lt⟩ (bn n ⟨k, hk_lt⟩ - u ⟨k, hk_lt⟩)
              ≤ ‖fn n ⟨k, hk_lt⟩ (bn n ⟨k, hk_lt⟩ - u ⟨k, hk_lt⟩)‖ := le_abs_self _
          _ ≤ ‖fn n ⟨k, hk_lt⟩‖ * ‖bn n ⟨k, hk_lt⟩ - u ⟨k, hk_lt⟩‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖fn n ⟨k, hk_lt⟩‖ * δ :=
            mul_le_mul_of_nonneg_left (hn ⟨k, hk_lt⟩).le (norm_nonneg (fn n ⟨k, hk_lt⟩))
      have hdiff_sum : fn n ⟨k, hk_lt⟩ (u ⟨k, hk_lt⟩) ≤ A * δ * ‖fn n ⟨k, hk_lt⟩‖ := by
        rw [← ha, map_sum]
        calc
          ∑ i : Fin k, fn n ⟨k, hk_lt⟩ (a i • u ⟨i.1, by omega⟩)
              = ∑ i : Fin k, a i * fn n ⟨k, hk_lt⟩ (u ⟨i.1, by omega⟩ - bn n ⟨i.1, by omega⟩) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, map_sub, hcoord_prev i, sub_zero, smul_eq_mul]
          _ ≤ ∑ i : Fin k, |a i| * (‖fn n ⟨k, hk_lt⟩‖ * δ) :=
            Finset.sum_le_sum fun i _ ↦ by
              calc
                a i * fn n ⟨k, hk_lt⟩ (u ⟨i.1, by omega⟩ - bn n ⟨i.1, by omega⟩)
                    ≤ |a i| * ‖fn n ⟨k, hk_lt⟩ (u ⟨i.1, by omega⟩ - bn n ⟨i.1, by omega⟩)‖ := by
                  rw [Real.norm_eq_abs, ← abs_mul]; exact le_abs_self _
                _ ≤ |a i| * (‖fn n ⟨k, hk_lt⟩‖ * δ) := by
                  gcongr
                  exact (ContinuousLinearMap.le_opNorm _ _).trans
                    (mul_le_mul_of_nonneg_left (by rw [norm_sub_rev]; exact (hn _).le)
                      (norm_nonneg (fn n ⟨k, hk_lt⟩)))
          _ = A * δ * ‖fn n ⟨k, hk_lt⟩‖ := by rw [← Finset.sum_mul]; ring
      have hdecomp : (1 : ℝ) = fn n ⟨k, hk_lt⟩ (bn n ⟨k, hk_lt⟩ - u ⟨k, hk_lt⟩) +
          fn n ⟨k, hk_lt⟩ (u ⟨k, hk_lt⟩) := by rw [map_sub, hcoord_self]; ring
      linarith
    have hpos_den : 0 < (A + 1) * δ := by positivity
    have hle_M : M ≤ ((A + 1) * δ)⁻¹ := by
      have h1' : (A + 1) * δ = (A + 1) / (max M 1 * (A + 1) + 1) := by
        simp [δ, div_eq_mul_inv]
      rw [h1', inv_div, le_div_iff₀ (by positivity)]
      nlinarith [le_max_left M 1]
    exact hle_M.trans ((inv_le_iff_one_le_mul₀ hpos_den).mpr (by linarith))
  obtain ⟨Csec, hCsec_pos, hCsec⟩ := exists_section_norm_bound T
  have hrank1_le : ∀ n,
      ‖((cylCoordFunc T (bn n) ⟨k, hk_lt⟩).smulRight (bn n ⟨k, hk_lt⟩ : Y))‖ ≤
        2 * cylBasisVal T (bn n) := fun n ↦ by
    let kp : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)) := ⟨k - 1, by omega⟩
    have hfilt : Finset.univ.filter
        (· ≤ (⟨k, hk_lt⟩ : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap)))) =
        insert ⟨k, hk_lt⟩ (Finset.univ.filter (· ≤ kp)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff, kp]; omega
    have hnotmem : (⟨k, hk_lt⟩ : Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ∉
        Finset.univ.filter (· ≤ kp) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, kp]; omega
    have hsub : cylPartialSum T (bn n) ⟨k, hk_lt⟩ - cylPartialSum T (bn n) kp =
        (cylCoordFunc T (bn n) ⟨k, hk_lt⟩).smulRight (bn n ⟨k, hk_lt⟩ : Y) := by
      rw [cylPartialSum, cylPartialSum, hfilt, Finset.sum_insert hnotmem, add_sub_cancel_right]
    rw [← hsub]
    exact (norm_sub_le _ _).trans ((add_le_add (norm_cylPartialSum_le_cylBasisVal _ _ _)
      (norm_cylPartialSum_le_cylBasisVal _ _ _)).trans_eq (by ring))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (tendsto_atTop.mp hk_unbdd (2 * Csec * (cylConstant T + 1) + 1))
  have hge := hN N le_rfl
  have h1 : ‖fn N ⟨k, hk_lt⟩‖ ≤ Csec * ‖cylCoordFunc T (bn N) ⟨k, hk_lt⟩‖ :=
    hCsec (fn N ⟨k, hk_lt⟩)
  have h2 : ‖cylCoordFunc T (bn N) ⟨k, hk_lt⟩‖ ≤ 2 * cylBasisVal T (bn N) := by
    have ht : ‖((cylCoordFunc T (bn N) ⟨k, hk_lt⟩).smulRight
        (bn N ⟨k, hk_lt⟩ : Y))‖ = ‖cylCoordFunc T (bn N) ⟨k, hk_lt⟩‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      have hn1 : ‖(bn N ⟨k, hk_lt⟩ : Y)‖ = 1 := hbn_norm N ⟨k, hk_lt⟩
      rw [hn1, mul_one]
    rw [← ht]; exact hrank1_le N
  have h3 : cylBasisVal T (bn N) ≤ cylConstant T + 1 := hbn_bdd N
  nlinarith

/-- For every bounded linear operator `T : X →L[ℝ] Y` of finite rank, the infimum defining
`cylConstant T` is attained by an ordered basis of `LinearMap.range T.toLinearMap`. -/
theorem exists_basis_cylBasisVal_eq_cylConstant (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)] :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (LinearMap.range T.toLinearMap))) ℝ
      (LinearMap.range T.toLinearMap),
      cylBasisVal T b = cylConstant T := by
  let Z := LinearMap.range T.toLinearMap
  let l := Module.finrank ℝ Z
  by_cases hl : l = 0
  · refine ⟨Module.finBasis ℝ Z, ?_⟩
    have hT : T = 0 := by
      ext x
      have hx : T x ∈ (⊥ : Submodule ℝ Y) := (Submodule.finrank_eq_zero.mp hl) ▸ ⟨x, rfl⟩
      simpa using hx
    subst hT; rw [cylConstant_zero, cylBasisVal]; simp
  · have hpos : 0 < l := Nat.pos_of_ne_zero hl
    have hne : (Set.range (cylBasisVal T)).Nonempty := ⟨_, Module.finBasis ℝ Z, rfl⟩
    have hbdd : BddBelow (Set.range (cylBasisVal T)) :=
      ⟨0, fun _ ⟨b, hb⟩ ↦ hb ▸ cylBasisVal_nonneg T b⟩
    have hseq : ∀ n : ℕ, ∃ b : Module.Basis (Fin l) ℝ Z,
        (∀ i, ‖b i‖ = 1) ∧ cylBasisVal T b < cylConstant T + ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      obtain ⟨_, ⟨b₀, rfl⟩, hb₀⟩ := exists_lt_of_csInf_lt hne
        (lt_add_of_pos_right _ (inv_pos.mpr hn_pos))
      obtain ⟨b, hb_norm, hb_val⟩ := exists_unit_basis_cylBasisVal_eq T b₀
      exact ⟨b, hb_norm, hb_val.symm ▸ hb₀⟩
    choose bn hbn_norm hbn_lt using hseq
    have hcomp : IsCompact (Set.pi Set.univ fun _ : Fin l ↦ Metric.sphere (0 : Z) 1) :=
      isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : Z) 1
    have hmem : ∀ n, (fun i ↦ bn n i) ∈ Set.pi Set.univ fun _ : Fin l ↦ Metric.sphere (0 : Z) 1 :=
      fun n i _ ↦ by simpa [Metric.mem_sphere] using hbn_norm n i
    obtain ⟨u, hu_mem, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
    have hu_norm : ∀ i, ‖u i‖ = 1 := fun i ↦ by
      simpa [Metric.mem_sphere] using hu_mem i (Set.mem_univ i)
    have hlim_i : ∀ i, Tendsto (fun n ↦ bn (φ n) i) atTop (𝓝 (u i)) :=
      fun i ↦ (continuous_apply i).continuousAt.tendsto.comp hφ_lim
    have hval_lim : Tendsto (fun n ↦ cylBasisVal T (bn (φ n))) atTop (𝓝 (cylConstant T)) := by
      have h1 : Tendsto (fun n : ℕ ↦ (φ n : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have hupper : Tendsto (fun n : ℕ ↦ cylConstant T + ((φ n : ℝ) + 1)⁻¹) atTop
          (𝓝 (cylConstant T)) := by
        simpa [add_zero] using tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp h1)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
        (fun n ↦ csInf_le hbdd ⟨bn (φ n), rfl⟩) (fun n ↦ (hbn_lt (φ n)).le)
    have hli : LinearIndependent ℝ u :=
      linearIndependent_of_tendsto_unit_basis_cylBasisVal T hpos (fun n ↦ bn (φ n))
        (fun n ↦ hbn_norm (φ n)) (fun n ↦ (hbn_lt (φ n)).le.trans (by
          have hN_pos : (0 : ℝ) < (φ n : ℝ) + 1 := by positivity
          have hinv : ((φ n : ℝ) + 1)⁻¹ ≤ 1 := (inv_le_one₀ hN_pos).mpr (by linarith)
          linarith)) u hu_norm hlim_i
    have hcard : Fintype.card (Fin l) = Module.finrank ℝ Z := Fintype.card_fin l
    have : Nonempty (Fin l) := ⟨⟨0, hpos⟩⟩
    let b : Module.Basis (Fin l) ℝ Z := basisOfLinearIndependentOfCardEqFinrank hli hcard
    have hb_apply : ∀ i, b i = u i := fun i ↦ by simp [b]
    have hcoord_lim : ∀ i, Tendsto (fun n ↦ cylCoordFunc T (bn (φ n)) i) atTop
        (𝓝 (cylCoordFunc T b i)) := fun i ↦
      ((ContinuousLinearMap.compL ℝ X Z ℝ).flip
        (T.codRestrict Z fun x ↦ ⟨x, rfl⟩)).continuous.continuousAt.tendsto.comp
        (tendsto_coord_of_tendsto_basis (fun n ↦ bn (φ n)) b
          (fun j ↦ by simpa [hb_apply j] using hlim_i j) i)
    have hpsum_lim : ∀ j, Tendsto (fun n ↦ ‖cylPartialSum T (bn (φ n)) j‖) atTop
        (𝓝 ‖cylPartialSum T b j‖) := fun j ↦ by
      refine Tendsto.norm ?_; simp only [cylPartialSum]
      refine tendsto_finsetSum _ fun i _ ↦ ?_
      have hbil : Continuous fun p : StrongDual ℝ X × Y ↦ p.1.smulRight p.2 :=
        (ContinuousLinearMap.smulRightL ℝ X Y).continuous₂
      have hu_y : Tendsto (fun n ↦ (bn (φ n) i : Y)) atTop (𝓝 (b i : Y)) :=
        (continuous_subtype_val.tendsto _).comp (by simpa [hb_apply i] using hlim_i i)
      exact hbil.continuousAt.tendsto.comp ((hcoord_lim i).prodMk_nhds hu_y)
    have hval_b : cylBasisVal T b ≤ cylConstant T := by
      rw [cylBasisVal, dite_eq_left_of_eq_true (eq_true hpos)]
      exact Finset.sup'_le _ _ fun j _ ↦ le_of_tendsto_of_tendsto (hpsum_lim j) hval_lim
        (Eventually.of_forall fun n ↦ norm_cylPartialSum_le_cylBasisVal T (bn (φ n)) j)
    exact ⟨b, le_antisymm hval_b (csInf_le hbdd ⟨b, rfl⟩)⟩

end CylConstant

section CylConstantInnerProduct

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- If the codomain `Y` is a real inner product space, then `cylConstant T = ‖T‖` for every
finite-rank bounded linear operator `T : X →L[ℝ] Y`. -/
theorem cylConstant_eq_norm_of_innerProductSpace (T : X →L[ℝ] Y)
    [FiniteDimensional ℝ (LinearMap.range T.toLinearMap)] :
    cylConstant T = ‖T‖ := by
  refine le_antisymm ?_ (norm_le_cylConstant T)
  let Z := LinearMap.range T.toLinearMap
  let l := Module.finrank ℝ Z
  by_cases hl : l = 0
  · have hT : T = 0 := by
      ext x
      have hx : T x ∈ (⊥ : Submodule ℝ Y) := (Submodule.finrank_eq_zero.mp hl) ▸ ⟨x, rfl⟩
      simpa using hx
    subst hT; simp [cylConstant_zero]
  · have hpos : 0 < l := Nat.pos_of_ne_zero hl
    let e : OrthonormalBasis (Fin l) ℝ Z := stdOrthonormalBasis ℝ Z
    have hbdd : BddBelow (Set.range (cylBasisVal T)) :=
      ⟨0, fun _ ⟨b, hb⟩ ↦ hb ▸ cylBasisVal_nonneg T b⟩
    refine (csInf_le hbdd ⟨e.toBasis, rfl⟩).trans ?_
    rw [cylBasisVal, dite_eq_left_of_eq_true (eq_true hpos)]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun x ↦ ?_
    let z : Z := ⟨T x, ⟨x, rfl⟩⟩
    let w : Z := ∑ i ∈ Finset.univ.filter (· ≤ j), (e.repr z i) • e i
    have hval : cylPartialSum T e.toBasis j x = (w : Y) := by
      rw [cylPartialSum_apply]; push_cast [w]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [cylCoordFunc_apply, Module.Basis.coord_apply]; rfl
    have hw_norm_sq : ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
      rw [← e.repr.norm_map w, ← e.repr.norm_map z, EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have heval : ∀ (s : Finset (Fin l)) (f : Fin l → EuclideanSpace ℝ (Fin l)),
          (∑ i ∈ s, f i) k = ∑ i ∈ s, f i k := fun s f ↦ by
        classical
        induction s using Finset.induction with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha, ih]
      have hwk : e.repr w k = if k ≤ j then e.repr z k else 0 := by
        have h1 : e.repr w = ∑ i ∈ Finset.univ.filter (· ≤ j),
            (e.repr z i) • EuclideanSpace.single i (1 : ℝ) := by simp [w, map_sum, map_smul]
        rw [h1, heval]
        split_ifs with hk
        · rw [Finset.sum_eq_single k]
          · simp [EuclideanSpace.single]
          · intro i _ hik; simp [EuclideanSpace.single, hik.symm]
          · intro hk_not; exact (hk_not (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩)).elim
        · refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hik : k ≠ i := fun hEq ↦ hk (hEq ▸ (Finset.mem_filter.mp hi).2)
          simp [EuclideanSpace.single, hik]
      rw [hwk]; split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (e.repr z k)
    have hle_z : ‖cylPartialSum T e.toBasis j x‖ ≤ ‖T x‖ := by
      rw [hval]; change ‖w‖ ≤ ‖z‖; nlinarith [norm_nonneg w, norm_nonneg z]
    exact hle_z.trans (ContinuousLinearMap.le_opNorm T x)

end CylConstantInnerProduct

/-! ### Part 2: One-Direction Steep Lipschitz Functions -/

section SteepHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private structure AdmissibleTriple (P : StrongDual ℝ X) (vP : X) (α : ℝ) (x : X) where
  γ : ℝ → X
  b : ℝ
  s : ℝ
  hs : 0 ≤ s
  hlip : ∃ K : ℝ≥0, LipschitzWith K γ
  hend : γ b = x + s • vP
  hae : ∀ᵐ t : ℝ, DifferentiableAt ℝ γ t
  hcone : ∀ t : ℝ, DifferentiableAt ℝ γ t → α * ‖deriv γ t‖ ≤ P (deriv γ t)

private def constAdmissibleTriple (P : StrongDual ℝ X) (vP : X) (α : ℝ) (x : X) :
    AdmissibleTriple P vP α x where
  γ := fun _ ↦ x
  b := 0
  s := 0
  hs := le_rfl
  hlip := ⟨0, LipschitzWith.const x⟩
  hend := by simp
  hae := Eventually.of_forall fun _ ↦ differentiableAt_const x
  hcone := fun _ _ ↦ by simp

private noncomputable def curveMod (γ : ℝ → X) (b₀ : ℝ) (u : X) (t : ℝ) : X :=
  if t ≤ b₀ then γ t else γ b₀ + (t - b₀) • u

private lemma curveMod_eq_of_le {γ : ℝ → X} {b₀ t : ℝ} (u : X) (ht : t ≤ b₀) :
    curveMod γ b₀ u t = γ t := by simp [curveMod, ht]

private lemma curveMod_image_Iic (γ : ℝ → X) (b₀ : ℝ) (u : X) :
    curveMod γ b₀ u '' Iic b₀ = γ '' Iic b₀ := by
  ext z; simp only [mem_image, mem_Iic]
  exact ⟨fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, (curveMod_eq_of_le u ht).symm.trans hz⟩,
    fun ⟨t, ht, hz⟩ ↦ ⟨t, ht, (curveMod_eq_of_le u ht).trans hz⟩⟩

private lemma lipschitz_curveMod {γ : ℝ → X} {K : ℝ≥0} (hγ : LipschitzWith K γ) (b₀ : ℝ)
    {u : X} (hu : ‖u‖ = 1) :
    ∃ K' : ℝ≥0, LipschitzWith K' (curveMod γ b₀ u) := by
  have hle_case : ∀ {t₁ t₂ : ℝ}, t₁ ≤ t₂ →
      dist (curveMod γ b₀ u t₁) (curveMod γ b₀ u t₂) ≤ (max K 1 : ℝ≥0) * dist t₁ t₂ := by
    intro t₁ t₂ hle
    have hmaxK : (K : ℝ) ≤ (max K 1 : ℝ≥0) := by exact_mod_cast le_max_left K 1
    have hmax1 : (1 : ℝ) ≤ (max K 1 : ℝ≥0) := by exact_mod_cast le_max_right K 1
    by_cases h₂ : t₂ ≤ b₀
    · have h₁ : t₁ ≤ b₀ := hle.trans h₂
      simp only [curveMod, h₁, h₂, ↓reduceIte]
      exact (hγ.dist_le_mul t₁ t₂).trans (mul_le_mul_of_nonneg_right hmaxK dist_nonneg)
    · by_cases h₁ : t₁ ≤ b₀
      · have hb₂ : b₀ < t₂ := not_le.mp h₂
        simp only [curveMod, h₁, h₂, ↓reduceIte]
        calc
          dist (γ t₁) (γ b₀ + (t₂ - b₀) • u)
              ≤ dist (γ t₁) (γ b₀) + dist (γ b₀) (γ b₀ + (t₂ - b₀) • u) := dist_triangle _ _ _
          _ ≤ K * dist t₁ b₀ + ‖(t₂ - b₀) • u‖ := by
            gcongr; · exact hγ.dist_le_mul t₁ b₀
            · simp [dist_eq_norm]
          _ = K * (b₀ - t₁) + 1 * (t₂ - b₀) := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁), neg_sub, norm_smul, hu, mul_one,
              Real.norm_eq_abs, abs_of_pos (sub_pos.mpr hb₂), one_mul]
          _ ≤ (max K 1 : ℝ≥0) * (b₀ - t₁) + (max K 1 : ℝ≥0) * (t₂ - b₀) :=
            add_le_add (mul_le_mul_of_nonneg_right hmaxK (sub_nonneg.mpr h₁))
              (mul_le_mul_of_nonneg_right hmax1 (sub_nonneg.mpr hb₂.le))
          _ = (max K 1 : ℝ≥0) * dist t₁ t₂ := by
            rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; ring
      · simp only [curveMod, h₁, h₂, ↓reduceIte]
        have hdiff : (γ b₀ + (t₁ - b₀) • u) - (γ b₀ + (t₂ - b₀) • u) = (t₁ - t₂) • u := by module
        rw [dist_eq_norm, hdiff, norm_smul, hu, mul_one, Real.norm_eq_abs, ← Real.dist_eq]
        nlinarith [dist_nonneg (x := t₁) (y := t₂)]
  refine ⟨max K 1, LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_⟩
  rcases le_total t₁ t₂ with h | h
  · exact hle_case h
  · rw [dist_comm, dist_comm t₁ t₂]; exact hle_case h

private lemma ae_differentiableAt_curveMod {γ : ℝ → X} (b₀ : ℝ) (u : X)
    (hae : ∀ᵐ t : ℝ, DifferentiableAt ℝ γ t) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ (curveMod γ b₀ u) t := by
  have hne : ∀ᵐ t : ℝ, t ≠ b₀ := by simp [ae_iff]
  filter_upwards [hae, hne] with t ht htb
  rcases lt_or_gt_of_ne htb with hlt | hgt
  · refine ht.congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with s hs; simp [curveMod, hs.le]
  · have hlin : DifferentiableAt ℝ (fun s : ℝ ↦ γ b₀ + (s - b₀) • u) t :=
      (((hasDerivAt_id t).sub_const b₀).smul_const u |>.const_add (γ b₀)).differentiableAt
    refine hlin.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with s hs; simp [curveMod, not_le.mpr hs]

private lemma cone_curveMod {γ : ℝ → X} (b₀ : ℝ) {u : X} {P : StrongDual ℝ X} {α : ℝ}
    (hu_norm : ‖u‖ = 1) (hPu : α ≤ P u)
    (hcone : ∀ t : ℝ, DifferentiableAt ℝ γ t → α * ‖deriv γ t‖ ≤ P (deriv γ t)) :
    ∀ t : ℝ, DifferentiableAt ℝ (curveMod γ b₀ u) t →
      α * ‖deriv (curveMod γ b₀ u) t‖ ≤ P (deriv (curveMod γ b₀ u) t) := by
  intro t hdiff
  rcases lt_trichotomy t b₀ with hlt | rfl | hgt
  · have heq : curveMod γ b₀ u =ᶠ[𝓝 t] γ := by
      filter_upwards [gt_mem_nhds hlt] with s hs; simp [curveMod, hs.le]
    rw [heq.deriv_eq]
    exact hcone t (hdiff.congr_of_eventuallyEq heq.symm)
  · have hlin : HasDerivWithinAt (fun s : ℝ ↦ γ t + (s - t) • u) u (Ioi t) t := by
      simpa using (((hasDerivAt_id t).sub_const t).smul_const u |>.const_add (γ t)).hasDerivWithinAt
    have heq_right : curveMod γ t u =ᶠ[𝓝[>] t] fun s : ℝ ↦ γ t + (s - t) • u := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp [curveMod, not_le.mpr hs]
    have hright : HasDerivWithinAt (curveMod γ t u) u (Ioi t) t :=
      hlin.congr_of_eventuallyEq heq_right (by simp [curveMod])
    have hfderiv_eq :=
      (uniqueDiffWithinAt_Ioi t).eq hdiff.hasDerivAt.hasDerivWithinAt hright
    have hderiv_eq : deriv (curveMod γ t u) t = u := by
      simpa using ContinuousLinearMap.ext_iff.mp hfderiv_eq (1 : ℝ)
    rw [hderiv_eq, hu_norm, mul_one]; exact hPu
  · have heq : curveMod γ b₀ u =ᶠ[𝓝 t] fun s : ℝ ↦ γ b₀ + (s - b₀) • u := by
      filter_upwards [lt_mem_nhds hgt] with s hs; simp [curveMod, not_le.mpr hs]
    have hlin : HasDerivAt (fun s : ℝ ↦ γ b₀ + (s - b₀) • u) u t := by
      simpa using ((hasDerivAt_id t).sub_const b₀).smul_const u |>.const_add (γ b₀)
    rw [(hlin.congr_of_eventuallyEq heq).deriv, hu_norm, mul_one]; exact hPu

private lemma monotone_comp_dual_of_admissible {P : StrongDual ℝ X} {vP : X} {α : ℝ}
    (hα : 0 ≤ α) {x : X} (T : AdmissibleTriple P vP α x) :
    Monotone (P ∘ T.γ) := by
  intro t₁ t₂ hle
  obtain ⟨K, hK⟩ := T.hlip
  have hac : AbsolutelyContinuousOnInterval (P ∘ T.γ) t₁ t₂ :=
    (P.lipschitzWith.comp hK).lipschitzOnWith.absolutelyContinuousOnInterval
  have hftc : ∫ t in t₁..t₂, deriv (P ∘ T.γ) t = (P ∘ T.γ) t₂ - (P ∘ T.γ) t₁ :=
    hac.integral_deriv_eq_sub
  have hae_nonneg : ∀ᵐ t ∂volume, 0 ≤ deriv (P ∘ T.γ) t := by
    filter_upwards [T.hae] with t ht
    have hcomp : HasDerivAt (P ∘ T.γ) (P (deriv T.γ t)) t :=
      HasFDerivAt.comp_hasDerivAt t (P.hasFDerivAt (x := T.γ t)) ht.hasDerivAt
    rw [hcomp.deriv]
    exact (mul_nonneg hα (norm_nonneg _)).trans (T.hcone t ht)
  linarith [intervalIntegral.integral_nonneg_of_ae hle hae_nonneg]

private lemma exists_unit_combo_ker {vP : X} (hvP : ‖vP‖ = 1)
    {y : X} (hy : y ≠ 0) {c : ℝ} (hc_nonneg : 0 ≤ c) (hc_lt : c < 1) :
    ∃ β : ℝ, 1 - c ≤ β ∧ ‖c • vP + (β / ‖y‖) • y‖ = 1 := by
  let f : ℝ → ℝ := fun β ↦ ‖c • vP + (β / ‖y‖) • y‖
  have hcont : Continuous f := by
    have h1 : Continuous fun β : ℝ ↦ (β / ‖y‖) • y :=
      (continuous_id.div_const ‖y‖).smul continuous_const
    exact (continuous_const.add h1).norm
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hlow : f (1 - c) ≤ 1 := by
    dsimp [f]
    calc
      ‖c • vP + ((1 - c) / ‖y‖) • y‖ ≤ ‖c • vP‖ + ‖((1 - c) / ‖y‖) • y‖ := norm_add_le _ _
      _ = c + (1 - c) := by
        rw [norm_smul, hvP, mul_one, Real.norm_eq_abs, abs_of_nonneg hc_nonneg,
          norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hy_pos),
          div_mul_cancel₀ _ hy_pos.ne']
      _ = 1 := by ring
  have hhigh : 1 ≤ f 2 := by
    dsimp [f]
    have hnorm2 : ‖((2 : ℝ) / ‖y‖) • y‖ = 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_two hy_pos),
        div_mul_cancel₀ _ hy_pos.ne']
    have hnorm_c : ‖c • vP‖ = c := by
      rw [norm_smul, hvP, mul_one, Real.norm_eq_abs, abs_of_nonneg hc_nonneg]
    have htri : ‖((2 : ℝ) / ‖y‖) • y‖ ≤ ‖c • vP + ((2 : ℝ) / ‖y‖) • y‖ + ‖c • vP‖ := by
      have heq : ((2 : ℝ) / ‖y‖) • y = (c • vP + ((2 : ℝ) / ‖y‖) • y) - c • vP := by abel
      conv_lhs => rw [heq]
      exact norm_sub_le _ _
    linarith
  obtain ⟨β, hβ_mem, hβ_eq⟩ :=
    intermediate_value_Icc (by linarith : 1 - c ≤ 2) hcont.continuousOn ⟨hlow, hhigh⟩
  exact ⟨β, hβ_mem.1, hβ_eq⟩

end SteepHelpers

section SteepFunction

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X]

/-- The supremum of the `1`-dimensional Hausdorff measure `μH[1] (G ∩ range γ)` over all Lipschitz
curves `γ : ℝ → X` whose derivative wherever it exists lies in the `α`-cone of `P`. -/
noncomputable def coneCurveLengthSup (G : Set X) (P : StrongDual ℝ X) (α : ℝ) : ℝ≥0∞ :=
  ⨆ (γ : ℝ → X) (_ : ∃ K : ℝ≥0, LipschitzWith K γ)
    (_ : ∀ t : ℝ, DifferentiableAt ℝ γ t → α * ‖deriv γ t‖ * ‖P‖ ≤ P (deriv γ t)),
    μH[1] (G ∩ Set.range γ)

/-- Definitional unfolding of `coneCurveLengthSup`. -/
theorem coneCurveLengthSup_def (G : Set X) (P : StrongDual ℝ X) (α : ℝ) :
    coneCurveLengthSup G P α =
      ⨆ (γ : ℝ → X) (_ : ∃ K : ℝ≥0, LipschitzWith K γ)
        (_ : ∀ t : ℝ, DifferentiableAt ℝ γ t → α * ‖deriv γ t‖ * ‖P‖ ≤ P (deriv γ t)),
        μH[1] (G ∩ Set.range γ) := rfl

/-- Upper-bound characterization of `coneCurveLengthSup`. -/
theorem coneCurveLengthSup_le_iff {G : Set X} {P : StrongDual ℝ X} {α : ℝ} {c : ℝ≥0∞} :
    coneCurveLengthSup G P α ≤ c ↔
      ∀ (γ : ℝ → X), (∃ K : ℝ≥0, LipschitzWith K γ) →
        (∀ t : ℝ, DifferentiableAt ℝ γ t → α * ‖deriv γ t‖ * ‖P‖ ≤ P (deriv γ t)) →
        μH[1] (G ∩ Set.range γ) ≤ c := by
  simp [coneCurveLengthSup]

/-- Every Lipschitz curve in the `α`-cone of `P` has `μH[1] (G ∩ range γ)` bounded above by
`coneCurveLengthSup G P α`. -/
theorem le_coneCurveLengthSup {G : Set X} {P : StrongDual ℝ X} {α : ℝ} {γ : ℝ → X}
    (hlip : ∃ K : ℝ≥0, LipschitzWith K γ)
    (hcone : ∀ t : ℝ, DifferentiableAt ℝ γ t → α * ‖deriv γ t‖ * ‖P‖ ≤ P (deriv γ t)) :
    μH[1] (G ∩ Set.range γ) ≤ coneCurveLengthSup G P α :=
  coneCurveLengthSup_le_iff.mp le_rfl γ hlip hcone

private noncomputable def steepVal (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (x : X) (T : AdmissibleTriple P vP α x) : ℝ :=
  (μH[1] (G ∩ T.γ '' Iic T.b)).toReal - T.s

private noncomputable def steepAux (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (x : X) : ℝ :=
  sSup (Set.range (steepVal G P vP α x))

private lemma steepVal_const (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ) (x : X) :
    steepVal G P vP α x (constAdmissibleTriple P vP α x) = 0 := by
  have := Measure.nullSingletonClass_hausdorff X one_pos
  have hsub : G ∩ (constAdmissibleTriple P vP α x).γ '' Iic (constAdmissibleTriple P vP α x).b ⊆
      {x} := by rintro z ⟨_, _, _, rfl⟩; rfl
  have hnull : μH[1] (G ∩ (constAdmissibleTriple P vP α x).γ ''
      Iic (constAdmissibleTriple P vP α x).b) = 0 :=
    measure_mono_null hsub (measure_singleton x)
  rw [steepVal, hnull]
  simp [constAdmissibleTriple]

private lemma measure_lt_top_of_admissible (G : Set X) {P : StrongDual ℝ X} {vP : X} {α : ℝ}
    (hP : ‖P‖ = 1) (hfin : coneCurveLengthSup G P α < ⊤) {x : X}
    (T : AdmissibleTriple P vP α x) :
    μH[1] (G ∩ T.γ '' Iic T.b) < ⊤ := by
  have hcone' : ∀ t : ℝ, DifferentiableAt ℝ T.γ t →
      α * ‖deriv T.γ t‖ * ‖P‖ ≤ P (deriv T.γ t) := fun t ht ↦ by simpa [hP] using T.hcone t ht
  refine lt_of_le_of_lt ?_ hfin
  exact (measure_mono (inter_subset_inter_right G (image_subset_range T.γ _))).trans
    (le_iSup_of_le T.γ (le_iSup_of_le T.hlip (le_iSup_of_le hcone' le_rfl)))

private lemma steepVal_le_coneCurveLengthSup (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (hP : ‖P‖ = 1) (hfin : coneCurveLengthSup G P α < ⊤) {x : X} (T : AdmissibleTriple P vP α x) :
    steepVal G P vP α x T ≤ (coneCurveLengthSup G P α).toReal := by
  have hcone' : ∀ t : ℝ, DifferentiableAt ℝ T.γ t →
      α * ‖deriv T.γ t‖ * ‖P‖ ≤ P (deriv T.γ t) := fun t ht ↦ by simpa [hP] using T.hcone t ht
  have hle_sup : μH[1] (G ∩ T.γ '' Iic T.b) ≤ coneCurveLengthSup G P α :=
    (measure_mono (inter_subset_inter_right G (image_subset_range T.γ _))).trans
      (le_iSup_of_le T.γ (le_iSup_of_le T.hlip (le_iSup_of_le hcone' le_rfl)))
  have htoReal := ENNReal.toReal_mono hfin.ne hle_sup
  dsimp [steepVal]; linarith [T.hs]

private lemma bddAbove_steepVal (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (hP : ‖P‖ = 1) (hfin : coneCurveLengthSup G P α < ⊤) (x : X) :
    BddAbove (Set.range (steepVal G P vP α x)) :=
  ⟨(coneCurveLengthSup G P α).toReal, fun _ ⟨T, hT⟩ ↦
    hT ▸ steepVal_le_coneCurveLengthSup G P vP α hP hfin T⟩

private lemma nonempty_steepVal (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ) (x : X) :
    (Set.range (steepVal G P vP α x)).Nonempty :=
  ⟨_, constAdmissibleTriple P vP α x, rfl⟩

private lemma steepAux_nonneg (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (hP : ‖P‖ = 1) (hfin : coneCurveLengthSup G P α < ⊤) (x : X) :
    0 ≤ steepAux G P vP α x := by
  rw [← steepVal_const G P vP α x]
  exact le_csSup (bddAbove_steepVal G P vP α hP hfin x) ⟨_, rfl⟩

private lemma steepAux_le (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (hP : ‖P‖ = 1) (hfin : coneCurveLengthSup G P α < ⊤) (x : X) :
    steepAux G P vP α x ≤ (coneCurveLengthSup G P α).toReal :=
  csSup_le (nonempty_steepVal G P vP α x) fun _ ⟨T, hT⟩ ↦
    hT ▸ steepVal_le_coneCurveLengthSup G P vP α hP hfin T

private lemma steepAux_ker_lip (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (hP : ‖P‖ = 1) (hvP_norm : ‖vP‖ = 1) (hPvP : P vP = 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hfin : coneCurveLengthSup G P α < ⊤)
    (x y : X) (hy_ker : P y = 0) :
    |steepAux G P vP α (x + y) - steepAux G P vP α x| ≤ (α / (1 - α)) * ‖y‖ := by
  have hhalf : ∀ z w : X, P w = 0 →
      steepAux G P vP α z - (α / (1 - α)) * ‖w‖ ≤ steepAux G P vP α (z + w) := by
    intro z w hw_ker
    by_cases hw0 : w = 0
    · subst hw0; simp
    · refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
      have hcont_at : ContinuousAt
          (fun η : ℝ ↦ η + (α / (1 - η - α) - α / (1 - α)) * ‖w‖) 0 := by
        refine continuousAt_id.add (((continuousAt_const.div ?_ (by linarith)).sub
          continuousAt_const).mul continuousAt_const)
        exact (continuousAt_const.sub continuousAt_id).sub continuousAt_const
      obtain ⟨r, hr_pos, hr_spec⟩ := Metric.eventually_nhds_iff.mp
        (Metric.tendsto_nhds.mp hcont_at.tendsto (δ / 2) (half_pos hδ))
      let η : ℝ := min (r / 2) ((1 - α) / 2)
      have hη_pos : 0 < η := lt_min (half_pos hr_pos) (half_pos h1mα)
      have hη_lt : η < 1 - α := lt_of_le_of_lt (min_le_right _ _) (half_lt_self h1mα)
      have hη_err : η + (α / (1 - η - α) - α / (1 - α)) * ‖w‖ < δ / 2 := by
        have hdist := hr_spec (show dist η 0 < r by
          rw [Real.dist_eq, sub_zero, abs_of_pos hη_pos]
          exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_pos))
        rw [show (0 : ℝ) + (α / (1 - 0 - α) - α / (1 - α)) * ‖w‖ = 0 by simp,
          Real.dist_eq, sub_zero] at hdist
        exact (le_abs_self _).trans_lt hdist
      obtain ⟨_, ⟨T, rfl⟩, hT_gt⟩ := exists_lt_of_lt_csSup (nonempty_steepVal G P vP α z)
        (sub_lt_self (steepAux G P vP α z) (half_pos hδ))
      let c : ℝ := α / (1 - η)
      have hc_pos : 0 < c := div_pos hα.1 (by linarith [hα.1])
      have hc_lt1 : c < 1 := (div_lt_one (by linarith [hα.1])).mpr (by linarith)
      obtain ⟨β, hβ_ge, hu_norm⟩ := exists_unit_combo_ker hvP_norm hw0 hc_pos.le hc_lt1
      have hβ_pos : 0 < β := by linarith [sub_pos.mpr hc_lt1]
      let u : X := c • vP + (β / ‖w‖) • w
      have hPu : α ≤ P u := by
        have hPu_eq : P u = α / (1 - η) := by simp [u, c, map_add, map_smul, hPvP, hw_ker]
        rw [hPu_eq]; exact le_div_self hα.1.le (by linarith [hα.1]) (by linarith)
      obtain ⟨K, hK⟩ := T.hlip
      let b₁ : ℝ := T.b + ‖w‖ / β
      let s₁ : ℝ := T.s + α * ‖w‖ / ((1 - η) * β)
      have hb₁_gt : T.b < b₁ := lt_add_of_pos_right _ (div_pos (norm_pos_iff.mpr hw0) hβ_pos)
      let T₁ : AdmissibleTriple P vP α (z + w) := {
        γ := curveMod T.γ T.b u
        b := b₁
        s := s₁
        hs := add_nonneg T.hs (div_nonneg (mul_nonneg hα.1.le (norm_nonneg w))
          (mul_nonneg (by linarith [hα.1]) hβ_pos.le))
        hlip := lipschitz_curveMod hK T.b hu_norm
        hend := by
          simp only [curveMod, not_le.mpr hb₁_gt, ↓reduceIte]
          have hsub_b : b₁ - T.b = ‖w‖ / β := by dsimp [b₁]; ring
          rw [hsub_b, T.hend]; dsimp [u, c, s₁]
          have hw_ne : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw0
          have hβ_ne : β ≠ 0 := hβ_pos.ne'
          have h1mη_ne : 1 - η ≠ 0 := by linarith [hα.1]
          have hsmul_w : (‖w‖ / β) • ((β / ‖w‖) • w) = w := by
            rw [smul_smul, show (‖w‖ / β) * (β / ‖w‖) = 1 by field_simp, one_smul]
          have hsmul_v : (‖w‖ / β) • ((α / (1 - η)) • vP) =
              (α * ‖w‖ / ((1 - η) * β)) • vP := by
            rw [smul_smul]; congr 1; field_simp
          rw [smul_add, hsmul_v, hsmul_w, add_smul]; abel
        hae := ae_differentiableAt_curveMod T.b u T.hae
        hcone := cone_curveMod T.b hu_norm hPu T.hcone
      }
      have hT₁_le : steepVal G P vP α (z + w) T₁ ≤ steepAux G P vP α (z + w) :=
        le_csSup (bddAbove_steepVal G P vP α hP hfin (z + w)) ⟨T₁, rfl⟩
      have hmeas_mono : (μH[1] (G ∩ T.γ '' Iic T.b)).toReal ≤
          (μH[1] (G ∩ T₁.γ '' Iic T₁.b)).toReal := by
        apply ENNReal.toReal_mono (measure_lt_top_of_admissible G hP hfin T₁).ne
        refine measure_mono (inter_subset_inter_right G ?_)
        calc
          T.γ '' Iic T.b = T₁.γ '' Iic T.b := (curveMod_image_Iic T.γ T.b u).symm
          _ ⊆ T₁.γ '' Iic T₁.b := image_mono (Iic_subset_Iic.mpr hb₁_gt.le)
      have hs₁_bound : α * ‖w‖ / ((1 - η) * β) ≤ (α / (1 - η - α)) * ‖w‖ := by
        have h1mη : 0 < 1 - η := by linarith [hα.1]
        have hden1 : 1 - η - α ≤ (1 - η) * β := by
          have h := mul_le_mul_of_nonneg_left hβ_ge h1mη.le
          have hsimp : (1 - η) * (1 - c) = 1 - η - α := by
            dsimp [c]; field_simp [h1mη.ne']
          linarith
        exact (div_le_div_of_nonneg_left (mul_nonneg hα.1.le (norm_nonneg w))
          (by linarith) hden1).trans_eq (by ring)
      have hval_T₁ : steepVal G P vP α z T - (α / (1 - η - α)) * ‖w‖ ≤
          steepVal G P vP α (z + w) T₁ := by dsimp [steepVal, T₁, s₁]; linarith
      linarith
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := hhalf (x + y) (-y) (by simp [hy_ker])
    rw [show x + y + -y = x by abel, norm_neg] at h; linarith
  · linarith [hhalf x y hy_ker]

private noncomputable def vPShiftTriple {P : StrongDual ℝ X} {vP : X} {α : ℝ} {x : X}
    (T : AdmissibleTriple P vP α x) {r : ℝ} (hsr : r < T.s) :
    AdmissibleTriple P vP α (x + r • vP) where
  γ := T.γ
  b := T.b
  s := T.s - r
  hs := by linarith
  hlip := T.hlip
  hend := by rw [T.hend, sub_smul]; abel
  hae := T.hae
  hcone := T.hcone

private noncomputable def vPModTriple {P : StrongDual ℝ X} {vP : X} {α : ℝ}
    (hvP_norm : ‖vP‖ = 1) (hPvP : P vP = 1) (hα : α ∈ Ioo (0 : ℝ) 1) {x : X}
    (T : AdmissibleTriple P vP α x) {r : ℝ} (hrs : T.s ≤ r) :
    AdmissibleTriple P vP α (x + r • vP) where
  γ := curveMod T.γ T.b vP
  b := T.b + (r - T.s)
  s := 0
  hs := le_rfl
  hlip := lipschitz_curveMod T.hlip.choose_spec T.b hvP_norm
  hend := by
    rcases eq_or_lt_of_le hrs with hEq | hlt
    · rw [show T.b + (r - T.s) = T.b by linarith, curveMod_eq_of_le vP le_rfl,
        T.hend, hEq, zero_smul, add_zero]
    · simp only [curveMod, not_le.mpr (show T.b < T.b + (r - T.s) by linarith),
        ↓reduceIte, zero_smul, add_zero]
      rw [show T.b + (r - T.s) - T.b = r - T.s by ring, T.hend, sub_smul]; abel
  hae := ae_differentiableAt_curveMod T.b vP T.hae
  hcone := cone_curveMod T.b hvP_norm (by linarith [hPvP, hα.2]) T.hcone

private lemma steepAux_vP_mono_le (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (hP : ‖P‖ = 1) (hvP_norm : ‖vP‖ = 1) (hPvP : P vP = 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hfin : coneCurveLengthSup G P α < ⊤)
    (x : X) {r : ℝ} (hr : 0 ≤ r) :
    steepAux G P vP α x ≤ steepAux G P vP α (x + r • vP) ∧
      steepAux G P vP α (x + r • vP) ≤ steepAux G P vP α x + r := by
  constructor
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨_, ⟨T, rfl⟩, hT_gt⟩ := exists_lt_of_lt_csSup (nonempty_steepVal G P vP α x)
      (sub_lt_self (steepAux G P vP α x) hη)
    by_cases hsr : r < T.s
    · let T' := vPShiftTriple T hsr
      have hle : steepVal G P vP α (x + r • vP) T' ≤ steepAux G P vP α (x + r • vP) :=
        le_csSup (bddAbove_steepVal G P vP α hP hfin (x + r • vP)) ⟨T', rfl⟩
      have hval : steepVal G P vP α (x + r • vP) T' = steepVal G P vP α x T + r := by
        dsimp [steepVal, T', vPShiftTriple]; ring
      linarith
    · have hrs : T.s ≤ r := not_lt.mp hsr
      let T₂ := vPModTriple hvP_norm hPvP hα T hrs
      have hle : steepVal G P vP α (x + r • vP) T₂ ≤ steepAux G P vP α (x + r • vP) :=
        le_csSup (bddAbove_steepVal G P vP α hP hfin (x + r • vP)) ⟨T₂, rfl⟩
      have hmeas_mono : (μH[1] (G ∩ T.γ '' Iic T.b)).toReal ≤
          (μH[1] (G ∩ T₂.γ '' Iic T₂.b)).toReal := by
        apply ENNReal.toReal_mono (measure_lt_top_of_admissible G hP hfin T₂).ne
        refine measure_mono (inter_subset_inter_right G ?_)
        calc
          T.γ '' Iic T.b = T₂.γ '' Iic T.b := (curveMod_image_Iic T.γ T.b vP).symm
          _ ⊆ T₂.γ '' Iic T₂.b :=
            image_mono (Iic_subset_Iic.mpr (by dsimp [T₂, vPModTriple]; linarith))
      have hval : steepVal G P vP α x T ≤ steepVal G P vP α (x + r • vP) T₂ := by
        change (μH[1] (G ∩ T.γ '' Iic T.b)).toReal - T.s ≤
          (μH[1] (G ∩ T₂.γ '' Iic T₂.b)).toReal - 0
        linarith [T.hs]
      linarith
  · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    obtain ⟨_, ⟨T₃, rfl⟩, hT₃_gt⟩ := exists_lt_of_lt_csSup
      (nonempty_steepVal G P vP α (x + r • vP))
      (sub_lt_self (steepAux G P vP α (x + r • vP)) hη)
    let T₃' : AdmissibleTriple P vP α x := {
      γ := T₃.γ, b := T₃.b, s := r + T₃.s, hs := add_nonneg hr T₃.hs
      hlip := T₃.hlip, hend := by rw [T₃.hend, add_smul, add_assoc]
      hae := T₃.hae, hcone := T₃.hcone }
    have hle : steepVal G P vP α x T₃' ≤ steepAux G P vP α x :=
      le_csSup (bddAbove_steepVal G P vP α hP hfin x) ⟨T₃', rfl⟩
    have hval : steepVal G P vP α x T₃' = steepVal G P vP α (x + r • vP) T₃ - r := by
      dsimp [steepVal, T₃']; ring
    linarith

private lemma steepAux_vP_eq_add_of_segment_subset (G : Set X) (P : StrongDual ℝ X) (vP : X)
    (α : ℝ) (hP : ‖P‖ = 1) (hvP_norm : ‖vP‖ = 1) (hPvP : P vP = 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hfin : coneCurveLengthSup G P α < ⊤)
    (x : X) {r : ℝ} (hr : 0 ≤ r) (hseg : segment ℝ x (x + r • vP) ⊆ G) :
    steepAux G P vP α (x + r • vP) = steepAux G P vP α x + r := by
  refine le_antisymm (steepAux_vP_mono_le G P vP α hP hvP_norm hPvP hα hfin x hr).2 ?_
  refine le_of_forall_pos_lt_add fun η hη ↦ ?_
  obtain ⟨_, ⟨T, rfl⟩, hT_gt⟩ := exists_lt_of_lt_csSup (nonempty_steepVal G P vP α x)
    (sub_lt_self (steepAux G P vP α x) hη)
  by_cases hsr : r < T.s
  · let T' := vPShiftTriple T hsr
    have hle : steepVal G P vP α (x + r • vP) T' ≤ steepAux G P vP α (x + r • vP) :=
      le_csSup (bddAbove_steepVal G P vP α hP hfin (x + r • vP)) ⟨T', rfl⟩
    have hval : steepVal G P vP α (x + r • vP) T' = steepVal G P vP α x T + r := by
      dsimp [steepVal, T', vPShiftTriple]; ring
    linarith
  · have hrs : T.s ≤ r := not_lt.mp hsr
    let T₂ := vPModTriple hvP_norm hPvP hα T hrs
    have hb₂_ge : T.b ≤ T₂.b := by dsimp [T₂, vPModTriple]; linarith
    have hle : steepVal G P vP α (x + r • vP) T₂ ≤ steepAux G P vP α (x + r • vP) :=
      le_csSup (bddAbove_steepVal G P vP α hP hfin (x + r • vP)) ⟨T₂, rfl⟩
    let H : Set X := {z : X | P (T.γ T.b) < P z}
    have hH_meas : MeasurableSet H := (isOpen_lt continuous_const P.continuous).measurableSet
    let A : Set X := G ∩ T₂.γ '' Iic T₂.b
    have hsplit : μH[1] (A ∩ H) + μH[1] (A \ H) = μH[1] A := measure_inter_add_sdiff A hH_meas
    have hmono : Monotone (P ∘ T₂.γ) := monotone_comp_dual_of_admissible hα.1.le T₂
    have hsdiff_eq : A \ H = G ∩ T.γ '' Iic T.b := by
      ext z
      simp only [A, H, Set.mem_sdiff, mem_inter_iff, mem_image, mem_Iic, Set.mem_ofPred_eq, not_lt]
      constructor
      · rintro ⟨⟨hzG, ⟨t, _, rfl⟩⟩, hPz⟩
        refine ⟨hzG, ?_⟩
        by_cases htb : t ≤ T.b
        · exact ⟨t, htb, (curveMod_eq_of_le vP htb).symm⟩
        · exfalso
          have hgt : T.b < t := not_le.mp htb
          have hPt : P (T₂.γ t) = P (T.γ T.b) + (t - T.b) := by
            simp [T₂, vPModTriple, curveMod, not_le.mpr hgt, map_add, map_smul, hPvP]
          linarith
      · rintro ⟨hzG, ⟨t, htb, rfl⟩⟩
        refine ⟨⟨hzG, ⟨t, htb.trans hb₂_ge, curveMod_eq_of_le vP htb⟩⟩, ?_⟩
        have hm := hmono htb
        dsimp [Function.comp_def, T₂, vPModTriple] at hm
        rwa [curveMod_eq_of_le vP htb, curveMod_eq_of_le vP le_rfl] at hm
    have hseg_sub : segment ℝ (x + T.s • vP) (x + r • vP) ⊆ G := by
      refine subset_trans ((convex_segment x (x + r • vP)).segment_subset ?_
        (right_mem_segment ℝ x (x + r • vP))) hseg
      by_cases hr0 : r = 0
      · have hs0 : T.s = 0 := le_antisymm (hrs.trans_eq hr0) T.hs
        subst hr0; rw [hs0, zero_smul, add_zero]; exact left_mem_segment ℝ x x
      · rw [segment_eq_image]
        have hr_pos : 0 < r := lt_of_le_of_ne hr (Ne.symm hr0)
        refine ⟨T.s / r, ⟨div_nonneg T.hs hr, (div_le_one hr_pos).mpr hrs⟩, ?_⟩
        dsimp
        have hmul : (T.s / r) • (r • vP) = T.s • vP := by
          rw [smul_smul, div_mul_cancel₀ _ hr_pos.ne']
        rw [sub_smul, one_smul, smul_add, hmul]; abel
    have hseg_diff_sub : segment ℝ (x + T.s • vP) (x + r • vP) \ {T.γ T.b} ⊆ A ∩ H := by
      intro z ⟨hz_seg, hz_ne⟩
      have hzG : z ∈ G := hseg_sub hz_seg
      rw [segment_eq_image] at hz_seg
      obtain ⟨θ, ⟨hθ0, hθ1⟩, hz_eq⟩ := hz_seg
      dsimp at hz_eq
      have hz_form : z = T.γ T.b + (θ * (r - T.s)) • vP := by rw [← hz_eq, T.hend]; module
      have hθr_pos : 0 < θ * (r - T.s) := by
        rcases eq_or_lt_of_le (mul_nonneg hθ0 (sub_nonneg.mpr hrs)) with hEq | hpos
        · exfalso; apply hz_ne; simp [hz_form, ← hEq]
        · exact hpos
      let t : ℝ := T.b + θ * (r - T.s)
      have ht_gt : T.b < t := lt_add_of_pos_right _ hθr_pos
      have ht_le : t ≤ T₂.b := by
        dsimp [t, T₂, vPModTriple]
        linarith [mul_le_mul_of_nonneg_right hθ1 (sub_nonneg.mpr hrs)]
      have hT₂t : T₂.γ t = z := by
        rw [hz_form]; simp [T₂, vPModTriple, curveMod, not_le.mpr ht_gt, t]
      refine ⟨⟨hzG, ⟨t, ht_le, hT₂t⟩⟩, ?_⟩
      rw [hz_form]; simp [H, map_add, map_smul, hPvP, hθr_pos]
    have := Measure.nullSingletonClass_hausdorff X one_pos
    have hmeas_seg_le : ENNReal.ofReal (r - T.s) ≤ μH[1] (A ∩ H) := by
      have hseg_meas : μH[1] (segment ℝ (x + T.s • vP) (x + r • vP)) =
          ENNReal.ofReal (r - T.s) := by
        rw [hausdorffMeasure_segment, edist_dist, dist_eq_norm,
          show (x + T.s • vP) - (x + r • vP) = (T.s - r) • vP by module,
          norm_smul, hvP_norm, mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub]
      rw [← hseg_meas]
      have hcov : segment ℝ (x + T.s • vP) (x + r • vP) ⊆
          (segment ℝ (x + T.s • vP) (x + r • vP) \ {T.γ T.b}) ∪ {T.γ T.b} := fun z hz ↦ by
        by_cases h : z = T.γ T.b
        · exact Or.inr (mem_singleton_iff.mpr h)
        · exact Or.inl ⟨hz, h⟩
      calc
        μH[1] (segment ℝ (x + T.s • vP) (x + r • vP))
            ≤ μH[1] (segment ℝ (x + T.s • vP) (x + r • vP) \ {T.γ T.b}) +
              μH[1] ({T.γ T.b} : Set X) := (measure_mono hcov).trans (measure_union_le _ _)
        _ = μH[1] (segment ℝ (x + T.s • vP) (x + r • vP) \ {T.γ T.b}) := by
          rw [measure_singleton, add_zero]
        _ ≤ μH[1] (A ∩ H) := measure_mono hseg_diff_sub
    have hA_fin : μH[1] A ≠ ⊤ := (measure_lt_top_of_admissible G hP hfin T₂).ne
    have hAH_fin : μH[1] (A ∩ H) ≠ ⊤ := ne_top_of_le_ne_top hA_fin (measure_mono inter_subset_left)
    have hAsdiff_fin : μH[1] (A \ H) ≠ ⊤ := ne_top_of_le_ne_top hA_fin (measure_mono sdiff_subset)
    have htoReal_add : (μH[1] A).toReal =
        (μH[1] (A ∩ H)).toReal + (μH[1] (G ∩ T.γ '' Iic T.b)).toReal := by
      rw [← hsdiff_eq, ← hsplit, ENNReal.toReal_add hAH_fin hAsdiff_fin]
    have htoReal_AH : r - T.s ≤ (μH[1] (A ∩ H)).toReal := by
      simpa [ENNReal.toReal_ofReal (sub_nonneg.mpr hrs)] using
        ENNReal.toReal_mono hAH_fin hmeas_seg_le
    have hval_T₂ : steepVal G P vP α x T + r ≤ steepVal G P vP α (x + r • vP) T₂ := by
      dsimp [steepVal, T₂, vPModTriple]
      change (μH[1] (G ∩ T.γ '' Iic T.b)).toReal - T.s + r ≤ (μH[1] A).toReal - 0
      linarith
    linarith

private lemma exists_steep_unit_norm (G : Set X) (P : StrongDual ℝ X) (vP : X) (α : ℝ)
    (hP : ‖P‖ = 1) (hvP_norm : ‖vP‖ = 1) (hPvP : P vP = 1)
    (hα : α ∈ Ioo (0 : ℝ) 1) (hfin : coneCurveLengthSup G P α < ⊤) :
    ∃ g : X → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ (coneCurveLengthSup G P α).toReal) ∧
      (∀ x y, P y = 0 → |g (x + y) - g x| ≤ (α / (1 - α)) * ‖y‖) ∧
      (∀ x w, ∃ l ∈ Icc (0 : ℝ) 1,
        |g (x + w) - (g x + l * P w)| ≤ (2 * α / (1 - α)) * ‖w‖ ∧
        (segment ℝ x (x + P w • vP) ⊆ G → l = 1)) ∧
      LipschitzWith ⟨1 + 2 * α / (1 - α), by
        have h1 : 0 < 1 - α := sub_pos.mpr hα.2
        have h2 : 0 ≤ 2 * α / (1 - α) := div_nonneg (by linarith [hα.1]) h1.le
        linarith⟩ g := by
  let g := steepAux G P vP α
  have hvP_seg : ∀ x (t : ℝ), segment ℝ x (x + t • vP) ⊆ G → g (x + t • vP) - g x = t := by
    intro x t hseg
    by_cases ht : 0 ≤ t
    · linarith [steepAux_vP_eq_add_of_segment_subset G P vP α hP hvP_norm hPvP hα hfin x ht hseg]
    · have hseg' : segment ℝ (x + t • vP) ((x + t • vP) + (-t) • vP) ⊆ G := by
        rw [show (x + t • vP) + (-t) • vP = x by module, segment_symm]; exact hseg
      have h := steepAux_vP_eq_add_of_segment_subset G P vP α hP hvP_norm hPvP hα hfin
        (x + t • vP) (by linarith : 0 ≤ -t) hseg'
      rw [show (x + t • vP) + (-t) • vP = x by module] at h; linarith
  have hdecay : ∀ x w, ∃ l ∈ Icc (0 : ℝ) 1,
      |g (x + w) - (g x + l * P w)| ≤ (2 * α / (1 - α)) * ‖w‖ ∧
      (segment ℝ x (x + P w • vP) ⊆ G → l = 1) := by
    intro x w
    let y : X := w - P w • vP
    have hy_ker : P y = 0 := by simp [y, hPvP]
    have hy_norm : ‖y‖ ≤ 2 * ‖w‖ := by
      calc
        ‖w - P w • vP‖ ≤ ‖w‖ + ‖P w • vP‖ := norm_sub_le _ _
        _ = ‖w‖ + |P w| := by rw [norm_smul, hvP_norm, mul_one, Real.norm_eq_abs]
        _ ≤ ‖w‖ + ‖P‖ * ‖w‖ := by gcongr; exact P.le_opNorm w
        _ = 2 * ‖w‖ := by rw [hP]; ring
    have h1mα : 0 < 1 - α := sub_pos.mpr hα.2
    by_cases hPw : P w = 0
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_, fun _ ↦ rfl⟩
      rw [hPw, mul_zero, add_zero]
      exact (steepAux_ker_lip G P vP α hP hvP_norm hPvP hα hfin x w hPw).trans
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (by linarith [hα.1]) h1mα.le) (norm_nonneg w))
    · let l : ℝ := (g (x + P w • vP) - g x) / P w
      have hl_mem : l ∈ Icc (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne hPw with hneg | hpos
        · have hmono := steepAux_vP_mono_le G P vP α hP hvP_norm hPvP hα hfin
            (x + P w • vP) (by linarith : 0 ≤ -P w)
          rw [show (x + P w • vP) + (-P w) • vP = x by module] at hmono
          exact ⟨div_nonneg_of_nonpos (by linarith [hmono.1]) hneg.le,
            (div_le_iff_of_neg hneg).mpr (by linarith [hmono.2])⟩
        · have hmono := steepAux_vP_mono_le G P vP α hP hvP_norm hPvP hα hfin x hpos.le
          exact ⟨div_nonneg (by linarith [hmono.1]) hpos.le,
            (div_le_iff₀ hpos).mpr (by linarith [hmono.2])⟩
      refine ⟨l, hl_mem, ?_, fun hseg ↦ by dsimp [l]; rw [hvP_seg x (P w) hseg, div_self hPw]⟩
      have hl_mul : g x + l * P w = g (x + P w • vP) := by
        dsimp [l]; rw [div_mul_cancel₀ _ hPw]; ring
      rw [hl_mul, show x + w = (x + P w • vP) + y by dsimp [y]; abel]
      exact (steepAux_ker_lip G P vP α hP hvP_norm hPvP hα hfin _ y hy_ker).trans
        ((mul_le_mul_of_nonneg_left hy_norm (div_nonneg hα.1.le h1mα.le)).trans_eq (by ring))
  refine ⟨g, fun x ↦ ⟨steepAux_nonneg G P vP α hP hfin x, steepAux_le G P vP α hP hfin x⟩,
    steepAux_ker_lip G P vP α hP hvP_norm hPvP hα hfin, hdecay, ?_⟩
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  let w := x₁ - x₂
  obtain ⟨l, hl_mem, hl_est, _⟩ := hdecay x₂ w
  have hlPw : |l * P w| ≤ ‖w‖ := by
    rw [abs_mul, abs_of_nonneg hl_mem.1]
    calc
      l * |P w| ≤ 1 * |P w| := mul_le_mul_of_nonneg_right hl_mem.2 (abs_nonneg _)
      _ ≤ ‖P‖ * ‖w‖ := by rw [one_mul, ← Real.norm_eq_abs]; exact P.le_opNorm w
      _ = ‖w‖ := by rw [hP, one_mul]
  rw [Real.dist_eq, show x₁ = x₂ + w by dsimp [w]; abel,
    show dist (x₂ + w) x₂ = ‖w‖ by simp [dist_eq_norm]]
  calc
    |g (x₂ + w) - g x₂|
        = |(g (x₂ + w) - (g x₂ + l * P w)) + l * P w| := by ring_nf
    _ ≤ |g (x₂ + w) - (g x₂ + l * P w)| + |l * P w| := abs_add_le _ _
    _ ≤ (2 * α / (1 - α)) * ‖w‖ + ‖w‖ := add_le_add hl_est hlPw
    _ = (1 + 2 * α / (1 - α)) * ‖w‖ := by ring

/-- Given a subset `G` of a real normed Borel space `X`, a norm-attaining functional
`P : StrongDual ℝ X` with unit norming vector `vP` (`‖vP‖ = 1` and `P vP = ‖P‖`), and
`α ∈ (0, 1)` with `coneCurveLengthSup G P α < ⊤`, there exists a bounded Lipschitz function
`g : X → ℝ` with small slope along `ker P`, controlled directional increment along `P`, and exact
unit slope along segments in the direction `vP` contained in `G`. -/
theorem exists_one_direction_steep_function (G : Set X) (P : StrongDual ℝ X) (vP : X)
    (hvP_norm : ‖vP‖ = 1) (hPvP : P vP = ‖P‖) {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (hfin : coneCurveLengthSup G P α < ⊤) :
    ∃ g : X → ℝ,
      (∀ x, 0 ≤ g x ∧ g x ≤ ‖P‖ * (coneCurveLengthSup G P α).toReal) ∧
      (∀ x y, P y = 0 → |g (x + y) - g x| ≤ (α * ‖P‖ / (1 - α)) * ‖y‖) ∧
      (∀ x w, ∃ l ∈ Icc (0 : ℝ) 1,
        |g (x + w) - (g x + l * P w)| ≤ (2 * α * ‖P‖ / (1 - α)) * ‖w‖ ∧
        ((P = 0 ∨ (P ≠ 0 ∧ segment ℝ x (x + (P w / ‖P‖) • vP) ⊆ G)) → l = 1)) ∧
      LipschitzWith ⟨(1 + 2 * α / (1 - α)) * ‖P‖, by
        have h1 : 0 < 1 - α := sub_pos.mpr hα.2
        have h2 : 0 ≤ 2 * α / (1 - α) := div_nonneg (by linarith [hα.1]) h1.le
        exact mul_nonneg (by linarith) (norm_nonneg P)⟩ g := by
  by_cases hP0 : P = 0
  · refine ⟨fun _ ↦ 0, fun _ ↦ by simp [hP0], fun _ _ _ ↦ by simp [hP0],
      fun _ _ ↦ ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [hP0], fun _ ↦ rfl⟩, ?_⟩
    refine LipschitzWith.of_dist_le_mul fun _ _ ↦ ?_
    simp only [dist_self]; exact mul_nonneg (NNReal.coe_nonneg _) dist_nonneg
  · have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
    let Q : StrongDual ℝ X := ‖P‖⁻¹ • P
    have hQ_norm : ‖Q‖ = 1 := by
      dsimp [Q]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hP_pos, inv_mul_cancel₀ hP_pos.ne']
    have hQvP : Q vP = 1 := by
      dsimp [Q]; rw [smul_apply, smul_eq_mul, hPvP, inv_mul_cancel₀ hP_pos.ne']
    have hcone_eq : coneCurveLengthSup G Q α = coneCurveLengthSup G P α := by
      unfold coneCurveLengthSup
      congr 1; funext γ; congr 1; funext _
      have hiff : (∀ t : ℝ, DifferentiableAt ℝ γ t → α * ‖deriv γ t‖ * ‖Q‖ ≤ Q (deriv γ t)) ↔
          (∀ t : ℝ, DifferentiableAt ℝ γ t → α * ‖deriv γ t‖ * ‖P‖ ≤ P (deriv γ t)) := by
        refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
        rw [hQ_norm, mul_one]; dsimp [Q]; rw [smul_apply, smul_eq_mul]
        constructor
        · intro h
          have h' := mul_le_mul_of_nonneg_left h hP_pos.le
          have h1 : ‖P‖ * (‖P‖⁻¹ * P (deriv γ t)) = P (deriv γ t) := by
            rw [← mul_assoc, mul_inv_cancel₀ hP_pos.ne', one_mul]
          linarith
        · intro h
          have h' := mul_le_mul_of_nonneg_left h (inv_pos.mpr hP_pos).le
          have hP_ne : ‖P‖ ≠ 0 := hP_pos.ne'
          have h1 : ‖P‖⁻¹ * (α * ‖deriv γ t‖ * ‖P‖) = α * ‖deriv γ t‖ := by field_simp
          linarith
      rw [propext hiff]
    obtain ⟨g₀, hg₀_bounds, hg₀_ker, hg₀_decay, hg₀_lip⟩ :=
      exists_steep_unit_norm G Q vP α hQ_norm hvP_norm hQvP hα (hcone_eq.symm ▸ hfin)
    refine ⟨fun x ↦ ‖P‖ * g₀ x, ?_, ?_, ?_, ?_⟩
    · intro x
      obtain ⟨h0, hle⟩ := hg₀_bounds x
      rw [hcone_eq] at hle
      exact ⟨mul_nonneg hP_pos.le h0, mul_le_mul_of_nonneg_left hle hP_pos.le⟩
    · intro x y hy
      have h := hg₀_ker x y (by simp [Q, hy])
      calc
        |‖P‖ * g₀ (x + y) - ‖P‖ * g₀ x| = ‖P‖ * |g₀ (x + y) - g₀ x| := by
          rw [← mul_sub, abs_mul, abs_of_pos hP_pos]
        _ ≤ ‖P‖ * ((α / (1 - α)) * ‖y‖) := mul_le_mul_of_nonneg_left h hP_pos.le
        _ = (α * ‖P‖ / (1 - α)) * ‖y‖ := by ring
    · intro x w
      obtain ⟨l, hl_mem, hl_est, hl_one⟩ := hg₀_decay x w
      refine ⟨l, hl_mem, ?_, ?_⟩
      · have hP_ne : ‖P‖ ≠ 0 := hP_pos.ne'
        have hQw : ‖P‖ * (l * Q w) = l * P w := by
          dsimp [Q]; rw [smul_apply, smul_eq_mul]; field_simp
        calc
          |‖P‖ * g₀ (x + w) - (‖P‖ * g₀ x + l * P w)|
              = ‖P‖ * |g₀ (x + w) - (g₀ x + l * Q w)| := by
            rw [show ‖P‖ * g₀ (x + w) - (‖P‖ * g₀ x + l * P w) =
                ‖P‖ * (g₀ (x + w) - (g₀ x + l * Q w)) by linarith,
              abs_mul, abs_of_pos hP_pos]
          _ ≤ ‖P‖ * ((2 * α / (1 - α)) * ‖w‖) := mul_le_mul_of_nonneg_left hl_est hP_pos.le
          _ = (2 * α * ‖P‖ / (1 - α)) * ‖w‖ := by ring
      · rintro (hP_eq0 | ⟨_, hseg⟩)
        · exact (hP0 hP_eq0).elim
        · apply hl_one
          rwa [show Q w = P w / ‖P‖ by dsimp [Q]; rw [smul_apply, smul_eq_mul, div_eq_inv_mul]]
    · refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
      have h := hg₀_lip.dist_le_mul x₁ x₂
      rw [Real.dist_eq] at h ⊢
      calc
        |‖P‖ * g₀ x₁ - ‖P‖ * g₀ x₂| = ‖P‖ * |g₀ x₁ - g₀ x₂| := by
          rw [← mul_sub, abs_mul, abs_of_pos hP_pos]
        _ ≤ ‖P‖ * ((1 + 2 * α / (1 - α)) * dist x₁ x₂) :=
          mul_le_mul_of_nonneg_left h hP_pos.le
        _ = ((1 + 2 * α / (1 - α)) * ‖P‖) * dist x₁ x₂ := by ring

end SteepFunction

end Papers.arxiv_2504_04117
