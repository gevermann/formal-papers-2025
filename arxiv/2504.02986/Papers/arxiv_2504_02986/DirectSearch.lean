module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sébastien Le Digabel, Antoine
   Lesage-Landry, Ludovic Salomon, Christophe Tribes, "Efficient search strategies for
   constrained multiobjective blackbox optimization", arXiv:2504.02986 (v1),
   https://arxiv.org/abs/2504.02986v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Multiobjective.Hypervolume
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2504_02986.Optimality

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# DMulti-MADS Direct Search and Progressive Barrier Constrained Dominance

This module formalizes under standard Lean axioms the algorithmic foundations of the DMulti-MADS
constrained multiobjective direct search method (Section 4 of Le Digabel, Lesage-Landry, Salomon,
and Tribes, `arXiv:2504.02986v1`), including positive spanning direction matrices, MADS mesh and
poll geometry, progressive-barrier constraint violation, constrained dominance, and incumbent
frame-center selection.

## Main declarations

- **MADS mesh and poll geometry**: `linfNorm`, `linfClosedBall`, `IsPositiveSpanningSet`,
  `madsDirectionCol`, `madsMeshDirections`, `canonicalSignedBasisMatrix`,
  `isPositiveSpanningSet_canonicalSignedBasis`, `madsMesh`, `madsMeshSize`,
  `tendsto_madsMeshSize_nhds_zero_iff`, `madsPollSet`,
  `madsPollSet_subset_madsMesh_inter_linfClosedBall`.
- **Progressive barrier dominance and incumbents**: `erealPosPartSq`,
  `constraintViolation`, `constraintViolation_eq_zero_iff`, `DominatesFeasible`,
  `DominatesInfeasible`, `ConstrainedDominates`, `feasibleIncumbents`, `infeasibleNondominated`,
  `infeasibleIncumbents`, `maxFrameSize`, `eligibleIncumbents`, `eligibleIncumbents_nonempty`,
  `constrainedMadsIteration_witness`.

## Source correspondence

- Section 4 (`main.tex:288–371`, Definition 4.1, Algorithm 1):
  `linfNorm`, `IsPositiveSpanningSet`, `madsDirectionCol`, `canonicalSignedBasisMatrix`,
  `madsMesh`, `madsMeshSize`, `madsPollSet`, `constraintViolation`, `ConstrainedDominates`,
  `feasibleIncumbents`, `infeasibleIncumbents`, `eligibleIncumbents`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_02986

/-! ### Infinity norm and closed `ℓ_∞` balls on `EuclideanSpace ℝ (Fin n)` -/

section LinfNorm

variable {n : ℕ}

/-- The `ℓ_∞` (supremum) norm on `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def linfNorm (x : EuclideanSpace ℝ (Fin n)) : ℝ := ‖WithLp.ofLp x‖

/-- Definitional unfolding of `linfNorm`. -/
theorem linfNorm_def (x : EuclideanSpace ℝ (Fin n)) : linfNorm x = ‖WithLp.ofLp x‖ := rfl

/-- The `ℓ_∞` norm of zero is `0`. -/
@[simp, grind =]
theorem linfNorm_zero : linfNorm (0 : EuclideanSpace ℝ (Fin n)) = 0 := norm_zero

/-- Nonnegativity of `linfNorm`. -/
theorem linfNorm_nonneg (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ linfNorm x :=
  norm_nonneg (WithLp.ofLp x)

/-- `linfNorm x = 0` if and only if `x = 0`. -/
@[simp, grind =]
theorem linfNorm_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} : linfNorm x = 0 ↔ x = 0 := by
  rw [linfNorm_def, norm_eq_zero, WithLp.ofLp_eq_zero]

/-- Negation invariance of `linfNorm`. -/
@[simp, grind =]
theorem linfNorm_neg (x : EuclideanSpace ℝ (Fin n)) : linfNorm (-x) = linfNorm x :=
  norm_neg (WithLp.ofLp x)

/-- Homogeneous scaling of `linfNorm` under scalar multiplication. -/
@[simp, grind =]
theorem linfNorm_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm (c • x) = |c| * linfNorm x := by
  rw [linfNorm_def, WithLp.ofLp_smul, norm_smul, Real.norm_eq_abs, linfNorm_def]

/-- Triangle inequality for `linfNorm`. -/
theorem linfNorm_triangle (x y : EuclideanSpace ℝ (Fin n)) :
    linfNorm (x + y) ≤ linfNorm x + linfNorm y := norm_add_le (WithLp.ofLp x) (WithLp.ofLp y)

/-- Finite-sum triangle inequality for `linfNorm`. -/
theorem linfNorm_sum_le {ι : Type*} (s : Finset ι) (v : ι → EuclideanSpace ℝ (Fin n)) :
    linfNorm (∑ i ∈ s, v i) ≤ ∑ i ∈ s, linfNorm (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (linfNorm_triangle _ _).trans (add_le_add_right ih _)

/-- Coordinate magnitude bound `|WithLp.ofLp x i| ≤ linfNorm x`. -/
theorem abs_apply_le_linfNorm (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |WithLp.ofLp x i| ≤ linfNorm x := by
  rw [← Real.norm_eq_abs, linfNorm_def]; exact norm_le_pi_norm (WithLp.ofLp x) i

/-- In positive dimension `[NeZero n]`, `linfNorm x` equals `max_i |x_i|`. -/
theorem linfNorm_eq_sup' [NeZero n] (x : EuclideanSpace ℝ (Fin n)) :
    linfNorm x = Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |WithLp.ofLp x i|) := by
  have hsup : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |WithLp.ofLp x i|) :=
    (abs_nonneg _).trans (Finset.le_sup' (fun i ↦ |WithLp.ofLp x i|) (Finset.mem_univ (0 : Fin n)))
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun i _ ↦ abs_apply_le_linfNorm x i)
  rw [linfNorm_def, pi_norm_le_iff_of_nonneg hsup]
  exact fun i ↦ (Real.norm_eq_abs _).trans_le
    (Finset.le_sup' (fun j ↦ |WithLp.ofLp x j|) (Finset.mem_univ i))

/-- The closed `ℓ_∞` ball `{x | linfNorm (x - center) ≤ radius}` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def linfClosedBall (center : EuclideanSpace ℝ (Fin n)) (radius : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) := {x | linfNorm (x - center) ≤ radius}

/-- Definitional unfolding of `linfClosedBall`. -/
theorem linfClosedBall_def (center : EuclideanSpace ℝ (Fin n)) (radius : ℝ) :
    linfClosedBall center radius = {x | linfNorm (x - center) ≤ radius} := rfl

/-- Membership in `linfClosedBall center radius`. -/
@[simp, grind =]
theorem mem_linfClosedBall_iff {center x : EuclideanSpace ℝ (Fin n)} {radius : ℝ} :
    x ∈ linfClosedBall center radius ↔ linfNorm (x - center) ≤ radius := Iff.rfl

end LinfNorm

/-! ### Positive spanning sets, matrix-generated MADS directions, and `[-I_n  I_n]` -/

section PositiveSpanningAndMesh

variable {n nD : ℕ}

/-- A subset `D ⊆ EuclideanSpace ℝ (Fin n)` is a positive spanning set if every vector lies in the
`NNReal`-submodule (convex cone) spanned by `D`. -/
@[expose, nolint defsWithUnderscore]
def IsPositiveSpanningSet (D : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ v : EuclideanSpace ℝ (Fin n), v ∈ Submodule.span NNReal D

/-- Definitional unfolding of `IsPositiveSpanningSet`. -/
theorem isPositiveSpanningSet_def (D : Set (EuclideanSpace ℝ (Fin n))) :
    IsPositiveSpanningSet D = ∀ v : EuclideanSpace ℝ (Fin n), v ∈ Submodule.span NNReal D := rfl

/-- Characterization of `IsPositiveSpanningSet` via universal `NNReal`-span membership. -/
@[simp, grind =]
theorem isPositiveSpanningSet_iff {D : Set (EuclideanSpace ℝ (Fin n))} :
    IsPositiveSpanningSet D ↔ ∀ v : EuclideanSpace ℝ (Fin n), v ∈ Submodule.span NNReal D := Iff.rfl

/-- Linear descent detection: a linear functional nonnegative on a positive spanning set is `0`. -/
theorem linear_eq_zero_of_nonneg_on_positiveSpanningSet {D : Set (EuclideanSpace ℝ (Fin n))}
    (hD : IsPositiveSpanningSet D) (φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ) (hφ : ∀ d ∈ D, 0 ≤ φ d) :
    φ = 0 := by
  have hnn : ∀ v : EuclideanSpace ℝ (Fin n), 0 ≤ φ v := fun v ↦
    Submodule.span_induction (fun d hd ↦ hφ d hd) (by simp)
      (fun _ _ _ _ hx hy ↦ by rw [map_add]; exact add_nonneg hx hy)
      (fun (c : NNReal) _ _ hx ↦ by
        rw [NNReal.smul_def, map_smul, smul_eq_mul]; exact mul_nonneg c.coe_nonneg hx) (hD v)
  ext v
  exact le_antisymm (by have h := hnn (-v); rwa [map_neg, Left.nonneg_neg_iff] at h) (hnn v)

/-- Nonnegative-weight sum characterization of `IsPositiveSpanningSet` for `Set.range D`. -/
theorem isPositiveSpanningSet_range_iff {D : Fin nD → EuclideanSpace ℝ (Fin n)} :
    IsPositiveSpanningSet (Set.range D) ↔
      ∀ v : EuclideanSpace ℝ (Fin n), ∃ w : Fin nD → ℝ, (∀ j, 0 ≤ w j) ∧ v = ∑ j, w j • D j := by
  constructor
  · intro hD v
    refine Submodule.span_induction ?_ ⟨0, fun _ ↦ le_rfl, by simp⟩ ?_ ?_ (hD v)
    · rintro _ ⟨j₀, rfl⟩
      classical
      refine ⟨Pi.single j₀ 1, fun j ↦ ?_, by simp⟩
      by_cases hj : j = j₀ <;> simp [hj]
    · rintro _ _ _ _ ⟨wx, hwx, rfl⟩ ⟨wy, hwy, rfl⟩
      exact ⟨wx + wy, fun j ↦ add_nonneg (hwx j) (hwy j), by
        simp [add_smul, Finset.sum_add_distrib]⟩
    · rintro (c : NNReal) _ _ ⟨wx, hwx, rfl⟩
      refine ⟨fun j ↦ (c : ℝ) * wx j, fun j ↦ mul_nonneg c.coe_nonneg (hwx j), ?_⟩
      rw [NNReal.smul_def, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul]
  · intro h v
    obtain ⟨w, hw, rfl⟩ := h v
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    let c : NNReal := ⟨w j, hw j⟩
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨j, rfl⟩)

/-- The `j`-th column of the MADS direction matrix `D = G Z` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose, nolint defsWithUnderscore]
def madsDirectionCol (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin nD) ℤ)
    (j : Fin nD) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i ↦ (G * Z.map (Int.cast : ℤ → ℝ)) i j

/-- Definitional unfolding of `madsDirectionCol`. -/
theorem madsDirectionCol_def (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin nD) ℤ)
    (j : Fin nD) :
    madsDirectionCol G Z j = WithLp.toLp 2 fun i ↦ (G * Z.map (Int.cast : ℤ → ℝ)) i j := rfl

/-- Coordinate evaluation of `madsDirectionCol`. -/
@[simp, grind =]
theorem ofLp_madsDirectionCol (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin nD) ℤ)
    (j : Fin nD) (i : Fin n) :
    WithLp.ofLp (madsDirectionCol G Z j) i = (G * Z.map (Int.cast : ℤ → ℝ)) i j := rfl

/-- Nonnegative integer linear combination `(G Z) z` of MADS matrix columns. -/
@[expose, nolint defsWithUnderscore]
def madsMeshDirections (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin nD) ℤ)
    (z : Fin nD → ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 ((G * Z.map (Int.cast : ℤ → ℝ)).mulVec fun j ↦ (z j : ℝ))

/-- Definitional unfolding of `madsMeshDirections`. -/
theorem madsMeshDirections_def (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin nD) ℤ)
    (z : Fin nD → ℕ) :
    madsMeshDirections G Z z =
      WithLp.toLp 2 ((G * Z.map (Int.cast : ℤ → ℝ)).mulVec fun j ↦ (z j : ℝ)) := rfl

/-- Column-sum decomposition of `madsMeshDirections`. -/
theorem madsMeshDirections_eq_sum (G : Matrix (Fin n) (Fin n) ℝ) (Z : Matrix (Fin n) (Fin nD) ℤ)
    (z : Fin nD → ℕ) :
    madsMeshDirections G Z z = ∑ j, (z j : ℝ) • madsDirectionCol G Z j := by
  ext i
  simp only [madsMeshDirections_def, Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply,
    WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ofLp_madsDirectionCol]
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Nonsingular linear invariance of MADS positive spanning matrices under `IsUnit G.det`. -/
theorem isPositiveSpanningSet_madsDirectionCol_of_isUnit_det {G : Matrix (Fin n) (Fin n) ℝ}
    (hG : IsUnit G.det) {Z : Matrix (Fin n) (Fin nD) ℤ}
    (hZ : IsPositiveSpanningSet (Set.range (madsDirectionCol 1 Z))) :
    IsPositiveSpanningSet (Set.range (madsDirectionCol G Z)) := by
  rw [isPositiveSpanningSet_range_iff] at hZ ⊢
  intro v
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (G⁻¹.mulVec (WithLp.ofLp v))
  obtain ⟨w, hw, hu⟩ := hZ u
  refine ⟨w, hw, ?_⟩
  have hv : G.mulVec (WithLp.ofLp u) = WithLp.ofLp v := by
    change G.mulVec (G⁻¹.mulVec (WithLp.ofLp v)) = WithLp.ofLp v
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hG, Matrix.one_mulVec]
  ext i; rw [← hv, hu]
  simp only [Matrix.mulVec, dotProduct, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
    Pi.smul_apply, smul_eq_mul, ofLp_madsDirectionCol]
  simp_rw [Matrix.one_mul]
  simp only [Matrix.mul_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The canonical maximal positive basis integer matrix `[-I_n  I_n]` of size `n × (2 * n)`. -/
@[expose, nolint defsWithUnderscore]
def canonicalSignedBasisMatrix (n : ℕ) : Matrix (Fin n) (Fin (2 * n)) ℤ :=
  fun i j ↦ if j.1 < n then (if i.1 = j.1 then -1 else 0) else (if i.1 + n = j.1 then 1 else 0)

/-- Definitional unfolding of `canonicalSignedBasisMatrix`. -/
theorem canonicalSignedBasisMatrix_def (n : ℕ) :
    canonicalSignedBasisMatrix n = fun i j ↦
      if j.1 < n then (if i.1 = j.1 then -1 else 0) else (if i.1 + n = j.1 then 1 else 0) := rfl

private lemma ofLp_madsDirectionCol_canonicalSignedBasis (j : Fin (2 * n)) (i : Fin n) :
    WithLp.ofLp (madsDirectionCol 1 (canonicalSignedBasisMatrix n) j) i =
      if j.1 < n then (if i.1 = j.1 then -1 else 0) else (if i.1 + n = j.1 then 1 else 0) := by
  rw [ofLp_madsDirectionCol, Matrix.one_mul, Matrix.map_apply, canonicalSignedBasisMatrix_def]
  dsimp only
  by_cases hj : j.1 < n <;> [rw [ite_eq_left hj, ite_eq_left hj];
    rw [ite_eq_right hj, ite_eq_right hj]]
  · by_cases hi : i.1 = j.1 <;>
      [rw [ite_eq_left hi, ite_eq_left hi]; rw [ite_eq_right hi, ite_eq_right hi]] <;> simp
  · by_cases hi : i.1 + n = j.1 <;>
      [rw [ite_eq_left hi, ite_eq_left hi]; rw [ite_eq_right hi, ite_eq_right hi]] <;> simp

/-- Left-block column identity `(canonicalSignedBasisMatrix n)_*k = -e_k`. -/
theorem madsDirectionCol_canonicalSignedBasis_left (k : Fin n) :
    madsDirectionCol 1 (canonicalSignedBasisMatrix n) ⟨k.1, by omega⟩ =
      -EuclideanSpace.single k (1 : ℝ) := by
  ext i
  rw [ofLp_madsDirectionCol_canonicalSignedBasis, WithLp.ofLp_neg, Pi.neg_apply,
    PiLp.ofLp_single, Pi.single_apply, ite_eq_left k.2]
  by_cases hik : i = k
  · subst hik; simp
  · rw [ite_eq_right (fun h : i.1 = k.1 ↦ hik (Fin.ext h)), ite_eq_right hik, neg_zero]

/-- Right-block column identity `(canonicalSignedBasisMatrix n)_{*, k + n} = +e_k`. -/
theorem madsDirectionCol_canonicalSignedBasis_right (k : Fin n) :
    madsDirectionCol 1 (canonicalSignedBasisMatrix n) ⟨k.1 + n, by omega⟩ =
      EuclideanSpace.single k (1 : ℝ) := by
  ext i
  have hnotlt : ¬ (k.1 + n < n) := by omega
  rw [ofLp_madsDirectionCol_canonicalSignedBasis, PiLp.ofLp_single, Pi.single_apply]
  change (if k.1 + n < n then _ else _) = _
  rw [ite_eq_right hnotlt]
  by_cases hik : i = k
  · subst hik; simp
  · rw [ite_eq_right (fun h : i.1 + n = k.1 + n ↦ hik (Fin.ext (by omega))), ite_eq_right hik]

private lemma canonicalSignedBasis_sum_apply (a : Fin (2 * n) → ℝ) (i : Fin n) :
    WithLp.ofLp (∑ j, a j • madsDirectionCol 1 (canonicalSignedBasisMatrix n) j) i =
      a ⟨i.1 + n, by omega⟩ - a ⟨i.1, by omega⟩ := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  let jNeg : Fin (2 * n) := ⟨i.1, by omega⟩
  let jPos : Fin (2 * n) := ⟨i.1 + n, by omega⟩
  have hdisj : jNeg ≠ jPos := fun h ↦ by
    have := congrArg Fin.val h; simp [jNeg, jPos] at this; omega
  classical
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ jNeg),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hdisj.symm, Finset.mem_univ jPos⟩)]
  have hrem : ∑ j ∈ (Finset.univ.erase jNeg).erase jPos,
      WithLp.ofLp (a j • madsDirectionCol 1 (canonicalSignedBasisMatrix n) j) i = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjPos : j ≠ jPos := (Finset.mem_erase.mp hj).1
    have hjNeg : j ≠ jNeg := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, ofLp_madsDirectionCol_canonicalSignedBasis]
    split_ifs with hlt h1 h2
    · exact absurd (Fin.ext h1.symm) hjNeg
    · simp
    · exact absurd (Fin.ext h2.symm) hjPos
    · simp
  rw [hrem, add_zero]
  simp only [jNeg, jPos, madsDirectionCol_canonicalSignedBasis_left,
    madsDirectionCol_canonicalSignedBasis_right, WithLp.ofLp_smul, WithLp.ofLp_neg,
    Pi.smul_apply, Pi.neg_apply, PiLp.ofLp_single, Pi.single_eq_same, smul_eq_mul]
  ring

/-- The set of columns of `[-I_n  I_n]` is finite. -/
theorem finite_range_canonicalSignedBasis (n : ℕ) :
    (Set.range (madsDirectionCol 1 (canonicalSignedBasisMatrix n))).Finite := Set.finite_range _

/-- Every column of `[-I_n  I_n]` has `ℓ_∞` norm `1`. -/
@[simp]
theorem linfNorm_madsDirectionCol_canonicalSignedBasis (j : Fin (2 * n)) :
    linfNorm (madsDirectionCol 1 (canonicalSignedBasisMatrix n) j) = 1 := by
  have hn : NeZero n := ⟨by have := j.2; omega⟩
  have hsingle : ∀ k : Fin n, linfNorm (EuclideanSpace.single k (1 : ℝ)) = 1 := fun k ↦ by
    rw [linfNorm_eq_sup']
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
    · rw [PiLp.ofLp_single, Pi.single_apply]; split_ifs <;> norm_num
    · have hle := Finset.le_sup' (fun i ↦ |WithLp.ofLp (EuclideanSpace.single k (1 : ℝ)) i|)
        (Finset.mem_univ k)
      rwa [PiLp.ofLp_single, Pi.single_eq_same, abs_one] at hle
  by_cases hj : j.1 < n
  · have hjeq : j = ⟨j.1, by omega⟩ := Fin.ext rfl
    rw [hjeq, madsDirectionCol_canonicalSignedBasis_left ⟨j.1, hj⟩, linfNorm_neg, hsingle]
  · let k : Fin n := ⟨j.1 - n, by omega⟩
    have hjeq : j = ⟨k.1 + n, by omega⟩ := Fin.ext (by simp [k]; omega)
    rw [hjeq, madsDirectionCol_canonicalSignedBasis_right k, hsingle]

/-- The columns of `[-I_n  I_n]` form a positive spanning set in `EuclideanSpace ℝ (Fin n)`. -/
theorem isPositiveSpanningSet_canonicalSignedBasis (n : ℕ) :
    IsPositiveSpanningSet (Set.range (madsDirectionCol 1 (canonicalSignedBasisMatrix n))) := by
  rw [isPositiveSpanningSet_range_iff]
  intro v
  refine ⟨fun j ↦ if hj : j.1 < n then max 0 (-WithLp.ofLp v ⟨j.1, hj⟩)
    else max 0 (WithLp.ofLp v ⟨j.1 - n, by omega⟩),
    fun j ↦ by dsimp only; split_ifs <;> exact le_max_left 0 _, ?_⟩
  ext i; rw [canonicalSignedBasis_sum_apply]
  have hpos : ¬ (i.1 + n < n) := by omega
  have hidx : (⟨i.1 + n - n, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel i.1 n)
  dsimp only; rw [dite_eq_right hpos, dite_eq_left i.2, hidx]
  rcases le_or_gt 0 (WithLp.ofLp v i) with hv | hv
  · rw [max_eq_right hv, max_eq_left (by linarith)]; ring
  · rw [max_eq_left hv.le, max_eq_right (by linarith)]; ring

/-- The MADS discrete mesh `M^k = ⋃_{x ∈ V} {x + δ ∑_j z_j D_j : z ∈ ℕ^{n_D}}`. -/
@[expose, nolint defsWithUnderscore]
def madsMesh (V : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (D : Fin nD → EuclideanSpace ℝ (Fin n)) : Set (EuclideanSpace ℝ (Fin n)) :=
  ⋃ x ∈ V, {y | ∃ z : Fin nD → ℕ, y = x + δ • ∑ j, (z j : ℝ) • D j}

/-- Definitional unfolding of `madsMesh`. -/
theorem madsMesh_def (V : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (D : Fin nD → EuclideanSpace ℝ (Fin n)) :
    madsMesh V δ D = ⋃ x ∈ V, {y | ∃ z : Fin nD → ℕ, y = x + δ • ∑ j, (z j : ℝ) • D j} := rfl

/-- Membership characterization for `madsMesh`. -/
@[simp, grind =]
theorem mem_madsMesh_iff {V : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    {D : Fin nD → EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ madsMesh V δ D ↔ ∃ x ∈ V, ∃ z : Fin nD → ℕ, y = x + δ • ∑ j, (z j : ℝ) • D j := by
  simp only [madsMesh_def, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]

/-- Matrix-form characterization of `madsMesh` for `D = madsDirectionCol G Z`. -/
theorem mem_madsMesh_madsDirectionCol_iff {V : Set (EuclideanSpace ℝ (Fin n))} {δ : ℝ}
    {G : Matrix (Fin n) (Fin n) ℝ} {Z : Matrix (Fin n) (Fin nD) ℤ} {y : EuclideanSpace ℝ (Fin n)} :
    y ∈ madsMesh V δ (madsDirectionCol G Z) ↔
      ∃ x ∈ V, ∃ z : Fin nD → ℕ, y = x + δ • madsMeshDirections G Z z := by
  simp only [mem_madsMesh_iff, madsMeshDirections_eq_sum]

/-- Every cache point in `V` belongs to `madsMesh V δ D` (via `z = 0`). -/
theorem subset_madsMesh (V : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ)
    (D : Fin nD → EuclideanSpace ℝ (Fin n)) : V ⊆ madsMesh V δ D :=
  fun x hx ↦ mem_madsMesh_iff.mpr ⟨x, hx, 0, by simp⟩

/-- Under `[-I_n  I_n]`, `madsMesh` coincides with `{x + δ u : x ∈ V, u ∈ ℤ^n}`. -/
theorem madsMesh_canonicalSignedBasis_eq (V : Set (EuclideanSpace ℝ (Fin n))) (δ : ℝ) :
    madsMesh V δ (madsDirectionCol 1 (canonicalSignedBasisMatrix n)) =
      {y | ∃ x ∈ V, ∃ u : Fin n → ℤ, y = x + δ • WithLp.toLp 2 fun i ↦ (u i : ℝ)} := by
  ext y; simp only [mem_madsMesh_iff, Set.mem_ofPred_eq]; constructor
  · rintro ⟨x, hx, z, rfl⟩
    refine ⟨x, hx, fun i ↦ (z ⟨i.1 + n, by omega⟩ : ℤ) - (z ⟨i.1, by omega⟩ : ℤ), ?_⟩
    congr 2; ext i; rw [canonicalSignedBasis_sum_apply]; push_cast; rfl
  · rintro ⟨x, hx, u, rfl⟩
    refine ⟨x, hx, fun j ↦ if hj : j.1 < n then Int.toNat (-u ⟨j.1, hj⟩)
      else Int.toNat (u ⟨j.1 - n, by omega⟩), ?_⟩
    congr 2; ext i; rw [canonicalSignedBasis_sum_apply]
    have hpos : ¬ (i.1 + n < n) := by omega
    have hidx : (⟨i.1 + n - n, by omega⟩ : Fin n) = i := Fin.ext (Nat.add_sub_cancel i.1 n)
    dsimp only; rw [dite_eq_right hpos, dite_eq_left i.2, hidx]
    exact_mod_cast (by omega : (Int.toNat (u i) : ℤ) - (Int.toNat (-u i) : ℤ) = u i).symm

/-! ### Mesh size parameter `δ = min(Δ, Δ²)` and poll-set frame bounds -/

/-- The standard MADS mesh size parameter `δ = min(Δ, Δ²)` associated with frame size `Δ`. -/
@[expose, nolint defsWithUnderscore]
def madsMeshSize (Δ : ℝ) : ℝ := min Δ (Δ ^ 2)

/-- Definitional unfolding of `madsMeshSize`. -/
theorem madsMeshSize_def (Δ : ℝ) : madsMeshSize Δ = min Δ (Δ ^ 2) := rfl

/-- At `Δ = 0`, `madsMeshSize 0 = 0`. -/
@[simp, grind =]
theorem madsMeshSize_zero : madsMeshSize 0 = 0 := by simp [madsMeshSize_def]

/-- Nonnegativity of `madsMeshSize Δ` for `0 ≤ Δ`. -/
theorem madsMeshSize_nonneg {Δ : ℝ} (hΔ : 0 ≤ Δ) : 0 ≤ madsMeshSize Δ := le_min hΔ (sq_nonneg Δ)

/-- Strict positivity `0 < madsMeshSize Δ` for `0 < Δ`. -/
theorem madsMeshSize_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < madsMeshSize Δ := lt_min hΔ (sq_pos_of_pos hΔ)

/-- Upper bound `madsMeshSize Δ ≤ Δ`. -/
theorem madsMeshSize_le (Δ : ℝ) : madsMeshSize Δ ≤ Δ := min_le_left Δ (Δ ^ 2)

/-- Filter limit equivalence for MADS mesh and frame size parameters: for `∀ k, 0 ≤ Δ k`,
`madsMeshSize (Δ k) → 0` along `l` if and only if `Δ k → 0` along `l`. -/
theorem tendsto_madsMeshSize_nhds_zero_iff {κ : Type*} {l : Filter κ} {Δ : κ → ℝ}
    (hΔ : ∀ k, 0 ≤ Δ k) :
    Filter.Tendsto (fun k ↦ madsMeshSize (Δ k)) l (nhds 0) ↔ Filter.Tendsto Δ l (nhds 0) := by
  rw [Metric.tendsto_nhds, Metric.tendsto_nhds]; constructor
  · intro hδ ε hε
    let r : ℝ := min ε 1
    have hr_pos : 0 < r := lt_min hε zero_lt_one
    have hr_le_one : r ≤ 1 := min_le_right ε 1
    filter_upwards [hδ (r ^ 2) (sq_pos_of_pos hr_pos)] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (madsMeshSize_nonneg (hΔ k))] at hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ k)]
    have hlt_one : Δ k < 1 := by
      by_contra hge; push Not at hge
      rw [madsMeshSize_def, min_eq_left (by nlinarith)] at hk; nlinarith
    rw [madsMeshSize_def, min_eq_right (by have := hΔ k; nlinarith)] at hk
    exact (by nlinarith : Δ k < r).trans_le (min_le_left ε 1)
  · intro hΔ_zero ε hε
    filter_upwards [hΔ_zero ε hε] with k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hΔ k)] at hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (madsMeshSize_nonneg (hΔ k))]
    exact (madsMeshSize_le (Δ k)).trans_lt hk

/-- Subsequence limit equivalence for positive frame sizes along any index subset `K : Set ℕ`. -/
theorem tendsto_subseq_madsMeshSize_zero_iff {K : Set ℕ} {Δ : ℕ → ℝ} (hΔ : ∀ k, 0 < Δ k) :
    Filter.Tendsto (fun k ↦ madsMeshSize (Δ k)) (Filter.atTop ⊓ Filter.principal K) (nhds 0) ↔
      Filter.Tendsto Δ (Filter.atTop ⊓ Filter.principal K) (nhds 0) :=
  tendsto_madsMeshSize_nhds_zero_iff fun k ↦ (hΔ k).le

/-- The MADS poll set `P^k = {x^k + δ^k d : d ∈ D^k_Δ}` centered at `xk`. -/
@[expose, nolint defsWithUnderscore]
def madsPollSet (xk : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (D_Δ : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∃ d ∈ D_Δ, y = xk + δ • d}

/-- Definitional unfolding of `madsPollSet`. -/
theorem madsPollSet_def (xk : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (D_Δ : Set (EuclideanSpace ℝ (Fin n))) :
    madsPollSet xk δ D_Δ = {y | ∃ d ∈ D_Δ, y = xk + δ • d} := rfl

/-- Membership characterization for `madsPollSet`. -/
@[simp, grind =]
theorem mem_madsPollSet_iff {xk y : EuclideanSpace ℝ (Fin n)} {δ : ℝ}
    {D_Δ : Set (EuclideanSpace ℝ (Fin n))} :
    y ∈ madsPollSet xk δ D_Δ ↔ ∃ d ∈ D_Δ, y = xk + δ • d := Iff.rfl

/-- Finiteness of `madsPollSet` when `D_Δ` is finite. -/
theorem finite_madsPollSet (xk : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    {D_Δ : Set (EuclideanSpace ℝ (Fin n))} (hD : D_Δ.Finite) : (madsPollSet xk δ D_Δ).Finite := by
  have heq : madsPollSet xk δ D_Δ = (fun d ↦ xk + δ • d) '' D_Δ := by
    ext y; simp only [mem_madsPollSet_iff, Set.mem_image, eq_comm]
  exact heq ▸ hD.image _

/-- Maximum `ℓ_∞` norm `b = max_j ‖D_j‖_∞` of the columns of a nonempty direction family `D`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def maxDirectionLinfNorm [NeZero nD] (D : Fin nD → EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦ linfNorm (D j)

/-- Definitional unfolding of `maxDirectionLinfNorm`. -/
theorem maxDirectionLinfNorm_def [NeZero nD] (D : Fin nD → EuclideanSpace ℝ (Fin n)) :
    maxDirectionLinfNorm D = Finset.univ.sup' Finset.univ_nonempty fun j ↦ linfNorm (D j) := rfl

/-- Every column `D j` satisfies `linfNorm (D j) ≤ maxDirectionLinfNorm D`. -/
theorem linfNorm_le_maxDirectionLinfNorm [NeZero nD] (D : Fin nD → EuclideanSpace ℝ (Fin n))
    (j : Fin nD) : linfNorm (D j) ≤ maxDirectionLinfNorm D :=
  Finset.le_sup' (fun k ↦ linfNorm (D k)) (Finset.mem_univ j)

/-- Poll-set mesh membership when `xk ∈ V` and poll directions are nonnegative integer combinations
of `D`. -/
theorem madsPollSet_subset_madsMesh {V : Set (EuclideanSpace ℝ (Fin n))}
    {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ V) (δ : ℝ)
    {D : Fin nD → EuclideanSpace ℝ (Fin n)} {D_Δ : Set (EuclideanSpace ℝ (Fin n))}
    (hD_Δ : ∀ d ∈ D_Δ, ∃ z : Fin nD → ℕ, d = ∑ j, (z j : ℝ) • D j) :
    madsPollSet xk δ D_Δ ⊆ madsMesh V δ D := by
  intro y hy; obtain ⟨d, hd, rfl⟩ := mem_madsPollSet_iff.mp hy
  obtain ⟨z, rfl⟩ := hD_Δ d hd; exact mem_madsMesh_iff.mpr ⟨xk, hxk, z, rfl⟩

/-- Poll-set `ℓ_∞` frame bound when `δ * linfNorm d ≤ Δ * b` for all `d ∈ D_Δ`. -/
theorem linfNorm_sub_le_of_mem_madsPollSet {xk y : EuclideanSpace ℝ (Fin n)}
    {δ Δ b : ℝ} (hδ : 0 ≤ δ) {D_Δ : Set (EuclideanSpace ℝ (Fin n))}
    (hbound : ∀ d ∈ D_Δ, δ * linfNorm d ≤ Δ * b) (hy : y ∈ madsPollSet xk δ D_Δ) :
    linfNorm (y - xk) ≤ Δ * b := by
  obtain ⟨d, hd, rfl⟩ := mem_madsPollSet_iff.mp hy
  rw [add_sub_cancel_left, linfNorm_smul, abs_of_nonneg hδ]; exact hbound d hd

/-- Joint MADS poll-set enclosure `P^k ⊆ M^k ∩ B_∞(x^k, Δ^k b)` when each `d ∈ D_Δ` admits
`d = ∑ j, z_j D_j` with `∑ j, z_j ≤ Δ / δ`. -/
theorem madsPollSet_subset_madsMesh_inter_linfClosedBall [NeZero nD]
    {V : Set (EuclideanSpace ℝ (Fin n))} {xk : EuclideanSpace ℝ (Fin n)} (hxk : xk ∈ V)
    {δ Δ : ℝ} (hδ : 0 < δ) {D : Fin nD → EuclideanSpace ℝ (Fin n)}
    {D_Δ : Set (EuclideanSpace ℝ (Fin n))}
    (hD_Δ : ∀ d ∈ D_Δ, ∃ z : Fin nD → ℕ, d = ∑ j, (z j : ℝ) • D j ∧ (∑ j, (z j : ℝ)) ≤ Δ / δ) :
    madsPollSet xk δ D_Δ ⊆ madsMesh V δ D ∩ linfClosedBall xk (Δ * maxDirectionLinfNorm D) := by
  intro y hy
  refine ⟨madsPollSet_subset_madsMesh hxk δ (fun d hd ↦ let ⟨z, hz, _⟩ := hD_Δ d hd; ⟨z, hz⟩) hy,
    mem_linfClosedBall_iff.mpr (linfNorm_sub_le_of_mem_madsPollSet hδ.le (fun d hd ↦ ?_) hy)⟩
  obtain ⟨z, rfl, hzsum⟩ := hD_Δ d hd
  have htri : linfNorm (∑ j, (z j : ℝ) • D j) ≤ (∑ j, (z j : ℝ)) * maxDirectionLinfNorm D := by
    calc linfNorm (∑ j, (z j : ℝ) • D j)
        ≤ ∑ j, linfNorm ((z j : ℝ) • D j) := linfNorm_sum_le _ _
      _ = ∑ j, (z j : ℝ) * linfNorm (D j) := Finset.sum_congr rfl fun j _ ↦ by
          rw [linfNorm_smul, abs_of_nonneg (Nat.cast_nonneg (z j))]
      _ ≤ ∑ j, (z j : ℝ) * maxDirectionLinfNorm D := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (linfNorm_le_maxDirectionLinfNorm D j) (Nat.cast_nonneg (z j))
      _ = (∑ j, (z j : ℝ)) * maxDirectionLinfNorm D := (Finset.sum_mul _ _ _).symm
  have hb : 0 ≤ maxDirectionLinfNorm D :=
    (linfNorm_nonneg (D 0)).trans (linfNorm_le_maxDirectionLinfNorm D 0)
  calc δ * linfNorm (∑ j, (z j : ℝ) • D j)
      ≤ δ * ((∑ j, (z j : ℝ)) * maxDirectionLinfNorm D) := mul_le_mul_of_nonneg_left htri hδ.le
    _ = (δ * ∑ j, (z j : ℝ)) * maxDirectionLinfNorm D := (mul_assoc _ _ _).symm
    _ ≤ Δ * maxDirectionLinfNorm D := mul_le_mul_of_nonneg_right ((le_div_iff₀' hδ).mp hzsum) hb

end PositiveSpanningAndMesh

/-! ### Progressive barrier constraint violation and constrained dominance -/

section BarrierUnindexed

variable {n m : ℕ} {J : Type*} {X : Set (EuclideanSpace ℝ (Fin n))}
  {c : J → EuclideanSpace ℝ (Fin n) → EReal} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}

/-- Squared positive part `(max 0 z)²` on `EReal`, mapping `⊤ ↦ ⊤` and `⊥ ↦ 0`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def erealPosPartSq (z : EReal) : EReal :=
  if z = ⊤ then ⊤ else (((max (0 : ℝ) z.toReal) ^ 2 : ℝ) : EReal)

/-- Definitional unfolding of `erealPosPartSq`. -/
theorem erealPosPartSq_def (z : EReal) :
    erealPosPartSq z = if z = ⊤ then ⊤ else (((max (0 : ℝ) z.toReal) ^ 2 : ℝ) : EReal) := rfl

/-- At `⊤`, `erealPosPartSq ⊤ = ⊤`. -/
@[simp, grind =]
theorem erealPosPartSq_top : erealPosPartSq ⊤ = ⊤ := by simp [erealPosPartSq_def]

/-- At `⊥`, `erealPosPartSq ⊥ = 0`. -/
@[simp, grind =]
theorem erealPosPartSq_bot : erealPosPartSq ⊥ = 0 := by simp [erealPosPartSq_def]

/-- At a real `(r : EReal)`, `erealPosPartSq r = ((max 0 r)² : EReal)`. -/
@[simp, grind =]
theorem erealPosPartSq_coe (r : ℝ) :
    erealPosPartSq (r : EReal) = (((max 0 r) ^ 2 : ℝ) : EReal) := by simp [erealPosPartSq_def]

/-- Nonnegativity of `erealPosPartSq`. -/
theorem erealPosPartSq_nonneg (z : EReal) : 0 ≤ erealPosPartSq z := by
  rw [erealPosPartSq_def]; split_ifs
  · exact le_top
  · exact EReal.coe_nonneg.mpr (sq_nonneg _)

/-- Exact vanishing characterization: `erealPosPartSq z = 0 ↔ z ≤ 0`. -/
@[simp, grind =]
theorem erealPosPartSq_eq_zero_iff {z : EReal} : erealPosPartSq z = 0 ↔ z ≤ 0 := by
  induction z using EReal.rec with
  | bot => simp
  | coe r =>
      rw [erealPosPartSq_coe, EReal.coe_eq_zero, sq_eq_zero_iff, max_eq_left_iff, EReal.coe_nonpos]
  | top => simp

/-- Feasible dominance `x₁ ≺_f x₂`: both points lie in `feasibleSet X c` and `f x₁ < f x₂`. -/
@[expose, nolint defsWithUnderscore]
def DominatesFeasible (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : J → EuclideanSpace ℝ (Fin n) → EReal) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₁ ∈ feasibleSet X c ∧ x₂ ∈ feasibleSet X c ∧ (∀ i, f x₁ i ≤ f x₂ i) ∧ ∃ i, f x₁ i < f x₂ i

/-- Definitional unfolding of `DominatesFeasible`. -/
theorem dominatesFeasible_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : J → EuclideanSpace ℝ (Fin n) → EReal) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)
    (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    DominatesFeasible X c f x₁ x₂ =
      (x₁ ∈ feasibleSet X c ∧ x₂ ∈ feasibleSet X c ∧
        (∀ i, f x₁ i ≤ f x₂ i) ∧ ∃ i, f x₁ i < f x₂ i) := rfl

/-- Characterization of `DominatesFeasible` via product strict inequality `f x₁ < f x₂`. -/
@[simp, grind =]
theorem dominatesFeasible_iff_lt {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    DominatesFeasible X c f x₁ x₂ ↔
      x₁ ∈ feasibleSet X c ∧ x₂ ∈ feasibleSet X c ∧ f x₁ < f x₂ := by
  rw [dominatesFeasible_def, Pi.lt_def, Pi.le_def]

/-- Irreflexivity of `DominatesFeasible`. -/
theorem DominatesFeasible.irrefl (x : EuclideanSpace ℝ (Fin n)) :
    ¬ DominatesFeasible X c f x x := by
  rw [dominatesFeasible_iff_lt]; exact fun ⟨_, _, hlt⟩ ↦ lt_irrefl (f x) hlt

/-- Transitivity of `DominatesFeasible`. -/
theorem DominatesFeasible.trans {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin n)}
    (h₁₂ : DominatesFeasible X c f x₁ x₂) (h₂₃ : DominatesFeasible X c f x₂ x₃) :
    DominatesFeasible X c f x₁ x₃ := by
  rw [dominatesFeasible_iff_lt] at h₁₂ h₂₃ ⊢
  exact ⟨h₁₂.1, h₂₃.2.1, h₁₂.2.2.trans h₂₃.2.2⟩

/-- Asymmetry of `DominatesFeasible`. -/
theorem DominatesFeasible.asymm {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h : DominatesFeasible X c f x₁ x₂) : ¬ DominatesFeasible X c f x₂ x₁ :=
  fun h' ↦ DominatesFeasible.irrefl x₁ (h.trans h')

end BarrierUnindexed

section ProgressiveBarrier

private lemma ereal_sum_eq_zero_iff_of_nonneg {ι : Type*} (s : Finset ι) (g : ι → EReal)
    (hg : ∀ i ∈ s, 0 ≤ g i) : ∑ i ∈ s, g i = 0 ↔ ∀ i ∈ s, g i = 0 :=
  ⟨fun h i hi ↦ le_antisymm ((Finset.single_le_sum hg hi).trans_eq h) (hg i hi),
    Finset.sum_eq_zero⟩

variable {n m : ℕ} {J : Type*} [Fintype J]
  {V : Finset (EuclideanSpace ℝ (Fin n))} {X : Set (EuclideanSpace ℝ (Fin n))}
  {c : J → EuclideanSpace ℝ (Fin n) → EReal} {f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ}

/-- The progressive barrier constraint violation function `h(x)`, equal to
`∑_{j ∈ J} (max(0, c_j(x)))²` for `x ∈ X` and `+∞` (`⊤`) outside `X`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def constraintViolation (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : J → EuclideanSpace ℝ (Fin n) → EReal) (x : EuclideanSpace ℝ (Fin n)) : EReal :=
  @ite _ (x ∈ X) (Classical.propDecidable _) (∑ j, erealPosPartSq (c j x)) ⊤

/-- Definitional unfolding of `constraintViolation`. -/
theorem constraintViolation_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : J → EuclideanSpace ℝ (Fin n) → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    constraintViolation X c x =
      @ite _ (x ∈ X) (Classical.propDecidable _) (∑ j, erealPosPartSq (c j x)) ⊤ := rfl

/-- Evaluation of `constraintViolation` on `x ∈ X`. -/
theorem constraintViolation_of_mem (c : J → EuclideanSpace ℝ (Fin n) → EReal)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    constraintViolation X c x = ∑ j, erealPosPartSq (c j x) :=
  ite_eq_left (h := Classical.propDecidable _) hx

/-- Evaluation of `constraintViolation` outside `X` (`x ∉ X`). -/
theorem constraintViolation_of_notMem (c : J → EuclideanSpace ℝ (Fin n) → EReal)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ X) : constraintViolation X c x = ⊤ :=
  ite_eq_right (h := Classical.propDecidable _) hx

/-- Specialization of `constraintViolation` to real-valued constraints `g` at `x ∈ X`. -/
theorem constraintViolation_coe_of_mem (g : J → EuclideanSpace ℝ (Fin n) → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X) :
    constraintViolation X (fun j y ↦ (g j y : EReal)) x =
      ((∑ j, (max 0 (g j x)) ^ 2 : ℝ) : EReal) := by
  rw [constraintViolation_of_mem _ hx, EReal.coe_finsetSum]
  exact Finset.sum_congr rfl fun j _ ↦ erealPosPartSq_coe (g j x)

/-- Nonnegativity of `constraintViolation` for all `x`. -/
theorem constraintViolation_nonneg (X : Set (EuclideanSpace ℝ (Fin n)))
    (c : J → EuclideanSpace ℝ (Fin n) → EReal) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ constraintViolation X c x := by
  by_cases hx : x ∈ X
  · rw [constraintViolation_of_mem c hx]
    exact Finset.sum_nonneg fun j _ ↦ erealPosPartSq_nonneg (c j x)
  · rw [constraintViolation_of_notMem c hx]; exact le_top

/-- Exact feasibility characterization: `constraintViolation X c x = 0 ↔ x ∈ feasibleSet X c`. -/
@[simp, grind =]
theorem constraintViolation_eq_zero_iff {x : EuclideanSpace ℝ (Fin n)} :
    constraintViolation X c x = 0 ↔ x ∈ feasibleSet X c := by
  by_cases hx : x ∈ X
  · rw [constraintViolation_of_mem c hx, mem_feasibleSet_iff, and_iff_right hx,
      ereal_sum_eq_zero_iff_of_nonneg Finset.univ _ (fun j _ ↦ erealPosPartSq_nonneg (c j x))]
    simp only [Finset.mem_univ, forall_true_left, erealPosPartSq_eq_zero_iff]
  · rw [constraintViolation_of_notMem c hx, mem_feasibleSet_iff]; simp [hx]

/-- Strict positivity characterization: `0 < constraintViolation X c x ↔ x ∉ feasibleSet X c`. -/
theorem constraintViolation_pos_iff {x : EuclideanSpace ℝ (Fin n)} :
    0 < constraintViolation X c x ↔ x ∉ feasibleSet X c :=
  ⟨fun h hf ↦ h.ne' (constraintViolation_eq_zero_iff.mpr hf),
    fun h ↦ lt_of_le_of_ne (constraintViolation_nonneg X c x)
      (Ne.symm (mt constraintViolation_eq_zero_iff.mp h))⟩

section ExplicitBarrierDefs

variable (V : Finset (EuclideanSpace ℝ (Fin n))) (X : Set (EuclideanSpace ℝ (Fin n)))
  (c : J → EuclideanSpace ℝ (Fin n) → EReal) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)

/-- Infeasible dominance `x₁ ≺_h x₂` on `X \ feasibleSet X c`. -/
@[expose, nolint defsWithUnderscore]
def DominatesInfeasible (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  x₁ ∈ X ∧ x₁ ∉ feasibleSet X c ∧ x₂ ∈ X ∧ x₂ ∉ feasibleSet X c ∧
    (∀ i, f x₁ i ≤ f x₂ i) ∧ constraintViolation X c x₁ ≤ constraintViolation X c x₂ ∧
    ((∃ i, f x₁ i < f x₂ i) ∨ constraintViolation X c x₁ < constraintViolation X c x₂)

/-- Definitional unfolding of `DominatesInfeasible`. -/
theorem dominatesInfeasible_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    DominatesInfeasible X c f x₁ x₂ =
      (x₁ ∈ X ∧ x₁ ∉ feasibleSet X c ∧ x₂ ∈ X ∧ x₂ ∉ feasibleSet X c ∧
        (∀ i, f x₁ i ≤ f x₂ i) ∧ constraintViolation X c x₁ ≤ constraintViolation X c x₂ ∧
        ((∃ i, f x₁ i < f x₂ i) ∨ constraintViolation X c x₁ < constraintViolation X c x₂)) := rfl

/-- Combined constrained dominance relation: `DominatesFeasible` or `DominatesInfeasible`. -/
@[expose, nolint defsWithUnderscore]
def ConstrainedDominates (x₁ x₂ : EuclideanSpace ℝ (Fin n)) : Prop :=
  DominatesFeasible X c f x₁ x₂ ∨ DominatesInfeasible X c f x₁ x₂

/-- Definitional unfolding of `ConstrainedDominates`. -/
theorem constrainedDominates_def (x₁ x₂ : EuclideanSpace ℝ (Fin n)) :
    ConstrainedDominates X c f x₁ x₂ =
      (DominatesFeasible X c f x₁ x₂ ∨ DominatesInfeasible X c f x₁ x₂) := rfl

end ExplicitBarrierDefs

/-- Characterization of `ConstrainedDominates`. -/
@[simp, grind =]
theorem constrainedDominates_iff {x₁ x₂ : EuclideanSpace ℝ (Fin n)} :
    ConstrainedDominates X c f x₁ x₂ ↔
      DominatesFeasible X c f x₁ x₂ ∨ DominatesInfeasible X c f x₁ x₂ := Iff.rfl

/-- Irreflexivity of `DominatesInfeasible`. -/
theorem DominatesInfeasible.irrefl (x : EuclideanSpace ℝ (Fin n)) :
    ¬ DominatesInfeasible X c f x x := by
  rintro ⟨-, -, -, -, -, -, ⟨i, hi⟩ | hh⟩
  · exact lt_irrefl (f x i) hi
  · exact lt_irrefl _ hh

/-- Transitivity of `DominatesInfeasible`. -/
theorem DominatesInfeasible.trans {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin n)}
    (h₁₂ : DominatesInfeasible X c f x₁ x₂) (h₂₃ : DominatesInfeasible X c f x₂ x₃) :
    DominatesInfeasible X c f x₁ x₃ := by
  obtain ⟨hx₁, hnf₁, -, -, hf₁₂, hh₁₂, hstrict₁₂⟩ := h₁₂
  obtain ⟨-, -, hx₃, hnf₃, hf₂₃, hh₂₃, -⟩ := h₂₃
  refine ⟨hx₁, hnf₁, hx₃, hnf₃, fun i ↦ (hf₁₂ i).trans (hf₂₃ i), hh₁₂.trans hh₂₃, ?_⟩
  exact hstrict₁₂.elim (fun ⟨i, hi⟩ ↦ Or.inl ⟨i, lt_of_lt_of_le hi (hf₂₃ i)⟩)
    (fun hh ↦ Or.inr (lt_of_lt_of_le hh hh₂₃))

/-- Asymmetry of `DominatesInfeasible`. -/
theorem DominatesInfeasible.asymm {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h : DominatesInfeasible X c f x₁ x₂) : ¬ DominatesInfeasible X c f x₂ x₁ :=
  fun h' ↦ DominatesInfeasible.irrefl x₁ (h.trans h')

/-- Non-comparison rule: a feasible point never constrained-dominates an infeasible point. -/
theorem not_constrainedDominates_of_feasible_left {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∈ feasibleSet X c) (hx₂ : x₂ ∉ feasibleSet X c) :
    ¬ ConstrainedDominates X c f x₁ x₂ :=
  fun h ↦ h.elim (fun hf ↦ hx₂ hf.2.1) (fun hi ↦ hi.2.1 hx₁)

/-- Non-comparison rule: an infeasible point never constrained-dominates a feasible point. -/
theorem not_constrainedDominates_of_feasible_right {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (hx₁ : x₁ ∉ feasibleSet X c) (hx₂ : x₂ ∈ feasibleSet X c) :
    ¬ ConstrainedDominates X c f x₁ x₂ :=
  fun h ↦ h.elim (fun hf ↦ hx₁ hf.1) (fun hi ↦ hi.2.2.2.1 hx₂)

/-- Irreflexivity of `ConstrainedDominates`. -/
theorem ConstrainedDominates.irrefl (x : EuclideanSpace ℝ (Fin n)) :
    ¬ ConstrainedDominates X c f x x :=
  fun h ↦ h.elim (DominatesFeasible.irrefl x) (DominatesInfeasible.irrefl x)

/-- Transitivity of `ConstrainedDominates`. -/
theorem ConstrainedDominates.trans {x₁ x₂ x₃ : EuclideanSpace ℝ (Fin n)}
    (h₁₂ : ConstrainedDominates X c f x₁ x₂) (h₂₃ : ConstrainedDominates X c f x₂ x₃) :
    ConstrainedDominates X c f x₁ x₃ := by
  rcases h₁₂ with hf₁₂ | hi₁₂ <;> rcases h₂₃ with hf₂₃ | hi₂₃
  · exact Or.inl (hf₁₂.trans hf₂₃)
  · exact absurd hf₁₂.2.1 hi₂₃.2.1
  · exact absurd hf₂₃.1 hi₁₂.2.2.2.1
  · exact Or.inr (hi₁₂.trans hi₂₃)

/-- Asymmetry of `ConstrainedDominates`. -/
theorem ConstrainedDominates.asymm {x₁ x₂ : EuclideanSpace ℝ (Fin n)}
    (h : ConstrainedDominates X c f x₁ x₂) : ¬ ConstrainedDominates X c f x₂ x₁ :=
  fun h' ↦ ConstrainedDominates.irrefl x₁ (h.trans h')

/-! ### Feasible/infeasible incumbent sets and iterate-list frame selection -/

section IncumbentDefs

variable (V : Finset (EuclideanSpace ℝ (Fin n))) (X : Set (EuclideanSpace ℝ (Fin n)))
  (c : J → EuclideanSpace ℝ (Fin n) → EReal) (f : EuclideanSpace ℝ (Fin n) → Fin m → ℝ)

/-- Feasible incumbent solutions `F^k` in `V` undominated via `DominatesFeasible`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def feasibleIncumbents : Finset (EuclideanSpace ℝ (Fin n)) :=
  @Finset.filter _ (fun x ↦ constraintViolation X c x = 0 ∧ ∀ y ∈ V, ¬ DominatesFeasible X c f y x)
    (Classical.decPred _) V

/-- Definitional unfolding of `feasibleIncumbents`. -/
theorem feasibleIncumbents_def :
    feasibleIncumbents V X c f =
      @Finset.filter _
        (fun x ↦ constraintViolation X c x = 0 ∧ ∀ y ∈ V, ¬ DominatesFeasible X c f y x)
        (Classical.decPred _) V := rfl

/-- `feasibleIncumbents` equals `Multiobjective.paretoFinset` on the feasible subset of `V`. -/
theorem feasibleIncumbents_eq_paretoFinset :
    feasibleIncumbents V X c f =
      Multiobjective.paretoFinset (V.filter fun x ↦ constraintViolation X c x = 0) f := by
  ext x
  simp only [feasibleIncumbents_def, @Finset.mem_filter _ _ (Classical.decPred _) V x,
    Multiobjective.mem_paretoFinset_iff, Multiobjective.isEfficient_iff, Finset.mem_coe,
    Finset.mem_filter, dominatesFeasible_iff_lt, ← constraintViolation_eq_zero_iff]
  exact ⟨fun ⟨hxV, hx0, hnd⟩ ↦ ⟨⟨hxV, hx0⟩, fun y ⟨hyV, hy0⟩ hlt ↦ hnd y hyV ⟨hy0, hx0, hlt⟩⟩,
    fun ⟨⟨hxV, hx0⟩, hnd⟩ ↦ ⟨hxV, hx0, fun y hyV ⟨hy0, _, hlt⟩ ↦ hnd y ⟨hyV, hy0⟩ hlt⟩⟩

/-- Infeasible nondominated cache points `U^k`: points in `V` with `0 < h(x)` undominated via
`DominatesInfeasible`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def infeasibleNondominated : Finset (EuclideanSpace ℝ (Fin n)) :=
  @Finset.filter _
    (fun x ↦ 0 < constraintViolation X c x ∧ ∀ y ∈ V, ¬ DominatesInfeasible X c f y x)
    (Classical.decPred _) V

/-- Definitional unfolding of `infeasibleNondominated`. -/
theorem infeasibleNondominated_def :
    infeasibleNondominated V X c f =
      @Finset.filter _
        (fun x ↦ 0 < constraintViolation X c x ∧ ∀ y ∈ V, ¬ DominatesInfeasible X c f y x)
        (Classical.decPred _) V := rfl

/-- Infeasible incumbent solutions `I^k` under barrier threshold `hMax`: objective-wise nondominated
points among `{x ∈ U^k : constraintViolation X c x ≤ hMax}`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def infeasibleIncumbents (hMax : EReal) : Finset (EuclideanSpace ℝ (Fin n)) :=
  let U := infeasibleNondominated V X c f
  U.filter fun x ↦ constraintViolation X c x ≤ hMax ∧
    ∀ y ∈ U, constraintViolation X c y ≤ hMax → ¬ ((∀ i, f y i ≤ f x i) ∧ ∃ i, f y i < f x i)

/-- Definitional unfolding of `infeasibleIncumbents`. -/
theorem infeasibleIncumbents_def (hMax : EReal) :
    infeasibleIncumbents V X c f hMax =
      (infeasibleNondominated V X c f).filter fun x ↦ constraintViolation X c x ≤ hMax ∧
        ∀ y ∈ infeasibleNondominated V X c f, constraintViolation X c y ≤ hMax →
          ¬ ((∀ i, f y i ≤ f x i) ∧ ∃ i, f y i < f x i) := rfl

end IncumbentDefs

/-- Membership characterization for `feasibleIncumbents`. -/
@[simp, grind =]
theorem mem_feasibleIncumbents_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ feasibleIncumbents V X c f ↔
      x ∈ V ∧ constraintViolation X c x = 0 ∧ ∀ y ∈ V, ¬ DominatesFeasible X c f y x :=
  @Finset.mem_filter _ _ (Classical.decPred _) V x

/-- External stability of `feasibleIncumbents`. -/
theorem exists_mem_feasibleIncumbents_le {x : EuclideanSpace ℝ (Fin n)}
    (hxV : x ∈ V) (hx0 : constraintViolation X c x = 0) :
    ∃ xStar ∈ feasibleIncumbents V X c f, f xStar ≤ f x := by
  rw [feasibleIncumbents_eq_paretoFinset]
  exact Multiobjective.exists_mem_paretoFinset_le (Finset.mem_filter.mpr ⟨hxV, hx0⟩)

/-- `feasibleIncumbents V X c f` is nonempty iff `V` contains a feasible point. -/
@[simp, grind =]
theorem feasibleIncumbents_nonempty_iff :
    (feasibleIncumbents V X c f).Nonempty ↔ ∃ x ∈ V, constraintViolation X c x = 0 := by
  rw [feasibleIncumbents_eq_paretoFinset, Multiobjective.paretoFinset_nonempty_iff]
  simp only [Finset.Nonempty, Finset.mem_filter]

/-- Membership characterization for `infeasibleNondominated`. -/
@[simp, grind =]
theorem mem_infeasibleNondominated_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ infeasibleNondominated V X c f ↔
      x ∈ V ∧ 0 < constraintViolation X c x ∧ ∀ y ∈ V, ¬ DominatesInfeasible X c f y x :=
  @Finset.mem_filter _ _ (Classical.decPred _) V x

/-- External stability of `infeasibleNondominated` for every infeasible cache point `x ∈ V`. -/
theorem exists_mem_infeasibleNondominated_le {x : EuclideanSpace ℝ (Fin n)}
    (hxV : x ∈ V) (hxpos : 0 < constraintViolation X c x) :
    ∃ u ∈ infeasibleNondominated V X c f, u = x ∨ DominatesInfeasible X c f u x := by
  classical
  suffices ∀ k : ℕ, ∀ z ∈ V, 0 < constraintViolation X c z →
      (V.filter fun y ↦ DominatesInfeasible X c f y z).card = k →
      ∃ u ∈ infeasibleNondominated V X c f, u = z ∨ DominatesInfeasible X c f u z from
    this _ x hxV hxpos rfl
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
      intro z hzV hzpos hcard
      rcases (V.filter fun y ↦ DominatesInfeasible X c f y z).eq_empty_or_nonempty with
        hemp | ⟨y, hy⟩
      · refine ⟨z, mem_infeasibleNondominated_iff.mpr ⟨hzV, hzpos, fun y hyV hdom ↦ ?_⟩, Or.inl rfl⟩
        exact Finset.notMem_empty y (hemp ▸ Finset.mem_filter.mpr ⟨hyV, hdom⟩)
      · obtain ⟨hyV, hydom⟩ := Finset.mem_filter.mp hy
        have hssub : (V.filter fun w ↦ DominatesInfeasible X c f w y) ⊂
            V.filter fun w ↦ DominatesInfeasible X c f w z :=
          Finset.ssubset_iff_of_subset
            (fun w hw ↦ Finset.mem_filter.mpr
              ⟨(Finset.mem_filter.mp hw).1, (Finset.mem_filter.mp hw).2.trans hydom⟩) |>.mpr
            ⟨y, hy, fun hy' ↦ DominatesInfeasible.irrefl y (Finset.mem_filter.mp hy').2⟩
        obtain ⟨u, hu, rfl | hudom⟩ := ih _ (hcard ▸ Finset.card_lt_card hssub) y hyV
          (constraintViolation_pos_iff.mpr hydom.2.1) rfl
        · exact ⟨u, hu, Or.inr hydom⟩
        · exact ⟨u, hu, Or.inr (hudom.trans hydom)⟩

/-- `infeasibleNondominated V X c f` is nonempty iff `V` contains an infeasible point. -/
@[simp, grind =]
theorem infeasibleNondominated_nonempty_iff :
    (infeasibleNondominated V X c f).Nonempty ↔ ∃ x ∈ V, 0 < constraintViolation X c x :=
  ⟨fun ⟨x, hx⟩ ↦ let ⟨hxV, hxpos, _⟩ := mem_infeasibleNondominated_iff.mp hx; ⟨x, hxV, hxpos⟩,
    fun ⟨_, hxV, hxpos⟩ ↦ let ⟨u, hu, _⟩ := exists_mem_infeasibleNondominated_le hxV hxpos; ⟨u, hu⟩⟩

/-- Membership characterization for `infeasibleIncumbents`. -/
@[simp, grind =]
theorem mem_infeasibleIncumbents_iff {hMax : EReal} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ infeasibleIncumbents V X c f hMax ↔
      x ∈ infeasibleNondominated V X c f ∧ constraintViolation X c x ≤ hMax ∧
        ∀ y ∈ infeasibleNondominated V X c f, constraintViolation X c y ≤ hMax →
          ¬ ((∀ i, f y i ≤ f x i) ∧ ∃ i, f y i < f x i) :=
  Finset.mem_filter

/-- `infeasibleIncumbents V X c f hMax` is nonempty iff `∃ x ∈ V, 0 < h(x) ∧ h(x) ≤ hMax`. -/
@[simp, grind =]
theorem infeasibleIncumbents_nonempty_iff {hMax : EReal} :
    (infeasibleIncumbents V X c f hMax).Nonempty ↔
      ∃ x ∈ V, 0 < constraintViolation X c x ∧ constraintViolation X c x ≤ hMax := by
  have heq : infeasibleIncumbents V X c f hMax =
      Multiobjective.paretoFinset
        ((infeasibleNondominated V X c f).filter fun x ↦ constraintViolation X c x ≤ hMax) f := by
    ext x
    simp only [mem_infeasibleIncumbents_iff, Multiobjective.mem_paretoFinset_iff,
      Multiobjective.isEfficient_iff, Finset.mem_coe, Finset.mem_filter, Pi.lt_def, Pi.le_def,
      and_assoc]
    exact ⟨fun ⟨hxU, hxh, hnd⟩ ↦ ⟨hxU, hxh, fun y ⟨hyU, hyh⟩ ↦ hnd y hyU hyh⟩,
      fun ⟨hxU, hxh, hnd⟩ ↦ ⟨hxU, hxh, fun y hyU hyh ↦ hnd y ⟨hyU, hyh⟩⟩⟩
  rw [heq, Multiobjective.paretoFinset_nonempty_iff]
  simp only [Finset.Nonempty, Finset.mem_filter]
  refine ⟨fun ⟨u, huU, huh⟩ ↦ let ⟨huV, hupos, _⟩ := mem_infeasibleNondominated_iff.mp huU
    ⟨u, huV, hupos, huh⟩, fun ⟨x, hxV, hxpos, hxh⟩ ↦ ?_⟩
  obtain ⟨u, huU, rfl | hudom⟩ := exists_mem_infeasibleNondominated_le (f := f) hxV hxpos
  · exact ⟨u, huU, hxh⟩
  · exact ⟨u, huU, hudom.2.2.2.2.2.1.trans hxh⟩

end ProgressiveBarrier

section FrameSelection

variable {n : ℕ}

/-- Maximum frame size parameter `Δ^k_max = max_{(x, Δ) ∈ L} Δ` of a nonempty iterate list `L`. -/
@[expose, nolint defsWithUnderscore]
def maxFrameSize (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) (hL : L.Nonempty) : ℝ :=
  L.sup' hL Prod.snd

/-- Definitional unfolding of `maxFrameSize`. -/
theorem maxFrameSize_def (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) (hL : L.Nonempty) :
    maxFrameSize L hL = L.sup' hL Prod.snd := rfl

/-- Eligible current frame centers `{(x, Δ) ∈ L : τ^{w^+} Δ^k_max ≤ Δ}` in `L`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def eligibleIncumbents (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) (hL : L.Nonempty)
    (τ : ℝ) (wPlus : ℕ) : Finset (EuclideanSpace ℝ (Fin n) × ℝ) :=
  L.filter fun p ↦ τ ^ wPlus * maxFrameSize L hL ≤ p.2

/-- Definitional unfolding of `eligibleIncumbents`. -/
theorem eligibleIncumbents_def (L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)) (hL : L.Nonempty)
    (τ : ℝ) (wPlus : ℕ) :
    eligibleIncumbents L hL τ wPlus = L.filter fun p ↦ τ ^ wPlus * maxFrameSize L hL ≤ p.2 := rfl

/-- Membership characterization for `eligibleIncumbents`. -/
@[simp, grind =]
theorem mem_eligibleIncumbents_iff {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)} {hL : L.Nonempty}
    {τ : ℝ} {wPlus : ℕ} {p : EuclideanSpace ℝ (Fin n) × ℝ} :
    p ∈ eligibleIncumbents L hL τ wPlus ↔ p ∈ L ∧ τ ^ wPlus * maxFrameSize L hL ≤ p.2 := by
  simp only [eligibleIncumbents_def, Finset.mem_filter]

/-- Frame-center selection nonemptiness: for `0 < τ < 1` and `∀ p ∈ L, 0 < p.2`,
`eligibleIncumbents L hL τ wPlus` is always nonempty. -/
theorem eligibleIncumbents_nonempty {L : Finset (EuclideanSpace ℝ (Fin n) × ℝ)} (hL : L.Nonempty)
    {τ : ℝ} (hτ₀ : 0 < τ) (hτ₁ : τ < 1) (wPlus : ℕ) (hpos : ∀ p ∈ L, 0 < p.2) :
    (eligibleIncumbents L hL τ wPlus).Nonempty := by
  obtain ⟨pStar, hpStar, hpEq⟩ := Finset.exists_mem_eq_sup' hL Prod.snd
  refine ⟨pStar, mem_eligibleIncumbents_iff.mpr ⟨hpStar, ?_⟩⟩
  rw [← maxFrameSize_def L hL] at hpEq; rw [← hpEq]
  have hmax : 0 ≤ maxFrameSize L hL :=
    (hpos pStar hpStar).le.trans (Finset.le_sup' Prod.snd hpStar)
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hτ₀.le hτ₁.le) hmax).trans_eq (one_mul _)

end FrameSelection

/-! ### Concrete two-dimensional constrained DMulti-MADS iteration witness -/

/-- Joint two-dimensional DMulti-MADS iteration witness simultaneously exhibiting the canonical
positive spanning matrix `[-I₂  I₂]`, nonempty feasible and infeasible progressive-barrier
incumbent sets `F^k` and `I^k(2)`, nonempty eligible frame-center set, and poll-set enclosure
`P^k ⊆ M^k ∩ B_∞(x^k, Δ^k b)`. -/
theorem constrainedMadsIteration_witness :
    let D := madsDirectionCol 1 (canonicalSignedBasisMatrix 2)
    let xF : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let xI : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let V : Finset (EuclideanSpace ℝ (Fin 2)) :=
      let := Classical.decEq (EuclideanSpace ℝ (Fin 2))
      {xF, xI}
    let c : Fin 1 → EuclideanSpace ℝ (Fin 2) → EReal :=
      fun _ x ↦ ((1 - x 0 - x 1 : ℝ) : EReal)
    let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ := WithLp.ofLp
    let L : Finset (EuclideanSpace ℝ (Fin 2) × ℝ) :=
      let := Classical.decEq (EuclideanSpace ℝ (Fin 2) × ℝ)
      {(xF, 1)}
    IsPositiveSpanningSet (Set.range D) ∧
      (feasibleIncumbents V Set.univ c f).Nonempty ∧
      (infeasibleIncumbents V Set.univ c f 2).Nonempty ∧
      (eligibleIncumbents L (by classical exact Finset.singleton_nonempty _) (1 / 2) 1).Nonempty ∧
      madsPollSet xF 1 (Set.range D) ⊆
        madsMesh (V : Set (EuclideanSpace ℝ (Fin 2))) 1 D ∩
          linfClosedBall xF (1 * maxDirectionLinfNorm D) := by
  classical
  intro D xF xI V c f L
  have hxF_V : xF ∈ V := by simp [V]
  have hxI_V : xI ∈ V := by simp [V]
  have hxF_h : constraintViolation Set.univ c xF = 0 := by
    rw [constraintViolation_eq_zero_iff, mem_feasibleSet_iff]
    refine ⟨Set.mem_univ _, fun j ↦ ?_⟩
    fin_cases j
    change ((1 - xF 0 - xF 1 : ℝ) : EReal) ≤ 0
    rw [EReal.coe_nonpos]
    norm_num [xF]
  have hxI_val : constraintViolation Set.univ c xI = 1 := by
    have hc := constraintViolation_coe_of_mem (X := Set.univ)
      (fun (_ : Fin 1) (y : EuclideanSpace ℝ (Fin 2)) ↦ 1 - y 0 - y 1) (Set.mem_univ xI)
    simpa [c, xI] using hc
  refine ⟨isPositiveSpanningSet_canonicalSignedBasis 2,
    feasibleIncumbents_nonempty_iff.mpr ⟨xF, hxF_V, hxF_h⟩,
    infeasibleIncumbents_nonempty_iff.mpr ⟨xI, hxI_V, by rw [hxI_val]; norm_num,
      by rw [hxI_val]; norm_num⟩,
    eligibleIncumbents_nonempty _ (by norm_num) (by norm_num) 1
      (fun p hp ↦ by simp only [L, Finset.mem_singleton] at hp; rw [hp]; norm_num),
    madsPollSet_subset_madsMesh_inter_linfClosedBall hxF_V zero_lt_one fun d hd ↦ ?_⟩
  obtain ⟨j, rfl⟩ := hd
  refine ⟨fun k ↦ if k = j then 1 else 0, ?_, ?_⟩
  · simp
  · have hsum : (∑ k : Fin (2 * 2), ((if k = j then (1 : ℕ) else 0 : ℕ) : ℝ)) = 1 := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj; simp [hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum]
    norm_num

end Papers.arxiv_2504_02986
