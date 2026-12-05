module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoni López-Martínez, "Frequently
   hypercyclic composition operators on the little Lipschitz space of a rooted tree",
   arXiv:2505.02397, https://arxiv.org/abs/2505.02397, DOI:
   https://doi.org/10.1007/s00009-026-03075-6. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02397.AccumulativeShift
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.Data.Nat.Log
public import Mathlib.LinearAlgebra.Eigenspace.Basic

import PaperLib.Dynamics.LinearDynamics.Chaos.Hypercyclicity
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Double-Shift Composition Operator Example on `(SimpleGraph.hasse ℕ, 0)`

Formalized under standard Lean axioms for `arXiv:2505.02397` (Section 3, Example 3.3, lines
702–740):

1. Symbol and norms (`doubleShiftMap`, `\label{Exa:first}` `(a')`): `φ(j) = 2 * j + 1` is strictly
   increasing with `φ(0) = 1 > 0` and `L_φ = 2`, giving `‖C_φ‖ = 2`, `‖C_φ^n‖ = 2^n`,
   `φ^[n] j = (j + 1) * 2^n - 1`, block sums `\eqref{eq:C^n2}`, and `accumShiftMatrix`.
2. Spectrum (`\label{Exa:first}` `(a),(a')`): on `LittleLipschitzSpace` and `C₀(ℕ, ℂ)`, explicit
   eigenvectors `doubleShiftEigVec lam` show point spectrum `Metric.ball (0 : ℂ) 2`, full
   spectrum `Metric.closedBall (0 : ℂ) 2`, and spectral radius `2`.
3. Dynamics (`\label{Exa:first}` `(b')`): `dist (φ j) (φ (j - 1)) = 2` for `j ≥ 1`, so
   `doubleShiftCompLittleCLM` satisfies FHC and is frequently hypercyclic, hypercyclic, Devaney
   chaotic, and topologically mixing.
4. Erratum 2 disproofs (`\label{Exa:first}` ll. 705, 707, 721): on `LipschitzSpace` (written for
   `LittleLipschitzSpace`), `2` is an eigenvalue (`j ↦ (j + 1 : ℂ)`), point spectrum is
   `Metric.closedBall (0 : ℂ) 2 ≠ Metric.ball 0 2`, and `doubleShiftCompLipCLM` is not
   topologically transitive (nor mixing, Devaney chaotic, hypercyclic, frequently hypercyclic,
   or FHC).

## Source correspondence

`2026_03_25_arXiv_Lipschitz_rooted_trees.tex`: Section 3, Example 3.3 (`\label{Exa:first}`,
lines 702–740, `\eqref{eq:C^n2}`).

## Formalization Notes

- Erratum 2 (lines 705, 707, 721): `\Lc(\NN_0)` is written for `\Lc_0(\NN_0)` when claiming
  `σ_p(C_φ) = 2\DD`, topological mixing, Devaney chaos, frequent hypercyclicity, and FHC; on
  `LipschitzSpace isTree_hasse_nat 0`, `pointSpectrum = Metric.closedBall 0 2` (`2` is an
  eigenvalue) and `C_φ` is not topologically transitive.
-/

public noncomputable section

namespace Papers.arxiv_2505_02397

open Filter LittleLipschitzSpace SimpleGraph Topology
open scoped ENNReal NNReal ZeroAtInfty

section DoubleShiftSymbolAndNorms

/-- The double-shift symbol `φ(j) = 2 * j + 1` on `ℕ`. -/
def doubleShiftMap (j : ℕ) : ℕ := 2 * j + 1

/-- Definitional unfolding for `doubleShiftMap`. -/
theorem doubleShiftMap_def (j : ℕ) : doubleShiftMap j = 2 * j + 1 := (rfl)

/-- Coordinate evaluation for `doubleShiftMap`. -/
@[simp] theorem doubleShiftMap_apply (j : ℕ) : doubleShiftMap j = 2 * j + 1 := (rfl)

/-- `doubleShiftMap` is strictly increasing. -/
theorem strictMono_doubleShiftMap : StrictMono doubleShiftMap := fun _ _ hab ↦ by
  simp only [doubleShiftMap_apply]; omega

/-- Root image value `doubleShiftMap 0 = 1`. -/
theorem doubleShiftMap_zero : doubleShiftMap 0 = 1 := by simp

/-- Iterated symbol formula `doubleShiftMap^[n] j = (j + 1) * 2 ^ n - 1`. -/
theorem doubleShiftMap_iterate (n j : ℕ) :
    doubleShiftMap^[n] j = (j + 1) * 2 ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, doubleShiftMap_apply]
    have hpos : 1 ≤ (j + 1) * 2 ^ n := Nat.mul_pos (Nat.succ_pos j) (Nat.pow_pos (by norm_num))
    have hmul : (j + 1) * 2 ^ (n + 1) = 2 * ((j + 1) * 2 ^ n) := by rw [pow_succ']; ring
    rw [hmul]; omega

private lemma dist_doubleShiftMap_iterate_parent (n : ℕ) {j : ℕ} (hj : j ≠ 0) :
    (hasse ℕ).dist (doubleShiftMap^[n] j)
        (doubleShiftMap^[n] (isTree_hasse_nat.treeParent 0 j)) = 2 ^ n := by
  rw [treeParent_hasse_nat hj, dist_hasse_nat, doubleShiftMap_iterate, doubleShiftMap_iterate,
    Nat.sub_add_cancel (Nat.pos_of_ne_zero hj), add_mul, one_mul]
  have hpos : 1 ≤ j * 2 ^ n := Nat.mul_pos (Nat.pos_of_ne_zero hj) (Nat.pow_pos (by norm_num))
  rw [Nat.dist_eq_sub_of_le_right (Nat.sub_le_sub_right (Nat.le_add_right _ _) 1),
    Nat.sub_add_comm hpos, Nat.add_sub_cancel_left]

private lemma isTreeLipschitzMap_doubleShiftMap_iterate (n : ℕ) :
    IsTreeLipschitzMap (hasse ℕ) (doubleShiftMap^[n]) := by
  rw [isTreeLipschitzMap_iff_bddAbove_parent isTree_hasse_nat 0]
  exact ⟨2 ^ n, by rintro _ ⟨⟨j, hj⟩, rfl⟩; exact (dist_doubleShiftMap_iterate_parent n hj).le⟩

private lemma treeLipschitzConst_doubleShiftMap_iterate (n : ℕ) :
    treeLipschitzConst (hasse ℕ) (doubleShiftMap^[n]) = (2 : ℝ) ^ n := by
  rw [treeLipschitzConst_eq_iSup_parent isTree_hasse_nat 0
    (isTreeLipschitzMap_doubleShiftMap_iterate n)]
  have : Nonempty {v : ℕ // v ≠ 0} := ⟨⟨1, one_ne_zero⟩⟩
  refine (iSup_congr fun ⟨j, hj⟩ ↦ ?_).trans ciSup_const
  rw [dist_doubleShiftMap_iterate_parent n hj]; norm_cast

/-- `doubleShiftMap` is a tree-Lipschitz self-map of `SimpleGraph.hasse ℕ`. -/
theorem isTreeLipschitzMap_doubleShiftMap : IsTreeLipschitzMap (hasse ℕ) doubleShiftMap := by
  simpa only [Function.iterate_one] using isTreeLipschitzMap_doubleShiftMap_iterate 1

/-- The tree-Lipschitz constant of `doubleShiftMap` on `SimpleGraph.hasse ℕ` equals `2`. -/
theorem treeLipschitzConst_doubleShiftMap :
    treeLipschitzConst (hasse ℕ) doubleShiftMap = 2 := by
  simpa only [Function.iterate_one, pow_one] using treeLipschitzConst_doubleShiftMap_iterate 1

/-- Mapping criterion showing `C_{doubleShiftMap}` preserves `LittleLipschitzSpace`. -/
theorem mapsTo_little_doubleShiftMap :
    ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (doubleShiftMap v.1) - f (doubleShiftMap (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦
          ‖f (doubleShiftMap v) - f (doubleShiftMap (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0) :=
  (mapsTo_little_iff_isTreeLipschitzMap_of_strictMono strictMono_doubleShiftMap
    (by simp : 0 < doubleShiftMap 0)).mpr isTreeLipschitzMap_doubleShiftMap

private lemma mapsTo_little_doubleShiftMap_iterate (n : ℕ) :
    ∀ f : LittleLipschitzSpace isTree_hasse_nat 0,
      BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖f (doubleShiftMap^[n] v.1) -
          f (doubleShiftMap^[n] (isTree_hasse_nat.treeParent 0 v.1))‖) ∧
      Tendsto (fun v : ℕ ↦
          ‖f (doubleShiftMap^[n] v) -
            f (doubleShiftMap^[n] (isTree_hasse_nat.treeParent 0 v))‖)
        (Filter.comap ((hasse ℕ).vertexLength 0) Filter.atTop) (𝓝 0) := by
  rcases n with _ | n
  · intro f
    exact ⟨(mapsTo_lipschitzSpace_iff_isTreeLipschitzMap isTree_hasse_nat 0 _).mpr
      (isTreeLipschitzMap_doubleShiftMap_iterate 0) f.toLipFun, f.tendsto_diff'⟩
  · have hpos : 0 < doubleShiftMap^[n + 1] 0 := by
      rw [doubleShiftMap_iterate, zero_add, one_mul]
      exact Nat.sub_pos_of_lt (one_lt_pow₀ (by norm_num : (1 : ℕ) < 2) (Nat.succ_ne_zero n))
    exact (mapsTo_little_iff_isTreeLipschitzMap_of_strictMono
      (strictMono_doubleShiftMap.iterate (n + 1)) hpos).mpr
      (isTreeLipschitzMap_doubleShiftMap_iterate (n + 1))

/-- Composition operator `C_φ` for `φ(j) = 2 * j + 1` on `LipschitzSpace isTree_hasse_nat 0`. -/
def doubleShiftCompLipCLM :
    LipschitzSpace isTree_hasse_nat 0 →L[ℂ] LipschitzSpace isTree_hasse_nat 0 :=
  compLipCLM isTree_hasse_nat 0 isTreeLipschitzMap_doubleShiftMap

/-- Unfolding identity for `doubleShiftCompLipCLM`. -/
theorem doubleShiftCompLipCLM_def :
    doubleShiftCompLipCLM =
      compLipCLM isTree_hasse_nat 0 isTreeLipschitzMap_doubleShiftMap := (rfl)

/-- Pointwise evaluation of `doubleShiftCompLipCLM`. -/
@[simp] theorem doubleShiftCompLipCLM_apply (f : LipschitzSpace isTree_hasse_nat 0) (v : ℕ) :
    doubleShiftCompLipCLM f v = f (doubleShiftMap v) := by
  rw [doubleShiftCompLipCLM_def, compLipCLM_apply]

/-- Composition operator `C_φ` for `φ(j) = 2 * j + 1` on `LittleLipschitzSpace`. -/
def doubleShiftCompLittleCLM :
    LittleLipschitzSpace isTree_hasse_nat 0 →L[ℂ] LittleLipschitzSpace isTree_hasse_nat 0 :=
  compLittleCLMOfMapsTo isTree_hasse_nat 0 doubleShiftMap mapsTo_little_doubleShiftMap

/-- Unfolding identity for `doubleShiftCompLittleCLM`. -/
theorem doubleShiftCompLittleCLM_def :
    doubleShiftCompLittleCLM =
      compLittleCLMOfMapsTo isTree_hasse_nat 0 doubleShiftMap mapsTo_little_doubleShiftMap :=
  (rfl)

/-- Pointwise evaluation of `doubleShiftCompLittleCLM`. -/
@[simp] theorem doubleShiftCompLittleCLM_apply (f : LittleLipschitzSpace isTree_hasse_nat 0)
    (v : ℕ) : doubleShiftCompLittleCLM f v = f (doubleShiftMap v) := by
  rw [doubleShiftCompLittleCLM_def, compLittleCLMOfMapsTo_apply]

/-- Conjugated operator `\hat{C_φ} = D ∘ C_φ ∘ D⁻¹` on `C₀(ℕ, ℂ)` for `φ(j) = 2 * j + 1`. -/
def doubleShiftCompConjC0 : C₀(ℕ, ℂ) →L[ℂ] C₀(ℕ, ℂ) :=
  compConjC0 isTree_hasse_nat 0 doubleShiftMap mapsTo_little_doubleShiftMap

/-- Unfolding identity for `doubleShiftCompConjC0`. -/
theorem doubleShiftCompConjC0_def :
    doubleShiftCompConjC0 =
      compConjC0 isTree_hasse_nat 0 doubleShiftMap mapsTo_little_doubleShiftMap := (rfl)

/-- Compatibility between `doubleShiftCompLittleCLM` and `doubleShiftCompLipCLM` under `toLip`. -/
theorem doubleShiftCompLipCLM_toLip (f : LittleLipschitzSpace isTree_hasse_nat 0) :
    doubleShiftCompLipCLM (LittleLipschitzSpace.toLip isTree_hasse_nat 0 f) =
      LittleLipschitzSpace.toLip isTree_hasse_nat 0 (doubleShiftCompLittleCLM f) := by
  ext v; simp

/-- Conjugacy intertwining `doubleShiftCompLittleCLM` and `doubleShiftCompConjC0`. -/
theorem littleLipschitzEquivC0_doubleShiftCompLittleCLM
    (f : LittleLipschitzSpace isTree_hasse_nat 0) :
    LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0 (doubleShiftCompLittleCLM f) =
      doubleShiftCompConjC0
        (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0 f) := by
  rw [doubleShiftCompLittleCLM_def, doubleShiftCompConjC0_def]
  exact littleLipschitzEquivC0_compLittleCLM isTree_hasse_nat 0 doubleShiftMap
    mapsTo_little_doubleShiftMap f

/-- Iterated pointwise evaluation `(doubleShiftCompLipCLM ^ n) f v = f (doubleShiftMap^[n] v)`. -/
theorem doubleShiftCompLipCLM_pow_apply (n : ℕ) (f : LipschitzSpace isTree_hasse_nat 0)
    (v : ℕ) : ((doubleShiftCompLipCLM ^ n) f) v = f (doubleShiftMap^[n] v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, doubleShiftCompLipCLM_apply,
      ih (doubleShiftMap v), ← Function.iterate_succ_apply]

/-- Iterated pointwise evaluation of `doubleShiftCompLittleCLM ^ n`. -/
theorem doubleShiftCompLittleCLM_pow_apply (n : ℕ) (f : LittleLipschitzSpace isTree_hasse_nat 0)
    (v : ℕ) : ((doubleShiftCompLittleCLM ^ n) f) v = f (doubleShiftMap^[n] v) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, doubleShiftCompLittleCLM_apply,
      ih (doubleShiftMap v), ← Function.iterate_succ_apply]

private lemma littleLipschitzEquivC0_doubleShiftCompLittleCLM_pow (n : ℕ)
    (f : LittleLipschitzSpace isTree_hasse_nat 0) :
    LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0
        ((doubleShiftCompLittleCLM ^ n) f) =
      (doubleShiftCompConjC0 ^ n)
        (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0 f) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      littleLipschitzEquivC0_doubleShiftCompLittleCLM, ih]

/-- Power norm formula `‖doubleShiftCompLipCLM ^ n‖ = 2 ^ n`. -/
theorem opNorm_doubleShiftCompLipCLM_pow (n : ℕ) :
    ‖doubleShiftCompLipCLM ^ n‖ = (2 : ℝ) ^ n := by
  have hpow : doubleShiftCompLipCLM ^ n =
      compLipCLM isTree_hasse_nat 0 (isTreeLipschitzMap_doubleShiftMap_iterate n) := by
    ext f v; rw [doubleShiftCompLipCLM_pow_apply, compLipCLM_apply]
  rw [hpow, opNorm_compLipCLM, vertexLength_hasse_nat, doubleShiftMap_iterate, zero_add, one_mul,
    treeLipschitzConst_doubleShiftMap_iterate,
    show (1 : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n by
      rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))]; push_cast; ring,
    max_self]

/-- Power norm formula `‖doubleShiftCompLittleCLM ^ n‖ = 2 ^ n`. -/
theorem opNorm_doubleShiftCompLittleCLM_pow (n : ℕ) :
    ‖doubleShiftCompLittleCLM ^ n‖ = (2 : ℝ) ^ n := by
  have hpow : doubleShiftCompLittleCLM ^ n =
      compLittleCLMOfMapsTo isTree_hasse_nat 0 (doubleShiftMap^[n])
        (mapsTo_little_doubleShiftMap_iterate n) := by
    ext f v; rw [doubleShiftCompLittleCLM_pow_apply, compLittleCLMOfMapsTo_apply]
  rw [hpow, opNorm_compLittleCLM, vertexLength_hasse_nat, doubleShiftMap_iterate, zero_add,
    one_mul, treeLipschitzConst_doubleShiftMap_iterate,
    show (1 : ℝ) + ((2 ^ n - 1 : ℕ) : ℝ) = (2 : ℝ) ^ n by
      rw [Nat.cast_sub (Nat.one_le_pow n 2 (by norm_num))]; push_cast; ring,
    max_self]

/-- Power norm formula `‖doubleShiftCompConjC0 ^ n‖ = 2 ^ n`. -/
theorem opNorm_doubleShiftCompConjC0_pow (n : ℕ) :
    ‖doubleShiftCompConjC0 ^ n‖ = (2 : ℝ) ^ n := by
  rw [← opNorm_doubleShiftCompLittleCLM_pow n]
  let e := LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x ↦ by
      have hx := littleLipschitzEquivC0_doubleShiftCompLittleCLM_pow n (e.symm x)
      rw [show e (e.symm x) = x from e.apply_symm_apply x] at hx
      rw [← hx, e.norm_map, ← e.symm.norm_map x]
      exact (doubleShiftCompLittleCLM ^ n).le_opNorm (e.symm x))
    (ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ by
      rw [← e.norm_map ((doubleShiftCompLittleCLM ^ n) f),
        littleLipschitzEquivC0_doubleShiftCompLittleCLM_pow, ← e.norm_map f]
      exact (doubleShiftCompConjC0 ^ n).le_opNorm (e f))

/-- Operator norm `‖doubleShiftCompLipCLM‖ = 2`. -/
theorem opNorm_doubleShiftCompLipCLM : ‖doubleShiftCompLipCLM‖ = 2 := by
  simpa only [pow_one] using opNorm_doubleShiftCompLipCLM_pow 1

/-- Operator norm `‖doubleShiftCompLittleCLM‖ = 2`. -/
theorem opNorm_doubleShiftCompLittleCLM : ‖doubleShiftCompLittleCLM‖ = 2 := by
  simpa only [pow_one] using opNorm_doubleShiftCompLittleCLM_pow 1

/-- Operator norm `‖doubleShiftCompConjC0‖ = 2`. -/
theorem opNorm_doubleShiftCompConjC0 : ‖doubleShiftCompConjC0‖ = 2 := by
  simpa only [pow_one] using opNorm_doubleShiftCompConjC0_pow 1

/-- Conjugated power `((doubleShiftCompConjC0 ^ n) x) j = ∑_{k ∈ [j2^n, (j+1)2^n)} x k`. -/
theorem doubleShiftCompConjC0_pow_apply (n : ℕ) (x : C₀(ℕ, ℂ)) (j : ℕ) :
    ((doubleShiftCompConjC0 ^ n) x) j =
      ∑ k ∈ Finset.Ico (j * 2 ^ n) ((j + 1) * 2 ^ n), x k := by
  rw [doubleShiftCompConjC0_def,
    compConjC0_hasse_nat_pow_apply strictMono_doubleShiftMap mapsTo_little_doubleShiftMap]
  congr 1
  rcases j with _ | j
  · rw [accumBlockStart_zero, doubleShiftMap_iterate, zero_mul, zero_add, one_mul,
      ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      Nat.sub_add_cancel (Nat.one_le_pow n 2 (by norm_num))]
  · have hpos1 : 1 ≤ (j + 1) * 2 ^ n :=
      Nat.mul_pos (Nat.succ_pos j) (Nat.pow_pos (by norm_num))
    have hpos2 : 1 ≤ (j + 1 + 1) * 2 ^ n :=
      Nat.mul_pos (Nat.succ_pos (j + 1)) (Nat.pow_pos (by norm_num))
    rw [accumBlockStart_succ, doubleShiftMap_iterate, doubleShiftMap_iterate,
      ← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
      Nat.sub_add_cancel hpos1, Nat.sub_add_cancel hpos2]

/-- Two-term formula `doubleShiftCompConjC0 x i = x (2 * i) + x (2 * i + 1)`. -/
@[simp] theorem doubleShiftCompConjC0_apply (x : C₀(ℕ, ℂ)) (i : ℕ) :
    doubleShiftCompConjC0 x i = x (2 * i) + x (2 * i + 1) := by
  have h1 := doubleShiftCompConjC0_pow_apply 1 x i
  rw [pow_one, pow_one, add_mul, one_mul, mul_comm i 2] at h1
  rw [h1, show 2 * i + 2 = (2 * i + 1) + 1 by omega, Finset.sum_Ico_succ_top (by omega),
    Finset.sum_Ico_succ_top (by omega), Finset.Ico_self, Finset.sum_empty, zero_add]

/-- Matrix entries of `accumShiftMatrix doubleShiftMap` (`1` for `j = 2 * i` or `2 * i + 1`). -/
theorem accumShiftMatrix_doubleShiftMap (i j : ℕ) :
    accumShiftMatrix doubleShiftMap i j = if j = 2 * i ∨ j = 2 * i + 1 then 1 else 0 := by
  rw [accumShiftMatrix_apply]; congr 1; apply propext
  rcases i with _ | i
  · simp [accumBlockStart_zero, doubleShiftMap_apply]; omega
  · rw [accumBlockStart_succ, Function.iterate_one, doubleShiftMap_apply, doubleShiftMap_apply]
    omega

/-- Infinite-matrix series formula `doubleShiftCompConjC0 x i = ∑' j, A_φ(i, j) * x j`. -/
theorem doubleShiftCompConjC0_apply_eq_tsum (x : C₀(ℕ, ℂ)) (i : ℕ) :
    doubleShiftCompConjC0 x i = ∑' j : ℕ, accumShiftMatrix doubleShiftMap i j * x j := by
  rw [doubleShiftCompConjC0_def]
  exact compConjC0_hasse_nat_apply_eq_tsum strictMono_doubleShiftMap mapsTo_little_doubleShiftMap
    x i

end DoubleShiftSymbolAndNorms

section DoubleShiftSpectrum

/-- Eigenvector sequence `x^{(λ)}`: `x_0 = 1`, `x_j = (λ / 2)^(Nat.log 2 j) * (λ - 1)`. -/
def doubleShiftEigVec (lam : ℂ) (j : ℕ) : ℂ :=
  if j = 0 then 1 else (lam / 2) ^ Nat.log 2 j * (lam - 1)

/-- Definitional unfolding of `doubleShiftEigVec`. -/
theorem doubleShiftEigVec_def (lam : ℂ) (j : ℕ) :
    doubleShiftEigVec lam j = if j = 0 then 1 else (lam / 2) ^ Nat.log 2 j * (lam - 1) := (rfl)

/-- Value of `doubleShiftEigVec` at `0`. -/
@[simp] theorem doubleShiftEigVec_zero (lam : ℂ) : doubleShiftEigVec lam 0 = 1 := by
  simp [doubleShiftEigVec_def]

/-- Value of `doubleShiftEigVec` at positive indices `j ≠ 0`. -/
theorem doubleShiftEigVec_of_ne_zero (lam : ℂ) {j : ℕ} (hj : j ≠ 0) :
    doubleShiftEigVec lam j = (lam / 2) ^ Nat.log 2 j * (lam - 1) := by
  rw [doubleShiftEigVec_def, ite_eq_right_iff.mpr fun h ↦ absurd h hj]

private lemma nat_log_two_mul_add_one {i : ℕ} (hi : i ≠ 0) :
    Nat.log 2 (2 * i + 1) = Nat.log 2 i + 1 := by
  refine Nat.log_eq_of_pow_le_of_lt_pow ?_ ?_
  · have h1 := Nat.pow_log_le_self 2 hi; rw [pow_succ']; omega
  · have h2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) i; rw [pow_succ']; omega

private lemma doubleShiftEigVec_block_sum (lam : ℂ) (i : ℕ) :
    doubleShiftEigVec lam (2 * i) + doubleShiftEigVec lam (2 * i + 1) =
      lam * doubleShiftEigVec lam i := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp [doubleShiftEigVec_of_ne_zero lam one_ne_zero]
  · have hlog : Nat.log 2 (2 * i) = Nat.log 2 i + 1 := by
      rw [mul_comm 2 i]; exact Nat.log_mul_base (by norm_num) hi
    rw [doubleShiftEigVec_of_ne_zero lam (by omega), doubleShiftEigVec_of_ne_zero lam (by omega),
      doubleShiftEigVec_of_ne_zero lam hi, hlog, nat_log_two_mul_add_one hi, pow_succ']
    ring

/-- Whenever `‖lam‖ < 2`, `doubleShiftEigVec lam` vanishes at infinity on `ℕ`. -/
theorem tendsto_doubleShiftEigVec_cofinite {lam : ℂ} (hlam : ‖lam‖ < 2) :
    Tendsto (doubleShiftEigVec lam) Filter.cofinite (𝓝 0) := by
  rw [Nat.cofinite_eq_atTop, tendsto_zero_iff_norm_tendsto_zero]
  have hnorm_lt : ‖lam / 2‖ < 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
  have hlog : Tendsto (Nat.log 2) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦
      ⟨2 ^ b, fun _ hn ↦ Nat.le_log_of_pow_le (by norm_num) hn⟩
  have hpow : Tendsto (fun j : ℕ ↦ ‖lam / 2‖ ^ Nat.log 2 j * ‖lam - 1‖) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hnorm_lt).comp hlog).mul_const
        ‖lam - 1‖
  refine hpow.congr' ((Filter.eventually_ge_atTop 1).mono fun j hj ↦ ?_)
  dsimp only; rw [doubleShiftEigVec_of_ne_zero lam (by omega), norm_mul, norm_pow]

/-- Explicit eigenvector of `doubleShiftCompConjC0` in `C₀(ℕ, ℂ)` for `‖lam‖ < 2`. -/
def doubleShiftEigVecC0 {lam : ℂ} (hlam : ‖lam‖ < 2) : C₀(ℕ, ℂ) :=
  ZeroAtInftyContinuousMap.mkOfDiscrete (doubleShiftEigVec lam)
    (tendsto_doubleShiftEigVec_cofinite hlam)

/-- Pointwise evaluation of `doubleShiftEigVecC0`. -/
@[simp] theorem doubleShiftEigVecC0_apply {lam : ℂ} (hlam : ‖lam‖ < 2) (j : ℕ) :
    doubleShiftEigVecC0 hlam j = doubleShiftEigVec lam j := by
  rw [doubleShiftEigVecC0, ZeroAtInftyContinuousMap.coe_mkOfDiscrete]

/-- Nonvanishing of `doubleShiftEigVecC0`. -/
theorem doubleShiftEigVecC0_ne_zero {lam : ℂ} (hlam : ‖lam‖ < 2) :
    doubleShiftEigVecC0 hlam ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun x : C₀(ℕ, ℂ) ↦ x 0) h; simp at h0

/-- Eigenvalue equation `doubleShiftCompConjC0 (doubleShiftEigVecC0 hlam) = lam • ...`. -/
theorem doubleShiftCompConjC0_doubleShiftEigVecC0 {lam : ℂ} (hlam : ‖lam‖ < 2) :
    doubleShiftCompConjC0 (doubleShiftEigVecC0 hlam) = lam • doubleShiftEigVecC0 hlam := by
  ext i
  rw [doubleShiftCompConjC0_apply, _root_.smul_apply, smul_eq_mul, doubleShiftEigVecC0_apply,
    doubleShiftEigVecC0_apply, doubleShiftEigVecC0_apply, doubleShiftEigVec_block_sum]

/-- Explicit eigenvector of `doubleShiftCompLittleCLM` for `‖lam‖ < 2`. -/
def doubleShiftEigVecLittle {lam : ℂ} (hlam : ‖lam‖ < 2) :
    LittleLipschitzSpace isTree_hasse_nat 0 :=
  (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0).symm (doubleShiftEigVecC0 hlam)

/-- Nonvanishing of `doubleShiftEigVecLittle`. -/
theorem doubleShiftEigVecLittle_ne_zero {lam : ℂ} (hlam : ‖lam‖ < 2) :
    doubleShiftEigVecLittle hlam ≠ 0 := fun h ↦
  doubleShiftEigVecC0_ne_zero hlam <| by
    simpa [doubleShiftEigVecLittle] using
      congrArg (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0) h

/-- Eigenvalue equation `doubleShiftCompLittleCLM (doubleShiftEigVecLittle hlam) = lam • ...`. -/
theorem doubleShiftCompLittleCLM_doubleShiftEigVecLittle {lam : ℂ} (hlam : ‖lam‖ < 2) :
    doubleShiftCompLittleCLM (doubleShiftEigVecLittle hlam) =
      lam • doubleShiftEigVecLittle hlam := by
  apply (LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0).injective
  rw [littleLipschitzEquivC0_doubleShiftCompLittleCLM, map_smul]
  simp only [doubleShiftEigVecLittle, LinearIsometryEquiv.apply_symm_apply,
    doubleShiftCompConjC0_doubleShiftEigVecC0]

/-- No scalar `mu` with `2 ≤ ‖mu‖` is an eigenvalue of `doubleShiftCompConjC0` on `C₀(ℕ, ℂ)`. -/
theorem not_eigenvalue_doubleShiftCompConjC0_of_two_le_norm {mu : ℂ} (hmu : 2 ≤ ‖mu‖)
    {x : C₀(ℕ, ℂ)} (hx : doubleShiftCompConjC0 x = mu • x) : x = 0 := by
  by_contra hx0
  have heq : ∀ i : ℕ, x (2 * i) + x (2 * i + 1) = mu * x i := fun i ↦ by
    simpa only [doubleShiftCompConjC0_apply, _root_.smul_apply, smul_eq_mul] using
      congrArg (fun z : C₀(ℕ, ℂ) ↦ z i) hx
  by_cases hpos : ∃ i₀ : ℕ, 1 ≤ i₀ ∧ x i₀ ≠ 0
  · obtain ⟨i₀, hi₀1, hi₀x⟩ := hpos
    have hstep : ∀ i : ℕ, ‖x i‖ ≤ max ‖x (2 * i)‖ ‖x (2 * i + 1)‖ := fun i ↦ by
      have h1 : 2 * ‖x i‖ ≤ ‖mu‖ * ‖x i‖ := mul_le_mul_of_nonneg_right hmu (norm_nonneg _)
      have h2 : ‖mu‖ * ‖x i‖ ≤ ‖x (2 * i)‖ + ‖x (2 * i + 1)‖ := by
        rw [← norm_mul, ← heq i]; exact norm_add_le _ _
      linarith [le_max_left ‖x (2 * i)‖ ‖x (2 * i + 1)‖,
        le_max_right ‖x (2 * i)‖ ‖x (2 * i + 1)‖]
    let step : ℕ → ℕ := fun i ↦ if ‖x (2 * i + 1)‖ ≤ ‖x (2 * i)‖ then 2 * i else 2 * i + 1
    let seq : ℕ → ℕ := fun n ↦ step^[n] i₀
    have hseq_ge : ∀ n : ℕ, 1 ≤ seq n ∧ n + 1 ≤ seq n := fun n ↦ by
      induction n with
      | zero => exact ⟨hi₀1, hi₀1⟩
      | succ n ih =>
        rw [show seq (n + 1) = step (seq n) from Function.iterate_succ_apply' step n i₀]
        dsimp only [step]; split_ifs <;> omega
    have hseq_norm : ∀ n : ℕ, ‖x i₀‖ ≤ ‖x (seq n)‖ := fun n ↦ by
      induction n with
      | zero => simp [seq]
      | succ n ih =>
        rw [show seq (n + 1) = step (seq n) from Function.iterate_succ_apply' step n i₀]
        dsimp only [step]; have hs := hstep (seq n); split_ifs with hle
        · exact ih.trans (hs.trans (max_le le_rfl hle))
        · exact ih.trans (hs.trans (max_le (not_le.mp hle).le le_rfl))
    have htend_seq : Tendsto seq atTop atTop :=
      tendsto_atTop_atTop.mpr fun N ↦ ⟨N, fun n hn ↦ by have := (hseq_ge n).2; omega⟩
    have htend_norm : Tendsto (fun n : ℕ ↦ ‖x (seq n)‖) atTop (𝓝 0) :=
      (tendsto_zero_iff_norm_tendsto_zero.mp
        (Nat.cofinite_eq_atTop ▸ x.tendsto_cofinite)).comp htend_seq
    exact (norm_pos_iff.mpr hi₀x).not_ge
      (ge_of_tendsto htend_norm (Filter.Eventually.of_forall hseq_norm))
  · push Not at hpos
    have hx_zero : x 0 ≠ 0 := fun h0 ↦ hx0 <| by
      ext j; rcases j with _ | j; exacts [h0, hpos (j + 1) (Nat.succ_pos j)]
    have hmu1 : x 0 = mu * x 0 := by
      have h0 := heq 0; rwa [mul_zero, zero_add, hpos 1 le_rfl, add_zero] at h0
    have hmu_eq : mu = 1 :=
      (sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hmu1 :
        (1 - mu) * x 0 = 0)).resolve_right hx_zero)).symm
    rw [hmu_eq, norm_one] at hmu; norm_num at hmu

/-- No scalar `mu` with `2 ≤ ‖mu‖` is an eigenvalue of `doubleShiftCompLittleCLM`. -/
theorem not_eigenvalue_doubleShiftCompLittle_of_two_le_norm {mu : ℂ} (hmu : 2 ≤ ‖mu‖)
    {f : LittleLipschitzSpace isTree_hasse_nat 0}
    (hf : doubleShiftCompLittleCLM f = mu • f) : f = 0 := by
  let e := LittleLipschitzSpace.littleLipschitzEquivC0 isTree_hasse_nat 0
  have hconj : doubleShiftCompConjC0 (e f) = mu • e f := by
    rw [← littleLipschitzEquivC0_doubleShiftCompLittleCLM, hf, map_smul]
  exact e.injective ((not_eigenvalue_doubleShiftCompConjC0_of_two_le_norm hmu hconj).trans
    (map_zero e).symm)

/-- Point spectrum of `doubleShiftCompLittleCLM` on `LittleLipschitzSpace`: `σ_p(C_φ) = 2\DD`. -/
theorem pointSpectrum_doubleShiftCompLittleCLM :
    {lam : ℂ | ∃ f : LittleLipschitzSpace isTree_hasse_nat 0,
        f ≠ 0 ∧ doubleShiftCompLittleCLM f = lam • f} =
      Metric.ball (0 : ℂ) 2 := by
  ext lam; simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  refine ⟨fun ⟨f, hf0, hf⟩ ↦ by_contra fun hle ↦
    hf0 (not_eigenvalue_doubleShiftCompLittle_of_two_le_norm (not_lt.mp hle) hf), fun hlam ↦
    ⟨doubleShiftEigVecLittle hlam, doubleShiftEigVecLittle_ne_zero hlam,
      doubleShiftCompLittleCLM_doubleShiftEigVecLittle hlam⟩⟩

/-- Eigenvalue characterization for `doubleShiftCompLittleCLM`. -/
theorem hasEigenvalue_doubleShiftCompLittleCLM_iff (lam : ℂ) :
    Module.End.HasEigenvalue doubleShiftCompLittleCLM.toLinearMap lam ↔
      lam ∈ Metric.ball (0 : ℂ) 2 := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff,
    ← pointSpectrum_doubleShiftCompLittleCLM]
  simp only [Module.End.mem_genEigenspace_one, ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq]
  exact ⟨fun ⟨f, hf, hf0⟩ ↦ ⟨f, hf0, hf⟩, fun ⟨f, hf0, hf⟩ ↦ ⟨f, hf, hf0⟩⟩

/-- Point spectrum of `doubleShiftCompConjC0` on `C₀(ℕ, ℂ)`: `σ_p(\hat{C_φ}) = 2\DD`. -/
theorem pointSpectrum_doubleShiftCompConjC0 :
    {lam : ℂ | ∃ x : C₀(ℕ, ℂ), x ≠ 0 ∧ doubleShiftCompConjC0 x = lam • x} =
      Metric.ball (0 : ℂ) 2 := by
  ext lam; simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ by_contra fun hle ↦
    hx0 (not_eigenvalue_doubleShiftCompConjC0_of_two_le_norm (not_lt.mp hle) hx), fun hlam ↦
    ⟨doubleShiftEigVecC0 hlam, doubleShiftEigVecC0_ne_zero hlam,
      doubleShiftCompConjC0_doubleShiftEigVecC0 hlam⟩⟩

/-- Eigenvalue characterization for `doubleShiftCompConjC0`. -/
theorem hasEigenvalue_doubleShiftCompConjC0_iff (lam : ℂ) :
    Module.End.HasEigenvalue doubleShiftCompConjC0.toLinearMap lam ↔
      lam ∈ Metric.ball (0 : ℂ) 2 := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff, ← pointSpectrum_doubleShiftCompConjC0]
  simp only [Module.End.mem_genEigenspace_one, ContinuousLinearMap.coe_coe, Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, hx0⟩ ↦ ⟨x, hx0, hx⟩, fun ⟨x, hx0, hx⟩ ↦ ⟨x, hx, hx0⟩⟩

private lemma mem_spectrum_of_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T : E →L[ℂ] E) {lam : ℂ} {f : E} (hf0 : f ≠ 0) (hf : T f = lam • f) :
    lam ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]; intro hunit; let u := hunit.unit
  have hzero : (u : E →L[ℂ] E) f = 0 := by
    change (algebraMap ℂ (E →L[ℂ] E) lam - T) f = 0
    rw [_root_.sub_apply, Algebra.algebraMap_eq_smul_one, _root_.smul_apply,
      one_apply_eq_self, hf, sub_self]
  have hf_eq : f = 0 := by
    calc f = (1 : E →L[ℂ] E) f := (one_apply_eq_self f).symm
      _ = ((↑(u⁻¹ * u) : E →L[ℂ] E) f) := by rw [inv_mul_cancel, Units.val_one]
      _ = (((↑u⁻¹ : E →L[ℂ] E) * (u : E →L[ℂ] E)) f) := by rw [Units.val_mul]
      _ = (↑u⁻¹ : E →L[ℂ] E) ((u : E →L[ℂ] E) f) := mul_apply_eq_comp _ _ _
      _ = 0 := by rw [hzero, map_zero]
  exact hf0 hf_eq

/-- Spectrum of `doubleShiftCompLittleCLM` on `LittleLipschitzSpace`: `σ(C_φ) = 2\cl{\DD}`. -/
theorem spectrum_doubleShiftCompLittleCLM :
    spectrum ℂ doubleShiftCompLittleCLM = Metric.closedBall (0 : ℂ) 2 := by
  have _ : Nontrivial (LittleLipschitzSpace isTree_hasse_nat 0) :=
    ⟨⟨doubleShiftEigVecLittle (by norm_num : ‖(0 : ℂ)‖ < 2), 0,
      doubleShiftEigVecLittle_ne_zero _⟩⟩
  refine le_antisymm (by simpa only [opNorm_doubleShiftCompLittleCLM] using
      spectrum.subset_closedBall_norm doubleShiftCompLittleCLM) ?_
  have hball : Metric.ball (0 : ℂ) 2 ⊆ spectrum ℂ doubleShiftCompLittleCLM := fun lam hlam ↦
    mem_spectrum_of_eigenvector doubleShiftCompLittleCLM
      (doubleShiftEigVecLittle_ne_zero (by rwa [Metric.mem_ball, dist_zero_right] at hlam))
      (doubleShiftCompLittleCLM_doubleShiftEigVecLittle _)
  rw [← _root_.closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)]
  exact (spectrum.isClosed doubleShiftCompLittleCLM).closure_subset_iff.mpr hball

/-- Full spectrum of `doubleShiftCompConjC0` on `C₀(ℕ, ℂ)`: `σ(\hat{C_φ}) = 2\cl{\DD}`. -/
theorem spectrum_doubleShiftCompConjC0 :
    spectrum ℂ doubleShiftCompConjC0 = Metric.closedBall (0 : ℂ) 2 := by
  have _ : Nontrivial C₀(ℕ, ℂ) :=
    ⟨⟨doubleShiftEigVecC0 (by norm_num : ‖(0 : ℂ)‖ < 2), 0, doubleShiftEigVecC0_ne_zero _⟩⟩
  refine le_antisymm (by simpa only [opNorm_doubleShiftCompConjC0] using
      spectrum.subset_closedBall_norm doubleShiftCompConjC0) ?_
  have hball : Metric.ball (0 : ℂ) 2 ⊆ spectrum ℂ doubleShiftCompConjC0 := fun lam hlam ↦
    mem_spectrum_of_eigenvector doubleShiftCompConjC0
      (doubleShiftEigVecC0_ne_zero (by rwa [Metric.mem_ball, dist_zero_right] at hlam))
      (doubleShiftCompConjC0_doubleShiftEigVecC0 _)
  rw [← _root_.closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)]
  exact (spectrum.isClosed doubleShiftCompConjC0).closure_subset_iff.mpr hball

/-- Full spectrum of `doubleShiftCompLipCLM` on `LipschitzSpace`: `σ(C_φ) = 2\cl{\DD}`. -/
theorem spectrum_doubleShiftCompLipCLM :
    spectrum ℂ doubleShiftCompLipCLM = Metric.closedBall (0 : ℂ) 2 := by
  have _ : Nontrivial (LipschitzSpace isTree_hasse_nat 0) :=
    ⟨⟨LittleLipschitzSpace.toLip isTree_hasse_nat 0
        (doubleShiftEigVecLittle (by norm_num : ‖(0 : ℂ)‖ < 2)), 0, fun h ↦
      doubleShiftEigVecLittle_ne_zero _ (LittleLipschitzSpace.toLipFun_injective h)⟩⟩
  refine le_antisymm (by simpa only [opNorm_doubleShiftCompLipCLM] using
      spectrum.subset_closedBall_norm doubleShiftCompLipCLM) ?_
  have hball : Metric.ball (0 : ℂ) 2 ⊆ spectrum ℂ doubleShiftCompLipCLM := fun lam hlam ↦ by
    have hlam' : ‖lam‖ < 2 := by rwa [Metric.mem_ball, dist_zero_right] at hlam
    refine mem_spectrum_of_eigenvector doubleShiftCompLipCLM
      (f := LittleLipschitzSpace.toLip isTree_hasse_nat 0 (doubleShiftEigVecLittle hlam'))
      (fun h ↦ doubleShiftEigVecLittle_ne_zero hlam'
        (LittleLipschitzSpace.toLipFun_injective h)) ?_
    rw [doubleShiftCompLipCLM_toLip, doubleShiftCompLittleCLM_doubleShiftEigVecLittle, map_smul]
  rw [← _root_.closure_ball (0 : ℂ) (by norm_num : (2 : ℝ) ≠ 0)]
  exact (spectrum.isClosed doubleShiftCompLipCLM).closure_subset_iff.mpr hball

private lemma spectralRadius_eq_two_of_spectrum_eq_closedBall {A : Type*} [NormedRing A]
    [NormedAlgebra ℂ A] [CompleteSpace A] {a : A} (hnorm : ‖a‖ = 2)
    (hspec : spectrum ℂ a = Metric.closedBall (0 : ℂ) 2) :
    spectralRadius ℂ a = 2 := by
  refine le_antisymm ?_ ?_
  · refine (spectralRadius_le_nnNorm a).trans ?_
    have hnn : ‖a‖₊ = (2 : ℝ≥0) := NNReal.coe_injective (by simpa using hnorm)
    rw [hnn]; norm_num
  · rw [spectralRadius_eq_of_unital]
    have h2 : (2 : ℂ) ∈ spectrum ℂ a := by rw [hspec]; simp
    exact le_trans (by norm_num) (le_iSup₂ (2 : ℂ) h2)

/-- Spectral radius of `doubleShiftCompLittleCLM` equals `2`. -/
theorem spectralRadius_doubleShiftCompLittleCLM :
    spectralRadius ℂ doubleShiftCompLittleCLM = 2 :=
  spectralRadius_eq_two_of_spectrum_eq_closedBall
    opNorm_doubleShiftCompLittleCLM spectrum_doubleShiftCompLittleCLM

/-- Spectral radius of `doubleShiftCompConjC0` equals `2`. -/
theorem spectralRadius_doubleShiftCompConjC0 :
    spectralRadius ℂ doubleShiftCompConjC0 = 2 :=
  spectralRadius_eq_two_of_spectrum_eq_closedBall
    opNorm_doubleShiftCompConjC0 spectrum_doubleShiftCompConjC0

/-- Spectral radius of `doubleShiftCompLipCLM` equals `2`. -/
theorem spectralRadius_doubleShiftCompLipCLM :
    spectralRadius ℂ doubleShiftCompLipCLM = 2 :=
  spectralRadius_eq_two_of_spectrum_eq_closedBall
    opNorm_doubleShiftCompLipCLM spectrum_doubleShiftCompLipCLM

end DoubleShiftSpectrum

section DoubleShiftDynamics

/-- Step distance `(hasse ℕ).dist (doubleShiftMap j) (doubleShiftMap (j - 1)) = 2` for `1 ≤ j`. -/
theorem dist_doubleShiftMap_parent {j : ℕ} (hj : 1 ≤ j) :
    (hasse ℕ).dist (doubleShiftMap j) (doubleShiftMap (j - 1)) = 2 := by
  rw [dist_hasse_nat, doubleShiftMap_apply, doubleShiftMap_apply, Nat.dist]; omega

/-- `doubleShiftCompLittleCLM` satisfies the Frequent Hypercyclicity Criterion. -/
theorem satisfiesFrequentHypercyclicityCriterion_doubleShiftCompLittle :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion doubleShiftCompLittleCLM := by
  have htfae := strictMono_compLittle_hasse_nat_tfae strictMono_doubleShiftMap
    (by simp : 0 < doubleShiftMap 0) mapsTo_little_doubleShiftMap
  rw [← doubleShiftCompLittleCLM_def] at htfae
  refine (htfae.out 5 1).mp fun j hj ↦ ?_
  refine ⟨1, le_rfl, ?_⟩
  rw [Function.iterate_one, dist_doubleShiftMap_parent hj]

/-- `doubleShiftCompConjC0` satisfies the Frequent Hypercyclicity Criterion. -/
theorem satisfiesFrequentHypercyclicityCriterion_doubleShiftCompConjC0 :
    Dynamics.SatisfiesFrequentHypercyclicityCriterion doubleShiftCompConjC0 := by
  rw [doubleShiftCompConjC0_def, satisfiesFrequentHypercyclicityCriterion_compConjC0_iff,
    ← doubleShiftCompLittleCLM_def]
  exact satisfiesFrequentHypercyclicityCriterion_doubleShiftCompLittle

/-- `doubleShiftCompLittleCLM` is frequently hypercyclic, hypercyclic, Devaney chaotic, and
topologically mixing. -/
theorem dynamical_properties_doubleShiftCompLittle :
    Dynamics.IsFrequentlyHypercyclic doubleShiftCompLittleCLM ∧
      Dynamics.IsHypercyclic doubleShiftCompLittleCLM ∧
      Dynamics.IsDevaneyChaotic ⇑doubleShiftCompLittleCLM ∧
      Dynamics.IsTopologicallyMixing ⇑doubleShiftCompLittleCLM := by
  have _ : TopologicalSpace.SeparableSpace (LittleLipschitzSpace isTree_hasse_nat 0) :=
    LittleLipschitzSpace.separableSpace_littleLipschitzSpace isTree_hasse_nat 0
  have hprops := dynamical_properties_of_satisfiesFrequentHypercyclicityCriterion_compLittle
    doubleShiftMap mapsTo_little_doubleShiftMap
    satisfiesFrequentHypercyclicityCriterion_doubleShiftCompLittle
  rw [← doubleShiftCompLittleCLM_def] at hprops
  exact ⟨hprops.1, satisfiesFrequentHypercyclicityCriterion_doubleShiftCompLittle.isHypercyclic,
    hprops.2.1, hprops.2.2⟩

/-- `doubleShiftCompLittleCLM` is frequently hypercyclic. -/
theorem isFrequentlyHypercyclic_doubleShiftCompLittle :
    Dynamics.IsFrequentlyHypercyclic doubleShiftCompLittleCLM :=
  dynamical_properties_doubleShiftCompLittle.1

/-- `doubleShiftCompLittleCLM` is hypercyclic. -/
theorem isHypercyclic_doubleShiftCompLittle :
    Dynamics.IsHypercyclic doubleShiftCompLittleCLM :=
  dynamical_properties_doubleShiftCompLittle.2.1

/-- `doubleShiftCompLittleCLM` is Devaney chaotic. -/
theorem isDevaneyChaotic_doubleShiftCompLittle :
    Dynamics.IsDevaneyChaotic ⇑doubleShiftCompLittleCLM :=
  dynamical_properties_doubleShiftCompLittle.2.2.1

/-- `doubleShiftCompLittleCLM` is topologically mixing. -/
theorem isTopologicallyMixing_doubleShiftCompLittle :
    Dynamics.IsTopologicallyMixing ⇑doubleShiftCompLittleCLM :=
  dynamical_properties_doubleShiftCompLittle.2.2.2

end DoubleShiftDynamics

section DoubleShiftErratum2

/-- Explicit `2`-eigenvector `j ↦ (j + 1 : ℂ)` in `LipschitzSpace`. -/
def doubleShiftLipEigenTwo : LipschitzSpace isTree_hasse_nat 0 where
  toFun j := (j + 1 : ℂ)
  bddAbove_diff' := ⟨1, by
    rintro _ ⟨⟨j, hj⟩, rfl⟩
    dsimp only; rw [treeParent_hasse_nat hj]
    have hsub : ((j : ℂ) + 1) - (((j - 1 : ℕ) : ℂ) + 1) = 1 := by
      rw [Nat.cast_sub (Nat.pos_of_ne_zero hj), Nat.cast_one]; ring
    rw [hsub, norm_one]⟩

/-- Pointwise evaluation of `doubleShiftLipEigenTwo`. -/
@[simp] theorem doubleShiftLipEigenTwo_apply (j : ℕ) : doubleShiftLipEigenTwo j = (j + 1 : ℂ) :=
  (rfl)

/-- `doubleShiftLipEigenTwo` is nonzero. -/
theorem doubleShiftLipEigenTwo_ne_zero : doubleShiftLipEigenTwo ≠ 0 := fun h ↦ by
  have h0 := congrArg (fun f : LipschitzSpace isTree_hasse_nat 0 ↦ f 0) h; simp at h0

/-- Non-vacuity of the Erratum 2 hypotheses on `(hasse ℕ, 0)` with `doubleShiftMap`. -/
theorem erratum2_hypotheses_nonempty :
    IsPaperRootedTree (hasse ℕ) isTree_hasse_nat 0 ∧ StrictMono doubleShiftMap ∧
      0 < doubleShiftMap 0 ∧ IsTreeLipschitzMap (hasse ℕ) doubleShiftMap ∧
      Nontrivial (LipschitzSpace isTree_hasse_nat 0) :=
  ⟨isPaperRootedTree_hasse_nat, strictMono_doubleShiftMap, by simp,
    isTreeLipschitzMap_doubleShiftMap,
    ⟨⟨doubleShiftLipEigenTwo, 0, doubleShiftLipEigenTwo_ne_zero⟩⟩⟩

/-- Eigenvalue equation `doubleShiftCompLipCLM doubleShiftLipEigenTwo = 2 • ...`. -/
theorem doubleShiftCompLipCLM_doubleShiftLipEigenTwo :
    doubleShiftCompLipCLM doubleShiftLipEigenTwo = (2 : ℂ) • doubleShiftLipEigenTwo := by
  ext j
  simp only [doubleShiftCompLipCLM_apply, doubleShiftMap_apply, doubleShiftLipEigenTwo_apply,
    LipschitzSpace.smul_apply, smul_eq_mul]
  push_cast; ring

/-- Erratum 2: `2` is an eigenvalue of `doubleShiftCompLipCLM` on `LipschitzSpace`. -/
theorem erratum2_two_is_eigenvalue_doubleShiftCompLipCLM :
    (2 : ℂ) ∈ {lam : ℂ | ∃ f : LipschitzSpace isTree_hasse_nat 0,
      f ≠ 0 ∧ doubleShiftCompLipCLM f = lam • f} :=
  ⟨doubleShiftLipEigenTwo, doubleShiftLipEigenTwo_ne_zero,
    doubleShiftCompLipCLM_doubleShiftLipEigenTwo⟩

/-- Erratum 2: `Module.End.HasEigenvalue doubleShiftCompLipCLM.toLinearMap 2`. -/
theorem erratum2_two_hasEigenvalue_doubleShiftCompLipCLM :
    Module.End.HasEigenvalue doubleShiftCompLipCLM.toLinearMap 2 := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  exact ⟨doubleShiftLipEigenTwo,
    Module.End.mem_genEigenspace_one.mpr doubleShiftCompLipCLM_doubleShiftLipEigenTwo,
    doubleShiftLipEigenTwo_ne_zero⟩

/-- Erratum 2: point spectrum of `doubleShiftCompLipCLM` is not `Metric.ball (0 : ℂ) 2`. -/
theorem erratum2_pointSpectrum_doubleShiftCompLipCLM_ne_ball :
    {lam : ℂ | ∃ f : LipschitzSpace isTree_hasse_nat 0,
        f ≠ 0 ∧ doubleShiftCompLipCLM f = lam • f} ≠
      Metric.ball (0 : ℂ) 2 := by
  intro h
  have h2 := erratum2_two_is_eigenvalue_doubleShiftCompLipCLM
  rw [h, Metric.mem_ball, dist_zero_right] at h2; norm_num at h2

/-- Erratum 2: point spectrum of `doubleShiftCompLipCLM` equals `Metric.closedBall (0 : ℂ) 2`. -/
theorem erratum2_pointSpectrum_doubleShiftCompLipCLM_eq_closedBall :
    {lam : ℂ | ∃ f : LipschitzSpace isTree_hasse_nat 0,
        f ≠ 0 ∧ doubleShiftCompLipCLM f = lam • f} =
      Metric.closedBall (0 : ℂ) 2 := by
  ext lam; simp only [Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
  constructor
  · rintro ⟨f, hf0, hf⟩
    have hle : ‖lam‖ * ‖f‖ ≤ 2 * ‖f‖ := by
      rw [← norm_smul, ← hf, ← opNorm_doubleShiftCompLipCLM]
      exact doubleShiftCompLipCLM.le_opNorm f
    exact le_of_mul_le_mul_right hle (norm_pos_iff.mpr hf0)
  · intro hlam
    let x := doubleShiftEigVec lam
    have hbdd : BddAbove (Set.range fun v : {v : ℕ // v ≠ 0} ↦
        ‖antidiffMap isTree_hasse_nat 0 x v.1 -
          antidiffMap isTree_hasse_nat 0 x (isTree_hasse_nat.treeParent 0 v.1)‖) := by
      refine ⟨3, ?_⟩
      rintro _ ⟨⟨v, hv⟩, rfl⟩
      dsimp only; rw [← diffMap_ne_root isTree_hasse_nat 0 _ hv, diffMap_antidiffMap]
      dsimp only [x]; rw [doubleShiftEigVec_of_ne_zero lam hv, norm_mul, norm_pow]
      have h1 : ‖lam / 2‖ ≤ 1 := by rw [norm_div, Complex.norm_ofNat]; linarith
      have h2 : ‖lam - 1‖ ≤ 3 :=
        (norm_sub_le lam 1).trans (by rw [norm_one]; linarith)
      exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) h1) h2 (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 3)
    let f : LipschitzSpace isTree_hasse_nat 0 :=
      LipschitzSpace.ofBddAbove (antidiffMap isTree_hasse_nat 0 x) hbdd
    have hf0 : f ≠ 0 := fun h ↦ by
      have h0 := congrArg (fun g : LipschitzSpace isTree_hasse_nat 0 ↦ g 0) h; simp [f, x] at h0
    refine ⟨f, hf0, LipschitzSpace.ext fun v ↦
      congrFun (diffMap_injective isTree_hasse_nat 0 ?_) v⟩
    ext i
    have hdiff_f : ∀ k : ℕ, diffMap isTree_hasse_nat 0 f k = x k :=
      fun k ↦ congrFun (diffMap_antidiffMap isTree_hasse_nat 0 x) k
    rw [LipschitzSpace.coe_smul, diffMap_smul, Pi.smul_apply, smul_eq_mul, hdiff_f i]
    rcases i with _ | i
    · rw [diffMap_root, doubleShiftCompLipCLM_apply, doubleShiftMap_zero]
      have h1 : f 1 = x 1 + f 0 := by
        change antidiffMap isTree_hasse_nat 0 x 1 = x 1 + antidiffMap isTree_hasse_nat 0 x 0
        simpa [treeParent_hasse_nat one_ne_zero] using
          antidiffMap_eq_add_treeParent isTree_hasse_nat 0 x one_ne_zero
      rw [h1, show f 0 = x 0 from antidiffMap_root isTree_hasse_nat 0 x, add_comm]
      simpa only [mul_zero] using doubleShiftEigVec_block_sum lam 0
    · have hi0 : i + 1 ≠ 0 := Nat.add_one_ne_zero i
      rw [diffMap_ne_root isTree_hasse_nat 0 _ hi0, treeParent_hasse_nat hi0, Nat.add_sub_cancel,
        doubleShiftCompLipCLM_apply, doubleShiftCompLipCLM_apply, doubleShiftMap_apply,
        doubleShiftMap_apply]
      have hf_eq : ∀ m : ℕ, f m = ∑ k ∈ Finset.range (m + 1), x k := fun m ↦ by
        change antidiffMap isTree_hasse_nat 0 x m = ∑ k ∈ Finset.range (m + 1), x k
        classical rw [antidiffMap_eq_sum, ancestorFinset_hasse_nat]
      rw [hf_eq, hf_eq, show 2 * i + 1 + 1 = 2 * (i + 1) by omega]
      have hsum : (∑ k ∈ Finset.range (2 * (i + 1) + 1 + 1), x k) -
          (∑ k ∈ Finset.range (2 * (i + 1)), x k) =
          x (2 * (i + 1)) + x (2 * (i + 1) + 1) := by
        rw [show 2 * (i + 1) + 1 + 1 = (2 * (i + 1) + 1) + 1 by omega, Finset.sum_range_succ,
          Finset.sum_range_succ]; ring
      rw [hsum]; exact doubleShiftEigVec_block_sum lam (i + 1)

/-- Erratum 2: `doubleShiftCompLipCLM` is not topologically transitive on `LipschitzSpace`. -/
theorem erratum2_not_isTopologicallyTransitive_doubleShiftCompLipCLM :
    ¬ Dynamics.IsTopologicallyTransitive ⇑doubleShiftCompLipCLM := by
  intro htrans
  let U : Set (LipschitzSpace isTree_hasse_nat 0) := Metric.ball doubleShiftLipEigenTwo (1 / 2)
  let V : Set (LipschitzSpace isTree_hasse_nat 0) := Metric.ball 0 (1 / 4)
  obtain ⟨n, _, ⟨f, hfU, rfl⟩, hfV⟩ := htrans U V Metric.isOpen_ball
    ⟨doubleShiftLipEigenTwo, Metric.mem_ball_self (by norm_num)⟩ Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self (by norm_num)⟩
  rw [Metric.mem_ball, dist_eq_norm] at hfU
  rw [Metric.mem_ball, dist_zero_right] at hfV
  have hdiff_one : ∀ k : ℕ, diffMap isTree_hasse_nat 0 doubleShiftLipEigenTwo k = 1 := by
    rintro (_ | k); · simp
    rw [diffMap_ne_root isTree_hasse_nat 0 _ (Nat.add_one_ne_zero k),
      treeParent_hasse_nat (Nat.add_one_ne_zero k), Nat.add_sub_cancel]; simp
  have hre_ge : ∀ k : ℕ, (1 / 2 : ℝ) < (diffMap isTree_hasse_nat 0 f k).re := fun k ↦ by
    have hnorm_lt : ‖diffMap isTree_hasse_nat 0 f k - 1‖ < 1 / 2 := by
      have h1 : diffMap isTree_hasse_nat 0 f k - 1 =
          diffMap isTree_hasse_nat 0 (f - doubleShiftLipEigenTwo) k := by
        rw [diffMap_sub, Pi.sub_apply, hdiff_one]
      rw [h1]
      exact (lp.norm_apply_le_norm ENNReal.top_ne_zero
        (f - doubleShiftLipEigenTwo).toDiffLp k).trans_lt hfU
    have hre_sub : ‖(diffMap isTree_hasse_nat 0 f k - 1).re‖ < 1 / 2 :=
      (Complex.abs_re_le_norm _).trans_lt hnorm_lt
    rw [Complex.sub_re, Complex.one_re, Real.norm_eq_abs, abs_lt] at hre_sub
    linarith
  have hiter0 : ((⇑doubleShiftCompLipCLM)^[n] f) 0 =
      ∑ k ∈ Finset.range (2 ^ n), diffMap isTree_hasse_nat 0 f k := by
    rw [← Dynamics.clm_pow_apply_eq_iterate, doubleShiftCompLipCLM_pow_apply,
      doubleShiftMap_iterate, zero_add, one_mul,
      congrFun (antidiffMap_diffMap isTree_hasse_nat 0 f).symm (2 ^ n - 1)]
    classical rw [antidiffMap_eq_sum, ancestorFinset_hasse_nat,
      Nat.sub_add_cancel (Nat.one_le_pow n 2 (by norm_num))]
  have hnorm_ge : (1 / 2 : ℝ) ≤ ‖(⇑doubleShiftCompLipCLM)^[n] f‖ := by
    have hre_sum : (1 / 2 : ℝ) ≤ (((⇑doubleShiftCompLipCLM)^[n] f) 0).re := by
      rw [hiter0, Complex.re_sum]
      calc (1 / 2 : ℝ) = ((1 : ℕ) : ℝ) * (1 / 2) := by norm_num
        _ ≤ ((2 ^ n : ℕ) : ℝ) * (1 / 2) := by
          gcongr; exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
        _ = ∑ _k ∈ Finset.range (2 ^ n), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        _ ≤ ∑ k ∈ Finset.range (2 ^ n), (diffMap isTree_hasse_nat 0 f k).re :=
          Finset.sum_le_sum fun k _ ↦ (hre_ge k).le
    exact hre_sum.trans ((Complex.re_le_norm _).trans
      ((⇑doubleShiftCompLipCLM)^[n] f).norm_root_le)
  linarith

/-- Erratum 2: `doubleShiftCompLipCLM` fails transitivity, mixing, Devaney chaos,
hypercyclicity, frequent hypercyclicity, and the Frequent Hypercyclicity Criterion. -/
theorem erratum2_not_dynamical_doubleShiftCompLipCLM :
    ¬ Dynamics.IsTopologicallyTransitive ⇑doubleShiftCompLipCLM ∧
      ¬ Dynamics.IsTopologicallyMixing ⇑doubleShiftCompLipCLM ∧
      ¬ Dynamics.IsDevaneyChaotic ⇑doubleShiftCompLipCLM ∧
      ¬ Dynamics.IsHypercyclic doubleShiftCompLipCLM ∧
      ¬ Dynamics.IsFrequentlyHypercyclic doubleShiftCompLipCLM ∧
      ¬ Dynamics.SatisfiesFrequentHypercyclicityCriterion doubleShiftCompLipCLM := by
  have hnt := erratum2_not_isTopologicallyTransitive_doubleShiftCompLipCLM
  exact ⟨hnt, fun h ↦ hnt h.isTopologicallyTransitive, fun h ↦ hnt h.isTopologicallyTransitive,
    fun h ↦ hnt h.isTopologicallyTransitive,
    fun h ↦ hnt h.isHypercyclic.isTopologicallyTransitive,
    fun h ↦ hnt h.isTopologicallyTransitive⟩

/-- Erratum 2: `doubleShiftCompLipCLM` is not topologically mixing. -/
theorem erratum2_not_isTopologicallyMixing_doubleShiftCompLipCLM :
    ¬ Dynamics.IsTopologicallyMixing ⇑doubleShiftCompLipCLM :=
  erratum2_not_dynamical_doubleShiftCompLipCLM.2.1

/-- Erratum 2: `doubleShiftCompLipCLM` is not Devaney chaotic. -/
theorem erratum2_not_isDevaneyChaotic_doubleShiftCompLipCLM :
    ¬ Dynamics.IsDevaneyChaotic ⇑doubleShiftCompLipCLM :=
  erratum2_not_dynamical_doubleShiftCompLipCLM.2.2.1

/-- Erratum 2: `doubleShiftCompLipCLM` is not hypercyclic. -/
theorem erratum2_not_isHypercyclic_doubleShiftCompLipCLM :
    ¬ Dynamics.IsHypercyclic doubleShiftCompLipCLM :=
  erratum2_not_dynamical_doubleShiftCompLipCLM.2.2.2.1

/-- Erratum 2: `doubleShiftCompLipCLM` is not frequently hypercyclic. -/
theorem erratum2_not_isFrequentlyHypercyclic_doubleShiftCompLipCLM :
    ¬ Dynamics.IsFrequentlyHypercyclic doubleShiftCompLipCLM :=
  erratum2_not_dynamical_doubleShiftCompLipCLM.2.2.2.2.1

/-- Erratum 2: `doubleShiftCompLipCLM` fails the Frequent Hypercyclicity Criterion. -/
theorem erratum2_not_satisfiesFrequentHypercyclicityCriterion_doubleShiftCompLipCLM :
    ¬ Dynamics.SatisfiesFrequentHypercyclicityCriterion doubleShiftCompLipCLM :=
  erratum2_not_dynamical_doubleShiftCompLipCLM.2.2.2.2.2

end DoubleShiftErratum2

end Papers.arxiv_2505_02397
