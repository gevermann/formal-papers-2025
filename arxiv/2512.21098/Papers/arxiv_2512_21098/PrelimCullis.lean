/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Guterman, Andrey Yurkov, "Linear
   varieties and matroids with applications to the Cullis' determinant", arXiv:2512.21098,
   https://arxiv.org/abs/2512.21098. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Determinant.Cullis
public import Papers.arxiv_2512_21098.LinearVarietyMatroid

/-!
# Cullis's Determinant Preliminaries, Semi-Cyclic Shifts, and Matrix Varieties

Formalization of Sections 2–3 (`sec:notation`, `sec:prelimcul`, lines 276–580) of Alexander Guterman
and Andrey Yurkov, *Linear varieties and matroids with applications to the Cullis' determinant*
(`arXiv:2512.21098`, `LinearSpacesCullistoArXiV.tex`), together with
the canonical identification of matrix spaces `Matrix m k F` with coordinate function spaces
`m × k → F` used in the matroid-striking-out and classification proofs.

## Main declarations

All paper declarations below live inside `namespace Papers.arxiv_2512_21098`.

* **Alternating column form & polynomial evaluation**:
  `cullisDetColAlternating`, `cullisDetColAlternating_apply`,
  `cullisDetColAlternating_transpose`, `cullisDet_add_smul_eq_eval`,
  `rowSelectProj_eq_sum_single`.
* **Alternating row sum**:
  `altRowSum`, `altRowSum_def`, `altRowSum_apply`, `altRowSum_zero`,
  `altRowSum_add`, `altRowSum_neg`, `altRowSum_sub`, `altRowSum_smul`,
  `altRowSum_eq_vecMul`, `altRowSum_eq_zero_iff_one_based`,
  `altRowSumLinearMap`, `altRowSumZeroSubmodule`,
  `mem_altRowSumZeroSubmodule_iff`, `affineCodim_altRowSumZeroSubmodule`.
* **Semi-cyclic shift operator (`lem:SCS`)**:
  `scsVec`, `scsVec_def`, `scsVec_apply_lt`, `scsVec_apply_ge`,
  `scsVec_zero`, `scsVec_ne_zero`, `cullisSCS`, `cullisSCS_apply_odd`,
  `cullisSCS_apply_even`, `cullisSCS_vecMul`,
  `cullisDet_cullisSCS_eq_zero`, `altRowSum_eq_smul_altRowSum_cullisSCS`,
  `altRowSum_eq_zero_of_cullisSCS`, `exists_cullisSCS`.
* **Matrix varieties & coordinate-index bridge**:
  `prodFunLinearEquiv`, `prodFunLinearEquiv_apply`,
  `prodFunLinearEquiv_symm_apply`, `affineCodim_map_prodFunLinearEquiv`,
  `matrixMatroid`, `matrixMatroid_def`,
  `matrixMatroid_ground`, `dual_matrixMatroid_rank_eq_affineCodim`,
  `matrixMatroid_indep_iff_forall_exists_eqOn`, `matrixColSlice`,
  `matrixColSlice_def`, `mem_matrixColSlice_iff`,
  `map_prodFunLinearEquiv_matrixColSlice`,
  `map_prodFunLinearEquiv_inf`.

## Source correspondence

`LinearSpacesCullistoArXiV.tex`, Sections `\label{sec:notation}`
and `\label{sec:prelimcul}` (lines 276–580):
* Definition `\label{def:CullisDet}` (line 338): `Matrix.cullisDet`, `Matrix.cullisInjPerm`,
  `Matrix.cullisInjSign`, `Matrix.cullisDet_eq_sum_inj`
  (`PaperLib.LinearAlgebra.Determinant.Cullis`).
* Theorem `\label{thm:DetNKBasProp}` (line 358): `cullisDetColAlternating` together with
  `Matrix.cullisDet_self_eq_det`, `Matrix.cullisDet_updateCol_add`,
  `Matrix.cullisDet_updateCol_smul`, `Matrix.cullisDet_zero_of_col_eq`,
  `Matrix.cullisDet_zero_of_col_eq_sum`, `Matrix.cullisDet_zero_of_not_linearIndependent_cols`,
  `Matrix.cullisDet_swap_cols`, `Matrix.cullisDet_updateCol_add_sum_of_ne`, and
  `Matrix.cullisDet_eq_laplace_col` (`PaperLib.LinearAlgebra.Determinant.Cullis`).
* Corollaries `\label{cor:CullisBinomialExpansion}` (line 370) & `\label{cor:DegDetABLEQK}`
  (line 380): `cullisDet_add_smul_eq_eval` together with `Matrix.cullisDet_add_X_smul_eq`
  and `Matrix.natDegree_cullisDet_add_X_smul_le` (`PaperLib.LinearAlgebra.Determinant.Cullis`).
* Projection decomposition (lines 383–404, `\label{lem:DetNKAsSumProj}` /
  `\label{cor:CullisAsSumDet}`): `rowSelectProj_eq_sum_single` together with
  `Matrix.rowSelectProj`, `Matrix.cullisDet_rowSelectProj_mul`,
  `Matrix.cullisDet_rowSelectProj_mul_eq`, and `Matrix.cullisDet_eq_sum_rowSelectProj`
  (`PaperLib.LinearAlgebra.Determinant.Cullis`).
* Lemma `\label{lem:NAKAGAMILEMMA20}` (line 407): `Matrix.cullisDet_snocOnes`.
* Lemma `\label{lem:DetNKLaplaceExp}` (line 416): `Matrix.cullisDet_eq_laplace_col`.
* Lemma `\label{lem:PermKNOddCyclic}` (line 426): `Matrix.cullisDet_cyclicShiftRows`.
* Lemma `\label{lem:PermKNEvenSemicyclic}` (line 447): `Matrix.cullisDet_semiCyclicShiftRows`.
* Lemma `\label{lem:SCS}` (lines 469–580): `scsVec`, `cullisSCS`,
  `cullisSCS_vecMul`, `cullisDet_cullisSCS_eq_zero`,
  `altRowSum_eq_zero_of_cullisSCS`, `exists_cullisSCS`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_21098

open AffineSubspace Matrix Submodule
open scoped Affine Matrix


/-! ### 1. Alternating Column Form, Polynomial Evaluation, and Row Projections -/

section CullisBridges

/-- Cullis's rectangular determinant `Matrix.cullisDet` packaged as an `R`-multilinear
alternating map in the `k` columns `Fin k → (Fin n → R)`. -/
noncomputable def cullisDetColAlternating (n k : ℕ) (R : Type*) [CommRing R] :
    (Fin n → R) [⋀^Fin k]→ₗ[R] R :=
  { toFun := fun v ↦ (Matrix.of fun i j ↦ v j i).cullisDet
    map_update_add' := fun v j x y ↦ by
      have hupd (u : Fin n → R) :
          Matrix.of (fun i c ↦ Function.update v j u c i) =
            (Matrix.of fun i c ↦ v c i).updateCol j u := by
        ext i c
        by_cases hcj : c = j <;> simp [hcj]
      rw [hupd (x + y), hupd x, hupd y]
      convert cullisDet_updateCol_add (Matrix.of fun i c ↦ v c i) j x y
    map_update_smul' := fun v j s x ↦ by
      have hupd (u : Fin n → R) :
          Matrix.of (fun i c ↦ Function.update v j u c i) =
            (Matrix.of fun i c ↦ v c i).updateCol j u := by
        ext i c
        by_cases hcj : c = j <;> simp [hcj]
      rw [hupd (s • x), hupd x, smul_eq_mul]
      convert cullisDet_updateCol_smul (Matrix.of fun i c ↦ v c i) j s x
    map_eq_zero_of_eq' := fun v {j₁ j₂} heq hne ↦ by
      refine cullisDet_zero_of_col_eq hne ?_
      ext i
      exact congrFun heq i }

variable {R : Type*} [CommRing R]

/-- Evaluation of `cullisDetColAlternating` on a column family `v : Fin k → (Fin n → R)`. -/
theorem cullisDetColAlternating_apply {n k : ℕ} (v : Fin k → (Fin n → R)) :
    cullisDetColAlternating n k R v = (Matrix.of fun i j ↦ v j i).cullisDet :=
  rfl

/-- Applying `cullisDetColAlternating` to the columns `fun j i ↦ A i j` of `A` recovers
`A.cullisDet`. -/
@[simp]
theorem cullisDetColAlternating_transpose {n k : ℕ} (A : Matrix (Fin n) (Fin k) R) :
    cullisDetColAlternating n k R (fun j ↦ Aᵀ j) = A.cullisDet := by
  rw [cullisDetColAlternating_apply]
  congr 1

/-- Evaluating the polynomial `(A.map C + X • B.map C).cullisDet` at `t : R` recovers
`(A + t • B).cullisDet`. -/
theorem cullisDet_add_smul_eq_eval {n k : ℕ} (A B : Matrix (Fin n) (Fin k) R) (t : R) :
    (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C).cullisDet.eval t =
      (A + t • B).cullisDet := by
  have hmap : (A.map Polynomial.C + (Polynomial.X : Polynomial R) • B.map Polynomial.C).map
      (Polynomial.evalRingHom t) = A + t • B := by
    ext i j
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C]
  rw [← Polynomial.coe_evalRingHom, map_cullisDet, hmap]

/-- Diagonal row-selection projection `rowSelectProj R c` expressed as the sum of elementary
diagonal matrices `∑ i ∈ c, Matrix.single i i 1`. -/
theorem rowSelectProj_eq_sum_single {n : ℕ} (c : Finset (Fin n)) :
    rowSelectProj R c = ∑ i ∈ c, Matrix.single i i (1 : R) := by
  ext i j
  rw [rowSelectProj_apply, Matrix.sum_apply]
  by_cases hij : i = j
  · subst hij
    by_cases hi : i ∈ c
    · rw [ite_eq_left rfl, ite_eq_left hi, Finset.sum_eq_single i
        (fun a _ hai ↦ by simp [hai]) (fun h ↦ (h hi).elim)]
      simp
    · rw [ite_eq_left rfl, ite_eq_right hi]
      symm
      exact Finset.sum_eq_zero fun a ha ↦ by
        have hai : a ≠ i := fun h ↦ hi (h ▸ ha)
        simp [hai]
  · rw [ite_eq_right hij]
    symm
    exact Finset.sum_eq_zero fun a _ ↦ by
      by_cases hai : a = i
      · subst hai
        simp [hij]
      · simp [hai]

end CullisBridges

/-! ### 2. Alternating Row Sum of Rectangular Matrices -/

section AltRowSum

/-- Alternating row sum `∑ i : Fin n, (-1) ^ (i : ℕ) • A i` of an `n × k` matrix `A`. -/
def altRowSum {n k : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin k) R) : Fin k → R :=
  fun j ↦ ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * A i j

/-- Definitional unfolding of `altRowSum`. -/
theorem altRowSum_def {n k : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin k) R) :
    altRowSum A = fun j ↦ ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * A i j :=
  rfl

/-- Entrywise formula for `altRowSum`. -/
@[simp, grind =]
theorem altRowSum_apply {n k : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin k) R)
    (j : Fin k) :
    altRowSum A j = ∑ i : Fin n, (-1 : R) ^ (i : ℕ) * A i j :=
  rfl

/-- `altRowSum` of the zero matrix vanishes. -/
@[simp]
theorem altRowSum_zero {n k : ℕ} {R : Type*} [Ring R] :
    altRowSum (0 : Matrix (Fin n) (Fin k) R) = 0 := by
  ext j
  simp [altRowSum_apply]

/-- `altRowSum` is additive. -/
@[simp]
theorem altRowSum_add {n k : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin k) R) :
    altRowSum (A + B) = altRowSum A + altRowSum B := by
  ext j
  simp [altRowSum_apply, mul_add, Finset.sum_add_distrib]

/-- `altRowSum` respects negation. -/
@[simp]
theorem altRowSum_neg {n k : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin k) R) :
    altRowSum (-A) = -altRowSum A := by
  ext j
  simp [altRowSum_apply, Finset.sum_neg_distrib]

/-- `altRowSum` respects subtraction. -/
@[simp]
theorem altRowSum_sub {n k : ℕ} {R : Type*} [Ring R] (A B : Matrix (Fin n) (Fin k) R) :
    altRowSum (A - B) = altRowSum A - altRowSum B := by
  ext j
  simp [altRowSum_apply, mul_sub, Finset.sum_sub_distrib]

/-- `altRowSum` is `R`-linear under left scalar multiplication over a `CommRing`. -/
@[simp]
theorem altRowSum_smul {n k : ℕ} {R : Type*} [CommRing R] (c : R)
    (A : Matrix (Fin n) (Fin k) R) :
    altRowSum (c • A) = c • altRowSum A := by
  ext j
  simp only [altRowSum_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ mul_left_comm _ c _

/-- `altRowSum A` equals `(fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) ᵥ* A`. -/
theorem altRowSum_eq_vecMul {n k : ℕ} {R : Type*} [Ring R] (A : Matrix (Fin n) (Fin k) R) :
    altRowSum A = (fun i : Fin n ↦ (-1 : R) ^ (i : ℕ)) ᵥ* A :=
  rfl

/-- Equivalence between `0`-based alternating row sum vanishing and `1`-based alternating row sum
vanishing (`∑ i, (-1) ^ (i + 1) • A i = 0`). -/
theorem altRowSum_eq_zero_iff_one_based {n k : ℕ} {R : Type*} [Ring R]
    (A : Matrix (Fin n) (Fin k) R) :
    altRowSum A = 0 ↔ ∑ i : Fin n, (-1 : R) ^ ((i : ℕ) + 1) • A i = 0 := by
  have hneg : (∑ i : Fin n, (-1 : R) ^ ((i : ℕ) + 1) • A i) = -altRowSum A := by
    ext j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply, altRowSum_apply,
      pow_succ, mul_neg, mul_one, neg_mul, Finset.sum_neg_distrib]
  rw [hneg, neg_eq_zero]

/-- `altRowSum` bundled as an `R`-linear map `Matrix (Fin n) (Fin k) R →ₗ[R] (Fin k → R)`. -/
def altRowSumLinearMap (n k : ℕ) (R : Type*) [CommRing R] :
    Matrix (Fin n) (Fin k) R →ₗ[R] (Fin k → R) where
  toFun := altRowSum
  map_add' := altRowSum_add
  map_smul' := altRowSum_smul

/-- Evaluation of `altRowSumLinearMap`. -/
@[simp]
theorem altRowSumLinearMap_apply {n k : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin k) R) :
    altRowSumLinearMap n k R A = altRowSum A :=
  rfl

/-- The linear subspace of `n × k` matrices over `F` whose alternating row sum vanishes. -/
def altRowSumZeroSubmodule (n k : ℕ) (F : Type*) [CommRing F] :
    Submodule F (Matrix (Fin n) (Fin k) F) :=
  LinearMap.ker (altRowSumLinearMap n k F)

/-- Membership in `altRowSumZeroSubmodule`. -/
@[simp, grind =]
theorem mem_altRowSumZeroSubmodule_iff {n k : ℕ} {F : Type*} [CommRing F]
    (A : Matrix (Fin n) (Fin k) F) :
    A ∈ altRowSumZeroSubmodule n k F ↔ altRowSum A = 0 :=
  Iff.rfl

/-- Whenever `1 ≤ n`, the subspace `altRowSumZeroSubmodule n k F` has codimension `k`. -/
theorem affineCodim_altRowSumZeroSubmodule {n k : ℕ} (hn : 1 ≤ n) (F : Type*) [Field F] :
    affineCodim ((altRowSumZeroSubmodule n k F : Submodule F (Matrix (Fin n) (Fin k) F)) :
        AffineSubspace F (Matrix (Fin n) (Fin k) F)) = k := by
  let i₀ : Fin n := ⟨0, hn⟩
  have hsurj : LinearMap.range (altRowSumLinearMap n k F) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro y
    refine ⟨Matrix.of fun i j ↦ if i = i₀ then y j else 0, ?_⟩
    ext j
    simp only [altRowSumLinearMap_apply, altRowSum_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by simp [hi]) (fun h ↦ (h (Finset.mem_univ _)).elim)]
    simp [i₀]
  have hrk := LinearMap.finrank_range_add_finrank_ker (altRowSumLinearMap n k F)
  rw [hsurj, finrank_top, Module.finrank_fin_fun, Module.finrank_matrix, Fintype.card_fin,
    Fintype.card_fin, Module.finrank_self, mul_one] at hrk
  rw [affineCodim_def, Submodule.toAffineSubspace_direction,
    Module.finrank_matrix, Fintype.card_fin, Fintype.card_fin, Module.finrank_self, mul_one]
  change k + Module.finrank F (altRowSumZeroSubmodule n k F) = n * k at hrk
  change n * k - Module.finrank F (altRowSumZeroSubmodule n k F) = k
  omega

end AltRowSum

/-! ### 3. Semi-Cyclic Shift Operator (`lem:SCS`) -/

section SemiCyclicShift

/-- Shifted row-relation vector `z°` matching `cullisSCS`:
`z° r = z (i₀ + r)` when `i₀.1 + r.1 < n` and `(-1)^(n + k + 1) * z (i₀ + r - n)` when
`n ≤ i₀.1 + r.1`. -/
def scsVec (n k : ℕ) (R : Type*) [Ring R] (i₀ : Fin n) (z : Fin n → R) : Fin n → R :=
  fun r ↦
    if h : i₀.1 + r.1 < n then z ⟨i₀.1 + r.1, h⟩
    else (-1 : R) ^ (n + k + 1) * z ⟨i₀.1 + r.1 - n, by omega⟩

/-- Definitional unfolding of `scsVec`. -/
theorem scsVec_def (n k : ℕ) (R : Type*) [Ring R] (i₀ : Fin n) (z : Fin n → R) :
    scsVec n k R i₀ z = fun r ↦
      if h : i₀.1 + r.1 < n then z ⟨i₀.1 + r.1, h⟩
      else (-1 : R) ^ (n + k + 1) * z ⟨i₀.1 + r.1 - n, by omega⟩ :=
  rfl

/-- Evaluation of `scsVec` on non-wrapping coordinates `i₀.1 + r.1 < n`. -/
theorem scsVec_apply_lt {n k : ℕ} {R : Type*} [Ring R] {i₀ r : Fin n}
    (h : i₀.1 + r.1 < n) (z : Fin n → R) :
    scsVec n k R i₀ z r = z ⟨i₀.1 + r.1, h⟩ :=
  dite_eq_left h

/-- Evaluation of `scsVec` on wrapped coordinates `n ≤ i₀.1 + r.1`. -/
theorem scsVec_apply_ge {n k : ℕ} {R : Type*} [Ring R] {i₀ r : Fin n}
    (h : n ≤ i₀.1 + r.1) (z : Fin n → R) :
    scsVec n k R i₀ z r = (-1 : R) ^ (n + k + 1) * z ⟨i₀.1 + r.1 - n, by omega⟩ :=
  dite_eq_right (not_lt.mpr h)

/-- At `r = 0`, `scsVec n k R i₀ z 0` recovers `z i₀`. -/
@[simp]
theorem scsVec_zero {n k : ℕ} {R : Type*} [Ring R] [NeZero n] (i₀ : Fin n) (z : Fin n → R) :
    scsVec n k R i₀ z 0 = z i₀ := by
  have h : i₀.1 + (0 : Fin n).1 < n := by simp
  rw [scsVec_apply_lt h]
  simp

/-- `scsVec` preserves non-vanishing. -/
theorem scsVec_ne_zero {n k : ℕ} {R : Type*} [Ring R] {i₀ : Fin n} {z : Fin n → R}
    (hz : z ≠ 0) : scsVec n k R i₀ z ≠ 0 := by
  intro h0
  apply hz
  ext j
  by_cases hj : i₀.1 ≤ j.1
  · let r : Fin n := ⟨j.1 - i₀.1, by omega⟩
    have hr : i₀.1 + r.1 < n := by dsimp [r]; omega
    have h := congrFun h0 r
    rw [scsVec_apply_lt hr, Pi.zero_apply] at h
    convert h using 2
    ext
    dsimp [r]
    omega
  · let r : Fin n := ⟨j.1 + n - i₀.1, by omega⟩
    have hr : n ≤ i₀.1 + r.1 := by dsimp [r]; omega
    have h := congrFun h0 r
    rw [scsVec_apply_ge hr, Pi.zero_apply] at h
    have hres : z ⟨i₀.1 + r.1 - n, by omega⟩ = 0 := by
      rcases neg_one_pow_eq_or R (n + k + 1) with hp | hp <;> rw [hp] at h <;> simpa using h
    convert hres using 2
    ext
    dsimp [r]
    omega

/-- The semi-cyclic shift automorphism `S_{i₀} : Matrix (Fin n) (Fin k) R ≃ₗ[R] ...`, acting by
`cyclicShiftRows i₀` when `n + k` is odd and by `semiCyclicShiftRows i₀` when `n + k` is even. -/
noncomputable def cullisSCS (n k : ℕ) (R : Type*) [CommRing R] (i₀ : Fin n) :
    Matrix (Fin n) (Fin k) R ≃ₗ[R] Matrix (Fin n) (Fin k) R := by
  classical
  exact
    { toFun := fun X ↦
        if Odd (n + k) then X.cyclicShiftRows i₀ else X.semiCyclicShiftRows i₀
      invFun := fun Y ↦
        if Odd (n + k) then Y.cyclicShiftRows (-i₀)
        else Matrix.of fun s c ↦
          if h : i₀.1 ≤ s.1 then Y ⟨s.1 - i₀.1, by omega⟩ c
          else -Y ⟨s.1 + n - i₀.1, by omega⟩ c
      map_add' := fun X Y ↦ by
        split_ifs
        · ext r c; simp [cyclicShiftRows_apply]
        · ext r c
          by_cases h : i₀.1 + r.1 < n
          · have h1 := semiCyclicShiftRows_apply_lt h (X + Y) c
            have h2 := semiCyclicShiftRows_apply_lt h X c
            have h3 := semiCyclicShiftRows_apply_lt h Y c
            change (X + Y).semiCyclicShiftRows i₀ r c =
              (X.semiCyclicShiftRows i₀ + Y.semiCyclicShiftRows i₀) r c
            rw [Matrix.add_apply, h1, h2, h3, Matrix.add_apply]
          · have hge : n ≤ i₀.1 + r.1 := not_lt.mp h
            have h1 := semiCyclicShiftRows_apply_ge hge (X + Y) c
            have h2 := semiCyclicShiftRows_apply_ge hge X c
            have h3 := semiCyclicShiftRows_apply_ge hge Y c
            change (X + Y).semiCyclicShiftRows i₀ r c =
              (X.semiCyclicShiftRows i₀ + Y.semiCyclicShiftRows i₀) r c
            rw [Matrix.add_apply, h1, h2, h3, Matrix.add_apply]
            ring
      map_smul' := fun a X ↦ by
        split_ifs
        · ext r c; simp [cyclicShiftRows_apply]
        · ext r c
          by_cases h : i₀.1 + r.1 < n
          · have h1 := semiCyclicShiftRows_apply_lt h (a • X) c
            have h2 := semiCyclicShiftRows_apply_lt h X c
            change (a • X).semiCyclicShiftRows i₀ r c =
              ((RingHom.id R) a • X.semiCyclicShiftRows i₀) r c
            rw [Matrix.smul_apply, RingHom.id_apply, h1, h2, Matrix.smul_apply]
          · have hge : n ≤ i₀.1 + r.1 := not_lt.mp h
            have h1 := semiCyclicShiftRows_apply_ge hge (a • X) c
            have h2 := semiCyclicShiftRows_apply_ge hge X c
            change (a • X).semiCyclicShiftRows i₀ r c =
              ((RingHom.id R) a • X.semiCyclicShiftRows i₀) r c
            rw [Matrix.smul_apply, RingHom.id_apply, h1, h2, Matrix.smul_apply, smul_eq_mul,
              smul_eq_mul]
            ring
      left_inv := fun X ↦ by
        split_ifs
        · cases n with
          | zero => exact Fin.elim0 i₀
          | succ m =>
            ext s c
            simp [cyclicShiftRows_apply, add_neg_cancel_left]
        · ext s c
          by_cases hs : i₀.1 ≤ s.1
          · have hr : i₀.1 + (s.1 - i₀.1) < n := by omega
            dsimp only
            rw [Matrix.of_apply, dite_eq_left hs, semiCyclicShiftRows_apply_lt hr]
            congr 1
            ext
            dsimp
            omega
          · have hr : n ≤ i₀.1 + (s.1 + n - i₀.1) := by omega
            dsimp only
            rw [Matrix.of_apply, dite_eq_right hs, semiCyclicShiftRows_apply_ge hr, neg_neg]
            congr 1
            ext
            dsimp
            omega
      right_inv := fun Y ↦ by
        split_ifs
        · cases n with
          | zero => exact Fin.elim0 i₀
          | succ m =>
            ext r c
            simp [cyclicShiftRows_apply]
        · ext r c
          dsimp only
          by_cases hr : i₀.1 + r.1 < n
          · rw [semiCyclicShiftRows_apply_lt hr]
            have hs : i₀.1 ≤ (⟨i₀.1 + r.1, hr⟩ : Fin n).1 := Nat.le_add_right _ _
            rw [Matrix.of_apply, dite_eq_left hs]
            congr 1
            ext
            simp
          · have hge : n ≤ i₀.1 + r.1 := not_lt.mp hr
            rw [semiCyclicShiftRows_apply_ge hge]
            have hs : ¬ i₀.1 ≤ (⟨i₀.1 + r.1 - n, by omega⟩ : Fin n).1 := by
              change ¬ i₀.1 ≤ i₀.1 + r.1 - n
              have hrn : r.1 < n := r.isLt
              omega
            rw [Matrix.of_apply, dite_eq_right hs, neg_neg]
            congr 1
            ext
            dsimp
            omega }

/-- When `Odd (n + k)`, `cullisSCS` acts as `Matrix.cyclicShiftRows`. -/
theorem cullisSCS_apply_odd {n k : ℕ} {R : Type*} [CommRing R] (hodd : Odd (n + k))
    (i₀ : Fin n) (X : Matrix (Fin n) (Fin k) R) :
    cullisSCS n k R i₀ X = X.cyclicShiftRows i₀ := by
  simp [cullisSCS, hodd]

/-- When `Even (n + k)`, `cullisSCS` acts as `Matrix.semiCyclicShiftRows`. -/
theorem cullisSCS_apply_even {n k : ℕ} {R : Type*} [CommRing R] (heven : Even (n + k))
    (i₀ : Fin n) (X : Matrix (Fin n) (Fin k) R) :
    cullisSCS n k R i₀ X = X.semiCyclicShiftRows i₀ := by
  have hnot : ¬ Odd (n + k) := Nat.not_odd_iff_even.mpr heven
  simp [cullisSCS, hnot]

private lemma fin_add_val_lt {n : ℕ} {i₀ r : Fin n} (h : i₀.1 + r.1 < n) :
    i₀ + r = ⟨i₀.1 + r.1, h⟩ := by
  ext
  simp [Fin.val_add, Nat.mod_eq_of_lt h]

private lemma fin_add_val_ge {n : ℕ} {i₀ r : Fin n} (h : n ≤ i₀.1 + r.1) :
    i₀ + r = ⟨i₀.1 + r.1 - n, by omega⟩ := by
  ext
  have hi : i₀.1 < n := i₀.isLt
  have hr : r.1 < n := r.isLt
  have hlt : i₀.1 + r.1 - n < n := by omega
  change (i₀.1 + r.1) % n = i₀.1 + r.1 - n
  conv_lhs => rw [show i₀.1 + r.1 = (i₀.1 + r.1 - n) + n by omega, Nat.add_mod_right]
  exact Nat.mod_eq_of_lt hlt

/-- **Property (S1) of `cullisSCS`**: `(scsVec n k R i₀ z) ᵥ* (cullisSCS n k R i₀ X) =
z ᵥ* X`. In particular, `z ᵥ* X = 0` implies `(scsVec n k R i₀ z) ᵥ* (cullisSCS n k R i₀ X) = 0`. -/
theorem cullisSCS_vecMul {n k : ℕ} {R : Type*} [CommRing R] (i₀ : Fin n)
    (z : Fin n → R) (X : Matrix (Fin n) (Fin k) R) :
    (scsVec n k R i₀ z) ᵥ* (cullisSCS n k R i₀ X) = z ᵥ* X := by
  cases n with
  | zero => exact Fin.elim0 i₀
  | succ m =>
    ext c
    simp only [Matrix.vecMul, dotProduct]
    have hterm : ∀ r : Fin (m + 1),
        scsVec (m + 1) k R i₀ z r * cullisSCS (m + 1) k R i₀ X r c =
          z (i₀ + r) * X (i₀ + r) c := by
      intro r
      rcases Nat.even_or_odd (m + 1 + k) with hev | hodd
      · rw [cullisSCS_apply_even hev]
        have hpow : (-1 : R) ^ (m + 1 + k + 1) = -1 := (hev.add_one).neg_one_pow
        by_cases hlt : i₀.1 + r.1 < m + 1
        · rw [scsVec_apply_lt hlt, semiCyclicShiftRows_apply_lt hlt, fin_add_val_lt hlt]
        · have hge : m + 1 ≤ i₀.1 + r.1 := not_lt.mp hlt
          rw [scsVec_apply_ge hge, semiCyclicShiftRows_apply_ge hge, hpow, fin_add_val_ge hge]
          ring
      · rw [cullisSCS_apply_odd hodd]
        have hpow : (-1 : R) ^ (m + 1 + k + 1) = 1 := (hodd.add_one).neg_one_pow
        by_cases hlt : i₀.1 + r.1 < m + 1
        · rw [scsVec_apply_lt hlt, cyclicShiftRows_apply, fin_add_val_lt hlt]
        · have hge : m + 1 ≤ i₀.1 + r.1 := not_lt.mp hlt
          rw [scsVec_apply_ge hge, cyclicShiftRows_apply, hpow, one_mul, fin_add_val_ge hge]
    simp_rw [hterm]
    exact Equiv.sum_comp (Equiv.addLeft i₀) fun s ↦ z s * X s c

/-- **Property (S2) of `cullisSCS`**: `cullisSCS` preserves vanishing of `cullisDet`. -/
theorem cullisDet_cullisSCS_eq_zero {n k : ℕ} {R : Type*} [CommRing R] (i₀ : Fin n)
    {X : Matrix (Fin n) (Fin k) R} (hX : X.cullisDet = 0) :
    (cullisSCS n k R i₀ X).cullisDet = 0 := by
  rcases Nat.even_or_odd (n + k) with hev | hodd
  · rw [cullisSCS_apply_even hev]
    have hkn : Even (k + n) := by simpa [add_comm] using hev
    have hshift := cullisDet_semiCyclicShiftRows i₀ hkn X
    have hsq : (-1 : R) ^ ((n - 1 - i₀.1) * k) * (-1 : R) ^ ((n - 1 - i₀.1) * k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    calc
      (X.semiCyclicShiftRows i₀).cullisDet
          = (-1 : R) ^ ((n - 1 - i₀.1) * k) *
              ((-1 : R) ^ ((n - 1 - i₀.1) * k) * (X.semiCyclicShiftRows i₀).cullisDet) := by
        rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : R) ^ ((n - 1 - i₀.1) * k) * X.cullisDet := by rw [hshift]
      _ = 0 := by rw [hX, mul_zero]
  · rw [cullisSCS_apply_odd hodd]
    have hkodd : Odd (k + n) := by simpa [add_comm] using hodd
    have hshift := cullisDet_cyclicShiftRows i₀ hkodd X
    have hsq : (-1 : R) ^ ((i₀ : ℕ) * k) * (-1 : R) ^ ((i₀ : ℕ) * k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; simp
    calc
      (X.cyclicShiftRows i₀).cullisDet
          = (-1 : R) ^ ((i₀ : ℕ) * k) *
              ((-1 : R) ^ ((i₀ : ℕ) * k) * (X.cyclicShiftRows i₀).cullisDet) := by
        rw [← mul_assoc, hsq, one_mul]
      _ = (-1 : R) ^ ((i₀ : ℕ) * k) * X.cullisDet := by rw [hshift]
      _ = 0 := by rw [hX, mul_zero]

/-- Exact alternating-row-sum equivariance of `cullisSCS` when `k` is odd:
`altRowSum X = (-1) ^ (i₀ : ℕ) • altRowSum (cullisSCS n k R i₀ X)`. -/
theorem altRowSum_eq_smul_altRowSum_cullisSCS {n k : ℕ} {R : Type*} [CommRing R]
    (hk : Odd k) (i₀ : Fin n) (X : Matrix (Fin n) (Fin k) R) :
    altRowSum X = (-1 : R) ^ (i₀ : ℕ) • altRowSum (cullisSCS n k R i₀ X) := by
  let z₀ : Fin n → R := fun i ↦ (-1 : R) ^ (i : ℕ)
  have hvec : scsVec n k R i₀ z₀ = (-1 : R) ^ (i₀ : ℕ) • z₀ := by
    ext r
    simp only [Pi.smul_apply, smul_eq_mul, z₀]
    by_cases hlt : i₀.1 + r.1 < n
    · rw [scsVec_apply_lt hlt]
      simp [pow_add]
    · have hge : n ≤ i₀.1 + r.1 := not_lt.mp hlt
      rw [scsVec_apply_ge hge]
      have hk1 : Even (k + 1) := hk.add_one
      have hexp : n + k + 1 + (i₀.1 + r.1 - n) = (k + 1) + (i₀.1 + r.1) := by omega
      rw [← pow_add, hexp, pow_add, hk1.neg_one_pow, one_mul, pow_add]
  have hmul := cullisSCS_vecMul i₀ z₀ X
  rw [hvec] at hmul
  rw [altRowSum_eq_vecMul, ← hmul, Matrix.smul_vecMul, altRowSum_eq_vecMul]

/-- **Property (S3) of `cullisSCS`**: when `k` is odd, `altRowSum (cullisSCS n k R i₀ X) = 0`
implies `altRowSum X = 0`. -/
theorem altRowSum_eq_zero_of_cullisSCS {n k : ℕ} {R : Type*} [CommRing R]
    (hk : Odd k) (i₀ : Fin n) {X : Matrix (Fin n) (Fin k) R}
    (h : altRowSum (cullisSCS n k R i₀ X) = 0) :
    altRowSum X = 0 := by
  rw [altRowSum_eq_smul_altRowSum_cullisSCS hk i₀ X, h, smul_zero]

/-- **Existence of the semi-cyclic shift automorphism (`lem:SCS`)**: for odd `k` and any row index
`i₀ : Fin n`, there exists a linear automorphism
`S : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F` satisfying properties (S1)–(S3). -/
theorem exists_cullisSCS {n k : ℕ} (hk : Odd k) (F : Type*) [Field F] (i₀ : Fin n) :
    ∃ S : Matrix (Fin n) (Fin k) F ≃ₗ[F] Matrix (Fin n) (Fin k) F,
      (∀ (X : Matrix (Fin n) (Fin k) F) (z : Fin n → F),
        z ᵥ* X = 0 → scsVec n k F i₀ z ᵥ* S X = 0) ∧
      (∀ X : Matrix (Fin n) (Fin k) F, X.cullisDet = 0 → (S X).cullisDet = 0) ∧
      (∀ X : Matrix (Fin n) (Fin k) F, altRowSum (S X) = 0 → altRowSum X = 0) :=
  ⟨cullisSCS n k F i₀,
    fun X z hz ↦ by rw [cullisSCS_vecMul, hz],
    fun X hX ↦ cullisDet_cullisSCS_eq_zero i₀ hX,
    fun X hX ↦ altRowSum_eq_zero_of_cullisSCS hk i₀ hX⟩

end SemiCyclicShift


/-! ### 4. Matrix Varieties and Coordinate-Index Bridge -/


/-- Linear equivalence identifying `Matrix m n R` with coordinate functions `(m × n → R)` via
`(i, j) ↦ A i j`. -/
def prodFunLinearEquiv (m n R : Type*) [Semiring R] : Matrix m n R ≃ₗ[R] (m × n → R) where
  toFun A p := A p.1 p.2
  invFun f := Matrix.of fun i j ↦ f (i, j)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation of `prodFunLinearEquiv`. -/
@[simp, grind =]
theorem prodFunLinearEquiv_apply {m n R : Type*} [Semiring R]
    (A : Matrix m n R) (p : m × n) :
    prodFunLinearEquiv m n R A p = A p.1 p.2 :=
  rfl

/-- Inverse evaluation of `prodFunLinearEquiv`. -/
@[simp, grind =]
theorem prodFunLinearEquiv_symm_apply {m n R : Type*} [Semiring R]
    (f : m × n → R) (i : m) (j : n) :
    (prodFunLinearEquiv m n R).symm f i j = f (i, j) :=
  rfl



/-- Mapping an affine subspace of `Matrix m n F` along `prodFunLinearEquiv` preserves
`affineCodim`. -/
@[simp]
theorem affineCodim_map_prodFunLinearEquiv {m n F : Type*} [Field F]
    (K : AffineSubspace F (Matrix m n F)) :
    affineCodim (K.map (prodFunLinearEquiv m n F).toAffineMap) = affineCodim K := by
  let e := prodFunLinearEquiv m n F
  have hdir : (K.map e.toAffineMap).direction = K.direction.map e.toLinearMap :=
    direction_map_linearMap K e.toLinearMap
  have he : Module.finrank F (m × n → F) = Module.finrank F (Matrix m n F) :=
    e.symm.finrank_eq
  have hfin : Module.finrank F (K.direction.map e.toLinearMap) = Module.finrank F K.direction :=
    (Submodule.equivMapOfInjective e.toLinearMap e.injective K.direction).finrank_eq.symm
  rw [affineCodim_def, affineCodim_def, hdir, he, hfin]

/-- The realized matroid on `m × n` associated with an affine subspace
`K : AffineSubspace F (Matrix m n F)`. -/
def matrixMatroid {m n F : Type*} [Field F] (K : AffineSubspace F (Matrix m n F)) :
    Matroid (m × n) :=
  (K.map (prodFunLinearEquiv m n F).toAffineMap).direction.realizedMatroid

/-- Definitional unfolding of `matrixMatroid`. -/
theorem matrixMatroid_def {m n F : Type*} [Field F] (K : AffineSubspace F (Matrix m n F)) :
    matrixMatroid K =
      (K.map (prodFunLinearEquiv m n F).toAffineMap).direction.realizedMatroid :=
  rfl

/-- The ground set of `matrixMatroid K` is `Set.univ`. -/
@[simp, grind =]
theorem matrixMatroid_ground {m n F : Type*} [Field F] (K : AffineSubspace F (Matrix m n F)) :
    (matrixMatroid K).E = Set.univ :=
  rfl

/-- For finite `m` and `n`, `matrixMatroid K` is a finite matroid. -/
instance instFiniteMatrixMatroid {m n F : Type*} [Field F] [Finite m] [Finite n]
    (K : AffineSubspace F (Matrix m n F)) : (matrixMatroid K).Finite :=
  ⟨Set.finite_univ⟩

/-- The corank of `matrixMatroid K` equals `affineCodim K`. -/
theorem dual_matrixMatroid_rank_eq_affineCodim {m n F : Type*} [Field F] [Finite m] [Finite n]
    (K : AffineSubspace F (Matrix m n F)) :
    (matrixMatroid K)✶.rank = affineCodim K := by
  rw [matrixMatroid_def, dual_realizedMatroid_rank_eq_affineCodim,
    affineCodim_map_prodFunLinearEquiv]

/-- A finite subset `I : Set (m × n)` is independent in `matrixMatroid K` if and only if every
prescribed entry assignment `c : I → F` is realized by some matrix `X ∈ K`. -/
theorem matrixMatroid_indep_iff_forall_exists_eqOn {m n F : Type*} [Field F]
    {K : AffineSubspace F (Matrix m n F)} (hne : (K : Set (Matrix m n F)).Nonempty)
    (I : Set (m × n)) [Finite I] :
    (matrixMatroid K).Indep I ↔ ∀ c : I → F, ∃ X ∈ K, ∀ p : I, X p.1.1 p.1.2 = c p := by
  let e := prodFunLinearEquiv m n F
  have hne' : ((K.map e.toAffineMap : AffineSubspace F (m × n → F)) :
      Set (m × n → F)).Nonempty :=
    nonempty_map_toAffineMap K e.toLinearMap hne
  rw [matrixMatroid_def, realizedMatroid_indep_iff_forall_exists_eqOn hne' I]
  refine ⟨fun hall c ↦ ?_, fun hall c ↦ ?_⟩
  · obtain ⟨y, ⟨X, hXK, hy⟩, hyc⟩ := hall c
    refine ⟨X, hXK, fun p ↦ ?_⟩
    rw [← hyc p, ← hy]
    rfl
  · obtain ⟨X, hXK, hXc⟩ := hall c
    exact ⟨e X, ⟨X, hXK, rfl⟩, hXc⟩

/-- The coordinate slice fixing column `j'` of an `m × k` matrix to `c : m → F`. -/
def matrixColSlice {m k R : Type*} [Ring R] (j' : k) (c : m → R) :
    AffineSubspace R (Matrix m k R) where
  carrier := {X | ∀ i, X i j' = c i}
  smul_vsub_vadd_mem' a p₁ p₂ p₃ hp₁ hp₂ hp₃ i := by
    simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.sub_apply] at hp₁ hp₂ hp₃ ⊢
    rw [hp₁ i, hp₂ i, hp₃ i, sub_self, mul_zero, zero_add]

/-- Definitional unfolding of `matrixColSlice`. -/
theorem matrixColSlice_def {m k R : Type*} [Ring R] (j' : k) (c : m → R) :
    matrixColSlice j' c =
      { carrier := {X | ∀ i, X i j' = c i}
        smul_vsub_vadd_mem' := fun a p₁ p₂ p₃ hp₁ hp₂ hp₃ i ↦ by
          simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply] at hp₁ hp₂ hp₃ ⊢
          rw [hp₁ i, hp₂ i, hp₃ i, sub_self, mul_zero, zero_add] } :=
  rfl

/-- Membership characterization for `matrixColSlice`. -/
@[simp, grind =]
theorem mem_matrixColSlice_iff {m k R : Type*} [Ring R] (j' : k) (c : m → R)
    (X : Matrix m k R) :
    X ∈ matrixColSlice j' c ↔ ∀ i, X i j' = c i :=
  Iff.rfl

/-- Mapping `matrixColSlice j' c` along `prodFunLinearEquiv` yields the
coordinate slice `coordSlice (Set.univ ×ˢ {j'}) (fun p ↦ c p.1.1)`. -/
theorem map_prodFunLinearEquiv_matrixColSlice {m k F : Type*} [Field F] (j' : k) (c : m → F) :
    (matrixColSlice j' c).map (prodFunLinearEquiv m k F).toAffineMap =
      coordSlice (Set.univ ×ˢ ({j'} : Set k)) (fun p ↦ c p.1.1) := by
  ext f
  simp only [AffineSubspace.mem_map, LinearMap.coe_toAffineMap, LinearEquiv.coe_coe,
    mem_matrixColSlice_iff, mem_coordSlice_iff]
  refine ⟨?_, fun hf ↦ ⟨(prodFunLinearEquiv m k F).symm f, fun i ↦ ?_, by simp⟩⟩
  · rintro ⟨X, hX, rfl⟩ ⟨⟨i, j⟩, _, hj⟩
    have hj' : j = j' := Set.mem_singleton_iff.mp hj
    subst hj'
    exact hX i
  · exact hf ⟨(i, j'), Set.mem_univ i, Set.mem_singleton j'⟩

/-- Mapping an intersection `K ⊓ L` along `prodFunLinearEquiv` commutes with `⊓`. -/
theorem map_prodFunLinearEquiv_inf {m n F : Type*} [Field F]
    (K L : AffineSubspace F (Matrix m n F)) :
    (K ⊓ L).map (prodFunLinearEquiv m n F).toAffineMap =
      K.map (prodFunLinearEquiv m n F).toAffineMap ⊓
        L.map (prodFunLinearEquiv m n F).toAffineMap := by
  let e := prodFunLinearEquiv m n F
  ext f
  simp only [AffineSubspace.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨X, ⟨hXK, hXL⟩, rfl⟩
    exact ⟨⟨X, hXK, rfl⟩, ⟨X, hXL, rfl⟩⟩
  · rintro ⟨⟨X₁, hX₁, h1⟩, ⟨X₂, hX₂, h2⟩⟩
    have hX : X₁ = X₂ := e.injective (h1.trans h2.symm)
    exact ⟨X₁, ⟨hX₁, hX ▸ hX₂⟩, h1⟩


end Papers.arxiv_2512_21098
