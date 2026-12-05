module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idris Dag, Serkan Uğurluoğlu, Nihat Adar,
   "A time-space B-spline integrator for the Burgers' equation", arXiv:2510.09408,
   https://arxiv.org/abs/2510.09408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09408.CollocationScheme

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Initial Condition Tridiagonal System and Collocation Pipeline Witness

Formalizes the boundary-eliminated initial cubic B-spline interpolation system from Section 2 of
*A time-space B-spline integrator for the Burgers' equation* (`arXiv:2510.09408`), together with a
non-degenerate intended-domain witness combining initial spline recovery with linearized time-step
invertibility on `shockSolution`:

1. **Initial condition tridiagonal system**: `initSplineMatrix`, `initSplineRhs`,
   `liftInitCoeffs`, and equivalence `initSplineMatrix_mulVec_eq_iff` with the full `(m + 3)`
   nodal-value and endpoint-derivative system.
2. **Unconditional diagonal dominance and Varah stability**: `two_le_rowDomMargin_initSplineMatrix`,
   `isStrictlyRowDiagDominant_initSplineMatrix`, `isUnit_initSplineMatrix`, Varah $\ell_\infty$
   inverse stability `norm_inv_mulVec_initSplineMatrix_le`, and unique initial coefficient
   recovery `existsUnique_initSplineCoeffs`.
3. **Intended-domain pipeline witness**: `exists_collocation_pipeline_witness`, instantiating the
   initial interpolant and linearized step solver on `shockSolution`.

## Main declarations

* `initSplineMatrix`, `initSplineRhs`, `liftInitCoeffs`
* `two_le_rowDomMargin_initSplineMatrix`, `isStrictlyRowDiagDominant_initSplineMatrix`,
  `isUnit_initSplineMatrix`, `norm_inv_mulVec_initSplineMatrix_le`
* `initSplineMatrix_mulVec_eq_iff`, `existsUnique_initSplineCoeffs`
* `exists_collocation_pipeline_witness`

## Source correspondence

`spatimequadraticcubicbsplineburiterative.tex`:
* Section 2 (initial parameter system for $\mathbf{\sigma}^0$): `initSplineMatrix`,
  `initSplineRhs`, `liftInitCoeffs`, `initSplineMatrix_mulVec_eq_iff`,
  `existsUnique_initSplineCoeffs`.
* Section 2.1(a), Eq. (15) (`shockSolution`): `exists_collocation_pipeline_witness`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2510_09408

open Matrix

private lemma fin_succ_ne {m : ℕ} (i : Fin (m + 1)) (hlt : (i : ℕ) + 1 < m + 1) :
    (⟨(i : ℕ) + 1, hlt⟩ : Fin (m + 1)) ≠ i := fun h' ↦ by
  have hv : (i : ℕ) + 1 = (i : ℕ) := congrArg Fin.val h'; omega

private lemma fin_mulVec_row_zero {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → ℝ)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) ≠ 0 → (j : ℕ) ≠ 1 → A 0 j = 0) :
    (A *ᵥ v) 0 = A 0 0 * v 0 + A 0 ⟨1, by omega⟩ * v ⟨1, by omega⟩ := by
  let j₂ : Fin (m + 1) := ⟨1, by omega⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ ({0, j₂} : Finset _))
    fun j _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hzero j (fun h0 ↦ hnot.1 (Fin.ext h0)) (fun h1 ↦ hnot.2 (Fin.ext h1))],
    Finset.sum_pair (fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₂] at this; omega)]

private lemma fin_mulVec_row_last {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (v : Fin (m + 1) → ℝ)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) ≠ m - 1 → (j : ℕ) ≠ m →
      A ⟨m, Nat.lt_succ_self m⟩ j = 0) :
    (A *ᵥ v) ⟨m, Nat.lt_succ_self m⟩ =
      A ⟨m, Nat.lt_succ_self m⟩ ⟨m - 1, by omega⟩ * v ⟨m - 1, by omega⟩ +
        A ⟨m, Nat.lt_succ_self m⟩ ⟨m, Nat.lt_succ_self m⟩ * v ⟨m, Nat.lt_succ_self m⟩ := by
  let j₁ : Fin (m + 1) := ⟨m - 1, by omega⟩
  let j₂ : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  rw [Matrix.mulVec, dotProduct, ← Finset.sum_subset (Finset.subset_univ ({j₁, j₂} : Finset _))
    fun j _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      simp [hzero j (fun h1 ↦ hnot.1 (Fin.ext h1)) (fun h2 ↦ hnot.2 (Fin.ext h2))],
    Finset.sum_pair (fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁, j₂] at this; omega)]

private lemma fin_mulVec_row_interior {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (v : Fin (m + 1) → ℝ) {i : Fin (m + 1)} (hi0 : (i : ℕ) ≠ 0) (him : (i : ℕ) ≠ m)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≠ (i : ℕ) → j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 →
      A i j = 0) :
    (A *ᵥ v) i =
      A i ⟨(i : ℕ) - 1, by omega⟩ * v ⟨(i : ℕ) - 1, by omega⟩ + A i i * v i +
        A i ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ *
          v ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ := by
  have hilt : (i : ℕ) < m := by have := i.isLt; omega
  let j₁ : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
  let j₃ : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
  have h12 : j₁ ≠ i := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁] at this; omega
  have h13 : j₁ ≠ j₃ := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁, j₃] at this; omega
  have h23 : i ≠ j₃ := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₃] at this; omega
  rw [Matrix.mulVec, dotProduct,
    ← Finset.sum_subset (Finset.subset_univ ({j₁, i, j₃} : Finset _)) fun j _ hnot ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have ha : (j : ℕ) + 1 ≠ (i : ℕ) := fun h' ↦ hnot.1 (Fin.ext (by dsimp [j₁]; omega))
      have hc : (j : ℕ) ≠ (i : ℕ) + 1 := fun h' ↦ hnot.2.2 (Fin.ext (by dsimp [j₃]; omega))
      simp [hzero j ha hnot.2.1 hc],
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, add_assoc]

private lemma fin_offDiagRowSum_zero {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) ≠ 0 → (j : ℕ) ≠ 1 → A 0 j = 0) :
    A.offDiagRowSum 0 = |A 0 ⟨1, by omega⟩| := by
  let j₀ : Fin (m + 1) := ⟨1, by omega⟩
  have hne : j₀ ≠ 0 := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₀] at this; omega
  have hsub : ({j₀} : Finset (Fin (m + 1))) ⊆ Finset.univ.erase 0 :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  rw [Matrix.offDiagRowSum_def, ← Finset.sum_subset hsub fun j hj hnot ↦ by
      rw [Finset.mem_erase] at hj; rw [Finset.mem_singleton] at hnot
      simp [hzero j (fun h0 ↦ hj.1 (Fin.ext h0)) (fun h1 ↦ hnot (Fin.ext h1))],
    Finset.sum_singleton, Real.norm_eq_abs]

private lemma fin_offDiagRowSum_last {m : ℕ} (hm : 1 ≤ m)
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) ≠ m - 1 → (j : ℕ) ≠ m →
      A ⟨m, Nat.lt_succ_self m⟩ j = 0) :
    A.offDiagRowSum ⟨m, Nat.lt_succ_self m⟩ =
      |A ⟨m, Nat.lt_succ_self m⟩ ⟨m - 1, by omega⟩| := by
  let idxm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  let j₀ : Fin (m + 1) := ⟨m - 1, by omega⟩
  have hne : j₀ ≠ idxm := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₀, idxm] at this; omega
  have hsub : ({j₀} : Finset (Fin (m + 1))) ⊆ Finset.univ.erase idxm :=
    Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
  rw [Matrix.offDiagRowSum_def, ← Finset.sum_subset hsub fun j hj hnot ↦ by
      rw [Finset.mem_erase] at hj; rw [Finset.mem_singleton] at hnot
      simp [hzero j (fun h1 ↦ hnot (Fin.ext h1)) (fun h2 ↦ hj.1 (Fin.ext h2))],
    Finset.sum_singleton, Real.norm_eq_abs]

private lemma fin_offDiagRowSum_interior {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    {i : Fin (m + 1)} (hi0 : (i : ℕ) ≠ 0) (him : (i : ℕ) ≠ m)
    (hzero : ∀ j : Fin (m + 1), (j : ℕ) + 1 ≠ (i : ℕ) → j ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 →
      A i j = 0) :
    A.offDiagRowSum i =
      |A i ⟨(i : ℕ) - 1, by omega⟩| + |A i ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩| := by
  have hilt : (i : ℕ) < m := by have := i.isLt; omega
  let j₁ : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
  let j₂ : Fin (m + 1) := ⟨(i : ℕ) + 1, by omega⟩
  have h1 : j₁ ≠ i := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁] at this; omega
  have h2 : j₂ ≠ i := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₂] at this; omega
  have h12 : j₁ ≠ j₂ := fun h0 ↦ by have := congrArg Fin.val h0; dsimp [j₁, j₂] at this; omega
  have hsub : ({j₁, j₂} : Finset (Fin (m + 1))) ⊆ Finset.univ.erase i :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩)⟩
  rw [Matrix.offDiagRowSum_def, ← Finset.sum_subset hsub fun j hj hnot ↦ by
      rw [Finset.mem_erase] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      have ha : (j : ℕ) + 1 ≠ (i : ℕ) := fun h' ↦ hnot.1 (Fin.ext (by dsimp [j₁]; omega))
      have hc : (j : ℕ) ≠ (i : ℕ) + 1 := fun h' ↦ hnot.2 (Fin.ext (by dsimp [j₂]; omega))
      simp [hzero j ha hj.1 hc],
    Finset.sum_pair h12, Real.norm_eq_abs, Real.norm_eq_abs]

/-! ### Initial Condition Tridiagonal System and Concrete Pipeline Witness -/

section InitialCondition

/-- Reduced `(m + 1) × (m + 1)` tridiagonal matrix for determining initial cubic B-spline
coefficients from nodal values and endpoint first derivatives: row `0` has `(4, 2, 0, ...)`,
interior rows have `(..., 1, 4, 1, ...)`, and row `m` has `(..., 0, 2, 4)` (`1 ≤ m`). -/
def initSplineMatrix (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun i j ↦
    if (i : ℕ) = 0 then if (j : ℕ) = 0 then 4 else if (j : ℕ) = 1 then 2 else 0
    else if (i : ℕ) = m then if (j : ℕ) = m - 1 then 2 else if (j : ℕ) = m then 4 else 0
    else if (j : ℕ) + 1 = (i : ℕ) then 1
      else if j = i then 4 else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- Definitional expansion of `initSplineMatrix`. -/
theorem initSplineMatrix_def (m : ℕ) :
    initSplineMatrix m = Matrix.of fun (i j : Fin (m + 1)) ↦
      if (i : ℕ) = 0 then if (j : ℕ) = 0 then 4 else if (j : ℕ) = 1 then 2 else 0
      else if (i : ℕ) = m then if (j : ℕ) = m - 1 then 2 else if (j : ℕ) = m then 4 else 0
      else if (j : ℕ) + 1 = (i : ℕ) then 1
        else if j = i then 4 else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := rfl

/-- Entrywise evaluation of `initSplineMatrix`. -/
@[simp, grind =] theorem initSplineMatrix_apply (m : ℕ) (i j : Fin (m + 1)) :
    initSplineMatrix m i j =
      if (i : ℕ) = 0 then if (j : ℕ) = 0 then 4 else if (j : ℕ) = 1 then 2 else 0
      else if (i : ℕ) = m then if (j : ℕ) = m - 1 then 2 else if (j : ℕ) = m then 4 else 0
      else if (j : ℕ) + 1 = (i : ℕ) then 1
        else if j = i then 4 else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0 := rfl

/-- Right-hand side vector for `initSplineMatrix` with nodal values `uInit` and endpoint
derivatives `ux0`, `uxm`. -/
def initSplineRhs (m : ℕ) (h : ℝ) (uInit : Fin (m + 1) → ℝ) (ux0 uxm : ℝ)
    (i : Fin (m + 1)) : ℝ :=
  if (i : ℕ) = 0 then uInit 0 + (h / 3) * ux0
  else if (i : ℕ) = m then uInit ⟨m, Nat.lt_succ_self m⟩ - (h / 3) * uxm
  else uInit i

/-- Definitional expansion of `initSplineRhs`. -/
theorem initSplineRhs_def (m : ℕ) (h : ℝ) (uInit : Fin (m + 1) → ℝ) (ux0 uxm : ℝ) :
    initSplineRhs m h uInit ux0 uxm = fun i : Fin (m + 1) ↦
      if (i : ℕ) = 0 then uInit 0 + (h / 3) * ux0
      else if (i : ℕ) = m then uInit ⟨m, Nat.lt_succ_self m⟩ - (h / 3) * uxm
      else uInit i := rfl

/-- Pointwise evaluation of `initSplineRhs`. -/
@[simp, grind =] theorem initSplineRhs_apply (m : ℕ) (h : ℝ) (uInit : Fin (m + 1) → ℝ)
    (ux0 uxm : ℝ) (i : Fin (m + 1)) :
    initSplineRhs m h uInit ux0 uxm i =
      if (i : ℕ) = 0 then uInit 0 + (h / 3) * ux0
      else if (i : ℕ) = m then uInit ⟨m, Nat.lt_succ_self m⟩ - (h / 3) * uxm
      else uInit i := rfl

/-- Full `ℤ → ℝ` initial spline coefficient sequence supported on `[-1, m + 1]` recovered from
`v : Fin (m + 1) → ℝ` and endpoint derivatives `ux0`, `uxm`. -/
def liftInitCoeffs (m : ℕ) (h ux0 uxm : ℝ) (v : Fin (m + 1) → ℝ) (k : ℤ) : ℝ :=
  if k = -1 then (if hm : 1 ≤ m then v ⟨1, by omega⟩ else 0) - (h / 3) * ux0
  else if hk : 0 ≤ k ∧ k ≤ m then v ⟨k.toNat, by omega⟩
  else if k = (m : ℤ) + 1 then
    (if hm : 1 ≤ m then v ⟨m - 1, by omega⟩ else 0) + (h / 3) * uxm
  else 0

/-- Definitional expansion of `liftInitCoeffs`. -/
theorem liftInitCoeffs_def (m : ℕ) (h ux0 uxm : ℝ) (v : Fin (m + 1) → ℝ) :
    liftInitCoeffs m h ux0 uxm v = fun k : ℤ ↦
      if k = -1 then (if hm : 1 ≤ m then v ⟨1, by omega⟩ else 0) - (h / 3) * ux0
      else if hk : 0 ≤ k ∧ k ≤ m then v ⟨k.toNat, by omega⟩
      else if k = (m : ℤ) + 1 then
        (if hm : 1 ≤ m then v ⟨m - 1, by omega⟩ else 0) + (h / 3) * uxm
      else 0 := rfl

/-- Pointwise evaluation of `liftInitCoeffs`. -/
@[simp, grind =]
theorem liftInitCoeffs_apply (m : ℕ) (h ux0 uxm : ℝ) (v : Fin (m + 1) → ℝ) (k : ℤ) :
    liftInitCoeffs m h ux0 uxm v k =
      if k = -1 then (if hm : 1 ≤ m then v ⟨1, by omega⟩ else 0) - (h / 3) * ux0
      else if hk : 0 ≤ k ∧ k ≤ m then v ⟨k.toNat, by omega⟩
      else if k = (m : ℤ) + 1 then
        (if hm : 1 ≤ m then v ⟨m - 1, by omega⟩ else 0) + (h / 3) * uxm
      else 0 := rfl

/-- Ghost coefficient `liftInitCoeffs m h ux0 uxm v (-1)` for `1 ≤ m`. -/
theorem liftInitCoeffs_neg_one {m : ℕ} (hm : 1 ≤ m) (h ux0 uxm : ℝ) (v : Fin (m + 1) → ℝ) :
    liftInitCoeffs m h ux0 uxm v (-1) = v ⟨1, by omega⟩ - (h / 3) * ux0 := by
  simp [liftInitCoeffs_apply, hm]

/-- Grid-node value `liftInitCoeffs m h ux0 uxm v (k : ℕ)` for `k : Fin (m + 1)`. -/
theorem liftInitCoeffs_fin (m : ℕ) (h ux0 uxm : ℝ) (v : Fin (m + 1) → ℝ) (k : Fin (m + 1)) :
    liftInitCoeffs m h ux0 uxm v (k : ℕ) = v k := by
  have hk0 : (0 : ℤ) ≤ (k : ℕ) := Int.natCast_nonneg k
  have hkm : ((k : ℕ) : ℤ) ≤ (m : ℤ) := by exact_mod_cast Nat.le_of_lt_succ k.isLt
  have hk_ne : ((k : ℕ) : ℤ) ≠ -1 := by omega
  simp [liftInitCoeffs_apply, hk_ne, hk0, hkm]

/-- Ghost coefficient `liftInitCoeffs m h ux0 uxm v (m + 1)` for `1 ≤ m`. -/
theorem liftInitCoeffs_succ_m {m : ℕ} (hm : 1 ≤ m) (h ux0 uxm : ℝ) (v : Fin (m + 1) → ℝ) :
    liftInitCoeffs m h ux0 uxm v ((m : ℤ) + 1) = v ⟨m - 1, by omega⟩ + (h / 3) * uxm := by
  rw [liftInitCoeffs_apply, ite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_left rfl, dite_eq_left hm]

/-- Support property: `liftInitCoeffs` vanishes outside `[-1, m + 1]`. -/
theorem liftInitCoeffs_eq_zero_of_not_mem (m : ℕ) (h ux0 uxm : ℝ) (v : Fin (m + 1) → ℝ)
    {k : ℤ} (hk : k ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1)) :
    liftInitCoeffs m h ux0 uxm v k = 0 := by
  rw [Finset.mem_Icc, not_and_or] at hk
  rw [liftInitCoeffs_apply, ite_eq_right (by omega), dite_eq_right (by omega),
    ite_eq_right (by omega)]

/-- Unconditional lower bound `2 ≤ (initSplineMatrix m).rowDomMargin i` for every `m : ℕ` and
`i : Fin (m + 1)`. -/
theorem two_le_rowDomMargin_initSplineMatrix (m : ℕ) (i : Fin (m + 1)) :
    2 ≤ (initSplineMatrix m).rowDomMargin i := by
  by_cases hm : m = 0
  · subst hm; fin_cases i; simp [Matrix.rowDomMargin_def, Matrix.offDiagRowSum_def]; norm_num
  · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm; rw [Matrix.rowDomMargin_def, Real.norm_eq_abs]
    by_cases hi0 : (i : ℕ) = 0
    · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
      rw [fin_offDiagRowSum_zero hm1 _ fun j h0 h1 ↦ by simp [initSplineMatrix_apply, h0, h1]]
      simp [initSplineMatrix_apply]; norm_num
    · by_cases him : (i : ℕ) = m
      · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst hi_eq
        have hm1_ne : m ≠ m - 1 := by omega
        rw [fin_offDiagRowSum_last hm1 _ fun j h1 h2 ↦ by simp [initSplineMatrix_apply, hm, h1, h2]]
        simp [initSplineMatrix_apply, hm, hm1_ne]; norm_num
      · have hilt : (i : ℕ) < m := by have := i.isLt; omega
        have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
        rw [fin_offDiagRowSum_interior _ hi0 him fun j h1 h2 h3 ↦ by
          simp [initSplineMatrix_apply, hi0, him, h1, h2, h3]]
        simp only [initSplineMatrix_apply, hi0, him, ↓reduceIte,
          (by omega : (i : ℕ) - 1 + 1 = (i : ℕ)), fin_succ_ne i (by omega)]
        split_ifs <;> first | omega | norm_num

/-- Unconditional strict row diagonal dominance of `initSplineMatrix m` for all `m : ℕ`. -/
theorem isStrictlyRowDiagDominant_initSplineMatrix (m : ℕ) :
    (initSplineMatrix m).IsStrictlyRowDiagDominant :=
  Matrix.isStrictlyRowDiagDominant_of_pos_le_rowDomMargin two_pos
    (two_le_rowDomMargin_initSplineMatrix m)

/-- Unconditional invertibility (`IsUnit`) of `initSplineMatrix m` for all `m : ℕ`. -/
theorem isUnit_initSplineMatrix (m : ℕ) : IsUnit (initSplineMatrix m) :=
  Matrix.isUnit_of_pos_le_rowDomMargin two_pos (two_le_rowDomMargin_initSplineMatrix m)

/-- Varah $\ell_\infty$ inverse stability for `initSplineMatrix m`:
`‖(initSplineMatrix m)⁻¹ *ᵥ y‖ ≤ (1 / 2) * ‖y‖` for all `m : ℕ` and `y : Fin (m + 1) → ℝ`. -/
theorem norm_inv_mulVec_initSplineMatrix_le (m : ℕ) (y : Fin (m + 1) → ℝ) :
    ‖(initSplineMatrix m)⁻¹ *ᵥ y‖ ≤ (1 / 2 : ℝ) * ‖y‖ := by
  simpa [one_div] using Matrix.norm_inv_mulVec_le_of_pos_le_rowDomMargin two_pos
    (two_le_rowDomMargin_initSplineMatrix m) y

private lemma initSplineMatrix_mulVec_row {m : ℕ} (hm : 1 ≤ m) (σ₀ : ℤ → ℝ) (i : Fin (m + 1)) :
    (initSplineMatrix m *ᵥ (fun k : Fin (m + 1) ↦ σ₀ (k : ℕ))) i =
      if (i : ℕ) = 0 then 4 * σ₀ 0 + 2 * σ₀ 1
      else if (i : ℕ) = m then 2 * σ₀ ((m : ℤ) - 1) + 4 * σ₀ (m : ℤ)
      else σ₀ (((i : ℕ) : ℤ) - 1) + 4 * σ₀ (i : ℕ) + σ₀ (((i : ℕ) : ℤ) + 1) := by
  let v : Fin (m + 1) → ℝ := fun k ↦ σ₀ (k : ℕ)
  by_cases hi0 : (i : ℕ) = 0
  · have hi_eq : i = 0 := Fin.ext hi0; subst hi_eq
    rw [fin_mulVec_row_zero hm _ v fun j h0 h1 ↦ by simp [initSplineMatrix_apply, h0, h1]]
    simp [initSplineMatrix_apply, v]
  · by_cases him : (i : ℕ) = m
    · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him; subst hi_eq
      have hm_ne : m ≠ 0 := by omega
      have hm1_ne : m ≠ m - 1 := by omega
      have hm_sub : (((m - 1 : ℕ) : ℤ)) = (m : ℤ) - 1 := by omega
      rw [fin_mulVec_row_last hm _ v fun j h1 h2 ↦ by simp [initSplineMatrix_apply, hm_ne, h1, h2]]
      simp [initSplineMatrix_apply, hm_ne, hm1_ne, v, hm_sub]
    · have hilt : (i : ℕ) < m := by have := i.isLt; omega
      have hipos : 0 < (i : ℕ) := Nat.pos_of_ne_zero hi0
      rw [fin_mulVec_row_interior _ v hi0 him fun j h1 h2 h3 ↦ by
        simp [initSplineMatrix_apply, hi0, him, h1, h2, h3]]
      have him1_z : (((i : ℕ) - 1 : ℕ) : ℤ) = ((i : ℕ) : ℤ) - 1 := by omega
      simp only [initSplineMatrix_apply, hi0, him, ↓reduceIte,
        (by omega : (i : ℕ) - 1 + 1 = (i : ℕ)), fin_succ_ne i (by omega)]
      split_ifs <;> first | omega | (dsimp only [v]; rw [him1_z, Nat.cast_add, Nat.cast_one]; ring)

/-- Equivalence between the full `(m + 3)` initial-condition system and the boundary-eliminated
`initSplineMatrix` system together with the two eliminated ghost formulas (`1 ≤ m`, `0 < h`). -/
theorem initSplineMatrix_mulVec_eq_iff {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h)
    (σ₀ : ℤ → ℝ) (uInit : Fin (m + 1) → ℝ) (ux0 uxm : ℝ) :
    ((∀ i : Fin (m + 1), nodalSplineVal σ₀ (i : ℕ) = uInit i) ∧
      nodalSplineDeriv h σ₀ 0 = ux0 ∧ nodalSplineDeriv h σ₀ (m : ℤ) = uxm) ↔
    (initSplineMatrix m *ᵥ (fun i : Fin (m + 1) ↦ σ₀ (i : ℕ)) =
      initSplineRhs m h uInit ux0 uxm ∧
      σ₀ (-1) = σ₀ 1 - (h / 3) * ux0 ∧
      σ₀ ((m : ℤ) + 1) = σ₀ ((m : ℤ) - 1) + (h / 3) * uxm) := by
  have hh0 : h ≠ 0 := hh.ne'
  have hd0 : nodalSplineDeriv h σ₀ 0 = ux0 ↔ σ₀ (-1) = σ₀ 1 - (h / 3) * ux0 := by
    rw [nodalSplineDeriv_apply, show (0 : ℤ) - 1 = -1 by ring, show (0 : ℤ) + 1 = 1 by ring]
    constructor <;> intro hEq
    · have : -σ₀ (-1) + σ₀ 1 = (h / 3) * ux0 := by rw [← hEq]; field_simp
      linarith
    · rw [hEq]; field_simp; ring
  have hdm : nodalSplineDeriv h σ₀ (m : ℤ) = uxm ↔
      σ₀ ((m : ℤ) + 1) = σ₀ ((m : ℤ) - 1) + (h / 3) * uxm := by
    rw [nodalSplineDeriv_apply]; constructor <;> intro hEq
    · have : -σ₀ ((m : ℤ) - 1) + σ₀ ((m : ℤ) + 1) = (h / 3) * uxm := by rw [← hEq]; field_simp
      linarith
    · rw [hEq]; field_simp; ring
  have hz0 : ((0 : ℕ) : ℤ) = 0 := rfl
  have hzm : (((⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) : ℕ) : ℤ) = m := rfl
  constructor
  · rintro ⟨hval, hx0, hxm⟩
    have hg0 := hd0.mp hx0; have hgm := hdm.mp hxm; refine ⟨funext fun i ↦ ?_, hg0, hgm⟩
    rw [initSplineMatrix_mulVec_row hm, initSplineRhs_apply]; split_ifs with hi0 him
    · have h0 := hval 0
      rw [nodalSplineVal_apply, Fin.val_zero, hz0, zero_sub, zero_add, hg0] at h0; linarith
    · have hmr := hval ⟨m, Nat.lt_succ_self m⟩
      rw [nodalSplineVal_apply, hzm, hgm] at hmr; linarith
    · have hir := hval i; rw [nodalSplineVal_apply] at hir; exact hir
  · rintro ⟨hmul, hg0, hgm⟩
    refine ⟨fun i ↦ ?_, hd0.mpr hg0, hdm.mpr hgm⟩
    have hrow := congrFun hmul i
    rw [initSplineMatrix_mulVec_row hm, initSplineRhs_apply] at hrow; rw [nodalSplineVal_apply]
    split_ifs at hrow with hi0 him
    · have hi_eq : i = 0 := Fin.ext hi0
      rw [hi_eq, Fin.val_zero, hz0, zero_sub, zero_add, hg0]; linarith
    · have hi_eq : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext him
      rw [hi_eq, hzm, hgm]; linarith
    · exact hrow

/-- Unique recovery of the full `ℤ → ℝ` initial cubic B-spline coefficients supported on
`[-1, m + 1]` from nodal values `uInit` and endpoint derivatives `ux0`, `uxm` (`1 ≤ m`, `0 < h`). -/
theorem existsUnique_initSplineCoeffs {m : ℕ} (hm : 1 ≤ m) {h : ℝ} (hh : 0 < h)
    (uInit : Fin (m + 1) → ℝ) (ux0 uxm : ℝ) :
    ∃! σ₀ : ℤ → ℝ,
      (∀ k, k ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) → σ₀ k = 0) ∧
      (∀ i : Fin (m + 1), nodalSplineVal σ₀ (i : ℕ) = uInit i) ∧
      nodalSplineDeriv h σ₀ 0 = ux0 ∧ nodalSplineDeriv h σ₀ (m : ℤ) = uxm := by
  obtain ⟨v, hv, hv_uniq⟩ :=
    (isStrictlyRowDiagDominant_initSplineMatrix m).mulVec_bijective.existsUnique
      (initSplineRhs m h uInit ux0 uxm)
  let σ₀ := liftInitCoeffs m h ux0 uxm v
  have hfin : ∀ i : Fin (m + 1), σ₀ (i : ℕ) = v i := liftInitCoeffs_fin m h ux0 uxm v
  have h1 : σ₀ 1 = v ⟨1, by omega⟩ := by simpa using hfin ⟨1, by omega⟩
  have hm1 : σ₀ ((m : ℤ) - 1) = v ⟨m - 1, by omega⟩ := by
    have h' := hfin ⟨m - 1, by omega⟩; simp only [Nat.cast_sub hm, Nat.cast_one] at h'; exact h'
  have hneg1 : σ₀ (-1) = σ₀ 1 - (h / 3) * ux0 := by
    dsimp only [σ₀]; rw [liftInitCoeffs_neg_one hm, ← h1]
  have hsuccm : σ₀ ((m : ℤ) + 1) = σ₀ ((m : ℤ) - 1) + (h / 3) * uxm := by
    dsimp only [σ₀]; rw [liftInitCoeffs_succ_m hm, ← hm1]
  have hmul : initSplineMatrix m *ᵥ (fun i : Fin (m + 1) ↦ σ₀ (i : ℕ)) =
      initSplineRhs m h uInit ux0 uxm := by
    rw [show (fun i : Fin (m + 1) ↦ σ₀ (i : ℕ)) = v from funext hfin]; exact hv
  refine ⟨σ₀, ⟨fun k hk ↦ liftInitCoeffs_eq_zero_of_not_mem m h ux0 uxm v hk,
    (initSplineMatrix_mulVec_eq_iff hm hh σ₀ uInit ux0 uxm).mpr ⟨hmul, hneg1, hsuccm⟩⟩, ?_⟩
  rintro σ' ⟨hsupp', hval', hx0', hxm'⟩
  have hmul' := (initSplineMatrix_mulVec_eq_iff hm hh σ' uInit ux0 uxm).mp ⟨hval', hx0', hxm'⟩
  have hv_eq : (fun i : Fin (m + 1) ↦ σ' (i : ℕ)) = v := hv_uniq _ hmul'.1
  ext k
  by_cases hneg : k = -1
  · subst hneg; rw [hneg1, hmul'.2.1, h1]
    have h' := congrFun hv_eq ⟨1, by omega⟩; dsimp at h'; rw [h']
  · by_cases hk : 0 ≤ k ∧ k ≤ m
    · let idx : Fin (m + 1) := ⟨k.toNat, by omega⟩
      have hidx : ((idx : ℕ) : ℤ) = k := by dsimp [idx]; omega
      rw [← hidx, hfin idx]; exact congrFun hv_eq idx
    · by_cases hsucc : k = (m : ℤ) + 1
      · subst hsucc; rw [hsuccm, hmul'.2.2, hm1]
        have h' := congrFun hv_eq ⟨m - 1, by omega⟩; dsimp at h'
        rw [Nat.cast_sub hm, Nat.cast_one] at h'; rw [h']
      · have hnot : k ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) := by rw [Finset.mem_Icc]; omega
        dsimp only [σ₀]; rw [liftInitCoeffs_eq_zero_of_not_mem m h ux0 uxm v hnot, hsupp' k hnot]

private lemma shockSolution_unit_val_bounds {x : ℝ} (hx : 0 < x) :
    0 < shockSolution 1 x 1 ∧ shockSolution 1 x 1 < x := by
  rw [shockSolution_def]
  have ht0 : 0 < shockT0 1 := shockT0_pos 1
  have hk : 0 < Real.sqrt (1 / shockT0 1) * Real.exp (x ^ 2 / (4 * 1 * 1)) := by positivity
  rw [div_one]; exact ⟨div_pos hx (by linarith), div_lt_self hx (by linarith)⟩

/-- Concrete intended-domain pipeline witness built on `shockSolution` at `ν = 1`, `t₀ = 1`,
`x₀ = 0`, `h = 1 / 2`, `dt = 1 / 100`, `m = 2`: the unique initial cubic B-spline interpolant
`σ₀` satisfies all cell-Péclet boundary bounds and interior step-size bounds, yielding strict row
diagonal dominance, invertibility, and unique solvability for every boundary condition pair
`(U₀, Uₘ)`. -/
theorem exists_collocation_pipeline_witness :
    let m : ℕ := 2; let h : ℝ := 1 / 2; let dt : ℝ := 1 / 100; let ν : ℝ := 1
    let uInit : Fin (m + 1) → ℝ := fun i ↦ shockSolution ν (gridPoint 0 h (i : ℕ)) 1
    let ux0 : ℝ := deriv (fun ξ ↦ shockSolution ν ξ 1) 0
    let uxm : ℝ := deriv (fun ξ ↦ shockSolution ν ξ 1) 1
    ∃ σ₀ : ℤ → ℝ,
      (∀ k, k ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) → σ₀ k = 0) ∧
      (∀ i : Fin (m + 1), spaceSplineApprox 0 h m σ₀ (gridPoint 0 h (i : ℕ)) = uInit i) ∧
      HasDerivAt (spaceSplineApprox 0 h m σ₀) ux0 (gridPoint 0 h 0) ∧
      HasDerivAt (spaceSplineApprox 0 h m σ₀) uxm (gridPoint 0 h (m : ℤ)) ∧
      (linearizedStepMatrix m dt h ν σ₀).IsStrictlyRowDiagDominant ∧
      IsUnit (linearizedStepMatrix m dt h ν σ₀) ∧
      ∀ U₀ Uₘ : ℝ, ∃! σ₁ : ℤ → ℝ,
        (∀ k, k ∉ Finset.Icc (-1 : ℤ) ((m : ℤ) + 1) → σ₁ k = 0) ∧
        (∀ i ∈ Finset.Icc (0 : ℤ) (m : ℤ),
          linCollocLhs dt h ν σ₀ σ₁ i = linCollocRhs dt h ν σ₀ i) ∧
        nodalSplineVal σ₁ 0 = U₀ - nodalSplineVal σ₀ 0 ∧
        nodalSplineVal σ₁ (m : ℤ) = Uₘ - nodalSplineVal σ₀ (m : ℤ) := by
  dsimp only
  let uInit : Fin 3 → ℝ := fun i ↦ shockSolution 1 (gridPoint 0 (1 / 2) (i : ℕ)) 1
  let ux0 : ℝ := deriv (fun ξ ↦ shockSolution 1 ξ 1) 0
  let uxm : ℝ := deriv (fun ξ ↦ shockSolution 1 ξ 1) 1
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hdt : (0 : ℝ) < 1 / 100 := by norm_num
  obtain ⟨σ₀, ⟨hsupp, hval, hx0, hxm⟩, -⟩ :=
    existsUnique_initSplineCoeffs (by omega : 1 ≤ 2) hh uInit ux0 uxm
  have hu0 : uInit 0 = 0 := by simp [uInit, gridPoint_apply]
  have hu1 : 0 < uInit 1 ∧ uInit 1 < 1 / 2 := by
    simpa [uInit, gridPoint_apply] using shockSolution_unit_val_bounds hh
  have hu2 : 0 < uInit 2 ∧ uInit 2 < 1 := by
    simpa [uInit, gridPoint_apply, show (2 : ℝ) * (1 / 2) = 1 by norm_num] using
      shockSolution_unit_val_bounds one_pos
  have h0_val : nodalSplineVal σ₀ 0 = 0 := by simpa [hu0] using hval 0
  have hux0_bounds : 0 < ux0 ∧ ux0 < 1 := by
    let k0 : ℝ := Real.sqrt (shockT0 1 / 1) * Real.exp 0
    have hk0 : 0 < k0 := by dsimp [k0]; have := shockT0_pos 1; positivity
    have hux : ux0 = k0 / (1 + k0) := by
      rw [show ux0 = deriv (fun ξ ↦ shockSolution 1 ξ 1) 0 from rfl,
        (hasDerivAt_shockSolution_x (x := 0) one_ne_zero one_pos).deriv,
        shockColeHopfPotential_def,
        (hasDerivAt_shockColeHopfPotential_x (x := 0) one_ne_zero one_ne_zero).deriv,
        (hasDerivAt_deriv_shockColeHopfPotential_x (x := 0) one_ne_zero one_ne_zero).deriv]
      dsimp [k0]; norm_num; field_simp [show 1 + Real.sqrt (shockT0 1) ≠ 0 by positivity]
    rw [hux]; exact ⟨div_pos hk0 (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  have huxm_bounds : 0 < uxm ∧ uxm ≤ 1 := by
    let k1 : ℝ := Real.sqrt (shockT0 1 / 1) * Real.exp (-1 ^ 2 / (4 * 1 * 1))
    have hk1 : 0 < k1 := by dsimp [k1]; have := shockT0_pos 1; positivity
    have hux : uxm = ((1 / 2) * k1 * (1 + 2 * k1)) / (1 + k1) ^ 2 := by
      rw [show uxm = deriv (fun ξ ↦ shockSolution 1 ξ 1) 1 from rfl,
        (hasDerivAt_shockSolution_x (x := 1) one_ne_zero one_pos).deriv,
        shockColeHopfPotential_def,
        (hasDerivAt_shockColeHopfPotential_x (x := 1) one_ne_zero one_ne_zero).deriv,
        (hasDerivAt_deriv_shockColeHopfPotential_x (x := 1) one_ne_zero one_ne_zero).deriv]
      have hden : 1 + k1 ≠ 0 := by positivity
      dsimp [k1] at hden ⊢; field_simp [hden]; ring
    rw [hux]; exact ⟨by positivity, (div_le_one (by positivity)).mpr (by nlinarith)⟩
  let v₀ : Fin 3 → ℝ := fun i ↦ σ₀ (i : ℕ)
  let y : Fin 3 → ℝ := initSplineRhs 2 (1 / 2) uInit ux0 uxm
  have hv_eq : v₀ = (initSplineMatrix 2)⁻¹ *ᵥ y := by
    have hmul : initSplineMatrix 2 *ᵥ v₀ = y :=
      ((initSplineMatrix_mulVec_eq_iff (by omega : 1 ≤ 2) hh σ₀ uInit ux0 uxm).mp
        ⟨hval, hx0, hxm⟩).1
    have hdet : IsUnit (initSplineMatrix 2).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_initSplineMatrix 2)
    rw [← hmul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hv_norm : ‖v₀‖ ≤ 7 / 12 := by
    have hy : ‖y‖ ≤ 7 / 6 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i; fin_cases i
      · simp only [y, initSplineRhs_apply, Real.norm_eq_abs, ↓reduceIte, hu0, zero_add]
        rw [abs_of_nonneg (by linarith [hux0_bounds.1])]; linarith [hux0_bounds.2]
      · simp only [y, initSplineRhs_apply, Real.norm_eq_abs, Nat.one_ne_zero, ↓reduceIte,
          show (1 : ℕ) ≠ 2 by decide]
        change |uInit 1| ≤ 7 / 6; rw [abs_of_pos hu1.1]; linarith [hu1.2]
      · simp only [y, initSplineRhs_apply, Real.norm_eq_abs, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]
        change |uInit 2 - (1 / 2) / 3 * uxm| ≤ 7 / 6
        rw [abs_sub_le_iff]; constructor <;> linarith [hu2.1, hu2.2, huxm_bounds.1, huxm_bounds.2]
    rw [hv_eq]; linarith [norm_inv_mulVec_initSplineMatrix_le 2 y]
  have hσ0_abs : |σ₀ 0| ≤ 7 / 12 := by
    simpa [v₀, Real.norm_eq_abs] using (norm_le_pi_norm v₀ 0).trans hv_norm
  have hσ2_abs : |σ₀ 2| ≤ 7 / 12 := by
    simpa [v₀, Real.norm_eq_abs] using (norm_le_pi_norm v₀ 2).trans hv_norm
  have hpec0 : (1 / 2 : ℝ) * |nodalSplineVal σ₀ 0| < 2 * 1 := by rw [h0_val, abs_zero]; norm_num
  have hpec2 : (1 / 2 : ℝ) * |nodalSplineVal σ₀ 2| < 2 * 1 := by
    have h2 : nodalSplineVal σ₀ 2 = uInit 2 := by simpa using hval 2
    rw [h2, abs_of_pos hu2.1]; linarith [hu2.2]
  have hint : ∀ i ∈ Finset.Ioo (0 : ℤ) 2,
      6 * (1 / 100 : ℝ) * |nodalSplineDeriv (1 / 2) σ₀ i| +
        3 * ((1 / 100 : ℝ) / (1 / 2)) * |nodalSplineVal σ₀ i| < 2 := by
    intro i hi; rw [Finset.mem_Ioo] at hi; have hi1 : i = 1 := by omega
    have h1v : nodalSplineVal σ₀ 1 = uInit 1 := by simpa using hval 1
    have hd1 : |nodalSplineDeriv (1 / 2) σ₀ 1| ≤ 7 := by
      rw [nodalSplineDeriv_apply, show (1 : ℤ) - 1 = 0 by ring, show (1 : ℤ) + 1 = 2 by ring,
        show (3 : ℝ) / (1 / 2) = 6 by norm_num, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have htri : |-σ₀ 0 + σ₀ 2| ≤ |σ₀ 0| + |σ₀ 2| := by
        simpa [abs_neg] using abs_add_le (-σ₀ 0) (σ₀ 2)
      linarith
    rw [hi1, h1v, abs_of_pos hu1.1]; linarith [hu1.2]
  refine ⟨σ₀, hsupp, fun i ↦ ?_, ?_, ?_,
    isStrictlyRowDiagDominant_linearizedStepMatrix (by omega : 1 ≤ 2) hdt hh one_pos σ₀
      hpec0 hpec2 hint,
    isUnit_linearizedStepMatrix (by omega : 1 ≤ 2) hdt hh one_pos σ₀ hpec0 hpec2 hint,
    fun U₀ Uₘ ↦ existsUnique_linearizedStep_coeffs (by omega : 1 ≤ 2) hdt hh one_pos σ₀
      (U₀ - nodalSplineVal σ₀ 0) (Uₘ - nodalSplineVal σ₀ 2) hpec0 hpec2 hint⟩
  · change spaceSplineApprox 0 (1 / 2) 2 σ₀ (gridPoint 0 (1 / 2) (i : ℕ)) = uInit i
    rw [spaceSplineApprox_grid hh σ₀ (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg _, by
      exact_mod_cast Nat.le_of_lt_succ i.isLt⟩)]
    exact (nodalSplineVal_apply σ₀ _).symm.trans (hval i)
  · have he := hasDerivAt_spaceSplineApprox_grid (x₀ := 0) (m := 2) hh σ₀
      (Finset.mem_Icc.mpr ⟨le_rfl, (by omega : (0 : ℤ) ≤ 2)⟩)
    rwa [show (3 / (1 / 2 : ℝ)) * (-σ₀ (0 - 1) + σ₀ (0 + 1)) =
      nodalSplineDeriv (1 / 2) σ₀ 0 from rfl, hx0] at he
  · have he := hasDerivAt_spaceSplineApprox_grid (x₀ := 0) (m := 2) hh σ₀
      (Finset.mem_Icc.mpr ⟨(by omega : (0 : ℤ) ≤ 2), le_rfl⟩)
    change HasDerivAt (spaceSplineApprox 0 (1 / 2) 2 σ₀)
      (nodalSplineDeriv (1 / 2) σ₀ 2) (gridPoint 0 (1 / 2) 2) at he
    rw [show ((2 : ℕ) : ℤ) = 2 from rfl] at hxm; rwa [hxm] at he

end InitialCondition

end Papers.arxiv_2510_09408
