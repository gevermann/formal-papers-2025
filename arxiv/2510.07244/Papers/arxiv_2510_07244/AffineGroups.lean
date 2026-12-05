module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Mućka, A. B. Romanowska, "Geometry of
   dyadic polygons II: isomorphisms of dyadic triangles", arXiv:2510.07244,
   https://arxiv.org/abs/2510.07244. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07244.IntervalsAndHulls

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Affine Operations, Real Lifts, Dyadic Interval Classification, and 2-Simplices

This module completes Sections 2 and 3.1 of `arXiv:2510.07244` and develops the
$\mathrm{GA}(2, \mathbb{D})$ infrastructure used for unique affine extensions:

1. **Affine operations and $\mathrm{GA}(2, \mathbb{D})$ helpers**: `dyadicAffineOp`
   (Eq. `(2.1)`), `toRealAffine`, `affineEquiv_eq_rowAffineEquiv`, `rowAffineEquiv_eq_iff`, and
   `dyadicTriangleSet_image_eq_of_map_points`.
2. **Arbitrary dyadic intervals and 2-simplices**: `exists_unique_cbModeIso_dyadicInterval_of_lt`
   (Section 3.1), `exists_interior_step_mem_dyadicTriangleSet`, and
   `cbModeIso_hatTriangle_one_of_eq_convexHull` (Section 2).

## Source correspondence

From `AMAR2_GDP2__ArXiv.tex`:
- Section 2, Eq. `(2.1)`, $2$-simplices (L166–168).
- Section 3.1 (each non-trivial interval of $\mathbb{D}$ is isomorphic to a unique $\mathbb{D}_k$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-! ### 1. Affine Operations, Real Affine Lifts, and Triangle Images -/

/-- Binary affine combination operation `ab r = a (1 - r) + b r` from Eq. `(2.1)`. -/
def dyadicAffineOp {M : Type*} [AddCommGroup M] [Module Dyadic M]
    (a b : M) (r : Dyadic) : M :=
  (1 - r) • a + r • b

/-- Unapplied unfolding of `dyadicAffineOp`. -/
theorem dyadicAffineOp_def {M : Type*} [AddCommGroup M] [Module Dyadic M] :
    (dyadicAffineOp : M → M → Dyadic → M) = fun a b r ↦ (1 - r) • a + r • b := by
  rfl

/-- Pointwise evaluation of `dyadicAffineOp`. -/
@[simp, grind =]
theorem dyadicAffineOp_apply {M : Type*} [AddCommGroup M] [Module Dyadic M]
    (a b : M) (r : Dyadic) :
    dyadicAffineOp a b r = (1 - r) • a + r • b := by
  rfl

/-- `dyadicAffineOp a b r` agrees with Mathlib's `AffineMap.lineMap a b r`. -/
theorem dyadicAffineOp_eq_lineMap {M : Type*} [AddCommGroup M] [Module Dyadic M]
    (a b : M) (r : Dyadic) :
    dyadicAffineOp a b r = AffineMap.lineMap a b r := by
  rw [dyadicAffineOp_apply, AffineMap.lineMap_apply_module']
  module

/-- Evaluating `dyadicAffineOp` at `1 / 2` (`Dyadic.step 1`) gives `midpoint Dyadic`. -/
theorem dyadicAffineOp_step_one {M : Type*} [AddCommGroup M] [Module Dyadic M] (a b : M) :
    dyadicAffineOp a b (Dyadic.step 1) = midpoint Dyadic a b := by
  rw [dyadicAffineOp_apply, midpoint_eq_smul_add Dyadic, Dyadic.invOf_two]
  have h1 : (1 : Dyadic) - Dyadic.step 1 = Dyadic.step 1 := by
    have h2 : (2 : Dyadic) * Dyadic.step 1 = 1 := Dyadic.two_mul_step_one
    linarith
  rw [h1, ← smul_add]

/-- Lift an element `Φ : DyadicAffineGroup` to a real affine equivalence `RealPlane ≃ᵃ[ℝ] RealPlane`
satisfying `toRealVec (Φ x) = toRealAffine Φ (toRealVec x)`. -/
noncomputable def toRealAffine (Φ : DyadicAffineGroup) : RealPlane ≃ᵃ[ℝ] RealPlane :=
  let M : Matrix (Fin 2) (Fin 2) Dyadic := rowMatrixOfAffineEquiv Φ
  let N : Matrix (Fin 2) (Fin 2) Dyadic := rowMatrixOfAffineEquiv Φ.symm
  let Mℝ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.map M Dyadic.toReal
  let Nℝ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.map N Dyadic.toReal
  have hlin : ∀ (Ψ : DyadicAffineGroup) (v : DyadicPlane),
      Ψ.linear v = Matrix.vecMul v (rowMatrixOfAffineEquiv Ψ) := by
    intro Ψ v
    have hv : v = v 0 • Pi.single 0 1 + v 1 • Pi.single 1 1 := by
      ext k; fin_cases k <;> simp
    conv_lhs => rw [hv]
    ext k
    simp [rowMatrixOfAffineEquiv_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
      map_add, map_smul]
  have hMN : M * N = 1 := by
    ext i j
    have hcomp : Φ.symm.linear (Φ.linear (Pi.single i 1)) = Pi.single i 1 :=
      Φ.linear.symm_apply_apply _
    rw [hlin Φ, hlin Φ.symm, Matrix.vecMul_vecMul] at hcomp
    have hrow := congr_fun hcomp j
    fin_cases i <;> fin_cases j <;>
      simpa [M, N, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply] using hrow
  have hNM : N * M = 1 := by
    ext i j
    have hcomp : Φ.linear (Φ.symm.linear (Pi.single i 1)) = Pi.single i 1 :=
      Φ.linear.apply_symm_apply _
    rw [hlin Φ.symm, hlin Φ, Matrix.vecMul_vecMul] at hcomp
    have hrow := congr_fun hcomp j
    fin_cases i <;> fin_cases j <;>
      simpa [M, N, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply] using hrow
  have hMNℝ : Mℝ * Nℝ = 1 := by
    ext i j
    have hij := congrArg Dyadic.toReal (congr_fun (congr_fun hMN i) j)
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hij ⊢
    simp only [Mℝ, Nℝ, Matrix.map_apply, Matrix.one_apply] at hij ⊢
    split_ifs at hij ⊢
    · simpa [Dyadic.toReal_add, Dyadic.toReal_mul, Dyadic.toReal_one] using hij
    · simpa [Dyadic.toReal_add, Dyadic.toReal_mul, Dyadic.toReal_zero] using hij
  have hNMℝ : Nℝ * Mℝ = 1 := by
    ext i j
    have hij := congrArg Dyadic.toReal (congr_fun (congr_fun hNM i) j)
    rw [Matrix.mul_apply, Fin.sum_univ_two] at hij ⊢
    simp only [Mℝ, Nℝ, Matrix.map_apply, Matrix.one_apply] at hij ⊢
    split_ifs at hij ⊢
    · simpa [Dyadic.toReal_add, Dyadic.toReal_mul, Dyadic.toReal_one] using hij
    · simpa [Dyadic.toReal_add, Dyadic.toReal_mul, Dyadic.toReal_zero] using hij
  let linℝ : RealPlane ≃ₗ[ℝ] RealPlane :=
    { toFun := fun x ↦ Matrix.vecMul x Mℝ
      map_add' := fun x y ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      map_smul' := fun c x ↦ by
        ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      invFun := fun y ↦ Matrix.vecMul y Nℝ
      left_inv := fun x ↦ by simp [Matrix.vecMul_vecMul, hMNℝ]
      right_inv := fun y ↦ by simp [Matrix.vecMul_vecMul, hNMℝ] }
  linℝ.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ RealPlane (toRealVec (Φ 0)))

/-- `toRealAffine Φ` agrees with `Φ` on `DyadicPlane` via `toRealVec`. -/
@[simp, grind =]
theorem toRealAffine_toRealVec (Φ : DyadicAffineGroup) (x : DyadicPlane) :
    toRealAffine Φ (toRealVec x) = toRealVec (Φ x) := by
  rw [affineEquiv_apply_eq_vecMul Φ x]
  dsimp [toRealAffine]
  ext j
  simp [vadd_eq_add, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Dyadic.toReal_add,
    Dyadic.toReal_mul]

/-- Every `Φ : DyadicAffineGroup` equals `rowAffineEquiv (rowMatrixOfAffineEquiv Φ) _ (Φ 0)`. -/
theorem affineEquiv_eq_rowAffineEquiv (Φ : DyadicAffineGroup) :
    Φ = rowAffineEquiv (rowMatrixOfAffineEquiv Φ) (isUnit_det_rowMatrixOfAffineEquiv Φ) (Φ 0) := by
  ext x j
  rw [rowAffineEquiv_apply, affineEquiv_apply_eq_vecMul Φ x, vadd_eq_add]

/-- Two `rowAffineEquiv` maps are equal if and only if their matrices and translations match. -/
theorem rowAffineEquiv_eq_iff (M₁ M₂ : Matrix (Fin 2) (Fin 2) Dyadic)
    (h₁ : IsUnit M₁.det) (h₂ : IsUnit M₂.det) (v₁ v₂ : DyadicPlane) :
    rowAffineEquiv M₁ h₁ v₁ = rowAffineEquiv M₂ h₂ v₂ ↔ M₁ = M₂ ∧ v₁ = v₂ := by
  constructor
  · intro heq
    have hv : v₁ = v₂ := by
      have h0 := DFunLike.congr_fun heq 0
      simpa [rowAffineEquiv_apply] using h0
    refine ⟨?_, hv⟩
    ext i j
    have hi := DFunLike.congr_fun heq (Pi.single i 1)
    simp only [rowAffineEquiv_apply, hv, vadd_eq_add, add_right_inj] at hi
    have hij := congr_fun hi j
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hij
  · rintro ⟨rfl, rfl⟩
    rfl

/-- If `Φ : DyadicAffineGroup` permutes the vertices of `t₁` onto those of `t₂`, then
`Φ '' dyadicTriangleSet t₁ = dyadicTriangleSet t₂`. -/
theorem dyadicTriangleSet_image_eq_of_map_points (Φ : DyadicAffineGroup)
    (t₁ t₂ : DyadicTriangle) (σ : Equiv.Perm (Fin 3))
    (hpts : ∀ i : Fin 3, Φ (t₁.points i) = t₂.points (σ i)) :
    Φ '' dyadicTriangleSet t₁ = dyadicTriangleSet t₂ := by
  let Φℝ := toRealAffine Φ
  have htri : (toRealTriangle t₁).map Φℝ.toAffineMap Φℝ.injective =
      (toRealTriangle t₂).reindex σ.symm := by
    ext i c
    have hi := congr_arg toRealVec (hpts i)
    rw [← toRealAffine_toRealVec] at hi
    simpa [Affine.Simplex.map, Affine.Simplex.reindex, Φℝ, Function.comp_apply] using
      congr_fun hi c
  have hclosed : Φℝ '' (toRealTriangle t₁).closedInterior = (toRealTriangle t₂).closedInterior := by
    have hreindex : ((toRealTriangle t₂).reindex σ.symm).closedInterior =
        (toRealTriangle t₂).closedInterior := by
      ext y
      simp only [Affine.Simplex.closedInterior]
      constructor
      · rintro ⟨w, hw1, hw01, rfl⟩
        have hw1' : ∑ j, w (σ.symm j) = 1 := by
          simpa using (Equiv.sum_comp σ.symm w).trans hw1
        refine ⟨fun j ↦ w (σ.symm j), hw1', fun j ↦ hw01 _, ?_⟩
        rw [Finset.univ.affineCombination_eq_linear_combination _ w hw1,
          Finset.univ.affineCombination_eq_linear_combination _ (fun j ↦ w (σ.symm j)) hw1']
        have heq := Equiv.sum_comp σ (fun j ↦ w (σ.symm j) • (toRealTriangle t₂).points j)
        simpa [Affine.Simplex.reindex] using heq.symm
      · rintro ⟨w, hw1, hw01, rfl⟩
        have hw1' : ∑ i, w (σ i) = 1 := by
          simpa using (Equiv.sum_comp σ w).trans hw1
        refine ⟨fun i ↦ w (σ i), hw1', fun i ↦ hw01 _, ?_⟩
        rw [Finset.univ.affineCombination_eq_linear_combination _ (fun i ↦ w (σ i)) hw1',
          Finset.univ.affineCombination_eq_linear_combination _ w hw1]
        simpa [Affine.Simplex.reindex] using
          Equiv.sum_comp σ (fun j ↦ w j • (toRealTriangle t₂).points j)
    have him := (toRealTriangle t₁).closedInterior_map (f := Φℝ.toAffineMap) Φℝ.injective
    rw [htri, hreindex] at him
    exact him.symm
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_dyadicTriangleSet_iff, ← toRealAffine_toRealVec, ← hclosed]
    exact ⟨toRealVec x, (mem_dyadicTriangleSet_iff t₁ x).mp hx, rfl⟩
  · intro hy
    refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
    rw [mem_dyadicTriangleSet_iff]
    rw [mem_dyadicTriangleSet_iff, ← hclosed] at hy
    rcases hy with ⟨u, hu, huy⟩
    have hsym : toRealVec (Φ.symm y) = u := by
      apply Φℝ.injective
      rw [toRealAffine_toRealVec, Φ.apply_symm_apply, huy]
    rwa [hsym]

/-! ### 2. Classification of Arbitrary Dyadic Intervals and 2-Simplices -/

/-- Section 3.1: every non-trivial closed dyadic interval `[a, b]` ($a < b$ in `Dyadic`) is
isomorphic as a $\mathcal{CB}$-mode to a unique odd dyadic interval `dyadicInterval k`. -/
theorem exists_unique_cbModeIso_dyadicInterval_of_lt {a b : Dyadic} (hab : a < b) :
    ∃! k : ℕ, 0 < k ∧ Odd k ∧
      Nonempty (CBModeIso (convex_Icc a b) (convex_dyadicInterval k)) := by
  have hba_pos : (0 : Dyadic) < b - a := sub_pos.mpr hab
  obtain ⟨m, p, hm_odd, hrat⟩ := Dyadic.exists_odd_mul_two_zpow hba_pos.ne'
  have hm_pos : 0 < m := by
    have hrat_pos : (0 : ℚ) < (b - a).toRat := by
      rw [← Dyadic.toRat_zero, Dyadic.toRat_lt_toRat_iff]
      exact hba_pos
    rw [hrat] at hrat_pos
    have h2p : (0 : ℚ) < (2 : ℚ) ^ p := zpow_pos (by norm_num) p
    have : (0 : ℚ) < (m : ℚ) := (mul_pos_iff_of_pos_right h2p).mp hrat_pos
    exact_mod_cast this
  lift m to ℕ using hm_pos.le with k
  have hk_pos : 0 < k := by exact_mod_cast hm_pos
  have hk_odd : Odd k := by
    rcases hm_odd with ⟨r, hr⟩
    have hr0 : 0 ≤ r := by omega
    lift r to ℕ using hr0 with rnat
    exact ⟨rnat, by omega⟩
  let u : Dyadic := (Dyadic.twoPow (-p) : Dyadic)
  let v : Dyadic := (Dyadic.twoPow p : Dyadic)
  have huv : u * v = 1 := by
    dsimp [u, v]
    rw [← Units.val_mul, ← Dyadic.twoPow_add, neg_add_cancel, Dyadic.twoPow_zero, Units.val_one]
  have hvu : v * u = 1 := by rw [mul_comm, huv]
  let lin : Dyadic ≃ₗ[Dyadic] Dyadic :=
    { toFun := fun x ↦ u • x
      map_add' := fun x y ↦ smul_add u x y
      map_smul' := fun c x ↦ smul_comm u c x
      invFun := fun y ↦ v • y
      left_inv := fun x ↦ by
        simp only [smul_eq_mul, ← mul_assoc, hvu, one_mul]
      right_inv := fun y ↦ by
        simp only [smul_eq_mul, ← mul_assoc, huv, one_mul] }
  let Φ : Dyadic ≃ᵃ[Dyadic] Dyadic :=
    (AffineEquiv.constVAdd Dyadic Dyadic (-a)).trans lin.toAffineEquiv
  have hΦ_apply : ∀ x : Dyadic, Φ x = u * (x - a) := by
    intro x
    simp [Φ, lin, vadd_eq_add, sub_eq_add_neg, add_comm]
  have hu_pos : (0 : Dyadic) < u := Dyadic.twoPow_pos (-p)
  have hba_eq : u * (b - a) = (k : Dyadic) := by
    apply Dyadic.ext
    rw [Dyadic.toRat_mul, Dyadic.toRat_natCast, hrat]
    simp only [u, Dyadic.toRat_twoPow]
    rw [← Int.cast_natCast (R := ℚ) k, mul_left_comm, ← zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0),
      neg_add_cancel, zpow_zero, mul_one]
  have hΦ_im : Φ '' Set.Icc a b = dyadicInterval k := by
    ext y
    constructor
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      rw [mem_dyadicInterval_iff, hΦ_apply]
      refine ⟨mul_nonneg hu_pos.le (sub_nonneg.mpr hax), ?_⟩
      calc
        u * (x - a) ≤ u * (b - a) := mul_le_mul_of_nonneg_left (sub_le_sub_right hxb a) hu_pos.le
        _ = (k : Dyadic) := hba_eq
    · intro hy
      rw [mem_dyadicInterval_iff] at hy
      refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      have hsym : Φ.symm y = a + v * y := by
        rw [AffineEquiv.symm_apply_eq, hΦ_apply]
        calc
          y = 1 * y := (one_mul y).symm
          _ = (u * v) * y := by rw [huv]
          _ = u * ((a + v * y) - a) := by ring
      have hv_pos : (0 : Dyadic) < v := Dyadic.twoPow_pos p
      have hvk : v * (k : Dyadic) = b - a := by
        calc
          v * (k : Dyadic) = v * (u * (b - a)) := by rw [hba_eq]
          _ = (v * u) * (b - a) := by ring
          _ = b - a := by rw [hvu, one_mul]
      rw [hsym]
      refine ⟨le_add_of_nonneg_right (mul_nonneg hv_pos.le hy.1), ?_⟩
      have hle : v * y ≤ v * (k : Dyadic) := mul_le_mul_of_nonneg_left hy.2 hv_pos.le
      linarith
  refine ⟨k, ⟨hk_pos, hk_odd, ⟨cbModeIsoOfAffine (convex_Icc a b)
    (convex_dyadicInterval k) Φ hΦ_im⟩⟩, ?_⟩
  rintro k' ⟨hk'pos, hk'odd, ⟨φ'⟩⟩
  have hiso : Nonempty (CBModeIso (convex_dyadicInterval k') (convex_dyadicInterval k)) :=
    ⟨φ'.symm.trans (cbModeIsoOfAffine (convex_Icc a b) (convex_dyadicInterval k) Φ hΦ_im)⟩
  exact (cbModeIso_dyadicInterval_iff hk'pos hk_pos hk'odd hk_odd).mp hiso

/-- Every `dyadicTriangleSet t` contains an interior point `z₀` together with unit-axis
displacements `z₀ + 2⁻ᴺ e₁` and `z₀ + 2⁻ᴺ e₂`. -/
theorem exists_interior_step_mem_dyadicTriangleSet (t : DyadicTriangle) :
    ∃ (z₀ : DyadicPlane) (N : ℕ),
      z₀ ∈ dyadicTriangleSet t ∧
      z₀ + Dyadic.step (N : ℤ) • ![1, 0] ∈ dyadicTriangleSet t ∧
      z₀ + Dyadic.step (N : ℤ) • ![0, 1] ∈ dyadicTriangleSet t := by
  let p0 := toRealVec (t.points 0)
  let p1 := toRealVec (t.points 1)
  let p2 := toRealVec (t.points 2)
  let d1 := p1 - p0
  let d2 := p2 - p0
  let D : ℝ := d1 0 * d2 1 - d1 1 * d2 0
  have hD_ne : D ≠ 0 := by
    intro h0
    have hind := (affineIndependent_iff_linearIndependent_vsub ℝ (toRealTriangle t).points 0).mp
      (toRealTriangle t).independent
    rw [Fintype.linearIndependent_iff] at hind
    let g : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ if x.1 = 1 then d2 0 else -d1 0
    have hu : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    have hsum0 : ∑ x : {x : Fin 3 // x ≠ 0},
        g x • ((toRealTriangle t).points x.1 -ᵥ (toRealTriangle t).points 0) = 0 := by
      rw [hu, Finset.sum_pair (by decide)]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
        Pi.sub_apply, g, Fin.isValue, ↓reduceIte, Fin.reduceEq, toRealTriangle_points]
      fin_cases j
      · change d2 0 * d1 0 + (-d1 0) * d2 0 = 0
        ring
      · change d2 0 * d1 1 + (-d1 0) * d2 1 = 0
        linear_combination -h0
    have hc0 := hind g hsum0
    have hd20 : d2 0 = 0 := by simpa [g] using hc0 ⟨1, by decide⟩
    have hd10 : d1 0 = 0 := by
      have := hc0 ⟨2, by decide⟩
      simp only [g] at this
      exact neg_eq_zero.mp this
    let g1 : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ if x.1 = 1 then d2 1 else -d1 1
    have hsum1 : ∑ x : {x : Fin 3 // x ≠ 0},
        g1 x • ((toRealTriangle t).points x.1 -ᵥ (toRealTriangle t).points 0) = 0 := by
      rw [hu, Finset.sum_pair (by decide)]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
        Pi.sub_apply, g1, Fin.isValue, ↓reduceIte, Fin.reduceEq, toRealTriangle_points]
      fin_cases j
      · change d2 1 * d1 0 + (-d1 1) * d2 0 = 0
        rw [hd10, hd20]; ring
      · change d2 1 * d1 1 + (-d1 1) * d2 1 = 0
        ring
    have hc1 := hind g1 hsum1
    have hd21 : d2 1 = 0 := by simpa [g1] using hc1 ⟨1, by decide⟩
    have hd11 : d1 1 = 0 := by
      have := hc1 ⟨2, by decide⟩
      simp only [g1] at this
      exact neg_eq_zero.mp this
    let g2 : {x : Fin 3 // x ≠ 0} → ℝ := fun x ↦ if x.1 = 1 then 1 else 0
    have hsum2 : ∑ x : {x : Fin 3 // x ≠ 0},
        g2 x • ((toRealTriangle t).points x.1 -ᵥ (toRealTriangle t).points 0) = 0 := by
      rw [hu, Finset.sum_pair (by decide)]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
        Pi.sub_apply, g2, Fin.isValue, ↓reduceIte, Fin.reduceEq, toRealTriangle_points,
        one_mul, zero_mul, add_zero]
      fin_cases j
      · exact hd10
      · exact hd11
    have h10 : (1 : ℝ) = 0 := by simpa [g2] using hind g2 hsum2 ⟨1, by decide⟩
    norm_num at h10
  let B : ℝ := (|d1 0| + |d1 1| + |d2 0| + |d2 1| + 1) / |D|
  have hB_pos : 0 < B := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (show 0 < (1 : ℝ) / (8 * B) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let δ : Dyadic := Dyadic.step (N : ℤ)
  have hδR : δ.toReal = (1 / 2 : ℝ) ^ N := by
    dsimp [δ]
    rw [Dyadic.toReal_step, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  have hδ_bound : δ.toReal * B < 1 / 8 := by
    rw [hδR]
    calc
      (1 / 2 : ℝ) ^ N * B < (1 / (8 * B)) * B := mul_lt_mul_of_pos_right hN hB_pos
      _ = 1 / 8 := by field_simp
  let z₀ : DyadicPlane :=
    Dyadic.step 1 • t.points 0 + Dyadic.step 2 • t.points 1 + Dyadic.step 2 • t.points 2
  have hz₀_mem : z₀ ∈ dyadicTriangleSet t := by
    rw [mem_dyadicTriangleSet_iff]
    refine ⟨![1 / 2, 1 / 4, 1 / 4], by simp [Fin.sum_univ_three]; norm_num,
      fun i ↦ by fin_cases i <;> norm_num, ?_⟩
    rw [Finset.univ.affineCombination_eq_linear_combination _ _
      (by rw [Fin.sum_univ_three]; norm_num)]
    ext c
    simp only [z₀, toRealVec_add, toRealVec_smul, Dyadic.toReal_step, zpow_neg,
      Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toRealTriangle_points]
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    norm_num
  have hpert : ∀ (v : DyadicPlane), |toRealVec v 0| ≤ 1 → |toRealVec v 1| ≤ 1 →
      z₀ + δ • v ∈ dyadicTriangleSet t := by
    intro v hv0 hv1
    let a1 : ℝ := (toRealVec v 0 * d2 1 - toRealVec v 1 * d2 0) / D
    let a2 : ℝ := (d1 0 * toRealVec v 1 - d1 1 * toRealVec v 0) / D
    have ha1_abs : |a1| ≤ B := by
      dsimp [a1, B]
      rw [abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr hD_ne)]
      calc
        |toRealVec v 0 * d2 1 - toRealVec v 1 * d2 0|
            ≤ |toRealVec v 0 * d2 1| + |toRealVec v 1 * d2 0| := abs_sub _ _
        _ = |toRealVec v 0| * |d2 1| + |toRealVec v 1| * |d2 0| := by simp [abs_mul]
        _ ≤ 1 * |d2 1| + 1 * |d2 0| := by gcongr
        _ ≤ |d1 0| + |d1 1| + |d2 0| + |d2 1| + 1 := by
          linarith [abs_nonneg (d1 0), abs_nonneg (d1 1)]
    have ha2_abs : |a2| ≤ B := by
      dsimp [a2, B]
      rw [abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr hD_ne)]
      calc
        |d1 0 * toRealVec v 1 - d1 1 * toRealVec v 0|
            ≤ |d1 0 * toRealVec v 1| + |d1 1 * toRealVec v 0| := abs_sub _ _
        _ = |d1 0| * |toRealVec v 1| + |d1 1| * |toRealVec v 0| := by simp [abs_mul]
        _ ≤ |d1 0| * 1 + |d1 1| * 1 := by gcongr
        _ ≤ |d1 0| + |d1 1| + |d2 0| + |d2 1| + 1 := by
          linarith [abs_nonneg (d2 0), abs_nonneg (d2 1)]
    have hδ_nonneg : 0 ≤ δ.toReal := by
      rw [hδR]
      positivity
    have hδa1 : |δ.toReal * a1| < 1 / 8 := by
      rw [abs_mul, abs_of_nonneg hδ_nonneg]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha1_abs hδ_nonneg) hδ_bound
    have hδa2 : |δ.toReal * a2| < 1 / 8 := by
      rw [abs_mul, abs_of_nonneg hδ_nonneg]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left ha2_abs hδ_nonneg) hδ_bound
    let w1 : ℝ := 1 / 4 + δ.toReal * a1
    let w2 : ℝ := 1 / 4 + δ.toReal * a2
    let w0 : ℝ := 1 - w1 - w2
    rw [mem_dyadicTriangleSet_iff]
    refine ⟨![w0, w1, w2], by rw [Fin.sum_univ_three]; simp [w0]; ring, fun i ↦ ?_, ?_⟩
    · rcases abs_lt.mp hδa1 with ⟨h1lo, h1hi⟩
      rcases abs_lt.mp hδa2 with ⟨h2lo, h2hi⟩
      fin_cases i
      · exact ⟨by dsimp [w0, w1, w2]; linarith, by dsimp [w0, w1, w2]; linarith⟩
      · exact ⟨by dsimp [w1]; linarith, by dsimp [w1]; linarith⟩
      · exact ⟨by dsimp [w2]; linarith, by dsimp [w2]; linarith⟩
    · rw [Finset.univ.affineCombination_eq_linear_combination _ _
        (by rw [Fin.sum_univ_three]; simp [w0]; ring)]
      have hlin1 : a1 * d1 0 + a2 * d2 0 = toRealVec v 0 := by
        dsimp [a1, a2]
        field_simp [hD_ne]
        dsimp [D]
        ring
      have hlin2 : a1 * d1 1 + a2 * d2 1 = toRealVec v 1 := by
        dsimp [a1, a2]
        field_simp [hD_ne]
        dsimp [D]
        ring
      ext c
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        toRealTriangle_points, toRealVec_add, toRealVec_smul, z₀, Dyadic.toReal_step, zpow_neg]
      rw [Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
      fin_cases c <;> dsimp
      · have hlin' : toRealVec v 0 =
            a1 * ((t.points 1 0).toReal - (t.points 0 0).toReal) +
            a2 * ((t.points 2 0).toReal - (t.points 0 0).toReal) := by
          simpa [p0, p1, p2, d1, d2] using hlin1.symm
        dsimp [w0, w1, w2]
        rw [hlin']
        norm_num
        ring
      · have hlin' : toRealVec v 1 =
            a1 * ((t.points 1 1).toReal - (t.points 0 1).toReal) +
            a2 * ((t.points 2 1).toReal - (t.points 0 1).toReal) := by
          simpa [p0, p1, p2, d1, d2] using hlin2.symm
        dsimp [w0, w1, w2]
        rw [hlin']
        norm_num
        ring
  refine ⟨z₀, N, hz₀_mem, hpert ![1, 0] ?_ ?_, hpert ![0, 1] ?_ ?_⟩
  · simp [Dyadic.toReal_one]
  · simp [Dyadic.toReal_zero]
  · simp [Dyadic.toReal_zero]
  · simp [Dyadic.toReal_one]

/-- Section 2 (L166): every $2$-dimensional dyadic simplex (a `DyadicTriangle` generated by its
three vertices over `Dyadic`) is isomorphic as a $\mathcal{CB}$-mode to the representative simplex
`hatTriangle 1 1 1`. -/
theorem cbModeIso_hatTriangle_one_of_eq_convexHull (t : DyadicTriangle)
    (hgen : dyadicTriangleSet t = convexHull Dyadic (Set.range t.points)) :
    Nonempty (CBModeIso
      (convex_dyadicTriangleSet t)
      (convex_dyadicTriangleSet (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos))) := by
  classical
  obtain ⟨z₀, N, hz₀, hz1, hz2⟩ := exists_interior_step_mem_dyadicTriangleSet t
  have hmem_dyadic : ∀ z ∈ dyadicTriangleSet t,
      ∃ w : Fin 3 → Dyadic, (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧
        ∑ i, w i • t.points i = z := by
    intro z hz
    rw [hgen, Convex.mem_convexHull_dyadic_iff_exists_finset] at hz
    rcases hz with ⟨s, u, hu0, hu1, hsub, rfl⟩
    let w : Fin 3 → Dyadic := fun i ↦
      if i = 0 then (if t.points 0 ∈ s then u (t.points 0) else 0)
      else if i = 1 then (if t.points 1 ∈ s then u (t.points 1) else 0)
      else (if t.points 2 ∈ s then u (t.points 2) else 0)
    have hinj : Function.Injective t.points := t.independent.injective
    have h01 : t.points 0 ≠ t.points 1 := hinj.ne (by decide)
    have h02 : t.points 0 ≠ t.points 2 := hinj.ne (by decide)
    have h12 : t.points 1 ≠ t.points 2 := hinj.ne (by decide)
    have hs_sub : s ⊆ ({t.points 0, t.points 1, t.points 2} : Finset DyadicPlane) := by
      intro p hp
      obtain ⟨i, hi⟩ := hsub hp
      fin_cases i <;> simp [← hi]
    have hsum_w : ∑ i, w i = ∑ p ∈ s, u p := by
      have hexp : ∑ i, w i =
          (if t.points 0 ∈ s then u (t.points 0) else 0) +
          (if t.points 1 ∈ s then u (t.points 1) else 0) +
          (if t.points 2 ∈ s then u (t.points 2) else 0) := by
        simp [Fin.sum_univ_three, w, add_assoc]
      rw [hexp]
      have hfilt : ∑ p ∈ ({t.points 0, t.points 1, t.points 2} : Finset DyadicPlane),
          (if p ∈ s then u p else 0) = ∑ p ∈ s, u p := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun hp ↦ ⟨hs_sub hp, hp⟩⟩
      rw [← hfilt, Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
      ring
    have hsum_pts : ∑ i, w i • t.points i = ∑ p ∈ s, u p • p := by
      have hexp : ∑ i, w i • t.points i =
          (if t.points 0 ∈ s then u (t.points 0) else 0) • t.points 0 +
          (if t.points 1 ∈ s then u (t.points 1) else 0) • t.points 1 +
          (if t.points 2 ∈ s then u (t.points 2) else 0) • t.points 2 := by
        simp [Fin.sum_univ_three, w, add_assoc]
      rw [hexp]
      have hfilt : ∑ p ∈ ({t.points 0, t.points 1, t.points 2} : Finset DyadicPlane),
          (if p ∈ s then u p • p else 0) = ∑ p ∈ s, u p • p := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext p
        simp only [Finset.mem_filter]
        exact ⟨fun h ↦ h.2, fun hp ↦ ⟨hs_sub hp, hp⟩⟩
      have hfilt' : ∑ p ∈ ({t.points 0, t.points 1, t.points 2} : Finset DyadicPlane),
          (if p ∈ s then u p else 0) • p = ∑ p ∈ s, u p • p := by
        simpa only [ite_smul, zero_smul] using hfilt
      rw [← hfilt', Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
      ring
    refine ⟨w, fun i ↦ ?_, hsum_w.trans hu1, hsum_pts⟩
    fin_cases i <;> dsimp [w] <;> split_ifs <;> simp_all
  obtain ⟨w₀, _, hw₀1, hw₀z⟩ := hmem_dyadic z₀ hz₀
  obtain ⟨w₁, _, hw₁1, hw₁z⟩ := hmem_dyadic (z₀ + Dyadic.step (N : ℤ) • ![1, 0]) hz1
  obtain ⟨w₂, _, hw₂1, hw₂z⟩ := hmem_dyadic (z₀ + Dyadic.step (N : ℤ) • ![0, 1]) hz2
  let d1 := t.points 1 - t.points 0
  let d2 := t.points 2 - t.points 0
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (d1 0) (d1 1) (d2 0) (d2 1)
  let c2 : Dyadic := (Dyadic.twoPow (N : ℤ) : Dyadic)
  have hc2_step : c2 * Dyadic.step (N : ℤ) = 1 := by
    dsimp [c2]
    rw [Dyadic.step_eq_twoPow_neg, ← Units.val_mul, ← Dyadic.twoPow_add, add_neg_cancel,
      Dyadic.twoPow_zero, Units.val_one]
  let u11 := c2 * (w₁ 1 - w₀ 1)
  let u12 := c2 * (w₁ 2 - w₀ 2)
  let u21 := c2 * (w₂ 1 - w₀ 1)
  let u22 := c2 * (w₂ 2 - w₀ 2)
  let U : Matrix (Fin 2) (Fin 2) Dyadic := mat2 u11 u12 u21 u22
  have hdiff1 : Dyadic.step (N : ℤ) • ![1, 0] =
      (w₁ 1 - w₀ 1) • d1 + (w₁ 2 - w₀ 2) • d2 := by
    have hw01_eq : (w₁ 0 - w₀ 0) = -(w₁ 1 - w₀ 1) - (w₁ 2 - w₀ 2) := by
      have s0 : w₀ 0 + w₀ 1 + w₀ 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw₀1
      have s1 : w₁ 0 + w₁ 1 + w₁ 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw₁1
      linarith
    calc
      Dyadic.step (N : ℤ) • ![1, 0] = (z₀ + Dyadic.step (N : ℤ) • ![1, 0]) - z₀ := by abel
      _ = ∑ i, w₁ i • t.points i - ∑ i, w₀ i • t.points i := by rw [← hw₁z, ← hw₀z]
      _ = (w₁ 0 - w₀ 0) • t.points 0 + (w₁ 1 - w₀ 1) • t.points 1 +
            (w₁ 2 - w₀ 2) • t.points 2 := by
          simp only [Fin.sum_univ_three]
          module
      _ = (w₁ 1 - w₀ 1) • d1 + (w₁ 2 - w₀ 2) • d2 := by
          rw [hw01_eq]
          dsimp [d1, d2]
          module
  have hdiff2 : Dyadic.step (N : ℤ) • ![0, 1] =
      (w₂ 1 - w₀ 1) • d1 + (w₂ 2 - w₀ 2) • d2 := by
    have hw02_eq : (w₂ 0 - w₀ 0) = -(w₂ 1 - w₀ 1) - (w₂ 2 - w₀ 2) := by
      have s0 : w₀ 0 + w₀ 1 + w₀ 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw₀1
      have s2 : w₂ 0 + w₂ 1 + w₂ 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw₂1
      linarith
    calc
      Dyadic.step (N : ℤ) • ![0, 1] = (z₀ + Dyadic.step (N : ℤ) • ![0, 1]) - z₀ := by abel
      _ = ∑ i, w₂ i • t.points i - ∑ i, w₀ i • t.points i := by rw [← hw₂z, ← hw₀z]
      _ = (w₂ 0 - w₀ 0) • t.points 0 + (w₂ 1 - w₀ 1) • t.points 1 +
            (w₂ 2 - w₀ 2) • t.points 2 := by
          simp only [Fin.sum_univ_three]
          module
      _ = (w₂ 1 - w₀ 1) • d1 + (w₂ 2 - w₀ 2) • d2 := by
          rw [hw02_eq]
          dsimp [d1, d2]
          module
  have hUM : U * M = 1 := by
    have he1 : ![1, 0] = u11 • d1 + u12 • d2 := by
      have hs := congrArg (fun v : DyadicPlane ↦ c2 • v) hdiff1
      rw [smul_smul, hc2_step, one_smul] at hs
      simpa [u11, u12, smul_add, smul_smul] using hs
    have he2 : ![0, 1] = u21 • d1 + u22 • d2 := by
      have hs := congrArg (fun v : DyadicPlane ↦ c2 • v) hdiff2
      rw [smul_smul, hc2_step, one_smul] at hs
      simpa [u21, u22, smul_add, smul_smul] using hs
    ext i j
    have h10 := congr_fun he1 0
    have h11 := congr_fun he1 1
    have h20 := congr_fun he2 0
    have h21 := congr_fun he2 1
    fin_cases i <;> fin_cases j <;> dsimp <;> simp [U, M, Matrix.mul_apply, Fin.sum_univ_two]
    · simpa [mul_comm] using h10.symm
    · simpa [mul_comm] using h11.symm
    · simpa [mul_comm] using h20.symm
    · simpa [mul_comm] using h21.symm
  have hM_unit : IsUnit M.det := isUnit_iff_exists_inv.mpr
    ⟨U.det, by rw [mul_comm, ← Matrix.det_mul, hUM, Matrix.det_one]⟩
  have hU_inv : U = M⁻¹ := by
    calc
      U = U * (M * M⁻¹) := by rw [Matrix.mul_nonsing_inv M hM_unit, Matrix.mul_one]
      _ = (U * M) * M⁻¹ := (Matrix.mul_assoc U M M⁻¹).symm
      _ = M⁻¹ := by rw [hUM, Matrix.one_mul]
  have hMU : M * U = 1 := by
    rw [hU_inv, Matrix.mul_nonsing_inv M hM_unit]
  have hU_unit : IsUnit U.det := isUnit_iff_exists_inv.mpr
    ⟨M.det, by rw [← Matrix.det_mul, hUM, Matrix.det_one]⟩
  let pts : Fin 3 → DyadicPlane := ![![0, 0], ![1, 0], ![0, 1]]
  have hpts : AffineIndependent Dyadic pts := by
    rw [affineIndependent_iff_linearIndependent_vsub Dyadic _ 0, Fintype.linearIndependent_iff]
    intro g hg i
    have hu : (Finset.univ : Finset {x : Fin 3 // x ≠ 0}) =
        {⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)] at hg
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, vsub_eq_sub,
      Pi.sub_apply, pts, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      sub_zero, mul_one, mul_zero, zero_add] at h0 h1
    have hg1 : g ⟨1, by decide⟩ = 0 := by simpa using h0
    have hg2 : g ⟨2, by decide⟩ = 0 := by simpa using h1
    rcases i with ⟨i, hi⟩
    fin_cases i
    · exact absurd rfl hi
    · exact hg1
    · exact hg2
  let tStd : DyadicTriangle := ⟨pts, hpts⟩
  let Φ : DyadicAffineGroup := (AffineEquiv.constVAdd Dyadic DyadicPlane (-t.points 0)).trans
    (rowAffineEquiv U hU_unit 0)
  have hΦ_apply : ∀ x : DyadicPlane, Φ x = Matrix.vecMul (x - t.points 0) U := by
    intro x
    simp [Φ, vadd_eq_add, sub_eq_add_neg, add_comm]
  have hΦ_pts : ∀ i : Fin 3, Φ (t.points i) = tStd.points i := by
    intro i
    fin_cases i
    · ext j
      fin_cases j <;> simp [hΦ_apply, tStd, pts]
    · rw [hΦ_apply]
      ext j
      have hij := congr_fun (congr_fun hMU 0) j
      fin_cases j <;>
        simpa [M, U, d1, d2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.one_apply, tStd, pts] using hij
    · rw [hΦ_apply]
      ext j
      have hij := congr_fun (congr_fun hMU 1) j
      fin_cases j <;>
        simpa [M, U, d1, d2, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
          Matrix.one_apply, tStd, pts] using hij
  have hΦ_im : Φ '' dyadicTriangleSet t = dyadicTriangleSet tStd :=
    dyadicTriangleSet_image_eq_of_map_points Φ t tStd 1 hΦ_pts
  obtain ⟨ψ⟩ := cbModeIso_standardSimplex_hatTriangle_one hpts
  exact ⟨(cbModeIsoOfAffine (convex_dyadicTriangleSet t) (convex_dyadicTriangleSet tStd) Φ
    hΦ_im).trans ψ⟩

end Papers.arxiv_2510_07244
