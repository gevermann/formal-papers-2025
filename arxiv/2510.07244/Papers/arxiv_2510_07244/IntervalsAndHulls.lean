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

public import Papers.arxiv_2510_07244.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic Polytope Hulls, Extreme Points, and Classification of Dyadic Intervals

This module proves the foundational polytope and interval results from Sections 2 and 3.1 of
`arXiv:2510.07244` directly under standard Lean axioms:

1. **Convex hulls, extreme points, and 2-simplices (Section 2, Eq. `(2.2)`)**:
   `dyadicTriangleSet_eq_convexHull_dyadic`, `dyadicTriangleSet_eq_toReal_convexHull`,
   `extremePoints_dyadicTriangleSet`, and `cbModeIso_standardSimplex_hatTriangle_one`.
2. **Dyadic intervals (Section 3.1, `[MRS11]`)**:
   `extremePoints_dyadicInterval`, `cbModeIso_dyadicInterval_iff`,
   `dyadicInterval_one_convexHull_endpoints`, `dyadicInterval_gt_one_not_two_generated`, and
   `dyadicInterval_gt_one_three_generated`.

## Source correspondence

From `AMAR2_GDP2__ArXiv.tex`:
- Section 2, Eq. `(2.2)`, 2-simplices (L166).
- Section 3.1 (dyadic intervals $\mathbb{D}_k$, isomorphism criterion, 1- and 3-generation).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-! ### 1. Convex Hulls, Extreme Points, and 2-Simplices (Section 2) -/

private lemma toRealTriangle_closedInterior_eq_convexHull (t : DyadicTriangle) :
    (toRealTriangle t).closedInterior =
      convexHull ℝ (Set.range (toRealTriangle t).points) := by
  apply le_antisymm
  · rintro x ⟨w, hw, hw01, rfl⟩
    exact affineCombination_mem_convexHull (fun i _ ↦ (hw01 i).1) hw
  · refine convexHull_min (fun p ⟨i, hi⟩ ↦ hi ▸ (toRealTriangle t).point_mem_closedInterior i) ?_
    rw [convex_iff_add_mem]
    rintro _ ⟨w₁, hw₁, hw₁01, rfl⟩ _ ⟨w₂, hw₂, hw₂01, rfl⟩ a b ha hb hab
    have hsum : ∑ i, (a * w₁ i + b * w₂ i) = 1 := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, hw₁, hw₂, hab]
    refine ⟨fun i ↦ a * w₁ i + b * w₂ i, hsum, fun i ↦ ?_, ?_⟩
    · exact ⟨add_nonneg (mul_nonneg ha (hw₁01 i).1) (mul_nonneg hb (hw₂01 i).1), by
        have := add_le_add (mul_le_mul_of_nonneg_left (hw₁01 i).2 ha)
          (mul_le_mul_of_nonneg_left (hw₂01 i).2 hb)
        linarith⟩
    · rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
        Finset.affineCombination_eq_linear_combination _ _ _ hw₁,
        Finset.affineCombination_eq_linear_combination _ _ _ hw₂]
      ext k
      simp only [Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib]
      rw [Finset.mul_sum, Finset.mul_sum]
      simp only [mul_assoc]

/-- Eq. `(2.2)`: a dyadic triangle equals its own `Dyadic`-convex hull. -/
theorem dyadicTriangleSet_eq_convexHull_dyadic (t : DyadicTriangle) :
    dyadicTriangleSet t = convexHull Dyadic (dyadicTriangleSet t) :=
  (convex_dyadicTriangleSet t).convexHull_eq.symm

/-- Eq. `(2.2)`: a dyadic triangle equals the $\mathbb{D}^2$-cap of its real convex hull. -/
theorem dyadicTriangleSet_eq_toReal_convexHull (t : DyadicTriangle) :
    dyadicTriangleSet t =
      {x : DyadicPlane | toRealVec x ∈ convexHull ℝ (toRealVec '' dyadicTriangleSet t)} := by
  have hconv : convexHull ℝ (toRealVec '' dyadicTriangleSet t) =
      (toRealTriangle t).closedInterior := by
    apply le_antisymm
    · refine convexHull_min ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (mem_dyadicTriangleSet_iff t x).mp hx
      · rw [toRealTriangle_closedInterior_eq_convexHull]
        exact convex_convexHull ℝ _
    · rw [toRealTriangle_closedInterior_eq_convexHull]
      refine convexHull_mono ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨t.points i, point_mem_dyadicTriangleSet t i, (toRealTriangle_points t i).symm⟩
  ext x
  rw [mem_dyadicTriangleSet_iff, hconv]
  rfl

/-- The `Dyadic`-extreme points of `dyadicTriangleSet t` are precisely its three vertices. -/
theorem extremePoints_dyadicTriangleSet (t : DyadicTriangle) :
    (dyadicTriangleSet t).extremePoints Dyadic = Set.range t.points := by
  let inst : NoZeroSMulDivisors Dyadic DyadicPlane := ⟨fun {c x} h ↦ by
    by_cases hc : c = 0
    · exact Or.inl hc
    · refine Or.inr (funext fun i ↦ ?_)
      have hi : c • x i = 0 := congr_fun h i
      exact (smul_eq_zero.mp hi).resolve_left hc⟩
  ext x
  rw [@Convex.mem_extremePoints_dyadic_iff_midpoint _ _ _ inst _ (convex_dyadicTriangleSet t)]
  constructor
  · rintro ⟨hx, hmid⟩
    by_contra hxV
    rw [mem_dyadicTriangleSet_iff] at hx
    rcases hx with ⟨w, hw1, hw01, hwx⟩
    have hlt1 : ∀ i : Fin 3, w i < 1 := by
      intro i
      by_contra hge
      have hwi : w i = 1 := le_antisymm (hw01 i).2 (not_lt.mp hge)
      have hrest : ∀ j : Fin 3, j ≠ i → w j = 0 := by
        intro j hji
        have hsum := Finset.add_sum_erase Finset.univ w (Finset.mem_univ i)
        rw [hw1, hwi] at hsum
        have hz : ∑ k ∈ Finset.univ.erase i, w k = 0 := by linarith
        exact (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ (hw01 k).1).mp hz j
          (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
      have hwsingle : w = Pi.single i 1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [hwi]
        · rw [hrest j hji, Pi.single_eq_of_ne hji]
      rw [hwsingle, Finset.univ.affineCombination_piSingle ℝ _ (Finset.mem_univ i),
        toRealTriangle_points] at hwx
      exact hxV ⟨i, toRealVec_injective hwx⟩
    have hex : ∃ i j : Fin 3, i ≠ j ∧ 0 < w i ∧ 0 < w j := by
      by_cases h0 : 0 < w 0
      · by_cases h1 : 0 < w 1
        · exact ⟨0, 1, by decide, h0, h1⟩
        · have hw10 : w 1 = 0 := le_antisymm (not_lt.mp h1) (hw01 1).1
          have h2 : 0 < w 2 := by
            have hsum3 : w 0 + w 1 + w 2 = 1 := by
              simpa [Fin.sum_univ_three, add_assoc] using hw1
            linarith [hlt1 0]
          exact ⟨0, 2, by decide, h0, h2⟩
      · have hw00 : w 0 = 0 := le_antisymm (not_lt.mp h0) (hw01 0).1
        have h1 : 0 < w 1 := by
          have hsum3 : w 0 + w 1 + w 2 = 1 := by
            simpa [Fin.sum_univ_three, add_assoc] using hw1
          linarith [(hw01 2).2, hlt1 2]
        have h2 : 0 < w 2 := by
          have hsum3 : w 0 + w 1 + w 2 = 1 := by
            simpa [Fin.sum_univ_three, add_assoc] using hw1
          linarith [hlt1 1]
        exact ⟨1, 2, by decide, h1, h2⟩
    rcases hex with ⟨i, j, hij, hwi, hwj⟩
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min hwi hwj) (by norm_num : (1 / 2 : ℝ) < 1)
    let δ : Dyadic := Dyadic.step k
    have hδ_pos : (0 : Dyadic) < δ := Dyadic.step_pos k
    have hδR_pos : (0 : ℝ) < δ.toReal := by
      rw [← Dyadic.toReal_zero, Dyadic.toReal_lt_toReal]
      exact hδ_pos
    have hδ_eq : δ.toReal = (1 / 2 : ℝ) ^ k := by
      dsimp [δ]
      rw [Dyadic.toReal_step, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
    have hδ_lt_wi : δ.toReal < w i := by
      rw [hδ_eq]
      exact lt_of_lt_of_le hk (min_le_left _ _)
    have hδ_lt_wj : δ.toReal < w j := by
      rw [hδ_eq]
      exact lt_of_lt_of_le hk (min_le_right _ _)
    let y : DyadicPlane := x + δ • (t.points i - t.points j)
    let z : DyadicPlane := x - δ • (t.points i - t.points j)
    have hy : y ∈ dyadicTriangleSet t := by
      rw [mem_dyadicTriangleSet_iff]
      let wy : Fin 3 → ℝ := fun r ↦ w r + (if r = i then δ.toReal else 0) -
        (if r = j then δ.toReal else 0)
      have hwy1 : ∑ r, wy r = 1 := by
        simp [wy, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw1]
      refine ⟨wy, hwy1, fun r ↦ ?_, ?_⟩
      · by_cases hri : r = i <;> by_cases hrj : r = j
        · exact absurd (hri.symm.trans hrj) hij
        · subst hri
          simp only [wy, ↓reduceIte, hrj, sub_zero]
          have hle1 : w r + w j ≤ 1 := by
            have := Finset.add_le_sum (fun m _ ↦ (hw01 m).1) (Finset.mem_univ r)
              (Finset.mem_univ j) hij
            linarith
          exact ⟨by linarith [(hw01 r).1, hδR_pos], by linarith⟩
        · subst hrj
          simp only [wy, hri, ↓reduceIte, add_zero]
          exact ⟨by linarith, by linarith [(hw01 r).2, hδR_pos]⟩
        · simp only [wy, hri, hrj, ↓reduceIte, add_zero, sub_zero]
          exact hw01 r
      · have haff :=
          Finset.univ.affineCombination_eq_linear_combination (toRealTriangle t).points wy hwy1
        rw [haff]
        simp only [y, toRealVec_add, toRealVec_smul, toRealVec_sub]
        rw [← hwx, Finset.univ.affineCombination_eq_linear_combination _ w hw1]
        ext c
        simp only [wy, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          Finset.sum_apply, toRealTriangle_points, sub_mul, add_mul, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
        ring
    have hz : z ∈ dyadicTriangleSet t := by
      rw [mem_dyadicTriangleSet_iff]
      let wz : Fin 3 → ℝ := fun r ↦ w r - (if r = i then δ.toReal else 0) +
        (if r = j then δ.toReal else 0)
      have hwz1 : ∑ r, wz r = 1 := by
        simp [wz, Finset.sum_add_distrib, Finset.sum_sub_distrib, hw1]
      refine ⟨wz, hwz1, fun r ↦ ?_, ?_⟩
      · by_cases hri : r = i <;> by_cases hrj : r = j
        · exact absurd (hri.symm.trans hrj) hij
        · subst hri
          simp only [wz, ↓reduceIte, hrj, add_zero]
          exact ⟨by linarith, by linarith [(hw01 r).2, hδR_pos]⟩
        · subst hrj
          simp only [wz, hri, ↓reduceIte, sub_zero]
          have hle1 : w r + w i ≤ 1 := by
            have := Finset.add_le_sum (fun m _ ↦ (hw01 m).1) (Finset.mem_univ r)
              (Finset.mem_univ i) hij.symm
            linarith
          exact ⟨by linarith [(hw01 r).1, hδR_pos], by linarith⟩
        · simp only [wz, hri, hrj, ↓reduceIte, sub_zero, add_zero]
          exact hw01 r
      · have haff :=
          Finset.univ.affineCombination_eq_linear_combination (toRealTriangle t).points wz hwz1
        rw [haff]
        simp only [z, toRealVec_sub, toRealVec_smul]
        rw [← hwx, Finset.univ.affineCombination_eq_linear_combination _ w hw1]
        ext c
        simp only [wz, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          toRealTriangle_points, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
    have hmid_eq : midpoint Dyadic y z = x := by
      rw [Convex.midpoint_dyadic_eq_iff]
      simp only [y, z, two_smul]
      abel
    have hyx := hmid hy hz hmid_eq
    have hzero : δ • (t.points i - t.points j) = 0 := by
      have : y - x = 0 := sub_eq_zero.mpr hyx
      simpa [y] using this
    have hveq : t.points i = t.points j := by
      ext c
      have hc := congr_fun hzero c
      simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, mul_eq_zero] at hc
      rcases hc with hδ0 | hdiff
      · exact absurd hδ0 (ne_of_gt hδ_pos)
      · exact sub_eq_zero.mp hdiff
    exact hij (t.independent.injective hveq)
  · rintro ⟨i, rfl⟩
    refine ⟨point_mem_dyadicTriangleSet t i, fun y z hy hz hmid ↦ ?_⟩
    rw [mem_dyadicTriangleSet_iff] at hy hz
    rcases hy with ⟨wy, hwy1, hwy01, hwyx⟩
    rcases hz with ⟨wz, hwz1, hwz01, hwzx⟩
    have hmidR : midpoint ℝ (toRealVec y) (toRealVec z) = (toRealTriangle t).points i := by
      rw [← toRealVec_midpoint, hmid, toRealTriangle_points]
    have hcomb :
        Finset.univ.affineCombination ℝ (toRealTriangle t).points (fun r ↦ (wy r + wz r) / 2) =
          Finset.univ.affineCombination ℝ (toRealTriangle t).points (Pi.single i 1) := by
      have hsum : ∑ r, (wy r + wz r) / 2 = 1 := by
        simp [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hwy1, hwz1]
        ring
      rw [Finset.univ.affineCombination_eq_linear_combination _ _ hsum,
        Finset.univ.affineCombination_piSingle ℝ _ (Finset.mem_univ i), ← hmidR,
        midpoint_eq_smul_add ℝ, ← hwyx, ← hwzx,
        Finset.univ.affineCombination_eq_linear_combination _ wy hwy1,
        Finset.univ.affineCombination_eq_linear_combination _ wz hwz1]
      ext c
      simp only [Pi.smul_apply, invOf_eq_inv, smul_eq_mul, Pi.add_apply, Finset.sum_apply]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    have hw_eq := (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ
      (toRealTriangle t).points).mp (toRealTriangle t).independent
      (fun r ↦ (wy r + wz r) / 2) (Pi.single i 1)
      (by simp [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, hwy1, hwz1]; ring)
      (Fintype.sum_pi_single' i 1) hcomb
    have hwy_eq : wy = Pi.single i 1 := by
      ext r
      by_cases hri : r = i
      · have hrest : ∀ j : Fin 3, j ≠ i → wy j = 0 := by
          intro j hji
          have hj := congr_fun hw_eq j
          simp only [Pi.single_apply, hji, ↓reduceIte] at hj
          linarith [(hwy01 j).1, (hwz01 j).1]
        have hsum := Finset.add_sum_erase Finset.univ wy (Finset.mem_univ i)
        rw [hwy1] at hsum
        have hz0 : ∑ k ∈ Finset.univ.erase i, wy k = 0 :=
          Finset.sum_eq_zero fun k hk ↦ hrest k (Finset.mem_erase.mp hk).1
        rw [hz0, add_zero] at hsum
        subst hri
        simpa using hsum
      · have hj := congr_fun hw_eq r
        simp only [Pi.single_apply, hri, ↓reduceIte] at hj
        rw [Pi.single_eq_of_ne hri]
        linarith [(hwy01 r).1, (hwz01 r).1]
    rw [hwy_eq, Finset.univ.affineCombination_piSingle ℝ _ (Finset.mem_univ i),
      toRealTriangle_points] at hwyx
    exact toRealVec_injective hwyx.symm

/-- The standard 2-simplex $e_0=(0,0), e_1=(1,0), e_2=(0,1)$ is isomorphic as a
$\mathcal{CB}$-mode to the representative simplex $T_{1,1,1}$. -/
theorem cbModeIso_standardSimplex_hatTriangle_one :
    let pts : Fin 3 → DyadicPlane := ![![0, 0], ![1, 0], ![0, 1]]
    ∀ hpts : AffineIndependent Dyadic pts,
      Nonempty (CBModeIso
        (convex_dyadicTriangleSet ⟨pts, hpts⟩)
        (convex_dyadicTriangleSet (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos))) := by
  intro pts hpts
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 1 1 1 0
  have hM : IsUnit M.det := by
    rw [det_mat2]
    norm_num
  let Φ := rowAffineEquiv M hM 0
  have hΦ : Φ '' dyadicTriangleSet ⟨pts, hpts⟩ =
      dyadicTriangleSet (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos) := by
    let t₁ : DyadicTriangle := ⟨pts, hpts⟩
    let t₂ : DyadicTriangle := hatTriangle 1 1 1 Nat.one_pos Nat.one_pos
    let Lℝ : RealPlane →ₗ[ℝ] RealPlane :=
      { toFun := fun v ↦ ![v 0 + v 1, v 0]
        map_add' := fun u v ↦ by
          ext i
          fin_cases i
          · change (u 0 + v 0) + (u 1 + v 1) = (u 0 + u 1) + (v 0 + v 1); ring
          · rfl
        map_smul' := fun c v ↦ by
          ext i
          fin_cases i
          · change c * v 0 + c * v 1 = c * (v 0 + v 1); ring
          · rfl }
    let Φℝ : RealPlane →ᵃ[ℝ] RealPlane := Lℝ.toAffineMap
    have hΦ_real : ∀ x : DyadicPlane, toRealVec (Φ x) = Φℝ (toRealVec x) := by
      intro x
      ext i
      fin_cases i <;> simp [Φ, Φℝ, Lℝ, M, rowAffineEquiv_apply, Matrix.vecMul, dotProduct,
        Fin.sum_univ_two, Dyadic.toReal_add]
    have hΦ_inj : Function.Injective Φℝ := by
      intro u v huv
      ext i
      have h0 : u 0 + u 1 = v 0 + v 1 := congr_fun huv 0
      have h1 : u 0 = v 0 := congr_fun huv 1
      fin_cases i
      · exact h1
      · change u 1 = v 1
        linarith
    have htri : (toRealTriangle t₁).map Φℝ hΦ_inj = toRealTriangle t₂ := by
      ext i c
      fin_cases i <;> fin_cases c <;>
        simp [t₁, t₂, pts, Φℝ, Lℝ, Dyadic.toReal_zero, Dyadic.toReal_one]
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_dyadicTriangleSet_iff, hΦ_real, ← htri, Affine.Simplex.closedInterior_map]
      exact ⟨toRealVec x, (mem_dyadicTriangleSet_iff t₁ x).mp hx, rfl⟩
    · intro hy
      refine ⟨Φ.symm y, ?_, Φ.apply_symm_apply y⟩
      rw [mem_dyadicTriangleSet_iff]
      rw [mem_dyadicTriangleSet_iff, ← htri, Affine.Simplex.closedInterior_map] at hy
      rcases hy with ⟨u, hu, huy⟩
      have hsym : toRealVec (Φ.symm y) = u := by
        apply hΦ_inj
        rw [← hΦ_real, Φ.apply_symm_apply, huy]
      rwa [hsym]
  exact ⟨cbModeIsoOfAffine (convex_dyadicTriangleSet ⟨pts, hpts⟩)
    (convex_dyadicTriangleSet (hatTriangle 1 1 1 Nat.one_pos Nat.one_pos)) Φ hΦ⟩

/-! ### 2. Dyadic Intervals (Section 3.1) -/

/-- The extreme points of `dyadicInterval k` ($k > 0$) are `{0, k}`. -/
theorem extremePoints_dyadicInterval {k : ℕ} (hk : 0 < k) :
    (dyadicInterval k).extremePoints Dyadic = {0, (k : Dyadic)} := by
  ext x
  rw [Convex.mem_extremePoints_dyadic_iff_midpoint (convex_dyadicInterval k)]
  constructor
  · rintro ⟨hx, hmid⟩
    rw [mem_dyadicInterval_iff] at hx
    by_cases hx0 : x = 0
    · exact Or.inl hx0
    · by_cases hxk : x = (k : Dyadic)
      · exact Or.inr hxk
      · exfalso
        have hk_pos : (0 : Dyadic) < (k : Dyadic) := Nat.cast_pos.mpr hk
        let h := (k : Dyadic) * Dyadic.step 1
        by_cases hx_half : x ≤ h
        · have hy : (0 : Dyadic) ∈ dyadicInterval k :=
            mem_dyadicInterval_iff.mpr ⟨le_rfl, le_of_lt hk_pos⟩
          have hz : (2 : Dyadic) * x ∈ dyadicInterval k := by
            rw [mem_dyadicInterval_iff]
            refine ⟨mul_nonneg (by norm_num) hx.1, ?_⟩
            have : (2 : Dyadic) * h = (k : Dyadic) := by
              rw [mul_left_comm, Dyadic.two_mul_step_one, mul_one]
            nlinarith
          have hm : midpoint Dyadic (0 : Dyadic) ((2 : Dyadic) * x) = x := by
            rw [Convex.midpoint_dyadic_eq_iff, zero_add, smul_eq_mul]
          exact hx0 (hmid hy hz hm).symm
        · have hxhalf_lt : h < x := lt_of_not_ge hx_half
          have hy : (2 : Dyadic) * x - (k : Dyadic) ∈ dyadicInterval k := by
            rw [mem_dyadicInterval_iff]
            have : (2 : Dyadic) * h = (k : Dyadic) := by
              rw [mul_left_comm, Dyadic.two_mul_step_one, mul_one]
            exact ⟨by nlinarith, by linarith⟩
          have hz : (k : Dyadic) ∈ dyadicInterval k :=
            mem_dyadicInterval_iff.mpr ⟨le_of_lt hk_pos, le_rfl⟩
          have hm : midpoint Dyadic ((2 : Dyadic) * x - (k : Dyadic)) (k : Dyadic) = x := by
            rw [Convex.midpoint_dyadic_eq_iff, smul_eq_mul]
            ring
          exact hxk (by linarith [hmid hy hz hm])
  · rintro (rfl | rfl)
    · refine ⟨mem_dyadicInterval_iff.mpr ⟨le_rfl, Nat.cast_nonneg k⟩,
        fun y z hy hz hmid ↦ ?_⟩
      rw [mem_dyadicInterval_iff] at hy hz
      rw [Convex.midpoint_dyadic_eq_iff, smul_zero] at hmid
      linarith
    · refine ⟨mem_dyadicInterval_iff.mpr ⟨Nat.cast_nonneg k, le_rfl⟩,
        fun y z hy hz hmid ↦ ?_⟩
      rw [mem_dyadicInterval_iff] at hy hz
      rw [Convex.midpoint_dyadic_eq_iff, smul_eq_mul] at hmid
      linarith

private lemma dvd_of_cbModeIso_dyadicInterval {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hodd₁ : Odd k₁)
    (ψ : CBModeIso (convex_dyadicInterval k₁) (convex_dyadicInterval k₂))
    (hψ0 : (ψ ⟨0, mem_dyadicInterval_iff.mpr ⟨le_rfl, Nat.cast_nonneg k₁⟩⟩).1 = 0)
    (hψk : (ψ ⟨k₁, mem_dyadicInterval_iff.mpr ⟨Nat.cast_nonneg k₁, le_rfl⟩⟩).1 =
      (k₂ : Dyadic)) :
    (k₁ : ℤ) ∣ (k₂ : ℤ) := by
  classical
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (k₁ : ℝ) (by norm_num : (1 : ℝ) < 2)
  let d : Dyadic := (k₁ : Dyadic) * Dyadic.step (n : ℤ)
  have h2n_pos : (0 : Dyadic) < Dyadic.step (n : ℤ) := Dyadic.step_pos n
  have hstep_le_one : Dyadic.step (n : ℤ) ≤ 1 := by
    rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_step, Dyadic.toReal_one, zpow_neg,
      zpow_natCast, inv_le_one_iff₀]
    right
    exact one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  have hd_interval : (0 : Dyadic) ≤ d ∧ d ≤ (1 : Dyadic) := by
    refine ⟨mul_nonneg (Nat.cast_nonneg k₁) (le_of_lt h2n_pos), ?_⟩
    rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_mul, Dyadic.toReal_natCast,
      Dyadic.toReal_step, Dyadic.toReal_one, zpow_neg, zpow_natCast]
    exact (mul_inv_le_iff₀ (by positivity)).mpr (by simpa using le_of_lt hn)
  have h0_k1 : (0 : Dyadic) ∈ dyadicInterval k₁ :=
    mem_dyadicInterval_iff.mpr ⟨le_rfl, Nat.cast_nonneg k₁⟩
  have hk_k1 : (k₁ : Dyadic) ∈ dyadicInterval k₁ :=
    mem_dyadicInterval_iff.mpr ⟨Nat.cast_nonneg k₁, le_rfl⟩
  have h1_k1 : (1 : Dyadic) ∈ dyadicInterval k₁ :=
    mem_dyadicInterval_iff.mpr ⟨zero_le_one, by
      have : (1 : ℕ) ≤ k₁ := hk₁
      exact_mod_cast this⟩
  let S₁ : Set Dyadic := dyadicInterval k₁
  let fψ : Dyadic → Dyadic := fun x ↦ if hx : x ∈ S₁ then (ψ ⟨x, hx⟩).1 else 0
  have hfψ_apply : ∀ {x : Dyadic} (hx : x ∈ S₁), fψ x = (ψ ⟨x, hx⟩).1 := by
    intro x hx
    dsimp only [fψ]
    split_ifs
    rfl
  have hfψ_mid : ∀ ⦃x y : Dyadic⦄, x ∈ S₁ → y ∈ S₁ →
      fψ (midpoint Dyadic x y) = midpoint Dyadic (fψ x) (fψ y) := by
    intro x y hx hy
    have hxy := (convex_dyadicInterval k₁).midpoint_mem hx hy
    rw [hfψ_apply hxy, hfψ_apply hx, hfψ_apply hy]
    have hsub : subtypeMidpoint (convex_dyadicInterval k₁) ⟨x, hx⟩ ⟨y, hy⟩ =
        ⟨midpoint Dyadic x y, hxy⟩ :=
      Subtype.ext (subtypeMidpoint_coe _ _ _)
    have hm := congrArg Subtype.val (ψ.map_op ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hsub, subtypeMidpoint_coe] at hm
    exact hm
  have hcomb1 : fψ ((1 - Dyadic.step (n : ℤ)) • (0 : Dyadic) +
      Dyadic.step (n : ℤ) • (k₁ : Dyadic)) =
      (1 - Dyadic.step (n : ℤ)) • fψ 0 + Dyadic.step (n : ℤ) • fψ (k₁ : Dyadic) := by
    let t2 : Finset (Fin 2) := Finset.univ
    let w : Fin 2 → Dyadic := ![1 - Dyadic.step (n : ℤ), Dyadic.step (n : ℤ)]
    let v : Fin 2 → Dyadic := ![0, (k₁ : Dyadic)]
    have h := Convex.map_sum_of_mapsTo_midpoint (convex_dyadicInterval k₁) hfψ_mid
      (t := t2) (w := w) (v := v)
      (fun i _ ↦ by fin_cases i <;> [exact sub_nonneg.mpr hstep_le_one; exact le_of_lt h2n_pos])
      (by simp [t2, w, Fin.sum_univ_two])
      (fun i _ ↦ by fin_cases i <;> [exact h0_k1; exact hk_k1])
    simpa [t2, w, v, Fin.sum_univ_two] using h
  have hcomb2 : fψ ((1 - d) • (0 : Dyadic) + d • (1 : Dyadic)) =
      (1 - d) • fψ 0 + d • fψ (1 : Dyadic) := by
    let t2 : Finset (Fin 2) := Finset.univ
    let w : Fin 2 → Dyadic := ![1 - d, d]
    let v : Fin 2 → Dyadic := ![0, (1 : Dyadic)]
    have h := Convex.map_sum_of_mapsTo_midpoint (convex_dyadicInterval k₁) hfψ_mid
      (t := t2) (w := w) (v := v)
      (fun i _ ↦ by fin_cases i <;> [exact sub_nonneg.mpr hd_interval.2; exact hd_interval.1])
      (by simp [t2, w, Fin.sum_univ_two])
      (fun i _ ↦ by fin_cases i <;> [exact h0_k1; exact h1_k1])
    simpa [t2, w, v, Fin.sum_univ_two] using h
  have heq_in : (1 - Dyadic.step (n : ℤ)) • (0 : Dyadic) +
      Dyadic.step (n : ℤ) • (k₁ : Dyadic) =
      (1 - d) • (0 : Dyadic) + d • (1 : Dyadic) := by
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, d]
    ring
  rw [heq_in, hcomb2] at hcomb1
  have hf0 : fψ 0 = 0 := (hfψ_apply h0_k1).trans hψ0
  have hfk : fψ (k₁ : Dyadic) = (k₂ : Dyadic) := (hfψ_apply hk_k1).trans hψk
  have hf1 : fψ (1 : Dyadic) = (ψ ⟨1, h1_k1⟩).1 := hfψ_apply h1_k1
  simp only [hf0, hfk, hf1, smul_eq_mul, mul_zero, zero_add] at hcomb1
  have hrat : ((k₂ : ℤ) : ℚ) / ((k₁ : ℤ) : ℚ) = (ψ ⟨1, h1_k1⟩).1.toRat := by
    have hc := congrArg Dyadic.toRat hcomb1
    simp only [d, Dyadic.toRat_mul, Dyadic.toRat_step, Dyadic.toRat_natCast, zpow_neg,
      zpow_natCast] at hc
    have h2ne : ((2 : ℚ) ^ n)⁻¹ ≠ 0 := inv_ne_zero (by positivity)
    have hk1_ne : ((k₁ : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hc' : (k₁ : ℚ) * (ψ ⟨1, h1_k1⟩).1.toRat = (k₂ : ℚ) := by
      apply mul_left_cancel₀ h2ne
      nlinarith
    rw [div_eq_iff hk1_ne]
    simpa [mul_comm] using hc'.symm
  have hodd₁Z : Odd (k₁ : ℤ) := by
    rcases hodd₁ with ⟨r, hr⟩
    exact ⟨r, by exact_mod_cast hr⟩
  exact (Dyadic.div_mem_range_toRat_iff_dvd_of_odd hodd₁Z).mp ⟨(ψ ⟨1, h1_k1⟩).1, hrat.symm⟩

private def revDyadicInterval (k : ℕ) :
    CBModeIso (convex_dyadicInterval k) (convex_dyadicInterval k) where
  toEquiv :=
    { toFun := fun x ↦ ⟨(k : Dyadic) - x.1, by
        have hx := x.2
        rw [mem_dyadicInterval_iff] at hx ⊢
        exact ⟨sub_nonneg.mpr hx.2, by linarith⟩⟩
      invFun := fun x ↦ ⟨(k : Dyadic) - x.1, by
        have hx := x.2
        rw [mem_dyadicInterval_iff] at hx ⊢
        exact ⟨sub_nonneg.mpr hx.2, by linarith⟩⟩
      left_inv := fun x ↦ Subtype.ext (by ring)
      right_inv := fun x ↦ Subtype.ext (by ring) }
  map_op' x y := by
    apply Subtype.ext
    dsimp only [Equiv.coe_fn_mk]
    rw [subtypeMidpoint_coe, subtypeMidpoint_coe, midpoint_eq_smul_add Dyadic,
      midpoint_eq_smul_add Dyadic, Dyadic.invOf_two]
    calc
      (k : Dyadic) - Dyadic.step 1 • (x.1 + y.1)
          = Dyadic.step 1 * (2 : Dyadic) * (k : Dyadic) -
              Dyadic.step 1 * (x.1 + y.1) := by
            rw [Dyadic.step_one_mul_two, one_mul, smul_eq_mul]
      _ = Dyadic.step 1 • (((k : Dyadic) - x.1) + ((k : Dyadic) - y.1)) := by
            rw [smul_eq_mul]
            ring

/-- Two odd dyadic intervals `dyadicInterval k₁` and `dyadicInterval k₂` ($k_1, k_2 > 0$ odd)
are isomorphic as $\mathcal{CB}$-modes if and only if $k_1 = k_2$. -/
theorem cbModeIso_dyadicInterval_iff {k₁ k₂ : ℕ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (hodd₁ : Odd k₁) (hodd₂ : Odd k₂) :
    Nonempty (CBModeIso (convex_dyadicInterval k₁) (convex_dyadicInterval k₂)) ↔ k₁ = k₂ := by
  classical
  constructor
  · rintro ⟨φ⟩
    have h0_k1 : (0 : Dyadic) ∈ dyadicInterval k₁ :=
      mem_dyadicInterval_iff.mpr ⟨le_rfl, Nat.cast_nonneg k₁⟩
    have hk_k1 : (k₁ : Dyadic) ∈ dyadicInterval k₁ :=
      mem_dyadicInterval_iff.mpr ⟨Nat.cast_nonneg k₁, le_rfl⟩
    have h0_k2 : (0 : Dyadic) ∈ dyadicInterval k₂ :=
      mem_dyadicInterval_iff.mpr ⟨le_rfl, Nat.cast_nonneg k₂⟩
    have hk_k2 : (k₂ : Dyadic) ∈ dyadicInterval k₂ :=
      mem_dyadicInterval_iff.mpr ⟨Nat.cast_nonneg k₂, le_rfl⟩
    let fφ : Dyadic → Dyadic := fun x ↦ if hx : x ∈ dyadicInterval k₁ then (φ ⟨x, hx⟩).1 else 0
    have hfφ_apply : ∀ {x : Dyadic} (hx : x ∈ dyadicInterval k₁), fφ x = (φ ⟨x, hx⟩).1 := by
      intro x hx
      dsimp only [fφ]
      split_ifs
      rfl
    have hbij : Set.BijOn fφ (dyadicInterval k₁) (dyadicInterval k₂) := by
      refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ h ↦ ?_, fun y hy ↦ ?_⟩
      · rw [hfφ_apply hx]
        exact (φ ⟨x, hx⟩).2
      · rw [hfφ_apply hx₁, hfφ_apply hx₂] at h
        exact congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h))
      · refine ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2, ?_⟩
        rw [hfφ_apply (φ.symm ⟨y, hy⟩).2]
        exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
    have hmid : ∀ ⦃x y : Dyadic⦄, x ∈ dyadicInterval k₁ → y ∈ dyadicInterval k₁ →
        fφ (midpoint Dyadic x y) = midpoint Dyadic (fφ x) (fφ y) := by
      intro x y hx hy
      have hxy := (convex_dyadicInterval k₁).midpoint_mem hx hy
      rw [hfφ_apply hxy, hfφ_apply hx, hfφ_apply hy]
      have hsub : subtypeMidpoint (convex_dyadicInterval k₁) ⟨x, hx⟩ ⟨y, hy⟩ =
          ⟨midpoint Dyadic x y, hxy⟩ :=
        Subtype.ext (subtypeMidpoint_coe _ _ _)
      have hm := congrArg Subtype.val (φ.map_op ⟨x, hx⟩ ⟨y, hy⟩)
      rw [hsub, subtypeMidpoint_coe] at hm
      exact hm
    have hext := Convex.bijOn_extremePoints_dyadic_of_midpoint_bijOn
      (convex_dyadicInterval k₁) (convex_dyadicInterval k₂) hbij hmid
    rw [extremePoints_dyadicInterval hk₁, extremePoints_dyadicInterval hk₂] at hext
    have h0val := hext.mapsTo (Set.mem_insert (0 : Dyadic) {(k₁ : Dyadic)})
    have hkval := hext.mapsTo (Set.mem_insert_of_mem 0 (Set.mem_singleton (k₁ : Dyadic)))
    rw [hfφ_apply h0_k1] at h0val
    rw [hfφ_apply hk_k1] at hkval
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h0val hkval
    have hne : (φ ⟨0, h0_k1⟩).1 ≠ (φ ⟨k₁, hk_k1⟩).1 := by
      intro h
      have h0k : (0 : Dyadic) = (k₁ : Dyadic) :=
        congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h))
      have h0k' : (0 : ℚ) = k₁ := by simpa using congrArg Dyadic.toRat h0k
      have : k₁ = 0 := by exact_mod_cast h0k'.symm
      omega
    have hcases : ∀ (ψ : CBModeIso (convex_dyadicInterval k₁) (convex_dyadicInterval k₂)),
        (ψ ⟨0, h0_k1⟩).1 = 0 → (ψ ⟨k₁, hk_k1⟩).1 = (k₂ : Dyadic) → k₁ = k₂ := by
      intro ψ h0 hk
      have hdvd1 := dvd_of_cbModeIso_dyadicInterval hk₁ hodd₁ ψ h0 hk
      have hinv0 : (ψ.symm ⟨0, h0_k2⟩).1 = 0 := by
        have hs := ψ.symm_apply_apply ⟨0, h0_k1⟩
        have hsub : ψ ⟨0, h0_k1⟩ = ⟨0, h0_k2⟩ := Subtype.ext h0
        rw [hsub] at hs
        exact congrArg Subtype.val hs
      have hinvk : (ψ.symm ⟨k₂, hk_k2⟩).1 = (k₁ : Dyadic) := by
        have hs := ψ.symm_apply_apply ⟨k₁, hk_k1⟩
        have hsub : ψ ⟨k₁, hk_k1⟩ = ⟨k₂, hk_k2⟩ := Subtype.ext hk
        rw [hsub] at hs
        exact congrArg Subtype.val hs
      have hdvd2 := dvd_of_cbModeIso_dyadicInterval hk₂ hodd₂ ψ.symm hinv0 hinvk
      exact Nat.dvd_antisymm (Int.ofNat_dvd.mp hdvd1) (Int.ofNat_dvd.mp hdvd2)
    rcases h0val with h00 | h0k
    · have hkval' : (φ ⟨k₁, hk_k1⟩).1 = (k₂ : Dyadic) := by
        rcases hkval with hk0 | hkk
        · exact absurd (h00.trans hk0.symm) hne
        · exact hkk
      exact hcases φ h00 hkval'
    · have hkval' : (φ ⟨k₁, hk_k1⟩).1 = 0 := by
        rcases hkval with hk0 | hkk
        · exact hk0
        · exact absurd (h0k.trans hkk.symm) hne
      let ψ := φ.trans (revDyadicInterval k₂)
      have hψ0 : (ψ ⟨0, h0_k1⟩).1 = 0 := by
        change (k₂ : Dyadic) - (φ ⟨0, h0_k1⟩).1 = 0
        rw [h0k, sub_self]
      have hψk : (ψ ⟨k₁, hk_k1⟩).1 = (k₂ : Dyadic) := by
        change (k₂ : Dyadic) - (φ ⟨k₁, hk_k1⟩).1 = (k₂ : Dyadic)
        rw [hkval', sub_zero]
      exact hcases ψ hψ0 hψk
  · rintro rfl
    exact ⟨Convex.CommBinaryModeEquiv.refl _⟩

/-- Section 3.1: `dyadicInterval 1` is generated as a `Dyadic`-convex set by its endpoints
`{0, 1}`. -/
theorem dyadicInterval_one_convexHull_endpoints :
    dyadicInterval 1 = convexHull Dyadic ({0, (1 : Dyadic)} : Set Dyadic) := by
  apply le_antisymm
  · intro x hx
    rw [mem_dyadicInterval_iff, Nat.cast_one] at hx
    rw [Convex.mem_convexHull_dyadic_iff_exists_finset]
    refine ⟨{0, 1}, fun y ↦ if y = 0 then 1 - x else x, fun y hy ↦ ?_, ?_, ?_, ?_⟩
    · rcases Finset.mem_insert.mp hy with rfl | hy1
      · simp [sub_nonneg.mpr hx.2]
      · rw [Finset.mem_singleton.mp hy1]
        simp [hx.1]
    · rw [Finset.sum_pair (by norm_num)]
      simp
    · simp
    · rw [Finset.sum_pair (by norm_num)]
      simp
  · refine convexHull_min ?_ (convex_dyadicInterval 1)
    intro x hx
    rcases hx with rfl | hx1
    · exact mem_dyadicInterval_iff.mpr ⟨le_rfl, zero_le_one⟩
    · rw [Set.mem_singleton_iff.mp hx1]
      exact mem_dyadicInterval_iff.mpr ⟨zero_le_one, le_rfl⟩

/-- Section 3.1: for odd `k > 1`, `dyadicInterval k` cannot be generated by two elements. -/
theorem dyadicInterval_gt_one_not_two_generated {k : ℕ} (hk : 1 < k) (hodd : Odd k)
    (a b : Dyadic) : dyadicInterval k ≠ convexHull Dyadic ({a, b} : Set Dyadic) := by
  intro heq
  have ha_mem : a ∈ dyadicInterval k := by
    rw [heq]
    exact subset_convexHull Dyadic _ (Set.mem_insert a {b})
  have hb_mem : b ∈ dyadicInterval k := by
    rw [heq]
    exact subset_convexHull Dyadic _ (Set.mem_insert_of_mem a (Set.mem_singleton b))
  rw [mem_dyadicInterval_iff] at ha_mem hb_mem
  have hsub : ∀ x ∈ convexHull Dyadic ({a, b} : Set Dyadic), min a b ≤ x ∧ x ≤ max a b := by
    intro x hx
    rw [Convex.mem_convexHull_dyadic_iff_exists_finset] at hx
    rcases hx with ⟨t, w, hw0, hw1, hts, rfl⟩
    have hmin_le : ∀ y ∈ t, min a b ≤ y := fun y hy ↦ by
      rcases hts hy with rfl | hyb
      · exact min_le_left _ _
      · rw [Set.mem_singleton_iff.mp hyb]
        exact min_le_right _ _
    have hle_max : ∀ y ∈ t, y ≤ max a b := fun y hy ↦ by
      rcases hts hy with rfl | hyb
      · exact le_max_left _ _
      · rw [Set.mem_singleton_iff.mp hyb]
        exact le_max_right _ _
    constructor
    · calc
        min a b = (∑ y ∈ t, w y) • min a b := by rw [hw1, one_smul]
        _ = ∑ y ∈ t, w y • min a b := by rw [Finset.sum_smul]
        _ ≤ ∑ y ∈ t, w y • y := Finset.sum_le_sum fun y hy ↦
            smul_le_smul_of_nonneg_left (hmin_le y hy) (hw0 y hy)
    · calc
        ∑ y ∈ t, w y • y ≤ ∑ y ∈ t, w y • max a b := Finset.sum_le_sum fun y hy ↦
            smul_le_smul_of_nonneg_left (hle_max y hy) (hw0 y hy)
        _ = (∑ y ∈ t, w y) • max a b := by rw [Finset.sum_smul]
        _ = max a b := by rw [hw1, one_smul]
  have h0_mem : (0 : Dyadic) ∈ convexHull Dyadic ({a, b} : Set Dyadic) := by
    rw [← heq]
    exact mem_dyadicInterval_iff.mpr ⟨le_rfl, Nat.cast_nonneg k⟩
  have hk_mem : (k : Dyadic) ∈ convexHull Dyadic ({a, b} : Set Dyadic) := by
    rw [← heq]
    exact mem_dyadicInterval_iff.mpr ⟨Nat.cast_nonneg k, le_rfl⟩
  have hmin0 : min a b = 0 := by
    have h0b := (hsub 0 h0_mem).1
    have hmin_ge : 0 ≤ min a b := le_min ha_mem.1 hb_mem.1
    exact le_antisymm h0b hmin_ge
  have hmaxk : max a b = (k : Dyadic) := by
    have hkb := (hsub (k : Dyadic) hk_mem).2
    have hmax_le : max a b ≤ (k : Dyadic) := max_le ha_mem.2 hb_mem.2
    exact le_antisymm hmax_le hkb
  have h1_mem : (1 : Dyadic) ∈ convexHull Dyadic ({a, b} : Set Dyadic) := by
    rw [← heq, mem_dyadicInterval_iff]
    refine ⟨zero_le_one, ?_⟩
    have : (1 : ℕ) ≤ k := hk.le
    exact_mod_cast this
  have hpair_zero_k : ({a, b} : Set Dyadic) = {0, (k : Dyadic)} := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab] at hmin0
      rw [max_eq_right hab] at hmaxk
      rw [hmin0, hmaxk]
    · rw [min_eq_right hba] at hmin0
      rw [max_eq_left hba] at hmaxk
      rw [hmin0, hmaxk, Set.pair_comm]
  rw [hpair_zero_k, Convex.mem_convexHull_dyadic_iff_exists_finset] at h1_mem
  rcases h1_mem with ⟨t, w, hw0, hw1, hts, hsum⟩
  let wk : Dyadic := if (k : Dyadic) ∈ t then w (k : Dyadic) else 0
  have hne0k : (0 : Dyadic) ≠ (k : Dyadic) := by
    intro h
    have hrat : (0 : ℚ) = k := by simpa using congrArg Dyadic.toRat h
    have : k = 0 := by exact_mod_cast hrat.symm
    omega
  have hsum_eq : wk * (k : Dyadic) = 1 := by
    rw [← hsum]
    have hsplit : ∑ y ∈ t, w y • y =
        ∑ y ∈ t, (if y = (k : Dyadic) then w y • (k : Dyadic) else 0) :=
      Finset.sum_congr rfl fun y hy ↦ by
        rcases hts hy with rfl | hyk
        · simp [hne0k]
        · rw [Set.mem_singleton_iff.mp hyk]
          simp
    rw [hsplit]
    by_cases hk_t : (k : Dyadic) ∈ t
    · simp only [wk, hk_t, ↓reduceIte, Finset.sum_ite_eq', smul_eq_mul]
    · simp only [wk, hk_t, ↓reduceIte, Finset.sum_ite_eq', zero_mul]
  have hrat : (1 : ℚ) / (k : ℤ) = wk.toRat := by
    have hk_ne : ((k : ℤ) : ℚ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
    have hc := congrArg Dyadic.toRat hsum_eq
    rw [Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_one] at hc
    rw [div_eq_iff hk_ne, mul_comm]
    simpa [mul_comm] using hc.symm
  have hoddZ : Odd (k : ℤ) := by
    rcases hodd with ⟨r, hr⟩
    exact ⟨r, by exact_mod_cast hr⟩
  have hdvd : (k : ℤ) ∣ (1 : ℤ) :=
    (Dyadic.div_mem_range_toRat_iff_dvd_of_odd hoddZ).mp ⟨wk, hrat.symm⟩
  have hkle : k ≤ 1 := by
    have := Int.le_of_dvd (by norm_num) hdvd
    omega
  omega

/-- Section 3.1: for `k > 1`, `dyadicInterval k` is generated as a `Dyadic`-convex set by
`{0, 1, k}`. -/
theorem dyadicInterval_gt_one_three_generated {k : ℕ} (hk : 1 < k) :
    dyadicInterval k = convexHull Dyadic ({0, (1 : Dyadic), (k : Dyadic)} : Set Dyadic) := by
  apply le_antisymm
  · intro x hx
    rw [mem_dyadicInterval_iff] at hx
    rw [Convex.mem_convexHull_dyadic_iff_exists_finset]
    by_cases hx1 : x ≤ 1
    · refine ⟨{0, 1}, fun y ↦ if y = 0 then 1 - x else x, fun y hy ↦ ?_, ?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hy with rfl | hy1
        · simp [sub_nonneg.mpr hx1]
        · rw [Finset.mem_singleton.mp hy1]
          simp [hx.1]
      · rw [Finset.sum_pair (by norm_num)]
        simp
      · intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hy1
        · exact Set.mem_insert _ _
        · rw [Finset.mem_singleton.mp hy1]
          exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
      · rw [Finset.sum_pair (by norm_num)]
        simp
    · have h1x : (1 : Dyadic) < x := lt_of_not_ge hx1
      by_cases hxk : x = (k : Dyadic)
      · subst hxk
        refine ⟨{(k : Dyadic)}, fun _ ↦ 1, by simp, by simp, ?_, by simp⟩
        intro y hy
        rw [Finset.mem_singleton.mp hy]
        exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      · have hxk_lt : x < (k : Dyadic) := lt_of_le_of_ne hx.2 hxk
        have hxR : (1 : ℝ) < x.toReal := by
          rw [← Dyadic.toReal_one, Dyadic.toReal_lt_toReal]
          exact h1x
        have hxkR : x.toReal < (k : ℝ) := by
          have : ((k : Dyadic)).toReal = (k : ℝ) := Dyadic.toReal_natCast k
          rw [← this, Dyadic.toReal_lt_toReal]
          exact hxk_lt
        have hk1R : (0 : ℝ) < (k : ℝ) - 1 := by
          have : (1 : ℝ) < k := by exact_mod_cast hk
          linarith
        have hlt_btwn : (x.toReal - 1) / ((k : ℝ) - 1) < x.toReal / (k : ℝ) := by
          rw [div_lt_div_iff₀ hk1R (by positivity : (0 : ℝ) < k)]
          nlinarith
        obtain ⟨w₂, hw₂_lo, hw₂_hi⟩ := Dyadic.exists_toReal_btwn hlt_btwn
        let w₁ : Dyadic := x - (k : Dyadic) * w₂
        let w₀ : Dyadic := 1 - w₁ - w₂
        have hw₂_pos : (0 : Dyadic) ≤ w₂ := by
          rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero]
          have hlo_pos : 0 < (x.toReal - 1) / ((k : ℝ) - 1) := div_pos (by linarith) hk1R
          linarith
        have hw₁_nonneg : (0 : Dyadic) ≤ w₁ := by
          rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero]
          have : w₂.toReal * (k : ℝ) < x.toReal :=
            (lt_div_iff₀ (by positivity : (0 : ℝ) < k)).mp hw₂_hi
          simp only [w₁, Dyadic.toReal_sub, Dyadic.toReal_mul, Dyadic.toReal_natCast]
          linarith
        have hw₀_nonneg : (0 : Dyadic) ≤ w₀ := by
          rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero]
          have hlo : x.toReal - 1 < w₂.toReal * ((k : ℝ) - 1) :=
            (div_lt_iff₀ hk1R).mp hw₂_lo
          simp only [w₀, w₁, Dyadic.toReal_sub, Dyadic.toReal_one, Dyadic.toReal_mul,
            Dyadic.toReal_natCast]
          linarith
        have hne01 : (0 : Dyadic) ≠ 1 := by norm_num
        have hne0k : (0 : Dyadic) ≠ (k : Dyadic) := by
          intro h
          have : (0 : ℝ) = k := by
            simpa [Dyadic.toReal_zero, Dyadic.toReal_natCast] using congrArg Dyadic.toReal h
          have hkR : (1 : ℝ) < k := by exact_mod_cast hk
          linarith
        have hne1k : (1 : Dyadic) ≠ (k : Dyadic) := by
          intro h
          have : (1 : ℝ) = k := by
            simpa [Dyadic.toReal_one, Dyadic.toReal_natCast] using congrArg Dyadic.toReal h
          have hkR : (1 : ℝ) < k := by exact_mod_cast hk
          linarith
        refine ⟨{0, (1 : Dyadic), (k : Dyadic)},
          fun y ↦ if y = 0 then w₀ else if y = 1 then w₁ else w₂,
          fun y hy ↦ ?_, ?_, ?_, ?_⟩
        · rcases Finset.mem_insert.mp hy with rfl | hy1
          · simp [hw₀_nonneg]
          · rcases Finset.mem_insert.mp hy1 with rfl | hyk
            · simp [hne01.symm, hw₁_nonneg]
            · rw [Finset.mem_singleton.mp hyk]
              simp [hne0k.symm, hne1k.symm, hw₂_pos]
        · rw [Finset.sum_insert (by simp [hne01, hne0k]), Finset.sum_pair hne1k]
          simp only [↓reduceIte, hne01.symm, hne0k.symm, hne1k.symm]
          simp only [w₀]
          ring
        · simp
        · rw [Finset.sum_insert (by simp [hne01, hne0k]), Finset.sum_pair hne1k]
          simp only [↓reduceIte, hne01.symm, hne0k.symm, hne1k.symm, smul_eq_mul, mul_one]
          simp only [w₁]
          ring
  · refine convexHull_min ?_ (convex_dyadicInterval k)
    intro y hy
    rcases hy with rfl | hy1
    · exact mem_dyadicInterval_iff.mpr ⟨le_rfl, Nat.cast_nonneg k⟩
    · rcases hy1 with rfl | hyk
      · exact mem_dyadicInterval_iff.mpr
          ⟨zero_le_one, by have : (1 : ℕ) ≤ k := hk.le; exact_mod_cast this⟩
      · rw [Set.mem_singleton_iff.mp hyk]
        exact mem_dyadicInterval_iff.mpr ⟨Nat.cast_nonneg k, le_rfl⟩

end Papers.arxiv_2510_07244
