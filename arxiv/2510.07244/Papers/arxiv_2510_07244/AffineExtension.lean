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

public import Papers.arxiv_2510_07244.AffineGroups

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unique Affine Extension for Dyadic Triangle Isomorphisms (Section 4)

This module proves the foundational Section 4 unique affine extension correspondence between
$\mathcal{CB}$-mode isomorphisms of dyadic triangles and elements of $\mathrm{GA}(2, \mathbb{D})$
under standard Lean axioms:

1. **Vertex permutations**: `cbModeIso_perm_points`.
2. **Unique affine extension**: `existsUnique_affineEquiv_of_cbModeIso`, `affineEquivOfCBModeIso`,
   `affineEquivOfCBModeIso_image`, `affineEquivOfCBModeIso_apply`, `affineEquivOfCBModeIso_eq`,
   `cbModeIso_ext_points`, and `cbModeIso_iff_exists_affineEquiv`.

## Source correspondence

From `AMAR2_GDP2__ArXiv.tex`:
- Section 4 (`\label{S:isomreprhats}`, L280–287: one-to-one correspondence between triangle
  isomorphisms and automorphisms in $\mathrm{GA}(2, \mathbb{D})$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_07244

open scoped Dyadic

/-- Every `CBModeIso` between two dyadic triangles induces a unique permutation of their
vertices. -/
theorem cbModeIso_perm_points {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    ∃! σ : Equiv.Perm (Fin 3), ∀ i : Fin 3,
      (φ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩).1 = t₂.points (σ i) := by
  classical
  let f : DyadicPlane → DyadicPlane := fun x ↦
    if hx : x ∈ dyadicTriangleSet t₁ then (φ ⟨x, hx⟩).1 else 0
  have hf_apply : ∀ {x} (hx : x ∈ dyadicTriangleSet t₁), f x = (φ ⟨x, hx⟩).1 := by
    intro x hx
    dsimp [f]; split_ifs; rfl
  have hbij : Set.BijOn f (dyadicTriangleSet t₁) (dyadicTriangleSet t₂) := by
    refine ⟨fun x hx ↦ ?_, fun x₁ hx₁ x₂ hx₂ h ↦ ?_, fun y hy ↦ ?_⟩
    · rw [hf_apply hx]; exact (φ ⟨x, hx⟩).2
    · rw [hf_apply hx₁, hf_apply hx₂] at h
      exact congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext h))
    · refine ⟨(φ.symm ⟨y, hy⟩).1, (φ.symm ⟨y, hy⟩).2, ?_⟩
      rw [hf_apply (φ.symm ⟨y, hy⟩).2]
      exact congrArg Subtype.val (φ.apply_symm_apply ⟨y, hy⟩)
  have hmid : ∀ ⦃x y : DyadicPlane⦄, x ∈ dyadicTriangleSet t₁ → y ∈ dyadicTriangleSet t₁ →
      f (midpoint Dyadic x y) = midpoint Dyadic (f x) (f y) := by
    intro x y hx hy
    have hxy := (convex_dyadicTriangleSet t₁).midpoint_mem hx hy
    rw [hf_apply hxy, hf_apply hx, hf_apply hy]
    have hsub : subtypeMidpoint (convex_dyadicTriangleSet t₁) ⟨x, hx⟩ ⟨y, hy⟩ =
        ⟨midpoint Dyadic x y, hxy⟩ := Subtype.ext (subtypeMidpoint_coe _ _ _)
    have hm := congrArg Subtype.val (φ.map_op ⟨x, hx⟩ ⟨y, hy⟩)
    rw [hsub, subtypeMidpoint_coe] at hm
    exact hm
  let inst1 : NoZeroSMulDivisors Dyadic DyadicPlane := ⟨fun {c x} h ↦ by
    by_cases hc : c = 0
    · exact Or.inl hc
    · refine Or.inr (funext fun i ↦ (smul_eq_zero.mp (congr_fun h i)).resolve_left hc)⟩
  have hext := @Convex.bijOn_extremePoints_dyadic_of_midpoint_bijOn DyadicPlane DyadicPlane
    _ _ inst1 _ _ inst1 _ _ (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)
    f hbij hmid
  rw [extremePoints_dyadicTriangleSet t₁, extremePoints_dyadicTriangleSet t₂] at hext
  have hmap : ∀ i : Fin 3, ∃ j : Fin 3,
      (φ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩).1 = t₂.points j := by
    intro i
    have hi := hext.mapsTo (Set.mem_range_self i)
    rw [hf_apply (point_mem_dyadicTriangleSet t₁ i)] at hi
    rcases hi with ⟨j, hj⟩
    exact ⟨j, hj.symm⟩
  choose g hg using hmap
  have hg_inj : Function.Injective g := by
    intro i₁ i₂ h
    apply t₁.independent.injective
    have heq : (φ ⟨t₁.points i₁, point_mem_dyadicTriangleSet t₁ i₁⟩) =
        (φ ⟨t₁.points i₂, point_mem_dyadicTriangleSet t₁ i₂⟩) := by
      apply Subtype.ext
      rw [hg i₁, hg i₂, h]
    exact congrArg Subtype.val (φ.toEquiv.injective heq)
  let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨σ, hg, fun τ hτ ↦ ?_⟩
  exact Equiv.ext fun i ↦ t₂.independent.injective ((hτ i).symm.trans (hg i))

private lemma exists_dyadic_weights_bounded {w0 w1 w2 lam : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hwsum : w0 + w1 + w2 = 1) (hlam : 1 < lam) :
    ∃ d0 d1 d2 : Dyadic, 0 ≤ d0 ∧ 0 ≤ d1 ∧ 0 ≤ d2 ∧ d0 + d1 + d2 = 1 ∧
      d0.toReal ≤ lam * w0 ∧ d1.toReal ≤ lam * w1 ∧ d2.toReal ≤ lam * w2 := by
  by_cases hw0_one : w0 = 1
  · refine ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by ring, ?_, ?_, ?_⟩
    · rw [Dyadic.toReal_one, hw0_one, mul_one]; linarith
    · rw [Dyadic.toReal_zero]; positivity
    · rw [Dyadic.toReal_zero]; positivity
  · by_cases hw0_zero : w0 = 0
    · by_cases hw1_zero : w1 = 0
      · refine ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by ring, ?_, ?_, ?_⟩
        · rw [Dyadic.toReal_zero]; positivity
        · rw [Dyadic.toReal_zero]; positivity
        · rw [Dyadic.toReal_one]
          have hw2_one : w2 = 1 := by linarith
          rw [hw2_one, mul_one]; linarith
      · by_cases hw2_zero : w2 = 0
        · refine ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by ring, ?_, ?_, ?_⟩
          · rw [Dyadic.toReal_zero]; positivity
          · rw [Dyadic.toReal_one]
            have hw1_one : w1 = 1 := by linarith
            rw [hw1_one, mul_one]; linarith
          · rw [Dyadic.toReal_zero]; positivity
        · have hw1_pos : 0 < w1 := lt_of_le_of_ne hw1 (Ne.symm hw1_zero)
          have hw2_pos : 0 < w2 := lt_of_le_of_ne hw2 (Ne.symm hw2_zero)
          have hlo_lt_hi : max 0 (1 - lam * w2) < min 1 (lam * w1) := by
            have h1w2 : 1 - lam * w2 < w1 := by nlinarith
            have hw1l : w1 < lam * w1 := by nlinarith
            exact max_lt (lt_min zero_lt_one (by positivity))
              (lt_min (by linarith) (by linarith))
          obtain ⟨d1, hd1_lo, hd1_hi⟩ := Dyadic.exists_toReal_btwn hlo_lt_hi
          refine ⟨0, d1, 1 - d1, le_rfl, ?_, ?_, by ring, ?_, ?_, ?_⟩
          · rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero]
            exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hd1_lo)
          · rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero, Dyadic.toReal_sub, Dyadic.toReal_one]
            have : d1.toReal < 1 := lt_of_lt_of_le hd1_hi (min_le_left _ _)
            linarith
          · rw [Dyadic.toReal_zero]; positivity
          · exact le_of_lt (lt_of_lt_of_le hd1_hi (min_le_right _ _))
          · rw [Dyadic.toReal_sub, Dyadic.toReal_one]
            have : 1 - lam * w2 < d1.toReal := lt_of_le_of_lt (le_max_right _ _) hd1_lo
            linarith
    · have hw0_pos : 0 < w0 := lt_of_le_of_ne hw0 (Ne.symm hw0_zero)
      have hw0_lt1 : w0 < 1 := lt_of_le_of_ne (by linarith) hw0_one
      have hlo_lt_hi : max 0 (1 - lam * (w1 + w2)) < min 1 (lam * w0) := by
        have h1 : 1 - lam * (w1 + w2) < w0 := by nlinarith
        have h2 : w0 < lam * w0 := by nlinarith
        exact max_lt (lt_min zero_lt_one (by positivity))
          (lt_min (by nlinarith) (by linarith))
      obtain ⟨d0, hd0_lo, hd0_hi⟩ := Dyadic.exists_toReal_btwn hlo_lt_hi
      have hd0_nonneg : 0 ≤ d0 := by
        rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero]
        exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hd0_lo)
      have hd0_le_one : d0 ≤ 1 := by
        rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_one]
        exact le_of_lt (lt_of_lt_of_le hd0_hi (min_le_left _ _))
      have hd0_lt_lam : d0.toReal ≤ lam * w0 :=
        le_of_lt (lt_of_lt_of_le hd0_hi (min_le_right _ _))
      have hrem_lt : 1 - d0.toReal < lam * (w1 + w2) := by
        have : 1 - lam * (w1 + w2) < d0.toReal := lt_of_le_of_lt (le_max_right _ _) hd0_lo
        linarith
      by_cases hw1_zero : w1 = 0
      · refine ⟨d0, 0, 1 - d0, hd0_nonneg, le_rfl, sub_nonneg.mpr hd0_le_one, by ring,
          hd0_lt_lam, ?_, ?_⟩
        · rw [Dyadic.toReal_zero]; positivity
        · rw [hw1_zero, zero_add] at hrem_lt
          rw [Dyadic.toReal_sub, Dyadic.toReal_one]
          exact le_of_lt hrem_lt
      · by_cases hw2_zero : w2 = 0
        · refine ⟨d0, 1 - d0, 0, hd0_nonneg, sub_nonneg.mpr hd0_le_one, le_rfl, by ring,
            hd0_lt_lam, ?_, ?_⟩
          · rw [hw2_zero, add_zero] at hrem_lt
            rw [Dyadic.toReal_sub, Dyadic.toReal_one]
            exact le_of_lt hrem_lt
          · rw [Dyadic.toReal_zero]; positivity
        · have hw1_pos : 0 < w1 := lt_of_le_of_ne hw1 (Ne.symm hw1_zero)
          have hw2_pos : 0 < w2 := lt_of_le_of_ne hw2 (Ne.symm hw2_zero)
          have hrem_pos : 0 < 1 - d0.toReal := by
            have : d0.toReal < 1 := lt_of_lt_of_le hd0_hi (min_le_left _ _)
            linarith
          have hlo1_lt_hi1 :
              max 0 ((1 - d0.toReal) - lam * w2) < min (1 - d0.toReal) (lam * w1) := by
            refine max_lt (lt_min hrem_pos (by positivity)) (lt_min ?_ ?_)
            · have : 0 < lam * w2 := by positivity
              linarith
            · linarith
          obtain ⟨d1, hd1_lo, hd1_hi⟩ := Dyadic.exists_toReal_btwn hlo1_lt_hi1
          have hd1_nonneg : 0 ≤ d1 := by
            rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero]
            exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hd1_lo)
          have hd2_nonneg : 0 ≤ 1 - d0 - d1 := by
            rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_zero, Dyadic.toReal_sub,
              Dyadic.toReal_sub, Dyadic.toReal_one]
            have : d1.toReal < 1 - d0.toReal := lt_of_lt_of_le hd1_hi (min_le_left _ _)
            linarith
          refine ⟨d0, d1, 1 - d0 - d1, hd0_nonneg, hd1_nonneg, hd2_nonneg, by ring, hd0_lt_lam,
            le_of_lt (lt_of_lt_of_le hd1_hi (min_le_right _ _)), ?_⟩
          rw [Dyadic.toReal_sub, Dyadic.toReal_sub, Dyadic.toReal_one]
          have : (1 - d0.toReal) - lam * w2 < d1.toReal :=
            lt_of_le_of_lt (le_max_right _ _) hd1_lo
          linarith

private lemma det_mat2_toReal_diff_ne_zero (t : DyadicTriangle) (σ : Equiv.Perm (Fin 3)) :
    let p0 := toRealVec (t.points (σ 0))
    let p1 := toRealVec (t.points (σ 1))
    let p2 := toRealVec (t.points (σ 2))
    let d1 := p1 - p0
    let d2 := p2 - p0
    (mat2 (d1 0) (d1 1) (d2 0) (d2 1)).det ≠ 0 := by
  intro p0 p1 p2 d1 d2
  have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hind : ∀ a b : ℝ, a • d1 + b • d2 = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hindR := (affineIndependent_iff_linearIndependent_vsub ℝ
      (toRealTriangle t).points (σ 0)).mp (toRealTriangle t).independent
    rw [Fintype.linearIndependent_iff] at hindR
    let g : {x : Fin 3 // x ≠ σ 0} → ℝ := fun x ↦
      if x.1 = σ 1 then a else if x.1 = σ 2 then b else 0
    have hfin : (Finset.univ : Finset {x : Fin 3 // x ≠ σ 0}) =
        {⟨σ 1, h01.symm⟩, ⟨σ 2, h02.symm⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
        true_iff]
      have hsurj : x = σ 0 ∨ x = σ 1 ∨ x = σ 2 := by
        have h3 : σ.symm x = 0 ∨ σ.symm x = 1 ∨ σ.symm x = 2 := by omega
        rcases h3 with h | h | h
        · exact Or.inl ((σ.apply_symm_apply x).symm.trans (congrArg σ h))
        · exact Or.inr (Or.inl ((σ.apply_symm_apply x).symm.trans (congrArg σ h)))
        · exact Or.inr (Or.inr ((σ.apply_symm_apply x).symm.trans (congrArg σ h)))
      rcases hsurj with rfl | rfl | rfl
      · exact absurd rfl hx
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hsum : ∑ x : {x : Fin 3 // x ≠ σ 0},
        g x • ((toRealTriangle t).points x.1 -ᵥ (toRealTriangle t).points (σ 0)) = 0 := by
      rw [hfin, Finset.sum_pair (fun h ↦ h12 (congrArg Subtype.val h))]
      simpa [g, h12.symm, d1, d2, p0, p1, p2, vsub_eq_sub] using hab
    have hc := hindR g hsum
    exact ⟨by simpa [g] using hc ⟨σ 1, h01.symm⟩, by simpa [g, h12.symm] using hc ⟨σ 2, h02.symm⟩⟩
  rw [det_mat2]
  intro h0
  by_cases hd0 : d1 0 = 0 ∧ d2 0 = 0
  · obtain ⟨_, h2⟩ := hind (-d2 1) (d1 1) (by
      ext c
      fin_cases c
      · simp [hd0.1, hd0.2]
      · simp; ring)
    by_cases hd1 : d1 1 = 0 ∧ d2 1 = 0
    · have h10 : (1 : ℝ) = 0 := (hind 1 0 (by ext c; fin_cases c <;> simp [hd0.1, hd1.1])).1
      norm_num at h10
    · exact hd1 ⟨h2, by linarith⟩
  · obtain ⟨_, h2⟩ := hind (-d2 0) (d1 0) (by
      ext c
      fin_cases c
      · simp; ring
      · simp; linear_combination h0)
    exact hd0 ⟨h2, by linarith⟩

private lemma realAffineEquiv_of_dyadicTriangles (t₁ t₂ : DyadicTriangle) (σ : Equiv.Perm (Fin 3)) :
    ∃ Φℝ : RealPlane ≃ᵃ[ℝ] RealPlane,
      ∀ i : Fin 3, Φℝ (toRealVec (t₁.points i)) = toRealVec (t₂.points (σ i)) := by
  let p0 := toRealVec (t₁.points 0)
  let p1 := toRealVec (t₁.points 1)
  let p2 := toRealVec (t₁.points 2)
  let q0 := toRealVec (t₂.points (σ 0))
  let q1 := toRealVec (t₂.points (σ 1))
  let q2 := toRealVec (t₂.points (σ 2))
  let d1 := p1 - p0
  let d2 := p2 - p0
  let e1 := q1 - q0
  let e2 := q2 - q0
  let M1 : Matrix (Fin 2) (Fin 2) ℝ := mat2 (d1 0) (d1 1) (d2 0) (d2 1)
  let M2 : Matrix (Fin 2) (Fin 2) ℝ := mat2 (e1 0) (e1 1) (e2 0) (e2 1)
  have hM1 : M1.det ≠ 0 := by simpa [M1, d1, d2, p0, p1, p2] using det_mat2_toReal_diff_ne_zero t₁ 1
  have hM2 : M2.det ≠ 0 := det_mat2_toReal_diff_ne_zero t₂ σ
  let A : Matrix (Fin 2) (Fin 2) ℝ := M1⁻¹ * M2
  let B : Matrix (Fin 2) (Fin 2) ℝ := M2⁻¹ * M1
  have hAB : A * B = 1 := by
    dsimp [A, B]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M2,
      Matrix.mul_nonsing_inv M2 (isUnit_iff_ne_zero.mpr hM2), Matrix.one_mul,
      Matrix.nonsing_inv_mul M1 (isUnit_iff_ne_zero.mpr hM1)]
  have hBA : B * A = 1 := by
    dsimp [A, B]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc M1,
      Matrix.mul_nonsing_inv M1 (isUnit_iff_ne_zero.mpr hM1), Matrix.one_mul,
      Matrix.nonsing_inv_mul M2 (isUnit_iff_ne_zero.mpr hM2)]
  let lin : RealPlane ≃ₗ[ℝ] RealPlane :=
    { toFun := fun x ↦ Matrix.vecMul x A
      map_add' := fun x y ↦ by ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      map_smul' := fun c x ↦ by ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
      invFun := fun y ↦ Matrix.vecMul y B
      left_inv := fun x ↦ by simp [Matrix.vecMul_vecMul, hAB]
      right_inv := fun y ↦ by simp [Matrix.vecMul_vecMul, hBA] }
  let Φℝ : RealPlane ≃ᵃ[ℝ] RealPlane :=
    ((AffineEquiv.constVAdd ℝ RealPlane (-p0)).trans lin.toAffineEquiv).trans
      (AffineEquiv.constVAdd ℝ RealPlane q0)
  refine ⟨Φℝ, fun i ↦ ?_⟩
  have hΦ_app : ∀ x : RealPlane, Φℝ x = q0 + Matrix.vecMul (x - p0) A := by
    intro x
    simp [Φℝ, lin, vadd_eq_add, sub_eq_add_neg, add_comm]
  have hM1A : M1 * A = M2 := by
    dsimp [A]
    rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv M1 (isUnit_iff_ne_zero.mpr hM1), Matrix.one_mul]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> tauto
  rcases hi with rfl | rfl | rfl
  · simp [hΦ_app, p0, q0]
  · rw [hΦ_app]
    have hvec : Matrix.vecMul (toRealVec (t₁.points 1) - p0) A = q1 - q0 := by
      ext j
      have hij := congr_fun (congr_fun hM1A 0) j
      fin_cases j <;>
        simpa [p0, p1, q0, q1, M1, M2, d1, d2, e1, e2, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two] using hij
    rw [hvec]
    dsimp [q1]
    abel
  · rw [hΦ_app]
    have hvec : Matrix.vecMul (toRealVec (t₁.points 2) - p0) A = q2 - q0 := by
      ext j
      have hij := congr_fun (congr_fun hM1A 1) j
      fin_cases j <;>
        simpa [p0, p2, q0, q2, M1, M2, d1, d2, e1, e2, Matrix.mul_apply, Matrix.vecMul,
          dotProduct, Fin.sum_univ_two] using hij
    rw [hvec]
    dsimp [q2]
    abel

private lemma cbModeIso_eq_realAffine {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂))
    {σ : Equiv.Perm (Fin 3)}
    (hσ : ∀ i : Fin 3, (φ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩).1 = t₂.points (σ i))
    {Φℝ : RealPlane ≃ᵃ[ℝ] RealPlane}
    (hΦℝ : ∀ i : Fin 3, Φℝ (toRealVec (t₁.points i)) = toRealVec (t₂.points (σ i)))
    (x : dyadicTriangleSet t₁) :
    toRealVec (φ x).1 = Φℝ (toRealVec x.1) := by
  classical
  let g : dyadicTriangleSet t₁ → RealPlane := fun y ↦ toRealVec (φ y).1 - Φℝ (toRealVec y.1)
  have hg_mid : ∀ ⦃u v : dyadicTriangleSet t₁⦄,
      g (subtypeMidpoint (convex_dyadicTriangleSet t₁) u v) = midpoint ℝ (g u) (g v) := by
    intro u v
    have hφ := congrArg (fun z : dyadicTriangleSet t₂ ↦ toRealVec z.1) (φ.map_op u v)
    simp only [subtypeMidpoint_coe, toRealVec_midpoint] at hφ
    have haff : Φℝ (midpoint ℝ (toRealVec u.1) (toRealVec v.1)) =
        midpoint ℝ (Φℝ (toRealVec u.1)) (Φℝ (toRealVec v.1)) :=
      Φℝ.toAffineMap.map_midpoint (toRealVec u.1) (toRealVec v.1)
    dsimp [g]
    rw [subtypeMidpoint_coe, toRealVec_midpoint, hφ, haff]
    ext c
    simp only [Pi.sub_apply, midpoint_eq_smul_add ℝ, invOf_eq_inv, Pi.smul_apply, smul_eq_mul,
      Pi.add_apply]
    ring
  let C : ℝ := 1 + ∑ i : Fin 3, (|toRealVec (t₂.points i) 0| + |toRealVec (t₂.points i) 1|)
  have hC_pos : 0 < C := by
    have : 0 ≤ ∑ i : Fin 3, (|toRealVec (t₂.points i) 0| + |toRealVec (t₂.points i) 1|) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)
    linarith
  have hbound_pts : ∀ (w : Fin 3 → ℝ), ∑ i, w i = 1 → (∀ i, w i ∈ Set.Icc 0 1) →
      ∀ (pts : Fin 3 → DyadicPlane), (∀ i, ∃ j, pts i = t₂.points j) →
      ∀ c : Fin 2, |∑ i : Fin 3, w i * toRealVec (pts i) c| ≤ C := by
    intro w hw1 hw01 pts hpts c
    calc
      |∑ i : Fin 3, w i * toRealVec (pts i) c|
          ≤ ∑ i : Fin 3, |w i * toRealVec (pts i) c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin 3, w i * |toRealVec (pts i) c| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hw01 i).1]
      _ ≤ ∑ i : Fin 3, w i * (∑ k : Fin 3,
            (|toRealVec (t₂.points k) 0| + |toRealVec (t₂.points k) 1|)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (hw01 i).1
          obtain ⟨j, hj⟩ := hpts i
          calc
            |toRealVec (pts i) c|
                ≤ |toRealVec (pts i) 0| + |toRealVec (pts i) 1| := by
                  fin_cases c <;> simp [abs_nonneg]
            _ = |toRealVec (t₂.points j) 0| + |toRealVec (t₂.points j) 1| := by rw [hj]
            _ ≤ ∑ k : Fin 3, (|toRealVec (t₂.points k) 0| + |toRealVec (t₂.points k) 1|) :=
                  Finset.single_le_sum (f := fun k ↦ |toRealVec (t₂.points k) 0| +
                    |toRealVec (t₂.points k) 1|)
                    (fun _ _ ↦ add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ j)
      _ = (∑ i : Fin 3, w i) * ∑ k : Fin 3,
            (|toRealVec (t₂.points k) 0| + |toRealVec (t₂.points k) 1|) := by
          rw [Finset.sum_mul]
      _ ≤ C := by rw [hw1, one_mul]; dsimp [C]; linarith
  have hbound_t2 : ∀ y ∈ dyadicTriangleSet t₂, ∀ c : Fin 2, |toRealVec y c| ≤ C := by
    intro y hy c
    rw [mem_dyadicTriangleSet_iff] at hy
    rcases hy with ⟨w, hw1, hw01, hwy⟩
    rw [← hwy, Finset.univ.affineCombination_eq_linear_combination _ w hw1]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, toRealTriangle_points]
    exact hbound_pts w hw1 hw01 t₂.points (fun i ↦ ⟨i, rfl⟩) c
  have hbound_g : ∀ u : dyadicTriangleSet t₁, ∀ c : Fin 2, |g u c| ≤ 2 * C := by
    intro u c
    have h1 : |toRealVec (φ u).1 c| ≤ C := hbound_t2 (φ u).1 (φ u).2 c
    have hu_mem : toRealVec u.1 ∈ (toRealTriangle t₁).closedInterior :=
      (mem_dyadicTriangleSet_iff t₁ u.1).mp u.2
    rcases hu_mem with ⟨w, hw1, hw01, hwu⟩
    have hΦu : Φℝ (toRealVec u.1) =
        Finset.univ.affineCombination ℝ (fun i ↦ toRealVec (t₂.points (σ i))) w := by
      rw [← hwu, ← AffineEquiv.coe_toAffineMap,
        Finset.map_affineCombination Finset.univ (toRealTriangle t₁).points w hw1
          Φℝ.toAffineMap]
      have hpt : (⇑Φℝ.toAffineMap ∘ (toRealTriangle t₁).points) =
          (fun i ↦ toRealVec (t₂.points (σ i))) := by
        ext i c
        have hi := hΦℝ i
        rw [← AffineEquiv.coe_toAffineMap, ← toRealTriangle_points t₁ i] at hi
        exact congr_fun hi c
      rw [hpt]
    have h2 : |Φℝ (toRealVec u.1) c| ≤ C := by
      rw [hΦu, Finset.univ.affineCombination_eq_linear_combination _ w hw1]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hb := hbound_pts w hw1 hw01 (fun i ↦ t₂.points (σ i)) (fun i ↦ ⟨σ i, rfl⟩) c
      linarith
    dsimp [g]
    calc
      |toRealVec (φ u).1 c - Φℝ (toRealVec u.1) c|
          ≤ |toRealVec (φ u).1 c| + |Φℝ (toRealVec u.1) c| := abs_sub _ _
      _ ≤ C + C := add_le_add h1 h2
      _ = 2 * C := by ring
  let g_ext : DyadicPlane → RealPlane := fun y ↦
    if hy : y ∈ dyadicTriangleSet t₁ then g ⟨y, hy⟩ else 0
  have hg_ext_apply : ∀ {y} (hy : y ∈ dyadicTriangleSet t₁), g_ext y = g ⟨y, hy⟩ := by
    intro y hy; dsimp [g_ext]; split_ifs; rfl
  have hg_ext_mid : ∀ ⦃u v : DyadicPlane⦄,
      u ∈ dyadicTriangleSet t₁ → v ∈ dyadicTriangleSet t₁ →
      g_ext (midpoint Dyadic u v) = midpoint Dyadic (g_ext u) (g_ext v) := by
    intro u v hu hv
    have huv := (convex_dyadicTriangleSet t₁).midpoint_mem hu hv
    rw [hg_ext_apply huv, hg_ext_apply hu, hg_ext_apply hv]
    have hsub : subtypeMidpoint (convex_dyadicTriangleSet t₁) ⟨u, hu⟩ ⟨v, hv⟩ =
        ⟨midpoint Dyadic u v, huv⟩ := Subtype.ext (subtypeMidpoint_coe _ _ _)
    rw [← hsub, hg_mid]
    ext c
    simp only [midpoint_eq_smul_add, Dyadic.invOf_two, Dyadic.smul_real_def, Dyadic.toReal_step_one,
      Pi.smul_apply, invOf_eq_inv, smul_eq_mul, Pi.add_apply]
  have hg_zero_pts : ∀ i : Fin 3, g_ext (t₁.points i) = 0 := by
    intro i
    rw [hg_ext_apply (point_mem_dyadicTriangleSet t₁ i)]
    dsimp [g]
    rw [hσ i, hΦℝ i, sub_self]
  rw [← sub_eq_zero]
  change g x = 0
  ext c
  by_contra hne
  have hpos : 0 < |g x c| := abs_pos.mpr hne
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < |g x c| / (2 * C) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let k1 := k + 1
  have hk1_lt : (1 / 2 : ℝ) ^ k1 < |g x c| / (2 * C) := by
    have : (1 / 2 : ℝ) ^ k1 ≤ (1 / 2 : ℝ) ^ k := by
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]
    linarith
  have h2k_gt1 : (1 : ℝ) < (2 : ℝ) ^ k1 := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ k1 := pow_le_pow_right₀ (by norm_num) (by omega : 1 ≤ k1)
    linarith
  let lam : ℝ := (2 : ℝ) ^ k1 / ((2 : ℝ) ^ k1 - 1)
  have hlam : 1 < lam := by
    dsimp [lam]
    rw [lt_div_iff₀ (by linarith)]
    linarith
  obtain ⟨w, hw1, hw01, hwx⟩ := (mem_dyadicTriangleSet_iff t₁ x.1).mp x.2
  have hwsum : w 0 + w 1 + w 2 = 1 := by simpa [Fin.sum_univ_three, add_assoc] using hw1
  obtain ⟨d0, d1, d2, hd0, hd1, hd2, hdsum, hdl0, hdl1, hdl2⟩ :=
    exists_dyadic_weights_bounded (hw01 0).1 (hw01 1).1 (hw01 2).1 hwsum hlam
  let d : Fin 3 → Dyadic := ![d0, d1, d2]
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by fin_cases i <;> assumption
  have hd_sum1 : ∑ i : Fin 3, d i = 1 := by
    simpa [d, Fin.sum_univ_three, add_assoc] using hdsum
  let y : DyadicPlane := ∑ i : Fin 3, d i • t₁.points i
  have hy_mem : y ∈ dyadicTriangleSet t₁ :=
    Convex.dyadic_sum_mem (convex_dyadicTriangleSet t₁) (fun i _ ↦ hd_nonneg i) hd_sum1
      fun i _ ↦ point_mem_dyadicTriangleSet t₁ i
  have hgy : g_ext y = 0 := by
    rw [Convex.map_sum_of_mapsTo_midpoint (convex_dyadicTriangleSet t₁) hg_ext_mid
      (fun i _ ↦ hd_nonneg i) hd_sum1 fun i _ ↦ point_mem_dyadicTriangleSet t₁ i]
    simp [hg_zero_pts]
  let z : DyadicPlane := (2 : Dyadic) ^ k1 • x.1 - ((2 : Dyadic) ^ k1 - 1) • y
  have hz_mem : z ∈ dyadicTriangleSet t₁ := by
    rw [mem_dyadicTriangleSet_iff]
    let wz : Fin 3 → ℝ := fun i ↦ (2 : ℝ) ^ k1 * w i - ((2 : ℝ) ^ k1 - 1) * (d i).toReal
    have hwz1 : ∑ i : Fin 3, wz i = 1 := by
      have hdw : ∑ i : Fin 3, (d i).toReal = 1 := by
        have := congrArg Dyadic.toReal hd_sum1
        simpa [Fin.sum_univ_three, Dyadic.toReal_add, Dyadic.toReal_one] using this
      simp only [wz, Finset.sum_sub_distrib, ← Finset.mul_sum, hw1, hdw]
      ring
    refine ⟨wz, hwz1, fun i ↦ ?_, ?_⟩
    · have hwz_nonneg : ∀ j : Fin 3, 0 ≤ wz j := by
        intro j
        have hdj_le : (d j).toReal ≤ lam * w j := by
          fin_cases j <;> simpa [d] using ‹_›
        dsimp [wz]
        have hden : 0 < (2 : ℝ) ^ k1 - 1 := by linarith
        have hmul := mul_le_mul_of_nonneg_left hdj_le hden.le
        have heq : ((2 : ℝ) ^ k1 - 1) * (lam * w j) = (2 : ℝ) ^ k1 * w j := by
          dsimp [lam]; field_simp [hden.ne']
        linarith
      refine ⟨hwz_nonneg i, ?_⟩
      have hle1 : wz i ≤ ∑ j : Fin 3, wz j :=
        Finset.single_le_sum (fun j _ ↦ hwz_nonneg j) (Finset.mem_univ i)
      linarith
    · rw [Finset.univ.affineCombination_eq_linear_combination _ wz hwz1]
      have hy_real : toRealVec y =
          ∑ i : Fin 3, (d i).toReal • (toRealTriangle t₁).points i := by
        ext r
        simp [y, Fin.sum_univ_three, Dyadic.toReal_add, Dyadic.toReal_mul]
      have hx_real : toRealVec x.1 = ∑ i : Fin 3, w i • (toRealTriangle t₁).points i := by
        rw [← hwx, Finset.univ.affineCombination_eq_linear_combination _ w hw1]
      have h2pow : ((2 : Dyadic) ^ k1).toReal = (2 : ℝ) ^ k1 := by
        rw [← Dyadic.twoPow_natCast, Dyadic.toReal_twoPow, zpow_natCast]
      ext r
      simp only [z, toRealVec_sub, toRealVec_smul, Dyadic.toReal_sub, Dyadic.toReal_one, h2pow,
        Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx_real, hy_real,
        Finset.sum_apply, Fin.sum_univ_three, wz, toRealTriangle_points]
      ring
  let δ : Dyadic := Dyadic.step (k1 : ℤ)
  have hδ_pos : 0 ≤ δ := (Dyadic.step_pos _).le
  have hδ_le1 : δ ≤ 1 := by
    rw [← Dyadic.toReal_le_toReal, Dyadic.toReal_step, Dyadic.toReal_one, zpow_neg, zpow_natCast,
      inv_le_one_iff₀]
    right; exact one_le_pow₀ (by norm_num)
  have hx_comb : (1 - δ) • y + δ • z = x.1 := by
    have h2d : (2 : Dyadic) ^ k1 * δ = 1 := by
      dsimp [δ]
      rw [← Dyadic.twoPow_natCast, Dyadic.step_eq_twoPow_neg, ← Units.val_mul,
        ← Dyadic.twoPow_add, add_neg_cancel, Dyadic.twoPow_zero, Units.val_one]
    have h0y : (1 - δ) - δ * ((2 : Dyadic) ^ k1 - 1) = 0 := by
      calc
        (1 - δ) - δ * ((2 : Dyadic) ^ k1 - 1) = 1 - (2 : Dyadic) ^ k1 * δ := by ring
        _ = 0 := by rw [h2d, sub_self]
    have h1x : δ * (2 : Dyadic) ^ k1 = 1 := by rw [mul_comm, h2d]
    calc
      (1 - δ) • y + δ • z
          = ((1 - δ) - δ * ((2 : Dyadic) ^ k1 - 1)) • y + (δ * (2 : Dyadic) ^ k1) • x.1 := by
            dsimp [z]; module
      _ = x.1 := by rw [h0y, h1x, zero_smul, one_smul, zero_add]
  have hg_comb : g_ext ((1 - δ) • y + δ • z) = (1 - δ) • g_ext y + δ • g_ext z := by
    let s2 : Finset (Fin 2) := Finset.univ
    let ws : Fin 2 → Dyadic := ![1 - δ, δ]
    let vs : Fin 2 → DyadicPlane := ![y, z]
    have h := Convex.map_sum_of_mapsTo_midpoint (convex_dyadicTriangleSet t₁) hg_ext_mid
      (t := s2) (w := ws) (v := vs)
      (fun i _ ↦ by fin_cases i <;> [exact sub_nonneg.mpr hδ_le1; exact hδ_pos])
      (by simp [s2, ws, Fin.sum_univ_two])
      (fun i _ ↦ by fin_cases i <;> [exact hy_mem; exact hz_mem])
    simpa [s2, ws, vs, Fin.sum_univ_two] using h
  rw [hx_comb, hgy, smul_zero, zero_add, hg_ext_apply x.2, hg_ext_apply hz_mem] at hg_comb
  have hgc := congr_fun hg_comb c
  rw [Pi.smul_apply, Dyadic.smul_real_def] at hgc
  have hδ_real : δ.toReal = (1 / 2 : ℝ) ^ k1 := by
    dsimp [δ]
    rw [Dyadic.toReal_step, zpow_neg, zpow_natCast, inv_eq_one_div, one_div_pow]
  have habs : |g x c| = (1 / 2 : ℝ) ^ k1 * |g ⟨z, hz_mem⟩ c| := by
    rw [hgc, abs_mul, hδ_real, abs_of_nonneg (by positivity)]
  have hlt : |g x c| < |g x c| := by
    calc
      |g x c| = (1 / 2 : ℝ) ^ k1 * |g ⟨z, hz_mem⟩ c| := habs
      _ ≤ (1 / 2 : ℝ) ^ k1 * (2 * C) :=
          mul_le_mul_of_nonneg_left (hbound_g ⟨z, hz_mem⟩ c) (by positivity)
      _ < (|g x c| / (2 * C)) * (2 * C) := mul_lt_mul_of_pos_right hk1_lt (by positivity)
      _ = |g x c| := div_mul_cancel₀ _ (by positivity)
  exact lt_irrefl _ hlt

private lemma exists_rowMatrix_of_realAffine_agree (t : DyadicTriangle)
    (Φℝ : RealPlane ≃ᵃ[ℝ] RealPlane) (f : dyadicTriangleSet t → DyadicPlane)
    (hf : ∀ x : dyadicTriangleSet t, toRealVec (f x) = Φℝ (toRealVec x.1)) :
    ∃ (M : Matrix (Fin 2) (Fin 2) Dyadic) (v₀ : DyadicPlane),
      ∀ x : DyadicPlane, Φℝ (toRealVec x) = toRealVec (v₀ + Matrix.vecMul x M) := by
  obtain ⟨z₀, N, hz₀, hz1, hz2⟩ := exists_interior_step_mem_dyadicTriangleSet t
  let δ : Dyadic := Dyadic.step (N : ℤ)
  let c2 : Dyadic := (Dyadic.twoPow (N : ℤ) : Dyadic)
  have hc2δ : c2 * δ = 1 := by
    dsimp [c2, δ]
    rw [Dyadic.step_eq_twoPow_neg, ← Units.val_mul, ← Dyadic.twoPow_add, add_neg_cancel,
      Dyadic.twoPow_zero, Units.val_one]
  have hu_unit : ∀ (e : DyadicPlane) (hz : z₀ + δ • e ∈ dyadicTriangleSet t),
      toRealVec (c2 • (f ⟨z₀ + δ • e, hz⟩ - f ⟨z₀, hz₀⟩)) = Φℝ.linear (toRealVec e) := by
    intro e hz
    have h1 := hf ⟨z₀ + δ • e, hz⟩
    have h0 := hf ⟨z₀, hz₀⟩
    have hadd : Φℝ (toRealVec (z₀ + δ • e)) =
        Φℝ (toRealVec z₀) + Φℝ.linear (toRealVec (δ • e)) := by
      rw [toRealVec_add, add_comm (toRealVec z₀), ← vadd_eq_add]
      simpa [vadd_eq_add, add_comm] using Φℝ.map_vadd (toRealVec z₀) (toRealVec (δ • e))
    have hlin : toRealVec (f ⟨z₀ + δ • e, hz⟩ - f ⟨z₀, hz₀⟩) =
        δ.toReal • Φℝ.linear (toRealVec e) := by
      rw [toRealVec_sub, h1, h0, hadd, add_sub_cancel_left, toRealVec_smul, map_smul]
    calc
      toRealVec (c2 • (f ⟨z₀ + δ • e, hz⟩ - f ⟨z₀, hz₀⟩))
          = c2.toReal • toRealVec (f ⟨z₀ + δ • e, hz⟩ - f ⟨z₀, hz₀⟩) := by rw [toRealVec_smul]
      _ = (c2.toReal * δ.toReal) • Φℝ.linear (toRealVec e) := by rw [hlin, smul_smul]
      _ = Φℝ.linear (toRealVec e) := by
          rw [← Dyadic.toReal_mul, hc2δ, Dyadic.toReal_one, one_smul]
  let u1 : DyadicPlane := c2 • (f ⟨z₀ + δ • ![1, 0], hz1⟩ - f ⟨z₀, hz₀⟩)
  let u2 : DyadicPlane := c2 • (f ⟨z₀ + δ • ![0, 1], hz2⟩ - f ⟨z₀, hz₀⟩)
  have hu1 : toRealVec u1 = Φℝ.linear (toRealVec ![1, 0]) := hu_unit ![1, 0] hz1
  have hu2 : toRealVec u2 = Φℝ.linear (toRealVec ![0, 1]) := hu_unit ![0, 1] hz2
  let M : Matrix (Fin 2) (Fin 2) Dyadic := mat2 (u1 0) (u1 1) (u2 0) (u2 1)
  let v₀ : DyadicPlane := f ⟨z₀, hz₀⟩ - (z₀ 0 • u1 + z₀ 1 • u2)
  refine ⟨M, v₀, fun x ↦ ?_⟩
  have hlin_vec : ∀ y : DyadicPlane,
      Φℝ.linear (toRealVec y) = toRealVec (Matrix.vecMul y M) := by
    intro y
    have hy : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by
      ext c; fin_cases c <;> simp
    have hyR : toRealVec y = (y 0).toReal • toRealVec ![1, 0] +
        (y 1).toReal • toRealVec ![0, 1] := by
      conv_lhs => rw [hy, toRealVec_add, toRealVec_smul, toRealVec_smul]
    rw [hyR, map_add, map_smul, map_smul, ← hu1, ← hu2]
    ext c
    fin_cases c <;> simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Dyadic.toReal_add,
      Dyadic.toReal_mul]
  have hΦz0 : Φℝ (toRealVec z₀) = Φℝ 0 + Φℝ.linear (toRealVec z₀) := by
    simpa [vadd_eq_add, add_comm] using Φℝ.map_vadd (0 : RealPlane) (toRealVec z₀)
  have hΦ0 : Φℝ 0 = toRealVec v₀ := by
    have hz_eq := hf ⟨z₀, hz₀⟩
    rw [hΦz0] at hz_eq
    have hv : toRealVec (z₀ 0 • u1 + z₀ 1 • u2) = Φℝ.linear (toRealVec z₀) := by
      rw [hlin_vec z₀]
      ext c
      fin_cases c <;> simp [M, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Dyadic.toReal_add,
        Dyadic.toReal_mul]
    dsimp [v₀]
    rw [toRealVec_sub, hv, hz_eq, add_sub_cancel_right]
  have hΦx : Φℝ (toRealVec x) = Φℝ 0 + Φℝ.linear (toRealVec x) := by
    simpa [vadd_eq_add, add_comm] using Φℝ.map_vadd (0 : RealPlane) (toRealVec x)
  rw [hΦx, hΦ0, hlin_vec x, toRealVec_add]

/-- Section 4 (L283–287): every `CBModeIso` between two dyadic triangles extends uniquely to an
affine automorphism `Φ : DyadicAffineGroup` carrying `dyadicTriangleSet t₁` onto
`dyadicTriangleSet t₂`. -/
theorem existsUnique_affineEquiv_of_cbModeIso {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    ∃! Φ : DyadicAffineGroup,
      Φ '' dyadicTriangleSet t₁ = dyadicTriangleSet t₂ ∧
      ∀ x : dyadicTriangleSet t₁, (φ x).1 = Φ x.1 := by
  obtain ⟨σ, hσ, _⟩ := cbModeIso_perm_points φ
  obtain ⟨Φℝ, hΦℝ⟩ := realAffineEquiv_of_dyadicTriangles t₁ t₂ σ
  have hagree : ∀ x : dyadicTriangleSet t₁, toRealVec (φ x).1 = Φℝ (toRealVec x.1) :=
    cbModeIso_eq_realAffine φ hσ hΦℝ
  have hagree_symm : ∀ y : dyadicTriangleSet t₂,
      toRealVec (φ.symm y).1 = Φℝ.symm (toRealVec y.1) := by
    intro y
    apply Φℝ.injective
    rw [Φℝ.apply_symm_apply, ← hagree (φ.symm y), φ.apply_symm_apply]
  obtain ⟨M, v₀, hM_eq⟩ :=
    exists_rowMatrix_of_realAffine_agree t₁ Φℝ (fun x ↦ (φ x).1) hagree
  obtain ⟨N, w₀, hN_eq⟩ :=
    exists_rowMatrix_of_realAffine_agree t₂ Φℝ.symm (fun y ↦ (φ.symm y).1) hagree_symm
  have hcomp_id : ∀ x : DyadicPlane, w₀ + Matrix.vecMul (v₀ + Matrix.vecMul x M) N = x := by
    intro x
    apply toRealVec_injective
    rw [← hN_eq, ← hM_eq, Φℝ.symm_apply_apply]
  have h0_id : w₀ + Matrix.vecMul v₀ N = 0 := by
    simpa using hcomp_id 0
  have hMN : M * N = 1 := by
    have hvec : ∀ x : DyadicPlane, Matrix.vecMul (Matrix.vecMul x M) N = x := by
      intro x
      have hx := hcomp_id x
      rw [Matrix.add_vecMul, ← add_assoc, h0_id, zero_add] at hx
      exact hx
    ext i j
    have hi := congr_fun (hvec (Pi.single i 1)) j
    rw [Matrix.vecMul_vecMul] at hi
    fin_cases i <;> fin_cases j <;>
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.one_apply] using hi
  have hM_unit : IsUnit M.det := isUnit_iff_exists_inv.mpr
    ⟨N.det, by rw [← Matrix.det_mul, hMN, Matrix.det_one]⟩
  let Φ : DyadicAffineGroup := rowAffineEquiv M hM_unit v₀
  have hΦ_real : ∀ x : DyadicPlane, toRealVec (Φ x) = Φℝ (toRealVec x) := by
    intro x
    rw [hM_eq x, rowAffineEquiv_apply, vadd_eq_add]
  have hΦ_agree : ∀ x : dyadicTriangleSet t₁, (φ x).1 = Φ x.1 := by
    intro x
    apply toRealVec_injective
    rw [hΦ_real, hagree]
  have hΦ_pts : ∀ i : Fin 3, Φ (t₁.points i) = t₂.points (σ i) := by
    intro i
    rw [← hΦ_agree ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩, hσ i]
  have hΦ_im : Φ '' dyadicTriangleSet t₁ = dyadicTriangleSet t₂ :=
    dyadicTriangleSet_image_eq_of_map_points Φ t₁ t₂ σ hΦ_pts
  refine ⟨Φ, ⟨hΦ_im, hΦ_agree⟩, fun Ψ ⟨_, hΨ⟩ ↦ ?_⟩
  obtain ⟨z₀, K, hz₀, hz1, hz2⟩ := exists_interior_step_mem_dyadicTriangleSet t₁
  let δ : Dyadic := Dyadic.step (K : ℤ)
  let c2 : Dyadic := (Dyadic.twoPow (K : ℤ) : Dyadic)
  have hc2δ : c2 * δ = 1 := by
    dsimp [c2, δ]
    rw [Dyadic.step_eq_twoPow_neg, ← Units.val_mul, ← Dyadic.twoPow_add, add_neg_cancel,
      Dyadic.twoPow_zero, Units.val_one]
  have heq0 : Ψ z₀ = Φ z₀ := (hΨ ⟨z₀, hz₀⟩).symm.trans (hΦ_agree ⟨z₀, hz₀⟩)
  have hdiff_vec : ∀ (e : DyadicPlane) (hz : z₀ + δ • e ∈ dyadicTriangleSet t₁),
      Matrix.vecMul e (rowMatrixOfAffineEquiv Ψ) =
        Matrix.vecMul e (rowMatrixOfAffineEquiv Φ) := by
    intro e hz
    have heq : Ψ (z₀ + δ • e) = Φ (z₀ + δ • e) :=
      (hΨ ⟨z₀ + δ • e, hz⟩).symm.trans (hΦ_agree ⟨z₀ + δ • e, hz⟩)
    have hdiff : Matrix.vecMul (δ • e) (rowMatrixOfAffineEquiv Ψ) =
        Matrix.vecMul (δ • e) (rowMatrixOfAffineEquiv Φ) := by
      have hs : Ψ (z₀ + δ • e) - Ψ z₀ = Φ (z₀ + δ • e) - Φ z₀ := by rw [heq, heq0]
      rw [affineEquiv_apply_eq_vecMul Ψ (z₀ + δ • e), affineEquiv_apply_eq_vecMul Ψ z₀,
        affineEquiv_apply_eq_vecMul Φ (z₀ + δ • e), affineEquiv_apply_eq_vecMul Φ z₀,
        Matrix.add_vecMul, Matrix.add_vecMul] at hs
      have hsub : ∀ p a b : DyadicPlane, p + (a + b) - (p + a) = b := fun _ _ _ ↦ by abel
      rwa [hsub, hsub] at hs
    have hc := congrArg (fun v : DyadicPlane ↦ c2 • v) hdiff
    have hsmul : ∀ (a : Dyadic) (v : DyadicPlane) (A : Matrix (Fin 2) (Fin 2) Dyadic),
        a • Matrix.vecMul v A = Matrix.vecMul (a • v) A := fun a v A ↦ by
      ext j; simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two]; ring
    rwa [hsmul, hsmul, smul_smul, hc2δ, one_smul] at hc
  have hM_eq_mat : rowMatrixOfAffineEquiv Ψ = rowMatrixOfAffineEquiv Φ := by
    have he1 := hdiff_vec ![1, 0] hz1
    have he2 := hdiff_vec ![0, 1] hz2
    ext i j
    fin_cases i
    · have hj := congr_fun he1 j
      fin_cases j <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hj
    · have hj := congr_fun he2 j
      fin_cases j <;> simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_two] using hj
  have hv_eq : Ψ 0 = Φ 0 := by
    have hz := heq0
    rw [affineEquiv_apply_eq_vecMul Ψ z₀, affineEquiv_apply_eq_vecMul Φ z₀, hM_eq_mat] at hz
    exact add_right_cancel hz
  rw [affineEquiv_eq_rowAffineEquiv Ψ, affineEquiv_eq_rowAffineEquiv Φ,
    rowAffineEquiv_eq_iff]
  exact ⟨hM_eq_mat, hv_eq⟩

/-- Canonical `DyadicAffineGroup` automorphism extending a `CBModeIso` between two dyadic
triangles (Section 4). -/
noncomputable def affineEquivOfCBModeIso {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    DyadicAffineGroup :=
  (existsUnique_affineEquiv_of_cbModeIso φ).choose

theorem affineEquivOfCBModeIso_image {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) :
    affineEquivOfCBModeIso φ '' dyadicTriangleSet t₁ = dyadicTriangleSet t₂ :=
  (existsUnique_affineEquiv_of_cbModeIso φ).choose_spec.1.1

@[simp, grind =]
theorem affineEquivOfCBModeIso_apply {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂))
    (x : dyadicTriangleSet t₁) :
    affineEquivOfCBModeIso φ x.1 = (φ x).1 :=
  ((existsUnique_affineEquiv_of_cbModeIso φ).choose_spec.1.2 x).symm

theorem affineEquivOfCBModeIso_eq {t₁ t₂ : DyadicTriangle}
    (φ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂))
    {Φ : DyadicAffineGroup} (hΦ_im : Φ '' dyadicTriangleSet t₁ = dyadicTriangleSet t₂)
    (hΦ_apply : ∀ x : dyadicTriangleSet t₁, (φ x).1 = Φ x.1) :
    Φ = affineEquivOfCBModeIso φ :=
  (existsUnique_affineEquiv_of_cbModeIso φ).choose_spec.2 Φ ⟨hΦ_im, hΦ_apply⟩

/-- A `CBModeIso` between two dyadic triangles is uniquely determined by its action on the three
vertices `t₁.points i`. -/
theorem cbModeIso_ext_points {t₁ t₂ : DyadicTriangle}
    {φ₁ φ₂ : CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)}
    (hpts : ∀ i : Fin 3,
      φ₁ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩ =
        φ₂ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩) :
    φ₁ = φ₂ := by
  obtain ⟨σ₁, hσ₁, _⟩ := cbModeIso_perm_points φ₁
  obtain ⟨Φℝ, hΦℝ⟩ := realAffineEquiv_of_dyadicTriangles t₁ t₂ σ₁
  have hσ₂ : ∀ i : Fin 3,
      (φ₂ ⟨t₁.points i, point_mem_dyadicTriangleSet t₁ i⟩).1 = t₂.points (σ₁ i) := by
    intro i
    rw [← congrArg Subtype.val (hpts i), hσ₁ i]
  have h1 := cbModeIso_eq_realAffine φ₁ hσ₁ hΦℝ
  have h2 := cbModeIso_eq_realAffine φ₂ hσ₂ hΦℝ
  exact DFunLike.ext φ₁ φ₂ fun x ↦ Subtype.ext (toRealVec_injective ((h1 x).trans (h2 x).symm))

/-- Section 4: two dyadic triangles are isomorphic as $\mathcal{CB}$-modes if and only if some
$\Phi \in \mathrm{GA}(2, \mathbb{D})$ maps `dyadicTriangleSet t₁` onto `dyadicTriangleSet t₂`. -/
theorem cbModeIso_iff_exists_affineEquiv (t₁ t₂ : DyadicTriangle) :
    Nonempty (CBModeIso (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂)) ↔
      ∃ Φ : DyadicAffineGroup, Φ '' dyadicTriangleSet t₁ = dyadicTriangleSet t₂ := by
  constructor
  · rintro ⟨φ⟩
    exact ⟨affineEquivOfCBModeIso φ, affineEquivOfCBModeIso_image φ⟩
  · rintro ⟨Φ, hΦ⟩
    exact ⟨cbModeIsoOfAffine (convex_dyadicTriangleSet t₁) (convex_dyadicTriangleSet t₂) Φ hΦ⟩

end Papers.arxiv_2510_07244
