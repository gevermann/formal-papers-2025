module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles With $2\pi/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 Yan X Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22696.ArithmeticPart2

/-!
# `Papers.arxiv_2512_22696.Arithmetic`: Section 4 — Proposition 6, Part 1 and Corollary 1

This module formalizes **Proposition 6, Part 1 (`\label{prop:arithmetic}`, `main.tex:354`,
Figure 7 top)** and **Corollary 1 (`\label{cor:arithmetic}`, `main.tex:372–374`)** of Yan X Zhang,
*Tiling Triangles With $2\pi/3$ Angles* (`arXiv:2512.22696v4`), re-exporting Proposition 6, Part 2
from `Papers.arxiv_2512_22696.ArithmeticPart2`:

* `tilesInto_arithmeticTriangle_mul_c`: for any $m \ge 1$ and any tile $R = (a, b, c)$, the
  $(2\alpha, 2\beta, \alpha+\beta)$ triangle with sides $((a+2b)mac, (b+2a)mbc, c^3 m)$ tiles into
  $(b+2a)(a+2b)m^2 c^2$ copies of $(a, b, c)$.
* `tileSetup357_arithmetic_3575`: explicit $3575$-tiling of a $(2\alpha, 2\beta, \alpha+\beta)$
  triangle by $(3, 5, 7)$.

Theorem 7, ordering-free forms, the geometric obstruction for $b < a$, Lemma 5, and Conjecture 4
continue in `Papers.arxiv_2512_22696.ArithmeticThm`.
-/

public section

namespace Papers.arxiv_2512_22696

open MeasureTheory EuclideanGeometry Affine

/-! ### Section 1: Proposition 6, Part 1 (`\label{prop:arithmetic}`, `main.tex:354`) -/

private lemma prop6_part1_disjoints
    {xm ym ηA ξC ξB ηB : ℝ}
    (hxm : 0 < xm) (hym : 0 < ym) (hηA : ηA < 0)
    (hξB_neg : ξB < 0) (hηB_gt : ym < ηB) (hξC_gt : xm + ym < ξC) (hB_sum : ξB + ηB = ym)
    (hdet₁ : (0 - ξC) * (0 - 0) - (ηA - 0) * (0 - ξC) ≠ 0)
    (hdet₃ : (xm - ξC) * (0 - 0) - (ym - 0) * (xm + ym - ξC) ≠ 0)
    (hdet₄ : (xm - ξB) * (ym - ηB) - (ym - ηB) * (0 - ξB) ≠ 0)
    (hdet₅ : (0 - 0) * (ηB - ηA) - (ym - ηA) * (ξB - 0) ≠ 0) :
    let t₁ := obliqueTriangle ξC 0 0 ηA 0 0 hdet₁
    let t₃ := obliqueTriangle ξC 0 xm ym (xm + ym) 0 hdet₃
    let t₄ := obliqueTriangle ξB ηB xm ym 0 ym hdet₄
    let t₅ := obliqueTriangle 0 ηA 0 ym ξB ηB hdet₅
    let R₂ := idealTrapezoid 0 0 xm ym
    Disjoint (interior t₁.closedInterior) (interior R₂) ∧
    Disjoint (interior t₁.closedInterior) (interior t₃.closedInterior) ∧
    Disjoint (interior t₁.closedInterior) (interior t₄.closedInterior) ∧
    Disjoint (interior t₁.closedInterior) (interior t₅.closedInterior) ∧
    Disjoint (interior R₂) (interior t₃.closedInterior) ∧
    Disjoint (interior R₂) (interior t₄.closedInterior) ∧
    Disjoint (interior R₂) (interior t₅.closedInterior) ∧
    Disjoint (interior t₃.closedInterior) (interior t₄.closedInterior) ∧
    Disjoint (interior t₃.closedInterior) (interior t₅.closedInterior) ∧
    Disjoint (interior t₄.closedInterior) (interior t₅.closedInterior) := by
  intro t₁ t₃ t₄ t₅ R₂
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact disjoint_interior_obliqueTriangle_idealTrapezoid_of_le hdet₁ 0 0 xm ym 0 1 0
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl (by linarith)))
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact disjoint_interior_obliqueTriangle_of_le hdet₁ hdet₃ 0 1 0
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl (by linarith)))
      (by linarith) (by linarith) (by linarith)
  · exact disjoint_interior_obliqueTriangle_of_le hdet₁ hdet₄ 0 1 0
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl (by linarith)))
      (by linarith) (by linarith) (by linarith)
  · exact Disjoint.symm (disjoint_interior_obliqueTriangle_of_le hdet₅ hdet₁ 1 0 0
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by linarith)))
      (by linarith) (by linarith) (by linarith))
  · exact disjoint_interior_idealTrapezoid_obliqueTriangle_of_le 0 0 xm ym hdet₃ 1 1 (xm + ym)
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact disjoint_interior_idealTrapezoid_obliqueTriangle_of_le 0 0 xm ym hdet₄ 0 1 ym
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact Disjoint.symm (disjoint_interior_obliqueTriangle_idealTrapezoid_of_le hdet₅ 0 0 xm ym
      1 0 0 (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by linarith)))
      (by linarith) (by linarith) (by linarith) (by linarith))
  · exact disjoint_interior_obliqueTriangle_of_le hdet₃ hdet₄ 0 1 ym
      (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
      (by linarith) (by linarith) (by linarith)
  · exact Disjoint.symm (disjoint_interior_obliqueTriangle_of_le hdet₅ hdet₃ 1 0 0
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by linarith)))
      (by linarith) (by linarith) (by linarith))
  · exact Disjoint.symm (disjoint_interior_obliqueTriangle_of_le hdet₅ hdet₄ 1 1 ym
      (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
      (by linarith) (by linarith) (by linarith))

/-- Helper for **Proposition 6, Part 1 (`\label{prop:arithmetic}`, `main.tex:354`)** when $a < b$
(Figure 7 top). -/
private lemma tilesInto_arithmeticTriangle_mul_c_of_lt (R : TileSetup) (hab : R.a < R.b)
    {m : ℕ} (hm : 0 < m) (ξ₀ η₀ : ℝ) :
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ ((m * R.c : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.mul_pos hm R.hc))).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.c ^ 2) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba_pos : 0 < R.b - R.a := Nat.sub_pos_of_lt hab
  have hab_real : (R.a : ℝ) < R.b := Nat.cast_lt.mpr hab
  have hba_real : (0 : ℝ) < (R.b : ℝ) - R.a := sub_pos.mpr hab_real
  let xm_nat : ℕ := m * R.a * R.c ^ 2
  let km_nat : ℕ := m * (R.b - R.a)
  have hkm_pos : 0 < km_nat := Nat.mul_pos hm hba_pos
  have hxm_gt : (R.c : ℤ) ^ 2 - R.a - R.b < (xm_nat : ℤ) := by
    dsimp [xm_nat]
    have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
    have ha2 : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
    have hb2 : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
    have hma : (2 : ℤ) ≤ (m : ℤ) * R.a := by nlinarith
    have hc2 : (0 : ℤ) ≤ (R.c : ℤ) ^ 2 := by positivity
    nlinarith
  let xm : ℝ := (m : ℝ) * R.a * (R.c : ℝ) ^ 2
  let ym : ℝ := (m : ℝ) * (R.b - R.a) * (R.a * R.b)
  have hxm_pos : 0 < xm := by positivity
  have hym_pos : 0 < ym := by positivity
  have htrap : TilesInto (idealTrapezoid 0 0 xm ym)
      (2 * km_nat * xm_nat + km_nat ^ 2 * (R.a * R.b)) R.a R.b R.c := by
    have h := tilesInto_idealTrapezoid R hxm_gt hkm_pos 0 0
    have hxm_eq : (xm_nat : ℝ) = xm := by dsimp [xm_nat, xm]; push_cast; rfl
    have hym_eq : (km_nat : ℝ) * ((R.a : ℝ) * R.b) = ym := by
      dsimp [km_nat, ym]; rw [Nat.cast_mul, Nat.cast_sub hab.le]
    rwa [hxm_eq, hym_eq] at h
  let ηA : ℝ := ym - xm
  let ξC : ℝ := xm + ym + (m : ℝ) * (R.a : ℝ) ^ 2 * (R.b - R.a)
  let ξB : ℝ := -(m : ℝ) * R.b * (R.c : ℝ) ^ 2
  let ηB : ℝ := ym + (m : ℝ) * R.b * (R.c : ℝ) ^ 2
  have hηA_neg : ηA < 0 := by
    have : -ηA = (m : ℝ) * (R.a : ℝ) ^ 2 * (R.a + 2 * R.b) := by
      dsimp [ηA, xm, ym]; rw [hlaw]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * (R.a : ℝ) ^ 2 * (R.a + 2 * R.b) by positivity]
  have hξC_eq : ξC = (m : ℝ) * R.a * R.b * (R.a + 2 * R.b) := by
    dsimp [ξC, xm, ym]; rw [hlaw]; ring
  have hξC_pos : 0 < ξC := by rw [hξC_eq]; positivity
  have hξB_neg : ξB < 0 := by
    have : -ξB = (m : ℝ) * R.b * (R.c : ℝ) ^ 2 := by dsimp [ξB]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * R.b * (R.c : ℝ) ^ 2 by positivity]
  have hηB_gt : ym < ηB := by
    have : ηB - ym = (m : ℝ) * R.b * (R.c : ℝ) ^ 2 := by dsimp [ηB]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * R.b * (R.c : ℝ) ^ 2 by positivity]
  have hξC_gt : xm + ym < ξC := by
    have : ξC - (xm + ym) = (m : ℝ) * (R.a : ℝ) ^ 2 * (R.b - R.a) := by dsimp [ξC]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * (R.a : ℝ) ^ 2 * (R.b - R.a) by positivity]
  have hdet₁ : (0 - ξC) * (0 - 0) - (ηA - 0) * (0 - ξC) ≠ 0 := by
    have : (0 - ξC) * (0 - 0) - (ηA - 0) * (0 - ξC) = ηA * ξC := by ring
    rw [this]; exact mul_ne_zero hηA_neg.ne hξC_pos.ne'
  have hdet₃ : (xm - ξC) * (0 - 0) - (ym - 0) * (xm + ym - ξC) ≠ 0 := by
    have : (xm - ξC) * (0 - 0) - (ym - 0) * (xm + ym - ξC) = ym * (ξC - (xm + ym)) := by ring
    rw [this]; exact mul_ne_zero hym_pos.ne' (by linarith)
  have hdet₄ : (xm - ξB) * (ym - ηB) - (ym - ηB) * (0 - ξB) ≠ 0 := by
    have : (xm - ξB) * (ym - ηB) - (ym - ηB) * (0 - ξB) = -xm * (ηB - ym) := by ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hxm_pos.ne') (by linarith)
  have hdet₅ : (0 - 0) * (ηB - ηA) - (ym - ηA) * (ξB - 0) ≠ 0 := by
    have : (0 - 0) * (ηB - ηA) - (ym - ηA) * (ξB - 0) = xm * (-ξB) := by dsimp [ηA]; ring
    rw [this]; exact mul_ne_zero hxm_pos.ne' (by linarith)
  have hdet_T : (0 - ξB) * (0 - ηB) - (ηA - ηB) * (ξC - ξB) ≠ 0 := by
    have : (0 - ξB) * (0 - ηB) - (ηA - ηB) * (ξC - ξB) =
        (m : ℝ) ^ 2 * R.a * R.b * (R.c : ℝ) ^ 2 * (R.a + 2 * R.b) * (R.b + 2 * R.a) := by
      dsimp [ξB, ηB, ηA, ξC, xm, ym]; rw [hlaw]; ring
    rw [this]; positivity
  let t₁ := obliqueTriangle ξC 0 0 ηA 0 0 hdet₁
  let t₃ := obliqueTriangle ξC 0 xm ym (xm + ym) 0 hdet₃
  let t₄ := obliqueTriangle ξB ηB xm ym 0 ym hdet₄
  let t₅ := obliqueTriangle 0 ηA 0 ym ξB ηB hdet₅
  let T_top := obliqueTriangle ξB ηB 0 ηA ξC 0 hdet_T
  let k₁ : ℕ := m * R.a * (R.a + 2 * R.b)
  let k₃ : ℕ := m * R.a * (R.b - R.a)
  let k₄ : ℕ := m * R.c ^ 2
  have hk₁_pos : 0 < k₁ := Nat.mul_pos (Nat.mul_pos hm R.ha) (by have := R.ha; omega)
  have hk₃_pos : 0 < k₃ := Nat.mul_pos (Nat.mul_pos hm R.ha) hba_pos
  have hk₄_pos : 0 < k₄ := Nat.mul_pos hm (pow_pos R.hc 2)
  have hk₁_real : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁_pos
  have hk₃_real : (0 : ℝ) < k₃ := Nat.cast_pos.mpr hk₃_pos
  have hk₄_real : (0 : ℝ) < k₄ := Nat.cast_pos.mpr hk₄_pos
  have ht₁_side : HasSideLengths t₁ (k₁ * R.a) (k₁ * R.b) (k₁ * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₁, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₁, ηA, xm, ym]; push_cast; rw [hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₁]; rw [hξC_eq]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₁, ηA, xm, ym]; rw [hξC_eq]; push_cast; simp only [mul_pow, hlaw]; ring)
  have ht₃_side : HasSideLengths t₃ (k₃ * R.a) (k₃ * R.b) (k₃ * R.c) := by
    refine HasSideLengths.swap_ab (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [t₃, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₃, ym]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab.le]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₃, ξC]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab.le]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by
        dsimp [k₃, ξC, xm, ym]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab.le]
        simp only [mul_pow, hlaw]; ring)
  have ht₄_side : HasSideLengths t₄ (k₄ * R.a) (k₄ * R.b) (k₄ * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₄, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₄, xm]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₄, ξB, ηB, ym]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₄, ξB, ηB, xm, ym]; push_cast; simp only [mul_pow, hlaw]; ring)
  have ht₅_side : HasSideLengths t₅ (k₄ * R.a) (k₄ * R.b) (k₄ * R.c) := by
    refine HasSideLengths.perm_bca (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [t₅, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₄, ξB, ηB, ym]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₄, ξB, ηB, ηA, xm, ym]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₄, ηA, xm, ym]; push_cast; ring)
  have htile₁ := tilesInto_scaled_triangle t₁ hk₁_pos ht₁_side
  have htile₃ := tilesInto_scaled_triangle t₃ hk₃_pos ht₃_side
  have htile₄ := tilesInto_scaled_triangle t₄ hk₄_pos ht₄_side
  have htile₅ := tilesInto_scaled_triangle t₅ hk₄_pos ht₅_side
  let N₂ := 2 * km_nat * xm_nat + km_nat ^ 2 * (R.a * R.b)
  have hN_eq :
      k₁ ^ 2 + N₂ + k₃ ^ 2 + k₄ ^ 2 + k₄ ^ 2 =
        (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.c ^ 2 := by
    have hlaw_z : (R.c : ℤ) ^ 2 = (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 + (R.a : ℤ) * R.b := by
      exact_mod_cast R.law_of_cosines
    dsimp [k₁, N₂, km_nat, xm_nat, k₃, k₄]; zify [hab.le]; simp only [mul_pow, hlaw_z]; ring
  let kc : ℝ := ((m * R.c : ℕ) : ℝ)
  have hkc : 0 < kc := Nat.cast_pos.mpr (Nat.mul_pos hm R.hc)
  let T₀ := arithmeticTriangle R 0 0 kc hkc
  have hT_img : R.obliqueRotC ξC '' T₀.closedInterior = T_top.closedInterior := by
    have hc_ne : (R.c : ℝ) ≠ 0 := hc.ne'
    refine image_closedInterior_eq_of_points (R.obliqueRotC ξC) T₀ T_top ?_ ?_ ?_
    · simp only [T₀, T_top, arithmeticTriangle_points_zero, obliqueTriangle_points_zero,
        TileSetup.obliqueRotC_oblique]
      congr 1 <;> (dsimp [ξC, ξB, ηB, xm, ym, kc]; push_cast; rw [hlaw]; field_simp; ring)
    · simp only [T₀, T_top, arithmeticTriangle_points_one, obliqueTriangle_points_one,
        TileSetup.obliqueRotC_oblique]
      congr 1 <;> (dsimp [ξC, ηA, xm, ym, kc]; push_cast; rw [hlaw]; field_simp; ring)
    · simp only [T₀, T_top, arithmeticTriangle_points_two, obliqueTriangle_points_two,
        TileSetup.obliqueRotC_oblique]
      congr 1 <;> (field_simp; ring)
  have hconv_T : Convex ℝ T_top.closedInterior :=
    T_top.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  have hB_mem : oblique ξB ηB ∈ T_top.closedInterior :=
    T_top.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, obliqueTriangle_points_zero ..⟩
  have hA_mem : oblique 0 ηA ∈ T_top.closedInterior :=
    T_top.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨1, obliqueTriangle_points_one ..⟩
  have hC_mem : oblique ξC 0 ∈ T_top.closedInterior :=
    T_top.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨2, obliqueTriangle_points_two ..⟩
  have hG_mem : oblique xm ym ∈ T_top.closedInterior := by
    have hden_ne : (R.a : ℝ) * (R.b - R.a) + (R.c : ℝ) ^ 2 ≠ 0 := by positivity
    have hcomb :
        ((R.c : ℝ) ^ 2 / ((R.a : ℝ) * (R.b - R.a) + (R.c : ℝ) ^ 2)) • oblique ξC 0 +
          (((R.a : ℝ) * (R.b - R.a)) / ((R.a : ℝ) * (R.b - R.a) + (R.c : ℝ) ^ 2)) •
            oblique ξB ηB = oblique xm ym := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1 <;> (dsimp [ξC, ξB, ηB, xm, ym]; rw [hlaw]; field_simp; ring)
    rw [← hcomb]
    exact hconv_T hC_mem hB_mem (by positivity) (by positivity) (by field_simp; ring)
  have hD_mem : oblique 0 ym ∈ T_top.closedInterior := by
    let wA : ℝ := (R.b : ℝ) * (2 * R.a + R.b); let wB : ℝ := (R.a : ℝ) * (R.a + 2 * R.b)
    let wC : ℝ := (R.c : ℝ) ^ 2; let W : ℝ := wA + wB + wC
    have hW_ne : W ≠ 0 := by positivity
    have hBC_ne : wB + wC ≠ 0 := by positivity
    have hBC : (wB / (wB + wC)) • oblique ξB ηB + (wC / (wB + wC)) • oblique ξC 0 ∈
        T_top.closedInterior :=
      hconv_T hB_mem hC_mem (by positivity) (by positivity) (by field_simp)
    have hD_comb : (wA / W) • oblique 0 ηA + ((wB + wC) / W) •
        ((wB / (wB + wC)) • oblique ξB ηB + (wC / (wB + wC)) • oblique ξC 0) = oblique 0 ym := by
      simp only [← oblique_smul, ← oblique_add]
      congr 1 <;> (dsimp [W, wA, wB, wC, ηA, ξB, ηB, ξC, xm, ym]; rw [hlaw]; field_simp; ring)
    rw [← hD_comb]
    exact hconv_T hA_mem hBC (by positivity) (by positivity) (by field_simp; ring)
  have hE_mem : oblique 0 0 ∈ T_top.closedInterior := by
    have hxm_ne : xm ≠ 0 := hxm_pos.ne'; have hsub_pos : 0 < xm - ym := by linarith
    have hcomb : (ym / xm) • oblique 0 ηA + ((xm - ym) / xm) • oblique 0 ym = oblique 0 0 := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1 <;> ((try dsimp [ηA]); field_simp; ring)
    rw [← hcomb]
    exact hconv_T hA_mem hD_mem (by positivity) (by positivity) (by field_simp; ring)
  have hF_mem : oblique (xm + ym) 0 ∈ T_top.closedInterior := by
    have hξC_ne : ξC ≠ 0 := hξC_pos.ne'
    have hcomb : (((m : ℝ) * (R.a : ℝ) ^ 2 * (R.b - R.a)) / ξC) • oblique 0 0 +
        ((xm + ym) / ξC) • oblique ξC 0 = oblique (xm + ym) 0 := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1 <;> (dsimp [ξC]; field_simp; ring)
    rw [← hcomb]
    exact hconv_T hE_mem hC_mem (by positivity) (by positivity) (by dsimp [ξC]; field_simp; ring)
  have hT_top_vol : volume.real T_top.closedInterior =
      Real.sqrt 3 / 4 *
        (kc ^ 2 * (((R.a : ℝ) + 2 * R.b) * (R.b + 2 * R.a) * (R.a * R.b))) := by
    rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin]
    refine (R.hasSidesAndAngles_of_arithmetic hkc ?_ ?_ ?_).2 <;>
      simp only [T_top, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [ηA, ξC, xm, ym, kc]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [ξC, ξB, ηB, xm, ym, kc]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [ξB, ηB, ηA, xm, ym, kc]; push_cast; simp only [mul_pow, hlaw]; ring)
  have htop_tile : TilesInto T_top.closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.c ^ 2) R.a R.b R.c := by
    have hsub₁ := closedInterior_obliqueTriangle_subset_of_mem hdet₁ hconv_T hC_mem hA_mem hE_mem
    have hsub₂ : idealTrapezoid 0 0 xm ym ⊆ T_top.closedInterior := by
      rw [idealTrapezoid_def]; refine convexHull_min ?_ hconv_T
      rintro _ (rfl | rfl | rfl | rfl) <;> try simp only [zero_add]
      exacts [hE_mem, hF_mem, hG_mem, hD_mem]
    have hsub₃ := closedInterior_obliqueTriangle_subset_of_mem hdet₃ hconv_T hC_mem hG_mem hF_mem
    have hsub₄ := closedInterior_obliqueTriangle_subset_of_mem hdet₄ hconv_T hB_mem hG_mem hD_mem
    have hsub₅ := closedInterior_obliqueTriangle_subset_of_mem hdet₅ hconv_T hA_mem hD_mem hB_mem
    have hB_sum : ξB + ηB = ym := by dsimp [ξB, ηB]; ring
    obtain ⟨hd12, hd13, hd14, hd15, hd23, hd24, hd25, hd34, hd35, hd45⟩ :=
      prop6_part1_disjoints hxm_pos hym_pos hηA_neg hξB_neg hηB_gt hξC_gt hB_sum
        hdet₁ hdet₃ hdet₄ hdet₅
    have hN_pos : 0 < k₁ ^ 2 + N₂ + k₃ ^ 2 + k₄ ^ 2 + k₄ ^ 2 := by positivity
    rw [← hN_eq]
    exact tilesInto_of_quinary_partition hconv_T T_top.isClosed_closedInterior
      T_top.isCompact_closedInterior.isBounded
      (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) hN_pos
      hsub₁ hsub₂ hsub₃ hsub₄ hsub₅
      hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
      htile₁ htrap htile₃ htile₄ htile₅
      (by rw [hT_top_vol, hN_eq]; dsimp [kc]; push_cast; ring)
  have hT₀_img : (R.obliqueRotC ξC).symm '' T_top.closedInterior = T₀.closedInterior := by
    rw [← hT_img, ← Set.image_comp]
    have hcomp : ((R.obliqueRotC ξC).symm ∘ R.obliqueRotC ξC) = id := by ext p; simp
    rw [hcomp, Set.image_id]
  have hdist_symm : ∀ p q : Plane,
      dist ((R.obliqueRotC ξC).symm p) ((R.obliqueRotC ξC).symm q) = dist p q := by
    intro p q
    have h := R.dist_obliqueRotC ξC ((R.obliqueRotC ξC).symm p) ((R.obliqueRotC ξC).symm q)
    simp only [AffineEquiv.apply_symm_apply] at h; exact h.symm
  have hT₀_tile : TilesInto T₀.closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.c ^ 2) R.a R.b R.c := by
    rw [← hT₀_img]
    exact htop_tile.image_affineEquiv_isometry (R.obliqueRotC ξC).symm hdist_symm
  rw [← image_vadd_arithmeticTriangle R ξ₀ η₀ hkc]
  exact hT₀_tile.image_vadd (oblique ξ₀ η₀)

/-- **Proposition 6, Part 1 (`\label{prop:arithmetic}`, `main.tex:354`, Figure 7 top)**:
For any integer $m \ge 1$ and any tile $R = (a, b, c)$, the $(2\alpha, 2\beta, \alpha+\beta)$
triangle `arithmeticTriangle R ξ₀ η₀ (m * R.c)` with side lengths
$((a+2b)mac, (b+2a)mbc, c^3 m)$ tiles into $(b+2a)(a+2b)m^2 c^2$ copies of $(a, b, c)$. -/
theorem tilesInto_arithmeticTriangle_mul_c (R : TileSetup) {m : ℕ} (hm : 0 < m) (ξ₀ η₀ : ℝ) :
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ ((m * R.c : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.mul_pos hm R.hc))).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.c ^ 2) R.a R.b R.c := by
  rcases lt_trichotomy R.a R.b with hab | heq | hba
  · exact tilesInto_arithmeticTriangle_mul_c_of_lt R hab hm ξ₀ η₀
  · exact (R.a_ne_b heq).elim
  · have hswap := tilesInto_arithmeticTriangle_mul_c_of_lt R.swap (by simpa using hba) hm η₀ ξ₀
    have hN_eq :
        (R.swap.b + 2 * R.swap.a) * (R.swap.a + 2 * R.swap.b) * m ^ 2 * R.swap.c ^ 2 =
          (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.c ^ 2 := by
      simp only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c]; ring
    rw [hN_eq] at hswap
    have himg := (hswap.image_affineEquiv_isometry obliqueSwap dist_obliqueSwap).swap_ab
    rw [image_obliqueSwap_arithmeticTriangle R ξ₀ η₀
      (Nat.cast_pos.mpr (Nat.mul_pos hm R.swap.hc))] at himg
    have hT_eq :
        arithmeticTriangle R ξ₀ η₀ ((m * R.swap.c : ℕ) : ℝ)
          (Nat.cast_pos.mpr (Nat.mul_pos hm R.swap.hc)) =
        arithmeticTriangle R ξ₀ η₀ ((m * R.c : ℕ) : ℝ)
          (Nat.cast_pos.mpr (Nat.mul_pos hm R.hc)) :=
      arithmeticTriangle_congr R (by simp)
    rw [hT_eq] at himg
    simpa only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] using himg

/-- **Corollary 1 (`\label{cor:arithmetic}`, `main.tex:372–374`, Table 1 Row 8)**:
There exists a tiling of a triangle with angles $(2\alpha, 2\beta, \alpha+\beta)$ into $3575$ copies
of $(3, 5, 7)$ (obtained from **Proposition 6, Part 2** at $m = 1$, with side lengths
$(195, 275, 245)$). -/
theorem tileSetup357_arithmetic_3575 :
    let T := arithmeticTriangle tileSetup357 0 0 5 (by norm_num)
    HasSidesAndAngles T 195 275 245
        (2 * tileSetup357.alpha) (2 * tileSetup357.beta)
        (tileSetup357.alpha + tileSetup357.beta) ∧
      TilesInto T.closedInterior 3575 3 5 7 := by
  have hside := (hasSidesAndAngles_arithmeticTriangle tileSetup357 0 0 (k := 5) (by norm_num)).1
  have h1 : (5 : ℝ) * (((tileSetup357.a : ℝ) + 2 * tileSetup357.b) * tileSetup357.a) = 195 := by
    simp; norm_num
  have h2 : (5 : ℝ) * (((tileSetup357.b : ℝ) + 2 * tileSetup357.a) * tileSetup357.b) = 275 := by
    simp; norm_num
  have h3 : (5 : ℝ) * (tileSetup357.c : ℝ) ^ 2 = 245 := by
    simp; norm_num
  rw [h1, h2, h3] at hside
  have hab : tileSetup357.a < tileSetup357.b := by simp
  have htile := tilesInto_arithmeticTriangle_mul_b tileSetup357 hab one_pos 0 0
  have hT_eq :
      arithmeticTriangle tileSetup357 0 0 ((1 * tileSetup357.b : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.mul_pos one_pos tileSetup357.hb)) =
      arithmeticTriangle tileSetup357 0 0 5 (by norm_num) :=
    arithmeticTriangle_congr tileSetup357 (by simp)
  have hN357 :
      (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + 2 * tileSetup357.b) *
        1 ^ 2 * tileSetup357.b ^ 2 = 3575 := by simp
  rw [hT_eq, hN357] at htile
  simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
  exact ⟨hside, htile⟩

end Papers.arxiv_2512_22696
