module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles With $2\pi/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 Yan X Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22696.ArithmeticBasic

/-!
# `Papers.arxiv_2512_22696.ArithmeticPart2`: Section 4 — Proposition 6, Part 2

This module formalizes **Proposition 6, Part 2 (`\label{prop:arithmetic}`, `main.tex:355`,
Figure 7 bottom)** of Yan X Zhang, *Tiling Triangles With $2\pi/3$ Angles* (`arXiv:2512.22696v4`):

* `tilesInto_arithmeticTriangle_mul_b`: for any $m \ge 1$ and $R = (a, b, c)$ with $a < b$, the
  $(2\alpha, 2\beta, \alpha+\beta)$ triangle with sides $((a+2b)mab, (b+2a)mb^2, bc^2 m)$ tiles into
  $(b+2a)(a+2b)m^2 b^2$ copies of $(a, b, c)$.
* `tilesInto_arithmeticTriangle_mul_a`: symmetric counterpart when $b < a$, tiling the triangle
  with sides $((a+2b)ma^2, (b+2a)mab, ac^2 m)$ into $(b+2a)(a+2b)m^2 a^2$ copies of $(a, b, c)$.
-/

public section

namespace Papers.arxiv_2512_22696

open MeasureTheory EuclideanGeometry Affine

/-! ### Section 1: Proposition 6, Part 2 (`\label{prop:arithmetic}`, `main.tex:355`) -/

private lemma prop6_part2_disjoints
    {a b xm ym ξA ξD ηD ξB ηB : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hxm : 0 < xm) (hym : 0 < ym)
    (hξA : ξA < 0) (hξD : 0 < ξD) (hηD : ym < ηD) (hηB : ym < ηB)
    (hDG_G : a * xm + (a + b) * ym = a * ξD + (a + b) * ηD)
    (hDG_B : a * ξD + (a + b) * ηD < a * ξB + (a + b) * ηB)
    (hDG_E : (a + b) * ym < a * ξD + (a + b) * ηD)
    (hBD_B : (a + b) * ξB + b * ηB = (a + b) * ξD + b * ηD)
    (hBD_G : (a + b) * ξD + b * ηD < (a + b) * xm + b * ym)
    (hAD_A : b * ξA = -a * ym) (hAD_D : b * ξD - a * ηD = -a * ym)
    (_hAD_B : b * ξB - a * ηB < -a * ym)
    (hdet₁ : (0 - ξA) * (ym - 0) - (0 - 0) * (0 - ξA) ≠ 0)
    (hdet₃ : (xm - ξD) * (ym - ηD) - (ym - ηD) * (0 - ξD) ≠ 0)
    (hdet₄ : (xm - ξB) * (ηD - ηB) - (ym - ηB) * (ξD - ξB) ≠ 0)
    (hdet₅ : (ξD - ξA) * (ηB - 0) - (ηD - 0) * (ξB - ξA) ≠ 0) :
    let t₁ := obliqueTriangle ξA 0 0 0 0 ym hdet₁
    let t₃ := obliqueTriangle ξD ηD xm ym 0 ym hdet₃
    let t₄ := obliqueTriangle ξB ηB xm ym ξD ηD hdet₄
    let t₅ := obliqueTriangle ξA 0 ξD ηD ξB ηB hdet₅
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
  have h_aξA : a * ξA < 0 := mul_neg_of_pos_of_neg ha hξA
  have h_abξA : (a + b) * ξA < 0 := mul_neg_of_pos_of_neg (by linarith) hξA
  have h_aξD : 0 < a * ξD + (a + b) * ηD := by nlinarith
  have h_abξD : 0 < (a + b) * ξD + b * ηD := by nlinarith
  have h_aym : 0 < a * ym := mul_pos ha hym
  have h_bxm : 0 < b * xm := mul_pos hb hxm
  have h_bxy : 0 < b * (xm + ym) := mul_pos hb (by linarith)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact disjoint_interior_obliqueTriangle_idealTrapezoid_of_le hdet₁ 0 0 xm ym 1 0 0
      (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
      (by linarith) (by linarith) (by linarith) (by linarith)
  · exact disjoint_interior_obliqueTriangle_of_le hdet₁ hdet₃ 1 0 0
      (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
      (by linarith) (by linarith) (by linarith)
  · exact disjoint_interior_obliqueTriangle_of_le hdet₁ hdet₄ a (a + b) (a * ξD + (a + b) * ηD)
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl (by linarith)))
      (by linarith) (by linarith) (by linarith)
  · exact Disjoint.symm (disjoint_interior_obliqueTriangle_of_le hdet₅ hdet₁ b (-a) (-a * ym)
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by linarith)))
      (by linarith) (by linarith) (by linarith))
  · exact disjoint_interior_idealTrapezoid_obliqueTriangle_of_le 0 0 xm ym hdet₃ 0 1 ym
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact disjoint_interior_idealTrapezoid_obliqueTriangle_of_le 0 0 xm ym hdet₄ 0 1 ym
      (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
  · exact Disjoint.symm (disjoint_interior_obliqueTriangle_idealTrapezoid_of_le hdet₅ 0 0 xm ym
      b (-a) (-a * ym) (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by linarith)))
      (by linarith) (by linarith) (by linarith) (by linarith))
  · exact disjoint_interior_obliqueTriangle_of_le hdet₃ hdet₄ a (a + b) (a * ξD + (a + b) * ηD)
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by linarith)))
      (by linarith) (by linarith) (by linarith)
  · exact Disjoint.symm (disjoint_interior_obliqueTriangle_of_le hdet₅ hdet₃ b (-a) (-a * ym)
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inr (by linarith)))
      (by linarith) (by linarith) (by linarith))
  · exact Disjoint.symm (disjoint_interior_obliqueTriangle_of_le hdet₅ hdet₄ (a + b) b
      ((a + b) * ξD + b * ηD) (by linarith) (by linarith) (by linarith) (Or.inl (by linarith))
      (by linarith) (by linarith) (by linarith))

/-- **Proposition 6, Part 2 (`\label{prop:arithmetic}`, `main.tex:355`, Figure 7 bottom)**:
For any integer $m \ge 1$ and any tile $R = (a, b, c)$ with $a < b$, the
$(2\alpha, 2\beta, \alpha+\beta)$ triangle `arithmeticTriangle R ξ₀ η₀ (m * R.b)` with side lengths
$((a+2b)mab, (b+2a)mb^2, bc^2 m)$ tiles into $(b+2a)(a+2b)m^2 b^2$ copies of $(a, b, c)$. -/
theorem tilesInto_arithmeticTriangle_mul_b (R : TileSetup) (hab : R.a < R.b)
    {m : ℕ} (hm : 0 < m) (ξ₀ η₀ : ℝ) :
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ ((m * R.b : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.mul_pos hm R.hb))).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.b ^ 2) R.a R.b R.c := by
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
  let ξA : ℝ := -(m : ℝ) * (R.a : ℝ) ^ 2 * (R.b - R.a)
  let ξC : ℝ := xm + ym
  let ξD : ℝ := (m : ℝ) * (R.a : ℝ) ^ 3
  let ηD : ℝ := (m : ℝ) * R.a * (R.b : ℝ) ^ 2
  let ξB : ℝ := xm - (m : ℝ) * R.b * (R.c : ℝ) ^ 2
  let ηB : ℝ := ym + (m : ℝ) * R.b * (R.c : ℝ) ^ 2
  have hξA_neg : ξA < 0 := by
    have : -ξA = (m : ℝ) * (R.a : ℝ) ^ 2 * (R.b - R.a) := by dsimp [ξA]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * (R.a : ℝ) ^ 2 * (R.b - R.a) by positivity]
  have hξD_pos : 0 < ξD := by dsimp [ξD]; positivity
  have hηD_gt : ym < ηD := by
    have : ηD - ym = (m : ℝ) * (R.a : ℝ) ^ 2 * R.b := by dsimp [ηD, ym]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * (R.a : ℝ) ^ 2 * R.b by positivity]
  have hηB_gt : ym < ηB := by
    have : ηB - ym = (m : ℝ) * R.b * (R.c : ℝ) ^ 2 := by dsimp [ηB]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * R.b * (R.c : ℝ) ^ 2 by positivity]
  have hdet₁ : (0 - ξA) * (ym - 0) - (0 - 0) * (0 - ξA) ≠ 0 := by
    have : (0 - ξA) * (ym - 0) - (0 - 0) * (0 - ξA) = (-ξA) * ym := by ring
    rw [this]; exact mul_ne_zero (by linarith) hym_pos.ne'
  have hdet₃ : (xm - ξD) * (ym - ηD) - (ym - ηD) * (0 - ξD) ≠ 0 := by
    have : (xm - ξD) * (ym - ηD) - (ym - ηD) * (0 - ξD) = -xm * (ηD - ym) := by ring
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr hxm_pos.ne') (by linarith)
  have hdet₄ : (xm - ξB) * (ηD - ηB) - (ym - ηB) * (ξD - ξB) ≠ 0 := by
    have : (xm - ξB) * (ηD - ηB) - (ym - ηB) * (ξD - ξB) =
        -(m : ℝ) ^ 2 * R.a * (R.b : ℝ) ^ 3 * (R.c : ℝ) ^ 2 := by
      dsimp [xm, ym, ξB, ηB, ξD, ηD]; rw [hlaw]; ring
    rw [this]
    have : (0 : ℝ) < (m : ℝ) ^ 2 * R.a * (R.b : ℝ) ^ 3 * (R.c : ℝ) ^ 2 := by positivity
    linarith
  have hdet₅ : (ξD - ξA) * (ηB - 0) - (ηD - 0) * (ξB - ξA) ≠ 0 := by
    have : (ξD - ξA) * (ηB - 0) - (ηD - 0) * (ξB - ξA) =
        (m : ℝ) ^ 2 * R.a * (R.b : ℝ) ^ 3 * (R.c : ℝ) ^ 2 := by
      dsimp [ξD, ξA, ηB, ηD, ξB, xm, ym]; rw [hlaw]; ring
    rw [this]; positivity
  have hdet_T : (ξA - ξB) * (0 - ηB) - (0 - ηB) * (ξC - ξB) ≠ 0 := by
    have : (ξA - ξB) * (0 - ηB) - (0 - ηB) * (ξC - ξB) = (ξC - ξA) * ηB := by ring
    have hCA : ξC - ξA = (m : ℝ) * R.b * (((R.a : ℝ) + 2 * R.b) * R.a) := by
      dsimp [ξC, ξA, xm, ym]; rw [hlaw]; ring
    have hηB_pos : 0 < ηB := lt_trans hym_pos hηB_gt
    rw [this, hCA]; positivity
  let t₁ := obliqueTriangle ξA 0 0 0 0 ym hdet₁
  let t₃ := obliqueTriangle ξD ηD xm ym 0 ym hdet₃
  let t₄ := obliqueTriangle ξB ηB xm ym ξD ηD hdet₄
  let t₅ := obliqueTriangle ξA 0 ξD ηD ξB ηB hdet₅
  let T_bot := obliqueTriangle ξB ηB ξA 0 ξC 0 hdet_T
  let k₁ : ℕ := m * R.a * (R.b - R.a)
  let k₃ : ℕ := m * R.a * R.c
  let k₄ : ℕ := m * R.b * R.c
  have hk₁_pos : 0 < k₁ := Nat.mul_pos (Nat.mul_pos hm R.ha) hba_pos
  have hk₃_pos : 0 < k₃ := Nat.mul_pos (Nat.mul_pos hm R.ha) R.hc
  have hk₄_pos : 0 < k₄ := Nat.mul_pos (Nat.mul_pos hm R.hb) R.hc
  have hk₁_real : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁_pos
  have hk₃_real : (0 : ℝ) < k₃ := Nat.cast_pos.mpr hk₃_pos
  have hk₄_real : (0 : ℝ) < k₄ := Nat.cast_pos.mpr hk₄_pos
  have ht₁_side : HasSideLengths t₁ (k₁ * R.a) (k₁ * R.b) (k₁ * R.c) := by
    refine HasSideLengths.perm_bca (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [t₁, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₁, ym]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab.le]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by
        dsimp [k₁, ξA, ym]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab.le]
        simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₁, ξA]; rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hab.le]; ring)
  have ht₃_side : HasSideLengths t₃ (k₃ * R.a) (k₃ * R.b) (k₃ * R.c) := by
    refine HasSideLengths.perm_cab (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [t₃, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₃, xm]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₃, ξD, ηD, ym]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₃, ξD, ηD, xm, ym]; push_cast; simp only [mul_pow, hlaw]; ring)
  have ht₄_side : HasSideLengths t₄ (k₄ * R.a) (k₄ * R.b) (k₄ * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₄, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₄, xm, ym, ξD, ηD]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₄, ξB, ηB, ξD, ηD, xm, ym]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₄, ξB, ηB, xm, ym]; push_cast; ring)
  have ht₅_side : HasSideLengths t₅ (k₄ * R.a) (k₄ * R.b) (k₄ * R.c) := by
    refine HasSideLengths.perm_bca (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [t₅, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₄, ξD, ηD, ξB, ηB, xm, ym]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₄, ξB, ηB, ξA, xm, ym]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₄, ξA, ξD, ηD]; push_cast; simp only [mul_pow, hlaw]; ring)
  have htile₁ := tilesInto_scaled_triangle t₁ hk₁_pos ht₁_side
  have htile₃ := tilesInto_scaled_triangle t₃ hk₃_pos ht₃_side
  have htile₄ := tilesInto_scaled_triangle t₄ hk₄_pos ht₄_side
  have htile₅ := tilesInto_scaled_triangle t₅ hk₄_pos ht₅_side
  let N₂ := 2 * km_nat * xm_nat + km_nat ^ 2 * (R.a * R.b)
  have hN_eq :
      k₁ ^ 2 + N₂ + k₃ ^ 2 + k₄ ^ 2 + k₄ ^ 2 =
        (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.b ^ 2 := by
    have hlaw_z : (R.c : ℤ) ^ 2 = (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 + (R.a : ℤ) * R.b := by
      exact_mod_cast R.law_of_cosines
    dsimp [k₁, N₂, km_nat, xm_nat, k₃, k₄]; zify [hab.le]; simp only [mul_pow, hlaw_z]; ring
  let kb : ℝ := ((m * R.b : ℕ) : ℝ)
  have hkb : 0 < kb := Nat.cast_pos.mpr (Nat.mul_pos hm R.hb)
  let T₀ := arithmeticTriangle R 0 0 kb hkb
  have hT_img : obliqueFlipXi ξC '' T₀.closedInterior = T_bot.closedInterior := by
    refine image_closedInterior_eq_of_points (obliqueFlipXi ξC) T₀ T_bot ?_ ?_ ?_
    · simp only [T₀, T_bot, arithmeticTriangle_points_zero, obliqueTriangle_points_zero,
        obliqueFlipXi_oblique]
      congr 1 <;> (dsimp [ξC, ξB, ηB, xm, ym, kb]; push_cast; rw [hlaw]; ring)
    · simp only [T₀, T_bot, arithmeticTriangle_points_one, obliqueTriangle_points_one,
        obliqueFlipXi_oblique]
      congr 1; dsimp [ξC, ξA, xm, ym, kb]; push_cast; rw [hlaw]; ring
    · simp only [T₀, T_bot, arithmeticTriangle_points_two, obliqueTriangle_points_two,
        obliqueFlipXi_oblique]
      congr 1; ring
  have hconv_T : Convex ℝ T_bot.closedInterior :=
    T_bot.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  have hB_mem : oblique ξB ηB ∈ T_bot.closedInterior :=
    T_bot.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, obliqueTriangle_points_zero ..⟩
  have hA_mem : oblique ξA 0 ∈ T_bot.closedInterior :=
    T_bot.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨1, obliqueTriangle_points_one ..⟩
  have hC_mem : oblique ξC 0 ∈ T_bot.closedInterior :=
    T_bot.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨2, obliqueTriangle_points_two ..⟩
  have hF_mem : oblique 0 0 ∈ T_bot.closedInterior := by
    have hCA_pos : 0 < ξC - ξA := by linarith
    have hne : ξC - ξA ≠ 0 := hCA_pos.ne'
    have hcomb : (ξC / (ξC - ξA)) • oblique ξA 0 + ((-ξA) / (ξC - ξA)) • oblique ξC 0 =
        oblique 0 0 := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]; congr 1 <;> (field_simp; ring)
    rw [← hcomb]
    refine hconv_T hA_mem hC_mem (div_nonneg (by positivity) hCA_pos.le)
      (div_nonneg (by linarith) hCA_pos.le) (by field_simp; ring)
  have hG_mem : oblique xm ym ∈ T_bot.closedInterior := by
    have hden_pos : (0 : ℝ) < ym + (m : ℝ) * R.b * (R.c : ℝ) ^ 2 := by positivity
    have hne : ym + (m : ℝ) * R.b * (R.c : ℝ) ^ 2 ≠ 0 := hden_pos.ne'
    have hcomb :
        (((m : ℝ) * R.b * (R.c : ℝ) ^ 2) / (ym + (m : ℝ) * R.b * (R.c : ℝ) ^ 2)) •
            oblique ξC 0 +
          (ym / (ym + (m : ℝ) * R.b * (R.c : ℝ) ^ 2)) • oblique ξB ηB =
        oblique xm ym := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1 <;> (dsimp [ξC, ξB, ηB]; field_simp; ring)
    rw [← hcomb]
    exact hconv_T hC_mem hB_mem (by positivity) (by positivity) (by field_simp; ring)
  have hD_mem : oblique ξD ηD ∈ T_bot.closedInterior := by
    rw [← hT_img]
    refine ⟨oblique (ξC - ξD - ηD) ηD, ?_, by simp [obliqueFlipXi_oblique]; congr 1; ring⟩
    have hξ_nn : 0 ≤ ξC - ξD - ηD := by
      have : ξC - ξD - ηD = (m : ℝ) * R.a * (R.b : ℝ) ^ 2 := by
        dsimp [ξC, xm, ym, ξD, ηD]; rw [hlaw]; ring
      rw [this]; positivity
    have hsum_le :
        (((R.b : ℝ) + 2 * R.a) * R.b) * (ξC - ξD - ηD - 0) +
          (((R.a : ℝ) + 2 * R.b) * R.a) * (ηD - 0) ≤
        kb * (((R.a : ℝ) + 2 * R.b) * R.a) * (((R.b : ℝ) + 2 * R.a) * R.b) := by
      have hdiff :
          kb * (((R.a : ℝ) + 2 * R.b) * R.a) * (((R.b : ℝ) + 2 * R.a) * R.b) -
            ((((R.b : ℝ) + 2 * R.a) * R.b) * (ξC - ξD - ηD - 0) +
              (((R.a : ℝ) + 2 * R.b) * R.a) * (ηD - 0)) =
          (m : ℝ) * R.a * (R.b : ℝ) ^ 2 * (R.c : ℝ) ^ 2 := by
        dsimp [kb, ξC, xm, ym, ξD, ηD]; push_cast; rw [hlaw]; ring
      have : (0 : ℝ) < (m : ℝ) * R.a * (R.b : ℝ) ^ 2 * (R.c : ℝ) ^ 2 := by positivity
      linarith
    exact oblique_mem_arithmeticTriangle R hkb hξ_nn (by linarith) hsum_le
  have hE_mem : oblique 0 ym ∈ T_bot.closedInterior := by
    have hb_ne : (R.b : ℝ) ≠ 0 := hb.ne'
    have hcomb :
        ((R.a : ℝ) / R.b) • oblique ξA 0 + (((R.b : ℝ) - R.a) / R.b) • oblique ξD ηD =
        oblique 0 ym := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1 <;> (dsimp [ξA, ξD, ηD, ym]; field_simp; ring)
    rw [← hcomb]
    exact hconv_T hA_mem hD_mem (by positivity) (by positivity) (by field_simp; ring)
  have hDG_G : (R.a : ℝ) * xm + (R.a + R.b) * ym = (R.a : ℝ) * ξD + (R.a + R.b) * ηD := by
    dsimp [xm, ym, ξD, ηD]; rw [hlaw]; ring
  have hDG_B : (R.a : ℝ) * ξD + (R.a + R.b) * ηD < (R.a : ℝ) * ξB + (R.a + R.b) * ηB := by
    have : ((R.a : ℝ) * ξB + (R.a + R.b) * ηB) - ((R.a : ℝ) * ξD + (R.a + R.b) * ηD) =
        (m : ℝ) * (R.b : ℝ) ^ 2 * (R.c : ℝ) ^ 2 := by
      dsimp [ξB, ηB, xm, ym, ξD, ηD]; rw [hlaw]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * (R.b : ℝ) ^ 2 * (R.c : ℝ) ^ 2 by positivity]
  have hDG_E : ((R.a : ℝ) + R.b) * ym < (R.a : ℝ) * ξD + (R.a + R.b) * ηD := by
    have : ((R.a : ℝ) * ξD + (R.a + R.b) * ηD) - ((R.a : ℝ) + R.b) * ym =
        (m : ℝ) * (R.a : ℝ) ^ 2 * (R.c : ℝ) ^ 2 := by
      dsimp [ξD, ηD, ym]; rw [hlaw]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * (R.a : ℝ) ^ 2 * (R.c : ℝ) ^ 2 by positivity]
  have hBD_B : ((R.a : ℝ) + R.b) * ξB + R.b * ηB = ((R.a : ℝ) + R.b) * ξD + R.b * ηD := by
    dsimp [ξB, ηB, xm, ym, ξD, ηD]; rw [hlaw]; ring
  have hBD_G : ((R.a : ℝ) + R.b) * ξD + R.b * ηD < ((R.a : ℝ) + R.b) * xm + R.b * ym := by
    have : (((R.a : ℝ) + R.b) * xm + R.b * ym) - (((R.a : ℝ) + R.b) * ξD + R.b * ηD) =
        (m : ℝ) * R.a * R.b * (R.c : ℝ) ^ 2 := by
      dsimp [xm, ym, ξD, ηD]; rw [hlaw]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * R.a * R.b * (R.c : ℝ) ^ 2 by positivity]
  have hAD_A : (R.b : ℝ) * ξA = -(R.a : ℝ) * ym := by dsimp [ξA, ym]; ring
  have hAD_D : (R.b : ℝ) * ξD - (R.a : ℝ) * ηD = -(R.a : ℝ) * ym := by dsimp [ξD, ηD, ym]; ring
  have hAD_B : (R.b : ℝ) * ξB - (R.a : ℝ) * ηB < -(R.a : ℝ) * ym := by
    have : -(R.a : ℝ) * ym - ((R.b : ℝ) * ξB - (R.a : ℝ) * ηB) =
        (m : ℝ) * (R.b : ℝ) ^ 2 * (R.c : ℝ) ^ 2 := by dsimp [ξB, ηB, xm, ym]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * (R.b : ℝ) ^ 2 * (R.c : ℝ) ^ 2 by positivity]
  have hT_bot_vol : volume.real T_bot.closedInterior =
      Real.sqrt 3 / 4 *
        (kb ^ 2 * (((R.a : ℝ) + 2 * R.b) * (R.b + 2 * R.a) * (R.a * R.b))) := by
    rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin]
    refine (R.hasSidesAndAngles_of_arithmetic hkb ?_ ?_ ?_).2 <;>
      simp only [T_bot, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [ξA, ξC, xm, ym, kb]; push_cast; rw [hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [ξC, ξB, ηB, xm, ym, kb]; push_cast; rw [hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [ξB, ηB, ξA, xm, ym, kb]; push_cast; rw [hlaw]; ring)
  have hbot_tile : TilesInto T_bot.closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.b ^ 2) R.a R.b R.c := by
    have hsub₁ := closedInterior_obliqueTriangle_subset_of_mem hdet₁ hconv_T hA_mem hF_mem hE_mem
    have hsub₂ : idealTrapezoid 0 0 xm ym ⊆ T_bot.closedInterior := by
      rw [idealTrapezoid_def]; refine convexHull_min ?_ hconv_T
      rintro _ (rfl | rfl | rfl | rfl) <;> try simp only [zero_add]
      exacts [hF_mem, hC_mem, hG_mem, hE_mem]
    have hsub₃ := closedInterior_obliqueTriangle_subset_of_mem hdet₃ hconv_T hD_mem hG_mem hE_mem
    have hsub₄ := closedInterior_obliqueTriangle_subset_of_mem hdet₄ hconv_T hB_mem hG_mem hD_mem
    have hsub₅ := closedInterior_obliqueTriangle_subset_of_mem hdet₅ hconv_T hA_mem hD_mem hB_mem
    obtain ⟨hd12, hd13, hd14, hd15, hd23, hd24, hd25, hd34, hd35, hd45⟩ :=
      prop6_part2_disjoints ha hb hxm_pos hym_pos hξA_neg hξD_pos hηD_gt hηB_gt
        hDG_G hDG_B hDG_E hBD_B hBD_G hAD_A hAD_D hAD_B hdet₁ hdet₃ hdet₄ hdet₅
    have hN_pos : 0 < k₁ ^ 2 + N₂ + k₃ ^ 2 + k₄ ^ 2 + k₄ ^ 2 := by positivity
    rw [← hN_eq]
    exact tilesInto_of_quinary_partition hconv_T T_bot.isClosed_closedInterior
      T_bot.isCompact_closedInterior.isBounded
      (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) hN_pos
      hsub₁ hsub₂ hsub₃ hsub₄ hsub₅
      hd12 hd13 hd14 hd15 hd23 hd24 hd25 hd34 hd35 hd45
      htile₁ htrap htile₃ htile₄ htile₅
      (by rw [hT_bot_vol, hN_eq]; dsimp [kb]; push_cast; ring)
  have hT₀_img : obliqueFlipXi ξC '' T_bot.closedInterior = T₀.closedInterior := by
    rw [← hT_img, ← Set.image_comp]
    have hcomp : (obliqueFlipXi ξC ∘ obliqueFlipXi ξC) = id := by
      funext p
      let ξ := obliqueXi p; let η := obliqueEta p
      have hp : p = oblique ξ η := (oblique_obliqueXi_obliqueEta p).symm
      rw [Function.comp_apply, id_eq, hp, obliqueFlipXi_oblique, obliqueFlipXi_oblique]
      congr 1; ring
    rw [hcomp, Set.image_id]
  have hT₀_tile : TilesInto T₀.closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.b ^ 2) R.a R.b R.c := by
    rw [← hT₀_img]
    exact hbot_tile.image_affineEquiv_isometry (obliqueFlipXi ξC) (dist_obliqueFlipXi ξC)
  rw [← image_vadd_arithmeticTriangle R ξ₀ η₀ hkb]
  exact hT₀_tile.image_vadd (oblique ξ₀ η₀)

/-- Symmetric counterpart of **Proposition 6, Part 2 (`\label{prop:arithmetic}`, `main.tex:355`)**
when $b < a$: the $(2\alpha, 2\beta, \alpha+\beta)$ triangle `arithmeticTriangle R ξ₀ η₀ (m * R.a)`
with side lengths $((a+2b)ma^2, (b+2a)mab, ac^2 m)$ tiles into $(b+2a)(a+2b)m^2 a^2$ copies of
$(a, b, c)$. -/
theorem tilesInto_arithmeticTriangle_mul_a (R : TileSetup) (hba : R.b < R.a)
    {m : ℕ} (hm : 0 < m) (ξ₀ η₀ : ℝ) :
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ ((m * R.a : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.mul_pos hm R.ha))).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.a ^ 2) R.a R.b R.c := by
  have hswap := tilesInto_arithmeticTriangle_mul_b R.swap (by simpa using hba) hm η₀ ξ₀
  have hN_eq :
      (R.swap.b + 2 * R.swap.a) * (R.swap.a + 2 * R.swap.b) * m ^ 2 * R.swap.b ^ 2 =
        (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.a ^ 2 := by
    simp only [TileSetup.swap_a, TileSetup.swap_b]; ring
  rw [hN_eq] at hswap
  have himg := (hswap.image_affineEquiv_isometry obliqueSwap dist_obliqueSwap).swap_ab
  rw [image_obliqueSwap_arithmeticTriangle R ξ₀ η₀
    (Nat.cast_pos.mpr (Nat.mul_pos hm R.swap.hb))] at himg
  have hT_eq :
      arithmeticTriangle R ξ₀ η₀ ((m * R.swap.b : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.mul_pos hm R.swap.hb)) =
      arithmeticTriangle R ξ₀ η₀ ((m * R.a : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.mul_pos hm R.ha)) :=
    arithmeticTriangle_congr R (by simp)
  rw [hT_eq] at himg
  simpa only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] using himg

end Papers.arxiv_2512_22696
