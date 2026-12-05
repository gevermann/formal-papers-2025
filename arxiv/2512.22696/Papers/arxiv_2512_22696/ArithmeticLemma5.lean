module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles With $2\pi/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 Yan X Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import Papers.arxiv_2512_22696.BoundaryIntegrality

/-!
# `Papers.arxiv_2512_22696.ArithmeticLemma5`: Section 4 — Lemma 5 and Conjecture 4

This module formalizes **Lemma 5 (`\label{lem:squarefree-2}`, `main.tex:396–404`)** and
**Conjecture 4 (`main.tex:406–408`)** of Yan X Zhang, *Tiling Triangles With $2\pi/3$ Angles*
(`arXiv:2512.22696v4`):

* `coprime_arithmetic_sides`: if $a \not\equiv b \pmod 3$, then $\gcd((a+2b)a, (b+2a)b) = 1$.
* `hasSideLengths_and_ratios_of_hasAngles_arithmetic`: Law of Sines for any
  $(2\alpha, 2\beta, \alpha+\beta)$ triangle in `Plane`.
* `arithmetic_tile_count_of_mod_three_ne`: if $a \not\equiv b \pmod 3$, then any tiling of a
  $(2\alpha, 2\beta, \alpha+\beta)$ triangle into $N$ copies of $(a, b, c)$ satisfies
  $N = (a+2b)(b+2a)m^2$ for some positive integer $m$.
* `ArithmeticTileCountConjecture`, `arithmeticTileCountConjecture_iff`, and
  `arithmeticTileCountConjecture_of_mod_three_ne`: Conjecture 4 and its proof for
  $a \not\equiv b \pmod 3$.
-/

public section

namespace Papers.arxiv_2512_22696

open MeasureTheory EuclideanGeometry Affine

/-! ### Section 3: Lemma 5 (`\label{lem:squarefree-2}`, `main.tex:396–404`) and Conjecture 4 -/

/-- Coprimality step of **Lemma 5 (`\label{lem:squarefree-2}`, `main.tex:399–404`)**:
If $a \not\equiv b \pmod 3$, then $\gcd((a+2b)a, (b+2a)b) = 1$. -/
theorem coprime_arithmetic_sides (R : TileSetup) (hmod : R.a % 3 ≠ R.b % 3) :
    Nat.Coprime ((R.a + 2 * R.b) * R.a) ((R.b + 2 * R.a) * R.b) := by
  have h1 : Nat.Coprime R.a (R.b + 2 * R.a) :=
    ((Nat.coprime_add_mul_right_left R.b R.a 2).mpr R.coprime_ab.symm).symm
  have h2 : Nat.Coprime (R.a + 2 * R.b) R.b :=
    (Nat.coprime_add_mul_right_left R.a R.b 2).mpr R.coprime_ab
  have h3 : Nat.Coprime (R.a + 2 * R.b) (R.b + 2 * R.a) := by
    let g := Nat.gcd (R.a + 2 * R.b) (R.b + 2 * R.a)
    change g = 1
    have hg1 : g ∣ R.a + 2 * R.b := Nat.gcd_dvd_left _ _
    have hg2 : g ∣ R.b + 2 * R.a := Nat.gcd_dvd_right _ _
    have hg_3b : g ∣ 3 * R.b := by
      have h21 : g ∣ 2 * (R.a + 2 * R.b) := dvd_mul_of_dvd_right hg1 2
      have hsum : (R.b + 2 * R.a) + 3 * R.b = 2 * (R.a + 2 * R.b) := by ring
      rw [← hsum] at h21; exact (Nat.dvd_add_right hg2).mp h21
    have hg_3a : g ∣ 3 * R.a := by
      have h22 : g ∣ 2 * (R.b + 2 * R.a) := dvd_mul_of_dvd_right hg2 2
      have hsum : (R.a + 2 * R.b) + 3 * R.a = 2 * (R.b + 2 * R.a) := by ring
      rw [← hsum] at h22; exact (Nat.dvd_add_right hg1).mp h22
    have hg_dvd_gcd : g ∣ Nat.gcd (3 * R.a) (3 * R.b) := Nat.dvd_gcd hg_3a hg_3b
    rw [Nat.gcd_mul_left, R.coprime_ab.gcd_eq_one, mul_one] at hg_dvd_gcd
    have hg_le : g ≤ 3 := Nat.le_of_dvd (by decide) hg_dvd_gcd
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by have := R.ha; omega)
    have hg_ne2 : g ≠ 2 := fun heq ↦ by have : 2 ∣ 3 := heq ▸ hg_dvd_gcd; revert this; decide
    have hnot3 : ¬ (3 ∣ R.a + 2 * R.b) := fun hd3 ↦ by
      have hrem : (R.a + 2 * R.b) % 3 = 0 := Nat.mod_eq_zero_of_dvd hd3; omega
    have hg_ne3 : g ≠ 3 := fun heq ↦ hnot3 (heq ▸ hg1)
    omega
  exact (h3.mul_right h2).mul_left (h1.mul_right R.coprime_ab)

/-- **Law of Sines for $(2\alpha, 2\beta, \alpha+\beta)$ triangles**:
For any tile $R = (a, b, c)$ and any triangle $T$ in `Plane` with interior angles
$(2\alpha, 2\beta, \alpha+\beta)$, its side lengths $(x, y, z)$ opposite those angles are
positive and satisfy $x : y : z = (a+2b)a : (b+2a)b : c^2$. -/
theorem hasSideLengths_and_ratios_of_hasAngles_arithmetic (R : TileSetup)
    {T : Affine.Triangle ℝ Plane}
    (hang : HasAngles T (2 * R.alpha) (2 * R.beta) (R.alpha + R.beta)) :
    ∃ x y z : ℝ, 0 < x ∧ 0 < y ∧ 0 < z ∧
      x * (((R.b : ℝ) + 2 * R.a) * R.b) = y * (((R.a : ℝ) + 2 * R.b) * R.a) ∧
      x * (R.c : ℝ) ^ 2 = z * (((R.a : ℝ) + 2 * R.b) * R.a) ∧
      HasSideLengths T x y z := by
  rcases hasAngles_iff.mp hang with ⟨σ, hα, hβ, hγ⟩
  let x : ℝ := dist (T.points (σ 1)) (T.points (σ 2))
  let y : ℝ := dist (T.points (σ 2)) (T.points (σ 0))
  let z : ℝ := dist (T.points (σ 0)) (T.points (σ 1))
  have hne01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
  have hne10 : σ 1 ≠ σ 0 := hne01.symm
  have hne02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
  have hne20 : σ 2 ≠ σ 0 := hne02.symm
  have hne12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
  have hne21 : σ 2 ≠ σ 1 := hne12.symm
  have hx_pos : 0 < x := dist_pos.mpr (T.independent.injective.ne hne12)
  have hy_pos : 0 < y := dist_pos.mpr (T.independent.injective.ne hne20)
  have hz_pos : 0 < z := dist_pos.mpr (T.independent.injective.ne hne01)
  have hc_ne : (R.c : ℝ) ≠ 0 := R.c_pos_real.ne'
  have hsin_2α : Real.sin (2 * R.alpha) =
      Real.sqrt 3 * R.a * ((R.a : ℝ) + 2 * R.b) / (2 * (R.c : ℝ) ^ 2) := by
    rw [Real.sin_two_mul, R.sin_alpha, R.cos_alpha]; field_simp [hc_ne]
  have hsin_2β : Real.sin (2 * R.beta) =
      Real.sqrt 3 * R.b * ((R.b : ℝ) + 2 * R.a) / (2 * (R.c : ℝ) ^ 2) := by
    rw [Real.sin_two_mul, R.sin_beta, R.cos_beta]; field_simp [hc_ne]
  have hsin_γ : Real.sin (R.alpha + R.beta) = Real.sqrt 3 / 2 := by
    rw [R.alpha_add_beta, Real.sin_pi_div_three]
  have hvol_α : T.volume = 2⁻¹ * z * y * Real.sin (2 * R.alpha) := by
    rw [T.volume_eq_mul_sin hne10 hne12 hne02, hα,
      dist_comm (T.points (σ 1)) (T.points (σ 0)), dist_comm (T.points (σ 0)) (T.points (σ 2))]
  have hvol_β : T.volume = 2⁻¹ * x * z * Real.sin (2 * R.beta) := by
    rw [T.volume_eq_mul_sin hne21 hne20 hne10, hβ,
      dist_comm (T.points (σ 2)) (T.points (σ 1)), dist_comm (T.points (σ 1)) (T.points (σ 0))]
  have hvol_γ : T.volume = 2⁻¹ * y * x * Real.sin (R.alpha + R.beta) := by
    rw [T.volume_eq_mul_sin hne02 hne01 hne21, hγ,
      dist_comm (T.points (σ 0)) (T.points (σ 2)), dist_comm (T.points (σ 2)) (T.points (σ 1))]
  have hXY : x * (((R.b : ℝ) + 2 * R.a) * R.b) = y * (((R.a : ℝ) + 2 * R.b) * R.a) := by
    have heq : 2⁻¹ * z * y * Real.sin (2 * R.alpha) = 2⁻¹ * x * z * Real.sin (2 * R.beta) :=
      hvol_α.symm.trans hvol_β
    rw [hsin_2α, hsin_2β] at heq
    have hfac : 0 < 2⁻¹ * z * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2) := by
      have := R.c_pos_real; positivity
    have hmul :
        (2⁻¹ * z * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2)) *
            (x * (((R.b : ℝ) + 2 * R.a) * R.b)) =
          (2⁻¹ * z * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2)) *
            (y * (((R.a : ℝ) + 2 * R.b) * R.a)) := by
      have h1 : 2⁻¹ * z * y * (Real.sqrt 3 * R.a * ((R.a : ℝ) + 2 * R.b) / (2 * (R.c : ℝ) ^ 2)) =
          (2⁻¹ * z * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2)) *
            (y * (((R.a : ℝ) + 2 * R.b) * R.a)) := by ring
      have h2 : 2⁻¹ * x * z * (Real.sqrt 3 * R.b * ((R.b : ℝ) + 2 * R.a) / (2 * (R.c : ℝ) ^ 2)) =
          (2⁻¹ * z * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2)) *
            (x * (((R.b : ℝ) + 2 * R.a) * R.b)) := by ring
      linarith
    exact mul_left_cancel₀ hfac.ne' hmul
  have hXZ : x * (R.c : ℝ) ^ 2 = z * (((R.a : ℝ) + 2 * R.b) * R.a) := by
    have heq : 2⁻¹ * z * y * Real.sin (2 * R.alpha) = 2⁻¹ * y * x * Real.sin (R.alpha + R.beta) :=
      hvol_α.symm.trans hvol_γ
    rw [hsin_2α, hsin_γ] at heq
    have hfac : 0 < 2⁻¹ * y * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2) := by
      have := R.c_pos_real; positivity
    have hmul :
        (2⁻¹ * y * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2)) * (x * (R.c : ℝ) ^ 2) =
          (2⁻¹ * y * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2)) *
            (z * (((R.a : ℝ) + 2 * R.b) * R.a)) := by
      have h1 : 2⁻¹ * z * y * (Real.sqrt 3 * R.a * ((R.a : ℝ) + 2 * R.b) / (2 * (R.c : ℝ) ^ 2)) =
          (2⁻¹ * y * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2)) *
            (z * (((R.a : ℝ) + 2 * R.b) * R.a)) := by ring
      have h2 : 2⁻¹ * y * x * (Real.sqrt 3 / 2) =
          (2⁻¹ * y * Real.sqrt 3 / (2 * (R.c : ℝ) ^ 2)) * (x * (R.c : ℝ) ^ 2) := by
        field_simp [hc_ne]
      linarith
    exact mul_left_cancel₀ hfac.ne' hmul
  exact ⟨x, y, z, hx_pos, hy_pos, hz_pos, hXY, hXZ, hasSideLengths_iff.mpr ⟨σ, rfl, rfl, rfl⟩⟩

private lemma arithmetic_tile_count_of_mod_three_ne_of_nat_sides (R : TileSetup)
    (hmod : R.a % 3 ≠ R.b % 3) {T : Affine.Triangle ℝ Plane} {X Y Z N : ℕ} (hX : 0 < X)
    (hratio_XY : X * ((R.b + 2 * R.a) * R.b) = Y * ((R.a + 2 * R.b) * R.a))
    (hratio_XZ : X * R.c ^ 2 = Z * ((R.a + 2 * R.b) * R.a))
    (htile : TilesInto T.closedInterior N R.a R.b R.c)
    (hside : HasSideLengths T X Y Z) :
    ∃ m : ℕ, 0 < m ∧ N = (R.a + 2 * R.b) * (R.b + 2 * R.a) * m ^ 2 := by
  let U : ℕ := (R.a + 2 * R.b) * R.a
  let V : ℕ := (R.b + 2 * R.a) * R.b
  have hU_pos : 0 < U := by have := R.ha; have := R.hb; positivity
  have hV_pos : 0 < V := by have := R.ha; have := R.hb; positivity
  have hcop : Nat.Coprime U V := coprime_arithmetic_sides R hmod
  have hU_dvd_XV : U ∣ X * V := ⟨Y, by dsimp [U, V]; linarith⟩
  rcases hcop.dvd_of_dvd_mul_right hU_dvd_XV with ⟨m, hm_X⟩
  have hm_pos : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, mul_zero] at hm_X; omega
  have hX_eq : X = m * U := by linarith
  have hY_eq : Y = m * V := by
    apply Nat.eq_of_mul_eq_mul_right hU_pos
    calc Y * U = X * V := hratio_XY.symm
      _ = m * V * U := by rw [hX_eq]; ring
  have hZ_eq : Z = m * R.c ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right hU_pos
    calc Z * U = X * R.c ^ 2 := hratio_XZ.symm
      _ = m * R.c ^ 2 * U := by rw [hX_eq]; ring
  have hT_law : (Z : ℝ) ^ 2 = (X : ℝ) ^ 2 + (Y : ℝ) ^ 2 - (X : ℝ) * Y := by
    rw [hX_eq, hY_eq, hZ_eq]; dsimp [U, V]; push_cast; rw [R.law_of_cosines_real]; ring
  have hX_real : (0 : ℝ) < X := Nat.cast_pos.mpr hX
  have hY_real : (0 : ℝ) < Y := by rw [hY_eq]; exact_mod_cast Nat.mul_pos hm_pos hV_pos
  have hvol_T : T.volume = Real.sqrt 3 / 4 * ((X : ℝ) * Y) :=
    hside.volume_eq_of_pi_div_three hX_real hY_real hT_law
  have hvol_tile : volume.real T.closedInterior =
      (N : ℝ) * (Real.sqrt 3 / 4 * ((R.a : ℝ) * R.b)) :=
    htile.measureReal_eq_of_two_pi_div_three R.a_pos_real R.b_pos_real R.law_of_cosines_real
  rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
    hvol_T] at hvol_tile
  have hXY_eq : (X : ℝ) * Y = (N : ℝ) * ((R.a : ℝ) * R.b) := by
    have hsqrt : (0 : ℝ) < Real.sqrt 3 / 4 := by positivity
    nlinarith
  have hXY_nat : X * Y = N * (R.a * R.b) := by exact_mod_cast hXY_eq
  have hab_pos : 0 < R.a * R.b := Nat.mul_pos R.ha R.hb
  have hN_eq : N = (R.a + 2 * R.b) * (R.b + 2 * R.a) * m ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right hab_pos
    calc N * (R.a * R.b) = X * Y := hXY_nat.symm
      _ = (m * U) * (m * V) := by rw [hX_eq, hY_eq]
      _ = (R.a + 2 * R.b) * (R.b + 2 * R.a) * m ^ 2 * (R.a * R.b) := by dsimp [U, V]; ring
  exact ⟨m, hm_pos, hN_eq⟩

/-- **Lemma 5 (`\label{lem:squarefree-2}`, `main.tex:396–398`, proof `main.tex:399–404`)**:
If $a \not\equiv b \pmod 3$, then whenever a triangle $T$ with angles
$(2\alpha, 2\beta, \alpha+\beta)$ tiles into $N$ copies of $(a, b, c)$, there exists a positive
integer $m$ such that $N = (a+2b)(b+2a)m^2$. -/
theorem arithmetic_tile_count_of_mod_three_ne (R : TileSetup) (hmod : R.a % 3 ≠ R.b % 3)
    {T : Affine.Triangle ℝ Plane} {N : ℕ}
    (hang : HasAngles T (2 * R.alpha) (2 * R.beta) (R.alpha + R.beta))
    (htile : TilesInto T.closedInterior N R.a R.b R.c) :
    ∃ m : ℕ, 0 < m ∧ N = (R.a + 2 * R.b) * (R.b + 2 * R.a) * m ^ 2 := by
  obtain ⟨x, y, z, _, _, _, hXY_real, hXZ_real, hside_real⟩ :=
    hasSideLengths_and_ratios_of_hasAngles_arithmetic R hang
  rcases hasSideLengths_iff.mp hside_real with ⟨σ, hx, hy, hz⟩
  obtain ⟨X, hX_pos, hX_dist⟩ :=
    exists_nat_dist_edge_of_tilesInto htile (σ.injective.ne (by decide : (1 : Fin 3) ≠ 2))
  obtain ⟨Y, _, hY_dist⟩ :=
    exists_nat_dist_edge_of_tilesInto htile (σ.injective.ne (by decide : (2 : Fin 3) ≠ 0))
  obtain ⟨Z, _, hZ_dist⟩ :=
    exists_nat_dist_edge_of_tilesInto htile (σ.injective.ne (by decide : (0 : Fin 3) ≠ 1))
  have hx_eq : x = (X : ℝ) := hx.symm.trans hX_dist
  have hy_eq : y = (Y : ℝ) := hy.symm.trans hY_dist
  have hz_eq : z = (Z : ℝ) := hz.symm.trans hZ_dist
  rw [hx_eq, hy_eq] at hXY_real
  rw [hx_eq, hz_eq] at hXZ_real
  have hXY_nat : X * ((R.b + 2 * R.a) * R.b) = Y * ((R.a + 2 * R.b) * R.a) := by
    exact_mod_cast hXY_real
  have hXZ_nat : X * R.c ^ 2 = Z * ((R.a + 2 * R.b) * R.a) := by
    exact_mod_cast hXZ_real
  have hside_nat : HasSideLengths T X Y Z :=
    hasSideLengths_iff.mpr ⟨σ, hX_dist, hY_dist, hZ_dist⟩
  exact arithmetic_tile_count_of_mod_three_ne_of_nat_sides R hmod hX_pos hXY_nat hXZ_nat htile
    hside_nat

/-- **Conjecture 4 (`main.tex:406–408`)**:
For any tile $R = (a, b, c)$, if there exists a tiling of a $(2\alpha, 2\beta, \alpha+\beta)$
triangle into $N$ copies of $(a, b, c)$, then $N = (a+2b)(b+2a)m^2$ for some positive integer $m$.
-/
def ArithmeticTileCountConjecture (R : TileSetup) : Prop :=
  ∀ (T : Affine.Triangle ℝ Plane) (N : ℕ),
    HasAngles T (2 * R.alpha) (2 * R.beta) (R.alpha + R.beta) →
    TilesInto T.closedInterior N R.a R.b R.c →
    ∃ m : ℕ, 0 < m ∧ N = (R.a + 2 * R.b) * (R.b + 2 * R.a) * m ^ 2

theorem arithmeticTileCountConjecture_iff (R : TileSetup) :
    ArithmeticTileCountConjecture R ↔
      ∀ (T : Affine.Triangle ℝ Plane) (N : ℕ),
        HasAngles T (2 * R.alpha) (2 * R.beta) (R.alpha + R.beta) →
        TilesInto T.closedInterior N R.a R.b R.c →
        ∃ m : ℕ, 0 < m ∧ N = (R.a + 2 * R.b) * (R.b + 2 * R.a) * m ^ 2 := by rfl

/-- By **Lemma 5 (`\label{lem:squarefree-2}`, `main.tex:396–398`)**, **Conjecture 4** holds
unconditionally whenever $a \not\equiv b \pmod 3$. -/
theorem arithmeticTileCountConjecture_of_mod_three_ne (R : TileSetup)
    (hmod : R.a % 3 ≠ R.b % 3) : ArithmeticTileCountConjecture R :=
  fun _ _ hang htile ↦ arithmetic_tile_count_of_mod_three_ne R hmod hang htile

end Papers.arxiv_2512_22696
