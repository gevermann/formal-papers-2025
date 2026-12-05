module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles With $2\pi/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 Yan X Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22696.Arithmetic

/-!
# `Papers.arxiv_2512_22696.ArithmeticThm`: Section 4 — Ordering-Free Prop. 6 Part 2 & Thm. 7

This module continues Section 4 (`main.tex:340–409`) of Yan X Zhang, *Tiling Triangles With
$2\pi/3$ Angles* (`arXiv:2512.22696v4`):

1. **Ordering-free Proposition 6, Part 2 & geometric obstruction (`main.tex:355–365`)**:
   - `tilesInto_arithmeticTriangle_mul_max`: ordering-free form with scale $m \max(a, b)$.
   - `prop6_part2_trapezoid_not_subset_of_b_lt_a` and `prop6_part2_trapezoid_counterexample_537`:
     when $b < a$, the proof's ideal trapezoid ($x = m a c^2$, $y = m a b (a - b)$) exceeds every
     side length of the Proposition 6, Part 2 triangle and cannot lie inside it.
2. **Theorem 7 (`\label{thm:arithmetic}`, `main.tex:376–392`, Figure 8)**:
   - `tilesInto_arithmeticTriangle_add`: general Figure 8 combination lemma for any positive
     scales $k_1, k_2$ without any ordering assumption on $a$ and $b$.
   - `tilesInto_arithmeticTriangle_of_gt` ($a < b$), `tilesInto_arithmeticTriangle_of_gt_a`
     ($b < a$), and `tilesInto_arithmeticTriangle_of_gt_max` (ordering-free $\max(a, b)$):
     combining Proposition 6 with Proposition 2 (`\label{prop:frobenius-2}`, `main.tex:175–178`)
     yields $(b+2a)(a+2b)m^2$-tilings above the Frobenius threshold.
3. **Lemma 5 (`\label{lem:squarefree-2}`, `main.tex:396–404`) and Conjecture 4
   (`main.tex:406–408`)**:
   - `hasSideLengths_and_ratios_of_hasAngles_arithmetic`, `exists_nat_dist_edge_of_tilesInto`,
     `coprime_arithmetic_sides`, `arithmetic_tile_count_of_mod_three_ne`,
     `ArithmeticTileCountConjecture`, and `arithmeticTileCountConjecture_of_mod_three_ne`.
-/

public section

namespace Papers.arxiv_2512_22696

open MeasureTheory EuclideanGeometry Affine

/-! ### Section 1: Ordering-Free Proposition 6, Part 2 & Geometric Obstruction -/

/-- Ordering-free form of **Proposition 6, Part 2 (`\label{prop:arithmetic}`, `main.tex:355`)**:
for any tile $R = (a, b, c)$ (with no ordering assumption on $a$ and $b$) and any integer $m \ge 1$,
the $(2\alpha, 2\beta, \alpha+\beta)$ triangle `arithmeticTriangle R ξ₀ η₀ (m * max R.a R.b)` tiles
into $(b+2a)(a+2b)m^2 (\max(a, b))^2$ copies of $(a, b, c)$. -/
theorem tilesInto_arithmeticTriangle_mul_max (R : TileSetup) {m : ℕ} (hm : 0 < m) (ξ₀ η₀ : ℝ) :
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ ((m * max R.a R.b : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.mul_pos hm (lt_of_lt_of_le R.ha (le_max_left _ _))))).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * (max R.a R.b) ^ 2) R.a R.b R.c := by
  rcases lt_trichotomy R.a R.b with hab | heq | hba
  · have hmax : max R.a R.b = R.b := max_eq_right hab.le
    have h := tilesInto_arithmeticTriangle_mul_b R hab hm ξ₀ η₀
    have hT :
        arithmeticTriangle R ξ₀ η₀ ((m * R.b : ℕ) : ℝ)
          (Nat.cast_pos.mpr (Nat.mul_pos hm R.hb)) =
        arithmeticTriangle R ξ₀ η₀ ((m * max R.a R.b : ℕ) : ℝ)
          (Nat.cast_pos.mpr (Nat.mul_pos hm (lt_of_lt_of_le R.ha (le_max_left _ _)))) :=
      arithmeticTriangle_congr R (by rw [hmax])
    have hN : (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.b ^ 2 =
        (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * (max R.a R.b) ^ 2 := by rw [hmax]
    rwa [hT, hN] at h
  · exact (R.a_ne_b heq).elim
  · have hmax : max R.a R.b = R.a := max_eq_left hba.le
    have h := tilesInto_arithmeticTriangle_mul_a R hba hm ξ₀ η₀
    have hT :
        arithmeticTriangle R ξ₀ η₀ ((m * R.a : ℕ) : ℝ)
          (Nat.cast_pos.mpr (Nat.mul_pos hm R.ha)) =
        arithmeticTriangle R ξ₀ η₀ ((m * max R.a R.b : ℕ) : ℝ)
          (Nat.cast_pos.mpr (Nat.mul_pos hm (lt_of_lt_of_le R.ha (le_max_left _ _)))) :=
      arithmeticTriangle_congr R (by rw [hmax])
    have hN : (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * R.a ^ 2 =
        (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 * (max R.a R.b) ^ 2 := by rw [hmax]
    rwa [hT, hN] at h

private lemma convex_dist_le (x : Plane) (M : ℝ) : Convex ℝ {y : Plane | dist y x ≤ M} := by
  intro y hy z hz a b ha hb hab
  change dist y x ≤ M at hy
  change dist z x ≤ M at hz
  change dist (a • y + b • z) x ≤ M
  rw [dist_eq_norm] at hy hz ⊢
  have h1 : a • y + b • z - x = a • (y - x) + b • (z - x) := by
    calc a • y + b • z - x = a • y + b • z - (a + b) • x := by rw [hab, one_smul]
      _ = a • y + b • z - (a • x + b • x) := by rw [add_smul]
      _ = (a • y - a • x) + (b • z - b • x) := by abel
      _ = a • (y - x) + b • (z - x) := by rw [smul_sub, smul_sub]
  rw [h1]
  calc ‖a • (y - x) + b • (z - x)‖
      ≤ ‖a • (y - x)‖ + ‖b • (z - x)‖ := norm_add_le _ _
    _ = a * ‖y - x‖ + b * ‖z - x‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    _ ≤ a * M + b * M := by nlinarith
    _ = M := by linear_combination M * hab

private lemma dist_le_of_mem_closedInterior {T : Affine.Triangle ℝ Plane} {M : ℝ}
    (hvert : ∀ i j : Fin 3, dist (T.points i) (T.points j) ≤ M)
    {p q : Plane} (hp : p ∈ T.closedInterior) (hq : q ∈ T.closedInterior) :
    dist p q ≤ M := by
  have hsub_vert : ∀ i : Fin 3, T.closedInterior ⊆ {y : Plane | dist y (T.points i) ≤ M} := by
    intro i
    rw [← T.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_dist_le (T.points i) M)
    rintro _ ⟨j, rfl⟩
    exact hvert j i
  have hp_sub : T.closedInterior ⊆ {y : Plane | dist y p ≤ M} := by
    rw [← T.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_dist_le p M)
    rintro _ ⟨i, rfl⟩
    change dist (T.points i) p ≤ M
    rw [dist_comm]
    exact hsub_vert i hp
  have hqp : dist q p ≤ M := hp_sub hq
  rwa [dist_comm] at hqp

/-- **Geometric obstruction for Proposition 6, Part 2 proof construction when $b < a$
(`\label{prop:arithmetic}`, `main.tex:355–365`)**:
When $b < a$ and $m \ge 1$, the ideal trapezoid of shorter base $x = m a c^2$ and lateral side
$y = m a b (a - b)$ from the proof of Proposition 6 cannot lie inside any triangle $T$ with side
lengths $((a+2b)mab, (b+2a)mb^2, bc^2 m)$, because every pair of points in $T$ is at distance at
most $\max((a+2b)mab, (b+2a)mb^2, bc^2 m) < m a c^2$, whereas the shorter base of the trapezoid
realizes distance $m a c^2$. -/
theorem prop6_part2_trapezoid_not_subset_of_b_lt_a (R : TileSetup) (hba : R.b < R.a)
    {m : ℕ} (hm : 0 < m) (ξ₀ η₀ : ℝ) {T : Affine.Triangle ℝ Plane}
    (hside : HasSideLengths T
      (((R.a : ℝ) + 2 * R.b) * m * R.a * R.b)
      (((R.b : ℝ) + 2 * R.a) * m * R.b ^ 2)
      ((R.b : ℝ) * R.c ^ 2 * m)) :
    ¬ idealTrapezoid ξ₀ η₀ ((m : ℝ) * R.a * R.c ^ 2)
        ((m : ℝ) * R.a * R.b * (R.a - R.b)) ⊆ T.closedInterior := by
  intro hsub
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hba_real : (0 : ℝ) < (R.a : ℝ) - R.b := sub_pos.mpr (Nat.cast_lt.mpr hba)
  let s₁ : ℝ := ((R.a : ℝ) + 2 * R.b) * m * R.a * R.b
  let s₂ : ℝ := ((R.b : ℝ) + 2 * R.a) * m * R.b ^ 2
  let s₃ : ℝ := (R.b : ℝ) * R.c ^ 2 * m
  let x : ℝ := (m : ℝ) * R.a * R.c ^ 2
  let y : ℝ := (m : ℝ) * R.a * R.b * (R.a - R.b)
  let M : ℝ := max s₁ (max s₂ s₃)
  have hM_nn : 0 ≤ M := le_trans (by dsimp [s₁]; positivity : 0 ≤ s₁) (le_max_left _ _)
  rcases hasSideLengths_iff.mp hside with ⟨σ, h12, h20, h01⟩
  have hvert : ∀ i j : Fin 3, dist (T.points i) (T.points j) ≤ M := by
    intro i j
    have hi : T.points i = T.points (σ (σ.symm i)) := by simp
    have hj : T.points j = T.points (σ (σ.symm j)) := by simp
    rw [hi, hj]
    generalize σ.symm i = u; generalize σ.symm j = v
    fin_cases u <;> fin_cases v
    · rw [dist_self]; exact hM_nn
    · change dist (T.points (σ 0)) (T.points (σ 1)) ≤ M
      rw [h01]; exact le_trans (le_max_right s₂ s₃) (le_max_right s₁ _)
    · change dist (T.points (σ 0)) (T.points (σ 2)) ≤ M
      rw [dist_comm, h20]; exact le_trans (le_max_left s₂ s₃) (le_max_right s₁ _)
    · change dist (T.points (σ 1)) (T.points (σ 0)) ≤ M
      rw [dist_comm, h01]; exact le_trans (le_max_right s₂ s₃) (le_max_right s₁ _)
    · rw [dist_self]; exact hM_nn
    · change dist (T.points (σ 1)) (T.points (σ 2)) ≤ M
      rw [h12]; exact le_max_left s₁ _
    · change dist (T.points (σ 2)) (T.points (σ 0)) ≤ M
      rw [h20]; exact le_trans (le_max_left s₂ s₃) (le_max_right s₁ _)
    · change dist (T.points (σ 2)) (T.points (σ 1)) ≤ M
      rw [dist_comm, h12]; exact le_max_left s₁ _
    · rw [dist_self]; exact hM_nn
  have hp : oblique (ξ₀ + x) (η₀ + y) ∈ T.closedInterior := by
    refine hsub ?_
    rw [idealTrapezoid_def]
    exact subset_convexHull ℝ _ (Or.inr (Or.inr (Or.inl rfl)))
  have hq : oblique ξ₀ (η₀ + y) ∈ T.closedInterior := by
    refine hsub ?_
    rw [idealTrapezoid_def]
    exact subset_convexHull ℝ _ (Or.inr (Or.inr (Or.inr rfl)))
  have hdist_le : dist (oblique (ξ₀ + x) (η₀ + y)) (oblique ξ₀ (η₀ + y)) ≤ M :=
    dist_le_of_mem_closedInterior hvert hp hq
  have hdist_eq : dist (oblique (ξ₀ + x) (η₀ + y)) (oblique ξ₀ (η₀ + y)) = x :=
    dist_oblique_eq_of_sq (by dsimp [x]; positivity) (by ring)
  have hs₁ : s₁ < x := by
    have hdiff : x - s₁ = (m : ℝ) * R.a * ((R.a : ℝ) - R.b) * ((R.a : ℝ) + R.b) := by
      dsimp [x, s₁]; rw [R.law_of_cosines_real]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * R.a * ((R.a : ℝ) - R.b) * ((R.a : ℝ) + R.b) by positivity]
  have hs₂ : s₂ < x := by
    have hdiff : x - s₂ = (m : ℝ) * ((R.a : ℝ) - R.b) * ((R.a : ℝ) + R.b) ^ 2 := by
      dsimp [x, s₂]; rw [R.law_of_cosines_real]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * ((R.a : ℝ) - R.b) * ((R.a : ℝ) + R.b) ^ 2 by positivity]
  have hs₃ : s₃ < x := by
    have hdiff : x - s₃ = (m : ℝ) * ((R.a : ℝ) - R.b) * (R.c : ℝ) ^ 2 := by
      dsimp [x, s₃]; ring
    linarith [show (0 : ℝ) < (m : ℝ) * ((R.a : ℝ) - R.b) * (R.c : ℝ) ^ 2 by positivity]
  have hM_lt : M < x := max_lt hs₁ (max_lt hs₂ hs₃)
  linarith

/-- Non-vacuity witness for `prop6_part2_trapezoid_not_subset_of_b_lt_a`: for
$(a, b, c) = (5, 3, 7)$ (`tileSetup357.swap`, where $b = 3 < 5 = a$) and $m = 1$, the triangle $T$
with side lengths $(165, 117, 147)$ contains no translate of the ideal trapezoid with shorter base
$245$ and lateral side $30$. -/
theorem prop6_part2_trapezoid_counterexample_537 :
    let T := arithmeticTriangle tileSetup357.swap 0 0 3 (by norm_num)
    tileSetup357.swap.b < tileSetup357.swap.a ∧
      HasSideLengths T 165 117 147 ∧
      ∀ ξ₀ η₀ : ℝ, ¬ idealTrapezoid ξ₀ η₀ 245 30 ⊆ T.closedInterior := by
  intro T
  have hba : tileSetup357.swap.b < tileSetup357.swap.a := by simp
  have hside0 :=
    (hasSidesAndAngles_arithmeticTriangle tileSetup357.swap 0 0 (k := 3)
      (by norm_num)).1.hasSideLengths
  have h1 :
      (3 : ℝ) * (((tileSetup357.swap.a : ℝ) + 2 * tileSetup357.swap.b) * tileSetup357.swap.a) =
        165 := by
    simp only [TileSetup.swap_a, TileSetup.swap_b, tileSetup357_a, tileSetup357_b]; norm_num
  have h2 :
      (3 : ℝ) * (((tileSetup357.swap.b : ℝ) + 2 * tileSetup357.swap.a) * tileSetup357.swap.b) =
        117 := by
    simp only [TileSetup.swap_a, TileSetup.swap_b, tileSetup357_a, tileSetup357_b]; norm_num
  have h3 : (3 : ℝ) * (tileSetup357.swap.c : ℝ) ^ 2 = 147 := by
    simp only [TileSetup.swap_c, tileSetup357_c]; norm_num
  have hside : HasSideLengths T 165 117 147 := by
    change HasSideLengths (arithmeticTriangle tileSetup357.swap 0 0 3 (by norm_num)) 165 117 147
    rwa [h1, h2, h3] at hside0
  refine ⟨hba, hside, fun ξ₀ η₀ ↦ ?_⟩
  have hside' : HasSideLengths T
      (((tileSetup357.swap.a : ℝ) + 2 * tileSetup357.swap.b) * (1 : ℕ) *
        tileSetup357.swap.a * tileSetup357.swap.b)
      (((tileSetup357.swap.b : ℝ) + 2 * tileSetup357.swap.a) * (1 : ℕ) *
        tileSetup357.swap.b ^ 2)
      ((tileSetup357.swap.b : ℝ) * tileSetup357.swap.c ^ 2 * (1 : ℕ)) := by
    have hs1 : (((tileSetup357.swap.a : ℝ) + 2 * tileSetup357.swap.b) * (1 : ℕ) *
        tileSetup357.swap.a * tileSetup357.swap.b) = 165 := by
      simp only [TileSetup.swap_a, TileSetup.swap_b, tileSetup357_a, tileSetup357_b]; norm_num
    have hs2 : (((tileSetup357.swap.b : ℝ) + 2 * tileSetup357.swap.a) * (1 : ℕ) *
        tileSetup357.swap.b ^ 2) = 117 := by
      simp only [TileSetup.swap_a, TileSetup.swap_b, tileSetup357_a, tileSetup357_b]; norm_num
    have hs3 : ((tileSetup357.swap.b : ℝ) * tileSetup357.swap.c ^ 2 * (1 : ℕ)) = 147 := by
      simp only [TileSetup.swap_b, TileSetup.swap_c, tileSetup357_a, tileSetup357_c]; norm_num
    rwa [hs1, hs2, hs3]
  have hnot :=
    prop6_part2_trapezoid_not_subset_of_b_lt_a tileSetup357.swap hba one_pos ξ₀ η₀ hside'
  have hx : ((1 : ℕ) : ℝ) * tileSetup357.swap.a * tileSetup357.swap.c ^ 2 = 245 := by
    simp only [TileSetup.swap_a, TileSetup.swap_c, tileSetup357_b, tileSetup357_c]; norm_num
  have hy : ((1 : ℕ) : ℝ) * tileSetup357.swap.a * tileSetup357.swap.b *
      (tileSetup357.swap.a - tileSetup357.swap.b) = 30 := by
    simp only [TileSetup.swap_a, TileSetup.swap_b, tileSetup357_a, tileSetup357_b]; norm_num
  rwa [hx, hy] at hnot

/-! ### Section 2: Theorem 7 (`\label{thm:arithmetic}`, `main.tex:376–392`, Figure 8) -/

/-- **Figure 8 (`\label{fig:arithmetic-tiling-combination}`, `main.tex:380–392`)**:
For any tile $R = (a, b, c)$ and any positive integers $k_1, k_2$, if `arithmeticTriangle` at
scales $k_1$ and $k_2$ tile into $(b+2a)(a+2b) k_1^2$ and $(b+2a)(a+2b) k_2^2$ copies of
$(a, b, c)$, then combining translates of these two tilings with a $60^\circ$ parallelogram of
sides $k_2(a+2b)a$ and $k_1(b+2a)b$ tiles `arithmeticTriangle R ξ₀ η₀ (k₁ + k₂)` into
$(b+2a)(a+2b)(k_1 + k_2)^2$ copies of $(a, b, c)$. -/
theorem tilesInto_arithmeticTriangle_add (R : TileSetup) {k₁ k₂ : ℕ}
    (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (ξ₀ η₀ : ℝ)
    (h₁ : TilesInto
      (arithmeticTriangle R 0 0 (k₁ : ℝ) (Nat.cast_pos.mpr hk₁)).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * k₁ ^ 2) R.a R.b R.c)
    (h₂ : TilesInto
      (arithmeticTriangle R 0 0 (k₂ : ℝ) (Nat.cast_pos.mpr hk₂)).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * k₂ ^ 2) R.a R.b R.c) :
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ ((k₁ + k₂ : ℕ) : ℝ)
        (Nat.cast_pos.mpr (Nat.add_pos_left hk₁ k₂))).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * (k₁ + k₂) ^ 2) R.a R.b R.c := by
  have ha_nat := R.ha; have hb_nat := R.hb
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hk₁_real : (0 : ℝ) < k₁ := Nat.cast_pos.mpr hk₁
  have hk₂_real : (0 : ℝ) < k₂ := Nat.cast_pos.mpr hk₂
  let U : ℝ := ((R.a : ℝ) + 2 * R.b) * R.a
  let V : ℝ := ((R.b : ℝ) + 2 * R.a) * R.b
  have hU_pos : 0 < U := by positivity
  have hV_pos : 0 < V := by positivity
  have hk₁U : 0 < (k₁ : ℝ) * U := by positivity
  have hk₂U : 0 < (k₂ : ℝ) * U := by positivity
  have hk₁V : 0 < (k₁ : ℝ) * V := by positivity
  have hk₂V : 0 < (k₂ : ℝ) * V := by positivity
  have hk₁UV : 0 < (k₁ : ℝ) * (U * V) := by positivity
  have hk₂UV : 0 < (k₂ : ℝ) * (U * V) := by positivity
  have hpar : TilesInto (parallelogram60 ξ₀ η₀ ((k₂ : ℝ) * U) ((k₁ : ℝ) * V))
      (2 * (k₂ * (R.a + 2 * R.b)) * (k₁ * (R.b + 2 * R.a))) R.a R.b R.c := by
    have hK : 0 < k₂ * (R.a + 2 * R.b) := Nat.mul_pos hk₂ (by omega)
    have hL : 0 < k₁ * (R.b + 2 * R.a) := Nat.mul_pos hk₁ (by omega)
    have h := tilesInto_parallelogram60_mul ha hb hc hlaw hK hL ξ₀ η₀
    have h1 : ((k₂ * (R.a + 2 * R.b) : ℕ) : ℝ) * R.a = (k₂ : ℝ) * U := by dsimp [U]; push_cast; ring
    have h2 : ((k₁ * (R.b + 2 * R.a) : ℕ) : ℝ) * R.b = (k₁ : ℝ) * V := by dsimp [V]; push_cast; ring
    rwa [h1, h2] at h
  have ht₁ : TilesInto
      (arithmeticTriangle R (ξ₀ + (k₂ : ℝ) * U) η₀ (k₁ : ℝ) hk₁_real).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * k₁ ^ 2) R.a R.b R.c := by
    rw [← image_vadd_arithmeticTriangle R (ξ₀ + (k₂ : ℝ) * U) η₀ hk₁_real]
    exact h₁.image_vadd (oblique (ξ₀ + (k₂ : ℝ) * U) η₀)
  have ht₂ : TilesInto
      (arithmeticTriangle R ξ₀ (η₀ + (k₁ : ℝ) * V) (k₂ : ℝ) hk₂_real).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * k₂ ^ 2) R.a R.b R.c := by
    rw [← image_vadd_arithmeticTriangle R ξ₀ (η₀ + (k₁ : ℝ) * V) hk₂_real]
    exact h₂.image_vadd (oblique ξ₀ (η₀ + (k₁ : ℝ) * V))
  let N_par := 2 * (k₂ * (R.a + 2 * R.b)) * (k₁ * (R.b + 2 * R.a))
  let N₁ := (R.b + 2 * R.a) * (R.a + 2 * R.b) * k₁ ^ 2
  let N₂ := (R.b + 2 * R.a) * (R.a + 2 * R.b) * k₂ ^ 2
  have hN_eq : N_par + N₁ + N₂ = (R.b + 2 * R.a) * (R.a + 2 * R.b) * (k₁ + k₂) ^ 2 := by
    dsimp [N_par, N₁, N₂]; ring
  let hk : (0 : ℝ) < ((k₁ + k₂ : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.add_pos_left hk₁ k₂)
  let T := arithmeticTriangle R ξ₀ η₀ ((k₁ + k₂ : ℕ) : ℝ) hk
  let T₁ := arithmeticTriangle R (ξ₀ + (k₂ : ℝ) * U) η₀ ((k₁ : ℕ) : ℝ) hk₁_real
  let T₂ := arithmeticTriangle R ξ₀ (η₀ + (k₁ : ℝ) * V) ((k₂ : ℕ) : ℝ) hk₂_real
  have hconv_T : Convex ℝ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  have hN_pos : 0 < N_par + N₁ + N₂ := by
    have : 0 < N₁ := by dsimp [N₁]; positivity
    omega
  have hmem : ∀ ξ η : ℝ, ξ₀ ≤ ξ → η₀ ≤ η →
      V * (ξ - ξ₀) + U * (η - η₀) ≤ (k₁ : ℝ) * (U * V) + (k₂ : ℝ) * (U * V) →
      oblique ξ η ∈ T.closedInterior := by
    intro ξ η hξ hη hle
    refine oblique_mem_arithmeticTriangle R hk hξ hη ?_
    change V * (ξ - ξ₀) + U * (η - η₀) ≤ ((k₁ + k₂ : ℕ) : ℝ) * U * V
    push_cast; linarith
  have h00_mem := hmem ξ₀ η₀ (by linarith) (by linarith) (by linarith)
  have h10_mem := hmem (ξ₀ + (k₂ : ℝ) * U) η₀ (by linarith) (by linarith) (by linarith)
  have h01_mem := hmem ξ₀ (η₀ + (k₁ : ℝ) * V) (by linarith) (by linarith) (by linarith)
  have h11_mem := hmem (ξ₀ + (k₂ : ℝ) * U) (η₀ + (k₁ : ℝ) * V)
    (by linarith) (by linarith) (by linarith)
  have h20_mem := hmem (ξ₀ + (k₂ : ℝ) * U + (k₁ : ℝ) * U) η₀
    (by linarith) (by linarith) (by linarith)
  have h02_mem := hmem ξ₀ (η₀ + (k₁ : ℝ) * V + (k₂ : ℝ) * V)
    (by linarith) (by linarith) (by linarith)
  have hT₁_sub : T₁.closedInterior ⊆ T.closedInterior :=
    closedInterior_arithmeticTriangle_subset_of_mem R hk₁_real hconv_T h11_mem h20_mem h10_mem
  have hT₂_sub : T₂.closedInterior ⊆ T.closedInterior :=
    closedInterior_arithmeticTriangle_subset_of_mem R hk₂_real hconv_T h02_mem h11_mem h01_mem
  have hT₁₂_disj : Disjoint (interior T₁.closedInterior) (interior T₂.closedInterior) :=
    disjoint_interior_arithmeticTriangle_of_le R hk₁_real hk₂_real 0 1 (η₀ + (k₁ : ℝ) * V)
      (by linarith) (by linarith) (by linarith) (Or.inr (Or.inl (by linarith)))
      (by linarith) (by linarith) (by linarith)
  have hpar_sub : parallelogram60 ξ₀ η₀ ((k₂ : ℝ) * U) ((k₁ : ℝ) * V) ⊆ T.closedInterior := by
    rw [parallelogram60_def]; refine convexHull_min ?_ hconv_T
    rintro _ (rfl | rfl | rfl | rfl); exacts [h00_mem, h10_mem, h11_mem, h01_mem]
  have hd_par1 : Disjoint (interior (parallelogram60 ξ₀ η₀ ((k₂ : ℝ) * U) ((k₁ : ℝ) * V)))
      (interior T₁.closedInterior) := by
    rw [parallelogram60_def, ← T₁.convexHull_eq_closedInterior]
    refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 1 0) (ξ₀ + (k₂ : ℝ) * U)
      ?_ ⟨oblique ξ₀ η₀, by simp, by simp; linarith⟩ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp only [obliqueForm_oblique] <;> linarith
    · rintro _ ⟨r, rfl⟩; fin_cases r <;>
        simp only [T₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          arithmeticTriangle_points_zero, arithmeticTriangle_points_one,
          arithmeticTriangle_points_two, obliqueForm_oblique] <;>
        linarith [hk₁U]
  have hd_par2 : Disjoint (interior (parallelogram60 ξ₀ η₀ ((k₂ : ℝ) * U) ((k₁ : ℝ) * V)))
      (interior T₂.closedInterior) := by
    rw [parallelogram60_def, ← T₂.convexHull_eq_closedInterior]
    refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 0 1) (η₀ + (k₁ : ℝ) * V)
      ?_ ⟨oblique ξ₀ η₀, by simp, by simp; linarith⟩ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp only [obliqueForm_oblique] <;> linarith
    · rintro _ ⟨r, rfl⟩; fin_cases r <;>
        simp only [T₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          arithmeticTriangle_points_zero, arithmeticTriangle_points_one,
          arithmeticTriangle_points_two, obliqueForm_oblique] <;>
        linarith [hk₂V]
  rw [← hN_eq]
  exact tilesInto_of_ternary_partition hconv_T T.isClosed_closedInterior
    T.isCompact_closedInterior.isBounded
    (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) hN_pos
    hpar_sub hT₁_sub hT₂_sub hd_par1 hd_par2 hT₁₂_disj hpar ht₁ ht₂
    (by
      rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
        (hasSidesAndAngles_arithmeticTriangle R ξ₀ η₀ hk).2, hN_eq]
      push_cast; ring)

/-- **Theorem 7 (`\label{thm:arithmetic}`, `main.tex:376–378`, proof `main.tex:379–383`)**:
For any tile $R = (a, b, c)$ with $a < b$ and all integers $m > bc - c - b$, combining
Proposition 6 and Proposition 2 (`\label{prop:frobenius-2}`, `main.tex:175–178`) tiles the
$(2\alpha, 2\beta, \alpha+\beta)$ triangle `arithmeticTriangle R ξ₀ η₀ m` into
$(b+2a)(a+2b)m^2$ copies of $(a, b, c)$. -/
theorem tilesInto_arithmeticTriangle_of_gt (R : TileSetup) (hab : R.a < R.b) {m : ℕ}
    (hm : (R.b : ℤ) * R.c - R.b - R.c < (m : ℤ)) (ξ₀ η₀ : ℝ) :
    have hm_pos : 0 < m := by
      have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
      have : (2 : ℤ) ≤ R.c := by have := R.two_le_a; have := R.law_of_cosines; nlinarith
      have : (0 : ℤ) ≤ (R.b : ℤ) * R.c - R.b - R.c := by nlinarith
      omega
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ (m : ℝ) (Nat.cast_pos.mpr hm_pos)).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2) R.a R.b R.c := by
  have hm_pos : 0 < m := by
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
    have : (2 : ℤ) ≤ R.c := by have := R.two_le_a; have := R.law_of_cosines; nlinarith
    have : (0 : ℤ) ≤ (R.b : ℤ) * R.c - R.b - R.c := by nlinarith
    omega
  obtain ⟨u, v, huv⟩ := exists_nat_comb_of_frobenius R.hb R.hc R.coprime_bc hm
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · rw [zero_mul, zero_add] at huv
    have hv_pos : 0 < v := by
      by_contra hv0; rw [Nat.eq_zero_of_not_pos hv0, zero_mul] at huv; omega
    subst huv
    have h := tilesInto_arithmeticTriangle_mul_c R hv_pos ξ₀ η₀
    have hN : (R.b + 2 * R.a) * (R.a + 2 * R.b) * v ^ 2 * R.c ^ 2 =
        (R.b + 2 * R.a) * (R.a + 2 * R.b) * (v * R.c) ^ 2 := by ring
    rwa [hN] at h
  · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · rw [zero_mul, add_zero] at huv; subst huv
      have h := tilesInto_arithmeticTriangle_mul_b R hab hu_pos ξ₀ η₀
      have hN : (R.b + 2 * R.a) * (R.a + 2 * R.b) * u ^ 2 * R.b ^ 2 =
          (R.b + 2 * R.a) * (R.a + 2 * R.b) * (u * R.b) ^ 2 := by ring
      rwa [hN] at h
    · subst huv
      have hk₁ : 0 < u * R.b := Nat.mul_pos hu_pos R.hb
      have hk₂ : 0 < v * R.c := Nat.mul_pos hv_pos R.hc
      have h₁ := tilesInto_arithmeticTriangle_mul_b R hab hu_pos 0 0
      have hN₁ : (R.b + 2 * R.a) * (R.a + 2 * R.b) * u ^ 2 * R.b ^ 2 =
          (R.b + 2 * R.a) * (R.a + 2 * R.b) * (u * R.b) ^ 2 := by ring
      rw [hN₁] at h₁
      have h₂ := tilesInto_arithmeticTriangle_mul_c R hv_pos 0 0
      have hN₂ : (R.b + 2 * R.a) * (R.a + 2 * R.b) * v ^ 2 * R.c ^ 2 =
          (R.b + 2 * R.a) * (R.a + 2 * R.b) * (v * R.c) ^ 2 := by ring
      rw [hN₂] at h₂
      exact tilesInto_arithmeticTriangle_add R hk₁ hk₂ ξ₀ η₀ h₁ h₂

/-- Symmetric counterpart of **Theorem 7 (`\label{thm:arithmetic}`, `main.tex:376–378`)** when
$b < a$: for all integers $m > ac - a - c$, combining `tilesInto_arithmeticTriangle_mul_a`,
`tilesInto_arithmeticTriangle_mul_c`, and Proposition 2 (`\label{prop:frobenius-2}`,
`main.tex:175–178`) tiles `arithmeticTriangle R ξ₀ η₀ m` into $(b+2a)(a+2b)m^2$ copies of
$(a, b, c)$. -/
theorem tilesInto_arithmeticTriangle_of_gt_a (R : TileSetup) (hba : R.b < R.a) {m : ℕ}
    (hm : (R.a : ℤ) * R.c - R.a - R.c < (m : ℤ)) (ξ₀ η₀ : ℝ) :
    have hm_pos : 0 < m := by
      have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
      have : (2 : ℤ) ≤ R.c := by have := R.two_le_b; have := R.law_of_cosines; nlinarith
      have : (0 : ℤ) ≤ (R.a : ℤ) * R.c - R.a - R.c := by nlinarith
      omega
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ (m : ℝ) (Nat.cast_pos.mpr hm_pos)).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2) R.a R.b R.c := by
  have hm_pos : 0 < m := by
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
    have : (2 : ℤ) ≤ R.c := by have := R.two_le_b; have := R.law_of_cosines; nlinarith
    have : (0 : ℤ) ≤ (R.a : ℤ) * R.c - R.a - R.c := by nlinarith
    omega
  obtain ⟨u, v, huv⟩ := exists_nat_comb_of_frobenius R.ha R.hc R.coprime_ac hm
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · rw [zero_mul, zero_add] at huv
    have hv_pos : 0 < v := by
      by_contra hv0; rw [Nat.eq_zero_of_not_pos hv0, zero_mul] at huv; omega
    subst huv
    have h := tilesInto_arithmeticTriangle_mul_c R hv_pos ξ₀ η₀
    have hN : (R.b + 2 * R.a) * (R.a + 2 * R.b) * v ^ 2 * R.c ^ 2 =
        (R.b + 2 * R.a) * (R.a + 2 * R.b) * (v * R.c) ^ 2 := by ring
    rwa [hN] at h
  · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · rw [zero_mul, add_zero] at huv; subst huv
      have h := tilesInto_arithmeticTriangle_mul_a R hba hu_pos ξ₀ η₀
      have hN : (R.b + 2 * R.a) * (R.a + 2 * R.b) * u ^ 2 * R.a ^ 2 =
          (R.b + 2 * R.a) * (R.a + 2 * R.b) * (u * R.a) ^ 2 := by ring
      rwa [hN] at h
    · subst huv
      have hk₁ : 0 < u * R.a := Nat.mul_pos hu_pos R.ha
      have hk₂ : 0 < v * R.c := Nat.mul_pos hv_pos R.hc
      have h₁ := tilesInto_arithmeticTriangle_mul_a R hba hu_pos 0 0
      have hN₁ : (R.b + 2 * R.a) * (R.a + 2 * R.b) * u ^ 2 * R.a ^ 2 =
          (R.b + 2 * R.a) * (R.a + 2 * R.b) * (u * R.a) ^ 2 := by ring
      rw [hN₁] at h₁
      have h₂ := tilesInto_arithmeticTriangle_mul_c R hv_pos 0 0
      have hN₂ : (R.b + 2 * R.a) * (R.a + 2 * R.b) * v ^ 2 * R.c ^ 2 =
          (R.b + 2 * R.a) * (R.a + 2 * R.b) * (v * R.c) ^ 2 := by ring
      rw [hN₂] at h₂
      exact tilesInto_arithmeticTriangle_add R hk₁ hk₂ ξ₀ η₀ h₁ h₂

/-- Ordering-free form of **Theorem 7 (`\label{thm:arithmetic}`, `main.tex:376–378`)**:
for any tile $R = (a, b, c)$ (with no ordering assumption on $a$ and $b$) and every integer
$m > \max(a, b) c - \max(a, b) - c$, `arithmeticTriangle R ξ₀ η₀ m` tiles into
$(b+2a)(a+2b)m^2$ copies of $(a, b, c)$. -/
theorem tilesInto_arithmeticTriangle_of_gt_max (R : TileSetup) {m : ℕ}
    (hm : ((max R.a R.b : ℕ) : ℤ) * R.c - (max R.a R.b : ℕ) - R.c < (m : ℤ)) (ξ₀ η₀ : ℝ) :
    have hm_pos : 0 < m := by
      have : (2 : ℤ) ≤ (max R.a R.b : ℕ) := by
        exact_mod_cast le_trans R.two_le_a (le_max_left R.a R.b)
      have : (2 : ℤ) ≤ R.c := by have := R.two_le_a; have := R.law_of_cosines; nlinarith
      have : (0 : ℤ) ≤ ((max R.a R.b : ℕ) : ℤ) * R.c - (max R.a R.b : ℕ) - R.c := by nlinarith
      omega
    TilesInto
      (arithmeticTriangle R ξ₀ η₀ (m : ℝ) (Nat.cast_pos.mpr hm_pos)).closedInterior
      ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2) R.a R.b R.c := by
  rcases lt_trichotomy R.a R.b with hab | heq | hba
  · have hmax : max R.a R.b = R.b := max_eq_right hab.le
    have hm' := hm
    rw [hmax] at hm'
    exact tilesInto_arithmeticTriangle_of_gt R hab hm' ξ₀ η₀
  · exact (R.a_ne_b heq).elim
  · have hmax : max R.a R.b = R.a := max_eq_left hba.le
    have hm' := hm
    rw [hmax] at hm'
    exact tilesInto_arithmeticTriangle_of_gt_a R hba hm' ξ₀ η₀


end Papers.arxiv_2512_22696
