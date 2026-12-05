module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles With $2\pi/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 Yan X Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22696.ArithmeticThm

/-!
# `Papers.arxiv_2512_22696.Constructions`: Sections 5 & 6 — Constructions, Table 1, Conjectures

This module formalizes Sections 5 and 6 (`main.tex:410–608`) and records the external Theorem 1
statement (`main.tex:98–107`) of Yan X Zhang, *Tiling Triangles With $2\pi/3$ Angles*
(`arXiv:2512.22696v4`):

1. **Proposition 8 (`\label{prop:isosceles}`, `main.tex:422–443`, Figure 9)**:
   - `tilesInto_isosceles_alpha` and `tilesInto_isosceles_beta`: if $mab$ is equiconstructible by
     $(a, b, c)$, then $(mbc, mbc, mb(a+2b))$ (angles $(\alpha, \alpha, \pi - 2\alpha)$) tiles into
     $m^2 b(a+2b)$ copies of $(a, b, c)$, and $(mac, mac, ma(b+2a))$ (angles
     $(\beta, \beta, \pi - 2\beta)$) tiles into $m^2 a(b+2a)$ copies of $(a, b, c)$.
2. **Proposition 9 (`\label{prop:arithmetic-2-construction}`, `main.tex:450–469`, Figure 10)**:
   - `tilesInto_arithmetic2_alpha` and `tilesInto_arithmetic2_beta`: if $mab$ is equiconstructible
     by $(a, b, c)$, then $(mab, mbc, mb(a+b))$ (angles $(\alpha, \alpha+\beta, \alpha+2\beta)$)
     tiles into $m^2 b(a+b)$ copies of $(a, b, c)$, and $(mab, mac, ma(a+b))$ (angles
     $(\beta, \alpha+\beta, \beta+2\alpha)$) tiles into $m^2 a(a+b)$ copies of $(a, b, c)$.
3. **Proposition 10 (`\label{prop:odd-construction}`, `main.tex:474–525`, Figure 11)**:
   - `tilesInto_odd_alpha` and `tilesInto_odd_beta`: if $mab$ is equiconstructible by $(a, b, c)$,
     then $(mac, (b+2a)mb, (a+b)cm)$ (angles $(\alpha, 2\beta, 2\alpha+\beta)$) tiles into
     $m^2(b+2a)(a+b)$ copies of $(a, b, c)$, and $(mbc, (a+2b)ma, (a+b)cm)$ (angles
     $(\beta, 2\alpha, \alpha+2\beta)$) tiles into $m^2(a+2b)(a+b)$ copies of $(a, b, c)$.
4. **Proposition 11 (`\label{prop:triple-angle-construction}`, `main.tex:527–546`, Figure 12)**:
   - `tilesInto_tripleAngle_alpha` and `tilesInto_tripleAngle_beta`: if the
     $((a+2b)am, (b+2a)bm, c^2 m)$ triangle tiles into $(a, b, c)$, then
     $(c^2 m, (a+2b)mc, 3(a+b)mb)$ (angles $(\alpha, 2\alpha, 3\beta)$, where
     $3\beta = \pi - 3\alpha$ by `TileSetup.pi_sub_three_alpha_eq_three_beta`) tiles into
     $3 m^2 (a+2b)(a+b)$ copies of $(a, b, c)$, and $(c^2 m, (b+2a)mc, 3(a+b)ma)$ (angles
     $(\beta, 2\beta, 3\alpha)$, where $3\alpha = \pi - 3\beta$) tiles into
     $3 m^2 (2a+b)(a+b)$ copies of $(a, b, c)$.
5. **Table 1 (`\label{tab:incommensurable-constructions}`, `main.tex:554–589`)**:
   - Concrete verification of all 11 rows (`table1_row1` through `table1_row11`), witnessing every
     family and every smallest tile count ($1215, 2673, 5265, 3240, 1944, 7128, 8424, 3575, 7800,
     6600$ for $(3, 5, 7)$ and $1440$ for $(5, 8, 7)$).
6. **Section 6 Conjecture & External Theorem 1 (`main.tex:603–606`, `main.tex:98–107`)**:
   - `IdealTrapezoidIffConjecture` (**Conjecture 5**) and
     `RationalityOfIncommensurableTilingsHypothesis` (statement of external **Theorem 1**,
     `\cite[Theorem 1.2]{rationality}`, `arXiv:2604.01314`).
-/

public section

namespace Papers.arxiv_2512_22696

open MeasureTheory EuclideanGeometry Affine

/-! ### Section 1: Trigonometric & Geometric Helpers for Sections 5–6 -/

private theorem TileSetup.alpha_swap (R : TileSetup) : R.swap.alpha = R.beta := by
  have hcos : Real.cos R.swap.alpha = Real.cos R.beta := by
    rw [R.swap.cos_alpha, R.cos_beta]
    simp only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c]
  exact Real.injOn_cos
    ⟨R.swap.alpha_pos.le, by linarith [R.swap.alpha_lt_pi_div_three, Real.pi_pos]⟩
    ⟨R.beta_pos.le, by linarith [R.beta_lt_pi_div_three, Real.pi_pos]⟩ hcos

private theorem TileSetup.beta_swap (R : TileSetup) : R.swap.beta = R.alpha := by
  have hcos : Real.cos R.swap.beta = Real.cos R.alpha := by
    rw [R.swap.cos_beta, R.cos_alpha]
    simp only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c]
  exact Real.injOn_cos ⟨R.swap.beta_pos.le, by linarith [R.swap.beta_lt_pi_div_three, Real.pi_pos]⟩
    ⟨R.alpha_pos.le, by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]⟩ hcos

private theorem TileSetup.cos_pi_sub_two_alpha (R : TileSetup) :
    Real.cos (Real.pi - 2 * R.alpha) =
      ((R.a : ℝ) ^ 2 - 2 * R.a * R.b - 2 * (R.b : ℝ) ^ 2) / (2 * (R.c : ℝ) ^ 2) := by
  rw [Real.cos_pi_sub, R.cos_two_alpha]; ring

private theorem TileSetup.cos_alpha_add_two_beta (R : TileSetup) :
    Real.cos (R.alpha + 2 * R.beta) = ((R.a : ℝ) - R.b) / (2 * (R.c : ℝ)) := by
  have heq : R.alpha + 2 * R.beta = Real.pi / 3 + R.beta := by linarith [R.alpha_add_beta]
  rw [heq, Real.cos_add, Real.cos_pi_div_three, Real.sin_pi_div_three, R.cos_beta, R.sin_beta]
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hmul : Real.sqrt 3 / 2 * (Real.sqrt 3 * (R.b : ℝ) / (2 * R.c)) =
      (Real.sqrt 3 * Real.sqrt 3) * (R.b : ℝ) / (4 * R.c) := by ring
  rw [hmul, hsqrt]; ring

private theorem TileSetup.cos_pi_sub_three_alpha (R : TileSetup) :
    Real.cos (Real.pi - 3 * R.alpha) =
      (2 * (R.a : ℝ) ^ 3 + 3 * (R.a : ℝ) ^ 2 * R.b - 3 * R.a * (R.b : ℝ) ^ 2 -
        2 * (R.b : ℝ) ^ 3) / (2 * (R.c : ℝ) ^ 3) := by
  have hc : (R.c : ℝ) ≠ 0 := R.c_pos_real.ne'
  rw [Real.cos_pi_sub, show 3 * R.alpha = 2 * R.alpha + R.alpha by ring,
    Real.cos_add, R.cos_two_alpha, R.cos_alpha, Real.sin_two_mul, R.sin_alpha, R.cos_alpha]
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  rw [hsqrt]
  ring

private lemma IsEquiconstructibleWith.swap_ab {X : ℝ} {N : ℕ} {a b c : ℝ}
    (h : IsEquiconstructibleWith X N a b c) : IsEquiconstructibleWith X N b a c := by
  rcases (isEquiconstructibleWith_iff ..).mp h with ⟨hX, htile⟩
  exact (isEquiconstructibleWith_iff ..).mpr ⟨hX, htile.swap_ab⟩

private lemma IsEquiconstructible.swap_ab {X a b c : ℝ}
    (h : IsEquiconstructible X a b c) : IsEquiconstructible X b a c := by
  rcases (isEquiconstructible_iff ..).mp h with ⟨N, hN⟩
  exact (isEquiconstructible_iff ..).mpr ⟨N, hN.swap_ab⟩

private lemma isEquiconstructible_swap (R : TileSetup) {m : ℕ}
    (heq : IsEquiconstructible ((m * (R.a * R.b) : ℕ) : ℝ) R.a R.b R.c) :
    IsEquiconstructible ((m * (R.swap.a * R.swap.b) : ℕ) : ℝ)
      R.swap.a R.swap.b R.swap.c := by
  have h1 : m * (R.swap.a * R.swap.b) = m * (R.a * R.b) := by
    simp only [TileSetup.swap_a, TileSetup.swap_b]; ring
  rw [h1]
  simpa only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] using heq.swap_ab

private lemma tilesInto_equilateral_of_isEquiconstructible (R : TileSetup) {m : ℕ}
    (heq : IsEquiconstructible ((m * (R.a * R.b) : ℕ) : ℝ) R.a R.b R.c)
    {X : ℝ} (hX : 0 < X) (hX_eq : ((m * (R.a * R.b) : ℕ) : ℝ) = X) :
    TilesInto (equilateralTriangle 0 0 X hX).closedInterior
      (m ^ 2 * (R.a * R.b)) R.a R.b R.c := by
  rcases (isEquiconstructible_iff ..).mp heq with ⟨N, hN⟩
  have hsq : (((m * (R.a * R.b) : ℕ) : ℝ)) ^ 2 = (N : ℝ) * ((R.a : ℝ) * R.b) :=
    hN.sq_eq_mul_ab R
  have hsq_nat : (m * (R.a * R.b)) ^ 2 = N * (R.a * R.b) := by exact_mod_cast hsq
  have hN_eq : N = m ^ 2 * (R.a * R.b) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos R.ha R.hb)
    calc N * (R.a * R.b) = (m * (R.a * R.b)) ^ 2 := hsq_nat.symm
      _ = m ^ 2 * (R.a * R.b) * (R.a * R.b) := by ring
  subst hN_eq
  rcases (isEquiconstructibleWith_iff ..).mp hN with ⟨hpos, ht⟩
  rw [← equilateralTriangle_congr (hX₁ := hpos) (hX₂ := hX) hX_eq]
  exact ht

private lemma tilesInto_arithmeticTriangle_count_eq (R : TileSetup) {m N : ℕ} (hm : 0 < m)
    (ht : TilesInto (arithmeticTriangle R 0 0 (m : ℝ) (Nat.cast_pos.mpr hm)).closedInterior
      N R.a R.b R.c) :
    N = (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 := by
  have hvol := ht.measureReal_eq_of_two_pi_div_three
    R.a_pos_real R.b_pos_real R.law_of_cosines_real
  rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
    (hasSidesAndAngles_arithmeticTriangle R 0 0 (Nat.cast_pos.mpr hm)).2] at hvol
  have hpos : (0 : ℝ) < Real.sqrt 3 / 4 * ((R.a : ℝ) * R.b) := by
    have := R.a_pos_real; have := R.b_pos_real; positivity
  have hN_real : (N : ℝ) = ((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 : ℕ) := by
    apply mul_right_cancel₀ hpos.ne'
    push_cast
    linarith [hvol]
  exact_mod_cast hN_real

private lemma HasSideLengths.swap_bc {t : Affine.Triangle ℝ Plane} {a b c : ℝ}
    (h : HasSideLengths t a c b) : HasSideLengths t a b c := by
  rcases hasSideLengths_iff.mp h with ⟨σ, h12, h20, h01⟩
  refine hasSideLengths_iff.mpr ⟨(Equiv.swap 1 2).trans σ, ?_, ?_, ?_⟩
  · simpa [Equiv.trans_apply, dist_comm] using h12
  · change dist (t.points (σ 1)) (t.points (σ 0)) = b
    rwa [dist_comm]
  · change dist (t.points (σ 0)) (t.points (σ 2)) = c
    rwa [dist_comm]

private lemma closedInterior_equilateralTriangle_subset_of_mem
    {ξ₀ η₀ X : ℝ} (hX : 0 < X) {s : Set Plane} (hs : Convex ℝ s)
    (h0 : oblique ξ₀ η₀ ∈ s) (h1 : oblique (ξ₀ + X) η₀ ∈ s) (h2 : oblique ξ₀ (η₀ + X) ∈ s) :
    (equilateralTriangle ξ₀ η₀ X hX).closedInterior ⊆ s := by
  rw [← (equilateralTriangle ξ₀ η₀ X hX).convexHull_eq_closedInterior]
  refine convexHull_min ?_ hs; rintro _ ⟨r, rfl⟩
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    equilateralTriangle_points_zero, equilateralTriangle_points_one,
    equilateralTriangle_points_two]
  exacts [h0, h1, h2]

private lemma disjoint_interior_obliqueTriangle_equilateralTriangle_of_le
    {ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ} (hdet : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0)
    {ξe ηe X : ℝ} (hX : 0 < X) (a b c : ℝ)
    (h0 : a * ξ₀ + b * η₀ ≤ c) (h1 : a * ξ₁ + b * η₁ ≤ c) (h2 : a * ξ₂ + b * η₂ ≤ c)
    (hstrict : a * ξ₀ + b * η₀ < c ∨ a * ξ₁ + b * η₁ < c ∨ a * ξ₂ + b * η₂ < c)
    (he0 : c ≤ a * ξe + b * ηe) (he1 : c ≤ a * (ξe + X) + b * ηe)
    (he2 : c ≤ a * ξe + b * (ηe + X)) :
    Disjoint (interior (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet).closedInterior)
      (interior (equilateralTriangle ξe ηe X hX).closedInterior) := by
  refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
    (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet) (equilateralTriangle ξe ηe X hX)
    (obliqueForm a b) c (fun r ↦ ?_) ?_ (fun r ↦ ?_)
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueTriangle_points_two,
      obliqueForm_oblique]; exacts [h0, h1, h2]
  · rcases hstrict with hlt | hlt | hlt
    · exact ⟨0, by simpa only [obliqueTriangle_points_zero, obliqueForm_oblique] using hlt⟩
    · exact ⟨1, by simpa only [obliqueTriangle_points_one, obliqueForm_oblique] using hlt⟩
    · exact ⟨2, by simpa only [obliqueTriangle_points_two, obliqueForm_oblique] using hlt⟩
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      equilateralTriangle_points_zero, equilateralTriangle_points_one,
      equilateralTriangle_points_two, obliqueForm_oblique]; exacts [he0, he1, he2]

private lemma disjoint_interior_equilateralTriangle_obliqueTriangle_of_le
    {ξe ηe X : ℝ} (hX : 0 < X)
    {ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ} (hdet : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0)
    (a b c : ℝ)
    (he0 : a * ξe + b * ηe ≤ c) (he1 : a * (ξe + X) + b * ηe ≤ c)
    (he2 : a * ξe + b * (ηe + X) ≤ c)
    (hstrict : a * ξe + b * ηe < c ∨ a * (ξe + X) + b * ηe < c ∨ a * ξe + b * (ηe + X) < c)
    (h0 : c ≤ a * ξ₀ + b * η₀) (h1 : c ≤ a * ξ₁ + b * η₁) (h2 : c ≤ a * ξ₂ + b * η₂) :
    Disjoint (interior (equilateralTriangle ξe ηe X hX).closedInterior)
      (interior (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet).closedInterior) := by
  refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
    (equilateralTriangle ξe ηe X hX) (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet)
    (obliqueForm a b) c (fun r ↦ ?_) ?_ (fun r ↦ ?_)
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      equilateralTriangle_points_zero, equilateralTriangle_points_one,
      equilateralTriangle_points_two, obliqueForm_oblique]; exacts [he0, he1, he2]
  · rcases hstrict with hlt | hlt | hlt
    · exact ⟨0, by simpa only [equilateralTriangle_points_zero, obliqueForm_oblique] using hlt⟩
    · exact ⟨1, by simpa only [equilateralTriangle_points_one, obliqueForm_oblique] using hlt⟩
    · exact ⟨2, by simpa only [equilateralTriangle_points_two, obliqueForm_oblique] using hlt⟩
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueTriangle_points_two,
      obliqueForm_oblique]; exacts [h0, h1, h2]

/-! ### Section 2: Proposition 8 (`\label{prop:isosceles}`, `main.tex:422–443`, Figure 9) -/

/-- **Proposition 8, Part 1 (`\label{prop:isosceles}`, `main.tex:425`, Figure 9)**:
If $m a b$ is equiconstructible by $(a, b, c)$, then there exists an isosceles triangle $T$ in
`Plane` with side lengths $(m b c, m b c, m b (a + 2b))$ and angles
$(\alpha, \alpha, \pi - 2\alpha)$ that tiles into $m^2 b (a + 2b)$ copies of $(a, b, c)$. -/
theorem tilesInto_isosceles_alpha (R : TileSetup) {m : ℕ} (hm : 0 < m)
    (heq : IsEquiconstructible ((m * (R.a * R.b) : ℕ) : ℝ) R.a R.b R.c) :
    ∃ T : Affine.Triangle ℝ Plane,
      HasSidesAndAngles T
          ((m : ℝ) * R.b * R.c) ((m : ℝ) * R.b * R.c) ((m : ℝ) * R.b * ((R.a : ℝ) + 2 * R.b))
          R.alpha R.alpha (Real.pi - 2 * R.alpha) ∧
        TilesInto T.closedInterior (m ^ 2 * R.b * (R.a + 2 * R.b)) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let X : ℝ := (m : ℝ) * R.a * R.b
  let Y : ℝ := (m : ℝ) * (R.b : ℝ) ^ 2
  have hX_pos : 0 < X := by positivity
  have hY_pos : 0 < Y := by positivity
  have hdet_T : (X + Y - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) ≠ 0 := by
    have : (X + Y - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) = (X + 2 * Y) * X := by ring
    rw [this]; positivity
  have hdet_L : (0 - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) ≠ 0 := by
    have : (0 - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) = Y * X := by ring
    rw [this]; positivity
  have hdet_R : (X + Y - X) * (X - 0) - (0 - 0) * (0 - X) ≠ 0 := by
    have : (X + Y - X) * (X - 0) - (0 - 0) * (0 - X) = Y * X := by ring
    rw [this]; positivity
  let T := obliqueTriangle (-Y) 0 (X + Y) 0 0 X hdet_T
  let tL := obliqueTriangle (-Y) 0 0 0 0 X hdet_L
  let tR := obliqueTriangle X 0 (X + Y) 0 0 X hdet_R
  let tM := equilateralTriangle 0 0 X hX_pos
  have hT_01 : dist (T.points 0) (T.points 1) = (m : ℝ) * R.b * ((R.a : ℝ) + 2 * R.b) := by
    simp only [T, obliqueTriangle_points_zero, obliqueTriangle_points_one]
    exact dist_oblique_eq_of_sq (by positivity) (by dsimp [X, Y]; ring)
  have hT_12 : dist (T.points 1) (T.points 2) = (m : ℝ) * R.b * R.c := by
    simp only [T, obliqueTriangle_points_one, obliqueTriangle_points_two]
    exact dist_oblique_eq_of_sq (by positivity)
      (by dsimp [X, Y]; simp only [mul_pow, hlaw]; ring)
  have hT_20 : dist (T.points 2) (T.points 0) = (m : ℝ) * R.b * R.c := by
    simp only [T, obliqueTriangle_points_two, obliqueTriangle_points_zero]
    exact dist_oblique_eq_of_sq (by positivity)
      (by dsimp [X, Y]; simp only [mul_pow, hlaw]; ring)
  have hT_10 : dist (T.points 1) (T.points 0) = (m : ℝ) * R.b * ((R.a : ℝ) + 2 * R.b) := by
    rw [dist_comm, hT_01]
  have hT_21 : dist (T.points 2) (T.points 1) = (m : ℝ) * R.b * R.c := by rw [dist_comm, hT_12]
  have hT_02 : dist (T.points 0) (T.points 2) = (m : ℝ) * R.b * R.c := by rw [dist_comm, hT_20]
  have hα0 : 0 ≤ R.alpha := R.alpha_pos.le
  have hαπ : R.alpha ≤ Real.pi := by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]
  have hγ0 : 0 ≤ Real.pi - 2 * R.alpha := by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]
  have hγπ : Real.pi - 2 * R.alpha ≤ Real.pi := by linarith [R.alpha_pos]
  have hang0 : ∠ (T.points 1) (T.points 0) (T.points 2) = R.alpha := by
    refine angle_eq_of_dist_sq hT_10 hT_20 hT_12 (by positivity) (by positivity) hα0 hαπ ?_
    rw [R.cos_alpha]; field_simp; rw [hlaw]; ring
  have hang1 : ∠ (T.points 2) (T.points 1) (T.points 0) = R.alpha := by
    refine angle_eq_of_dist_sq hT_21 hT_01 hT_20 (by positivity) (by positivity) hα0 hαπ ?_
    rw [R.cos_alpha]; field_simp; rw [hlaw]; ring
  have hang2 : ∠ (T.points 0) (T.points 2) (T.points 1) = Real.pi - 2 * R.alpha := by
    refine angle_eq_of_dist_sq hT_02 hT_12 hT_01 (by positivity) (by positivity) hγ0 hγπ ?_
    rw [R.cos_pi_sub_two_alpha]; field_simp; rw [hlaw]; ring
  have hT_sa : HasSidesAndAngles T ((m : ℝ) * R.b * R.c) ((m : ℝ) * R.b * R.c)
      ((m : ℝ) * R.b * ((R.a : ℝ) + 2 * R.b)) R.alpha R.alpha (Real.pi - 2 * R.alpha) :=
    hasSidesAndAngles_iff.mpr ⟨1, hT_12, hT_20, hT_01, hang0, hang1, hang2⟩
  let k : ℕ := m * R.b
  have hk_pos : 0 < k := Nat.mul_pos hm R.hb
  have htL_side : HasSideLengths tL (k * R.a) (k * R.b) (k * R.c) := by
    refine HasSideLengths.swap_bc (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [tL, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k, X]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k, X, Y]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k, Y]; push_cast; ring)
  have htR_side : HasSideLengths tR (k * R.a) (k * R.b) (k * R.c) := by
    refine HasSideLengths.perm_cab (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [tR, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k, X, Y]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k, X]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k, Y]; push_cast; ring)
  have htile_L := tilesInto_scaled_triangle tL hk_pos htL_side
  have htile_R := tilesInto_scaled_triangle tR hk_pos htR_side
  have htile_M : TilesInto tM.closedInterior (m ^ 2 * (R.a * R.b)) R.a R.b R.c :=
    tilesInto_equilateral_of_isEquiconstructible R heq hX_pos (by dsimp [X]; push_cast; ring)
  have hconv_T : Convex ℝ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  have hB_mem : oblique (-Y) 0 ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, obliqueTriangle_points_zero ..⟩
  have hA_mem : oblique (X + Y) 0 ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨1, obliqueTriangle_points_one ..⟩
  have hC_mem : oblique 0 X ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨2, obliqueTriangle_points_two ..⟩
  have hD_mem : oblique 0 0 ∈ T.closedInterior := by
    have hden : X + 2 * Y ≠ 0 := by positivity
    have hcomb : ((X + Y) / (X + 2 * Y)) • oblique (-Y) 0 +
        (Y / (X + 2 * Y)) • oblique (X + Y) 0 = oblique 0 0 := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1
      · field_simp; ring
      · ring
    rw [← hcomb]; exact hconv_T hB_mem hA_mem (by positivity) (by positivity) (by field_simp; ring)
  have hE_mem : oblique X 0 ∈ T.closedInterior := by
    have hden : X + 2 * Y ≠ 0 := by positivity
    have hcomb : (Y / (X + 2 * Y)) • oblique (-Y) 0 +
        ((X + Y) / (X + 2 * Y)) • oblique (X + Y) 0 = oblique X 0 := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1
      · field_simp; ring
      · ring
    rw [← hcomb]; exact hconv_T hB_mem hA_mem (by positivity) (by positivity) (by field_simp; ring)
  have hN_eq : k ^ 2 + m ^ 2 * (R.a * R.b) + k ^ 2 = m ^ 2 * R.b * (R.a + 2 * R.b) := by
    dsimp [k]; ring
  have hT_vol : volume.real T.closedInterior =
      ((k ^ 2 + m ^ 2 * (R.a * R.b) + k ^ 2 : ℕ) : ℝ) * (Real.sqrt 3 / 4 * ((R.a : ℝ) * R.b)) := by
    rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      volume_obliqueTriangle]
    have hdet_pos : 0 < (X + Y - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) := by
      have : (X + Y - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) = (X + 2 * Y) * X := by ring
      rw [this]; positivity
    rw [abs_of_pos hdet_pos, hN_eq]; dsimp [X, Y]; push_cast; ring
  have htM_sub : tM.closedInterior ⊆ T.closedInterior :=
    closedInterior_equilateralTriangle_subset_of_mem hX_pos hconv_T hD_mem
      (by simpa only [zero_add] using hE_mem) (by simpa only [zero_add] using hC_mem)
  have hdisj_LM : Disjoint (interior tL.closedInterior) (interior tM.closedInterior) :=
    disjoint_interior_obliqueTriangle_equilateralTriangle_of_le hdet_L hX_pos 1 0 0
      (by linarith only [hY_pos]) (by linarith only) (by linarith only)
      (Or.inl (by linarith only [hY_pos]))
      (by linarith only) (by linarith only [hX_pos]) (by linarith only)
  have hdisj_LR : Disjoint (interior tL.closedInterior) (interior tR.closedInterior) :=
    disjoint_interior_obliqueTriangle_of_le hdet_L hdet_R 1 0 0
      (by linarith only [hY_pos]) (by linarith only) (by linarith only)
      (Or.inl (by linarith only [hY_pos]))
      (by linarith only [hX_pos]) (by linarith only [hX_pos, hY_pos]) (by linarith only)
  have hdisj_MR : Disjoint (interior tM.closedInterior) (interior tR.closedInterior) :=
    disjoint_interior_equilateralTriangle_obliqueTriangle_of_le hX_pos hdet_R 1 1 X
      (by linarith only [hX_pos]) (by linarith only) (by linarith only)
      (Or.inl (by linarith only [hX_pos]))
      (by linarith only) (by linarith only [hY_pos]) (by linarith only)
  refine ⟨T, hT_sa, ?_⟩
  rw [← hN_eq]
  exact tilesInto_of_ternary_partition hconv_T T.isClosed_closedInterior
    T.isCompact_closedInterior.isBounded
    (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) (by positivity)
    (closedInterior_obliqueTriangle_subset_of_mem hdet_L hconv_T hB_mem hD_mem hC_mem)
    htM_sub (closedInterior_obliqueTriangle_subset_of_mem hdet_R hconv_T hE_mem hA_mem hC_mem)
    hdisj_LM hdisj_LR hdisj_MR htile_L htile_M htile_R hT_vol

/-- **Proposition 8, Part 2 (`\label{prop:isosceles}`, `main.tex:426`, Figure 9)**:
If $m a b$ is equiconstructible by $(a, b, c)$, then there exists an isosceles triangle $T$ in
`Plane` with side lengths $(m a c, m a c, m a (b + 2a))$ and angles
$(\beta, \beta, \pi - 2\beta)$ that tiles into $m^2 a (b + 2a)$ copies of $(a, b, c)$. -/
theorem tilesInto_isosceles_beta (R : TileSetup) {m : ℕ} (hm : 0 < m)
    (heq : IsEquiconstructible ((m * (R.a * R.b) : ℕ) : ℝ) R.a R.b R.c) :
    ∃ T : Affine.Triangle ℝ Plane,
      HasSidesAndAngles T
          ((m : ℝ) * R.a * R.c) ((m : ℝ) * R.a * R.c) ((m : ℝ) * R.a * ((R.b : ℝ) + 2 * R.a))
          R.beta R.beta (Real.pi - 2 * R.beta) ∧
        TilesInto T.closedInterior (m ^ 2 * R.a * (R.b + 2 * R.a)) R.a R.b R.c := by
  have heq' := isEquiconstructible_swap R heq
  obtain ⟨T, hT_sa, hT_tile⟩ := tilesInto_isosceles_alpha R.swap hm heq'
  rw [R.alpha_swap] at hT_sa
  simp only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] at hT_sa hT_tile
  exact ⟨T, hT_sa, hT_tile.swap_ab⟩

/-! ### Section 3: Proposition 9 (`\label{prop:arithmetic-2-construction}`, `main.tex:450–469`) -/

/-- **Proposition 9, Part 1 (`\label{prop:arithmetic-2-construction}`, `main.tex:453`, Figure 10)**:
If $m a b$ is equiconstructible by $(a, b, c)$, then there exists a triangle $T$ in `Plane` with
side lengths $(m a b, m b c, m b (a + b))$ and angles $(\alpha, \alpha + \beta, \alpha + 2\beta)$
that tiles into $m^2 b (a + b)$ copies of $(a, b, c)$. -/
theorem tilesInto_arithmetic2_alpha (R : TileSetup) {m : ℕ} (hm : 0 < m)
    (heq : IsEquiconstructible ((m * (R.a * R.b) : ℕ) : ℝ) R.a R.b R.c) :
    ∃ T : Affine.Triangle ℝ Plane,
      HasSidesAndAngles T
          ((m : ℝ) * R.a * R.b) ((m : ℝ) * R.b * R.c) ((m : ℝ) * R.b * ((R.a : ℝ) + R.b))
          R.alpha (R.alpha + R.beta) (R.alpha + 2 * R.beta) ∧
        TilesInto T.closedInterior (m ^ 2 * R.b * (R.a + R.b)) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let X : ℝ := (m : ℝ) * R.a * R.b
  let Y : ℝ := (m : ℝ) * (R.b : ℝ) ^ 2
  have hX_pos : 0 < X := by positivity
  have hY_pos : 0 < Y := by positivity
  have hdet_T : (X - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) ≠ 0 := by
    have : (X - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) = (X + Y) * X := by ring
    rw [this]; positivity
  have hdet_L : (0 - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) ≠ 0 := by
    have : (0 - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) = Y * X := by ring
    rw [this]; positivity
  let T := obliqueTriangle (-Y) 0 X 0 0 X hdet_T
  let tL := obliqueTriangle (-Y) 0 0 0 0 X hdet_L
  let tM := equilateralTriangle 0 0 X hX_pos
  have hT_01 : dist (T.points 0) (T.points 1) = (m : ℝ) * R.b * ((R.a : ℝ) + R.b) := by
    simp only [T, obliqueTriangle_points_zero, obliqueTriangle_points_one]
    exact dist_oblique_eq_of_sq (by positivity) (by dsimp [X, Y]; ring)
  have hT_12 : dist (T.points 1) (T.points 2) = (m : ℝ) * R.a * R.b := by
    simp only [T, obliqueTriangle_points_one, obliqueTriangle_points_two]
    exact dist_oblique_eq_of_sq (by positivity) (by dsimp [X]; ring)
  have hT_20 : dist (T.points 2) (T.points 0) = (m : ℝ) * R.b * R.c := by
    simp only [T, obliqueTriangle_points_two, obliqueTriangle_points_zero]
    exact dist_oblique_eq_of_sq (by positivity)
      (by dsimp [X, Y]; simp only [mul_pow, hlaw]; ring)
  have hT_10 : dist (T.points 1) (T.points 0) = (m : ℝ) * R.b * ((R.a : ℝ) + R.b) := by
    rw [dist_comm, hT_01]
  have hT_21 : dist (T.points 2) (T.points 1) = (m : ℝ) * R.a * R.b := by rw [dist_comm, hT_12]
  have hT_02 : dist (T.points 0) (T.points 2) = (m : ℝ) * R.b * R.c := by rw [dist_comm, hT_20]
  have hα0 : 0 ≤ R.alpha := R.alpha_pos.le
  have hαπ : R.alpha ≤ Real.pi := by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]
  have hβ0 : 0 ≤ R.alpha + R.beta := by linarith [R.alpha_pos, R.beta_pos]
  have hβπ : R.alpha + R.beta ≤ Real.pi := by linarith [R.alpha_add_beta, Real.pi_pos]
  have hγ0 : 0 ≤ R.alpha + 2 * R.beta := by linarith [R.alpha_pos, R.beta_pos]
  have hγπ : R.alpha + 2 * R.beta ≤ Real.pi := by
    linarith [R.alpha_add_beta, R.beta_lt_pi_div_three, Real.pi_pos]
  have hang0 : ∠ (T.points 1) (T.points 0) (T.points 2) = R.alpha := by
    refine angle_eq_of_dist_sq hT_10 hT_20 hT_12 (by positivity) (by positivity) hα0 hαπ ?_
    rw [R.cos_alpha]; field_simp; rw [hlaw]; ring
  have hang1 : ∠ (T.points 2) (T.points 1) (T.points 0) = R.alpha + R.beta := by
    refine angle_eq_of_dist_sq hT_21 hT_01 hT_20 (by positivity) (by positivity) hβ0 hβπ ?_
    rw [R.alpha_add_beta, Real.cos_pi_div_three]; simp only [mul_pow, hlaw]; ring
  have hang2 : ∠ (T.points 0) (T.points 2) (T.points 1) = R.alpha + 2 * R.beta := by
    refine angle_eq_of_dist_sq hT_02 hT_12 hT_01 (by positivity) (by positivity) hγ0 hγπ ?_
    rw [R.cos_alpha_add_two_beta]; field_simp; rw [hlaw]; ring
  have hT_sa : HasSidesAndAngles T
      ((m : ℝ) * R.a * R.b) ((m : ℝ) * R.b * R.c) ((m : ℝ) * R.b * ((R.a : ℝ) + R.b))
      R.alpha (R.alpha + R.beta) (R.alpha + 2 * R.beta) :=
    hasSidesAndAngles_iff.mpr ⟨1, hT_12, hT_20, hT_01, hang0, hang1, hang2⟩
  let k : ℕ := m * R.b
  have hk_pos : 0 < k := Nat.mul_pos hm R.hb
  have htL_side : HasSideLengths tL (k * R.a) (k * R.b) (k * R.c) := by
    refine HasSideLengths.swap_bc (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [tL, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k, X]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k, X, Y]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k, Y]; push_cast; ring)
  have htile_L := tilesInto_scaled_triangle tL hk_pos htL_side
  have htile_M : TilesInto tM.closedInterior (m ^ 2 * (R.a * R.b)) R.a R.b R.c :=
    tilesInto_equilateral_of_isEquiconstructible R heq hX_pos (by dsimp [X]; push_cast; ring)
  have hconv_T : Convex ℝ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  have hB_mem : oblique (-Y) 0 ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, obliqueTriangle_points_zero ..⟩
  have hC_mem : oblique X 0 ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨1, obliqueTriangle_points_one ..⟩
  have hA_mem : oblique 0 X ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨2, obliqueTriangle_points_two ..⟩
  have hD_mem : oblique 0 0 ∈ T.closedInterior := by
    have hden : X + Y ≠ 0 := by positivity
    have hcomb : (X / (X + Y)) • oblique (-Y) 0 + (Y / (X + Y)) • oblique X 0 = oblique 0 0 := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1
      · field_simp; ring
      · ring
    rw [← hcomb]; exact hconv_T hB_mem hC_mem (by positivity) (by positivity) (by field_simp)
  have hN_eq : k ^ 2 + m ^ 2 * (R.a * R.b) = m ^ 2 * R.b * (R.a + R.b) := by dsimp [k]; ring
  have hT_vol : volume.real T.closedInterior =
      ((k ^ 2 + m ^ 2 * (R.a * R.b) : ℕ) : ℝ) * (Real.sqrt 3 / 4 * ((R.a : ℝ) * R.b)) := by
    rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      volume_obliqueTriangle]
    have hdet_pos : 0 < (X - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) := by
      have : (X - (-Y)) * (X - 0) - (0 - 0) * (0 - (-Y)) = (X + Y) * X := by ring
      rw [this]; positivity
    rw [abs_of_pos hdet_pos, hN_eq]; dsimp [X, Y]; push_cast; ring
  have htM_sub : tM.closedInterior ⊆ T.closedInterior :=
    closedInterior_equilateralTriangle_subset_of_mem hX_pos hconv_T hD_mem
      (by simpa only [zero_add] using hC_mem) (by simpa only [zero_add] using hA_mem)
  have hdisj_LM : Disjoint (interior tL.closedInterior) (interior tM.closedInterior) :=
    disjoint_interior_obliqueTriangle_equilateralTriangle_of_le hdet_L hX_pos 1 0 0
      (by linarith only [hY_pos]) (by linarith only) (by linarith only)
      (Or.inl (by linarith only [hY_pos]))
      (by linarith only) (by linarith only [hX_pos]) (by linarith only)
  refine ⟨T, hT_sa, ?_⟩
  rw [← hN_eq]
  exact tilesInto_of_binary_partition hconv_T T.isClosed_closedInterior
    T.isCompact_closedInterior.isBounded
    (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) (by positivity)
    (closedInterior_obliqueTriangle_subset_of_mem hdet_L hconv_T hB_mem hD_mem hA_mem)
    htM_sub hdisj_LM htile_L htile_M hT_vol

/-- **Proposition 9, Part 2 (`\label{prop:arithmetic-2-construction}`, `main.tex:454`, Figure 10)**:
If $m a b$ is equiconstructible by $(a, b, c)$, then there exists a triangle $T$ in `Plane` with
side lengths $(m a b, m a c, m a (a + b))$ and angles $(\beta, \alpha + \beta, \beta + 2\alpha)$
that tiles into $m^2 a (a + b)$ copies of $(a, b, c)$. -/
theorem tilesInto_arithmetic2_beta (R : TileSetup) {m : ℕ} (hm : 0 < m)
    (heq : IsEquiconstructible ((m * (R.a * R.b) : ℕ) : ℝ) R.a R.b R.c) :
    ∃ T : Affine.Triangle ℝ Plane,
      HasSidesAndAngles T
          ((m : ℝ) * R.a * R.b) ((m : ℝ) * R.a * R.c) ((m : ℝ) * R.a * ((R.a : ℝ) + R.b))
          R.beta (R.alpha + R.beta) (R.beta + 2 * R.alpha) ∧
        TilesInto T.closedInterior (m ^ 2 * R.a * (R.a + R.b)) R.a R.b R.c := by
  have heq' := isEquiconstructible_swap R heq
  obtain ⟨T, hT_sa, hT_tile⟩ := tilesInto_arithmetic2_alpha R.swap hm heq'
  rw [R.alpha_swap, R.beta_swap] at hT_sa
  simp only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] at hT_sa hT_tile
  have h1 : (m : ℝ) * R.b * R.a = (m : ℝ) * R.a * R.b := by ring
  have h3 : (m : ℝ) * R.a * ((R.b : ℝ) + R.a) = (m : ℝ) * R.a * ((R.a : ℝ) + R.b) := by ring
  have h4 : R.beta + R.alpha = R.alpha + R.beta := add_comm _ _
  have hN : m ^ 2 * R.a * (R.b + R.a) = m ^ 2 * R.a * (R.a + R.b) := by ring
  rw [h1, h3, h4] at hT_sa
  rw [hN] at hT_tile
  exact ⟨T, hT_sa, hT_tile.swap_ab⟩

/-! ### Section 4: Proposition 10 (`\label{prop:odd-construction}`, `main.tex:474–525`) -/

/-- **Proposition 10, Part 1 (`\label{prop:odd-construction}`, `main.tex:477`, Figure 11)**:
If $m a b$ is equiconstructible by $(a, b, c)$, then there exists a triangle $T$ in `Plane` with
side lengths $(m a c, (b + 2a) m b, (a + b) c m)$ and angles $(\alpha, 2\beta, 2\alpha + \beta)$
that tiles into $m^2 (b + 2a)(a + b)$ copies of $(a, b, c)$. -/
theorem tilesInto_odd_alpha (R : TileSetup) {m : ℕ} (hm : 0 < m)
    (heq : IsEquiconstructible ((m * (R.a * R.b) : ℕ) : ℝ) R.a R.b R.c) :
    ∃ T : Affine.Triangle ℝ Plane,
      HasSidesAndAngles T
          ((m : ℝ) * R.a * R.c) (((R.b : ℝ) + 2 * R.a) * m * R.b)
          (((R.a : ℝ) + R.b) * R.c * m)
          R.alpha (2 * R.beta) (2 * R.alpha + R.beta) ∧
        TilesInto T.closedInterior (m ^ 2 * (R.b + 2 * R.a) * (R.a + R.b)) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let X : ℝ := (m : ℝ) * R.a * R.b
  let Y : ℝ := (m : ℝ) * (R.a : ℝ) ^ 2
  let Z : ℝ := (m : ℝ) * R.b * ((R.a : ℝ) + R.b)
  have hX_pos : 0 < X := by positivity
  have hY_pos : 0 < Y := by positivity
  have hZ_pos : 0 < Z := by positivity
  -- Vertices in oblique coordinates:
  -- A = (X, 0), B = (0, X + Y), C = (-Z, 0), D = (0, 0), E = (0, X).
  -- Ternary partition of T = ABC into:
  --   t₁ = ADE (equilateralTriangle 0 0 X, m^2 a b tiles),
  --   t₂ = AEB (m*a-scaled copy of R, (m*a)^2 tiles),
  --   t₃ = BCD (m*(a+b)-scaled copy of R, (m*(a+b))^2 tiles).
  have hdet_T : (0 - X) * (0 - 0) - ((X + Y) - 0) * (-Z - X) ≠ 0 := by
    have : (0 - X) * (0 - 0) - ((X + Y) - 0) * (-Z - X) = (X + Y) * (X + Z) := by ring
    rw [this]; positivity
  have hdet_2 : (0 - X) * (X + Y - 0) - (X - 0) * (0 - X) ≠ 0 := by
    have : (0 - X) * (X + Y - 0) - (X - 0) * (0 - X) = -(X * Y) := by ring
    rw [this]; exact neg_ne_zero.mpr (by positivity)
  have hdet_3 : (0 - (-Z)) * (X + Y - 0) - (0 - 0) * (0 - (-Z)) ≠ 0 := by
    have : (0 - (-Z)) * (X + Y - 0) - (0 - 0) * (0 - (-Z)) = Z * (X + Y) := by ring
    rw [this]; positivity
  let T := obliqueTriangle X 0 0 (X + Y) (-Z) 0 hdet_T
  let tM := equilateralTriangle 0 0 X hX_pos
  let t₂ := obliqueTriangle X 0 0 X 0 (X + Y) hdet_2
  let t₃ := obliqueTriangle (-Z) 0 0 0 0 (X + Y) hdet_3
  have hT_12 : dist (T.points 1) (T.points 2) = ((R.a : ℝ) + R.b) * R.c * m := by
    simp only [T, obliqueTriangle_points_one, obliqueTriangle_points_two]
    exact dist_oblique_eq_of_sq (by positivity)
      (by dsimp [X, Y, Z]; simp only [mul_pow, hlaw]; ring)
  have hT_20 : dist (T.points 2) (T.points 0) = ((R.b : ℝ) + 2 * R.a) * m * R.b := by
    simp only [T, obliqueTriangle_points_two, obliqueTriangle_points_zero]
    exact dist_oblique_eq_of_sq (by positivity) (by dsimp [X, Z]; ring)
  have hT_01 : dist (T.points 0) (T.points 1) = (m : ℝ) * R.a * R.c := by
    simp only [T, obliqueTriangle_points_zero, obliqueTriangle_points_one]
    exact dist_oblique_eq_of_sq (by positivity)
      (by dsimp [X, Y]; simp only [mul_pow, hlaw]; ring)
  have hT_10 : dist (T.points 1) (T.points 0) = (m : ℝ) * R.a * R.c := by rw [dist_comm, hT_01]
  have hT_21 : dist (T.points 2) (T.points 1) = ((R.a : ℝ) + R.b) * R.c * m := by
    rw [dist_comm, hT_12]
  have hT_02 : dist (T.points 0) (T.points 2) = ((R.b : ℝ) + 2 * R.a) * m * R.b := by
    rw [dist_comm, hT_20]
  have hα0 : 0 ≤ R.alpha := R.alpha_pos.le
  have hαπ : R.alpha ≤ Real.pi := by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]
  have h2β0 : 0 ≤ 2 * R.beta := by linarith [R.beta_pos]
  have h2βπ : 2 * R.beta ≤ Real.pi := by linarith [R.beta_lt_pi_div_three, Real.pi_pos]
  have h2αβ0 : 0 ≤ 2 * R.alpha + R.beta := by linarith [R.alpha_pos, R.beta_pos]
  have h2αβπ : 2 * R.alpha + R.beta ≤ Real.pi := by
    linarith [R.alpha_add_beta, R.alpha_lt_pi_div_three, Real.pi_pos]
  have hcos_2αβ : Real.cos (2 * R.alpha + R.beta) = ((R.b : ℝ) - R.a) / (2 * R.c) := by
    have := R.swap.cos_alpha_add_two_beta
    rw [R.alpha_swap, R.beta_swap, add_comm] at this
    simpa only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] using this
  have hang0 : ∠ (T.points 1) (T.points 0) (T.points 2) = 2 * R.alpha + R.beta := by
    refine angle_eq_of_dist_sq hT_10 hT_20 hT_12 (by positivity) (by positivity) h2αβ0 h2αβπ ?_
    rw [hcos_2αβ]; field_simp; rw [hlaw]; ring
  have hang1 : ∠ (T.points 2) (T.points 1) (T.points 0) = 2 * R.beta := by
    refine angle_eq_of_dist_sq hT_21 hT_01 hT_20 (by positivity) (by positivity) h2β0 h2βπ ?_
    rw [R.cos_two_beta]; field_simp; rw [hlaw]; ring
  have hang2 : ∠ (T.points 0) (T.points 2) (T.points 1) = R.alpha := by
    refine angle_eq_of_dist_sq hT_02 hT_12 hT_01 (by positivity) (by positivity) hα0 hαπ ?_
    rw [R.cos_alpha]; field_simp; rw [hlaw]; ring
  have hT_sa : HasSidesAndAngles T
      ((m : ℝ) * R.a * R.c) (((R.b : ℝ) + 2 * R.a) * m * R.b) (((R.a : ℝ) + R.b) * R.c * m)
      R.alpha (2 * R.beta) (2 * R.alpha + R.beta) := by
    refine hasSidesAndAngles_iff.mpr ⟨Equiv.swap 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change dist (T.points 1) (T.points 0) = (m : ℝ) * R.a * R.c; exact hT_10
    · change dist (T.points 0) (T.points 2) = ((R.b : ℝ) + 2 * R.a) * m * R.b; exact hT_02
    · change dist (T.points 2) (T.points 1) = ((R.a : ℝ) + R.b) * R.c * m; exact hT_21
    · change ∠ (T.points 1) (T.points 2) (T.points 0) = R.alpha; rw [angle_comm, hang2]
    · change ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * R.beta; rw [angle_comm, hang1]
    · change ∠ (T.points 2) (T.points 0) (T.points 1) = 2 * R.alpha + R.beta
      rw [angle_comm, hang0]
  let k₂ : ℕ := m * R.a
  let k₃ : ℕ := m * (R.a + R.b)
  have hk₂_pos : 0 < k₂ := Nat.mul_pos hm R.ha
  have hk₃_pos : 0 < k₃ := Nat.mul_pos hm (Nat.add_pos_left R.ha R.b)
  have ht₂_side : HasSideLengths t₂ (k₂ * R.a) (k₂ * R.b) (k₂ * R.c) := by
    refine HasSideLengths.swap_bc (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [t₂, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₂, Y]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₂, X, Y]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₂, X]; push_cast; ring)
  have ht₃_side : HasSideLengths t₃ (k₃ * R.a) (k₃ * R.b) (k₃ * R.c) := by
    refine HasSideLengths.swap_bc (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [t₃, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₃, X, Y]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k₃, X, Y, Z]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k₃, Z]; push_cast; ring)
  have htile_2 := tilesInto_scaled_triangle t₂ hk₂_pos ht₂_side
  have htile_3 := tilesInto_scaled_triangle t₃ hk₃_pos ht₃_side
  have htile_M : TilesInto tM.closedInterior (m ^ 2 * (R.a * R.b)) R.a R.b R.c :=
    tilesInto_equilateral_of_isEquiconstructible R heq hX_pos (by dsimp [X]; push_cast; ring)
  have hconv_T : Convex ℝ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  have hA_mem : oblique X 0 ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, obliqueTriangle_points_zero ..⟩
  have hB_mem : oblique 0 (X + Y) ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨1, obliqueTriangle_points_one ..⟩
  have hC_mem : oblique (-Z) 0 ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨2, obliqueTriangle_points_two ..⟩
  have hD_mem : oblique 0 0 ∈ T.closedInterior := by
    have hden : X + Z ≠ 0 := by positivity
    have hcomb : (Z / (X + Z)) • oblique X 0 + (X / (X + Z)) • oblique (-Z) 0 = oblique 0 0 := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1
      · field_simp; ring
      · ring
    rw [← hcomb]; exact hconv_T hA_mem hC_mem (by positivity) (by positivity) (by field_simp; ring)
  have hE_mem : oblique 0 X ∈ T.closedInterior := by
    have hden : X + Y ≠ 0 := by positivity
    have hcomb : (Y / (X + Y)) • oblique 0 0 + (X / (X + Y)) • oblique 0 (X + Y) = oblique 0 X := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1
      · ring
      · field_simp; ring
    rw [← hcomb]; exact hconv_T hD_mem hB_mem (by positivity) (by positivity) (by field_simp; ring)
  have hN_eq : m ^ 2 * (R.a * R.b) + k₂ ^ 2 + k₃ ^ 2 = m ^ 2 * (R.b + 2 * R.a) * (R.a + R.b) := by
    dsimp [k₂, k₃]; ring
  have hT_vol : volume.real T.closedInterior =
      ((m ^ 2 * (R.a * R.b) + k₂ ^ 2 + k₃ ^ 2 : ℕ) : ℝ) *
        (Real.sqrt 3 / 4 * ((R.a : ℝ) * R.b)) := by
    rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      volume_obliqueTriangle]
    have hdet_pos : 0 < (0 - X) * (0 - 0) - ((X + Y) - 0) * (-Z - X) := by
      have : (0 - X) * (0 - 0) - ((X + Y) - 0) * (-Z - X) = (X + Y) * (X + Z) := by ring
      rw [this]; positivity
    rw [abs_of_pos hdet_pos, hN_eq]; dsimp [X, Y, Z]; push_cast; ring
  have htM_sub : tM.closedInterior ⊆ T.closedInterior :=
    closedInterior_equilateralTriangle_subset_of_mem hX_pos hconv_T hD_mem
      (by simpa only [zero_add] using hA_mem) (by simpa only [zero_add] using hE_mem)
  have hdisj_M2 : Disjoint (interior tM.closedInterior) (interior t₂.closedInterior) :=
    disjoint_interior_equilateralTriangle_obliqueTriangle_of_le hX_pos hdet_2 1 1 X
      (by linarith only [hX_pos]) (by linarith only) (by linarith only)
      (Or.inl (by linarith only [hX_pos]))
      (by linarith only) (by linarith only) (by linarith only [hY_pos])
  have hdisj_M3 : Disjoint (interior tM.closedInterior) (interior t₃.closedInterior) :=
    Disjoint.symm (disjoint_interior_obliqueTriangle_equilateralTriangle_of_le hdet_3 hX_pos 1 0 0
      (by linarith only [hZ_pos]) (by linarith only) (by linarith only)
      (Or.inl (by linarith only [hZ_pos]))
      (by linarith only) (by linarith only [hX_pos]) (by linarith only))
  have hdisj_23 : Disjoint (interior t₂.closedInterior) (interior t₃.closedInterior) :=
    Disjoint.symm (disjoint_interior_obliqueTriangle_of_le hdet_3 hdet_2 1 0 0
      (by linarith only [hZ_pos]) (by linarith only) (by linarith only)
      (Or.inl (by linarith only [hZ_pos]))
      (by linarith only [hX_pos]) (by linarith only) (by linarith only))
  refine ⟨T, hT_sa, ?_⟩
  rw [← hN_eq]
  exact tilesInto_of_ternary_partition hconv_T T.isClosed_closedInterior
    T.isCompact_closedInterior.isBounded
    (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) (by positivity)
    htM_sub (closedInterior_obliqueTriangle_subset_of_mem hdet_2 hconv_T hA_mem hE_mem hB_mem)
    (closedInterior_obliqueTriangle_subset_of_mem hdet_3 hconv_T hC_mem hD_mem hB_mem)
    hdisj_M2 hdisj_M3 hdisj_23 htile_M htile_2 htile_3 hT_vol

/-- **Proposition 10, Part 2 (`\label{prop:odd-construction}`, `main.tex:478`, Figure 11)**:
If $m a b$ is equiconstructible by $(a, b, c)$, then there exists a triangle $T$ in `Plane` with
side lengths $(m b c, (a + 2b) m a, (a + b) c m)$ and angles $(\beta, 2\alpha, \alpha + 2\beta)$
that tiles into $m^2 (a + 2b)(a + b)$ copies of $(a, b, c)$. -/
theorem tilesInto_odd_beta (R : TileSetup) {m : ℕ} (hm : 0 < m)
    (heq : IsEquiconstructible ((m * (R.a * R.b) : ℕ) : ℝ) R.a R.b R.c) :
    ∃ T : Affine.Triangle ℝ Plane,
      HasSidesAndAngles T
          ((m : ℝ) * R.b * R.c) (((R.a : ℝ) + 2 * R.b) * m * R.a)
          (((R.a : ℝ) + R.b) * R.c * m)
          R.beta (2 * R.alpha) (R.alpha + 2 * R.beta) ∧
        TilesInto T.closedInterior (m ^ 2 * (R.a + 2 * R.b) * (R.a + R.b)) R.a R.b R.c := by
  have heq' := isEquiconstructible_swap R heq
  obtain ⟨T, hT_sa, hT_tile⟩ := tilesInto_odd_alpha R.swap hm heq'
  rw [R.alpha_swap, R.beta_swap] at hT_sa
  simp only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] at hT_sa hT_tile
  have h3 : ((R.b : ℝ) + R.a) * R.c * m = ((R.a : ℝ) + R.b) * R.c * m := by ring
  have h4 : 2 * R.beta + R.alpha = R.alpha + 2 * R.beta := add_comm _ _
  have hN : m ^ 2 * (R.a + 2 * R.b) * (R.b + R.a) =
      m ^ 2 * (R.a + 2 * R.b) * (R.a + R.b) := by ring
  rw [h3, h4] at hT_sa
  rw [hN] at hT_tile
  exact ⟨T, hT_sa, hT_tile.swap_ab⟩

/-! ### Section 5: Proposition 11 (`\label{prop:triple-angle-construction}`, `main.tex:527–546`) -/

/-- **Proposition 11, Part 1 (`\label{prop:triple-angle-construction}`, `main.tex:531`,
Figure 12)**:
If the $((a+2b)am, (b+2a)bm, c^2 m)$ triangle `arithmeticTriangle R 0 0 m` tiles into copies of
$(a, b, c)$, then there exists a triangle $T$ in `Plane` with side lengths
$(c^2 m, (a+2b) m c, 3(a+b) m b)$ and angles $(\alpha, 2\alpha, \pi - 3\alpha)$ (where
$\pi - 3\alpha = 3\beta$ by `TileSetup.pi_sub_three_alpha_eq_three_beta`) that tiles into
$3 m^2 (a+2b)(a+b)$ copies of $(a, b, c)$. -/
theorem tilesInto_tripleAngle_alpha (R : TileSetup) {m : ℕ} (hm : 0 < m)
    (htile_arith : ∃ N : ℕ, TilesInto
      (arithmeticTriangle R 0 0 (m : ℝ) (Nat.cast_pos.mpr hm)).closedInterior N R.a R.b R.c) :
    ∃ T : Affine.Triangle ℝ Plane,
      HasSidesAndAngles T
          ((R.c : ℝ) ^ 2 * m) (((R.a : ℝ) + 2 * R.b) * m * R.c)
          (3 * ((R.a : ℝ) + R.b) * m * R.b)
          R.alpha (2 * R.alpha) (Real.pi - 3 * R.alpha) ∧
        TilesInto T.closedInterior (3 * m ^ 2 * (R.a + 2 * R.b) * (R.a + R.b)) R.a R.b R.c := by
  rcases htile_arith with ⟨N₀, htile_arith⟩
  have hN₀ : N₀ = (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 :=
    tilesInto_arithmeticTriangle_count_eq R hm htile_arith
  subst hN₀
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hm_real : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  let U : ℝ := (m : ℝ) * (((R.a : ℝ) + 2 * R.b) * R.a)
  let V : ℝ := (m : ℝ) * (((R.b : ℝ) + 2 * R.a) * R.b)
  let W : ℝ := (m : ℝ) * (((R.a : ℝ) + 2 * R.b) * R.b)
  have hU_pos : 0 < U := by positivity
  have hV_pos : 0 < V := by positivity
  have hW_pos : 0 < W := by positivity
  -- Glue T_arith = arithmeticTriangle R 0 0 m (with vertices B = (0, V), A = (U, 0), D = (0, 0))
  -- and t_ext = obliqueTriangle U 0 0 0 0 (-W) along AD, forming T = ABC with
  -- C = (0, -W), B = (0, V), A = (U, 0).
  have hdet_T : (0 - U) * (-W - 0) - (V - 0) * (0 - U) ≠ 0 := by
    have : (0 - U) * (-W - 0) - (V - 0) * (0 - U) = U * (V + W) := by ring
    rw [this]; positivity
  have hdet_ext : (0 - U) * (-W - 0) - (0 - 0) * (0 - U) ≠ 0 := by
    have : (0 - U) * (-W - 0) - (0 - 0) * (0 - U) = U * W := by ring
    rw [this]; positivity
  let T := obliqueTriangle U 0 0 V 0 (-W) hdet_T
  let T₀ := arithmeticTriangle R 0 0 (m : ℝ) hm_real
  let tExt := obliqueTriangle U 0 0 0 0 (-W) hdet_ext
  have hT_01 : dist (T.points 0) (T.points 1) = (R.c : ℝ) ^ 2 * m := by
    simp only [T, obliqueTriangle_points_zero, obliqueTriangle_points_one]
    exact dist_oblique_eq_of_sq (by positivity)
      (by dsimp [U, V]; simp only [mul_pow, hlaw]; ring)
  have hT_12 : dist (T.points 1) (T.points 2) = 3 * ((R.a : ℝ) + R.b) * m * R.b := by
    simp only [T, obliqueTriangle_points_one, obliqueTriangle_points_two]
    exact dist_oblique_eq_of_sq (by positivity) (by dsimp [V, W]; ring)
  have hT_20 : dist (T.points 2) (T.points 0) = ((R.a : ℝ) + 2 * R.b) * m * R.c := by
    simp only [T, obliqueTriangle_points_two, obliqueTriangle_points_zero]
    exact dist_oblique_eq_of_sq (by positivity)
      (by dsimp [U, W]; simp only [mul_pow, hlaw]; ring)
  have hT_10 : dist (T.points 1) (T.points 0) = (R.c : ℝ) ^ 2 * m := by rw [dist_comm, hT_01]
  have hT_21 : dist (T.points 2) (T.points 1) = 3 * ((R.a : ℝ) + R.b) * m * R.b := by
    rw [dist_comm, hT_12]
  have hT_02 : dist (T.points 0) (T.points 2) = ((R.a : ℝ) + 2 * R.b) * m * R.c := by
    rw [dist_comm, hT_20]
  have hα0 : 0 ≤ R.alpha := R.alpha_pos.le
  have hαπ : R.alpha ≤ Real.pi := by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]
  have h2α0 : 0 ≤ 2 * R.alpha := by linarith [R.alpha_pos]
  have h2απ : 2 * R.alpha ≤ Real.pi := by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]
  have h3α0 : 0 ≤ Real.pi - 3 * R.alpha := by linarith [R.alpha_lt_pi_div_three]
  have h3απ : Real.pi - 3 * R.alpha ≤ Real.pi := by linarith [R.alpha_pos]
  have hang0 : ∠ (T.points 1) (T.points 0) (T.points 2) = Real.pi - 3 * R.alpha := by
    refine angle_eq_of_dist_sq hT_10 hT_20 hT_12 (by positivity) (by positivity) h3α0 h3απ ?_
    rw [R.cos_pi_sub_three_alpha]; field_simp; simp only [hlaw]; ring
  have hang1 : ∠ (T.points 2) (T.points 1) (T.points 0) = 2 * R.alpha := by
    refine angle_eq_of_dist_sq hT_21 hT_01 hT_20 (by positivity) (by positivity) h2α0 h2απ ?_
    rw [R.cos_two_alpha]; field_simp
    simp only [show (R.c : ℝ) ^ 4 = ((R.c : ℝ) ^ 2) ^ 2 by ring, hlaw]; ring
  have hang2 : ∠ (T.points 0) (T.points 2) (T.points 1) = R.alpha := by
    refine angle_eq_of_dist_sq hT_02 hT_12 hT_01 (by positivity) (by positivity) hα0 hαπ ?_
    rw [R.cos_alpha]; field_simp
    simp only [show (R.c : ℝ) ^ 4 = ((R.c : ℝ) ^ 2) ^ 2 by ring, hlaw]; ring
  have hT_sa : HasSidesAndAngles T
      ((R.c : ℝ) ^ 2 * m) (((R.a : ℝ) + 2 * R.b) * m * R.c) (3 * ((R.a : ℝ) + R.b) * m * R.b)
      R.alpha (2 * R.alpha) (Real.pi - 3 * R.alpha) := by
    refine hasSidesAndAngles_iff.mpr ⟨Equiv.swap 0 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change dist (T.points 1) (T.points 0) = (R.c : ℝ) ^ 2 * m; exact hT_10
    · change dist (T.points 0) (T.points 2) = ((R.a : ℝ) + 2 * R.b) * m * R.c; exact hT_02
    · change dist (T.points 2) (T.points 1) = 3 * ((R.a : ℝ) + R.b) * m * R.b; exact hT_21
    · change ∠ (T.points 1) (T.points 2) (T.points 0) = R.alpha; rw [angle_comm, hang2]
    · change ∠ (T.points 0) (T.points 1) (T.points 2) = 2 * R.alpha; rw [angle_comm, hang1]
    · change ∠ (T.points 2) (T.points 0) (T.points 1) = Real.pi - 3 * R.alpha
      rw [angle_comm, hang0]
  let k : ℕ := (R.a + 2 * R.b) * m
  have hk_pos : 0 < k := Nat.mul_pos (by have := R.ha; omega) hm
  have htExt_side : HasSideLengths tExt (k * R.a) (k * R.b) (k * R.c) := by
    refine HasSideLengths.perm_bca (HasSideLengths.of_id ?_ ?_ ?_) <;>
      simp only [tExt, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k, W]; push_cast; ring)
    · exact dist_oblique_eq_of_sq (by positivity)
        (by dsimp [k, U, W]; push_cast; simp only [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [k, U]; push_cast; ring)
  have htile_ext := tilesInto_scaled_triangle tExt hk_pos htExt_side
  have hconv_T : Convex ℝ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  have hA_mem : oblique U 0 ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨0, obliqueTriangle_points_zero ..⟩
  have hB_mem : oblique 0 V ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨1, obliqueTriangle_points_one ..⟩
  have hC_mem : oblique 0 (-W) ∈ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ subset_convexHull ℝ _ ⟨2, obliqueTriangle_points_two ..⟩
  have hD_mem : oblique 0 0 ∈ T.closedInterior := by
    have hden : V + W ≠ 0 := by positivity
    have hcomb : (W / (V + W)) • oblique 0 V + (V / (V + W)) • oblique 0 (-W) = oblique 0 0 := by
      rw [← oblique_smul, ← oblique_smul, ← oblique_add]
      congr 1
      · ring
      · field_simp; ring
    rw [← hcomb]; exact hconv_T hB_mem hC_mem (by positivity) (by positivity) (by field_simp; ring)
  have hT₀_sub : T₀.closedInterior ⊆ T.closedInterior := by
    refine closedInterior_arithmeticTriangle_subset_of_mem R hm_real hconv_T ?_ ?_ hD_mem
    · simpa only [zero_add] using hB_mem
    · simpa only [zero_add] using hA_mem
  have hdisj : Disjoint (interior T₀.closedInterior) (interior tExt.closedInterior) := by
    refine Disjoint.symm
      (Affine.Triangle.disjoint_interior_of_affineMap_le_of_le tExt T₀ (obliqueForm 0 1) 0
        (fun r ↦ ?_) ?_ (fun r ↦ ?_))
    · fin_cases r <;> simp only [tExt, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueTriangle_points_two,
        obliqueForm_oblique] <;> linarith only [hW_pos]
    · refine ⟨2, ?_⟩
      simp only [tExt, obliqueTriangle_points_two, obliqueForm_oblique]
      linarith only [hW_pos]
    · fin_cases r <;> simp only [T₀, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        arithmeticTriangle_points_zero, arithmeticTriangle_points_one,
        arithmeticTriangle_points_two, obliqueForm_oblique] <;> linarith only [hV_pos]
  have hN_eq :
      (R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 + k ^ 2 =
        3 * m ^ 2 * (R.a + 2 * R.b) * (R.a + R.b) := by
    dsimp [k]; ring
  have hT_vol : volume.real T.closedInterior =
      (((R.b + 2 * R.a) * (R.a + 2 * R.b) * m ^ 2 + k ^ 2 : ℕ) : ℝ) *
        (Real.sqrt 3 / 4 * ((R.a : ℝ) * R.b)) := by
    rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      volume_obliqueTriangle]
    have hdet_pos : 0 < (0 - U) * (-W - 0) - (V - 0) * (0 - U) := by
      have : (0 - U) * (-W - 0) - (V - 0) * (0 - U) = U * (V + W) := by ring
      rw [this]; positivity
    rw [abs_of_pos hdet_pos, hN_eq]; dsimp [U, V, W]; push_cast; ring
  refine ⟨T, hT_sa, ?_⟩
  rw [← hN_eq]
  exact tilesInto_of_binary_partition hconv_T T.isClosed_closedInterior
    T.isCompact_closedInterior.isBounded
    (fun s hs ↦ hs.volume_eq_of_two_pi_div_three ha hb hlaw) (by positivity)
    hT₀_sub (closedInterior_obliqueTriangle_subset_of_mem hdet_ext hconv_T hA_mem hD_mem hC_mem)
    hdisj htile_arith htile_ext hT_vol

/-- **Proposition 11, Part 2 (`\label{prop:triple-angle-construction}`, `main.tex:532`,
Figure 12)**:
If the $((a+2b)am, (b+2a)bm, c^2 m)$ triangle `arithmeticTriangle R 0 0 m` tiles into copies of
$(a, b, c)$, then there exists a triangle $T$ in `Plane` with side lengths
$(c^2 m, (b+2a) m c, 3(a+b) m a)$ and angles $(\beta, 2\beta, \pi - 3\beta)$ that tiles into
$3 m^2 (2a+b)(a+b)$ copies of $(a, b, c)$. -/
theorem tilesInto_tripleAngle_beta (R : TileSetup) {m : ℕ} (hm : 0 < m)
    (htile_arith : ∃ N : ℕ, TilesInto
      (arithmeticTriangle R 0 0 (m : ℝ) (Nat.cast_pos.mpr hm)).closedInterior N R.a R.b R.c) :
    ∃ T : Affine.Triangle ℝ Plane,
      HasSidesAndAngles T
          ((R.c : ℝ) ^ 2 * m) (((R.b : ℝ) + 2 * R.a) * m * R.c)
          (3 * ((R.a : ℝ) + R.b) * m * R.a)
          R.beta (2 * R.beta) (Real.pi - 3 * R.beta) ∧
        TilesInto T.closedInterior (3 * m ^ 2 * (2 * R.a + R.b) * (R.a + R.b)) R.a R.b R.c := by
  rcases htile_arith with ⟨N₀, htile_arith⟩
  have htile_swap : ∃ N : ℕ, TilesInto
      (arithmeticTriangle R.swap 0 0 (m : ℝ) (Nat.cast_pos.mpr hm)).closedInterior
      N R.swap.a R.swap.b R.swap.c := by
    refine ⟨N₀, ?_⟩
    have himg :
        obliqueSwap '' (arithmeticTriangle R 0 0 (m : ℝ) (Nat.cast_pos.mpr hm)).closedInterior =
        (arithmeticTriangle R.swap 0 0 (m : ℝ) (Nat.cast_pos.mpr hm)).closedInterior := by
      have h := image_obliqueSwap_arithmeticTriangle R.swap 0 0 (Nat.cast_pos.mpr hm)
      have hss : R.swap.swap = R := R.swap_swap
      rwa [hss] at h
    rw [← himg]
    simpa only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] using
      (htile_arith.image_affineEquiv_isometry obliqueSwap dist_obliqueSwap).swap_ab
  obtain ⟨T, hT_sa, hT_tile⟩ := tilesInto_tripleAngle_alpha R.swap hm htile_swap
  rw [R.alpha_swap] at hT_sa
  simp only [TileSetup.swap_a, TileSetup.swap_b, TileSetup.swap_c] at hT_sa hT_tile
  have h2 : 3 * ((R.b : ℝ) + R.a) * m * R.a = 3 * ((R.a : ℝ) + R.b) * m * R.a := by ring
  have hN : 3 * m ^ 2 * (R.b + 2 * R.a) * (R.b + R.a) =
      3 * m ^ 2 * (2 * R.a + R.b) * (R.a + R.b) := by ring
  rw [h2] at hT_sa
  rw [hN] at hT_tile
  exact ⟨T, hT_sa, hT_tile.swap_ab⟩

/-- Because $\alpha + \beta = \pi/3$ in every `TileSetup`, the third angle of Proposition 11,
Part 1 (`main.tex:531`, written $3\beta$) equals Table 1 Row 9's $\pi - 3\alpha$
(`main.tex:580`). -/
theorem TileSetup.pi_sub_three_alpha_eq_three_beta (R : TileSetup) :
    Real.pi - 3 * R.alpha = 3 * R.beta := by
  linarith [R.alpha_add_beta]

/-- Because $\alpha + \beta = \pi/3$ in every `TileSetup`, the third angle of Proposition 11,
Part 2 (`main.tex:532`, written $3\alpha$) equals Table 1 Row 10's $\pi - 3\beta$
(`main.tex:581`). -/
theorem TileSetup.pi_sub_three_beta_eq_three_alpha (R : TileSetup) :
    Real.pi - 3 * R.beta = 3 * R.alpha := by
  linarith [R.alpha_add_beta]

/-! ### Section 6: Table 1 (`\label{tab:incommensurable-constructions}`, `main.tex:554–589`) -/

/-- Helper: for $R = (3, 5, 7)$ (`tileSetup357`), any positive $m \in 5\mathbb{N}_0 + 7\mathbb{N}_0$
yields a tiling of `arithmeticTriangle tileSetup357 0 0 m` into $143 m^2$ copies of $(3, 5, 7)$. -/
theorem tileSetup357_arithmetic_of_semigroup {u v : ℕ} (hpos : 0 < 5 * u + 7 * v) :
    TilesInto
      (arithmeticTriangle tileSetup357 0 0 ((5 * u + 7 * v : ℕ) : ℝ)
        (Nat.cast_pos.mpr hpos)).closedInterior
      (143 * (5 * u + 7 * v) ^ 2) 3 5 7 := by
  have hab : tileSetup357.a < tileSetup357.b := by simp
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · have hv : 0 < v := by omega
    have h := tilesInto_arithmeticTriangle_mul_c tileSetup357 hv 0 0
    have hT : arithmeticTriangle tileSetup357 0 0 ((v * tileSetup357.c : ℕ) : ℝ)
          (Nat.cast_pos.mpr (Nat.mul_pos hv tileSetup357.hc)) =
        arithmeticTriangle tileSetup357 0 0 ((5 * 0 + 7 * v : ℕ) : ℝ) (Nat.cast_pos.mpr hpos) :=
      arithmeticTriangle_congr tileSetup357 (by simp; ring)
    have hN : (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + 2 * tileSetup357.b) *
        v ^ 2 * tileSetup357.c ^ 2 = 143 * (5 * 0 + 7 * v) ^ 2 := by simp; ring
    rw [hT, hN] at h
    simpa only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] using h
  · rcases Nat.eq_zero_or_pos v with rfl | hv
    · have h := tilesInto_arithmeticTriangle_mul_b tileSetup357 hab hu 0 0
      have hT : arithmeticTriangle tileSetup357 0 0 ((u * tileSetup357.b : ℕ) : ℝ)
            (Nat.cast_pos.mpr (Nat.mul_pos hu tileSetup357.hb)) =
          arithmeticTriangle tileSetup357 0 0 ((5 * u + 7 * 0 : ℕ) : ℝ) (Nat.cast_pos.mpr hpos) :=
        arithmeticTriangle_congr tileSetup357 (by simp; ring)
      have hN : (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + 2 * tileSetup357.b) *
          u ^ 2 * tileSetup357.b ^ 2 = 143 * (5 * u + 7 * 0) ^ 2 := by simp; ring
      rw [hT, hN] at h
      simpa only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] using h
    · have hk₁ : 0 < u * tileSetup357.b := Nat.mul_pos hu tileSetup357.hb
      have hk₂ : 0 < v * tileSetup357.c := Nat.mul_pos hv tileSetup357.hc
      have h₁ := tilesInto_arithmeticTriangle_mul_b tileSetup357 hab hu 0 0
      have hN₁ :
          (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + 2 * tileSetup357.b) *
              u ^ 2 * tileSetup357.b ^ 2 =
            (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + 2 * tileSetup357.b) *
              (u * tileSetup357.b) ^ 2 := by ring
      rw [hN₁] at h₁
      have h₂ := tilesInto_arithmeticTriangle_mul_c tileSetup357 hv 0 0
      have hN₂ :
          (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + 2 * tileSetup357.b) *
              v ^ 2 * tileSetup357.c ^ 2 =
            (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + 2 * tileSetup357.b) *
              (v * tileSetup357.c) ^ 2 := by ring
      rw [hN₂] at h₂
      have h := tilesInto_arithmeticTriangle_add tileSetup357 hk₁ hk₂ 0 0 h₁ h₂
      have hT :
          arithmeticTriangle tileSetup357 0 0 ((u * tileSetup357.b + v * tileSetup357.c : ℕ) : ℝ)
            (Nat.cast_pos.mpr (Nat.add_pos_left hk₁ _)) =
          arithmeticTriangle tileSetup357 0 0 ((5 * u + 7 * v : ℕ) : ℝ) (Nat.cast_pos.mpr hpos) :=
        arithmeticTriangle_congr tileSetup357 (by simp; ring)
      have hN : (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + 2 * tileSetup357.b) *
          (u * tileSetup357.b + v * tileSetup357.c) ^ 2 = 143 * (5 * u + 7 * v) ^ 2 := by
        simp; ring
      rw [hT, hN] at h
      simpa only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] using h

private lemma tileSetup357_equiconstructible_ge {m : ℕ} (hm : 9 ≤ m) :
    IsEquiconstructible ((m * (tileSetup357.a * tileSetup357.b) : ℕ) : ℝ)
      tileSetup357.a tileSetup357.b tileSetup357.c := by
  refine (isEquiconstructible_iff ..).mpr ⟨m ^ 2 * (tileSetup357.a * tileSetup357.b), ?_⟩
  have h := tileSetup357_equilateral.2.1 m hm
  have h1 : m * (tileSetup357.a * tileSetup357.b) = 15 * m := by simp; ring
  have h2 : m ^ 2 * (tileSetup357.a * tileSetup357.b) = 15 * m ^ 2 := by simp; ring
  rw [h1, h2]
  simpa only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] using h

/-- **Table 1, Row 1 (`main.tex:559–560`)**:
$(\alpha+\beta, \alpha+\beta, \alpha+\beta)$ into $(3, 5, 7)$: $N = 15 m^2$ for all $m \ge 9$,
smallest $N = 1215$. -/
theorem table1_row1 :
    (∀ m ≥ 9, IsEquiconstructibleWith ((15 * m : ℕ) : ℝ) (15 * m ^ 2) 3 5 7) ∧
      IsEquiconstructibleWith 135 1215 3 5 7 :=
  ⟨tileSetup357_equilateral.2.1, tileSetup357_equilateral.2.2.1⟩

/-- **Table 1, Row 2 (`main.tex:562–563`)**:
$(\beta, \beta, \pi - 2\beta)$ into $(3, 5, 7)$: $N = 33 m^2$ for all $m \ge 9$,
smallest $N = 2673$. -/
theorem table1_row2 :
    (∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.beta tileSetup357.beta (Real.pi - 2 * tileSetup357.beta) ∧
        TilesInto T.closedInterior (33 * m ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.beta tileSetup357.beta (Real.pi - 2 * tileSetup357.beta) ∧
          TilesInto T.closedInterior 2673 3 5 7 := by
  have hall : ∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.beta tileSetup357.beta (Real.pi - 2 * tileSetup357.beta) ∧
        TilesInto T.closedInterior (33 * m ^ 2) 3 5 7 := by
    intro m hm
    obtain ⟨T, hsa, htile⟩ :=
      tilesInto_isosceles_beta tileSetup357 (by omega) (tileSetup357_equiconstructible_ge hm)
    have hN : m ^ 2 * tileSetup357.a * (tileSetup357.b + 2 * tileSetup357.a) = 33 * m ^ 2 := by
      simp; ring
    rw [hN] at htile
    simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
    exact ⟨T, hsa.hasAngles, htile⟩
  exact ⟨hall, by simpa using hall 9 le_rfl⟩

/-- **Table 1, Row 3 (`main.tex:564–565`)**:
$(\alpha, \alpha, \pi - 2\alpha)$ into $(3, 5, 7)$: $N = 65 m^2$ for all $m \ge 9$,
smallest $N = 5265$. -/
theorem table1_row3 :
    (∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.alpha tileSetup357.alpha (Real.pi - 2 * tileSetup357.alpha) ∧
        TilesInto T.closedInterior (65 * m ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.alpha tileSetup357.alpha (Real.pi - 2 * tileSetup357.alpha) ∧
          TilesInto T.closedInterior 5265 3 5 7 := by
  have hall : ∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.alpha tileSetup357.alpha (Real.pi - 2 * tileSetup357.alpha) ∧
        TilesInto T.closedInterior (65 * m ^ 2) 3 5 7 := by
    intro m hm
    obtain ⟨T, hsa, htile⟩ :=
      tilesInto_isosceles_alpha tileSetup357 (by omega) (tileSetup357_equiconstructible_ge hm)
    have hN : m ^ 2 * tileSetup357.b * (tileSetup357.a + 2 * tileSetup357.b) = 65 * m ^ 2 := by
      simp; ring
    rw [hN] at htile
    simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
    exact ⟨T, hsa.hasAngles, htile⟩
  exact ⟨hall, by simpa using hall 9 le_rfl⟩

/-- **Table 1, Row 4 (`main.tex:567–568`)**:
$(\alpha, \alpha + \beta, \alpha + 2\beta)$ into $(3, 5, 7)$: $N = 40 m^2$ for all $m \ge 9$,
smallest $N = 3240$. -/
theorem table1_row4 :
    (∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.alpha (tileSetup357.alpha + tileSetup357.beta)
          (tileSetup357.alpha + 2 * tileSetup357.beta) ∧
        TilesInto T.closedInterior (40 * m ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.alpha (tileSetup357.alpha + tileSetup357.beta)
            (tileSetup357.alpha + 2 * tileSetup357.beta) ∧
          TilesInto T.closedInterior 3240 3 5 7 := by
  have hall : ∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.alpha (tileSetup357.alpha + tileSetup357.beta)
          (tileSetup357.alpha + 2 * tileSetup357.beta) ∧
        TilesInto T.closedInterior (40 * m ^ 2) 3 5 7 := by
    intro m hm
    obtain ⟨T, hsa, htile⟩ :=
      tilesInto_arithmetic2_alpha tileSetup357 (by omega) (tileSetup357_equiconstructible_ge hm)
    have hN : m ^ 2 * tileSetup357.b * (tileSetup357.a + tileSetup357.b) = 40 * m ^ 2 := by
      simp; ring
    rw [hN] at htile
    simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
    exact ⟨T, hsa.hasAngles, htile⟩
  exact ⟨hall, by simpa using hall 9 le_rfl⟩

/-- **Table 1, Row 5 (`main.tex:569–570`)**:
$(\beta, \alpha + \beta, \beta + 2\alpha)$ into $(3, 5, 7)$: $N = 24 m^2$ for all $m \ge 9$,
smallest $N = 1944$. -/
theorem table1_row5 :
    (∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.beta (tileSetup357.alpha + tileSetup357.beta)
          (tileSetup357.beta + 2 * tileSetup357.alpha) ∧
        TilesInto T.closedInterior (24 * m ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.beta (tileSetup357.alpha + tileSetup357.beta)
            (tileSetup357.beta + 2 * tileSetup357.alpha) ∧
          TilesInto T.closedInterior 1944 3 5 7 := by
  have hall : ∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.beta (tileSetup357.alpha + tileSetup357.beta)
          (tileSetup357.beta + 2 * tileSetup357.alpha) ∧
        TilesInto T.closedInterior (24 * m ^ 2) 3 5 7 := by
    intro m hm
    obtain ⟨T, hsa, htile⟩ :=
      tilesInto_arithmetic2_beta tileSetup357 (by omega) (tileSetup357_equiconstructible_ge hm)
    have hN : m ^ 2 * tileSetup357.a * (tileSetup357.a + tileSetup357.b) = 24 * m ^ 2 := by
      simp; ring
    rw [hN] at htile
    simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
    exact ⟨T, hsa.hasAngles, htile⟩
  exact ⟨hall, by simpa using hall 9 le_rfl⟩

/-- **Table 1, Row 6 (`main.tex:572–573`)**:
$(\alpha, 2\beta, 2\alpha + \beta)$ into $(3, 5, 7)$: $N = 88 m^2$ for all $m \ge 9$,
smallest $N = 7128$. -/
theorem table1_row6 :
    (∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.alpha (2 * tileSetup357.beta)
          (2 * tileSetup357.alpha + tileSetup357.beta) ∧
        TilesInto T.closedInterior (88 * m ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.alpha (2 * tileSetup357.beta)
            (2 * tileSetup357.alpha + tileSetup357.beta) ∧
          TilesInto T.closedInterior 7128 3 5 7 := by
  have hall : ∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.alpha (2 * tileSetup357.beta)
          (2 * tileSetup357.alpha + tileSetup357.beta) ∧
        TilesInto T.closedInterior (88 * m ^ 2) 3 5 7 := by
    intro m hm
    obtain ⟨T, hsa, htile⟩ :=
      tilesInto_odd_alpha tileSetup357 (by omega) (tileSetup357_equiconstructible_ge hm)
    have hN : m ^ 2 * (tileSetup357.b + 2 * tileSetup357.a) * (tileSetup357.a + tileSetup357.b) =
        88 * m ^ 2 := by simp; ring
    rw [hN] at htile
    simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
    exact ⟨T, hsa.hasAngles, htile⟩
  exact ⟨hall, by simpa using hall 9 le_rfl⟩

/-- **Table 1, Row 7 (`main.tex:574–575`)**:
$(\beta, 2\alpha, \alpha + 2\beta)$ into $(3, 5, 7)$: $N = 104 m^2$ for all $m \ge 9$,
smallest $N = 8424$. -/
theorem table1_row7 :
    (∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.beta (2 * tileSetup357.alpha)
          (tileSetup357.alpha + 2 * tileSetup357.beta) ∧
        TilesInto T.closedInterior (104 * m ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.beta (2 * tileSetup357.alpha)
            (tileSetup357.alpha + 2 * tileSetup357.beta) ∧
          TilesInto T.closedInterior 8424 3 5 7 := by
  have hall : ∀ m ≥ 9, ∃ T : Affine.Triangle ℝ Plane,
      HasAngles T tileSetup357.beta (2 * tileSetup357.alpha)
          (tileSetup357.alpha + 2 * tileSetup357.beta) ∧
        TilesInto T.closedInterior (104 * m ^ 2) 3 5 7 := by
    intro m hm
    obtain ⟨T, hsa, htile⟩ :=
      tilesInto_odd_beta tileSetup357 (by omega) (tileSetup357_equiconstructible_ge hm)
    have hN : m ^ 2 * (tileSetup357.a + 2 * tileSetup357.b) * (tileSetup357.a + tileSetup357.b) =
        104 * m ^ 2 := by simp; ring
    rw [hN] at htile
    simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
    exact ⟨T, hsa.hasAngles, htile⟩
  exact ⟨hall, by simpa using hall 9 le_rfl⟩

/-- **Table 1, Row 8 (`main.tex:577–578`)**:
$(2\alpha, 2\beta, \alpha + \beta)$ into $(3, 5, 7)$: $N = 143 m^2$ for all positive
$m \in 5\mathbb{N}_0 + 7\mathbb{N}_0$, smallest $N = 3575$ (at $m = 5$). -/
theorem table1_row8 :
    (∀ u v : ℕ, 0 < 5 * u + 7 * v →
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T (2 * tileSetup357.alpha) (2 * tileSetup357.beta)
            (tileSetup357.alpha + tileSetup357.beta) ∧
          TilesInto T.closedInterior (143 * (5 * u + 7 * v) ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T (2 * tileSetup357.alpha) (2 * tileSetup357.beta)
            (tileSetup357.alpha + tileSetup357.beta) ∧
          TilesInto T.closedInterior 3575 3 5 7 := by
  have hall : ∀ u v : ℕ, 0 < 5 * u + 7 * v →
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T (2 * tileSetup357.alpha) (2 * tileSetup357.beta)
            (tileSetup357.alpha + tileSetup357.beta) ∧
          TilesInto T.closedInterior (143 * (5 * u + 7 * v) ^ 2) 3 5 7 := by
    intro u v hpos
    exact ⟨arithmeticTriangle tileSetup357 0 0 ((5 * u + 7 * v : ℕ) : ℝ) (Nat.cast_pos.mpr hpos),
      (hasSidesAndAngles_arithmeticTriangle tileSetup357 0 0 (Nat.cast_pos.mpr hpos)).1.hasAngles,
      tileSetup357_arithmetic_of_semigroup hpos⟩
  exact ⟨hall, by simpa using hall 1 0 (by decide)⟩

/-- **Table 1, Row 9 (`main.tex:580`)**:
$(\alpha, 2\alpha, \pi - 3\alpha)$ into $(3, 5, 7)$: $N = 312 m^2$ for all positive
$m \in 5\mathbb{N}_0 + 7\mathbb{N}_0$, smallest $N = 7800$ (at $m = 5$). -/
theorem table1_row9 :
    (∀ u v : ℕ, 0 < 5 * u + 7 * v →
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.alpha (2 * tileSetup357.alpha)
            (Real.pi - 3 * tileSetup357.alpha) ∧
          TilesInto T.closedInterior (312 * (5 * u + 7 * v) ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.alpha (2 * tileSetup357.alpha)
            (Real.pi - 3 * tileSetup357.alpha) ∧
          TilesInto T.closedInterior 7800 3 5 7 := by
  have hall : ∀ u v : ℕ, 0 < 5 * u + 7 * v →
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.alpha (2 * tileSetup357.alpha)
            (Real.pi - 3 * tileSetup357.alpha) ∧
          TilesInto T.closedInterior (312 * (5 * u + 7 * v) ^ 2) 3 5 7 := by
    intro u v hpos
    have hbase' : ∃ N : ℕ, TilesInto
        (arithmeticTriangle tileSetup357 0 0 ((5 * u + 7 * v : ℕ) : ℝ)
          (Nat.cast_pos.mpr hpos)).closedInterior N
        tileSetup357.a tileSetup357.b tileSetup357.c :=
      ⟨143 * (5 * u + 7 * v) ^ 2, by
        simpa only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] using
          tileSetup357_arithmetic_of_semigroup hpos⟩
    obtain ⟨T, hsa, htile⟩ := tilesInto_tripleAngle_alpha tileSetup357 hpos hbase'
    have hN : 3 * (5 * u + 7 * v) ^ 2 * (tileSetup357.a + 2 * tileSetup357.b) *
        (tileSetup357.a + tileSetup357.b) = 312 * (5 * u + 7 * v) ^ 2 := by simp; ring
    rw [hN] at htile
    simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
    exact ⟨T, hsa.hasAngles, htile⟩
  exact ⟨hall, by simpa using hall 1 0 (by decide)⟩

/-- **Table 1, Row 10 (`main.tex:581`)**:
$(\beta, 2\beta, \pi - 3\beta)$ into $(3, 5, 7)$: $N = 264 m^2$ for all positive
$m \in 5\mathbb{N}_0 + 7\mathbb{N}_0$, smallest $N = 6600$ (at $m = 5$). -/
theorem table1_row10 :
    (∀ u v : ℕ, 0 < 5 * u + 7 * v →
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.beta (2 * tileSetup357.beta)
            (Real.pi - 3 * tileSetup357.beta) ∧
          TilesInto T.closedInterior (264 * (5 * u + 7 * v) ^ 2) 3 5 7) ∧
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.beta (2 * tileSetup357.beta)
            (Real.pi - 3 * tileSetup357.beta) ∧
          TilesInto T.closedInterior 6600 3 5 7 := by
  have hall : ∀ u v : ℕ, 0 < 5 * u + 7 * v →
      ∃ T : Affine.Triangle ℝ Plane,
        HasAngles T tileSetup357.beta (2 * tileSetup357.beta)
            (Real.pi - 3 * tileSetup357.beta) ∧
          TilesInto T.closedInterior (264 * (5 * u + 7 * v) ^ 2) 3 5 7 := by
    intro u v hpos
    have hbase' : ∃ N : ℕ, TilesInto
        (arithmeticTriangle tileSetup357 0 0 ((5 * u + 7 * v : ℕ) : ℝ)
          (Nat.cast_pos.mpr hpos)).closedInterior N
        tileSetup357.a tileSetup357.b tileSetup357.c :=
      ⟨143 * (5 * u + 7 * v) ^ 2, by
        simpa only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] using
          tileSetup357_arithmetic_of_semigroup hpos⟩
    obtain ⟨T, hsa, htile⟩ := tilesInto_tripleAngle_beta tileSetup357 hpos hbase'
    have hN : 3 * (5 * u + 7 * v) ^ 2 * (2 * tileSetup357.a + tileSetup357.b) *
        (tileSetup357.a + tileSetup357.b) = 264 * (5 * u + 7 * v) ^ 2 := by simp; ring
    rw [hN] at htile
    simp only [tileSetup357_a, tileSetup357_b, tileSetup357_c, Nat.cast_ofNat] at htile
    exact ⟨T, hsa.hasAngles, htile⟩
  exact ⟨hall, by simpa using hall 1 0 (by decide)⟩

/-- **Table 1, Row 11 (`main.tex:583–585`)**:
$(\alpha+\beta, \alpha+\beta, \alpha+\beta)$ into the $\pi/3$-angle tile $(5, 8, 7)$:
$N = 40 m^2$ for all $m \ge 6$, smallest $N = 1440$. -/
theorem table1_row11 :
    (∀ m ≥ 6, IsEquiconstructibleWith ((40 * m : ℕ) : ℝ) (40 * m ^ 2) 5 8 7) ∧
      IsEquiconstructibleWith 240 1440 5 8 7 :=
  ⟨altTileSetup587_equilateral.2.1, altTileSetup587_equilateral.2.2⟩

/-! ### Section 7: Conjecture 5 (`main.tex:603–606`) and External Theorem 1 (`main.tex:98–107`) -/

/-- **Conjecture 5 (`\label{conj:trapezoid}`, `main.tex:603–606`)**:
For any tile setup $R = (a, b, c)$ and positive integers $x, y$, the ideal trapezoid
`idealTrapezoid 0 0 x y` can be tiled by $(a, b, c)$ if and only if $x > c^2 - a - b$ and
$a b \mid y$. -/
def IdealTrapezoidIffConjecture (R : TileSetup) : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y →
    ((∃ N : ℕ, TilesInto (idealTrapezoid 0 0 (x : ℝ) (y : ℝ)) N R.a R.b R.c) ↔
      ((R.c : ℤ) ^ 2 - R.a - R.b < (x : ℤ) ∧ R.a * R.b ∣ y))

theorem idealTrapezoidIffConjecture_iff (R : TileSetup) :
    IdealTrapezoidIffConjecture R ↔
      ∀ x y : ℕ, 0 < x → 0 < y →
        ((∃ N : ℕ, TilesInto (idealTrapezoid 0 0 (x : ℝ) (y : ℝ)) N R.a R.b R.c) ↔
          ((R.c : ℤ) ^ 2 - R.a - R.b < (x : ℤ) ∧ R.a * R.b ∣ y)) := by rfl

/-- A triangle with side lengths $(a, b, c)$ has *commensurable sides* (`main.tex:94`) if the ratios
$a / c$ and $b / c$ are both rational. -/
def HasCommensurableSides (a b c : ℝ) : Prop :=
  (∃ q : ℚ, a / c = q) ∧ (∃ q : ℚ, b / c = q)

theorem hasCommensurableSides_iff (a b c : ℝ) :
    HasCommensurableSides a b c ↔ (∃ q : ℚ, a / c = q) ∧ (∃ q : ℚ, b / c = q) := by rfl

/-- A triangle with angles $(\alpha, \beta, \gamma)$ has *commensurable angles* (`main.tex:64`)
if $\alpha / \pi$, $\beta / \pi$, and $\gamma / \pi$ are all rational. -/
def HasCommensurableAngles (α β γ : ℝ) : Prop :=
  (∃ q : ℚ, α / Real.pi = q) ∧ (∃ q : ℚ, β / Real.pi = q) ∧ (∃ q : ℚ, γ / Real.pi = q)

theorem hasCommensurableAngles_iff (α β γ : ℝ) :
    HasCommensurableAngles α β γ ↔
      (∃ q : ℚ, α / Real.pi = q) ∧ (∃ q : ℚ, β / Real.pi = q) ∧ (∃ q : ℚ, γ / Real.pi = q) := by
  rfl

/-- Statement predicate for external **Theorem 1** (`\label{thm:rationality}`,
`\cite[Theorem 1.2]{rationality}`, `main.tex:98–107`), cited without proof from the unrefereed
preprint Michael Beeson and Yan X Zhang, *Rationality of certain triangle tilings*
(`arXiv:2604.01314`, 2026):
if a triangle $T$ tiles into $N$ congruent copies of a non-right triangle $R$ with side lengths
$(a, b, c)$ and incommensurable angles $(\alpha, \beta, \gamma)$ such that $R$ is not similar to
$T$, then $R$ has commensurable sides.

As noted at `main.tex:109`, this external theorem is not used in any constructive proof in
`arXiv:2512.22696v4`; it is recorded solely as a named `Prop` predicate motivating the paper's
integrality standing assumption. -/
def RationalityOfIncommensurableTilingsHypothesis : Prop :=
  ∀ (T R : Affine.Triangle ℝ Plane) (a b c α β γ : ℝ) (N : ℕ),
    0 < a → 0 < b → 0 < c →
    HasSidesAndAngles R a b c α β γ →
    α ≠ Real.pi / 2 → β ≠ Real.pi / 2 → γ ≠ Real.pi / 2 →
    ¬ HasCommensurableAngles α β γ →
    (¬ ∃ k : ℝ, 0 < k ∧ HasSideLengths T (k * a) (k * b) (k * c)) →
    TilesInto T.closedInterior N a b c →
    HasCommensurableSides a b c

theorem rationalityOfIncommensurableTilingsHypothesis_iff :
    RationalityOfIncommensurableTilingsHypothesis ↔
      ∀ (T R : Affine.Triangle ℝ Plane) (a b c α β γ : ℝ) (N : ℕ),
        0 < a → 0 < b → 0 < c →
        HasSidesAndAngles R a b c α β γ →
        α ≠ Real.pi / 2 → β ≠ Real.pi / 2 → γ ≠ Real.pi / 2 →
        ¬ HasCommensurableAngles α β γ →
        (¬ ∃ k : ℝ, 0 < k ∧ HasSideLengths T (k * a) (k * b) (k * c)) →
        TilesInto T.closedInterior N a b c →
        HasCommensurableSides a b c := by rfl

end Papers.arxiv_2512_22696
