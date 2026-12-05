module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles with $2π/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Squarefree
public import Papers.arxiv_2512_22696.Trapezoids

/-!
# Section 3: Equilateral Triangle Tilings by $2\pi/3$- and $\pi/3$-Angle Tiles

This module formalizes Section 3 (`\label{sec:equilateral}`, `main.tex:213–339`) of Yan X Zhang,
*Tiling Triangles With $2\pi/3$ Angles* (`arXiv:2512.22696v4`):

* **Equiconstructibility and area formula (`main.tex:218`)**: `equilateralTriangle`,
  `hasSidesAndAngles_equilateralTriangle`, `IsEquiconstructibleWith`, `IsEquiconstructible`, and
  `IsEquiconstructibleWith.sq_eq_mul_ab` ($N = X^2 / (ab)$, i.e., $X^2 = N \cdot ab$).
* **3-trapezoid equilateral assembly (Figure 5,
  `main.tex:224–230`)**: `tilesInto_equilateralTriangle_of_three_trapezoids` — gluing three ideal
  trapezoids with parameters $(r ab, t ab)$, $(s ab, r ab)$, and $(t ab, s ab)$ via
  oblique-coordinate Euclidean isometries into an equilateral triangle of side $(r + s + t)ab$ with
  $(r + s + t)^2 ab$ tiles.
* **Theorem 4 (`\label{thm:equilateral-construction-1}`, `main.tex:233–240`)**:
  `equiconstructible_mul_ab_of_ge` — for $M = 3 \lceil \frac{c^2 - a - b}{ab} \rceil$ and all
  $m \ge M$, $m ab$ is equiconstructible by $(a, b, c)$ with $m^2 ab$ tiles.
* **Lemma 3 (`\label{lem:squarefree}`, `main.tex:243–249`)**:
  `equiconstructible_dvd_of_squarefree` — if $a$ and $b$ are square-free and integer $X$ is
  equiconstructible by $(a, b, c)$, then $a b \mid X$ ($X = m ab$ and $N = m^2 ab$).
* **Conjectures 1 and 2 (`\label{conj:equilateral}`, `main.tex:251–254`;
  `\label{conj:formal-equilaeral}`, `main.tex:256–261`)** and the **$(3, 5, 7)$ specialization
  (`main.tex:263`, Table 1 Row 1)**.
* **Section 3.2 ($\gamma = \pi/3$ tiles, `main.tex:265–338`)**:
  * **Lemma 4 (`\label{lem:trapezoid-simple-alt}`, `main.tex:269–316`)**:
    `tilesInto_idealTrapezoid_basic_alt` — an ideal trapezoid with $x = c^2$ and $y = ab$ tiles
    into $2c^2 + ab$ copies of $(a, b, c)$ where $c^2 = a^2 + b^2 - ab$ ($c$ faces $\pi/3$).
  * **Theorem 5 (`\label{thm:equilateral-construction-2}`, `main.tex:318–332`)**:
    `equiconstructible_mul_ab_of_ge_alt` — for $M = 3 \lceil \frac{a^2 + b^2 - a - b}{ab} \rceil$
    and all $m \ge M$, $m ab$ is equiconstructible by $(a, b, c)$ with $m^2 ab$ tiles.
  * **Concrete $(5, 8, 7)$ example (`main.tex:334`, Table 1 Row 11: side $240$, $N = 1440$)** and
    **Conjecture 3 (`main.tex:336–338`)**.
-/

public section

open MeasureTheory Module Set EuclideanGeometry
open scoped EuclideanGeometry Real Matrix

namespace Papers.arxiv_2512_22696

/-! ### Section 1: Equilateral Triangles, Equiconstructibility, and Oblique Isometries -/

/-- Canonical planar equilateral triangle of side length $X > 0$ anchored at `oblique ξ₀ η₀`,
with vertices `oblique ξ₀ η₀`, `oblique (ξ₀ + X) η₀`, and `oblique ξ₀ (η₀ + X)`. -/
noncomputable def equilateralTriangle (ξ₀ η₀ X : ℝ) (hX : 0 < X) : Affine.Triangle ℝ Plane :=
  obliqueTriangle ξ₀ η₀ (ξ₀ + X) η₀ ξ₀ (η₀ + X) (by
    have : (ξ₀ + X - ξ₀) * (η₀ + X - η₀) - (η₀ - η₀) * (ξ₀ - ξ₀) = X ^ 2 := by ring
    rw [this]; positivity)

theorem equilateralTriangle_congr {ξ₀ η₀ X₁ X₂ : ℝ} {hX₁ : 0 < X₁} {hX₂ : 0 < X₂}
    (h : X₁ = X₂) :
    equilateralTriangle ξ₀ η₀ X₁ hX₁ = equilateralTriangle ξ₀ η₀ X₂ hX₂ := by
  subst h; rfl

@[simp]
theorem equilateralTriangle_points_zero (ξ₀ η₀ X : ℝ) (hX : 0 < X) :
    (equilateralTriangle ξ₀ η₀ X hX).points 0 = oblique ξ₀ η₀ := by
  simp [equilateralTriangle]

@[simp]
theorem equilateralTriangle_points_one (ξ₀ η₀ X : ℝ) (hX : 0 < X) :
    (equilateralTriangle ξ₀ η₀ X hX).points 1 = oblique (ξ₀ + X) η₀ := by
  simp [equilateralTriangle]

@[simp]
theorem equilateralTriangle_points_two (ξ₀ η₀ X : ℝ) (hX : 0 < X) :
    (equilateralTriangle ξ₀ η₀ X hX).points 2 = oblique ξ₀ (η₀ + X) := by
  simp [equilateralTriangle]

/-- Every `equilateralTriangle ξ₀ η₀ X hX` has all three Euclidean side lengths equal to $X$,
all three interior angles equal to $\pi/3$, and Euclidean area $\frac{\sqrt{3}}{4} X^2$. -/
theorem hasSidesAndAngles_equilateralTriangle (ξ₀ η₀ : ℝ) {X : ℝ} (hX : 0 < X) :
    HasSidesAndAngles (equilateralTriangle ξ₀ η₀ X hX) X X X
      (Real.pi / 3) (Real.pi / 3) (Real.pi / 3) ∧
      (equilateralTriangle ξ₀ η₀ X hX).volume = Real.sqrt 3 / 4 * X ^ 2 := by
  have h12 : dist ((equilateralTriangle ξ₀ η₀ X hX).points 1)
      ((equilateralTriangle ξ₀ η₀ X hX).points 2) = X := by
    simp only [equilateralTriangle, obliqueTriangle_points_one, obliqueTriangle_points_two]
    exact dist_oblique_eq_of_sq hX.le (by ring)
  have h20 : dist ((equilateralTriangle ξ₀ η₀ X hX).points 2)
      ((equilateralTriangle ξ₀ η₀ X hX).points 0) = X := by
    simp only [equilateralTriangle, obliqueTriangle_points_two, obliqueTriangle_points_zero]
    exact dist_oblique_eq_of_sq hX.le (by ring)
  have h01 : dist ((equilateralTriangle ξ₀ η₀ X hX).points 0)
      ((equilateralTriangle ξ₀ η₀ X hX).points 1) = X := by
    simp only [equilateralTriangle, obliqueTriangle_points_zero, obliqueTriangle_points_one]
    exact dist_oblique_eq_of_sq hX.le (by ring)
  have hang : ∀ (i j k : Fin 3),
      dist ((equilateralTriangle ξ₀ η₀ X hX).points i)
        ((equilateralTriangle ξ₀ η₀ X hX).points j) = X →
      dist ((equilateralTriangle ξ₀ η₀ X hX).points k)
        ((equilateralTriangle ξ₀ η₀ X hX).points j) = X →
      dist ((equilateralTriangle ξ₀ η₀ X hX).points i)
        ((equilateralTriangle ξ₀ η₀ X hX).points k) = X →
      ∠ ((equilateralTriangle ξ₀ η₀ X hX).points i)
        ((equilateralTriangle ξ₀ η₀ X hX).points j)
        ((equilateralTriangle ξ₀ η₀ X hX).points k) = Real.pi / 3 := by
    intro i j k hij hkj hik
    refine angle_eq_of_dist_sq hij hkj hik hX hX (by positivity) (by linarith [Real.pi_pos]) ?_
    rw [Real.cos_pi_div_three]; ring
  refine ⟨hasSidesAndAngles_iff.mpr ⟨1, h12, h20, h01,
    hang 1 0 2 (by rw [dist_comm]; exact h01) h20 h12,
    hang 2 1 0 (by rw [dist_comm]; exact h12) h01 h20,
    hang 0 2 1 (by rw [dist_comm]; exact h20) h12 h01⟩, ?_⟩
  rw [equilateralTriangle, volume_obliqueTriangle]
  have : (ξ₀ + X - ξ₀) * (η₀ + X - η₀) - (η₀ - η₀) * (ξ₀ - ξ₀) = X ^ 2 := by ring
  rw [this, abs_of_pos (by positivity)]

/-- Any point `oblique ξ η` with `ξ₀ ≤ ξ`, `η₀ ≤ η`, and `(ξ - ξ₀) + (η - η₀) ≤ X` belongs to
`(equilateralTriangle ξ₀ η₀ X hX).closedInterior`. -/
theorem oblique_mem_equilateralTriangle {ξ₀ η₀ X ξ η : ℝ} (hX : 0 < X)
    (hξ : ξ₀ ≤ ξ) (hη : η₀ ≤ η) (hsum : (ξ - ξ₀) + (η - η₀) ≤ X) :
    oblique ξ η ∈ (equilateralTriangle ξ₀ η₀ X hX).closedInterior := by
  rw [← (equilateralTriangle ξ₀ η₀ X hX).convexHull_eq_closedInterior]
  let α := (ξ - ξ₀) / X
  let β := (η - η₀) / X
  have hα : 0 ≤ α := div_nonneg (by linarith) hX.le
  have hβ : 0 ≤ β := div_nonneg (by linarith) hX.le
  have hαβ : α + β ≤ 1 := by
    dsimp [α, β]; rw [← add_div, div_le_one hX]; exact hsum
  have hαX : α * X = ξ - ξ₀ := div_mul_cancel₀ _ hX.ne'
  have hβX : β * X = η - η₀ := div_mul_cancel₀ _ hX.ne'
  let v := (equilateralTriangle ξ₀ η₀ X hX).points
  have hpt : oblique ξ η = ∑ i : Fin 3, (![1 - α - β, α, β] : Fin 3 → ℝ) i • v i := by
    rw [Fin.sum_univ_three]
    change oblique ξ η = (1 - α - β) • v 0 + α • v 1 + β • v 2
    simp only [v, equilateralTriangle, obliqueTriangle_points_zero, obliqueTriangle_points_one,
      obliqueTriangle_points_two, ← oblique_smul, ← oblique_add]
    congr 1
    · linear_combination -1 * hαX
    · linear_combination -1 * hβX
  rw [hpt]
  refine (convex_convexHull ℝ (Set.range v)).sum_mem (fun i _ ↦ ?_) ?_
    (fun i _ ↦ subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩)
  · fin_cases i <;> dsimp <;> linarith
  · rw [Fin.sum_univ_three]; dsimp; ring

/-- Side length $X > 0$ is **equiconstructible** by $(a, b, c)$ with $N$ tiles (`main.tex:218`) if
an equilateral triangle of side length $X$ tiles into $N$ congruent copies of $(a, b, c)$. -/
def IsEquiconstructibleWith (X : ℝ) (N : ℕ) (a b c : ℝ) : Prop :=
  ∃ hX : 0 < X, TilesInto (equilateralTriangle 0 0 X hX).closedInterior N a b c

@[simp]
theorem isEquiconstructibleWith_iff (X : ℝ) (N : ℕ) (a b c : ℝ) :
    IsEquiconstructibleWith X N a b c ↔
      ∃ hX : 0 < X, TilesInto (equilateralTriangle 0 0 X hX).closedInterior N a b c := by rfl

/-- Side length $X > 0$ is **equiconstructible** by $(a, b, c)$ (`main.tex:218`) if it is
equiconstructible with $N$ tiles for some $N \in \mathbb{N}$. -/
def IsEquiconstructible (X : ℝ) (a b c : ℝ) : Prop :=
  ∃ N : ℕ, IsEquiconstructibleWith X N a b c

@[simp]
theorem isEquiconstructible_iff (X : ℝ) (a b c : ℝ) :
    IsEquiconstructible X a b c ↔ ∃ N : ℕ, IsEquiconstructibleWith X N a b c := by rfl

/-- **Area comparison identity (`main.tex:218`)** for $2\pi/3$-angle tiles: if an equilateral
triangle of side $X$ tiles into $N$ copies of $(a, b, c)$ with $c^2 = a^2 + b^2 + ab$, then
$X^2 = N \cdot a b$ (equivalently $N = X^2 / (ab)$). -/
theorem IsEquiconstructibleWith.sq_eq_mul_ab (R : TileSetup) {X : ℝ} {N : ℕ}
    (h : IsEquiconstructibleWith X N R.a R.b R.c) :
    X ^ 2 = (N : ℝ) * ((R.a : ℝ) * R.b) := by
  rcases h with ⟨hX, htile⟩
  have hvol := htile.measureReal_eq_of_two_pi_div_three R.a_pos_real R.b_pos_real
    R.law_of_cosines_real
  rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
    (hasSidesAndAngles_equilateralTriangle 0 0 hX).2] at hvol
  have h3 : (0 : ℝ) < Real.sqrt 3 / 4 := by positivity
  nlinarith

/-- **Area comparison identity (`main.tex:218, 319`)** for $\pi/3$-angle tiles: if an equilateral
triangle of side $X$ tiles into $N$ copies of $(a, b, c)$ with $c^2 = a^2 + b^2 - ab$, then
$X^2 = N \cdot a b$. -/
theorem IsEquiconstructibleWith.sq_eq_mul_ab_alt (R : AltTileSetup) {X : ℝ} {N : ℕ}
    (h : IsEquiconstructibleWith X N R.a R.b R.c) :
    X ^ 2 = (N : ℝ) * ((R.a : ℝ) * R.b) := by
  rcases h with ⟨hX, htile⟩
  have hvol := htile.measureReal_eq_of_pi_div_three R.a_pos_real R.b_pos_real
    R.law_of_cosines_real
  rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
    (hasSidesAndAngles_equilateralTriangle 0 0 hX).2] at hvol
  have h3 : (0 : ℝ) < Real.sqrt 3 / 4 := by positivity
  nlinarith

/-- Any distance-preserving affine equivalence $e : \mathrm{Plane} \simeqᵃ[\mathbb{R}]
\mathrm{Plane}$ transports a triangle tiling `TilesInto S N a b c` to `TilesInto (e '' S) N a b c`.
-/
theorem TilesInto.image_affineEquiv_isometry {S : Set Plane} {N : ℕ} {a b c : ℝ}
    (h : TilesInto S N a b c) (e : Plane ≃ᵃ[ℝ] Plane)
    (hiso : ∀ x y : Plane, dist (e x) (e y) = dist x y) :
    TilesInto (e '' S) N a b c := by
  classical
  rcases tilesInto_iff.mp h with ⟨D, hD, hcard, hside⟩
  have hinj : Function.Injective (fun t : Affine.Triangle ℝ Plane ↦
      t.map e.toAffineMap (fun _ _ h ↦ e.injective h)) := fun t₁ t₂ heq ↦
    Affine.Simplex.ext fun i ↦ e.injective
      (congrArg (fun t : Affine.Triangle ℝ Plane ↦ t.points i) heq)
  refine tilesInto_iff.mpr
    ⟨D.image (fun t ↦ t.map e.toAffineMap (fun _ _ h ↦ e.injective h)),
      hD.image_affineEquiv e, by rw [Finset.card_image_of_injective _ hinj, hcard],
      fun s hs ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hs
  rcases hasSideLengths_iff.mp (hside t ht) with ⟨σ, ha, hb, hc⟩
  refine hasSideLengths_iff.mpr ⟨σ, ?_, ?_, ?_⟩
  · change dist (e (t.points (σ 1))) (e (t.points (σ 2))) = a
    rw [hiso, ha]
  · change dist (e (t.points (σ 2))) (e (t.points (σ 0))) = b
    rw [hiso, hb]
  · change dist (e (t.points (σ 0))) (e (t.points (σ 1))) = c
    rw [hiso, hc]

private lemma obliqueXi_add (p q : Plane) :
    obliqueXi (p + q) = obliqueXi p + obliqueXi q := by
  conv_lhs =>
    rw [← oblique_obliqueXi_obliqueEta p, ← oblique_obliqueXi_obliqueEta q, ← oblique_add,
      obliqueXi_oblique]

private lemma obliqueEta_add (p q : Plane) :
    obliqueEta (p + q) = obliqueEta p + obliqueEta q := by
  conv_lhs =>
    rw [← oblique_obliqueXi_obliqueEta p, ← oblique_obliqueXi_obliqueEta q, ← oblique_add,
      obliqueEta_oblique]

private lemma obliqueXi_smul (c : ℝ) (p : Plane) :
    obliqueXi (c • p) = c * obliqueXi p := by
  conv_lhs =>
    rw [← oblique_obliqueXi_obliqueEta p, ← oblique_smul, obliqueXi_oblique]

private lemma obliqueEta_smul (c : ℝ) (p : Plane) :
    obliqueEta (c • p) = c * obliqueEta p := by
  conv_lhs =>
    rw [← oblique_obliqueXi_obliqueEta p, ← oblique_smul, obliqueEta_oblique]

/-- The involutive oblique coordinate reflection $(\xi, \eta) \mapsto (\eta, \xi)$ as a linear
equivalence on `Plane`. -/
noncomputable def obliqueSwapLinearEquiv : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p ↦ oblique (obliqueEta p) (obliqueXi p)
      map_add' := fun p q ↦ by
        rw [obliqueEta_add, obliqueXi_add, oblique_add]
      map_smul' := fun c p ↦ by
        rw [RingHom.id_apply, obliqueEta_smul, obliqueXi_smul, oblique_smul] }
  LinearEquiv.ofInvolutive f fun p ↦ by
    change oblique (obliqueEta (oblique (obliqueEta p) (obliqueXi p)))
      (obliqueXi (oblique (obliqueEta p) (obliqueXi p))) = p
    rw [obliqueEta_oblique, obliqueXi_oblique, oblique_obliqueXi_obliqueEta]

/-- The involutive oblique coordinate reflection $(\xi, \eta) \mapsto (\eta, \xi)$ as an affine
equivalence on `Plane`. -/
noncomputable def obliqueSwap : Plane ≃ᵃ[ℝ] Plane :=
  obliqueSwapLinearEquiv.toAffineEquiv

@[simp]
theorem obliqueSwap_oblique (ξ η : ℝ) :
    obliqueSwap (oblique ξ η) = oblique η ξ := by
  change oblique (obliqueEta (oblique ξ η)) (obliqueXi (oblique ξ η)) = oblique η ξ
  rw [obliqueEta_oblique, obliqueXi_oblique]

theorem dist_obliqueSwap (p q : Plane) :
    dist (obliqueSwap p) (obliqueSwap q) = dist p q := by
  let ξ₁ := obliqueXi p; let η₁ := obliqueEta p
  let ξ₂ := obliqueXi q; let η₂ := obliqueEta q
  have hp : p = oblique ξ₁ η₁ := (oblique_obliqueXi_obliqueEta p).symm
  have hq : q = oblique ξ₂ η₂ := (oblique_obliqueXi_obliqueEta q).symm
  rw [hp, hq, obliqueSwap_oblique, obliqueSwap_oblique]
  refine dist_oblique_eq_of_sq dist_nonneg ?_
  rw [dist_oblique_sq]; ring

/-- The involutive oblique coordinate transformation $(\xi, \eta) \mapsto (\xi, -\xi - \eta)$ as a
linear equivalence on `Plane`. -/
noncomputable def obliqueShearLinearEquiv : Plane ≃ₗ[ℝ] Plane :=
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p ↦ oblique (obliqueXi p) (-obliqueXi p - obliqueEta p)
      map_add' := fun p q ↦ by
        rw [obliqueXi_add, obliqueEta_add, ← oblique_add]
        congr 1; ring
      map_smul' := fun c p ↦ by
        rw [RingHom.id_apply, obliqueXi_smul, obliqueEta_smul, ← oblique_smul]
        congr 1; ring }
  LinearEquiv.ofInvolutive f fun p ↦ by
    change oblique (obliqueXi (oblique (obliqueXi p) (-obliqueXi p - obliqueEta p)))
      (-obliqueXi (oblique (obliqueXi p) (-obliqueXi p - obliqueEta p)) -
        obliqueEta (oblique (obliqueXi p) (-obliqueXi p - obliqueEta p))) = p
    rw [obliqueXi_oblique, obliqueEta_oblique,
      show -obliqueXi p - (-obliqueXi p - obliqueEta p) = obliqueEta p by ring,
      oblique_obliqueXi_obliqueEta]

/-- The involutive oblique coordinate transformation $(\xi, \eta) \mapsto (\xi, X - \xi - \eta)$ as
an affine equivalence on `Plane`. -/
noncomputable def obliqueFlipEta (X : ℝ) : Plane ≃ᵃ[ℝ] Plane :=
  obliqueShearLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (oblique 0 X))

@[simp]
theorem obliqueFlipEta_oblique (X ξ η : ℝ) :
    obliqueFlipEta X (oblique ξ η) = oblique ξ (X - ξ - η) := by
  change oblique (obliqueXi (oblique ξ η)) (-obliqueXi (oblique ξ η) - obliqueEta (oblique ξ η)) +ᵥ
    oblique 0 X = oblique ξ (X - ξ - η)
  rw [obliqueXi_oblique, obliqueEta_oblique, vadd_eq_add, ← oblique_add]
  congr 1 <;> ring

theorem dist_obliqueFlipEta (X : ℝ) (p q : Plane) :
    dist (obliqueFlipEta X p) (obliqueFlipEta X q) = dist p q := by
  let ξ₁ := obliqueXi p; let η₁ := obliqueEta p
  let ξ₂ := obliqueXi q; let η₂ := obliqueEta q
  have hp : p = oblique ξ₁ η₁ := (oblique_obliqueXi_obliqueEta p).symm
  have hq : q = oblique ξ₂ η₂ := (oblique_obliqueXi_obliqueEta q).symm
  rw [hp, hq, obliqueFlipEta_oblique, obliqueFlipEta_oblique]
  refine dist_oblique_eq_of_sq dist_nonneg ?_
  rw [dist_oblique_sq]; ring

/-! ### Section 2: Figure 5 — 3-Trapezoid Assembly -/

/-- **Figure 5 (`\label{fig:equilateral-construction-1}`, `main.tex:224–230`)**:
If for positive reals $u, v, w > 0$ (representing $r \cdot ab, s \cdot ab, t \cdot ab$), the three
ideal trapezoids with side pairs $(u, w)$, $(v, u)$, and $(w, v)$ tile into $N_1, N_2, N_3$ copies
of $(a, b, c)$ (where each tile has area $\frac{\sqrt{3}}{4} a b$ and $N_1 + N_2 + N_3 > 0$), then
the equilateral triangle of side $u + v + w$ tiles into $N_1 + N_2 + N_3$ copies of $(a, b, c)$. -/
theorem tilesInto_equilateralTriangle_of_three_trapezoids {u v w a b c : ℝ} {N₁ N₂ N₃ : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (h₁ : TilesInto (idealTrapezoid v 0 u w) N₁ a b c)
    (h₂ : TilesInto (idealTrapezoid 0 0 v u) N₂ a b c)
    (h₃ : TilesInto (idealTrapezoid 0 0 w v) N₃ a b c)
    (hN_pos : 0 < N₁ + N₂ + N₃) :
    TilesInto (equilateralTriangle 0 0 (u + v + w) (by positivity)).closedInterior
      (N₁ + N₂ + N₃) a b c := by
  let X := u + v + w
  have hX : 0 < X := by positivity
  let T := equilateralTriangle 0 0 X hX
  let R₁ := idealTrapezoid v 0 u w
  let R₂ := convexHull ℝ
    ({oblique 0 X, oblique (v + u) w, oblique v w, oblique 0 (v + w)} : Set Plane)
  let R₃ := convexHull ℝ
    ({oblique 0 0, oblique 0 (w + v), oblique v w, oblique v 0} : Set Plane)
  have hR₂_eq : obliqueFlipEta X '' idealTrapezoid 0 0 v u = R₂ := by
    change (obliqueFlipEta X).toAffineMap '' idealTrapezoid 0 0 v u = R₂
    rw [idealTrapezoid_def, (obliqueFlipEta X).toAffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, AffineEquiv.coe_toAffineMap,
      obliqueFlipEta_oblique, zero_add]
    dsimp [R₂, X]
    congr 1; ext p; simp only [mem_insert_iff, mem_singleton_iff]
    constructor <;> rintro (rfl | rfl | rfl | rfl)
    · exact Or.inl (by congr 1; ring)
    · exact Or.inr (Or.inl (by congr 1; ring))
    · exact Or.inr (Or.inr (Or.inl (by congr 1; ring)))
    · exact Or.inr (Or.inr (Or.inr (by congr 1; ring)))
    · exact Or.inl (by congr 1; ring)
    · exact Or.inr (Or.inl (by congr 1; ring))
    · exact Or.inr (Or.inr (Or.inl (by congr 1; ring)))
    · exact Or.inr (Or.inr (Or.inr (by congr 1; ring)))
  have hR₃_eq : obliqueSwap '' idealTrapezoid 0 0 w v = R₃ := by
    change obliqueSwap.toAffineMap '' idealTrapezoid 0 0 w v = R₃
    rw [idealTrapezoid_def, obliqueSwap.toAffineMap.image_convexHull]
    simp only [Set.image_insert_eq, Set.image_singleton, AffineEquiv.coe_toAffineMap,
      obliqueSwap_oblique, zero_add]
    rfl
  have ht₂ : TilesInto R₂ N₂ a b c := by
    rw [← hR₂_eq]
    exact h₂.image_affineEquiv_isometry (obliqueFlipEta X) (dist_obliqueFlipEta X)
  have ht₃ : TilesInto R₃ N₃ a b c := by
    rw [← hR₃_eq]
    exact h₃.image_affineEquiv_isometry obliqueSwap dist_obliqueSwap
  have hvol₁ : volume.real R₁ = (N₁ : ℝ) * (Real.sqrt 3 / 4 * (a * b)) := by
    rcases tilesInto_iff.mp h₁ with ⟨D, hD, hcard, hside⟩
    rw [← hD.sum_volume_eq_measureReal,
      Finset.sum_congr rfl (fun t ht ↦ hvol_tile t (hside t ht)),
      Finset.sum_const, hcard, nsmul_eq_mul]
  have hvol₂ : volume.real (idealTrapezoid 0 0 v u) = (N₂ : ℝ) * (Real.sqrt 3 / 4 * (a * b)) := by
    rcases tilesInto_iff.mp h₂ with ⟨D, hD, hcard, hside⟩
    rw [← hD.sum_volume_eq_measureReal,
      Finset.sum_congr rfl (fun t ht ↦ hvol_tile t (hside t ht)),
      Finset.sum_const, hcard, nsmul_eq_mul]
  have hvol₃ : volume.real (idealTrapezoid 0 0 w v) = (N₃ : ℝ) * (Real.sqrt 3 / 4 * (a * b)) := by
    rcases tilesInto_iff.mp h₃ with ⟨D, hD, hcard, hside⟩
    rw [← hD.sum_volume_eq_measureReal,
      Finset.sum_congr rfl (fun t ht ↦ hvol_tile t (hside t ht)),
      Finset.sum_const, hcard, nsmul_eq_mul]
  have hconv_T : Convex ℝ T.closedInterior :=
    T.convexHull_eq_closedInterior ▸ convex_convexHull ℝ _
  refine tilesInto_of_ternary_partition hconv_T T.isClosed_closedInterior
    T.isCompact_closedInterior.isBounded hvol_tile hN_pos ?_ ?_ ?_ ?_ ?_ ?_ h₁ ht₂ ht₃ ?_
  · rw [idealTrapezoid_def]
    refine convexHull_min ?_ hconv_T
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_equilateralTriangle hX ?_ ?_ ?_ <;> linarith
  · refine convexHull_min ?_ hconv_T
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_equilateralTriangle hX ?_ ?_ ?_ <;> linarith
  · refine convexHull_min ?_ hconv_T
    rintro _ (rfl | rfl | rfl | rfl) <;>
      refine oblique_mem_equilateralTriangle hX ?_ ?_ ?_ <;> linarith
  · rw [idealTrapezoid_def]
    refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 0 1) w
      ?_ ⟨oblique v 0, by simp, by simp; linarith⟩ ?_
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp [X] <;> linarith
  · rw [idealTrapezoid_def]
    refine (disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 1 0) v
      ?_ ⟨oblique 0 0, by simp [-oblique_zero_zero],
        by simp [-oblique_zero_zero]; linarith⟩ ?_).symm
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp [-oblique_zero_zero] <;> linarith
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp <;> linarith
  · refine (disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm 1 1) (v + w)
      ?_ ⟨oblique 0 0, by simp [-oblique_zero_zero],
        by simp [-oblique_zero_zero]; linarith⟩ ?_).symm
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp [-oblique_zero_zero] <;> linarith
    · rintro _ (rfl | rfl | rfl | rfl) <;> simp [X] <;> linarith
  · rw [← Affine.Simplex.volume_eq_volume_real_closedInterior finrank_euclideanSpace_fin,
      (hasSidesAndAngles_equilateralTriangle 0 0 hX).2, Nat.cast_add, Nat.cast_add,
      add_mul, add_mul, ← hvol₁, ← hvol₂, ← hvol₃,
      measureReal_idealTrapezoid v 0 hu hw, measureReal_idealTrapezoid 0 0 hv hu,
      measureReal_idealTrapezoid 0 0 hw hv]
    dsimp [X]; ring

/-! ### Section 3: Theorem 4, Lemma 3, Conjectures 1–2, and $(3,5,7)$ -/

/-- For coprime integers $a, b \ge 2$, $ab$ never divides $a^2 + b^2 - a - b$, so any multiple
$r ab$ that is $\ge a^2 + b^2 - a - b$ is strictly greater than $a^2 + b^2 - a - b$. -/
theorem not_dvd_sq_add_sq_sub_add {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) :
    ¬ (a * b ∣ a ^ 2 + b ^ 2 - a - b) := by
  intro hdvd
  have h_id : a ^ 2 + b ^ 2 - a - b = a * (a - 1) + b * (b - 1) := by
    have h1 : a ≤ a ^ 2 := by nlinarith
    have h2 : b ≤ b ^ 2 := by nlinarith
    have ha1 : 1 ≤ a := by omega
    have hb1 : 1 ≤ b := by omega
    have h3 : a * (a - 1) = a ^ 2 - a := by zify [ha1, h1]; ring
    have h4 : b * (b - 1) = b ^ 2 - b := by zify [hb1, h2]; ring
    omega
  rw [h_id] at hdvd
  have ha_dvd_sum : a ∣ a * (a - 1) + b * (b - 1) := dvd_trans ⟨b, rfl⟩ hdvd
  have ha_dvd_b : a ∣ b * (b - 1) := (Nat.dvd_add_right ⟨a - 1, rfl⟩).mp ha_dvd_sum
  have ha_dvd_bm1 : a ∣ b - 1 := hcop.dvd_of_dvd_mul_left ha_dvd_b
  have ha_le : a ≤ b - 1 := Nat.le_of_dvd (by omega) ha_dvd_bm1
  have hb_dvd_sum : b ∣ a * (a - 1) + b * (b - 1) := dvd_trans ⟨a, mul_comm a b⟩ hdvd
  have hb_dvd_a : b ∣ a * (a - 1) := (Nat.dvd_add_left ⟨b - 1, rfl⟩).mp hb_dvd_sum
  have hb_dvd_am1 : b ∣ a - 1 := hcop.symm.dvd_of_dvd_mul_left hb_dvd_a
  have hb_le : b ≤ a - 1 := Nat.le_of_dvd (by omega) hb_dvd_am1
  omega

/-- Ceiling threshold $M = 3 \lceil \frac{c^2 - a - b}{ab} \rceil$ from **Theorem 4
(`\label{thm:equilateral-construction-1}`, `main.tex:234`)**. -/
def equilateralThreshold (R : TileSetup) : ℕ :=
  3 * ((R.c ^ 2 - R.a - R.b + R.a * R.b - 1) / (R.a * R.b))

theorem equilateralThreshold_def (R : TileSetup) :
    equilateralThreshold R =
      3 * ((R.c ^ 2 - R.a - R.b + R.a * R.b - 1) / (R.a * R.b)) := by rfl

private lemma lt_mul_ab_of_ge_ceil (R : TileSetup) {r : ℕ}
    (hr : (R.c ^ 2 - R.a - R.b + R.a * R.b - 1) / (R.a * R.b) ≤ r) :
    (R.c : ℤ) ^ 2 - R.a - R.b < ((r * (R.a * R.b) : ℕ) : ℤ) := by
  let K := R.c ^ 2 - R.a - R.b
  let D := R.a * R.b
  have hD_pos : 0 < D := Nat.mul_pos R.ha R.hb
  have hK_eq : K = R.a ^ 2 + R.b ^ 2 - R.a - R.b + D := by
    dsimp [K, D]
    have hlaw := R.law_of_cosines
    have ha := R.two_le_a; have hb := R.two_le_b
    have : R.a + R.b ≤ R.a ^ 2 + R.b ^ 2 := by nlinarith
    omega
  have hnot_dvd : ¬ (D ∣ K) := by
    rw [hK_eq, Nat.dvd_add_self_right]
    exact not_dvd_sq_add_sq_sub_add R.two_le_a R.two_le_b R.coprime_ab
  have hmod_pos : 0 < K % D :=
    Nat.pos_of_ne_zero fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
  have hdiv_le : K / D + 1 ≤ (K + D - 1) / D := by
    have h1 : (K / D + 1) * D ≤ K + D - 1 := by
      have hdiv := Nat.div_add_mod K D
      have hmul : (K / D + 1) * D = D * (K / D) + D := by ring
      omega
    exact (Nat.le_div_iff_mul_le hD_pos).mpr h1
  have hr_ge : K / D + 1 ≤ r := le_trans hdiv_le hr
  have hK_lt : K < r * D := by
    have h1 : K < (K / D + 1) * D := by
      have hdiv := Nat.div_add_mod K D
      have hlt := Nat.mod_lt K hD_pos
      nlinarith
    have h2 : (K / D + 1) * D ≤ r * D := Nat.mul_le_mul_right D hr_ge
    omega
  have hK_z : (R.c : ℤ) ^ 2 - R.a - R.b = (K : ℤ) := by
    dsimp [K]
    have hlaw := R.law_of_cosines
    have ha := R.two_le_a; have hb := R.two_le_b
    have h1 : R.a ≤ R.c ^ 2 := by nlinarith
    have h2 : R.b ≤ R.c ^ 2 - R.a := by omega
    zify [h1, h2]
  rw [hK_z]
  exact_mod_cast hK_lt

/-- **Theorem 4 (`\label{thm:equilateral-construction-1}`, `main.tex:233–240`)**:
Let $M = 3 \lceil \frac{c^2 - a - b}{ab} \rceil$ (`equilateralThreshold R`). Then for all integers
$m \ge M$, $m ab$ is equiconstructible by $(a, b, c)$, giving an $m^2 ab$-tiling of the equilateral
triangle of side $m ab$. -/
theorem equiconstructible_mul_ab_of_ge (R : TileSetup) {m : ℕ}
    (hm : equilateralThreshold R ≤ m) :
    IsEquiconstructibleWith ((m * (R.a * R.b) : ℕ) : ℝ) (m ^ 2 * (R.a * R.b)) R.a R.b R.c := by
  let r₀ := (R.c ^ 2 - R.a - R.b + R.a * R.b - 1) / (R.a * R.b)
  have hr₀_pos : 0 < r₀ := by
    have hr₀_gt := lt_mul_ab_of_ge_ceil R (le_refl r₀)
    have hlaw_z : (R.c : ℤ) ^ 2 = (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 + (R.a : ℤ) * R.b := by
      exact_mod_cast R.law_of_cosines
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
    have hpos_z : (0 : ℤ) < ((r₀ * (R.a * R.b) : ℕ) : ℤ) := by nlinarith
    have hpos_n : 0 < r₀ * (R.a * R.b) := by exact_mod_cast hpos_z
    exact Nat.pos_of_mul_pos_right hpos_n
  have hm_ge : 3 * r₀ ≤ m := hm
  let r := r₀
  let s := r₀
  let t := m - 2 * r₀
  have hr_ge : r₀ ≤ r := le_refl _
  have hs_ge : r₀ ≤ s := le_refl _
  have ht_ge : r₀ ≤ t := by omega
  have hr_pos : 0 < r := hr₀_pos
  have hs_pos : 0 < s := hr₀_pos
  have ht_pos : 0 < t := lt_of_lt_of_le hr₀_pos ht_ge
  have hsum : r + s + t = m := by omega
  have h₁ := tilesInto_idealTrapezoid R (lt_mul_ab_of_ge_ceil R hr_ge) ht_pos
    ((s * (R.a * R.b) : ℕ) : ℝ) 0
  have h₂ := tilesInto_idealTrapezoid R (lt_mul_ab_of_ge_ceil R hs_ge) hr_pos 0 0
  have h₃ := tilesInto_idealTrapezoid R (lt_mul_ab_of_ge_ceil R ht_ge) hs_pos 0 0
  have hab_pos : 0 < R.a * R.b := Nat.mul_pos R.ha R.hb
  have hX_pos : (0 : ℝ) < ((m * (R.a * R.b) : ℕ) : ℝ) := by
    have : 0 < m * (R.a * R.b) := Nat.mul_pos (by omega) hab_pos
    exact_mod_cast this
  refine ⟨hX_pos, ?_⟩
  have hN_eq :
      (2 * t * (r * (R.a * R.b)) + t ^ 2 * (R.a * R.b)) +
      (2 * r * (s * (R.a * R.b)) + r ^ 2 * (R.a * R.b)) +
      (2 * s * (t * (R.a * R.b)) + s ^ 2 * (R.a * R.b)) =
      m ^ 2 * (R.a * R.b) := by
    rw [← hsum]; ring
  have hX_eq : ((m * (R.a * R.b) : ℕ) : ℝ) =
      ((r * (R.a * R.b) : ℕ) : ℝ) + ((s * (R.a * R.b) : ℕ) : ℝ) +
        ((t * (R.a * R.b) : ℕ) : ℝ) := by
    rw [← hsum]; push_cast; ring
  have hu_pos : (0 : ℝ) < ((r * (R.a * R.b) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hr_pos hab_pos
  have hv_pos : (0 : ℝ) < ((s * (R.a * R.b) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hs_pos hab_pos
  have hw_pos : (0 : ℝ) < ((t * (R.a * R.b) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos ht_pos hab_pos
  rw [equilateralTriangle_congr (hX₂ := by positivity) hX_eq, ← hN_eq]
  refine tilesInto_equilateralTriangle_of_three_trapezoids hu_pos hv_pos hw_pos
    (fun tri htri ↦ htri.volume_eq_of_two_pi_div_three R.a_pos_real R.b_pos_real
      R.law_of_cosines_real) ?_ ?_ ?_ (by positivity)
  · simpa only [Nat.cast_mul] using h₁
  · simpa only [Nat.cast_mul] using h₂
  · simpa only [Nat.cast_mul] using h₃

/-- Elementary square-free divisibility helper: if $d$ is square-free and $d \mid X^2$, then
$d \mid X$. -/
theorem dvd_of_squarefree_of_dvd_sq {d X : ℕ} (hd : Squarefree d) (hdvd : d ∣ X ^ 2) :
    d ∣ X := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · rw [zero_dvd_iff, sq_eq_zero_iff] at hdvd
    rw [hdvd]
  · let g := Nat.gcd d X
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left X hd_pos
    let d' := d / g
    let X' := X / g
    have hd_eq : g * d' = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d X)
    have hX_eq : g * X' = X := Nat.mul_div_cancel' (Nat.gcd_dvd_right d X)
    have hcop : Nat.Coprime d' X' := Nat.coprime_div_gcd_div_gcd hg_pos
    have hdvd' : g * d' ∣ g * (g * X' ^ 2) := by
      have h1 : g * (g * X' ^ 2) = X ^ 2 := by rw [← hX_eq]; ring
      rwa [hd_eq, h1]
    have hd'_dvd_mul : d' ∣ g * X' ^ 2 := (Nat.mul_dvd_mul_iff_left hg_pos).mp hdvd'
    have hd'_dvd_g : d' ∣ g := (hcop.pow_right 2).dvd_of_dvd_mul_right hd'_dvd_mul
    have hsq_dvd : d' * d' ∣ d := by
      rw [← hd_eq]
      exact Nat.mul_dvd_mul_right hd'_dvd_g d'
    have hunit : IsUnit d' := hd d' hsq_dvd
    have hd'_one : d' = 1 := Nat.isUnit_iff.mp hunit
    rw [← hd_eq, hd'_one, mul_one]
    exact Nat.gcd_dvd_right d X

/-- **Lemma 3 (`\label{lem:squarefree}`, `main.tex:243–249`)**:
If $a$ and $b$ are square-free and an integer $X$ is equiconstructible by $(a, b, c)$, then
$X = m ab$ for some positive integer $m$ (and the number of tiles is $N = m^2 ab$). -/
theorem equiconstructible_dvd_of_squarefree (R : TileSetup) (ha : Squarefree R.a)
    (hb : Squarefree R.b) {X N : ℕ}
    (h : IsEquiconstructibleWith (X : ℝ) N R.a R.b R.c) :
    ∃ m : ℕ, 0 < m ∧ X = m * (R.a * R.b) ∧ N = m ^ 2 * (R.a * R.b) := by
  have hsq_real := h.sq_eq_mul_ab R
  have hsq : X ^ 2 = N * (R.a * R.b) := by exact_mod_cast hsq_real
  have hab_sq : Squarefree (R.a * R.b) := (Nat.squarefree_mul R.coprime_ab).mpr ⟨ha, hb⟩
  have hdvd : R.a * R.b ∣ X := dvd_of_squarefree_of_dvd_sq hab_sq ⟨N, by linarith⟩
  rcases hdvd with ⟨m, hm_eq⟩
  have hX_pos : 0 < X := by exact_mod_cast h.1
  have hm_pos : 0 < m := by
    by_contra hm0; rw [Nat.eq_zero_of_not_pos hm0, mul_zero] at hm_eq; omega
  have hab_pos : 0 < R.a * R.b := Nat.mul_pos R.ha R.hb
  have hN_eq : N = m ^ 2 * (R.a * R.b) := by
    apply Nat.eq_of_mul_eq_mul_right hab_pos
    calc
      N * (R.a * R.b) = X ^ 2 := hsq.symm
      _ = (R.a * R.b * m) ^ 2 := by rw [hm_eq]
      _ = m ^ 2 * (R.a * R.b) * (R.a * R.b) := by ring
  exact ⟨m, hm_pos, by linarith, hN_eq⟩

/-- **Conjecture 1 (`\label{conj:equilateral}`, `main.tex:251–254`)**:
All equiconstructible integer side lengths $X$ for a tile $R = (a, b, c)$ are divisible by $a b$. -/
def EquilateralDivisibilityConjecture (R : TileSetup) : Prop :=
  ∀ X : ℕ, IsEquiconstructible (X : ℝ) R.a R.b R.c → R.a * R.b ∣ X

@[simp]
theorem equilateralDivisibilityConjecture_iff (R : TileSetup) :
    EquilateralDivisibilityConjecture R ↔
      ∀ X : ℕ, IsEquiconstructible (X : ℝ) R.a R.b R.c → R.a * R.b ∣ X := by rfl

/-- **Conjecture 2 (`\label{conj:formal-equilaeral}`, `main.tex:256–261`)**:
For an integer-sided tile $R = (a, b, c)$ with $\gamma = 2\pi/3$, the set of tile counts $N$ of
equilateral triangle tilings by $R$ is $\{m^2 ab \mid m \ge M\}$ where
$M = 3 \lceil \frac{c^2 - a - b}{ab} \rceil$. -/
def EquilateralTileCountConjecture (R : TileSetup) : Prop :=
  ∀ N : ℕ, (∃ X : ℕ, IsEquiconstructibleWith (X : ℝ) N R.a R.b R.c) ↔
    ∃ m : ℕ, equilateralThreshold R ≤ m ∧ N = m ^ 2 * (R.a * R.b)

@[simp]
theorem equilateralTileCountConjecture_iff (R : TileSetup) :
    EquilateralTileCountConjecture R ↔
      ∀ N : ℕ, (∃ X : ℕ, IsEquiconstructibleWith (X : ℝ) N R.a R.b R.c) ↔
        ∃ m : ℕ, equilateralThreshold R ≤ m ∧ N = m ^ 2 * (R.a * R.b) := by rfl

/-- By **Lemma 3**, **Conjecture 1** holds
unconditionally whenever $a$ and $b$ are square-free. -/
theorem equilateralDivisibilityConjecture_of_squarefree (R : TileSetup) (ha : Squarefree R.a)
    (hb : Squarefree R.b) :
    EquilateralDivisibilityConjecture R := by
  intro X ⟨N, hN⟩
  obtain ⟨m, _, rfl, _⟩ := equiconstructible_dvd_of_squarefree R ha hb hN
  exact ⟨m, mul_comm _ _⟩

/-- The canonical $(3, 5, 7)$ tile setup (`main.tex:263`, Table 1 Rows 1–10). -/
def tileSetup357 : TileSetup where
  a := 3
  b := 5
  c := 7
  ha := by decide
  hb := by decide
  hc := by decide
  coprime_ab := by decide
  law_of_cosines := by decide

@[simp] theorem tileSetup357_a : tileSetup357.a = 3 := by rfl
@[simp] theorem tileSetup357_b : tileSetup357.b = 5 := by rfl
@[simp] theorem tileSetup357_c : tileSetup357.c = 7 := by rfl

/-- Concrete specialization of **Theorem 4** and **Lemma 3** to $R = (3, 5, 7)$ (`main.tex:263`,
Table 1 Row 1): $M = 9$, every $15 m$ for $m \ge 9$ ($X \ge 135$) is equiconstructible by
$(3, 5, 7)$ with $15 m^2$ tiles (giving $N = 1215$ at $m = 9$), and every equiconstructible integer
$X$ for $(3, 5, 7)$ is a multiple of $15$. -/
theorem tileSetup357_equilateral :
    equilateralThreshold tileSetup357 = 9 ∧
      (∀ m ≥ 9, IsEquiconstructibleWith ((15 * m : ℕ) : ℝ) (15 * m ^ 2) 3 5 7) ∧
      IsEquiconstructibleWith 135 1215 3 5 7 ∧
      EquilateralDivisibilityConjecture tileSetup357 := by
  have hM : equilateralThreshold tileSetup357 = 9 := by decide
  have h3_sq : Squarefree (3 : ℕ) := Prime.squarefree (Nat.prime_iff.mp (by decide))
  have h5_sq : Squarefree (5 : ℕ) := Prime.squarefree (Nat.prime_iff.mp (by decide))
  refine ⟨hM, fun m hm ↦ ?_, ?_,
    equilateralDivisibilityConjecture_of_squarefree tileSetup357 h3_sq h5_sq⟩
  · have h := equiconstructible_mul_ab_of_ge tileSetup357 (m := m) (by rw [hM]; exact hm)
    dsimp [tileSetup357] at h
    have h1 : m * (3 * 5) = 15 * m := by ring
    have h2 : m ^ 2 * (3 * 5) = 15 * m ^ 2 := by ring
    rwa [h1, h2] at h
  · have h := equiconstructible_mul_ab_of_ge tileSetup357 (m := 9) (by rw [hM])
    dsimp [tileSetup357] at h
    exact h

/-! ### Section 4: Section 3.2 (`main.tex:265–338`) — Tiles with a $\pi/3$ Angle -/

/-- In any `AltTileSetup` ($c^2 = a^2 + b^2 - ab$ with $a, b, c > 0$ and $a \neq b$), we have
$2 \le a$ (since $a = 1, b \ge 2$ would place $c^2 = b^2 - b + 1$ strictly between $(b-1)^2$ and
$b^2$). -/
theorem AltTileSetup.two_le_a (R : AltTileSetup) : 2 ≤ R.a := by
  by_contra hlt
  have ha1 : R.a = 1 := by have := R.ha; omega
  have hb2 : 2 ≤ R.b := by have := R.hb; have := R.a_ne_b; omega
  have hlaw := R.law_of_cosines
  have h1 : ((R.b - 1 : ℕ) : ℤ) ^ 2 < (R.c : ℤ) ^ 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast hb2
    have : (R.a : ℤ) = 1 := by exact_mod_cast ha1
    nlinarith
  have h2 : (R.c : ℤ) ^ 2 < (R.b : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast hb2
    have : (R.a : ℤ) = 1 := by exact_mod_cast ha1
    nlinarith
  have h1_n : (R.b - 1) ^ 2 < R.c ^ 2 := by exact_mod_cast h1
  have h2_n : R.c ^ 2 < R.b ^ 2 := by exact_mod_cast h2
  have hlt1 : R.b - 1 < R.c := by nlinarith
  have hlt2 : R.c < R.b := by nlinarith
  omega

/-- Symmetrically, in any `AltTileSetup`, $2 \le b$. -/
theorem AltTileSetup.two_le_b (R : AltTileSetup) : 2 ≤ R.b := by
  by_contra hlt
  have hb1 : R.b = 1 := by have := R.hb; omega
  have ha2 : 2 ≤ R.a := by have := R.ha; have := R.a_ne_b; omega
  have hlaw := R.law_of_cosines
  have h1 : ((R.a - 1 : ℕ) : ℤ) ^ 2 < (R.c : ℤ) ^ 2 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast ha2
    have : (R.b : ℤ) = 1 := by exact_mod_cast hb1
    nlinarith
  have h2 : (R.c : ℤ) ^ 2 < (R.a : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast ha2
    have : (R.b : ℤ) = 1 := by exact_mod_cast hb1
    nlinarith
  have h1_n : (R.a - 1) ^ 2 < R.c ^ 2 := by exact_mod_cast h1
  have h2_n : R.c ^ 2 < R.a ^ 2 := by exact_mod_cast h2
  have hlt1 : R.a - 1 < R.c := by nlinarith
  have hlt2 : R.c < R.a := by nlinarith
  omega

/-- **Lemma 4 (`\label{lem:trapezoid-simple-alt}`, `main.tex:269–316`)**:
Let $ABCD$ be an ideal trapezoid with $x = c^2$ and $y = ab$, where $R = (a, b, c)$ is a tile with
$c^2 = a^2 + b^2 - ab$ ($c$ facing a $\pi/3$ angle). Then $ABCD$ can be tiled by $(a, b, c)$ into
$a^2 + b^2 + c^2 = 2c^2 + ab$ copies of $(a, b, c)$. -/
theorem tilesInto_idealTrapezoid_basic_alt (R : AltTileSetup) (ξ₀ η₀ : ℝ) :
    TilesInto (idealTrapezoid ξ₀ η₀ ((R.c : ℝ) ^ 2) ((R.a : ℝ) * R.b))
      (2 * R.c ^ 2 + R.a * R.b) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  let x := (R.c : ℝ) ^ 2
  let y := (R.a : ℝ) * R.b
  have hx : 0 < x := by positivity
  have hy : 0 < y := by positivity
  have hdet₁ :
      (ξ₀ - (ξ₀ + (R.a : ℝ) ^ 2)) * (η₀ - η₀) -
        (η₀ + y - η₀) * (ξ₀ - (ξ₀ + (R.a : ℝ) ^ 2)) ≠ 0 := by
    have : (ξ₀ - (ξ₀ + (R.a : ℝ) ^ 2)) * (η₀ - η₀) -
        (η₀ + y - η₀) * (ξ₀ - (ξ₀ + (R.a : ℝ) ^ 2)) = (R.a : ℝ) ^ 2 * y := by ring
    rw [this]; positivity
  have hdet₂ :
      (ξ₀ - (ξ₀ + x)) * (η₀ - (η₀ + y)) -
        (η₀ + y - (η₀ + y)) * (ξ₀ + (R.a : ℝ) ^ 2 - (ξ₀ + x)) ≠ 0 := by
    have : (ξ₀ - (ξ₀ + x)) * (η₀ - (η₀ + y)) -
        (η₀ + y - (η₀ + y)) * (ξ₀ + (R.a : ℝ) ^ 2 - (ξ₀ + x)) = x * y := by ring
    rw [this]; positivity
  have hdet₃ :
      (ξ₀ + x - (ξ₀ + (R.a : ℝ) ^ 2)) * (η₀ - η₀) -
        (η₀ + y - η₀) * (ξ₀ + (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2 - (ξ₀ + (R.a : ℝ) ^ 2)) ≠ 0 := by
    have : (ξ₀ + x - (ξ₀ + (R.a : ℝ) ^ 2)) * (η₀ - η₀) -
        (η₀ + y - η₀) * (ξ₀ + (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2 - (ξ₀ + (R.a : ℝ) ^ 2)) =
        -((R.b : ℝ) ^ 2 * y) := by ring
    rw [this]; exact neg_ne_zero.mpr (by positivity)
  let t₁ := obliqueTriangle (ξ₀ + (R.a : ℝ) ^ 2) η₀ ξ₀ (η₀ + y) ξ₀ η₀ hdet₁
  let t₂ := obliqueTriangle (ξ₀ + x) (η₀ + y) ξ₀ (η₀ + y) (ξ₀ + (R.a : ℝ) ^ 2) η₀ hdet₂
  let t₃ := obliqueTriangle (ξ₀ + (R.a : ℝ) ^ 2) η₀ (ξ₀ + x) (η₀ + y)
    (ξ₀ + (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2) η₀ hdet₃
  have ht₁_side : HasSideLengths t₁ (R.a * R.b) (R.a * R.a) (R.a * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₁, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [y]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [y]; rw [mul_pow, hlaw]; ring)
  have ht₁_abc : HasSideLengths t₁ (R.a * R.a) (R.a * R.b) (R.a * R.c) := by
    rcases hasSideLengths_iff.mp ht₁_side with ⟨σ, h1, h2, h3⟩
    refine hasSideLengths_iff.mpr ⟨σ * Equiv.swap 0 1, ?_, ?_, ?_⟩
    · change dist (t₁.points (σ 0)) (t₁.points (σ 2)) = R.a * R.a; rw [dist_comm, h2]
    · change dist (t₁.points (σ 2)) (t₁.points (σ 1)) = R.a * R.b; rw [dist_comm, h1]
    · change dist (t₁.points (σ 1)) (t₁.points (σ 0)) = R.a * R.c; rw [dist_comm, h3]
  have ht₂_side : HasSideLengths t₂ (R.c * R.a) (R.c * R.b) (R.c * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₂, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [y]; rw [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [x, y]; rw [mul_pow, hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [x]; ring)
  have ht₃_side : HasSideLengths t₃ (R.b * R.a) (R.b * R.b) (R.b * R.c) := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₃, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [x, y]; rw [hlaw]; ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by ring)
    · exact dist_oblique_eq_of_sq (by positivity) (by dsimp [x, y]; rw [mul_pow, hlaw]; ring)
  have htile₁ := tilesInto_scaled_triangle t₁ R.ha ht₁_abc
  have htile₂ := tilesInto_scaled_triangle t₂ R.hc ht₂_side
  have htile₃ := tilesInto_scaled_triangle t₃ R.hb ht₃_side
  have hN_eq : R.a ^ 2 + R.c ^ 2 + R.b ^ 2 = 2 * R.c ^ 2 + R.a * R.b := by
    have hlaw_z := R.law_of_cosines
    zify at hlaw_z ⊢
    linarith
  have ha2 : (0 : ℝ) < (R.a : ℝ) ^ 2 := by positivity
  have hb2 : (0 : ℝ) < (R.b : ℝ) ^ 2 := by positivity
  have hc2 : (0 : ℝ) < (R.c : ℝ) ^ 2 := by positivity
  have hb3 : (0 : ℝ) < (R.b : ℝ) ^ 3 := by positivity
  have ha2b : (0 : ℝ) < (R.a : ℝ) ^ 2 * R.b := by positivity
  have hab2 : (0 : ℝ) < (R.a : ℝ) * (R.b : ℝ) ^ 2 := by positivity
  have hbc2 : (0 : ℝ) < (R.b : ℝ) * (R.c : ℝ) ^ 2 := by positivity
  have hac2 : (0 : ℝ) < (R.a : ℝ) * (R.c : ℝ) ^ 2 := by positivity
  have h_ec : (R.a : ℝ) * (R.c : ℝ) ^ 2 =
      (R.a : ℝ) ^ 3 + (R.a : ℝ) * (R.b : ℝ) ^ 2 - (R.a : ℝ) ^ 2 * R.b := by
    linear_combination (R.a : ℝ) * hlaw
  rw [← hN_eq]
  refine tilesInto_of_ternary_partition
    (convex_idealTrapezoid ξ₀ η₀ x y) (isClosed_idealTrapezoid ξ₀ η₀ x y)
    (isBounded_idealTrapezoid ξ₀ η₀ x y)
    (fun s hs ↦ hs.volume_eq_of_pi_div_three ha hb hlaw)
    (by have := R.ha; positivity) ?_ ?_ ?_ ?_ ?_ ?_ htile₁ htile₂ htile₃ ?_
  · rw [← t₁.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ x y)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_idealTrapezoid hx hy ?_ ?_ ?_ ?_ <;> linarith
  · rw [← t₂.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ x y)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_idealTrapezoid hx hy ?_ ?_ ?_ ?_ <;> linarith
  · rw [← t₃.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_idealTrapezoid ξ₀ η₀ x y)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₃, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_idealTrapezoid hx hy ?_ ?_ ?_ ?_ <;> linarith
  · refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₁ t₂
      (obliqueForm R.b R.a) (R.b * (ξ₀ + R.a ^ 2) + R.a * η₀) (fun r ↦ ?_) ⟨2, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₁, y] <;> linarith
    · simp [t₁]; linarith
    · fin_cases r <;> simp [t₂, x, y] <;> linarith
  · refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₁ t₃
      (obliqueForm R.b R.a) (R.b * (ξ₀ + R.a ^ 2) + R.a * η₀) (fun r ↦ ?_) ⟨2, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₁, y] <;> linarith
    · simp [t₁]; linarith
    · fin_cases r <;> simp [t₃, x, y] <;> linarith
  · refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₂ t₃
      (obliqueForm R.a (R.a - R.b)) (R.a * (ξ₀ + R.a ^ 2) + (R.a - R.b) * η₀)
      (fun r ↦ ?_) ⟨1, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₂, x, y] <;> linarith
    · simp [t₂, y]; linarith
    · fin_cases r <;> simp [t₃, x, y] <;> linarith
  · rw [measureReal_idealTrapezoid ξ₀ η₀ hx hy]
    push_cast
    dsimp [x, y]
    rw [hlaw]; ring

/-- The fundamental $(a, b)$-parallelogram `parallelogram60 ξ₀ η₀ a b` tiles into $2$ copies of
$(a, b, c)$ when $c^2 = a^2 + b^2 - ab$ ($c$ facing $\pi/3$), by splitting along the short diagonal
connecting `oblique (ξ₀ + a) η₀` and `oblique ξ₀ (η₀ + b)`. -/
theorem tilesInto_parallelogram60_unit_alt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlaw : c ^ 2 = a ^ 2 + b ^ 2 - a * b) (ξ₀ η₀ : ℝ) :
    TilesInto (parallelogram60 ξ₀ η₀ a b) 2 a b c := by
  have hdet₁ :
      (ξ₀ + a - ξ₀) * (η₀ + b - η₀) - (η₀ - η₀) * (ξ₀ - ξ₀) ≠ 0 := by
    have : (ξ₀ + a - ξ₀) * (η₀ + b - η₀) - (η₀ - η₀) * (ξ₀ - ξ₀) = a * b := by ring
    rw [this]; positivity
  have hdet₂ :
      (ξ₀ - (ξ₀ + a)) * (η₀ - (η₀ + b)) - (η₀ + b - (η₀ + b)) * (ξ₀ + a - (ξ₀ + a)) ≠ 0 := by
    have : (ξ₀ - (ξ₀ + a)) * (η₀ - (η₀ + b)) - (η₀ + b - (η₀ + b)) * (ξ₀ + a - (ξ₀ + a)) = a * b :=
      by ring
    rw [this]; positivity
  let t₁ := obliqueTriangle ξ₀ η₀ (ξ₀ + a) η₀ ξ₀ (η₀ + b) hdet₁
  let t₂ := obliqueTriangle (ξ₀ + a) (η₀ + b) ξ₀ (η₀ + b) (ξ₀ + a) η₀ hdet₂
  have ht₁_side : HasSideLengths t₁ c b a := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₁, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq hc.le (by linarith)
    · exact dist_oblique_eq_of_sq hb.le (by ring)
    · exact dist_oblique_eq_of_sq ha.le (by ring)
  have ht₁ : HasSideLengths t₁ ((1 : ℕ) * a) ((1 : ℕ) * b) ((1 : ℕ) * c) := by
    rcases hasSideLengths_iff.mp ht₁_side with ⟨σ, h1, h2, h3⟩
    refine hasSideLengths_iff.mpr ⟨σ * Equiv.swap 0 2, ?_, ?_, ?_⟩ <;>
      simp only [Nat.cast_one, one_mul]
    · change dist (t₁.points (σ 1)) (t₁.points (σ 0)) = a; rw [dist_comm, h3]
    · change dist (t₁.points (σ 0)) (t₁.points (σ 2)) = b; rw [dist_comm, h2]
    · change dist (t₁.points (σ 2)) (t₁.points (σ 1)) = c; rw [dist_comm, h1]
  have ht₂_side : HasSideLengths t₂ c b a := by
    refine HasSideLengths.of_id ?_ ?_ ?_ <;>
      simp only [t₂, obliqueTriangle_points_zero, obliqueTriangle_points_one,
        obliqueTriangle_points_two]
    · exact dist_oblique_eq_of_sq hc.le (by linarith)
    · exact dist_oblique_eq_of_sq hb.le (by ring)
    · exact dist_oblique_eq_of_sq ha.le (by ring)
  have ht₂ : HasSideLengths t₂ ((1 : ℕ) * a) ((1 : ℕ) * b) ((1 : ℕ) * c) := by
    rcases hasSideLengths_iff.mp ht₂_side with ⟨σ, h1, h2, h3⟩
    refine hasSideLengths_iff.mpr ⟨σ * Equiv.swap 0 2, ?_, ?_, ?_⟩ <;>
      simp only [Nat.cast_one, one_mul]
    · change dist (t₂.points (σ 1)) (t₂.points (σ 0)) = a; rw [dist_comm, h3]
    · change dist (t₂.points (σ 0)) (t₂.points (σ 2)) = b; rw [dist_comm, h2]
    · change dist (t₂.points (σ 2)) (t₂.points (σ 1)) = c; rw [dist_comm, h1]
  have htile₁ : TilesInto t₁.closedInterior 1 a b c := tilesInto_scaled_triangle t₁ one_pos ht₁
  have htile₂ : TilesInto t₂.closedInterior 1 a b c := tilesInto_scaled_triangle t₂ one_pos ht₂
  refine tilesInto_of_binary_partition
    (convex_parallelogram60 ξ₀ η₀ a b) (isClosed_parallelogram60 ξ₀ η₀ a b)
    (isBounded_parallelogram60 ξ₀ η₀ a b)
    (fun s hs ↦ hs.volume_eq_of_pi_div_three ha hb hlaw)
    (by decide) ?_ ?_ ?_ htile₁ htile₂ ?_
  · rw [← t₁.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_parallelogram60 ξ₀ η₀ a b)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₁, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_parallelogram60 ha hb ?_ ?_ ?_ ?_ <;> linarith
  · rw [← t₂.convexHull_eq_closedInterior]
    refine convexHull_min ?_ (convex_parallelogram60 ξ₀ η₀ a b)
    rintro _ ⟨r, rfl⟩; fin_cases r <;>
      simp only [t₂, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, obliqueTriangle_points_zero,
        obliqueTriangle_points_one, obliqueTriangle_points_two] <;>
      refine oblique_mem_parallelogram60 ha hb ?_ ?_ ?_ ?_ <;> linarith
  · refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le t₁ t₂
      (obliqueForm b a) (b * (ξ₀ + a) + a * η₀) (fun r ↦ ?_) ⟨0, ?_⟩ (fun r ↦ ?_)
    · fin_cases r <;> simp [t₁] <;> nlinarith
    · simp [t₁]; nlinarith
    · fin_cases r <;> simp [t₂] <;> nlinarith
  · rw [measureReal_parallelogram60 ξ₀ η₀ ha hb]; push_cast; ring

/-- Any $(k a, l b)$-parallelogram tiles into $2 k l$ copies of $(a, b, c)$ when
$c^2 = a^2 + b^2 - ab$. -/
theorem tilesInto_parallelogram60_mul_alt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlaw : c ^ 2 = a ^ 2 + b ^ 2 - a * b) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (ξ₀ η₀ : ℝ) :
    TilesInto (parallelogram60 ξ₀ η₀ (k * a) (l * b)) (2 * k * l) a b c := by
  have hrow : ∀ (m : ℕ), 0 < m → ∀ ξ η : ℝ,
      TilesInto (parallelogram60 ξ η (m * a) b) (2 * m) a b c := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      intro ξ η
      rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
      · simpa only [Nat.zero_add, Nat.cast_one, one_mul, Nat.mul_one] using
          tilesInto_parallelogram60_unit_alt ha hb hc hlaw ξ η
      · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.mul_add, Nat.mul_one]
        exact tilesInto_parallelogram60_add_left (by positivity) ha hb
          (fun s hs ↦ hs.volume_eq_of_pi_div_three ha hb hlaw) (by omega)
          (ih hm_pos ξ η) (tilesInto_parallelogram60_unit_alt ha hb hc hlaw (ξ + m * a) η)
  induction l generalizing η₀ with
  | zero => omega
  | succ l ihl =>
    rcases eq_or_lt_of_le (Nat.zero_le l) with rfl | hl_pos
    · simpa only [Nat.zero_add, Nat.cast_one, one_mul, Nat.mul_one] using hrow k hk ξ₀ η₀
    · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, Nat.mul_add, Nat.mul_one]
      exact tilesInto_parallelogram60_add_right (by positivity) (by positivity) hb
        (fun s hs ↦ hs.volume_eq_of_pi_div_three ha hb hlaw) (by positivity)
        (ihl hl_pos η₀) (hrow k hk ξ₀ (η₀ + l * b))

/-- Symmetrically, any $(k b, l a)$-parallelogram tiles into $2 k l$ copies of $(a, b, c)$ when
$c^2 = a^2 + b^2 - ab$. -/
theorem tilesInto_parallelogram60_mul_swap_alt {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hlaw : c ^ 2 = a ^ 2 + b ^ 2 - a * b) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) (ξ₀ η₀ : ℝ) :
    TilesInto (parallelogram60 ξ₀ η₀ (k * b) (l * a)) (2 * k * l) a b c := by
  have hlaw' : c ^ 2 = b ^ 2 + a ^ 2 - b * a := by linarith
  have hba := tilesInto_parallelogram60_mul_alt hb ha hc hlaw' hk hl ξ₀ η₀
  rcases tilesInto_iff.mp hba with ⟨D, hD, hcard, hside⟩
  refine tilesInto_iff.mpr ⟨D, hD, hcard, fun t ht ↦ ?_⟩
  rcases hasSideLengths_iff.mp (hside t ht) with ⟨σ, h1, h2, h3⟩
  refine hasSideLengths_iff.mpr ⟨σ * Equiv.swap 0 1, ?_, ?_, ?_⟩
  · change dist (t.points (σ 0)) (t.points (σ 2)) = a; rw [dist_comm, h2]
  · change dist (t.points (σ 2)) (t.points (σ 1)) = b; rw [dist_comm, h1]
  · change dist (t.points (σ 1)) (t.points (σ 0)) = c; rw [dist_comm, h3]

/-- Parallelogram tiling for $\pi/3$-angle tiles (`main.tex:325`): if $y = ab$ and
$x > ab - a - b$, then `parallelogram60 ξ₀ η₀ x (a * b)` tiles into $2x$ copies of $(a, b, c)$. -/
theorem tilesInto_parallelogram60_alt (R : AltTileSetup) {x : ℕ}
    (hx : (R.a : ℤ) * R.b - R.a - R.b < (x : ℤ)) (ξ₀ η₀ : ℝ) :
    TilesInto (parallelogram60 ξ₀ η₀ x ((R.a : ℝ) * R.b)) (2 * x) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hx_pos : 0 < x := by
    have hab : (0 : ℤ) ≤ (R.a : ℤ) * R.b - R.a - R.b := by
      have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
      have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
      nlinarith
    omega
  obtain ⟨u, v, huv⟩ := exists_nat_comb_of_frobenius R.ha R.hb R.coprime_ab hx
  rcases Nat.eq_zero_or_pos u with rfl | hu_pos
  · rw [zero_mul, zero_add] at huv
    have hv_pos : 0 < v := by
      by_contra hv0; rw [Nat.eq_zero_of_not_pos hv0, zero_mul] at huv; omega
    subst huv
    have h := tilesInto_parallelogram60_mul_swap_alt ha hb hc hlaw hv_pos R.hb ξ₀ η₀
    have h_y : (R.b : ℝ) * R.a = (R.a : ℝ) * R.b := mul_comm _ _
    have h_N : 2 * v * R.b = 2 * (v * R.b) := by ring
    rwa [Nat.cast_mul, ← h_y, ← h_N]
  · rcases Nat.eq_zero_or_pos v with rfl | hv_pos
    · rw [zero_mul, add_zero] at huv
      subst huv
      have h := tilesInto_parallelogram60_mul_alt ha hb hc hlaw hu_pos R.ha ξ₀ η₀
      have h_N : 2 * u * R.a = 2 * (u * R.a) := by ring
      rwa [Nat.cast_mul, ← h_N]
    · subst huv
      have h₁ : TilesInto (parallelogram60 ξ₀ η₀ (u * R.a) ((R.a : ℝ) * R.b))
          (2 * (u * R.a)) R.a R.b R.c := by
        have h := tilesInto_parallelogram60_mul_alt ha hb hc hlaw hu_pos R.ha ξ₀ η₀
        have h_N : 2 * u * R.a = 2 * (u * R.a) := by ring
        rwa [← h_N]
      have h₂ : TilesInto (parallelogram60 (ξ₀ + u * R.a) η₀ (v * R.b) ((R.a : ℝ) * R.b))
          (2 * (v * R.b)) R.a R.b R.c := by
        have h := tilesInto_parallelogram60_mul_swap_alt ha hb hc hlaw hv_pos R.hb
          (ξ₀ + u * R.a) η₀
        have h_y : (R.b : ℝ) * R.a = (R.a : ℝ) * R.b := mul_comm _ _
        have h_N : 2 * v * R.b = 2 * (v * R.b) := by ring
        rwa [← h_y, ← h_N]
      have hN_pos : 0 < 2 * (u * R.a) + 2 * (v * R.b) := by
        have := R.ha; positivity
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.mul_add]
      exact tilesInto_parallelogram60_add_left (by positivity) (by positivity) (by positivity)
        (fun s hs ↦ hs.volume_eq_of_pi_div_three ha hb hlaw) hN_pos h₁ h₂

/-- Single-strip ideal trapezoid tiling for $\pi/3$-angle tiles (`main.tex:327–329`): if
$x > a^2 + b^2 - a - b$ and $y = ab$, then `idealTrapezoid ξ₀ η₀ x (a * b)` tiles into
$2x + ab$ copies of $(a, b, c)$. -/
theorem tilesInto_idealTrapezoid_one_strip_alt (R : AltTileSetup) {x : ℕ}
    (hx : (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 - R.a - R.b < (x : ℤ)) (ξ₀ η₀ : ℝ) :
    TilesInto (idealTrapezoid ξ₀ η₀ x ((R.a : ℝ) * R.b)) (2 * x + R.a * R.b) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have hlaw_z := R.law_of_cosines
  have hab_ge : (0 : ℤ) ≤ (R.a : ℤ) * R.b - R.a - R.b := by
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
    nlinarith
  have hx_gt_z : ((R.c ^ 2 : ℕ) : ℤ) < (x : ℤ) := by push_cast; linarith
  have hx_gt : R.c ^ 2 < x := by exact_mod_cast hx_gt_z
  let d : ℕ := x - R.c ^ 2
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hx_gt
  have hd_add : d + R.c ^ 2 = x := Nat.sub_add_cancel hx_gt.le
  have hd_add_z : (d : ℤ) + (R.c : ℤ) ^ 2 = (x : ℤ) := by exact_mod_cast hd_add
  have hd_frob : (R.a : ℤ) * R.b - R.a - R.b < (d : ℤ) := by linarith
  have hx_split : (x : ℝ) = (d : ℝ) + (R.c : ℝ) ^ 2 := by exact_mod_cast hd_add.symm
  have hN_split : 2 * x + R.a * R.b = 2 * d + (2 * R.c ^ 2 + R.a * R.b) := by omega
  rw [hx_split, hN_split]
  exact tilesInto_idealTrapezoid_add_x (Nat.cast_pos.mpr hd_pos) (by positivity) (by positivity)
    (fun s hs ↦ hs.volume_eq_of_pi_div_three ha hb hlaw) (by omega)
    (tilesInto_parallelogram60_alt R hd_frob ξ₀ η₀)
    (tilesInto_idealTrapezoid_basic_alt R (ξ₀ + d) η₀)

/-- General ideal trapezoid tiling for $\pi/3$-angle tiles (`main.tex:327–331`): if
$x > a^2 + b^2 - a - b$ and $y = k ab$ ($k \ge 1$), then `idealTrapezoid ξ₀ η₀ x (k * (a * b))`
tiles into $2 k x + k^2 ab$ copies of $(a, b, c)$. -/
theorem tilesInto_idealTrapezoid_alt (R : AltTileSetup) {x k : ℕ}
    (hx : (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 - R.a - R.b < (x : ℤ)) (hk : 0 < k) (ξ₀ η₀ : ℝ) :
    TilesInto (idealTrapezoid ξ₀ η₀ x (k * ((R.a : ℝ) * R.b)))
      (2 * k * x + k ^ 2 * (R.a * R.b)) R.a R.b R.c := by
  have ha := R.a_pos_real; have hb := R.b_pos_real
  have hlaw := R.law_of_cosines_real
  have hx_pos : 0 < x := by
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
    have hx_z : (0 : ℤ) < (x : ℤ) := by nlinarith
    exact_mod_cast hx_z
  induction k generalizing η₀ with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm_pos
    · simpa only [Nat.zero_add, Nat.cast_one, one_mul, one_pow] using
        tilesInto_idealTrapezoid_one_strip_alt R hx ξ₀ η₀
    · have h_top := ih hm_pos (η₀ + (R.a : ℝ) * R.b)
      have hm_nn : (0 : ℤ) ≤ (m : ℤ) * ((R.a : ℤ) * R.b) := by positivity
      have hx_bot : (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 - R.a - R.b <
          ((x + m * (R.a * R.b) : ℕ) : ℤ) := by
        push_cast; linarith
      have h_bot := tilesInto_idealTrapezoid_one_strip_alt R hx_bot ξ₀ η₀
      have h_y : ((m + 1 : ℕ) : ℝ) * ((R.a : ℝ) * R.b) =
          (R.a : ℝ) * R.b + (m : ℝ) * ((R.a : ℝ) * R.b) := by push_cast; ring
      have h_x : (x : ℝ) + (m : ℝ) * ((R.a : ℝ) * R.b) =
          ((x + m * (R.a * R.b) : ℕ) : ℝ) := by push_cast; ring
      have h_N : 2 * (m + 1) * x + (m + 1) ^ 2 * (R.a * R.b) =
          (2 * (x + m * (R.a * R.b)) + R.a * R.b) +
            (2 * m * x + m ^ 2 * (R.a * R.b)) := by ring
      rw [h_y, h_N]
      refine tilesInto_idealTrapezoid_add_y (Nat.cast_pos.mpr hx_pos) (by positivity)
        (by positivity) (fun s hs ↦ hs.volume_eq_of_pi_div_three ha hb hlaw)
        (by positivity) ?_ h_top
      rwa [h_x]

/-- Ceiling threshold $M = 3 \lceil \frac{a^2 + b^2 - a - b}{ab} \rceil$ from **Theorem 5
(`\label{thm:equilateral-construction-2}`, `main.tex:319`)**. -/
def altEquilateralThreshold (R : AltTileSetup) : ℕ :=
  3 * ((R.a ^ 2 + R.b ^ 2 - R.a - R.b + R.a * R.b - 1) / (R.a * R.b))

theorem altEquilateralThreshold_def (R : AltTileSetup) :
    altEquilateralThreshold R =
      3 * ((R.a ^ 2 + R.b ^ 2 - R.a - R.b + R.a * R.b - 1) / (R.a * R.b)) := by rfl

private lemma lt_mul_ab_of_ge_ceil_alt (R : AltTileSetup) {r : ℕ}
    (hr : (R.a ^ 2 + R.b ^ 2 - R.a - R.b + R.a * R.b - 1) / (R.a * R.b) ≤ r) :
    (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 - R.a - R.b < ((r * (R.a * R.b) : ℕ) : ℤ) := by
  let K := R.a ^ 2 + R.b ^ 2 - R.a - R.b
  let D := R.a * R.b
  have hD_pos : 0 < D := Nat.mul_pos R.ha R.hb
  have hnot_dvd : ¬ (D ∣ K) :=
    not_dvd_sq_add_sq_sub_add R.two_le_a R.two_le_b R.coprime_ab
  have hmod_pos : 0 < K % D :=
    Nat.pos_of_ne_zero fun h0 ↦ hnot_dvd (Nat.dvd_of_mod_eq_zero h0)
  have hdiv_le : K / D + 1 ≤ (K + D - 1) / D := by
    have h1 : (K / D + 1) * D ≤ K + D - 1 := by
      have hdiv := Nat.div_add_mod K D
      have hmul : (K / D + 1) * D = D * (K / D) + D := by ring
      omega
    exact (Nat.le_div_iff_mul_le hD_pos).mpr h1
  have hr_ge : K / D + 1 ≤ r := le_trans hdiv_le hr
  have hK_lt : K < r * D := by
    have h1 : K < (K / D + 1) * D := by
      have hdiv := Nat.div_add_mod K D
      have hlt := Nat.mod_lt K hD_pos
      nlinarith
    have h2 : (K / D + 1) * D ≤ r * D := Nat.mul_le_mul_right D hr_ge
    omega
  have hK_z : (R.a : ℤ) ^ 2 + (R.b : ℤ) ^ 2 - R.a - R.b = (K : ℤ) := by
    dsimp [K]
    have ha := R.two_le_a; have hb := R.two_le_b
    have h1 : R.a ≤ R.a ^ 2 := by nlinarith
    have h2 : R.b ≤ R.b ^ 2 := by nlinarith
    have h3 : R.a ≤ R.a ^ 2 + R.b ^ 2 := by omega
    have h4 : R.b ≤ R.a ^ 2 + R.b ^ 2 - R.a := by omega
    zify [h3, h4]
  rw [hK_z]
  exact_mod_cast hK_lt

/-- **Theorem 5 (`\label{thm:equilateral-construction-2}`, `main.tex:318–332`)**:
Let $M = 3 \lceil \frac{a^2 + b^2 - a - b}{ab} \rceil$ (`altEquilateralThreshold R`). Then for all
integers $m \ge M$, $m ab$ is equiconstructible by $(a, b, c)$ (where $c$ faces a $\pi/3$ angle),
giving an $m^2 ab$-tiling of the equilateral triangle of side $m ab$. -/
theorem equiconstructible_mul_ab_of_ge_alt (R : AltTileSetup) {m : ℕ}
    (hm : altEquilateralThreshold R ≤ m) :
    IsEquiconstructibleWith ((m * (R.a * R.b) : ℕ) : ℝ) (m ^ 2 * (R.a * R.b)) R.a R.b R.c := by
  let r₀ := (R.a ^ 2 + R.b ^ 2 - R.a - R.b + R.a * R.b - 1) / (R.a * R.b)
  have hr₀_pos : 0 < r₀ := by
    have hr₀_gt := lt_mul_ab_of_ge_ceil_alt R (le_refl r₀)
    have : (2 : ℤ) ≤ R.a := by exact_mod_cast R.two_le_a
    have : (2 : ℤ) ≤ R.b := by exact_mod_cast R.two_le_b
    have hpos_z : (0 : ℤ) < ((r₀ * (R.a * R.b) : ℕ) : ℤ) := by nlinarith
    have hpos_n : 0 < r₀ * (R.a * R.b) := by exact_mod_cast hpos_z
    exact Nat.pos_of_mul_pos_right hpos_n
  have hm_ge : 3 * r₀ ≤ m := hm
  let r := r₀
  let s := r₀
  let t := m - 2 * r₀
  have hr_ge : r₀ ≤ r := le_refl _
  have hs_ge : r₀ ≤ s := le_refl _
  have ht_ge : r₀ ≤ t := by omega
  have hr_pos : 0 < r := hr₀_pos
  have hs_pos : 0 < s := hr₀_pos
  have ht_pos : 0 < t := lt_of_lt_of_le hr₀_pos ht_ge
  have hsum : r + s + t = m := by omega
  have h₁ := tilesInto_idealTrapezoid_alt R (lt_mul_ab_of_ge_ceil_alt R hr_ge) ht_pos
    ((s * (R.a * R.b) : ℕ) : ℝ) 0
  have h₂ := tilesInto_idealTrapezoid_alt R (lt_mul_ab_of_ge_ceil_alt R hs_ge) hr_pos 0 0
  have h₃ := tilesInto_idealTrapezoid_alt R (lt_mul_ab_of_ge_ceil_alt R ht_ge) hs_pos 0 0
  have hab_pos : 0 < R.a * R.b := Nat.mul_pos R.ha R.hb
  have hX_pos : (0 : ℝ) < ((m * (R.a * R.b) : ℕ) : ℝ) := by
    have : 0 < m * (R.a * R.b) := Nat.mul_pos (by omega) hab_pos
    exact_mod_cast this
  refine ⟨hX_pos, ?_⟩
  have hN_eq :
      (2 * t * (r * (R.a * R.b)) + t ^ 2 * (R.a * R.b)) +
      (2 * r * (s * (R.a * R.b)) + r ^ 2 * (R.a * R.b)) +
      (2 * s * (t * (R.a * R.b)) + s ^ 2 * (R.a * R.b)) =
      m ^ 2 * (R.a * R.b) := by
    rw [← hsum]; ring
  have hX_eq : ((m * (R.a * R.b) : ℕ) : ℝ) =
      ((r * (R.a * R.b) : ℕ) : ℝ) + ((s * (R.a * R.b) : ℕ) : ℝ) +
        ((t * (R.a * R.b) : ℕ) : ℝ) := by
    rw [← hsum]; push_cast; ring
  have hu_pos : (0 : ℝ) < ((r * (R.a * R.b) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hr_pos hab_pos
  have hv_pos : (0 : ℝ) < ((s * (R.a * R.b) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos hs_pos hab_pos
  have hw_pos : (0 : ℝ) < ((t * (R.a * R.b) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos ht_pos hab_pos
  rw [equilateralTriangle_congr (hX₂ := by positivity) hX_eq, ← hN_eq]
  refine tilesInto_equilateralTriangle_of_three_trapezoids hu_pos hv_pos hw_pos
    (fun tri htri ↦ htri.volume_eq_of_pi_div_three R.a_pos_real R.b_pos_real
      R.law_of_cosines_real) ?_ ?_ ?_ (by positivity)
  · simpa only [Nat.cast_mul] using h₁
  · simpa only [Nat.cast_mul] using h₂
  · simpa only [Nat.cast_mul] using h₃

/-- The canonical $(5, 8, 7)$ $\pi/3$-angle tile setup (`main.tex:334`, Table 1 Row 11:
$7^2 = 5^2 + 8^2 - 5 \cdot 8 = 49$). -/
def altTileSetup587 : AltTileSetup where
  a := 5
  b := 8
  c := 7
  ha := by decide
  hb := by decide
  hc := by decide
  a_ne_b := by decide
  coprime_ab := by decide
  law_of_cosines := by decide

@[simp] theorem altTileSetup587_a : altTileSetup587.a = 5 := by rfl
@[simp] theorem altTileSetup587_b : altTileSetup587.b = 8 := by rfl
@[simp] theorem altTileSetup587_c : altTileSetup587.c = 7 := by rfl

/-- Concrete specialization of **Theorem 5** to $R = (5, 8, 7)$ (`main.tex:334`, Table 1 Row 11):
$M = 6$, and for all $m \ge 6$, $40 m$ is equiconstructible by $(5, 8, 7)$ with $40 m^2$ tiles
(in particular at $m = 6$, an equilateral triangle of side $240$ tiles into $1440$ copies of
$(5, 8, 7)$). -/
theorem altTileSetup587_equilateral :
    altEquilateralThreshold altTileSetup587 = 6 ∧
      (∀ m ≥ 6, IsEquiconstructibleWith ((40 * m : ℕ) : ℝ) (40 * m ^ 2) 5 8 7) ∧
      IsEquiconstructibleWith 240 1440 5 8 7 := by
  have hM : altEquilateralThreshold altTileSetup587 = 6 := by decide
  refine ⟨hM, fun m hm ↦ ?_, ?_⟩
  · have h := equiconstructible_mul_ab_of_ge_alt altTileSetup587 (m := m) (by rw [hM]; exact hm)
    dsimp [altTileSetup587] at h
    have h1 : m * (5 * 8) = 40 * m := by ring
    have h2 : m ^ 2 * (5 * 8) = 40 * m ^ 2 := by ring
    rwa [h1, h2] at h
  · have h := equiconstructible_mul_ab_of_ge_alt altTileSetup587 (m := 6) (by rw [hM])
    dsimp [altTileSetup587] at h
    exact h

/-- **Conjecture 3 (`main.tex:336–338`)**: Conjectures 1 and 2 also hold for tiles $R = (a, b, c)$
where $c$ faces a $\pi/3$ angle ($c^2 = a^2 + b^2 - ab$). -/
def AltEquilateralConjecture (R : AltTileSetup) : Prop :=
  (∀ X : ℕ, IsEquiconstructible (X : ℝ) R.a R.b R.c → R.a * R.b ∣ X) ∧
    ∀ N : ℕ, (∃ X : ℕ, IsEquiconstructibleWith (X : ℝ) N R.a R.b R.c) ↔
      ∃ m : ℕ, altEquilateralThreshold R ≤ m ∧ N = m ^ 2 * (R.a * R.b)

@[simp]
theorem altEquilateralConjecture_iff (R : AltTileSetup) :
    AltEquilateralConjecture R ↔
      (∀ X : ℕ, IsEquiconstructible (X : ℝ) R.a R.b R.c → R.a * R.b ∣ X) ∧
        ∀ N : ℕ, (∃ X : ℕ, IsEquiconstructibleWith (X : ℝ) N R.a R.b R.c) ↔
          ∃ m : ℕ, altEquilateralThreshold R ≤ m ∧ N = m ^ 2 * (R.a * R.b) := by rfl

end Papers.arxiv_2512_22696
