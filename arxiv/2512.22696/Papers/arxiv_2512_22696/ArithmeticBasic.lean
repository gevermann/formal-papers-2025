module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan X Zhang, "Tiling Triangles With $2\pi/3$
   Angles", arXiv:2512.22696, https://arxiv.org/abs/2512.22696v4. Original paper copyright (c)
   2026 Yan X Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22696.Equilateral

/-!
# `Papers.arxiv_2512_22696.ArithmeticBasic`: Oblique Isometries & Arithmetic Triangles

This module provides the geometric foundations for Sections 4–5 of Yan X Zhang,
*Tiling Triangles With $2\pi/3$ Angles* (`arXiv:2512.22696v4`):

1. **Quinary convex partition gluing (`tilesInto_of_quinary_partition`)** and tile-side
   permutations (`TileSetup.swap`, `HasSideLengths.swap_ab`, `TilesInto.swap_ab`).
2. **Oblique-coordinate isometries**: the involutive horizontal reflection `obliqueFlipXi` and
   the tile-specific involutive rotation/reflection `TileSetup.obliqueRotC`.
3. **Canonical $(2\alpha, 2\beta, \alpha+\beta)$ triangle (`arithmeticTriangle`)**: double-angle
   cosine formulas (`TileSetup.cos_two_alpha`, `TileSetup.cos_two_beta`), side/angle/area
   verification (`hasSidesAndAngles_arithmeticTriangle`), point membership
   (`oblique_mem_arithmeticTriangle`), and interior-disjointness helpers for oblique triangles and
   ideal trapezoids.
-/

public section

namespace Papers.arxiv_2512_22696

open MeasureTheory EuclideanGeometry Affine

/-! ### Section 1: 5-Piece Convex Partition Gluing and Oblique Isometries -/

/-- **Quinary convex partition gluing**: if a compact convex region `S` contains five subregions
`R₁, R₂, R₃, R₄, R₅ ⊆ S` with pairwise disjoint open interiors that tile into
`N₁, N₂, N₃, N₄, N₅` copies of `(a, b, c)` (with positive sum), and
`volume.real S = (N₁ + N₂ + N₃ + N₄ + N₅) * (√3 / 4 * (a * b))`, then
`TilesInto S (N₁ + N₂ + N₃ + N₄ + N₅) a b c`. -/
theorem tilesInto_of_quinary_partition
    {S R₁ R₂ R₃ R₄ R₅ : Set Plane} (hconv : Convex ℝ S) (hclosed : IsClosed S)
    (hbdd : Bornology.IsBounded S) {N₁ N₂ N₃ N₄ N₅ : ℕ} {a b c : ℝ}
    (hvol_tile : ∀ t : Affine.Triangle ℝ Plane,
      HasSideLengths t a b c → t.volume = Real.sqrt 3 / 4 * (a * b))
    (hN_pos : 0 < N₁ + N₂ + N₃ + N₄ + N₅)
    (hsub₁ : R₁ ⊆ S) (hsub₂ : R₂ ⊆ S) (hsub₃ : R₃ ⊆ S) (hsub₄ : R₄ ⊆ S) (hsub₅ : R₅ ⊆ S)
    (hdisj₁₂ : Disjoint (interior R₁) (interior R₂))
    (hdisj₁₃ : Disjoint (interior R₁) (interior R₃))
    (hdisj₁₄ : Disjoint (interior R₁) (interior R₄))
    (hdisj₁₅ : Disjoint (interior R₁) (interior R₅))
    (hdisj₂₃ : Disjoint (interior R₂) (interior R₃))
    (hdisj₂₄ : Disjoint (interior R₂) (interior R₄))
    (hdisj₂₅ : Disjoint (interior R₂) (interior R₅))
    (hdisj₃₄ : Disjoint (interior R₃) (interior R₄))
    (hdisj₃₅ : Disjoint (interior R₃) (interior R₅))
    (hdisj₄₅ : Disjoint (interior R₄) (interior R₅))
    (ht₁ : TilesInto R₁ N₁ a b c) (ht₂ : TilesInto R₂ N₂ a b c) (ht₃ : TilesInto R₃ N₃ a b c)
    (ht₄ : TilesInto R₄ N₄ a b c) (ht₅ : TilesInto R₅ N₅ a b c)
    (hvol_S : volume.real S =
      ((N₁ + N₂ + N₃ + N₄ + N₅ : ℕ) : ℝ) * (Real.sqrt 3 / 4 * (a * b))) :
    TilesInto S (N₁ + N₂ + N₃ + N₄ + N₅) a b c := by
  let Rvec : Fin 5 → Set Plane := ![R₁, R₂, R₃, R₄, R₅]
  let Nvec : Fin 5 → ℕ := ![N₁, N₂, N₃, N₄, N₅]
  have hsum_N : (∑ i : Fin 5, Nvec i) = N₁ + N₂ + N₃ + N₄ + N₅ := by simp [Fin.sum_univ_five, Nvec]
  rw [← hsum_N]
  refine tilesInto_of_convex_partition hconv hclosed hbdd Rvec Nvec hvol_tile
    (by rwa [hsum_N]) (fun i ↦ by fin_cases i <;> assumption)
    (fun i _ j _ hne ↦ by
      fin_cases i <;> fin_cases j <;> first
        | exact (hne rfl).elim
        | exact hdisj₁₂ | exact hdisj₁₂.symm | exact hdisj₁₃ | exact hdisj₁₃.symm
        | exact hdisj₁₄ | exact hdisj₁₄.symm | exact hdisj₁₅ | exact hdisj₁₅.symm
        | exact hdisj₂₃ | exact hdisj₂₃.symm | exact hdisj₂₄ | exact hdisj₂₄.symm
        | exact hdisj₂₅ | exact hdisj₂₅.symm | exact hdisj₃₄ | exact hdisj₃₄.symm
        | exact hdisj₃₅ | exact hdisj₃₅.symm | exact hdisj₄₅ | exact hdisj₄₅.symm)
    (fun i ↦ by fin_cases i <;> assumption) (by rwa [hsum_N])

/-- Swapping `a` and `b` in a `TileSetup` yields the symmetric `TileSetup`. -/
def TileSetup.swap (R : TileSetup) : TileSetup where
  a := R.b; b := R.a; c := R.c; ha := R.hb; hb := R.ha; hc := R.hc
  coprime_ab := R.coprime_ab.symm
  law_of_cosines := by linear_combination R.law_of_cosines

@[simp] theorem TileSetup.swap_a (R : TileSetup) : R.swap.a = R.b := by rfl
@[simp] theorem TileSetup.swap_b (R : TileSetup) : R.swap.b = R.a := by rfl
@[simp] theorem TileSetup.swap_c (R : TileSetup) : R.swap.c = R.c := by rfl
@[simp] theorem TileSetup.swap_swap (R : TileSetup) : R.swap.swap = R := by cases R; rfl

theorem HasSideLengths.swap_ab {t : Affine.Triangle ℝ Plane} {a b c : ℝ}
    (h : HasSideLengths t b a c) : HasSideLengths t a b c := by
  rcases hasSideLengths_iff.mp h with ⟨σ, h1, h2, h3⟩
  refine hasSideLengths_iff.mpr ⟨σ * Equiv.swap 0 1, ?_, ?_, ?_⟩
  · change dist (t.points (σ 0)) (t.points (σ 2)) = a; rw [dist_comm, h2]
  · change dist (t.points (σ 2)) (t.points (σ 1)) = b; rw [dist_comm, h1]
  · change dist (t.points (σ 1)) (t.points (σ 0)) = c; rw [dist_comm, h3]

theorem HasSideLengths.perm_bca {t : Affine.Triangle ℝ Plane} {a b c : ℝ}
    (h : HasSideLengths t b c a) : HasSideLengths t a b c := by
  rcases hasSideLengths_iff.mp h with ⟨σ, h1, h2, h3⟩
  refine hasSideLengths_iff.mpr ⟨σ * Equiv.swap 0 1 * Equiv.swap 0 2, ?_, ?_, ?_⟩
  · change dist (t.points (σ 0)) (t.points (σ 1)) = a; exact h3
  · change dist (t.points (σ 1)) (t.points (σ 2)) = b; exact h1
  · change dist (t.points (σ 2)) (t.points (σ 0)) = c; exact h2

theorem HasSideLengths.perm_cab {t : Affine.Triangle ℝ Plane} {a b c : ℝ}
    (h : HasSideLengths t c a b) : HasSideLengths t a b c := by
  rcases hasSideLengths_iff.mp h with ⟨σ, h1, h2, h3⟩
  refine hasSideLengths_iff.mpr ⟨σ * Equiv.swap 0 2 * Equiv.swap 0 1, ?_, ?_, ?_⟩
  · change dist (t.points (σ 2)) (t.points (σ 0)) = a; exact h2
  · change dist (t.points (σ 0)) (t.points (σ 1)) = b; exact h3
  · change dist (t.points (σ 1)) (t.points (σ 2)) = c; exact h1

theorem TilesInto.swap_ab {S : Set Plane} {N : ℕ} {a b c : ℝ}
    (h : TilesInto S N b a c) : TilesInto S N a b c := by
  rcases tilesInto_iff.mp h with ⟨D, hD, hcard, hside⟩
  exact tilesInto_iff.mpr ⟨D, hD, hcard, fun t ht ↦ (hside t ht).swap_ab⟩

/-- The involutive oblique coordinate transformation $(\xi, \eta) \mapsto (X - \xi - \eta, \eta)$ as
an affine equivalence on `Plane`. -/
noncomputable def obliqueFlipXi (X : ℝ) : Plane ≃ᵃ[ℝ] Plane :=
  obliqueSwap.trans ((obliqueFlipEta X).trans obliqueSwap)

@[simp]
theorem obliqueFlipXi_oblique (X ξ η : ℝ) :
    obliqueFlipXi X (oblique ξ η) = oblique (X - ξ - η) η := by
  change obliqueSwap (obliqueFlipEta X (obliqueSwap (oblique ξ η))) = oblique (X - ξ - η) η
  rw [obliqueSwap_oblique, obliqueFlipEta_oblique, obliqueSwap_oblique]; congr 1; ring

theorem dist_obliqueFlipXi (X : ℝ) (p q : Plane) :
    dist (obliqueFlipXi X p) (obliqueFlipXi X q) = dist p q := by
  change dist (obliqueSwap (obliqueFlipEta X (obliqueSwap p)))
    (obliqueSwap (obliqueFlipEta X (obliqueSwap q))) = dist p q
  rw [dist_obliqueSwap, dist_obliqueFlipEta, dist_obliqueSwap]

private lemma obliqueXi_add' (p q : Plane) : obliqueXi (p + q) = obliqueXi p + obliqueXi q := by
  conv_lhs => rw [← oblique_obliqueXi_obliqueEta p, ← oblique_obliqueXi_obliqueEta q,
    ← oblique_add, obliqueXi_oblique]

private lemma obliqueEta_add' (p q : Plane) : obliqueEta (p + q) = obliqueEta p + obliqueEta q := by
  conv_lhs => rw [← oblique_obliqueXi_obliqueEta p, ← oblique_obliqueXi_obliqueEta q,
    ← oblique_add, obliqueEta_oblique]

private lemma obliqueXi_smul' (c : ℝ) (p : Plane) : obliqueXi (c • p) = c * obliqueXi p := by
  conv_lhs => rw [← oblique_obliqueXi_obliqueEta p, ← oblique_smul, obliqueXi_oblique]

private lemma obliqueEta_smul' (c : ℝ) (p : Plane) : obliqueEta (c • p) = c * obliqueEta p := by
  conv_lhs => rw [← oblique_obliqueXi_obliqueEta p, ← oblique_smul, obliqueEta_oblique]

/-- The involutive linear equivalence on `Plane` defined in oblique coordinates by
$(\xi, \eta) \mapsto \frac{1}{c}(-b \xi - (a+b)\eta, -a \xi + b \eta)$, which rotates/reflects the
axis vectors $(1, 0)$ and $(0, 1)$ onto $\frac{1}{c}(-b, -a)$ and $\frac{1}{c}(-(a+b), b)$. -/
noncomputable def TileSetup.obliqueRotCLinearEquiv (R : TileSetup) : Plane ≃ₗ[ℝ] Plane :=
  let a : ℝ := R.a; let b : ℝ := R.b; let c : ℝ := R.c
  let f : Plane →ₗ[ℝ] Plane :=
    { toFun := fun p ↦
        oblique ((-b * obliqueXi p - (a + b) * obliqueEta p) / c)
          ((-a * obliqueXi p + b * obliqueEta p) / c)
      map_add' := fun p q ↦ by
        rw [obliqueXi_add', obliqueEta_add', ← oblique_add]; congr 1 <;> ring
      map_smul' := fun r p ↦ by
        rw [RingHom.id_apply, obliqueXi_smul', obliqueEta_smul', ← oblique_smul]; congr 1 <;> ring }
  LinearEquiv.ofInvolutive f fun p ↦ by
    have hc : (R.c : ℝ) ≠ 0 := R.c_pos_real.ne'
    have hlaw := R.law_of_cosines_real
    let ξ := obliqueXi p; let η := obliqueEta p
    change oblique ((-b * obliqueXi (f p) - (a + b) * obliqueEta (f p)) / c)
      ((-a * obliqueXi (f p) + b * obliqueEta (f p)) / c) = p
    rw [show obliqueXi (f p) = (-b * ξ - (a + b) * η) / c from obliqueXi_oblique _ _,
      show obliqueEta (f p) = (-a * ξ + b * η) / c from obliqueEta_oblique _ _]
    have h1 : (-b * ((-b * ξ - (a + b) * η) / c) - (a + b) * ((-a * ξ + b * η) / c)) / c = ξ := by
      dsimp [a, b, c]; field_simp; rw [hlaw]; ring
    have h2 : (-a * ((-b * ξ - (a + b) * η) / c) + b * ((-a * ξ + b * η) / c)) / c = η := by
      dsimp [a, b, c]; field_simp; rw [hlaw]; ring
    rw [h1, h2]; exact oblique_obliqueXi_obliqueEta p

/-- The involutive affine equivalence on `Plane` translating `R.obliqueRotCLinearEquiv` by
`oblique ξ₀ 0`. -/
noncomputable def TileSetup.obliqueRotC (R : TileSetup) (ξ₀ : ℝ) : Plane ≃ᵃ[ℝ] Plane :=
  R.obliqueRotCLinearEquiv.toAffineEquiv.trans (AffineEquiv.vaddConst ℝ (oblique ξ₀ 0))

@[simp]
theorem TileSetup.obliqueRotC_oblique (R : TileSetup) (ξ₀ ξ η : ℝ) :
    R.obliqueRotC ξ₀ (oblique ξ η) =
      oblique (ξ₀ + (-(R.b : ℝ) * ξ - (R.a + R.b) * η) / R.c)
        ((-(R.a : ℝ) * ξ + R.b * η) / R.c) := by
  change oblique ((-(R.b : ℝ) * obliqueXi (oblique ξ η) -
      (R.a + R.b) * obliqueEta (oblique ξ η)) / R.c)
    ((-(R.a : ℝ) * obliqueXi (oblique ξ η) + R.b * obliqueEta (oblique ξ η)) / R.c) +ᵥ
      oblique ξ₀ 0 = _
  rw [obliqueXi_oblique, obliqueEta_oblique, vadd_eq_add, ← oblique_add]; congr 1 <;> ring

theorem TileSetup.dist_obliqueRotC (R : TileSetup) (ξ₀ : ℝ) (p q : Plane) :
    dist (R.obliqueRotC ξ₀ p) (R.obliqueRotC ξ₀ q) = dist p q := by
  have hc : (R.c : ℝ) ≠ 0 := R.c_pos_real.ne'
  have hlaw := R.law_of_cosines_real
  rw [← oblique_obliqueXi_obliqueEta p, ← oblique_obliqueXi_obliqueEta q,
    R.obliqueRotC_oblique, R.obliqueRotC_oblique]
  refine dist_oblique_eq_of_sq dist_nonneg ?_
  rw [dist_oblique_sq]; field_simp; rw [hlaw]; ring

/-! ### Section 2: Canonical $(2\alpha, 2\beta, \alpha+\beta)$ Triangle (`arithmeticTriangle`) -/

/-- Double-angle cosine formulas for $\alpha$ and $\beta$ in a `TileSetup`. -/
theorem TileSetup.cos_two_alpha (R : TileSetup) :
    Real.cos (2 * R.alpha) =
      (-((R.a : ℝ) ^ 2) + 2 * R.a * R.b + 2 * (R.b : ℝ) ^ 2) / (2 * (R.c : ℝ) ^ 2) := by
  have hc : (R.c : ℝ) ≠ 0 := R.c_pos_real.ne'
  rw [Real.cos_two_mul, R.cos_alpha]; field_simp
  linear_combination -2 * R.law_of_cosines_real

theorem TileSetup.cos_two_beta (R : TileSetup) :
    Real.cos (2 * R.beta) =
      (2 * (R.a : ℝ) ^ 2 + 2 * R.a * R.b - (R.b : ℝ) ^ 2) / (2 * (R.c : ℝ) ^ 2) := by
  have hc : (R.c : ℝ) ≠ 0 := R.c_pos_real.ne'
  rw [Real.cos_two_mul, R.cos_beta]; field_simp
  linear_combination -2 * R.law_of_cosines_real

/-- Any triangle `t` in `Plane` with side lengths
`(k * ((a + 2b) * a), k * ((b + 2a) * b), k * c ^ 2)` ($k > 0$) has angles
`(2α, 2β, α + β)` and area $\frac{\sqrt{3}}{4} k^2 (a+2b)(b+2a) ab$. -/
theorem TileSetup.hasSidesAndAngles_of_arithmetic (R : TileSetup)
    {t : Affine.Triangle ℝ Plane} {k : ℝ} (hk : 0 < k)
    (h12 : dist (t.points 1) (t.points 2) = k * (((R.a : ℝ) + 2 * R.b) * R.a))
    (h20 : dist (t.points 2) (t.points 0) = k * (((R.b : ℝ) + 2 * R.a) * R.b))
    (h01 : dist (t.points 0) (t.points 1) = k * (R.c : ℝ) ^ 2) :
    HasSidesAndAngles t
        (k * (((R.a : ℝ) + 2 * R.b) * R.a))
        (k * (((R.b : ℝ) + 2 * R.a) * R.b))
        (k * (R.c : ℝ) ^ 2)
        (2 * R.alpha) (2 * R.beta) (R.alpha + R.beta) ∧
      t.volume =
        Real.sqrt 3 / 4 *
          (k ^ 2 * (((R.a : ℝ) + 2 * R.b) * (R.b + 2 * R.a) * (R.a * R.b))) := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  have h10 : dist (t.points 1) (t.points 0) = k * (R.c : ℝ) ^ 2 := by rw [dist_comm, h01]
  have h21' : dist (t.points 2) (t.points 1) = k * (((R.a : ℝ) + 2 * R.b) * R.a) := by
    rw [dist_comm, h12]
  have h02' : dist (t.points 0) (t.points 2) = k * (((R.b : ℝ) + 2 * R.a) * R.b) := by
    rw [dist_comm, h20]
  have hα0 : 0 ≤ 2 * R.alpha := by linarith [R.alpha_pos]
  have hαπ : 2 * R.alpha ≤ Real.pi := by linarith [R.alpha_lt_pi_div_three, Real.pi_pos]
  have hβ0 : 0 ≤ 2 * R.beta := by linarith [R.beta_pos]
  have hβπ : 2 * R.beta ≤ Real.pi := by linarith [R.beta_lt_pi_div_three, Real.pi_pos]
  have hγ0 : 0 ≤ R.alpha + R.beta := by linarith [R.alpha_pos, R.beta_pos]
  have hγπ : R.alpha + R.beta ≤ Real.pi := by linarith [R.alpha_add_beta, Real.pi_pos]
  have hang0 : ∠ (t.points 1) (t.points 0) (t.points 2) = 2 * R.alpha := by
    refine angle_eq_of_dist_sq h10 h20 h12 (by positivity) (by positivity) hα0 hαπ ?_
    rw [R.cos_two_alpha]
    have hc2 : (R.c : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination
      ((R.c : ℝ) ^ 2 + (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2 + (R.a : ℝ) * R.b) * hlaw
  have hang1 : ∠ (t.points 2) (t.points 1) (t.points 0) = 2 * R.beta := by
    refine angle_eq_of_dist_sq h21' h01 h20 (by positivity) (by positivity) hβ0 hβπ ?_
    rw [R.cos_two_beta]
    have hc2 : (R.c : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp
    linear_combination
      ((R.c : ℝ) ^ 2 + (R.a : ℝ) ^ 2 + (R.b : ℝ) ^ 2 + (R.a : ℝ) * R.b) * hlaw
  have hang2 : ∠ (t.points 0) (t.points 2) (t.points 1) = R.alpha + R.beta := by
    refine angle_eq_of_dist_sq h02' h12 h01 (by positivity) (by positivity) hγ0 hγπ ?_
    rw [R.alpha_add_beta, Real.cos_pi_div_three, hlaw]; ring
  have hvol : t.volume =
      Real.sqrt 3 / 4 *
        (k ^ 2 * (((R.a : ℝ) + 2 * R.b) * (R.b + 2 * R.a) * (R.a * R.b))) := by
    have h02_ne : (0 : Fin 3) ≠ 2 := by decide
    have h01_ne : (0 : Fin 3) ≠ 1 := by decide
    have h21_ne : (2 : Fin 3) ≠ 1 := by decide
    rw [t.volume_eq_mul_sin h02_ne h01_ne h21_ne, hang2, R.alpha_add_beta,
      Real.sin_pi_div_three, h02', dist_comm (t.points 2), h12]; ring
  exact ⟨hasSidesAndAngles_iff.mpr ⟨1, h12, h20, h01, hang0, hang1, hang2⟩, hvol⟩

/-- Canonical $(2\alpha, 2\beta, \alpha+\beta)$ triangle in `Plane` with scale factor $k > 0$ and
$\pi/3$-vertex at `oblique ξ₀ η₀`:
`0 ↦ oblique ξ₀ (η₀ + k(b+2a)b)`, `1 ↦ oblique (ξ₀ + k(a+2b)a) η₀`, `2 ↦ oblique ξ₀ η₀`. -/
noncomputable def arithmeticTriangle (R : TileSetup) (ξ₀ η₀ k : ℝ) (hk : 0 < k) :
    Affine.Triangle ℝ Plane :=
  obliqueTriangle
    ξ₀ (η₀ + k * (((R.b : ℝ) + 2 * R.a) * R.b))
    (ξ₀ + k * (((R.a : ℝ) + 2 * R.b) * R.a)) η₀
    ξ₀ η₀ (by
      have ha := R.a_pos_real; have hb := R.b_pos_real
      have hdet :
          (ξ₀ + k * (((R.a : ℝ) + 2 * R.b) * R.a) - ξ₀) *
            (η₀ - (η₀ + k * (((R.b : ℝ) + 2 * R.a) * R.b))) -
          (η₀ - (η₀ + k * (((R.b : ℝ) + 2 * R.a) * R.b))) * (ξ₀ - ξ₀) =
          -(k ^ 2 * (((R.a : ℝ) + 2 * R.b) * R.a) * (((R.b : ℝ) + 2 * R.a) * R.b)) := by ring
      rw [hdet]; exact neg_ne_zero.mpr (by positivity))

theorem arithmeticTriangle_congr (R : TileSetup) {ξ₀ η₀ k₁ k₂ : ℝ}
    {hk₁ : 0 < k₁} {hk₂ : 0 < k₂} (h : k₁ = k₂) :
    arithmeticTriangle R ξ₀ η₀ k₁ hk₁ = arithmeticTriangle R ξ₀ η₀ k₂ hk₂ := by
  subst h; rfl

@[simp]
theorem arithmeticTriangle_points_zero (R : TileSetup) (ξ₀ η₀ k : ℝ) (hk : 0 < k) :
    (arithmeticTriangle R ξ₀ η₀ k hk).points 0 =
      oblique ξ₀ (η₀ + k * (((R.b : ℝ) + 2 * R.a) * R.b)) := by
  simp [arithmeticTriangle]

@[simp]
theorem arithmeticTriangle_points_one (R : TileSetup) (ξ₀ η₀ k : ℝ) (hk : 0 < k) :
    (arithmeticTriangle R ξ₀ η₀ k hk).points 1 =
      oblique (ξ₀ + k * (((R.a : ℝ) + 2 * R.b) * R.a)) η₀ := by
  simp [arithmeticTriangle]

@[simp]
theorem arithmeticTriangle_points_two (R : TileSetup) (ξ₀ η₀ k : ℝ) (hk : 0 < k) :
    (arithmeticTriangle R ξ₀ η₀ k hk).points 2 = oblique ξ₀ η₀ := by
  simp [arithmeticTriangle]

theorem closedInterior_arithmeticTriangle_subset_of_mem (R : TileSetup) {ξ₀ η₀ k : ℝ}
    (hk : 0 < k) {s : Set Plane} (hs : Convex ℝ s)
    (h0 : oblique ξ₀ (η₀ + k * (((R.b : ℝ) + 2 * R.a) * R.b)) ∈ s)
    (h1 : oblique (ξ₀ + k * (((R.a : ℝ) + 2 * R.b) * R.a)) η₀ ∈ s)
    (h2 : oblique ξ₀ η₀ ∈ s) :
    (arithmeticTriangle R ξ₀ η₀ k hk).closedInterior ⊆ s := by
  rw [← (arithmeticTriangle R ξ₀ η₀ k hk).convexHull_eq_closedInterior]
  refine convexHull_min ?_ hs; rintro _ ⟨r, rfl⟩
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    arithmeticTriangle_points_zero, arithmeticTriangle_points_one, arithmeticTriangle_points_two]
  exacts [h0, h1, h2]

theorem disjoint_interior_arithmeticTriangle_of_le (R : TileSetup)
    {ξ₀ η₀ k ξ₀' η₀' k' : ℝ} (hk : 0 < k) (hk' : 0 < k') (a b c : ℝ)
    (h0 : a * ξ₀ + b * (η₀ + k * (((R.b : ℝ) + 2 * R.a) * R.b)) ≤ c)
    (h1 : a * (ξ₀ + k * (((R.a : ℝ) + 2 * R.b) * R.a)) + b * η₀ ≤ c)
    (h2 : a * ξ₀ + b * η₀ ≤ c)
    (hstrict : a * ξ₀ + b * (η₀ + k * (((R.b : ℝ) + 2 * R.a) * R.b)) < c ∨
      a * (ξ₀ + k * (((R.a : ℝ) + 2 * R.b) * R.a)) + b * η₀ < c ∨ a * ξ₀ + b * η₀ < c)
    (h0' : c ≤ a * ξ₀' + b * (η₀' + k' * (((R.b : ℝ) + 2 * R.a) * R.b)))
    (h1' : c ≤ a * (ξ₀' + k' * (((R.a : ℝ) + 2 * R.b) * R.a)) + b * η₀')
    (h2' : c ≤ a * ξ₀' + b * η₀') :
    Disjoint (interior (arithmeticTriangle R ξ₀ η₀ k hk).closedInterior)
      (interior (arithmeticTriangle R ξ₀' η₀' k' hk').closedInterior) := by
  refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
    (arithmeticTriangle R ξ₀ η₀ k hk) (arithmeticTriangle R ξ₀' η₀' k' hk')
    (obliqueForm a b) c (fun r ↦ ?_) ?_ (fun r ↦ ?_)
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      arithmeticTriangle_points_zero, arithmeticTriangle_points_one, arithmeticTriangle_points_two,
      obliqueForm_oblique]; exacts [h0, h1, h2]
  · rcases hstrict with hlt | hlt | hlt
    · exact ⟨0, by simpa only [arithmeticTriangle_points_zero, obliqueForm_oblique] using hlt⟩
    · exact ⟨1, by simpa only [arithmeticTriangle_points_one, obliqueForm_oblique] using hlt⟩
    · exact ⟨2, by simpa only [arithmeticTriangle_points_two, obliqueForm_oblique] using hlt⟩
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      arithmeticTriangle_points_zero, arithmeticTriangle_points_one, arithmeticTriangle_points_two,
      obliqueForm_oblique]; exacts [h0', h1', h2']

/-- `arithmeticTriangle R ξ₀ η₀ k hk` has side lengths
$(k(a+2b)a, k(b+2a)b, k c^2)$, angles $(2\alpha, 2\beta, \alpha+\beta)$, and area
$\frac{\sqrt{3}}{4} k^2 (a+2b)(b+2a) ab$. -/
theorem hasSidesAndAngles_arithmeticTriangle (R : TileSetup) (ξ₀ η₀ : ℝ) {k : ℝ} (hk : 0 < k) :
    HasSidesAndAngles (arithmeticTriangle R ξ₀ η₀ k hk)
        (k * (((R.a : ℝ) + 2 * R.b) * R.a))
        (k * (((R.b : ℝ) + 2 * R.a) * R.b))
        (k * (R.c : ℝ) ^ 2)
        (2 * R.alpha) (2 * R.beta) (R.alpha + R.beta) ∧
      (arithmeticTriangle R ξ₀ η₀ k hk).volume =
        Real.sqrt 3 / 4 *
          (k ^ 2 * (((R.a : ℝ) + 2 * R.b) * (R.b + 2 * R.a) * (R.a * R.b))) := by
  have ha := R.a_pos_real; have hb := R.b_pos_real; have hc := R.c_pos_real
  have hlaw := R.law_of_cosines_real
  refine R.hasSidesAndAngles_of_arithmetic hk ?_ ?_ ?_ <;>
    simp only [arithmeticTriangle, obliqueTriangle_points_zero, obliqueTriangle_points_one,
      obliqueTriangle_points_two]
  · exact dist_oblique_eq_of_sq (by positivity) (by ring)
  · exact dist_oblique_eq_of_sq (by positivity) (by ring)
  · exact dist_oblique_eq_of_sq (by positivity) (by rw [hlaw]; ring)

/-- Point membership criterion for `(arithmeticTriangle R ξ₀ η₀ k hk).closedInterior`:
a point `oblique ξ η` lies in the triangle whenever `ξ₀ ≤ ξ`, `η₀ ≤ η`, and
`((b + 2a) * b) * (ξ - ξ₀) + ((a + 2b) * a) * (η - η₀) ≤ k * ((a + 2b) * a) * ((b + 2a) * b)`. -/
theorem oblique_mem_arithmeticTriangle (R : TileSetup) {ξ₀ η₀ k ξ η : ℝ} (hk : 0 < k)
    (hξ : ξ₀ ≤ ξ) (hη : η₀ ≤ η)
    (hsum : (((R.b : ℝ) + 2 * R.a) * R.b) * (ξ - ξ₀) +
        (((R.a : ℝ) + 2 * R.b) * R.a) * (η - η₀) ≤
      k * (((R.a : ℝ) + 2 * R.b) * R.a) * (((R.b : ℝ) + 2 * R.a) * R.b)) :
    oblique ξ η ∈ (arithmeticTriangle R ξ₀ η₀ k hk).closedInterior := by
  have ha := R.a_pos_real; have hb := R.b_pos_real
  let U := k * (((R.a : ℝ) + 2 * R.b) * R.a)
  let V := k * (((R.b : ℝ) + 2 * R.a) * R.b)
  have hU : 0 < U := by positivity
  have hV : 0 < V := by positivity
  rw [← (arithmeticTriangle R ξ₀ η₀ k hk).convexHull_eq_closedInterior]
  let α := (ξ - ξ₀) / U
  let β := (η - η₀) / V
  have hα : 0 ≤ α := div_nonneg (by linarith) hU.le
  have hβ : 0 ≤ β := div_nonneg (by linarith) hV.le
  have hαβ : α + β ≤ 1 := by
    have hUV : 0 < U * V := mul_pos hU hV
    have hle : (ξ - ξ₀) * V + (η - η₀) * U ≤ U * V := by dsimp [U, V]; nlinarith
    have hdiv : ((ξ - ξ₀) * V + (η - η₀) * U) / (U * V) ≤ 1 := (div_le_one hUV).mpr hle
    have hsplit : ((ξ - ξ₀) * V + (η - η₀) * U) / (U * V) = α + β := by
      dsimp [α, β]; field_simp
    linarith
  have hαU : α * U = ξ - ξ₀ := div_mul_cancel₀ _ hU.ne'
  have hβV : β * V = η - η₀ := div_mul_cancel₀ _ hV.ne'
  let v := (arithmeticTriangle R ξ₀ η₀ k hk).points
  have hpt : oblique ξ η = ∑ i : Fin 3, (![β, α, 1 - α - β] : Fin 3 → ℝ) i • v i := by
    rw [Fin.sum_univ_three]
    change oblique ξ η = β • v 0 + α • v 1 + (1 - α - β) • v 2
    simp only [v, arithmeticTriangle, obliqueTriangle_points_zero, obliqueTriangle_points_one,
      obliqueTriangle_points_two, ← oblique_smul, ← oblique_add]
    congr 1
    · dsimp [U] at hαU; linear_combination -1 * hαU
    · dsimp [V] at hβV; linear_combination -1 * hβV
  rw [hpt]
  refine (convex_convexHull ℝ (Set.range v)).sum_mem (fun i _ ↦ ?_) ?_
    (fun i _ ↦ subset_convexHull ℝ (Set.range v) ⟨i, rfl⟩)
  · fin_cases i <;> dsimp <;> linarith
  · rw [Fin.sum_univ_three]; dsimp; ring

/-! ### Section 3: Affine Image, Inclusion, and Interior-Disjointness Helpers -/

theorem image_closedInterior_eq_of_points (e : Plane ≃ᵃ[ℝ] Plane)
    (T₀ T₁ : Affine.Triangle ℝ Plane)
    (h0 : e (T₀.points 0) = T₁.points 0) (h1 : e (T₀.points 1) = T₁.points 1)
    (h2 : e (T₀.points 2) = T₁.points 2) : e '' T₀.closedInterior = T₁.closedInterior := by
  change e.toAffineMap '' T₀.closedInterior = T₁.closedInterior
  rw [← T₀.convexHull_eq_closedInterior, ← T₁.convexHull_eq_closedInterior,
    e.toAffineMap.image_convexHull]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_range, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    fin_cases i; exacts [⟨0, h0.symm⟩, ⟨1, h1.symm⟩, ⟨2, h2.symm⟩]
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨T₀.points 0, ⟨0, rfl⟩, h0⟩
    · exact ⟨T₀.points 1, ⟨1, rfl⟩, h1⟩
    · exact ⟨T₀.points 2, ⟨2, rfl⟩, h2⟩

theorem image_vadd_arithmeticTriangle (R : TileSetup) (ξ₀ η₀ : ℝ) {k : ℝ} (hk : 0 < k) :
    (fun x ↦ oblique ξ₀ η₀ + x) '' (arithmeticTriangle R 0 0 k hk).closedInterior =
      (arithmeticTriangle R ξ₀ η₀ k hk).closedInterior := by
  let T₀ := arithmeticTriangle R 0 0 k hk
  let e : Plane ≃ᵃ[ℝ] Plane := AffineEquiv.vaddConst ℝ (oblique ξ₀ η₀)
  have he : (fun x ↦ oblique ξ₀ η₀ + x) '' T₀.closedInterior = e '' T₀.closedInterior := by
    ext y; simp [e, vadd_eq_add, add_comm]
  rw [he]
  refine image_closedInterior_eq_of_points e T₀ (arithmeticTriangle R ξ₀ η₀ k hk) ?_ ?_ ?_ <;>
    simp [T₀, arithmeticTriangle, e, vadd_eq_add, ← oblique_add, add_comm]

theorem image_obliqueSwap_arithmeticTriangle (R : TileSetup) (ξ₀ η₀ : ℝ)
    {k : ℝ} (hk : 0 < k) :
    obliqueSwap '' (arithmeticTriangle R.swap η₀ ξ₀ k hk).closedInterior =
      (arithmeticTriangle R ξ₀ η₀ k hk).closedInterior := by
  change obliqueSwap.toAffineMap '' _ = _
  rw [← (arithmeticTriangle R.swap η₀ ξ₀ k hk).convexHull_eq_closedInterior,
    ← (arithmeticTriangle R ξ₀ η₀ k hk).convexHull_eq_closedInterior,
    obliqueSwap.toAffineMap.image_convexHull]
  congr 1; ext p; simp only [Set.mem_image, Set.mem_range, AffineEquiv.coe_toAffineMap]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; fin_cases i
    · exact ⟨1, by simp only [arithmeticTriangle, TileSetup.swap, Fin.zero_eta,
        obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueSwap_oblique]⟩
    · exact ⟨0, by simp only [arithmeticTriangle, TileSetup.swap, Fin.mk_one,
        obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueSwap_oblique]⟩
    · exact ⟨2, by simp only [arithmeticTriangle, TileSetup.swap, Fin.reduceFinMk,
        obliqueTriangle_points_two, obliqueSwap_oblique]⟩
  · rintro ⟨i, rfl⟩; fin_cases i
    · exact ⟨(arithmeticTriangle R.swap η₀ ξ₀ k hk).points 1, ⟨1, rfl⟩, by simp only
        [arithmeticTriangle, TileSetup.swap, Fin.zero_eta, obliqueTriangle_points_zero,
          obliqueTriangle_points_one, obliqueSwap_oblique]⟩
    · exact ⟨(arithmeticTriangle R.swap η₀ ξ₀ k hk).points 0, ⟨0, rfl⟩, by simp only
        [arithmeticTriangle, TileSetup.swap, Fin.mk_one, obliqueTriangle_points_zero,
          obliqueTriangle_points_one, obliqueSwap_oblique]⟩
    · exact ⟨(arithmeticTriangle R.swap η₀ ξ₀ k hk).points 2, ⟨2, rfl⟩, by simp only
        [arithmeticTriangle, TileSetup.swap, Fin.reduceFinMk, obliqueTriangle_points_two,
          obliqueSwap_oblique]⟩

theorem closedInterior_obliqueTriangle_subset_of_mem
    {ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ} (hdet : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0)
    {s : Set Plane} (hs : Convex ℝ s)
    (h0 : oblique ξ₀ η₀ ∈ s) (h1 : oblique ξ₁ η₁ ∈ s) (h2 : oblique ξ₂ η₂ ∈ s) :
    (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet).closedInterior ⊆ s := by
  rw [← (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet).convexHull_eq_closedInterior]
  refine convexHull_min ?_ hs; rintro _ ⟨r, rfl⟩
  fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueTriangle_points_two]
  exacts [h0, h1, h2]

theorem disjoint_interior_obliqueTriangle_of_le
    {ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ} (hdet : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0)
    {ξ₀' η₀' ξ₁' η₁' ξ₂' η₂' : ℝ}
    (hdet' : (ξ₁' - ξ₀') * (η₂' - η₀') - (η₁' - η₀') * (ξ₂' - ξ₀') ≠ 0) (a b c : ℝ)
    (h0 : a * ξ₀ + b * η₀ ≤ c) (h1 : a * ξ₁ + b * η₁ ≤ c) (h2 : a * ξ₂ + b * η₂ ≤ c)
    (hstrict : a * ξ₀ + b * η₀ < c ∨ a * ξ₁ + b * η₁ < c ∨ a * ξ₂ + b * η₂ < c)
    (h0' : c ≤ a * ξ₀' + b * η₀') (h1' : c ≤ a * ξ₁' + b * η₁') (h2' : c ≤ a * ξ₂' + b * η₂') :
    Disjoint (interior (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet).closedInterior)
      (interior (obliqueTriangle ξ₀' η₀' ξ₁' η₁' ξ₂' η₂' hdet').closedInterior) := by
  refine Affine.Triangle.disjoint_interior_of_affineMap_le_of_le
    (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet) (obliqueTriangle ξ₀' η₀' ξ₁' η₁' ξ₂' η₂' hdet')
    (obliqueForm a b) c (fun r ↦ ?_) ?_ (fun r ↦ ?_)
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueTriangle_points_two,
      obliqueForm_oblique]; exacts [h0, h1, h2]
  · rcases hstrict with hlt | hlt | hlt
    · exact ⟨0, by simpa only [obliqueTriangle_points_zero, obliqueForm_oblique] using hlt⟩
    · exact ⟨1, by simpa only [obliqueTriangle_points_one, obliqueForm_oblique] using hlt⟩
    · exact ⟨2, by simpa only [obliqueTriangle_points_two, obliqueForm_oblique] using hlt⟩
  · fin_cases r <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueTriangle_points_two,
      obliqueForm_oblique]; exacts [h0', h1', h2']

theorem disjoint_interior_obliqueTriangle_idealTrapezoid_of_le
    {ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ} (hdet : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0)
    (ξ_t η_t x y a b c : ℝ)
    (h0 : a * ξ₀ + b * η₀ ≤ c) (h1 : a * ξ₁ + b * η₁ ≤ c) (h2 : a * ξ₂ + b * η₂ ≤ c)
    (hstrict : a * ξ₀ + b * η₀ < c ∨ a * ξ₁ + b * η₁ < c ∨ a * ξ₂ + b * η₂ < c)
    (ht0 : c ≤ a * ξ_t + b * η_t) (ht1 : c ≤ a * (ξ_t + x + y) + b * η_t)
    (ht2 : c ≤ a * (ξ_t + x) + b * (η_t + y)) (ht3 : c ≤ a * ξ_t + b * (η_t + y)) :
    Disjoint (interior (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet).closedInterior)
      (interior (idealTrapezoid ξ_t η_t x y)) := by
  let t := obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet
  rw [← t.convexHull_eq_closedInterior, idealTrapezoid_def]
  refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm a b) c ?_ ?_ ?_
  · rintro _ ⟨r, rfl⟩; fin_cases r <;> simp only [t, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueTriangle_points_two,
      obliqueForm_oblique]; exacts [h0, h1, h2]
  · rcases hstrict with hlt | hlt | hlt
    · exact ⟨t.points 0, ⟨0, rfl⟩,
        by simpa only [t, obliqueTriangle_points_zero, obliqueForm_oblique] using hlt⟩
    · exact ⟨t.points 1, ⟨1, rfl⟩,
        by simpa only [t, obliqueTriangle_points_one, obliqueForm_oblique] using hlt⟩
    · exact ⟨t.points 2, ⟨2, rfl⟩,
        by simpa only [t, obliqueTriangle_points_two, obliqueForm_oblique] using hlt⟩
  · rintro _ (rfl | rfl | rfl | rfl) <;> simp only [obliqueForm_oblique]
    exacts [ht0, ht1, ht2, ht3]

theorem disjoint_interior_idealTrapezoid_obliqueTriangle_of_le
    (ξ_t η_t x y : ℝ)
    {ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ : ℝ} (hdet : (ξ₁ - ξ₀) * (η₂ - η₀) - (η₁ - η₀) * (ξ₂ - ξ₀) ≠ 0)
    (a b c : ℝ) (ht0 : a * ξ_t + b * η_t < c) (ht1 : a * (ξ_t + x + y) + b * η_t ≤ c)
    (ht2 : a * (ξ_t + x) + b * (η_t + y) ≤ c) (ht3 : a * ξ_t + b * (η_t + y) ≤ c)
    (h0 : c ≤ a * ξ₀ + b * η₀) (h1 : c ≤ a * ξ₁ + b * η₁) (h2 : c ≤ a * ξ₂ + b * η₂) :
    Disjoint (interior (idealTrapezoid ξ_t η_t x y))
      (interior (obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet).closedInterior) := by
  let t := obliqueTriangle ξ₀ η₀ ξ₁ η₁ ξ₂ η₂ hdet
  rw [idealTrapezoid_def, ← t.convexHull_eq_closedInterior]
  refine disjoint_interior_convexHull_of_affineMap_le_of_le (obliqueForm a b) c
    ?_ ⟨oblique ξ_t η_t, by simp [-oblique_zero_zero],
      by simpa only [obliqueForm_oblique] using ht0⟩ ?_
  · rintro _ (rfl | rfl | rfl | rfl) <;> simp only [obliqueForm_oblique]
    exacts [ht0.le, ht1, ht2, ht3]
  · rintro _ ⟨r, rfl⟩; fin_cases r <;> simp only [t, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      obliqueTriangle_points_zero, obliqueTriangle_points_one, obliqueTriangle_points_two,
      obliqueForm_oblique]; exacts [h0, h1, h2]

end Papers.arxiv_2512_22696
