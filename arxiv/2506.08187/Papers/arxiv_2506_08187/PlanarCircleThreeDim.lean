module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Dembny, Mikołaj Sierżęga,
   "Geometric aspects of the Harnack Inequality for a nonlocal heat equation", arXiv:2506.08187,
   https://arxiv.org/abs/2506.08187. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.JumpDirichletHeatKernel.CauchySubordination
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic

/-!
# Three-Dimensional Vertical-Plane Circle and Two-Dimensional Spatial Chord Ratio

Formalization of Sections 2.2, 2.3, and 2.4 of Mateusz Dembny and Mikołaj Sierżęga,
*Geometric aspects of the Harnack Inequality for a nonlocal heat equation*, `arXiv:2506.08187v1`.

Given two points $A = (x_1, y_1, t_1)$ and $B = (x_2, y_2, t_2)$ in
$\mathbb{R}^2 \times (0, \infty)$ with distinct spatial projections
$A' = (x_1, y_1) \neq (x_2, y_2) = B'$, the vertical plane $P$ through $A, B, A', B'$ intersects
$\{t = 0\}$ in the affine line $(x_2 - x_1)(y - y_1) - (y_2 - y_1)(x - x_1) = 0$. Within this
vertical plane there is a unique circle centered at $O' = (x_0, y_0, 0)$ passing through $A$ and
$B$, intersecting $\{t = 0\}$ at $x_*$ and $x^*$. Evaluating the two-dimensional Poisson kernel
`ProbabilityTheory.cauchyPoissonHeatKernel` on `EuclideanSpace ℝ (Fin 2)` yields the cube-root
chord-ratio identity
$D_{20} D_{13} / (D_{10} D_{23}) = ((K(A, x_*)/K(B, x_*))(K(B, x^*)/K(A, x^*)))^{1/3}$.

## Main declarations

* `Papers.arxiv_2506_08187.inVerticalPlane3D`,
  `Papers.arxiv_2506_08187.inVerticalPlane3D_iff_mem_affineSpan`,
  `Papers.arxiv_2506_08187.inVerticalPlane3D_iff_mem_verticalPlane_prod`: defining linear
  equation of the vertical plane through $A, B, A', B'$ and its equivalence with membership in the
  spatial affine line and lifted 3D affine vertical plane.
* `Papers.arxiv_2506_08187.circleCenter3DX`,
  `Papers.arxiv_2506_08187.circleCenter3DY`,
  `Papers.arxiv_2506_08187.circleRadius3D`,
  `Papers.arxiv_2506_08187.circleEndpointLower3D`,
  `Papers.arxiv_2506_08187.circleEndpointUpper3D`: center $O' = (x_0, y_0)$, radius $r$, and
  $\{t = 0\}$ boundary intersections
  $x_*, x^* \in \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ 2)$.
* `Papers.arxiv_2506_08187.circleCenter3D_mem_plane_and_equidistant`,
  `Papers.arxiv_2506_08187.circleCenter3D_unique`,
  `Papers.arxiv_2506_08187.circleEndpoints3D_eq_iff`: existence and uniqueness of $O'$ and exact
  characterization of the boundary intersections $x_*, x^*$.
* `Papers.arxiv_2506_08187.poissonKernel2D`,
  `Papers.arxiv_2506_08187.poissonKernel2D_eq_cauchyPoissonHeatKernel`: explicit two-dimensional
  Poisson kernel formula and its equality with `ProbabilityTheory.cauchyPoissonHeatKernel`.
* `Papers.arxiv_2506_08187.twoDimSpatial_chord_ratio_eq_poisson_rpow`,
  `Papers.arxiv_2506_08187.twoDimSpatial_chord_ratio_eq_poissonKernel2D_rpow`,
  `Papers.arxiv_2506_08187.twoDimSpatial_concrete_witness`: cube-root chord-ratio identity on
  `ProbabilityTheory.cauchyPoissonHeatKernel`, its explicit-formula corollary, and a concrete
  non-degenerate witness.

## Source correspondence

* `main.tex` (`arXiv:2506.08187v1`, Sections 2.2–2.4):
  - Equations `(2.2)`–`(2.3)` (lines 378, 394) — `inVerticalPlane3D`,
    `inVerticalPlane3D_iff_mem_affineSpan`, `inVerticalPlane3D_iff_mem_verticalPlane_prod`.
  - System `(2.4)` and radius `(2.6)` (lines 403–408, 527) — `circleCenter3DX`, `circleCenter3DY`,
    `circleRadius3D`, `circleCenter3D_mem_plane_and_equidistant`, `circleCenter3D_unique`.
  - Endpoints `(2.7)` (line 537) — `circleEndpointLower3D`, `circleEndpointUpper3D`,
    `circleEndpoints3D_mem_plane_and_circle`, `circleEndpoints3D_eq_iff`.
  - Section 2.4 Poisson kernel & chord-ratio formula (lines 553–588) — `poissonKernel2D`,
    `poissonKernel2D_eq_cauchyPoissonHeatKernel`, `twoDimSpatial_chord_ratio_eq_poisson_rpow`,
    `twoDimSpatial_chord_ratio_eq_poissonKernel2D_rpow`.

## Formalization notes

* In Section 2.3 (lines 436–515), the intermediate linear system `(2.4)` inadvertently flips the
  sign of the left-hand side (`-2ax_0 - 2by_0 = E` instead of
  `2ax_0 + 2by_0 = t_2^2 - t_1^2 + x_2^2 - x_1^2 + y_2^2 - y_1^2`), and line 448 divides by
  $a = x_2 - x_1$ (which vanishes when $x_1 = x_2$ even if $y_1 \neq y_2$). Here
  `circleCenter3DX` and `circleCenter3DY` solve `(2.4)` directly for all
  $(x_1, y_1) \neq (x_2, y_2)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08187

open ProbabilityTheory
open scoped Real

/-! ### Vertical plane, circle center, radius, and boundary endpoints -/

/-- Defining linear equation $(x_2 - x_1)(y - y_1) - (y_2 - y_1)(x - x_1) = 0$ of the vertical
plane $P$ passing through $A(x_1, y_1, t_1)$, $B(x_2, y_2, t_2)$, and their projections $A', B'$. -/
def inVerticalPlane3D (x₁ y₁ x₂ y₂ x y : ℝ) : Prop :=
  (x₂ - x₁) * (y - y₁) - (y₂ - y₁) * (x - x₁) = 0

/-- First spatial coordinate $x_0$ of the circle center $O' = (x_0, y_0, 0)$ in the vertical plane
equidistant from $A(x_1, y_1, t_1)$ and $B(x_2, y_2, t_2)$. -/
def circleCenter3DX (x₁ y₁ t₁ x₂ y₂ t₂ : ℝ) : ℝ :=
  x₁ + (x₂ - x₁) * (t₂ ^ 2 - t₁ ^ 2 + (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) /
    (2 * ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2))

/-- Second spatial coordinate $y_0$ of the circle center $O' = (x_0, y_0, 0)$ in the vertical plane
equidistant from $A(x_1, y_1, t_1)$ and $B(x_2, y_2, t_2)$. -/
def circleCenter3DY (x₁ y₁ t₁ x₂ y₂ t₂ : ℝ) : ℝ :=
  y₁ + (y₂ - y₁) * (t₂ ^ 2 - t₁ ^ 2 + (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) /
    (2 * ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2))

/-- Radius $r = \sqrt{(x_0 - x_1)^2 + (y_0 - y_1)^2 + t_1^2}$ of the vertical-plane circle through
$A(x_1, y_1, t_1)$ and $B(x_2, y_2, t_2)$. -/
def circleRadius3D (x₁ y₁ t₁ x₂ y₂ t₂ : ℝ) : ℝ :=
  Real.sqrt ((circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂ - x₁) ^ 2 +
    (circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂ - y₁) ^ 2 + t₁ ^ 2)

/-- First intersection $x_* = O' - r \frac{B' - A'}{\|B' - A'\|}$ of the circle with $\{t = 0\}$,
represented in `EuclideanSpace ℝ (Fin 2)`. -/
def circleEndpointLower3D (x₁ y₁ t₁ x₂ y₂ t₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let d := Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2)
  let r := circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂
  WithLp.toLp 2 ![circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂ - r * (x₂ - x₁) / d,
    circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂ - r * (y₂ - y₁) / d]

/-- Second intersection $x^* = O' + r \frac{B' - A'}{\|B' - A'\|}$ of the circle with $\{t = 0\}$,
represented in `EuclideanSpace ℝ (Fin 2)`. -/
def circleEndpointUpper3D (x₁ y₁ t₁ x₂ y₂ t₂ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let d := Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2)
  let r := circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂
  WithLp.toLp 2 ![circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂ + r * (x₂ - x₁) / d,
    circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂ + r * (y₂ - y₁) / d]

/-- Two-dimensional spatial Poisson kernel
$K(x, y, t; u, v) = \frac{1}{2\pi} \frac{t}{(t^2 + (x - u)^2 + (y - v)^2)^{3/2}}$ for $t > 0$. -/
def poissonKernel2D (x y t u v : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * (t / (t ^ 2 + ((x - u) ^ 2 + (y - v) ^ 2)) ^ ((3 : ℝ) / 2))

private lemma sq_add_sq_pos_of_ne {x₁ y₁ x₂ y₂ : ℝ} (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    0 < (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 := by
  by_contra hle
  have h1 : x₂ - x₁ = 0 := by nlinarith [sq_nonneg (x₂ - x₁), sq_nonneg (y₂ - y₁)]
  have h2 : y₂ - y₁ = 0 := by nlinarith [sq_nonneg (x₂ - x₁), sq_nonneg (y₂ - y₁)]
  exact hne (Prod.ext (by linarith) (by linarith))

/-- Exact equality between the two-dimensional spatial Poisson kernel `poissonKernel2D` and
`ProbabilityTheory.cauchyPoissonHeatKernel` on `EuclideanSpace ℝ (Fin 2)` for $t > 0$. -/
theorem poissonKernel2D_eq_cauchyPoissonHeatKernel {t : ℝ} (ht : 0 < t) (x y u v : ℝ) :
    poissonKernel2D x y t u v =
      cauchyPoissonHeatKernel t (WithLp.toLp 2 ![x - u, y - v]) := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hnorm : ‖(WithLp.toLp 2 ![x - u, y - v] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
      (x - u) ^ 2 + (y - v) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  rw [cauchyPoissonHeatKernel_of_pos ht, hfin, cauchyPoissonConst_two, hnorm, poissonKernel2D]
  norm_num

/-- Both spatial projections $A'(x_1, y_1)$ and $B'(x_2, y_2)$ lie in the vertical plane $P$. -/
theorem endpoints_mem_verticalPlane3D (x₁ y₁ x₂ y₂ : ℝ) :
    inVerticalPlane3D x₁ y₁ x₂ y₂ x₁ y₁ ∧ inVerticalPlane3D x₁ y₁ x₂ y₂ x₂ y₂ := by
  refine ⟨?_, ?_⟩ <;> unfold inVerticalPlane3D <;> ring

/-- Whenever $(x_1, y_1) \neq (x_2, y_2)$, the vertical-plane equation `inVerticalPlane3D` holds
precisely when $(x, y)$ belongs to the affine line spanned by $(x_1, y_1)$ and $(x_2, y_2)$ in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem inVerticalPlane3D_iff_mem_affineSpan {x₁ y₁ x₂ y₂ x y : ℝ}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    inVerticalPlane3D x₁ y₁ x₂ y₂ x y ↔
      WithLp.toLp 2 ![x, y] ∈
        affineSpan ℝ
          ({WithLp.toLp 2 ![x₁, y₁], WithLp.toLp 2 ![x₂, y₂]} :
            Set (EuclideanSpace ℝ (Fin 2))) := by
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, y₁]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₂, y₂]
  let p : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  have hp : p = (p - p₁) +ᵥ p₁ := by simp [vadd_eq_add]
  change inVerticalPlane3D x₁ y₁ x₂ y₂ x y ↔ p ∈ affineSpan ℝ ({p₁, p₂} : Set _)
  rw [hp, vadd_left_mem_affineSpan_pair]
  constructor
  · intro hplane
    have hab : (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne hne).ne'
    refine ⟨((x - x₁) * (x₂ - x₁) + (y - y₁) * (y₂ - y₁)) /
      ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2), ?_⟩
    ext i
    fin_cases i
    · change (((x - x₁) * (x₂ - x₁) + (y - y₁) * (y₂ - y₁)) /
        ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2)) * (x₂ - x₁) = x - x₁
      dsimp [inVerticalPlane3D] at hplane
      field_simp [hab]
      linear_combination (y₂ - y₁) * hplane
    · change (((x - x₁) * (x₂ - x₁) + (y - y₁) * (y₂ - y₁)) /
        ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2)) * (y₂ - y₁) = y - y₁
      dsimp [inVerticalPlane3D] at hplane
      field_simp [hab]
      linear_combination -(x₂ - x₁) * hplane
  · rintro ⟨s, hs⟩
    have h0 : s * (x₂ - x₁) = x - x₁ := by
      simpa [p, p₁, p₂] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hs
    have h1 : s * (y₂ - y₁) = y - y₁ := by
      simpa [p, p₁, p₂] using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hs
    dsimp [inVerticalPlane3D]
    rw [← h0, ← h1]
    ring

/-- Whenever $(x_1, y_1) \neq (x_2, y_2)$ and $t_1 \neq 0$ or $t_2 \neq 0$, the equation
`inVerticalPlane3D` characterizes membership of $((x, y), t)$ in the lifted vertical affine
2-plane spanned by $(A', 0), (B', 0), (A', t_1), (B', t_2)$ in `EuclideanSpace ℝ (Fin 2) × ℝ`. -/
theorem inVerticalPlane3D_iff_mem_verticalPlane_prod {x₁ y₁ t₁ x₂ y₂ t₂ x y t : ℝ}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (ht : t₁ ≠ 0 ∨ t₂ ≠ 0) :
    inVerticalPlane3D x₁ y₁ x₂ y₂ x y ↔
      (WithLp.toLp 2 ![x, y], t) ∈
        affineSpan ℝ
          ({(WithLp.toLp 2 ![x₁, y₁], (0 : ℝ)), (WithLp.toLp 2 ![x₂, y₂], 0),
            (WithLp.toLp 2 ![x₁, y₁], t₁), (WithLp.toLp 2 ![x₂, y₂], t₂)} :
            Set (EuclideanSpace ℝ (Fin 2) × ℝ)) := by
  let A' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, y₁]
  let B' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₂, y₂]
  let X' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]
  let P := affineSpan ℝ
    ({(A', (0 : ℝ)), (B', 0), (A', t₁), (B', t₂)} : Set (EuclideanSpace ℝ (Fin 2) × ℝ))
  rw [inVerticalPlane3D_iff_mem_affineSpan hne]
  change X' ∈ affineSpan ℝ ({A', B'} : Set _) ↔ (X', t) ∈ P
  constructor
  · intro hX
    have hA0 : (A', (0 : ℝ)) ∈ P := mem_affineSpan ℝ (by simp)
    have hB0 : (B', (0 : ℝ)) ∈ P := mem_affineSpan ℝ (by simp)
    have hAt : (A', t₁) ∈ P := mem_affineSpan ℝ (by simp)
    have hBt : (B', t₂) ∈ P := mem_affineSpan ℝ (by simp)
    rcases ht with ht₁ | ht₂
    · have hX' : (X' - A') +ᵥ A' ∈ affineSpan ℝ ({A', B'} : Set _) := by
        simpa [vadd_eq_add] using hX
      obtain ⟨s, hs⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hX'
      have hdir :
          s • ((B', (0 : ℝ)) -ᵥ (A', (0 : ℝ))) + (t / t₁) • ((A', t₁) -ᵥ (A', (0 : ℝ))) ∈
            P.direction :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hB0 hA0))
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hAt hA0))
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hA0
      have heq :
          (s • ((B', (0 : ℝ)) -ᵥ (A', (0 : ℝ))) + (t / t₁) • ((A', t₁) -ᵥ (A', (0 : ℝ)))) +ᵥ
              (A', (0 : ℝ)) =
            (X', t) := by
        apply Prod.ext
        · change s • (B' - A') + (t / t₁) • (A' - A') + A' = X'
          rw [sub_self, smul_zero, add_zero, show B' - A' = B' -ᵥ A' from rfl, hs, sub_add_cancel]
        · change s * (0 - 0) + (t / t₁) * (t₁ - 0) + 0 = t
          field_simp [ht₁]
          ring
      exact heq ▸ hmem
    · have hX' : (X' - B') +ᵥ B' ∈ affineSpan ℝ ({B', A'} : Set _) := by
        rw [AffineSubspace.affineSpan_pair_comm]
        simpa [vadd_eq_add] using hX
      obtain ⟨s, hs⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hX'
      have hdir :
          s • ((A', (0 : ℝ)) -ᵥ (B', (0 : ℝ))) + (t / t₂) • ((B', t₂) -ᵥ (B', (0 : ℝ))) ∈
            P.direction :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hA0 hB0))
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hBt hB0))
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hB0
      have heq :
          (s • ((A', (0 : ℝ)) -ᵥ (B', (0 : ℝ))) + (t / t₂) • ((B', t₂) -ᵥ (B', (0 : ℝ)))) +ᵥ
              (B', (0 : ℝ)) =
            (X', t) := by
        apply Prod.ext
        · change s • (A' - B') + (t / t₂) • (B' - B') + B' = X'
          rw [sub_self, smul_zero, add_zero, show A' - B' = A' -ᵥ B' from rfl, hs, sub_add_cancel]
        · change s * (0 - 0) + (t / t₂) * (t₂ - 0) + 0 = t
          field_simp [ht₂]
          ring
      exact heq ▸ hmem
  · intro hmem
    have hle : P ≤ (affineSpan ℝ ({A', B'} : Set _)).prod (⊤ : AffineSubspace ℝ ℝ) := by
      rw [affineSpan_le]
      intro q hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (AffineSubspace.mem_prod _ _ _).mpr ⟨mem_affineSpan ℝ (by simp), trivial⟩
      · exact (AffineSubspace.mem_prod _ _ _).mpr ⟨mem_affineSpan ℝ (by simp), trivial⟩
      · exact (AffineSubspace.mem_prod _ _ _).mpr ⟨mem_affineSpan ℝ (by simp), trivial⟩
      · exact (AffineSubspace.mem_prod _ _ _).mpr ⟨mem_affineSpan ℝ (by simp), trivial⟩
    exact ((AffineSubspace.mem_prod _ _ _).mp (hle hmem)).1

/-- Whenever $(x_1, y_1) \neq (x_2, y_2)$, the center $O' = (x_0, y_0, 0)$ lies in the vertical
plane $P$ and is equidistant from $A(x_1, y_1, t_1)$ and $B(x_2, y_2, t_2)$ in $\mathbb{R}^3$. -/
theorem circleCenter3D_mem_plane_and_equidistant {x₁ y₁ t₁ x₂ y₂ t₂ : ℝ}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    let x₀ := circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂
    let y₀ := circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂
    inVerticalPlane3D x₁ y₁ x₂ y₂ x₀ y₀ ∧
      (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 + t₁ ^ 2 = (x₀ - x₂) ^ 2 + (y₀ - y₂) ^ 2 + t₂ ^ 2 ∧
      (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 + t₁ ^ 2 = circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂ ^ 2 ∧
      (x₀ - x₂) ^ 2 + (y₀ - y₂) ^ 2 + t₂ ^ 2 = circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂ ^ 2 := by
  have hab : (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne hne).ne'
  have hden : 2 * ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hab
  intro x₀ y₀
  have hplane : inVerticalPlane3D x₁ y₁ x₂ y₂ x₀ y₀ := by
    dsimp [x₀, y₀, inVerticalPlane3D, circleCenter3DX, circleCenter3DY]
    field_simp [hden]
    ring
  have heq : (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 + t₁ ^ 2 =
      (x₀ - x₂) ^ 2 + (y₀ - y₂) ^ 2 + t₂ ^ 2 := by
    dsimp [x₀, y₀, circleCenter3DX, circleCenter3DY]
    field_simp [hden]
    ring
  have hr1 : (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 + t₁ ^ 2 = circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂ ^ 2 := by
    dsimp [x₀, y₀, circleRadius3D]
    rw [Real.sq_sqrt (by positivity)]
  exact ⟨hplane, heq, hr1, heq.symm.trans hr1⟩

/-- Uniqueness of the circle center $O' = (x_0, y_0, 0)$: whenever $(x_1, y_1) \neq (x_2, y_2)$,
any point $(x, y, 0)$ in the vertical plane equidistant from $A(x_1, y_1, t_1)$ and
$B(x_2, y_2, t_2)$ equals `(circleCenter3DX ..., circleCenter3DY ...)`. -/
theorem circleCenter3D_unique {x₁ y₁ t₁ x₂ y₂ t₂ x y : ℝ}
    (hne : (x₁, y₁) ≠ (x₂, y₂))
    (hplane : inVerticalPlane3D x₁ y₁ x₂ y₂ x y)
    (heq : (x - x₁) ^ 2 + (y - y₁) ^ 2 + t₁ ^ 2 = (x - x₂) ^ 2 + (y - y₂) ^ 2 + t₂ ^ 2) :
    x = circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂ ∧ y = circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂ := by
  have hab : (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 ≠ 0 := (sq_add_sq_pos_of_ne hne).ne'
  have hden : 2 * ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hab
  dsimp [inVerticalPlane3D] at hplane
  constructor
  · dsimp [circleCenter3DX]
    field_simp [hden]
    linear_combination (x₂ - x₁) * heq - 2 * (y₂ - y₁) * hplane
  · dsimp [circleCenter3DY]
    field_simp [hden]
    linear_combination (y₂ - y₁) * heq + 2 * (x₂ - x₁) * hplane

/-- Slope relation $y_0 - y_1 = \frac{y_2 - y_1}{x_2 - x_1}(x_0 - x_1)$ when $x_1 \neq x_2$. -/
theorem circleCenter3D_slope {x₁ y₁ t₁ x₂ y₂ t₂ : ℝ} (hx : x₁ ≠ x₂) :
    circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂ - y₁ =
      ((y₂ - y₁) / (x₂ - x₁)) * (circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂ - x₁) := by
  have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx.symm
  dsimp [circleCenter3DX, circleCenter3DY]
  field_simp [hne]
  ring

/-- Both boundary intersection points $x_*$ and $x^*$ lie in the vertical plane $P$ and at
distance $r$ from the center $O' = (x_0, y_0)$. -/
theorem circleEndpoints3D_mem_plane_and_circle {x₁ y₁ t₁ x₂ y₂ t₂ : ℝ}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    let xLow := circleEndpointLower3D x₁ y₁ t₁ x₂ y₂ t₂
    let xHigh := circleEndpointUpper3D x₁ y₁ t₁ x₂ y₂ t₂
    let x₀ := circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂
    let y₀ := circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂
    let r := circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂
    inVerticalPlane3D x₁ y₁ x₂ y₂ (xLow 0) (xLow 1) ∧
      inVerticalPlane3D x₁ y₁ x₂ y₂ (xHigh 0) (xHigh 1) ∧
      (xLow 0 - x₀) ^ 2 + (xLow 1 - y₀) ^ 2 = r ^ 2 ∧
      (xHigh 0 - x₀) ^ 2 + (xHigh 1 - y₀) ^ 2 = r ^ 2 := by
  have hab_pos : 0 < (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 := sq_add_sq_pos_of_ne hne
  have hd_sq : Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) ^ 2 = (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 :=
    Real.sq_sqrt hab_pos.le
  have hd_ne : Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr hab_pos).ne'
  have hplane0 := (circleCenter3D_mem_plane_and_equidistant (t₁ := t₁) (t₂ := t₂) hne).1
  dsimp [inVerticalPlane3D] at hplane0
  intro xLow xHigh x₀ y₀ r
  have hp1 : inVerticalPlane3D x₁ y₁ x₂ y₂ (xLow 0) (xLow 1) := by
    dsimp [xLow, circleEndpointLower3D, inVerticalPlane3D]
    field_simp [hd_ne]
    linear_combination Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * hplane0
  have hp2 : inVerticalPlane3D x₁ y₁ x₂ y₂ (xHigh 0) (xHigh 1) := by
    dsimp [xHigh, circleEndpointUpper3D, inVerticalPlane3D]
    field_simp [hd_ne]
    linear_combination Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) * hplane0
  have hc1 : (xLow 0 - x₀) ^ 2 + (xLow 1 - y₀) ^ 2 = r ^ 2 := by
    dsimp [xLow, circleEndpointLower3D]
    have h1 : (x₀ - r * (x₂ - x₁) / Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) - x₀) ^ 2 +
        (y₀ - r * (y₂ - y₁) / Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) - y₀) ^ 2 =
        r ^ 2 * ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) /
          Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) ^ 2 := by
      field_simp [hd_ne]; ring
    rw [h1, hd_sq, mul_div_cancel_right₀ _ hab_pos.ne']
  have hc2 : (xHigh 0 - x₀) ^ 2 + (xHigh 1 - y₀) ^ 2 = r ^ 2 := by
    dsimp [xHigh, circleEndpointUpper3D]
    have h1 : (x₀ + r * (x₂ - x₁) / Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) - x₀) ^ 2 +
        (y₀ + r * (y₂ - y₁) / Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) - y₀) ^ 2 =
        r ^ 2 * ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) /
          Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) ^ 2 := by
      field_simp [hd_ne]; ring
    rw [h1, hd_sq, mul_div_cancel_right₀ _ hab_pos.ne']
  exact ⟨hp1, hp2, hc1, hc2⟩

/-- Exact characterization of the boundary circle intersections $x_*$ and $x^*$: whenever
$(x_1, y_1) \neq (x_2, y_2)$, a point $(x, y, 0)$ lies in the vertical plane $P$ and on the circle
of center $O'$ and radius $r$ if and only if $(x, y)$ equals $x_*$ or $x^*$. -/
theorem circleEndpoints3D_eq_iff {x₁ y₁ t₁ x₂ y₂ t₂ x y : ℝ}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    let x₀ := circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂
    let y₀ := circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂
    let r := circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂
    let xLow := circleEndpointLower3D x₁ y₁ t₁ x₂ y₂ t₂
    let xHigh := circleEndpointUpper3D x₁ y₁ t₁ x₂ y₂ t₂
    (inVerticalPlane3D x₁ y₁ x₂ y₂ x y ∧ (x - x₀) ^ 2 + (y - y₀) ^ 2 = r ^ 2) ↔
      WithLp.toLp 2 ![x, y] = xLow ∨ WithLp.toLp 2 ![x, y] = xHigh := by
  intro x₀ y₀ r xLow xHigh
  constructor
  · rintro ⟨hplane, hcirc⟩
    have hab_pos : 0 < (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 := sq_add_sq_pos_of_ne hne
    set d : ℝ := Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2)
    have hd_pos : 0 < d := Real.sqrt_pos.mpr hab_pos
    have hd_sq : d ^ 2 = (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 := Real.sq_sqrt hab_pos.le
    have hplane0 : (x₂ - x₁) * (y₀ - y₁) - (y₂ - y₁) * (x₀ - x₁) = 0 :=
      (circleCenter3D_mem_plane_and_equidistant (t₁ := t₁) (t₂ := t₂) hne).1
    dsimp [inVerticalPlane3D] at hplane
    have hdiff : (x₂ - x₁) * (y - y₀) - (y₂ - y₁) * (x - x₀) = 0 := by
      linear_combination hplane - hplane0
    set s : ℝ := ((x - x₀) * (x₂ - x₁) + (y - y₀) * (y₂ - y₁)) / d
    have hx_eq : x - x₀ = s * (x₂ - x₁) / d := by
      dsimp [s]
      field_simp [hd_pos.ne']
      rw [hd_sq]
      linear_combination -(y₂ - y₁) * hdiff
    have hy_eq : y - y₀ = s * (y₂ - y₁) / d := by
      dsimp [s]
      field_simp [hd_pos.ne']
      rw [hd_sq]
      linear_combination (x₂ - x₁) * hdiff
    have hs_sq : s ^ 2 = r ^ 2 := by
      have h1 : (x - x₀) ^ 2 + (y - y₀) ^ 2 =
          s ^ 2 * ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) / d ^ 2 := by
        rw [hx_eq, hy_eq]
        field_simp [hd_pos.ne']
      rw [h1, hd_sq, mul_div_cancel_right₀ _ hab_pos.ne'] at hcirc
      exact hcirc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with hpos | hneg
    · right
      ext i
      fin_cases i
      · change x = x₀ + r * (x₂ - x₁) / d
        rw [hpos] at hx_eq
        linarith
      · change y = y₀ + r * (y₂ - y₁) / d
        rw [hpos] at hy_eq
        linarith
    · left
      ext i
      fin_cases i
      · change x = x₀ - r * (x₂ - x₁) / d
        rw [hneg, neg_mul, neg_div] at hx_eq
        linarith
      · change y = y₀ - r * (y₂ - y₁) / d
        rw [hneg, neg_mul, neg_div] at hy_eq
        linarith
  · rintro (h | h)
    · have h0 : x = xLow 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      have h1 : y = xLow 1 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      obtain ⟨hp1, _, hc1, _⟩ := circleEndpoints3D_mem_plane_and_circle (t₁ := t₁) (t₂ := t₂) hne
      simpa [h0, h1] using And.intro hp1 hc1
    · have h0 : x = xHigh 0 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
      have h1 : y = xHigh 1 := by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
      obtain ⟨_, hp2, _, hc2⟩ := circleEndpoints3D_mem_plane_and_circle (t₁ := t₁) (t₂ := t₂) hne
      simpa [h0, h1] using And.intro hp2 hc2

/-- The two boundary intersections $x_*$ and $x^*$ are distinct whenever
$(x_1, y_1) \neq (x_2, y_2)$ and $t_1 > 0$. -/
theorem circleEndpointLower3D_ne_upper3D {x₁ y₁ t₁ x₂ y₂ t₂ : ℝ}
    (hne : (x₁, y₁) ≠ (x₂, y₂)) (ht₁ : 0 < t₁) :
    circleEndpointLower3D x₁ y₁ t₁ x₂ y₂ t₂ ≠ circleEndpointUpper3D x₁ y₁ t₁ x₂ y₂ t₂ := by
  intro heq
  have hab_pos : 0 < (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2 := sq_add_sq_pos_of_ne hne
  have hd_pos : 0 < Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) := Real.sqrt_pos.mpr hab_pos
  have hr_pos : 0 < circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂ := Real.sqrt_pos.mpr (by positivity)
  have h0 : circleEndpointLower3D x₁ y₁ t₁ x₂ y₂ t₂ 0 =
      circleEndpointUpper3D x₁ y₁ t₁ x₂ y₂ t₂ 0 :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq
  have h1 : circleEndpointLower3D x₁ y₁ t₁ x₂ y₂ t₂ 1 =
      circleEndpointUpper3D x₁ y₁ t₁ x₂ y₂ t₂ 1 :=
    congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
  dsimp [circleEndpointLower3D, circleEndpointUpper3D] at h0 h1
  have hx : circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂ * (x₂ - x₁) /
      Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) = 0 := by linarith
  have hy : circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂ * (y₂ - y₁) /
      Real.sqrt ((x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2) = 0 := by linarith
  have hx' : x₂ - x₁ = 0 := by
    have := (div_eq_zero_iff.mp hx).resolve_right hd_pos.ne'
    exact (mul_eq_zero.mp this).resolve_left hr_pos.ne'
  have hy' : y₂ - y₁ = 0 := by
    have := (div_eq_zero_iff.mp hy).resolve_right hd_pos.ne'
    exact (mul_eq_zero.mp this).resolve_left hr_pos.ne'
  exact hne (Prod.ext (by linarith) (by linarith))

/-- **Cube-Root Chord-Ratio Identity on the Canonical Poisson Kernel**:
For $A(x_1, y_1, t_1)$ and $B(x_2, y_2, t_2)$ in $\mathbb{R}^2 \times (0, \infty)$ with
$(x_1, y_1) \neq (x_2, y_2)$, the four chords $D_{20}, D_{13}, D_{10}, D_{23}$ to the boundary
circle intersections $x_*, x^*$ satisfy
$$\frac{D_{20} D_{13}}{D_{10} D_{23}} =
  \left(\frac{K(A, x_*)}{K(B, x_*)} \frac{K(B, x^*)}{K(A, x^*)}\right)^{\frac{1}{3}},$$
where $K$ is `ProbabilityTheory.cauchyPoissonHeatKernel` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem twoDimSpatial_chord_ratio_eq_poisson_rpow {x₁ y₁ t₁ x₂ y₂ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    let A' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, y₁]
    let B' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₂, y₂]
    let x₀ := circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂
    let y₀ := circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂
    let r := circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂
    let xLow := circleEndpointLower3D x₁ y₁ t₁ x₂ y₂ t₂
    let xHigh := circleEndpointUpper3D x₁ y₁ t₁ x₂ y₂ t₂
    let d20 := Real.sqrt (t₂ ^ 2 + ((x₂ - xLow 0) ^ 2 + (y₂ - xLow 1) ^ 2))
    let d13 := Real.sqrt (t₁ ^ 2 + ((x₁ - xHigh 0) ^ 2 + (y₁ - xHigh 1) ^ 2))
    let d10 := Real.sqrt (t₁ ^ 2 + ((x₁ - xLow 0) ^ 2 + (y₁ - xLow 1) ^ 2))
    let d23 := Real.sqrt (t₂ ^ 2 + ((x₂ - xHigh 0) ^ 2 + (y₂ - xHigh 1) ^ 2))
    inVerticalPlane3D x₁ y₁ x₂ y₂ x₀ y₀ ∧
      (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 + t₁ ^ 2 = r ^ 2 ∧
      (x₀ - x₂) ^ 2 + (y₀ - y₂) ^ 2 + t₂ ^ 2 = r ^ 2 ∧
      (d20 * d13) / (d10 * d23) =
        ((cauchyPoissonHeatKernel t₁ (A' - xLow) /
            cauchyPoissonHeatKernel t₂ (B' - xLow)) *
          (cauchyPoissonHeatKernel t₂ (B' - xHigh) /
            cauchyPoissonHeatKernel t₁ (A' - xHigh))) ^ ((1 : ℝ) / 3) := by
  intro A' B' x₀ y₀ r xLow xHigh d20 d13 d10 d23
  obtain ⟨hplane, _, hr1, hr2⟩ := circleCenter3D_mem_plane_and_equidistant (t₁ := t₁) (t₂ := t₂) hne
  have hnorm_sub : ∀ (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2)) - v‖ ^ 2 =
        (a - v 0) ^ 2 + (b - v 1) ^ 2 := fun a b v ↦ by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs]
  have hd20_pos : 0 < d20 := Real.sqrt_pos.mpr (by positivity)
  have hd13_pos : 0 < d13 := Real.sqrt_pos.mpr (by positivity)
  have hd10_pos : 0 < d10 := Real.sqrt_pos.mpr (by positivity)
  have hd23_pos : 0 < d23 := Real.sqrt_pos.mpr (by positivity)
  have hlhs_pos : 0 < (d20 * d13) / (d10 * d23) := by positivity
  have hq1 : 0 < t₁ ^ 2 + ((x₁ - xLow 0) ^ 2 + (y₁ - xLow 1) ^ 2) := by positivity
  have hq2 : 0 < t₂ ^ 2 + ((x₂ - xLow 0) ^ 2 + (y₂ - xLow 1) ^ 2) := by positivity
  have hq3 : 0 < t₂ ^ 2 + ((x₂ - xHigh 0) ^ 2 + (y₂ - xHigh 1) ^ 2) := by positivity
  have hq4 : 0 < t₁ ^ 2 + ((x₁ - xHigh 0) ^ 2 + (y₁ - xHigh 1) ^ 2) := by positivity
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hc_pos : 0 < cauchyPoissonConst 2 := cauchyPoissonConst_pos 2
  have hker_cubed :
      (cauchyPoissonHeatKernel t₁ (A' - xLow) / cauchyPoissonHeatKernel t₂ (B' - xLow)) *
        (cauchyPoissonHeatKernel t₂ (B' - xHigh) / cauchyPoissonHeatKernel t₁ (A' - xHigh)) =
      ((d20 * d13) / (d10 * d23)) ^ 3 := by
    rw [cauchyPoissonHeatKernel_of_pos ht₁, cauchyPoissonHeatKernel_of_pos ht₂,
      cauchyPoissonHeatKernel_of_pos ht₂, cauchyPoissonHeatKernel_of_pos ht₁, hfin]
    have hexp : (((2 : ℕ) : ℝ) + 1) / 2 = (3 : ℝ) / 2 := by norm_num
    rw [hexp, hnorm_sub x₁ y₁ xLow, hnorm_sub x₂ y₂ xLow,
      hnorm_sub x₂ y₂ xHigh, hnorm_sub x₁ y₁ xHigh]
    have hpow_re : ∀ u : ℝ, 0 < u → (u ^ ((3 : ℝ) / 2)) ^ 2 = u ^ 3 := fun u hu ↦ by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hu.le]
      norm_num
    have hker_sq :
        ((cauchyPoissonConst 2 *
              (t₁ / (t₁ ^ 2 + ((x₁ - xLow 0) ^ 2 + (y₁ - xLow 1) ^ 2)) ^ ((3 : ℝ) / 2)) /
            (cauchyPoissonConst 2 *
              (t₂ / (t₂ ^ 2 + ((x₂ - xLow 0) ^ 2 + (y₂ - xLow 1) ^ 2)) ^ ((3 : ℝ) / 2)))) *
          (cauchyPoissonConst 2 *
              (t₂ / (t₂ ^ 2 + ((x₂ - xHigh 0) ^ 2 + (y₂ - xHigh 1) ^ 2)) ^ ((3 : ℝ) / 2)) /
            (cauchyPoissonConst 2 *
              (t₁ / (t₁ ^ 2 + ((x₁ - xHigh 0) ^ 2 + (y₁ - xHigh 1) ^ 2)) ^ ((3 : ℝ) / 2))))) ^ 2 =
        (((d20 * d13) / (d10 * d23)) ^ 3) ^ 2 := by
      simp only [mul_pow, div_pow]
      rw [hpow_re _ hq1, hpow_re _ hq2, hpow_re _ hq3, hpow_re _ hq4]
      have hd_pow : ∀ d : ℝ, (d ^ 3) ^ 2 = (d ^ 2) ^ 3 := fun d ↦ by ring
      rw [hd_pow d20, hd_pow d13, hd_pow d10, hd_pow d23]
      have hd20_sq : d20 ^ 2 = t₂ ^ 2 + ((x₂ - xLow 0) ^ 2 + (y₂ - xLow 1) ^ 2) :=
        Real.sq_sqrt (by positivity)
      have hd13_sq : d13 ^ 2 = t₁ ^ 2 + ((x₁ - xHigh 0) ^ 2 + (y₁ - xHigh 1) ^ 2) :=
        Real.sq_sqrt (by positivity)
      have hd10_sq : d10 ^ 2 = t₁ ^ 2 + ((x₁ - xLow 0) ^ 2 + (y₁ - xLow 1) ^ 2) :=
        Real.sq_sqrt (by positivity)
      have hd23_sq : d23 ^ 2 = t₂ ^ 2 + ((x₂ - xHigh 0) ^ 2 + (y₂ - xHigh 1) ^ 2) :=
        Real.sq_sqrt (by positivity)
      rw [hd20_sq, hd13_sq, hd10_sq, hd23_sq]
      field_simp [hc_pos.ne', ht₁.ne', ht₂.ne', hq1.ne', hq2.ne', hq3.ne', hq4.ne']
    have hker_nonneg :
        0 ≤ (cauchyPoissonConst 2 *
              (t₁ / (t₁ ^ 2 + ((x₁ - xLow 0) ^ 2 + (y₁ - xLow 1) ^ 2)) ^ ((3 : ℝ) / 2)) /
            (cauchyPoissonConst 2 *
              (t₂ / (t₂ ^ 2 + ((x₂ - xLow 0) ^ 2 + (y₂ - xLow 1) ^ 2)) ^ ((3 : ℝ) / 2)))) *
          (cauchyPoissonConst 2 *
              (t₂ / (t₂ ^ 2 + ((x₂ - xHigh 0) ^ 2 + (y₂ - xHigh 1) ^ 2)) ^ ((3 : ℝ) / 2)) /
            (cauchyPoissonConst 2 *
              (t₁ / (t₁ ^ 2 + ((x₁ - xHigh 0) ^ 2 + (y₁ - xHigh 1) ^ 2)) ^ ((3 : ℝ) / 2)))) := by
      positivity
    exact (sq_eq_sq₀ hker_nonneg (by positivity)).mp hker_sq
  refine ⟨hplane, hr1, hr2, ?_⟩
  rw [hker_cubed, ← Real.rpow_natCast _ 3, ← Real.rpow_mul hlhs_pos.le]
  norm_num

/-- Corollary expressing the two-dimensional spatial cube-root chord-ratio identity directly in
terms of the explicit coordinate formula `poissonKernel2D`. -/
theorem twoDimSpatial_chord_ratio_eq_poissonKernel2D_rpow {x₁ y₁ t₁ x₂ y₂ t₂ : ℝ}
    (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (hne : (x₁, y₁) ≠ (x₂, y₂)) :
    let x₀ := circleCenter3DX x₁ y₁ t₁ x₂ y₂ t₂
    let y₀ := circleCenter3DY x₁ y₁ t₁ x₂ y₂ t₂
    let r := circleRadius3D x₁ y₁ t₁ x₂ y₂ t₂
    let xLow := circleEndpointLower3D x₁ y₁ t₁ x₂ y₂ t₂
    let xHigh := circleEndpointUpper3D x₁ y₁ t₁ x₂ y₂ t₂
    let d20 := Real.sqrt (t₂ ^ 2 + ((x₂ - xLow 0) ^ 2 + (y₂ - xLow 1) ^ 2))
    let d13 := Real.sqrt (t₁ ^ 2 + ((x₁ - xHigh 0) ^ 2 + (y₁ - xHigh 1) ^ 2))
    let d10 := Real.sqrt (t₁ ^ 2 + ((x₁ - xLow 0) ^ 2 + (y₁ - xLow 1) ^ 2))
    let d23 := Real.sqrt (t₂ ^ 2 + ((x₂ - xHigh 0) ^ 2 + (y₂ - xHigh 1) ^ 2))
    inVerticalPlane3D x₁ y₁ x₂ y₂ x₀ y₀ ∧
      (x₀ - x₁) ^ 2 + (y₀ - y₁) ^ 2 + t₁ ^ 2 = r ^ 2 ∧
      (x₀ - x₂) ^ 2 + (y₀ - y₂) ^ 2 + t₂ ^ 2 = r ^ 2 ∧
      (d20 * d13) / (d10 * d23) =
        ((poissonKernel2D x₁ y₁ t₁ (xLow 0) (xLow 1) /
            poissonKernel2D x₂ y₂ t₂ (xLow 0) (xLow 1)) *
          (poissonKernel2D x₂ y₂ t₂ (xHigh 0) (xHigh 1) /
            poissonKernel2D x₁ y₁ t₁ (xHigh 0) (xHigh 1))) ^ ((1 : ℝ) / 3) := by
  intro x₀ y₀ r xLow xHigh d20 d13 d10 d23
  have hsub : ∀ (a b : ℝ) (v : EuclideanSpace ℝ (Fin 2)),
      (WithLp.toLp 2 ![a - v 0, b - v 1] : EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![a, b] - v := fun a b v ↦ by
    ext i
    fin_cases i <;> rfl
  simpa only [poissonKernel2D_eq_cauchyPoissonHeatKernel ht₁,
    poissonKernel2D_eq_cauchyPoissonHeatKernel ht₂, hsub] using
    twoDimSpatial_chord_ratio_eq_poisson_rpow ht₁ ht₂ hne

/-- Non-degenerate intended-domain witness in $\mathbb{R}^2 \times (0, \infty)$ for
$A = (0, 0, 1)$ and $B = (3, 4, 2)$. -/
theorem twoDimSpatial_concrete_witness :
    let A' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let B' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let x₀ := circleCenter3DX 0 0 1 3 4 2
    let y₀ := circleCenter3DY 0 0 1 3 4 2
    let r := circleRadius3D 0 0 1 3 4 2
    let xLow := circleEndpointLower3D 0 0 1 3 4 2
    let xHigh := circleEndpointUpper3D 0 0 1 3 4 2
    let d20 := Real.sqrt (2 ^ 2 + ((3 - xLow 0) ^ 2 + (4 - xLow 1) ^ 2))
    let d13 := Real.sqrt (1 ^ 2 + ((0 - xHigh 0) ^ 2 + (0 - xHigh 1) ^ 2))
    let d10 := Real.sqrt (1 ^ 2 + ((0 - xLow 0) ^ 2 + (0 - xLow 1) ^ 2))
    let d23 := Real.sqrt (2 ^ 2 + ((3 - xHigh 0) ^ 2 + (4 - xHigh 1) ^ 2))
    xLow ≠ xHigh ∧
      inVerticalPlane3D 0 0 3 4 x₀ y₀ ∧
      (x₀ - 0) ^ 2 + (y₀ - 0) ^ 2 + 1 ^ 2 = r ^ 2 ∧
      (x₀ - 3) ^ 2 + (y₀ - 4) ^ 2 + 2 ^ 2 = r ^ 2 ∧
      (d20 * d13) / (d10 * d23) =
        ((cauchyPoissonHeatKernel 1 (A' - xLow) /
            cauchyPoissonHeatKernel 2 (B' - xLow)) *
          (cauchyPoissonHeatKernel 2 (B' - xHigh) /
            cauchyPoissonHeatKernel 1 (A' - xHigh))) ^ ((1 : ℝ) / 3) := by
  have hne : ((0 : ℝ), (0 : ℝ)) ≠ (3, 4) := by norm_num
  exact ⟨circleEndpointLower3D_ne_upper3D hne zero_lt_one,
    twoDimSpatial_chord_ratio_eq_poisson_rpow zero_lt_one zero_lt_two hne⟩

/-- Counterexample to the sign-flipped intermediate center formula in Section 2.3
(`main.tex`, lines 436–478): for $A = (0, 0, 1)$ and $B = (1, 0, 2)$ ($a = 1$, $b = 0$,
$E = t_2^2 - t_1^2 - (x_1 - x_2)^2 - (y_1 - y_2)^2 = 2$), the printed formula
$x_0 = (-a E - 2 a b y_1 + 2 b^2 x_1) / (2 (a^2 + b^2))$ yields $x_0 = -1$, which violates the
equidistance equation `(2.4)`, whereas `circleCenter3DX 0 0 1 1 0 2 = 2` solves `(2.4)`. -/
theorem counterexample_sec23_center_sign :
    let a : ℝ := 1 - 0
    let b : ℝ := 0 - 0
    let E : ℝ := 2 ^ 2 - 1 ^ 2 - (0 - 1) ^ 2 - (0 - 0) ^ 2
    let x₀_printed : ℝ := (-a * E - 2 * a * b * 0 + 2 * b ^ 2 * 0) / (2 * (a ^ 2 + b ^ 2))
    x₀_printed = -1 ∧
      (x₀_printed - 0) ^ 2 + (0 - 0) ^ 2 + 1 ^ 2 ≠ (x₀_printed - 1) ^ 2 + (0 - 0) ^ 2 + 2 ^ 2 ∧
      circleCenter3DX 0 0 1 1 0 2 = 2 ∧
      (circleCenter3DX 0 0 1 1 0 2 - 0) ^ 2 + (circleCenter3DY 0 0 1 1 0 2 - 0) ^ 2 + 1 ^ 2 =
        (circleCenter3DX 0 0 1 1 0 2 - 1) ^ 2 + (circleCenter3DY 0 0 1 1 0 2 - 0) ^ 2 + 2 ^ 2 := by
  dsimp only [circleCenter3DX, circleCenter3DY]
  norm_num

end Papers.arxiv_2506_08187
