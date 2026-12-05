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
# Multidimensional Circle-Chord and Poisson-Kernel Identity

Formalization of Section 3 (Main Theorem 3.1, equation `(3.1)`) of Mateusz Dembny and Mikołaj
Sierżęga, *Geometric aspects of the Harnack Inequality for a nonlocal heat equation*,
`arXiv:2506.08187v1`.

For any spatial dimension $n \in \mathbb{N}$ and any two points $A = (A', t_A)$ and
$B = (B', t_B)$ in $\mathbb{R}^n \times (0, \infty)$ (`A', B' : EuclideanSpace ℝ (Fin n)`) with
distinct spatial projections $A' \neq B'$, there is a unique circle in the vertical 2-plane
`verticalPlaneND A' B' tA tB` containing $A, B, A', B'$ whose center
$(O', 0) \in \mathbb{R}^n \times \{0\}$ lies on the spatial hyperplane $\{t = 0\}$ and passes
through $A$ and $B$. This circle intersects $\{t = 0\}$ in two distinct points
$x_* = O' - r \frac{B' - A'}{\|B' - A'\|}$ and $x^* = O' + r \frac{B' - A'}{\|B' - A'\|}$.
The cross-ratio of the four chords $D_{20} D_{13} / (D_{10} D_{23})$ equals the $(n + 1)$-st root
of the cross-ratio of the $n$-dimensional Poisson kernels
`ProbabilityTheory.cauchyPoissonHeatKernel` evaluated at $(A, x_*)$, $(B, x_*)$, $(B, x^*)$,
and $(A, x^*)$.

## Main declarations

* `Papers.arxiv_2506_08187.verticalPlaneND`,
  `Papers.arxiv_2506_08187.mem_verticalPlaneND_iff`: the vertical affine 2-plane containing
  $(A', 0), (B', 0), (A', t_A), (B', t_B)$ in `EuclideanSpace ℝ (Fin n) × ℝ` and its
  characterization via membership in `affineSpan ℝ {A', B'}`.
* `Papers.arxiv_2506_08187.circleCenterND`,
  `Papers.arxiv_2506_08187.circleRadiusND`,
  `Papers.arxiv_2506_08187.circleEndpointLowerND`,
  `Papers.arxiv_2506_08187.circleEndpointUpperND`,
  `Papers.arxiv_2506_08187.chordLengthND`: center $O'$, radius $r$, $\{t = 0\}$ intersections
  $x_*, x^*$, and Euclidean chord lengths.
* `Papers.arxiv_2506_08187.circleCenterND_mem_verticalPlaneND`,
  `Papers.arxiv_2506_08187.circleEndpointsND_mem_verticalPlaneND`,
  `Papers.arxiv_2506_08187.circleCenterND_unique`,
  `Papers.arxiv_2506_08187.no_circleND_of_eq_proj_ne_t`,
  `Papers.arxiv_2506_08187.circleEndpointsND_eq_iff`,
  `Papers.arxiv_2506_08187.circleEndpointLowerND_ne_upperND`,
  `Papers.arxiv_2506_08187.multidim_circle_endpoints_swap`: vertical-plane membership,
  uniqueness of the center $O'$, non-existence in the vertical-ray degenerate case $A' = B'$ with
  $t_A \neq t_B$, exact characterization, distinctness, and swap symmetry of $x_*$ and $x^*$.
* `Papers.arxiv_2506_08187.mem_circleND_left`,
  `Papers.arxiv_2506_08187.mem_circleND_right`,
  `Papers.arxiv_2506_08187.circleEndpointsND_on_circle`: geometric incidence proving that $A$,
  $B$, $x_*$, and $x^*$ all lie on the vertical-plane circle of center $O'$ and radius $r$.
* `Papers.arxiv_2506_08187.multidim_chord_ratio_eq_poisson_rpow`,
  `Papers.arxiv_2506_08187.multidim_theorem_3_1_complete`,
  `Papers.arxiv_2506_08187.multidim_chord_ratio_concrete_witness_2d`,
  `multidim_chord_ratio_concrete_witness_3d`: Theorem 3.1, complete geometric packaging, and
  non-degenerate witnesses in dimensions 2
  and 3.

## Source correspondence

* `main.tex` (`arXiv:2506.08187v1`, Section 3):
  - Theorem 3.1 / equation `(3.1)` (`\label{maineq}`, lines 652–675) — `verticalPlaneND`,
    `mem_verticalPlaneND_iff`, `circleCenterND_unique`, `no_circleND_of_eq_proj_ne_t`,
    `circleEndpointsND_eq_iff`, `multidim_circle_endpoints_swap`,
    `multidim_chord_ratio_eq_poisson_rpow`, `multidim_theorem_3_1_complete`.

## Formalization notes

* In Theorem 3.1 (lines 652–675), the vertical plane containing $A, B$ and the circle centered on
  $\{t = 0\}$ passing through $A, B$ are uniquely determined when the spatial projections $A'$ and
  $B'$ are distinct ($A' \neq B'$); when $A' = B'$ and $t_A \neq t_B$, no circle centered on
  $\{t = 0\}$ passes through both $A$ and $B$ (formalized in `no_circleND_of_eq_proj_ne_t`).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_08187

open ProbabilityTheory
open scoped Real

/-! ### Vertical plane, circle, and boundary intersections in $\mathbb{R}^n \times (0, \infty)$ -/

/-- Vertical affine 2-plane in $\mathbb{R}^n \times \mathbb{R}$ spanned by the four points
$A' = (A', 0)$, $B' = (B', 0)$, $A = (A', t_A)$, and $B = (B', t_B)$. -/
def verticalPlaneND {n : ℕ} (A' B' : EuclideanSpace ℝ (Fin n)) (tA tB : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin n) × ℝ) :=
  affineSpan ℝ ({(A', (0 : ℝ)), (B', 0), (A', tA), (B', tB)})

/-- Spatial center $O' = A' + \frac{t_B^2 - t_A^2 + \|B' - A'\|^2}{2\|B' - A'\|^2}(B' - A')$
on $\{t = 0\}$ of the vertical-plane circle passing through $A = (A', t_A)$ and $B = (B', t_B)$. -/
def circleCenterND {n : ℕ} (A' B' : EuclideanSpace ℝ (Fin n)) (tA tB : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  A' + (((tB ^ 2 - tA ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2)) • (B' - A'))

/-- Radius $r = \sqrt{\|O' - A'\|^2 + t_A^2}$ of the vertical-plane circle through $A = (A', t_A)$
and $B = (B', t_B)$. -/
def circleRadiusND {n : ℕ} (A' B' : EuclideanSpace ℝ (Fin n)) (tA tB : ℝ) : ℝ :=
  Real.sqrt (‖circleCenterND A' B' tA tB - A'‖ ^ 2 + tA ^ 2)

/-- First intersection $x_* = O' - r \frac{B' - A'}{\|B' - A'\|}$ of the circle with
$\{t = 0\}$. -/
def circleEndpointLowerND {n : ℕ} (A' B' : EuclideanSpace ℝ (Fin n)) (tA tB : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  circleCenterND A' B' tA tB - (circleRadiusND A' B' tA tB / ‖B' - A'‖) • (B' - A')

/-- Second intersection $x^* = O' + r \frac{B' - A'}{\|B' - A'\|}$ of the circle with
$\{t = 0\}$. -/
def circleEndpointUpperND {n : ℕ} (A' B' : EuclideanSpace ℝ (Fin n)) (tA tB : ℝ) :
    EuclideanSpace ℝ (Fin n) :=
  circleCenterND A' B' tA tB + (circleRadiusND A' B' tA tB / ‖B' - A'‖) • (B' - A')

/-- Euclidean chord length $D = \sqrt{t^2 + \|X' - Y'\|^2}$ between $(X', t)$ and $(Y', 0)$. -/
def chordLengthND {n : ℕ} (X' : EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (Y' : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.sqrt (t ^ 2 + ‖X' - Y'‖ ^ 2)

/-- Whenever $t_A \neq 0$ or $t_B \neq 0$, a point $(X', t) \in \mathbb{R}^n \times \mathbb{R}$
lies in the vertical 2-plane `verticalPlaneND A' B' tA tB` if and only if its spatial projection
$X'$ lies on the affine line spanned by $A'$ and $B'$. -/
theorem mem_verticalPlaneND_iff {n : ℕ} {A' B' X' : EuclideanSpace ℝ (Fin n)}
    {tA tB t : ℝ} (ht : tA ≠ 0 ∨ tB ≠ 0) :
    (X', t) ∈ verticalPlaneND A' B' tA tB ↔
      X' ∈ affineSpan ℝ ({A', B'} : Set (EuclideanSpace ℝ (Fin n))) := by
  constructor
  · intro hmem
    have hle :
        verticalPlaneND A' B' tA tB ≤
          (affineSpan ℝ ({A', B'} : Set (EuclideanSpace ℝ (Fin n)))).prod
            (⊤ : AffineSubspace ℝ ℝ) := by
      rw [verticalPlaneND, affineSpan_le]
      intro q hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact (AffineSubspace.mem_prod _ _ _).mpr ⟨mem_affineSpan ℝ (by simp), trivial⟩
      · exact (AffineSubspace.mem_prod _ _ _).mpr ⟨mem_affineSpan ℝ (by simp), trivial⟩
      · exact (AffineSubspace.mem_prod _ _ _).mpr ⟨mem_affineSpan ℝ (by simp), trivial⟩
      · exact (AffineSubspace.mem_prod _ _ _).mpr ⟨mem_affineSpan ℝ (by simp), trivial⟩
    exact ((AffineSubspace.mem_prod _ _ _).mp (hle hmem)).1
  · intro hX
    have hA0 : (A', (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := mem_affineSpan ℝ (by simp)
    have hB0 : (B', (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := mem_affineSpan ℝ (by simp)
    have hAt : (A', tA) ∈ verticalPlaneND A' B' tA tB := mem_affineSpan ℝ (by simp)
    have hBt : (B', tB) ∈ verticalPlaneND A' B' tA tB := mem_affineSpan ℝ (by simp)
    rcases ht with htA | htB
    · have hX' : (X' - A') +ᵥ A' ∈ affineSpan ℝ ({A', B'} : Set _) := by
        simpa [vadd_eq_add] using hX
      obtain ⟨s, hs⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hX'
      have hdir :
          s • ((B', (0 : ℝ)) -ᵥ (A', (0 : ℝ))) + (t / tA) • ((A', tA) -ᵥ (A', (0 : ℝ))) ∈
            (verticalPlaneND A' B' tA tB).direction :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hB0 hA0))
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hAt hA0))
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hA0
      have heq :
          (s • ((B', (0 : ℝ)) -ᵥ (A', (0 : ℝ))) + (t / tA) • ((A', tA) -ᵥ (A', (0 : ℝ)))) +ᵥ
              (A', (0 : ℝ)) =
            (X', t) := by
        apply Prod.ext
        · change s • (B' - A') + (t / tA) • (A' - A') + A' = X'
          rw [sub_self, smul_zero, add_zero, show B' - A' = B' -ᵥ A' from rfl, hs, sub_add_cancel]
        · change s * (0 - 0) + (t / tA) * (tA - 0) + 0 = t
          field_simp [htA]
          ring
      exact heq ▸ hmem
    · have hX' : (X' - B') +ᵥ B' ∈ affineSpan ℝ ({B', A'} : Set _) := by
        rw [AffineSubspace.affineSpan_pair_comm]
        simpa [vadd_eq_add] using hX
      obtain ⟨s, hs⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hX'
      have hdir :
          s • ((A', (0 : ℝ)) -ᵥ (B', (0 : ℝ))) + (t / tB) • ((B', tB) -ᵥ (B', (0 : ℝ))) ∈
            (verticalPlaneND A' B' tA tB).direction :=
        Submodule.add_mem _
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hA0 hB0))
          (Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hBt hB0))
      have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hB0
      have heq :
          (s • ((A', (0 : ℝ)) -ᵥ (B', (0 : ℝ))) + (t / tB) • ((B', tB) -ᵥ (B', (0 : ℝ)))) +ᵥ
              (B', (0 : ℝ)) =
            (X', t) := by
        apply Prod.ext
        · change s • (A' - B') + (t / tB) • (B' - B') + B' = X'
          rw [sub_self, smul_zero, add_zero, show A' - B' = A' -ᵥ B' from rfl, hs, sub_add_cancel]
        · change s * (0 - 0) + (t / tB) * (tB - 0) + 0 = t
          field_simp [htB]
          ring
      exact heq ▸ hmem

private lemma add_smul_mem_verticalPlaneND_zero {n : ℕ} (A' B' : EuclideanSpace ℝ (Fin n))
    (tA tB s : ℝ) :
    (A' + s • (B' - A'), (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := by
  have hA0 : (A', (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := mem_affineSpan ℝ (by simp)
  have hB0 : (B', (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := mem_affineSpan ℝ (by simp)
  have hdir :
      s • ((B', (0 : ℝ)) -ᵥ (A', (0 : ℝ))) ∈ (verticalPlaneND A' B' tA tB).direction :=
    Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hB0 hA0)
  have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hA0
  have heq : s • ((B', (0 : ℝ)) -ᵥ (A', (0 : ℝ))) +ᵥ (A', (0 : ℝ)) = (A' + s • (B' - A'), 0) := by
    apply Prod.ext
    · change s • (B' - A') + A' = A' + s • (B' - A')
      exact add_comm _ _
    · change s * (0 - 0) + 0 = 0
      ring
  exact heq ▸ hmem

/-- Whenever $A' \neq B'$, the circle center $(O', 0)$ lies in the vertical 2-plane
`verticalPlaneND A' B' tA tB`. -/
theorem circleCenterND_mem_verticalPlaneND {n : ℕ} {A' B' : EuclideanSpace ℝ (Fin n)}
    (hAB : A' ≠ B') (tA tB : ℝ) :
    (circleCenterND A' B' tA tB, (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := by
  have hd : ‖B' - A'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have hs :
      (tB ^ 2 - tA ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2) =
        1 / 2 + (tB ^ 2 - tA ^ 2) / (2 * ‖B' - A'‖ ^ 2) := by
    field_simp [hd]
    ring
  dsimp [circleCenterND]
  rw [hs]
  exact add_smul_mem_verticalPlaneND_zero A' B' tA tB _

/-- Whenever $A' \neq B'$, both boundary intersections $(x_*, 0)$ and $(x^*, 0)$ lie in the
vertical 2-plane `verticalPlaneND A' B' tA tB`. -/
theorem circleEndpointsND_mem_verticalPlaneND {n : ℕ} {A' B' : EuclideanSpace ℝ (Fin n)}
    (hAB : A' ≠ B') (tA tB : ℝ) :
    (circleEndpointLowerND A' B' tA tB, (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB ∧
      (circleEndpointUpperND A' B' tA tB, (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := by
  have hO : (circleCenterND A' B' tA tB, (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB :=
    circleCenterND_mem_verticalPlaneND hAB tA tB
  have hA0 : (A', (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := mem_affineSpan ℝ (by simp)
  have hB0 : (B', (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := mem_affineSpan ℝ (by simp)
  have hstep : ∀ c : ℝ,
      (circleCenterND A' B' tA tB + c • (B' - A'), (0 : ℝ)) ∈ verticalPlaneND A' B' tA tB := by
    intro c
    have hdir :
        c • ((B', (0 : ℝ)) -ᵥ (A', (0 : ℝ))) ∈ (verticalPlaneND A' B' tA tB).direction :=
      Submodule.smul_mem _ _ (AffineSubspace.vsub_mem_direction hB0 hA0)
    have hmem := AffineSubspace.vadd_mem_of_mem_direction hdir hO
    have heq :
        c • ((B', (0 : ℝ)) -ᵥ (A', (0 : ℝ))) +ᵥ (circleCenterND A' B' tA tB, (0 : ℝ)) =
          (circleCenterND A' B' tA tB + c • (B' - A'), (0 : ℝ)) := by
      apply Prod.ext
      · change c • (B' - A') + circleCenterND A' B' tA tB =
          circleCenterND A' B' tA tB + c • (B' - A')
        exact add_comm _ _
      · change c * (0 - 0) + 0 = 0
        ring
    exact heq ▸ hmem
  refine ⟨?_, hstep _⟩
  have hlow :
      circleEndpointLowerND A' B' tA tB =
        circleCenterND A' B' tA tB + (-(circleRadiusND A' B' tA tB / ‖B' - A'‖)) • (B' - A') := by
    dsimp [circleEndpointLowerND]
    rw [neg_smul, sub_eq_add_neg]
  rw [hlow]
  exact hstep _

/-- Uniqueness of the circle center $O'$: whenever $A' \neq B'$, any point $C'$ on the spatial
line `affineSpan ℝ {A', B'}` such that $(C', 0)$ is equidistant from $(A', t_A)$ and $(B', t_B)$
must equal `circleCenterND A' B' tA tB`. -/
theorem circleCenterND_unique {n : ℕ} {A' B' C' : EuclideanSpace ℝ (Fin n)} (hAB : A' ≠ B')
    {tA tB : ℝ} (hC : C' ∈ affineSpan ℝ ({A', B'} : Set (EuclideanSpace ℝ (Fin n))))
    (heq : ‖C' - A'‖ ^ 2 + tA ^ 2 = ‖C' - B'‖ ^ 2 + tB ^ 2) :
    C' = circleCenterND A' B' tA tB := by
  have hd : ‖B' - A'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have hC' : (C' - A') +ᵥ A' ∈ affineSpan ℝ ({A', B'} : Set _) := by
    simpa [vadd_eq_add] using hC
  obtain ⟨s, hs⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hC'
  have hCA : C' - A' = s • (B' - A') := hs.symm
  have hCB : C' - B' = (s - 1) • (B' - A') := by
    rw [sub_smul, one_smul, ← hCA]
    abel
  rw [hCA, hCB, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs] at heq
  have hs_val : s = (tB ^ 2 - tA ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2) := by
    field_simp [hd]
    linarith
  have hC_eq : C' = A' + s • (B' - A') := by
    rw [← hCA]
    abel
  rw [hC_eq, hs_val, circleCenterND]

/-- When $A = (A', t_A)$ and $B = (B', t_B)$ lie in $\mathbb{R}^n \times (0, \infty)$ with
coincident spatial projections $A' = B'$ and distinct times $t_A \neq t_B$, no circle centered on
$\{t = 0\}$ passes through both $A$ and $B$. -/
theorem no_circleND_of_eq_proj_ne_t {n : ℕ} {A' B' : EuclideanSpace ℝ (Fin n)}
    {tA tB : ℝ} (htA : 0 < tA) (htB : 0 < tB) (hAB : A' = B') (ht : tA ≠ tB) :
    ¬ ∃ (C' : EuclideanSpace ℝ (Fin n)) (r : ℝ),
      ‖C' - A'‖ ^ 2 + tA ^ 2 = r ^ 2 ∧ ‖C' - B'‖ ^ 2 + tB ^ 2 = r ^ 2 := by
  rintro ⟨C', r, hA, hB⟩
  subst hAB
  have hsq : tA ^ 2 = tB ^ 2 := by linear_combination hA - hB
  exact ht ((sq_eq_sq₀ htA.le htB.le).mp hsq)

/-- When $t_A > 0$, the circle radius $r$ is strictly positive. -/
theorem circleRadiusND_pos {n : ℕ} (A' B' : EuclideanSpace ℝ (Fin n)) {tA : ℝ} (htA : 0 < tA)
    (tB : ℝ) : 0 < circleRadiusND A' B' tA tB :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of the circle radius: $r^2 = \|O' - A'\|^2 + t_A^2$. -/
theorem circleRadiusND_sq {n : ℕ} (A' B' : EuclideanSpace ℝ (Fin n)) (tA tB : ℝ) :
    circleRadiusND A' B' tA tB ^ 2 = ‖circleCenterND A' B' tA tB - A'‖ ^ 2 + tA ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Whenever $A' \neq B'$, point $B = (B', t_B)$ lies on the sphere of center $(O', 0)$ and
radius $r$. -/
theorem mem_circleND_right {n : ℕ} {A' B' : EuclideanSpace ℝ (Fin n)} (hAB : A' ≠ B')
    (tA tB : ℝ) :
    ‖circleCenterND A' B' tA tB - B'‖ ^ 2 + tB ^ 2 = circleRadiusND A' B' tA tB ^ 2 := by
  have hd : ‖B' - A'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
  let s : ℝ := (tB ^ 2 - tA ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2)
  have hOA : circleCenterND A' B' tA tB - A' = s • (B' - A') := by
    dsimp [circleCenterND, s]
    exact add_sub_cancel_left A' _
  have hOB : circleCenterND A' B' tA tB - B' = (s - 1) • (B' - A') := by
    rw [sub_smul, one_smul, ← hOA]
    abel
  rw [circleRadiusND_sq, hOA, hOB, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    mul_pow, mul_pow, sq_abs, sq_abs]
  dsimp [s]
  field_simp [hd]
  ring

/-- Swapping the two points $(A', t_A)$ and $(B', t_B)$ with $A' \neq B'$ leaves the circle center
$O'$ and radius $r$ invariant and interchanges the two boundary intersections $x_*$ and $x^*$. -/
theorem multidim_circle_endpoints_swap {n : ℕ} {A' B' : EuclideanSpace ℝ (Fin n)}
    (hAB : A' ≠ B') (tA tB : ℝ) :
    circleCenterND B' A' tB tA = circleCenterND A' B' tA tB ∧
      circleRadiusND B' A' tB tA = circleRadiusND A' B' tA tB ∧
      circleEndpointLowerND B' A' tB tA = circleEndpointUpperND A' B' tA tB ∧
      circleEndpointUpperND B' A' tB tA = circleEndpointLowerND A' B' tA tB := by
  have hd : ‖B' - A'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have hnorm : ‖A' - B'‖ = ‖B' - A'‖ := norm_sub_rev A' B'
  have hcenter : circleCenterND B' A' tB tA = circleCenterND A' B' tA tB := by
    dsimp [circleCenterND]
    rw [hnorm]
    let s₁ : ℝ := (tA ^ 2 - tB ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2)
    let s₂ : ℝ := (tB ^ 2 - tA ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2)
    have hsum : 1 - s₁ = s₂ := by
      dsimp [s₁, s₂]
      field_simp [hd]
      ring
    have hvec : B' + s₁ • (A' - B') = A' + (1 - s₁) • (B' - A') := by
      rw [sub_smul, one_smul, show A' - B' = -(B' - A') by abel, smul_neg]
      abel
    rw [show (tA ^ 2 - tB ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2) = s₁ from rfl,
      show (tB ^ 2 - tA ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2) = s₂ from rfl,
      hvec, hsum]
  have hrad : circleRadiusND B' A' tB tA = circleRadiusND A' B' tA tB := by
    dsimp [circleRadiusND]
    rw [hcenter]
    have hsq :
        ‖circleCenterND A' B' tA tB - B'‖ ^ 2 + tB ^ 2 =
          ‖circleCenterND A' B' tA tB - A'‖ ^ 2 + tA ^ 2 := by
      rw [mem_circleND_right hAB tA tB, circleRadiusND_sq]
    rw [hsq]
  have hlow : circleEndpointLowerND B' A' tB tA = circleEndpointUpperND A' B' tA tB := by
    dsimp [circleEndpointLowerND, circleEndpointUpperND]
    rw [hcenter, hrad, hnorm, show A' - B' = -(B' - A') by abel, smul_neg, sub_neg_eq_add]
  have hhigh : circleEndpointUpperND B' A' tB tA = circleEndpointLowerND A' B' tA tB := by
    dsimp [circleEndpointUpperND, circleEndpointLowerND]
    rw [hcenter, hrad, hnorm, show A' - B' = -(B' - A') by abel, smul_neg, ← sub_eq_add_neg]
  exact ⟨hcenter, hrad, hlow, hhigh⟩

/-- Whenever $A' \neq B'$, point $A = (A', t_A)$ lies on the sphere of center $(O', 0)$ and
radius $r$. -/
theorem mem_circleND_left {n : ℕ} {A' B' : EuclideanSpace ℝ (Fin n)} (hAB : A' ≠ B')
    (tA tB : ℝ) :
    ‖circleCenterND A' B' tA tB - A'‖ ^ 2 + tA ^ 2 = circleRadiusND A' B' tA tB ^ 2 := by
  have hsym := multidim_circle_endpoints_swap hAB.symm tB tA
  rw [hsym.1, hsym.2.1]
  exact mem_circleND_right hAB.symm tB tA

/-- Both boundary intersections $x_*$ and $x^*$ lie on the circle of center $O'$ and radius $r$
inside $\{t = 0\}$ whenever $A' \neq B'$. -/
theorem circleEndpointsND_on_circle {n : ℕ} {A' B' : EuclideanSpace ℝ (Fin n)} (hAB : A' ≠ B')
    {tA : ℝ} (htA : 0 < tA) (tB : ℝ) :
    ‖circleEndpointLowerND A' B' tA tB - circleCenterND A' B' tA tB‖ =
        circleRadiusND A' B' tA tB ∧
      ‖circleEndpointUpperND A' B' tA tB - circleCenterND A' B' tA tB‖ =
        circleRadiusND A' B' tA tB := by
  have hd : ‖B' - A'‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have hr : 0 ≤ circleRadiusND A' B' tA tB := (circleRadiusND_pos A' B' htA tB).le
  refine ⟨?_, ?_⟩
  · rw [circleEndpointLowerND, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_nonneg hr, abs_of_nonneg (norm_nonneg _), div_mul_cancel₀ _ hd]
  · rw [circleEndpointUpperND, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_div, abs_of_nonneg hr, abs_of_nonneg (norm_nonneg _), div_mul_cancel₀ _ hd]

/-- Exact characterization of the boundary circle intersections $x_*$ and $x^*$ in dimension $n$:
for any point $X'$ on the spatial line `affineSpan ℝ {A', B'}` (with $A' \neq B'$ and $t_A > 0$),
$\|X' - O'\| = r$ if and only if $X' = x_*$ or $X' = x^*$. -/
theorem circleEndpointsND_eq_iff {n : ℕ} {A' B' X' : EuclideanSpace ℝ (Fin n)} (hAB : A' ≠ B')
    {tA tB : ℝ} (htA : 0 < tA)
    (hX : X' ∈ affineSpan ℝ ({A', B'} : Set (EuclideanSpace ℝ (Fin n)))) :
    ‖X' - circleCenterND A' B' tA tB‖ = circleRadiusND A' B' tA tB ↔
      X' = circleEndpointLowerND A' B' tA tB ∨ X' = circleEndpointUpperND A' B' tA tB := by
  constructor
  · intro hdist
    have hd_pos : 0 < ‖B' - A'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
    have hr_pos : 0 < circleRadiusND A' B' tA tB := circleRadiusND_pos A' B' htA tB
    have hX' : (X' - A') +ᵥ A' ∈ affineSpan ℝ ({A', B'} : Set _) := by
      simpa [vadd_eq_add] using hX
    obtain ⟨s, hs⟩ := (vadd_left_mem_affineSpan_pair (k := ℝ)).mp hX'
    let s₀ : ℝ := (tB ^ 2 - tA ^ 2 + ‖B' - A'‖ ^ 2) / (2 * ‖B' - A'‖ ^ 2)
    have hXO : X' - circleCenterND A' B' tA tB = (s - s₀) • (B' - A') := by
      have hXA : X' - A' = s • (B' - A') := hs.symm
      have hOA : circleCenterND A' B' tA tB - A' = s₀ • (B' - A') := by
        dsimp [circleCenterND, s₀]
        exact add_sub_cancel_left A' _
      rw [sub_smul, ← hXA, ← hOA]
      abel
    rw [hXO, norm_smul, Real.norm_eq_abs] at hdist
    have habs : |s - s₀| = circleRadiusND A' B' tA tB / ‖B' - A'‖ :=
      (eq_div_iff hd_pos.ne').mpr hdist
    rcases (abs_eq (div_nonneg hr_pos.le hd_pos.le)).mp habs with hpos | hneg
    · right
      have h1 : X' - circleCenterND A' B' tA tB =
          (circleRadiusND A' B' tA tB / ‖B' - A'‖) • (B' - A') := by
        rw [hXO, hpos]
      rw [circleEndpointUpperND, ← h1]
      abel
    · left
      have h1 : X' - circleCenterND A' B' tA tB =
          -((circleRadiusND A' B' tA tB / ‖B' - A'‖) • (B' - A')) := by
        rw [hXO, hneg, neg_smul]
      rw [circleEndpointLowerND, sub_eq_add_neg, ← h1]
      abel
  · rintro (rfl | rfl)
    · exact (circleEndpointsND_on_circle hAB htA tB).1
    · exact (circleEndpointsND_on_circle hAB htA tB).2

/-- The two boundary intersections $x_*$ and $x^*$ are distinct whenever $A' \neq B'$ and
$t_A > 0$. -/
theorem circleEndpointLowerND_ne_upperND {n : ℕ} {A' B' : EuclideanSpace ℝ (Fin n)}
    (hAB : A' ≠ B') {tA : ℝ} (htA : 0 < tA) (tB : ℝ) :
    circleEndpointLowerND A' B' tA tB ≠ circleEndpointUpperND A' B' tA tB := by
  intro heq
  have hd_pos : 0 < ‖B' - A'‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB.symm)
  have hr_pos : 0 < circleRadiusND A' B' tA tB := circleRadiusND_pos A' B' htA tB
  have hdiff : circleEndpointUpperND A' B' tA tB - circleEndpointLowerND A' B' tA tB = 0 :=
    sub_eq_zero.mpr heq.symm
  have hcalc : circleEndpointUpperND A' B' tA tB - circleEndpointLowerND A' B' tA tB =
      (2 * (circleRadiusND A' B' tA tB / ‖B' - A'‖)) • (B' - A') := by
    dsimp [circleEndpointUpperND, circleEndpointLowerND]
    rw [two_mul, add_smul]
    abel
  rw [hcalc, smul_eq_zero] at hdiff
  rcases hdiff with hcoeff | hvec
  · exact (by positivity : (0 : ℝ) < 2 * (circleRadiusND A' B' tA tB / ‖B' - A'‖)).ne' hcoeff
  · exact sub_ne_zero.mpr hAB.symm hvec

/-- Strict positivity of the multidimensional Euclidean chord length when $t > 0$. -/
theorem chordLengthND_pos {n : ℕ} (X' Y' : EuclideanSpace ℝ (Fin n)) {t : ℝ} (ht : 0 < t) :
    0 < chordLengthND X' t Y' :=
  Real.sqrt_pos.mpr (by positivity)

/-- Square of the multidimensional Euclidean chord length: $D^2 = t^2 + \|X' - Y'\|^2$. -/
theorem chordLengthND_sq {n : ℕ} (X' Y' : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    chordLengthND X' t Y' ^ 2 = t ^ 2 + ‖X' - Y'‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- **Main multidimensional circular-geometry and Poisson-kernel identity**:
For every spatial dimension $n \in \mathbb{N}$ and any two points $A = (A', t_A)$ and
$B = (B', t_B)$ in $\mathbb{R}^n \times (0, \infty)$ with $A' \neq B'$, let $x_*$ and $x^*$ be
the boundary intersections with $\{t = 0\}$ of the circle lying in the vertical plane containing
$A$ and $B$ and passing through $A$ and $B$. Then
$$\frac{D_{20} D_{13}}{D_{10} D_{23}} =
  \left(\frac{K(A, x_*)}{K(B, x_*)} \frac{K(B, x^*)}{K(A, x^*)}\right)^{\frac{1}{n + 1}},$$
where $K(\vec{x}, t; \vec{y}) = c_n \frac{t}{(t^2 + \|\vec{x} - \vec{y}\|^2)^{\frac{n+1}{2}}}$
is `ProbabilityTheory.cauchyPoissonHeatKernel t (x - y)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem multidim_chord_ratio_eq_poisson_rpow {n : ℕ}
    {A' B' : EuclideanSpace ℝ (Fin n)} (hAB : A' ≠ B') {tA tB : ℝ} (htA : 0 < tA) (htB : 0 < tB) :
    let xLow := circleEndpointLowerND A' B' tA tB
    let xHigh := circleEndpointUpperND A' B' tA tB
    ‖circleCenterND A' B' tA tB - A'‖ ^ 2 + tA ^ 2 = circleRadiusND A' B' tA tB ^ 2 ∧
      ‖circleCenterND A' B' tA tB - B'‖ ^ 2 + tB ^ 2 = circleRadiusND A' B' tA tB ^ 2 ∧
      (chordLengthND B' tB xLow * chordLengthND A' tA xHigh) /
          (chordLengthND A' tA xLow * chordLengthND B' tB xHigh) =
        ((cauchyPoissonHeatKernel tA (A' - xLow) / cauchyPoissonHeatKernel tB (B' - xLow)) *
            (cauchyPoissonHeatKernel tB (B' - xHigh) / cauchyPoissonHeatKernel tA (A' - xHigh))) ^
          ((1 : ℝ) / ((n : ℝ) + 1)) := by
  intro xLow xHigh
  have hd20 : 0 < chordLengthND B' tB xLow := chordLengthND_pos B' xLow htB
  have hd13 : 0 < chordLengthND A' tA xHigh := chordLengthND_pos A' xHigh htA
  have hd10 : 0 < chordLengthND A' tA xLow := chordLengthND_pos A' xLow htA
  have hd23 : 0 < chordLengthND B' tB xHigh := chordLengthND_pos B' xHigh htB
  have hlhs_pos : 0 < (chordLengthND B' tB xLow * chordLengthND A' tA xHigh) /
      (chordLengthND A' tA xLow * chordLengthND B' tB xHigh) := by positivity
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by simp
  have hc_pos : 0 < cauchyPoissonConst n := cauchyPoissonConst_pos n
  have hq1 : 0 < tA ^ 2 + ‖A' - xLow‖ ^ 2 := by positivity
  have hq2 : 0 < tB ^ 2 + ‖B' - xLow‖ ^ 2 := by positivity
  have hq3 : 0 < tB ^ 2 + ‖B' - xHigh‖ ^ 2 := by positivity
  have hq4 : 0 < tA ^ 2 + ‖A' - xHigh‖ ^ 2 := by positivity
  have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
  have hker_rpow :
      (cauchyPoissonHeatKernel tA (A' - xLow) / cauchyPoissonHeatKernel tB (B' - xLow)) *
          (cauchyPoissonHeatKernel tB (B' - xHigh) / cauchyPoissonHeatKernel tA (A' - xHigh)) =
        ((chordLengthND B' tB xLow * chordLengthND A' tA xHigh) /
          (chordLengthND A' tA xLow * chordLengthND B' tB xHigh)) ^ ((n : ℝ) + 1) := by
    rw [cauchyPoissonHeatKernel_of_pos htA, cauchyPoissonHeatKernel_of_pos htB,
      cauchyPoissonHeatKernel_of_pos htB, cauchyPoissonHeatKernel_of_pos htA, hfin]
    have hcancel_c :
        (cauchyPoissonConst n * (tA / (tA ^ 2 + ‖A' - xLow‖ ^ 2) ^ (((n : ℝ) + 1) / 2)) /
            (cauchyPoissonConst n * (tB / (tB ^ 2 + ‖B' - xLow‖ ^ 2) ^ (((n : ℝ) + 1) / 2)))) *
          (cauchyPoissonConst n * (tB / (tB ^ 2 + ‖B' - xHigh‖ ^ 2) ^ (((n : ℝ) + 1) / 2)) /
            (cauchyPoissonConst n * (tA / (tA ^ 2 + ‖A' - xHigh‖ ^ 2) ^ (((n : ℝ) + 1) / 2)))) =
        ((tB ^ 2 + ‖B' - xLow‖ ^ 2) / (tA ^ 2 + ‖A' - xLow‖ ^ 2)) ^ (((n : ℝ) + 1) / 2) *
          ((tA ^ 2 + ‖A' - xHigh‖ ^ 2) / (tB ^ 2 + ‖B' - xHigh‖ ^ 2)) ^ (((n : ℝ) + 1) / 2) := by
      rw [Real.div_rpow hq2.le hq1.le, Real.div_rpow hq4.le hq3.le]
      field_simp [hc_pos.ne', htA.ne', htB.ne',
        (Real.rpow_pos_of_pos hq1 _).ne', (Real.rpow_pos_of_pos hq2 _).ne',
        (Real.rpow_pos_of_pos hq3 _).ne', (Real.rpow_pos_of_pos hq4 _).ne']
    rw [hcancel_c, ← Real.mul_rpow (div_nonneg hq2.le hq1.le) (div_nonneg hq4.le hq3.le)]
    have hsq_eq :
        ((tB ^ 2 + ‖B' - xLow‖ ^ 2) / (tA ^ 2 + ‖A' - xLow‖ ^ 2)) *
          ((tA ^ 2 + ‖A' - xHigh‖ ^ 2) / (tB ^ 2 + ‖B' - xHigh‖ ^ 2)) =
        ((chordLengthND B' tB xLow * chordLengthND A' tA xHigh) /
          (chordLengthND A' tA xLow * chordLengthND B' tB xHigh)) ^ 2 := by
      rw [div_pow, mul_pow, mul_pow,
        chordLengthND_sq, chordLengthND_sq, chordLengthND_sq, chordLengthND_sq]
      field_simp [hq1.ne', hq3.ne']
    rw [hsq_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul hlhs_pos.le]
    have hexp : ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = (n : ℝ) + 1 := by norm_num; ring
    rw [hexp]
  refine ⟨mem_circleND_left hAB tA tB, mem_circleND_right hAB tA tB, ?_⟩
  rw [hker_rpow, ← Real.rpow_mul hlhs_pos.le, mul_one_div_cancel hn1, Real.rpow_one]

/-- Complete geometric and analytic packaging of the multidimensional vertical-plane circle
construction and Poisson-kernel chord-ratio identity: vertical-plane membership of $O', x_*, x^*$,
uniqueness of $(O', 0)$ in the vertical plane, circle incidence of $A, B, x_*, x^*$, exact
characterization and distinctness of $x_*$ and $x^*$, and the $(n + 1)$-st root chord-ratio
identity. -/
theorem multidim_theorem_3_1_complete {n : ℕ}
    {A' B' : EuclideanSpace ℝ (Fin n)} (hAB : A' ≠ B') {tA tB : ℝ} (htA : 0 < tA) (htB : 0 < tB) :
    let P := verticalPlaneND A' B' tA tB
    let O' := circleCenterND A' B' tA tB
    let r := circleRadiusND A' B' tA tB
    let xLow := circleEndpointLowerND A' B' tA tB
    let xHigh := circleEndpointUpperND A' B' tA tB
    ((O', (0 : ℝ)) ∈ P ∧ (xLow, (0 : ℝ)) ∈ P ∧ (xHigh, (0 : ℝ)) ∈ P) ∧
      (∀ C' : EuclideanSpace ℝ (Fin n),
        (C', (0 : ℝ)) ∈ P → ‖C' - A'‖ ^ 2 + tA ^ 2 = ‖C' - B'‖ ^ 2 + tB ^ 2 → C' = O') ∧
      (‖O' - A'‖ ^ 2 + tA ^ 2 = r ^ 2 ∧ ‖O' - B'‖ ^ 2 + tB ^ 2 = r ^ 2 ∧
        ‖xLow - O'‖ = r ∧ ‖xHigh - O'‖ = r) ∧
      (∀ X' : EuclideanSpace ℝ (Fin n),
        (X', (0 : ℝ)) ∈ P → (‖X' - O'‖ = r ↔ X' = xLow ∨ X' = xHigh)) ∧
      xLow ≠ xHigh ∧
      (chordLengthND B' tB xLow * chordLengthND A' tA xHigh) /
          (chordLengthND A' tA xLow * chordLengthND B' tB xHigh) =
        ((cauchyPoissonHeatKernel tA (A' - xLow) / cauchyPoissonHeatKernel tB (B' - xLow)) *
            (cauchyPoissonHeatKernel tB (B' - xHigh) / cauchyPoissonHeatKernel tA (A' - xHigh))) ^
          ((1 : ℝ) / ((n : ℝ) + 1)) := by
  intro P O' r xLow xHigh
  obtain ⟨hlowP, hhighP⟩ := circleEndpointsND_mem_verticalPlaneND hAB tA tB
  obtain ⟨hlowC, hhighC⟩ := circleEndpointsND_on_circle hAB htA tB
  obtain ⟨hA, hB, hratio⟩ := multidim_chord_ratio_eq_poisson_rpow hAB htA htB
  refine ⟨⟨circleCenterND_mem_verticalPlaneND hAB tA tB, hlowP, hhighP⟩, ?_,
    ⟨hA, hB, hlowC, hhighC⟩, ?_, circleEndpointLowerND_ne_upperND hAB htA tB, hratio⟩
  · intro C' hCP heq
    have hCline := (mem_verticalPlaneND_iff (Or.inl htA.ne')).mp hCP
    exact circleCenterND_unique hAB hCline heq
  · intro X' hXP
    have hXline := (mem_verticalPlaneND_iff (Or.inl htA.ne')).mp hXP
    exact circleEndpointsND_eq_iff hAB htA hXline

/-- Non-degenerate intended-domain witness in $\mathbb{R}^2 \times (0, \infty)$ ($n = 2$) for
$A' = (0, 0)$, $t_A = 1$, $B' = (3, 4)$, $t_B = 2$. -/
theorem multidim_chord_ratio_concrete_witness_2d :
    let A' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 0]
    let B' : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 4]
    let P := verticalPlaneND A' B' 1 2
    let O' := circleCenterND A' B' 1 2
    let r := circleRadiusND A' B' 1 2
    let xLow := circleEndpointLowerND A' B' 1 2
    let xHigh := circleEndpointUpperND A' B' 1 2
    ((O', (0 : ℝ)) ∈ P ∧ (xLow, (0 : ℝ)) ∈ P ∧ (xHigh, (0 : ℝ)) ∈ P) ∧
      (∀ C' : EuclideanSpace ℝ (Fin 2),
        (C', (0 : ℝ)) ∈ P → ‖C' - A'‖ ^ 2 + 1 ^ 2 = ‖C' - B'‖ ^ 2 + 2 ^ 2 → C' = O') ∧
      (‖O' - A'‖ ^ 2 + 1 ^ 2 = r ^ 2 ∧ ‖O' - B'‖ ^ 2 + 2 ^ 2 = r ^ 2 ∧
        ‖xLow - O'‖ = r ∧ ‖xHigh - O'‖ = r) ∧
      (∀ X' : EuclideanSpace ℝ (Fin 2),
        (X', (0 : ℝ)) ∈ P → (‖X' - O'‖ = r ↔ X' = xLow ∨ X' = xHigh)) ∧
      xLow ≠ xHigh ∧
      (chordLengthND B' 2 xLow * chordLengthND A' 1 xHigh) /
          (chordLengthND A' 1 xLow * chordLengthND B' 2 xHigh) =
        ((cauchyPoissonHeatKernel 1 (A' - xLow) / cauchyPoissonHeatKernel 2 (B' - xLow)) *
            (cauchyPoissonHeatKernel 2 (B' - xHigh) / cauchyPoissonHeatKernel 1 (A' - xHigh))) ^
          ((1 : ℝ) / ((2 : ℕ) + 1)) := by
  intro A' B' P O' r xLow xHigh
  have hAB : A' ≠ B' := by
    intro heq
    have h0 : A' 0 = B' 0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    simp [A', B'] at h0
  exact multidim_theorem_3_1_complete hAB zero_lt_one zero_lt_two

/-- Non-degenerate intended-domain witness in $\mathbb{R}^3 \times (0, \infty)$ ($n = 3$) for
$A' = (0, 0, 0)$, $t_A = 1$, $B' = (1, 0, 0)$, $t_B = 2$. -/
theorem multidim_chord_ratio_concrete_witness_3d :
    let A' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let B' : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let xLow := circleEndpointLowerND A' B' 1 2
    let xHigh := circleEndpointUpperND A' B' 1 2
    ‖circleCenterND A' B' 1 2 - A'‖ ^ 2 + 1 ^ 2 = circleRadiusND A' B' 1 2 ^ 2 ∧
      ‖circleCenterND A' B' 1 2 - B'‖ ^ 2 + 2 ^ 2 = circleRadiusND A' B' 1 2 ^ 2 ∧
      (chordLengthND B' 2 xLow * chordLengthND A' 1 xHigh) /
          (chordLengthND A' 1 xLow * chordLengthND B' 2 xHigh) =
        ((cauchyPoissonHeatKernel 1 (A' - xLow) / cauchyPoissonHeatKernel 2 (B' - xLow)) *
            (cauchyPoissonHeatKernel 2 (B' - xHigh) / cauchyPoissonHeatKernel 1 (A' - xHigh))) ^
          ((1 : ℝ) / ((3 : ℕ) + 1)) := by
  intro A' B' xLow xHigh
  have hAB : A' ≠ B' := by
    intro heq
    have h0 : A' 0 = B' 0 := congr_fun (congr_arg WithLp.ofLp heq) 0
    simp [A', B'] at h0
  exact multidim_chord_ratio_eq_poisson_rpow hAB zero_lt_one zero_lt_two

end Papers.arxiv_2506_08187
