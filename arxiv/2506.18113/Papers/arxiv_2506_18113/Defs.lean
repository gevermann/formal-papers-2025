module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichao Dong, Zijian Xu, "Large grid subsets
   without many cospherical points", arXiv:2506.18113, https://arxiv.org/abs/2506.18113.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Geometry.Euclidean.Sphere.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Grid Subsets Avoiding Coplanar and Cospherical Points: Definitions and Reductions

This file formalizes the geometric and extremal definitions of Section 1 (`\label{sec:intro}`),
the elementary slice upper bounds, and the finite-field modular reduction and first-moment
translation bridge of Section 3 (`\label{sec:proof}`) from Zichao Dong and Zijian Xu, *Large grid
subsets without many cospherical points* (`arXiv:2506.18113v1`), under standard Lean axioms on
`EuclideanSpace ℝ (Fin d)` and `Fin d → ZMod p`.

## Main declarations

* `Papers.«arxiv-2506.18113».gridPoint`, `Papers.«arxiv-2506.18113».gridCube`: integer lattice
  embedding into `EuclideanSpace ℝ (Fin d)` and the lattice cube $[n]^d = \{1, \dots, n\}^d$.
* `Papers.«arxiv-2506.18113».IsHyperplane`, `Papers.«arxiv-2506.18113».LiesInHyperplane`:
  $(d - 1)$-dimensional affine hyperplanes in $\mathbb{R}^d$, equivalence with nonzero linear
  equations (`liesInHyperplane_iff_exists_linear_eq`), and equivalence with `Collinear` ($d = 2$)
  and `Coplanar` ($d = 3$).
* `Papers.«arxiv-2506.18113».cospherical_iff_exists_pos_radius_sphere`,
  `Papers.«arxiv-2506.18113».cospherical_iff_exists_quad_eq`: positive-radius sphere and quadratic
  equation characterizations of `EuclideanGeometry.Cospherical` in `EuclideanSpace ℝ (Fin d)`.
* `Papers.«arxiv-2506.18113».AvoidsCoplanar`, `Papers.«arxiv-2506.18113».AvoidsCospherical`,
  `Papers.«arxiv-2506.18113».exPlaneSphere`, `Papers.«arxiv-2506.18113».exSphere`,
  `Papers.«arxiv-2506.18113».exPlane`, `Papers.«arxiv-2506.18113».exSphereOnly`: extremal
  avoidance predicates, extremal functions, attainment, $\infty$-cutoff identities, monotonicity,
  and slice upper bounds `exPlane_two_le_mul` and `exSphere_le_add_one_mul`.
* `Papers.«arxiv-2506.18113».modHyperplane`, `Papers.«arxiv-2506.18113».modSphere`,
  `Papers.«arxiv-2506.18113».AvoidsModHyperplane`, `Papers.«arxiv-2506.18113».AvoidsModSphere`,
  `Papers.«arxiv-2506.18113».exists_mulVec_zmod_eq_zero_of_real`,
  `Papers.«arxiv-2506.18113».le_exPlaneSphere_of_modSet`: finite-field hyperplanes/spheres,
  translation invariance, integer-matrix kernel reduction modulo $p$, and the first-moment bound
  $(n / p)^d |S| \le \mathrm{ex}([n]^d; k_{\mathrm{plane}}, s_{\mathrm{sphere}})$.

## Source correspondence

* `ex_plane_sphere.tex`, Section 1 (`\label{sec:intro}`, lines
  136–195) and Section 3 (`\label{sec:proof}`, lines 353–359 and 373–375).
-/

public section

open scoped RealInnerProductSpace

namespace Papers.arxiv_2506_18113

/-! ### 1. The Euclidean Lattice Cube $[n]^d$ -/

/-- The point in $d$-dimensional Euclidean space $\mathbb{R}^d$ with natural-number coordinates
$v \in \mathbb{N}^d$. -/
noncomputable def gridPoint {d : ℕ} (v : Fin d → ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (v i : ℝ))

/-- Unfolding lemma for `gridPoint`. -/
theorem gridPoint_def {d : ℕ} (v : Fin d → ℕ) :
    gridPoint v = WithLp.toLp 2 (fun i ↦ (v i : ℝ)) := by rfl

/-- The $i$-th coordinate of `gridPoint v` is `(v i : ℝ)`. -/
@[simp, grind =]
theorem gridPoint_apply {d : ℕ} (v : Fin d → ℕ) (i : Fin d) : gridPoint v i = (v i : ℝ) := by rfl

/-- The coordinate embedding `gridPoint` from `Fin d → ℕ` into `EuclideanSpace ℝ (Fin d)` is
injective. -/
theorem gridPoint_injective {d : ℕ} : Function.Injective (@gridPoint d) := fun _ _ huv ↦
  funext fun i ↦ Nat.cast_injective (by simpa only [gridPoint_apply] using congr_arg (· i) huv)

/-- The discrete lattice cube $[n]^d = \{1, \dots, n\}^d$ embedded as a finite subset of
`EuclideanSpace ℝ (Fin d)`. -/
noncomputable def gridCube (d n : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 n).image gridPoint

/-- Unfolding lemma for `gridCube`. -/
theorem gridCube_def (d n : ℕ) :
    gridCube d n = (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 n).image gridPoint := by rfl

/-- A point of $\mathbb{R}^d$ belongs to `gridCube d n` if and only if it is `gridPoint v` for
some $v \colon \mathrm{Fin}\,d \to \mathbb{N}$ with $1 \le v_i \le n$ for all $i$. -/
@[simp, grind =]
theorem mem_gridCube_iff {d n : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ gridCube d n ↔ ∃ v : Fin d → ℕ, (∀ i, 1 ≤ v i ∧ v i ≤ n) ∧ gridPoint v = x := by
  simp [gridCube, Fintype.mem_piFinset]

/-- The lattice cube $[n]^d$ has cardinality $n^d$. -/
@[simp]
theorem card_gridCube (d n : ℕ) : (gridCube d n).card = n ^ d := by
  rw [gridCube, Finset.card_image_of_injective _ gridPoint_injective, Fintype.card_piFinset_const,
    Nat.card_Icc]; simp

/-- The lattice cube $[n]^d$ is monotone with respect to the side length $n$. -/
theorem gridCube_mono {d m n : ℕ} (h : m ≤ n) : gridCube d m ⊆ gridCube d n := fun _ hx ↦
  let ⟨v, hv, hvx⟩ := mem_gridCube_iff.mp hx
  mem_gridCube_iff.mpr ⟨v, fun i ↦ ⟨(hv i).1, (hv i).2.trans h⟩, hvx⟩

/-! ### 2. Hyperplanes and Spheres in `EuclideanSpace ℝ (Fin d)` -/

/-- An affine subspace $H$ of `EuclideanSpace ℝ (Fin d)` is a hyperplane ("plane" in the paper's
terminology) if it is nonempty and its direction has dimension $d - 1$, written additively as
$\mathrm{finrank}_{\mathbb{R}}(H.\mathrm{direction}) + 1 = d$. -/
def IsHyperplane {d : ℕ} (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  (H : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = d

/-- Unfolding lemma for `IsHyperplane`. -/
theorem isHyperplane_def {d : ℕ} (H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))) :
    IsHyperplane H ↔
      (H : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = d := by rfl

/-- Characterization of `IsHyperplane` by nonemptiness and codimension one. -/
@[simp, grind =]
theorem isHyperplane_iff {d : ℕ} {H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d))} :
    IsHyperplane H ↔
      (H : Set (EuclideanSpace ℝ (Fin d))).Nonempty ∧ Module.finrank ℝ H.direction + 1 = d := by rfl

/-- A set $S \subseteq \mathbb{R}^d$ lies in a hyperplane ("coplanar" in the paper's high-dimension
terminology) if there exists an affine hyperplane containing $S$. -/
def LiesInHyperplane {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
    IsHyperplane H ∧ S ⊆ (H : Set (EuclideanSpace ℝ (Fin d)))

/-- Unfolding lemma for `LiesInHyperplane`. -/
theorem liesInHyperplane_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    LiesInHyperplane S ↔
      ∃ H : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)),
        IsHyperplane H ∧ S ⊆ (H : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Being contained in a hyperplane is hereditary under taking subsets. -/
theorem LiesInHyperplane.subset {d : ℕ} {S₁ S₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : S₁ ⊆ S₂) (hS₂ : LiesInHyperplane S₂) : LiesInHyperplane S₁ :=
  let ⟨H, hH, hsub⟩ := hS₂; ⟨H, hH, h.trans hsub⟩

private lemma inner_eq_sum_mul {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ = ∑ i : Fin d, x i * y i := by
  rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

private lemma exists_orthogonal_ne_zero {d : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin d))) (hW : Module.finrank ℝ W < d) :
    ∃ v ∈ Wᗮ, v ≠ 0 := by
  have horth := W.finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at horth
  exact Submodule.exists_mem_ne_zero_of_ne_bot fun hbot ↦ by rw [hbot, finrank_bot] at horth; omega

/-- For $d \ge 1$, a subset $S \subseteq \mathbb{R}^d$ lies in a hyperplane if and only if all of
its points satisfy a single nontrivial affine linear equation $\sum_i a_i x_i + b = 0$ with
$a \ne 0$. -/
theorem liesInHyperplane_iff_exists_linear_eq {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    LiesInHyperplane S ↔
      ∃ (a : Fin d → ℝ) (b : ℝ), a ≠ 0 ∧ ∀ x ∈ S, (∑ i, a i * x i) + b = 0 := by
  constructor
  · rintro ⟨H, ⟨⟨x₀, hx₀⟩, hdim⟩, hSH⟩
    obtain ⟨v, hv_mem, hv_ne⟩ := exists_orthogonal_ne_zero H.direction (by omega)
    refine ⟨fun i ↦ v i, -∑ i, v i * x₀ i, fun ha ↦ hv_ne (by ext i; exact congr_fun ha i), ?_⟩
    intro x hx
    have hvsub : x - x₀ ∈ H.direction := by
      simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction (hSH hx) hx₀
    have hinner : ⟪v, x - x₀⟫ = 0 := (Submodule.mem_orthogonal' H.direction v).mp hv_mem _ hvsub
    rw [inner_eq_sum_mul] at hinner
    have hcalc : (∑ i, v i * x i) + (-∑ i, v i * x₀ i) = ∑ i, v i * (x - x₀) i := by
      rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_sub]
    rw [hcalc, hinner]
  · rintro ⟨a, b, ha, hS⟩
    let v : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 a
    have hv_ne : v ≠ 0 := fun hv0 ↦
      ha (funext fun i ↦ congr_arg (fun y : EuclideanSpace ℝ (Fin d) ↦ y i) hv0)
    have hv_norm_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv_ne)
    let x₀ : EuclideanSpace ℝ (Fin d) := (-b / ‖v‖ ^ 2) • v
    let W : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℝ {v})ᗮ
    have hx₀_sum : ∑ i, a i * x₀ i = -b := by
      have hsum_sq : ∑ i, a i * a i = ‖v‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun i _ ↦ by change a i * a i = a i ^ 2; ring
      calc
        ∑ i, a i * x₀ i = (-b / ‖v‖ ^ 2) * ∑ i, a i * a i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            change a i * ((-b / ‖v‖ ^ 2) * a i) = (-b / ‖v‖ ^ 2) * (a i * a i); ring
        _ = -b := by rw [hsum_sq, div_mul_cancel₀ (-b) hv_norm_sq]
    refine ⟨AffineSubspace.mk' x₀ W, ⟨⟨x₀, AffineSubspace.self_mem_mk' x₀ W⟩, ?_⟩, ?_⟩
    · rw [AffineSubspace.direction_mk']
      have horth : Module.finrank ℝ (Submodule.span ℝ {v}) + Module.finrank ℝ W =
          Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) :=
        (Submodule.span ℝ {v}).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hv_ne, finrank_euclideanSpace_fin] at horth
      have hW : Module.finrank ℝ W = d - 1 := by omega
      rw [hW, Nat.sub_add_cancel hd]
    · intro x hx
      rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub,
        Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_comm, inner_eq_sum_mul]
      have hcalc : ∑ i, v i * (x - x₀) i = (∑ i, a i * x i) - ∑ i, a i * x₀ i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          change a i * (x i - x₀ i) = a i * x i - a i * x₀ i; ring
      linarith [hS x hx]

private lemma liesInHyperplane_iff_finrank_vectorSpan_le {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    LiesInHyperplane S ↔ Module.finrank ℝ (vectorSpan ℝ S) ≤ d - 1 := by
  constructor
  · rintro ⟨H, ⟨_, hdim⟩, hSH⟩
    have hdir : vectorSpan ℝ S ≤ H.direction := by
      rw [← direction_affineSpan]; exact AffineSubspace.direction_le (affineSpan_le.mpr hSH)
    have hle := Submodule.finrank_mono hdir
    omega
  · intro hle
    obtain ⟨v, hv_mem, hv_ne⟩ := exists_orthogonal_ne_zero (vectorSpan ℝ S) (by omega)
    have ha : (fun i ↦ v i) ≠ 0 := fun ha0 ↦ hv_ne (by ext i; exact congr_fun ha0 i)
    rw [liesInHyperplane_iff_exists_linear_eq hd]
    rcases S.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨fun i ↦ v i, 0, ha, fun _ hx ↦ False.elim hx⟩
    · refine ⟨fun i ↦ v i, -∑ i, v i * x₀ i, ha, fun x hx ↦ ?_⟩
      have hvsub : x - x₀ ∈ vectorSpan ℝ S := by
        simpa only [vsub_eq_sub] using vsub_mem_vectorSpan ℝ hx hx₀
      have hinner : ⟪v, x - x₀⟫ = 0 :=
        (Submodule.mem_orthogonal' (vectorSpan ℝ S) v).mp hv_mem _ hvsub
      rw [inner_eq_sum_mul] at hinner
      have hcalc : (∑ i, v i * x i) + (-∑ i, v i * x₀ i) = ∑ i, v i * (x - x₀) i := by
        rw [← sub_eq_add_neg, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_sub]
      rw [hcalc, hinner]

/-- In the Euclidean plane $\mathbb{R}^2$, lying in a hyperplane is equivalent to Mathlib's
`Collinear ℝ`. -/
theorem liesInHyperplane_iff_collinear {S : Set (EuclideanSpace ℝ (Fin 2))} :
    LiesInHyperplane S ↔ Collinear ℝ S := by
  rw [liesInHyperplane_iff_finrank_vectorSpan_le (by omega : 1 ≤ 2), collinear_iff_finrank_le_one]

/-- In Euclidean three-space $\mathbb{R}^3$, lying in a hyperplane is equivalent to Mathlib's
`Coplanar ℝ`. -/
theorem liesInHyperplane_iff_coplanar {S : Set (EuclideanSpace ℝ (Fin 3))} :
    LiesInHyperplane S ↔ Coplanar ℝ S := by
  rw [liesInHyperplane_iff_finrank_vectorSpan_le (by omega : 1 ≤ 3), coplanar_iff_finrank_le_two]

/-- For $d \ge 1$, a subset $S \subseteq \mathbb{R}^d$ is cospherical if and only if it is
contained in a Euclidean sphere of strictly positive radius. -/
theorem cospherical_iff_exists_pos_radius_sphere {d : ℕ} (hd : 1 ≤ d)
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    EuclideanGeometry.Cospherical S ↔
      ∃ (c : EuclideanSpace ℝ (Fin d)) (r : ℝ), 0 < r ∧ S ⊆ Metric.sphere c r := by
  refine ⟨?_, fun ⟨c, r, _, hS⟩ ↦ ⟨c, r, fun p hp ↦ Metric.mem_sphere.mp (hS hp)⟩⟩
  rintro ⟨c, r, hcr⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, 1, zero_lt_one, Set.empty_subset _⟩
  · by_cases hsub : S ⊆ {p₀}
    · let i₀ : Fin d := ⟨0, hd⟩
      refine ⟨p₀ - EuclideanSpace.single i₀ (1 : ℝ), 1, zero_lt_one, fun p hp ↦ ?_⟩
      rw [Set.mem_singleton_iff.mp (hsub hp), Metric.mem_sphere, dist_eq_norm, sub_sub_cancel,
        EuclideanSpace.orthonormal_single.norm_eq_one i₀]
    · have ⟨q, hq, hqp₀⟩ : ∃ q ∈ S, q ≠ p₀ := by
        by_contra! hall; exact hsub fun q hq ↦ Set.mem_singleton_iff.mpr (hall q hq)
      have hr_nonneg : 0 ≤ r := by rw [← hcr p₀ hp₀]; exact dist_nonneg
      have hr_ne : r ≠ 0 := fun hr0 ↦ hqp₀ <|
        (dist_eq_zero.mp (by rw [hcr q hq, hr0])).trans
          (dist_eq_zero.mp (by rw [hcr p₀ hp₀, hr0])).symm
      exact ⟨c, r, lt_of_le_of_ne hr_nonneg hr_ne.symm, fun p hp ↦ Metric.mem_sphere.mpr (hcr p hp)⟩

/-- A nonempty subset $S \subseteq \mathbb{R}^d$ is cospherical if and only if all of its points
satisfy a quadratic sphere equation $\sum_i x_i^2 + \sum_i a_i x_i + b = 0$. -/
theorem cospherical_iff_exists_quad_eq {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : S.Nonempty) :
    EuclideanGeometry.Cospherical S ↔
      ∃ (a : Fin d → ℝ) (b : ℝ), ∀ x ∈ S, (∑ i, (x i) ^ 2) + (∑ i, a i * x i) + b = 0 := by
  have hexpand : ∀ (x c : EuclideanSpace ℝ (Fin d)),
      dist x c ^ 2 = (∑ i, (x i) ^ 2) + (∑ i, (-2 * c i) * x i) + ∑ i, (c i) ^ 2 := fun x c ↦ by
    rw [EuclideanSpace.dist_sq_eq]; simp only [Real.dist_eq, sq_abs]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  constructor
  · rintro ⟨c, r, hcr⟩
    refine ⟨fun i ↦ -2 * c i, (∑ i, (c i) ^ 2) - r ^ 2, fun x hx ↦ ?_⟩
    have hdist : dist x c ^ 2 = r ^ 2 := by rw [hcr x hx]
    linarith [hexpand x c]
  · rintro ⟨a, b, hab⟩
    let c : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ -a i / 2)
    have hsq_eq : ∀ x ∈ S, dist x c ^ 2 = (∑ i, (a i / 2) ^ 2) - b := fun x hx ↦ by
      have hc1 : ∑ i, (-2 * c i) * x i = ∑ i, a i * x i :=
        Finset.sum_congr rfl fun i _ ↦ by change (-2 * (-a i / 2)) * x i = a i * x i; ring
      have hc2 : ∑ i, (c i) ^ 2 = ∑ i, (a i / 2) ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ by change (-a i / 2) ^ 2 = (a i / 2) ^ 2; ring
      linarith [hexpand x c, hab x hx]
    obtain ⟨x₀, hx₀⟩ := hS
    have hR_nonneg : 0 ≤ (∑ i, (a i / 2) ^ 2) - b := by
      rw [← hsq_eq x₀ hx₀]; exact sq_nonneg (dist x₀ c)
    exact ⟨c, √((∑ i, (a i / 2) ^ 2) - b), fun x hx ↦
      (sq_eq_sq₀ dist_nonneg (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt hR_nonneg, hsq_eq x hx])⟩

/-! ### 3. Extremal Predicates, Extremal Functions, and Section 1 Bounds -/

/-- A finite point set $A \subseteq \mathbb{R}^d$ avoids $p$ coplanar points if no $p$-element
subset of $A$ lies in a hyperplane. -/
def AvoidsCoplanar {d : ℕ} (p : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ T ⊆ A, T.card = p → ¬ LiesInHyperplane (T : Set (EuclideanSpace ℝ (Fin d)))

/-- Unfolding lemma for `AvoidsCoplanar`. -/
theorem avoidsCoplanar_def {d : ℕ} (p : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    AvoidsCoplanar p A ↔
      ∀ T ⊆ A, T.card = p → ¬ LiesInHyperplane (T : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Characterization of `AvoidsCoplanar`. -/
@[simp, grind =]
theorem avoidsCoplanar_iff {d : ℕ} {p : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))} :
    AvoidsCoplanar p A ↔
      ∀ T ⊆ A, T.card = p → ¬ LiesInHyperplane (T : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- `AvoidsCoplanar p` is hereditary under subsets. -/
theorem AvoidsCoplanar.subset {d p : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin d))}
    (hAB : A ⊆ B) (hB : AvoidsCoplanar p B) : AvoidsCoplanar p A :=
  fun T hTA hcard ↦ hB T (hTA.trans hAB) hcard

/-- `AvoidsCoplanar p` is monotone in the forbidden threshold $p$. -/
theorem AvoidsCoplanar.mono {d p₁ p₂ : ℕ} (hp : p₁ ≤ p₂)
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : AvoidsCoplanar p₁ A) : AvoidsCoplanar p₂ A :=
  fun _ hTA hTcard hTH ↦
    let ⟨T₀, hT₀T, hT₀card⟩ := Finset.exists_subset_card_eq (hp.trans_eq hTcard.symm)
    hA T₀ (hT₀T.trans hTA) hT₀card (hTH.subset (Finset.coe_subset.mpr hT₀T))

/-- For $p \ge 1$, the empty point set trivially avoids $p$ coplanar points. -/
theorem avoidsCoplanar_empty {d p : ℕ} (hp : 1 ≤ p) :
    AvoidsCoplanar p (∅ : Finset (EuclideanSpace ℝ (Fin d))) := fun T hT hcard ↦ by
  rw [Finset.subset_empty.mp hT, Finset.card_empty] at hcard; omega

/-- A finite point set $A \subseteq \mathbb{R}^d$ avoids $s$ cospherical points if no $s$-element
subset of $A$ is cospherical. -/
def AvoidsCospherical {d : ℕ} (s : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ T ⊆ A, T.card = s → ¬ EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d)))

/-- Unfolding lemma for `AvoidsCospherical`. -/
theorem avoidsCospherical_def {d : ℕ} (s : ℕ) (A : Finset (EuclideanSpace ℝ (Fin d))) :
    AvoidsCospherical s A ↔
      ∀ T ⊆ A, T.card = s →
        ¬ EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Characterization of `AvoidsCospherical`. -/
@[simp, grind =]
theorem avoidsCospherical_iff {d : ℕ} {s : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))} :
    AvoidsCospherical s A ↔
      ∀ T ⊆ A, T.card = s →
        ¬ EuclideanGeometry.Cospherical (T : Set (EuclideanSpace ℝ (Fin d))) := by rfl

/-- `AvoidsCospherical s` is hereditary under subsets. -/
theorem AvoidsCospherical.subset {d s : ℕ} {A B : Finset (EuclideanSpace ℝ (Fin d))}
    (hAB : A ⊆ B) (hB : AvoidsCospherical s B) : AvoidsCospherical s A :=
  fun T hTA hcard ↦ hB T (hTA.trans hAB) hcard

/-- `AvoidsCospherical s` is monotone in the forbidden threshold $s$. -/
theorem AvoidsCospherical.mono {d s₁ s₂ : ℕ} (hs : s₁ ≤ s₂)
    {A : Finset (EuclideanSpace ℝ (Fin d))} (hA : AvoidsCospherical s₁ A) :
    AvoidsCospherical s₂ A :=
  fun _ hTA hTcard hTS ↦
    let ⟨T₀, hT₀T, hT₀card⟩ := Finset.exists_subset_card_eq (hs.trans_eq hTcard.symm)
    hA T₀ (hT₀T.trans hTA) hT₀card (hTS.subset (Finset.coe_subset.mpr hT₀T))

/-- For $s \ge 1$, the empty point set trivially avoids $s$ cospherical points. -/
theorem avoidsCospherical_empty {d s : ℕ} (hs : 1 ≤ s) :
    AvoidsCospherical s (∅ : Finset (EuclideanSpace ℝ (Fin d))) := fun T hT hcard ↦ by
  rw [Finset.subset_empty.mp hT, Finset.card_empty] at hcard; omega

noncomputable instance instDecidableAvoidsCoplanar {d p : ℕ} :
    DecidablePred (@AvoidsCoplanar d p) := fun _ ↦ Classical.propDecidable _

noncomputable instance instDecidableAvoidsCospherical {d s : ℕ} :
    DecidablePred (@AvoidsCospherical d s) := fun _ ↦ Classical.propDecidable _

/-- The joint extremal function $\mathrm{ex}([n]^d; p_{\mathrm{plane}}, s_{\mathrm{sphere}})$: the
maximum cardinality of a subset of $[n]^d$ containing neither $p$ coplanar points nor $s$
cospherical points. -/
noncomputable def exPlaneSphere (d n p s : ℕ) : ℕ :=
  ((gridCube d n).powerset.filter (fun A ↦ AvoidsCoplanar p A ∧ AvoidsCospherical s A)).sup
    Finset.card

/-- Unfolding lemma for `exPlaneSphere`. -/
theorem exPlaneSphere_def (d n p s : ℕ) :
    exPlaneSphere d n p s =
      ((gridCube d n).powerset.filter (fun A ↦ AvoidsCoplanar p A ∧ AvoidsCospherical s A)).sup
        Finset.card := by rfl

/-- The diagonal extremal function $\mathrm{ex}_{\mathrm{sphere}}([n]^d; \ell) =
\mathrm{ex}([n]^d; \ell_{\mathrm{plane}}, \ell_{\mathrm{sphere}})$: the maximum cardinality of a
subset of $[n]^d$ with neither $\ell$ coplanar points nor $\ell$ cospherical points. -/
noncomputable def exSphere (d n ℓ : ℕ) : ℕ := exPlaneSphere d n ℓ ℓ

/-- Unfolding lemma for `exSphere`. -/
theorem exSphere_def (d n ℓ : ℕ) : exSphere d n ℓ = exPlaneSphere d n ℓ ℓ := by rfl

/-- The hyperplane-only extremal function $\mathrm{ex}_{\mathrm{plane}}([n]^d; p) =
\mathrm{ex}([n]^d; p_{\mathrm{plane}}, \infty_{\mathrm{sphere}})$: the maximum cardinality of a
subset of $[n]^d$ containing no $p$ coplanar points. -/
noncomputable def exPlane (d n p : ℕ) : ℕ :=
  ((gridCube d n).powerset.filter (AvoidsCoplanar p)).sup Finset.card

/-- Unfolding lemma for `exPlane`. -/
theorem exPlane_def (d n p : ℕ) :
    exPlane d n p = ((gridCube d n).powerset.filter (AvoidsCoplanar p)).sup Finset.card := by rfl

/-- The sphere-only extremal function $\mathrm{ex}([n]^d; \infty_{\mathrm{plane}},
s_{\mathrm{sphere}})$: the maximum cardinality of a subset of $[n]^d$ containing no $s$ cospherical
points. -/
noncomputable def exSphereOnly (d n s : ℕ) : ℕ :=
  ((gridCube d n).powerset.filter (AvoidsCospherical s)).sup Finset.card

/-- Unfolding lemma for `exSphereOnly`. -/
theorem exSphereOnly_def (d n s : ℕ) :
    exSphereOnly d n s =
      ((gridCube d n).powerset.filter (AvoidsCospherical s)).sup Finset.card := by rfl

/-- Every admissible subset $A \subseteq [n]^d$ avoiding $p$ coplanar points and $s$ cospherical
points has cardinality at most `exPlaneSphere d n p s`. -/
theorem le_exPlaneSphere_of_subset {d n p s : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : A ⊆ gridCube d n) (hp : AvoidsCoplanar p A) (hs : AvoidsCospherical s A) :
    A.card ≤ exPlaneSphere d n p s := by
  rw [exPlaneSphere_def]
  exact Finset.le_sup (f := Finset.card)
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hp, hs⟩)

/-- Every admissible subset $A \subseteq [n]^d$ avoiding $\ell$ coplanar and $\ell$ cospherical
points has cardinality at most `exSphere d n ℓ`. -/
theorem le_exSphere_of_subset {d n ℓ : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : A ⊆ gridCube d n) (hp : AvoidsCoplanar ℓ A) (hs : AvoidsCospherical ℓ A) :
    A.card ≤ exSphere d n ℓ := le_exPlaneSphere_of_subset hA hp hs

/-- Every subset $A \subseteq [n]^d$ avoiding $p$ coplanar points has cardinality at most
`exPlane d n p`. -/
theorem le_exPlane_of_subset {d n p : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : A ⊆ gridCube d n) (hp : AvoidsCoplanar p A) : A.card ≤ exPlane d n p := by
  rw [exPlane_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hp⟩)

/-- Every subset $A \subseteq [n]^d$ avoiding $s$ cospherical points has cardinality at most
`exSphereOnly d n s`. -/
theorem le_exSphereOnly_of_subset {d n s : ℕ} {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : A ⊆ gridCube d n) (hs : AvoidsCospherical s A) : A.card ≤ exSphereOnly d n s := by
  rw [exSphereOnly_def]
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hs⟩)

/-- For $p \ge 1$ and $s \ge 1$, the extremal value `exPlaneSphere d n p s` is attained by an
admissible subset $A \subseteq [n]^d$. -/
theorem exists_subset_card_eq_exPlaneSphere {d n p s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s) :
    ∃ A ⊆ gridCube d n,
      AvoidsCoplanar p A ∧ AvoidsCospherical s A ∧ A.card = exPlaneSphere d n p s := by
  let F := (gridCube d n).powerset.filter (fun A ↦ AvoidsCoplanar p A ∧ AvoidsCospherical s A)
  have hne : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), avoidsCoplanar_empty hp,
      avoidsCospherical_empty hs⟩⟩
  obtain ⟨A, hAF, hAsup⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  rcases Finset.mem_filter.mp hAF with ⟨hApow, hAplane, hAsphere⟩
  rw [exPlaneSphere_def]
  exact ⟨A, Finset.mem_powerset.mp hApow, hAplane, hAsphere, hAsup.symm⟩

/-- For $\ell \ge 1$, the extremal value `exSphere d n ℓ` is attained by an admissible subset
$A \subseteq [n]^d$. -/
theorem exists_subset_card_eq_exSphere {d n ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∃ A ⊆ gridCube d n,
      AvoidsCoplanar ℓ A ∧ AvoidsCospherical ℓ A ∧ A.card = exSphere d n ℓ :=
  exists_subset_card_eq_exPlaneSphere hℓ hℓ

/-- When $s > n^d$, no $s$-element subset of $[n]^d$ exists, so the sphere constraint is vacuous
and `exPlane d n p = exPlaneSphere d n p s`. -/
theorem exPlane_eq_exPlaneSphere_of_pow_lt {d n p s : ℕ} (hs : n ^ d < s) :
    exPlane d n p = exPlaneSphere d n p s := by
  rw [exPlane_def, exPlaneSphere_def]; congr 1
  refine Finset.filter_congr fun A hA ↦ ⟨fun hpA ↦ ⟨hpA, fun T hTA hTcard ↦ ?_⟩, And.left⟩
  have hle : T.card ≤ n ^ d := (Finset.card_le_card hTA).trans
    (by simpa only [card_gridCube] using Finset.card_le_card (Finset.mem_powerset.mp hA))
  omega

/-- When $p > n^d$, no $p$-element subset of $[n]^d$ exists, so the hyperplane constraint is
vacuous and `exSphereOnly d n s = exPlaneSphere d n p s`. -/
theorem exSphereOnly_eq_exPlaneSphere_of_pow_lt {d n p s : ℕ} (hp : n ^ d < p) :
    exSphereOnly d n s = exPlaneSphere d n p s := by
  rw [exSphereOnly_def, exPlaneSphere_def]; congr 1
  refine Finset.filter_congr fun A hA ↦ ⟨fun hsA ↦ ⟨fun T hTA hTcard ↦ ?_, hsA⟩, And.right⟩
  have hle : T.card ≤ n ^ d := (Finset.card_le_card hTA).trans
    (by simpa only [card_gridCube] using Finset.card_le_card (Finset.mem_powerset.mp hA))
  omega

/-- `exPlaneSphere` is monotone in the hyperplane threshold $p$. -/
theorem exPlaneSphere_mono_left {d n p₁ p₂ s : ℕ} (hp : p₁ ≤ p₂) :
    exPlaneSphere d n p₁ s ≤ exPlaneSphere d n p₂ s := by
  rw [exPlaneSphere_def, exPlaneSphere_def]
  exact Finset.sup_mono fun _ hA ↦ let ⟨hApow, hAp, hAs⟩ := Finset.mem_filter.mp hA
    Finset.mem_filter.mpr ⟨hApow, hAp.mono hp, hAs⟩

/-- `exPlaneSphere` is monotone in the sphere threshold $s$. -/
theorem exPlaneSphere_mono_right {d n p s₁ s₂ : ℕ} (hs : s₁ ≤ s₂) :
    exPlaneSphere d n p s₁ ≤ exPlaneSphere d n p s₂ := by
  rw [exPlaneSphere_def, exPlaneSphere_def]
  exact Finset.sup_mono fun _ hA ↦ let ⟨hApow, hAp, hAs⟩ := Finset.mem_filter.mp hA
    Finset.mem_filter.mpr ⟨hApow, hAp, hAs.mono hs⟩

/-- `exPlaneSphere` is monotone in the grid side length $n$. -/
theorem exPlaneSphere_mono_grid {d m n p s : ℕ} (hmn : m ≤ n) :
    exPlaneSphere d m p s ≤ exPlaneSphere d n p s := by
  rw [exPlaneSphere_def, exPlaneSphere_def]
  exact Finset.sup_mono fun _ hA ↦ let ⟨hApow, hAp, hAs⟩ := Finset.mem_filter.mp hA
    Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hApow).trans (gridCube_mono hmn)), hAp, hAs⟩

/-- Dropping the sphere constraint cannot decrease the extremal value. -/
theorem exPlaneSphere_le_exPlane (d n p s : ℕ) :
    exPlaneSphere d n p s ≤ exPlane d n p := by
  rw [exPlaneSphere_def, exPlane_def]
  exact Finset.sup_mono fun _ hA ↦
    let ⟨hApow, hAplane, _⟩ := Finset.mem_filter.mp hA; Finset.mem_filter.mpr ⟨hApow, hAplane⟩

/-- Dropping the hyperplane constraint cannot decrease the extremal value. -/
theorem exPlaneSphere_le_exSphereOnly (d n p s : ℕ) :
    exPlaneSphere d n p s ≤ exSphereOnly d n s := by
  rw [exPlaneSphere_def, exSphereOnly_def]
  exact Finset.sup_mono fun _ hA ↦
    let ⟨hApow, _, hAsphere⟩ := Finset.mem_filter.mp hA; Finset.mem_filter.mpr ⟨hApow, hAsphere⟩

private lemma card_le_mul_of_avoidsCoplanar {d : ℕ} (hd : 1 ≤ d) {k n : ℕ}
    {A : Finset (EuclideanSpace ℝ (Fin d))}
    (hA : A ⊆ gridCube d n) (hav : AvoidsCoplanar (k + 1) A) :
    A.card ≤ k * n := by
  classical
  let i₀ : Fin d := ⟨0, hd⟩
  let slice : ℕ → Finset (EuclideanSpace ℝ (Fin d)) := fun m ↦ A.filter (fun x ↦ x i₀ = (m : ℝ))
  have hcover : A ⊆ (Finset.Icc 1 n).biUnion slice := fun x hx ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_gridCube_iff.mp (hA hx)
    exact Finset.mem_biUnion.mpr ⟨v i₀, Finset.mem_Icc.mpr (hv i₀), Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hslice_le : ∀ m ∈ Finset.Icc 1 n, (slice m).card ≤ k := by
    intro m _
    by_contra! hgt
    obtain ⟨T, hTslice, hTcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hgt)
    refine hav T (hTslice.trans (Finset.filter_subset _ _)) hTcard ?_
    rw [liesInHyperplane_iff_exists_linear_eq hd]
    let a : Fin d → ℝ := Pi.single i₀ 1
    have ha : a ≠ 0 := fun ha0 ↦ by simpa [a] using congr_fun ha0 i₀
    refine ⟨a, -(m : ℝ), ha, fun x hxT ↦ ?_⟩
    have hsum : ∑ i : Fin d, a i * x i = x i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [a]
      · exact fun j _ hj ↦ by simp [a, Pi.single_eq_of_ne hj]
      · exact fun hi₀ ↦ False.elim (hi₀ (Finset.mem_univ i₀))
    rw [hsum, (Finset.mem_filter.mp (hTslice hxT)).2, add_neg_cancel]
  calc
    A.card ≤ ((Finset.Icc 1 n).biUnion slice).card := Finset.card_le_card hcover
    _ ≤ ∑ m ∈ Finset.Icc 1 n, (slice m).card := Finset.card_biUnion_le
    _ ≤ ∑ _m ∈ Finset.Icc 1 n, k := Finset.sum_le_sum hslice_le
    _ = k * n := by rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_comm]

/-- In any dimension $d \ge 1$, partitioning $[n]^d$ into $n$ coordinate-hyperplane slices bounds
`exPlane d n (k + 1)` by $k n$. -/
theorem exPlane_le_mul {d : ℕ} (hd : 1 ≤ d) (k n : ℕ) :
    exPlane d n (k + 1) ≤ k * n := by
  rw [exPlane_def]
  exact Finset.sup_le fun A hA ↦
    let ⟨hApow, hAplane⟩ := Finset.mem_filter.mp hA
    card_le_mul_of_avoidsCoplanar hd (Finset.mem_powerset.mp hApow) hAplane

/-- In $[n]^2$, any subset avoiding $k + 1$ collinear points has at most $k$ points on each of the
$n$ grid lines, giving $\mathrm{ex}_{\mathrm{plane}}([n]^2; k + 1) \le k n$. -/
theorem exPlane_two_le_mul (k n : ℕ) : exPlane 2 n (k + 1) ≤ k * n :=
  exPlane_le_mul (by omega : 1 ≤ 2) k n

/-- Monotonicity chain $\mathrm{ex}([n]^2; 3_{\mathrm{plane}}, 4_{\mathrm{sphere}}) \le
\mathrm{ex}_{\mathrm{sphere}}([n]^2; 4)$ for the planar Erdős–Purdy problem. -/
theorem exPlaneSphere_two_three_four_le_exSphere (n : ℕ) :
    exPlaneSphere 2 n 3 4 ≤ exSphere 2 n 4 :=
  exPlaneSphere_mono_left (by omega : 3 ≤ 4)

/-- Monotonicity chain $\mathrm{ex}_{\mathrm{sphere}}([n]^2; 4) \le
\mathrm{ex}([n]^2; \infty_{\mathrm{plane}}, 4_{\mathrm{sphere}})$ for the planar Erdős–Purdy
problem. -/
theorem exSphere_two_four_le_exSphereOnly (n : ℕ) :
    exSphere 2 n 4 ≤ exSphereOnly 2 n 4 :=
  exPlaneSphere_le_exSphereOnly 2 n 4 4

/-- Partitioning $[n]^d$ into $n$ horizontal hyperplanes yields the linear upper bound
$\mathrm{ex}_{\mathrm{sphere}}([n]^d; d + 2) \le (d + 1) n$ for every $d \ge 1$. -/
theorem exSphere_le_add_one_mul {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    exSphere d n (d + 2) ≤ (d + 1) * n :=
  (exPlaneSphere_le_exPlane d n (d + 2) (d + 2)).trans (exPlane_le_mul hd (d + 1) n)

/-! ### 4. Finite-Field Hyperplanes and Spheres, Kernel Reduction Mod $p$, and Translation Bridge -/

/-- A hyperplane in $(\mathbb{Z}/p\mathbb{Z})^d$ defined by the affine linear equation
$\sum_i a_i x_i + b = 0$. -/
def modHyperplane {d p : ℕ} (a : Fin d → ZMod p) (b : ZMod p) : Set (Fin d → ZMod p) :=
  {x | (∑ i, a i * x i) + b = 0}

/-- Unfolding lemma for `modHyperplane`. -/
theorem modHyperplane_def {d p : ℕ} (a : Fin d → ZMod p) (b : ZMod p) :
    modHyperplane a b = {x | (∑ i, a i * x i) + b = 0} := by rfl

/-- Membership characterization for `modHyperplane`. -/
@[simp, grind =]
theorem mem_modHyperplane_iff {d p : ℕ} {a : Fin d → ZMod p} {b : ZMod p}
    {x : Fin d → ZMod p} :
    x ∈ modHyperplane a b ↔ (∑ i, a i * x i) + b = 0 := by rfl

instance instDecidableMemModHyperplane {d p : ℕ} (a : Fin d → ZMod p) (b : ZMod p) :
    DecidablePred (· ∈ modHyperplane a b) :=
  fun _ ↦ decidable_of_iff' _ mem_modHyperplane_iff

/-- A sphere in $(\mathbb{Z}/p\mathbb{Z})^d$ defined by the quadratic equation
$\sum_i x_i^2 + \sum_i \mu_i x_i + \mu_0 = 0$. -/
def modSphere {d p : ℕ} (μ : Fin d → ZMod p) (μ₀ : ZMod p) : Set (Fin d → ZMod p) :=
  {x | (∑ i, (x i) ^ 2) + (∑ i, μ i * x i) + μ₀ = 0}

/-- Unfolding lemma for `modSphere`. -/
theorem modSphere_def {d p : ℕ} (μ : Fin d → ZMod p) (μ₀ : ZMod p) :
    modSphere μ μ₀ = {x | (∑ i, (x i) ^ 2) + (∑ i, μ i * x i) + μ₀ = 0} := by rfl

/-- Membership characterization for `modSphere`. -/
@[simp, grind =]
theorem mem_modSphere_iff {d p : ℕ} {μ : Fin d → ZMod p} {μ₀ : ZMod p}
    {x : Fin d → ZMod p} :
    x ∈ modSphere μ μ₀ ↔ (∑ i, (x i) ^ 2) + (∑ i, μ i * x i) + μ₀ = 0 := by rfl

instance instDecidableMemModSphere {d p : ℕ} (μ : Fin d → ZMod p) (μ₀ : ZMod p) :
    DecidablePred (· ∈ modSphere μ μ₀) :=
  fun _ ↦ decidable_of_iff' _ mem_modSphere_iff

/-- A finite set $S \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ avoids $k$ points on a modular hyperplane
if every hyperplane $\sum_i a_i x_i + b = 0$ with $a \ne 0$ meets $S$ in strictly fewer than $k$
points. -/
def AvoidsModHyperplane {d p : ℕ} (k : ℕ) (S : Finset (Fin d → ZMod p)) : Prop :=
  ∀ (a : Fin d → ZMod p) (b : ZMod p), a ≠ 0 → (S.filter (· ∈ modHyperplane a b)).card < k

/-- Unfolding lemma for `AvoidsModHyperplane`. -/
theorem avoidsModHyperplane_def {d p : ℕ} (k : ℕ) (S : Finset (Fin d → ZMod p)) :
    AvoidsModHyperplane k S ↔
      ∀ (a : Fin d → ZMod p) (b : ZMod p), a ≠ 0 → (S.filter (· ∈ modHyperplane a b)).card < k := by
  rfl

/-- Characterization of `AvoidsModHyperplane`. -/
@[simp, grind =]
theorem avoidsModHyperplane_iff {d p : ℕ} {k : ℕ} {S : Finset (Fin d → ZMod p)} :
    AvoidsModHyperplane k S ↔
      ∀ (a : Fin d → ZMod p) (b : ZMod p), a ≠ 0 → (S.filter (· ∈ modHyperplane a b)).card < k := by
  rfl

/-- `AvoidsModHyperplane k` is hereditary under subsets. -/
theorem AvoidsModHyperplane.subset {d p k : ℕ} {S₁ S₂ : Finset (Fin d → ZMod p)}
    (h : S₁ ⊆ S₂) (hS₂ : AvoidsModHyperplane k S₂) : AvoidsModHyperplane k S₁ :=
  fun a b ha ↦ lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ h)) (hS₂ a b ha)

/-- A finite set $S \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ avoids $s$ points on a modular sphere if
every sphere $\sum_i x_i^2 + \sum_i \mu_i x_i + \mu_0 = 0$ meets $S$ in strictly fewer than $s$
points. -/
def AvoidsModSphere {d p : ℕ} (s : ℕ) (S : Finset (Fin d → ZMod p)) : Prop :=
  ∀ (μ : Fin d → ZMod p) (μ₀ : ZMod p), (S.filter (· ∈ modSphere μ μ₀)).card < s

/-- Unfolding lemma for `AvoidsModSphere`. -/
theorem avoidsModSphere_def {d p : ℕ} (s : ℕ) (S : Finset (Fin d → ZMod p)) :
    AvoidsModSphere s S ↔
      ∀ (μ : Fin d → ZMod p) (μ₀ : ZMod p), (S.filter (· ∈ modSphere μ μ₀)).card < s := by rfl

/-- Characterization of `AvoidsModSphere`. -/
@[simp, grind =]
theorem avoidsModSphere_iff {d p : ℕ} {s : ℕ} {S : Finset (Fin d → ZMod p)} :
    AvoidsModSphere s S ↔
      ∀ (μ : Fin d → ZMod p) (μ₀ : ZMod p), (S.filter (· ∈ modSphere μ μ₀)).card < s := by rfl

/-- `AvoidsModSphere s` is hereditary under subsets. -/
theorem AvoidsModSphere.subset {d p s : ℕ} {S₁ S₂ : Finset (Fin d → ZMod p)}
    (h : S₁ ⊆ S₂) (hS₂ : AvoidsModSphere s S₂) : AvoidsModSphere s S₁ :=
  fun μ μ₀ ↦ lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset_filter _ h)) (hS₂ μ μ₀)

/-- Translating $S \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ by $+ v$ preserves
`AvoidsModHyperplane k`. -/
theorem AvoidsModHyperplane.image_add_right {d p k : ℕ} {S : Finset (Fin d → ZMod p)}
    (hS : AvoidsModHyperplane k S) (v : Fin d → ZMod p) :
    AvoidsModHyperplane k (S.image (· + v)) := by
  classical
  intro a b ha
  rw [Finset.filter_image, Finset.card_image_of_injective _ (add_left_injective v)]
  have hmem : S.filter (fun x ↦ x + v ∈ modHyperplane a b) =
      S.filter (· ∈ modHyperplane a ((∑ i, a i * v i) + b)) := by
    refine Finset.filter_congr fun x _ ↦ ?_
    simp only [mem_modHyperplane_iff, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_assoc]
  rw [hmem]
  exact hS a ((∑ i, a i * v i) + b) ha

/-- Translating $S \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ by $+ v$ preserves
`AvoidsModSphere s`. -/
theorem AvoidsModSphere.image_add_right {d p s : ℕ} {S : Finset (Fin d → ZMod p)}
    (hS : AvoidsModSphere s S) (v : Fin d → ZMod p) :
    AvoidsModSphere s (S.image (· + v)) := by
  classical
  intro μ μ₀
  rw [Finset.filter_image, Finset.card_image_of_injective _ (add_left_injective v)]
  let μ' : Fin d → ZMod p := fun i ↦ 2 * v i + μ i
  let μ₀' : ZMod p := (∑ i, ((v i) ^ 2 + μ i * v i)) + μ₀
  have hmem : S.filter (fun x ↦ x + v ∈ modSphere μ μ₀) =
      S.filter (· ∈ modSphere μ' μ₀') := by
    refine Finset.filter_congr fun x _ ↦ ?_
    simp only [mem_modSphere_iff, Pi.add_apply]
    have hcalc : (∑ i, (x i + v i) ^ 2) + (∑ i, μ i * (x i + v i)) + μ₀ =
        (∑ i, (x i) ^ 2) + (∑ i, μ' i * x i) + μ₀' := by
      have hterm : (∑ i, (x i + v i) ^ 2) + (∑ i, μ i * (x i + v i)) =
          ∑ i, (((x i) ^ 2 + μ' i * x i) + ((v i) ^ 2 + μ i * v i)) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ']; ring
      rw [hterm, Finset.sum_add_distrib, Finset.sum_add_distrib]
      dsimp only [μ₀']; abel
    rw [hcalc]
  rw [hmem]
  exact hS μ' μ₀'

private lemma exists_mulVec_rat_eq_zero_of_real {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (hM : ∃ w : Fin r → ℝ, w ≠ 0 ∧ (M.map (Int.cast : ℤ → ℝ)).mulVec w = 0) :
    ∃ q : Fin r → ℚ, q ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)).mulVec q = 0 := by
  rcases hM with ⟨w, hw_ne, hMw⟩
  let M_Q : Matrix (Fin m) (Fin r) ℚ := M.map (Int.cast : ℤ → ℚ)
  by_contra! hall
  have hker : LinearMap.ker M_Q.mulVecLin = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun q hq ↦ by by_contra hq_ne; exact hall q hq_ne hq
  obtain ⟨g, hg⟩ := M_Q.mulVecLin.exists_leftInverse_of_injective hker
  let L : Matrix (Fin r) (Fin m) ℚ := LinearMap.toMatrix' g
  have hLM_Q : L * M_Q = 1 := Matrix.toLin'.injective <| by
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix', Matrix.toLin'_apply', hg]
  have hmap_M : M_Q.map (Rat.castHom ℝ) = M.map (Int.cast : ℤ → ℝ) := by ext; simp [M_Q]
  have hLM_R : L.map (Rat.castHom ℝ) * M.map (Int.cast : ℤ → ℝ) = 1 := by
    rw [← hmap_M, ← Matrix.map_mul, hLM_Q]
    ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  exact hw_ne <| calc
    w = (L.map (Rat.castHom ℝ) * M.map (Int.cast : ℤ → ℝ)).mulVec w := by
      rw [hLM_R, Matrix.one_mulVec]
    _ = (L.map (Rat.castHom ℝ)).mulVec ((M.map (Int.cast : ℤ → ℝ)).mulVec w) :=
      (Matrix.mulVec_mulVec w _ _).symm
    _ = 0 := by rw [hMw, Matrix.mulVec_zero]

private lemma exists_mulVec_int_eq_zero_of_rat {m r : ℕ} (M : Matrix (Fin m) (Fin r) ℤ)
    (hM : ∃ q : Fin r → ℚ, q ≠ 0 ∧ (M.map (Int.cast : ℤ → ℚ)).mulVec q = 0) :
    ∃ z : Fin r → ℤ, z ≠ 0 ∧ M.mulVec z = 0 := by
  rcases hM with ⟨q, hq_ne, hMq⟩
  let D : ℕ := ∏ j : Fin r, (q j).den
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ (q j).den_ne_zero
  let z : Fin r → ℤ := fun j ↦ (q j).num * ↑(∏ k ∈ Finset.univ.erase j, (q k).den)
  have hz_cast : ∀ j : Fin r, (z j : ℚ) = (D : ℚ) * q j := fun j ↦ by
    have hprod : (q j).den * (∏ k ∈ Finset.univ.erase j, (q k).den) = D :=
      Finset.mul_prod_erase Finset.univ (fun k ↦ (q k).den) (Finset.mem_univ j)
    have hq_den : q j * ((q j).den : ℚ) = ((q j).num : ℚ) :=
      (congr_arg (· * ((q j).den : ℚ)) (q j).num_div_den.symm).trans
        (div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (q j).den_ne_zero))
    calc
      (z j : ℚ) = ((q j).num : ℚ) * ((∏ k ∈ Finset.univ.erase j, (q k).den : ℕ) : ℚ) := by simp [z]
      _ = ((((q j).den * ∏ k ∈ Finset.univ.erase j, (q k).den : ℕ) : ℚ)) * q j := by
        rw [← hq_den]; push_cast; ring
      _ = (D : ℚ) * q j := by rw [hprod]
  refine ⟨z, fun hz0 ↦ hq_ne (funext fun j ↦ ?_), funext fun i ↦ Int.cast_injective (α := ℚ) ?_⟩
  · have hzj : (z j : ℚ) = 0 := by simp [congr_fun hz0 j]
    rw [hz_cast j, mul_eq_zero] at hzj
    exact hzj.resolve_left (Nat.cast_ne_zero.mpr hD_ne)
  · have hsum : ((M.mulVec z i : ℤ) : ℚ) = (D : ℚ) * ((M.map (Int.cast : ℤ → ℚ)).mulVec q i) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul, hz_cast]
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hMq_i : (M.map (Int.cast : ℤ → ℚ)).mulVec q i = 0 := congr_fun hMq i
    rw [hsum, hMq_i, mul_zero]; rfl

/-- **Integer-matrix kernel reduction modulo $p$**: if an integer matrix
$M \in \mathbb{Z}^{m \times r}$ has a nonzero kernel vector over $\mathbb{R}$, then for every prime
$p$ its reduction modulo $p$ also has a nonzero kernel vector over $\mathbb{Z}/p\mathbb{Z}$. -/
theorem exists_mulVec_zmod_eq_zero_of_real {m r p : ℕ} [Fact p.Prime]
    (M : Matrix (Fin m) (Fin r) ℤ)
    (hM : ∃ w : Fin r → ℝ, w ≠ 0 ∧ (M.map (Int.cast : ℤ → ℝ)).mulVec w = 0) :
    ∃ u : Fin r → ZMod p, u ≠ 0 ∧ (M.map (Int.cast : ℤ → ZMod p)).mulVec u = 0 := by
  obtain ⟨z₀, hz₀_ne, hMz₀⟩ :=
    exists_mulVec_int_eq_zero_of_rat M (exists_mulVec_rat_eq_zero_of_real M hM)
  suffices ∀ N : ℕ, ∀ z : Fin r → ℤ, (∑ j, (z j).natAbs) = N → z ≠ 0 → M.mulVec z = 0 →
      ∃ u : Fin r → ZMod p, u ≠ 0 ∧ (M.map (Int.cast : ℤ → ZMod p)).mulVec u = 0 from
    this (∑ j, (z₀ j).natAbs) z₀ rfl hz₀_ne hMz₀
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro z hN hz_ne hMz
    let u : Fin r → ZMod p := fun j ↦ (z j : ZMod p)
    have hMu : (M.map (Int.cast : ℤ → ZMod p)).mulVec u = 0 := funext fun i ↦ by
      have hi : ((M.mulVec z i : ℤ) : ZMod p) = 0 := by
        rw [show M.mulVec z i = 0 from congr_fun hMz i, Int.cast_zero]
      simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
        Pi.zero_apply, u] using hi
    by_cases hu : u ≠ 0
    · exact ⟨u, hu, hMu⟩
    · push Not at hu
      have hdvd : ∀ j : Fin r, (p : ℤ) ∣ z j := fun j ↦
        (ZMod.intCast_zmod_eq_zero_iff_dvd (z j) p).mp (congr_fun hu j)
      let z' : Fin r → ℤ := fun j ↦ z j / (p : ℤ)
      have hz_eq : ∀ j : Fin r, z j = (p : ℤ) * z' j := fun j ↦
        (Int.mul_ediv_cancel' (hdvd j)).symm
      have hp_prime : p.Prime := Fact.out
      have hz'_ne : z' ≠ 0 := fun hz'0 ↦ hz_ne <| funext fun j ↦ by
        rw [hz_eq j, show z' j = 0 from congr_fun hz'0 j, mul_zero]; rfl
      have hMz' : M.mulVec z' = 0 := funext fun i ↦ by
        have hi : (p : ℤ) * M.mulVec z' i = M.mulVec z i := by
          simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [hz_eq j]; ring
        rw [show M.mulVec z i = 0 from congr_fun hMz i, mul_eq_zero] at hi
        exact hi.resolve_left (Nat.cast_ne_zero.mpr hp_prime.ne_zero)
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin r, z' j₀ ≠ 0 := Function.ne_iff.mp hz'_ne
      have hsum_pos : 0 < ∑ j, (z' j).natAbs := lt_of_lt_of_le (Int.natAbs_pos.mpr hj₀)
        (Finset.single_le_sum (f := fun j ↦ (z' j).natAbs) (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ j₀))
      have hsum_eq : N = p * ∑ j, (z' j).natAbs := by
        rw [← hN, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [hz_eq j, Int.natAbs_mul, Int.natAbs_natCast]
      exact ih _ (hsum_eq ▸ lt_mul_of_one_lt_left hsum_pos hp_prime.one_lt) z' rfl hz'_ne hMz'

private def modEmbed {d p : ℕ} (v : Fin d → ℕ) : Fin d → ZMod p := fun i ↦ (v i : ZMod p)

private lemma injOn_modEmbed_piFinset {d p n : ℕ} [Fact p.Prime] (hpn : n < p) :
    Set.InjOn (@modEmbed d p)
      (Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc 1 n) : Set (Fin d → ℕ)) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  intro u hu v hv huv; funext i
  have hui : u i < p := lt_of_le_of_lt (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i)).2 hpn
  have hvi : v i < p := lt_of_le_of_lt (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hv i)).2 hpn
  have hval : ((u i : ZMod p)).val = ((v i : ZMod p)).val := congr_arg ZMod.val (congr_fun huv i)
  rwa [ZMod.val_natCast_of_lt hui, ZMod.val_natCast_of_lt hvi] at hval

private lemma exists_mod_enum_of_subset_image {d p n m : ℕ} [Fact p.Prime] (hpn : n < p)
    {S' : Finset (Fin d → ZMod p)} {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hTA : T ⊆ (((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 n).filter
      (fun u ↦ modEmbed u ∈ S')).image gridPoint))
    (hTcard : T.card = m) :
    ∃ f : Fin m → (Fin d → ℕ), Function.Injective (fun j ↦ modEmbed (p := p) (f j)) ∧
      (∀ j, gridPoint (f j) ∈ T) ∧ (∀ j, modEmbed (f j) ∈ S') := by
  classical
  let Iv := (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 n).filter (fun u ↦ modEmbed u ∈ S')
  let U : Finset (Fin d → ℕ) := Iv.filter (fun u ↦ gridPoint u ∈ T)
  have hU_img : U.image gridPoint = T := by
    ext x; simp only [Finset.mem_image, Finset.mem_filter, U]
    exact ⟨fun ⟨_, ⟨_, huT⟩, hux⟩ ↦ hux ▸ huT,
      fun hxT ↦ let ⟨u, huIv, hux⟩ := Finset.mem_image.mp (hTA hxT); ⟨u, ⟨huIv, hux ▸ hxT⟩, hux⟩⟩
  have hUcard : U.card = m := by
    rw [← Finset.card_image_of_injective U gridPoint_injective, hU_img, hTcard]
  let e : Fin m ≃ U := (U.equivFinOfCardEq hUcard).symm
  have hinj_U : Set.InjOn (@modEmbed d p) (U : Set (Fin d → ℕ)) :=
    (injOn_modEmbed_piFinset hpn).mono
      (Finset.coe_subset.mpr ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
  exact ⟨fun j ↦ (e j).1, fun _ _ hj ↦ e.injective (Subtype.ext <| hinj_U (e _).2 (e _).2 hj),
    fun j ↦ (Finset.mem_filter.mp (e j).2).2,
    fun j ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp (e j).2).1).2⟩

private lemma card_le_filter_of_inj {α : Type*} {m : ℕ}
    {S' : Finset α} {P : Set α} [DecidablePred (· ∈ P)] {g : Fin m → α}
    (hginj : Function.Injective g) (hgS : ∀ j, g j ∈ S') (hgP : ∀ j, g j ∈ P) :
    m ≤ (S'.filter (· ∈ P)).card := by
  classical
  rw [← Finset.card_fin m, ← Finset.card_image_of_injective Finset.univ hginj]
  exact Finset.card_le_card fun _ hy ↦
    let ⟨j, _, hjy⟩ := Finset.mem_image.mp hy; hjy ▸ Finset.mem_filter.mpr ⟨hgS j, hgP j⟩

private lemma avoidsCoplanar_pullback_of_mod {d p n k : ℕ} (hd : 1 ≤ d) [Fact p.Prime]
    (hpn : n < p) (hk : 1 ≤ k) {S' : Finset (Fin d → ZMod p)}
    (hplane : AvoidsModHyperplane k S') :
    AvoidsCoplanar k
      (((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 n).filter
        (fun u ↦ modEmbed u ∈ S')).image gridPoint) := by
  classical
  intro T hTA hTcard hTH
  obtain ⟨f, hfinj, hfT, hfS'⟩ := exists_mod_enum_of_subset_image hpn hTA hTcard
  obtain ⟨a, b, ha_ne, hab⟩ := (liesInHyperplane_iff_exists_linear_eq hd).mp hTH
  let M : Matrix (Fin k) (Fin (d + 1)) ℤ :=
    Matrix.of fun j ↦ Fin.cons 1 (fun i ↦ ((f j i : ℕ) : ℤ))
  let w : Fin (d + 1) → ℝ := Fin.cons b a
  have hw_ne : w ≠ 0 := fun hw0 ↦ ha_ne (funext fun i ↦ congr_fun hw0 i.succ)
  have hMw : (M.map (Int.cast : ℤ → ℝ)).mulVec w = 0 := funext fun j ↦ by
    have hj_eq := hab (gridPoint (f j)) (hfT j)
    simp only [gridPoint_apply] at hj_eq
    change (∑ m : Fin (d + 1), (M j m : ℝ) * w m) = 0; rw [Fin.sum_univ_succ]
    simp only [M, w, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Int.cast_one,
      Int.cast_natCast, one_mul]
    linarith [show ∑ i : Fin d, (f j i : ℝ) * a i = ∑ i : Fin d, a i * (f j i : ℝ) from
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
  obtain ⟨c, hc_ne, hMc⟩ := exists_mulVec_zmod_eq_zero_of_real (p := p) M ⟨w, hw_ne, hMw⟩
  let c_vec : Fin d → ZMod p := fun i ↦ c i.succ
  let c₀ : ZMod p := c 0
  have hc_eq : ∀ j : Fin k, modEmbed (f j) ∈ modHyperplane c_vec c₀ := fun j ↦ by
    have hj0 : (∑ m : Fin (d + 1), (M j m : ZMod p) * c m) = 0 := congr_fun hMc j
    rw [Fin.sum_univ_succ] at hj0
    simp only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Int.cast_one, Int.cast_natCast,
      one_mul] at hj0
    rw [mem_modHyperplane_iff,
      show ∑ i : Fin d, c_vec i * modEmbed (f j) i = ∑ i : Fin d, ((f j i : ℕ) : ZMod p) * c i.succ
        from Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, add_comm]
    exact hj0
  have hc_vec_ne : c_vec ≠ 0 := fun hc0 ↦ by
    have hj₀ := hc_eq ⟨0, hk⟩; rw [mem_modHyperplane_iff, hc0] at hj₀
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hj₀
    exact hc_ne (funext fun m ↦ Fin.cases hj₀ (fun i ↦ congr_fun hc0 i) m)
  exact not_lt_of_ge (card_le_filter_of_inj hfinj hfS' hc_eq) (hplane c_vec c₀ hc_vec_ne)

private lemma avoidsCospherical_pullback_of_mod {d p n k s : ℕ} [Fact p.Prime]
    (hpn : n < p) (hs : 1 ≤ s) (hks : k ≤ s) {S' : Finset (Fin d → ZMod p)}
    (hplane : AvoidsModHyperplane k S') (hsphere : AvoidsModSphere s S') :
    AvoidsCospherical s
      (((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 n).filter
        (fun u ↦ modEmbed u ∈ S')).image gridPoint) := by
  classical
  intro T hTA hTcard hTS
  obtain ⟨f, hfinj, hfT, hfS'⟩ := exists_mod_enum_of_subset_image hpn hTA hTcard
  have hT_ne : (T : Set (EuclideanSpace ℝ (Fin d))).Nonempty := by
    rw [Finset.coe_nonempty, ← Finset.card_pos, hTcard]; exact hs
  obtain ⟨a, b, hab⟩ := (cospherical_iff_exists_quad_eq hT_ne).mp hTS
  let M : Matrix (Fin s) (Fin (d + 1 + 1)) ℤ :=
    Matrix.of fun j ↦ Fin.cons (∑ i : Fin d, ((f j i : ℕ) : ℤ) ^ 2)
      (Fin.cons 1 (fun i ↦ ((f j i : ℕ) : ℤ)))
  let w : Fin (d + 1 + 1) → ℝ := Fin.cons 1 (Fin.cons b a)
  have hw_ne : w ≠ 0 := fun hw0 ↦ by simpa [w] using congr_fun hw0 0
  have hMw : (M.map (Int.cast : ℤ → ℝ)).mulVec w = 0 := funext fun j ↦ by
    have hj_eq := hab (gridPoint (f j)) (hfT j); simp only [gridPoint_apply] at hj_eq
    change (∑ m : Fin (d + 1 + 1), (M j m : ℝ) * w m) = 0
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [M, w, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, Int.cast_one, mul_one, one_mul]
    linarith [show ∑ i : Fin d, (f j i : ℝ) * a i = ∑ i : Fin d, a i * (f j i : ℝ) from
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _]
  obtain ⟨c, hc_ne, hMc⟩ := exists_mulVec_zmod_eq_zero_of_real (p := p) M ⟨w, hw_ne, hMw⟩
  let c_sq : ZMod p := c 0
  let c₀ : ZMod p := c (Fin.succ 0)
  let c_vec : Fin d → ZMod p := fun i ↦ c i.succ.succ
  have hc_eq : ∀ j : Fin s,
      (∑ i : Fin d, (modEmbed (f j) i) ^ 2) * c_sq +
        (c₀ + ∑ i : Fin d, modEmbed (f j) i * c_vec i) = 0 := fun j ↦ by
    have hj0 : (∑ m : Fin (d + 1 + 1), (M j m : ZMod p) * c m) = 0 := congr_fun hMc j
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hj0
    simpa only [M, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Int.cast_sum, Int.cast_pow,
      Int.cast_natCast, Int.cast_one, one_mul, c_sq, c₀, c_vec, modEmbed] using hj0
  by_cases hcsq : c_sq = 0
  · have hc_plane : ∀ j : Fin s, modEmbed (f j) ∈ modHyperplane c_vec c₀ := fun j ↦ by
      have hj := hc_eq j; rw [hcsq, mul_zero, zero_add] at hj
      rw [mem_modHyperplane_iff,
        show ∑ i : Fin d, c_vec i * modEmbed (f j) i = ∑ i : Fin d, modEmbed (f j) i * c_vec i
          from Finset.sum_congr rfl fun i _ ↦ mul_comm _ _, add_comm]
      exact hj
    have hc_vec_ne : c_vec ≠ 0 := fun hc0 ↦ by
      have hj₀ := hc_plane ⟨0, hs⟩; rw [mem_modHyperplane_iff, hc0] at hj₀
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add] at hj₀
      exact hc_ne <| funext fun m ↦
        Fin.cases hcsq (fun m' ↦ Fin.cases hj₀ (fun i ↦ congr_fun hc0 i) m') m
    exact not_lt_of_ge (hks.trans (card_le_filter_of_inj hfinj hfS' hc_plane))
      (hplane c_vec c₀ hc_vec_ne)
  · let μ : Fin d → ZMod p := fun i ↦ c_sq⁻¹ * c_vec i
    let μ₀ : ZMod p := c_sq⁻¹ * c₀
    have hc_sphere : ∀ j : Fin s, modEmbed (f j) ∈ modSphere μ μ₀ := fun j ↦ by
      have hj := congr_arg (c_sq⁻¹ * ·) (hc_eq j); simp only [mul_zero] at hj
      rw [mem_modSphere_iff]
      have h1 : c_sq⁻¹ * ((∑ i : Fin d, (modEmbed (f j) i) ^ 2) * c_sq) =
          ∑ i : Fin d, (modEmbed (f j) i) ^ 2 := by
        rw [mul_comm _ c_sq, inv_mul_cancel_left₀ hcsq]
      have h2 : ∑ i : Fin d, μ i * modEmbed (f j) i =
          c_sq⁻¹ * ∑ i : Fin d, modEmbed (f j) i * c_vec i := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ]; ring
      have hcalc : (∑ i : Fin d, (modEmbed (f j) i) ^ 2) +
          (∑ i : Fin d, μ i * modEmbed (f j) i) + μ₀ =
          c_sq⁻¹ * ((∑ i : Fin d, (modEmbed (f j) i) ^ 2) * c_sq +
            (c₀ + ∑ i : Fin d, modEmbed (f j) i * c_vec i)) := by
        rw [mul_add, mul_add, h1, ← h2]; dsimp only [μ₀]; abel
      rw [hcalc, hj]
    exact not_lt_of_ge (card_le_filter_of_inj hfinj hfS' hc_sphere) (hsphere μ μ₀)

/-- **Modular first-moment reduction bridge**: for any prime $p > n$, dimensions $d \ge 1$, and
thresholds $1 \le k \le s$, if $S \subseteq (\mathbb{Z}/p\mathbb{Z})^d$ avoids $k$ points on every
modular hyperplane and $s$ points on every modular sphere, then some translate of $S$ meets
$\{1, \dots, n\}^d$ in at least $(n / p)^d |S|$ points, yielding
$(n / p)^d |S| \le \mathrm{ex}([n]^d; k_{\mathrm{plane}}, s_{\mathrm{sphere}})$. -/
theorem le_exPlaneSphere_of_modSet {d p n k s : ℕ} (hd : 1 ≤ d) [Fact p.Prime]
    (hpn : n < p) (hk : 1 ≤ k) (hs : 1 ≤ s) (hks : k ≤ s)
    (S : Finset (Fin d → ZMod p))
    (hplane : AvoidsModHyperplane k S) (hsphere : AvoidsModSphere s S) :
    ((n : ℝ) / (p : ℝ)) ^ d * (S.card : ℝ) ≤ (exPlaneSphere d n k s : ℝ) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let I : Finset (Fin d → ℕ) := Fintype.piFinset fun _ : Fin d ↦ Finset.Icc 1 n
  let Iv : (Fin d → ZMod p) → Finset (Fin d → ℕ) :=
    fun v ↦ I.filter (fun u ↦ modEmbed u ∈ S.image (· + v))
  have hsum : ∑ v : Fin d → ZMod p, (Iv v).card = n ^ d * S.card := by
    have hcard_I : I.card = n ^ d := by rw [Fintype.card_piFinset_const, Nat.card_Icc]; simp
    have hfiber : ∀ u : Fin d → ℕ,
        (Finset.univ.filter (fun v : Fin d → ZMod p ↦ modEmbed u ∈ S.image (· + v))).card =
          S.card := fun u ↦ by
      have heq : Finset.univ.filter (fun v : Fin d → ZMod p ↦ modEmbed u ∈ S.image (· + v)) =
          S.image (fun x ↦ modEmbed u - x) := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ⟨x, hxS, hxv⟩ ↦ ⟨x, hxS, (eq_sub_iff_add_eq'.mpr hxv).symm⟩,
          fun ⟨x, hxS, hxv⟩ ↦ ⟨x, hxS, hxv ▸ add_sub_cancel _ _⟩⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ sub_right_injective h)]
    calc
      ∑ v : Fin d → ZMod p, (Iv v).card
        = ∑ v : Fin d → ZMod p, ∑ u ∈ I, if modEmbed u ∈ S.image (· + v) then 1 else 0 :=
          Finset.sum_congr rfl fun v _ ↦ Finset.card_filter _ _
      _ = ∑ u ∈ I, ∑ v : Fin d → ZMod p, if modEmbed u ∈ S.image (· + v) then 1 else 0 :=
          Finset.sum_comm
      _ = ∑ u ∈ I, S.card := Finset.sum_congr rfl fun u _ ↦ by rw [← Finset.card_filter, hfiber u]
      _ = n ^ d * S.card := by rw [Finset.sum_const, smul_eq_mul, hcard_I]
  obtain ⟨v₀, _, hv₀_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin d → ZMod p)) (fun v ↦ (Iv v).card)
      ⟨0, Finset.mem_univ 0⟩
  have hnat_bound : n ^ d * S.card ≤ p ^ d * (Iv v₀).card := calc
    n ^ d * S.card = ∑ v : Fin d → ZMod p, (Iv v).card := hsum.symm
    _ ≤ ∑ _v : Fin d → ZMod p, (Iv v₀).card := Finset.sum_le_sum fun v hv ↦ hv₀_max v hv
    _ = p ^ d * (Iv v₀).card := by simp [Finset.sum_const, smul_eq_mul, ZMod.card]
  have hA_ex : (Iv v₀).card ≤ exPlaneSphere d n k s := by
    rw [← Finset.card_image_of_injective (Iv v₀) gridPoint_injective]
    exact le_exPlaneSphere_of_subset (Finset.image_subset_image (Finset.filter_subset _ _))
      (avoidsCoplanar_pullback_of_mod hd hpn hk (hplane.image_add_right v₀))
      (avoidsCospherical_pullback_of_mod hpn hs hks
        (hplane.image_add_right v₀) (hsphere.image_add_right v₀))
  have hreal_bound :
      ((n : ℝ) ^ d) * (S.card : ℝ) ≤ ((p : ℝ) ^ d) * (exPlaneSphere d n k s : ℝ) := by
    exact_mod_cast hnat_bound.trans (Nat.mul_le_mul_left (p ^ d) hA_ex)
  have hp_pos : (0 : ℝ) < (p : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (Fact.out : p.Prime).pos) d
  rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ hp_pos]; linarith

/-- Specialization of `le_exPlaneSphere_of_modSet` to the diagonal extremal function
`exSphere d n ℓ`. -/
theorem le_exSphere_of_modSet {d p n ℓ : ℕ} (hd : 1 ≤ d) [Fact p.Prime]
    (hpn : n < p) (hℓ : 1 ≤ ℓ) (S : Finset (Fin d → ZMod p))
    (hplane : AvoidsModHyperplane ℓ S) (hsphere : AvoidsModSphere ℓ S) :
    ((n : ℝ) / (p : ℝ)) ^ d * (S.card : ℝ) ≤ (exSphere d n ℓ : ℝ) :=
  le_exPlaneSphere_of_modSet hd hpn hℓ hℓ le_rfl S hplane hsphere

end Papers.arxiv_2506_18113
