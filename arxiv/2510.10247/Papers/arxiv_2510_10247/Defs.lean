module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constant Pinteaux, Gijs M. Tuynman, "The
   rolling tangent space, a forgotten vision on parallel transport and geodesics",
   arXiv:2510.10247v2, https://arxiv.org/abs/2510.10247v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.Manifold.EmbeddedSubmanifold.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Analysis.Matrix.Normed
import PaperLib.Analysis.ODE.ParametricLinear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Basic
import Mathlib.Analysis.Calculus.TangentCone.DimOne
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Core Definitions and Rolling-Curve Uniqueness for the Rolling Tangent Space

This module formalizes the foundational geometric carriers and coordinate-ODE objects of
Constant Pinteaux and Gijs M. Tuynman, *The rolling tangent space, a forgotten vision on parallel
transport and geodesics* (`arXiv:2510.10247v2`), stated on canonical `EuclideanSpace ℝ (Fin ν)`,
`Manifold.IsEmbeddedSubmanifold`, `Manifold.submanifoldTangentSubspace`, `Submodule.starProjection`,
and `AffineSubspace` carriers under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_10247.tangentSubspace`: the tangent vector subspace
  $T_p M \subset \mathbb{R}^\nu$ of a subset $M \subset \mathbb{R}^\nu$ at $p$.
- `Papers.arxiv_2510_10247.tangentProj`: the orthogonal projection
  $\pi_t : \mathbb{R}^\nu \to T_{\gamma(t)} M$ along a curve $\gamma$.
- `Papers.arxiv_2510_10247.affineTangentSpace`: the affine tangent space
  $H_t = \gamma(t) + T_{\gamma(t)} M \subset \mathbb{R}^\nu$.
- `Papers.arxiv_2510_10247.IsRollingCurve`: the rolling tangent space trajectory conditions
  `(RTS1)` ($x(t) \in H_t$) and `(RTS2)` ($\langle x'(t), T_{\gamma(t)} M \rangle = 0$) on an
  interval $I \subset \mathbb{R}$.
- `Papers.arxiv_2510_10247.norm_sub_eq_of_isRollingCurve`,
  `Papers.arxiv_2510_10247.eqOn_of_isRollingCurve`: isometric distance preservation and
  uniqueness of rolling curves on any nondegenerate interval $I \subset \mathbb{R}$.
- `Papers.arxiv_2510_10247.IsMovingFrame`, `Papers.arxiv_2510_10247.frameMetric`,
  `Papers.arxiv_2510_10247.invFrameMetric`, `Papers.arxiv_2510_10247.frameGamma`,
  `Papers.arxiv_2510_10247.rollingMatrix`, `Papers.arxiv_2510_10247.rollingVector`,
  `Papers.arxiv_2510_10247.isRollingCurve_coord_iff`: moving frames along $\gamma$ and the
  time-dependent linear inhomogeneous ODE reduction $\lambda'(t) = B(t)\lambda(t) + b(t)$.
- `Papers.arxiv_2510_10247.IsTangentFieldAlong`, `Papers.arxiv_2510_10247.covariantDerivAlong`,
  `Papers.arxiv_2510_10247.IsCovariantParallelAlong`: tangent vector fields along $\gamma$,
  covariant derivative $\frac{Dv}{dt}(t) = \pi_t(v'(t))$, and vanishing-covariant-derivative
  parallelism.

## Source correspondence

- `RollingTanSpace260520_arXiv.tex` lines 1595–1613: `tangentSubspace`, `tangentProj`,
  `affineTangentSpace`,
  `IsRollingCurve`.
- `RollingTanSpace260520_arXiv.tex` lines 1738–1783:
  `IsTangentFieldAlong`, `covariantDerivAlong`, `IsCovariantParallelAlong`,
  `isCovariantParallelAlong_iff_derivWithin_orthogonal`.
- `RollingTanSpace260520_arXiv.tex` lines 2249–2300 (`\label{ETBetTPEstIsometrie}`, uniqueness
  part): `norm_sub_eq_of_isRollingCurve`, `eqOn_of_isRollingCurve`.
- `RollingTanSpace260520_arXiv.tex` lines 2384–2430: `IsMovingFrame`, `frameMetric`,
  `invFrameMetric`, `frameGamma`,
  `rollingMatrix`, `rollingVector`, `isRollingCurve_coord_iff`.

## Formalization Notes

- In `\label{IngredientsUtilesPourExistenceEnCoordonnees}` (`RollingTanSpace260520_arXiv.tex`,
  line 2417, `arXiv:2510.10247v2`), the coefficient matrix $B(t)$ is written as
  $B(t) \in \mathrm{GL}(n, \mathbb{R})$, whereas $B(t)$ takes values in the full matrix space
  $\mathrm{M}(n \times n, \mathbb{R})$ (for instance $B(t) = 0$ for any constant frame on
  $\mathbb{R}^n$ or for the standard parallel frame along the equator of $S^2 \subset
  \mathbb{R}^3$). `rollingMatrix` therefore has codomain `Matrix (Fin n) (Fin n) ℝ`, matching
  `\label{EquaDiffLinSOLglobalesPourGeodesiquesBasculants}` (line 2438). See
  `README.md#formalization-notes`.
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2510_10247

/-! ### Interval regularity and convexity utilities -/

/-- Every nonempty open subset of `ℝ` is nontrivial. -/
theorem nontrivial_of_isOpen_nonempty {I : Set ℝ} (hIo : IsOpen I) (hne : I.Nonempty) :
    I.Nontrivial := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hIo s hs
  refine ⟨s, hs, s + ε / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have habs : |s + ε / 2 - s| = ε / 2 := by
    rw [add_sub_cancel_left, abs_of_pos (half_pos hε)]
  linarith

/-- Every nondegenerate order-connected subset (interval) of `ℝ` has unique derivatives at all of
its points, including any boundary endpoints. -/
theorem uniqueDiffOn_of_ordConnected_nontrivial {I : Set ℝ} (hI : I.OrdConnected)
    (hIn : I.Nontrivial) : UniqueDiffOn ℝ I := by
  intro t ht
  obtain ⟨s, hs, hst⟩ := hIn.exists_ne t
  rcases lt_or_gt_of_ne hst with hlt | hgt
  · exact (uniqueDiffOn_Icc hlt t (Set.right_mem_Icc.mpr hlt.le)).mono (hI.out hs ht)
  · exact (uniqueDiffOn_Icc hgt t (Set.left_mem_Icc.mpr hgt.le)).mono (hI.out ht hs)

/-! ### Tangent subspaces, orthogonal projection, and affine tangent spaces -/

section SubmanifoldCarriers

variable {ν : ℕ}

/-- The tangent subspace $T_p M \subset \mathbb{R}^\nu$ of $M \subset \mathbb{R}^\nu$ at $p$,
defined via the canonical intrinsic tangent subspace `Manifold.submanifoldTangentSubspace`. -/
noncomputable def tangentSubspace (M : Set (EuclideanSpace ℝ (Fin ν)))
    (p : EuclideanSpace ℝ (Fin ν)) : Submodule ℝ (EuclideanSpace ℝ (Fin ν)) :=
  Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) M p

theorem tangentSubspace_def (M : Set (EuclideanSpace ℝ (Fin ν)))
    (p : EuclideanSpace ℝ (Fin ν)) :
    tangentSubspace M p =
      Manifold.submanifoldTangentSubspace 𝓘(ℝ, EuclideanSpace ℝ (Fin ν)) M p := by
  rfl

/-- On ambient Euclidean space $\mathbb{R}^\nu$, `tangentSubspace M p` coincides with the linear
span of the contingent/tangent cone `tangentConeAt ℝ M p`. -/
theorem tangentSubspace_eq_span_tangentConeAt (M : Set (EuclideanSpace ℝ (Fin ν)))
    (p : EuclideanSpace ℝ (Fin ν)) :
    tangentSubspace M p = Submodule.span ℝ (tangentConeAt ℝ M p) := by
  rw [tangentSubspace_def, Manifold.submanifoldTangentSubspace_def]
  simp

/-- If $\gamma : \mathbb{R} \to \mathbb{R}^\nu$ maps $I$ into $M$ and is differentiable within $I$
at $t$, then its velocity vector $\gamma'(t)$ belongs to $T_{\gamma(t)} M$. -/
theorem derivWithin_mem_tangentSubspace {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγM : Set.MapsTo γ I M) {t : ℝ}
    (hdiff : DifferentiableWithinAt ℝ γ I t) :
    derivWithin γ I t ∈ tangentSubspace M (γ t) := by
  by_cases hu : UniqueDiffWithinAt ℝ I t
  · rw [tangentSubspace_eq_span_tangentConeAt]
    apply Submodule.subset_span
    have hacc : AccPt t (Filter.principal I) := uniqueDiffWithinAt_iff_accPt.mp hu
    have hne : (nhdsWithin t (I \ {t})).NeBot := accPt_principal_iff_nhdsWithin.mp hacc
    have hd : Filter.Tendsto (fun s ↦ γ s - γ t) (nhdsWithin t (I \ {t})) (nhds 0) := by
      have hcont : ContinuousWithinAt γ (I \ {t}) t :=
        hdiff.continuousWithinAt.mono fun _ hs ↦ hs.1
      simpa [sub_self] using hcont.tendsto.sub_const (γ t)
    have hmem : ∀ᶠ s in nhdsWithin t (I \ {t}), γ t + (γ s - γ t) ∈ M := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      simpa only [add_sub_cancel] using hγM hs.1
    have hslope : Filter.Tendsto (fun s ↦ (s - t)⁻¹ • (γ s - γ t))
        (nhdsWithin t (I \ {t})) (nhds (derivWithin γ I t)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hdiff.hasDerivWithinAt).congr
        fun s ↦ slope_def_module γ t s
    exact mem_tangentConeAt_of_seq (nhdsWithin t (I \ {t})) (fun s ↦ (s - t)⁻¹)
      (fun s ↦ γ s - γ t) hd hmem hslope
  · rw [derivWithin_zero_of_not_uniqueDiffWithinAt hu]
    exact (tangentSubspace M (γ t)).zero_mem

/-- The orthogonal projection $\pi_t : \mathbb{R}^\nu \to \mathbb{R}^\nu$ onto the tangent subspace
$T_{\gamma(t)} M \subset \mathbb{R}^\nu$. -/
noncomputable def tangentProj (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    EuclideanSpace ℝ (Fin ν) →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
  (tangentSubspace M (γ t)).starProjection

theorem tangentProj_def (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    tangentProj M γ t = (tangentSubspace M (γ t)).starProjection := by
  rfl

@[simp]
theorem tangentProj_mem (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) (v : EuclideanSpace ℝ (Fin ν)) :
    tangentProj M γ t v ∈ tangentSubspace M (γ t) :=
  Submodule.starProjection_apply_mem (tangentSubspace M (γ t)) v

@[simp]
theorem tangentProj_eq_self_iff {M : Set (EuclideanSpace ℝ (Fin ν))}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ} {v : EuclideanSpace ℝ (Fin ν)} :
    tangentProj M γ t v = v ↔ v ∈ tangentSubspace M (γ t) := by
  rw [tangentProj_def]
  exact ⟨fun h ↦ h ▸ Submodule.starProjection_apply_mem _ v,
    Submodule.starProjection_eq_self_iff.mpr⟩

theorem tangentProj_of_mem {M : Set (EuclideanSpace ℝ (Fin ν))}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ} {v : EuclideanSpace ℝ (Fin ν)}
    (hv : v ∈ tangentSubspace M (γ t)) :
    tangentProj M γ t v = v :=
  tangentProj_eq_self_iff.mpr hv

@[simp]
theorem tangentProj_eq_zero_iff {M : Set (EuclideanSpace ℝ (Fin ν))}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ} {v : EuclideanSpace ℝ (Fin ν)} :
    tangentProj M γ t v = 0 ↔ v ∈ (tangentSubspace M (γ t))ᗮ := by
  rw [tangentProj_def, ← Submodule.ker_starProjection (tangentSubspace M (γ t))]
  rfl

theorem sub_tangentProj_mem_orthogonal (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) (v : EuclideanSpace ℝ (Fin ν)) :
    v - tangentProj M γ t v ∈ (tangentSubspace M (γ t))ᗮ := by
  rw [tangentProj_def]
  exact Submodule.sub_starProjection_mem_orthogonal v

theorem inner_tangentProj_right {M : Set (EuclideanSpace ℝ (Fin ν))}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ} {u : EuclideanSpace ℝ (Fin ν)}
    (hu : u ∈ tangentSubspace M (γ t)) (v : EuclideanSpace ℝ (Fin ν)) :
    ⟪u, tangentProj M γ t v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have horth : v - tangentProj M γ t v ∈ (tangentSubspace M (γ t))ᗮ :=
    sub_tangentProj_mem_orthogonal M γ t v
  have h0 : ⟪u, v - tangentProj M γ t v⟫_ℝ = 0 :=
    (Submodule.mem_orthogonal _ _).mp horth u hu
  rw [inner_sub_right, sub_eq_zero] at h0
  exact h0.symm

/-- The affine tangent space $H_t = \gamma(t) + T_{\gamma(t)} M \subset \mathbb{R}^\nu$ associated
to a curve $\gamma$ at parameter $t$. -/
noncomputable def affineTangentSpace (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin ν)) :=
  AffineSubspace.mk' (γ t) (tangentSubspace M (γ t))

theorem affineTangentSpace_def (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    affineTangentSpace M γ t = AffineSubspace.mk' (γ t) (tangentSubspace M (γ t)) := by
  rfl

@[simp]
theorem direction_affineTangentSpace (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    (affineTangentSpace M γ t).direction = tangentSubspace M (γ t) :=
  AffineSubspace.direction_mk' (γ t) (tangentSubspace M (γ t))

@[simp]
theorem mem_affineTangentSpace_iff {M : Set (EuclideanSpace ℝ (Fin ν))}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ} {x : EuclideanSpace ℝ (Fin ν)} :
    x ∈ affineTangentSpace M γ t ↔ x - γ t ∈ tangentSubspace M (γ t) := by
  rw [affineTangentSpace_def, AffineSubspace.mem_mk', vsub_eq_sub]

theorem self_mem_affineTangentSpace (M : Set (EuclideanSpace ℝ (Fin ν)))
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    γ t ∈ affineTangentSpace M γ t := by
  simp

theorem add_mem_affineTangentSpace {M : Set (EuclideanSpace ℝ (Fin ν))}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ} {x v : EuclideanSpace ℝ (Fin ν)}
    (hx : x ∈ affineTangentSpace M γ t) (hv : v ∈ tangentSubspace M (γ t)) :
    x + v ∈ affineTangentSpace M γ t := by
  rw [mem_affineTangentSpace_iff] at hx ⊢
  have hEq : x + v - γ t = (x - γ t) + v := by abel
  rw [hEq]
  exact (tangentSubspace M (γ t)).add_mem hx hv

theorem sub_mem_tangentSubspace_of_mem_affineTangentSpace {M : Set (EuclideanSpace ℝ (Fin ν))}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ} {x y : EuclideanSpace ℝ (Fin ν)}
    (hx : x ∈ affineTangentSpace M γ t) (hy : y ∈ affineTangentSpace M γ t) :
    x - y ∈ tangentSubspace M (γ t) := by
  rw [mem_affineTangentSpace_iff] at hx hy
  have hEq : x - y = (x - γ t) - (y - γ t) := by abel
  rw [hEq]
  exact (tangentSubspace M (γ t)).sub_mem hx hy

end SubmanifoldCarriers

/-! ### Rolling tangent space trajectories and uniqueness -/

section RollingCurves

variable {ν : ℕ}

/-- A trajectory $x : \mathbb{R} \to \mathbb{R}^\nu$ satisfies the rolling tangent space conditions
`(RTS1)` and `(RTS2)` along $\gamma$ on $I$ if $x$ is differentiable on $I$, $x(t) \in H_t$ for all
$t \in I$, and $x'(t)$ is orthogonal to $T_{\gamma(t)} M$ for all $t \in I$. -/
def IsRollingCurve (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ x : ℝ → EuclideanSpace ℝ (Fin ν)) : Prop :=
  DifferentiableOn ℝ x I ∧
    (∀ t ∈ I, x t ∈ affineTangentSpace M γ t) ∧
    ∀ t ∈ I, ∀ v ∈ tangentSubspace M (γ t), ⟪derivWithin x I t, v⟫_ℝ = 0

theorem isRollingCurve_def (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ x : ℝ → EuclideanSpace ℝ (Fin ν)) :
    IsRollingCurve M I γ x ↔
      DifferentiableOn ℝ x I ∧
        (∀ t ∈ I, x t ∈ affineTangentSpace M γ t) ∧
        ∀ t ∈ I, ∀ v ∈ tangentSubspace M (γ t), ⟪derivWithin x I t, v⟫_ℝ = 0 :=
  Iff.rfl

@[simp]
theorem isRollingCurve_iff {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    {γ x : ℝ → EuclideanSpace ℝ (Fin ν)} :
    IsRollingCurve M I γ x ↔
      DifferentiableOn ℝ x I ∧
        (∀ t ∈ I, x t ∈ affineTangentSpace M γ t) ∧
        ∀ t ∈ I, derivWithin x I t ∈ (tangentSubspace M (γ t))ᗮ := by
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [Submodule.mem_orthogonal']

/-- On an open interval $I \subset \mathbb{R}$, `IsRollingCurve` reduces to ordinary derivatives
`deriv x t`. -/
theorem isRollingCurve_iff_of_isOpen {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    (hIopen : IsOpen I) {γ x : ℝ → EuclideanSpace ℝ (Fin ν)} :
    IsRollingCurve M I γ x ↔
      (∀ t ∈ I, DifferentiableAt ℝ x t) ∧
        (∀ t ∈ I, x t ∈ affineTangentSpace M γ t) ∧
        ∀ t ∈ I, ∀ v ∈ tangentSubspace M (γ t), ⟪deriv x t, v⟫_ℝ = 0 := by
  rw [isRollingCurve_def]
  refine and_congr ?_ (and_congr_right fun _ ↦ forall₂_congr fun t ht ↦ ?_)
  · constructor
    · exact fun h t ht ↦ (h t ht).differentiableAt (hIopen.mem_nhds ht)
    · exact fun h t ht ↦ (h t ht).differentiableWithinAt
  · simp [derivWithin_of_isOpen hIopen ht]

theorem IsRollingCurve.mono {M : Set (EuclideanSpace ℝ (Fin ν))} {I J : Set ℝ}
    {γ x : ℝ → EuclideanSpace ℝ (Fin ν)} (hx : IsRollingCurve M I γ x) (hJI : J ⊆ I)
    (huJ : UniqueDiffOn ℝ J) (hrel : ∀ t ∈ J, I ∈ nhdsWithin t J) :
    IsRollingCurve M J γ x := by
  refine ⟨hx.1.mono hJI, fun t ht ↦ hx.2.1 t (hJI ht), fun t ht v hv ↦ ?_⟩
  have hdxI : HasDerivWithinAt x (derivWithin x I t) I t :=
    (hx.1 t (hJI ht)).hasDerivWithinAt
  have hdxJ : HasDerivWithinAt x (derivWithin x I t) J t :=
    hdxI.mono_of_mem_nhdsWithin (hrel t ht)
  rw [hdxJ.derivWithin (huJ t ht)]
  exact hx.2.2 t (hJI ht) v hv

/-- Any two rolling curves $x, y$ on a nondegenerate interval $I \subset \mathbb{R}$ maintain
constant Euclidean distance $\|x(t) - y(t)\| = \|x(s) - y(s)\|$ across all $s, t \in I$. -/
theorem norm_sub_eq_of_isRollingCurve {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) {γ x y : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hx : IsRollingCurve M I γ x) (hy : IsRollingCurve M I γ y)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    ‖x t - y t‖ = ‖x s - y s‖ := by
  have hu : UniqueDiffOn ℝ I := uniqueDiffOn_of_ordConnected_nontrivial hI hIn
  have hconv : Convex ℝ I := Set.OrdConnected.convex hI
  let d : ℝ → EuclideanSpace ℝ (Fin ν) := fun τ ↦ x τ - y τ
  let f : ℝ → ℝ := fun τ ↦ ‖d τ‖ ^ 2
  have hdf : ∀ τ ∈ I, HasDerivWithinAt f (0 : ℝ) I τ := by
    intro τ hτ
    have hdx : HasDerivWithinAt x (derivWithin x I τ) I τ := (hx.1 τ hτ).hasDerivWithinAt
    have hdy : HasDerivWithinAt y (derivWithin y I τ) I τ := (hy.1 τ hτ).hasDerivWithinAt
    have hdd : HasDerivWithinAt d (derivWithin x I τ - derivWithin y I τ) I τ := hdx.sub hdy
    have hsq : HasDerivWithinAt (fun r ↦ ‖d r‖ ^ 2)
        (2 * ⟪d τ, derivWithin x I τ - derivWithin y I τ⟫_ℝ) I τ := by
      have hinner : HasDerivWithinAt (fun r ↦ ⟪d r, d r⟫_ℝ)
          (⟪d τ, derivWithin x I τ - derivWithin y I τ⟫_ℝ +
            ⟪derivWithin x I τ - derivWithin y I τ, d τ⟫_ℝ) I τ :=
        hdd.inner ℝ hdd
      convert hinner using 1
      · ext r
        exact (real_inner_self_eq_norm_sq (d r)).symm
      · rw [real_inner_comm (derivWithin x I τ - derivWithin y I τ) (d τ)]
        ring
    have hd_mem : d τ ∈ tangentSubspace M (γ τ) :=
      sub_mem_tangentSubspace_of_mem_affineTangentSpace (hx.2.1 τ hτ) (hy.2.1 τ hτ)
    have horth : ⟪d τ, derivWithin x I τ - derivWithin y I τ⟫_ℝ = 0 := by
      rw [inner_sub_right, real_inner_comm _ (d τ), real_inner_comm _ (d τ),
        hx.2.2 τ hτ (d τ) hd_mem, hy.2.2 τ hτ (d τ) hd_mem, sub_zero]
    simpa [f, horth] using hsq
  have hf_diff : DifferentiableOn ℝ f I := fun τ hτ ↦ (hdf τ hτ).differentiableWithinAt
  have hf_zero : ∀ τ ∈ I, derivWithin f I τ = 0 := fun τ hτ ↦ (hdf τ hτ).derivWithin (hu τ hτ)
  have hsq_eq : f t = f s :=
    hconv.is_const_of_fderivWithin_eq_zero hf_diff
      (fun τ hτ ↦ by ext1; simp [fderivWithin_derivWithin, hf_zero τ hτ]) ht hs
  have hnn_t : 0 ≤ ‖d t‖ := norm_nonneg _
  have hnn_s : 0 ≤ ‖d s‖ := norm_nonneg _
  exact sq_eq_sq₀ hnn_t hnn_s |>.mp hsq_eq

/-- Uniqueness of rolling curves: two rolling curves on a nondegenerate interval $I \subset
\mathbb{R}$ that agree at a single point $s \in I$ coincide everywhere on $I$. -/
theorem eqOn_of_isRollingCurve {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    (hI : I.OrdConnected) (hIn : I.Nontrivial) {γ x y : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hx : IsRollingCurve M I γ x) (hy : IsRollingCurve M I γ y)
    {s : ℝ} (hs : s ∈ I) (hxy : x s = y s) :
    Set.EqOn x y I := by
  intro t ht
  have hnorm : ‖x t - y t‖ = ‖x s - y s‖ :=
    norm_sub_eq_of_isRollingCurve hI hIn hx hy hs ht
  rw [hxy, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at hnorm
  exact hnorm

end RollingCurves

/-! ### Moving frames and coordinate linear ODE ingredients -/

section MovingFrameIngredients

variable {ν n : ℕ}

/-- A family of $n$ maps $e_i : \mathbb{R} \to \mathbb{R}^\nu$ ($i \in \mathrm{Fin}\;n$) is a $C^1$
moving frame along $\gamma$ on $J$ if each $e_i$ is $C^1$ on $J$ and $\{e_1(t), \dots, e_n(t)\}$
forms an $\mathbb{R}$-basis of $T_{\gamma(t)} M$ for every $t \in J$. -/
def IsMovingFrame (M : Set (EuclideanSpace ℝ (Fin ν))) (n : ℕ) (J : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) : Prop :=
  (∀ i, ContDiffOn ℝ 1 (e i) J) ∧
    ∀ t ∈ J,
      (∀ i, e i t ∈ tangentSubspace M (γ t)) ∧
        LinearIndependent ℝ (fun i ↦ e i t) ∧
        Submodule.span ℝ (Set.range fun i ↦ e i t) = tangentSubspace M (γ t)

theorem isMovingFrame_def (M : Set (EuclideanSpace ℝ (Fin ν))) (n : ℕ) (J : Set ℝ)
    (γ : ℝ → EuclideanSpace ℝ (Fin ν)) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) :
    IsMovingFrame M n J γ e ↔
      (∀ i, ContDiffOn ℝ 1 (e i) J) ∧
        ∀ t ∈ J,
          (∀ i, e i t ∈ tangentSubspace M (γ t)) ∧
            LinearIndependent ℝ (fun i ↦ e i t) ∧
            Submodule.span ℝ (Set.range fun i ↦ e i t) = tangentSubspace M (γ t) :=
  Iff.rfl

/-- The Gram metric matrix $\mathbf{g}_{ji}(t) = \langle e_j(t), e_i(t) \rangle$ of a frame $e$
at parameter $t$. -/
noncomputable def frameMetric (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦ ⟪e j t, e i t⟫_ℝ

theorem frameMetric_def (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    frameMetric e t = Matrix.of fun j i ↦ ⟪e j t, e i t⟫_ℝ := by
  rfl

@[simp]
theorem frameMetric_apply (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) (j i : Fin n) :
    frameMetric e t j i = ⟪e j t, e i t⟫_ℝ := by
  rfl

theorem frameMetric_isSymm (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    (frameMetric e t).IsSymm := by
  ext j i
  simp [Matrix.transpose_apply, real_inner_comm]

/-- For linearly independent vectors $\{e_i(t)\}$, the Gram matrix $\mathbf{g}(t)$ is invertible. -/
theorem isUnit_frameMetric_of_linearIndependent {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ}
    (hli : LinearIndependent ℝ (fun i ↦ e i t)) :
    IsUnit (frameMetric e t) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have hzero : frameMetric e t *ᵥ (u - v) = 0 := by
    rw [Matrix.mulVec_sub, huv, sub_self]
  let w : EuclideanSpace ℝ (Fin ν) := ∑ i, (u - v) i • e i t
  have hnorm : ⟪w, w⟫_ℝ = 0 := by
    calc
      ⟪w, w⟫_ℝ = ∑ j, (u - v) j * ∑ i, ⟪e j t, e i t⟫_ℝ * (u - v) i := by
        simp only [w, sum_inner, inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_comm (e i t) (e j t)]
        ring
      _ = (u - v) ⬝ᵥ (frameMetric e t *ᵥ (u - v)) := by
        simp [dotProduct, Matrix.mulVec]
      _ = 0 := by rw [hzero, dotProduct_zero]
  have hw0 : w = 0 := inner_self_eq_zero.mp hnorm
  have huv0 : u - v = 0 := funext (Fintype.linearIndependent_iff.mp hli (u - v) hw0)
  exact sub_eq_zero.mp huv0

/-- The inverse metric matrix $\widehat{\mathbf{g}}(t) = (\mathbf{g}(t))^{-1}$. -/
noncomputable def invFrameMetric (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (frameMetric e t)⁻¹

theorem invFrameMetric_def (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    invFrameMetric e t = (frameMetric e t)⁻¹ := by
  rfl

theorem invFrameMetric_mul_frameMetric {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ}
    (hli : LinearIndependent ℝ (fun i ↦ e i t)) :
    invFrameMetric e t * frameMetric e t = 1 :=
  Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (isUnit_frameMetric_of_linearIndependent hli))

theorem frameMetric_mul_invFrameMetric {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)} {t : ℝ}
    (hli : LinearIndependent ℝ (fun i ↦ e i t)) :
    frameMetric e t * invFrameMetric e t = 1 :=
  Matrix.mul_nonsing_inv _ (Matrix.isUnit_iff_isUnit_det _ |>.mp
    (isUnit_frameMetric_of_linearIndependent hli))

/-- The frame connection coefficient matrix $\Gamma_{ij}(t) = \langle e_i(t), e_j'(t) \rangle$ on
an interval $J$. -/
noncomputable def frameGamma (J : Set ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ⟪e i t, derivWithin (e j) J t⟫_ℝ

theorem frameGamma_def (J : Set ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    frameGamma J e t = Matrix.of fun i j ↦ ⟪e i t, derivWithin (e j) J t⟫_ℝ := by
  rfl

@[simp]
theorem frameGamma_apply (J : Set ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ)
    (i j : Fin n) :
    frameGamma J e t i j = ⟪e i t, derivWithin (e j) J t⟫_ℝ := by
  rfl

/-- The homogeneous ODE matrix $B_{ik}(t) = -\sum_{j=1}^n \widehat{\mathbf{g}}_{ij}(t)
\Gamma_{jk}(t)$ associated to a moving frame $e$ on $J$. -/
noncomputable def rollingMatrix (J : Set ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  -(invFrameMetric e t * frameGamma J e t)

theorem rollingMatrix_def (J : Set ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    rollingMatrix J e t = -(invFrameMetric e t * frameGamma J e t) := by
  rfl

@[simp]
theorem rollingMatrix_apply (J : Set ℝ) (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ)
    (i k : Fin n) :
    rollingMatrix J e t i k = -∑ j, invFrameMetric e t i j * frameGamma J e t j k := by
  simp [rollingMatrix_def, Matrix.mul_apply]

/-- The inhomogeneous ODE vector $b_i(t) = -\sum_{j=1}^n \widehat{\mathbf{g}}_{ij}(t)
\langle e_j(t), \gamma'(t) \rangle$ associated to a curve $\gamma$ and moving frame $e$ on $J$. -/
noncomputable def rollingVector (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν))
    (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) : Fin n → ℝ :=
  -(invFrameMetric e t *ᵥ fun j ↦ ⟪e j t, derivWithin γ J t⟫_ℝ)

theorem rollingVector_def (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν))
    (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    rollingVector J γ e t = -(invFrameMetric e t *ᵥ fun j ↦ ⟪e j t, derivWithin γ J t⟫_ℝ) := by
  rfl

@[simp]
theorem rollingVector_apply (J : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin ν))
    (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) (i : Fin n) :
    rollingVector J γ e t i = -∑ j, invFrameMetric e t i j * ⟪e j t, derivWithin γ J t⟫_ℝ := by
  simp [rollingVector_def, Matrix.mulVec, dotProduct]

/-- Coordinate reconstruction $x(t) = \gamma(t) + \sum_{i=1}^n \lambda_i(t) e_i(t)$ in a moving
frame $e$. -/
noncomputable def frameCurve (γ : ℝ → EuclideanSpace ℝ (Fin ν))
    (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (lam : ℝ → Fin n → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin ν) :=
  γ t + ∑ i, lam t i • e i t

theorem frameCurve_def (γ : ℝ → EuclideanSpace ℝ (Fin ν))
    (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (lam : ℝ → Fin n → ℝ) :
    frameCurve γ e lam = fun t ↦ γ t + ∑ i, lam t i • e i t := by
  rfl

@[simp]
theorem frameCurve_apply (γ : ℝ → EuclideanSpace ℝ (Fin ν))
    (e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)) (lam : ℝ → Fin n → ℝ) (t : ℝ) :
    frameCurve γ e lam t = γ t + ∑ i, lam t i • e i t := by
  rfl

/-- In a $C^1$ moving frame $e$ along a differentiable curve $\gamma$ on a nondegenerate interval
$J$, $x(t) = \gamma(t) + \sum_{i=1}^n \lambda_i(t) e_i(t)$ satisfies the rolling tangent space
conditions `(RTS1)` and `(RTS2)` on $J$ if and only if $\lambda$ is differentiable on $J$ and
satisfies the linear inhomogeneous ODE $\lambda'(t) = B(t)\lambda(t) + b(t)$ on $J$. -/
theorem isRollingCurve_coord_iff {M : Set (EuclideanSpace ℝ (Fin ν))} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hγdiff : DifferentiableOn ℝ γ J) {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) {lam : ℝ → Fin n → ℝ} (hlam : DifferentiableOn ℝ lam J) :
    IsRollingCurve M J γ (frameCurve γ e lam) ↔
      ∀ t ∈ J,
        derivWithin lam J t = rollingMatrix J e t *ᵥ lam t + rollingVector J γ e t := by
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_of_ordConnected_nontrivial hJ hJn
  have he_diff : ∀ i, DifferentiableOn ℝ (e i) J :=
    fun i ↦ (he.1 i).differentiableOn one_ne_zero
  have hx_diff : DifferentiableOn ℝ (frameCurve γ e lam) J := by
    refine hγdiff.add (DifferentiableOn.fun_sum fun i _ ↦ ?_)
    exact (differentiableOn_pi.mp hlam i).smul (he_diff i)
  have hx_mem : ∀ t ∈ J, frameCurve γ e lam t ∈ affineTangentSpace M γ t := by
    intro t ht
    rw [mem_affineTangentSpace_iff, frameCurve_apply, add_sub_cancel_left]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ((he.2 t ht).1 i)
  have hderiv_x : ∀ t ∈ J,
      derivWithin (frameCurve γ e lam) J t =
        derivWithin γ J t + ∑ i, derivWithin lam J t i • e i t +
          ∑ i, lam t i • derivWithin (e i) J t := by
    intro t ht
    have hdγ : HasDerivWithinAt γ (derivWithin γ J t) J t := (hγdiff t ht).hasDerivWithinAt
    have hdlam : ∀ i, HasDerivWithinAt (fun τ ↦ lam τ i) (derivWithin lam J t i) J t := by
      intro i
      have hpi : HasDerivWithinAt lam (derivWithin lam J t) J t := (hlam t ht).hasDerivWithinAt
      exact (ContinuousLinearMap.proj i).hasFDerivAt.comp_hasDerivWithinAt t hpi
    have hde : ∀ i, HasDerivWithinAt (e i) (derivWithin (e i) J t) J t :=
      fun i ↦ (he_diff i t ht).hasDerivWithinAt
    have hdsum : HasDerivWithinAt (fun τ ↦ ∑ i, lam τ i • e i τ)
        (∑ i, (lam t i • derivWithin (e i) J t + derivWithin lam J t i • e i t)) J t :=
      HasDerivWithinAt.fun_sum fun i _ ↦ (hdlam i).smul (hde i)
    have hdx : HasDerivWithinAt (frameCurve γ e lam)
        (derivWithin γ J t +
          ∑ i, (lam t i • derivWithin (e i) J t + derivWithin lam J t i • e i t)) J t :=
      hdγ.add hdsum
    rw [hdx.derivWithin (hu t ht), Finset.sum_add_distrib]
    abel
  have hiff_orth :
      (∀ t ∈ J, ∀ v ∈ tangentSubspace M (γ t),
          ⟪derivWithin (frameCurve γ e lam) J t, v⟫_ℝ = 0) ↔
        ∀ t ∈ J,
          derivWithin lam J t = rollingMatrix J e t *ᵥ lam t + rollingVector J γ e t := by
    refine forall₂_congr fun t ht ↦ ?_
    obtain ⟨he_mem, hli, hspan⟩ := he.2 t ht
    have horth_iff :
        (∀ v ∈ tangentSubspace M (γ t), ⟪derivWithin (frameCurve γ e lam) J t, v⟫_ℝ = 0) ↔
          ∀ j : Fin n, ⟪e j t, derivWithin (frameCurve γ e lam) J t⟫_ℝ = 0 := by
      constructor
      · intro horth j
        rw [real_inner_comm]
        exact horth (e j t) (he_mem j)
      · intro hbasis v hv
        rw [← hspan] at hv
        induction hv using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨j, rfl⟩ := hw
          rw [real_inner_comm]
          exact hbasis j
        | zero => simp
        | add u w _ _ hu' hw' => rw [inner_add_right, hu', hw', add_zero]
        | smul c u _ hu' => rw [inner_smul_right, hu', mul_zero]
    rw [horth_iff]
    have hsys_iff :
        (∀ j : Fin n, ⟪e j t, derivWithin (frameCurve γ e lam) J t⟫_ℝ = 0) ↔
          frameMetric e t *ᵥ derivWithin lam J t +
            (frameGamma J e t *ᵥ lam t + fun j ↦ ⟪e j t, derivWithin γ J t⟫_ℝ) = 0 := by
      rw [funext_iff]
      refine forall_congr' fun j ↦ ?_
      rw [hderiv_x t ht]
      simp only [Pi.add_apply, Pi.zero_apply, Matrix.mulVec, dotProduct, frameMetric_apply,
        frameGamma_apply, inner_add_right, inner_sum, inner_smul_right]
      have hcomm1 : ∑ x, derivWithin lam J t x * ⟪e j t, e x t⟫_ℝ =
          ∑ x, ⟪e j t, e x t⟫_ℝ * derivWithin lam J t x :=
        Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      have hcomm2 : ∑ x, lam t x * ⟪e j t, derivWithin (e x) J t⟫_ℝ =
          ∑ x, ⟪e j t, derivWithin (e x) J t⟫_ℝ * lam t x :=
        Finset.sum_congr rfl fun x _ ↦ mul_comm _ _
      rw [hcomm1, hcomm2]
      constructor <;> intro h <;> linarith
    rw [hsys_iff]
    have hinv_mul := invFrameMetric_mul_frameMetric hli
    have hmul_inv := frameMetric_mul_invFrameMetric hli
    constructor
    · intro h
      have hmul := congrArg (invFrameMetric e t *ᵥ ·) h
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec,
        Matrix.mulVec_zero] at hmul
      rw [rollingMatrix_def, rollingVector_def, Matrix.neg_mulVec]
      ext i
      have hi := congrFun hmul i
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
      linarith
    · intro h
      rw [h, rollingMatrix_def, rollingVector_def, Matrix.mulVec_add, Matrix.neg_mulVec,
        Matrix.mulVec_neg, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        ← Matrix.mul_assoc, hmul_inv, Matrix.one_mul, Matrix.one_mulVec]
      ext j
      simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
      ring
  rw [isRollingCurve_def]
  exact ⟨fun h ↦ hiff_orth.mp h.2.2, fun h ↦ ⟨hx_diff, hx_mem, hiff_orth.mpr h⟩⟩

/-- Entrywise characterization of $C^k$ regularity for matrix-valued functions on $J$. -/
theorem contDiffOn_matrix_iff {m p : ℕ} {J : Set ℝ} {k : WithTop ℕ∞}
    {A : ℝ → Matrix (Fin m) (Fin p) ℝ} :
    ContDiffOn ℝ k A J ↔ ∀ i j, ContDiffOn ℝ k (fun t ↦ A t i j) J := by
  let L : (Fin m → Fin p → ℝ) ≃L[ℝ] Matrix (Fin m) (Fin p) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  constructor
  · intro hA i j
    have hpi : ContDiffOn ℝ k (fun t ↦ L.symm (A t)) J := L.symm.contDiff.comp_contDiffOn hA
    exact contDiffOn_pi.mp (contDiffOn_pi.mp hpi i) j
  · intro hij
    have hpi : ContDiffOn ℝ k (fun t i j ↦ A t i j) J :=
      contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hij i j
    exact L.contDiff.comp_contDiffOn hpi

/-- Entrywise characterization of continuity for matrix-valued functions on $J$. -/
theorem continuousOn_matrix_iff {m p : ℕ} {J : Set ℝ}
    {A : ℝ → Matrix (Fin m) (Fin p) ℝ} :
    ContinuousOn A J ↔ ∀ i j, ContinuousOn (fun t ↦ A t i j) J := by
  let L : (Fin m → Fin p → ℝ) ≃L[ℝ] Matrix (Fin m) (Fin p) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toContinuousLinearEquiv
  constructor
  · intro hA i j
    have hpi : ContinuousOn (fun t ↦ L.symm (A t)) J := L.symm.continuous.comp_continuousOn hA
    exact continuousOn_pi.mp (continuousOn_pi.mp hpi i) j
  · intro hij
    have hpi : ContinuousOn (fun t i j ↦ A t i j) J :=
      continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ hij i j
    exact L.continuous.comp_continuousOn hpi

/-- If each frame vector $e_i$ is $C^k$ on $J$, then the Gram matrix $\mathbf{g}(t)$ is $C^k$ on
$J$. -/
theorem contDiffOn_frameMetric {J : Set ℝ} {k : WithTop ℕ∞}
    {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)} (he : ∀ i, ContDiffOn ℝ k (e i) J) :
    ContDiffOn ℝ k (frameMetric e) J :=
  contDiffOn_matrix_iff.mpr fun j i ↦ (he j).inner ℝ (he i)

/-- For a $C^1$ moving frame $e$ on $J$, the inverse Gram matrix $\widehat{\mathbf{g}}(t)$ is $C^1$
on $J$. -/
theorem contDiffOn_invFrameMetric {M : Set (EuclideanSpace ℝ (Fin ν))} {J : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) :
    ContDiffOn ℝ 1 (invFrameMetric e) J := by
  have hcont_g : ContDiffOn ℝ 1 (frameMetric e) J := contDiffOn_frameMetric he.1
  have hmaps : Set.MapsTo (frameMetric e) J {A : Matrix (Fin n) (Fin n) ℝ | IsUnit A} :=
    fun t ht ↦ isUnit_frameMetric_of_linearIndependent (he.2 t ht).2.1
  exact Matrix.contDiffOn_inv_isUnit.comp hcont_g hmaps

/-- For a $C^1$ moving frame $e$ on a nondegenerate interval $J$, the connection matrix
$\Gamma(t)$ is continuous on $J$. -/
theorem continuousOn_frameGamma {M : Set (EuclideanSpace ℝ (Fin ν))} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)} (he : IsMovingFrame M n J γ e) :
    ContinuousOn (frameGamma J e) J := by
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_of_ordConnected_nontrivial hJ hJn
  refine continuousOn_matrix_iff.mpr fun i j ↦ ?_
  have hde : ContinuousOn (derivWithin (e j) J) J :=
    ((he.1 j).derivWithin hu (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn
  exact (he.1 i).continuousOn.inner hde

/-- For a $C^1$ moving frame $e$ on a nondegenerate interval $J$, the rolling ODE matrix $B(t)$ is
continuous on $J$. -/
theorem continuousOn_rollingMatrix {M : Set (EuclideanSpace ℝ (Fin ν))} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)} (he : IsMovingFrame M n J γ e) :
    ContinuousOn (rollingMatrix J e) J := by
  have hinv := continuousOn_matrix_iff.mp (contDiffOn_invFrameMetric he).continuousOn
  have hgam := continuousOn_matrix_iff.mp (continuousOn_frameGamma hJ hJn he)
  refine continuousOn_matrix_iff.mpr fun i k ↦ ?_
  have hsum : ContDiffOn ℝ 0
      (fun t ↦ ∑ j : Fin n, invFrameMetric e t i j * frameGamma J e t j k) J :=
    ContDiffOn.sum fun j _ ↦
      (contDiffOn_zero.mpr (hinv i j)).mul (contDiffOn_zero.mpr (hgam j k))
  exact (contDiffOn_zero.mp hsum.neg).congr fun t _ ↦ rollingMatrix_apply J e t i k

/-- For a $C^1$ curve $\gamma$ and $C^1$ moving frame $e$ on a nondegenerate interval $J$, the
inhomogeneous ODE vector $b(t)$ is continuous on $J$. -/
theorem continuousOn_rollingVector {M : Set (EuclideanSpace ℝ (Fin ν))} {J : Set ℝ}
    (hJ : J.OrdConnected) (hJn : J.Nontrivial) {γ : ℝ → EuclideanSpace ℝ (Fin ν)}
    (hγ : ContDiffOn ℝ 1 γ J) {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)}
    (he : IsMovingFrame M n J γ e) :
    ContinuousOn (rollingVector J γ e) J := by
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_of_ordConnected_nontrivial hJ hJn
  have hinv := continuousOn_matrix_iff.mp (contDiffOn_invFrameMetric he).continuousOn
  have hdγ : ContinuousOn (derivWithin γ J) J :=
    (hγ.derivWithin hu (by norm_num : (0 + 1 : WithTop ℕ∞) ≤ 1)).continuousOn
  rw [continuousOn_pi]
  intro i
  have hsum : ContDiffOn ℝ 0
      (fun t ↦ ∑ j : Fin n, invFrameMetric e t i j * ⟪e j t, derivWithin γ J t⟫_ℝ) J :=
    ContDiffOn.sum fun j _ ↦
      (contDiffOn_zero.mpr (hinv i j)).mul (contDiffOn_zero.mpr ((he.1 j).continuousOn.inner hdγ))
  exact (contDiffOn_zero.mp hsum.neg).congr fun t _ ↦ rollingVector_apply J γ e t i

/-- For a $C^2$ curve $\gamma$ and $C^1$ moving frame $e$ on a nondegenerate interval $J$, the
inhomogeneous ODE vector $b(t)$ is $C^1$ on $J$. -/
theorem contDiffOn_rollingVector_of_contDiffOn_two {M : Set (EuclideanSpace ℝ (Fin ν))}
    {J : Set ℝ} (hJ : J.OrdConnected) (hJn : J.Nontrivial)
    {γ : ℝ → EuclideanSpace ℝ (Fin ν)} (hγ : ContDiffOn ℝ 2 γ J)
    {e : Fin n → ℝ → EuclideanSpace ℝ (Fin ν)} (he : IsMovingFrame M n J γ e) :
    ContDiffOn ℝ 1 (rollingVector J γ e) J := by
  have hu : UniqueDiffOn ℝ J := uniqueDiffOn_of_ordConnected_nontrivial hJ hJn
  have hinv := contDiffOn_matrix_iff.mp (contDiffOn_invFrameMetric he)
  have hdγ : ContDiffOn ℝ 1 (derivWithin γ J) J :=
    hγ.derivWithin hu (by norm_num : (1 + 1 : WithTop ℕ∞) ≤ 2)
  rw [contDiffOn_pi]
  intro i
  have hsum : ContDiffOn ℝ 1
      (fun t ↦ ∑ j : Fin n, invFrameMetric e t i j * ⟪e j t, derivWithin γ J t⟫_ℝ) J :=
    ContDiffOn.sum fun j _ ↦ (hinv i j).mul ((he.1 j).inner ℝ hdγ)
  exact hsum.neg.congr fun t _ ↦ rollingVector_apply J γ e t i

end MovingFrameIngredients

/-! ### Tangent vector fields and covariant derivative along a curve -/

section CovariantDerivative

variable {ν : ℕ}

/-- A map $v : \mathbb{R} \to \mathbb{R}^\nu$ is a tangent vector field along $\gamma$ on $I$ if
$v(t) \in T_{\gamma(t)} M$ for all $t \in I$. -/
def IsTangentFieldAlong (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) : Prop :=
  ∀ t ∈ I, v t ∈ tangentSubspace M (γ t)

theorem isTangentFieldAlong_def (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) :
    IsTangentFieldAlong M I γ v ↔ ∀ t ∈ I, v t ∈ tangentSubspace M (γ t) :=
  Iff.rfl

@[simp]
theorem isTangentFieldAlong_iff {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    {γ v : ℝ → EuclideanSpace ℝ (Fin ν)} :
    IsTangentFieldAlong M I γ v ↔ ∀ t ∈ I, v t ∈ tangentSubspace M (γ t) :=
  Iff.rfl

/-- The covariant derivative $\frac{Dv}{dt}(t) = \pi_t(v'(t))$ of a vector field $v$ along
$\gamma$ on $I$, defined as the orthogonal projection of `derivWithin v I t` onto
$T_{\gamma(t)} M$. -/
noncomputable def covariantDerivAlong (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) : EuclideanSpace ℝ (Fin ν) :=
  tangentProj M γ t (derivWithin v I t)

theorem covariantDerivAlong_def (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    covariantDerivAlong M I γ v t = tangentProj M γ t (derivWithin v I t) := by
  rfl

@[simp]
theorem covariantDerivAlong_mem (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) (t : ℝ) :
    covariantDerivAlong M I γ v t ∈ tangentSubspace M (γ t) :=
  tangentProj_mem M γ t (derivWithin v I t)

theorem isTangentFieldAlong_covariantDerivAlong (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) :
    IsTangentFieldAlong M I γ (covariantDerivAlong M I γ v) :=
  fun t _ ↦ covariantDerivAlong_mem M I γ v t

/-- On an open interval $I$, `covariantDerivAlong` projects the ordinary derivative `deriv v t`
onto $T_{\gamma(t)} M$. -/
theorem covariantDerivAlong_of_isOpen {M : Set (EuclideanSpace ℝ (Fin ν))} {I : Set ℝ}
    (hIopen : IsOpen I) (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) {t : ℝ} (ht : t ∈ I) :
    covariantDerivAlong M I γ v t = tangentProj M γ t (deriv v t) := by
  rw [covariantDerivAlong_def, derivWithin_of_isOpen hIopen ht]

/-- A vector field $v$ along $\gamma$ on $I$ is parallel in the covariant-derivative sense if $v$
is differentiable on $I$, tangent to $M$ along $\gamma$, and satisfies $\frac{Dv}{dt}(t) = 0$ for
all $t \in I$. -/
def IsCovariantParallelAlong (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) : Prop :=
  DifferentiableOn ℝ v I ∧
    IsTangentFieldAlong M I γ v ∧
    ∀ t ∈ I, covariantDerivAlong M I γ v t = 0

theorem isCovariantParallelAlong_def (M : Set (EuclideanSpace ℝ (Fin ν))) (I : Set ℝ)
    (γ v : ℝ → EuclideanSpace ℝ (Fin ν)) :
    IsCovariantParallelAlong M I γ v ↔
      DifferentiableOn ℝ v I ∧
        IsTangentFieldAlong M I γ v ∧
        ∀ t ∈ I, covariantDerivAlong M I γ v t = 0 :=
  Iff.rfl

/-- A differentiable tangent vector field $v$ along $\gamma$ on $I$ has vanishing covariant
derivative if and only if $v'(t)$ is orthogonal to $T_{\gamma(t)} M$ at every $t \in I$ (the
rolling-tangent-space condition with $H_t$ replaced by $T_{\gamma(t)} M$). -/
theorem isCovariantParallelAlong_iff_derivWithin_orthogonal {M : Set (EuclideanSpace ℝ (Fin ν))}
    {I : Set ℝ} {γ v : ℝ → EuclideanSpace ℝ (Fin ν)} :
    IsCovariantParallelAlong M I γ v ↔
      DifferentiableOn ℝ v I ∧
        (∀ t ∈ I, v t ∈ tangentSubspace M (γ t)) ∧
        ∀ t ∈ I, ∀ w ∈ tangentSubspace M (γ t), ⟪derivWithin v I t, w⟫_ℝ = 0 := by
  rw [isCovariantParallelAlong_def, isTangentFieldAlong_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [covariantDerivAlong_def, tangentProj_eq_zero_iff, Submodule.mem_orthogonal']

end CovariantDerivative

end Papers.arxiv_2510_10247
