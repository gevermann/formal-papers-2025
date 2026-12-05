module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas J. Daras, "Conformal
   dimensionality reduction / increase", arXiv:2512.11916 (v1),
   https://arxiv.org/abs/2512.11916. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_11916.Conformality
public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthogonal
import Mathlib.Geometry.Euclidean.Inversion.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Chordal Distances, Infinitesimal Scaling Limits, and Metric/Volume Distortion

Formalization of Section 1 (Theorem 2 items 3, 7, 8, 9 and Remark 2) of Nicholas J. Daras,
*Conformal dimensionality reduction / increase* (`arXiv:2512.11916v1`):

* Exact spherical chordal distance formulas and infinitesimal local scaling limits for
  `stereoInvAmbient`, `stereoProjAmbient`, and `stereoProj`.
* Failure of distance preservation (`¬ Isometry`) for `stereoInvAmbient D` and `stereoProj D`
  when $D \ge 1$.
* Failure of local and $D$-dimensional Riemannian surface-measure equiareality for $D \ge 1$,
  comparing Euclidean Lebesgue volume on the unit ball $B(0, 1) \subset \mathbb{R}^D$ against the
  round Riemannian surface measure `TauCeti.riemannianVolume` of its stereographic image on
  $\mathcal{S}^D$.
-/

public section

noncomputable section

open Metric Set Filter MeasureTheory
open scoped ENNReal Manifold InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2512_11916

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Chordal Distances and Infinitesimal Local Scaling Limits -/

private theorem dist_equatorialEmbed_northPole (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    dist (equatorialEmbed D x) (northPole D) = Real.sqrt (‖x‖ ^ 2 + 1) := by
  have hsq : dist (equatorialEmbed D x) (northPole D) ^ 2 = ‖x‖ ^ 2 + 1 := by
    rw [dist_eq_norm, norm_sub_sq_real, norm_equatorialEmbed, norm_northPole,
      inner_equatorialEmbed_northPole]
    ring
  rw [← hsq, Real.sqrt_sq dist_nonneg]

/-- Exact spherical chordal distance between `stereoInvAmbient D x` and
`stereoInvAmbient D y`. -/
theorem dist_stereoInvAmbient_eq (D : ℕ) (x y : EuclideanSpace ℝ (Fin D)) :
    dist (stereoInvAmbient D x) (stereoInvAmbient D y) =
      2 * dist x y / (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖y‖ ^ 2 + 1)) := by
  rw [stereoInvAmbient_eq_inversion D x, stereoInvAmbient_eq_inversion D y,
    EuclideanGeometry.dist_inversion_inversion
      (equatorialEmbed_ne_northPole D x) (equatorialEmbed_ne_northPole D y) (Real.sqrt 2),
    Real.sq_sqrt zero_le_two, (equatorialEmbed D).dist_map x y,
    dist_equatorialEmbed_northPole D x, dist_equatorialEmbed_northPole D y]
  ring

/-- Infinitesimal local scaling limit of `stereoInvAmbient D` at $u \in \mathbb{R}^D$: the ratio
of chordal distance to Euclidean distance converges to $2 / (\|u\|^2 + 1)$ as $x \to u$. -/
theorem tendsto_norm_sub_stereoInvAmbient_div (D : ℕ) (u : EuclideanSpace ℝ (Fin D)) :
    Filter.Tendsto
      (fun x : EuclideanSpace ℝ (Fin D) ↦
        ‖stereoInvAmbient D x - stereoInvAmbient D u‖ / ‖x - u‖)
      (𝓝[≠] u) (𝓝 (2 / (‖u‖ ^ 2 + 1))) := by
  have hlim :
      Filter.Tendsto
        (fun x : EuclideanSpace ℝ (Fin D) ↦
          2 / (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖u‖ ^ 2 + 1)))
        (𝓝[≠] u) (𝓝 (2 / (‖u‖ ^ 2 + 1))) := by
    have hne0 : Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u‖ ^ 2 + 1) ≠ 0 := by positivity
    have hcont : ContinuousAt
        (fun x : EuclideanSpace ℝ (Fin D) ↦
          2 / (Real.sqrt (‖x‖ ^ 2 + 1) * Real.sqrt (‖u‖ ^ 2 + 1))) u :=
      continuousAt_const.div
        (((continuous_norm.continuousAt.pow 2).add continuousAt_const).sqrt.mul continuousAt_const)
        hne0
    have hval :
        2 / (Real.sqrt (‖u‖ ^ 2 + 1) * Real.sqrt (‖u‖ ^ 2 + 1)) = 2 / (‖u‖ ^ 2 + 1) := by
      rw [Real.mul_self_sqrt (by positivity)]
    simpa [hval] using hcont.continuousWithinAt.tendsto
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun x hx ↦ ?_)
  have hne : dist x u ≠ 0 := dist_ne_zero.mpr hx
  have hs1 : Real.sqrt (‖x‖ ^ 2 + 1) ≠ 0 := by positivity
  have hs2 : Real.sqrt (‖u‖ ^ 2 + 1) ≠ 0 := by positivity
  dsimp only
  rw [← dist_eq_norm, ← dist_eq_norm, dist_stereoInvAmbient_eq D x u]
  field_simp

/-- Exact Euclidean distance between `stereoProj D χ` and `stereoProj D η` in terms of the
ambient chordal distance and last coordinates of $\chi,
  \eta \in \mathcal{S}^D \setminus \{\mathsf{N}\}$. -/
theorem dist_stereoProj_eq (D : ℕ) (χ η : PuncturedSphere D) :
    dist (stereoProj D χ) (stereoProj D η) =
      dist (χ : EuclideanSpace ℝ (Fin (D + 1))) η /
        (Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) *
          Real.sqrt (1 - (η : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))) := by
  have hχ_pos : 0 < 1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) :=
    one_sub_last_pos D χ.1.2 χ.2
  have hη_pos : 0 < 1 - (η : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) :=
    one_sub_last_pos D η.1.2 η.2
  have hχ_eq : (χ : EuclideanSpace ℝ (Fin (D + 1))) = stereoInvAmbient D (stereoProj D χ) := by
    rw [← coe_stereoInv, stereoInv_stereoProj]
  have hη_eq : (η : EuclideanSpace ℝ (Fin (D + 1))) = stereoInvAmbient D (stereoProj D η) := by
    rw [← coe_stereoInv, stereoInv_stereoProj]
  have hnorm_χ :
      ‖stereoProj D χ‖ ^ 2 + 1 = 2 / (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) := by
    have hcf := conformalFactorInv_stereoProj D χ
    rw [conformalFactorInv_def] at hcf
    have hpos : 0 < ‖stereoProj D χ‖ ^ 2 + 1 := by positivity
    field_simp at hcf ⊢
    linarith
  have hnorm_η :
      ‖stereoProj D η‖ ^ 2 + 1 = 2 / (1 - (η : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) := by
    have hcf := conformalFactorInv_stereoProj D η
    rw [conformalFactorInv_def] at hcf
    have hpos : 0 < ‖stereoProj D η‖ ^ 2 + 1 := by positivity
    field_simp at hcf ⊢
    linarith
  have hsqrt_χ :
      Real.sqrt (‖stereoProj D χ‖ ^ 2 + 1) =
        Real.sqrt 2 / Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) := by
    rw [hnorm_χ, Real.sqrt_div zero_le_two]
  have hsqrt_η :
      Real.sqrt (‖stereoProj D η‖ ^ 2 + 1) =
        Real.sqrt 2 / Real.sqrt (1 - (η : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) := by
    rw [hnorm_η, Real.sqrt_div zero_le_two]
  have hdist :
      dist (χ : EuclideanSpace ℝ (Fin (D + 1))) η =
        dist (stereoProj D χ) (stereoProj D η) *
          (Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) *
            Real.sqrt (1 - (η : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))) := by
    conv_lhs => rw [hχ_eq, hη_eq, dist_stereoInvAmbient_eq]
    rw [hsqrt_χ, hsqrt_η]
    have hsχ : Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) ≠ 0 :=
      (Real.sqrt_pos.mpr hχ_pos).ne'
    have hsη : Real.sqrt (1 - (η : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) ≠ 0 :=
      (Real.sqrt_pos.mpr hη_pos).ne'
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  have hden_ne :
      Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) *
        Real.sqrt (1 - (η : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) ≠ 0 :=
    mul_ne_zero (Real.sqrt_pos.mpr hχ_pos).ne' (Real.sqrt_pos.mpr hη_pos).ne'
  rw [hdist, mul_div_cancel_right₀ _ hden_ne]

/-- Infinitesimal local scaling limit of `stereoProjAmbient D` along the unit hypersphere
$\mathcal{S}^D$ at $\chi \in \mathcal{S}^D \setminus \{\mathsf{N}\}$: the distance ratio
converges to $(1 - \chi_{D+1})^{-1}$. -/
theorem tendsto_norm_sub_stereoProjAmbient_div (D : ℕ) (χ : PuncturedSphere D) :
    Filter.Tendsto
      (fun η : EuclideanSpace ℝ (Fin (D + 1)) ↦
        ‖stereoProjAmbient D η - stereoProjAmbient D χ‖ / ‖η - χ‖)
      (𝓝[Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 \
        {(χ : EuclideanSpace ℝ (Fin (D + 1)))}] χ)
      (𝓝 (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹) := by
  have hχ_pos : 0 < 1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D) :=
    one_sub_last_pos D χ.1.2 χ.2
  have hlim :
      Filter.Tendsto
        (fun η : EuclideanSpace ℝ (Fin (D + 1)) ↦
          (Real.sqrt (1 - η (Fin.last D)) *
            Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)))⁻¹)
        (𝓝[Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 \
          {(χ : EuclideanSpace ℝ (Fin (D + 1)))}] χ)
        (𝓝 (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹) := by
    have hcont : ContinuousAt
        (fun η : EuclideanSpace ℝ (Fin (D + 1)) ↦
          (Real.sqrt (1 - η (Fin.last D)) *
            Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)))⁻¹)
        (χ : EuclideanSpace ℝ (Fin (D + 1))) := by
      have hcoord : ContinuousAt (fun η : EuclideanSpace ℝ (Fin (D + 1)) ↦ η (Fin.last D))
          (χ : EuclideanSpace ℝ (Fin (D + 1))) :=
        (PiLp.continuous_apply 2 (fun _ : Fin (D + 1) ↦ ℝ) (Fin.last D)).continuousAt
      have hne0 :
          Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) *
            Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) ≠ 0 :=
        mul_ne_zero (Real.sqrt_pos.mpr hχ_pos).ne' (Real.sqrt_pos.mpr hχ_pos).ne'
      exact ((ContinuousAt.sqrt (continuousAt_const.sub hcoord)).mul continuousAt_const).inv₀ hne0
    have hval :
        (Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) *
          Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)))⁻¹ =
          (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹ := by
      rw [Real.mul_self_sqrt hχ_pos.le]
    simpa [hval] using hcont.continuousWithinAt.tendsto
  refine hlim.congr' ?_
  have hneN : ∀ᶠ η in 𝓝 (χ : EuclideanSpace ℝ (Fin (D + 1))), η ≠ northPole D :=
    isOpen_compl_singleton.mem_nhds χ.2
  filter_upwards [nhdsWithin_le_nhds hneN, self_mem_nhdsWithin] with η hηN hηmem
  rcases hηmem with ⟨hη_sph, hη_ne⟩
  have hη_ne' : η ≠ (χ : EuclideanSpace ℝ (Fin (D + 1))) := hη_ne
  let η' : PuncturedSphere D := ⟨⟨η, hη_sph⟩, hηN⟩
  have hdist_ne : dist (η' : EuclideanSpace ℝ (Fin (D + 1))) χ ≠ 0 := dist_ne_zero.mpr hη_ne'
  change (Real.sqrt (1 - (η' : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) *
      Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)))⁻¹ =
    ‖stereoProj D η' - stereoProj D χ‖ / ‖(η' : EuclideanSpace ℝ (Fin (D + 1))) - χ‖
  have hs1 : Real.sqrt (1 - (η' : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_last_pos D η'.1.2 η'.2)).ne'
  have hs2 : Real.sqrt (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D)) ≠ 0 :=
    (Real.sqrt_pos.mpr hχ_pos).ne'
  rw [← dist_eq_norm, ← dist_eq_norm, dist_stereoProj_eq D η' χ]
  field_simp

/-- Infinitesimal local scaling limit of `stereoProj D` at $\chi \in \mathcal{S}^D \setminus
\{\mathsf{N}\}$: the ratio of Euclidean distance to chordal distance converges to
$(1 - \chi_{D+1})^{-1}$. -/
theorem tendsto_norm_sub_stereoProj_div (D : ℕ) (χ : PuncturedSphere D) :
    Filter.Tendsto
      (fun η : PuncturedSphere D ↦
        ‖stereoProj D η - stereoProj D χ‖ /
          ‖(η : EuclideanSpace ℝ (Fin (D + 1))) - χ‖)
      (𝓝[≠] χ)
      (𝓝 (1 - (χ : EuclideanSpace ℝ (Fin (D + 1))) (Fin.last D))⁻¹) := by
  have hmap :
      Filter.Tendsto (fun η : PuncturedSphere D ↦ (η : EuclideanSpace ℝ (Fin (D + 1))))
        (𝓝[≠] χ)
        (𝓝[Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 \
          {(χ : EuclideanSpace ℝ (Fin (D + 1)))}] χ) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · exact ((continuous_subtype_val.comp continuous_subtype_val).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with η hη
      refine ⟨η.1.2, fun h ↦ hη (puncturedSphere_ext h)⟩
  exact (tendsto_norm_sub_stereoProjAmbient_div D χ).comp hmap

/-! ### Failure of Distance and Local Volume Preservation (Remark 2) -/

/-- Inverse stereographic projection `stereoInvAmbient D` is not an isometry for $D \ge 1$. -/
theorem not_isometry_stereoInvAmbient {D : ℕ} (hD : 1 ≤ D) :
    ¬ Isometry (stereoInvAmbient D) := by
  intro hiso
  let i₀ : Fin D := ⟨0, hD⟩
  let x : EuclideanSpace ℝ (Fin D) := (3 : ℝ) • EuclideanSpace.single i₀ 1
  have hdist_x0 : dist x 0 = 3 := by
    rw [dist_zero_right, norm_smul, PiLp.norm_single]
    norm_num
  have hdist_le : dist (stereoInvAmbient D x) (stereoInvAmbient D 0) ≤ 2 := by
    calc
      dist (stereoInvAmbient D x) (stereoInvAmbient D 0)
          ≤ ‖stereoInvAmbient D x‖ + ‖stereoInvAmbient D 0‖ := dist_le_norm_add_norm _ _
      _ = 1 + 1 := by
        rw [mem_sphere_zero_iff_norm.mp (stereoInvAmbient_mem_sphere D x),
          mem_sphere_zero_iff_norm.mp (stereoInvAmbient_mem_sphere D 0)]
      _ = 2 := by norm_num
  rw [hiso.dist_eq x 0, hdist_x0] at hdist_le
  norm_num at hdist_le

/-- Generalized stereographic projection `stereoProj D` is not an isometry for $D \ge 1$. -/
theorem not_isometry_stereoProj {D : ℕ} (hD : 1 ≤ D) :
    ¬ Isometry (stereoProj D) := by
  intro hiso
  apply not_isometry_stereoInvAmbient hD
  rw [isometry_iff_dist_eq]
  intro x y
  calc
    dist (stereoInvAmbient D x) (stereoInvAmbient D y)
        = dist (stereoInv D x) (stereoInv D y) := rfl
    _ = dist (stereoProj D (stereoInv D x)) (stereoProj D (stereoInv D y)) :=
      (hiso.dist_eq (stereoInv D x) (stereoInv D y)).symm
    _ = dist x y := by rw [stereoProj_stereoInv, stereoProj_stereoInv]

/-- At the origin $0 \in \mathbb{R}^D$, the Fréchet derivative of `stereoInvAmbient D` scales
every vector's norm by $2$. -/
theorem norm_fderiv_stereoInvAmbient_zero (D : ℕ) (v : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (stereoInvAmbient D) 0 v‖ = 2 * ‖v‖ := by
  rw [norm_fderiv_stereoInvAmbient D 0 v]
  norm_num

/-- At the origin $0 \in \mathbb{R}^D$, the Fréchet derivative of `stereoInvAmbient D` maps unit
vectors to vectors of norm $2$. -/
theorem norm_fderiv_stereoInvAmbient_zero_unit (D : ℕ) {e : EuclideanSpace ℝ (Fin D)}
    (he : ‖e‖ = 1) :
    ‖fderiv ℝ (stereoInvAmbient D) 0 e‖ = 2 := by
  rw [norm_fderiv_stereoInvAmbient_zero D e, he, mul_one]

/-- `stereoInvAmbient D` is not equiareal for $D \ge 1$: its local $D$-dimensional volume
dilation factor at the origin along any unit vector $e$ is $2^D \ne 1$. -/
theorem not_equiareal_stereoInvAmbient {D : ℕ} (hD : 1 ≤ D) {e : EuclideanSpace ℝ (Fin D)}
    (he : ‖e‖ = 1) :
    ‖fderiv ℝ (stereoInvAmbient D) 0 e‖ ^ D ≠ 1 := by
  rw [norm_fderiv_stereoInvAmbient_zero_unit D he]
  exact (one_lt_pow₀ (by norm_num) (by omega)).ne'

/-- For $D \ge 1$, there exists a unit vector $e \in \mathbb{R}^D$ whose image under
`fderiv ℝ (stereoInvAmbient D) 0` has $D$-th power norm different from $1$. -/
theorem exists_unit_norm_fderiv_stereoInvAmbient_pow_ne_one {D : ℕ} (hD : 1 ≤ D) :
    ∃ e : EuclideanSpace ℝ (Fin D),
      ‖e‖ = 1 ∧ ‖fderiv ℝ (stereoInvAmbient D) 0 e‖ ^ D ≠ 1 := by
  let e : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  exact ⟨e, he, not_equiareal_stereoInvAmbient hD he⟩

/-- `stereoProjAmbient D` is not equiareal for $D \ge 1$: at the South Pole $-\mathsf{N}$, its
differential scales unit tangent vectors by $1 / 2$, giving $(1 / 2)^D \ne 1$. -/
theorem not_equiareal_stereoProj {D : ℕ} (hD : 1 ≤ D) :
    ∃ V : EuclideanSpace ℝ (Fin (D + 1)),
      ‖V‖ = 1 ∧ ⟪-northPole D, V⟫_ℝ = 0 ∧
        ‖fderiv ℝ (stereoProjAmbient D) (-northPole D) V‖ ^ D ≠ 1 := by
  let e : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single ⟨0, hD⟩ 1
  let V : EuclideanSpace ℝ (Fin (D + 1)) := equatorialEmbed D e
  have hV_norm : ‖V‖ = 1 := by
    rw [norm_equatorialEmbed]
    simp [e]
  have hV_orth : ⟪-northPole D, V⟫_ℝ = 0 := by
    rw [inner_neg_left, inner_northPole_equatorialEmbed, neg_zero]
  have hS_sph : -northPole D ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_neg, norm_northPole]
  have hS_ne : -northPole D ≠ northPole D := by
    intro h
    have hlast := congrArg (fun v ↦ v (Fin.last D)) h
    simp at hlast
    norm_num at hlast
  have hV_fderiv_norm : ‖fderiv ℝ (stereoProjAmbient D) (-northPole D) V‖ = 1 / 2 := by
    have hinner := inner_fderiv_stereoProjAmbient D hS_sph hS_ne hV_orth hV_orth
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hV_norm] at hinner
    have hlast : (-northPole D) (Fin.last D) = -1 := by simp
    rw [hlast] at hinner
    have hsq : ‖fderiv ℝ (stereoProjAmbient D) (-northPole D) V‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
      linarith
    exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hsq
  refine ⟨V, hV_norm, hV_orth, ?_⟩
  rw [hV_fderiv_norm]
  exact (pow_lt_one₀ (by norm_num) (by norm_num) (by omega)).ne

/-! ### Failure of $D$-Dimensional Riemannian Surface-Measure Equiareality -/

private def northPoleSphere (D : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1 :=
  ⟨northPole D, northPole_mem_sphere D⟩

private def equatorialOrthoEmbed (D : ℕ) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ]
      (ℝ ∙ ((northPoleSphere D : Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1) :
        EuclideanSpace ℝ (Fin (D + 1))))ᗮ where
  toLinearMap := (equatorialEmbed D).toLinearMap.codRestrict _ fun x ↦
    Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
      (inner_equatorialEmbed_northPole D x)
  norm_map' x := (equatorialEmbed D).norm_map x

private def equatorialStereoLinearIso (D : ℕ) :
    EuclideanSpace ℝ (Fin D) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) D
    (ne_zero_of_mem_unit_sphere (northPoleSphere D))).repr.toLinearIsometry.comp
    (equatorialOrthoEmbed D)

private theorem equatorialStereoInv_equatorialStereoLinearIso (D : ℕ)
    (x : EuclideanSpace ℝ (Fin D)) :
    TauCeti.equatorialStereoInv D (northPoleSphere D) (equatorialStereoLinearIso D x) =
      (stereoInv D x).1 := by
  set z₀ := northPoleSphere D
  set U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) D
    (ne_zero_of_mem_unit_sphere z₀)).repr
  have hst_coe :
      ((stereographic (norm_eq_of_mem_sphere z₀) (stereoInv D x).1 :
          (ℝ ∙ (z₀ : EuclideanSpace ℝ (Fin (D + 1))))ᗮ) :
        EuclideanSpace ℝ (Fin (D + 1))) =
        (((2 : ℝ) • equatorialOrthoEmbed D x :
          (ℝ ∙ (z₀ : EuclideanSpace ℝ (Fin (D + 1))))ᗮ) :
          EuclideanSpace ℝ (Fin (D + 1))) := by
    change ((stereographic (norm_northPole D) (stereoInv D x).1 :
        (ℝ ∙ northPole D)ᗮ) :
      EuclideanSpace ℝ (Fin (D + 1))) = (2 : ℝ) • equatorialEmbed D x
    rw [stereographic_northPole_eq, stereoProj_stereoInv]
  have hst :
      stereographic (norm_eq_of_mem_sphere z₀) (stereoInv D x).1 =
        (2 : ℝ) • equatorialOrthoEmbed D x :=
    Subtype.coe_injective hst_coe
  have heq_stereo :
      TauCeti.equatorialStereo D z₀ (stereoInv D x).1 = equatorialStereoLinearIso D x := by
    rw [TauCeti.equatorialStereo_def]
    change (1 / 2 : ℝ) • U (stereographic (norm_eq_of_mem_sphere z₀) (stereoInv D x).1) =
      U (equatorialOrthoEmbed D x)
    rw [hst, map_smul, smul_smul]
    norm_num
  have hne : (stereoInv D x).1 ≠ z₀ := fun h ↦ (stereoInv D x).2 (congrArg Subtype.val h)
  rw [← heq_stereo, TauCeti.equatorialStereoInv_equatorialStereo D hne]

private def equatorialStereoEquiv (D : ℕ) :
    EuclideanSpace ℝ (Fin D) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin D) where
  toLinearMap := (equatorialStereoLinearIso D).toLinearMap
  invFun y := stereoProj D ⟨TauCeti.equatorialStereoInv D (northPoleSphere D) y,
    fun h ↦ TauCeti.equatorialStereoInv_ne D (northPoleSphere D) y (Subtype.ext h)⟩
  left_inv x := by
    have hsub :
        (⟨TauCeti.equatorialStereoInv D (northPoleSphere D) (equatorialStereoLinearIso D x),
            fun h ↦ TauCeti.equatorialStereoInv_ne D (northPoleSphere D)
              (equatorialStereoLinearIso D x) (Subtype.ext h)⟩ : PuncturedSphere D) =
          stereoInv D x :=
      puncturedSphere_ext (congrArg Subtype.val
        (equatorialStereoInv_equatorialStereoLinearIso D x))
    exact (congrArg (stereoProj D) hsub).trans (stereoProj_stereoInv D x)
  right_inv y := by
    dsimp only
    let χ : PuncturedSphere D :=
      ⟨TauCeti.equatorialStereoInv D (northPoleSphere D) y,
        fun h ↦ TauCeti.equatorialStereoInv_ne D (northPoleSphere D) y (Subtype.ext h)⟩
    have h1 := equatorialStereoInv_equatorialStereoLinearIso D (stereoProj D χ)
    have h2 : (stereoInv D (stereoProj D χ)).1 =
        TauCeti.equatorialStereoInv D (northPoleSphere D) y :=
      congrArg Subtype.val (stereoInv_stereoProj D χ)
    exact TauCeti.equatorialStereoInv_injective D (northPoleSphere D) (h1.trans h2)
  norm_map' := (equatorialStereoLinearIso D).norm_map

private theorem coe_stereoInv_eq_equatorialStereoInv (D : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    (stereoInv D x).1 =
      TauCeti.equatorialStereoInv D (northPoleSphere D) (equatorialStereoEquiv D x) :=
  (equatorialStereoInv_equatorialStereoLinearIso D x).symm

/-- For $D \ge 1$, the $D$-dimensional round Riemannian surface measure of the image of the unit
ball $B(0, 1) \subset \mathbb{R}^D$ under inverse stereographic projection equals the integral of
the conformal Jacobian $(2 / (1 + \|y\|^2))^D$ over $B(0, 1)$. -/
theorem riemannianVolume_stereoInv_ball_eq {D : ℕ} (hD : 1 ≤ D) :
    TauCeti.riemannianVolume (𝓡 D) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
        ((fun x ↦ (stereoInv D x).1) '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) =
      ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1,
        ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ D) ∂MeasureTheory.volume := by
  let z₀ := northPoleSphere D
  let Φ := equatorialStereoEquiv D
  have hfun :
      (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) =
        TauCeti.equatorialStereoInv D z₀ ∘ Φ :=
    funext (coe_stereoInv_eq_equatorialStereoInv D)
  have himage_ball :
      Φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 =
        Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    ext y
    simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rwa [Φ.norm_map]
    · intro hy
      exact ⟨Φ.symm y, by rwa [Φ.symm.norm_map], Φ.apply_symm_apply y⟩
  have himage :
      (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) ''
          Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 =
        TauCeti.equatorialStereoInv D z₀ '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    rw [hfun, Set.image_comp, himage_ball]
  rw [himage, ← TauCeti.map_withDensity_equatorialStereoInv D hD z₀]
  have hemb := TauCeti.measurableEmbedding_equatorialStereoInv D z₀
  have hS :
      MeasurableSet
        (TauCeti.equatorialStereoInv D z₀ '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) :=
    hemb.measurableSet_image.mpr measurableSet_ball
  rw [Measure.map_apply hemb.measurable hS,
    Set.preimage_image_eq _ (TauCeti.equatorialStereoInv_injective D z₀),
    withDensity_apply _ measurableSet_ball]

/-- For $D \ge 1$, the Euclidean Lebesgue volume of the unit ball $B(0, 1) \subset \mathbb{R}^D$
is strictly less than the $D$-dimensional round Riemannian surface measure of its image on
$\mathcal{S}^D$ under inverse stereographic projection. -/
theorem volume_ball_lt_riemannianVolume_stereoInv_ball {D : ℕ} (hD : 1 ≤ D) :
    MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) <
      TauCeti.riemannianVolume (𝓡 D) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
        ((fun x ↦ (stereoInv D x).1) '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) := by
  rw [riemannianVolume_stereoInv_ball_eq hD]
  let B₁ : Set (EuclideanSpace ℝ (Fin D)) := Metric.ball 0 1
  let B₂ : Set (EuclideanSpace ℝ (Fin D)) := Metric.ball 0 (1 / 2)
  let w : EuclideanSpace ℝ (Fin D) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal ((2 / (1 + ‖y‖ ^ 2)) ^ D)
  let c : ℝ≥0∞ := ENNReal.ofReal ((8 / 5 : ℝ) ^ D)
  let ν : Measure (EuclideanSpace ℝ (Fin D)) := MeasureTheory.volume.restrict B₁
  have hw_ge_one : ∀ y ∈ B₁, (1 : ℝ≥0∞) ≤ w y := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hden_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hden_lt : 1 + ‖y‖ ^ 2 < 2 := by nlinarith [norm_nonneg y]
    have hbase : 1 ≤ 2 / (1 + ‖y‖ ^ 2) := (one_le_div hden_pos).mpr hden_lt.le
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hbase)
  have hw_ge_c : ∀ y ∈ B₂, c ≤ w y := by
    intro y hy
    rw [Metric.mem_ball, dist_zero_right] at hy
    have hden_pos : 0 < 1 + ‖y‖ ^ 2 := by positivity
    have hden_lt : 1 + ‖y‖ ^ 2 < 5 / 4 := by nlinarith [norm_nonneg y]
    have hbase : (8 / 5 : ℝ) ≤ 2 / (1 + ‖y‖ ^ 2) :=
      (div_le_div_iff₀ (by norm_num) hden_pos).mpr (by linarith)
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by norm_num) hbase D)
  have hB₂_sub : B₂ ⊆ B₁ := Metric.ball_subset_ball (by norm_num)
  have hν_B₂ : ν B₂ = MeasureTheory.volume B₂ := by
    rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.mpr hB₂_sub]
  have hν_univ : ν Set.univ = MeasureTheory.volume B₁ := Measure.restrict_apply_univ B₁
  have hsplit_vol : MeasureTheory.volume B₁ = MeasureTheory.volume B₂ + ν B₂ᶜ := by
    rw [← hν_univ, ← hν_B₂, ← measure_add_measure_compl measurableSet_ball]
  have hsplit_int :
      ∫⁻ y in B₁, w y ∂MeasureTheory.volume =
        ∫⁻ y in B₂, w y ∂ν + ∫⁻ y in B₂ᶜ, w y ∂ν :=
    (lintegral_add_compl w measurableSet_ball).symm
  have hint_B₂ : c * MeasureTheory.volume B₂ ≤ ∫⁻ y in B₂, w y ∂ν := by
    have hae : ∀ᵐ y ∂(ν.restrict B₂), c ≤ w y := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
      exact hw_ge_c y hy
    calc
      c * MeasureTheory.volume B₂ = c * (ν.restrict B₂) Set.univ := by
        rw [Measure.restrict_apply_univ, hν_B₂]
      _ = ∫⁻ _ in B₂, c ∂ν := (lintegral_const c).symm
      _ ≤ ∫⁻ y in B₂, w y ∂ν := lintegral_mono_ae hae
  have hint_compl : ν B₂ᶜ ≤ ∫⁻ y in B₂ᶜ, w y ∂ν := by
    have hae : ∀ᵐ y ∂(ν.restrict B₂ᶜ), (1 : ℝ≥0∞) ≤ w y := by
      rw [Measure.restrict_restrict measurableSet_ball.compl]
      filter_upwards [ae_restrict_mem (measurableSet_ball.compl.inter measurableSet_ball)] with
        y hy
      exact hw_ge_one y hy.2
    calc
      ν B₂ᶜ = (1 : ℝ≥0∞) * (ν.restrict B₂ᶜ) Set.univ := by
        rw [one_mul, Measure.restrict_apply_univ]
      _ = ∫⁻ _ in B₂ᶜ, (1 : ℝ≥0∞) ∂ν := (lintegral_const 1).symm
      _ ≤ ∫⁻ y in B₂ᶜ, w y ∂ν := lintegral_mono_ae hae
  have hc_gt : (1 : ℝ≥0∞) < c := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      (one_lt_pow₀ (by norm_num) (by omega))
  have hB₂_pos : 0 < MeasureTheory.volume B₂ :=
    Metric.measure_ball_pos MeasureTheory.volume 0 (by norm_num)
  have hB₁_ne_top : MeasureTheory.volume B₁ ≠ ⊤ := isBounded_ball.measure_lt_top.ne
  have hB₂_ne_top : MeasureTheory.volume B₂ ≠ ⊤ :=
    ne_top_of_le_ne_top hB₁_ne_top (measure_mono hB₂_sub)
  have hcompl_ne_top : ν B₂ᶜ ≠ ⊤ := by
    refine ne_top_of_le_ne_top hB₁_ne_top ?_
    rw [← hν_univ]
    exact measure_mono (Set.subset_univ _)
  have hstrict :
      MeasureTheory.volume B₂ + ν B₂ᶜ < c * MeasureTheory.volume B₂ + ν B₂ᶜ := by
    refine ENNReal.add_lt_add_right hcompl_ne_top ?_
    simpa only [mul_one, mul_comm c] using
      ENNReal.mul_lt_mul_right hB₂_pos.ne' hB₂_ne_top hc_gt
  calc
    MeasureTheory.volume B₁ = MeasureTheory.volume B₂ + ν B₂ᶜ := hsplit_vol
    _ < c * MeasureTheory.volume B₂ + ν B₂ᶜ := hstrict
    _ ≤ ∫⁻ y in B₂, w y ∂ν + ∫⁻ y in B₂ᶜ, w y ∂ν := add_le_add hint_B₂ hint_compl
    _ = ∫⁻ y in B₁, w y ∂MeasureTheory.volume := hsplit_int.symm

/-- For $D \ge 1$, inverse stereographic projection does not preserve $D$-dimensional Riemannian
surface measure on $\mathcal{S}^D$. -/
theorem not_riemannianVolume_preserving_stereoInv {D : ℕ} (hD : 1 ≤ D) :
    TauCeti.riemannianVolume (𝓡 D) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
        ((fun x ↦ (stereoInv D x).1) '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) ≠
      MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1) :=
  (volume_ball_lt_riemannianVolume_stereoInv_ball hD).ne'

/-- For $D \ge 1$, generalized stereographic projection `stereoProj D` does not preserve
$D$-dimensional Riemannian surface measure: the spherical cap
`U := stereoInv D '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1` has `Subtype.val '' U`
measurable on $\mathcal{S}^D$ and strictly smaller Euclidean Lebesgue volume of `stereoProj D '' U`
than its `TauCeti.riemannianVolume` on $\mathcal{S}^D$. -/
theorem not_riemannianVolume_preserving_stereoProj {D : ℕ} (hD : 1 ≤ D) :
    ∃ U : Set (PuncturedSphere D),
      MeasurableSet (Subtype.val '' U) ∧
        MeasureTheory.volume (stereoProj D '' U) <
          TauCeti.riemannianVolume (𝓡 D) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
            (Subtype.val '' U) ∧
        TauCeti.riemannianVolume (𝓡 D) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
            (Subtype.val '' U) ≠
          MeasureTheory.volume (stereoProj D '' U) := by
  let U : Set (PuncturedSphere D) :=
    stereoInv D '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1
  have hval :
      Subtype.val '' U =
        (fun x ↦ (stereoInv D x).1) '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    simp only [U, Set.image_image]
  have himage :
      (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) ''
          Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 =
        TauCeti.equatorialStereoInv D (northPoleSphere D) ''
          Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    let Φ := equatorialStereoEquiv D
    have hfun :
        (fun x : EuclideanSpace ℝ (Fin D) ↦ (stereoInv D x).1) =
          TauCeti.equatorialStereoInv D (northPoleSphere D) ∘ Φ :=
      funext (coe_stereoInv_eq_equatorialStereoInv D)
    have himage_ball :
        Φ '' Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 =
          Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 := by
      ext y
      simp only [Set.mem_image, Metric.mem_ball, dist_zero_right]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rwa [Φ.norm_map]
      · intro hy
        exact ⟨Φ.symm y, by rwa [Φ.symm.norm_map], Φ.apply_symm_apply y⟩
    rw [hfun, Set.image_comp, himage_ball]
  have hmeas : MeasurableSet (Subtype.val '' U) := by
    rw [hval, himage]
    exact (TauCeti.measurableEmbedding_equatorialStereoInv D
      (northPoleSphere D)).measurableSet_image.mpr measurableSet_ball
  have hproj : stereoProj D '' U = Metric.ball (0 : EuclideanSpace ℝ (Fin D)) 1 := by
    simp only [U, Set.image_image, stereoProj_stereoInv, Set.image_id']
  have hlt :
      MeasureTheory.volume (stereoProj D '' U) <
        TauCeti.riemannianVolume (𝓡 D) (Metric.sphere (0 : EuclideanSpace ℝ (Fin (D + 1))) 1)
          (Subtype.val '' U) := by
    rw [hproj, hval]
    exact volume_ball_lt_riemannianVolume_stereoInv_ball hD
  exact ⟨U, hmeas, hlt, hlt.ne'⟩

end Papers.arxiv_2512_11916
