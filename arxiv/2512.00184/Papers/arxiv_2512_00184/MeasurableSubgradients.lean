module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Friedrich Götze, "On
   Subgradients of Convex Functions and Orlicz Pseudo-Norms for Vector-Valued Functions",
   arXiv:2512.00184 (v3), https://arxiv.org/abs/2512.00184. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_00184.Basic
public import PaperLib.Geometry.Convex.SupportFunction
public import PaperLib.Geometry.Convex.Blaschke
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Average

import PaperLib.Topology.Hyperspace.Vietoris
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Measurable Subgradients and Intrinsic Subdifferential Barycenters

This module formalizes Section 3 (and convex regularity prerequisites from Section 2) of Sergey G.
Bobkov and Friedrich Götze, *On Subgradients of Convex Functions and Orlicz Pseudo-Norms for
Vector-Valued Functions* (`arXiv:2512.00184v3`, `Orlicz-norms6-Revision2.tex`, lines 142–177 and
270–401; Section 4 is formalized in `Papers.arxiv_2512_00184.SphericalSubgradients`).

## Main declarations

- **Convex local Lipschitz and differentiability helpers**:
  - `Papers.arxiv_2512_00184.lipschitzOnWith_closedBall_of_convexOn`: local Lipschitz continuity
    of a finite convex function $L : E \to \mathbb{R}$ on closed balls.
  - `Papers.arxiv_2512_00184.ae_differentiableAt_of_convexOn`: Rademacher almost-everywhere
    Fréchet differentiability of finite convex functions on finite-dimensional spaces.
  - `Papers.arxiv_2512_00184.differentiableAt_iff_subdiff_singleton`: characterization of
    Fréchet differentiability of $L$ at $x$ by $\partial L(x) = \{\nabla L(x)\}$.
- **Steiner point selector on convex bodies**:
  - `Papers.arxiv_2512_00184.supportGrad` and `Papers.arxiv_2512_00184.steinerPoint`: the
    support-function gradient $\nabla h_C$ and Steiner point
    $\mathrm{St}(C) = \fint_{B(0, 1)} \nabla h_C(y)\,dy$, together with `steinerPoint_mem` and
    Hausdorff continuity `continuous_steinerPoint`.
- **Section 3 (Existence of Measurable Subgradients & Intrinsic Barycenter (3.1))**:
  - `Papers.arxiv_2512_00184.HausdorffUpperSemicontinuous`: upper semi-continuity of a map
    $T : \Omega \to \mathbb{K}(E)$ into nonempty compact subsets.
  - `Papers.arxiv_2512_00184.measurable_of_hausdorffUpperSemicontinuous`: **Lemma 3.2**, Borel
    measurability of any Hausdorff upper semi-continuous map into `NonemptyCompacts E`.
  - `Papers.arxiv_2512_00184.subdiffBody` and
    `Papers.arxiv_2512_00184.hausdorffUpperSemicontinuous_subdiff`: packaging $\partial L(x)$ as
    a `ConvexBody E` and proving Hausdorff upper semi-continuity of $x \mapsto \partial L(x)$.
  - `Papers.arxiv_2512_00184.exists_measurable_subdiff`: **Proposition 3.1**, existence of a
    Borel measurable subgradient selection $y(x) \in \partial L(x)$ constructed via the
    Hausdorff-continuous Steiner point selector.
  - `Papers.arxiv_2512_00184.intrinsicBarycenter` and
    `Papers.arxiv_2512_00184.subdiffBarycenter`: eq. (3.1), the intrinsic uniform-distribution
    barycenter $b(\partial L(x)) = |\partial L(x)|^{-1} \int_{\partial L(x)} z\,dm_x(z)$ on
    $\mathrm{aff}(\partial L(x))$, together with `subdiffBarycenter_mem_subdiff`,
    `subdiffBarycenter_eq_average_volume_of_volume_pos`, and
    `not_continuous_intrinsicBarycenter_convexBody`.

## Source correspondence

- `Orlicz-norms6-Revision2.tex`, Sections 2 & 3 (lines 142–177, 270–401):
  - Rademacher a.e. differentiability & singleton subdifferential (lines 142–145, 177):
    `lipschitzOnWith_closedBall_of_convexOn`, `ae_differentiableAt_of_convexOn`,
    `differentiableAt_iff_subdiff_singleton`.
  - Eq. (3.1)–(3.3) (lines 287–293, 311–314, 371–373): `intrinsicBarycenter`,
    `subdiffBarycenter`, `subdiffBarycenter_mem_subdiff`,
    `subdiffBarycenter_eq_average_volume_of_volume_pos`, `HausdorffUpperSemicontinuous`,
    `subdiffBody`, `hausdorffUpperSemicontinuous_subdiff`.
  - Lemma 3.2 (lines 329–331): `measurable_of_hausdorffUpperSemicontinuous`.
  - Proposition 3.1 (lines 279–281, 391–401): `measurable_steinerPoint_subdiffBody`,
    `exists_measurable_subdiff`, `not_continuous_intrinsicBarycenter_convexBody`.

## Formalization notes

- **Section 3, proof of Proposition 3.1** (`Orlicz-norms6-Revision2.tex:394–400`,
  `arXiv:2512.00184v3`): the intrinsic uniform-distribution barycenter
  $b(K) = \int_K z\,dm_K(z)$ on $\mathbb{K}_n$ is not continuous with respect to Hausdorff distance
  when the affine dimension of $K$ drops
  (`not_continuous_intrinsicBarycenter_convexBody`: right triangles
  $\mathrm{conv}\{(0,0),(1,0),(1,\varepsilon)\} \to [0,1]\times\{0\}$ have centroids
  $(2/3,\varepsilon/3) \to (2/3,0) \neq (1/2,0)$). Proposition 3.1 is proved via the
  Hausdorff-continuous Steiner point selector (`continuous_steinerPoint`,
  `measurable_steinerPoint_subdiffBody`, `exists_measurable_subdiff`).
-/

public section

namespace Papers.arxiv_2512_00184

open Filter MeasureTheory Metric Set Topology TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology

/-! ### 1. Local Lipschitz Continuity and Differentiability of Convex Functions -/

section ConvexRegularity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Local Lipschitz continuity of finite convex functions**: on any closed ball
$\overline{B}(x_0, r)$, a convex function $L : E \to \mathbb{R}$ is Lipschitz with a uniform
constant determined by its oscillation on $\overline{B}(x_0, \max(r, 0) + 1)$. -/
theorem lipschitzOnWith_closedBall_of_convexOn {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    (x₀ : E) (r : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K L (closedBall x₀ r) := by
  let R : ℝ := max r 0 + 1
  have hR_pos : 0 < R := by positivity
  have hcont : Continuous L := continuous_of_convexOn_univ hL
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont.continuousOn
  set B₀ : ℝ := max B 0
  have hB₀_nonneg : 0 ≤ B₀ := le_max_right B 0
  have hsub_norm : ∀ x ∈ closedBall x₀ r, ∀ y ∈ subdiff L x, ‖y‖ ≤ 2 * B₀ := by
    intro x hx y hy
    have hnorm := norm_le_of_mem_subdiff hL hy zero_lt_one
    have hbdd : BddAbove ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : E) 1).image (by fun_prop)).bddAbove
    have hsup_le : sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 1) ≤ 2 * B₀ := by
      refine csSup_le ⟨0, ⟨0, mem_closedBall_self zero_le_one, by simp⟩⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      have hxR : x ∈ closedBall x₀ R := by
        rw [mem_closedBall] at hx ⊢
        linarith [le_max_left r 0]
      have hxhR : x + h ∈ closedBall x₀ R := by
        rw [mem_closedBall] at hx hh ⊢
        calc dist (x + h) x₀ ≤ dist (x + h) x + dist x x₀ := dist_triangle _ _ _
          _ = ‖h‖ + dist x x₀ := by simp [dist_eq_norm]
          _ ≤ 1 + r := by linarith [show ‖h‖ ≤ 1 by simpa [dist_zero_right] using hh]
          _ ≤ R := by linarith [le_max_left r 0]
      have h1 : |L (x + h)| ≤ B₀ := (hB (x + h) hxhR).trans (le_max_left B 0)
      have h2 : |L x| ≤ B₀ := (hB x hxR).trans (le_max_left B 0)
      linarith [le_abs_self (L (x + h)), neg_le_abs (L x)]
    linarith
  refine ⟨⟨2 * B₀, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  obtain ⟨y₁, hy₁⟩ := subdiff_nonempty hL x₁
  obtain ⟨y₂, hy₂⟩ := subdiff_nonempty hL x₂
  have h12 : L x₁ - L x₂ ≤ (2 * B₀) * dist x₁ x₂ := by
    have hsub := (mem_subdiff_iff.1 hy₁) x₂
    have hin : ⟪x₁ - x₂, y₁⟫ ≤ (2 * B₀) * dist x₁ x₂ := by
      rw [dist_eq_norm, mul_comm]
      exact (real_inner_le_norm (x₁ - x₂) y₁).trans
        (mul_le_mul_of_nonneg_left (hsub_norm x₁ hx₁ y₁ hy₁) (norm_nonneg _))
    have hneg : ⟪x₂ - x₁, y₁⟫ = -⟪x₁ - x₂, y₁⟫ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  have h21 : L x₂ - L x₁ ≤ (2 * B₀) * dist x₁ x₂ := by
    have hsub := (mem_subdiff_iff.1 hy₂) x₁
    have hin : ⟪x₂ - x₁, y₂⟫ ≤ (2 * B₀) * dist x₁ x₂ := by
      rw [dist_comm, dist_eq_norm, mul_comm]
      exact (real_inner_le_norm (x₂ - x₁) y₂).trans
        (mul_le_mul_of_nonneg_left (hsub_norm x₂ hx₂ y₂ hy₂) (norm_nonneg _))
    have hneg : ⟪x₁ - x₂, y₂⟫ = -⟪x₂ - x₁, y₂⟫ := by
      rw [← inner_neg_left, neg_sub]
    linarith
  simp only [Real.dist_eq, abs_le]
  change -(2 * B₀ * dist x₁ x₂) ≤ L x₁ - L x₂ ∧ L x₁ - L x₂ ≤ 2 * B₀ * dist x₁ x₂
  exact ⟨by linarith, h12⟩

/-- Every finite convex function $L : E \to \mathbb{R}$ on a finite-dimensional real inner
product space is locally Lipschitz. -/
theorem locallyLipschitz_of_convexOn {L : E → ℝ} (hL : ConvexOn ℝ univ L) :
    LocallyLipschitz L := by
  intro x
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_convexOn hL x 1
  exact ⟨K, closedBall x 1, closedBall_mem_nhds x zero_lt_one, hK⟩

/-- **Rademacher almost-everywhere differentiability**: every convex function $L : E \to \mathbb{R}$
on a finite-dimensional real inner product space is Fréchet differentiable at Lebesgue-almost every
point. -/
theorem ae_differentiableAt_of_convexOn [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ} (hL : ConvexOn ℝ univ L) :
    ∀ᵐ x ∂MeasureTheory.volume, DifferentiableAt ℝ L x := by
  have huniv : (univ : Set E) = ⋃ n : ℕ, ball (0 : E) (n + 1 : ℝ) := by
    ext x
    simp only [mem_univ, mem_iUnion, mem_ball, dist_zero_right, true_iff]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, by linarith⟩
  have hball : ∀ n : ℕ, ∀ᵐ x ∂MeasureTheory.volume,
      x ∈ ball (0 : E) (n + 1 : ℝ) → DifferentiableAt ℝ L x := by
    intro n
    obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_convexOn hL (0 : E) (n + 1 : ℝ)
    obtain ⟨g, hg_lip, hg_eq⟩ := hK.extend_real
    filter_upwards [hg_lip.ae_differentiableAt] with x hgx hx_mem
    have hev : L =ᶠ[𝓝 x] g := by
      filter_upwards [isOpen_ball.mem_nhds hx_mem] with z hz
      exact hg_eq (ball_subset_closedBall hz)
    exact (hev.differentiableAt_iff).mpr hgx
  rw [← ae_all_iff] at hball
  filter_upwards [hball] with x hx
  have hx_mem : x ∈ ⋃ n : ℕ, ball (0 : E) (n + 1 : ℝ) := by rw [← huniv]; trivial
  obtain ⟨n, hn⟩ := mem_iUnion.1 hx_mem
  exact hx n hn

private lemma differentiableAt_of_convexOn_of_forall_hasLineDerivAt {L : E → ℝ}
    (hL : ConvexOn ℝ univ L) {x : E} {ℓ₀ : StrongDual ℝ E}
    (hline : ∀ v : E, HasLineDerivAt ℝ L (ℓ₀ v) x v) :
    DifferentiableAt ℝ L x := by
  refine ⟨ℓ₀, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨K, hK⟩ := lipschitzOnWith_closedBall_of_convexOn hL x 1
  let M : ℝ := (K : ℝ) + ‖ℓ₀‖ + 1
  have hM_pos : 0 < M := by positivity
  let g : E → ℝ := fun h ↦ L (x + h) - L x - ℓ₀ h
  have hg0 : g 0 = 0 := by simp [g]
  have hg_lip : ∀ h₁ ∈ closedBall (0 : E) 1, ∀ h₂ ∈ closedBall (0 : E) 1,
      |g h₁ - g h₂| ≤ M * ‖h₁ - h₂‖ := by
    intro h₁ hh₁ h₂ hh₂
    have hx₁ : x + h₁ ∈ closedBall x 1 := by simpa [dist_eq_norm] using hh₁
    have hx₂ : x + h₂ ∈ closedBall x 1 := by simpa [dist_eq_norm] using hh₂
    have hL12 : |L (x + h₁) - L (x + h₂)| ≤ (K : ℝ) * ‖h₁ - h₂‖ := by
      have := hK.dist_le_mul (x + h₁) hx₁ (x + h₂) hx₂
      simpa [Real.dist_eq, dist_eq_norm, add_sub_add_left_eq_sub] using this
    have hℓ12 : |ℓ₀ h₁ - ℓ₀ h₂| ≤ ‖ℓ₀‖ * ‖h₁ - h₂‖ := by
      rw [← map_sub]
      exact ℓ₀.le_opNorm (h₁ - h₂)
    have hdiff : g h₁ - g h₂ = (L (x + h₁) - L (x + h₂)) - (ℓ₀ h₁ - ℓ₀ h₂) := by
      simp only [g]; ring
    calc |g h₁ - g h₂| ≤ |L (x + h₁) - L (x + h₂)| + |ℓ₀ h₁ - ℓ₀ h₂| := by
          rw [hdiff]; exact abs_sub _ _
      _ ≤ ((K : ℝ) + ‖ℓ₀‖) * ‖h₁ - h₂‖ := by linarith
      _ ≤ M * ‖h₁ - h₂‖ := mul_le_mul_of_nonneg_right
          (by linarith [show (0 : ℝ) ≤ 1 by norm_num]) (norm_nonneg _)
  by_cases hE : Nontrivial E
  · obtain ⟨S, hS_fin, hS_cov⟩ := Metric.totallyBounded_iff.1
      (isCompact_sphere (0 : E) 1).totallyBounded (min (c / (2 * M)) 1) (by positivity)
    have hline_g : ∀ v : E, ∃ δ : ℝ, 0 < δ ∧
        ∀ t : ℝ, 0 < t → t < δ → |g (t • v)| ≤ (c / 2) * t := by
      intro v
      have h0 : HasLineDerivAt ℝ g 0 0 v := by
        rw [hasLineDerivAt_iff_tendsto_slope_zero]
        have hv_lim := hasLineDerivAt_iff_tendsto_slope_zero.1 (hline v)
        have hsub_lim : Tendsto (fun t : ℝ ↦ t⁻¹ • (L (x + t • v) - L x) - ℓ₀ v)
            (𝓝[≠] 0) (𝓝 (ℓ₀ v - ℓ₀ v)) :=
          hv_lim.sub tendsto_const_nhds
        rw [sub_self] at hsub_lim
        refine hsub_lim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
        simp only [g, hg0, zero_add, sub_zero, map_smul, smul_eq_mul]
        field_simp [ht]
      have ht := (hasLineDerivAt_iff_isLittleO_nhds_zero.1 h0).bound (half_pos hc)
      rw [Metric.eventually_nhds_iff] at ht
      obtain ⟨δ, hδ, hδ_bound⟩ := ht
      refine ⟨δ, hδ, fun t ht_pos ht_lt ↦ ?_⟩
      have hb := hδ_bound (y := t)
        (by simpa [Real.dist_0_eq_abs, abs_of_pos ht_pos] using ht_lt)
      simp only [zero_add, hg0, sub_zero, smul_eq_mul, mul_zero, Real.norm_eq_abs,
        abs_of_pos ht_pos] at hb
      exact hb
    choose δv hδv_pos hδv_bound using hline_g
    let δ₀ : ℝ := hS_fin.toFinset.inf'
      (by
        obtain ⟨u₀, hu₀⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := 1)).mpr zero_le_one
        obtain ⟨v₀, hv₀, _⟩ := mem_iUnion₂.1 (hS_cov hu₀)
        exact ⟨v₀, hS_fin.mem_toFinset.2 hv₀⟩)
      δv
    have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff _).2 fun v _ ↦ hδv_pos v
    refine Metric.eventually_nhds_iff.2
      ⟨min δ₀ (1 / 2), lt_min hδ₀_pos (by norm_num), fun h hh ↦ ?_⟩
    rw [dist_zero_right] at hh
    rcases eq_or_ne h 0 with rfl | hh_ne
    · simp
    · have ht_pos : 0 < ‖h‖ := norm_pos_iff.2 hh_ne
      set t : ℝ := ‖h‖
      let u : E := t⁻¹ • h
      have hu_sph : u ∈ sphere (0 : E) 1 := by
        rw [mem_sphere_zero_iff_norm]
        simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ht_pos]
        exact inv_mul_cancel₀ ht_pos.ne'
      obtain ⟨v, hvS, huv⟩ := mem_iUnion₂.1 (hS_cov hu_sph)
      rw [mem_ball, dist_eq_norm] at huv
      have hv_norm_le : ‖v‖ ≤ 2 := by
        have h1 : ‖v‖ - ‖u‖ ≤ ‖v - u‖ := norm_sub_norm_le v u
        have hvu : ‖v - u‖ = ‖u - v‖ := norm_sub_rev v u
        have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.1 hu_sph
        linarith [huv.trans_le (min_le_right (c / (2 * M)) 1)]
      have ht_lt_δv : t < δv v :=
        (hh.trans_le (min_le_left _ _)).trans_le (Finset.inf'_le _ (hS_fin.mem_toFinset.2 hvS))
      have ht_le_half : t ≤ 1 / 2 := hh.le.trans (min_le_right _ _)
      have hh_ball : h ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall, dist_zero_right]; linarith
      have htv_ball : t • v ∈ closedBall (0 : E) 1 := by
        rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
        nlinarith
      have hdiff_norm : ‖h - t • v‖ = t * ‖u - v‖ := by
        have htu : t • u = h := smul_inv_smul₀ ht_pos.ne' h
        rw [← htu, ← smul_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have h1 : |g h - g (t • v)| ≤ (c / 2) * t := by
        calc |g h - g (t • v)| ≤ M * ‖h - t • v‖ := hg_lip h hh_ball (t • v) htv_ball
          _ = M * (t * ‖u - v‖) := by rw [hdiff_norm]
          _ ≤ M * (t * (c / (2 * M))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left
                  (huv.le.trans (min_le_left _ _)) ht_pos.le) hM_pos.le
          _ = (c / 2) * t := by field_simp [hM_pos.ne']
      have h2 : |g (t • v)| ≤ (c / 2) * t := hδv_bound v t ht_pos ht_lt_δv
      have h3 : |g h| ≤ |g h - g (t • v)| + |g (t • v)| := by
        simpa using abs_add_le (g h - g (t • v)) (g (t • v))
      simpa [g, t, Real.norm_eq_abs] using h3.trans (by linarith)
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine Filter.Eventually.of_forall fun h ↦ ?_
    have hh0 : h = 0 := Subsingleton.elim h 0
    simp [hh0]

/-- **Singleton subdifferential characterization of differentiability**
(`Orlicz-norms6-Revision2.tex:177`): a convex function $L : E \to \mathbb{R}$ on a
finite-dimensional real inner product space is Fréchet differentiable at $x$ if and only if
$\partial L(x) = \{\nabla L(x)\}$. -/
theorem differentiableAt_iff_subdiff_singleton {L : E → ℝ}
    (hL : ConvexOn ℝ univ L) (x : E) :
    DifferentiableAt ℝ L x ↔ subdiff L x = {gradient L x} := by
  have hcont : ContinuousAt L x := (continuous_of_convexOn_univ hL).continuousAt
  have hdual_eq : TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (L z : EReal)) x =
      {InnerProductSpace.toDual ℝ E (gradient L x)} ↔ subdiff L x = {gradient L x} := by
    constructor
    · intro h
      ext y
      rw [mem_subdiff_iff_toDual_mem, h, mem_singleton_iff, mem_singleton_iff]
      exact (InnerProductSpace.toDual ℝ E).injective.eq_iff
    · intro h
      ext ℓ
      obtain ⟨y, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective ℓ
      rw [mem_singleton_iff, ← mem_subdiff_iff_toDual_mem, h, mem_singleton_iff]
      exact ((InnerProductSpace.toDual ℝ E).injective.eq_iff).symm
  have htfae := TauCeti.subdifferential_coe_eq_singleton_tfae hL hcont
    (InnerProductSpace.toDual ℝ E (gradient L x))
  have h13 : TauCeti.subdifferential (topDualPairing ℝ E).flip (fun z ↦ (L z : EReal)) x =
      {InnerProductSpace.toDual ℝ E (gradient L x)} ↔
      ∀ v : E, HasLineDerivAt ℝ L ((InnerProductSpace.toDual ℝ E (gradient L x)) v) x v :=
    htfae.out 1 3
  constructor
  · intro hd
    rw [← hdual_eq, h13]
    intro v
    have hfd : fderiv ℝ L x = InnerProductSpace.toDual ℝ E (gradient L x) := by
      ext u
      rw [← toDual_gradient (𝕜 := ℝ) (f := L) (x := x)]
    have hline_v : HasLineDerivAt ℝ L (fderiv ℝ L x v) x v := hd.hasFDerivAt.hasLineDerivAt v
    rw [hfd] at hline_v
    exact hline_v
  · intro hsing
    exact differentiableAt_of_convexOn_of_forall_hasLineDerivAt hL (h13.1 (hdual_eq.2 hsing))

/-- At any Fréchet differentiability point $x$, $\nabla L(x) \in \partial L(x)$. -/
theorem gradient_mem_subdiff_of_differentiableAt {L : E → ℝ}
    (hL : ConvexOn ℝ univ L) {x : E} (hd : DifferentiableAt ℝ L x) :
    gradient L x ∈ subdiff L x := by
  rw [(differentiableAt_iff_subdiff_singleton hL x).1 hd]
  exact mem_singleton _

/-- Uniform norm bound on `gradient L` over any closed ball $\overline{B}(x_0, r)$. -/
lemma exists_bound_gradient_closedBall {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    (x₀ : E) (r : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ closedBall x₀ r, ‖gradient L x‖ ≤ C := by
  let R : ℝ := max r 0 + 1
  have hcont : Continuous L := continuous_of_convexOn_univ hL
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ R).exists_bound_of_continuousOn hcont.continuousOn
  set B₀ : ℝ := max B 0
  refine ⟨2 * B₀, by positivity, fun x hx ↦ ?_⟩
  by_cases hd : DifferentiableAt ℝ L x
  · have hy := gradient_mem_subdiff_of_differentiableAt hL hd
    have hnorm := norm_le_of_mem_subdiff hL hy zero_lt_one
    have hbdd : BddAbove ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : E) 1).image (by fun_prop)).bddAbove
    have hsup_le : sSup ((fun h : E ↦ L (x + h) - L x) '' closedBall 0 1) ≤ 2 * B₀ := by
      refine csSup_le ⟨0, ⟨0, mem_closedBall_self zero_le_one, by simp⟩⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      have hxR : x ∈ closedBall x₀ R := by
        rw [mem_closedBall] at hx ⊢
        linarith [le_max_left r 0]
      have hxhR : x + h ∈ closedBall x₀ R := by
        rw [mem_closedBall] at hx hh ⊢
        calc dist (x + h) x₀ ≤ dist (x + h) x + dist x x₀ := dist_triangle _ _ _
          _ = ‖h‖ + dist x x₀ := by simp [dist_eq_norm]
          _ ≤ 1 + r := by linarith [show ‖h‖ ≤ 1 by simpa [dist_zero_right] using hh]
          _ ≤ R := by linarith [le_max_left r 0]
      have h1 : |L (x + h)| ≤ B₀ := (hB (x + h) hxhR).trans (le_max_left B 0)
      have h2 : |L x| ≤ B₀ := (hB x hxR).trans (le_max_left B 0)
      linarith [le_abs_self (L (x + h)), neg_le_abs (L x)]
    linarith
  · have hfd0 : fderiv ℝ L x = 0 := fderiv_zero_of_not_differentiableAt hd
    have hg0 : gradient L x = 0 := by
      rw [gradient, hfd0, map_zero]
    rw [hg0, norm_zero]
    positivity

end ConvexRegularity

/-! ### 2. Support-Function Gradients and the Steiner Point on Convex Bodies -/

section SteinerPoint

-- `PaperLib.Geometry.Convex.SteinerPoint` and
-- `PaperLib.Analysis.LipschitzSelection.SteinerSelector` fail to compile on current `HEAD`
-- (`SteinerPoint.lean:517,1082,1170` `ConvexBody.closedBall` signature mismatch;
-- `LipschitzSelection/Defs.lean:763` deprecated `edist_eq_enorm_sub` error), and existing
-- `PaperLib/` files are read-only during paper revisits. This local section therefore reuses
-- the compiling `PaperLib.Geometry.Convex.{SupportFunction,Blaschke}` carriers.
-- `abs_innerSupportFun_sub_le` and `lipschitzWith_innerSupportFun` stay public because
-- `SphericalSubgradients.lean` calls them; the other two `innerSupportFun` helpers are `private`.

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Global Lipschitz bound for the inner-product support function of a convex body. -/
theorem abs_innerSupportFun_sub_le (C : ConvexBody E) (x y : E) :
    |C.innerSupportFun x - C.innerSupportFun y| ≤
      sSup ((‖·‖) '' (C : Set E)) * ‖x - y‖ := by
  rw [C.innerSupportFun_eq_supportFun_toDual x, C.innerSupportFun_eq_supportFun_toDual y]
  have h := C.abs_supportFun_sub_le (InnerProductSpace.toDual ℝ E x)
    (InnerProductSpace.toDual ℝ E y)
  simpa [← map_sub] using h

/-- The inner-product support function of a convex body `C` is globally Lipschitz with constant
`sSup ((‖·‖) '' (C : Set E))`. -/
theorem lipschitzWith_innerSupportFun (C : ConvexBody E) :
    LipschitzWith ⟨sSup ((‖·‖) '' (C : Set E)), C.sSup_norm_image_nonneg⟩ C.innerSupportFun := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_innerSupportFun_sub_le C x y

/-- Pointwise stability of the inner-product support function on the closed unit ball with respect
to Hausdorff distance between convex bodies. -/
private theorem abs_innerSupportFun_sub_le_dist (C₁ C₂ : ConvexBody E) {y : E} (hy : ‖y‖ ≤ 1) :
    |C₁.innerSupportFun y - C₂.innerSupportFun y| ≤ dist C₁ C₂ := by
  rw [C₁.innerSupportFun_eq_supportFun_toDual y, C₂.innerSupportFun_eq_supportFun_toDual y,
    ConvexBody.dist_eq_sSup_closedBall_abs_supportFun_sub C₁ C₂]
  have hbdd : BddAbove
      ((fun f : StrongDual ℝ E ↦ |C₁.supportFun f - C₂.supportFun f|) ''
        closedBall (0 : StrongDual ℝ E) 1) := by
    refine ⟨sSup ((‖·‖) '' (C₁ : Set E)) + sSup ((‖·‖) '' (C₂ : Set E)), ?_⟩
    rintro _ ⟨f, hf, rfl⟩
    have h1 : |C₁.supportFun f| ≤ sSup ((‖·‖) '' (C₁ : Set E)) :=
      C₁.norm_supportFun_closedBall_le ⟨f, hf⟩
    have h2 : |C₂.supportFun f| ≤ sSup ((‖·‖) '' (C₂ : Set E)) :=
      C₂.norm_supportFun_closedBall_le ⟨f, hf⟩
    exact (abs_sub _ _).trans (add_le_add h1 h2)
  refine le_csSup hbdd ⟨InnerProductSpace.toDual ℝ E y, ?_, rfl⟩
  simpa [mem_closedBall, dist_zero_right] using hy

private lemma abs_innerSupportFun_sub_le_norm_mul_dist (C₁ C₂ : ConvexBody E) (w : E) :
    |C₁.innerSupportFun w - C₂.innerSupportFun w| ≤ ‖w‖ * dist C₁ C₂ := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [ConvexBody.innerSupportFun_zero]
  · have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
    let u : E := ‖w‖⁻¹ • w
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hwn.ne']
    have hwu : ‖w‖ • u = w := smul_inv_smul₀ hwn.ne' w
    have h1 : C₁.innerSupportFun w = ‖w‖ * C₁.innerSupportFun u := by
      conv_lhs => rw [← hwu]
      exact C₁.innerSupportFun_smul_of_nonneg u hwn.le
    have h2 : C₂.innerSupportFun w = ‖w‖ * C₂.innerSupportFun u := by
      conv_lhs => rw [← hwu]
      exact C₂.innerSupportFun_smul_of_nonneg u hwn.le
    rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos hwn]
    exact mul_le_mul_of_nonneg_left
      (abs_innerSupportFun_sub_le_dist C₁ C₂ hu_norm.le) hwn.le

/-- The inner-product support function of a convex body is convex on the whole space. -/
private theorem convexOn_innerSupportFun (C : ConvexBody E) :
    ConvexOn ℝ univ C.innerSupportFun := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [C.innerSupportFun_eq_supportFun_toDual, map_add, map_smul]
  exact C.convexOn_supportFun.2 (mem_univ _) (mem_univ _) ha hb hab

/-- The gradient of the inner-product support function of a convex body `C`. -/
@[expose] noncomputable def supportGrad (C : ConvexBody E) (y : E) : E :=
  gradient C.innerSupportFun y

/-- Definitional unfolding of `supportGrad`. -/
theorem supportGrad_def (C : ConvexBody E) (y : E) :
    supportGrad C y = gradient C.innerSupportFun y :=
  rfl

/-- Characterization of `supportGrad` via the Riesz dual of `fderiv`. -/
theorem supportGrad_eq_toDual_symm_fderiv (C : ConvexBody E) (y : E) :
    supportGrad C y = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ C.innerSupportFun y) :=
  rfl

/-- At every differentiability point of `C.innerSupportFun`, its gradient belongs to `C`. -/
theorem supportGrad_mem_of_differentiableAt (C : ConvexBody E) {y : E}
    (hd : DifferentiableAt ℝ C.innerSupportFun y) :
    supportGrad C y ∈ (C : Set E) := by
  have hsub := gradient_mem_subdiff_of_differentiableAt (convexOn_innerSupportFun C) hd
  have hle_inner : ∀ u : E, ⟪u, supportGrad C y⟫ ≤ C.innerSupportFun u := by
    intro u
    have h1 := (mem_subdiff_iff.1 hsub) (y + u)
    have hadd : C.innerSupportFun (y + u) ≤ C.innerSupportFun y + C.innerSupportFun u := by
      simp only [C.innerSupportFun_eq_supportFun_toDual, map_add]
      exact C.supportFun_add_le _ _
    rw [add_sub_cancel_left] at h1
    change C.innerSupportFun y + ⟪u, supportGrad C y⟫ ≤ C.innerSupportFun (y + u) at h1
    linarith
  have hle_body : ConvexBody.singleton (supportGrad C y) ≤ C := by
    rw [ConvexBody.le_iff_forall_supportFun_le]
    intro f
    obtain ⟨u, rfl⟩ := (InnerProductSpace.toDual ℝ E).surjective f
    have hsing : (ConvexBody.singleton (supportGrad C y)).supportFun
        (InnerProductSpace.toDual ℝ E u) = ⟪u, supportGrad C y⟫ := by
      rw [ConvexBody.supportFun_def, ConvexBody.coe_singleton, Set.image_singleton, csSup_singleton,
        InnerProductSpace.toDual_apply_apply]
    rw [hsing, ← C.innerSupportFun_eq_supportFun_toDual u]
    exact hle_inner u
  exact hle_body (ConvexBody.mem_singleton.2 rfl)

/-- The inner-product support function of a convex body is Fréchet differentiable almost
everywhere. -/
theorem ae_differentiableAt_innerSupportFun [MeasurableSpace E] [BorelSpace E]
    (C : ConvexBody E) :
    ∀ᵐ y ∂MeasureTheory.volume, DifferentiableAt ℝ C.innerSupportFun y :=
  ae_differentiableAt_of_convexOn (convexOn_innerSupportFun C)

/-- The support-function gradient `supportGrad C` belongs to `C` almost everywhere. -/
theorem ae_supportGrad_mem [MeasurableSpace E] [BorelSpace E] (C : ConvexBody E) :
    ∀ᵐ y ∂MeasureTheory.volume, supportGrad C y ∈ (C : Set E) := by
  filter_upwards [ae_differentiableAt_innerSupportFun C] with y hy
  exact supportGrad_mem_of_differentiableAt C hy

/-- Pointwise norm bound on `supportGrad C` by the circumradius `sSup ((‖·‖) '' (C : Set E))`. -/
theorem norm_supportGrad_le (C : ConvexBody E) (y : E) :
    ‖supportGrad C y‖ ≤ sSup ((‖·‖) '' (C : Set E)) := by
  by_cases hd : DifferentiableAt ℝ C.innerSupportFun y
  · have hmem : supportGrad C y ∈ (C : Set E) := supportGrad_mem_of_differentiableAt C hd
    have hbdd : BddAbove ((‖·‖) '' (C : Set E)) := (C.isCompact.image continuous_norm).bddAbove
    exact le_csSup hbdd ⟨supportGrad C y, hmem, rfl⟩
  · have hfd0 : fderiv ℝ C.innerSupportFun y = 0 := fderiv_zero_of_not_differentiableAt hd
    have hg0 : supportGrad C y = 0 := by
      rw [supportGrad_eq_toDual_symm_fderiv, hfd0, map_zero]
    rw [hg0, norm_zero]
    exact C.sSup_norm_image_nonneg

/-- Borel measurability of `supportGrad C`. -/
theorem measurable_supportGrad [MeasurableSpace E] [BorelSpace E] (C : ConvexBody E) :
    Measurable (supportGrad C) := by
  have heq : supportGrad C =
      (fun ℓ : StrongDual ℝ E ↦ (InnerProductSpace.toDual ℝ E).symm ℓ) ∘
        fderiv ℝ C.innerSupportFun :=
    funext (supportGrad_eq_toDual_symm_fderiv C)
  rw [heq]
  exact (InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp (measurable_fderiv ℝ _)

/-- Integrability of `supportGrad C` over the unit ball `Metric.ball 0 1`. -/
theorem integrableOn_supportGrad_ball [MeasurableSpace E] [BorelSpace E] (C : ConvexBody E) :
    IntegrableOn (supportGrad C) (Metric.ball (0 : E) 1) MeasureTheory.volume := by
  have hfin : MeasureTheory.volume (Metric.ball (0 : E) 1) < ⊤ := isBounded_ball.measure_lt_top
  have _ : IsFiniteMeasure (MeasureTheory.volume.restrict (Metric.ball (0 : E) 1)) :=
    ⟨by simp [hfin]⟩
  exact Integrable.of_bound (measurable_supportGrad C).aestronglyMeasurable
    (sSup ((‖·‖) '' (C : Set E))) (Filter.Eventually.of_forall (norm_supportGrad_le C))

/-- **Steiner point** of a convex body `C`, defined as the unit-ball average of its support-function
gradient: $\mathrm{St}(C) = \fint_{B(0, 1)} \nabla h_C(y)\,dy$. -/
@[expose] noncomputable def steinerPoint [MeasurableSpace E] [BorelSpace E]
    (C : ConvexBody E) : E :=
  ⨍ y in Metric.ball (0 : E) 1, supportGrad C y ∂MeasureTheory.volume

/-- Definitional unfolding of `steinerPoint`. -/
theorem steinerPoint_def [MeasurableSpace E] [BorelSpace E] (C : ConvexBody E) :
    steinerPoint C = ⨍ y in Metric.ball (0 : E) 1, supportGrad C y ∂MeasureTheory.volume :=
  rfl

/-- Integral formula for the Steiner point as the inverse unit-ball volume times the integral of
`supportGrad C` over `Metric.ball 0 1`. -/
theorem steinerPoint_eq_inv_volume_smul_integral [MeasurableSpace E] [BorelSpace E]
    (C : ConvexBody E) :
    steinerPoint C =
      (MeasureTheory.volume.real (Metric.ball (0 : E) 1))⁻¹ •
        ∫ y in Metric.ball (0 : E) 1, supportGrad C y ∂MeasureTheory.volume := by
  rw [steinerPoint_def, MeasureTheory.average_eq, MeasureTheory.measureReal_restrict_apply_univ]

/-- The Steiner point of every convex body `C` belongs to `C`. -/
theorem steinerPoint_mem [MeasurableSpace E] [BorelSpace E] (C : ConvexBody E) :
    steinerPoint C ∈ (C : Set E) := by
  by_cases hE : Nontrivial E
  · have hpos : 0 < MeasureTheory.volume (Metric.ball (0 : E) 1) :=
      isOpen_ball.measure_pos MeasureTheory.volume ⟨0, mem_ball_self zero_lt_one⟩
    have hlt : MeasureTheory.volume (Metric.ball (0 : E) 1) < ⊤ := isBounded_ball.measure_lt_top
    exact C.convex.set_average_mem C.isClosed hpos.ne' hlt.ne
      (ae_restrict_of_ae (ae_supportGrad_mem C)) (integrableOn_supportGrad_ball C)
  · rw [not_nontrivial_iff_subsingleton] at hE
    obtain ⟨x, hx⟩ := C.nonempty
    simpa [Subsingleton.elim (steinerPoint C) x] using hx

/-- **Hausdorff continuity of the Steiner point** on `ConvexBody E`, proved via dominated
convergence of support-function gradients on the unit ball. -/
theorem continuous_steinerPoint [MeasurableSpace E] [BorelSpace E] :
    Continuous (steinerPoint (E := E)) := by
  rw [continuous_iff_seqContinuous]
  intro C C₀ hC
  have hdist_tend : Tendsto (fun n ↦ dist (C n) C₀) atTop (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.1 hC
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hdist_tend 1 zero_lt_one)
  let D : ℝ := 1 + ∑ i ∈ Finset.range N, dist (C i) C₀
  have hdist_le : ∀ n : ℕ, dist (C n) C₀ ≤ D := by
    intro n
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range N, dist (C i) C₀ :=
      Finset.sum_nonneg fun _ _ ↦ dist_nonneg
    by_cases hn : N ≤ n
    · have h1 : dist (C n) C₀ < 1 := by
        simpa [Real.dist_0_eq_abs, abs_of_nonneg dist_nonneg] using hN n hn
      linarith
    · have hlt : n ∈ Finset.range N := Finset.mem_range.2 (Nat.lt_of_not_le hn)
      have hle : dist (C n) C₀ ≤ ∑ i ∈ Finset.range N, dist (C i) C₀ :=
        Finset.single_le_sum (fun i _ ↦ dist_nonneg) hlt
      linarith
  let M : ℝ := sSup ((‖·‖) '' (C₀ : Set E)) + D
  have hsup_le : ∀ n : ℕ, sSup ((‖·‖) '' (C n : Set E)) ≤ M := by
    intro n
    refine csSup_le ((C n).nonempty.image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · have hD0 : 0 ≤ D := le_trans dist_nonneg (hdist_le 0)
      simp only [norm_zero]
      linarith [C₀.sSup_norm_image_nonneg]
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
      let u : E := ‖x‖⁻¹ • x
      have hu1 : ‖u‖ = 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hxn.ne']
      have hinner : ⟪x, u⟫ = ‖x‖ := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, inv_mul_eq_div, sq,
          mul_div_cancel_left₀ _ hxn.ne']
      have h1 : ‖x‖ ≤ (C n).innerSupportFun u := hinner ▸ (C n).inner_le_innerSupportFun u hx
      have h2 : |(C n).innerSupportFun u - C₀.innerSupportFun u| ≤ dist (C n) C₀ :=
        abs_innerSupportFun_sub_le_dist (C n) C₀ hu1.le
      have h3 : |C₀.innerSupportFun u| ≤ sSup ((‖·‖) '' (C₀ : Set E)) := by
        rw [C₀.innerSupportFun_eq_supportFun_toDual u]
        exact C₀.norm_supportFun_closedBall_le
          ⟨InnerProductSpace.toDual ℝ E u, by simp [mem_closedBall, dist_zero_right, hu1]⟩
      have h4 : (C n).innerSupportFun u ≤ C₀.innerSupportFun u + dist (C n) C₀ := by
        linarith [le_abs_self ((C n).innerSupportFun u - C₀.innerSupportFun u)]
      have h5 : C₀.innerSupportFun u ≤ sSup ((‖·‖) '' (C₀ : Set E)) :=
        (le_abs_self _).trans h3
      have h6 : dist (C n) C₀ ≤ D := hdist_le n
      linarith
  have hbound : ∀ n : ℕ, ∀ y : E, ‖supportGrad (C n) y‖ ≤ M := fun n y ↦
    (norm_supportGrad_le (C n) y).trans (hsup_le n)
  have hsupp_tend : ∀ w : E,
      Tendsto (fun n ↦ (C n).innerSupportFun w) atTop (𝓝 (C₀.innerSupportFun w)) := by
    intro w
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_)
      (by simpa using hdist_tend.const_mul ‖w‖)
    simpa [Real.dist_eq] using abs_innerSupportFun_sub_le_norm_mul_dist (C n) C₀ w
  have hae_diff : ∀ᵐ y ∂MeasureTheory.volume,
      DifferentiableAt ℝ C₀.innerSupportFun y ∧
        ∀ n : ℕ, DifferentiableAt ℝ (C n).innerSupportFun y := by
    have hall : ∀ᵐ y ∂MeasureTheory.volume, ∀ n : ℕ, DifferentiableAt ℝ (C n).innerSupportFun y :=
      ae_all_iff.2 fun n ↦ ae_differentiableAt_innerSupportFun (C n)
    filter_upwards [ae_differentiableAt_innerSupportFun C₀, hall] with y hy₀ hyn
    exact ⟨hy₀, hyn⟩
  have hae_tend : ∀ᵐ y ∂MeasureTheory.volume.restrict (Metric.ball (0 : E) 1),
      Tendsto (fun n ↦ supportGrad (C n) y) atTop (𝓝 (supportGrad C₀ y)) := by
    filter_upwards [ae_restrict_of_ae hae_diff] with y ⟨hy₀, hyn⟩
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hex_seq : ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ k : ℕ, ε ≤ dist (supportGrad (C (φ k)) y) (supportGrad C₀ y) := by
      have hstep : ∀ m : ℕ, ∃ n ≥ m,
          ε ≤ dist (supportGrad (C n) y) (supportGrad C₀ y) := fun m ↦ hbad m
      choose next hnext_ge hnext_dist using hstep
      let φ : ℕ → ℕ := Nat.rec (next 0) (fun _ prev ↦ next (prev + 1))
      refine ⟨φ, strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnext_ge (φ k + 1)), ?_⟩
      intro k
      cases k with
      | zero => exact hnext_dist 0
      | succ k => exact hnext_dist (φ k + 1)
    obtain ⟨φ, hφ_mono, hφ_dist⟩ := hex_seq
    have hmem_ball : ∀ k : ℕ, supportGrad (C (φ k)) y ∈ closedBall (0 : E) M := fun k ↦ by
      rw [mem_closedBall, dist_zero_right]
      exact hbound (φ k) y
    obtain ⟨v, -, ψ, hψ_mono, hv_tend⟩ := (isCompact_closedBall (0 : E) M).tendsto_subseq hmem_ball
    have hv_sub : v ∈ subdiff C₀.innerSupportFun y := by
      rw [mem_subdiff_iff]
      intro z
      have hsub_k : ∀ k : ℕ,
          (C (φ (ψ k))).innerSupportFun y + ⟪z - y, supportGrad (C (φ (ψ k))) y⟫ ≤
            (C (φ (ψ k))).innerSupportFun z := fun k ↦ by
        have hmem := gradient_mem_subdiff_of_differentiableAt
          (convexOn_innerSupportFun (C (φ (ψ k)))) (hyn (φ (ψ k)))
        exact (mem_subdiff_iff.1 hmem) z
      have hcomp_mono : Tendsto (φ ∘ ψ) atTop atTop :=
        hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop
      have hlhs : Tendsto
          (fun k ↦ (C (φ (ψ k))).innerSupportFun y + ⟪z - y, supportGrad (C (φ (ψ k))) y⟫)
          atTop (𝓝 (C₀.innerSupportFun y + ⟪z - y, v⟫)) :=
        ((hsupp_tend y).comp hcomp_mono).add (tendsto_const_nhds.inner hv_tend)
      have hrhs : Tendsto (fun k ↦ (C (φ (ψ k))).innerSupportFun z)
          atTop (𝓝 (C₀.innerSupportFun z)) :=
        (hsupp_tend z).comp hcomp_mono
      exact le_of_tendsto_of_tendsto hlhs hrhs (Filter.Eventually.of_forall hsub_k)
    have hv_eq : v = supportGrad C₀ y := by
      rw [(differentiableAt_iff_subdiff_singleton (convexOn_innerSupportFun C₀) y).1 hy₀,
        mem_singleton_iff] at hv_sub
      exact hv_sub
    rw [hv_eq] at hv_tend
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.1 hv_tend ε hε
    have hKK : dist (supportGrad (C (φ (ψ K))) y) (supportGrad C₀ y) < ε := hK K le_rfl
    linarith [hKK, hφ_dist (ψ K)]
  have hfin : MeasureTheory.volume (Metric.ball (0 : E) 1) < ⊤ := isBounded_ball.measure_lt_top
  have hdom : Tendsto
      (fun n ↦ ∫ y in Metric.ball (0 : E) 1, supportGrad (C n) y ∂MeasureTheory.volume)
      atTop (𝓝 (∫ y in Metric.ball (0 : E) 1, supportGrad C₀ y ∂MeasureTheory.volume)) :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (measurable_supportGrad (C n)).aestronglyMeasurable)
      (integrableOn_const hfin.ne)
      (fun n ↦ Filter.Eventually.of_forall fun y ↦ hbound n y)
      hae_tend
  simpa only [Function.comp_def, steinerPoint_eq_inv_volume_smul_integral] using
    hdom.const_smul (MeasureTheory.volume.real (Metric.ball (0 : E) 1))⁻¹

end SteinerPoint

/-! ### 3. Section 3: Upper Semicontinuity and Measurable Subgradients -/

section Section3

/-- Hausdorff upper semi-continuity (eq. (3.2)) of a set-valued map
$T : \Omega \to \mathbb{K}(E)$ into nonempty compact subsets: for every $\varepsilon > 0$ and
$x_0 \in \Omega$, there exists $\delta > 0$ such that $d(x, x_0) < \delta \implies
T(x) \subseteq T(x_0) + \varepsilon B$. -/
@[expose] def HausdorffUpperSemicontinuous {Ω E : Type*} [PseudoMetricSpace Ω] [PseudoMetricSpace E]
    (T : Ω → NonemptyCompacts E) : Prop :=
  ∀ (ε : ℝ) (_ : 0 < ε) (x₀ : Ω),
    ∃ δ > 0, ∀ x : Ω, dist x x₀ < δ → (T x : Set E) ⊆ Metric.thickening ε (T x₀)

/-- Equivalence characterization of `HausdorffUpperSemicontinuous`. -/
@[grind =]
lemma hausdorffUpperSemicontinuous_iff {Ω E : Type*} [PseudoMetricSpace Ω] [PseudoMetricSpace E]
    {T : Ω → NonemptyCompacts E} :
    HausdorffUpperSemicontinuous T ↔
      ∀ (ε : ℝ) (_ : 0 < ε) (x₀ : Ω),
        ∃ δ > 0, ∀ x : Ω, dist x x₀ < δ → (T x : Set E) ⊆ Metric.thickening ε (T x₀) :=
  Iff.rfl

/-- **Lemma 3.2**: any Hausdorff upper semi-continuous map $T : \Omega \to \mathbb{K}(E)$ on a
metric space $(\Omega, d)$ with values in nonempty compact subsets of a finite-dimensional real
inner product space $E$ is Borel measurable. -/
theorem measurable_of_hausdorffUpperSemicontinuous {Ω E : Type*}
    [MetricSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Ω → NonemptyCompacts E}
    (hT : HausdorffUpperSemicontinuous T) :
    @Measurable Ω (NonemptyCompacts E) _ (borel (NonemptyCompacts E)) T := by
  have hupper : ∀ U : Set E, IsOpen U → IsOpen (T ⁻¹' NonemptyCompacts.vietorisUpper U) := by
    intro U hU
    rw [isOpen_iff_mem_nhds]
    intro x₀ hx₀
    have hsub : (T x₀ : Set E) ⊆ U := hx₀
    obtain ⟨ε, hε, hthick⟩ := (T x₀).isCompact.exists_thickening_subset_open hU hsub
    obtain ⟨δ, hδ, hδ_sub⟩ := hT ε hε x₀
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x₀ hδ) fun x hx ↦ ?_
    exact (hδ_sub x hx).trans hthick
  have hlower_closed : ∀ F : Set E, IsClosed F →
      IsClosed (T ⁻¹' NonemptyCompacts.vietorisLower F) := by
    intro F hF
    rw [← isOpen_compl_iff, ← preimage_compl, NonemptyCompacts.compl_vietorisLower]
    exact hupper Fᶜ hF.isOpen_compl
  have hlower_open : ∀ U : Set E, IsOpen U →
      MeasurableSet (T ⁻¹' NonemptyCompacts.vietorisLower U) := by
    intro U hU
    by_cases hU_univ : U = univ
    · subst hU_univ
      have huniv : T ⁻¹' NonemptyCompacts.vietorisLower (univ : Set E) = univ := by
        ext x
        simp [(T x).nonempty]
      rw [huniv]
      exact MeasurableSet.univ
    · have hUc_ne : Uᶜ.Nonempty := Set.nonempty_iff_ne_empty.2 fun h ↦ hU_univ (compl_empty_iff.1 h)
      let F : ℕ → Set E := fun m ↦ {z : E | 1 / ((m : ℝ) + 1) ≤ Metric.infDist z Uᶜ}
      have hF_closed : ∀ m : ℕ, IsClosed (F m) := fun m ↦
        isClosed_le continuous_const (Metric.continuous_infDist_pt Uᶜ)
      have hU_eq : U = ⋃ m : ℕ, F m := by
        ext z
        rw [mem_iUnion, ← not_not (a := z ∈ U), ← mem_compl_iff,
          hU.isClosed_compl.notMem_iff_infDist_pos hUc_ne]
        simp only [F, mem_ofPred_eq]
        constructor
        · intro hpos
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt hpos
          exact ⟨m, by simpa [one_div] using hm.le⟩
        · rintro ⟨m, hm⟩
          exact lt_of_lt_of_le (by positivity) hm
      have hpre_eq : T ⁻¹' NonemptyCompacts.vietorisLower U =
          ⋃ m : ℕ, T ⁻¹' NonemptyCompacts.vietorisLower (F m) := by
        ext x
        simp only [mem_preimage, NonemptyCompacts.mem_vietorisLower_iff, hU_eq, inter_iUnion,
          nonempty_iUnion, mem_iUnion]
      rw [hpre_eq]
      exact MeasurableSet.iUnion fun m ↦ (hlower_closed (F m) (hF_closed m)).measurableSet
  rw [borel_eq_generateFrom_of_subbasis
      (NonemptyCompacts.isTopologicalBasis_vietorisBasicBasis (X := E)).eq_generateFrom]
  refine measurable_generateFrom ?_
  rintro B hB
  obtain ⟨k, _, U, hU, hBeq⟩ := NonemptyCompacts.mem_vietorisBasicBasis_iff.1 hB
  subst hBeq
  rw [NonemptyCompacts.vietorisBasic_def, Set.vietorisBasic_def, preimage_inter, preimage_inter,
    preimage_iInter, preimage_iInter]
  refine ((hupper (⋃ j, U j) (isOpen_iUnion hU)).measurableSet).inter ?_
  exact MeasurableSet.iInter fun j ↦ hlower_open (U j) (hU j)

section SubdiffBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The subdifferential $\partial L(x)$ of a finite convex function $L : E \to \mathbb{R}$
packaged as a `ConvexBody E`. -/
@[expose] noncomputable def subdiffBody (L : E → ℝ) (hL : ConvexOn ℝ univ L) (x : E) :
    ConvexBody E where
  carrier := subdiff L x
  convex' := subdiff_convex L x
  isCompact' := subdiff_isCompact hL x
  nonempty' := subdiff_nonempty hL x

/-- Definitional unfolding of `subdiffBody`. -/
lemma subdiffBody_def (L : E → ℝ) (hL : ConvexOn ℝ univ L) (x : E) :
    subdiffBody L hL x =
      ⟨subdiff L x, subdiff_convex L x, subdiff_isCompact hL x, subdiff_nonempty hL x⟩ :=
  rfl

/-- Underlying carrier set of `subdiffBody L hL x` is `subdiff L x`. -/
@[simp, grind =]
lemma coe_subdiffBody (L : E → ℝ) (hL : ConvexOn ℝ univ L) (x : E) :
    (subdiffBody L hL x : Set E) = subdiff L x :=
  rfl

/-- Membership in `subdiffBody L hL x` coincides with membership in `subdiff L x`. -/
@[simp, grind =]
lemma mem_subdiffBody_iff {L : E → ℝ} {hL : ConvexOn ℝ univ L} {x y : E} :
    y ∈ subdiffBody L hL x ↔ y ∈ subdiff L x :=
  Iff.rfl

/-- **Upper semi-continuity of the subdifferential mapping**: $x \mapsto \partial L(x)$ is
Hausdorff upper semi-continuous on $E$. -/
theorem hausdorffUpperSemicontinuous_subdiff {L : E → ℝ} (hL : ConvexOn ℝ univ L) :
    HausdorffUpperSemicontinuous (fun x ↦ (subdiffBody L hL x).toNonemptyCompacts) := by
  intro ε hε x₀
  by_contra hno
  push Not at hno
  have hex : ∀ n : ℕ, ∃ x : E, dist x x₀ < 1 / ((n : ℝ) + 1) ∧
      ∃ y ∈ subdiff L x,
        y ∉ Metric.thickening ε ((subdiffBody L hL x₀).toNonemptyCompacts : Set E) := fun n ↦ by
    simpa [Set.not_subset] using hno (1 / ((n : ℝ) + 1)) (by positivity)
  choose x hx_dist y hy_mem hy_notMem using hex
  have hx_tendsto : Tendsto x atTop (𝓝 x₀) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
    refine Filter.eventually_atTop.2 ⟨N, fun n hn ↦ ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
    exact lt_of_lt_of_le (hx_dist n) (h1.trans (by simpa [one_div] using hN.le))
  have hcont : Continuous L := continuous_of_convexOn_univ hL
  obtain ⟨B, hB⟩ := (isCompact_closedBall x₀ 2).exists_bound_of_continuousOn hcont.continuousOn
  set B₀ : ℝ := max B 0
  have hy_bdd : ∀ n : ℕ, y n ∈ closedBall (0 : E) (2 * B₀) := by
    intro n
    rw [mem_closedBall, dist_zero_right]
    have hx_le1 : dist (x n) x₀ ≤ 1 := by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) n]
      exact le_trans (hx_dist n).le h1
    have hnorm := norm_le_of_mem_subdiff hL (hy_mem n) zero_lt_one
    have hbdd : BddAbove ((fun h : E ↦ L (x n + h) - L (x n)) '' closedBall 0 1) :=
      ((isCompact_closedBall (0 : E) 1).image (by fun_prop)).bddAbove
    have hsup_le : sSup ((fun h : E ↦ L (x n + h) - L (x n)) '' closedBall 0 1) ≤ 2 * B₀ := by
      refine csSup_le ⟨0, ⟨0, mem_closedBall_self zero_le_one, by simp⟩⟩ ?_
      rintro _ ⟨h, hh, rfl⟩
      have hxn2 : x n ∈ closedBall x₀ 2 := by
        rw [mem_closedBall]; linarith
      have hxnh2 : x n + h ∈ closedBall x₀ 2 := by
        rw [mem_closedBall] at hh ⊢
        calc dist (x n + h) x₀ ≤ dist (x n + h) (x n) + dist (x n) x₀ := dist_triangle _ _ _
          _ = ‖h‖ + dist (x n) x₀ := by simp [dist_eq_norm]
          _ ≤ 1 + 1 := by linarith [show ‖h‖ ≤ 1 by simpa [dist_zero_right] using hh]
          _ = 2 := by norm_num
      have h1 : |L (x n + h)| ≤ B₀ := (hB (x n + h) hxnh2).trans (le_max_left B 0)
      have h2 : |L (x n)| ≤ B₀ := (hB (x n) hxn2).trans (le_max_left B 0)
      linarith [le_abs_self (L (x n + h)), neg_le_abs (L (x n))]
    linarith
  obtain ⟨y₀, -, φ, hφ_mono, hyφ_tendsto⟩ :=
    (isCompact_closedBall (0 : E) (2 * B₀)).tendsto_subseq hy_bdd
  have hy₀_mem : y₀ ∈ subdiff L x₀ := by
    rw [mem_subdiff_iff]
    intro z
    have hstep : ∀ n : ℕ, L (x (φ n)) + ⟪z - x (φ n), y (φ n)⟫ ≤ L z :=
      fun n ↦ (mem_subdiff_iff.1 (hy_mem (φ n))) z
    have hlim : Tendsto (fun n : ℕ ↦ L (x (φ n)) + ⟪z - x (φ n), y (φ n)⟫)
        atTop (𝓝 (L x₀ + ⟪z - x₀, y₀⟫)) :=
      (hcont.continuousAt.tendsto.comp (hx_tendsto.comp hφ_mono.tendsto_atTop)).add
        ((tendsto_const_nhds.sub (hx_tendsto.comp hφ_mono.tendsto_atTop)).inner hyφ_tendsto)
    exact le_of_tendsto_of_tendsto hlim tendsto_const_nhds (Filter.Eventually.of_forall hstep)
  have hthick_nhds : Metric.thickening ε ((subdiffBody L hL x₀).toNonemptyCompacts : Set E) ∈
      𝓝 y₀ :=
    Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hε _ hy₀_mem)
  obtain ⟨n, hn⟩ := (hyφ_tendsto.eventually hthick_nhds).exists
  exact hy_notMem (φ n) hn

/-- **Borel measurability of the Steiner subgradient selector**: for any finite convex function
$L : E \to \mathbb{R}$, $x \mapsto \mathrm{St}(\partial L(x))$ is Borel measurable. -/
theorem measurable_steinerPoint_subdiffBody [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ} (hL : ConvexOn ℝ univ L) :
    Measurable (fun x : E ↦ steinerPoint (subdiffBody L hL x)) := by
  let _ : MeasurableSpace (NonemptyCompacts E) := borel (NonemptyCompacts E)
  have _ : BorelSpace (NonemptyCompacts E) := ⟨rfl⟩
  let _ : MeasurableSpace (ConvexBody E) := borel (ConvexBody E)
  have _ : BorelSpace (ConvexBody E) := ⟨rfl⟩
  have hmeas_nc :
      @Measurable E (NonemptyCompacts E) _ (borel (NonemptyCompacts E))
        (fun x : E ↦ (subdiffBody L hL x).toNonemptyCompacts) :=
    measurable_of_hausdorffUpperSemicontinuous (hausdorffUpperSemicontinuous_subdiff hL)
  have hmeas_cb : Measurable (subdiffBody L hL) :=
    ConvexBody.isClosedEmbedding_toNonemptyCompacts.measurableEmbedding.measurable_comp_iff.1
      hmeas_nc
  exact (continuous_steinerPoint (E := E)).measurable.comp hmeas_cb

/-- **Proposition 3.1** (`Orlicz-norms6-Revision2.tex:279–281, 391–401`): for any finite convex
function $L : E \to \mathbb{R}$ on a finite-dimensional real inner product space, there exists a
Borel measurable map $y : E \to E$ such that $y(x) \in \partial L(x)$ for every $x \in E$. -/
theorem exists_measurable_subdiff [MeasurableSpace E] [BorelSpace E]
    {L : E → ℝ} (hL : ConvexOn ℝ univ L) :
    ∃ y : E → E, Measurable y ∧ ∀ x : E, y x ∈ subdiff L x :=
  ⟨fun x ↦ steinerPoint (subdiffBody L hL x),
    measurable_steinerPoint_subdiffBody hL,
    fun x ↦ steinerPoint_mem (subdiffBody L hL x)⟩

end SubdiffBody

section IntrinsicBarycenter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Intrinsic uniform-distribution barycenter** $b(s) = |s|^{-1} \int_s z\,dm_s(z)$ of a subset
$s \subseteq E$, integrated against the normalized $d$-dimensional Euclidean Hausdorff measure
$\mu_{\mathrm{HE}}[d]$ on $\mathrm{aff}(s)$ where $d = \dim_{\mathbb{R}} \mathrm{vectorSpan}(s)$
(`Orlicz-norms6-Revision2.tex:287–291, 396`). -/
@[expose] noncomputable def intrinsicBarycenter (s : Set E) : E :=
  ⨍ z in s, z ∂μHE[Module.finrank ℝ (vectorSpan ℝ s)]

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `intrinsicBarycenter`. -/
lemma intrinsicBarycenter_def (s : Set E) :
    intrinsicBarycenter s = ⨍ z in s, z ∂μHE[Module.finrank ℝ (vectorSpan ℝ s)] :=
  rfl

/-- **Subdifferential Lebesgue barycenter** (eq. (3.1), `Orlicz-norms6-Revision2.tex:287`):
$y(x) = |\partial L(x)|^{-1} \int_{\partial L(x)} z\,dm_x(z)$, where $m_x$ is the uniform
distribution on $\partial L(x)$ in its affine span ($m_x = \delta_{y_0}$ when
$\partial L(x) = \{y_0\}$). -/
@[expose] noncomputable def subdiffBarycenter (L : E → ℝ) (x : E) : E :=
  intrinsicBarycenter (subdiff L x)

omit [FiniteDimensional ℝ E] in
/-- Definitional unfolding of `subdiffBarycenter`. -/
lemma subdiffBarycenter_def (L : E → ℝ) (x : E) :
    subdiffBarycenter L x = intrinsicBarycenter (subdiff L x) :=
  rfl

private lemma euclideanHausdorffMeasure_convexBody_ne_zero_and_lt_top (C : ConvexBody E) :
    μHE[Module.finrank ℝ (vectorSpan ℝ (C : Set E))] (C : Set E) ≠ 0 ∧
      μHE[Module.finrank ℝ (vectorSpan ℝ (C : Set E))] (C : Set E) < ⊤ := by
  set s : Set E := (C : Set E)
  let A : AffineSubspace ℝ E := affineSpan ℝ s
  have hdir : A.direction = vectorSpan ℝ s := direction_affineSpan ℝ s
  obtain ⟨p₀, hp₀⟩ := C.nonempty
  let q₀ : A := ⟨p₀, subset_affineSpan ℝ s hp₀⟩
  have : Nonempty A := ⟨q₀⟩
  let S₀ : Set A.direction := IsometryEquiv.vaddConst q₀ ⁻¹' (((↑) : A → E) ⁻¹' s)
  have hmem_S₀ : ∀ v : A.direction, v ∈ S₀ ↔ (v : E) + p₀ ∈ s := fun v ↦ by
    simp [S₀, q₀]
  have hmeas_eq : μHE[Module.finrank ℝ (vectorSpan ℝ s)] s = MeasureTheory.volume S₀ := by
    rw [← hdir,
      ← AffineSubspace.euclideanHausdorffMeasure_preimage_coe_of_subset
        (Module.finrank ℝ A.direction) (subset_affineSpan ℝ s),
      EuclideanGeometry.euclideanHausdorffMeasure_eq q₀,
      Measure.map_apply (IsometryEquiv.vaddConst q₀).continuous.measurable
        (C.isClosed.measurableSet.preimage continuous_subtype_val.measurable)]
  rw [hmeas_eq]
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 C.isCompact.isBounded
  have hS₀_bdd : Bornology.IsBounded S₀ := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨B + ‖p₀‖, fun v hv ↦ ?_⟩
    have hvE : ‖(v : E) + p₀‖ ≤ B := hB ((v : E) + p₀) ((hmem_S₀ v).1 hv)
    calc ‖v‖ = ‖((v : E) + p₀) - p₀‖ := by simp
      _ ≤ ‖(v : E) + p₀‖ + ‖p₀‖ := norm_sub_le _ _
      _ ≤ B + ‖p₀‖ := by linarith
  have hS₀_conv : Convex ℝ S₀ := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab
    rw [hmem_S₀] at hv₁ hv₂ ⊢
    have hlin : ((a • v₁ + b • v₂ : A.direction) : E) + p₀ =
        a • ((v₁ : E) + p₀) + b • ((v₂ : E) + p₀) := by
      calc ((a • v₁ + b • v₂ : A.direction) : E) + p₀
          = a • (v₁ : E) + b • (v₂ : E) + (a + b) • p₀ := by simp [hab]
        _ = a • ((v₁ : E) + p₀) + b • ((v₂ : E) + p₀) := by
            rw [add_smul, smul_add, smul_add]; abel
    rw [hlin]
    exact C.convex hv₁ hv₂ ha hb hab
  have h0_mem : (0 : A.direction) ∈ S₀ := by
    rw [hmem_S₀, Submodule.coe_zero, zero_add]
    exact hp₀
  have hvspan_top : vectorSpan ℝ S₀ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨w, hw⟩ -
    rw [hdir] at hw
    refine Submodule.span_induction
      (p := fun x hx ↦ (⟨x, hdir.symm ▸ hx⟩ : A.direction) ∈ vectorSpan ℝ S₀) ?_ ?_ ?_ ?_ hw
    · rintro z ⟨x, hx, y, hy, rfl⟩
      let vx : A.direction := ⟨x - p₀, hdir.symm ▸ vsub_mem_vectorSpan ℝ hx hp₀⟩
      let vy : A.direction := ⟨y - p₀, hdir.symm ▸ vsub_mem_vectorSpan ℝ hy hp₀⟩
      have hvx : vx ∈ S₀ := by simp [hmem_S₀, vx, sub_add_cancel, hx]
      have hvy : vy ∈ S₀ := by simp [hmem_S₀, vy, sub_add_cancel, hy]
      have hsub : vx - vy = ⟨x -ᵥ y, hdir.symm ▸ vsub_mem_vectorSpan ℝ hx hy⟩ := by
        ext; simp [vx, vy, vsub_eq_sub]
      rw [← hsub]
      exact vsub_mem_vectorSpan ℝ hvx hvy
    · exact zero_mem _
    · intro x y _ _ hx hy; exact add_mem hx hy
    · intro c x _ hx; exact Submodule.smul_mem _ c hx
  have hspan_top : affineSpan ℝ S₀ = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv_dir : v -ᵥ (0 : A.direction) ∈ (affineSpan ℝ S₀).direction := by
      rw [direction_affineSpan ℝ S₀, hvspan_top]
      trivial
    simpa using AffineSubspace.vadd_mem_of_mem_direction hv_dir (subset_affineSpan ℝ S₀ h0_mem)
  obtain ⟨u₀, hu₀⟩ := hS₀_conv.interior_nonempty_iff_affineSpan_eq_top.2 hspan_top
  have hint_pos : 0 < MeasureTheory.volume (interior S₀) :=
    isOpen_interior.measure_pos MeasureTheory.volume ⟨u₀, hu₀⟩
  exact ⟨((hint_pos.trans_le (measure_mono interior_subset)).ne'), hS₀_bdd.measure_lt_top⟩

/-- For every convex body $C \subseteq E$, its intrinsic uniform barycenter belongs to $C$. -/
theorem intrinsicBarycenter_mem (C : ConvexBody E) :
    intrinsicBarycenter (C : Set E) ∈ (C : Set E) := by
  obtain ⟨hne, hlt⟩ := euclideanHausdorffMeasure_convexBody_ne_zero_and_lt_top C
  set μ := (μHE[Module.finrank ℝ (vectorSpan ℝ (C : Set E))] : Measure E)
  have _ : IsFiniteMeasure (μ.restrict (C : Set E)) := ⟨by simp [hlt]⟩
  obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 C.isCompact.isBounded
  have hint : IntegrableOn id (C : Set E) μ := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
    rw [ae_restrict_iff' C.isClosed.measurableSet]
    exact Filter.Eventually.of_forall fun z hz ↦ hB z hz
  exact C.convex.set_average_mem C.isClosed hne hlt.ne
    (ae_restrict_mem C.isClosed.measurableSet) hint

/-- For every finite convex function $L : E \to \mathbb{R}$ and $x \in E$, the subdifferential
barycenter (3.1) belongs to $\partial L(x)$. -/
theorem subdiffBarycenter_mem_subdiff {L : E → ℝ} (hL : ConvexOn ℝ univ L) (x : E) :
    subdiffBarycenter L x ∈ subdiff L x :=
  intrinsicBarycenter_mem (subdiffBody L hL x)

/-- On a singleton $\{y_0\}$, the intrinsic uniform barycenter equals $y_0$ (matching
$m_x = \delta_{y_0}$ when $\partial L(x) = \{y_0\}$, `Orlicz-norms6-Revision2.tex:292–293`). -/
theorem intrinsicBarycenter_singleton (y₀ : E) :
    intrinsicBarycenter ({y₀} : Set E) = y₀ :=
  mem_singleton_iff.1 (intrinsicBarycenter_mem (ConvexBody.singleton y₀))

/-- At any Fréchet differentiability point $x$ of a finite convex function $L$, the subdifferential
barycenter (3.1) equals $\nabla L(x)$. -/
theorem subdiffBarycenter_eq_gradient_of_differentiableAt {L : E → ℝ} (hL : ConvexOn ℝ univ L)
    {x : E} (hd : DifferentiableAt ℝ L x) :
    subdiffBarycenter L x = gradient L x := by
  rw [subdiffBarycenter_def, (differentiableAt_iff_subdiff_singleton hL x).1 hd,
    intrinsicBarycenter_singleton]

/-- Whenever $s \subseteq E$ has positive ambient Lebesgue measure ($0 < \mathrm{vol}(s)$), its
affine span is all of $E$ and `intrinsicBarycenter s` coincides with the ambient Lebesgue average
`⨍ z in s, z ∂volume`. -/
theorem intrinsicBarycenter_eq_average_volume_of_volume_pos {s : Set E}
    (hvol : 0 < MeasureTheory.volume s) :
    intrinsicBarycenter s = ⨍ z in s, z ∂MeasureTheory.volume := by
  have hspan : affineSpan ℝ s = ⊤ := by
    by_contra hne
    have hzero : MeasureTheory.volume (affineSpan ℝ s : Set E) = 0 :=
      Measure.addHaar_affineSubspace MeasureTheory.volume (affineSpan ℝ s) hne
    exact (hvol.trans_le (measure_mono (subset_affineSpan ℝ s))).ne' hzero
  have hvspan : vectorSpan ℝ s = ⊤ := by
    rw [← direction_affineSpan, hspan, AffineSubspace.direction_top]
  rw [intrinsicBarycenter_def, hvspan, finrank_top,
    InnerProductSpace.euclideanHausdorffMeasure_eq_volume]

/-- Whenever $\partial L(x)$ has positive ambient Lebesgue measure, the subdifferential barycenter
(3.1) coincides with the ambient Lebesgue average `⨍ z in subdiff L x, z ∂volume`. -/
theorem subdiffBarycenter_eq_average_volume_of_volume_pos {L : E → ℝ} {x : E}
    (hvol : 0 < MeasureTheory.volume (subdiff L x)) :
    subdiffBarycenter L x = ⨍ z in subdiff L x, z ∂MeasureTheory.volume :=
  intrinsicBarycenter_eq_average_volume_of_volume_pos hvol

end IntrinsicBarycenter

section PlanarOrdinateIntegrals

/-- Fubini evaluation of planar Lebesgue area and first moments over the ordinate region
$\{z \in \mathbb{R}^2 \mid 0 \le z_0 \le 1,\ 0 \le z_1 \le g(z_0)\}$ for continuous $g \ge 0$. -/
lemma planar_ordinate_volume_and_integrals {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) :=
      {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ g (z 0)}
    MeasureTheory.volume.real S = (∫ t in (0 : ℝ)..1, g t) ∧
      (∫ z in S, z 0 ∂MeasureTheory.volume) = (∫ t in (0 : ℝ)..1, t * g t) ∧
      (∫ z in S, z 1 ∂MeasureTheory.volume) = (∫ t in (0 : ℝ)..1, g t ^ 2 / 2) := by
  intro S
  let equiv2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.piFinTwo fun _ : Fin 2 ↦ ℝ)
  have hmp : MeasurePreserving equiv2 MeasureTheory.volume
      (MeasureTheory.volume.prod MeasureTheory.volume) :=
    (PiLp.volume_preserving_ofLp (Fin 2)).trans (volume_preserving_piFinTwo fun _ : Fin 2 ↦ ℝ)
  let P : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ g p.1}
  have hP_closed : IsClosed P :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (hg_cont.comp continuous_fst))))
  have hpre : equiv2 ⁻¹' P = S := by
    ext z
    simp [equiv2, P, S]
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont.continuousOn
  have hP_bdd : Bornology.IsBounded P := by
    rw [isBounded_iff_forall_norm_le]
    refine ⟨max 1 M + 1, ?_⟩
    rintro ⟨t, u⟩ ⟨ht0, ht1, hu0, hug⟩
    have hgt : |g t| ≤ M := hM t ⟨ht0, ht1⟩
    rw [Prod.norm_mk, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ht0, abs_of_nonneg hu0]
    refine max_le ?_ ?_
    · linarith [le_max_left 1 M]
    · linarith [le_abs_self (g t), le_max_right 1 M]
  have hP_fin : (MeasureTheory.volume.prod MeasureTheory.volume) P < ⊤ := hP_bdd.measure_lt_top
  have hfubini : ∀ f : ℝ × ℝ → ℝ, Continuous f →
      (∫ p in P, f p ∂(MeasureTheory.volume.prod MeasureTheory.volume)) =
        ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..g t, f (t, u) := by
    intro f hf
    have hf_int : Integrable (P.indicator f) (MeasureTheory.volume.prod MeasureTheory.volume) := by
      rw [integrable_indicator_iff hP_closed.measurableSet]
      exact hf.continuousOn.integrableOn_compact
        (isCompact_iff_isClosed_bounded.2 ⟨hP_closed, hP_bdd⟩)
    rw [← integral_indicator hP_closed.measurableSet, MeasureTheory.integral_prod _ hf_int]
    have hslice : ∀ t : ℝ, (∫ u : ℝ, P.indicator f (t, u)) =
        (Icc (0 : ℝ) 1).indicator (fun t ↦ ∫ u in (0 : ℝ)..g t, f (t, u)) t := by
      intro t
      by_cases ht : t ∈ Icc (0 : ℝ) 1
      · rw [indicator_of_mem ht]
        have hgt0 : 0 ≤ g t := hg_nonneg t ht
        have hind : (fun u : ℝ ↦ P.indicator f (t, u)) =
            (Icc (0 : ℝ) (g t)).indicator (fun u ↦ f (t, u)) := by
          ext u
          by_cases hu : u ∈ Icc (0 : ℝ) (g t)
          · have hp : (t, u) ∈ P := ⟨ht.1, ht.2, hu.1, hu.2⟩
            rw [indicator_of_mem hp, indicator_of_mem hu]
          · have hp : (t, u) ∉ P := fun h ↦ hu ⟨h.2.2.1, h.2.2.2⟩
            rw [indicator_of_notMem hp, indicator_of_notMem hu]
        rw [hind, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
          ← intervalIntegral.integral_of_le hgt0]
      · rw [indicator_of_notMem ht]
        have hind : (fun u : ℝ ↦ P.indicator f (t, u)) = 0 := by
          ext u
          have hp : (t, u) ∉ P := fun h ↦ ht ⟨h.1, h.2.1⟩
          simp [hp]
        simp [hind]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
  have hvol : MeasureTheory.volume.real S = ∫ t in (0 : ℝ)..1, g t := by
    have h1 := hfubini (fun _ ↦ (1 : ℝ)) continuous_const
    rw [setIntegral_const, smul_eq_mul, mul_one] at h1
    have hmp_vol : MeasureTheory.volume.real S =
        (MeasureTheory.volume.prod MeasureTheory.volume).real P := by
      simp [MeasureTheory.measureReal_def, ← hpre,
        hmp.measure_preimage hP_closed.measurableSet.nullMeasurableSet]
    rw [hmp_vol, h1]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    simp
  have hint0 : (∫ z in S, z 0 ∂MeasureTheory.volume) = ∫ t in (0 : ℝ)..1, t * g t := by
    have h := hmp.setIntegral_preimage_emb equiv2.measurableEmbedding (fun p : ℝ × ℝ ↦ p.1) P
    rw [hpre] at h
    calc (∫ z in S, z 0 ∂MeasureTheory.volume)
        = ∫ z in S, (equiv2 z).1 ∂MeasureTheory.volume := rfl
      _ = ∫ p in P, p.1 ∂(MeasureTheory.volume.prod MeasureTheory.volume) := h
      _ = ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..g t, t := hfubini Prod.fst continuous_fst
      _ = ∫ t in (0 : ℝ)..1, t * g t := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp [mul_comm]
  have hint1 : (∫ z in S, z 1 ∂MeasureTheory.volume) = ∫ t in (0 : ℝ)..1, g t ^ 2 / 2 := by
    have h := hmp.setIntegral_preimage_emb equiv2.measurableEmbedding (fun p : ℝ × ℝ ↦ p.2) P
    rw [hpre] at h
    calc (∫ z in S, z 1 ∂MeasureTheory.volume)
        = ∫ z in S, (equiv2 z).2 ∂MeasureTheory.volume := rfl
      _ = ∫ p in P, p.2 ∂(MeasureTheory.volume.prod MeasureTheory.volume) := h
      _ = ∫ t in (0 : ℝ)..1, ∫ u in (0 : ℝ)..g t, u := hfubini Prod.snd continuous_snd
      _ = ∫ t in (0 : ℝ)..1, g t ^ 2 / 2 := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          rw [integral_id]
          ring
  exact ⟨hvol, hint0, hint1⟩

/-- Right-triangle family $K_\varepsilon = \mathrm{conv}\{(0, 0), (1, 0), (1, \varepsilon)\}$ in
$\mathbb{R}^2$, degenerating at $\varepsilon = 0$ to the horizontal segment
$[0, 1] \times \{0\}$. -/
private noncomputable def rightTriangleBody (ε : ℝ) : ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := convexHull ℝ
    ({0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, ε]} : Set (EuclideanSpace ℝ (Fin 2)))
  convex' := convex_convexHull ℝ _
  isCompact' := by
    have hfin : ({0, WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, ε]} :
        Set (EuclideanSpace ℝ (Fin 2))).Finite :=
      ((Set.finite_singleton _).insert _).insert _
    exact hfin.isCompact_convexHull ℝ
  nonempty' := convexHull_nonempty_iff.2 ⟨0, by simp⟩

private lemma rightTriangleBody_carrier_of_pos {ε : ℝ} (hε : 0 < ε) :
    (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))) =
      {z | 0 ≤ z 0 ∧ z 0 ≤ 1 ∧ 0 ≤ z 1 ∧ z 1 ≤ ε * z 0} := by
  apply Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro z (rfl | rfl | rfl)
      · simp
      · simp [hε.le]
      · simp [hε.le]
    · intro x hx y hy a b ha hb hab
      rcases hx with ⟨hx0, hx1, hx2, hx3⟩
      rcases hy with ⟨hy0, hy1, hy2, hy3⟩
      simp only [mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      refine ⟨by positivity, ?_, by positivity, ?_⟩
      · nlinarith
      · nlinarith
  · intro z ⟨hz0, hz1, hz2, hz3⟩
    have ha : 0 ≤ 1 - z 0 := by linarith
    have hc : 0 ≤ z 1 / ε := div_nonneg hz2 hε.le
    have hb : 0 ≤ z 0 - z 1 / ε := by
      rw [sub_nonneg, div_le_iff₀ hε]
      linarith
    set s12 : ℝ := (1 - z 0) + (z 0 - z 1 / ε) with hs12_def
    have hs12_nonneg : 0 ≤ s12 := add_nonneg ha hb
    rcases eq_or_lt_of_le hs12_nonneg with h0 | hpos
    · have hz0_eq : z 0 = 1 := by linarith [hs12_def]
      have hz1_div : z 1 / ε = 1 := by linarith [hs12_def]
      have hz1_eq : z 1 = ε := by
        calc z 1 = (z 1 / ε) * ε := (div_mul_cancel₀ (z 1) hε.ne').symm
          _ = ε := by rw [hz1_div, one_mul]
      have hz_pt : z = WithLp.toLp 2 ![1, ε] := by
        ext i
        fin_cases i
        · simp [hz0_eq]
        · simp [hz1_eq]
      rw [hz_pt]
      exact subset_convexHull ℝ _ (by simp)
    · have hsum12 : (1 - z 0) / s12 + (z 0 - z 1 / ε) / s12 = 1 := by
        rw [← add_div, ← hs12_def, div_self hpos.ne']
      have hmem12 : ((1 - z 0) / s12) • (0 : EuclideanSpace ℝ (Fin 2)) +
          ((z 0 - z 1 / ε) / s12) • WithLp.toLp 2 ![1, 0] ∈
          (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))) :=
        (rightTriangleBody ε).convex
          (subset_convexHull ℝ _ (by simp))
          (subset_convexHull ℝ _ (by simp))
          (div_nonneg ha hpos.le) (div_nonneg hb hpos.le) hsum12
      have hsum_all : s12 + z 1 / ε = 1 := by rw [hs12_def]; ring
      have hcomb := (rightTriangleBody ε).convex hmem12
        (subset_convexHull ℝ _ (by simp : WithLp.toLp 2 ![1, ε] ∈ _)) hpos.le hc hsum_all
      have hz_eq : s12 • (((1 - z 0) / s12) • (0 : EuclideanSpace ℝ (Fin 2)) +
          ((z 0 - z 1 / ε) / s12) • WithLp.toLp 2 ![1, 0]) +
          (z 1 / ε) • WithLp.toLp 2 ![1, ε] = z := by
        ext i
        fin_cases i
        · simp [mul_div_cancel₀ _ hpos.ne']
        · simp [div_mul_cancel₀ _ hε.ne']
      rwa [hz_eq] at hcomb

private lemma dist_rightTriangleBody_zero_le (ε : ℝ) :
    dist (rightTriangleBody ε) (rightTriangleBody 0) ≤ |ε| := by
  rw [← ConvexBody.hausdorffDist_coe]
  refine Metric.hausdorffDist_le_of_mem_dist (abs_nonneg ε) ?_ ?_
  · intro x hx
    have hsub : (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        {z | ∃ y ∈ (rightTriangleBody 0 : Set (EuclideanSpace ℝ (Fin 2))), dist z y ≤ |ε|} := by
      refine convexHull_min ?_ ?_
      · rintro z (rfl | rfl | rfl)
        · exact ⟨0, subset_convexHull ℝ _ (by simp), by simp⟩
        · exact ⟨WithLp.toLp 2 ![1, 0], subset_convexHull ℝ _ (by simp), by simp⟩
        · refine ⟨WithLp.toLp 2 ![1, 0], subset_convexHull ℝ _ (by simp), ?_⟩
          rw [dist_eq_norm, EuclideanSpace.norm_eq]
          simp [Fin.sum_univ_two, Real.sqrt_sq_eq_abs]
      · rintro x₁ ⟨y₁, hy₁, hd₁⟩ x₂ ⟨y₂, hy₂, hd₂⟩ a b ha hb hab
        refine ⟨a • y₁ + b • y₂, (rightTriangleBody 0).convex hy₁ hy₂ ha hb hab, ?_⟩
        rw [dist_eq_norm] at hd₁ hd₂ ⊢
        calc ‖(a • x₁ + b • x₂) - (a • y₁ + b • y₂)‖
            = ‖a • (x₁ - y₁) + b • (x₂ - y₂)‖ := by
                congr 1; simp only [smul_sub]; abel
          _ ≤ ‖a • (x₁ - y₁)‖ + ‖b • (x₂ - y₂)‖ := norm_add_le _ _
          _ = a * ‖x₁ - y₁‖ + b * ‖x₂ - y₂‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
          _ ≤ a * |ε| + b * |ε| := by gcongr
          _ = |ε| := by linear_combination |ε| * hab
    exact hsub hx
  · intro y hy
    have hsub0 : (rightTriangleBody 0 : Set (EuclideanSpace ℝ (Fin 2))) ⊆
        (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))) := by
      refine convexHull_mono ?_
      rintro z (rfl | rfl | rfl) <;> simp
    exact ⟨y, hsub0 hy, by simp⟩

/-- **Counterexample to Hausdorff continuity of the intrinsic Lebesgue barycenter**
(`Orlicz-norms6-Revision2.tex:394–400`): on $\mathbb{K}_2 = \mathtt{ConvexBody}(\mathbb{R}^2)$,
the intrinsic uniform-distribution barycenter $C \mapsto \mathtt{intrinsicBarycenter}(C)$ (eq.
(3.1)) is not continuous with respect to Hausdorff distance, because the right triangles
$\mathrm{conv}\{(0, 0), (1, 0), (1, \varepsilon)\}$ have first centroid coordinate $2 / 3$ for all
$\varepsilon > 0$ while converging in Hausdorff metric as $\varepsilon \to 0^+$ to the horizontal
segment $[0, 1] \times \{0\}$ whose intrinsic 1D centroid has first coordinate $1 / 2$. -/
theorem not_continuous_intrinsicBarycenter_convexBody :
    ¬ Continuous (fun C : ConvexBody (EuclideanSpace ℝ (Fin 2)) ↦
        intrinsicBarycenter (C : Set (EuclideanSpace ℝ (Fin 2)))) := by
  intro hcont
  have htend_body : Tendsto rightTriangleBody (𝓝[>] 0) (𝓝 (rightTriangleBody 0)) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    exact (dist_rightTriangleBody_zero_le ε).trans_lt (by rw [abs_of_pos hε.1]; exact hε.2)
  have hcoord_pos : ∀ ε : ℝ, 0 < ε →
      (intrinsicBarycenter (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2)))) 0 = 2 / 3 := by
    intro ε hε
    obtain ⟨hvol_real, hint0, -⟩ := planar_ordinate_volume_and_integrals
      (g := fun t ↦ ε * t) (by fun_prop) (fun t ht ↦ mul_nonneg hε.le ht.1)
    rw [← rightTriangleBody_carrier_of_pos hε] at hvol_real hint0
    have hvol_eval : (∫ t in (0 : ℝ)..1, ε * t) = ε / 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]; ring
    have hint0_eval : (∫ t in (0 : ℝ)..1, t * (ε * t)) = ε / 3 := by
      have hcongr : (∫ t in (0 : ℝ)..1, t * (ε * t)) = ∫ t in (0 : ℝ)..1, ε * t ^ 2 :=
        intervalIntegral.integral_congr fun t _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_const_mul, integral_pow]; ring
    rw [hvol_eval] at hvol_real
    rw [hint0_eval] at hint0
    have hvol_pos : 0 < MeasureTheory.volume
        (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))) := by
      by_contra h0
      have hvr0 : MeasureTheory.volume.real
          (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))) = 0 := by
        simp [MeasureTheory.measureReal_def, nonpos_iff_eq_zero.1 (not_lt.1 h0)]
      linarith
    rw [intrinsicBarycenter_eq_average_volume_of_volume_pos hvol_pos, MeasureTheory.average_eq,
      MeasureTheory.measureReal_restrict_apply_univ, hvol_real]
    have hfin : MeasureTheory.volume
        (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))) < ⊤ :=
      (rightTriangleBody ε).isCompact.isBounded.measure_lt_top
    have _ : IsFiniteMeasure (MeasureTheory.volume.restrict
        (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2)))) := ⟨by simp [hfin]⟩
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (rightTriangleBody ε).isCompact.isBounded
    have hint_id : IntegrableOn id (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2)))
        MeasureTheory.volume := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
      rw [ae_restrict_iff' (rightTriangleBody ε).isClosed.measurableSet]
      exact Filter.Eventually.of_forall fun z hz ↦ hB z hz
    have hproj := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integral_comp_comm hint_id
    simp only [PiLp.smul_apply, smul_eq_mul]
    have hproj_eq : (∫ z in (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))), z) 0 =
        ∫ z in (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2))), z 0 := hproj.symm
    rw [hproj_eq, hint0]
    field_simp [hε.ne']
  have hcoord_zero :
      (intrinsicBarycenter (rightTriangleBody 0 : Set (EuclideanSpace ℝ (Fin 2)))) 0 = 1 / 2 := by
    let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let R : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
      (IsometryEquiv.neg _).trans (IsometryEquiv.addLeft e₀)
    have hR_apply : ∀ z : EuclideanSpace ℝ (Fin 2), R z = e₀ - z := fun z ↦ by
      simp [R, sub_eq_add_neg]
    set S₀ : Set (EuclideanSpace ℝ (Fin 2)) :=
      (rightTriangleBody 0 : Set (EuclideanSpace ℝ (Fin 2)))
    set d : ℕ := Module.finrank ℝ (vectorSpan ℝ S₀)
    have hmpR : MeasurePreserving R μHE[d] μHE[d] :=
      R.measurePreserving_euclideanHausdorffMeasure d
    have hR_sub : ∀ z ∈ S₀, R z ∈ S₀ := by
      have haff : S₀ ⊆ R ⁻¹' S₀ := by
        refine convexHull_min ?_ ?_
        · rintro z (rfl | rfl | rfl)
          · change R 0 ∈ S₀
            rw [hR_apply, sub_zero]
            exact subset_convexHull ℝ _ (by simp [e₀])
          · change R e₀ ∈ S₀
            rw [hR_apply, sub_self]
            exact subset_convexHull ℝ _ (by simp)
          · change R e₀ ∈ S₀
            rw [hR_apply, sub_self]
            exact subset_convexHull ℝ _ (by simp)
        · intro x hx y hy a b ha hb hab
          rw [mem_preimage, hR_apply] at hx hy ⊢
          have hlin : e₀ - (a • x + b • y) = a • (e₀ - x) + b • (e₀ - y) := by
            calc e₀ - (a • x + b • y) = (a + b) • e₀ - (a • x + b • y) := by rw [hab, one_smul]
              _ = a • (e₀ - x) + b • (e₀ - y) := by simp [add_smul, smul_sub]; abel
          rw [hlin]
          exact (rightTriangleBody 0).convex hx hy ha hb hab
      exact fun z hz ↦ haff hz
    have hpreR : R ⁻¹' S₀ = S₀ := by
      ext z
      refine ⟨fun hz ↦ ?_, fun hz ↦ hR_sub z hz⟩
      have hzz : R (R z) = z := by simp [hR_apply]
      rw [← hzz]
      exact hR_sub (R z) hz
    obtain ⟨hne, hlt⟩ :=
      euclideanHausdorffMeasure_convexBody_ne_zero_and_lt_top (rightTriangleBody 0)
    have hlt_S₀ : (μHE[d] : Measure (EuclideanSpace ℝ (Fin 2))) S₀ < ⊤ := hlt
    have _ : IsFiniteMeasure ((μHE[d] : Measure (EuclideanSpace ℝ (Fin 2))).restrict S₀) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hlt_S₀⟩
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.1 (rightTriangleBody 0).isCompact.isBounded
    have hint_id : IntegrableOn (fun z ↦ z) S₀ μHE[d] := by
      refine Integrable.of_bound measurable_id.aestronglyMeasurable B ?_
      rw [ae_restrict_iff' (rightTriangleBody 0).isClosed.measurableSet]
      exact Filter.Eventually.of_forall fun z hz ↦ hB z hz
    have hint_eq : (∫ z in S₀, z ∂μHE[d]) = ∫ z in S₀, (e₀ - z) ∂μHE[d] := by
      calc (∫ z in S₀, z ∂μHE[d])
          = ∫ z in R ⁻¹' S₀, R z ∂μHE[d] :=
            (hmpR.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding (fun z ↦ z) S₀).symm
        _ = ∫ z in S₀, (e₀ - z) ∂μHE[d] := by
            rw [hpreR]
            exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ hR_apply z)
    have hmr_pos : 0 < (μHE[d] : Measure (EuclideanSpace ℝ (Fin 2))).real S₀ :=
      ENNReal.toReal_pos hne hlt_S₀.ne
    have hbary_sym : intrinsicBarycenter S₀ = e₀ - intrinsicBarycenter S₀ := by
      have hdef : intrinsicBarycenter S₀ =
          ((μHE[d] : Measure (EuclideanSpace ℝ (Fin 2))).real S₀)⁻¹ • ∫ z in S₀, z ∂μHE[d] := by
        rw [intrinsicBarycenter_def, MeasureTheory.average_eq,
          MeasureTheory.measureReal_restrict_apply_univ]
      rw [hdef]
      conv_lhs => rw [hint_eq]
      rw [integral_sub (integrableOn_const hlt_S₀.ne) hint_id, setIntegral_const, smul_sub,
        smul_smul, inv_mul_cancel₀ hmr_pos.ne', one_smul]
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hbary_sym
    simp only [PiLp.sub_apply, e₀, Matrix.cons_val_zero] at h0
    linarith
  have htend_coord : Tendsto
      (fun ε : ℝ ↦ (intrinsicBarycenter
        (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2)))) 0)
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hc0 : Continuous (fun C : ConvexBody (EuclideanSpace ℝ (Fin 2)) ↦
        (intrinsicBarycenter (C : Set (EuclideanSpace ℝ (Fin 2)))) 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp hcont
    have hc_at : Tendsto
        ((fun C : ConvexBody (EuclideanSpace ℝ (Fin 2)) ↦
          (intrinsicBarycenter (C : Set (EuclideanSpace ℝ (Fin 2)))) 0) ∘ rightTriangleBody)
        (𝓝[>] 0) (𝓝 (1 / 2)) := by
      rw [← hcoord_zero]
      exact hc0.continuousAt.tendsto.comp htend_body
    exact hc_at
  have htend_twothirds : Tendsto
      (fun ε : ℝ ↦ (intrinsicBarycenter
        (rightTriangleBody ε : Set (EuclideanSpace ℝ (Fin 2)))) 0)
      (𝓝[>] 0) (𝓝 (2 / 3)) :=
    tendsto_const_nhds.congr'
      (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ (hcoord_pos ε hε).symm)
  have heq : (1 / 2 : ℝ) = 2 / 3 := tendsto_nhds_unique htend_coord htend_twothirds
  norm_num at heq

end PlanarOrdinateIntegrals

end Section3

end Papers.arxiv_2512_00184
