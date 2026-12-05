
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emre Sahinoglu, Shahin Shahrampour, "Online
   Optimization on Hadamard Manifolds: Curvature Independent Regret Bounds on Horospherically
   Convex Objectives", arXiv:2509.11236, https://arxiv.org/abs/2509.11236. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_11236.HadamardGeometry
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential

/-!
# Busemann Functions and Horospherical Convexity on Hadamard Manifolds

Definitions and fundamental gradient/envelope inequalities for horospherically convex (`h-convex`)
and `μ`-strongly horospherically convex (`μ`-strongly `h-convex`) functions on Hadamard manifolds
(`arXiv:2509.11236v1`, Sections II-B, III, and IV):

* `scaledBusemann`: the scaled Busemann function `B_{y, v}(x)` associated with a basepoint
  `y ∈ M` and tangent vector `v ∈ T_y M` (`B_{y, 0}(x) = 0`, and
  `B_{y, v}(x) = ‖v‖ B_{γ_{y, -v/‖v‖}}(x)` for `v ≠ 0`).
* `scaledBusemann_smul_nonneg`: positive homogeneity `B_{y, c • v}(x) = c B_{y, v}(x)` for
  `c ≥ 0` (used in Theorem 1).
* `neg_scaledBusemann_le`: the CAT(0)/horospherical support inequality
  `-B_{p, w}(x) ≤ (d(Exp_p(-w), p)^2 + d(x, p)^2 - d(x, Exp_p(-w))^2) / 2`
  (Lemma 2 of Criscitiello–Kim 2025, used in Theorem 1).
* `IsHConvex` and `IsStronglyHConvex`, together
  with the Riemannian gradient support theorems `IsHConvex.grad_support` and
  `IsStronglyHConvex.grad_support`, the comparison
  `scaledBusemann_le_stronglyHConvexQuadratic`, the implication `IsStronglyHConvex.isHConvex`, the
  local and global Lipschitz gradient norm bounds `norm_mgradient_le_of_lipschitzOn` and
  `norm_mgradient_le_of_lipschitz`, strong and plain `h-convexity` of the half-squared distance
  `isStronglyHConvex_half_dist_sq` and `isHConvex_half_dist_sq`, Euclidean linear `h-convexity`
  `isHConvex_inner`, and the impossibility result `not_isStronglyHConvex_and_lipschitz` (with
  Euclidean specialization `not_isStronglyHConvex_and_lipschitz_euclidean`).

## Main declarations
* `scaledBusemann`, `scaledBusemann_def`, `scaledBusemann_of_ne_zero`, `scaledBusemann_zero_vec`,
  `scaledBusemann_self`, `scaledBusemann_smul_nonneg`, `scaledBusemann_ge_inner`,
  `neg_scaledBusemann_le`, `scaledBusemann_le_stronglyHConvexQuadratic`.
* `IsHConvex`, `isHConvex_def`, `isHConvex_iff`, `IsHConvex.grad_support`.
* `stronglyHConvexQuadratic`, `stronglyHConvexQuadratic_def`, `IsStronglyHConvex`,
  `isStronglyHConvex_def`, `isStronglyHConvex_iff`, `IsStronglyHConvex.grad_support`,
  `IsStronglyHConvex.isHConvex`.
* `norm_mgradient_le_of_lipschitzOn`, `norm_mgradient_le_of_lipschitz`,
  `isStronglyHConvex_half_dist_sq`, `isHConvex_half_dist_sq`, `isHConvex_inner`,
  `not_isStronglyHConvex_and_lipschitz`, `not_isStronglyHConvex_and_lipschitz_euclidean`.

## Source correspondence
* `prelim.tex` (`arXiv:2509.11236v1`):
  * Definition (`prelim.tex:30-35`, Busemann and scaled Busemann functions): `scaledBusemann`.
  * Definition 1 (`\label{def:h-con}`, `prelim.tex:37-40`): `IsHConvex`.
  * Definition 2 (`\label{def:h-str-con}`, `prelim.tex:45-52`): `stronglyHConvexQuadratic`,
    `IsStronglyHConvex`.
* `theoretical.tex` (`arXiv:2509.11236v1`):
  * Proof of Theorem 1 (`theoretical.tex:58-66`): `IsHConvex.grad_support`,
    `scaledBusemann_smul_nonneg`, `neg_scaledBusemann_le`, `norm_mgradient_le_of_lipschitzOn`,
    `norm_mgradient_le_of_lipschitz`.
  * Proof of Theorem 2 (`theoretical.tex:88`): `IsStronglyHConvex.grad_support`.
  * Assumption 2 vs. Definition 2: `not_isStronglyHConvex_and_lipschitz`,
    `not_isStronglyHConvex_and_lipschitz_euclidean`.
* `numerical.tex` (`arXiv:2509.11236v1`):
  * Section IV-B (`numerical.tex:55`, `1`-strong `h-convexity` of `(1/2) d(x, y)^2`):
    `isStronglyHConvex_half_dist_sq`.
-/

public noncomputable section

open Bundle Filter Function Manifold Metric Set
open TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2509_11236

section Horospherical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [MetricSpace M] [ChartedSpace H M]
  [FiniteDimensional ℝ E] [I.Boundaryless]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M]

/-- The **scaled Busemann function** `B_{y, v} : M → ℝ` associated with `y ∈ M` and
`v ∈ T_y M`: `B_{y, 0}(x) = 0`, and for `v ≠ 0`,
`B_{y, v}(x) = ‖v‖ lim_{t → ∞} (d(Exp_y(-t v / ‖v‖), x) - t)`. -/
def scaledBusemann (y : M) (v : TangentSpace I y) (x : M) : ℝ := by
  classical
  exact if v = 0 then 0
    else ‖v‖ * Metric.busemannRay (unitRayFrom I M y (-(‖v‖⁻¹ • v))) x

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Unfolding lemma for `scaledBusemann`. -/
theorem scaledBusemann_def (y : M) (v : TangentSpace I y) (x : M) :
    scaledBusemann I M y v x =
      @ite ℝ (v = 0) (Classical.propDecidable _) 0
        (‖v‖ * Metric.busemannRay (unitRayFrom I M y (-(‖v‖⁻¹ • v))) x) := by
  unfold scaledBusemann
  rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Evaluation of `scaledBusemann` at a nonzero tangent vector `v ≠ 0`. -/
theorem scaledBusemann_of_ne_zero (y : M) {v : TangentSpace I y} (hv : v ≠ 0) (x : M) :
    scaledBusemann I M y v x =
      ‖v‖ * Metric.busemannRay (unitRayFrom I M y (-(‖v‖⁻¹ • v))) x := by
  classical
  rw [scaledBusemann_def]
  exact ite_eq_right_iff.mpr fun h ↦ (hv h).elim

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
@[simp]
theorem scaledBusemann_zero_vec (y x : M) :
    scaledBusemann I M y 0 x = 0 := by
  classical
  rw [scaledBusemann_def]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

@[simp]
theorem scaledBusemann_self (y : M) (v : TangentSpace I y) :
    scaledBusemann I M y v y = 0 := by
  by_cases hv : v = 0
  · subst hv
    exact scaledBusemann_zero_vec I M y y
  · rw [scaledBusemann_of_ne_zero I M y hv y]
    have hunit : ‖-(‖v‖⁻¹ • v)‖ = 1 := by
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hray := isIsometricRay_unitRayFrom I M y hunit
    have hzero := Metric.busemannRay_apply_zero hray
    rw [unitRayFrom_zero] at hzero
    rw [hzero, mul_zero]

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- **Positive homogeneity of scaled Busemann functions** (`theoretical.tex:62`):
`B_{y, c • v}(x) = c * B_{y, v}(x)` for every `c ≥ 0`. -/
theorem scaledBusemann_smul_nonneg (y : M) (v : TangentSpace I y) (x : M) {c : ℝ}
    (hc : 0 ≤ c) :
    scaledBusemann I M y (c • v) x = c * scaledBusemann I M y v x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp
  · by_cases hv : v = 0
    · simp [hv]
    · have hcv : c • v ≠ 0 := smul_ne_zero hc_pos.ne' hv
      have hnorm : ‖c • v‖ = c * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
      have hdir : ‖c • v‖⁻¹ • (c • v) = ‖v‖⁻¹ • v := by
        rw [hnorm, mul_inv, smul_smul]
        congr 1
        field_simp [hc_pos.ne', norm_ne_zero_iff.mpr hv]
      rw [scaledBusemann_of_ne_zero I M y hcv x, scaledBusemann_of_ne_zero I M y hv x,
        hdir, hnorm, mul_assoc]

/-- Linear lower support bound for scaled Busemann functions along radial geodesics:
`s ⟨v, u⟩ ≤ B_{y, v}(Exp_y(s • u))` for all `s : ℝ` and `u ∈ T_y M`. -/
theorem scaledBusemann_ge_inner (y : M) (v u : TangentSpace I y) (s : ℝ) :
    s * inner ℝ v u ≤ scaledBusemann I M y v (riemannianExp I M y (s • u)) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [scaledBusemann_of_ne_zero I M y hv]
    set r : ℝ := ‖v‖
    have hr : 0 < r := norm_pos_iff.mpr hv
    set w : TangentSpace I y := -(r⁻¹ • v)
    have hw : ‖w‖ = 1 := by
      dsimp [w]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_cancel₀ hr.ne']
    set γ : ℝ → M := unitRayFrom I M y w
    have hray : Metric.IsIsometricRay γ := isIsometricRay_unitRayFrom I M y hw
    set x : M := riemannianExp I M y (s • u)
    have hlim := Metric.tendsto_dist_sub_busemannRay hray x
    have hev : ∀ᶠ t : ℝ in Filter.atTop, -s * inner ℝ w u ≤ dist x (γ t) - t := by
      refine Filter.eventually_atTop.mpr ⟨|s * inner ℝ w u| + 1, fun t ht ↦ ?_⟩
      have ht_nonneg : 0 ≤ t := by linarith [abs_nonneg (s * inner ℝ w u)]
      have ht_sub : 0 ≤ t - s * inner ℝ w u := by
        have := le_abs_self (s * inner ℝ w u)
        linarith
      have hcos := IsHadamardManifold.cosine_law_riemannianExp (I := I) (M := M) y (t • w) (s • u)
      have hcs : |inner ℝ w u| ≤ ‖u‖ := by
        simpa [hw] using abs_real_inner_le_norm w u
      have hcs_sq : (s * inner ℝ w u) ^ 2 ≤ s ^ 2 * ‖u‖ ^ 2 := by
        have h1 : |s * inner ℝ w u| ≤ |s| * ‖u‖ := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left hcs (abs_nonneg s)
        nlinarith [abs_nonneg (s * inner ℝ w u), sq_abs (s * inner ℝ w u), sq_abs s]
      have hnorm_tw : ‖t • w‖ ^ 2 = t ^ 2 := by
        rw [norm_smul, hw, mul_one, Real.norm_of_nonneg ht_nonneg]
      have hnorm_su : ‖s • u‖ ^ 2 = s ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hinner_ts : inner ℝ (t • w) (s • u) = t * s * inner ℝ w u := by
        rw [real_inner_smul_left, real_inner_smul_right]
        ring
      have hsq_le : (t - s * inner ℝ w u) ^ 2 ≤ dist (γ t) x ^ 2 := by
        dsimp [γ, x]
        rw [unitRayFrom_def]
        nlinarith
      have hdist_ge : t - s * inner ℝ w u ≤ dist x (γ t) := by
        rw [dist_comm]
        nlinarith [dist_nonneg (x := γ t) (y := x)]
      linarith
    have hbus : -s * inner ℝ w u ≤ Metric.busemannRay γ x :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
    have hmul := mul_le_mul_of_nonneg_left hbus hr.le
    have hident : r * (-s * inner ℝ w u) = s * inner ℝ v u := by
      dsimp [w]
      rw [inner_neg_left, real_inner_smul_left]
      field_simp [hr.ne']
    linarith

/-- **Horospherical support inequality (Criscitiello–Kim 2025, Lemma 2)** (`theoretical.tex:62-64`):
for any `p, x ∈ M` and `w ∈ T_p M`,
`-B_{p, w}(x) ≤ (d(Exp_p(-w), p)^2 + d(x, p)^2 - d(x, Exp_p(-w))^2) / 2`. -/
theorem neg_scaledBusemann_le (p x : M) (w : TangentSpace I p) :
    -scaledBusemann I M p w x ≤
      (dist (riemannianExp I M p (-w)) p ^ 2 + dist x p ^ 2 -
        dist x (riemannianExp I M p (-w)) ^ 2) / 2 := by
  by_cases hw : w = 0
  · subst hw
    rw [scaledBusemann_zero_vec, neg_zero, neg_zero, riemannianExp_zero, dist_self]
    ring_nf
    exact le_rfl
  · rw [scaledBusemann_of_ne_zero I M p hw]
    set r : ℝ := ‖w‖
    have hr : 0 < r := norm_pos_iff.mpr hw
    set u : TangentSpace I p := -(r⁻¹ • w)
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
        inv_mul_cancel₀ hr.ne']
    set γ : ℝ → M := unitRayFrom I M p u
    have hray : Metric.IsIsometricRay γ := isIsometricRay_unitRayFrom I M p hu
    set z : M := riemannianExp I M p (-w)
    have hγr : γ r = z := by
      dsimp [γ, z, u]
      rw [unitRayFrom_def, smul_neg, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hdist_zp : dist z p = r := by
      dsimp [z]
      rw [dist_comm, IsHadamardManifold.dist_riemannianExp, norm_neg]
    have hlim := Metric.tendsto_dist_sub_busemannRay hray x
    have hev : ∀ᶠ t : ℝ in Filter.atTop,
        (dist x z ^ 2 - dist x p ^ 2) / (2 * r) + r / 2 ≤
          (dist x (γ t) - (t - r)) * ((dist x (γ t) + (t - r)) / (2 * (t - r))) := by
      refine Filter.eventually_atTop.mpr ⟨r + 1, fun t ht ↦ ?_⟩
      have hrt : r < t := by linarith
      have ht_pos : 0 < t := hr.trans hrt
      have htr_pos : 0 < t - r := sub_pos.mpr hrt
      have hdist_pg : dist p (γ t) = t := by
        have h0 : γ 0 = p := unitRayFrom_zero I M p u
        rw [← h0, Metric.isIsometricRay_iff.mp hray le_rfl ht_pos.le,
          zero_sub, abs_neg, abs_of_pos ht_pos]
      set σ : ℝ → M := fun α ↦ γ (α * t)
      have hσ : TauCeti.IsGeodesicSegment σ p (γ t) := by
        refine ⟨?_, ?_, ?_⟩
        · dsimp [σ, γ]
          rw [zero_mul, unitRayFrom_zero]
        · dsimp [σ]
          rw [one_mul]
        · intro α₁ _ α₂ _
          dsimp [σ]
          rw [Metric.isIsometricRay_iff.mp hray
              (mul_nonneg (by linarith [‹α₁ ∈ Icc 0 1›.1]) ht_pos.le)
              (mul_nonneg (by linarith [‹α₂ ∈ Icc 0 1›.1]) ht_pos.le),
            hdist_pg, ← sub_mul, abs_mul, abs_of_pos ht_pos, mul_comm]
      have hσ_rt : σ (r / t) = z := by
        dsimp [σ]
        rw [div_mul_cancel₀ _ ht_pos.ne', hγr]
      let _ : TauCeti.IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
      have hcat := hσ.dist_sq_le x ⟨(div_pos hr ht_pos).le, (div_le_one ht_pos).mpr hrt.le⟩
      rw [hσ_rt, hdist_pg] at hcat
      have hmul_tr :
          (t / r) * dist x z ^ 2 ≤
            ((t - r) / r) * dist x p ^ 2 + dist x (γ t) ^ 2 - (t - r) * t := by
        have h1 := mul_le_mul_of_nonneg_left hcat (div_nonneg ht_pos.le hr.le)
        have hdist_r :
            (t / r) * ((1 - r / t) * dist x p ^ 2 + r / t * dist x (γ t) ^ 2 -
              r / t * (1 - r / t) * t ^ 2) =
            ((t - r) / r) * dist x p ^ 2 + dist x (γ t) ^ 2 - (t - r) * t := by
          field_simp [ht_pos.ne', hr.ne']
        linarith
      have hdiff_sq :
          dist x z ^ 2 + ((t - r) / r) * (dist x z ^ 2 - dist x p ^ 2) + r * (t - r) ≤
            dist x (γ t) ^ 2 - (t - r) ^ 2 := by
        have heq1 : (t / r) * dist x z ^ 2 =
            dist x z ^ 2 + ((t - r) / r) * dist x z ^ 2 := by
          field_simp [hr.ne']
          ring
        have heq2 : (t - r) * t - (t - r) ^ 2 = r * (t - r) := by ring
        linarith
      have hdiv :
          dist x z ^ 2 / (2 * (t - r)) + (dist x z ^ 2 - dist x p ^ 2) / (2 * r) + r / 2 ≤
            (dist x (γ t) ^ 2 - (t - r) ^ 2) / (2 * (t - r)) := by
        have h1 := mul_le_mul_of_nonneg_right hdiff_sq
          (inv_nonneg.mpr (by positivity : (0 : ℝ) < 2 * (t - r)).le)
        have hlhs :
            (dist x z ^ 2 + ((t - r) / r) * (dist x z ^ 2 - dist x p ^ 2) + r * (t - r)) *
              (2 * (t - r))⁻¹ =
            dist x z ^ 2 / (2 * (t - r)) + (dist x z ^ 2 - dist x p ^ 2) / (2 * r) + r / 2 := by
          field_simp [htr_pos.ne', hr.ne']
        have hrhs :
            (dist x (γ t) ^ 2 - (t - r) ^ 2) * (2 * (t - r))⁻¹ =
            (dist x (γ t) ^ 2 - (t - r) ^ 2) / (2 * (t - r)) := by
          ring
        linarith
      have hfac :
          (dist x (γ t) ^ 2 - (t - r) ^ 2) / (2 * (t - r)) =
            (dist x (γ t) - (t - r)) * ((dist x (γ t) + (t - r)) / (2 * (t - r))) := by
        field_simp [htr_pos.ne']
        ring
      have hpos_z : 0 ≤ dist x z ^ 2 / (2 * (t - r)) := by positivity
      linarith
    have hlim_shift :
        Filter.Tendsto (fun t : ℝ ↦ dist x (γ t) - (t - r)) Filter.atTop
          (𝓝 (Metric.busemannRay γ x + r)) := by
      have heq : (fun t : ℝ ↦ dist x (γ t) - (t - r)) =
          (fun t : ℝ ↦ (dist x (γ t) - t) + r) := by
        ext t; ring
      rw [heq]
      exact hlim.add tendsto_const_nhds
    have hlim_ratio :
        Filter.Tendsto (fun t : ℝ ↦ (dist x (γ t) + (t - r)) / (2 * (t - r))) Filter.atTop
          (𝓝 1) := by
      have hzero :
          Filter.Tendsto (fun t : ℝ ↦ (dist x (γ t) - (t - r)) / (2 * (t - r))) Filter.atTop
            (𝓝 0) := by
        have hdenom : Filter.Tendsto (fun t : ℝ ↦ 2 * (t - r)) Filter.atTop Filter.atTop := by
          exact Filter.Tendsto.const_mul_atTop (by norm_num)
            (Filter.tendsto_atTop_add_const_right Filter.atTop (-r) tendsto_id)
        exact hlim_shift.div_atTop hdenom
      have heq : (fun t : ℝ ↦ (dist x (γ t) + (t - r)) / (2 * (t - r))) =ᶠ[Filter.atTop]
          (fun t : ℝ ↦ 1 + (dist x (γ t) - (t - r)) / (2 * (t - r))) := by
        filter_upwards [Filter.eventually_gt_atTop r] with t ht
        have htr : t - r ≠ 0 := sub_ne_zero.mpr ht.ne'
        field_simp [htr]
        ring
      rw [Filter.tendsto_congr' heq]
      simpa using tendsto_const_nhds.add hzero
    have hlim_prod := hlim_shift.mul hlim_ratio
    rw [mul_one] at hlim_prod
    have hbus : (dist x z ^ 2 - dist x p ^ 2) / (2 * r) + r / 2 ≤
        Metric.busemannRay γ x + r :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hlim_prod hev
    have hmul := mul_le_mul_of_nonneg_left hbus hr.le
    have halg : r * ((dist x z ^ 2 - dist x p ^ 2) / (2 * r) + r / 2) =
        (dist x z ^ 2 - dist x p ^ 2 + r ^ 2) / 2 := by
      field_simp [hr.ne']
    rw [hdist_zp]
    linarith

/-- **Definition 1 (h-convex function)** (`prelim.tex:37-40`):
`f : M → ℝ` is horospherically convex (`h-convex`) if at every `y ∈ M` there exists a supporting
tangent vector `v ∈ T_y M` such that `f(x) - f(y) ≥ B_{y, v}(x)` for all `x ∈ M`. -/
def IsHConvex (f : M → ℝ) : Prop :=
  ∀ y : M, ∃ v : TangentSpace I y, ∀ x : M, scaledBusemann I M y v x ≤ f x - f y

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Unfolding lemma for `IsHConvex`. -/
theorem isHConvex_def (f : M → ℝ) :
    IsHConvex I M f =
      ∀ y : M, ∃ v : TangentSpace I y, ∀ x : M, scaledBusemann I M y v x ≤ f x - f y := by
  unfold IsHConvex
  rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
theorem isHConvex_iff {f : M → ℝ} :
    IsHConvex I M f ↔
      ∀ y : M, ∃ v : TangentSpace I y, ∀ x : M, scaledBusemann I M y v x ≤ f x - f y :=
  Iff.rfl

omit [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
private lemma hasDerivAt_comp_riemannianExp_zero_at {f : M → ℝ} {y : M}
    (hf : MDifferentiableAt I 𝓘(ℝ) f y) (u : TangentSpace I y) :
    HasDerivAt (fun s : ℝ ↦ f (riemannianExp I M y (s • u)))
      (inner ℝ (mgradient I f y) u) 0 := by
  set γ : ℝ → M := fun s ↦ riemannianExp I M y (s • u)
  have hγ_smooth : ContMDiffAt 𝓘(ℝ) I ∞ γ 0 :=
    contMDiffAt_riemannianExp_smul_zero (I := I) y u
  have hγ_diff : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0 :=
    hγ_smooth.mdifferentiableAt (by simp)
  have hγ0 : γ 0 = y := by
    dsimp [γ]
    rw [zero_smul, riemannianExp_zero]
  have hf_diff : MDifferentiableAt I 𝓘(ℝ) f (γ 0) := by
    rw [hγ0]; exact hf
  have hd := hasDerivAt_comp_curve (I := I) hf_diff (hasMFDerivAt_curveVelocity hγ_diff)
  have hvel : curveVelocity I γ 0 = u := curveVelocity_riemannianExp_smul_zero (I := I) y u
  rw [inner_mgradient]
  have hcast : mvfderiv I f (γ 0) (curveVelocity I γ 0) = mvfderiv I f y u := by
    generalize hz_def : γ 0 = z at hγ0 hvel ⊢
    cases hγ0
    rw [hvel]
  rwa [hcast] at hd

omit [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Directional derivative of a differentiable function `f : M → ℝ` along the radial geodesic
`s ↦ Exp_y (s • u)` at `s = 0` equals `⟨grad f(y), u⟩`. -/
theorem hasDerivAt_comp_riemannianExp_zero {f : M → ℝ} (hf : MDifferentiable I 𝓘(ℝ) f)
    (y : M) (u : TangentSpace I y) :
    HasDerivAt (fun s : ℝ ↦ f (riemannianExp I M y (s • u)))
      (inner ℝ (mgradient I f y) u) 0 :=
  hasDerivAt_comp_riemannianExp_zero_at I M (hf y) u

/-- **Gradient support characterization of differentiable h-convex functions**
(Criscitiello–Kim 2025, Proposition 2(iii); used in `theoretical.tex:58`):
if `f` is differentiable and `h-convex`, then `f(x) - f(y) ≥ B_{y, grad f(y)}(x)` for all
`x, y ∈ M`. -/
theorem IsHConvex.grad_support {f : M → ℝ} (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    (hf_conv : IsHConvex I M f) (y x : M) :
    scaledBusemann I M y (mgradient I f y) x ≤ f x - f y := by
  obtain ⟨v, hv⟩ := hf_conv y
  suffices hveq : mgradient I f y = v by
    rw [hveq]
    exact hv x
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  set u : TangentSpace I y := mgradient I f y - v
  have hbound (s : ℝ) : s * inner ℝ v u ≤ f (riemannianExp I M y (s • u)) - f y :=
    (scaledBusemann_ge_inner I M y v u s).trans (hv (riemannianExp I M y (s • u)))
  have hd := hasDerivAt_comp_riemannianExp_zero I M hf_diff y u
  have h0 : f (riemannianExp I M y ((0 : ℝ) • u)) = f y := by
    rw [zero_smul, riemannianExp_zero]
  have hpos : inner ℝ v u ≤ inner ℝ (mgradient I f y) u := by
    have hslope := hd.tendsto_slope_zero_right
    simp only [zero_add, h0] at hslope
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, inner ℝ v u ≤ s⁻¹ • (f (riemannianExp I M y (s • u)) - f y) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hs]
      linarith [hbound s]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hslope hev
  have hneg : inner ℝ (mgradient I f y) u ≤ inner ℝ v u := by
    have hslope := hd.tendsto_slope_zero_left
    simp only [zero_add, h0] at hslope
    have hev : ∀ᶠ s : ℝ in 𝓝[<] 0, s⁻¹ • (f (riemannianExp I M y (s • u)) - f y) ≤ inner ℝ v u := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      rw [smul_eq_mul, inv_mul_eq_div, div_le_iff_of_neg hs]
      linarith [hbound s]
    exact le_of_tendsto_of_tendsto hslope tendsto_const_nhds hev
  have heq_inner : inner ℝ (mgradient I f y) u = inner ℝ v u := le_antisymm hneg hpos
  dsimp [u] at heq_inner
  rw [inner_sub_left]
  linarith

/-- The quadratic horospherical lower bound `Q_{y, v}^μ(x)` in Definition 2 (`prelim.tex:49`):
`Q_{y, v}^μ(x) := -‖v‖^2 / (2μ) + (μ / 2) d(Exp_y(-v / μ), x)^2`. -/
def stronglyHConvexQuadratic (μ : ℝ) (y : M) (v : TangentSpace I y) (x : M) : ℝ :=
  -(1 / (2 * μ)) * ‖v‖ ^ 2 + (μ / 2) * dist (riemannianExp I M y (-(1 / μ) • v)) x ^ 2

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Unfolding lemma for `stronglyHConvexQuadratic`. -/
theorem stronglyHConvexQuadratic_def (μ : ℝ) (y : M) (v : TangentSpace I y) (x : M) :
    stronglyHConvexQuadratic I M μ y v x =
      -(1 / (2 * μ)) * ‖v‖ ^ 2 + (μ / 2) * dist (riemannianExp I M y (-(1 / μ) • v)) x ^ 2 := by
  unfold stronglyHConvexQuadratic
  rfl

/-- **Definition 2 (`μ`-strongly h-convex function)** (`prelim.tex:45-52`): `f : M → ℝ` is
`μ`-strongly horospherically convex (`μ > 0`) if at
every `y ∈ M` there exists `v ∈ T_y M` such that `f(x) - f(y) ≥ Q_{y, v}^μ(x)` for all
`x ∈ M`. -/
def IsStronglyHConvex (μ : ℝ) (f : M → ℝ) : Prop :=
  0 < μ ∧ ∀ y : M, ∃ v : TangentSpace I y, ∀ x : M,
    stronglyHConvexQuadratic I M μ y v x ≤ f x - f y

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Unfolding lemma for `IsStronglyHConvex`. -/
theorem isStronglyHConvex_def (μ : ℝ) (f : M → ℝ) :
    IsStronglyHConvex I M μ f =
      (0 < μ ∧ ∀ y : M, ∃ v : TangentSpace I y, ∀ x : M,
        stronglyHConvexQuadratic I M μ y v x ≤ f x - f y) := by
  unfold IsStronglyHConvex
  rfl

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
theorem isStronglyHConvex_iff {μ : ℝ} {f : M → ℝ} :
    IsStronglyHConvex I M μ f ↔
      0 < μ ∧ ∀ y : M, ∃ v : TangentSpace I y, ∀ x : M,
        stronglyHConvexQuadratic I M μ y v x ≤ f x - f y :=
  Iff.rfl

/-- Linear lower bound for `Q_{y, v}^μ` along radial geodesics:
`s ⟨v, u⟩ ≤ Q_{y, v}^μ(Exp_y(s • u))` for `μ > 0`. -/
theorem stronglyHConvexQuadratic_ge_inner {μ : ℝ} (hμ : 0 < μ) (y : M)
    (v u : TangentSpace I y) (s : ℝ) :
    s * inner ℝ v u ≤ stronglyHConvexQuadratic I M μ y v (riemannianExp I M y (s • u)) := by
  rw [stronglyHConvexQuadratic_def]
  have hcos := IsHadamardManifold.cosine_law_riemannianExp (I := I) (M := M) y
    (-(1 / μ) • v) (s • u)
  have hnorm_v : ‖-(1 / μ) • v‖ ^ 2 = (1 / μ) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (one_div_pos.mpr hμ), mul_pow]
  have hnorm_u : ‖s • u‖ ^ 2 = s ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinner : inner ℝ (-(1 / μ) • v) (s • u) = -(s / μ) * inner ℝ v u := by
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  rw [hnorm_v, hnorm_u, hinner] at hcos
  have hmul := mul_le_mul_of_nonneg_left hcos (by positivity : 0 ≤ μ / 2)
  have hpos_sq : 0 ≤ (μ / 2) * (s ^ 2 * ‖u‖ ^ 2) := by positivity
  have hid1 : (μ / 2) * ((1 / μ) ^ 2 * ‖v‖ ^ 2) = (1 / (2 * μ)) * ‖v‖ ^ 2 := by
    field_simp [hμ.ne']
  have hid2 : (μ / 2) * (2 * (-(s / μ) * inner ℝ v u)) = -(s * inner ℝ v u) := by
    field_simp [hμ.ne']
  linarith

/-- **Gradient support characterization of differentiable `μ`-strongly h-convex functions**
(used in `theoretical.tex:88`): if `f` is differentiable and `μ`-strongly `h-convex`, then
`f(x) - f(y) ≥ Q_{y, grad f(y)}^μ(x)` for all `x, y ∈ M`. -/
theorem IsStronglyHConvex.grad_support {μ : ℝ} {f : M → ℝ}
    (hf_diff : MDifferentiable I 𝓘(ℝ) f) (hf_conv : IsStronglyHConvex I M μ f) (y x : M) :
    stronglyHConvexQuadratic I M μ y (mgradient I f y) x ≤ f x - f y := by
  obtain ⟨hμ, hsupp⟩ := hf_conv
  obtain ⟨v, hv⟩ := hsupp y
  suffices hveq : mgradient I f y = v by
    rw [hveq]
    exact hv x
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ)]
  set u : TangentSpace I y := mgradient I f y - v
  have hbound (s : ℝ) : s * inner ℝ v u ≤ f (riemannianExp I M y (s • u)) - f y :=
    (stronglyHConvexQuadratic_ge_inner I M hμ y v u s).trans (hv (riemannianExp I M y (s • u)))
  have hd := hasDerivAt_comp_riemannianExp_zero I M hf_diff y u
  have h0 : f (riemannianExp I M y ((0 : ℝ) • u)) = f y := by
    rw [zero_smul, riemannianExp_zero]
  have hpos : inner ℝ v u ≤ inner ℝ (mgradient I f y) u := by
    have hslope := hd.tendsto_slope_zero_right
    simp only [zero_add, h0] at hslope
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0, inner ℝ v u ≤ s⁻¹ • (f (riemannianExp I M y (s • u)) - f y) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [smul_eq_mul, inv_mul_eq_div, le_div_iff₀ hs]
      linarith [hbound s]
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hslope hev
  have hneg : inner ℝ (mgradient I f y) u ≤ inner ℝ v u := by
    have hslope := hd.tendsto_slope_zero_left
    simp only [zero_add, h0] at hslope
    have hev : ∀ᶠ s : ℝ in 𝓝[<] 0, s⁻¹ • (f (riemannianExp I M y (s • u)) - f y) ≤ inner ℝ v u := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
      rw [smul_eq_mul, inv_mul_eq_div, div_le_iff_of_neg hs]
      linarith [hbound s]
    exact le_of_tendsto_of_tendsto hslope tendsto_const_nhds hev
  have heq_inner : inner ℝ (mgradient I f y) u = inner ℝ v u := le_antisymm hneg hpos
  dsimp [u] at heq_inner
  rw [inner_sub_left]
  linarith

/-- Under local `L`-Lipschitz continuity on an open neighborhood `U` of `y`, the Riemannian
gradient at `y` satisfies `‖grad f(y)‖ ≤ L`. -/
theorem norm_mgradient_le_of_lipschitzOn {f : M → ℝ} {L : ℝ} (hL : 0 ≤ L)
    {U : Set M} (hU : IsOpen U) {y : M} (hy : y ∈ U)
    (hf_diff : MDifferentiableAt I 𝓘(ℝ) f y)
    (hf_lip : ∀ a ∈ U, ∀ b ∈ U, |f a - f b| ≤ L * dist a b) :
    ‖mgradient I f y‖ ≤ L := by
  set g : TangentSpace I y := mgradient I f y
  by_cases hg : g = 0
  · rw [hg, norm_zero]
    exact hL
  · have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg
    have hd := hasDerivAt_comp_riemannianExp_zero_at I M hf_diff g
    have h0 : f (riemannianExp I M y ((0 : ℝ) • g)) = f y := by
      rw [zero_smul, riemannianExp_zero]
    have hslope := hd.tendsto_slope_zero_right
    simp only [zero_add, h0] at hslope
    have hγ_cont : ContinuousAt (fun s : ℝ ↦ riemannianExp I M y (s • g)) 0 :=
      (contMDiffAt_riemannianExp_smul_zero (I := I) y g).continuousAt
    have hev_U : ∀ᶠ s : ℝ in 𝓝[>] 0, riemannianExp I M y (s • g) ∈ U := by
      have hnhds : ∀ᶠ s : ℝ in 𝓝 0, riemannianExp I M y (s • g) ∈ U := by
        refine hγ_cont.tendsto.eventually (hU.mem_nhds ?_)
        rwa [zero_smul, riemannianExp_zero]
      exact hnhds.filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ s : ℝ in 𝓝[>] 0,
        s⁻¹ • (f (riemannianExp I M y (s • g)) - f y) ≤ L * ‖g‖ := by
      filter_upwards [hev_U, self_mem_nhdsWithin] with s hsU (hs : 0 < s)
      have hlip := hf_lip (riemannianExp I M y (s • g)) hsU y hy
      rw [dist_comm, IsHadamardManifold.dist_riemannianExp, norm_smul,
        Real.norm_of_nonneg hs.le] at hlip
      have hle : f (riemannianExp I M y (s • g)) - f y ≤ L * (s * ‖g‖) :=
        (le_abs_self _).trans hlip
      rw [smul_eq_mul, inv_mul_eq_div, div_le_iff₀ hs]
      linarith
    have hinner_le : inner ℝ g g ≤ L * ‖g‖ :=
      le_of_tendsto_of_tendsto hslope tendsto_const_nhds hev
    rw [real_inner_self_eq_norm_sq] at hinner_le
    nlinarith

/-- Under Assumption 2 (`L`-Lipschitz continuity), the Riemannian gradient satisfies
`‖grad f(y)‖ ≤ L` at every point `y ∈ M` (used in `theoretical.tex:66,109`). -/
theorem norm_mgradient_le_of_lipschitz {f : M → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_diff : MDifferentiable I 𝓘(ℝ) f)
    (hf_lip : ∀ x y : M, |f x - f y| ≤ L * dist x y) (y : M) :
    ‖mgradient I f y‖ ≤ L :=
  norm_mgradient_le_of_lipschitzOn I M hL isOpen_univ (mem_univ y) (hf_diff y)
    fun a _ b _ ↦ hf_lip a b

/-- **Strong h-convexity of half-squared distance** (`numerical.tex:55`): for every `y ∈ M`,
`x ↦ (1 / 2) d(x, y)^2` is `1`-strongly `h-convex`. -/
theorem isStronglyHConvex_half_dist_sq (y : M) :
    IsStronglyHConvex I M 1 (fun x ↦ (1 / 2 : ℝ) * dist x y ^ 2) := by
  refine ⟨one_pos, fun z ↦ ⟨-riemannianLog I M z y, fun x ↦ ?_⟩⟩
  rw [stronglyHConvexQuadratic_def]
  have hsmul : -(1 / (1 : ℝ)) • (-riemannianLog I M z y) = riemannianLog I M z y := by
    rw [div_one, neg_smul, smul_neg, neg_neg, one_smul]
  rw [hsmul, riemannianExp_riemannianLog, norm_neg, norm_riemannianLog, dist_comm y x]
  ring_nf
  exact le_rfl

/-- **Impossibility of global Lipschitz continuity together with strong `h-convexity`** on any
nontrivial Hadamard manifold: no `f : M → ℝ` can be simultaneously globally `L`-Lipschitz and
`μ`-strongly `h-convex`. -/
theorem not_isStronglyHConvex_and_lipschitz [Nontrivial M] {μ L : ℝ} {f : M → ℝ}
    (hf_conv : IsStronglyHConvex I M μ f)
    (hf_lip : ∀ x y : M, |f x - f y| ≤ L * dist x y) : False := by
  obtain ⟨hμ, hsupp⟩ := hf_conv
  obtain ⟨p, q, hpq⟩ := exists_pair_ne M
  obtain ⟨v, hv⟩ := hsupp p
  set u : TangentSpace I p := riemannianLog I M p q
  have hr : 0 < ‖u‖ := by
    rw [norm_riemannianLog]
    exact dist_pos.mpr hpq
  set z : M := riemannianExp I M p (-(1 / μ) • v)
  set d : ℝ := dist p z
  set C : ℝ := (1 / (2 * μ)) * ‖v‖ ^ 2
  set M₀ : ℝ := |L|
  set s : ℝ := max 1 (2 * (M₀ + C + M₀ * d + 1) / μ)
  have hs1 : 1 ≤ s := le_max_left _ _
  have hs_pos : 0 < s := lt_of_lt_of_le one_pos hs1
  have hs_mul : M₀ + C + M₀ * d + 1 ≤ (μ / 2) * s := by
    have h2 : 2 * (M₀ + C + M₀ * d + 1) / μ ≤ s := le_max_right _ _
    have hmul := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ μ / 2)
    have hid : (μ / 2) * (2 * (M₀ + C + M₀ * d + 1) / μ) = M₀ + C + M₀ * d + 1 := by
      field_simp [hμ.ne']
    linarith
  have hd_nonneg : 0 ≤ d := dist_nonneg
  have hsd_nonneg : 0 ≤ s + d := by linarith
  set t : ℝ := (s + d) / ‖u‖
  have ht_nonneg : 0 ≤ t := div_nonneg hsd_nonneg hr.le
  set x : M := riemannianExp I M p (t • u)
  have hdist_px : dist p x = s + d := by
    dsimp [x]
    rw [IsHadamardManifold.dist_riemannianExp, norm_smul, Real.norm_of_nonneg ht_nonneg,
      div_mul_cancel₀ _ hr.ne']
  have hdist_zx : s ≤ dist z x := by
    have htri := dist_triangle p z x
    linarith
  have hsq_zx : s ^ 2 ≤ dist z x ^ 2 := by
    nlinarith
  have hquad := hv x
  rw [stronglyHConvexQuadratic_def] at hquad
  have hlower : (μ / 2) * s ^ 2 - C ≤ f x - f p := by
    have hmul := mul_le_mul_of_nonneg_left hsq_zx (by positivity : 0 ≤ μ / 2)
    have hC_eq : -(1 / (2 * μ)) * ‖v‖ ^ 2 = -C := by
      dsimp [C]
      ring
    rw [hC_eq] at hquad
    change -C + (μ / 2) * dist z x ^ 2 ≤ f x - f p at hquad
    linarith
  have hupper : f x - f p ≤ M₀ * (s + d) := by
    have hlip := hf_lip x p
    rw [dist_comm x p, hdist_px] at hlip
    have habs : f x - f p ≤ L * (s + d) := (le_abs_self _).trans hlip
    have hLM : L * (s + d) ≤ M₀ * (s + d) :=
      mul_le_mul_of_nonneg_right (le_abs_self L) hsd_nonneg
    exact habs.trans hLM
  have hC_nonneg : 0 ≤ C := by positivity
  have hM₀_nonneg : 0 ≤ M₀ := abs_nonneg L
  have hgrowth : M₀ * s + C + M₀ * d + 1 ≤ (μ / 2) * s ^ 2 := by
    have h1 : (M₀ + C + M₀ * d + 1) * s ≤ ((μ / 2) * s) * s :=
      mul_le_mul_of_nonneg_right hs_mul hs_pos.le
    have h2 : M₀ * s + (C + M₀ * d + 1) * 1 ≤ M₀ * s + (C + M₀ * d + 1) * s :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hs1 (by positivity))
    linarith
  linarith

/-- For `μ > 0`, the scaled Busemann function is bounded above by the `μ`-strongly `h-convex`
quadratic lower bound: `B_{y, v}(x) ≤ Q_{y, v}^μ(x)`. -/
theorem scaledBusemann_le_stronglyHConvexQuadratic {μ : ℝ} (hμ : 0 < μ) (y : M)
    (v : TangentSpace I y) (x : M) :
    scaledBusemann I M y v x ≤ stronglyHConvexQuadratic I M μ y v x := by
  by_cases hv : v = 0
  · subst hv
    rw [scaledBusemann_zero_vec, stronglyHConvexQuadratic_def, norm_zero, sq, mul_zero,
      mul_zero, zero_add, smul_zero, riemannianExp_zero]
    positivity
  · rw [scaledBusemann_of_ne_zero I M y hv x, stronglyHConvexQuadratic_def]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    set r : ℝ := ‖v‖ / μ
    have hr_nonneg : 0 ≤ r := div_nonneg hv_pos.le hμ.le
    set u : TangentSpace I y := -(‖v‖⁻¹ • v)
    have hu : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le),
        inv_mul_cancel₀ hv_pos.ne']
    have hray : Metric.IsIsometricRay (unitRayFrom I M y u) :=
      isIsometricRay_unitRayFrom I M y hu
    set z : M := riemannianExp I M y (-(1 / μ) • v)
    have hγr : unitRayFrom I M y u r = z := by
      dsimp [z, u]
      rw [unitRayFrom_def, smul_neg, smul_smul, ← neg_smul]
      congr 2
      dsimp [r]
      field_simp [hv_pos.ne', hμ.ne']
    have hbus : Metric.busemannRay (unitRayFrom I M y u) x ≤ dist x z - r := by
      simpa only [hγr] using Metric.busemannRay_le_dist_sub hray x hr_nonneg
    have hmul := mul_le_mul_of_nonneg_left hbus hv_pos.le
    have hsq : 0 ≤ (μ / 2) * (dist z x - ‖v‖ / μ) ^ 2 := by positivity
    have hid :
        -(1 / (2 * μ)) * ‖v‖ ^ 2 + (μ / 2) * dist z x ^ 2 - ‖v‖ * (dist x z - r) =
          (μ / 2) * (dist z x - ‖v‖ / μ) ^ 2 := by
      dsimp [r]
      rw [dist_comm x z]
      field_simp [hμ.ne']
      ring
    linarith

/-- Every `μ`-strongly `h-convex` function on a Hadamard manifold is `h-convex`. -/
theorem IsStronglyHConvex.isHConvex {μ : ℝ} {f : M → ℝ} (hf : IsStronglyHConvex I M μ f) :
    IsHConvex I M f := by
  obtain ⟨hμ, hsupp⟩ := hf
  refine (isHConvex_iff I M).mpr fun y ↦ ?_
  obtain ⟨v, hv⟩ := hsupp y
  exact ⟨v, fun x ↦ (scaledBusemann_le_stronglyHConvexQuadratic I M hμ y v x).trans (hv x)⟩

/-- For every `y ∈ M`, the half-squared distance `x ↦ (1 / 2) d(x, y)^2` is `h-convex`. -/
theorem isHConvex_half_dist_sq (y : M) :
    IsHConvex I M (fun x ↦ (1 / 2 : ℝ) * dist x y ^ 2) :=
  (isStronglyHConvex_half_dist_sq I M y).isHConvex

end Horospherical

section EuclideanImpossibility

/-- Concrete specialization of `not_isStronglyHConvex_and_lipschitz` to
`EuclideanSpace ℝ (Fin 1)`: even on the real line, no function can be both globally `L`-Lipschitz
and `μ`-strongly `h-convex`. -/
theorem not_isStronglyHConvex_and_lipschitz_euclidean
    {μ L : ℝ} {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_conv : IsStronglyHConvex 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      (EuclideanSpace ℝ (Fin 1)) μ f)
    (hf_lip : ∀ x y : EuclideanSpace ℝ (Fin 1), |f x - f y| ≤ L * dist x y) : False :=
  not_isStronglyHConvex_and_lipschitz 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
    (EuclideanSpace ℝ (Fin 1)) hf_conv hf_lip

end EuclideanImpossibility

section EuclideanHConvex

/-- Every linear functional `x ↦ ⟪a, x⟫` on a finite-dimensional real inner product space `E` is
`h-convex` with respect to the flat Hadamard manifold structure `𝓘(ℝ, E)`. -/
theorem isHConvex_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (a : E) :
    IsHConvex 𝓘(ℝ, E) E (fun x ↦ inner ℝ a x) := by
  refine (isHConvex_iff 𝓘(ℝ, E) E).mpr fun y ↦ ?_
  by_cases ha : a = 0
  · subst ha
    refine ⟨0, fun x ↦ ?_⟩
    simp only [scaledBusemann_zero_vec, inner_zero_left, sub_self, le_rfl]
  · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
    set v : TangentSpace 𝓘(ℝ, E) y := (NormedSpace.fromTangentSpace y).symm a
    have hfrom : (NormedSpace.fromTangentSpace y) v = a :=
      (NormedSpace.fromTangentSpace y).apply_symm_apply a
    have hv_norm : ‖v‖ = ‖a‖ := by
      have hinner := inner_mfderiv_riemannianExp_model_space y (0 : TangentSpace 𝓘(ℝ, E) y) v v
      rw [mfderiv_riemannianExp_apply_model_space, hfrom, riemannianExp_zero] at hinner
      have ha_inner : inner ℝ a a = ‖a‖ ^ 2 := real_inner_self_eq_norm_sq a
      have hv_inner : inner ℝ v v = ‖v‖ ^ 2 := real_inner_self_eq_norm_sq v
      have hsq : ‖v‖ ^ 2 = ‖a‖ ^ 2 := (ha_inner.symm.trans (hinner.trans hv_inner)).symm
      nlinarith [norm_nonneg v, norm_nonneg a]
    have hv_ne : v ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv_norm
      exact ha_pos.ne' hv_norm.symm
    refine ⟨v, fun x ↦ ?_⟩
    rw [scaledBusemann_of_ne_zero 𝓘(ℝ, E) E y hv_ne x, hv_norm]
    set u : E := ‖a‖⁻¹ • a
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), inv_mul_cancel₀ ha_pos.ne']
    set γ : ℝ → E := unitRayFrom 𝓘(ℝ, E) E y (-(‖a‖⁻¹ • v))
    have hray : Metric.IsIsometricRay γ := by
      refine isIsometricRay_unitRayFrom 𝓘(ℝ, E) E y ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha_pos.le), hv_norm,
        inv_mul_cancel₀ ha_pos.ne']
    have hbus : Metric.busemannRay γ x ≤ inner ℝ u (x - y) := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      set t : ℝ := max (‖x - y‖ + 1) (‖x - y‖ ^ 2 / (2 * ε) + 1)
      have ht1 : ‖x - y‖ + 1 ≤ t := le_max_left _ _
      have ht2 : ‖x - y‖ ^ 2 / (2 * ε) + 1 ≤ t := le_max_right _ _
      have ht_pos : 0 < t := by linarith [norm_nonneg (x - y)]
      have hle_t := Metric.busemannRay_le_dist_sub hray x ht_pos.le
      have hγt : γ t = y - t • u := by
        dsimp [γ, u]
        rw [unitRayFrom_def, riemannianExp_model_space, map_smul, map_neg, map_smul, hfrom,
          smul_neg, sub_eq_add_neg]
      have hdist_sq : dist x (γ t) ^ 2 =
          ‖x - y‖ ^ 2 + 2 * t * inner ℝ u (x - y) + t ^ 2 := by
        rw [hγt, dist_eq_norm]
        have hsub : x - (y - t • u) = (x - y) + t • u := by abel
        rw [hsub, norm_add_sq_real, norm_smul, hu_norm, mul_one,
          Real.norm_of_nonneg ht_pos.le, real_inner_smul_right, real_inner_comm (x - y) u]
        ring
      have hinner_ge : -‖x - y‖ ≤ inner ℝ u (x - y) := by
        have habs : |inner ℝ u (x - y)| ≤ ‖x - y‖ := by
          simpa [hu_norm] using abs_real_inner_le_norm u (x - y)
        exact (abs_le.mp habs).1
      have hrhs_nonneg : 0 ≤ t + inner ℝ u (x - y) + ε := by linarith
      have hquad : ‖x - y‖ ^ 2 ≤ 2 * t * ε := by
        have h1 : ‖x - y‖ ^ 2 / (2 * ε) ≤ t := by linarith
        rw [div_le_iff₀ (by positivity)] at h1
        linarith
      have hsq_bound : dist x (γ t) ^ 2 ≤ (t + inner ℝ u (x - y) + ε) ^ 2 := by
        nlinarith [sq_nonneg (inner ℝ u (x - y) + ε)]
      have hdist_le : dist x (γ t) ≤ t + inner ℝ u (x - y) + ε := by
        nlinarith [dist_nonneg (x := x) (y := γ t)]
      linarith
    have hmul := mul_le_mul_of_nonneg_left hbus ha_pos.le
    have hid : ‖a‖ * inner ℝ u (x - y) = inner ℝ a x - inner ℝ a y := by
      dsimp [u]
      rw [real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ ha_pos.ne', one_mul, inner_sub_right]
    linarith

end EuclideanHConvex

end Papers.arxiv_2509_11236
