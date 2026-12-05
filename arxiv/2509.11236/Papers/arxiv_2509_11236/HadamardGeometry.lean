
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

public import PaperLib.Dynamics.HomogeneousTeichmullerRigidity.RiemannianCovering
public import PaperLib.Geometry.Metric.Busemann
public import PaperLib.Geometry.Metric.Hadamard
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Sectional.Basic

import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.FirstVariation.Basic
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Corner
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential.VariableBase
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.HopfRinow
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.MetricSegment
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Trajectory
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Comparison
import TauCeti.Geometry.Manifold.Riemannian.Jacobi.Nonsingular
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Scalar

/-!
# Hadamard Manifold Geometry, Cartan–Hadamard Theorem, and Stewart's Inequality

Foundational Riemannian and metric geometry for Hadamard manifolds used in
Sahinoglu–Shahrampour (`arXiv:2509.11236v1`, Section II-B):

* `IsHadamardManifold` (`prelim.tex:21`): complete, connected, simply connected, boundaryless
  `C^∞` Riemannian manifold of nonpositive sectional curvature (`⟨R(u, v)v, u⟩ ≤ 0`), with
  `isHadamardManifold_iff_sectionalCurvature_nonpos` and
  `IsHadamardManifold.sectionalCurvature_nonpos`.
* Cartan–Hadamard global exponential diffeomorphism `hadamardExpDiffeomorph`,
  `IsHadamardManifold.bijective_riemannianExp`, `riemannianExpEquiv`, `isNormalDomain_univ`, and
  the logarithmic map `riemannianLog` with `IsHadamardManifold.dist_riemannianExp`,
  `norm_riemannianLog`, `norm_riemannianLog_sub_le_dist`, `cosine_law_riemannianLog`, and
  `IsHadamardManifold.cosine_law_riemannianExp`.
* Metric geometry: `hadamardLog_add_eq_zero_of_dist_eq_half`,
  `isCATZeroSpace_of_isHadamardManifold` (a theorem, avoiding collision with
  `TauCeti.instIsCATZeroSpace`), `riemannianExp_hadamardLog_eq_catZeroGeodesic`, `unitRayFrom`,
  `geodesicSegmentFromTo`, and Stewart's theorem `stewart_ineq_of_isGeodesicSegment` /
  `stewart_ineq_riemannianExp`.
* Half-squared distance smoothness & gradient (`contMDiff_half_dist_sq`, `mgradient_half_dist_sq`),
  `instIsHadamardManifoldInnerProductSpace` (covering `EuclideanSpace ℝ (Fin d)`), and the curved
  hyperbolic space witness (`isHadamardManifold_upperHalfSpace`,
  `upperHalfSpace_fin_one_hadamard_curved_witness`).

## Source correspondence
* `prelim.tex` (`arXiv:2509.11236v1`):
  * Section II-B (`prelim.tex:20-23`): `IsHadamardManifold`, `hadamardExpDiffeomorph`,
    `riemannianLog`, `unitRayFrom`, `geodesicSegmentFromTo`.
  * Lemma 1 (`\label{lem:stew,eq:stew}`, `prelim.tex:58-75`): `stewart_ineq_of_isGeodesicSegment`,
    `stewart_ineq_riemannianExp`.
-/

public noncomputable section

open Bundle CovariantDerivative Filter Function Manifold Metric Set TauCeti
open TauCeti.Manifold hiding riemannianLog
open scoped ContDiff InnerProductSpace Manifold RealInnerProductSpace Topology

namespace Papers.arxiv_2509_11236

section HadamardClass

/-- A **Hadamard manifold** (`prelim.tex:21`) is a complete, connected, simply connected,
boundaryless `C^∞` Riemannian manifold of nonpositive sectional curvature (`⟨R(u, v)v, u⟩ ≤ 0`
everywhere). -/
class IsHadamardManifold
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
    [CompleteSpace M] : Prop where
  /-- Nonpositive curvature numerator `⟨R(u, v)v, u⟩ ≤ 0` at every point and tangent pair. -/
  nonpos_sectionalCurvature : ∀ (p : M) (u v : TangentSpace I p),
    inner ℝ ((leviCivitaConnection I M).curvatureTensor p u v v) u ≤ 0

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]

/-- Characterization of `IsHadamardManifold` via nonpositive sectional curvature on linearly
independent tangent pairs. -/
theorem isHadamardManifold_iff_sectionalCurvature_nonpos :
    IsHadamardManifold I M ↔
      ∀ (p : M) (u v : TangentSpace I p), LinearIndependent ℝ ![u, v] →
        (leviCivitaConnection I M).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection I) p u v ≤ 0 := by
  refine ⟨fun h p ↦ ((leviCivitaConnection I M).forall_sectionalCurvature_le_iff
      (isMetricCompatible_leviCivitaConnection I) p 0).2 (fun u v ↦ by
        simpa only [zero_mul] using h.nonpos_sectionalCurvature p u v),
    fun h ↦ ⟨fun p u v ↦ by
      simpa only [zero_mul] using ((leviCivitaConnection I M).forall_sectionalCurvature_le_iff
        (isMetricCompatible_leviCivitaConnection I) p 0).1 (h p) u v⟩⟩

/-- On a Hadamard manifold, every tangent two-plane has nonpositive sectional curvature. -/
theorem IsHadamardManifold.sectionalCurvature_nonpos [h : IsHadamardManifold I M]
    (p : M) (u v : TangentSpace I p) (huv : LinearIndependent ℝ ![u, v]) :
    (leviCivitaConnection I M).sectionalCurvature
      (isMetricCompatible_leviCivitaConnection I) p u v ≤ 0 :=
  (isHadamardManifold_iff_sectionalCurvature_nonpos I M).1 h p u v huv

end HadamardClass

section HadamardManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]

omit [ConnectedSpace M] [SimplyConnectedSpace M] in
private lemma contMDiff_riemannianExp_of_complete (p : M) :
    ContMDiff 𝓘(ℝ, TangentSpace I p) I ∞ (riemannianExp I M p) := by
  rw [← contMDiffOn_univ, ← expDomain_eq_univ_of_completeSpace (I := I) p]
  exact contMDiffOn_riemannianExp p

variable [IsHadamardManifold I M]

private lemma norm_le_norm_mfderiv_riemannianExp_of_hadamard (p : M)
    (v w : TangentSpace I p) :
    ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, TangentSpace I p) I (riemannianExp I M p) v w‖ :=
  norm_le_norm_mfderiv_riemannianExp_of_sectionalCurvature_nonpos
    (expDomain_eq_univ_of_completeSpace (I := I) p ▸ mem_univ v)
    (fun _ _ u z huz ↦ IsHadamardManifold.sectionalCurvature_nonpos I M _ u z huz) w

/-- **Cartan–Hadamard global exponential diffeomorphism**: on a Hadamard manifold `M`, for every
base point `p : M`, `Exp_p : T_p M → M` is a global `C^∞` diffeomorphism. -/
def hadamardExpDiffeomorph (p : M) :
    TangentSpace I p ≃ₘ^∞⟮𝓘(ℝ, TangentSpace I p), I⟯ M :=
  expandingDiffeomorph
    (contMDiff_riemannianExp_of_complete I M p)
    (norm_le_norm_mfderiv_riemannianExp_of_hadamard I M p)
    (TauCeti.finrank_tangentSpace (I := I) p)

/-- Evaluating `hadamardExpDiffeomorph` returns the Riemannian exponential map. -/
@[simp]
theorem coe_hadamardExpDiffeomorph (p : M) (v : TangentSpace I p) :
    hadamardExpDiffeomorph I M p v = riemannianExp I M p v :=
  coe_expandingDiffeomorph
    (contMDiff_riemannianExp_of_complete I M p)
    (norm_le_norm_mfderiv_riemannianExp_of_hadamard I M p)
    (TauCeti.finrank_tangentSpace (I := I) p) v

/-- On a Hadamard manifold, the Riemannian exponential map `riemannianExp I M p` is a global
bijection from `TangentSpace I p` onto `M`. -/
theorem IsHadamardManifold.bijective_riemannianExp (p : M) :
    Function.Bijective (riemannianExp I M p) := by
  have hfun : riemannianExp I M p = ⇑(hadamardExpDiffeomorph I M p) :=
    funext fun v ↦ (coe_hadamardExpDiffeomorph I M p v).symm
  rw [hfun]
  exact (hadamardExpDiffeomorph I M p).bijective

/-- The global equivalence between `TangentSpace I p` and `M` induced by `riemannianExp I M p`. -/
def riemannianExpEquiv (p : M) : TangentSpace I p ≃ M :=
  (hadamardExpDiffeomorph I M p).toEquiv

/-- On a Hadamard manifold, the entire tangent space at every point is a normal domain. -/
theorem isNormalDomain_univ (p : M) : IsNormalDomain I M p Set.univ where
  isOpen := isOpen_univ
  zero_mem := mem_univ 0
  starConvex := convex_univ.starConvex (mem_univ 0)
  subset_expDomain := (expDomain_eq_univ_of_completeSpace (I := I) p).symm ▸ subset_univ _
  injOn v _ w _ h := (hadamardExpDiffeomorph I M p).injective (by simpa using h)
  isLocalDiffeomorphOn := by
    rw [← expDomain_eq_univ_of_completeSpace (I := I) p]
    exact isLocalDiffeomorphOn_riemannianExp_of_sectionalCurvature_nonpos
      (fun x u w hli ↦ IsHadamardManifold.sectionalCurvature_nonpos I M x u w hli) p

/-- The **Riemannian logarithmic map** `Log_p : M → T_p M` on a Hadamard manifold, defined as the
inverse of `hadamardExpDiffeomorph I M p`. -/
def riemannianLog (p q : M) : TangentSpace I p :=
  (hadamardExpDiffeomorph I M p).symm q

/-- Unfolding lemma for `riemannianLog`. -/
theorem riemannianLog_def (p q : M) :
    riemannianLog I M p q = (hadamardExpDiffeomorph I M p).symm q := by
  unfold riemannianLog
  rfl

@[simp]
theorem riemannianExp_riemannianLog (p q : M) :
    riemannianExp I M p (riemannianLog I M p q) = q := by
  rw [riemannianLog_def, ← coe_hadamardExpDiffeomorph, Diffeomorph.apply_symm_apply]

@[simp]
theorem riemannianLog_riemannianExp (p : M) (v : TangentSpace I p) :
    riemannianLog I M p (riemannianExp I M p v) = v := by
  rw [riemannianLog_def, ← coe_hadamardExpDiffeomorph, Diffeomorph.symm_apply_apply]

@[simp]
theorem riemannianLog_self (p : M) : riemannianLog I M p p = 0 := by
  simpa only [riemannianExp_zero] using riemannianLog_riemannianExp I M p 0

/-- Radial geodesics from `p` on a Hadamard manifold are globally minimizing:
`dist p (Exp_p v) = ‖v‖`. -/
theorem IsHadamardManifold.dist_riemannianExp (p : M) (v : TangentSpace I p) :
    dist p (riemannianExp I M p v) = ‖v‖ := by
  set r := ‖v‖ + 1
  have hv : v ∈ Metric.ball (0 : TangentSpace I p) r := by simp [r]
  exact (isNormalDomain_univ I M p).dist_riemannianExp_eq_of_mem_ball (subset_univ _) hv

@[simp]
theorem norm_riemannianLog (p q : M) :
    ‖riemannianLog I M p q‖ = dist p q := by
  have h := IsHadamardManifold.dist_riemannianExp I M p (riemannianLog I M p q)
  rw [riemannianExp_riemannianLog] at h
  exact h.symm

/-- The inverse of `hadamardExpDiffeomorph` is `1`-Lipschitz:
`‖Log_y x - Log_y z‖ ≤ d(x, z)`. -/
theorem norm_riemannianLog_sub_le_dist (y x z : M) :
    ‖riemannianLog I M y x - riemannianLog I M y z‖ ≤ dist x z := by
  let V := TangentSpace I y
  let f : V → M := riemannianExp I M y
  have hf : ContMDiff 𝓘(ℝ, V) I ∞ f := contMDiff_riemannianExp_of_complete I M y
  have hexp : ∀ v w : V, ‖w‖ ≤ ‖mfderiv 𝓘(ℝ, V) I f v w‖ :=
    norm_le_norm_mfderiv_riemannianExp_of_hadamard I M y
  let g := expandingPullbackMetric f hf hexp
  have _ : T3Space (WithMetric g) := (WithMetric.homeomorph g).symm.t3Space
  have _ : ConnectedSpace (WithMetric g) :=
    (WithMetric.homeomorph g).symm.surjective.connectedSpace
      (WithMetric.homeomorph g).symm.continuous
  have _ : IsContinuousRiemannianBundle E (fun p : M ↦ TangentSpace I p) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
      (IB := I) (n := ∞) (F := E) (V := fun p : M ↦ TangentSpace I p)
  let _ : MetricSpace (WithMetric g) := MetricSpace.ofRiemannianMetric 𝓘(ℝ, V) (WithMetric g)
  have _ : CompleteSpace (WithMetric g) := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    have hdist_le : ∀ a b : WithMetric g, dist a.ofWithMetric b.ofWithMetric ≤ dist a b :=
      fun a b ↦ by
        rw [dist_edist, dist_edist]
        refine ENNReal.toReal_mono (edist_ne_top a b) ?_
        rw [IsRiemannianManifold.out (I := 𝓘(ℝ, V)) a b]
        exact edist_le_riemannianEDist_expandingPullback hf hexp a b
    have hu_euc : CauchySeq (fun n ↦ (u n).ofWithMetric) :=
      Metric.cauchySeq_iff.mpr fun ε hε ↦
        let ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp hu ε hε
        ⟨N₀, fun m hm n hn ↦ (hdist_le (u m) (u n)).trans_lt (hN₀ m hm n hn)⟩
    obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete hu_euc
    exact ⟨WithMetric.toWithMetric g v,
      (((WithMetric.coe_homeomorph_symm (g := g)) ▸
        (WithMetric.homeomorph g).symm.continuous).tendsto v).comp hv⟩
  let Φ : RiemannianIsometry 𝓘(ℝ, V) I (WithMetric g) M :=
    (isLocalRiemannianIsometry_expandingPullback hf hexp
      (TauCeti.finrank_tangentSpace (I := I) y)).toRiemannianIsometry
  let u : WithMetric g := WithMetric.toWithMetric g (riemannianLog I M y x)
  let w : WithMetric g := WithMetric.toWithMetric g (riemannianLog I M y z)
  have h1 : edist u.ofWithMetric w.ofWithMetric ≤ Manifold.riemannianEDist 𝓘(ℝ, V) u w :=
    edist_le_riemannianEDist_expandingPullback hf hexp u w
  have h2 : Manifold.riemannianEDist I (Φ u) (Φ w) = Manifold.riemannianEDist 𝓘(ℝ, V) u w :=
    Φ.riemannianEDist_eq u w
  rw [← h2, show Φ u = x by simp [Φ, u, f], show Φ w = z by simp [Φ, w, f],
    ← IsRiemannianManifold.out (I := I) x z] at h1
  have hd : dist u.ofWithMetric w.ofWithMetric ≤ dist x z := by
    rw [dist_edist, dist_edist]
    exact ENNReal.toReal_mono (edist_ne_top x z) h1
  simpa only [u, w, WithMetric.ofWithMetric_toWithMetric, dist_eq_norm] using hd

/-- Hadamard cosine law expressed in terms of `riemannianLog` at a basepoint `p`:
`d(a, b)^2 ≥ d(p, b)^2 + d(p, a)^2 - 2 ⟨Log_p b, Log_p a⟩`. -/
theorem cosine_law_riemannianLog (p a b : M) :
    dist p b ^ 2 + dist p a ^ 2 -
      2 * inner ℝ (riemannianLog I M p b) (riemannianLog I M p a) ≤
        dist a b ^ 2 := by
  have h := norm_riemannianLog_sub_le_dist I M p b a
  have hsq : ‖riemannianLog I M p b - riemannianLog I M p a‖ ^ 2 ≤ dist b a ^ 2 := by
    nlinarith [norm_nonneg (riemannianLog I M p b - riemannianLog I M p a),
      dist_nonneg (x := b) (y := a)]
  rw [norm_sub_sq_real, norm_riemannianLog, norm_riemannianLog, dist_comm b a] at hsq
  linarith

/-- Hadamard hinge cosine inequality at every basepoint `p`:
`‖v‖^2 + ‖w‖^2 - 2 ⟨v, w⟩ ≤ d(Exp_p v, Exp_p w)^2`. -/
theorem IsHadamardManifold.cosine_law_riemannianExp (p : M) (v w : TangentSpace I p) :
    ‖v‖ ^ 2 + ‖w‖ ^ 2 - 2 * inner ℝ v w ≤
      dist (riemannianExp I M p v) (riemannianExp I M p w) ^ 2 := by
  have hcos := cosine_law_riemannianLog I M p (riemannianExp I M p w) (riemannianExp I M p v)
  rw [riemannianLog_riemannianExp, riemannianLog_riemannianExp,
    IsHadamardManifold.dist_riemannianExp, IsHadamardManifold.dist_riemannianExp,
    dist_comm (riemannianExp I M p w)] at hcos
  exact hcos

/-- At any metric midpoint `m` of `x` and `y`, the logarithms `Log_m x` and `Log_m y` are
opposite: `riemannianLog I M m x + riemannianLog I M m y = 0`. -/
theorem hadamardLog_add_eq_zero_of_dist_eq_half {x y m : M} (hx : dist x m = dist x y / 2)
    (hy : dist m y = dist x y / 2) :
    riemannianLog I M m x + riemannianLog I M m y = 0 := by
  have hsame : SameRay ℝ (riemannianLog I M m x) (-riemannianLog I M m y) := by
    by_contra hnot
    have hlt := dist_riemannianExp_lt_norm_add_norm
      (expDomain_eq_univ_of_completeSpace (I := I) m ▸ mem_univ _)
      (expDomain_eq_univ_of_completeSpace (I := I) m ▸ mem_univ _) hnot
    rw [riemannianExp_riemannianLog, riemannianExp_riemannianLog, norm_riemannianLog,
      norm_riemannianLog, dist_comm m x, hx, hy] at hlt
    linarith
  have hnorm : ‖riemannianLog I M m x‖ = ‖-riemannianLog I M m y‖ := by
    rw [norm_neg, norm_riemannianLog, norm_riemannianLog, dist_comm m x, hx, hy]
  exact add_eq_zero_iff_eq_neg.mpr (hsame.eq_of_norm_eq hnorm)

include I in
/-- **Every Hadamard manifold is a CAT(0) metric space.**
Kept as a theorem rather than a global instance so it does not collide with
`TauCeti.instIsCATZeroSpace` on inner product spaces. -/
theorem isCATZeroSpace_of_isHadamardManifold : TauCeti.IsCATZeroSpace M where
  toIsGeodesicSpace := isGeodesicSpace_of_completeSpace (I := I)
  dist_sq_le_of_dist_eq_half {x y m} hx hy z := by
    have h1 := cosine_law_riemannianLog I M m x z
    have h2 := cosine_law_riemannianLog I M m y z
    have hmid := hadamardLog_add_eq_zero_of_dist_eq_half I M hx hy
    have hsum : inner ℝ (riemannianLog I M m z) (riemannianLog I M m x) +
        inner ℝ (riemannianLog I M m z) (riemannianLog I M m y) = 0 := by
      rw [← inner_add_right, hmid, inner_zero_right]
    rw [dist_comm m x, hx, dist_comm m z, dist_comm x z] at h1
    rw [hy, dist_comm m z, dist_comm y z] at h2
    linarith

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- The geodesic curve `t ↦ Exp_p (t • u)` starting at `p` with initial velocity `u`. -/
def unitRayFrom (p : M) (u : TangentSpace I p) (t : ℝ) : M :=
  riemannianExp I M p (t • u)

omit [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M]
  [CompleteSpace M] [IsHadamardManifold I M] in
/-- Unfolding lemma for `unitRayFrom`. -/
theorem unitRayFrom_def (p : M) (u : TangentSpace I p) (t : ℝ) :
    unitRayFrom I M p u t = riemannianExp I M p (t • u) := by
  unfold unitRayFrom
  rfl

omit [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M] in
@[simp]
theorem unitRayFrom_zero (p : M) (u : TangentSpace I p) :
    unitRayFrom I M p u 0 = p := by
  rw [unitRayFrom_def, zero_smul, riemannianExp_zero]

private lemma dist_riemannianExp_smul_le_of_nonneg (p : M) (u : TangentSpace I p) (s t : ℝ)
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (riemannianExp I M p (s • u)) (riemannianExp I M p (t • u)) ≤ |s - t| * ‖u‖ := by
  set R : ℝ := max s t + 1
  have hR : 0 < R := by linarith [le_max_left s t]
  have hmin : ‖R • u‖ ≤ dist p (riemannianExp I M p (R • u)) := by
    rw [IsHadamardManifold.dist_riemannianExp]
  have hdist := dist_riemannianExp_smul_riemannianExp_smul (I := I) (p := p) hmin
    ⟨div_nonneg hs hR.le, (div_le_one hR).mpr (by linarith [le_max_left s t])⟩
    ⟨div_nonneg ht hR.le, (div_le_one hR).mpr (by linarith [le_max_right s t])⟩
  have hsmul1 : (s / R) • (R • u) = s • u := by rw [smul_smul, div_mul_cancel₀ _ hR.ne']
  have hsmul2 : (t / R) • (R • u) = t • u := by rw [smul_smul, div_mul_cancel₀ _ hR.ne']
  rw [← hsmul1, ← hsmul2, hdist, norm_smul, Real.norm_of_nonneg hR.le,
    ← sub_div, abs_div, abs_of_pos hR]
  have hcalc : |s - t| / R * (R * ‖u‖) = |s - t| * ‖u‖ := by field_simp [hR.ne']
  exact hcalc.le

/-- Distance along `t ↦ Exp_p (t • u)` for any `s, t : ℝ`. -/
theorem dist_riemannianExp_smul_eq (p : M) (u : TangentSpace I p) (s t : ℝ) :
    dist (riemannianExp I M p (s • u)) (riemannianExp I M p (t • u)) = |s - t| * ‖u‖ := by
  apply le_antisymm
  · wlog hst : s ≤ t generalizing s t
    · simpa only [dist_comm, abs_sub_comm] using this t s (le_of_not_ge hst)
    by_cases hs : 0 ≤ s
    · exact dist_riemannianExp_smul_le_of_nonneg I M p u s t hs (hs.trans hst)
    · push Not at hs
      by_cases ht : 0 ≤ t
      · calc
          dist (riemannianExp I M p (s • u)) (riemannianExp I M p (t • u)) ≤
              dist (riemannianExp I M p (s • u)) p + dist p (riemannianExp I M p (t • u)) :=
            dist_triangle _ p _
          _ = ‖s • u‖ + ‖t • u‖ := by
            rw [dist_comm (riemannianExp I M p (s • u)), IsHadamardManifold.dist_riemannianExp,
              IsHadamardManifold.dist_riemannianExp]
          _ = |s - t| * ‖u‖ := by
            simp only [norm_smul, Real.norm_eq_abs, abs_of_neg hs, abs_of_nonneg ht,
              abs_of_nonpos (sub_nonpos.mpr hst)]
            ring
      · push Not at ht
        have hle := dist_riemannianExp_smul_le_of_nonneg I M p (-u) (-s) (-t)
          (by linarith) (by linarith)
        rw [smul_neg, neg_smul, neg_neg, smul_neg, neg_smul, neg_neg, norm_neg,
          show |-s - -t| = |s - t| by rw [← abs_neg (-s - -t)]; ring_nf] at hle
        exact hle
  · have hcos := IsHadamardManifold.cosine_law_riemannianExp I M p (s • u) (t • u)
    have hsq : ‖(s - t) • u‖ ^ 2 = ‖s • u‖ ^ 2 + ‖t • u‖ ^ 2 - 2 * inner ℝ (s • u) (t • u) := by
      rw [sub_smul, norm_sub_sq_real]
      ring
    rw [← hsq, norm_smul, Real.norm_eq_abs] at hcos
    nlinarith [dist_nonneg (x := riemannianExp I M p (s • u)) (y := riemannianExp I M p (t • u)),
      abs_nonneg (s - t), norm_nonneg u]

/-- Distance along `unitRayFrom` for a unit vector `u`. -/
theorem dist_unitRayFrom_eq (p : M) {u : TangentSpace I p} (hu : ‖u‖ = 1) (s t : ℝ) :
    dist (unitRayFrom I M p u s) (unitRayFrom I M p u t) = |s - t| := by
  rw [unitRayFrom_def, unitRayFrom_def, dist_riemannianExp_smul_eq, hu, mul_one]

/-- Every unit tangent vector `u` defines an isometric ray `unitRayFrom I M p u`. -/
theorem isIsometricRay_unitRayFrom (p : M) {u : TangentSpace I p} (hu : ‖u‖ = 1) :
    Metric.IsIsometricRay (unitRayFrom I M p u) := by
  rw [Metric.isIsometricRay_iff]
  intro s _ t _
  exact dist_unitRayFrom_eq I M p hu s t

/-- The canonical constant-speed geodesic segment from `x` to `y` on `[0, 1]`. -/
def geodesicSegmentFromTo (x y : M) (t : ℝ) : M :=
  riemannianExp I M x (t • riemannianLog I M x y)

/-- Unfolding lemma for `geodesicSegmentFromTo`. -/
theorem geodesicSegmentFromTo_def (x y : M) (t : ℝ) :
    geodesicSegmentFromTo I M x y t = riemannianExp I M x (t • riemannianLog I M x y) := by
  unfold geodesicSegmentFromTo
  rfl

/-- `geodesicSegmentFromTo I M x y` is a metric geodesic segment from `x` to `y`. -/
theorem isGeodesicSegment_geodesicSegmentFromTo (x y : M) :
    TauCeti.IsGeodesicSegment (geodesicSegmentFromTo I M x y) x y := by
  have hmin :
      ‖riemannianLog I M x y‖ ≤ dist x (riemannianExp I M x (riemannianLog I M x y)) := by
    rw [riemannianExp_riemannianLog, norm_riemannianLog]
  have hseg := isGeodesicSegment_maximalGeodesic hmin
  rw [riemannianExp_riemannianLog] at hseg
  exact hseg.congr fun t _ ↦ by
    rw [geodesicSegmentFromTo_def, riemannianExp_smul x (riemannianLog I M x y) t]

/-- On a Hadamard manifold, every geodesic segment `γ` from `x` to `y` agrees on `[0, 1]` with
`geodesicSegmentFromTo I M x y`. -/
theorem geodesicSegmentFromTo_eqOn_of_isGeodesicSegment {γ : ℝ → M} {x y : M}
    (hγ : TauCeti.IsGeodesicSegment γ x y) :
    Set.EqOn (geodesicSegmentFromTo I M x y) γ (Set.Icc (0 : ℝ) 1) := by
  let _ : TauCeti.IsCATZeroSpace M := isCATZeroSpace_of_isHadamardManifold I M
  exact (isGeodesicSegment_geodesicSegmentFromTo I M x y).eqOn hγ

/-- On a Hadamard manifold, every metric geodesic segment from `p` to `q` coincides on `[0, 1]`
with `t ↦ Exp_p (t • Log_p q)`. -/
theorem riemannianExp_hadamardLog_eq_catZeroGeodesic {γ : ℝ → M} {p q : M}
    (hγ : TauCeti.IsGeodesicSegment γ p q) :
    Set.EqOn γ (fun t : ℝ ↦ riemannianExp I M p (t • riemannianLog I M p q)) (Set.Icc 0 1) :=
  (geodesicSegmentFromTo_eqOn_of_isGeodesicSegment I M hγ).symm

/-- Along the radial geodesic `t ↦ Exp_b (t • v)`, for `0 ≤ s ≤ r` and `p = Exp_b (s • v)`,
`c = Exp_b (r • v)`, the opposing logarithmic vectors at `p` satisfy
`dist p c • Log_p b + dist p b • Log_p c = 0` and `dist b p + dist p c = dist b c`. -/
theorem radial_opposite_riemannianLog (b : M) (v : TangentSpace I b) {s r : ℝ}
    (hs : 0 ≤ s) (hsr : s ≤ r) :
    let p := riemannianExp I M b (s • v)
    let c := riemannianExp I M b (r • v)
    dist p c • riemannianLog I M p b + dist p b • riemannianLog I M p c = 0 ∧
      dist b p + dist p c = dist b c := by
  intro p c
  have hdist_bp : dist b p = s * ‖v‖ := by
    dsimp [p]
    rw [IsHadamardManifold.dist_riemannianExp, norm_smul, Real.norm_of_nonneg hs]
  have hdist_bc : dist b c = r * ‖v‖ := by
    dsimp [c]
    rw [IsHadamardManifold.dist_riemannianExp, norm_smul, Real.norm_of_nonneg (hs.trans hsr)]
  have hdist_pc : dist p c = (r - s) * ‖v‖ := by
    dsimp [p, c]
    rw [dist_riemannianExp_smul_eq, abs_of_nonpos (sub_nonpos.mpr hsr), neg_sub]
  refine ⟨?_, by rw [hdist_bp, hdist_pc, hdist_bc]; ring⟩
  have hJ : geodesicInterval I M b v = Set.univ := by
    rw [geodesicInterval_eq_preimage_expDomain,
      expDomain_eq_univ_of_completeSpace (I := I) b, Set.preimage_univ]
  have hp_max : p = maximalGeodesic I M b v s := riemannianExp_smul b v s
  set q : M := maximalGeodesic I M b v s
  set w : TangentSpace I q :=
    curveVelocityWithin I (maximalGeodesic I M b v) (geodesicInterval I M b v) s
  have hadd (u : ℝ) : riemannianExp I M b ((s + u) • v) = riemannianExp I M q (u • w) := by
    rw [riemannianExp_smul b v (s + u), riemannianExp_smul q w u]
    exact maximalGeodesic_add (I := I) (by rw [hJ]; trivial) (by rw [hJ]; trivial)
  have hb_exp : riemannianExp I M q ((-s) • w) = b := by
    have h := hadd (-s); rw [add_neg_cancel, zero_smul, riemannianExp_zero] at h; exact h.symm
  have hc_exp : riemannianExp I M q ((r - s) • w) = c := by
    have h := hadd (r - s); rw [add_sub_cancel] at h; exact h.symm
  have hlog_b : riemannianLog I M q b = (-s) • w := by rw [← hb_exp, riemannianLog_riemannianExp]
  have hlog_c : riemannianLog I M q c = (r - s) • w := by rw [← hc_exp, riemannianLog_riemannianExp]
  have hzero_q : dist q c • riemannianLog I M q b + dist q b • riemannianLog I M q c = 0 := by
    rw [hlog_b, hlog_c, show dist q c = (r - s) * ‖v‖ from hp_max ▸ hdist_pc,
      show dist q b = s * ‖v‖ from by rw [← hp_max, dist_comm]; exact hdist_bp,
      smul_smul, smul_smul, ← add_smul,
      show (r - s) * ‖v‖ * -s + s * ‖v‖ * (r - s) = 0 by ring, zero_smul]
  exact hp_max ▸ hzero_q

include I in
/-- **Lemma 1 (Stewart's theorem in Hadamard spaces)** (`prelim.tex:58-75`): for any `a, b, c ∈
M` and any point `p` on a geodesic segment
from `b` to `c`,
`d(a, b)^2 d(p, c) + d(a, c)^2 d(p, b) ≥ (d(p, a)^2 + d(p, b) d(p, c)) d(b, c)`. -/
theorem stewart_ineq_of_isGeodesicSegment {γ : ℝ → M} {a b c : M}
    (hγ : TauCeti.IsGeodesicSegment γ b c) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1) :
    let p := γ t₀
    (dist p a ^ 2 + dist p b * dist p c) * dist b c ≤
      dist a b ^ 2 * dist p c + dist a c ^ 2 * dist p b := by
  intro p
  have hp_eq : p = riemannianExp I M b (t₀ • riemannianLog I M b c) :=
    (geodesicSegmentFromTo_eqOn_of_isGeodesicSegment I M hγ ht₀).symm
  have hopp := radial_opposite_riemannianLog I M b (riemannianLog I M b c) ht₀.1 ht₀.2
  rw [← hp_eq, one_smul, riemannianExp_riemannianLog] at hopp
  obtain ⟨hlog_opp, hdist_sum⟩ := hopp
  have hcos_b := cosine_law_riemannianLog I M p a b
  have hcos_c := cosine_law_riemannianLog I M p a c
  have hinner_cancel :
      dist p c * inner ℝ (riemannianLog I M p b) (riemannianLog I M p a) +
        dist p b * inner ℝ (riemannianLog I M p c) (riemannianLog I M p a) = 0 := by
    rw [← real_inner_smul_left, ← real_inner_smul_left, ← inner_add_left, hlog_opp,
      inner_zero_left]
  have hmul_b := mul_le_mul_of_nonneg_left hcos_b (dist_nonneg (x := p) (y := c))
  have hmul_c := mul_le_mul_of_nonneg_left hcos_c (dist_nonneg (x := p) (y := b))
  have hcomb :
      dist p c * (dist p b ^ 2 + dist p a ^ 2) + dist p b * (dist p c ^ 2 + dist p a ^ 2) ≤
        dist a b ^ 2 * dist p c + dist a c ^ 2 * dist p b := by linarith
  rw [show dist p c * (dist p b ^ 2 + dist p a ^ 2) + dist p b * (dist p c ^ 2 + dist p a ^ 2) =
      (dist p a ^ 2 + dist p b * dist p c) * (dist b p + dist p c) from by rw [dist_comm b p]; ring,
    hdist_sum] at hcomb
  exact hcomb

/-- Specialized form of Stewart's inequality along a radial geodesic
`p = Exp_b (η • v)`, `c = Exp_b (r • v)` with `0 ≤ η ≤ r`. -/
theorem stewart_ineq_riemannianExp (a b : M) (v : TangentSpace I b) {η r : ℝ}
    (hη : 0 ≤ η) (hηr : η ≤ r) :
    let p := riemannianExp I M b (η • v)
    let c := riemannianExp I M b (r • v)
    (dist p a ^ 2 + dist p b * dist p c) * dist b c ≤
      dist a b ^ 2 * dist p c + dist a c ^ 2 * dist p b := by
  intro p c
  by_cases hr : r = 0
  · subst hr; have hη0 : η = 0 := le_antisymm hηr hη; subst hη0; simp [p, c]
  · have hr_pos : 0 < r := lt_of_le_of_ne (hη.trans hηr) (Ne.symm hr)
    set γ : ℝ → M := fun t ↦ riemannianExp I M b (t • (r • v))
    have hγ : TauCeti.IsGeodesicSegment γ b c :=
      ⟨by dsimp [γ]; rw [zero_smul, riemannianExp_zero], by dsimp [γ, c]; rw [one_smul],
        fun s _ t _ ↦ by
          dsimp [γ]; rw [dist_riemannianExp_smul_eq, IsHadamardManifold.dist_riemannianExp,
            mul_comm]⟩
    have hp : γ (η / r) = p := by dsimp [γ, p]; rw [smul_smul, div_mul_cancel₀ _ hr_pos.ne']
    have hstew := stewart_ineq_of_isGeodesicSegment I M (a := a) hγ
      ⟨div_nonneg hη hr_pos.le, (div_le_one hr_pos).mpr hηr⟩
    simpa only [hp] using hstew

end HadamardManifold

section SmoothnessAndGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [ConnectedSpace M] [SimplyConnectedSpace M] [CompleteSpace M]
  [IsHadamardManifold I M]

private def tangentExpDiffeomorph :
    TangentBundle I M ≃ₘ^∞⟮I.tangent, I.prod I⟯ (M × M) :=
  let F : TangentBundle I M → M × M := fun z ↦ (z.proj, riemannianExp I M z.proj z.2)
  have hF_loc : IsLocalDiffeomorph I.tangent (I.prod I) ∞ F := fun z ↦
    isLocalDiffeomorphAt_prodMk_proj_riemannianExp
      (expDomain_eq_univ_of_completeSpace (I := I) z.proj ▸ mem_univ z.2)
      (isLocalDiffeomorphAt_riemannianExp_of_sectionalCurvature_nonpos
        (expDomain_eq_univ_of_completeSpace (I := I) z.proj ▸ mem_univ z.2)
        fun _ _ u w hli ↦ IsHadamardManifold.sectionalCurvature_nonpos I M _ u w hli)
  have hF_bij : Function.Bijective F := by
    refine Function.bijective_iff_has_inverse.mpr
      ⟨fun p ↦ TotalSpace.mk' E p.1 (riemannianLog I M p.1 p.2), ?_, ?_⟩
    · rintro ⟨x, v⟩
      exact TotalSpace.ext rfl (heq_of_eq (riemannianLog_riemannianExp I M x v))
    · rintro ⟨x, y⟩
      exact Prod.ext rfl (riemannianExp_riemannianLog I M x y)
  hF_loc.diffeomorphOfBijective hF_bij

private lemma contMDiff_riemannianLogTangent :
    ContMDiff (I.prod I) I.tangent ∞
      (fun p : M × M ↦ TotalSpace.mk' E p.1 (riemannianLog I M p.1 p.2)) := by
  have h : (fun p : M × M ↦ TotalSpace.mk' E p.1 (riemannianLog I M p.1 p.2)) =
      (tangentExpDiffeomorph I M).symm := funext fun p ↦ by
    apply (tangentExpDiffeomorph I M).injective
    change _ = (tangentExpDiffeomorph I M) ((tangentExpDiffeomorph I M).symm p)
    rw [Diffeomorph.apply_symm_apply]
    have hcoe : tangentExpDiffeomorph I M
        (TotalSpace.mk' E p.1 (riemannianLog I M p.1 p.2)) =
        (p.1, riemannianExp I M p.1 (riemannianLog I M p.1 p.2)) :=
      congrFun (IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _) _
    exact hcoe.trans (Prod.ext rfl (riemannianExp_riemannianLog I M p.1 p.2))
  rw [h]
  exact (tangentExpDiffeomorph I M).symm.contMDiff

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsRiemannianManifold I M] [ConnectedSpace M]
  [SimplyConnectedSpace M] [CompleteSpace M] [IsHadamardManifold I M] in
private lemma contMDiff_inner_bundle_self {V : Π x : M, TangentSpace I x}
    (hV : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (V x))) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ inner ℝ (V x) (V x)) :=
  ContMDiff.inner_bundle (IB := I) (F := E) (E := fun x : M ↦ TangentSpace I x) (b := id) hV hV

/-- On a Hadamard manifold, `x ↦ ½ d(x, y)²` is `C^∞` everywhere. -/
theorem contMDiff_half_dist_sq (y : M) :
    ContMDiff I 𝓘(ℝ) ∞ (fun x ↦ (1 / 2 : ℝ) * dist x y ^ 2) := by
  have hlog : ContMDiff I I.tangent ∞ (fun x ↦ TotalSpace.mk' E x (riemannianLog I M x y)) :=
    (contMDiff_riemannianLogTangent I M).comp (contMDiff_id.prodMk contMDiff_const)
  have hinner := contMDiff_inner_bundle_self I M hlog
  rw [show (fun x ↦ (1 / 2 : ℝ) * dist x y ^ 2) =
      fun x ↦ (1 / 2 : ℝ) * inner ℝ (riemannianLog I M x y) (riemannianLog I M x y) from
    funext fun x ↦ by rw [real_inner_self_eq_norm_sq, norm_riemannianLog]]
  exact contMDiff_const.mul hinner

/-- **Gradient of the half-squared distance**: on a Hadamard manifold,
`mgradient I (fun z ↦ ½ d(z, y)²) x = -Log_x y`. -/
theorem mgradient_half_dist_sq (y x : M) :
    mgradient I (fun z ↦ (1 / 2 : ℝ) * dist z y ^ 2) x = -riemannianLog I M x y := by
  refine (eq_mgradient_iff.mpr fun v ↦ ?_).symm
  let γ : ℝ → M := fun s ↦ riemannianExp I M x (s • v)
  let F : ℝ → ℝ → M := fun s t ↦ riemannianExp I M (γ s) (t • riemannianLog I M (γ s) y)
  have hF_smooth : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun z : ℝ × ℝ ↦ F z.1 z.2) := by
    have hγ_sm : ContMDiff 𝓘(ℝ) I ∞ γ :=
      (contMDiff_riemannianExp_of_complete I M x).comp (contDiff_id.smul contDiff_const).contMDiff
    have hvec : ContMDiff 𝓘(ℝ, ℝ × ℝ) I.tangent ∞
        (fun z : ℝ × ℝ ↦ TotalSpace.mk' E (γ z.1) (z.2 • riemannianLog I M (γ z.1) y)) :=
      contDiff_snd.contMDiff.smul_totalSpace
        (((contMDiff_riemannianLogTangent I M).comp (hγ_sm.prodMk contMDiff_const)).comp
          contDiff_fst.contMDiff)
    have hexp : ContMDiff I.tangent I ∞
        (fun w : TangentBundle I M ↦ riemannianExp I M w.proj w.2) := by
      rw [← contMDiffOn_univ]
      exact contMDiffOn_riemannianExp_tangentBundle.mono fun w _ ↦ by
        change w.2 ∈ expDomain I M w.proj
        rw [expDomain_eq_univ_of_completeSpace (I := I)]; trivial
    exact hexp.comp hvec
  have hvar := TauCeti.Manifold.hasDerivAt_energy (I := I) (F := F) (a := 0) (b := 1)
    fun t _ ↦ (hF_smooth (0, t)).of_le (by simp)
  have hγ0 : γ 0 = x := by simp [γ]
  have hF00 : F 0 0 = x := by simp [F, γ]
  have hF0_eq : F 0 = fun t : ℝ ↦ riemannianExp I M x (t • riemannianLog I M x y) :=
    funext fun t ↦ by dsimp only [F]; rw [hγ0]
  have hdom : ∀ (q : M) (w : TangentSpace I q) (r : ℝ), r ∈ geodesicInterval I M q w :=
    fun q w r ↦ by
      rw [geodesicInterval_eq_preimage_expDomain, expDomain_eq_univ_of_completeSpace (I := I)]
      trivial
  have hacc : ∀ t ∈ uIcc (0 : ℝ) 1, acceleration (leviCivitaConnection I M) (F 0) t = 0 :=
    fun t _ ↦ by
      rw [show F 0 = maximalGeodesic I M x (riemannianLog I M x y) from
        hF0_eq.trans (funext fun r ↦ riemannianExp_smul x (riemannianLog I M x y) r)]
      exact acceleration_maximalGeodesic_eq_zero (hdom _ _ _)
  have hvar1 : variationField I F 1 = 0 := by
    rw [variationField_apply,
      show (fun s : ℝ ↦ F s 1) = fun _ ↦ F 0 1 from funext fun s ↦ by simp [F],
      curveVelocity_const]
  have hvar0 : variationField I F 0 = v := by
    rw [variationField_apply, show (fun s : ℝ ↦ F s 0) = γ from funext fun s ↦ by simp [F]]
    exact curveVelocity_riemannianExp_smul_zero x v
  have hvel0 : curveVelocity I (F 0) 0 = riemannianLog I M x y := by
    rw [hF0_eq]; exact curveVelocity_riemannianExp_smul_zero x (riemannianLog I M x y)
  have hboundary0 : inner ℝ (variationField I F 0) (curveVelocity I (F 0) 0) =
      inner ℝ v (riemannianLog I M x y) := by
    have hcast_inner : ∀ (q : M) (_ : x = q) (a b : TangentSpace I x),
        inner ℝ (tangentSpaceCast I x q a) (tangentSpaceCast I x q b) = inner ℝ a b :=
      fun q hq a b ↦ by subst hq; rfl
    rw [eq_of_heq ((heq_of_eq hvar0).trans (TauCeti.heq_tangentSpaceCast hF00.symm v).symm),
      eq_of_heq ((heq_of_eq hvel0).trans
        (TauCeti.heq_tangentSpaceCast hF00.symm (riemannianLog I M x y)).symm),
      hcast_inner _ hF00.symm]
  have hF_energy : (fun s : ℝ ↦ energy I (F s) 0 1) =
      fun s : ℝ ↦ (1 / 2 : ℝ) * dist (γ s) y ^ 2 := funext fun s ↦ by
    rw [show F s = maximalGeodesic I M (γ s) (riemannianLog I M (γ s) y) from
        funext fun t ↦ riemannianExp_smul (γ s) (riemannianLog I M (γ s) y) t,
      energy_maximalGeodesic (hdom _ _ 0) (hdom _ _ 1), norm_riemannianLog]; ring
  rw [hF_energy, hvar1, hboundary0, inner_zero_left, zero_sub,
    intervalIntegral.integral_congr fun t ht ↦ by rw [hacc t ht, inner_zero_right],
    intervalIntegral.integral_zero, sub_zero] at hvar
  have hγ_md : HasMFDerivAt 𝓘(ℝ) I γ 0 ((1 : ℝ →L[ℝ] ℝ).smulRight v) := by
    have hd : MDifferentiableAt 𝓘(ℝ) I γ 0 :=
      ((contMDiff_riemannianExp_of_complete I M x).comp
        (contDiff_id.smul contDiff_const).contMDiff).mdifferentiableAt (by simp)
    simpa only [γ, zero_smul, riemannianExp_zero, curveVelocity_riemannianExp_smul_zero] using
      hasMFDerivAt_curveVelocity hd
  have hf_md : MDifferentiableAt I 𝓘(ℝ) (fun z : M ↦ (1 / 2 : ℝ) * dist z y ^ 2) (γ 0) :=
    (contMDiff_half_dist_sq I M y (γ 0)).mdifferentiableAt (by simp)
  have hchain := hasDerivAt_comp_curve hf_md hγ_md
  have heq_deriv := hvar.unique hchain
  rw [hγ0, real_inner_comm] at heq_deriv
  rwa [inner_neg_left]

end SmoothnessAndGradient

section EuclideanWitness

/-- Every finite-dimensional real inner product space `E` is a Hadamard manifold (covering
`EuclideanSpace ℝ (Fin d)` and `ℝ` uniformly). -/
instance instIsHadamardManifoldInnerProductSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    IsHadamardManifold 𝓘(ℝ, E) E where
  nonpos_sectionalCurvature p u v := by
    rw [curvatureTensor_leviCivitaConnection_model_space]
    simp

/-- Sanity check verifying that `EuclideanSpace ℝ (Fin d)` inherits `IsHadamardManifold`
automatically from `instIsHadamardManifoldInnerProductSpace`. -/
example (d : ℕ) :
    IsHadamardManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) :=
  inferInstance

end EuclideanWitness

section HyperbolicWitness

/-- Every finite-dimensional hyperbolic space in the upper half-space model `UpperHalfSpace E` is a
Hadamard manifold under its Riemannian metric. -/
theorem isHadamardManifold_upperHalfSpace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    let _ : MetricSpace (UpperHalfSpace E) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E)
    let _ : CompleteSpace (UpperHalfSpace E) := UpperHalfSpace.completeSpace_of_riemannianMetric
    IsHadamardManifold 𝓘(ℝ, WithLp 2 (E × ℝ)) (UpperHalfSpace E) := by
  intro _ _
  refine ⟨fun p u v ↦ ?_⟩
  rw [UpperHalfSpace.curvatureTensor_eq]
  simp only [neg_one_smul, inner_sub_left, real_inner_smul_left, real_inner_comm v u,
    neg_sub, sub_nonpos]
  exact real_inner_mul_inner_self_le v u

/-- Curved witness: the hyperbolic plane `UpperHalfSpace (EuclideanSpace ℝ (Fin 1))` is a
Hadamard manifold and admits linearly independent tangent vectors at
`UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one` with sectional curvature `-1 < 0`. -/
theorem upperHalfSpace_fin_one_hadamard_curved_witness :
    let _ : MetricSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
      MetricSpace.ofRiemannianMetric 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))
    let _ : CompleteSpace (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) :=
      UpperHalfSpace.completeSpace_of_riemannianMetric
    let p : UpperHalfSpace (EuclideanSpace ℝ (Fin 1)) :=
      UpperHalfSpace.mk (WithLp.toLp 2 (0, 1)) zero_lt_one
    IsHadamardManifold 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
        (UpperHalfSpace (EuclideanSpace ℝ (Fin 1))) ∧
      ∃ u v : TangentSpace 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ)) p,
        LinearIndependent ℝ ![u, v] ∧
        (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
            (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection
            𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))) p u v = -1 ∧
        (leviCivitaConnection 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
            (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).sectionalCurvature
          (isMetricCompatible_leviCivitaConnection
            𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))) p u v < 0 := by
  intro _ _ p
  let J := 𝓘(ℝ, WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ))
  let e₁ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) :=
    WithLp.toLp 2 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ)), 0)
  let e₂ : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) := WithLp.toLp 2 (0, 1)
  let u : TangentSpace J p := (tangentSpaceCastModel J p).symm e₁
  let v : TangentSpace J p := (tangentSpaceCastModel J p).symm e₂
  have huv : LinearIndependent ℝ ![u, v] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have hmap := congrArg (tangentSpaceCastModel J p) hg
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
      ContinuousLinearEquiv.apply_symm_apply, map_zero, u, v] at hmap
    have hsnd := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) ↦ z.snd) hmap
    have hfst := congrArg (fun z : WithLp 2 (EuclideanSpace ℝ (Fin 1) × ℝ) ↦ z.fst 0) hmap
    simp only [WithLp.add_snd, WithLp.smul_snd, WithLp.toLp_snd, WithLp.zero_snd,
      smul_eq_mul, mul_zero, mul_one, zero_add, e₁, e₂] at hsnd
    simp only [WithLp.add_fst, WithLp.smul_fst, WithLp.toLp_fst, WithLp.zero_fst,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
      mul_one, mul_zero, add_zero, e₁, e₂] at hfst
    fin_cases i
    · exact hfst
    · exact hsnd
  have hcurv :
      (leviCivitaConnection J (UpperHalfSpace (EuclideanSpace ℝ (Fin 1)))).sectionalCurvature
        (isMetricCompatible_leviCivitaConnection J) p u v = -1 :=
    ((UpperHalfSpace.hasConstantSectionalCurvature
      (E := EuclideanSpace ℝ (Fin 1))).hasSectionalCurvatureAt p).sectionalCurvature_eq u v huv
  refine ⟨isHadamardManifold_upperHalfSpace, u, v, huv, hcurv, ?_⟩
  rw [hcurv]
  norm_num

end HyperbolicWitness

end Papers.arxiv_2509_11236
