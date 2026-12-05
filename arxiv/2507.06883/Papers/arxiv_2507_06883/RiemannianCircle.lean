module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lucca Rodrigues Pinto, Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja,
and Taufik Abrão, "Manifolds in Power Systems Optimization", arXiv:2507.06883 (v1),
https://arxiv.org/abs/2507.06883. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Morse.CriticalPoints

/-!
# Riemannian Optimization and the Complex Circle Manifold in Power Systems

Formalization under standard Lean axioms of Sections II, III, and IV of Lucca Rodrigues Pinto,
Wilson de Souza Junior, Jaime Laelson Jacob, Luis Alfonso Gallego Pareja, and Taufik Abrão,
*Manifolds in Power Systems Optimization* (`arXiv:2507.06883v1`), covering the manifold
optimization framework, Riemannian gradients and steepest ascent, the Complex Circle Manifold
`S¹ = {z ∈ ℂ | ‖z‖ = 1}` and its 1-dimensional real analytic manifold structure, voltage-controlled
(PV) bus phasor circles, the unit-modulus retraction, Riemannian Gradient Descent (Algorithm 1),
stopping criteria, validation metrics, and a concrete two-bus coupled phase-alignment model.

## Main declarations

* **Minimizer set and attainment** (`minimizerSet`, `minimizerSet_def`, `mem_minimizerSet_iff`,
  `minimizerSet_exp_eq_empty`, `minimizerSet_nonempty_of_isCompact`): subset of a search space `S`
  where `f` attains its minimum on `S`, emptiness witness `Real.exp` on `ℝ`, and attainment on
  nonempty compact sets.
* **Immersed Riemannian submanifold gradient and steepest ascent**
  (`mvfderiv_mgradient_induced_eq_starProjection`, `mvfderiv_mgradient_eq_starProjection_of_inner`,
  `mvfderiv_le_norm_mgradient_of_norm_eq_one`, `mvfderiv_eq_norm_mgradient_iff`,
  `mgradient_eq_zero_of_isLocalExtr`, `mgradient_eq_zero_of_isLocalMin`,
  `mgradient_eq_zero_of_isLocalMax`): orthogonal projection formula identifying the ambient
  pushforward of `TauCeti.Manifold.mgradient` with `Submodule.starProjection` onto the tangent
  range, unit-tangent Cauchy–Schwarz steepest-ascent optimality, and first-order stationarity at
  local extrema on boundaryless Riemannian manifolds.
* **Complex Circle Manifold and topological dimension obstruction**
  (`instFactFinrankRealComplexSucc`, `ComplexCircle`, `isCompact_complexCircle`,
  `bijOn_exp_Ico_complexCircle`, `complexCircleChartReal`, `mem_complexCircleChartReal_source`,
  `complexCircleChartReal_target`, `exists_open_nhds_homeomorph_open_real`,
  `isEmpty_homeomorph_open_complexCircle_open_complex_pi`,
  `isEmpty_homeomorph_open_complexCircle_open_complex`,
  `mvfderiv_coe_mgradient_complexCircle`): compactness, angular `[0, 2π)` parameterization,
  local charts into `ℝ`, explicit ambient Riemannian gradient formula on `S¹`, and topological
  proof that no nonempty open subset of `S¹` is homeomorphic to any open subset of `ℂⁿ` (`n ≥ 1`).
* **PV-bus phasor circle and unit-modulus retraction**
  (`pvPhasorCircle`, `pvPhasorCircle_def`, `mem_pvPhasorCircle_iff`, `pvPhasorCircle_one`,
  `mul_exp_mem_pvPhasorCircle`, `image_mul_exp_Ico_eq_pvPhasorCircle`,
  `norm_add_sq_of_mem_complexCircle_of_inner_eq_zero`,
  `one_le_norm_add_of_mem_complexCircle_of_inner_eq_zero`,
  `add_ne_zero_of_mem_complexCircle_of_inner_eq_zero`, `ccmRetractPoint`, `ccmRetractPoint_def`,
  `ccmRetractPoint_eq_inv_norm_smul`, `ccmRetractPoint_mem_complexCircle`,
  `ccmRetractPoint_coe_eq`, `ccmRetract`, `ccmRetract_def`, `coe_ccmRetract`, `ccmRetract_zero`,
  `ccmRetract_eq_self_iff`, `hasDerivAt_ccmRetract_zero`): fixed-magnitude PV-bus circle,
  tangent-orthogonality norm bound `‖z + v‖² = 1 + ‖v‖² ≥ 1`, radial projection retraction, and
  first-order consistency `d/dt|_{t=0} Retr_z(t v) = v`.
* **Product Complex Circle Riemannian Gradient Descent and benchmark metrics**
  (`CCMVec`, `ccmEuclideanGrad`, `ccmTangentGrad`, `ccmAmbientGrad`,
  `ccmAmbientGrad_eq_mvfderiv_mgradient_update`, `ccmRgdStep`, `ccmRgdStep_eq_self_iff`,
  `ccmRgdIter`, `ccmRgdIter_eq_self_of_ccmAmbientGrad_eq_zero`, `hasDerivAt_ccmRgdStep_zero`,
  `exists_pos_forall_mem_Ioo_ccmRgdStep_lt`, `ccmGradNormSq`, `ccmGradNorm`,
  `ccmStoppingCriterion`, `ccmStoppingCriterion_iff_gradNormSq_lt_sq`, `powerLossReduction`,
  `vsmImprovement`, `timeSavings`): product manifold `(S¹)^N`, fixed-point stationarity for any
  nonzero step size, strict local cost descent along `ccmRgdStep`, gradient-norm stopping
  criterion, validation metrics, and concrete two-bus phase-alignment witness (`coupledPhaseCost`,
  `quadratureInit`, `ccmAmbientGrad_coupledPhaseCost_quadratureInit`,
  `coupledPhaseCost_ccmRgdStep_one_lt`, `ccmRgdStep_one_mem_minimizerSet_coupledPhaseCost`).

## Source correspondence

* `\label{sec:II}` (Section II, Eq. (1), lines 346–355): `minimizerSet`,
  `minimizerSet_exp_eq_empty`, `minimizerSet_nonempty_of_isCompact`.
* `\label{sec:II}` (Section II, Eq. (2), lines 368–384):
  `mvfderiv_mgradient_induced_eq_starProjection`, `mvfderiv_le_norm_mgradient_of_norm_eq_one`,
  `mvfderiv_eq_norm_mgradient_iff`.
* `\label{tab:manifolds}` and `\label{tab:ComplexCircle}` (Section II, Tables II–III,
  lines 397–478): `ComplexCircle`, `isCompact_complexCircle`, `bijOn_exp_Ico_complexCircle`,
  `exists_open_nhds_homeomorph_open_real`, `mvfderiv_coe_mgradient_complexCircle`,
  `isEmpty_homeomorph_open_complexCircle_open_complex_pi`,
  `isEmpty_homeomorph_open_complexCircle_open_complex`.
* `\label{sec:III}` and `\label{eq:Retraction_CCM}` (Section III, Steps 1–6, Eqs. (3)–(9),
  lines 538–649): `pvPhasorCircle`, `mul_exp_mem_pvPhasorCircle`,
  `image_mul_exp_Ico_eq_pvPhasorCircle`, `ccmRetractPoint`, `ccmRetract`,
  `hasDerivAt_ccmRetract_zero`, `ccmStoppingCriterion`, `powerLossReduction`, `vsmImprovement`,
  `timeSavings`.
* `\label{sec:IV}`, `\label{subsec:gradient}`, and `\label{alg:rgd}` (Section IV, Algorithm 1,
  lines 651–705): `CCMVec`, `ccmAmbientGrad`, `ccmRgdStep`, `ccmRgdIter`, `ccmRgdStep_eq_self_iff`,
  `hasDerivAt_ccmRgdStep_zero`, `exists_pos_forall_mem_Ioo_ccmRgdStep_lt`, `coupledPhaseCost`,
  `coupledPhaseCost_ccmRgdStep_one_lt`.

-/

@[expose] public section

open Bundle Filter Function Metric Module Set Topology
open scoped ContDiff Gradient Manifold RealInnerProductSpace

noncomputable section

namespace Papers.«arxiv_2507_06883».PowerFlow

/-! ### Section II-B: Minimizer Set and Compact Attainment (Eq. (1)) -/

section MinimizerSet

/-- The subset of a search space `S` at which a real-valued cost function `f` attains its minimum
over `S`. -/
def minimizerSet {α : Type*} (S : Set α) (f : α → ℝ) : Set α :=
  {x ∈ S | IsMinOn f S x}

/-- Definitional unfolding of `minimizerSet`. -/
theorem minimizerSet_def {α : Type*} (S : Set α) (f : α → ℝ) :
    minimizerSet S f = {x ∈ S | IsMinOn f S x} :=
  rfl

@[simp, grind =]
theorem mem_minimizerSet_iff {α : Type*} {S : Set α} {f : α → ℝ} {x : α} :
    x ∈ minimizerSet S f ↔ x ∈ S ∧ IsMinOn f S x :=
  Iff.rfl

/-- Witness that `minimizerSet` can be empty: `Real.exp` attains no minimum on `ℝ`. -/
theorem minimizerSet_exp_eq_empty : minimizerSet Set.univ Real.exp = ∅ := by
  ext x
  simp only [mem_minimizerSet_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
  intro hx
  exact (Real.exp_lt_exp.2 (sub_one_lt x)).not_ge (hx (mem_univ (x - 1)))

/-- Every continuous real-valued cost function on a nonempty compact search space `S` has a
nonempty minimizer set. -/
theorem minimizerSet_nonempty_of_isCompact {α : Type*} [TopologicalSpace α] {S : Set α}
    {f : α → ℝ} (hS : S.Nonempty) (hK : IsCompact S) (hf : ContinuousOn f S) :
    (minimizerSet S f).Nonempty := by
  obtain ⟨x, hxS, hxmin⟩ := hK.exists_isMinOn hS hf
  exact ⟨x, mem_minimizerSet_iff.2 ⟨hxS, hxmin⟩⟩

end MinimizerSet

/-! ### Section II-B: Immersed Submanifold Gradient Projection & Steepest Ascent (Eq. (2)) -/

section ImmersedGradient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- For any Riemannian manifold `M` immersed at `x` into a real Hilbert space `F` via `ι : M → F`
(`MDifferentiableAt I 𝓘(ℝ, F) ι x`) whose Riemannian inner product on `TangentSpace I x` is induced
by `mvfderiv I ι x`, the ambient pushforward of `TauCeti.Manifold.mgradient I (f ∘ ι) x` equals the
orthogonal projection `Submodule.starProjection` of `gradient f (ι x)` onto the tangent range. -/
theorem mvfderiv_mgradient_eq_starProjection_of_inner
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [RiemannianBundle (fun y : M ↦ TangentSpace I y)]
    {ι : M → F} {x : M} (hι_diff : MDifferentiableAt I 𝓘(ℝ, F) ι x)
    (hinner : ∀ v w : TangentSpace I x, ⟪v, w⟫ = ⟪mvfderiv I ι x v, mvfderiv I ι x w⟫)
    {f : F → ℝ} (hf : DifferentiableAt ℝ f (ι x)) :
    mvfderiv I ι x (TauCeti.Manifold.mgradient I (f ∘ ι) x) =
      (LinearMap.range (mvfderiv I ι x).toLinearMap).starProjection (gradient f (ι x)) := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self (mvfderiv I ι x).toLinearMap _) ?_
  rintro w ⟨ξ, rfl⟩
  change ⟪gradient f (ι x) - mvfderiv I ι x (TauCeti.Manifold.mgradient I (f ∘ ι) x),
    mvfderiv I ι x ξ⟫ = 0
  rw [inner_sub_left, inner_gradient_left, ← hinner, TauCeti.Manifold.inner_mgradient,
    TauCeti.mvfderiv_comp_apply_of_differentiableAt hf hι_diff, sub_self]

/-- For a `C^(k+1)` immersion `ι : M → F` of a finite-dimensional manifold `M` into a real Hilbert
space `F` equipping `M` with `TauCeti.inducedRiemannianMetric ι hι hinj`, the ambient pushforward
of the Riemannian gradient of `f ∘ ι` at `x` equals the orthogonal projection
`Submodule.starProjection` of `gradient f (ι x)` onto the tangent range
`LinearMap.range (mvfderiv I ι x).toLinearMap`. -/
theorem mvfderiv_mgradient_induced_eq_starProjection
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {k : ℕ∞ω} {ι : M → F} (hι : ContMDiff I 𝓘(ℝ, F) (k + 1) ι)
    (hinj : ∀ y, Injective (mvfderiv I ι y)) {f : F → ℝ} {x : M}
    (hf : DifferentiableAt ℝ f (ι x)) :
    let _ := (⟨(TauCeti.inducedRiemannianMetric ι hι hinj).toRiemannianMetric⟩ :
      RiemannianBundle (fun y : M ↦ TangentSpace I y))
    mvfderiv I ι x (TauCeti.Manifold.mgradient I (f ∘ ι) x) =
      (LinearMap.range (mvfderiv I ι x).toLinearMap).starProjection (gradient f (ι x)) := by
  dsimp only
  let _ : RiemannianBundle (fun y : M ↦ TangentSpace I y) :=
    ⟨(TauCeti.inducedRiemannianMetric ι hι hinj).toRiemannianMetric⟩
  exact mvfderiv_mgradient_eq_starProjection_of_inner
    (((hι x).of_le le_add_self).mdifferentiableAt one_ne_zero)
    (fun v w ↦ TauCeti.inducedRiemannianMetric_inner ι hι hinj x v w) hf

section SteepestAscent

variable [RiemannianBundle (fun y : M ↦ TangentSpace I y)]

/-- Cauchy–Schwarz steepest-ascent bound on a Riemannian manifold: for any unit tangent vector `v`
(`‖v‖ = 1`), `mvfderiv I g x v ≤ ‖TauCeti.Manifold.mgradient I g x‖`. -/
theorem mvfderiv_le_norm_mgradient_of_norm_eq_one {g : M → ℝ} {x : M} {v : TangentSpace I x}
    (hv : ‖v‖ = 1) :
    mvfderiv I g x v ≤ ‖TauCeti.Manifold.mgradient I g x‖ := by
  rw [← TauCeti.Manifold.inner_mgradient]
  calc ⟪TauCeti.Manifold.mgradient I g x, v⟫
      ≤ ‖TauCeti.Manifold.mgradient I g x‖ * ‖v‖ := real_inner_le_norm _ _
    _ = ‖TauCeti.Manifold.mgradient I g x‖ := by rw [hv, mul_one]

/-- Steepest-ascent direction characterization: when `TauCeti.Manifold.mgradient I g x ≠ 0`, a unit
tangent vector `v` (`‖v‖ = 1`) achieves the maximum directional derivative
`‖TauCeti.Manifold.mgradient I g x‖` if and only if `v` is the normalized Riemannian gradient. -/
theorem mvfderiv_eq_norm_mgradient_iff {g : M → ℝ} {x : M} {v : TangentSpace I x}
    (hv : ‖v‖ = 1) (hg : TauCeti.Manifold.mgradient I g x ≠ 0) :
    mvfderiv I g x v = ‖TauCeti.Manifold.mgradient I g x‖ ↔
      v = ‖TauCeti.Manifold.mgradient I g x‖⁻¹ • TauCeti.Manifold.mgradient I g x := by
  set w := TauCeti.Manifold.mgradient I g x
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.2 hg
  have hnorm_ne : ‖w‖ ≠ 0 := hnorm_pos.ne'
  set u : TangentSpace I x := ‖w‖⁻¹ • w
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_ne]
  have hw_eq : w = ‖w‖ • u := by
    rw [smul_smul, mul_inv_cancel₀ hnorm_ne, one_smul]
  rw [← TauCeti.Manifold.inner_mgradient]
  change ⟪w, v⟫ = ‖w‖ ↔ v = u
  have hinner : ⟪w, v⟫ = ‖w‖ * ⟪u, v⟫ := by
    conv_lhs => rw [hw_eq]
    exact real_inner_smul_left u v ‖w‖
  rw [hinner, eq_comm (a := v), ← inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hu hv]
  constructor
  · intro h
    exact mul_left_cancel₀ hnorm_ne (by linarith)
  · intro h
    rw [h, mul_one]

/-- First-order Riemannian optimality at a local extremum on a boundaryless manifold: if `g` has a
local extremum at `x`, then `TauCeti.Manifold.mgradient I g x = 0`. -/
theorem mgradient_eq_zero_of_isLocalExtr [I.Boundaryless] {g : M → ℝ} {x : M}
    (h : IsLocalExtr g x) : TauCeti.Manifold.mgradient I g x = 0 :=
  TauCeti.Manifold.mgradient_eq_zero_iff.2 (TauCeti.mem_criticalPoints.1 h.mem_criticalPoints)

/-- First-order Riemannian optimality at a local minimum on a boundaryless manifold: if `g` has a
local minimum at `x`, then `TauCeti.Manifold.mgradient I g x = 0`. -/
theorem mgradient_eq_zero_of_isLocalMin [I.Boundaryless] {g : M → ℝ} {x : M}
    (h : IsLocalMin g x) : TauCeti.Manifold.mgradient I g x = 0 :=
  mgradient_eq_zero_of_isLocalExtr h.isExtrFilter

/-- First-order Riemannian optimality at a local maximum on a boundaryless manifold: if `g` has a
local maximum at `x`, then `TauCeti.Manifold.mgradient I g x = 0`. -/
theorem mgradient_eq_zero_of_isLocalMax [I.Boundaryless] {g : M → ℝ} {x : M}
    (h : IsLocalMax g x) : TauCeti.Manifold.mgradient I g x = 0 :=
  mgradient_eq_zero_of_isLocalExtr h.isExtrFilter

end SteepestAscent

end ImmersedGradient

/-! ### Section II-C: Complex Circle Manifold & Topological Dimension Obstruction (Tables II–III) -/

section ComplexCircleGeometry

/-- The real dimension of `ℂ` written as `1 + 1`, activating Mathlib's stereographic `ChartedSpace`
and `IsManifold (𝓡 1) ω` instances together with TauCeti's round `RiemannianBundle` instance on
`Metric.sphere (0 : ℂ) 1`. -/
instance instFactFinrankRealComplexSucc : Fact (finrank ℝ ℂ = 1 + 1) :=
  finrank_real_complex_fact'

/-- The Complex Circle Manifold `S¹ = {z ∈ ℂ | ‖z‖ = 1}` as a 1-dimensional real analytic manifold
with the induced round Riemannian metric. -/
abbrev ComplexCircle : Type := Metric.sphere (0 : ℂ) 1

/-- The Complex Circle Manifold `Metric.sphere (0 : ℂ) 1` is compact in `ℂ`. -/
theorem isCompact_complexCircle : IsCompact (Metric.sphere (0 : ℂ) 1) :=
  isCompact_sphere (0 : ℂ) 1

/-- The angular exponential `θ ↦ exp(θ * I)` maps `[0, 2π)` bijectively onto the Complex Circle
Manifold `Metric.sphere (0 : ℂ) 1`. -/
theorem bijOn_exp_Ico_complexCircle :
    Set.BijOn (fun θ : ℝ ↦ Complex.exp (θ * Complex.I))
      (Set.Ico 0 (2 * Real.pi)) (Metric.sphere (0 : ℂ) 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro θ _
    rw [mem_sphere_zero_iff_norm]
    exact Complex.norm_exp_ofReal_mul_I θ
  · intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have hcirc : Circle.exp θ₁ = Circle.exp θ₂ := Circle.ext hEq
    exact Circle.exp_injOn_Ico (by linarith) hθ₁ hθ₂ hcirc
  · intro z hz
    let w : Circle := ⟨z, hz⟩
    let α : ℝ := Complex.arg z
    have hα_gt : -Real.pi < α := Complex.neg_pi_lt_arg z
    have hα_le : α ≤ Real.pi := Complex.arg_le_pi z
    have hexp_α : Complex.exp (α * Complex.I) = z := congrArg Subtype.val (Circle.exp_arg w)
    by_cases hnonneg : 0 ≤ α
    · refine ⟨α, ⟨hnonneg, by linarith [Real.pi_pos]⟩, hexp_α⟩
    · push Not at hnonneg
      refine ⟨α + 2 * Real.pi, ⟨by linarith, by linarith⟩, ?_⟩
      have hper : Circle.exp (α + 2 * Real.pi) = Circle.exp α := Circle.exp_add_two_pi α
      exact (congrArg Subtype.val hper).trans hexp_α

/-- Stereographic local chart around `z : ComplexCircle` valued directly in `ℝ`, obtained by
composing `stereographic' 1 (-z)` with the coordinate equivalence to `ℝ`. -/
def complexCircleChartReal (z : ComplexCircle) : OpenPartialHomeomorph ComplexCircle ℝ :=
  (stereographic' 1 (-z)).transHomeomorph
    (((EuclideanSpace.equiv (Fin 1) ℝ).trans
      (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ)).toHomeomorph)

@[simp]
theorem mem_complexCircleChartReal_source (z : ComplexCircle) :
    z ∈ (complexCircleChartReal z).source := by
  simpa [complexCircleChartReal] using ne_neg_of_mem_unit_sphere ℝ z

@[simp, grind =]
theorem complexCircleChartReal_target (z : ComplexCircle) :
    (complexCircleChartReal z).target = Set.univ := by
  simp [complexCircleChartReal]

/-- Around every point `z` of `ComplexCircle`, there exist an open neighborhood `U` of `z` in
`ComplexCircle` and an open subset `V` of `ℝ` that are homeomorphic. -/
theorem exists_open_nhds_homeomorph_open_real (z : ComplexCircle) :
    ∃ (U : Set ComplexCircle) (V : Set ℝ),
      IsOpen U ∧ z ∈ U ∧ IsOpen V ∧ Nonempty (U ≃ₜ V) :=
  ⟨(complexCircleChartReal z).source, (complexCircleChartReal z).target,
    (complexCircleChartReal z).open_source, mem_complexCircleChartReal_source z,
    (complexCircleChartReal z).open_target, ⟨(complexCircleChartReal z).toHomeomorphSourceTarget⟩⟩

/-- Line segment path inside a punctured ball `Metric.ball 0 r \ {0}` when `0 ∉ segment ℝ u v`. -/
private lemma joinedIn_punctured_ball_zero_of_notMem_segment
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {r : ℝ} {u v : W}
    (hu : u ∈ Metric.ball (0 : W) r \ {0}) (hv : v ∈ Metric.ball (0 : W) r \ {0})
    (hseg : (0 : W) ∉ segment ℝ u v) :
    JoinedIn (Metric.ball (0 : W) r \ {0}) u v := by
  have hsub : segment ℝ u v ⊆ Metric.ball (0 : W) r \ {0} := by
    intro x hx
    refine ⟨(convex_ball (0 : W) r).segment_subset hu.1 hv.1 hx, ?_⟩
    rintro ⟨rfl⟩
    exact hseg hx
  refine ⟨{
    toFun := fun t : unitInterval ↦ (1 - (t : ℝ)) • u + (t : ℝ) • v
    continuous_toFun := by fun_prop
    source' := by simp
    target' := by simp }, ?_⟩
  intro t
  apply hsub
  exact ⟨1 - (t : ℝ), (t : ℝ), sub_nonneg.2 t.2.2, t.2.1, sub_add_cancel 1 (t : ℝ), rfl⟩

/-- If `u ≠ 0`, `z ≠ 0`, and `z` is not a real scalar multiple of `u`, then `0 ∉ segment ℝ u z`. -/
private lemma zero_notMem_segment_of_forall_ne_smul
    {W : Type*} [AddCommGroup W] [Module ℝ W] [NoZeroSMulDivisors ℝ W]
    {u z : W} (hu : u ≠ 0) (hz : ∀ c : ℝ, z ≠ c • u) :
    (0 : W) ∉ segment ℝ u z := by
  rintro ⟨a, b, ha, hb, hab, hcomb⟩
  have hb_ne : b ≠ 0 := by
    intro hb0
    rw [hb0, zero_smul, add_zero] at hcomb
    have ha_ne : a ≠ 0 := by linarith
    exact hu ((smul_eq_zero.1 hcomb).resolve_left ha_ne)
  have hz_eq : z = (-(a / b)) • u := by
    have hbz : b • z = (-a) • u := eq_neg_of_add_eq_zero_right hcomb |>.trans (neg_smul a u).symm
    calc z = b⁻¹ • (b • z) := by rw [inv_smul_smul₀ hb_ne]
      _ = b⁻¹ • ((-a) • u) := by rw [hbz]
      _ = (-(a / b)) • u := by rw [smul_smul]; ring_nf
  exact hz (-(a / b)) hz_eq

/-- In any real normed space possessing two `ℝ`-linearly independent vectors `e₁, e₂`, every
punctured open ball `Metric.ball q r \ {q}` (`0 < r`) is connected. -/
private lemma isConnected_punctured_ball_of_linearIndependent_pair
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e₁ e₂ : W}
    (hind : ∀ a b : ℝ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0)
    (q : W) {r : ℝ} (hr : 0 < r) :
    IsConnected (Metric.ball q r \ {q}) := by
  have he₁_ne : e₁ ≠ 0 := fun h ↦ by
    have h10 := (hind 1 0 (by simp [h])).1
    norm_num at h10
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by
    have h01 := (hind 0 1 (by simp [h])).2
    norm_num at h01
  have hpath0 : IsPathConnected (Metric.ball (0 : W) r \ {0}) := by
    have hw₀_mem : (r / (2 * ‖e₁‖)) • e₁ ∈ Metric.ball (0 : W) r \ {0} := by
      have hne : ‖e₁‖ ≠ 0 := norm_ne_zero_iff.2 he₁_ne
      have hpos : 0 < r / (2 * ‖e₁‖) := by positivity
      refine ⟨?_, smul_ne_zero hpos.ne' he₁_ne⟩
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le]
      have hcalc : r / (2 * ‖e₁‖) * ‖e₁‖ = r / 2 := by field_simp
      linarith
    refine isPathConnected_iff.2 ⟨⟨_, hw₀_mem⟩, fun u hu v hv ↦ ?_⟩
    by_cases hseg : (0 : W) ∉ segment ℝ u v
    · exact joinedIn_punctured_ball_zero_of_notMem_segment hu hv hseg
    · push Not at hseg
      have hu0 : u ≠ 0 := hu.2
      have hv0 : v ≠ 0 := hv.2
      obtain ⟨a, b, ha, hb, hab, hcomb⟩ := hseg
      have hb_ne : b ≠ 0 := by
        intro hb0
        rw [hb0, zero_smul, add_zero] at hcomb
        exact hu0 ((smul_eq_zero.1 hcomb).resolve_left (by linarith))
      have ha_ne : a ≠ 0 := by
        intro ha0
        rw [ha0, zero_smul, zero_add] at hcomb
        exact hv0 ((smul_eq_zero.1 hcomb).resolve_left hb_ne)
      have hv_smul : v = (-(a / b)) • u := by
        have hbv : b • v = (-a) • u :=
          (eq_neg_of_add_eq_zero_right hcomb).trans (neg_smul a u).symm
        calc v = b⁻¹ • (b • v) := by rw [inv_smul_smul₀ hb_ne]
          _ = b⁻¹ • ((-a) • u) := by rw [hbv]
          _ = (-(a / b)) • u := by rw [smul_smul]; ring_nf
      have hex_indep : (∀ c : ℝ, e₁ ≠ c • u) ∨ (∀ c : ℝ, e₂ ≠ c • u) := by
        by_contra! hboth
        obtain ⟨⟨c₁, hc₁⟩, ⟨c₂, hc₂⟩⟩ := hboth
        have hc₁_ne : c₁ ≠ 0 := by
          intro h0
          exact he₁_ne (by simp [hc₁, h0])
        have hrel : c₂ • e₁ + (-c₁) • e₂ = 0 := by
          rw [hc₁, hc₂, smul_smul, smul_smul, ← add_smul]
          have hsc : c₂ * c₁ + -c₁ * c₂ = 0 := by ring
          rw [hsc, zero_smul]
        exact hc₁_ne (neg_eq_zero.1 (hind c₂ (-c₁) hrel).2)
      have join_via : ∀ e : W, e ≠ 0 → (∀ c : ℝ, e ≠ c • u) →
          JoinedIn (Metric.ball (0 : W) r \ {0}) u v := by
        intro e he_ne he_not_smul
        have hne_norm : ‖e‖ ≠ 0 := norm_ne_zero_iff.2 he_ne
        set s : ℝ := r / (2 * ‖e‖)
        have hs_pos : 0 < s := by positivity
        set z : W := s • e
        have hz_mem : z ∈ Metric.ball (0 : W) r \ {0} := by
          refine ⟨?_, smul_ne_zero hs_pos.ne' he_ne⟩
          rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hs_pos.le]
          have hcalc : s * ‖e‖ = r / 2 := by simp [s]; field_simp
          linarith
        have hz_not_u : ∀ c : ℝ, z ≠ c • u := by
          intro c hzc
          apply he_not_smul (s⁻¹ * c)
          calc e = s⁻¹ • z := by simp [z, inv_smul_smul₀ hs_pos.ne']
            _ = (s⁻¹ * c) • u := by rw [hzc, smul_smul]
        have hz_not_v : ∀ c : ℝ, z ≠ c • v := by
          intro c hzv
          exact hz_not_u (c * -(a / b)) (by rw [hzv, hv_smul, smul_smul])
        have huz := joinedIn_punctured_ball_zero_of_notMem_segment hu hz_mem
          (zero_notMem_segment_of_forall_ne_smul hu0 hz_not_u)
        have hvz := joinedIn_punctured_ball_zero_of_notMem_segment hv hz_mem
          (zero_notMem_segment_of_forall_ne_smul hv0 hz_not_v)
        exact huz.trans hvz.symm
      rcases hex_indep with h1 | h2
      · exact join_via e₁ he₁_ne h1
      · exact join_via e₂ he₂_ne h2
  have hshift : Metric.ball q r \ {q} = (fun x : W ↦ q + x) '' (Metric.ball (0 : W) r \ {0}) := by
    ext x
    constructor
    · rintro ⟨hx_ball, hx_ne⟩
      refine ⟨x - q, ⟨?_, sub_ne_zero.2 hx_ne⟩, add_sub_cancel q x⟩
      simpa [mem_ball_zero_iff, dist_eq_norm] using hx_ball
    · rintro ⟨y, ⟨hy_ball, hy_ne⟩, rfl⟩
      refine ⟨?_, fun h ↦ hy_ne (add_left_cancel (h.trans (add_zero q).symm))⟩
      rw [mem_ball_zero_iff] at hy_ball
      simpa [dist_eq_norm] using hy_ball
  rw [hshift]
  exact hpath0.isConnected.image _ (continuous_const.add continuous_id).continuousOn

/-- Topological dimension obstruction between `ComplexCircle` and any real normed space containing
a 2-dimensional real subspace: no nonempty open subset of `ComplexCircle` is homeomorphic to an
open subset of `W`. -/
private lemma isEmpty_homeomorph_open_complexCircle_of_linearIndependent_pair
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e₁ e₂ : W}
    (hind : ∀ a b : ℝ, a • e₁ + b • e₂ = 0 → a = 0 ∧ b = 0)
    {U : Set (Metric.sphere (0 : ℂ) 1)} (hU : IsOpen U) (hne : U.Nonempty)
    {V : Set W} (hV : IsOpen V) :
    IsEmpty (U ≃ₜ V) := by
  refine ⟨fun h ↦ ?_⟩
  classical
  obtain ⟨p, hpU⟩ := hne
  let p₀ : U := ⟨p, hpU⟩
  let q : W := (h p₀ : V)
  let e := complexCircleChartReal p
  let W₀ : Set U := {x : U | (x : Metric.sphere (0 : ℂ) 1) ∈ e.source}
  have hW₀_open : IsOpen W₀ := e.open_source.preimage continuous_subtype_val
  have hp₀_mem : p₀ ∈ W₀ := mem_complexCircleChartReal_source p
  have himg_open : IsOpen (Subtype.val '' (h '' W₀) : Set W) :=
    hV.isOpenMap_subtype_val _ (h.isOpenMap W₀ hW₀_open)
  have hq_mem : q ∈ (Subtype.val '' (h '' W₀) : Set W) := ⟨h p₀, ⟨p₀, hp₀_mem, rfl⟩, rfl⟩
  obtain ⟨r, hr, hball_sub⟩ := Metric.isOpen_iff.1 himg_open q hq_mem
  have hball_V : Metric.ball q r ⊆ V := by
    intro w hw
    obtain ⟨y, -, rfl⟩ := hball_sub hw
    exact y.2
  let B_V : Set V := {y : V | (y : W) ∈ Metric.ball q r}
  have hBV_open : IsOpen B_V := Metric.isOpen_ball.preimage continuous_subtype_val
  let S : Set (Metric.sphere (0 : ℂ) 1) := Subtype.val '' (h.symm '' B_V)
  have hS_open : IsOpen S := hU.isOpenMap_subtype_val _ (h.symm.isOpenMap B_V hBV_open)
  have hS_sub : S ⊆ e.source := by
    rintro _ ⟨_, ⟨y, hyB, rfl⟩, rfl⟩
    obtain ⟨_, ⟨x', hx'W₀, rfl⟩, hy_eq⟩ := hball_sub hyB
    have hx'y : h x' = y := Subtype.ext hy_eq
    have hsymm_eq : h.symm y = x' := by rw [← hx'y, Homeomorph.symm_apply_apply]
    rw [hsymm_eq]
    exact hx'W₀
  have heS_open : IsOpen (e '' S) := e.isOpen_image_of_subset_source hS_open hS_sub
  let φ : W → ℝ := fun w ↦
    if hw : w ∈ V then e (h.symm ⟨w, hw⟩ : Metric.sphere (0 : ℂ) 1) else 0
  have hφ_eq_on : ∀ w (hw : w ∈ Metric.ball q r),
      φ w = e (h.symm ⟨w, hball_V hw⟩ : Metric.sphere (0 : ℂ) 1) := by
    intro w hw
    dsimp only [φ]
    split_ifs with hwV
    · rfl
    · exact (hwV (hball_V hw)).elim
  have hmem_S_of_ball : ∀ w (hw : w ∈ Metric.ball q r),
      (h.symm ⟨w, hball_V hw⟩ : Metric.sphere (0 : ℂ) 1) ∈ S := by
    intro w hw
    exact ⟨h.symm ⟨w, hball_V hw⟩, ⟨⟨w, hball_V hw⟩, hw, rfl⟩, rfl⟩
  have hφ_image_ball : φ '' Metric.ball q r = e '' S := by
    ext t
    constructor
    · rintro ⟨w, hw, rfl⟩
      rw [hφ_eq_on w hw]
      exact ⟨_, hmem_S_of_ball w hw, rfl⟩
    · rintro ⟨_, ⟨_, ⟨y, hyB, rfl⟩, rfl⟩, rfl⟩
      exact ⟨y.1, hyB, hφ_eq_on y.1 hyB⟩
  have hφ_injOn : InjOn φ (Metric.ball q r) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hEq' : e (h.symm ⟨w₁, hball_V hw₁⟩ : Metric.sphere (0 : ℂ) 1) =
        e (h.symm ⟨w₂, hball_V hw₂⟩ : Metric.sphere (0 : ℂ) 1) :=
      (hφ_eq_on w₁ hw₁).symm.trans (hEq.trans (hφ_eq_on w₂ hw₂))
    have hsub_eq := e.injOn (hS_sub (hmem_S_of_ball w₁ hw₁)) (hS_sub (hmem_S_of_ball w₂ hw₂)) hEq'
    have hsymm_eq : h.symm ⟨w₁, hball_V hw₁⟩ = h.symm ⟨w₂, hball_V hw₂⟩ := Subtype.ext hsub_eq
    exact congrArg Subtype.val (h.symm.injective hsymm_eq)
  have hφ_contOn : ContinuousOn φ (Metric.ball q r) := by
    let g : Metric.ball q r → Metric.sphere (0 : ℂ) 1 :=
      fun w ↦ (h.symm ⟨w.1, hball_V w.2⟩ : Metric.sphere (0 : ℂ) 1)
    have hg_cont : Continuous g :=
      continuous_subtype_val.comp (h.symm.continuous.comp
        (Continuous.subtype_mk continuous_subtype_val fun w ↦ hball_V w.2))
    have hg_mem : ∀ w : Metric.ball q r, g w ∈ e.source :=
      fun w ↦ hS_sub (hmem_S_of_ball w.1 w.2)
    have hcomp_cont : Continuous (fun w : Metric.ball q r ↦ e (g w)) :=
      e.continuousOn.comp_continuous hg_cont hg_mem
    rw [continuousOn_iff_continuous_domRestrict]
    refine hcomp_cont.congr fun w ↦ ?_
    exact (hφ_eq_on w.1 w.2).symm
  have hq_ball : q ∈ Metric.ball q r := mem_ball_self hr
  let t₀ : ℝ := φ q
  have ht₀_mem : t₀ ∈ e '' S := hφ_image_ball ▸ mem_image_of_mem φ hq_ball
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.isOpen_iff.1 heS_open t₀ ht₀_mem
  rw [← hφ_image_ball] at hδ_sub
  let K : Set ℝ := φ '' (Metric.ball q r \ {q})
  have hK_conn : IsConnected K :=
    (isConnected_punctured_ball_of_linearIndependent_pair hind q hr).image φ
      (hφ_contOn.mono sdiff_subset)
  have hleft_mem_ball : t₀ - δ / 2 ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |(t₀ - δ / 2) - t₀| = δ / 2 := by
      rw [sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hδ)]
    linarith
  have hright_mem_ball : t₀ + δ / 2 ∈ Metric.ball t₀ δ := by
    rw [Metric.mem_ball, Real.dist_eq]
    have h1 : |(t₀ + δ / 2) - t₀| = δ / 2 := by
      rw [add_sub_cancel_left, abs_of_pos (half_pos hδ)]
    linarith
  obtain ⟨w₁, hw₁, hw₁_eq⟩ := hδ_sub hleft_mem_ball
  obtain ⟨w₂, hw₂, hw₂_eq⟩ := hδ_sub hright_mem_ball
  have hw₁_ne : w₁ ≠ q := fun hEq ↦ by linarith [show φ w₁ = t₀ from hEq ▸ rfl]
  have hw₂_ne : w₂ ≠ q := fun hEq ↦ by linarith [show φ w₂ = t₀ from hEq ▸ rfl]
  have hleft_K : t₀ - δ / 2 ∈ K := ⟨w₁, ⟨hw₁, hw₁_ne⟩, hw₁_eq⟩
  have hright_K : t₀ + δ / 2 ∈ K := ⟨w₂, ⟨hw₂, hw₂_ne⟩, hw₂_eq⟩
  have ht₀_Icc : t₀ ∈ Set.Icc (t₀ - δ / 2) (t₀ + δ / 2) := ⟨by linarith, by linarith⟩
  have ht₀_K : t₀ ∈ K := hK_conn.isPreconnected.Icc_subset hleft_K hright_K ht₀_Icc
  obtain ⟨w, ⟨hw_ball, hw_ne⟩, hw_eq⟩ := ht₀_K
  exact hw_ne (hφ_injOn hw_ball hq_ball hw_eq)

/-- Topological refutation of complex-manifold charts on `S¹` in dimension `n ≥ 1`: for every
`1 ≤ n`, every nonempty open subset `U` of `Metric.sphere (0 : ℂ) 1`, and every open subset `V`
of `Fin n → ℂ`, there is no homeomorphism `U ≃ₜ V`. -/
theorem isEmpty_homeomorph_open_complexCircle_open_complex_pi
    {n : ℕ} (hn : 1 ≤ n) {U : Set (Metric.sphere (0 : ℂ) 1)} (hU : IsOpen U) (hne : U.Nonempty)
    {V : Set (Fin n → ℂ)} (hV : IsOpen V) :
    IsEmpty (U ≃ₜ V) := by
  let i₀ : Fin n := ⟨0, by omega⟩
  refine isEmpty_homeomorph_open_complexCircle_of_linearIndependent_pair
    (e₁ := Pi.single i₀ (1 : ℂ)) (e₂ := Pi.single i₀ Complex.I) (fun a b hab ↦ ?_) hU hne hV
  have h_at := congr_fun hab i₀
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, Pi.zero_apply, Complex.real_smul,
    mul_one] at h_at
  have hre := congrArg Complex.re h_at
  have him := congrArg Complex.im h_at
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
  exact ⟨hre, him⟩

/-- One-dimensional corollary of `isEmpty_homeomorph_open_complexCircle_open_complex_pi`: no
nonempty open subset `U` of `Metric.sphere (0 : ℂ) 1` is homeomorphic to any open subset `V`
of `ℂ`. -/
theorem isEmpty_homeomorph_open_complexCircle_open_complex
    {U : Set (Metric.sphere (0 : ℂ) 1)} (hU : IsOpen U) (hne : U.Nonempty)
    {V : Set ℂ} (hV : IsOpen V) :
    IsEmpty (U ≃ₜ V) := by
  refine isEmpty_homeomorph_open_complexCircle_of_linearIndependent_pair
    (e₁ := (1 : ℂ)) (e₂ := Complex.I) (fun a b hab ↦ ?_) hU hne hV
  have hre := congrArg Complex.re hab
  have him := congrArg Complex.im hab
  simp only [Complex.real_smul, mul_one, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.zero_re,
    Complex.add_im, Complex.mul_im, zero_add, Complex.zero_im] at hre him
  exact ⟨hre, him⟩

/-- Explicit ambient formula for the Riemannian gradient on `ComplexCircle`: for `f : ℂ → ℝ`
differentiable over `ℝ` at `z : Metric.sphere (0 : ℂ) 1`, the ambient pushforward of
`TauCeti.Manifold.mgradient (𝓡 1) (f ∘ Subtype.val) z` is
`gradient f z - (Complex.re (star z * gradient f z)) • z`. -/
theorem mvfderiv_coe_mgradient_complexCircle {f : ℂ → ℝ} {z : Metric.sphere (0 : ℂ) 1}
    (hf : DifferentiableAt ℝ f (z : ℂ)) :
    mvfderiv (𝓡 1) Subtype.val z (TauCeti.Manifold.mgradient (𝓡 1) (f ∘ Subtype.val) z) =
      gradient f (z : ℂ) - (Complex.re (star (z : ℂ) * gradient f (z : ℂ))) • (z : ℂ) := by
  have hproj := mvfderiv_mgradient_eq_starProjection_of_inner (I := 𝓡 1)
    (ι := (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ))
    ((contMDiff_coe_sphere (m := 1) z).mdifferentiableAt one_ne_zero)
    (TauCeti.inner_tangentSpace_sphere z) hf
  let K₁ : Submodule ℝ ℂ :=
    LinearMap.range (mvfderiv (𝓡 1) (Subtype.val : Metric.sphere (0 : ℂ) 1 → ℂ) z).toLinearMap
  have hrange : K₁ = (ℝ ∙ (z : ℂ))ᗮ := range_mvfderiv_subtypeVal z
  have hstar : K₁.starProjection (gradient f (z : ℂ)) =
      (ℝ ∙ (z : ℂ))ᗮ.starProjection (gradient f (z : ℂ)) := by
    refine K₁.eq_starProjection_of_mem_orthogonal ?_ ?_
    · rw [hrange]
      exact (ℝ ∙ (z : ℂ))ᗮ.starProjection_apply_mem _
    · rw [hrange]
      exact (ℝ ∙ (z : ℂ))ᗮ.sub_starProjection_mem_orthogonal _
  rw [hproj, hstar, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere z), Complex.inner,
    RCLike.star_def, mul_comm]

end ComplexCircleGeometry

/-! ### Section III: PV-Bus Phasor Circle and Unit-Modulus Retraction (Eqs. (3)–(8)) -/

section Retraction

/-- The fixed-magnitude complex phasor circle `S¹(vRef) = {z ∈ ℂ | ‖z‖ = vRef}` at a PV bus with
specified voltage magnitude `vRef`. -/
def pvPhasorCircle (vRef : ℝ) : Set ℂ :=
  Metric.sphere (0 : ℂ) vRef

/-- Definitional unfolding of `pvPhasorCircle`. -/
theorem pvPhasorCircle_def (vRef : ℝ) :
    pvPhasorCircle vRef = Metric.sphere (0 : ℂ) vRef :=
  rfl

@[simp, grind =]
theorem mem_pvPhasorCircle_iff {vRef : ℝ} {z : ℂ} :
    z ∈ pvPhasorCircle vRef ↔ ‖z‖ = vRef :=
  mem_sphere_zero_iff_norm

@[simp, grind =]
theorem pvPhasorCircle_one : pvPhasorCircle 1 = Metric.sphere (0 : ℂ) 1 :=
  rfl

/-- Every PV-bus phasor `vRef * exp(θ * I)` with `0 ≤ vRef` lies on `pvPhasorCircle vRef`. -/
theorem mul_exp_mem_pvPhasorCircle {vRef : ℝ} (hv : 0 ≤ vRef) (θ : ℝ) :
    (vRef : ℂ) * Complex.exp (θ * Complex.I) ∈ pvPhasorCircle vRef := by
  rw [mem_pvPhasorCircle_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- For `0 ≤ vRef`, the angular parameterization `θ ↦ vRef * exp(θ * I)` over `[0, 2π)` has image
equal to `pvPhasorCircle vRef`. -/
theorem image_mul_exp_Ico_eq_pvPhasorCircle {vRef : ℝ} (hv : 0 ≤ vRef) :
    (fun θ : ℝ ↦ (vRef : ℂ) * Complex.exp (θ * Complex.I)) '' Set.Ico 0 (2 * Real.pi) =
      pvPhasorCircle vRef := by
  ext z
  constructor
  · rintro ⟨θ, -, rfl⟩
    exact mul_exp_mem_pvPhasorCircle hv θ
  · intro hz
    rw [mem_pvPhasorCircle_iff] at hz
    rcases hv.eq_or_lt with rfl | hv_pos
    · refine ⟨0, ⟨le_rfl, Real.two_pi_pos⟩, ?_⟩
      simp [norm_eq_zero.1 hz]
    · have hz_unit : z / (vRef : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_div, hz, Complex.norm_real,
          Real.norm_of_nonneg hv_pos.le, div_self hv_pos.ne']
      obtain ⟨θ, hθ, hθ_eq⟩ := bijOn_exp_Ico_complexCircle.surjOn hz_unit
      refine ⟨θ, hθ, ?_⟩
      dsimp only at hθ_eq ⊢
      rw [hθ_eq, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hv_pos.ne')]

/-- Pythagorean tangent-orthogonality identity on `ComplexCircle`: if `z ∈ S¹` and `v ∈ ℂ` is
orthogonal to `z` for the real inner product (`⟪z, v⟫_ℝ = 0`), then `‖z + v‖² = 1 + ‖v‖²`. -/
theorem norm_add_sq_of_mem_complexCircle_of_inner_eq_zero (z : Metric.sphere (0 : ℂ) 1) {v : ℂ}
    (hv : ⟪(z : ℂ), v⟫ = 0) :
    ‖(z : ℂ) + v‖ ^ 2 = 1 + ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, norm_eq_of_mem_sphere z, hv, mul_zero, add_zero, one_pow]

/-- Lower bound `1 ≤ ‖z + v‖` for `z ∈ S¹` and any tangent vector `v` orthogonal to `z`. -/
theorem one_le_norm_add_of_mem_complexCircle_of_inner_eq_zero (z : Metric.sphere (0 : ℂ) 1) {v : ℂ}
    (hv : ⟪(z : ℂ), v⟫ = 0) :
    1 ≤ ‖(z : ℂ) + v‖ := by
  have hsq := norm_add_sq_of_mem_complexCircle_of_inner_eq_zero z hv
  nlinarith [norm_nonneg ((z : ℂ) + v), sq_nonneg ‖v‖]

/-- Nonvanishing `(z : ℂ) + v ≠ 0` for `z ∈ S¹` and any tangent vector `v` orthogonal to `z`,
ensuring that radial unit-modulus retraction never divides by zero on tangent updates. -/
theorem add_ne_zero_of_mem_complexCircle_of_inner_eq_zero (z : Metric.sphere (0 : ℂ) 1) {v : ℂ}
    (hv : ⟪(z : ℂ), v⟫ = 0) :
    (z : ℂ) + v ≠ 0 := by
  intro h0
  have hle := one_le_norm_add_of_mem_complexCircle_of_inner_eq_zero z hv
  rw [h0, norm_zero] at hle
  linarith

/-- Ambient radial retraction map `w ↦ w / ‖w‖` onto the Complex Circle Manifold. -/
def ccmRetractPoint (w : ℂ) : ℂ :=
  w / ‖w‖

/-- Definitional unfolding of `ccmRetractPoint`. -/
theorem ccmRetractPoint_def (w : ℂ) : ccmRetractPoint w = w / ‖w‖ :=
  rfl

/-- Real-scalar form `ccmRetractPoint w = ‖w‖⁻¹ • w`. -/
theorem ccmRetractPoint_eq_inv_norm_smul (w : ℂ) : ccmRetractPoint w = ‖w‖⁻¹ • w := by
  rw [ccmRetractPoint_def, div_eq_mul_inv, mul_comm, ← Complex.ofReal_inv, Complex.real_smul]

/-- For every nonzero `w ∈ ℂ`, `ccmRetractPoint w` has unit modulus. -/
theorem ccmRetractPoint_mem_complexCircle {w : ℂ} (hw : w ≠ 0) :
    ccmRetractPoint w ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, ccmRetractPoint_def, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.2 hw)]

@[simp, grind =]
theorem ccmRetractPoint_coe_eq (z : Metric.sphere (0 : ℂ) 1) :
    ccmRetractPoint (z : ℂ) = (z : ℂ) := by
  rw [ccmRetractPoint_def, norm_eq_of_mem_sphere z, Complex.ofReal_one, div_one]

/-- Tangent-bundle retraction on `ComplexCircle`, sending a point `z ∈ S¹` and an ambient tangent
vector `v ∈ (ℝ ∙ z)ᗮ` to `(z + v) / ‖z + v‖ ∈ S¹`. -/
def ccmRetract (z : Metric.sphere (0 : ℂ) 1) (v : (ℝ ∙ (z : ℂ))ᗮ) : Metric.sphere (0 : ℂ) 1 :=
  ⟨ccmRetractPoint ((z : ℂ) + (v : ℂ)),
    ccmRetractPoint_mem_complexCircle (add_ne_zero_of_mem_complexCircle_of_inner_eq_zero z
      (Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2))⟩

/-- Definitional unfolding of `ccmRetract`. -/
theorem ccmRetract_def (z : Metric.sphere (0 : ℂ) 1) (v : (ℝ ∙ (z : ℂ))ᗮ) :
    ccmRetract z v =
      ⟨ccmRetractPoint ((z : ℂ) + (v : ℂ)),
        ccmRetractPoint_mem_complexCircle (add_ne_zero_of_mem_complexCircle_of_inner_eq_zero z
          (Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2))⟩ :=
  rfl

@[simp, grind =]
theorem coe_ccmRetract (z : Metric.sphere (0 : ℂ) 1) (v : (ℝ ∙ (z : ℂ))ᗮ) :
    (ccmRetract z v : ℂ) = ccmRetractPoint ((z : ℂ) + (v : ℂ)) :=
  rfl

@[simp, grind =]
theorem ccmRetract_zero (z : Metric.sphere (0 : ℂ) 1) : ccmRetract z 0 = z := by
  ext
  simp

/-- Exact fixed-point property of `ccmRetract`: a tangent step `v ∈ (ℝ ∙ z)ᗮ` retracts back to `z`
if and only if `v = 0`. -/
@[simp]
theorem ccmRetract_eq_self_iff (z : Metric.sphere (0 : ℂ) 1) (v : (ℝ ∙ (z : ℂ))ᗮ) :
    ccmRetract z v = z ↔ v = 0 := by
  constructor
  · intro h
    have hcoe : ccmRetractPoint ((z : ℂ) + (v : ℂ)) = (z : ℂ) := congrArg Subtype.val h
    rw [ccmRetractPoint_eq_inv_norm_smul] at hcoe
    have hv_orth : ⟪(z : ℂ), (v : ℂ)⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2
    have hnorm_pos : 0 < ‖(z : ℂ) + (v : ℂ)‖ :=
      lt_of_lt_of_le zero_lt_one (one_le_norm_add_of_mem_complexCircle_of_inner_eq_zero z hv_orth)
    have hmul : (z : ℂ) + (v : ℂ) = ‖(z : ℂ) + (v : ℂ)‖ • (z : ℂ) := by
      calc (z : ℂ) + (v : ℂ)
          = ‖(z : ℂ) + (v : ℂ)‖ • (‖(z : ℂ) + (v : ℂ)‖⁻¹ • ((z : ℂ) + (v : ℂ))) := by
            rw [smul_smul, mul_inv_cancel₀ hnorm_pos.ne', one_smul]
        _ = ‖(z : ℂ) + (v : ℂ)‖ • (z : ℂ) := by rw [hcoe]
    set c : ℝ := ‖(z : ℂ) + (v : ℂ)‖ - 1
    have hv_eq : (v : ℂ) = c • (z : ℂ) := by
      rw [sub_smul, one_smul]
      exact eq_sub_of_add_eq' hmul
    have hz_norm_sq : ⟪(z : ℂ), (z : ℂ)⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere z, one_pow]
    have hscalar : c = 0 := by
      have h0 : ⟪(z : ℂ), (v : ℂ)⟫ = c * ⟪(z : ℂ), (z : ℂ)⟫ := by
        rw [hv_eq, real_inner_smul_right]
      rw [hv_orth, hz_norm_sq, mul_one] at h0
      exact h0.symm
    apply Subtype.ext
    rw [hv_eq, hscalar, zero_smul, Submodule.coe_zero]
  · rintro rfl
    exact ccmRetract_zero z

/-- First-order retraction consistency (`d/dt|_{t=0} Retr_z(t v) = v`) on `ComplexCircle`. -/
theorem hasDerivAt_ccmRetract_zero (z : Metric.sphere (0 : ℂ) 1) (v : (ℝ ∙ (z : ℂ))ᗮ) :
    HasDerivAt (fun t : ℝ ↦ (ccmRetract z (t • v) : ℂ)) (v : ℂ) 0 := by
  have hv_orth : ⟪(z : ℂ), (v : ℂ)⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 v.2
  have hfun : (fun t : ℝ ↦ (ccmRetract z (t • v) : ℂ)) =
      fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖(v : ℂ)‖ ^ 2))⁻¹ • ((z : ℂ) + t • (v : ℂ)) := by
    ext t
    rw [coe_ccmRetract, Submodule.coe_smul_of_tower, ccmRetractPoint_eq_inv_norm_smul]
    have htv_orth : ⟪(z : ℂ), t • (v : ℂ)⟫ = 0 := by rw [real_inner_smul_right, hv_orth, mul_zero]
    have hsq := norm_add_sq_of_mem_complexCircle_of_inner_eq_zero z htv_orth
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hsq
    have hnorm : ‖(z : ℂ) + t • (v : ℂ)‖ = Real.sqrt (1 + t ^ 2 * ‖(v : ℂ)‖ ^ 2) := by
      rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
    rw [hnorm]
  rw [hfun]
  have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖(v : ℂ)‖ ^ 2) 0 0 := by
    convert ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖(v : ℂ)‖ ^ 2)).const_add (1 : ℝ) using 1
    ring
  have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ‖(v : ℂ)‖ ^ 2)) 0 0 := by
    convert hpoly.sqrt (by norm_num) using 1
    norm_num
  have hinv : HasDerivAt (fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * ‖(v : ℂ)‖ ^ 2))⁻¹) 0 0 := by
    convert hsqrt.inv (by norm_num) using 1
    norm_num
  have hlin : HasDerivAt (fun t : ℝ ↦ (z : ℂ) + t • (v : ℂ)) (v : ℂ) 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).smul_const (v : ℂ)).const_add (z : ℂ) using 1
    simp
  convert hinv.smul hlin using 1
  simp

end Retraction

/-! ### Section III (Steps 5–6) & Section IV: Product CCM & Riemannian Gradient Descent -/

section ProductRGD

/-- Product Complex Circle Manifold `(S¹)^N` representing `N` unit-modulus complex bus phasors. -/
abbrev CCMVec (N : ℕ) : Type := Fin N → Metric.sphere (0 : ℂ) 1

/-- Coordinatewise Euclidean partial gradient of `f : (Fin N → ℂ) → ℝ` at `w : Fin N → ℂ`,
defined as the Riesz dual in `ℂ` of `fderiv ℝ f w` along the `i`-th complex coordinate. -/
def ccmEuclideanGrad {N : ℕ} (f : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (i : Fin N) : ℂ :=
  (InnerProductSpace.toDual ℝ ℂ).symm
    ((fderiv ℝ f w).comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i))

/-- Definitional unfolding of `ccmEuclideanGrad`. -/
theorem ccmEuclideanGrad_def {N : ℕ} (f : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (i : Fin N) :
    ccmEuclideanGrad f w i =
      (InnerProductSpace.toDual ℝ ℂ).symm
        ((fderiv ℝ f w).comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i)) :=
  rfl

/-- Riesz characterization of the `i`-th coordinate Euclidean gradient `ccmEuclideanGrad f w i`. -/
@[grind =]
theorem inner_ccmEuclideanGrad_left {N : ℕ} (f : (Fin N → ℂ) → ℝ) (w : Fin N → ℂ) (i : Fin N)
    (u : ℂ) :
    ⟪ccmEuclideanGrad f w i, u⟫ = fderiv ℝ f w (Pi.single i u) := by
  rw [ccmEuclideanGrad_def, ← InnerProductSpace.toDual_apply_apply,
    LinearIsometryEquiv.apply_symm_apply]
  rfl

/-- When `f` is differentiable at `w`, `ccmEuclideanGrad f w i` agrees with `gradient` of the
`i`-th coordinate slice `u ↦ f (Function.update w i u)` at `w i`. -/
theorem ccmEuclideanGrad_eq_gradient_update {N : ℕ} {f : (Fin N → ℂ) → ℝ} {w : Fin N → ℂ}
    (hf : DifferentiableAt ℝ f w) (i : Fin N) :
    ccmEuclideanGrad f w i = gradient (fun u : ℂ ↦ f (Function.update w i u)) (w i) := by
  have hupd_eq : (fun u : ℂ ↦ Function.update w i u) =
      fun u : ℂ ↦ w + ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i (u - w i) := by
    ext u j
    by_cases hji : j = i
    · subst hji
      simp
    · simp [hji]
  have hupd_fderiv : HasFDerivAt (fun u : ℂ ↦ Function.update w i u)
      (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i) (w i) := by
    rw [hupd_eq]
    simpa using (hasFDerivAt_const w (w i)).add
      ((ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i).hasFDerivAt.comp (w i)
        ((hasFDerivAt_id (w i)).sub (hasFDerivAt_const (w i) (w i))))
  have hslice : HasFDerivAt (fun u : ℂ ↦ f (Function.update w i u))
      ((fderiv ℝ f w).comp (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i))
      (w i) := by
    have hf_at : HasFDerivAt f (fderiv ℝ f w) (Function.update w i (w i)) := by
      rw [Function.update_eq_self]
      exact hf.hasFDerivAt
    exact hf_at.comp (w i) hupd_fderiv
  apply ext_inner_left ℝ
  intro u
  rw [real_inner_comm, inner_ccmEuclideanGrad_left, real_inner_comm, inner_gradient_left,
    hslice.fderiv]
  rfl

/-- Coordinatewise tangent Riemannian gradient of `f : (Fin N → ℂ) → ℝ` at `z : CCMVec N`, valued
in `(ℝ ∙ z_i)ᗮ`. -/
def ccmTangentGrad {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) (i : Fin N) :
    (ℝ ∙ (z i : ℂ))ᗮ :=
  (ℝ ∙ (z i : ℂ))ᗮ.orthogonalProjectionOnto (ccmEuclideanGrad f (fun j ↦ (z j : ℂ)) i)

/-- Definitional unfolding of `ccmTangentGrad`. -/
theorem ccmTangentGrad_def {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) (i : Fin N) :
    ccmTangentGrad f z i =
      (ℝ ∙ (z i : ℂ))ᗮ.orthogonalProjectionOnto (ccmEuclideanGrad f (fun j ↦ (z j : ℂ)) i) :=
  rfl

@[simp, grind =]
theorem coe_ccmTangentGrad {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) (i : Fin N) :
    (ccmTangentGrad f z i : ℂ) =
      (ℝ ∙ (z i : ℂ))ᗮ.starProjection (ccmEuclideanGrad f (fun j ↦ (z j : ℂ)) i) :=
  rfl

/-- Ambient Riemannian gradient of `f : (Fin N → ℂ) → ℝ` at `z : CCMVec N` read in `Fin N → ℂ`. -/
def ccmAmbientGrad {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) : Fin N → ℂ :=
  fun i ↦ (ccmTangentGrad f z i : ℂ)

/-- Definitional unfolding of `ccmAmbientGrad`. -/
theorem ccmAmbientGrad_def {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) :
    ccmAmbientGrad f z = fun i ↦ (ccmTangentGrad f z i : ℂ) :=
  rfl

@[simp, grind =]
theorem ccmAmbientGrad_apply {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) (i : Fin N) :
    ccmAmbientGrad f z i = (ccmTangentGrad f z i : ℂ) :=
  rfl

/-- Explicit projection formula for each component `ccmAmbientGrad f z i`. -/
theorem ccmAmbientGrad_apply_eq_sub {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) (i : Fin N) :
    ccmAmbientGrad f z i =
      ccmEuclideanGrad f (fun j ↦ (z j : ℂ)) i -
        (Complex.re (star (z i : ℂ) * ccmEuclideanGrad f (fun j ↦ (z j : ℂ)) i)) • (z i : ℂ) := by
  rw [ccmAmbientGrad_apply, coe_ccmTangentGrad, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_unit_singleton ℝ (norm_eq_of_mem_sphere (z i)), Complex.inner,
    RCLike.star_def, mul_comm]

/-- Componentwise compatibility of `ccmAmbientGrad` with `TauCeti.Manifold.mgradient` on `S¹`:
when `f` is differentiable at `z`, `ccmAmbientGrad f z i` is the ambient pushforward of the
Riemannian gradient on `Metric.sphere (0 : ℂ) 1` of the `i`-th coordinate restriction of `f`. -/
theorem ccmAmbientGrad_eq_mvfderiv_mgradient_update {N : ℕ} {f : (Fin N → ℂ) → ℝ} {z : CCMVec N}
    (hf : DifferentiableAt ℝ f (fun j ↦ (z j : ℂ))) (i : Fin N) :
    ccmAmbientGrad f z i =
      mvfderiv (𝓡 1) Subtype.val (z i)
        (TauCeti.Manifold.mgradient (𝓡 1)
          (fun u : Metric.sphere (0 : ℂ) 1 ↦ f (Function.update (fun j ↦ (z j : ℂ)) i (u : ℂ)))
          (z i)) := by
  let g : ℂ → ℝ := fun u ↦ f (Function.update (fun j ↦ (z j : ℂ)) i u)
  have hupd_eq : (fun u : ℂ ↦ Function.update (fun j ↦ (z j : ℂ)) i u) =
      fun u : ℂ ↦ (fun j ↦ (z j : ℂ)) +
        ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin N ↦ ℂ) i (u - (z i : ℂ)) := by
    ext u j
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji]
  have hg_diff : DifferentiableAt ℝ g (z i : ℂ) := by
    have hinner : DifferentiableAt ℝ (fun u : ℂ ↦ Function.update (fun j ↦ (z j : ℂ)) i u)
        (z i : ℂ) := by
      rw [hupd_eq]
      fun_prop
    have hval : Function.update (fun j ↦ (z j : ℂ)) i (z i : ℂ) = fun j ↦ (z j : ℂ) :=
      Function.update_eq_self i _
    exact (hval.symm ▸ hf).comp (z i : ℂ) hinner
  change ccmAmbientGrad f z i =
    mvfderiv (𝓡 1) Subtype.val (z i) (TauCeti.Manifold.mgradient (𝓡 1) (g ∘ Subtype.val) (z i))
  rw [mvfderiv_coe_mgradient_complexCircle hg_diff, ← ccmEuclideanGrad_eq_gradient_update hf i,
    ccmAmbientGrad_apply_eq_sub]

/-- Single step of Algorithm 1 (Riemannian Gradient Descent) on `CCMVec N`:
`x_{k+1} = R_{x_k}(-α grad f(x_k))`. -/
def ccmRgdStep {N : ℕ} (f : (Fin N → ℂ) → ℝ) (α : ℝ) (z : CCMVec N) : CCMVec N :=
  fun i ↦ ccmRetract (z i) ((-α) • ccmTangentGrad f z i)

/-- Definitional unfolding of `ccmRgdStep`. -/
theorem ccmRgdStep_def {N : ℕ} (f : (Fin N → ℂ) → ℝ) (α : ℝ) (z : CCMVec N) :
    ccmRgdStep f α z = fun i ↦ ccmRetract (z i) ((-α) • ccmTangentGrad f z i) :=
  rfl

@[simp, grind =]
theorem ccmRgdStep_apply {N : ℕ} (f : (Fin N → ℂ) → ℝ) (α : ℝ) (z : CCMVec N) (i : Fin N) :
    ccmRgdStep f α z i = ccmRetract (z i) ((-α) • ccmTangentGrad f z i) :=
  rfl

@[simp, grind =]
theorem ccmRgdStep_zero {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) :
    ccmRgdStep f 0 z = z := by
  ext i
  simp

/-- Fixed-point stationarity of `ccmRgdStep`: for every nonzero step size `α ≠ 0`, `z` is a fixed
point of `ccmRgdStep f α` if and only if `ccmAmbientGrad f z = 0`. -/
theorem ccmRgdStep_eq_self_iff {N : ℕ} (f : (Fin N → ℂ) → ℝ) {α : ℝ} (hα : α ≠ 0) (z : CCMVec N) :
    ccmRgdStep f α z = z ↔ ccmAmbientGrad f z = 0 := by
  rw [funext_iff, funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [ccmRgdStep_apply, ccmRetract_eq_self_iff, smul_eq_zero, neg_eq_zero,
    or_iff_right hα, Subtype.ext_iff, Submodule.coe_zero, ccmAmbientGrad_apply, Pi.zero_apply]

/-- `k`-step iterate of Riemannian Gradient Descent on `CCMVec N` starting from `z₀`. -/
def ccmRgdIter {N : ℕ} (f : (Fin N → ℂ) → ℝ) (α : ℝ) (z₀ : CCMVec N) : ℕ → CCMVec N
  | 0 => z₀
  | k + 1 => ccmRgdStep f α (ccmRgdIter f α z₀ k)

/-- Definitional unfolding of `ccmRgdIter` at `0`. -/
@[simp, grind =]
theorem ccmRgdIter_zero {N : ℕ} (f : (Fin N → ℂ) → ℝ) (α : ℝ) (z₀ : CCMVec N) :
    ccmRgdIter f α z₀ 0 = z₀ :=
  rfl

/-- Definitional unfolding of `ccmRgdIter` at `k + 1`. -/
@[simp, grind =]
theorem ccmRgdIter_succ {N : ℕ} (f : (Fin N → ℂ) → ℝ) (α : ℝ) (z₀ : CCMVec N) (k : ℕ) :
    ccmRgdIter f α z₀ (k + 1) = ccmRgdStep f α (ccmRgdIter f α z₀ k) :=
  rfl

/-- Stationary points of `ccmAmbientGrad` remain fixed across all `ccmRgdIter` iterations. -/
theorem ccmRgdIter_eq_self_of_ccmAmbientGrad_eq_zero {N : ℕ} (f : (Fin N → ℂ) → ℝ) (α : ℝ)
    {z : CCMVec N} (hz : ccmAmbientGrad f z = 0) (k : ℕ) :
    ccmRgdIter f α z k = z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ccmRgdIter_succ, ih]
    by_cases hα : α = 0
    · subst hα; exact ccmRgdStep_zero f z
    · exact (ccmRgdStep_eq_self_iff f hα z).2 hz

/-- First-order directional derivative of the cost `f` along the retracted gradient-descent curve
`t ↦ ccmRgdStep f t z` at `t = 0`: the initial slope equals `- ∑ i, ‖ccmAmbientGrad f z i‖ ^ 2`. -/
theorem hasDerivAt_ccmRgdStep_zero {N : ℕ} {f : (Fin N → ℂ) → ℝ} {z : CCMVec N}
    (hf : DifferentiableAt ℝ f (fun i ↦ (z i : ℂ))) :
    HasDerivAt (fun t : ℝ ↦ f (fun i ↦ (ccmRgdStep f t z i : ℂ)))
      (-∑ i : Fin N, ‖ccmAmbientGrad f z i‖ ^ 2) 0 := by
  let γ : ℝ → Fin N → ℂ := fun t i ↦ (ccmRgdStep f t z i : ℂ)
  have hγ0 : γ 0 = fun i ↦ (z i : ℂ) := by
    ext i
    simp [γ]
  have hγ_deriv : HasDerivAt γ (-ccmAmbientGrad f z) 0 := by
    rw [hasDerivAt_pi]
    intro i
    have hrew : (fun t : ℝ ↦ γ t i) =
        fun t : ℝ ↦ (ccmRetract (z i) (t • (-ccmTangentGrad f z i)) : ℂ) := by
      ext t
      simp [γ, neg_smul, smul_neg]
    rw [hrew]
    simpa [ccmAmbientGrad_apply] using hasDerivAt_ccmRetract_zero (z i) (-ccmTangentGrad f z i)
  have hf_at : HasFDerivAt f (fderiv ℝ f (fun i ↦ (z i : ℂ))) (γ 0) := by
    rw [hγ0]
    exact hf.hasFDerivAt
  have hcomp : HasDerivAt (f ∘ γ)
      (fderiv ℝ f (fun i ↦ (z i : ℂ)) (-ccmAmbientGrad f z)) 0 :=
    hf_at.comp_hasDerivAt 0 hγ_deriv
  suffices hval : fderiv ℝ f (fun i ↦ (z i : ℂ)) (-ccmAmbientGrad f z) =
      -∑ i : Fin N, ‖ccmAmbientGrad f z i‖ ^ 2 by
    simpa [Function.comp_def, γ, hval] using hcomp
  rw [map_neg, neg_inj]
  conv_lhs => rw [← Finset.univ_sum_single (ccmAmbientGrad f z), map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← inner_ccmEuclideanGrad_left]
  set g_i := ccmEuclideanGrad f (fun j ↦ (z j : ℂ)) i
  set v_i := (ccmTangentGrad f z i : ℂ)
  change ⟪g_i, v_i⟫ = ‖v_i‖ ^ 2
  have hv_mem : v_i ∈ (ℝ ∙ (z i : ℂ))ᗮ := (ccmTangentGrad f z i).2
  have horth : ⟪g_i - v_i, v_i⟫ = 0 :=
    Submodule.starProjection_inner_eq_zero g_i v_i hv_mem
  rw [inner_sub_left, sub_eq_zero] at horth
  rw [horth, real_inner_self_eq_norm_sq]

/-- Strict local descent of Algorithm 1 (`ccmRgdStep`): at any non-stationary point
(`ccmAmbientGrad f z ≠ 0`) where `f` is differentiable, there exists `α₀ > 0` such that every step
size `α ∈ (0, α₀)` strictly reduces the objective value `f`. -/
theorem exists_pos_forall_mem_Ioo_ccmRgdStep_lt {N : ℕ} {f : (Fin N → ℂ) → ℝ} {z : CCMVec N}
    (hf : DifferentiableAt ℝ f (fun i ↦ (z i : ℂ))) (hg : ccmAmbientGrad f z ≠ 0) :
    ∃ α₀ > 0, ∀ α ∈ Set.Ioo 0 α₀,
      f (fun i ↦ (ccmRgdStep f α z i : ℂ)) < f (fun i ↦ (z i : ℂ)) := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hg
  have hsum_pos : 0 < ∑ i : Fin N, ‖ccmAmbientGrad f z i‖ ^ 2 := by
    refine lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.2 hi₀)) ?_
    exact Finset.single_le_sum (f := fun i : Fin N ↦ ‖ccmAmbientGrad f z i‖ ^ 2)
      (fun i _ ↦ sq_nonneg _) (Finset.mem_univ i₀)
  let φ : ℝ → ℝ := fun t ↦ f (fun i ↦ (ccmRgdStep f t z i : ℂ))
  have hφ0 : φ 0 = f (fun i ↦ (z i : ℂ)) := by simp [φ]
  have hderiv : HasDerivAt φ (-∑ i : Fin N, ‖ccmAmbientGrad f z i‖ ^ 2) 0 :=
    hasDerivAt_ccmRgdStep_zero hf
  rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
  have hlt : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (φ t - φ 0) < 0 := by
    simpa only [zero_add, smul_eq_mul] using
      hderiv.eventually (gt_mem_nhds (neg_lt_zero.2 hsum_pos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlt
  obtain ⟨α₀, hα₀_pos, hα₀⟩ := hlt
  refine ⟨α₀, hα₀_pos, fun α hα ↦ ?_⟩
  have hdist : dist α 0 < α₀ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hα.1]
    exact hα.2
  have hquot : α⁻¹ * (φ α - φ 0) < 0 := hα₀ hdist hα.1.ne'
  have hsub_neg : φ α - φ 0 < 0 := by
    by_contra! hnonneg
    have hprod : 0 ≤ α⁻¹ * (φ α - φ 0) := mul_nonneg (inv_nonneg.2 hα.1.le) hnonneg
    linarith
  rw [← hφ0]
  linarith

/-! ### Stopping Criterion (Eq. (9)) and Step 6 Validation Metrics -/

/-- Squared `L²` norm `∑ i, ‖ccmAmbientGrad f z i‖ ^ 2` of the product Riemannian gradient on
`CCMVec N`. -/
def ccmGradNormSq {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) : ℝ :=
  ∑ i : Fin N, ‖ccmAmbientGrad f z i‖ ^ 2

/-- Definitional unfolding of `ccmGradNormSq`. -/
theorem ccmGradNormSq_def {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) :
    ccmGradNormSq f z = ∑ i : Fin N, ‖ccmAmbientGrad f z i‖ ^ 2 :=
  rfl

/-- Nonnegativity of `ccmGradNormSq`. -/
theorem ccmGradNormSq_nonneg {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) :
    0 ≤ ccmGradNormSq f z :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

@[simp, grind =]
theorem ccmGradNormSq_eq_zero_iff {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) :
    ccmGradNormSq f z = 0 ↔ ccmAmbientGrad f z = 0 := by
  rw [ccmGradNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _), funext_iff]
  simp

/-- Riemannian `L²` norm `√(∑ i, ‖ccmAmbientGrad f z i‖ ^ 2)` of the gradient on `CCMVec N`. -/
def ccmGradNorm {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) : ℝ :=
  Real.sqrt (ccmGradNormSq f z)

/-- Definitional unfolding of `ccmGradNorm`. -/
theorem ccmGradNorm_def {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) :
    ccmGradNorm f z = Real.sqrt (ccmGradNormSq f z) :=
  rfl

/-- Nonnegativity of `ccmGradNorm`. -/
theorem ccmGradNorm_nonneg {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) :
    0 ≤ ccmGradNorm f z :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem ccmGradNorm_eq_zero_iff {N : ℕ} (f : (Fin N → ℂ) → ℝ) (z : CCMVec N) :
    ccmGradNorm f z = 0 ↔ ccmAmbientGrad f z = 0 := by
  rw [ccmGradNorm_def, Real.sqrt_eq_zero (ccmGradNormSq_nonneg f z), ccmGradNormSq_eq_zero_iff]

/-- Gradient-norm stopping criterion `‖∇_M f(z)‖ < ε` on `CCMVec N` (Eq. (9)). -/
def ccmStoppingCriterion {N : ℕ} (f : (Fin N → ℂ) → ℝ) (ε : ℝ) (z : CCMVec N) : Prop :=
  ccmGradNorm f z < ε

/-- Definitional unfolding of `ccmStoppingCriterion`. -/
theorem ccmStoppingCriterion_def {N : ℕ} (f : (Fin N → ℂ) → ℝ) (ε : ℝ) (z : CCMVec N) :
    ccmStoppingCriterion f ε z ↔ ccmGradNorm f z < ε :=
  Iff.rfl

/-- For any positive tolerance `0 < ε`, the stopping criterion `ccmStoppingCriterion f ε z` holds
if and only if `ccmGradNormSq f z < ε ^ 2`. -/
@[simp, grind =]
theorem ccmStoppingCriterion_iff_gradNormSq_lt_sq {N : ℕ} {f : (Fin N → ℂ) → ℝ} {ε : ℝ}
    (hε : 0 < ε) (z : CCMVec N) :
    ccmStoppingCriterion f ε z ↔ ccmGradNormSq f z < ε ^ 2 := by
  rw [ccmStoppingCriterion_def, ccmGradNorm_def, Real.sqrt_lt' hε]

/-- Nonpositive thresholds `ε ≤ 0` never satisfy `ccmStoppingCriterion`. -/
theorem not_ccmStoppingCriterion_of_nonpos {N : ℕ} (f : (Fin N → ℂ) → ℝ) {ε : ℝ}
    (hε : ε ≤ 0) (z : CCMVec N) :
    ¬ccmStoppingCriterion f ε z :=
  not_lt_of_ge (hε.trans (ccmGradNorm_nonneg f z))

/-- Every stationary point (`ccmAmbientGrad f z = 0`) satisfies `ccmStoppingCriterion f ε z` for
all positive thresholds `0 < ε`. -/
theorem ccmStoppingCriterion_of_ccmAmbientGrad_eq_zero {N : ℕ} {f : (Fin N → ℂ) → ℝ} {ε : ℝ}
    (hε : 0 < ε) {z : CCMVec N} (hz : ccmAmbientGrad f z = 0) :
    ccmStoppingCriterion f ε z := by
  rw [ccmStoppingCriterion_def, (ccmGradNorm_eq_zero_iff f z).2 hz]
  exact hε

/-- Active power loss reduction `ΔP_loss = P_loss^conv - P_loss^MO` comparing a conventional solver
against Manifold Optimization. -/
def powerLossReduction (pLossConv pLossMo : ℝ) : ℝ :=
  pLossConv - pLossMo

/-- Definitional unfolding of `powerLossReduction`. -/
theorem powerLossReduction_def (pLossConv pLossMo : ℝ) :
    powerLossReduction pLossConv pLossMo = pLossConv - pLossMo :=
  rfl

@[simp, grind =]
theorem powerLossReduction_eq (pLossConv pLossMo : ℝ) :
    powerLossReduction pLossConv pLossMo = pLossConv - pLossMo :=
  rfl

/-- Positive power loss reduction occurs iff manifold-optimized loss is strictly below
conventional loss. -/
@[grind =]
theorem powerLossReduction_pos_iff {pLossConv pLossMo : ℝ} :
    0 < powerLossReduction pLossConv pLossMo ↔ pLossMo < pLossConv :=
  sub_pos

/-- Voltage stability margin improvement `ΔVSM = VSM^MO - VSM^conv`. -/
def vsmImprovement (vsmMo vsmConv : ℝ) : ℝ :=
  vsmMo - vsmConv

/-- Definitional unfolding of `vsmImprovement`. -/
theorem vsmImprovement_def (vsmMo vsmConv : ℝ) :
    vsmImprovement vsmMo vsmConv = vsmMo - vsmConv :=
  rfl

@[simp, grind =]
theorem vsmImprovement_eq (vsmMo vsmConv : ℝ) :
    vsmImprovement vsmMo vsmConv = vsmMo - vsmConv :=
  rfl

/-- Positive voltage stability margin improvement occurs iff `vsmConv < vsmMo`. -/
@[grind =]
theorem vsmImprovement_pos_iff {vsmMo vsmConv : ℝ} :
    0 < vsmImprovement vsmMo vsmConv ↔ vsmConv < vsmMo :=
  sub_pos

/-- Computational time savings `t_savings = t_conv - t_MO`. -/
def timeSavings (tConv tMo : ℝ) : ℝ :=
  tConv - tMo

/-- Definitional unfolding of `timeSavings`. -/
theorem timeSavings_def (tConv tMo : ℝ) :
    timeSavings tConv tMo = tConv - tMo :=
  rfl

@[simp, grind =]
theorem timeSavings_eq (tConv tMo : ℝ) :
    timeSavings tConv tMo = tConv - tMo :=
  rfl

/-- Positive computational time savings occur iff `tMo < tConv`. -/
@[grind =]
theorem timeSavings_pos_iff {tConv tMo : ℝ} :
    0 < timeSavings tConv tMo ↔ tMo < tConv :=
  sub_pos

/-! ### Concrete Non-Degenerate Two-Bus Coupled Phase-Alignment Witness (`N = 2`) -/

/-- Two-bus coupled phase-alignment cost `f(z₁, z₂) = -Re(z₁ * star z₂)` on `Fin 2 → ℂ`, modeling
active power transfer alignment across a lossless two-bus line. -/
def coupledPhaseCost (w : Fin 2 → ℂ) : ℝ :=
  -Complex.re (w 0 * star (w 1))

/-- Definitional unfolding of `coupledPhaseCost`. -/
theorem coupledPhaseCost_def (w : Fin 2 → ℂ) :
    coupledPhaseCost w = -Complex.re (w 0 * star (w 1)) :=
  rfl

@[simp, grind =]
theorem coupledPhaseCost_apply (w : Fin 2 → ℂ) :
    coupledPhaseCost w = -(w 0 * star (w 1)).re :=
  rfl

/-- Real Fréchet differentiability of `coupledPhaseCost` everywhere on `Fin 2 → ℂ`. -/
theorem differentiable_coupledPhaseCost : Differentiable ℝ coupledPhaseCost := by
  have h : coupledPhaseCost =
      fun w : Fin 2 → ℂ ↦
        -Complex.reCLM
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 0 w) *
            Complex.conjCLE (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℂ) 1 w)) :=
    rfl
  rw [h]
  fun_prop

/-- Quadrature initial voltage phasor vector `(1, I) ∈ CCMVec 2` (`90°` phase separation). -/
def quadratureInit : CCMVec 2 :=
  ![⟨1, by simp⟩, ⟨Complex.I, by simp⟩]

/-- Definitional unfolding of `quadratureInit`. -/
theorem quadratureInit_def :
    quadratureInit = ![⟨1, by simp⟩, ⟨Complex.I, by simp⟩] :=
  rfl

@[simp, grind =]
theorem quadratureInit_zero : (quadratureInit 0 : ℂ) = 1 :=
  rfl

@[simp, grind =]
theorem quadratureInit_one : (quadratureInit 1 : ℂ) = Complex.I :=
  rfl

/-- At `quadratureInit = (1, I)`, the coupled phase-alignment cost vanishes. -/
@[grind =]
theorem coupledPhaseCost_quadratureInit :
    coupledPhaseCost (fun i ↦ (quadratureInit i : ℂ)) = 0 := by
  simp

/-- Exact ambient Riemannian gradient of `coupledPhaseCost` at `quadratureInit = (1, I)`:
`ccmAmbientGrad coupledPhaseCost quadratureInit = ![-I, -1]`. -/
theorem ccmAmbientGrad_coupledPhaseCost_quadratureInit :
    ccmAmbientGrad coupledPhaseCost quadratureInit = ![-Complex.I, -1] := by
  let w₀ : Fin 2 → ℂ := fun i ↦ (quadratureInit i : ℂ)
  have heucl0 : ccmEuclideanGrad coupledPhaseCost w₀ 0 = -Complex.I := by
    rw [ccmEuclideanGrad_eq_gradient_update (differentiable_coupledPhaseCost w₀) 0]
    have hslice0 : (fun u : ℂ ↦ coupledPhaseCost (Function.update w₀ 0 u)) =
        ⇑(InnerProductSpace.toDual ℝ ℂ (-Complex.I)) := by
      ext u
      simp [w₀, coupledPhaseCost, InnerProductSpace.toDual_apply_apply, Complex.inner]
    rw [hslice0]
    exact ((InnerProductSpace.toDual ℝ ℂ (-Complex.I)).hasFDerivAt (x := w₀ 0)
      |>.hasGradientAt.gradient).trans ((InnerProductSpace.toDual ℝ ℂ).symm_apply_apply _)
  have heucl1 : ccmEuclideanGrad coupledPhaseCost w₀ 1 = -1 := by
    rw [ccmEuclideanGrad_eq_gradient_update (differentiable_coupledPhaseCost w₀) 1]
    have hslice1 : (fun u : ℂ ↦ coupledPhaseCost (Function.update w₀ 1 u)) =
        ⇑(InnerProductSpace.toDual ℝ ℂ (-1)) := by
      ext u
      simp [w₀, coupledPhaseCost, InnerProductSpace.toDual_apply_apply, Complex.inner]
    rw [hslice1]
    exact ((InnerProductSpace.toDual ℝ ℂ (-1)).hasFDerivAt (x := w₀ 1)
      |>.hasGradientAt.gradient).trans ((InnerProductSpace.toDual ℝ ℂ).symm_apply_apply _)
  ext i
  fin_cases i
  · rw [ccmAmbientGrad_apply_eq_sub]
    simp [w₀, heucl0]
  · rw [ccmAmbientGrad_apply_eq_sub]
    simp [w₀, heucl1]

/-- Non-stationarity of `quadratureInit` for `coupledPhaseCost`: its Riemannian gradient is
nonzero. -/
theorem ccmAmbientGrad_coupledPhaseCost_quadratureInit_ne_zero :
    ccmAmbientGrad coupledPhaseCost quadratureInit ≠ 0 := by
  intro h0
  have h_at := congr_fun h0 1
  rw [ccmAmbientGrad_coupledPhaseCost_quadratureInit] at h_at
  simp at h_at

/-- Squared Riemannian gradient norm of `coupledPhaseCost` at `quadratureInit` equals `2`. -/
@[simp, grind =]
theorem ccmGradNormSq_coupledPhaseCost_quadratureInit :
    ccmGradNormSq coupledPhaseCost quadratureInit = 2 := by
  rw [ccmGradNormSq_def, Fin.sum_univ_two, ccmAmbientGrad_coupledPhaseCost_quadratureInit]
  norm_num

/-- At unit step size `α = 1`, `ccmRgdStep` from `quadratureInit` aligns both bus phasors to equal
unit complex numbers, yielding cost `-1`. -/
private lemma coupledPhaseCost_ccmRgdStep_one_quadratureInit_eq_neg_one :
    coupledPhaseCost (fun i ↦ (ccmRgdStep coupledPhaseCost 1 quadratureInit i : ℂ)) = -1 := by
  have h0 : (ccmTangentGrad coupledPhaseCost quadratureInit 0 : ℂ) = -Complex.I := by
    rw [← ccmAmbientGrad_apply, ccmAmbientGrad_coupledPhaseCost_quadratureInit]
    rfl
  have h1 : (ccmTangentGrad coupledPhaseCost quadratureInit 1 : ℂ) = -1 := by
    rw [← ccmAmbientGrad_apply, ccmAmbientGrad_coupledPhaseCost_quadratureInit]
    rfl
  have hstep_eq : (ccmRgdStep coupledPhaseCost 1 quadratureInit 0 : ℂ) =
      (ccmRgdStep coupledPhaseCost 1 quadratureInit 1 : ℂ) := by
    rw [ccmRgdStep_apply, ccmRgdStep_apply, coe_ccmRetract, coe_ccmRetract,
      Submodule.coe_smul_of_tower, Submodule.coe_smul_of_tower, h0, h1,
      quadratureInit_zero, quadratureInit_one]
    congr 1
    simp only [neg_one_smul, neg_neg]
    exact add_comm 1 Complex.I
  set u : Metric.sphere (0 : ℂ) 1 := ccmRgdStep coupledPhaseCost 1 quadratureInit 1
  have hnorm : (u : ℂ) * star (u : ℂ) = 1 := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      norm_eq_of_mem_sphere u, one_pow, Complex.ofReal_one]
  simp only [coupledPhaseCost_apply, hstep_eq]
  change -((u : ℂ) * star (u : ℂ)).re = -1
  rw [hnorm, Complex.one_re]

/-- Explicit unit-step RGD decrease on the two-bus witness: one step `ccmRgdStep` with `α = 1` from
`quadratureInit = (1, I)` strictly reduces `coupledPhaseCost` from `0` to `-1`. -/
theorem coupledPhaseCost_ccmRgdStep_one_lt :
    coupledPhaseCost (fun i ↦ (ccmRgdStep coupledPhaseCost 1 quadratureInit i : ℂ)) <
      coupledPhaseCost (fun i ↦ (quadratureInit i : ℂ)) := by
  rw [coupledPhaseCost_ccmRgdStep_one_quadratureInit_eq_neg_one, coupledPhaseCost_quadratureInit]
  norm_num

/-- Global optimality of the unit-step RGD update from `quadratureInit`: `ccmRgdStep` at `α = 1`
lands in `minimizerSet Set.univ` of `coupledPhaseCost` restricted to `CCMVec 2`. -/
theorem ccmRgdStep_one_mem_minimizerSet_coupledPhaseCost :
    ccmRgdStep coupledPhaseCost 1 quadratureInit ∈
      minimizerSet Set.univ (fun z : CCMVec 2 ↦ coupledPhaseCost (fun i ↦ (z i : ℂ))) := by
  refine mem_minimizerSet_iff.2 ⟨mem_univ _, fun z _ ↦ ?_⟩
  change coupledPhaseCost (fun i ↦ (ccmRgdStep coupledPhaseCost 1 quadratureInit i : ℂ)) ≤
    coupledPhaseCost (fun i ↦ (z i : ℂ))
  rw [coupledPhaseCost_ccmRgdStep_one_quadratureInit_eq_neg_one, coupledPhaseCost_apply,
    neg_le_neg_iff]
  calc ((z 0 : ℂ) * star (z 1 : ℂ)).re
      ≤ ‖(z 0 : ℂ) * star (z 1 : ℂ)‖ := Complex.re_le_norm _
    _ = ‖(z 0 : ℂ)‖ * ‖(z 1 : ℂ)‖ := by rw [norm_mul, norm_star]
    _ = 1 := by rw [norm_eq_of_mem_sphere (z 0), norm_eq_of_mem_sphere (z 1), mul_one]

end ProductRGD

end Papers.«arxiv_2507_06883».PowerFlow

end
