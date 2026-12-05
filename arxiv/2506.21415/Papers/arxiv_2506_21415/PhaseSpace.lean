module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, D. A. Kaltsas, P. J. Morrison,
   E. Tassi, G. N. Throumoulopoulos, "Hamiltonian formulation of the quasineutral Vlasov-Poisson
   system", arXiv:2506.21415 (v2), https://arxiv.org/abs/2506.21415. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21415.Basic

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Maps.OpenQuotient
import Mathlib.Topology.MetricSpace.ProperSpace
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Phase-Space Regularity and Spatial-Velocity Differential Calculus

This module develops the kinetic phase-space carriers, regularity classes, and differential
operators on $\mathbb{T}^2 \times \mathbb{R}^2$ used in the Hamiltonian formulation of the
magnetized quasineutral Vlasov-Poisson system (`arXiv:2506.21415v2`). It introduces smooth
phase-space observables of polynomial growth in velocity, smooth rapidly decaying
(Schwartz-in-velocity) phase-space distributions, and velocity and spatial partial derivatives,
gradients, and divergences together with their algebraic closure, Leibniz product rules, and mixed
partial derivative commutativity.

## Main declarations

* `Papers.«arxiv-2506.21415».PhaseFn`, `Papers.«arxiv-2506.21415».PhaseVec`,
  `Papers.«arxiv-2506.21415».phaseLift`: scalar and planar-vector fields on
  $\mathbb{T}^2 \times \mathbb{R}^2$ and their spatially periodic lifts to
  $\mathbb{R}^2 \times \mathbb{R}^2$.
* `Papers.«arxiv-2506.21415».IsSmoothPhase`, `Papers.«arxiv-2506.21415».IsPolyGrowthPhase`,
  `Papers.«arxiv-2506.21415».IsSchwartzPhase`: smoothness, polynomial-growth observable regularity,
  and rapid velocity decay on $\mathbb{T}^2 \times \mathbb{R}^2$, together with uniform derivative
  bounds (`exists_norm_iteratedFDeriv_torusLift_le`, `uniform_polyGrowth_bound`,
  `uniform_schwartz_bound`).
* `Papers.«arxiv-2506.21415».velPartial`, `Papers.«arxiv-2506.21415».velGrad`,
  `Papers.«arxiv-2506.21415».velDiv`, `Papers.«arxiv-2506.21415».phaseSpatialPartial`,
  `Papers.«arxiv-2506.21415».phaseSpatialGrad`, `Papers.«arxiv-2506.21415».phaseSpatialDiv`:
  velocity and spatial differential operators on phase space, together with their closure, product,
  and commutation laws (`velPartial_comm`, `phaseSpatialPartial_comm`,
  `phaseSpatialPartial_velPartial_comm`).

## Source correspondence

* `manuscript.tex:122-130, 145, 167-174`: phase-space domain $\mathbb{T}^2 \times \mathbb{R}^2$ and
  spatial/velocity gradient and divergence operators $\partial_{\bm{q}}, \partial_{\bm{v}},
  \partial_{\bm{\xi}}$.
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open Set Filter Topology
open scoped InnerProductSpace

/-! ### 1. Phase-Space Functions, Regularity Classes, and Differential Operators -/

/-- Scalar function on kinetic phase space $\mathbb{T}^2 \times \mathbb{R}^2$. -/
abbrev PhaseFn : Type := Torus2 → Vec2 → ℝ

/-- Planar vector field on kinetic phase space $\mathbb{T}^2 \times \mathbb{R}^2$. -/
abbrev PhaseVec : Type := Torus2 → Vec2 → Vec2

/-- Spatially $2\pi$-periodic lift $(\bm{q}, \bm{v}) \mapsto f(\mathrm{toTorus2}(\bm{q}), \bm{v})$
of a phase-space function to $\mathbb{R}^2 \times \mathbb{R}^2$. -/
def phaseLift (f : PhaseFn) (p : Vec2 × Vec2) : ℝ :=
  f (toTorus2 p.1) p.2

/-- Unfolding identity for `phaseLift`. -/
theorem phaseLift_def (f : PhaseFn) (p : Vec2 × Vec2) :
    phaseLift f p = f (toTorus2 p.1) p.2 := by rfl

/-- Pointwise evaluation of `phaseLift`. -/
theorem phaseLift_apply (f : PhaseFn) (p : Vec2 × Vec2) :
    phaseLift f p = f (toTorus2 p.1) p.2 := by rfl

/-- Joint $C^\infty$ smoothness of a phase-space function on $\mathbb{T}^2 \times \mathbb{R}^2$,
defined via its lift to $\mathbb{R}^2 \times \mathbb{R}^2$. -/
def IsSmoothPhase (f : PhaseFn) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (phaseLift f)

/-- Unfolding identity for `IsSmoothPhase`. -/
theorem isSmoothPhase_def (f : PhaseFn) :
    IsSmoothPhase f = ContDiff ℝ (⊤ : ℕ∞) (phaseLift f) := by rfl

/-- Characterization of `IsSmoothPhase` as $C^\infty$ regularity of `phaseLift`. -/
theorem isSmoothPhase_iff (f : PhaseFn) :
    IsSmoothPhase f ↔ ContDiff ℝ (⊤ : ℕ∞) (phaseLift f) := by rfl

/-- Smooth phase-space observables on $\mathbb{T}^2 \times \mathbb{R}^2$ all of whose iterated
spatial-velocity derivatives grow at most polynomially in $|\bm{v}|$ uniformly in $\bm{q}$. -/
def IsPolyGrowthPhase (h : PhaseFn) : Prop :=
  IsSmoothPhase h ∧ ∀ j : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
    ∀ q v : Vec2, ‖iteratedFDeriv ℝ j (phaseLift h) (q, v)‖ ≤ C * (1 + ‖v‖) ^ k

/-- Unfolding identity for `IsPolyGrowthPhase`. -/
theorem isPolyGrowthPhase_def (h : PhaseFn) :
    IsPolyGrowthPhase h = (IsSmoothPhase h ∧ ∀ j : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ q v : Vec2, ‖iteratedFDeriv ℝ j (phaseLift h) (q, v)‖ ≤ C * (1 + ‖v‖) ^ k) := by rfl

/-- Characterization of `IsPolyGrowthPhase`. -/
theorem isPolyGrowthPhase_iff (h : PhaseFn) :
    IsPolyGrowthPhase h ↔ IsSmoothPhase h ∧ ∀ j : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧
      ∀ q v : Vec2, ‖iteratedFDeriv ℝ j (phaseLift h) (q, v)‖ ≤ C * (1 + ‖v‖) ^ k := by rfl

/-- Smooth phase-space distributions on $\mathbb{T}^2 \times \mathbb{R}^2$ rapidly decaying
(Schwartz) in velocity uniformly in $\bm{q}$ across all spatial-velocity derivatives. -/
def IsSchwartzPhase (f : PhaseFn) : Prop :=
  IsSmoothPhase f ∧ ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ q v : Vec2, (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (phaseLift f) (q, v)‖ ≤ C

/-- Unfolding identity for `IsSchwartzPhase`. -/
theorem isSchwartzPhase_def (f : PhaseFn) :
    IsSchwartzPhase f = (IsSmoothPhase f ∧ ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ q v : Vec2, (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (phaseLift f) (q, v)‖ ≤ C) := by rfl

/-- Characterization of `IsSchwartzPhase`. -/
theorem isSchwartzPhase_iff (f : PhaseFn) :
    IsSchwartzPhase f ↔ IsSmoothPhase f ∧ ∀ j k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ q v : Vec2, (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (phaseLift f) (q, v)‖ ≤ C := by rfl

/-- Velocity partial derivative $\partial_{v_i} f$ along coordinate $i \in \{0, 1\}$. -/
def velPartial (i : Fin 2) (f : PhaseFn) (z : Torus2) (v : Vec2) : ℝ :=
  deriv (fun t : ℝ ↦ f z (v + t • EuclideanSpace.single i 1)) 0

/-- Unfolding identity for `velPartial`. -/
theorem velPartial_def (i : Fin 2) (f : PhaseFn) (z : Torus2) (v : Vec2) :
    velPartial i f z v = deriv (fun t : ℝ ↦ f z (v + t • EuclideanSpace.single i 1)) 0 := by rfl

/-- Velocity gradient $\partial_{\bm{v}} f = (\partial_{v_0} f, \partial_{v_1} f)$. -/
def velGrad (f : PhaseFn) (z : Torus2) (v : Vec2) : Vec2 :=
  vec2Mk (velPartial 0 f z v) (velPartial 1 f z v)

/-- Unfolding identity for `velGrad`. -/
theorem velGrad_def (f : PhaseFn) (z : Torus2) (v : Vec2) :
    velGrad f z v = vec2Mk (velPartial 0 f z v) (velPartial 1 f z v) := by rfl

/-- Coordinate evaluation of `velGrad`. -/
@[simp]
theorem velGrad_apply (f : PhaseFn) (z : Torus2) (v : Vec2) (i : Fin 2) :
    velGrad f z v i = velPartial i f z v := by
  fin_cases i <;> simp [velGrad_def]

/-- Velocity divergence $\partial_{\bm{v}} \cdot \bm{F} = \partial_{v_0} F_0 + \partial_{v_1} F_1$
of a phase-space vector field. -/
def velDiv (F : PhaseVec) (z : Torus2) (v : Vec2) : ℝ :=
  velPartial 0 (fun w ξ ↦ F w ξ 0) z v + velPartial 1 (fun w ξ ↦ F w ξ 1) z v

/-- Unfolding identity for `velDiv`. -/
theorem velDiv_def (F : PhaseVec) (z : Torus2) (v : Vec2) :
    velDiv F z v =
      velPartial 0 (fun w ξ ↦ F w ξ 0) z v + velPartial 1 (fun w ξ ↦ F w ξ 1) z v := by rfl

/-- Spatial partial derivative $\partial_{q_i} f$ of a phase-space function at fixed velocity. -/
def phaseSpatialPartial (i : Fin 2) (f : PhaseFn) (z : Torus2) (v : Vec2) : ℝ :=
  torusPartial i (fun w ↦ f w v) z

/-- Unfolding identity for `phaseSpatialPartial`. -/
theorem phaseSpatialPartial_def (i : Fin 2) (f : PhaseFn) (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i f z v = torusPartial i (fun w ↦ f w v) z := by rfl

/-- Spatial gradient $\partial_{\bm{q}} f$ of a phase-space function at fixed velocity. -/
def phaseSpatialGrad (f : PhaseFn) (z : Torus2) (v : Vec2) : Vec2 :=
  torusGrad (fun w ↦ f w v) z

/-- Unfolding identity for `phaseSpatialGrad`. -/
theorem phaseSpatialGrad_def (f : PhaseFn) (z : Torus2) (v : Vec2) :
    phaseSpatialGrad f z v = torusGrad (fun w ↦ f w v) z := by rfl

/-- Coordinate evaluation of `phaseSpatialGrad`. -/
@[simp]
theorem phaseSpatialGrad_apply (f : PhaseFn) (z : Torus2) (v : Vec2) (i : Fin 2) :
    phaseSpatialGrad f z v i = phaseSpatialPartial i f z v := by
  simp [phaseSpatialGrad_def, phaseSpatialPartial_def]

/-- Spatial divergence $\partial_{\bm{q}} \cdot \bm{F}$ of a phase-space vector field at fixed
velocity. -/
def phaseSpatialDiv (F : PhaseVec) (z : Torus2) (v : Vec2) : ℝ :=
  torusDiv (fun w ↦ F w v) z

/-- Unfolding identity for `phaseSpatialDiv`. -/
theorem phaseSpatialDiv_def (F : PhaseVec) (z : Torus2) (v : Vec2) :
    phaseSpatialDiv F z v = torusDiv (fun w ↦ F w v) z := by rfl

/-! ### 2. Closure, Product, and Commutation Properties -/

private def scaleVec2Homeo' : Vec2 ≃ₜ (Fin 2 → ℝ) where
  toFun q i := q i / (2 * Real.pi)
  invFun x := WithLp.toLp 2 (fun i ↦ 2 * Real.pi * x i)
  left_inv q := by
    ext i
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    simp [mul_div_cancel₀ _ hpi]
  right_inv x := by
    ext i
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    simp [mul_div_cancel_left₀ _ hpi]
  continuous_toFun := continuous_pi fun i ↦
    (EuclideanSpace.proj i).continuous.div_const (2 * Real.pi)
  continuous_invFun := (PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ continuous_const.mul (continuous_apply i)

private lemma isOpenQuotientMap_toTorus2 : IsOpenQuotientMap toTorus2 := by
  have heq : toTorus2 = (fun x : Fin 2 → ℝ ↦ fun i ↦ ((x i : ℝ) : UnitAddCircle)) ∘
      scaleVec2Homeo' := by
    ext q i
    simp [toTorus2_apply, scaleVec2Homeo']
  rw [heq]
  exact IsOpenQuotientMap.comp
    TauCeti.UnitAddTorus.isOpenQuotientMap_coe scaleVec2Homeo'.isOpenQuotientMap

/-- A smooth phase-space function is jointly continuous on $\mathbb{T}^2 \times \mathbb{R}^2$. -/
theorem IsSmoothPhase.continuous {f : PhaseFn} (hf : IsSmoothPhase f) :
    Continuous (Function.uncurry f) := by
  have hq : Topology.IsQuotientMap (Prod.map toTorus2 (id : Vec2 → Vec2)) :=
    (isOpenQuotientMap_toTorus2.prodMap IsOpenQuotientMap.id).isQuotientMap
  have hcomp : Function.uncurry f ∘ Prod.map toTorus2 (id : Vec2 → Vec2) = phaseLift f := by
    ext ⟨q, v⟩
    simp [phaseLift_apply]
  rw [hq.continuous_iff, hcomp]
  exact ((isSmoothPhase_iff f).mp hf).continuous

/-- Fiberwise $C^\infty$ smoothness in velocity for a smooth phase-space function. -/
theorem IsSmoothPhase.smooth_vel {f : PhaseFn} (hf : IsSmoothPhase f) (z : Torus2) :
    ContDiff ℝ (⊤ : ℕ∞) (f z) := by
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  have heq : f (toTorus2 q) = fun v : Vec2 ↦ phaseLift f (q, v) := by
    ext v; rfl
  rw [heq]
  exact ((isSmoothPhase_iff f).mp hf).comp (contDiff_const.prodMk contDiff_id)

/-- Fiberwise spatial smoothness on $\mathbb{T}^2$ for a smooth phase-space function. -/
theorem IsSmoothPhase.smooth_spatial {f : PhaseFn} (hf : IsSmoothPhase f) (v : Vec2) :
    IsSmoothTorus (fun z ↦ f z v) := by
  rw [isSmoothTorus_iff]
  have heq : torusLift (fun z ↦ f z v) = fun q : Vec2 ↦ phaseLift f (q, v) := by
    ext q
    simp [torusLift_apply, phaseLift_apply]
  rw [heq]
  exact ((isSmoothPhase_iff f).mp hf).comp (contDiff_id.prodMk contDiff_const)

/-- Every polynomial-growth phase-space observable is smooth. -/
theorem IsPolyGrowthPhase.isSmoothPhase {h : PhaseFn} (hh : IsPolyGrowthPhase h) :
    IsSmoothPhase h :=
  hh.1

/-- Every Schwartz-in-velocity phase-space distribution is smooth. -/
theorem IsSchwartzPhase.isSmoothPhase {f : PhaseFn} (hf : IsSchwartzPhase f) :
    IsSmoothPhase f :=
  hf.1

/-- Every Schwartz-in-velocity phase-space distribution has polynomial growth. -/
theorem IsSchwartzPhase.isPolyGrowthPhase {f : PhaseFn} (hf : IsSchwartzPhase f) :
    IsPolyGrowthPhase f := by
  rw [isSchwartzPhase_iff] at hf
  rw [isPolyGrowthPhase_iff]
  refine ⟨hf.1, fun j ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := hf.2 j 0
  exact ⟨0, C, hC0, fun q v ↦ by simpa using hC q v⟩

/-- Constant functions are smooth on phase space. -/
theorem isSmoothPhase_const (c : ℝ) : IsSmoothPhase (fun _ _ ↦ c) := by
  rw [isSmoothPhase_iff]
  exact contDiff_const

/-- Smoothness of phase-space functions is closed under addition. -/
theorem IsSmoothPhase.add {f g : PhaseFn} (hf : IsSmoothPhase f) (hg : IsSmoothPhase g) :
    IsSmoothPhase (fun z v ↦ f z v + g z v) :=
  ContDiff.add hf hg

/-- Smoothness of phase-space functions is closed under negation. -/
theorem IsSmoothPhase.neg {f : PhaseFn} (hf : IsSmoothPhase f) :
    IsSmoothPhase (fun z v ↦ -f z v) :=
  ContDiff.neg hf

/-- Smoothness of phase-space functions is closed under subtraction. -/
theorem IsSmoothPhase.sub {f g : PhaseFn} (hf : IsSmoothPhase f) (hg : IsSmoothPhase g) :
    IsSmoothPhase (fun z v ↦ f z v - g z v) :=
  ContDiff.sub hf hg

/-- Smoothness of phase-space functions is closed under pointwise multiplication. -/
theorem IsSmoothPhase.mul {f g : PhaseFn} (hf : IsSmoothPhase f) (hg : IsSmoothPhase g) :
    IsSmoothPhase (fun z v ↦ f z v * g z v) :=
  ContDiff.mul hf hg

/-- Smoothness of phase-space functions is closed under scalar multiplication. -/
theorem IsSmoothPhase.const_mul {f : PhaseFn} (c : ℝ) (hf : IsSmoothPhase f) :
    IsSmoothPhase (fun z v ↦ c * f z v) :=
  ContDiff.const_smul c hf

/-- Global boundedness of every iterated Fréchet derivative of a smooth $2\pi$-periodic lift from
$\mathbb{T}^2$ to $\mathbb{R}^2$. -/
theorem exists_norm_iteratedFDeriv_torusLift_le {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {U : Torus2 → F} (hU : ContDiff ℝ (⊤ : ℕ∞) (torusLift U)) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : Vec2, ‖iteratedFDeriv ℝ j (torusLift U) q‖ ≤ C := by
  let g : Vec2 → ℝ := fun q ↦ ‖iteratedFDeriv ℝ j (torusLift U) q‖
  have hg : Continuous g := (hU.continuous_iteratedFDeriv (by simp)).norm
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : Vec2) (4 * Real.pi)).exists_bound_of_continuousOn
    hg.continuousOn
  refine ⟨max C₀ 0, le_max_right _ _, fun q ↦ ?_⟩
  let a : Vec2 := WithLp.toLp 2 (fun i ↦ -(2 * Real.pi * ⌊q i / (2 * Real.pi)⌋))
  have ha0 : toTorus2 a = 0 := by
    ext i
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
    simp only [toTorus2_apply, a, neg_div, mul_div_cancel_left₀ _ hpi, Pi.zero_apply]
    exact (AddCircle.coe_eq_zero_iff (1 : ℝ)).mpr ⟨-⌊q i / (2 * Real.pi)⌋, by push_cast; ring⟩
  have hper : (fun y ↦ torusLift U (y + a)) = torusLift U := by
    ext y
    simp [torusLift_apply, toTorus2_add, ha0]
  have hshift : g (q + a) = g q := by
    simp only [g, ← iteratedFDeriv_comp_add_right j a q, hper]
  have hmem : q + a ∈ Metric.closedBall (0 : Vec2) (4 * Real.pi) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hpi_pos : 0 < 2 * Real.pi := by positivity
    have hcoord : ∀ i : Fin 2, 0 ≤ (q + a) i ∧ (q + a) i ≤ 2 * Real.pi := fun i ↦ by
      have hdiv := Int.floor_le (q i / (2 * Real.pi))
      have hlt := Int.lt_floor_add_one (q i / (2 * Real.pi))
      rw [le_div_iff₀ hpi_pos] at hdiv
      rw [div_lt_iff₀ hpi_pos] at hlt
      simp only [PiLp.add_apply, a]
      constructor <;> linarith
    have hsq : ‖q + a‖ ^ 2 ≤ (4 * Real.pi) ^ 2 := by
      rw [norm_sq_vec2_eq]
      nlinarith [hcoord 0, hcoord 1, Real.pi_pos]
    nlinarith [norm_nonneg (q + a), Real.pi_pos]
  calc g q = g (q + a) := hshift.symm
    _ ≤ ‖g (q + a)‖ := le_abs_self _
    _ ≤ C₀ := hC₀ (q + a) hmem
    _ ≤ max C₀ 0 := le_max_left _ _

/-- Constant functions have polynomial growth on phase space. -/
theorem isPolyGrowthPhase_const (c : ℝ) : IsPolyGrowthPhase (fun _ _ ↦ c) := by
  rw [isPolyGrowthPhase_iff]
  refine ⟨isSmoothPhase_const c, fun j ↦ ⟨0, ‖c‖, norm_nonneg c, fun q v ↦ ?_⟩⟩
  have heq : phaseLift (fun _ _ ↦ c) = fun _ ↦ c := rfl
  rcases j with _ | j
  · simp [heq]
  · simp [heq, iteratedFDeriv_succ_const]

/-- The zero function has polynomial growth on phase space. -/
theorem isPolyGrowthPhase_zero : IsPolyGrowthPhase 0 :=
  isPolyGrowthPhase_const 0

/-- Any smooth spatial function on $\mathbb{T}^2$ defines a polynomial-growth phase-space
observable independent of velocity. -/
theorem IsSmoothTorus.isPolyGrowthPhase_spatial {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    IsPolyGrowthPhase (fun z _ ↦ u z) := by
  have hu' : ContDiff ℝ (⊤ : ℕ∞) (torusLift u) := (isSmoothTorus_iff u).mp hu
  have heq : phaseLift (fun z _ ↦ u z) = torusLift u ∘ Prod.fst := by
    ext p
    simp [phaseLift_apply, torusLift_apply]
  rw [isPolyGrowthPhase_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · rw [isSmoothPhase_iff, heq]
    exact hu'.comp contDiff_fst
  · obtain ⟨C, hC0, hC⟩ := exists_norm_iteratedFDeriv_torusLift_le hu' j
    refine ⟨0, C, hC0, fun q v ↦ ?_⟩
    rw [heq, pow_zero, mul_one]
    exact (TauCeti.norm_iteratedFDeriv_comp_fst_le (q, v)).trans (hC q)

/-- Each velocity coordinate $(z, \bm{v}) \mapsto v_i$ has polynomial growth on phase space. -/
theorem isPolyGrowthPhase_velCoord (i : Fin 2) : IsPolyGrowthPhase (fun _ v ↦ v i) := by
  let L : Vec2 × Vec2 →L[ℝ] ℝ :=
    (EuclideanSpace.proj i).comp (ContinuousLinearMap.snd ℝ Vec2 Vec2)
  have heq : phaseLift (fun _ v ↦ v i) = L := by ext p; rfl
  rw [isPolyGrowthPhase_iff]
  refine ⟨by rw [isSmoothPhase_iff, heq]; exact L.contDiff, fun j ↦ ?_⟩
  rcases j with _ | j
  · refine ⟨1, ‖L‖, norm_nonneg L, fun q v ↦ ?_⟩
    rw [heq, norm_iteratedFDeriv_zero, pow_one]
    calc ‖L (q, v)‖ ≤ ‖L‖ * ‖((0 : Vec2), v)‖ := by
          have hLv : L (q, v) = L (0, v) := rfl
          rw [hLv]
          exact L.le_opNorm (0, v)
      _ = ‖L‖ * ‖v‖ := by simp
      _ ≤ ‖L‖ * (1 + ‖v‖) := by gcongr; linarith
  · refine ⟨0, ‖L‖, norm_nonneg L, fun q v ↦ ?_⟩
    rw [heq, pow_zero, mul_one]
    exact L.norm_iteratedFDeriv_le_norm (Nat.succ_pos j) (q, v)

/-- Uniform polynomial-growth bound simultaneously controlling all iterated Fréchet derivatives up
to order $n$. -/
theorem uniform_polyGrowth_bound {h : PhaseFn} (hh : IsPolyGrowthPhase h) (n : ℕ) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ i ≤ n, ∀ q v : Vec2,
      ‖iteratedFDeriv ℝ i (phaseLift h) (q, v)‖ ≤ C * (1 + ‖v‖) ^ k := by
  choose k C hC0 hC using (isPolyGrowthPhase_iff h).mp hh |>.2
  refine ⟨(Finset.range (n + 1)).sup k, ∑ i ∈ Finset.range (n + 1), C i,
    Finset.sum_nonneg fun i _ ↦ hC0 i, fun i hi q v ↦ ?_⟩
  have himem : i ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hi)
  have hk_le : k i ≤ (Finset.range (n + 1)).sup k := Finset.le_sup himem
  have hCi : C i ≤ ∑ l ∈ Finset.range (n + 1), C l :=
    Finset.single_le_sum (fun l _ ↦ hC0 l) himem
  calc ‖iteratedFDeriv ℝ i (phaseLift h) (q, v)‖
      ≤ C i * (1 + ‖v‖) ^ k i := hC i q v
    _ ≤ (∑ l ∈ Finset.range (n + 1), C l) * (1 + ‖v‖) ^ ((Finset.range (n + 1)).sup k) := by
        refine mul_le_mul hCi ?_ (by positivity) (Finset.sum_nonneg fun l _ ↦ hC0 l)
        exact pow_le_pow_right₀ (by linarith [norm_nonneg v]) hk_le

/-- Uniform rapid-decay bound simultaneously controlling all iterated Fréchet derivatives up to
order $n$ against $(1 + |\bm{v}|)^k$. -/
theorem uniform_schwartz_bound {f : PhaseFn} (hf : IsSchwartzPhase f) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ q v : Vec2,
      (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ i (phaseLift f) (q, v)‖ ≤ C := by
  choose C hC0 hC using fun i ↦ ((isSchwartzPhase_iff f).mp hf).2 i k
  refine ⟨∑ i ∈ Finset.range (n + 1), C i, Finset.sum_nonneg fun i _ ↦ hC0 i, fun i hi q v ↦ ?_⟩
  exact (hC i q v).trans
    (Finset.single_le_sum (fun l _ ↦ hC0 l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))

/-- Polynomial-growth phase-space functions are closed under addition. -/
theorem IsPolyGrowthPhase.add {h₁ h₂ : PhaseFn} (hh₁ : IsPolyGrowthPhase h₁)
    (hh₂ : IsPolyGrowthPhase h₂) : IsPolyGrowthPhase (fun z v ↦ h₁ z v + h₂ z v) := by
  refine ⟨hh₁.isSmoothPhase.add hh₂.isSmoothPhase, fun j ↦ ?_⟩
  obtain ⟨k₁, C₁, hC₁0, hC₁⟩ := uniform_polyGrowth_bound hh₁ j
  obtain ⟨k₂, C₂, hC₂0, hC₂⟩ := uniform_polyGrowth_bound hh₂ j
  refine ⟨max k₁ k₂, C₁ + C₂, add_nonneg hC₁0 hC₂0, fun q v ↦ ?_⟩
  have hadd := fun_iteratedFDeriv_add_apply (i := j)
    (hh₁.isSmoothPhase.contDiffAt.of_le (by simp))
    (hh₂.isSmoothPhase.contDiffAt.of_le (by simp)) (x := (q, v))
  have heq : phaseLift (fun z v ↦ h₁ z v + h₂ z v) = fun p ↦ phaseLift h₁ p + phaseLift h₂ p := rfl
  rw [heq, hadd]
  calc ‖iteratedFDeriv ℝ j (phaseLift h₁) (q, v) + iteratedFDeriv ℝ j (phaseLift h₂) (q, v)‖
      ≤ ‖iteratedFDeriv ℝ j (phaseLift h₁) (q, v)‖ +
          ‖iteratedFDeriv ℝ j (phaseLift h₂) (q, v)‖ := norm_add_le _ _
    _ ≤ C₁ * (1 + ‖v‖) ^ k₁ + C₂ * (1 + ‖v‖) ^ k₂ :=
        add_le_add (hC₁ j le_rfl q v) (hC₂ j le_rfl q v)
    _ ≤ C₁ * (1 + ‖v‖) ^ max k₁ k₂ + C₂ * (1 + ‖v‖) ^ max k₁ k₂ := by
        gcongr
        · linarith [norm_nonneg v]
        · exact le_max_left _ _
        · linarith [norm_nonneg v]
        · exact le_max_right _ _
    _ = (C₁ + C₂) * (1 + ‖v‖) ^ max k₁ k₂ := by ring

/-- Polynomial-growth phase-space functions are closed under negation. -/
theorem IsPolyGrowthPhase.neg {h : PhaseFn} (hh : IsPolyGrowthPhase h) :
    IsPolyGrowthPhase (fun z v ↦ -h z v) := by
  refine ⟨hh.isSmoothPhase.neg, fun j ↦ ?_⟩
  obtain ⟨k, C, hC0, hC⟩ := ((isPolyGrowthPhase_iff h).mp hh).2 j
  refine ⟨k, C, hC0, fun q v ↦ ?_⟩
  have heq : phaseLift (fun z v ↦ -h z v) = -phaseLift h := rfl
  simpa [heq, iteratedFDeriv_neg_apply] using hC q v

/-- Polynomial-growth phase-space functions are closed under subtraction. -/
theorem IsPolyGrowthPhase.sub {h₁ h₂ : PhaseFn} (hh₁ : IsPolyGrowthPhase h₁)
    (hh₂ : IsPolyGrowthPhase h₂) : IsPolyGrowthPhase (fun z v ↦ h₁ z v - h₂ z v) := by
  have heq : (fun z v ↦ h₁ z v - h₂ z v) = fun z v ↦ h₁ z v + -h₂ z v := by
    ext z v; ring
  rw [heq]
  exact hh₁.add hh₂.neg

/-- Polynomial-growth phase-space functions are closed under scalar multiplication. -/
theorem IsPolyGrowthPhase.const_mul {h : PhaseFn} (c : ℝ) (hh : IsPolyGrowthPhase h) :
    IsPolyGrowthPhase (fun z v ↦ c * h z v) := by
  refine ⟨hh.isSmoothPhase.const_mul c, fun j ↦ ?_⟩
  obtain ⟨k, C, hC0, hC⟩ := ((isPolyGrowthPhase_iff h).mp hh).2 j
  refine ⟨k, ‖c‖ * C, mul_nonneg (norm_nonneg c) hC0, fun q v ↦ ?_⟩
  have heq : phaseLift (fun z v ↦ c * h z v) = fun p ↦ c • phaseLift h p := rfl
  rw [heq, iteratedFDeriv_const_smul_apply' (hh.isSmoothPhase.contDiffAt.of_le (by simp)),
    norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC q v) (norm_nonneg c)

/-- Pointwise scalar multiplication preserves `IsPolyGrowthPhase`. -/
theorem IsPolyGrowthPhase.smul {h : PhaseFn} (c : ℝ) (hh : IsPolyGrowthPhase h) :
    IsPolyGrowthPhase (c • h) :=
  hh.const_mul c

/-- Polynomial-growth phase-space functions are closed under pointwise multiplication. -/
theorem IsPolyGrowthPhase.mul {h₁ h₂ : PhaseFn} (hh₁ : IsPolyGrowthPhase h₁)
    (hh₂ : IsPolyGrowthPhase h₂) : IsPolyGrowthPhase (fun z v ↦ h₁ z v * h₂ z v) := by
  refine ⟨hh₁.isSmoothPhase.mul hh₂.isSmoothPhase, fun j ↦ ?_⟩
  obtain ⟨k₁, C₁, hC₁0, hC₁⟩ := uniform_polyGrowth_bound hh₁ j
  obtain ⟨k₂, C₂, hC₂0, hC₂⟩ := uniform_polyGrowth_bound hh₂ j
  refine ⟨k₁ + k₂, ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C₁ * C₂,
    Finset.sum_nonneg fun i _ ↦ by positivity, fun q v ↦ ?_⟩
  have hle := norm_iteratedFDeriv_mul_le hh₁.isSmoothPhase hh₂.isSmoothPhase (q, v)
    (n := j) (by simp)
  have heq : phaseLift (fun z v ↦ h₁ z v * h₂ z v) = fun p ↦ phaseLift h₁ p * phaseLift h₂ p := rfl
  rw [heq, Finset.sum_mul]
  refine hle.trans (Finset.sum_le_sum fun i hi ↦ ?_)
  have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (phaseLift h₁) (q, v)‖ *
        ‖iteratedFDeriv ℝ (j - i) (phaseLift h₂) (q, v)‖
      ≤ (j.choose i : ℝ) * (C₁ * (1 + ‖v‖) ^ k₁) * (C₂ * (1 + ‖v‖) ^ k₂) := by
        gcongr
        · exact hC₁ i hi_le q v
        · exact hC₂ (j - i) (Nat.sub_le j i) q v
    _ = (j.choose i : ℝ) * C₁ * C₂ * (1 + ‖v‖) ^ (k₁ + k₂) := by rw [pow_add]; ring

/-- Velocity pairing $(z, \bm{v}) \mapsto \bm{v} \cdot \bm{u}(z)$ with a smooth spatial vector
field has polynomial growth on phase space. -/
theorem IsSmoothTorusVec.isPolyGrowthPhase_inner {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) :
    IsPolyGrowthPhase (fun z v ↦ ⟪v, u z⟫_ℝ) := by
  rw [isSmoothTorusVec_iff] at hu
  have heq : (fun z v ↦ ⟪v, u z⟫_ℝ) = fun z v ↦ v 0 * u z 0 + v 1 * u z 1 := by
    ext z v
    exact inner_vec2_eq v (u z)
  rw [heq]
  exact ((isPolyGrowthPhase_velCoord 0).mul (hu 0).isPolyGrowthPhase_spatial).add
    ((isPolyGrowthPhase_velCoord 1).mul (hu 1).isPolyGrowthPhase_spatial)

/-- Quadratic kinetic-energy observable $(z, \bm{v}) \mapsto |\bm{v}|^2$ has polynomial growth on
phase space. -/
theorem isPolyGrowthPhase_norm_sq : IsPolyGrowthPhase (fun _ v ↦ ‖v‖ ^ 2) := by
  have heq : (fun _ : Torus2 ↦ fun v : Vec2 ↦ ‖v‖ ^ 2) = fun _ v ↦ v 0 * v 0 + v 1 * v 1 := by
    ext z v
    rw [norm_sq_vec2_eq]
    ring
  rw [heq]
  exact ((isPolyGrowthPhase_velCoord 0).mul (isPolyGrowthPhase_velCoord 0)).add
    ((isPolyGrowthPhase_velCoord 1).mul (isPolyGrowthPhase_velCoord 1))

/-- The zero distribution belongs to `IsSchwartzPhase`. -/
theorem isSchwartzPhase_zero : IsSchwartzPhase 0 := by
  rw [isSchwartzPhase_iff]
  refine ⟨isSmoothPhase_const 0, fun j k ↦ ⟨0, le_rfl, fun q v ↦ ?_⟩⟩
  have heq : phaseLift 0 = fun _ ↦ (0 : ℝ) := rfl
  rcases j with _ | j <;> simp [heq]

/-- Schwartz-in-velocity phase-space distributions are closed under addition. -/
theorem IsSchwartzPhase.add {f g : PhaseFn} (hf : IsSchwartzPhase f) (hg : IsSchwartzPhase g) :
    IsSchwartzPhase (fun z v ↦ f z v + g z v) := by
  refine ⟨hf.isSmoothPhase.add hg.isSmoothPhase, fun j k ↦ ?_⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := ((isSchwartzPhase_iff f).mp hf).2 j k
  obtain ⟨C₂, hC₂0, hC₂⟩ := ((isSchwartzPhase_iff g).mp hg).2 j k
  refine ⟨C₁ + C₂, add_nonneg hC₁0 hC₂0, fun q v ↦ ?_⟩
  have hadd := fun_iteratedFDeriv_add_apply (i := j)
    (hf.isSmoothPhase.contDiffAt.of_le (by simp))
    (hg.isSmoothPhase.contDiffAt.of_le (by simp)) (x := (q, v))
  have heq : phaseLift (fun z v ↦ f z v + g z v) = fun p ↦ phaseLift f p + phaseLift g p := rfl
  rw [heq, hadd]
  calc (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (phaseLift f) (q, v) +
          iteratedFDeriv ℝ j (phaseLift g) (q, v)‖
      ≤ (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (phaseLift f) (q, v)‖ +
          (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (phaseLift g) (q, v)‖ := by
        rw [← mul_add]; gcongr; exact norm_add_le _ _
    _ ≤ C₁ + C₂ := add_le_add (hC₁ q v) (hC₂ q v)

/-- Schwartz-in-velocity phase-space distributions are closed under negation. -/
theorem IsSchwartzPhase.neg {f : PhaseFn} (hf : IsSchwartzPhase f) :
    IsSchwartzPhase (fun z v ↦ -f z v) := by
  refine ⟨hf.isSmoothPhase.neg, fun j k ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := ((isSchwartzPhase_iff f).mp hf).2 j k
  refine ⟨C, hC0, fun q v ↦ ?_⟩
  have heq : phaseLift (fun z v ↦ -f z v) = -phaseLift f := rfl
  simpa [heq, iteratedFDeriv_neg_apply] using hC q v

/-- Schwartz-in-velocity phase-space distributions are closed under subtraction. -/
theorem IsSchwartzPhase.sub {f g : PhaseFn} (hf : IsSchwartzPhase f) (hg : IsSchwartzPhase g) :
    IsSchwartzPhase (fun z v ↦ f z v - g z v) := by
  have heq : (fun z v ↦ f z v - g z v) = fun z v ↦ f z v + -g z v := by
    ext z v; ring
  rw [heq]
  exact hf.add hg.neg

/-- Schwartz-in-velocity phase-space distributions are closed under scalar multiplication. -/
theorem IsSchwartzPhase.const_mul {f : PhaseFn} (c : ℝ) (hf : IsSchwartzPhase f) :
    IsSchwartzPhase (fun z v ↦ c * f z v) := by
  refine ⟨hf.isSmoothPhase.const_mul c, fun j k ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := ((isSchwartzPhase_iff f).mp hf).2 j k
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg c) hC0, fun q v ↦ ?_⟩
  have heq : phaseLift (fun z v ↦ c * f z v) = fun p ↦ c • phaseLift f p := rfl
  rw [heq, iteratedFDeriv_const_smul_apply' (hf.isSmoothPhase.contDiffAt.of_le (by simp)),
    norm_smul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hC q v) (norm_nonneg c)

/-- Pointwise scalar multiplication preserves `IsSchwartzPhase`. -/
theorem IsSchwartzPhase.smul {f : PhaseFn} (c : ℝ) (hf : IsSchwartzPhase f) :
    IsSchwartzPhase (c • f) :=
  hf.const_mul c

/-- Multiplying a polynomial-growth phase-space observable by a Schwartz-in-velocity distribution
produces a Schwartz-in-velocity distribution. -/
theorem IsPolyGrowthPhase.mul_isSchwartzPhase {h f : PhaseFn} (hh : IsPolyGrowthPhase h)
    (hf : IsSchwartzPhase f) : IsSchwartzPhase (fun z v ↦ h z v * f z v) := by
  refine ⟨hh.isSmoothPhase.mul hf.isSmoothPhase, fun j k ↦ ?_⟩
  obtain ⟨m, C₁, hC₁0, hC₁⟩ := uniform_polyGrowth_bound hh j
  obtain ⟨C₂, hC₂0, hC₂⟩ := uniform_schwartz_bound hf j (k + m)
  refine ⟨∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C₁ * C₂,
    Finset.sum_nonneg fun i _ ↦ by positivity, fun q v ↦ ?_⟩
  have hle := norm_iteratedFDeriv_mul_le hh.isSmoothPhase hf.isSmoothPhase (q, v)
    (n := j) (by simp)
  have heq : phaseLift (fun z v ↦ h z v * f z v) = fun p ↦ phaseLift h p * phaseLift f p := rfl
  rw [heq]
  calc (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (fun p ↦ phaseLift h p * phaseLift f p) (q, v)‖
      ≤ (1 + ‖v‖) ^ k * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (phaseLift h) (q, v)‖ *
          ‖iteratedFDeriv ℝ (j - i) (phaseLift f) (q, v)‖ := by gcongr
    _ = ∑ i ∈ Finset.range (j + 1), (1 + ‖v‖) ^ k * ((j.choose i : ℝ) *
          ‖iteratedFDeriv ℝ i (phaseLift h) (q, v)‖ *
          ‖iteratedFDeriv ℝ (j - i) (phaseLift f) (q, v)‖) := Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * C₁ * C₂ := by
        refine Finset.sum_le_sum fun i hi ↦ ?_
        have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        calc (1 + ‖v‖) ^ k * ((j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (phaseLift h) (q, v)‖ *
              ‖iteratedFDeriv ℝ (j - i) (phaseLift f) (q, v)‖)
            ≤ (1 + ‖v‖) ^ k * ((j.choose i : ℝ) * (C₁ * (1 + ‖v‖) ^ m) *
                ‖iteratedFDeriv ℝ (j - i) (phaseLift f) (q, v)‖) := by
              gcongr
              exact hC₁ i hi_le q v
          _ = (j.choose i : ℝ) * C₁ *
              ((1 + ‖v‖) ^ (k + m) * ‖iteratedFDeriv ℝ (j - i) (phaseLift f) (q, v)‖) := by
              rw [pow_add]; ring
          _ ≤ (j.choose i : ℝ) * C₁ * C₂ :=
              mul_le_mul_of_nonneg_left (hC₂ (j - i) (Nat.sub_le j i) q v) (by positivity)

/-- Multiplying a Schwartz-in-velocity distribution by a polynomial-growth observable preserves
`IsSchwartzPhase`. -/
theorem IsSchwartzPhase.mul_isPolyGrowthPhase {f h : PhaseFn} (hf : IsSchwartzPhase f)
    (hh : IsPolyGrowthPhase h) : IsSchwartzPhase (fun z v ↦ f z v * h z v) := by
  have heq : (fun z v ↦ f z v * h z v) = fun z v ↦ h z v * f z v := by
    ext z v; ring
  rw [heq]
  exact hh.mul_isSchwartzPhase hf

/-- Multiplying a smooth spatial function on $\mathbb{T}^2$ by a Schwartz-in-velocity distribution
preserves `IsSchwartzPhase`. -/
theorem IsSmoothTorus.mul_isSchwartzPhase {u : Torus2 → ℝ} {f : PhaseFn} (hu : IsSmoothTorus u)
    (hf : IsSchwartzPhase f) : IsSchwartzPhase (fun z v ↦ u z * f z v) :=
  hu.isPolyGrowthPhase_spatial.mul_isSchwartzPhase hf

/-- On a smooth phase-space function, the coordinate line derivative in velocity equals
`fderiv ℝ (f z) v (single i 1)`. -/
theorem IsSmoothPhase.hasDerivAt_vel {f : PhaseFn} (hf : IsSmoothPhase f) (i : Fin 2)
    (z : Torus2) (v : Vec2) :
    HasDerivAt (fun t : ℝ ↦ f z (v + t • EuclideanSpace.single i 1))
      (fderiv ℝ (f z) v (EuclideanSpace.single i 1)) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ v + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add v
  have hdf : HasFDerivAt (f z) (fderiv ℝ (f z) v)
      (v + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa [zero_smul, add_zero] using
      ((hf.smooth_vel z).differentiable (by simp)).differentiableAt.hasFDerivAt
  exact hdf.comp_hasDerivAt (0 : ℝ) hlin

/-- Expressing `velPartial` via the velocity Fréchet derivative on a smooth phase-space function. -/
theorem IsSmoothPhase.velPartial_eq_fderiv {f : PhaseFn} (hf : IsSmoothPhase f) (i : Fin 2)
    (z : Torus2) (v : Vec2) :
    velPartial i f z v = fderiv ℝ (f z) v (EuclideanSpace.single i 1) :=
  (hf.hasDerivAt_vel i z v).deriv

/-- One-parameter velocity derivative `HasDerivAt` with derivative `velPartial i f z v`. -/
theorem IsSmoothPhase.hasDerivAt_velPartial {f : PhaseFn} (hf : IsSmoothPhase f) (i : Fin 2)
    (z : Torus2) (v : Vec2) :
    HasDerivAt (fun t : ℝ ↦ f z (v + t • EuclideanSpace.single i 1))
      (velPartial i f z v) 0 := by
  rw [hf.velPartial_eq_fderiv i z v]
  exact hf.hasDerivAt_vel i z v

/-- Lift of `velPartial i f` as a constant-direction Fréchet derivative of `phaseLift f`. -/
theorem IsSmoothPhase.phaseLift_velPartial {f : PhaseFn} (hf : IsSmoothPhase f) (i : Fin 2)
    (p : Vec2 × Vec2) :
    phaseLift (velPartial i f) p =
      fderiv ℝ (phaseLift f) p (0, EuclideanSpace.single i 1) := by
  have hcurve2 : HasDerivAt (fun t : ℝ ↦ p.2 + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.2
  have hcurve : HasDerivAt (fun t : ℝ ↦ (p.1, p.2 + t • EuclideanSpace.single i (1 : ℝ)))
      ((0 : Vec2), EuclideanSpace.single i (1 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) p.1).prodMk hcurve2
  have hdf : HasFDerivAt (phaseLift f) (fderiv ℝ (phaseLift f) p)
      (p.1, p.2 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa [zero_smul, add_zero] using
      (((isSmoothPhase_iff f).mp hf).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hdf.comp_hasDerivAt (0 : ℝ) hcurve
  have hfun : (phaseLift f ∘ fun t : ℝ ↦ (p.1, p.2 + t • EuclideanSpace.single i (1 : ℝ))) =
      fun t : ℝ ↦ f (toTorus2 p.1) (p.2 + t • EuclideanSpace.single i 1) := by
    ext t
    simp [Function.comp_apply, phaseLift_apply]
  rw [hfun] at hcomp
  simpa [phaseLift_apply, velPartial_def] using hcomp.deriv

/-- Lift of `phaseSpatialPartial i f` as a constant-direction Fréchet derivative of
`phaseLift f`. -/
theorem IsSmoothPhase.phaseLift_phaseSpatialPartial {f : PhaseFn} (hf : IsSmoothPhase f)
    (i : Fin 2) (p : Vec2 × Vec2) :
    phaseLift (phaseSpatialPartial i f) p =
      fderiv ℝ (phaseLift f) p (EuclideanSpace.single i 1, 0) := by
  have hcurve1 : HasDerivAt (fun t : ℝ ↦ p.1 + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add p.1
  have hcurve : HasDerivAt (fun t : ℝ ↦ (p.1 + t • EuclideanSpace.single i (1 : ℝ), p.2))
      (EuclideanSpace.single i (1 : ℝ), (0 : Vec2)) 0 :=
    hcurve1.prodMk (hasDerivAt_const (0 : ℝ) p.2)
  have hdf : HasFDerivAt (phaseLift f) (fderiv ℝ (phaseLift f) p)
      (p.1 + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ), p.2) := by
    simpa [zero_smul, add_zero] using
      (((isSmoothPhase_iff f).mp hf).differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hdf.comp_hasDerivAt (0 : ℝ) hcurve
  have hfun : (phaseLift f ∘ fun t : ℝ ↦ (p.1 + t • EuclideanSpace.single i (1 : ℝ), p.2)) =
      fun t : ℝ ↦ f (toTorus2 p.1 + toTorus2 (t • EuclideanSpace.single i 1)) p.2 := by
    ext t
    simp [Function.comp_apply, phaseLift_apply, toTorus2_add]
  rw [hfun] at hcomp
  simpa [phaseLift_apply, phaseSpatialPartial_def, torusPartial_def] using hcomp.deriv

private lemma isSmoothPhase_of_fderiv_dir {f g : PhaseFn} (hf : IsSmoothPhase f) (e : Vec2 × Vec2)
    (hfg : ∀ p, phaseLift g p = fderiv ℝ (phaseLift f) p e) : IsSmoothPhase g := by
  rw [isSmoothPhase_iff]
  have heq : phaseLift g = fun p ↦ fderiv ℝ (phaseLift f) p e := funext hfg
  rw [heq]
  exact (((isSmoothPhase_iff f).mp hf).fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply
    contDiff_const

private lemma isPolyGrowthPhase_of_fderiv_dir {f g : PhaseFn} (hf : IsPolyGrowthPhase f)
    (e : Vec2 × Vec2) (hfg : ∀ p, phaseLift g p = fderiv ℝ (phaseLift f) p e) :
    IsPolyGrowthPhase g := by
  refine ⟨isSmoothPhase_of_fderiv_dir hf.isSmoothPhase e hfg, fun j ↦ ?_⟩
  obtain ⟨k, C, hC0, hC⟩ := ((isPolyGrowthPhase_iff f).mp hf).2 (j + 1)
  refine ⟨k, C * ‖e‖, mul_nonneg hC0 (norm_nonneg e), fun q v ↦ ?_⟩
  have heq : phaseLift g = fun p ↦ fderiv ℝ (phaseLift f) p e := funext hfg
  rw [heq]
  calc ‖iteratedFDeriv ℝ j (fun p ↦ fderiv ℝ (phaseLift f) p e) (q, v)‖
      ≤ ‖iteratedFDeriv ℝ (j + 1) (phaseLift f) (q, v)‖ * ‖e‖ :=
        ((isSmoothPhase_iff f).mp hf.isSmoothPhase).norm_iteratedFDeriv_fderiv_apply_le
          (by simp) e (q, v)
    _ ≤ C * (1 + ‖v‖) ^ k * ‖e‖ :=
        mul_le_mul_of_nonneg_right (hC q v) (norm_nonneg e)
    _ = C * ‖e‖ * (1 + ‖v‖) ^ k := by ring

private lemma isSchwartzPhase_of_fderiv_dir {f g : PhaseFn} (hf : IsSchwartzPhase f)
    (e : Vec2 × Vec2) (hfg : ∀ p, phaseLift g p = fderiv ℝ (phaseLift f) p e) :
    IsSchwartzPhase g := by
  refine ⟨isSmoothPhase_of_fderiv_dir hf.isSmoothPhase e hfg, fun j k ↦ ?_⟩
  obtain ⟨C, hC0, hC⟩ := ((isSchwartzPhase_iff f).mp hf).2 (j + 1) k
  refine ⟨C * ‖e‖, mul_nonneg hC0 (norm_nonneg e), fun q v ↦ ?_⟩
  have heq : phaseLift g = fun p ↦ fderiv ℝ (phaseLift f) p e := funext hfg
  rw [heq]
  calc (1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ j (fun p ↦ fderiv ℝ (phaseLift f) p e) (q, v)‖
      ≤ (1 + ‖v‖) ^ k * (‖iteratedFDeriv ℝ (j + 1) (phaseLift f) (q, v)‖ * ‖e‖) := by
        gcongr
        exact ((isSmoothPhase_iff f).mp hf.isSmoothPhase).norm_iteratedFDeriv_fderiv_apply_le
          (by simp) e (q, v)
    _ = ((1 + ‖v‖) ^ k * ‖iteratedFDeriv ℝ (j + 1) (phaseLift f) (q, v)‖) * ‖e‖ := by ring
    _ ≤ C * ‖e‖ := mul_le_mul_of_nonneg_right (hC q v) (norm_nonneg e)

/-- Velocity partial differentiation preserves `IsSmoothPhase`. -/
theorem IsSmoothPhase.velPartial {f : PhaseFn} (hf : IsSmoothPhase f) (i : Fin 2) :
    IsSmoothPhase (Papers.arxiv_2506_21415.velPartial i f) :=
  isSmoothPhase_of_fderiv_dir hf (0, EuclideanSpace.single i 1) (hf.phaseLift_velPartial i)

/-- Spatial partial differentiation preserves `IsSmoothPhase`. -/
theorem IsSmoothPhase.phaseSpatialPartial {f : PhaseFn} (hf : IsSmoothPhase f) (i : Fin 2) :
    IsSmoothPhase (Papers.arxiv_2506_21415.phaseSpatialPartial i f) :=
  isSmoothPhase_of_fderiv_dir hf (EuclideanSpace.single i 1, 0) (hf.phaseLift_phaseSpatialPartial i)

/-- Velocity partial differentiation preserves `IsPolyGrowthPhase`. -/
theorem IsPolyGrowthPhase.velPartial {h : PhaseFn} (hh : IsPolyGrowthPhase h) (i : Fin 2) :
    IsPolyGrowthPhase (Papers.arxiv_2506_21415.velPartial i h) :=
  isPolyGrowthPhase_of_fderiv_dir hh (0, EuclideanSpace.single i 1)
    (hh.isSmoothPhase.phaseLift_velPartial i)

/-- Spatial partial differentiation preserves `IsPolyGrowthPhase`. -/
theorem IsPolyGrowthPhase.phaseSpatialPartial {h : PhaseFn} (hh : IsPolyGrowthPhase h)
    (i : Fin 2) : IsPolyGrowthPhase (Papers.arxiv_2506_21415.phaseSpatialPartial i h) :=
  isPolyGrowthPhase_of_fderiv_dir hh (EuclideanSpace.single i 1, 0)
    (hh.isSmoothPhase.phaseLift_phaseSpatialPartial i)

/-- Velocity partial differentiation preserves `IsSchwartzPhase`. -/
theorem IsSchwartzPhase.velPartial {f : PhaseFn} (hf : IsSchwartzPhase f) (i : Fin 2) :
    IsSchwartzPhase (Papers.arxiv_2506_21415.velPartial i f) :=
  isSchwartzPhase_of_fderiv_dir hf (0, EuclideanSpace.single i 1)
    (hf.isSmoothPhase.phaseLift_velPartial i)

/-- Spatial partial differentiation preserves `IsSchwartzPhase`. -/
theorem IsSchwartzPhase.phaseSpatialPartial {f : PhaseFn} (hf : IsSchwartzPhase f) (i : Fin 2) :
    IsSchwartzPhase (Papers.arxiv_2506_21415.phaseSpatialPartial i f) :=
  isSchwartzPhase_of_fderiv_dir hf (EuclideanSpace.single i 1, 0)
    (hf.isSmoothPhase.phaseLift_phaseSpatialPartial i)

/-- Velocity partial derivative of a spatially dependent or constant function vanishes. -/
@[simp]
theorem velPartial_const (i : Fin 2) (u : Torus2 → ℝ) (z : Torus2) (v : Vec2) :
    velPartial i (fun w _ ↦ u w) z v = 0 := by
  simp [velPartial_def]

/-- Velocity partial derivative of zero vanishes. -/
@[simp]
theorem velPartial_zero (i : Fin 2) : velPartial i (0 : PhaseFn) = 0 := by
  ext z v
  exact velPartial_const i 0 z v

/-- Linearity of `velPartial` over addition for smooth phase-space functions. -/
theorem velPartial_add {f g : PhaseFn} (hf : IsSmoothPhase f) (hg : IsSmoothPhase g)
    (i : Fin 2) (z : Torus2) (v : Vec2) :
    velPartial i (fun w ξ ↦ f w ξ + g w ξ) z v = velPartial i f z v + velPartial i g z v :=
  ((hf.hasDerivAt_velPartial i z v).add (hg.hasDerivAt_velPartial i z v)).deriv

/-- Negation rule for `velPartial`. -/
theorem velPartial_neg (i : Fin 2) (f : PhaseFn) (z : Torus2) (v : Vec2) :
    velPartial i (fun w ξ ↦ -f w ξ) z v = -velPartial i f z v := by
  simp [velPartial_def]

/-- Linearity of `velPartial` over subtraction for smooth phase-space functions. -/
theorem velPartial_sub {f g : PhaseFn} (hf : IsSmoothPhase f) (hg : IsSmoothPhase g)
    (i : Fin 2) (z : Torus2) (v : Vec2) :
    velPartial i (fun w ξ ↦ f w ξ - g w ξ) z v = velPartial i f z v - velPartial i g z v :=
  ((hf.hasDerivAt_velPartial i z v).sub (hg.hasDerivAt_velPartial i z v)).deriv

/-- Pulling a spatial factor out of `velPartial`. -/
theorem velPartial_spatial_mul (i : Fin 2) (u : Torus2 → ℝ) (f : PhaseFn) (z : Torus2) (v : Vec2) :
    velPartial i (fun w ξ ↦ u w * f w ξ) z v = u z * velPartial i f z v := by
  simp [velPartial_def]

/-- Leibniz product rule for `velPartial` on smooth phase-space functions. -/
theorem velPartial_mul {f g : PhaseFn} (hf : IsSmoothPhase f) (hg : IsSmoothPhase g)
    (i : Fin 2) (z : Torus2) (v : Vec2) :
    velPartial i (fun w ξ ↦ f w ξ * g w ξ) z v =
      velPartial i f z v * g z v + f z v * velPartial i g z v := by
  have h := (hf.hasDerivAt_velPartial i z v).mul (hg.hasDerivAt_velPartial i z v)
  simp only [zero_smul, add_zero] at h
  exact h.deriv

/-- Leibniz product rule for `phaseSpatialPartial` on smooth phase-space functions. -/
theorem phaseSpatialPartial_mul {f g : PhaseFn} (hf : IsSmoothPhase f) (hg : IsSmoothPhase g)
    (i : Fin 2) (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (fun w ξ ↦ f w ξ * g w ξ) z v =
      phaseSpatialPartial i f z v * g z v + f z v * phaseSpatialPartial i g z v :=
  torusPartial_mul (hf.smooth_spatial v) (hg.smooth_spatial v) i z

/-- Velocity divergence of a scalar multiple $f \bm{F}$ equals
$\partial_{\bm{v}} f \cdot \bm{F} + f\,\partial_{\bm{v}} \cdot \bm{F}$. -/
theorem velDiv_smul {f : PhaseFn} {F : PhaseVec} (hf : IsSmoothPhase f)
    (hF : ∀ i : Fin 2, IsSmoothPhase (fun z v ↦ F z v i)) (z : Torus2) (v : Vec2) :
    velDiv (fun w ξ ↦ f w ξ • F w ξ) z v = ⟪velGrad f z v, F z v⟫_ℝ + f z v * velDiv F z v := by
  simp only [velDiv_def, PiLp.smul_apply, smul_eq_mul, velPartial_mul hf (hF 0),
    velPartial_mul hf (hF 1), inner_vec2_eq, velGrad_apply]
  ring

/-- Spatial divergence of a scalar multiple $f \bm{F}$ at fixed velocity equals
$\partial_{\bm{q}} f \cdot \bm{F} + f\,\partial_{\bm{q}} \cdot \bm{F}$. -/
theorem phaseSpatialDiv_smul {f : PhaseFn} {F : PhaseVec} (hf : IsSmoothPhase f)
    (hF : ∀ i : Fin 2, IsSmoothPhase (fun z v ↦ F z v i)) (z : Torus2) (v : Vec2) :
    phaseSpatialDiv (fun w ξ ↦ f w ξ • F w ξ) z v =
      ⟪phaseSpatialGrad f z v, F z v⟫_ℝ + f z v * phaseSpatialDiv F z v := by
  have hFv : IsSmoothTorusVec (fun w ↦ F w v) :=
    (isSmoothTorusVec_iff _).mpr fun i ↦ (hF i).smooth_spatial v
  simpa only [phaseSpatialDiv_def, phaseSpatialGrad_def] using
    torusDiv_smul (hf.smooth_spatial v) hFv z

private lemma dirDeriv_comm_phaseLift {f g₁ g₂ h₁₂ h₂₁ : PhaseFn} (hf : IsSmoothPhase f)
    (e₁ e₂ : Vec2 × Vec2)
    (hg₁ : ∀ p, phaseLift g₁ p = fderiv ℝ (phaseLift f) p e₁)
    (hg₂ : ∀ p, phaseLift g₂ p = fderiv ℝ (phaseLift f) p e₂)
    (hh₁₂ : ∀ p, phaseLift h₁₂ p = fderiv ℝ (phaseLift g₂) p e₁)
    (hh₂₁ : ∀ p, phaseLift h₂₁ p = fderiv ℝ (phaseLift g₁) p e₂)
    (z : Torus2) (v : Vec2) : h₁₂ z v = h₂₁ z v := by
  have hf' : ContDiff ℝ (⊤ : ℕ∞) (phaseLift f) := (isSmoothPhase_iff f).mp hf
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  have hsymm : IsSymmSndFDerivAt ℝ (phaseLift f) (q, v) :=
    hf'.contDiffAt.isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (phaseLift f)) (q, v) :=
    ((hf'.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)).differentiableAt
  have h1 : phaseLift h₁₂ (q, v) = fderiv ℝ (fderiv ℝ (phaseLift f)) (q, v) e₁ e₂ := by
    rw [hh₁₂, show phaseLift g₂ = (ContinuousLinearMap.apply ℝ ℝ e₂) ∘ fderiv ℝ (phaseLift f)
      from funext hg₂,
      fderiv_comp (q, v) (ContinuousLinearMap.apply ℝ ℝ e₂).differentiableAt hdiff,
      ContinuousLinearMap.fderiv]
    rfl
  have h2 : phaseLift h₂₁ (q, v) = fderiv ℝ (fderiv ℝ (phaseLift f)) (q, v) e₂ e₁ := by
    rw [hh₂₁, show phaseLift g₁ = (ContinuousLinearMap.apply ℝ ℝ e₁) ∘ fderiv ℝ (phaseLift f)
      from funext hg₁,
      fderiv_comp (q, v) (ContinuousLinearMap.apply ℝ ℝ e₁).differentiableAt hdiff,
      ContinuousLinearMap.fderiv]
    rfl
  simpa [phaseLift_apply] using h1.trans ((hsymm.eq e₁ e₂).trans h2.symm)

/-- Symmetry of second velocity partial derivatives on a smooth phase-space function. -/
theorem velPartial_comm {f : PhaseFn} (hf : IsSmoothPhase f) (i j : Fin 2)
    (z : Torus2) (v : Vec2) :
    velPartial i (velPartial j f) z v = velPartial j (velPartial i f) z v :=
  dirDeriv_comm_phaseLift hf (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1)
    (hf.phaseLift_velPartial i) (hf.phaseLift_velPartial j)
    ((hf.velPartial j).phaseLift_velPartial i) ((hf.velPartial i).phaseLift_velPartial j) z v

/-- Symmetry of second spatial partial derivatives on a smooth phase-space function. -/
theorem phaseSpatialPartial_comm {f : PhaseFn} (hf : IsSmoothPhase f) (i j : Fin 2)
    (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (phaseSpatialPartial j f) z v =
      phaseSpatialPartial j (phaseSpatialPartial i f) z v :=
  torusPartial_comm (hf.smooth_spatial v) i j z

/-- Commutation of spatial and velocity partial derivatives on a smooth phase-space function. -/
theorem phaseSpatialPartial_velPartial_comm {f : PhaseFn} (hf : IsSmoothPhase f) (i j : Fin 2)
    (z : Torus2) (v : Vec2) :
    phaseSpatialPartial i (velPartial j f) z v =
      velPartial j (phaseSpatialPartial i f) z v :=
  dirDeriv_comm_phaseLift hf (EuclideanSpace.single i 1, 0) (0, EuclideanSpace.single j 1)
    (hf.phaseLift_phaseSpatialPartial i) (hf.phaseLift_velPartial j)
    ((hf.velPartial j).phaseLift_phaseSpatialPartial i)
    ((hf.phaseSpatialPartial i).phaseLift_velPartial j) z v

end Papers.arxiv_2506_21415
