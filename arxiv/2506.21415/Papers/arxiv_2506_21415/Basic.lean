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

public import PaperLib.Analysis.Fourier.PeriodicSobolev.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

/-!
# Planar Periodic Spatial Calculus and Vector Identities

This module establishes the spatial domain $\mathbb{T}^2$ with period $2\pi$ in each coordinate,
the velocity/vector carrier $\mathbb{R}^2$, the counterclockwise $\pi/2$ rotation operator
$\mathbb{J}$, smooth scalar/vector/tensor calculus on $\mathbb{T}^2$, and the two-dimensional
vector and dyadic tensor identities used throughout the Hamiltonian formulation of the magnetized
quasineutral Vlasov-Poisson system (`arXiv:2506.21415v2`).

## Main declarations

* `Papers.«arxiv-2506.21415».Torus2`, `Papers.«arxiv-2506.21415».Vec2`,
  `Papers.«arxiv-2506.21415».torusMeasure`, `Papers.«arxiv-2506.21415».toTorus2`:
  the $2\pi$-periodic planar torus carrier, Euclidean $2$-space, scaled Haar box measure of total
  volume $(2\pi)^2$, and universal covering quotient map.
* `Papers.«arxiv-2506.21415».rotJ`: the skew-symmetric $\pi/2$ rotation $\mathbb{J}$ on `Vec2`.
* `Papers.«arxiv-2506.21415».IsSmoothTorus`, `Papers.«arxiv-2506.21415».IsSmoothTorusVec`,
  `Papers.«arxiv-2506.21415».IsSmoothTorusMat`: smoothness predicates for periodic scalar, vector,
  and $2 \times 2$ tensor fields on `Torus2`.
* `Papers.«arxiv-2506.21415».torusPartial`, `Papers.«arxiv-2506.21415».torusGrad`,
  `Papers.«arxiv-2506.21415».torusDiv`, `Papers.«arxiv-2506.21415».torusLaplacian`,
  `Papers.«arxiv-2506.21415».torusVorticity`, `Papers.«arxiv-2506.21415».fluidVorticity`,
  `Papers.«arxiv-2506.21415».vecAdvect`, `Papers.«arxiv-2506.21415».vecBracket`,
  `Papers.«arxiv-2506.21415».dyad`, `Papers.«arxiv-2506.21415».torusTensorDiv`,
  `Papers.«arxiv-2506.21415».torusDoubleDiv`: dimensionless spatial differential operators.
* `Papers.«arxiv-2506.21415».grad_dot_vec_eq_advect_sub_vorticity_rotJ`,
  `Papers.«arxiv-2506.21415».vecBracket_inner_eq`,
  `Papers.«arxiv-2506.21415».torusTensorDiv_momentumFlux_eq`,
  `Papers.«arxiv-2506.21415».torusTensorDiv_divFree_dyad_eq`: two-dimensional vector and dyadic
  identities.

## Source correspondence

* `manuscript.tex:122-130, 145, 167-174`: spatial domain $\mathbb{T}^2$ of period $2\pi$, measure
  $d\bm{q}$, velocity space $\mathbb{R}^2$, rotation matrix $\mathbb{J}$, and Laplacian $\Delta$.
* `manuscript.tex:191, 262, 268, 274, 280, 304`: vector commutator $[\bm{u}_1, \bm{u}_2]$, fluid
  vorticity $\Omega = -\partial_{\bm{q}} \cdot (\mathbb{J} n^{-1}\bm{P})$, left dyadic divergence
  $\partial_{\bm{q}} \cdot \bm{T}$, and double contraction
  $\partial_{\bm{q}}\partial_{\bm{q}} : \bm{T}$.
* `manuscript.tex:420, 427`: planar vector identities relating $\partial_{\bm{q}} \cdot (n_0^{-1}
  \bm{\pi}\bm{\pi})$ and $(\partial_{\bm{q}}(n_0^{-1}\bm{\pi})) \cdot \bm{\xi}$ to vorticity
  $\Omega$.

## Formalization Notes

* On `manuscript.tex:420`, for divergence-free $\bm{\pi}$ and constant $n_0 \neq 0$, the exact
  identity carries a factor $\frac{1}{2}$ on the gradient term:
  $\partial_{\bm{q}} \cdot (n_0^{-1}\bm{\pi}\bm{\pi}) = \frac{1}{2} n_0^{-1}\partial_{\bm{q}}
  |\bm{\pi}|^2 + \Omega \mathbb{J}\bm{\pi}$ (`torusTensorDiv_divFree_dyad_eq`).
* On `manuscript.tex:427`, with $\Omega = -\partial_{\bm{q}} \cdot (\mathbb{J} n_0^{-1}\bm{\pi})$,
  the identity holds for $n_0^{-1}\bm{\pi}$ (or with $n_0 \Omega$ for $\bm{\pi}$):
  $(\partial_{\bm{q}}(n_0^{-1}\bm{\pi})) \cdot \bm{\xi} = \bm{\xi} \cdot \partial_{\bm{q}}(n_0^{-1}
  \bm{\pi}) - \Omega \mathbb{J}\bm{\xi}$ (`grad_dot_vec_eq_advect_sub_vorticity_rotJ`).
-/

public section

noncomputable section

namespace Papers.arxiv_2506_21415

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-! ### 1. Spatial Torus, Euclidean Plane, Measure, and Rotation $\mathbb{J}$ -/

/-- The doubly-periodic planar spatial domain $\mathbb{T}^2$, modeled on the canonical two-torus
`UnitAddTorus (Fin 2)` with physical coordinates $\bm{q} \in [0, 2\pi)^2$. -/
abbrev Torus2 : Type := UnitAddTorus (Fin 2)

/-- Two-dimensional Euclidean vector space $\mathbb{R}^2$, used for planar velocities $\bm{v},
\bm{\xi}$ and spatial vector fields on $\mathbb{T}^2$. -/
abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Scaled periodic box measure $d\bm{q}$ on $\mathbb{T}^2$ with period $2\pi$ in each coordinate
direction and total volume $(2\pi)^2$. -/
def torusMeasure : Measure Torus2 :=
  UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi)

theorem torusMeasure_def :
    torusMeasure = UnitAddTorus.periodicBoxMeasure 2 (2 * Real.pi) := by rfl

scoped instance instIsFiniteMeasureTorusMeasure : IsFiniteMeasure torusMeasure := by
  rw [torusMeasure_def]
  infer_instance

/-- Integral over $\mathbb{T}^2$ with respect to $d\bm{q}$ scales the unit-torus Haar integral by
$(2\pi)^2$. -/
theorem integral_torusMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Torus2 → E) :
    ∫ z, f z ∂torusMeasure = (2 * Real.pi) ^ 2 • ∫ z, f z :=
  UnitAddTorus.integral_periodicBoxMeasure (by positivity) f

/-- Real-valued integral scaling over $\mathbb{T}^2$: $\int_{\mathbb{T}^2} f\,d\bm{q} = (2\pi)^2
\int_{\mathrm{UnitAddTorus}} f$. -/
theorem integral_torusMeasure_real (f : Torus2 → ℝ) :
    ∫ z, f z ∂torusMeasure = (2 * Real.pi) ^ 2 * ∫ z, f z :=
  UnitAddTorus.integral_periodicBoxMeasure_real (by positivity) f

/-- Real-valued total volume of $\mathbb{T}^2$ under `torusMeasure` is $(2\pi)^2$. -/
@[simp]
theorem torusMeasure_real_univ :
    torusMeasure.real Set.univ = (2 * Real.pi) ^ 2 := by
  rw [torusMeasure_def]
  exact UnitAddTorus.periodicBoxMeasure_real_univ 2 (by positivity)

/-- Integral of a constant real scalar over $\mathbb{T}^2$ equals $(2\pi)^2 c$. -/
theorem integral_torusMeasure_const (c : ℝ) :
    (∫ _ : Torus2, c ∂torusMeasure) = (2 * Real.pi) ^ 2 * c := by
  simp

/-- Quotient projection $\bm{q} \mapsto \bm{q} / (2\pi) \bmod \mathbb{Z}^2$ from $\mathbb{R}^2$
onto $\mathbb{T}^2$. -/
def toTorus2 (q : Vec2) : Torus2 :=
  fun i ↦ ((q i / (2 * Real.pi) : ℝ) : UnitAddCircle)

theorem toTorus2_def (q : Vec2) :
    toTorus2 q = fun i ↦ ((q i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl

@[simp]
theorem toTorus2_apply (q : Vec2) (i : Fin 2) :
    toTorus2 q i = ((q i / (2 * Real.pi) : ℝ) : UnitAddCircle) := by rfl

@[simp]
theorem toTorus2_zero : toTorus2 0 = 0 := by
  ext i
  simp [toTorus2]

theorem toTorus2_add (q₁ q₂ : Vec2) : toTorus2 (q₁ + q₂) = toTorus2 q₁ + toTorus2 q₂ := by
  ext i
  simp only [toTorus2_apply, PiLp.add_apply, add_div, Pi.add_apply]
  rfl

theorem toTorus2_neg (q : Vec2) : toTorus2 (-q) = -toTorus2 q := by
  ext i
  simp only [toTorus2_apply, PiLp.neg_apply, neg_div, Pi.neg_apply]
  rfl

theorem toTorus2_sub (q₁ q₂ : Vec2) : toTorus2 (q₁ - q₂) = toTorus2 q₁ - toTorus2 q₂ := by
  rw [sub_eq_add_neg, toTorus2_add, toTorus2_neg, sub_eq_add_neg]

theorem toTorus2_surjective : Function.Surjective toTorus2 := by
  intro z
  choose x hx using fun i : Fin 2 ↦ QuotientAddGroup.mk_surjective (z i)
  refine ⟨WithLp.toLp 2 (fun i ↦ 2 * Real.pi * x i), ?_⟩
  ext i
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  simp only [toTorus2_apply]
  rw [mul_div_cancel_left₀ (x i) hpi]
  exact hx i

theorem continuous_toTorus2 : Continuous toTorus2 := by
  refine continuous_pi fun i ↦ ?_
  exact continuous_quotient_mk'.comp ((EuclideanSpace.proj i).continuous.div_const (2 * Real.pi))

private def scaleVec2Homeo : Vec2 ≃ₜ (Fin 2 → ℝ) where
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

/-- Constructing a vector in `Vec2` from its two components `(x, y)`. -/
def vec2Mk (x y : ℝ) : Vec2 :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

theorem vec2Mk_def (x y : ℝ) : vec2Mk x y = (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y] := by
  rfl

@[simp]
theorem vec2Mk_zero_apply (x y : ℝ) : vec2Mk x y 0 = x := by rfl

@[simp]
theorem vec2Mk_one_apply (x y : ℝ) : vec2Mk x y 1 = y := by rfl

@[simp]
theorem vec2Mk_zero_zero : vec2Mk 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

theorem vec2Mk_add (x₁ y₁ x₂ y₂ : ℝ) :
    vec2Mk (x₁ + x₂) (y₁ + y₂) = vec2Mk x₁ y₁ + vec2Mk x₂ y₂ := by
  ext i
  fin_cases i <;> rfl

theorem vec2Mk_smul (c x y : ℝ) :
    vec2Mk (c * x) (c * y) = c • vec2Mk x y := by
  ext i
  fin_cases i <;> simp [vec2Mk]

theorem vec2_eq_vec2Mk (v : Vec2) : v = vec2Mk (v 0) (v 1) := by
  ext i
  fin_cases i <;> rfl

theorem inner_vec2_eq (u v : Vec2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

theorem norm_sq_vec2_eq (v : Vec2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_vec2_eq]
  ring

/-- Counterclockwise $\pi/2$ rotation $\mathbb{J}(v_0, v_1) = (-v_1, v_0)$ on `Vec2`. -/
def rotJ : Vec2 →L[ℝ] Vec2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ vec2Mk (-v 1) (v 0)
      map_add' := fun u v ↦ by
        ext i
        fin_cases i
        · simp [vec2Mk]; ring
        · simp [vec2Mk]
      map_smul' := fun c v ↦ by
        ext i
        fin_cases i <;> simp [vec2Mk] }

theorem rotJ_def (v : Vec2) : rotJ v = vec2Mk (-v 1) (v 0) := by rfl

@[simp]
theorem rotJ_apply_zero (v : Vec2) : rotJ v 0 = -v 1 := by rfl

@[simp]
theorem rotJ_apply_one (v : Vec2) : rotJ v 1 = v 0 := by rfl

@[simp]
theorem rotJ_rotJ (v : Vec2) : rotJ (rotJ v) = -v := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem inner_rotJ_self (v : Vec2) : ⟪v, rotJ v⟫_ℝ = 0 := by
  rw [inner_vec2_eq]
  simp
  ring

@[simp]
theorem inner_self_rotJ (v : Vec2) : ⟪rotJ v, v⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_rotJ_self]

theorem inner_rotJ_right (u v : Vec2) : ⟪u, rotJ v⟫_ℝ = -⟪rotJ u, v⟫_ℝ := by
  rw [inner_vec2_eq, inner_vec2_eq]
  simp

@[simp]
theorem norm_rotJ (v : Vec2) : ‖rotJ v‖ = ‖v‖ := by
  have hsq : ‖rotJ v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_vec2_eq, norm_sq_vec2_eq]
    simp
    ring
  nlinarith [norm_nonneg (rotJ v), norm_nonneg v]

/-! ### 2. Smooth Periodic Fields and Spatial Differential Operators -/

/-- Periodic lift $q \mapsto u(\mathrm{toTorus2}(q))$ of a function on $\mathbb{T}^2$ to
$\mathbb{R}^2$. -/
def torusLift {E : Type*} (u : Torus2 → E) (q : Vec2) : E :=
  u (toTorus2 q)

theorem torusLift_def {E : Type*} (u : Torus2 → E) (q : Vec2) :
    torusLift u q = u (toTorus2 q) := by rfl

theorem torusLift_apply {E : Type*} (u : Torus2 → E) (q : Vec2) :
    torusLift u q = u (toTorus2 q) := by rfl

/-- Smoothness of a real-valued function on $\mathbb{T}^2$, defined via $C^\infty$ regularity of its
$2\pi$-periodic lift to $\mathbb{R}^2$. -/
def IsSmoothTorus (u : Torus2 → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (torusLift u)

theorem isSmoothTorus_def (u : Torus2 → ℝ) :
    IsSmoothTorus u = ContDiff ℝ (⊤ : ℕ∞) (torusLift u) := by rfl

theorem isSmoothTorus_iff (u : Torus2 → ℝ) :
    IsSmoothTorus u ↔ ContDiff ℝ (⊤ : ℕ∞) (torusLift u) := by rfl

/-- Smoothness of a planar vector field on $\mathbb{T}^2$. -/
def IsSmoothTorusVec (P : Torus2 → Vec2) : Prop :=
  ∀ i : Fin 2, IsSmoothTorus (fun z ↦ P z i)

theorem isSmoothTorusVec_def (P : Torus2 → Vec2) :
    IsSmoothTorusVec P = ∀ i : Fin 2, IsSmoothTorus (fun z ↦ P z i) := by rfl

theorem isSmoothTorusVec_iff (P : Torus2 → Vec2) :
    IsSmoothTorusVec P ↔ ∀ i : Fin 2, IsSmoothTorus (fun z ↦ P z i) := by rfl

/-- Smoothness of a $2 \times 2$ matrix-valued tensor field on $\mathbb{T}^2$. -/
def IsSmoothTorusMat (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ i j : Fin 2, IsSmoothTorus (fun z ↦ T z i j)

theorem isSmoothTorusMat_def (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) :
    IsSmoothTorusMat T = ∀ i j : Fin 2, IsSmoothTorus (fun z ↦ T z i j) := by rfl

theorem isSmoothTorusMat_iff (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) :
    IsSmoothTorusMat T ↔ ∀ i j : Fin 2, IsSmoothTorus (fun z ↦ T z i j) := by rfl

theorem isSmoothTorus_const (c : ℝ) : IsSmoothTorus (fun _ ↦ c) := by
  rw [isSmoothTorus_iff]
  exact contDiff_const

theorem IsSmoothTorus.continuous {u : Torus2 → ℝ} (hu : IsSmoothTorus u) : Continuous u := by
  have hquot : Topology.IsQuotientMap toTorus2 := by
    have heq : toTorus2 = (fun x : Fin 2 → ℝ ↦ fun i ↦ ((x i : ℝ) : UnitAddCircle)) ∘
        scaleVec2Homeo := by
      ext q i
      rfl
    rw [heq]
    exact Topology.IsQuotientMap.comp
      TauCeti.UnitAddTorus.isOpenQuotientMap_coe.isQuotientMap scaleVec2Homeo.isQuotientMap
  have hcont : Continuous (u ∘ toTorus2) := ((isSmoothTorus_iff u).mp hu).continuous
  exact hquot.continuous_iff.mpr hcont

theorem IsSmoothTorus.integrable {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    Integrable u torusMeasure :=
  hu.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem IsSmoothTorus.add {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v) :
    IsSmoothTorus (u + v) := by
  rw [isSmoothTorus_iff] at *
  exact ContDiff.add hu hv

theorem IsSmoothTorus.add_fun {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v) :
    IsSmoothTorus (fun z ↦ u z + v z) :=
  IsSmoothTorus.add hu hv

theorem IsSmoothTorus.neg {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    IsSmoothTorus (-u) := by
  rw [isSmoothTorus_iff] at *
  exact ContDiff.neg hu

theorem IsSmoothTorus.neg_fun {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    IsSmoothTorus (fun z ↦ -u z) :=
  IsSmoothTorus.neg hu

theorem IsSmoothTorus.sub {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v) :
    IsSmoothTorus (u - v) := by
  rw [isSmoothTorus_iff] at *
  exact ContDiff.sub hu hv

theorem IsSmoothTorus.sub_fun {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v) :
    IsSmoothTorus (fun z ↦ u z - v z) :=
  IsSmoothTorus.sub hu hv

theorem IsSmoothTorus.mul {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v) :
    IsSmoothTorus (u * v) := by
  rw [isSmoothTorus_iff] at *
  exact ContDiff.mul hu hv

theorem IsSmoothTorus.mul_fun {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v) :
    IsSmoothTorus (fun z ↦ u z * v z) :=
  IsSmoothTorus.mul hu hv

theorem IsSmoothTorus.smul {u : Torus2 → ℝ} (c : ℝ) (hu : IsSmoothTorus u) :
    IsSmoothTorus (c • u) := by
  rw [isSmoothTorus_iff] at *
  exact ContDiff.const_smul c hu

theorem IsSmoothTorus.const_mul {u : Torus2 → ℝ} (c : ℝ) (hu : IsSmoothTorus u) :
    IsSmoothTorus (fun z ↦ c * u z) :=
  IsSmoothTorus.smul c hu

theorem IsSmoothTorus.inv {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (hne : ∀ z, u z ≠ 0) :
    IsSmoothTorus (fun z ↦ (u z)⁻¹) := by
  rw [isSmoothTorus_iff] at *
  exact ContDiff.inv hu fun q ↦ hne (toTorus2 q)

theorem IsSmoothTorus.div {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (hne : ∀ z, v z ≠ 0) : IsSmoothTorus (fun z ↦ u z / v z) := by
  rw [isSmoothTorus_iff] at *
  exact ContDiff.div hu hv fun q ↦ hne (toTorus2 q)

theorem isSmoothTorusVec_const (v : Vec2) : IsSmoothTorusVec (fun _ ↦ v) := by
  rw [isSmoothTorusVec_iff]
  exact fun _ ↦ isSmoothTorus_const _

theorem IsSmoothTorusVec.add {P Q : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    (hQ : IsSmoothTorusVec Q) : IsSmoothTorusVec (fun z ↦ P z + Q z) := by
  rw [isSmoothTorusVec_iff] at *
  exact fun i ↦ (hP i).add_fun (hQ i)

theorem IsSmoothTorusVec.neg {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    IsSmoothTorusVec (fun z ↦ -P z) := by
  rw [isSmoothTorusVec_iff] at *
  exact fun i ↦ (hP i).neg_fun

theorem IsSmoothTorusVec.sub {P Q : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    (hQ : IsSmoothTorusVec Q) : IsSmoothTorusVec (fun z ↦ P z - Q z) := by
  rw [isSmoothTorusVec_iff] at *
  exact fun i ↦ (hP i).sub_fun (hQ i)

theorem IsSmoothTorusVec.smul_fun {u : Torus2 → ℝ} {P : Torus2 → Vec2}
    (hu : IsSmoothTorus u) (hP : IsSmoothTorusVec P) :
    IsSmoothTorusVec (fun z ↦ u z • P z) := by
  rw [isSmoothTorusVec_iff] at *
  exact fun i ↦ hu.mul_fun (hP i)

theorem IsSmoothTorusVec.const_smul {P : Torus2 → Vec2} (c : ℝ) (hP : IsSmoothTorusVec P) :
    IsSmoothTorusVec (fun z ↦ c • P z) :=
  IsSmoothTorusVec.smul_fun (isSmoothTorus_const c) hP

theorem IsSmoothTorusVec.rotJ {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    IsSmoothTorusVec (fun z ↦ rotJ (P z)) := by
  rw [isSmoothTorusVec_iff] at *
  intro i
  fin_cases i
  · exact (hP 1).neg_fun
  · exact hP 0

theorem IsSmoothTorusVec.inner_fun {P Q : Torus2 → Vec2} (hP : IsSmoothTorusVec P)
    (hQ : IsSmoothTorusVec Q) : IsSmoothTorus (fun z ↦ ⟪P z, Q z⟫_ℝ) := by
  rw [isSmoothTorusVec_iff] at *
  have heq : (fun z ↦ ⟪P z, Q z⟫_ℝ) = fun z ↦ P z 0 * Q z 0 + P z 1 * Q z 1 := by
    ext z
    exact inner_vec2_eq (P z) (Q z)
  rw [heq]
  exact ((hP 0).mul_fun (hQ 0)).add_fun ((hP 1).mul_fun (hQ 1))

theorem IsSmoothTorusVec.continuous {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    Continuous P := by
  rw [isSmoothTorusVec_iff] at hP
  have heq : P = fun z ↦ vec2Mk (P z 0) (P z 1) := by
    ext z i
    fin_cases i <;> rfl
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact (hP 0).continuous
  · exact (hP 1).continuous

theorem IsSmoothTorusVec.integrable {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    Integrable P torusMeasure :=
  hP.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)

/-- Spatial partial derivative $\partial_{q_i} u$ along coordinate $i \in \{0, 1\}$ on
$\mathbb{T}^2$. -/
def torusPartial (i : Fin 2) (u : Torus2 → ℝ) (z : Torus2) : ℝ :=
  deriv (fun t : ℝ ↦ u (z + toTorus2 (t • EuclideanSpace.single i 1))) 0

theorem torusPartial_def (i : Fin 2) (u : Torus2 → ℝ) (z : Torus2) :
    torusPartial i u z =
      deriv (fun t : ℝ ↦ u (z + toTorus2 (t • EuclideanSpace.single i 1))) 0 := by rfl

/-- On a smooth periodic function, the one-parameter curve along coordinate $i$ has derivative
`torusPartial i u z` at `0`, equal to the Fréchet derivative of `torusLift u` at any representative
point `q`. -/
theorem IsSmoothTorus.hasDerivAt_coord {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (i : Fin 2)
    (q : Vec2) :
    HasDerivAt (fun t : ℝ ↦ u (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1)))
      (fderiv ℝ (torusLift u) q (EuclideanSpace.single i 1)) 0 := by
  have hu' : ContDiff ℝ (⊤ : ℕ∞) (torusLift u) := (isSmoothTorus_iff u).mp hu
  have hlin : HasDerivAt (fun t : ℝ ↦ t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa [one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hcurve : HasDerivAt (fun t : ℝ ↦ q + t • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 :=
    hlin.const_add q
  have hf : HasFDerivAt (torusLift u) (fderiv ℝ (torusLift u) q)
      (q + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa [zero_smul, add_zero] using
      (hu'.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hcomp := hf.comp_hasDerivAt (0 : ℝ) hcurve
  have hfun : (torusLift u ∘ fun t : ℝ ↦ q + t • EuclideanSpace.single i (1 : ℝ)) =
      fun t : ℝ ↦ u (toTorus2 q + toTorus2 (t • EuclideanSpace.single i 1)) := by
    ext t
    simp [Function.comp_apply, torusLift_apply, toTorus2_add]
  rwa [hfun] at hcomp

theorem IsSmoothTorus.torusLift_torusPartial {u : Torus2 → ℝ} (hu : IsSmoothTorus u)
    (i : Fin 2) (q : Vec2) :
    torusLift (torusPartial i u) q = fderiv ℝ (torusLift u) q (EuclideanSpace.single i 1) := by
  rw [torusLift_apply, torusPartial_def]
  exact (hu.hasDerivAt_coord i q).deriv

theorem IsSmoothTorus.hasDerivAt {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (i : Fin 2)
    (z : Torus2) :
    HasDerivAt (fun t : ℝ ↦ u (z + toTorus2 (t • EuclideanSpace.single i 1)))
      (torusPartial i u z) 0 := by
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  have hval : torusPartial i u (toTorus2 q) =
      fderiv ℝ (torusLift u) q (EuclideanSpace.single i 1) := by
    simpa only [torusLift_apply] using hu.torusLift_torusPartial i q
  rw [hval]
  exact hu.hasDerivAt_coord i q

theorem IsSmoothTorus.torusPartial {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (i : Fin 2) :
    IsSmoothTorus (Papers.arxiv_2506_21415.torusPartial i u) := by
  have hu' : ContDiff ℝ (⊤ : ℕ∞) (torusLift u) := (isSmoothTorus_iff u).mp hu
  rw [isSmoothTorus_iff]
  have heq : torusLift (Papers.arxiv_2506_21415.torusPartial i u) =
      fun q : Vec2 ↦ fderiv ℝ (torusLift u) q (EuclideanSpace.single i 1) := by
    ext q
    exact hu.torusLift_torusPartial i q
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp
    (hu'.fderiv_right (m := (⊤ : ℕ∞)) (by simp))

@[simp]
theorem torusPartial_const (i : Fin 2) (c : ℝ) (z : Torus2) :
    torusPartial i (fun _ ↦ c) z = 0 := by
  simp [torusPartial_def]

@[simp]
theorem torusPartial_zero (i : Fin 2) : torusPartial i (0 : Torus2 → ℝ) = 0 := by
  ext z
  exact torusPartial_const i 0 z

theorem torusPartial_add {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (i : Fin 2) (z : Torus2) :
    torusPartial i (fun w ↦ u w + v w) z = torusPartial i u z + torusPartial i v z := by
  rw [torusPartial_def]
  exact ((hu.hasDerivAt i z).add (hv.hasDerivAt i z)).deriv

theorem torusPartial_neg (i : Fin 2) (u : Torus2 → ℝ) (z : Torus2) :
    torusPartial i (fun w ↦ -u w) z = -torusPartial i u z := by
  simp [torusPartial_def]

theorem torusPartial_sub {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (i : Fin 2) (z : Torus2) :
    torusPartial i (fun w ↦ u w - v w) z = torusPartial i u z - torusPartial i v z := by
  rw [torusPartial_def]
  exact ((hu.hasDerivAt i z).sub (hv.hasDerivAt i z)).deriv

theorem torusPartial_const_mul (i : Fin 2) (c : ℝ) (u : Torus2 → ℝ) (z : Torus2) :
    torusPartial i (fun w ↦ c * u w) z = c * torusPartial i u z := by
  simp [torusPartial_def]

theorem torusPartial_mul {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (i : Fin 2) (z : Torus2) :
    torusPartial i (fun w ↦ u w * v w) z =
      torusPartial i u z * v z + u z * torusPartial i v z := by
  rw [torusPartial_def]
  have h := (hu.hasDerivAt i z).mul (hv.hasDerivAt i z)
  simp only [zero_smul, toTorus2_zero, add_zero] at h
  exact h.deriv

theorem torusPartial_inv {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (hne : ∀ w, u w ≠ 0)
    (i : Fin 2) (z : Torus2) :
    torusPartial i (fun w ↦ (u w)⁻¹) z = -torusPartial i u z / (u z) ^ 2 := by
  rw [torusPartial_def]
  have hz : u (z + toTorus2 ((0 : ℝ) • EuclideanSpace.single i 1)) ≠ 0 := by
    simpa using hne z
  have h := (hu.hasDerivAt i z).inv hz
  simp only [zero_smul, toTorus2_zero, add_zero] at h
  exact h.deriv

theorem torusPartial_comm {u : Torus2 → ℝ} (hu : IsSmoothTorus u) (i j : Fin 2) (z : Torus2) :
    torusPartial i (torusPartial j u) z = torusPartial j (torusPartial i u) z := by
  have hu' : ContDiff ℝ (⊤ : ℕ∞) (torusLift u) := (isSmoothTorus_iff u).mp hu
  obtain ⟨q, rfl⟩ := toTorus2_surjective z
  have hsymm : IsSymmSndFDerivAt ℝ (torusLift u) q :=
    hu'.contDiffAt.isSymmSndFDerivAt (by simp)
  have hfderiv_smooth : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ (torusLift u)) :=
    hu'.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ (torusLift u)) q :=
    (hfderiv_smooth.differentiable (by simp)).differentiableAt
  have h1 : torusLift (torusPartial i (torusPartial j u)) q =
      fderiv ℝ (fderiv ℝ (torusLift u)) q (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) := by
    rw [(hu.torusPartial j).torusLift_torusPartial i q]
    have hfun : torusLift (torusPartial j u) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))) ∘
          fderiv ℝ (torusLift u) := by
      ext y
      exact hu.torusLift_torusPartial j y
    rw [hfun, fderiv_comp q
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single j (1 : ℝ))).differentiableAt hdiff,
      ContinuousLinearMap.fderiv]
    rfl
  have h2 : torusLift (torusPartial j (torusPartial i u)) q =
      fderiv ℝ (fderiv ℝ (torusLift u)) q (EuclideanSpace.single j 1)
        (EuclideanSpace.single i 1) := by
    rw [(hu.torusPartial i).torusLift_torusPartial j q]
    have hfun : torusLift (torusPartial i u) =
        (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))) ∘
          fderiv ℝ (torusLift u) := by
      ext y
      exact hu.torusLift_torusPartial i y
    rw [hfun, fderiv_comp q
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))).differentiableAt hdiff,
      ContinuousLinearMap.fderiv]
    rfl
  simpa [torusLift_apply] using h1.trans (hsymm.eq (EuclideanSpace.single i 1)
    (EuclideanSpace.single j 1) |>.trans h2.symm)

/-- Spatial gradient $\partial_{\bm{q}} u = (\partial_{q_0} u, \partial_{q_1} u)$ on
$\mathbb{T}^2$. -/
def torusGrad (u : Torus2 → ℝ) (z : Torus2) : Vec2 :=
  vec2Mk (torusPartial 0 u z) (torusPartial 1 u z)

theorem torusGrad_def (u : Torus2 → ℝ) (z : Torus2) :
    torusGrad u z = vec2Mk (torusPartial 0 u z) (torusPartial 1 u z) := by rfl

@[simp]
theorem torusGrad_apply (u : Torus2 → ℝ) (z : Torus2) (i : Fin 2) :
    torusGrad u z i = torusPartial i u z := by
  fin_cases i <;> rfl

@[simp]
theorem torusGrad_const (c : ℝ) : torusGrad (fun _ ↦ c) = 0 := by
  ext z i
  simp [torusGrad_apply]

theorem IsSmoothTorus.torusGrad {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    IsSmoothTorusVec (Papers.arxiv_2506_21415.torusGrad u) := by
  rw [isSmoothTorusVec_iff]
  intro i
  simpa only [torusGrad_apply] using hu.torusPartial i

theorem torusGrad_add {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (z : Torus2) :
    torusGrad (fun w ↦ u w + v w) z = torusGrad u z + torusGrad v z := by
  ext i
  simp [torusGrad_apply, torusPartial_add hu hv]

theorem torusGrad_sub {u v : Torus2 → ℝ} (hu : IsSmoothTorus u) (hv : IsSmoothTorus v)
    (z : Torus2) :
    torusGrad (fun w ↦ u w - v w) z = torusGrad u z - torusGrad v z := by
  ext i
  simp [torusGrad_apply, torusPartial_sub hu hv]

theorem torusGrad_const_mul (c : ℝ) (u : Torus2 → ℝ) (z : Torus2) :
    torusGrad (fun w ↦ c * u w) z = c • torusGrad u z := by
  ext i
  simp [torusGrad_apply, torusPartial_const_mul]

/-- Spatial divergence $\partial_{\bm{q}} \cdot \bm{P} = \partial_{q_0} P_0 +
\partial_{q_1} P_1$. -/
def torusDiv (P : Torus2 → Vec2) (z : Torus2) : ℝ :=
  torusPartial 0 (fun w ↦ P w 0) z + torusPartial 1 (fun w ↦ P w 1) z

theorem torusDiv_def (P : Torus2 → Vec2) (z : Torus2) :
    torusDiv P z = torusPartial 0 (fun w ↦ P w 0) z + torusPartial 1 (fun w ↦ P w 1) z := by rfl

@[simp]
theorem torusDiv_const (v : Vec2) : torusDiv (fun _ ↦ v) = 0 := by
  ext z
  simp [torusDiv_def]

@[simp]
theorem torusDiv_zero : torusDiv (0 : Torus2 → Vec2) = 0 :=
  torusDiv_const 0

theorem IsSmoothTorusVec.torusDiv {P : Torus2 → Vec2} (hP : IsSmoothTorusVec P) :
    IsSmoothTorus (Papers.arxiv_2506_21415.torusDiv P) := by
  rw [isSmoothTorusVec_iff] at hP
  exact ((hP 0).torusPartial 0).add_fun ((hP 1).torusPartial 1)

theorem torusDiv_add {P Q : Torus2 → Vec2} (hP : IsSmoothTorusVec P) (hQ : IsSmoothTorusVec Q)
    (z : Torus2) :
    torusDiv (fun w ↦ P w + Q w) z = torusDiv P z + torusDiv Q z := by
  rw [isSmoothTorusVec_iff] at hP hQ
  simp only [torusDiv_def, PiLp.add_apply, torusPartial_add (hP 0) (hQ 0),
    torusPartial_add (hP 1) (hQ 1)]
  ring

theorem torusDiv_sub {P Q : Torus2 → Vec2} (hP : IsSmoothTorusVec P) (hQ : IsSmoothTorusVec Q)
    (z : Torus2) :
    torusDiv (fun w ↦ P w - Q w) z = torusDiv P z - torusDiv Q z := by
  rw [isSmoothTorusVec_iff] at hP hQ
  simp only [torusDiv_def, PiLp.sub_apply, torusPartial_sub (hP 0) (hQ 0),
    torusPartial_sub (hP 1) (hQ 1)]
  ring

theorem torusDiv_const_smul (c : ℝ) (P : Torus2 → Vec2) (z : Torus2) :
    torusDiv (fun w ↦ c • P w) z = c * torusDiv P z := by
  simp only [torusDiv_def, PiLp.smul_apply, smul_eq_mul, torusPartial_const_mul]
  ring

theorem torusDiv_smul {u : Torus2 → ℝ} {P : Torus2 → Vec2} (hu : IsSmoothTorus u)
    (hP : IsSmoothTorusVec P) (z : Torus2) :
    torusDiv (fun w ↦ u w • P w) z = ⟪torusGrad u z, P z⟫_ℝ + u z * torusDiv P z := by
  rw [isSmoothTorusVec_iff] at hP
  simp only [torusDiv_def, PiLp.smul_apply, smul_eq_mul, torusPartial_mul hu (hP 0),
    torusPartial_mul hu (hP 1), inner_vec2_eq, torusGrad_apply]
  ring

/-- Spatial Laplacian $\Delta u = \partial_{\bm{q}} \cdot \partial_{\bm{q}} u =
\partial_{q_0}^2 u + \partial_{q_1}^2 u$. -/
def torusLaplacian (u : Torus2 → ℝ) (z : Torus2) : ℝ :=
  torusDiv (torusGrad u) z

theorem torusLaplacian_def (u : Torus2 → ℝ) (z : Torus2) :
    torusLaplacian u z =
      torusPartial 0 (torusPartial 0 u) z + torusPartial 1 (torusPartial 1 u) z := by rfl

@[simp]
theorem torusLaplacian_const (c : ℝ) : torusLaplacian (fun _ ↦ c) = 0 := by
  ext z
  have h0 : torusPartial 0 (fun _ : Torus2 ↦ c) = 0 := by ext w; exact torusPartial_const 0 c w
  have h1 : torusPartial 1 (fun _ : Torus2 ↦ c) = 0 := by ext w; exact torusPartial_const 1 c w
  simp [torusLaplacian_def, h0, h1]

theorem IsSmoothTorus.torusLaplacian {u : Torus2 → ℝ} (hu : IsSmoothTorus u) :
    IsSmoothTorus (Papers.arxiv_2506_21415.torusLaplacian u) :=
  hu.torusGrad.torusDiv

/-- Curl of a planar vector field $\Omega(\bm{u}) = -\partial_{\bm{q}} \cdot (\mathbb{J}\bm{u}) =
\partial_{q_0} u_1 - \partial_{q_1} u_0$. -/
def torusVorticity (u : Torus2 → Vec2) (z : Torus2) : ℝ :=
  -torusDiv (fun w ↦ rotJ (u w)) z

theorem torusVorticity_def (u : Torus2 → Vec2) (z : Torus2) :
    torusVorticity u z = -torusDiv (fun w ↦ rotJ (u w)) z := by rfl

theorem torusVorticity_eq_curl (u : Torus2 → Vec2) (z : Torus2) :
    torusVorticity u z =
      torusPartial 0 (fun w ↦ u w 1) z - torusPartial 1 (fun w ↦ u w 0) z := by
  simp only [torusVorticity_def, torusDiv_def, rotJ_apply_zero, rotJ_apply_one,
    torusPartial_neg]
  ring

theorem IsSmoothTorusVec.torusVorticity {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) :
    IsSmoothTorus (Papers.arxiv_2506_21415.torusVorticity u) :=
  hu.rotJ.torusDiv.neg_fun

/-- Fluid vorticity $\Omega = -\partial_{\bm{q}} \cdot (\mathbb{J} n^{-1}\bm{P})$ associated with
density $n$ and momentum density $\bm{P}$. -/
def fluidVorticity (n : Torus2 → ℝ) (P : Torus2 → Vec2) (z : Torus2) : ℝ :=
  torusVorticity (fun w ↦ (n w)⁻¹ • P w) z

theorem fluidVorticity_def (n : Torus2 → ℝ) (P : Torus2 → Vec2) (z : Torus2) :
    fluidVorticity n P z = torusVorticity (fun w ↦ (n w)⁻¹ • P w) z := by rfl

/-- Directional derivative $(\bm{u} \cdot \partial_{\bm{q}} \bm{w})_j = \sum_i u_i \partial_{q_i}
w_j$ of a planar vector field $\bm{w}$ along $\bm{u}$. -/
def vecAdvect (u w : Torus2 → Vec2) (z : Torus2) : Vec2 :=
  vec2Mk
    (u z 0 * torusPartial 0 (fun y ↦ w y 0) z + u z 1 * torusPartial 1 (fun y ↦ w y 0) z)
    (u z 0 * torusPartial 0 (fun y ↦ w y 1) z + u z 1 * torusPartial 1 (fun y ↦ w y 1) z)

theorem vecAdvect_def (u w : Torus2 → Vec2) (z : Torus2) :
    vecAdvect u w z =
      vec2Mk
        (u z 0 * torusPartial 0 (fun y ↦ w y 0) z + u z 1 * torusPartial 1 (fun y ↦ w y 0) z)
        (u z 0 * torusPartial 0 (fun y ↦ w y 1) z + u z 1 * torusPartial 1 (fun y ↦ w y 1) z) := by
  rfl

@[simp]
theorem vecAdvect_apply (u w : Torus2 → Vec2) (z : Torus2) (j : Fin 2) :
    vecAdvect u w z j =
      u z 0 * torusPartial 0 (fun y ↦ w y j) z + u z 1 * torusPartial 1 (fun y ↦ w y j) z := by
  fin_cases j <;> rfl

theorem IsSmoothTorusVec.vecAdvect {u w : Torus2 → Vec2} (hu : IsSmoothTorusVec u)
    (hw : IsSmoothTorusVec w) :
    IsSmoothTorusVec (Papers.arxiv_2506_21415.vecAdvect u w) := by
  rw [isSmoothTorusVec_iff] at *
  intro j
  simpa only [vecAdvect_apply] using
    ((hu 0).mul_fun ((hw j).torusPartial 0)).add_fun ((hu 1).mul_fun ((hw j).torusPartial 1))

/-- Commutator $[\bm{u}, \bm{w}] = \bm{u} \cdot \partial_{\bm{q}} \bm{w} -
\bm{w} \cdot \partial_{\bm{q}} \bm{u}$ of planar vector fields on $\mathbb{T}^2$. -/
def vecBracket (u w : Torus2 → Vec2) (z : Torus2) : Vec2 :=
  vecAdvect u w z - vecAdvect w u z

theorem vecBracket_def (u w : Torus2 → Vec2) (z : Torus2) :
    vecBracket u w z = vecAdvect u w z - vecAdvect w u z := by rfl

theorem IsSmoothTorusVec.vecBracket {u w : Torus2 → Vec2} (hu : IsSmoothTorusVec u)
    (hw : IsSmoothTorusVec w) :
    IsSmoothTorusVec (Papers.arxiv_2506_21415.vecBracket u w) :=
  (hu.vecAdvect hw).sub (hw.vecAdvect hu)

/-- Dyadic outer product $(\bm{a}\bm{b})_{ij} = a_i b_j$ of two vectors in `Vec2`. -/
def dyad (a b : Vec2) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j ↦ a i * b j

theorem dyad_def (a b : Vec2) : dyad a b = fun i j ↦ a i * b j := by rfl

@[simp]
theorem dyad_apply (a b : Vec2) (i j : Fin 2) : dyad a b i j = a i * b j := by rfl

/-- Left divergence $(\partial_{\bm{q}} \cdot \bm{T})_j = \partial_{q_0} T_{0j} +
\partial_{q_1} T_{1j}$ of a $2 \times 2$ tensor field on $\mathbb{T}^2$. -/
def torusTensorDiv (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) : Vec2 :=
  vec2Mk
    (torusPartial 0 (fun y ↦ T y 0 0) z + torusPartial 1 (fun y ↦ T y 1 0) z)
    (torusPartial 0 (fun y ↦ T y 0 1) z + torusPartial 1 (fun y ↦ T y 1 1) z)

theorem torusTensorDiv_def (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) :
    torusTensorDiv T z =
      vec2Mk
        (torusPartial 0 (fun y ↦ T y 0 0) z + torusPartial 1 (fun y ↦ T y 1 0) z)
        (torusPartial 0 (fun y ↦ T y 0 1) z + torusPartial 1 (fun y ↦ T y 1 1) z) := by rfl

@[simp]
theorem torusTensorDiv_apply (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) (j : Fin 2) :
    torusTensorDiv T z j =
      torusPartial 0 (fun y ↦ T y 0 j) z + torusPartial 1 (fun y ↦ T y 1 j) z := by
  fin_cases j <;> rfl

theorem IsSmoothTorusMat.torusTensorDiv {T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hT : IsSmoothTorusMat T) :
    IsSmoothTorusVec (Papers.arxiv_2506_21415.torusTensorDiv T) := by
  rw [isSmoothTorusMat_iff] at hT
  rw [isSmoothTorusVec_iff]
  intro j
  simpa only [torusTensorDiv_apply] using
    ((hT 0 j).torusPartial 0).add_fun ((hT 1 j).torusPartial 1)

/-- Double contraction $\partial_{\bm{q}}\partial_{\bm{q}} : \bm{T} = \partial_{\bm{q}} \cdot
(\partial_{\bm{q}} \cdot \bm{T})$ of spatial derivatives with a $2 \times 2$ tensor field. -/
def torusDoubleDiv (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) : ℝ :=
  torusDiv (torusTensorDiv T) z

theorem torusDoubleDiv_def (T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ) (z : Torus2) :
    torusDoubleDiv T z = torusDiv (torusTensorDiv T) z := by rfl

theorem IsSmoothTorusMat.torusDoubleDiv {T : Torus2 → Matrix (Fin 2) (Fin 2) ℝ}
    (hT : IsSmoothTorusMat T) :
    IsSmoothTorus (Papers.arxiv_2506_21415.torusDoubleDiv T) :=
  hT.torusTensorDiv.torusDiv

/-! ### 3. Two-Dimensional Vector and Dyadic Tensor Identities -/

/-- Planar identity $\partial_{\bm{q}}(\bm{\xi} \cdot \bm{u}) = (\partial_{\bm{q}}\bm{u}) \cdot
\bm{\xi} = \bm{\xi} \cdot \partial_{\bm{q}}\bm{u} - \Omega(\bm{u})\,\mathbb{J}\bm{\xi}$ for a
constant vector $\bm{\xi} \in \mathbb{R}^2$ and smooth vector field $\bm{u}$. -/
theorem grad_dot_vec_eq_advect_sub_vorticity_rotJ {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u)
    (ξ : Vec2) (z : Torus2) :
    torusGrad (fun w ↦ ⟪ξ, u w⟫_ℝ) z =
      vecAdvect (fun _ ↦ ξ) u z - torusVorticity u z • rotJ ξ := by
  rw [isSmoothTorusVec_iff] at hu
  have hinner : (fun w ↦ ⟪ξ, u w⟫_ℝ) = fun w ↦ ξ 0 * u w 0 + ξ 1 * u w 1 := by
    ext w
    exact inner_vec2_eq ξ (u w)
  rw [hinner, torusVorticity_eq_curl u]
  ext i
  fin_cases i
  · simp only [torusGrad_apply, Fin.zero_eta, torusPartial_add
        ((hu 0).const_mul (ξ 0)) ((hu 1).const_mul (ξ 1)),
      torusPartial_const_mul, PiLp.sub_apply, vecAdvect_apply, PiLp.smul_apply,
      rotJ_apply_zero, smul_eq_mul]
    ring
  · simp only [torusGrad_apply, Fin.mk_one, torusPartial_add
        ((hu 0).const_mul (ξ 0)) ((hu 1).const_mul (ξ 1)),
      torusPartial_const_mul, PiLp.sub_apply, vecAdvect_apply, PiLp.smul_apply,
      rotJ_apply_one, smul_eq_mul]
    ring

/-- Planar self-advection identity $\bm{u} \cdot \partial_{\bm{q}}\bm{u} =
\frac{1}{2}\partial_{\bm{q}}|\bm{u}|^2 + \Omega(\bm{u})\,\mathbb{J}\bm{u}$. -/
theorem vecAdvect_self_eq {u : Torus2 → Vec2} (hu : IsSmoothTorusVec u) (z : Torus2) :
    vecAdvect u u z =
      (2 : ℝ)⁻¹ • torusGrad (fun w ↦ ‖u w‖ ^ 2) z + torusVorticity u z • rotJ (u z) := by
  rw [isSmoothTorusVec_iff] at hu
  have hnorm : (fun w ↦ ‖u w‖ ^ 2) = fun w ↦ u w 0 * u w 0 + u w 1 * u w 1 := by
    ext w
    rw [norm_sq_vec2_eq]
    ring
  rw [hnorm, torusVorticity_eq_curl u]
  ext i
  fin_cases i
  · simp only [vecAdvect_apply, Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, torusGrad_apply,
      torusPartial_add ((hu 0).mul_fun (hu 0)) ((hu 1).mul_fun (hu 1)),
      torusPartial_mul (hu 0) (hu 0), torusPartial_mul (hu 1) (hu 1), rotJ_apply_zero, smul_eq_mul]
    ring
  · simp only [vecAdvect_apply, Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, torusGrad_apply,
      torusPartial_add ((hu 0).mul_fun (hu 0)) ((hu 1).mul_fun (hu 1)),
      torusPartial_mul (hu 0) (hu 0), torusPartial_mul (hu 1) (hu 1), rotJ_apply_one, smul_eq_mul]
    ring

/-- Planar vector commutator identity:
$[\bm{X}, \bm{Y}] \cdot \bm{u} = \bm{X} \cdot \partial_{\bm{q}}(\bm{u} \cdot \bm{Y}) -
\bm{Y} \cdot \partial_{\bm{q}}(\bm{u} \cdot \bm{X}) + \Omega(\bm{u})\,(\bm{X} \cdot
\mathbb{J}\bm{Y})$. -/
theorem vecBracket_inner_eq {X Y u : Torus2 → Vec2} (hX : IsSmoothTorusVec X)
    (hY : IsSmoothTorusVec Y) (hu : IsSmoothTorusVec u) (z : Torus2) :
    ⟪vecBracket X Y z, u z⟫_ℝ =
      ⟪X z, torusGrad (fun w ↦ ⟪u w, Y w⟫_ℝ) z⟫_ℝ -
        ⟪Y z, torusGrad (fun w ↦ ⟪u w, X w⟫_ℝ) z⟫_ℝ +
        torusVorticity u z * ⟪X z, rotJ (Y z)⟫_ℝ := by
  rw [isSmoothTorusVec_iff] at hX hY hu
  have huY : (fun w ↦ ⟪u w, Y w⟫_ℝ) = fun w ↦ u w 0 * Y w 0 + u w 1 * Y w 1 := by
    ext w
    exact inner_vec2_eq (u w) (Y w)
  have huX : (fun w ↦ ⟪u w, X w⟫_ℝ) = fun w ↦ u w 0 * X w 0 + u w 1 * X w 1 := by
    ext w
    exact inner_vec2_eq (u w) (X w)
  rw [inner_vec2_eq (vecBracket X Y z) (u z), inner_vec2_eq (X z), inner_vec2_eq (Y z),
    inner_vec2_eq (X z) (rotJ (Y z)), huY, huX, torusVorticity_eq_curl u]
  simp only [vecBracket_def, PiLp.sub_apply, vecAdvect_apply, torusGrad_apply,
    torusPartial_add ((hu 0).mul_fun (hY 0)) ((hu 1).mul_fun (hY 1)),
    torusPartial_add ((hu 0).mul_fun (hX 0)) ((hu 1).mul_fun (hX 1)),
    torusPartial_mul (hu 0) (hY 0), torusPartial_mul (hu 1) (hY 1),
    torusPartial_mul (hu 0) (hX 0), torusPartial_mul (hu 1) (hX 1),
    rotJ_apply_zero, rotJ_apply_one]
  ring

/-- Left divergence of a general dyadic product $\partial_{\bm{q}} \cdot (n \bm{u}\bm{v}) =
(\partial_{\bm{q}} \cdot (n \bm{u}))\,\bm{v} + n\,(\bm{u} \cdot \partial_{\bm{q}}\bm{v})$. -/
theorem torusTensorDiv_smul_dyad {n : Torus2 → ℝ} {u v : Torus2 → Vec2}
    (hn : IsSmoothTorus n) (hu : IsSmoothTorusVec u) (hv : IsSmoothTorusVec v) (z : Torus2) :
    torusTensorDiv (fun w ↦ n w • dyad (u w) (v w)) z =
      torusDiv (fun w ↦ n w • u w) z • v z + n z • vecAdvect u v z := by
  rw [isSmoothTorusVec_iff] at hu hv
  ext j
  simp only [torusTensorDiv_apply, Matrix.smul_apply, dyad_apply, smul_eq_mul,
    PiLp.add_apply, PiLp.smul_apply, torusDiv_def, vecAdvect_apply]
  have h0 : (fun y ↦ n y * (u y 0 * v y j)) = fun y ↦ (n y * u y 0) * v y j := by
    ext y; ring
  have h1 : (fun y ↦ n y * (u y 1 * v y j)) = fun y ↦ (n y * u y 1) * v y j := by
    ext y; ring
  rw [h0, h1, torusPartial_mul (hn.mul_fun (hu 0)) (hv j),
    torusPartial_mul (hn.mul_fun (hu 1)) (hv j)]
  ring

/-- Momentum-flux divergence identity: for smooth $n \neq 0$ and $\bm{P}$,
$\partial_{\bm{q}} \cdot (n^{-1}\bm{P}\bm{P}) = (\partial_{\bm{q}} \cdot \bm{P})(n^{-1}\bm{P}) +
\frac{1}{2} n\,\partial_{\bm{q}}|n^{-1}\bm{P}|^2 + n\,\Omega\,\mathbb{J}(n^{-1}\bm{P})$. -/
theorem torusTensorDiv_momentumFlux_eq {n : Torus2 → ℝ} {P : Torus2 → Vec2}
    (hn : IsSmoothTorus n) (hne : ∀ w, n w ≠ 0) (hP : IsSmoothTorusVec P) (z : Torus2) :
    torusTensorDiv (fun w ↦ (n w)⁻¹ • dyad (P w) (P w)) z =
      torusDiv P z • ((n z)⁻¹ • P z) +
        (2⁻¹ * n z) • torusGrad (fun w ↦ ‖(n w)⁻¹ • P w‖ ^ 2) z +
        (n z * fluidVorticity n P z) • rotJ ((n z)⁻¹ • P z) := by
  let u : Torus2 → Vec2 := fun w ↦ (n w)⁻¹ • P w
  have hu : IsSmoothTorusVec u := IsSmoothTorusVec.smul_fun (hn.inv hne) hP
  have hmat : (fun w ↦ (n w)⁻¹ • dyad (P w) (P w)) = fun w ↦ n w • dyad (u w) (u w) := by
    ext w i j
    have hw := hne w
    simp [u, dyad_apply]
    field_simp
  have hnu : (fun w ↦ n w • u w) = P := by
    ext w i
    have hw := hne w
    simp [u, mul_inv_cancel_left₀ hw]
  rw [hmat, torusTensorDiv_smul_dyad hn hu hu z, hnu, vecAdvect_self_eq hu z, fluidVorticity_def]
  ext j
  simp [u]
  ring

/-- Divergence-free momentum-flux identity (with exact $\frac{1}{2}$ factor on the kinetic-energy
gradient): for constant $n_0 \neq 0$ and divergence-free $\bm{\pi}$,
$\partial_{\bm{q}} \cdot (n_0^{-1}\bm{\pi}\bm{\pi}) = \frac{1}{2} n_0^{-1}
\partial_{\bm{q}}|\bm{\pi}|^2 + \Omega\,\mathbb{J}\bm{\pi}$ where
$\Omega = -\partial_{\bm{q}} \cdot (\mathbb{J} n_0^{-1}\bm{\pi})$. -/
theorem torusTensorDiv_divFree_dyad_eq {n₀ : ℝ} (hn₀ : n₀ ≠ 0) {vField : Torus2 → Vec2}
    (hπ : IsSmoothTorusVec vField) (hdiv : ∀ w, torusDiv vField w = 0) (z : Torus2) :
    torusTensorDiv (fun w ↦ n₀⁻¹ • dyad (vField w) (vField w)) z =
      (2 * n₀)⁻¹ • torusGrad (fun w ↦ ‖vField w‖ ^ 2) z +
        fluidVorticity (fun _ ↦ n₀) vField z • rotJ (vField z) := by
  have hflux := torusTensorDiv_momentumFlux_eq (isSmoothTorus_const n₀) (fun _ ↦ hn₀) hπ z
  have hsq : (fun w ↦ ‖n₀⁻¹ • vField w‖ ^ 2) = fun w ↦ n₀⁻¹ ^ 2 * ‖vField w‖ ^ 2 := by
    ext w
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hflux, hdiv z, zero_smul, zero_add, hsq, torusGrad_const_mul]
  ext j
  simp only [PiLp.add_apply, PiLp.smul_apply, map_smul, smul_eq_mul]
  field_simp

end Papers.arxiv_2506_21415
