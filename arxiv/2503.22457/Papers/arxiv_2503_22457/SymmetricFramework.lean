module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleftherios Kastis, Derek Kitson, "The
   Rigid Unit Mode spectrum for symmetric frameworks", arXiv:2503.22457,
   https://arxiv.org/abs/2503.22457. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LoewnerHilbertSpace
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Real Frameworks, Bar-and-Joint Frameworks, and Symmetric Frameworks

This module formalizes Section 3.1 of Kastis and Kitson on real frameworks $(G, \varphi)$,
bar-and-joint frameworks in finite-dimensional real normed spaces via the Löwner Hilbert space
$X_{\mathcal{E}}$ (`LoewnerHilbert`), edge-length-preserving smooth motions, Euclidean
bar-and-joint equivalence, and $\Gamma$-symmetric frameworks under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_22457.RealFramework`,
  `Papers.arxiv_2503_22457.IsRealInfinitesimalFlex`,
  `Papers.arxiv_2503_22457.realInfinitesimalFlexSubmodule`: real frameworks $(G, \varphi)$ and
  their spaces of infinitesimal flexes.
- `Papers.arxiv_2503_22457.realLinearPartHom`,
  `Papers.arxiv_2503_22457.realDτ`: real point-group linear-part representation $d\tau$.
- `Papers.arxiv_2503_22457.normEdgeFunctional`,
  `Papers.arxiv_2503_22457.barJointFramework`,
  `Papers.arxiv_2503_22457.IsBarJointInfinitesimalFlex`,
  `Papers.arxiv_2503_22457.isBarJointInfinitesimalFlex_deriv_of_const_norm`,
  `Papers.arxiv_2503_22457.euclideanEdgeFunctional`,
  `Papers.arxiv_2503_22457.euclideanBarJointFramework`: bar-and-joint edge functionals, the
  directional-derivative limit formula, velocity vectors of edge-length-preserving smooth motions,
  and equivalence with the inner-product edge constraints in Euclidean space.
- `Papers.arxiv_2503_22457.SymmetricFramework`,
  `Papers.arxiv_2503_22457.barJointSymmetricFramework`,
  `Papers.arxiv_2503_22457.euclideanBarJointSymmetricFramework`,
  `Papers.arxiv_2503_22457.periodicLineSymmetricFramework`: $\Gamma$-symmetric frameworks,
  equivariant bar-and-joint realizations, and a concrete $\mathbb{Z}$-periodic planar witness.

## Source correspondence

In `The_Rigid_Unit_Mode_spectrum_for_symmetric_frameworks.tex`:
- Section 3.1 (`\label{symfram}`, lines 668–673): `RealFramework`, `IsRealInfinitesimalFlex`,
  `realInfinitesimalFlexSubmodule`.
- Example 3.1 (`\label{Ex:frameworkA}`, `\eqref{eqn:functional}`, `\eqref{eqn:functional2}`,
  lines 674–700): `normEdgeFunctional`, `tendsto_slope_norm_eq_normEdgeFunctional`,
  `barJointFramework`, `IsBarJointInfinitesimalFlex`,
  `isBarJointInfinitesimalFlex_deriv_of_const_norm`, `euclideanEdgeFunctional`,
  `euclideanBarJointFramework`, `isRealInfinitesimalFlex_euclidean_iff_barJoint`.
- Section 3.1 (`\label{e:sym}`, lines 702–713): `realLinearPartHom`, `realDτ`,
  `SymmetricFramework`, `SymmetricFramework.action_isRealInfinitesimalFlex`.
- Example 3.2 (`\label{Ex:frameworkB}`, lines 714–722): `barJointSymmetricFramework`,
  `euclideanBarJointSymmetricFramework`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Convex Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped InnerProductSpace Pointwise RealInnerProductSpace

namespace Papers.arxiv_2503_22457

/-! ### Section 3.1: Real frameworks and infinitesimal flexes -/

section RealFrameworks

variable {V : Type*} (G : SimpleGraph V) (X Y : Type*)
variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- A real framework $(G, \varphi)$ for real Hilbert spaces $X$ and $Y$: a family of continuous
linear maps $\varphi_{v,w} : X \to_L Y$ on adjacent vertex pairs satisfying skew-symmetry
$\varphi_{w,v} = -\varphi_{v,w}$. -/
structure RealFramework where
  /-- Linear constraint map attached to each directed adjacency. -/
  φ : ∀ {v w : V}, G.Adj v w → (X →L[ℝ] Y)
  /-- Skew-symmetry of the edge constraint maps under edge reversal. -/
  skew : ∀ {v w : V} (h : G.Adj v w), φ h.symm = -φ h

namespace RealFramework
variable {G X Y}

@[ext] theorem ext {F₁ F₂ : RealFramework G X Y}
    (h : ∀ {v w : V} (hadj : G.Adj v w), F₁.φ hadj = F₂.φ hadj) : F₁ = F₂ := by
  cases F₁; cases F₂; congr; funext v w hadj; exact h hadj

/-- Construct a real framework from a skew-symmetric family of linear maps between
finite-dimensional real Hilbert spaces. -/
def ofLinear [FiniteDimensional ℝ X] (φ : ∀ {v w : V}, G.Adj v w → (X →ₗ[ℝ] Y))
    (hskew : ∀ {v w : V} (h : G.Adj v w), φ h.symm = -φ h) : RealFramework G X Y where
  φ h := (φ h).toContinuousLinearMap
  skew h := by ext x; simp [hskew h]

@[simp, grind =] theorem φ_symm (F : RealFramework G X Y) {v w : V} (h : G.Adj v w) :
    F.φ h.symm = -F.φ h := F.skew h
@[grind =] theorem φ_symm_apply (F : RealFramework G X Y) {v w : V} (h : G.Adj v w)
    (x : X) : F.φ h.symm x = -F.φ h x := by rw [F.φ_symm h, neg_apply]

end RealFramework

variable {G X Y}

/-- An infinitesimal flex of a real framework $(G, \varphi)$ is a velocity field $u : V \to X$
satisfying $\varphi_{v,w}(u_v - u_w) = 0$ for every adjacent pair $(v, w)$ in $G$. -/
def IsRealInfinitesimalFlex (F : RealFramework G X Y) (u : V → X) : Prop :=
  ∀ ⦃v w : V⦄ (h : G.Adj v w), F.φ h (u v - u w) = 0

theorem isRealInfinitesimalFlex_def (F : RealFramework G X Y) (u : V → X) :
    IsRealInfinitesimalFlex F u = ∀ ⦃v w : V⦄ (h : G.Adj v w), F.φ h (u v - u w) = 0 := rfl
@[grind =] theorem isRealInfinitesimalFlex_iff (F : RealFramework G X Y) (u : V → X) :
    IsRealInfinitesimalFlex F u ↔ ∀ ⦃v w : V⦄ (h : G.Adj v w), F.φ h (u v - u w) = 0 := Iff.rfl

/-- The real vector space of all infinitesimal flexes of a real framework. -/
def realInfinitesimalFlexSubmodule (F : RealFramework G X Y) : Submodule ℝ (V → X) where
  carrier := {u | IsRealInfinitesimalFlex F u}
  zero_mem' _ _ _ := by simp
  add_mem' {u₁ u₂} hu₁ hu₂ v w h := by
    rw [show (u₁ + u₂) v - (u₁ + u₂) w = (u₁ v - u₁ w) + (u₂ v - u₂ w) by
      simp only [Pi.add_apply]; abel, map_add, hu₁ h, hu₂ h, add_zero]
  smul_mem' c {u} hu v w h := by
    rw [show (c • u) v - (c • u) w = c • (u v - u w) by simp only [Pi.smul_apply, smul_sub],
      map_smul, hu h, smul_zero]

@[simp, grind =] theorem mem_realInfinitesimalFlexSubmodule_iff (F : RealFramework G X Y)
    (u : V → X) : u ∈ realInfinitesimalFlexSubmodule F ↔ IsRealInfinitesimalFlex F u := Iff.rfl

end RealFrameworks


/-! ### Real point-group representations and bar-and-joint frameworks -/

section BarJointAndRealPointGroup

section RealPointGroup

variable {Γ : Type*} [AddCommGroup Γ] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Group homomorphism $\mathrm{Isom}(X) \to O(X)$ sending each affine isometric equivalence of a
real normed space $X$ to its linear isometric part. -/
def realLinearPartHom : (X ≃ᵃⁱ[ℝ] X) →* (X ≃ₗᵢ[ℝ] X) where
  toFun e := e.linearIsometryEquiv
  map_one' := by ext x; simpa using (1 : X ≃ᵃⁱ[ℝ] X).map_vsub x 0
  map_mul' e₁ e₂ := by
    ext x; have h12 := (e₁ * e₂).map_vsub x 0
    have h2 := e₂.map_vsub x 0; have h1 := e₁.map_vsub (e₂ x) (e₂ 0)
    simp only [vsub_eq_sub, sub_zero, AffineIsometryEquiv.coe_mul, Function.comp_apply,
      LinearIsometryEquiv.coe_mul] at h12 h2 h1 ⊢
    rw [h12, ← h1, h2]

theorem realLinearPartHom_def (e : X ≃ᵃⁱ[ℝ] X) :
    realLinearPartHom e = e.linearIsometryEquiv := rfl
@[simp, grind =] theorem realLinearPartHom_apply (e : X ≃ᵃⁱ[ℝ] X) :
    realLinearPartHom e = e.linearIsometryEquiv := rfl

/-- Decomposition $e(x) = de(x) + e(0)$ of a real affine isometric equivalence. -/
theorem affineIsometryEquiv_apply_eq_real (e : X ≃ᵃⁱ[ℝ] X) (x : X) :
    e x = realLinearPartHom e x + e 0 := by simpa [vadd_eq_add] using e.map_vadd 0 x

/-- The real orthogonal point-group representation $d\tau : \Gamma \to O(X)$ induced by an
affine isometric action $\tau : \Gamma \to \mathrm{Isom}(X)$. -/
def realDτ (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) : Multiplicative Γ →* (X ≃ₗᵢ[ℝ] X) :=
  realLinearPartHom.comp τ

theorem realDτ_def (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) :
    realDτ τ = realLinearPartHom.comp τ := rfl
@[simp, grind =] theorem realDτ_apply_linearIsometryEquiv (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X))
    (g : Multiplicative Γ) : (τ g).linearIsometryEquiv = realDτ τ g := rfl
theorem realDτ_apply_eq_sub (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X))
    (g : Multiplicative Γ) (x : X) : realDτ τ g x = τ g x - τ g 0 := by
  rw [← realDτ_apply_linearIsometryEquiv, ← realLinearPartHom_apply,
    affineIsometryEquiv_apply_eq_real (τ g) x, add_sub_cancel_right]
private theorem realDτ_ofAdd_add (τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)) (γ₁ γ₂ : Γ) :
    realDτ τ (Multiplicative.ofAdd (γ₁ + γ₂)) =
      realDτ τ (Multiplicative.ofAdd γ₁) * realDτ τ (Multiplicative.ofAdd γ₂) := by
  rw [ofAdd_add, map_mul]

end RealPointGroup

theorem realDτ_loewnerAffineIsometryHom {Γ W : Type*} [AddCommGroup Γ]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (τ : Multiplicative Γ →* (W ≃ᵃⁱ[ℝ] W)) (g : Multiplicative Γ) :
    realDτ (LoewnerHilbert.loewnerAffineIsometryHom.comp τ) g =
      LoewnerHilbert.loewnerLinearIsometryHom (realDτ τ g) := by
  rw [← realDτ_apply_linearIsometryEquiv, MonoidHom.comp_apply,
    LoewnerHilbert.loewnerAffineIsometryHom_apply,
    LoewnerHilbert.loewnerAffineIsometry_linearIsometryEquiv,
    realDτ_apply_linearIsometryEquiv, LoewnerHilbert.loewnerLinearIsometryHom_apply]

section BarJointFramework

variable {V W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Directional-derivative linear functional $D(\|\cdot\|)_x : W \to_L \mathbb{R}$ of the norm at
$x \in W$. -/
def normEdgeFunctional (x : W) : W →L[ℝ] ℝ := fderiv ℝ norm x
theorem normEdgeFunctional_def (x : W) : normEdgeFunctional x = fderiv ℝ norm x := rfl
@[simp, grind =]
theorem normEdgeFunctional_neg (x : W) : normEdgeFunctional (-x) = -normEdgeFunctional x := by
  simpa [normEdgeFunctional] using fderiv_norm_smul_neg (x := x) (by norm_num : (-1 : ℝ) < 0)

/-- Directional-derivative limit formula for a norm differentiable at $x$:
$\lim_{t \to 0} t^{-1} (\|x + t u\| - \|x\|) = D(\|\cdot\|)_x(u)$. -/
theorem tendsto_slope_norm_eq_normEdgeFunctional {x : W} (hx : DifferentiableAt ℝ norm x) (u : W) :
    Tendsto (fun t : ℝ ↦ t⁻¹ * (‖x + t • u‖ - ‖x‖)) (𝓝[≠] (0 : ℝ))
      (𝓝 (normEdgeFunctional x u)) := by
  have hlin : HasDerivAt (fun t : ℝ ↦ x + t • u) u 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x
  have hf : HasFDerivAt norm (normEdgeFunctional x) (x + (0 : ℝ) • u) := by
    rw [normEdgeFunctional_def]; simpa using hx.hasFDerivAt
  simpa [slope, sub_zero, vsub_eq_sub, smul_eq_mul, zero_add, zero_smul, add_zero] using
    (hf.comp_hasDerivAt 0 hlin).tendsto_slope_zero

/-- An infinitesimal flex of a bar-and-joint placement $p : V \to W$ on a graph $G$ is a
velocity field $u : V \to W$ annihilated by every directional-derivative edge functional
$\varphi_{v,w} = D(\|\cdot\|)_{p_v - p_w}$. -/
def IsBarJointInfinitesimalFlex (G : SimpleGraph V) (p : V → W) (u : V → W) : Prop :=
  ∀ ⦃v w : V⦄, G.Adj v w → normEdgeFunctional (p v - p w) (u v - u w) = 0

theorem isBarJointInfinitesimalFlex_def (G : SimpleGraph V) (p : V → W) (u : V → W) :
    IsBarJointInfinitesimalFlex G p u =
      ∀ ⦃v w : V⦄, G.Adj v w → normEdgeFunctional (p v - p w) (u v - u w) = 0 := rfl
@[grind =] theorem isBarJointInfinitesimalFlex_iff (G : SimpleGraph V) (p : V → W) (u : V → W) :
    IsBarJointInfinitesimalFlex G p u ↔
      ∀ ⦃v w : V⦄, G.Adj v w → normEdgeFunctional (p v - p w) (u v - u w) = 0 := Iff.rfl

/-- Edge-length-preserving smooth motions produce infinitesimal flexes: if
$\alpha_v : \mathbb{R} \to W$ are differentiable at $0$ with $\alpha_v(0) = p_v$ and constant
edge norms $\|\alpha_v(t) - \alpha_w(t)\| = \|p_v - p_w\|$ on $[-1, 1]$, then the velocity
field $v \mapsto \alpha_v'(0)$ satisfies the bar-and-joint flex condition. -/
theorem isBarJointInfinitesimalFlex_deriv_of_const_norm (G : SimpleGraph V) (p : V → W)
    (hp_diff : ∀ ⦃v w : V⦄, G.Adj v w → DifferentiableAt ℝ norm (p v - p w))
    (α : V → ℝ → W) (hα_diff : ∀ v : V, DifferentiableAt ℝ (α v) 0)
    (hα_zero : ∀ v : V, α v 0 = p v)
    (hα_len : ∀ ⦃v w : V⦄, G.Adj v w → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖α v t - α w t‖ = ‖p v - p w‖) :
    IsBarJointInfinitesimalFlex G p (fun v ↦ deriv (α v) 0) := by
  intro v w h
  have hdiff_sub := (hα_diff v).hasDerivAt.sub (hα_diff w).hasDerivAt
  have hfderiv : HasFDerivAt norm (normEdgeFunctional (p v - p w)) (α v 0 - α w 0) := by
    rw [hα_zero v, hα_zero w, normEdgeFunctional_def]; exact (hp_diff h).hasFDerivAt
  have hev : (fun t ↦ ‖α v t - α w t‖) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ ‖p v - p w‖ :=
    Filter.eventually_of_mem (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
      fun t ht ↦ hα_len h t ht
  exact (hfderiv.comp_hasDerivAt 0 hdiff_sub).unique
    ((hasDerivAt_const (0 : ℝ) ‖p v - p w‖).congr_of_eventuallyEq hev)

section BarJointOnLoewner

variable [FiniteDimensional ℝ W]

/-- Edge functional of a bar-and-joint framework pulled back to the Löwner Hilbert space
$X_{\mathcal{E}}$. -/
def barJointFunctional (p : V → W) (v w : V) : LoewnerHilbert W →L[ℝ] ℝ :=
  (normEdgeFunctional (p v - p w)).comp (LoewnerHilbert.loewnerEquiv W).toContinuousLinearMap

theorem barJointFunctional_def (p : V → W) (v w : V) :
    barJointFunctional p v w = (normEdgeFunctional (p v - p w)).comp
      (LoewnerHilbert.loewnerEquiv W).toContinuousLinearMap := rfl
@[simp, grind =] theorem barJointFunctional_apply (p : V → W) (v w : V) (x : LoewnerHilbert W) :
    barJointFunctional p v w x = normEdgeFunctional (p v - p w) x.ofLoewner := by
  simp [barJointFunctional_def]

/-- Bar-and-joint framework $(G, \varphi)$ in the normed space $(W, \|\cdot\|)$, realized as a
real framework for the Löwner Hilbert space $X_{\mathcal{E}}$ and $\mathbb{R}$. -/
def barJointFramework (G : SimpleGraph V) (p : V → W) : RealFramework G (LoewnerHilbert W) ℝ where
  φ {v w} _ := barJointFunctional p v w
  skew {v w} _ := by
    ext x; rw [barJointFunctional_apply, neg_apply, barJointFunctional_apply,
      show p w - p v = -(p v - p w) by abel, normEdgeFunctional_neg, neg_apply]

@[simp, grind =] theorem barJointFramework_φ (G : SimpleGraph V) (p : V → W) {v w : V}
    (h : G.Adj v w) : (barJointFramework G p).φ h = barJointFunctional p v w := rfl
@[simp, grind =] theorem isRealInfinitesimalFlex_barJointFramework_iff (G : SimpleGraph V)
    (p : V → W) (u : V → LoewnerHilbert W) :
    IsRealInfinitesimalFlex (barJointFramework G p) u ↔
      IsBarJointInfinitesimalFlex G p (fun v ↦ (u v).ofLoewner) := by
  simp [isRealInfinitesimalFlex_iff, isBarJointInfinitesimalFlex_iff]

theorem isRealInfinitesimalFlex_barJointFramework_deriv_of_const_norm (G : SimpleGraph V)
    (p : V → W) (hp_diff : ∀ ⦃v w : V⦄, G.Adj v w → DifferentiableAt ℝ norm (p v - p w))
    (α : V → ℝ → W) (hα_diff : ∀ v : V, DifferentiableAt ℝ (α v) 0)
    (hα_zero : ∀ v : V, α v 0 = p v)
    (hα_len : ∀ ⦃v w : V⦄, G.Adj v w → ∀ t ∈ Set.Icc (-1 : ℝ) 1,
      ‖α v t - α w t‖ = ‖p v - p w‖) :
    IsRealInfinitesimalFlex (barJointFramework G p)
      (fun v ↦ LoewnerHilbert.toLoewner W (deriv (α v) 0)) := by
  rw [isRealInfinitesimalFlex_barJointFramework_iff]
  simpa using isBarJointInfinitesimalFlex_deriv_of_const_norm G p hp_diff α hα_diff hα_zero hα_len

end BarJointOnLoewner

section EuclideanBarJoint

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem differentiableAt_norm_of_ne_zero {x : E} (hx : x ≠ 0) :
    DifferentiableAt ℝ (norm : E → ℝ) x :=
  (differentiableAt_id : DifferentiableAt ℝ (id : E → E) x).norm ℝ hx

/-- In a real inner product space, $\|x\| \cdot D(\|\cdot\|)_x(u) = \langle x, u \rangle$ for
every $x, u \in E$. -/
theorem norm_mul_normEdgeFunctional_eq_inner (x u : E) :
    ‖x‖ * normEdgeFunctional x u = ⟪x, u⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  have hdiff : HasFDerivAt (norm : E → ℝ) (normEdgeFunctional x) x := by
    rw [normEdgeFunctional_def]; exact (differentiableAt_norm_of_ne_zero hx).hasFDerivAt
  have hsq₁ : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 * ‖x‖) • normEdgeFunctional x) x := by
    convert hdiff.pow 2 using 1; ext y; simp only [smul_apply, smul_eq_mul]; ring
  have hsq₂ : HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℕ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have heq := congrArg (fun L : E →L[ℝ] ℝ ↦ L u) (hsq₁.unique hsq₂)
  simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat] at heq
  change 2 * ‖x‖ * normEdgeFunctional x u = 2 * ⟪x, u⟫_ℝ at heq; linarith

/-- Euclidean inner-product edge functional $u \mapsto \langle x, u \rangle$ on a real inner
product space. -/
def euclideanEdgeFunctional (x : E) : E →L[ℝ] ℝ := innerSL ℝ x
theorem euclideanEdgeFunctional_def (x : E) : euclideanEdgeFunctional x = innerSL ℝ x := rfl
@[simp, grind =] theorem euclideanEdgeFunctional_apply (x u : E) :
    euclideanEdgeFunctional x u = ⟪x, u⟫_ℝ := rfl

/-- Euclidean bar-and-joint framework using the inner-product edge functionals
$\varphi_{v,w}(u) = \langle p_v - p_w, u \rangle$. -/
def euclideanBarJointFramework (G : SimpleGraph V) (p : V → E) : RealFramework G E ℝ where
  φ {v w} _ := euclideanEdgeFunctional (p v - p w)
  skew {v w} _ := by
    ext u; change ⟪p w - p v, u⟫_ℝ = -⟪p v - p w, u⟫_ℝ
    rw [show p w - p v = -(p v - p w) by abel, inner_neg_left]

@[simp, grind =] theorem euclideanBarJointFramework_φ (G : SimpleGraph V) (p : V → E) {v w : V}
    (h : G.Adj v w) : (euclideanBarJointFramework G p).φ h = euclideanEdgeFunctional (p v - p w) :=
  rfl

/-- Equivalence of the infinitesimal flex spaces defined by the directional-derivative
functionals and by the inner-product functionals in Euclidean space. -/
theorem isRealInfinitesimalFlex_euclideanBarJointFramework_iff (G : SimpleGraph V) (p : V → E)
    (hp_ne : ∀ ⦃v w : V⦄, G.Adj v w → p v ≠ p w) (u : V → E) :
    IsRealInfinitesimalFlex (euclideanBarJointFramework G p) u ↔
      IsBarJointInfinitesimalFlex G p u := by
  refine ⟨fun hu v w h ↦ ?_, fun hu v w h ↦ ?_⟩
  · have hnorm : ‖p v - p w‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp_ne h))
    have hmul : ‖p v - p w‖ * normEdgeFunctional (p v - p w) (u v - u w) = 0 := by
      rw [norm_mul_normEdgeFunctional_eq_inner]; exact hu h
    exact (mul_eq_zero.mp hmul).resolve_left hnorm
  · change ⟪p v - p w, u v - u w⟫_ℝ = 0
    rw [← norm_mul_normEdgeFunctional_eq_inner, hu h, mul_zero]

theorem isRealInfinitesimalFlex_euclidean_iff_barJoint [FiniteDimensional ℝ E]
    (G : SimpleGraph V) (p : V → E) (hp_ne : ∀ ⦃v w : V⦄, G.Adj v w → p v ≠ p w) (u : V → E) :
    IsRealInfinitesimalFlex (euclideanBarJointFramework G p) u ↔
      IsRealInfinitesimalFlex (barJointFramework G p)
        (fun v ↦ LoewnerHilbert.toLoewner E (u v)) := by
  rw [isRealInfinitesimalFlex_euclideanBarJointFramework_iff G p hp_ne u,
    isRealInfinitesimalFlex_barJointFramework_iff]; simp

end EuclideanBarJoint

end BarJointFramework

end BarJointAndRealPointGroup

/-! ### $\Gamma$-symmetric frameworks and equivariant bar-and-joint frameworks -/

section SymmetricFrameworks

/-- A $\Gamma$-symmetric framework $\mathcal{G} = (G, \varphi, \theta, \tau)$ consists of a
real framework $(G, \varphi)$, group homomorphisms $\theta : \Gamma \to \mathrm{Aut}(G)$ and
$\tau : \Gamma \to \mathrm{Isom}(X)$ acting freely on vertices and edges via $\theta$, and
satisfying the equivariance condition $\varphi_{\gamma v, \gamma w} = \varphi_{v,w} \circ
d\tau(-\gamma)$. -/
structure SymmetricFramework (Γ : Type*) [AddCommGroup Γ] {V : Type*} (G : SimpleGraph V)
    (X Y : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] where
  /-- Underlying real framework $(G, \varphi)$. -/
  base : RealFramework G X Y
  /-- Symmetry group action $\theta : \Gamma \to \mathrm{Aut}(G)$. -/
  θ : Multiplicative Γ →* (G ≃g G)
  /-- Spatial affine-isometric representation $\tau : \Gamma \to \mathrm{Isom}(X)$. -/
  τ : Multiplicative Γ →* (X ≃ᵃⁱ[ℝ] X)
  /-- Free action of $\theta$ on vertices of $G$. -/
  free_vert : ∀ γ : Γ, γ ≠ 0 → ∀ v : V, θ (Multiplicative.ofAdd γ) v ≠ v
  /-- Free action of $\theta$ on edges of $G$. -/
  free_edge : ∀ γ : Γ, γ ≠ 0 → ∀ {v w : V}, G.Adj v w →
    s(θ (Multiplicative.ofAdd γ) v, θ (Multiplicative.ofAdd γ) w) ≠ s(v, w)
  /-- Symmetry equivariance $\varphi_{\gamma v, \gamma w} = \varphi_{v,w} \circ d\tau(-\gamma)$. -/
  equivariant : ∀ (γ : Γ) {v w : V} (h : G.Adj v w),
    base.φ ((θ (Multiplicative.ofAdd γ)).map_adj_iff.mpr h) =
      (base.φ h).comp
        (realDτ τ (Multiplicative.ofAdd (-γ))).toContinuousLinearEquiv.toContinuousLinearMap

namespace SymmetricFramework

/-- The space of infinitesimal flexes of a $\Gamma$-symmetric framework is invariant under the
induced $\Gamma$-action $u \mapsto d\tau(\gamma) \circ u \circ \theta(-\gamma)$. -/
theorem action_isRealInfinitesimalFlex {Γ : Type*} [AddCommGroup Γ] {V : Type*}
    {G : SimpleGraph V} {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    (F : SymmetricFramework Γ G X Y) (γ : Γ) {u : V → X}
    (hu : IsRealInfinitesimalFlex F.base u) :
    IsRealInfinitesimalFlex F.base
      (fun v ↦ realDτ F.τ (Multiplicative.ofAdd γ) (u (F.θ (Multiplicative.ofAdd (-γ)) v))) := by
  intro v w h
  let v' := F.θ (Multiplicative.ofAdd (-γ)) v; let w' := F.θ (Multiplicative.ofAdd (-γ)) w
  have h' : G.Adj v' w' := (F.θ (Multiplicative.ofAdd (-γ))).map_adj_iff.mpr h
  have hv : F.θ (Multiplicative.ofAdd γ) v' = v := by
    change (F.θ (Multiplicative.ofAdd γ) * F.θ (Multiplicative.ofAdd (-γ))) v = v
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]; rfl
  have hw : F.θ (Multiplicative.ofAdd γ) w' = w := by
    change (F.θ (Multiplicative.ofAdd γ) * F.θ (Multiplicative.ofAdd (-γ))) w = w
    rw [← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one]; rfl
  have hcast : ∀ {a b c d : V} (_ : a = c) (_ : b = d) (h1 : G.Adj a b) (h2 : G.Adj c d),
      F.base.φ h1 = F.base.φ h2 := by rintro a b _ _ rfl rfl h1 h2; rfl
  have heq' : F.base.φ h = (F.base.φ h').comp
      (realDτ F.τ (Multiplicative.ofAdd (-γ))).toContinuousLinearEquiv.toContinuousLinearMap := by
    rw [← hcast hv hw _ h]; exact F.equivariant γ h'
  rw [← map_sub, heq', ContinuousLinearMap.comp_apply]
  have hinv : (realDτ F.τ (Multiplicative.ofAdd (-γ)))
      (realDτ F.τ (Multiplicative.ofAdd γ) (u v' - u w')) = u v' - u w' := by
    change (realDτ F.τ (Multiplicative.ofAdd (-γ)) *
      realDτ F.τ (Multiplicative.ofAdd γ)) (u v' - u w') = u v' - u w'
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]; rfl
  change F.base.φ h' ((realDτ F.τ (Multiplicative.ofAdd (-γ)))
    (realDτ F.τ (Multiplicative.ofAdd γ) (u v' - u w'))) = 0
  rw [hinv]; exact hu h'

end SymmetricFramework

section EquivariantBarJoint

variable {Γ V W : Type*} [AddCommGroup Γ] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Given equivariance $p_{\gamma v} = \tau(\gamma) p_v$ for an isometric action
$\tau : \Gamma \to \mathrm{Isom}(W)$, edge differences transform by the linear part $d\tau$:
$p_{\gamma v} - p_{\gamma w} = d\tau(\gamma)(p_v - p_w)$. -/
theorem placement_sub_eq_realDτ {G : SimpleGraph V} (p : V → W)
    (θ : Multiplicative Γ →* (G ≃g G)) (τ : Multiplicative Γ →* (W ≃ᵃⁱ[ℝ] W))
    (h_equiv : ∀ (v : V) (γ : Γ), p (θ (Multiplicative.ofAdd γ) v) =
      τ (Multiplicative.ofAdd γ) (p v)) (γ : Γ) (v w : V) :
    p (θ (Multiplicative.ofAdd γ) v) - p (θ (Multiplicative.ofAdd γ) w) =
      realDτ τ (Multiplicative.ofAdd γ) (p v - p w) := by
  have h1 := affineIsometryEquiv_apply_eq_real (τ (Multiplicative.ofAdd γ)) (p v)
  have h2 := affineIsometryEquiv_apply_eq_real (τ (Multiplicative.ofAdd γ)) (p w)
  rw [h_equiv v γ, h_equiv w γ, h1, h2]
  simp only [realLinearPartHom_apply, realDτ_apply_linearIsometryEquiv, map_sub]; abel

/-- Differentiability of the norm along edge vectors is preserved under an isometric
equivariant group action. -/
theorem differentiableAt_norm_of_isometric_equivariant {G : SimpleGraph V} (p : V → W)
    (θ : Multiplicative Γ →* (G ≃g G)) (τ : Multiplicative Γ →* (W ≃ᵃⁱ[ℝ] W))
    (h_equiv : ∀ (v : V) (γ : Γ), p (θ (Multiplicative.ofAdd γ) v) =
      τ (Multiplicative.ofAdd γ) (p v))
    {v w : V} (hdiff : DifferentiableAt ℝ norm (p v - p w)) (γ : Γ) :
    DifferentiableAt ℝ norm
      (p (θ (Multiplicative.ofAdd γ) v) - p (θ (Multiplicative.ofAdd γ) w)) := by
  let L : W ≃ₗᵢ[ℝ] W := realDτ τ (Multiplicative.ofAdd (-γ))
  have hpt : L (p (θ (Multiplicative.ofAdd γ) v) - p (θ (Multiplicative.ofAdd γ) w)) =
      p v - p w := by
    rw [placement_sub_eq_realDτ p θ τ h_equiv γ v w]
    change (realDτ τ (Multiplicative.ofAdd (-γ)) * realDτ τ (Multiplicative.ofAdd γ))
      (p v - p w) = p v - p w
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]; rfl
  have hcomp : DifferentiableAt ℝ (norm ∘ L)
      (p (θ (Multiplicative.ofAdd γ) v) - p (θ (Multiplicative.ofAdd γ) w)) :=
    DifferentiableAt.comp _ (hpt ▸ hdiff) L.toContinuousLinearEquiv.differentiableAt
  rwa [show (norm ∘ L) = (norm : W → ℝ) from funext fun x ↦ L.norm_map x] at hcomp

/-- Directional-derivative edge functionals satisfy the equivariance identity
$\varphi_{\gamma v, \gamma w} = \varphi_{v,w} \circ d\tau(-\gamma)$. -/
theorem normEdgeFunctional_isometric_equivariant {G : SimpleGraph V} (p : V → W)
    (θ : Multiplicative Γ →* (G ≃g G)) (τ : Multiplicative Γ →* (W ≃ᵃⁱ[ℝ] W))
    (h_equiv : ∀ (v : V) (γ : Γ), p (θ (Multiplicative.ofAdd γ) v) =
      τ (Multiplicative.ofAdd γ) (p v))
    {v w : V} (hdiff : DifferentiableAt ℝ norm (p v - p w)) (γ : Γ) :
    normEdgeFunctional (p (θ (Multiplicative.ofAdd γ) v) - p (θ (Multiplicative.ofAdd γ) w)) =
      (normEdgeFunctional (p v - p w)).comp
        (realDτ τ (Multiplicative.ofAdd (-γ))).toContinuousLinearEquiv.toContinuousLinearMap := by
  let L : W ≃ₗᵢ[ℝ] W := realDτ τ (Multiplicative.ofAdd (-γ))
  let y := p (θ (Multiplicative.ofAdd γ) v) - p (θ (Multiplicative.ofAdd γ) w)
  have hLy : L y = p v - p w := by
    dsimp only [y]; rw [placement_sub_eq_realDτ p θ τ h_equiv γ v w]
    change (realDτ τ (Multiplicative.ofAdd (-γ)) * realDτ τ (Multiplicative.ofAdd γ))
      (p v - p w) = p v - p w
    rw [← map_mul, ← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one]; rfl
  have h1 : HasFDerivAt norm (normEdgeFunctional (p v - p w)) (L y) := by
    rw [hLy, normEdgeFunctional_def]; exact hdiff.hasFDerivAt
  have h2 := h1.comp y L.toContinuousLinearEquiv.hasFDerivAt
  change HasFDerivAt (fun z : W ↦ ‖L z‖)
    ((normEdgeFunctional (p v - p w)).comp L.toContinuousLinearEquiv.toContinuousLinearMap) y at h2
  rw [show (fun z : W ↦ ‖L z‖) = (norm : W → ℝ) from funext fun z ↦ L.norm_map z] at h2
  exact h2.fderiv

/-- Equivariant bar-and-joint framework as a $\Gamma$-symmetric framework on the Löwner
Hilbert space $X_{\mathcal{E}}$, using the embedding
$\mathrm{Isom}(W, \|\cdot\|) \hookrightarrow \mathrm{Isom}(X_{\mathcal{E}})$. -/
def barJointSymmetricFramework [FiniteDimensional ℝ W] (G : SimpleGraph V) (p : V → W)
    (hp_diff : ∀ ⦃v w : V⦄, G.Adj v w → DifferentiableAt ℝ norm (p v - p w))
    (θ : Multiplicative Γ →* (G ≃g G)) (τ : Multiplicative Γ →* (W ≃ᵃⁱ[ℝ] W))
    (h_free_vert : ∀ γ : Γ, γ ≠ 0 → ∀ v : V, θ (Multiplicative.ofAdd γ) v ≠ v)
    (h_free_edge : ∀ γ : Γ, γ ≠ 0 → ∀ {v w : V}, G.Adj v w →
      s(θ (Multiplicative.ofAdd γ) v, θ (Multiplicative.ofAdd γ) w) ≠ s(v, w))
    (h_equiv : ∀ (v : V) (γ : Γ), p (θ (Multiplicative.ofAdd γ) v) =
      τ (Multiplicative.ofAdd γ) (p v)) :
    SymmetricFramework Γ G (LoewnerHilbert W) ℝ where
  base := barJointFramework G p
  θ := θ; τ := LoewnerHilbert.loewnerAffineIsometryHom.comp τ
  free_vert := h_free_vert; free_edge := h_free_edge
  equivariant γ {v w} h := by
    ext x
    have hx := DFunLike.congr_fun
      (normEdgeFunctional_isometric_equivariant p θ τ h_equiv (hp_diff h) γ) x.ofLoewner
    have hinv : ((realDτ (LoewnerHilbert.loewnerAffineIsometryHom.comp τ)
        (Multiplicative.ofAdd (-γ))) x).ofLoewner =
        (realDτ τ (Multiplicative.ofAdd (-γ))) x.ofLoewner := by
      rw [realDτ_loewnerAffineIsometryHom]; simp
    simp only [barJointFramework_φ, barJointFunctional_apply, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    rw [hinv]; exact hx

/-- Equivariant Euclidean bar-and-joint framework as a $\Gamma$-symmetric framework directly on
a real inner product space $E$ with the inner-product edge functionals. -/
def euclideanBarJointSymmetricFramework {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (G : SimpleGraph V) (p : V → E)
    (θ : Multiplicative Γ →* (G ≃g G)) (τ : Multiplicative Γ →* (E ≃ᵃⁱ[ℝ] E))
    (h_free_vert : ∀ γ : Γ, γ ≠ 0 → ∀ v : V, θ (Multiplicative.ofAdd γ) v ≠ v)
    (h_free_edge : ∀ γ : Γ, γ ≠ 0 → ∀ {v w : V}, G.Adj v w →
      s(θ (Multiplicative.ofAdd γ) v, θ (Multiplicative.ofAdd γ) w) ≠ s(v, w))
    (h_equiv : ∀ (v : V) (γ : Γ), p (θ (Multiplicative.ofAdd γ) v) =
      τ (Multiplicative.ofAdd γ) (p v)) :
    SymmetricFramework Γ G E ℝ where
  base := euclideanBarJointFramework G p
  θ := θ; τ := τ; free_vert := h_free_vert; free_edge := h_free_edge
  equivariant γ {v w} h := by
    ext u
    simp only [euclideanBarJointFramework_φ, euclideanEdgeFunctional_apply,
      ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_coe, ContinuousLinearEquiv.coe_coe]
    rw [placement_sub_eq_realDτ p θ τ h_equiv γ v w]
    have hinv : realDτ τ (Multiplicative.ofAdd (-γ)) =
        (realDτ τ (Multiplicative.ofAdd γ)).symm := by rw [ofAdd_neg, map_inv]; rfl
    rw [hinv]
    exact (realDτ τ (Multiplicative.ofAdd γ)).inner_map_eq_flip (p v - p w) u

end EquivariantBarJoint

end SymmetricFrameworks

/-! ### Non-vacuity and negative witnesses -/

section Witnesses

/-- Infinite chain graph on $\mathbb{Z}$ with nearest-neighbor edges $\{n, n \pm 1\}$. -/
def periodicLineGraph : SimpleGraph ℤ where
  Adj m n := Int.natAbs (m - n) = 1
  symm := ⟨fun m n h ↦ by rwa [show n - m = -(m - n) by ring, Int.natAbs_neg]⟩
  loopless := ⟨fun m h ↦ by simp at h⟩

/-- Planar embedding of the $\mathbb{Z}$-chain along the horizontal axis in $\mathbb{R}^2$. -/
def periodicLinePlacement (n : ℤ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((n : ℝ)), 0]

theorem periodicLinePlacement_ne {m n : ℤ} (h : periodicLineGraph.Adj m n) :
    periodicLinePlacement m ≠ periodicLinePlacement n := by
  intro heq
  have h0 : (m : ℝ) = (n : ℝ) := by
    simpa [periodicLinePlacement] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) heq
  exact periodicLineGraph.loopless.irrefl n ((Int.cast_injective h0) ▸ h)

/-- Translation automorphism action $\mathbb{Z} \to \mathrm{Aut}(G)$ on the infinite chain. -/
def periodicLineTheta : Multiplicative ℤ →* (periodicLineGraph ≃g periodicLineGraph) where
  toFun k :=
    { toFun := fun n ↦ n + k.toAdd, invFun := fun n ↦ n - k.toAdd
      left_inv := fun n ↦ add_sub_cancel_right n k.toAdd
      right_inv := fun n ↦ sub_add_cancel n k.toAdd
      map_rel_iff' := fun {m n} ↦ by simp [periodicLineGraph] }
  map_one' := by ext n; simp
  map_mul' k₁ k₂ := by ext n; simp [toAdd_mul]; abel

/-- Horizontal translation isometry action $\mathbb{Z} \to \mathrm{Isom}(\mathbb{R}^2)$. -/
def periodicLineTau :
    Multiplicative ℤ →* (EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) where
  toFun k := AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2))
    (periodicLinePlacement k.toAdd)
  map_one' := by ext x i; fin_cases i <;> simp [periodicLinePlacement]
  map_mul' k₁ k₂ := by
    ext x i; fin_cases i <;> simp [periodicLinePlacement, toAdd_mul, vadd_eq_add, add_comm,
      add_left_comm]

theorem periodicLine_free_vert (k : ℤ) (hk : k ≠ 0) (v : ℤ) :
    periodicLineTheta (Multiplicative.ofAdd k) v ≠ v :=
  fun heq ↦ hk (by simpa [periodicLineTheta] using heq)

theorem periodicLine_free_edge (k : ℤ) (hk : k ≠ 0) {m n : ℤ}
    (_ : periodicLineGraph.Adj m n) :
    s(periodicLineTheta (Multiplicative.ofAdd k) m,
      periodicLineTheta (Multiplicative.ofAdd k) n) ≠ s(m, n) := by
  intro hadj
  rcases Sym2.eq_iff.mp hadj with ⟨hm, _⟩ | ⟨hm, hn⟩
  · exact hk (by simpa [periodicLineTheta] using hm)
  · have h1 : m + k = n := by simpa [periodicLineTheta] using hm
    have h2 : n + k = m := by simpa [periodicLineTheta] using hn
    omega

theorem periodicLine_equiv (v k : ℤ) :
    periodicLinePlacement (periodicLineTheta (Multiplicative.ofAdd k) v) =
      periodicLineTau (Multiplicative.ofAdd k) (periodicLinePlacement v) := by
  ext i; fin_cases i <;> simp [periodicLineTheta, periodicLineTau, periodicLinePlacement,
    vadd_eq_add, add_comm]

/-- Concrete $\mathbb{Z}$-periodic planar bar-and-joint symmetric framework witness on the
Löwner Hilbert space $X_{\mathcal{E}}$. -/
def periodicLineSymmetricFramework :
    SymmetricFramework ℤ periodicLineGraph (LoewnerHilbert (EuclideanSpace ℝ (Fin 2))) ℝ :=
  barJointSymmetricFramework periodicLineGraph periodicLinePlacement
    (fun {_ _} h ↦ differentiableAt_norm_of_ne_zero
      (sub_ne_zero.mpr (periodicLinePlacement_ne h)))
    periodicLineTheta periodicLineTau periodicLine_free_vert periodicLine_free_edge
    periodicLine_equiv

/-- Concrete $\mathbb{Z}$-periodic planar bar-and-joint symmetric framework witness in the
Euclidean formulation. -/
def periodicLineEuclideanSymmetricFramework :
    SymmetricFramework ℤ periodicLineGraph (EuclideanSpace ℝ (Fin 2)) ℝ :=
  euclideanBarJointSymmetricFramework periodicLineGraph periodicLinePlacement
    periodicLineTheta periodicLineTau periodicLine_free_vert periodicLine_free_edge
    periodicLine_equiv

/-- Positive flex witness: every constant translation velocity field is an infinitesimal flex of
`periodicLineSymmetricFramework`. -/
theorem isRealInfinitesimalFlex_periodicLine_const
    (a : LoewnerHilbert (EuclideanSpace ℝ (Fin 2))) :
    IsRealInfinitesimalFlex periodicLineSymmetricFramework.base (fun _ ↦ a) := by
  intro m n _; simp [periodicLineSymmetricFramework]

/-- Negative flex witness: linear stretching $u(n) = (n, 0)$ along the chain axis violates the
bar-length constraint and is not an infinitesimal flex. -/
theorem not_isRealInfinitesimalFlex_periodicLine_stretch :
    ¬ IsRealInfinitesimalFlex periodicLineEuclideanSymmetricFramework.base
      periodicLinePlacement := by
  intro hflex
  have h01 : periodicLineGraph.Adj 0 1 := by simp [periodicLineGraph]
  have hzero := hflex h01
  change ⟪periodicLinePlacement 0 - periodicLinePlacement 1,
    periodicLinePlacement 0 - periodicLinePlacement 1⟫_ℝ = 0 at hzero
  rw [real_inner_self_eq_norm_sq] at hzero
  have hpos : 0 < ‖periodicLinePlacement 0 - periodicLinePlacement 1‖ ^ 2 :=
    sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (periodicLinePlacement_ne h01)))
  linarith

end Witnesses

end Papers.arxiv_2503_22457
