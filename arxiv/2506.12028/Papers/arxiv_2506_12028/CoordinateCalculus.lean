module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rebecca Maria Kuntz, Heinrich von Campe,
   Björn Malte Schäfer, "Rényi-Induced Information Geometry and Hartigan's Prior Family",
   arXiv:2506.12028v1, https://arxiv.org/abs/2506.12028v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Geometry.AffineDifferentialGeometry.ConjugateConnection
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.NondegenerateMetric

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Dual Parallel Transport and Coordinate Matrix Calculus

This module formalizes the smooth-manifold dual connection preliminaries and coordinate calculus
foundations for `arXiv:2506.12028v1` under standard Lean axioms, proving tensoriality of
connection differences on scaled vector fields, preservation of `g(X, Y)` along curves under dual
and metric-compatible parallel transport, coordinate partial-derivative rules on
`EuclideanSpace ℝ (Fin n)`, and Jacobi's determinant and log-determinant derivative formulas.

## Main declarations

- `Papers.arxiv_2506_12028.difference_smul_section_cancel`,
  `Papers.arxiv_2506_12028.difference_smul_smul`: cancellation of scalar derivatives when
  subtracting two connections on `TM`, and $C^\infty(M)$-bilinearity of `cov.difference cov'`.
- `Papers.arxiv_2506_12028.hasDerivWithinAt_dual_parallel_transport`,
  `Papers.arxiv_2506_12028.hasDerivAt_dual_parallel_transport`,
  `Papers.arxiv_2506_12028.deriv_dual_parallel_transport_eq_zero`,
  `Papers.arxiv_2506_12028.dual_parallel_transport_const`,
  `Papers.arxiv_2506_12028.metricCompatible_parallel_transport_const`: inner-product preservation
  along differentiable curves on preconnected parameter sets under dual and metric-compatible
  parallel transport.
- `Papers.arxiv_2506_12028.coordVec`, `Papers.arxiv_2506_12028.coordPartial`,
  `Papers.arxiv_2506_12028.coordPartial_comm`: standard coordinate basis and partial-derivative
  calculus on `EuclideanSpace ℝ (Fin n)`.
- `Papers.arxiv_2506_12028.coordPartial_log_det_eq_trace`,
  `Papers.arxiv_2506_12028.coordPartial_log_sqrt_det`,
  `Papers.arxiv_2506_12028.contDiffOn_matrix_inv_entry`,
  `Papers.arxiv_2506_12028.coordPartial_inv_entry`: Jacobi log-determinant and inverse-matrix
  derivative identities.

## Source correspondence

- `renyi_volume_forms.tex`:
  - `\label{sec: dual connections}`,
    `\label{eq: dual metric compatibility}`: `difference_smul_section_cancel`,
    `difference_smul_smul`, `hasDerivWithinAt_dual_parallel_transport`,
    `deriv_dual_parallel_transport_eq_zero`, `dual_parallel_transport_const`,
    `metricCompatible_parallel_transport_const`.
  - `\label{eq: diffgeo LC divergence with metric tensor}`,
    `\label{sect: Derivation of the Rényi Volume Forms}`: `coordPartial_log_det_eq_trace`,
    `coordPartial_log_sqrt_det`, `coordPartial_inv_entry`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle CovariantDerivative Filter Function Set TopologicalSpace VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2506_12028

/-! ### Smooth-manifold connections and dual parallel transport along curves -/

section SmoothManifoldConnections

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Subtracting two covariant derivatives on a scaled vector field `f • Y` cancels the directional
derivative `df(v) • Y(x)`, leaving `f(x) • (∇_v Y - ∇'_v Y)`. -/
theorem difference_smul_section_cancel [FiniteDimensional ℝ E]
    (cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} {Y : Π x : M, TangentSpace I x} {x : M}
    (hf : MDiffAt f x) (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cov (f • Y) x v - cov' (f • Y) x v =
      f x • (cov Y x v - cov' Y x v) ∧
      cov (f • Y) x v - cov' (f • Y) x v =
        (cov.difference cov') x (f x • Y x) v := by
  have h1 := cov.covariantDerivative_smul_section_apply hf hY v
  have h2 := cov'.covariantDerivative_smul_section_apply hf hY v
  have hdiff := cov.difference_apply cov' (hf.smul_section hY)
  refine ⟨by rw [h1, h2]; module, ?_⟩
  simpa only [Pi.smul_apply', sub_apply] using (DFunLike.congr_fun hdiff v).symm

/-- Tensoriality ($C^\infty(M)$-bilinearity) of the difference of two connections on `TM`:
`(cov.difference cov') x (f x • Y x) (h x • v) = (f x * h x) • (cov.difference cov') x (Y x) v`. -/
theorem difference_smul_smul [FiniteDimensional ℝ E]
    (cov cov' : CovariantDerivative I E (fun x : M ↦ TangentSpace I x))
    (f h : M → ℝ) (Y : Π x : M, TangentSpace I x) (x : M) (v : TangentSpace I x) :
    (cov.difference cov') x (f x • Y x) (h x • v) =
      (f x * h x) • (cov.difference cov') x (Y x) v := by
  simp only [map_smul, smul_apply, smul_smul]
  rw [mul_comm]

/-- **Dual parallel-transport derivative rule within a parameter set**: along a curve `γ : ℝ → M`
differentiable within `S` at `t`, if `cov` and `covDual` are `g`-conjugate and the ambient vector
fields `X, Y` satisfy `∇_{γ'(t)} X = 0` and `∇*_{γ'(t)} Y = 0` within `S`, then
`t ↦ g(X(γ t), Y(γ t))` has within-`S` derivative `0` at `t`. -/
theorem hasDerivWithinAt_dual_parallel_transport
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hconj : g.AreConjugateConnections cov covDual)
    {γ : ℝ → M} {S : Set ℝ} {t : ℝ}
    {X Y : Π x : M, TangentSpace I x}
    (hγ : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I γ S t)
    (hX : MDiffAt (T% X) (γ t)) (hY : MDiffAt (T% Y) (γ t))
    (hparX : cov X (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ S t (1 : ℝ)) = 0)
    (hparY : covDual Y (γ t) (mfderivWithin 𝓘(ℝ, ℝ) I γ S t (1 : ℝ)) = 0) :
    HasDerivWithinAt (fun r ↦ g (γ r) (X (γ r)) (Y (γ r))) 0 S t := by
  have hf : MDiffAt (fun y ↦ g y (X y) (Y y)) (γ t) := g.mdifferentiableAt_apply hX hY
  have hvel := TauCeti.Manifold.hasMFDerivWithinAt_curveVelocityWithin hγ
  have hchain := TauCeti.Manifold.hasDerivWithinAt_comp_curve hf hvel
  have hconj' := (g.areConjugateConnections_iff cov covDual).mp hconj
  have hval : mvfderiv I (fun y ↦ g y (X y) (Y y)) (γ t)
      (TauCeti.Manifold.curveVelocityWithin I γ S t) = 0 := by
    rw [hconj' hX hY, TauCeti.Manifold.curveVelocityWithin_apply, hparX, hparY, map_zero,
      zero_apply, map_zero, add_zero]
  exact hchain.congr_deriv hval

/-- **Dual parallel-transport derivative rule**: along a curve `γ : ℝ → M` differentiable at `t`,
if `cov` and `covDual` are `g`-conjugate and `cov X (γ t) (γ'(t)) = 0`,
`covDual Y (γ t) (γ'(t)) = 0`, then `HasDerivAt (fun r ↦ g (γ r) (X (γ r)) (Y (γ r))) 0 t`. -/
theorem hasDerivAt_dual_parallel_transport
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hconj : g.AreConjugateConnections cov covDual)
    {γ : ℝ → M} {t : ℝ} {X Y : Π x : M, TangentSpace I x}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hX : MDiffAt (T% X) (γ t)) (hY : MDiffAt (T% Y) (γ t))
    (hparX : cov X (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0)
    (hparY : covDual Y (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) :
    HasDerivAt (fun r ↦ g (γ r) (X (γ r)) (Y (γ r))) 0 t := by
  rw [← hasDerivWithinAt_univ]
  refine hasDerivWithinAt_dual_parallel_transport hconj hγ.mdifferentiableWithinAt hX hY ?_ ?_
  · simpa only [mfderivWithin_univ] using hparX
  · simpa only [mfderivWithin_univ] using hparY

/-- Vanishing of `deriv` of `t ↦ g (γ t) (X (γ t)) (Y (γ t))` under dual parallel transport. -/
theorem deriv_dual_parallel_transport_eq_zero
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hconj : g.AreConjugateConnections cov covDual)
    {γ : ℝ → M} {t : ℝ} {X Y : Π x : M, TangentSpace I x}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hX : MDiffAt (T% X) (γ t)) (hY : MDiffAt (T% Y) (γ t))
    (hparX : cov X (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0)
    (hparY : covDual Y (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) :
    deriv (fun r ↦ g (γ r) (X (γ r)) (Y (γ r))) t = 0 :=
  (hasDerivAt_dual_parallel_transport hconj hγ hX hY hparX hparY).deriv

/-- **Dual parallel-transport inner-product preservation along smooth curves** on a preconnected
parameter set `S : Set ℝ`: if `g.AreConjugateConnections cov covDual` and `X` is `cov`-parallel
while `Y` is `covDual`-parallel along `γ`, then `g (γ t₁) (X (γ t₁)) (Y (γ t₁))` is constant on `S`.
-/
theorem dual_parallel_transport_const
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov covDual : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hconj : g.AreConjugateConnections cov covDual)
    {γ : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S)
    {X Y : Π x : M, TangentSpace I x}
    (hγ : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hX : ∀ t ∈ S, MDiffAt (T% X) (γ t))
    (hY : ∀ t ∈ S, MDiffAt (T% Y) (γ t))
    (hparX : ∀ t ∈ S, cov X (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0)
    (hparY : ∀ t ∈ S, covDual Y (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) :
    ∀ t₁ ∈ S, ∀ t₂ ∈ S, g (γ t₁) (X (γ t₁)) (Y (γ t₁)) = g (γ t₂) (X (γ t₂)) (Y (γ t₂)) := by
  intro t₁ ht₁ t₂ ht₂
  refine IsPreconnected.eq_of_hasDerivWithinAt_zero
    (f := fun r ↦ g (γ r) (X (γ r)) (Y (γ r))) hS (fun t ht ↦ ?_) ht₁ ht₂
  exact (hasDerivAt_dual_parallel_transport hconj (hγ t ht) (hX t ht) (hY t ht)
    (hparX t ht) (hparY t ht)).hasDerivWithinAt

/-- **Metric-compatible parallel-transport inner-product preservation**: specialization of
`dual_parallel_transport_const` to `covDual = cov` when `g.IsMetricCompatible cov`. -/
theorem metricCompatible_parallel_transport_const
    {g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M)}
    {cov : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
    (hcomp : g.IsMetricCompatible cov)
    {γ : ℝ → M} {S : Set ℝ} (hS : IsPreconnected S)
    {X Y : Π x : M, TangentSpace I x}
    (hγ : ∀ t ∈ S, MDifferentiableAt 𝓘(ℝ, ℝ) I γ t)
    (hX : ∀ t ∈ S, MDiffAt (T% X) (γ t))
    (hY : ∀ t ∈ S, MDiffAt (T% Y) (γ t))
    (hparX : ∀ t ∈ S, cov X (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0)
    (hparY : ∀ t ∈ S, cov Y (γ t) (mfderiv 𝓘(ℝ, ℝ) I γ t (1 : ℝ)) = 0) :
    ∀ t₁ ∈ S, ∀ t₂ ∈ S, g (γ t₁) (X (γ t₁)) (Y (γ t₁)) = g (γ t₂) (X (γ t₂)) (Y (γ t₂)) :=
  dual_parallel_transport_const
    ((g.areConjugateConnections_self_iff_isMetricCompatible cov).mpr hcomp)
    hS hγ hX hY hparX hparY

end SmoothManifoldConnections

/-! ### Coordinate Calculus and Jacobi Determinant Identities on `EuclideanSpace ℝ (Fin n)` -/

section CoordinateCalculus

variable {n : ℕ}

/-- Standard coordinate basis vector `e_i = ∂_i` on `EuclideanSpace ℝ (Fin n)`. -/
def coordVec (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  EuclideanSpace.single i 1

/-- Definitional unfolding of `coordVec`. -/
theorem coordVec_def (i : Fin n) :
    coordVec i = EuclideanSpace.single i 1 := by
  rw [coordVec]

/-- Coordinate components of `coordVec i`. -/
@[simp, grind =]
theorem coordVec_ofLp (i j : Fin n) :
    (coordVec i).ofLp j = if j = i then 1 else 0 := by
  simp [coordVec, EuclideanSpace.single, PiLp.single_apply, eq_comm]

/-- Coordinate partial derivative `∂_i f(θ) = Df(θ)(e_i)` on `EuclideanSpace ℝ (Fin n)`. -/
def coordPartial (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  fderiv ℝ f θ (coordVec i)

/-- Definitional unfolding of `coordPartial`. -/
theorem coordPartial_def (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    coordPartial i f θ = fderiv ℝ f θ (coordVec i) := by
  rw [coordPartial]

/-- Coordinate partial derivative of a constant function vanishes. -/
@[simp]
theorem coordPartial_const (i : Fin n) (c : ℝ) (θ : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (fun _ ↦ c) θ = 0 := by
  simp [coordPartial]

/-- Coordinate partial derivative of a coordinate projection `x ↦ x.ofLp j`. -/
@[simp]
theorem coordPartial_proj (i j : Fin n) (θ : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (fun x ↦ x.ofLp j) θ = if j = i then 1 else 0 := by
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) j
  have hf : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) ↦ x.ofLp j) L θ := L.hasFDerivAt
  rw [coordPartial, hf.fderiv]
  exact coordVec_ofLp i j

/-- Coordinate partial derivative commutes with scalar multiplication. -/
@[simp]
theorem coordPartial_smul (i : Fin n) (c : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (fun x ↦ c * f x) θ = c * coordPartial i f θ := by
  change fderiv ℝ (c • f) θ (coordVec i) = c * fderiv ℝ f θ (coordVec i)
  rw [fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]

/-- Coordinate partial derivative commutes with negation. -/
@[simp]
theorem coordPartial_neg (i : Fin n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ : EuclideanSpace ℝ (Fin n)) :
    coordPartial i (fun x ↦ -f x) θ = -coordPartial i f θ := by
  simpa using coordPartial_smul i (-1) f θ

/-- Coordinate partial derivative of a sum of differentiable functions. -/
@[simp]
theorem coordPartial_add (i : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    coordPartial i (fun x ↦ f x + g x) θ = coordPartial i f θ + coordPartial i g θ := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  change fderiv ℝ (f + g) θ (coordVec i) = coordPartial i f θ + coordPartial i g θ
  rw [h, add_apply, ← coordPartial_def, ← coordPartial_def]

/-- Coordinate partial derivative of a difference of differentiable functions. -/
@[simp]
theorem coordPartial_sub (i : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    coordPartial i (fun x ↦ f x - g x) θ = coordPartial i f θ - coordPartial i g θ := by
  have h := (hf.hasFDerivAt.sub hg.hasFDerivAt).fderiv
  change fderiv ℝ (f - g) θ (coordVec i) = coordPartial i f θ - coordPartial i g θ
  rw [h, sub_apply, ← coordPartial_def, ← coordPartial_def]

/-- Coordinate partial derivative of a finite sum of differentiable functions. -/
theorem coordPartial_finset_sum {ι : Type*} (s : Finset ι) (i : Fin n)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) θ) :
    coordPartial i (fun x ↦ ∑ a ∈ s, f a x) θ = ∑ a ∈ s, coordPartial i (f a) θ := by
  have hfn : (fun x ↦ ∑ a ∈ s, f a x) = ∑ a ∈ s, f a := by funext x; simp
  have h := (HasFDerivAt.sum fun a ha ↦ (hf a ha).hasFDerivAt).fderiv
  rw [coordPartial, hfn, h]
  simp [coordPartial]

/-- Leibniz product rule for `coordPartial`. -/
@[simp]
theorem coordPartial_mul (i : Fin n) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hg : DifferentiableAt ℝ g θ) :
    coordPartial i (fun x ↦ f x * g x) θ =
      coordPartial i f θ * g θ + f θ * coordPartial i g θ := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  change fderiv ℝ (f * g) θ (coordVec i) = _
  rw [h]
  simp only [add_apply, smul_apply, smul_eq_mul, coordPartial_def]
  ring

/-- Logarithmic derivative rule for `coordPartial`. -/
@[simp]
theorem coordPartial_log (i : Fin n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (h0 : f θ ≠ 0) :
    coordPartial i (fun x ↦ Real.log (f x)) θ = coordPartial i f θ / f θ := by
  have h : HasFDerivAt (fun x ↦ Real.log (f x)) ((f θ)⁻¹ • fderiv ℝ f θ) θ :=
    (Real.hasDerivAt_log h0).comp_hasFDerivAt θ hf.hasFDerivAt
  rw [coordPartial, h.fderiv, smul_apply, smul_eq_mul, ← coordPartial_def]
  ring

/-- Real-power derivative rule for `coordPartial` at a positive value. -/
@[simp]
theorem coordPartial_rpow (i : Fin n) {f : EuclideanSpace ℝ (Fin n) → ℝ} (p : ℝ)
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ) :
    coordPartial i (fun x ↦ (f x) ^ p) θ = p * (f θ) ^ (p - 1) * coordPartial i f θ := by
  have h1 : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * (f θ) ^ (p - 1)) (f θ) :=
    (Real.hasStrictDerivAt_rpow_const (p := p) (Or.inl hpos.ne')).hasDerivAt
  have h : HasFDerivAt (fun x ↦ (f x) ^ p) ((p * (f θ) ^ (p - 1)) • fderiv ℝ f θ) θ :=
    h1.comp_hasFDerivAt θ hf.hasFDerivAt
  rw [coordPartial, h.fderiv, smul_apply, smul_eq_mul, ← coordPartial_def]

/-- Square-root derivative rule for `coordPartial` at a positive value. -/
theorem coordPartial_sqrt (i : Fin n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f θ) (hpos : 0 < f θ) :
    coordPartial i (fun x ↦ √(f x)) θ = coordPartial i f θ / (2 * √(f θ)) := by
  have h : HasFDerivAt (fun x ↦ √(f x)) ((1 / (2 * √(f θ))) • fderiv ℝ f θ) θ :=
    (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt θ hf.hasFDerivAt
  rw [coordPartial, h.fderiv, smul_apply, smul_eq_mul, ← coordPartial_def]
  ring

/-- Congruence of `coordPartial` under eventual equality at `θ`. -/
theorem coordPartial_congr {i : Fin n} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (h : f =ᶠ[𝓝 θ] g) :
    coordPartial i f θ = coordPartial i g θ := by
  rw [coordPartial, h.fderiv_eq, ← coordPartial_def]

/-- Expansion of any vector `v : EuclideanSpace ℝ (Fin n)` in the coordinate basis `coordVec`. -/
theorem euclideanSpace_eq_sum_coordVec (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v.ofLp i • coordVec i := by
  ext k
  simp [coordVec, EuclideanSpace.single, Pi.single_apply]

/-- Evaluation of `fderiv ℝ f θ v` via `coordPartial`. -/
theorem fderiv_apply_eq_sum_coordPartial (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (θ v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f θ v = ∑ i : Fin n, v.ofLp i * coordPartial i f θ := by
  conv_lhs => rw [euclideanSpace_eq_sum_coordVec v]
  rw [map_sum]
  simp [coordPartial]

/-- **Symmetry of mixed coordinate partial derivatives** (Schwarz's theorem) for `C²` functions. -/
theorem coordPartial_comm (i j : Fin n) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {θ : EuclideanSpace ℝ (Fin n)} (hf : ContDiffAt ℝ 2 f θ) :
    coordPartial i (coordPartial j f) θ = coordPartial j (coordPartial i f) θ := by
  have hD : DifferentiableAt ℝ (fderiv ℝ f) θ :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hfn (k : Fin n) : coordPartial k f = fun y ↦ fderiv ℝ f y (coordVec k) := rfl
  rw [coordPartial, hfn j, TauCeti.fderiv_clm_apply_const_apply hD,
    coordPartial, hfn i, TauCeti.fderiv_clm_apply_const_apply hD]
  exact hf.isSymmSndFDerivAt (by simp) (coordVec i) (coordVec j)

section JacobiMatrixCalculus

open scoped Matrix.Norms.Operator

private theorem hasFDerivAt_det_of_entries
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hG : ∀ j k, DifferentiableAt ℝ (fun x ↦ G x j k) θ) :
    HasFDerivAt (fun x ↦ (G x).det)
      ((fderiv ℝ Matrix.det (G θ)).comp
        (let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
          { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
            cont := by
              simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
                Matrix.coe_ofLinearEquiv, id_eq] using
                (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }
         rowsToMatrix.comp
          (ContinuousLinearMap.pi fun j ↦
            ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun x ↦ G x j k) θ))) θ := by
  let rowsToMatrix : (Fin n → Fin n → ℝ) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin n → Fin n → ℝ ↦ M)).matrixOf }
  have hpi : HasFDerivAt (fun x j k ↦ G x j k)
      (ContinuousLinearMap.pi fun j ↦
        ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun x ↦ G x j k) θ) θ :=
    hasFDerivAt_pi.mpr fun j ↦ hasFDerivAt_pi.mpr fun k ↦ (hG j k).hasFDerivAt
  have hMG : HasFDerivAt G
      (rowsToMatrix.comp
        (ContinuousLinearMap.pi fun j ↦
          ContinuousLinearMap.pi fun k ↦ fderiv ℝ (fun x ↦ G x j k) θ)) θ := by
    have heq : G = rowsToMatrix ∘ (fun x j k ↦ G x j k) := by funext x; ext j k; rfl
    exact heq ▸ rowsToMatrix.hasFDerivAt.comp θ hpi
  exact (Matrix.differentiable_det (G θ)).hasFDerivAt.comp θ hMG

private theorem coordPartial_det_of_isUnit (i : Fin n)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hG_diff : ∀ j k, DifferentiableAt ℝ (fun x ↦ G x j k) θ)
    (hunit : IsUnit (G θ).det) :
    coordPartial i (fun x ↦ (G x).det) θ =
      (G θ).det *
        Matrix.trace ((G θ)⁻¹ * Matrix.of (fun j k ↦ coordPartial i (fun x ↦ G x j k) θ)) := by
  have hdet := hasFDerivAt_det_of_entries hG_diff
  have heval := DFunLike.congr_fun hdet.fderiv (coordVec i)
  rw [coordPartial, heval]
  exact Matrix.fderiv_det_apply hunit
    (Matrix.of fun j k ↦ coordPartial i (fun x ↦ G x j k) θ)

/-- **Jacobi's determinant derivative formula in coordinates**: for an entrywise differentiable
positive-definite matrix field `G`,
`∂_i (log det G)(θ) = tr((G θ)⁻¹ * ∂_i G(θ))`. -/
theorem coordPartial_log_det_eq_trace (i : Fin n)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hG_diff : ∀ j k, DifferentiableAt ℝ (fun x ↦ G x j k) θ)
    (hG_pos : (G θ).PosDef) :
    coordPartial i (fun x ↦ Real.log (G x).det) θ =
      Matrix.trace ((G θ)⁻¹ * Matrix.of (fun j k ↦ coordPartial i (fun x ↦ G x j k) θ)) := by
  have hdet_pos : 0 < (G θ).det := hG_pos.det_pos
  have hunit : IsUnit (G θ).det := isUnit_iff_ne_zero.mpr hdet_pos.ne'
  have hdet_diff : DifferentiableAt ℝ (fun x ↦ (G x).det) θ :=
    (hasFDerivAt_det_of_entries hG_diff).differentiableAt
  rw [coordPartial_log i hdet_diff hdet_pos.ne',
    coordPartial_det_of_isUnit i hG_diff hunit,
    mul_div_cancel_left₀ _ hdet_pos.ne']

/-- **Jacobi's half-log-determinant derivative formula**: for an entrywise differentiable
positive-definite matrix field `G`,
`∂_i (log √(det G))(θ) = (1 / 2) * tr((G θ)⁻¹ * ∂_i G(θ))` and equals
`(1 / 2) * ∂_i (log det G)(θ)`. -/
theorem coordPartial_log_sqrt_det (i : Fin n)
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hG_diff : ∀ j k, DifferentiableAt ℝ (fun x ↦ G x j k) θ)
    (hG_pos : (G θ).PosDef) :
    coordPartial i (fun x ↦ Real.log √((G x).det)) θ =
      (1 / 2 : ℝ) *
        Matrix.trace ((G θ)⁻¹ * Matrix.of (fun j k ↦ coordPartial i (fun x ↦ G x j k) θ)) ∧
    coordPartial i (fun x ↦ Real.log √((G x).det)) θ =
      (1 / 2 : ℝ) * coordPartial i (fun x ↦ Real.log (G x).det) θ := by
  have hdet_diff : DifferentiableAt ℝ (fun x ↦ (G x).det) θ :=
    (hasFDerivAt_det_of_entries hG_diff).differentiableAt
  have hpos_near : ∀ᶠ x in 𝓝 θ, 0 < (G x).det :=
    hdet_diff.continuousAt.eventually (lt_mem_nhds hG_pos.det_pos)
  have hev : (fun x ↦ Real.log √((G x).det)) =ᶠ[𝓝 θ]
      fun x ↦ (1 / 2 : ℝ) * Real.log (G x).det := by
    filter_upwards [hpos_near] with x hx
    rw [Real.log_sqrt hx.le, one_div, inv_mul_eq_div]
  have hhalf : coordPartial i (fun x ↦ Real.log √((G x).det)) θ =
      (1 / 2 : ℝ) * coordPartial i (fun x ↦ Real.log (G x).det) θ := by
    rw [coordPartial_congr hev, coordPartial_smul]
  refine ⟨hhalf.trans ?_, hhalf⟩
  rw [coordPartial_log_det_eq_trace i hG_diff hG_pos]

end JacobiMatrixCalculus

private theorem differentiableAt_finset_prod {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) θ) :
    DifferentiableAt ℝ (fun x ↦ ∏ a ∈ s, f a x) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.mem_insert, forall_eq_or_imp] at hf
    simp_rw [Finset.prod_insert ha]
    exact hf.1.mul (ih hf.2)

private theorem differentiableAt_det_of_entries
    {G : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {θ : EuclideanSpace ℝ (Fin n)}
    (hG_diff : ∀ j k, DifferentiableAt ℝ (fun x ↦ G x j k) θ) :
    DifferentiableAt ℝ (fun x ↦ (G x).det) θ := by
  have hexp : (fun x ↦ (G x).det) = fun x ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, G x (σ i) i := by
    funext x; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hexp]
  exact DifferentiableAt.fun_sum fun σ _ ↦
    (differentiableAt_const _).mul (differentiableAt_finset_prod _ fun i _ ↦ hG_diff (σ i) i)

private theorem contDiffOn_matrix_det {m : ℕ∞ω} {s : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ m (fun p ↦ A p i j) s) :
    ContDiffOn ℝ m (fun p ↦ (A p).det) s := by
  have hexp : (fun p ↦ (A p).det) = fun p ↦ ∑ σ : Equiv.Perm (Fin n),
      ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, A p (σ i) i := by
    funext p; rw [Matrix.det_apply]; simp [Units.smul_def]
  rw [hexp]
  exact ContDiffOn.sum fun σ _ ↦ contDiffOn_const.mul (contDiffOn_prod fun i _ ↦ hA (σ i) i)

/-- Entrywise `C^m` regularity on `s` of the matrix inverse `θ ↦ (A θ)⁻¹`. -/
theorem contDiffOn_matrix_inv_entry {m : ℕ∞ω} {s : Set (EuclideanSpace ℝ (Fin n))}
    {A : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ m (fun p ↦ A p i j) s)
    (hdet : ∀ p ∈ s, (A p).det ≠ 0) (i j : Fin n) :
    ContDiffOn ℝ m (fun p ↦ (A p)⁻¹ i j) s := by
  have hfn : (fun p ↦ (A p)⁻¹ i j) =
      fun p ↦ (A p).det⁻¹ * ((A p).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext p
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
      Matrix.adjugate_apply]
  rw [hfn]
  refine ((contDiffOn_matrix_det hA).inv hdet).mul (contDiffOn_matrix_det fun r c ↦ ?_)
  by_cases hr : r = j
  · subst hr
    simpa only [Matrix.updateRow_self] using contDiffOn_const
  · simpa only [Matrix.updateRow_ne hr] using hA r c

/-- Coordinate partial derivative of an entry of the inverse metric matrix `(g x)⁻¹`. -/
theorem coordPartial_inv_entry {g : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {θ : EuclideanSpace ℝ (Fin n)}
    (hg_diff : ∀ a b, DifferentiableAt ℝ (fun x ↦ g x a b) θ)
    (hg_pos : (g θ).PosDef) (k a b : Fin n) :
    DifferentiableAt ℝ (fun x ↦ (g x)⁻¹ a b) θ ∧
      coordPartial k (fun x ↦ (g x)⁻¹ a b) θ =
        - ∑ p : Fin n, ∑ q : Fin n,
          (g θ)⁻¹ a p * coordPartial k (fun x ↦ g x p q) θ * (g θ)⁻¹ q b := by
  have hdet_diff : DifferentiableAt ℝ (fun x ↦ (g x).det) θ :=
    differentiableAt_det_of_entries hg_diff
  have hinv_diff : ∀ r s, DifferentiableAt ℝ (fun x ↦ (g x)⁻¹ r s) θ := fun r s ↦ by
    have hfn : (fun x ↦ (g x)⁻¹ r s) =
        fun x ↦ (g x).det⁻¹ * ((g x).updateRow s (Pi.single r (1 : ℝ))).det := by
      funext x
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv',
        Matrix.adjugate_apply]
    rw [hfn]
    refine (hdet_diff.inv hg_pos.det_pos.ne').mul
      (differentiableAt_det_of_entries fun p q ↦ ?_)
    by_cases hp : p = s
    · subst hp; simp [Matrix.updateRow_self]
    · simpa [Matrix.updateRow_ne hp] using hg_diff p q
  refine ⟨hinv_diff a b, ?_⟩
  have hpos_near : ∀ᶠ x in 𝓝 θ, 0 < (g x).det :=
    hdet_diff.continuousAt.eventually (lt_mem_nhds hg_pos.det_pos)
  let Gentry (p q : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ := g x p q
  let Aentry (q s : Fin n) (x : EuclideanSpace ℝ (Fin n)) : ℝ := (g x)⁻¹ q s
  have hid_ev : ∀ p s : Fin n,
      (fun x ↦ ∑ q : Fin n, Gentry p q x * Aentry q s x) =ᶠ[𝓝 θ]
        fun _ ↦ (if p = s then (1 : ℝ) else 0) := fun p s ↦ by
    filter_upwards [hpos_near] with x hx
    have hmul := Matrix.mul_nonsing_inv (g x) (isUnit_iff_ne_zero.mpr hx.ne')
    simpa [Gentry, Aentry, Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun hmul p) s
  have h0 : ∀ p : Fin n,
      (∑ q : Fin n, (coordPartial k (Gentry p q) θ * Aentry q b θ +
        Gentry p q θ * coordPartial k (Aentry q b) θ)) = 0 := fun p ↦ by
    have hc := coordPartial_congr (i := k) (hid_ev p b)
    rw [coordPartial_const] at hc
    rw [coordPartial_finset_sum Finset.univ k (f := fun q x ↦ Gentry p q x * Aentry q b x)
      (fun q _ ↦ (hg_diff p q).mul (hinv_diff q b))] at hc
    refine (Finset.sum_congr rfl fun q _ ↦ ?_).symm.trans hc
    exact coordPartial_mul k (hg_diff p q) (hinv_diff q b)
  have hlin : ∀ p : Fin n,
      (∑ q : Fin n, Gentry p q θ * coordPartial k (Aentry q b) θ) =
        - ∑ q : Fin n, coordPartial k (Gentry p q) θ * Aentry q b θ := fun p ↦ by
    have hp0 := h0 p
    rw [Finset.sum_add_distrib] at hp0
    linarith
  have hdetθ : IsUnit (g θ).det := isUnit_iff_ne_zero.mpr hg_pos.det_pos.ne'
  have hinv_mul : (g θ)⁻¹ * g θ = 1 := Matrix.nonsing_inv_mul (g θ) hdetθ
  calc coordPartial k (Aentry a b) θ
    _ = ∑ q : Fin n, ((g θ)⁻¹ * g θ) a q * coordPartial k (Aentry q b) θ := by
        simp [hinv_mul, Matrix.one_apply]
    _ = ∑ p : Fin n, Aentry a p θ *
          (∑ q : Fin n, Gentry p q θ * coordPartial k (Aentry q b) θ) := by
        simp_rw [Matrix.mul_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun q _ ↦ by dsimp [Aentry, Gentry]; ring
    _ = - ∑ p : Fin n, ∑ q : Fin n,
          Aentry a p θ * coordPartial k (Gentry p q) θ * Aentry q b θ := by
        simp_rw [hlin, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring

end CoordinateCalculus

end Papers.arxiv_2506_12028
