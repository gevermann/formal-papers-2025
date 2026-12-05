module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Diemen Delgado-Cano, Erick Kracht, Urban Fasel, and Benjamin Herrmann, "SINDy on slow manifolds",
arXiv:2507.00747v1 (2025-07-01), https://arxiv.org/abs/2507.00747. Original paper copyright (c)
2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2507_00747.LatentReduction

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Invariant Slow-Manifold Tangency Condition and `Fin 3` Witnesses

This module formalizes the invariant slow-manifold graph tangency defect, necessity and
sufficiency of the tangency equation (`\label{sys_slowfast}`, `\label{manifold}`,
`\label{sys_on_manifold}`, `\label{tangency}`), bridges to `Dynamics.tangencyResidual` and
`Dynamics.IsInvariantSlowManifoldOn`, and non-degenerate `Fin 3` to `Fin 1 × Fin 1` curved
slow-manifold witnesses for Delgado-Cano, Kracht, Fasel, and Herrmann, *SINDy on slow manifolds*
(`arXiv:2507.00747v1`).

## Main declarations

* `slowManifoldTangencyDefect`, `slowManifoldTangencyDefect_def`,
  `slowManifoldTangencyDefect_apply`, `slowManifoldTangencyDefect_eq_zero_iff`,
  `tangencyResidual_graph_eq`, `tangencyResidual_graph_fin_eq`, `tangency_of_hasDerivAt_graph`,
  `hasDerivAt_graph_of_tangency`, `isFullStateSol_graph_of_tangency`,
  `isInvariantSlowManifoldOn_of_tangency`, `isInvariantSlowManifoldOn_of_split_tangency`.
* `witnessVx`, `witnessWx`, `witnessVy`, `witnessWy`, `witness_fin3_isSlowFastBiorthogonal`,
  `witnessFullField`, `witnessManifold`, `witness_fin3_curved_slow_manifold`,
  `witness_fin3_isInvariantSlowManifoldOn`, `witness_fin3_flat_manifold_not_tangent`.

## Source correspondence

* `manuscript_arxiv.tex` (`arXiv:2507.00747v1`), Section 2.2
  (`\label{sys_slowfast}`, `\label{manifold}`, `\label{sys_on_manifold}`,
  `\label{tangency}`).
-/

@[expose] public section

namespace Papers.arxiv_2507_00747

open Dynamics Filter Topology
open scoped Matrix

private lemma obliqueProj_mulVec_eq {n_q n_z : ℕ} (V_z W_z : Matrix (Fin n_q) (Fin n_z) ℝ)
    (q₀ : Fin n_q → ℝ) :
    Matrix.obliqueProj V_z W_z *ᵥ q₀ = V_z *ᵥ (W_zᵀ *ᵥ q₀) := by
  rw [Matrix.obliqueProj_def, Matrix.mulVec_mulVec]


/-! ### 4. Invariant Slow Manifold Graph and Tangency Condition -/

section SlowManifoldTangency

/-- Tangency defect $\boldsymbol{g}(\boldsymbol{x}_0, \boldsymbol{h}(\boldsymbol{x}_0)) -
\mathrm{D}\boldsymbol{h}(\boldsymbol{x}_0)[\boldsymbol{f}(\boldsymbol{x}_0,
\boldsymbol{h}(\boldsymbol{x}_0))]$ of a graph $\boldsymbol{y} = \boldsymbol{h}(\boldsymbol{x})$
with respect to a slow–fast system $(\boldsymbol{f}, \boldsymbol{g})$ at `x₀`. -/
noncomputable def slowManifoldTangencyDefect
    {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    (f : E_x → E_y → E_x) (g : E_x → E_y → E_y) (h : E_x → E_y) (x₀ : E_x) : E_y :=
  g x₀ (h x₀) - fderiv ℝ h x₀ (f x₀ (h x₀))

/-- Unfolded definition of `slowManifoldTangencyDefect`. -/
theorem slowManifoldTangencyDefect_def
    {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    (f : E_x → E_y → E_x) (g : E_x → E_y → E_y) (h : E_x → E_y) :
    slowManifoldTangencyDefect f g h = fun x₀ ↦ g x₀ (h x₀) - fderiv ℝ h x₀ (f x₀ (h x₀)) := rfl

/-- Pointwise evaluation of `slowManifoldTangencyDefect`. -/
@[simp, grind =]
theorem slowManifoldTangencyDefect_apply
    {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    (f : E_x → E_y → E_x) (g : E_x → E_y → E_y) (h : E_x → E_y) (x₀ : E_x) :
    slowManifoldTangencyDefect f g h x₀ = g x₀ (h x₀) - fderiv ℝ h x₀ (f x₀ (h x₀)) := rfl

/-- Vanishing of `slowManifoldTangencyDefect` characterizes the tangency equation
$\boldsymbol{g}(\boldsymbol{x}_0, \boldsymbol{h}(\boldsymbol{x}_0)) =
\mathrm{D}\boldsymbol{h}(\boldsymbol{x}_0)[\boldsymbol{f}(\boldsymbol{x}_0,
\boldsymbol{h}(\boldsymbol{x}_0))]$. -/
theorem slowManifoldTangencyDefect_eq_zero_iff
    {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y} {h : E_x → E_y} {x₀ : E_x} :
    slowManifoldTangencyDefect f g h x₀ = 0 ↔
      g x₀ (h x₀) = fderiv ℝ h x₀ (f x₀ (h x₀)) := by
  rw [slowManifoldTangencyDefect_apply, sub_eq_zero]

/-- Bridge between `Dynamics.tangencyResidual` on the product state space `E_x × E_y` and
`slowManifoldTangencyDefect`: when `h` is differentiable at `x₀`, the first component of
the tangency residual vanishes identically and the second component equals
`slowManifoldTangencyDefect f g h x₀`. -/
theorem tangencyResidual_graph_eq
    {E_x E_y P : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    (f : E_x → E_y → E_x) (g : E_x → E_y → E_y) (h : E_x → E_y) {x₀ : E_x} (p : P)
    (hh : DifferentiableAt ℝ h x₀) :
    tangencyResidual (fun vp : (E_x × E_y) × P ↦ (f vp.1.1 vp.1.2, g vp.1.1 vp.1.2))
        (fun up : E_x × P ↦ (up.1, h up.1)) (fun up : E_x × P ↦ f up.1 (h up.1)) x₀ p =
      (0, slowManifoldTangencyDefect f g h x₀) := by
  have hf : HasFDerivAt (fun u' : E_x ↦ (u', h u'))
      ((ContinuousLinearMap.id ℝ E_x).prod (fderiv ℝ h x₀)) x₀ :=
    (hasFDerivAt_id x₀).prodMk hh.hasFDerivAt
  rw [tangencyResidual_apply, hf.fderiv]
  ext
  · simp
  · simp [slowManifoldTangencyDefect_apply]

/-- Finite-dimensional specialization of `tangencyResidual_graph_eq` on
`(Fin n_x → ℝ) × (Fin n_y → ℝ)`. -/
theorem tangencyResidual_graph_fin_eq {n_x n_y : ℕ}
    (f : (Fin n_x → ℝ) → (Fin n_y → ℝ) → (Fin n_x → ℝ))
    (g : (Fin n_x → ℝ) → (Fin n_y → ℝ) → (Fin n_y → ℝ))
    (h : (Fin n_x → ℝ) → (Fin n_y → ℝ)) {x₀ : Fin n_x → ℝ}
    (hh : DifferentiableAt ℝ h x₀) :
    tangencyResidual
        (fun vp : ((Fin n_x → ℝ) × (Fin n_y → ℝ)) × Unit ↦ (f vp.1.1 vp.1.2, g vp.1.1 vp.1.2))
        (fun up : (Fin n_x → ℝ) × Unit ↦ (up.1, h up.1))
        (fun up : (Fin n_x → ℝ) × Unit ↦ f up.1 (h up.1)) x₀ () =
      (0, slowManifoldTangencyDefect f g h x₀) :=
  tangencyResidual_graph_eq f g h () hh

/-- Necessity of the slow-manifold tangency condition: if `(x, y)` solves the slow–fast system
`(f, g)` at `t`, satisfies `y s = h (x s)` on a neighborhood of `t`, and `h` has Fréchet
derivative `dh` at `x t`, then `x` solves the reduced ODE
$\dot{\boldsymbol{x}} = \boldsymbol{f}(\boldsymbol{x}, \boldsymbol{h}(\boldsymbol{x}))$ at `t`
and $\boldsymbol{g}(\boldsymbol{x}(t), \boldsymbol{h}(\boldsymbol{x}(t))) =
\mathrm{d}\boldsymbol{h}(\boldsymbol{x}(t))[\boldsymbol{f}(\boldsymbol{x}(t),
\boldsymbol{h}(\boldsymbol{x}(t)))]$. -/
theorem tangency_of_hasDerivAt_graph
    {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y} {h : E_x → E_y} {dh : E_x →L[ℝ] E_y}
    {x : ℝ → E_x} {y : ℝ → E_y} {t : ℝ}
    (hx : HasDerivAt x (f (x t) (y t)) t) (hy : HasDerivAt y (g (x t) (y t)) t)
    (hgraph : ∀ᶠ s in 𝓝 t, y s = h (x s)) (hh : HasFDerivAt h dh (x t)) :
    HasDerivAt x (f (x t) (h (x t))) t ∧ g (x t) (h (x t)) = dh (f (x t) (h (x t))) := by
  have hyt : y t = h (x t) :=
    Filter.Eventually.self_of_nhds (p := fun s ↦ y s = h (x s)) hgraph
  have hx' : HasDerivAt x (f (x t) (h (x t))) t := hyt ▸ hx
  have hy' : HasDerivAt (fun s ↦ h (x s)) (g (x t) (h (x t))) t := by
    rw [← hyt]
    exact hy.congr_of_eventuallyEq (hgraph.mono fun _ hs ↦ hs.symm)
  have hchain : HasDerivAt (fun s ↦ h (x s)) (dh (f (x t) (h (x t)))) t :=
    hh.comp_hasDerivAt t hx'
  exact ⟨hx', hy'.unique hchain⟩

/-- Sufficiency of the slow-manifold tangency condition: if `x` solves the reduced ODE
$\dot{\boldsymbol{x}} = \boldsymbol{f}(\boldsymbol{x}, \boldsymbol{h}(\boldsymbol{x}))$ at `t`,
`h` has Fréchet derivative `dh` at `x t`, and `g (x t) (h (x t)) = dh (f (x t) (h (x t)))`, then
`s ↦ h (x s)` satisfies the fast ODE $\dot{\boldsymbol{y}} = \boldsymbol{g}(\boldsymbol{x},
\boldsymbol{y})$ along the graph at `t`. -/
theorem hasDerivAt_graph_of_tangency
    {E_x E_y : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y]
    {f : E_x → E_y → E_x} {g : E_x → E_y → E_y} {h : E_x → E_y} {dh : E_x →L[ℝ] E_y}
    {x : ℝ → E_x} {t : ℝ}
    (hx : HasDerivAt x (f (x t) (h (x t))) t) (hh : HasFDerivAt h dh (x t))
    (htang : g (x t) (h (x t)) = dh (f (x t) (h (x t)))) :
    HasDerivAt (fun s ↦ h (x s)) (g (x t) (h (x t))) t := by
  rw [htang]
  exact hh.comp_hasDerivAt t hx

/-- Lifting a reduced trajectory on a tangent slow manifold `y = h(x)` back to a full-state
solution in `Fin n_q → ℝ` under `IsSlowFastBiorthogonal`. -/
theorem isFullStateSol_graph_of_tangency {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ} {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y)
    {Ftilde : (Fin n_q → ℝ) → (Fin n_q → ℝ)}
    {h : (Fin n_x → ℝ) → (Fin n_y → ℝ)} {dh : (Fin n_x → ℝ) →L[ℝ] (Fin n_y → ℝ)}
    {x : ℝ → Fin n_x → ℝ} {t : ℝ}
    (hx : HasDerivAt x (inducedSlowDynamics V_x V_y W_x Ftilde (x t) (h (x t))) t)
    (hh : HasFDerivAt h dh (x t))
    (htang : inducedFastDynamics V_x V_y W_y Ftilde (x t) (h (x t)) =
      dh (inducedSlowDynamics V_x V_y W_x Ftilde (x t) (h (x t))))
    (hrange : ∃ u v, Ftilde (V_x *ᵥ x t + V_y *ᵥ h (x t)) = V_x *ᵥ u + V_y *ᵥ v) :
    IsFullStateSol Ftilde (fun s ↦ V_x *ᵥ x s + V_y *ᵥ h (x s)) t ∧
      (∀ s, W_xᵀ *ᵥ (V_x *ᵥ x s + V_y *ᵥ h (x s)) = x s) ∧
      (∀ s, W_yᵀ *ᵥ (V_x *ᵥ x s + V_y *ᵥ h (x s)) =
        h (W_xᵀ *ᵥ (V_x *ᵥ x s + V_y *ᵥ h (x s)))) := by
  have hy : HasDerivAt (fun s ↦ h (x s))
      (inducedFastDynamics V_x V_y W_y Ftilde (x t) (h (x t))) t :=
    hasDerivAt_graph_of_tangency hx hh htang
  obtain ⟨hsol, hrec_x, hrec_y⟩ :=
    @isFullStateSol_lift_of_split n_q n_x n_y V_x W_x V_y W_y hsf Ftilde x (fun s ↦ h (x s)) t
      hx hy hrange
  refine ⟨hsol, hrec_x, fun s ↦ ?_⟩
  rw [hrec_x s, hrec_y s]

/-- Bridge from vanishing `slowManifoldTangencyDefect` on a product state space `E_x × E_y`
to `Dynamics.IsInvariantSlowManifoldOn` for the canonical splitting `(fst, inl)`. -/
theorem isInvariantSlowManifoldOn_of_tangency
    {E_x E_y P : Type*} [NormedAddCommGroup E_x] [NormedSpace ℝ E_x]
    [NormedAddCommGroup E_y] [NormedSpace ℝ E_y] [Zero P]
    {f : E_x → E_y → P → E_x} {g : E_x → E_y → P → E_y} {h : E_x → P → E_y}
    {Ω : Set (E_x × P)}
    (hcrit : ∀ x, (x, (0 : P)) ∈ Ω → h x 0 = 0 ∧ f x 0 0 = 0)
    (hdiff : ∀ x p, (x, p) ∈ Ω → DifferentiableAt ℝ (fun x' ↦ h x' p) x)
    (htang : ∀ x p, (x, p) ∈ Ω →
      slowManifoldTangencyDefect (fun a b ↦ f a b p) (fun a b ↦ g a b p) (fun a ↦ h a p) x = 0) :
    IsInvariantSlowManifoldOn (ContinuousLinearMap.fst ℝ E_x E_y)
      (ContinuousLinearMap.inl ℝ E_x E_y)
      (fun vp : (E_x × E_y) × P ↦ (f vp.1.1 vp.1.2 vp.2, g vp.1.1 vp.1.2 vp.2))
      Ω (fun up : E_x × P ↦ (up.1, h up.1 up.2))
      (fun up : E_x × P ↦ f up.1 (h up.1 up.2) up.2) := by
  rw [isInvariantSlowManifoldOn_iff]
  refine ⟨fun x p _ ↦ rfl, fun x hx0 ↦ ?_, fun x p hxp ↦ ?_⟩
  · obtain ⟨hh0, hf0⟩ := hcrit x hx0
    exact ⟨by simp [hh0], by simp [hh0, hf0]⟩
  · have hgraph : HasFDerivAt (fun u' : E_x ↦ (u', h u' p))
        ((ContinuousLinearMap.id ℝ E_x).prod (fderiv ℝ (fun x' ↦ h x' p) x)) x :=
      (hasFDerivAt_id x).prodMk (hdiff x p hxp).hasFDerivAt
    refine ⟨hgraph.differentiableAt, ?_⟩
    have hteq := slowManifoldTangencyDefect_eq_zero_iff.mp (htang x p hxp)
    dsimp only
    rw [hgraph.fderiv]
    ext <;> simp [hteq]

private noncomputable def ofLpCLM (n : ℕ) : EuclideanSpace ℝ (Fin n) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap

private noncomputable def toLpCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap

/-- Bridge from vanishing `slowManifoldTangencyDefect` in a linearly embedded slow–fast
system (`IsSlowFastBiorthogonal`) to `Dynamics.IsInvariantSlowManifoldOn` on
`EuclideanSpace ℝ (Fin n_q)`. -/
theorem isInvariantSlowManifoldOn_of_split_tangency {n_q n_x n_y : ℕ}
    {V_x W_x : Matrix (Fin n_q) (Fin n_x) ℝ} {V_y W_y : Matrix (Fin n_q) (Fin n_y) ℝ}
    (hsf : IsSlowFastBiorthogonal V_x W_x V_y W_y)
    {P : Type*} [Zero P] {Ftilde : (Fin n_q → ℝ) → P → (Fin n_q → ℝ)}
    {h : (Fin n_x → ℝ) → P → (Fin n_y → ℝ)}
    {Ω : Set (EuclideanSpace ℝ (Fin n_x) × P)}
    (hcrit : ∀ x, (x, (0 : P)) ∈ Ω →
      h x.ofLp 0 = 0 ∧
      inducedSlowDynamics V_x V_y W_x (fun q ↦ Ftilde q 0) x.ofLp 0 = 0)
    (hdiff : ∀ x p, (x, p) ∈ Ω → DifferentiableAt ℝ (fun x' ↦ h x' p) x.ofLp)
    (htang : ∀ x p, (x, p) ∈ Ω →
      slowManifoldTangencyDefect
        (inducedSlowDynamics V_x V_y W_x (fun q ↦ Ftilde q p))
        (inducedFastDynamics V_x V_y W_y (fun q ↦ Ftilde q p))
        (fun x' ↦ h x' p) x.ofLp = 0)
    (hrange : ∀ x p, (x, p) ∈ Ω →
      Ftilde (V_x *ᵥ x.ofLp + V_y *ᵥ h x.ofLp p) p ∈ Set.range (Matrix.fromCols V_x V_y).mulVec) :
    IsInvariantSlowManifoldOn (euclideanSlowProj W_x) (euclideanSlowIncl V_x)
      (fun qp : EuclideanSpace ℝ (Fin n_q) × P ↦ WithLp.toLp 2 (Ftilde qp.1.ofLp qp.2))
      Ω
      (fun xp : EuclideanSpace ℝ (Fin n_x) × P ↦
        WithLp.toLp 2 (V_x *ᵥ xp.1.ofLp + V_y *ᵥ h xp.1.ofLp xp.2))
      (fun xp : EuclideanSpace ℝ (Fin n_x) × P ↦
        WithLp.toLp 2 (inducedSlowDynamics V_x V_y W_x (fun q ↦ Ftilde q xp.2)
          xp.1.ofLp (h xp.1.ofLp xp.2))) := by
  rw [isInvariantSlowManifoldOn_iff]
  refine ⟨fun x p _ ↦ ?_, fun x hx0 ↦ ?_, fun x p hxp ↦ ?_⟩
  · apply WithLp.ofLp_injective 2
    simp only [euclideanSlowProj_apply, Matrix.mulVec_add, Matrix.mulVec_mulVec,
      Matrix.isBiorthogonalPair_real_iff.mp hsf.1, hsf.2.2.2, Matrix.one_mulVec,
      Matrix.zero_mulVec, add_zero]
  · obtain ⟨hh0, hf0⟩ := hcrit x hx0
    refine ⟨?_, ?_⟩
    · apply WithLp.ofLp_injective 2
      simp only [hh0, Matrix.mulVec_zero, add_zero, euclideanSlowIncl_apply]
    · exact congrArg (WithLp.toLp 2) (by simpa only [hh0] using hf0)
  · let dh_x : EuclideanSpace ℝ (Fin n_x) →L[ℝ] EuclideanSpace ℝ (Fin n_q) :=
      euclideanSlowIncl V_x + (euclideanFastIncl V_y).comp
        ((toLpCLM n_y).comp ((fderiv ℝ (fun x' ↦ h x' p) x.ofLp).comp (ofLpCLM n_x)))
    have hΦ : HasFDerivAt
        (fun x' : EuclideanSpace ℝ (Fin n_x) ↦
          WithLp.toLp 2 (V_x *ᵥ x'.ofLp + V_y *ᵥ h x'.ofLp p))
        dh_x x := by
      have hfn : (fun x' : EuclideanSpace ℝ (Fin n_x) ↦
          WithLp.toLp 2 (V_x *ᵥ x'.ofLp + V_y *ᵥ h x'.ofLp p)) =
          fun x' ↦ euclideanSlowIncl V_x x' +
            euclideanFastIncl V_y (toLpCLM n_y (h (ofLpCLM n_x x') p)) := by
        ext x' i
        rfl
      rw [hfn]
      have h1 := (euclideanSlowIncl V_x).hasFDerivAt (x := x)
      have h2 := (euclideanFastIncl V_y).hasFDerivAt.comp x
        ((toLpCLM n_y).hasFDerivAt.comp x
          ((hdiff x p hxp).hasFDerivAt.comp x (ofLpCLM n_x).hasFDerivAt))
      exact h1.add h2
    refine ⟨hΦ.differentiableAt, ?_⟩
    rw [hΦ.fderiv]
    have hteq := slowManifoldTangencyDefect_eq_zero_iff.mp (htang x p hxp)
    have hbij : Matrix.IsBiorthogonalPair (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y) :=
      (isSlowFastBiorthogonal_iff_isBiorthogonalPair_fromCols V_x W_x V_y W_y).mp hsf
    rcases hrange x p hxp with ⟨uv, huv⟩
    have hproj : Matrix.obliqueProj (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y) *ᵥ
        Ftilde (V_x *ᵥ x.ofLp + V_y *ᵥ h x.ofLp p) p =
        Ftilde (V_x *ᵥ x.ofLp + V_y *ᵥ h x.ofLp p) p := by
      rw [← huv, Matrix.mulVec_mulVec uv
        (Matrix.obliqueProj (Matrix.fromCols V_x V_y) (Matrix.fromCols W_x W_y))
        (Matrix.fromCols V_x V_y), Matrix.obliqueProj_mul_left hbij]
    apply WithLp.ofLp_injective 2
    simp only [dh_x, add_apply, ContinuousLinearMap.comp_apply,
      euclideanSlowIncl_apply, euclideanFastIncl_apply]
    change V_x *ᵥ (inducedSlowDynamics V_x V_y W_x (fun q ↦ Ftilde q p) x.ofLp (h x.ofLp p)) +
      V_y *ᵥ (fderiv ℝ (fun x' ↦ h x' p) x.ofLp
        (inducedSlowDynamics V_x V_y W_x (fun q ↦ Ftilde q p) x.ofLp (h x.ofLp p))) =
      Ftilde (V_x *ᵥ x.ofLp + V_y *ᵥ h x.ofLp p) p
    rw [← hteq, inducedSlowDynamics_apply, inducedFastDynamics_apply,
      ← obliqueProj_mulVec_eq V_x W_x, ← obliqueProj_mulVec_eq V_y W_y,
      ← Matrix.add_mulVec, ← obliqueProj_fromCols_eq_add, hproj]

end SlowManifoldTangency

/-! ### 5. Non-Degenerate `Fin 3` to `Fin 1 × Fin 1` Curved Slow-Manifold Witnesses -/

section ConcreteWitness

/-- Non-identity slow trial basis $V_x = [1, 1, 0]^{\mathsf{T}} \in \mathbb{R}^{3 \times 1}$. -/
def witnessVx : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, 0] i

/-- Unfolded definition of `witnessVx`. -/
theorem witnessVx_def : witnessVx = Matrix.of fun i _ ↦ ![1, 1, 0] i := rfl

/-- Non-identity slow test basis $W_x = [1, 0, 1]^{\mathsf{T}} \in \mathbb{R}^{3 \times 1}$. -/
def witnessWx : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 0, 1] i

/-- Unfolded definition of `witnessWx`. -/
theorem witnessWx_def : witnessWx = Matrix.of fun i _ ↦ ![1, 0, 1] i := rfl

/-- Non-identity fast trial basis $V_y = [1, 1, -1]^{\mathsf{T}} \in \mathbb{R}^{3 \times 1}$. -/
def witnessVy : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, 1, -1] i

/-- Unfolded definition of `witnessVy`. -/
theorem witnessVy_def : witnessVy = Matrix.of fun i _ ↦ ![1, 1, -1] i := rfl

/-- Non-identity fast test basis $W_y = [1, -1, -1]^{\mathsf{T}} \in \mathbb{R}^{3 \times 1}$. -/
def witnessWy : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ ![1, -1, -1] i

/-- Unfolded definition of `witnessWy`. -/
theorem witnessWy_def : witnessWy = Matrix.of fun i _ ↦ ![1, -1, -1] i := rfl

/-- Full-state parameterized vector field in $\mathbb{R}^3$ whose projection onto the slow–fast
coordinates $(x, y)$ is $\dot{x} = -p x$, $\dot{y} = -y + (p - 2 p^2) x^2$. -/
def witnessFullField (p : ℝ) (q : Fin 3 → ℝ) : Fin 3 → ℝ :=
  witnessVx *ᵥ (-p • (witnessWxᵀ *ᵥ q)) +
    witnessVy *ᵥ (-(witnessWyᵀ *ᵥ q) + (p - 2 * p ^ 2) • fun _ ↦ ((witnessWxᵀ *ᵥ q) 0) ^ 2)

/-- Unfolded definition of `witnessFullField`. -/
theorem witnessFullField_def (p : ℝ) :
    witnessFullField p = fun q ↦
      witnessVx *ᵥ (-p • (witnessWxᵀ *ᵥ q)) +
        witnessVy *ᵥ (-(witnessWyᵀ *ᵥ q) + (p - 2 * p ^ 2) • fun _ ↦ ((witnessWxᵀ *ᵥ q) 0) ^ 2) :=
  rfl

/-- Pointwise evaluation of `witnessFullField`. -/
@[simp, grind =]
theorem witnessFullField_apply (p : ℝ) (q : Fin 3 → ℝ) :
    witnessFullField p q =
      witnessVx *ᵥ (-p • (witnessWxᵀ *ᵥ q)) +
        witnessVy *ᵥ (-(witnessWyᵀ *ᵥ q) + (p - 2 * p ^ 2) • fun _ ↦ ((witnessWxᵀ *ᵥ q) 0) ^ 2) :=
  rfl

/-- Parameterized curved quadratic slow manifold $h(x, p) = p x^2$ on `Fin 1 → ℝ`. -/
def witnessManifold (p : ℝ) (x : Fin 1 → ℝ) : Fin 1 → ℝ := fun _ ↦ p * (x 0) ^ 2

/-- Unfolded definition of `witnessManifold`. -/
theorem witnessManifold_def (p : ℝ) :
    witnessManifold p = fun x _ ↦ p * (x 0) ^ 2 := rfl

/-- Pointwise evaluation of `witnessManifold`. -/
@[simp, grind =]
theorem witnessManifold_apply (p : ℝ) (x : Fin 1 → ℝ) (i : Fin 1) :
    witnessManifold p x i = p * (x 0) ^ 2 := rfl

private lemma witnessVx_ne_witnessWx : witnessVx ≠ witnessWx := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [witnessVx, witnessWx] at h10

private lemma witnessVy_ne_witnessWy : witnessVy ≠ witnessWy := by
  intro h
  have h10 := congrFun (congrFun h 1) 0
  simp [witnessVy, witnessWy] at h10
  norm_num at h10

private lemma witness_obliqueProj_sum_ne_one :
    Matrix.obliqueProj witnessVx witnessWx + Matrix.obliqueProj witnessVy witnessWy ≠ 1 := by
  intro h
  have h01 := congrFun (congrFun h 0) 1
  simp [Matrix.obliqueProj_def, witnessVx, witnessWx, witnessVy, witnessWy,
    Matrix.mul_apply] at h01

/-- Concrete `Fin 3` to `Fin 1 × Fin 1` non-identity biorthogonal split witness satisfying
`IsSlowFastBiorthogonal`, `Matrix.IsBiorthogonalPair` on concatenated columns, and
`Dynamics.IsAmplitudeSplitting`. -/
theorem witness_fin3_isSlowFastBiorthogonal :
    witnessVx ≠ witnessWx ∧
      witnessVy ≠ witnessWy ∧
      Matrix.obliqueProj witnessVx witnessWx + Matrix.obliqueProj witnessVy witnessWy ≠ 1 ∧
      IsSlowFastBiorthogonal witnessVx witnessWx witnessVy witnessWy ∧
      Matrix.IsBiorthogonalPair (Matrix.fromCols witnessVx witnessVy)
        (Matrix.fromCols witnessWx witnessWy) ∧
      IsAmplitudeSplitting (euclideanSlowProj witnessWx) (euclideanSlowIncl witnessVx) := by
  have hsf : IsSlowFastBiorthogonal witnessVx witnessWx witnessVy witnessWy := by
    rw [isSlowFastBiorthogonal_iff, Matrix.isBiorthogonalPair_real_iff,
      Matrix.isBiorthogonalPair_real_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j
      simp [witnessVx, witnessWx, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    · ext i j; fin_cases i; fin_cases j
      simp [witnessVy, witnessWy, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    · ext i j; fin_cases i; fin_cases j
      simp [witnessVx, witnessWy, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    · ext i j; fin_cases i; fin_cases j
      simp [witnessVy, witnessWx, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
  exact ⟨witnessVx_ne_witnessWx, witnessVy_ne_witnessWy, witness_obliqueProj_sum_ne_one, hsf,
    (isSlowFastBiorthogonal_iff_isBiorthogonalPair_fromCols
      witnessVx witnessWx witnessVy witnessWy).mp hsf,
    isAmplitudeSplitting_of_isSlowFastBiorthogonal hsf⟩

private lemma hasFDerivAt_witnessManifold (p : ℝ) (x : Fin 1 → ℝ) :
    HasFDerivAt (witnessManifold p)
      ((2 * p * x 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ)) x := by
  rw [hasFDerivAt_pi']
  intro i
  have hp : HasFDerivAt (fun x' : Fin 1 → ℝ ↦ x' 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hsq := (hp.pow 2).const_smul p
  refine hsq.congr_fderiv ?_
  ext v
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.proj_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma inducedSlowDynamics_witnessFullField (p : ℝ) (x y : Fin 1 → ℝ) :
    inducedSlowDynamics witnessVx witnessVy witnessWx (witnessFullField p) x y = -p • x := by
  have hsf := witness_fin3_isSlowFastBiorthogonal.2.2.2.1
  have hwx : witnessWxᵀ *ᵥ (witnessVx *ᵥ x + witnessVy *ᵥ y) = x := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.isBiorthogonalPair_real_iff.mp hsf.1, hsf.2.2.2,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  have hwy : witnessWyᵀ *ᵥ (witnessVx *ᵥ x + witnessVy *ᵥ y) = y := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hsf.2.2.1, Matrix.isBiorthogonalPair_real_iff.mp hsf.2.1,
      Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  rw [inducedSlowDynamics_apply, witnessFullField, hwx, hwy,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.isBiorthogonalPair_real_iff.mp hsf.1, hsf.2.2.2,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

private lemma inducedFastDynamics_witnessFullField (p : ℝ) (x y : Fin 1 → ℝ) :
    inducedFastDynamics witnessVx witnessVy witnessWy (witnessFullField p) x y =
      -y + (p - 2 * p ^ 2) • fun _ ↦ (x 0) ^ 2 := by
  have hsf := witness_fin3_isSlowFastBiorthogonal.2.2.2.1
  have hwx : witnessWxᵀ *ᵥ (witnessVx *ᵥ x + witnessVy *ᵥ y) = x := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.isBiorthogonalPair_real_iff.mp hsf.1, hsf.2.2.2,
      Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  have hwy : witnessWyᵀ *ᵥ (witnessVx *ᵥ x + witnessVy *ᵥ y) = y := by
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hsf.2.2.1, Matrix.isBiorthogonalPair_real_iff.mp hsf.2.1,
      Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]
  rw [inducedFastDynamics_apply, witnessFullField, hwx, hwy,
    Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    hsf.2.2.1, Matrix.isBiorthogonalPair_real_iff.mp hsf.2.1,
    Matrix.zero_mulVec, Matrix.one_mulVec, zero_add]

/-- Concrete curved quadratic slow-manifold witness on `Fin 3` -> `Fin 1 × Fin 1`: for every
`p : ℝ` and `x₀ : Fin 1 → ℝ`, `witnessManifold p` has vanishing tangency defect for the induced
slow–fast system of `witnessFullField p`, and at `p = 1` the explicit exponential curve in
$\mathbb{R}^3$ solves `IsFullStateSol` globally on the curved manifold `h(x) = x^2`. -/
theorem witness_fin3_curved_slow_manifold :
    (∀ p x y, inducedSlowDynamics witnessVx witnessVy witnessWx (witnessFullField p) x y = -p • x) ∧
      (∀ p x y, inducedFastDynamics witnessVx witnessVy witnessWy (witnessFullField p) x y =
        -y + (p - 2 * p ^ 2) • fun _ ↦ (x 0) ^ 2) ∧
      (∀ p x₀, slowManifoldTangencyDefect
        (inducedSlowDynamics witnessVx witnessVy witnessWx (witnessFullField p))
        (inducedFastDynamics witnessVx witnessVy witnessWy (witnessFullField p))
        (witnessManifold p) x₀ = 0) ∧
      let q_traj : ℝ → Fin 3 → ℝ := fun t ↦
        witnessVx *ᵥ (fun _ ↦ Real.exp (-t)) + witnessVy *ᵥ (fun _ ↦ Real.exp (-2 * t))
      ∀ t : ℝ, IsFullStateSol (witnessFullField 1) q_traj t ∧
        witnessWyᵀ *ᵥ q_traj t = witnessManifold 1 (witnessWxᵀ *ᵥ q_traj t) := by
  refine ⟨inducedSlowDynamics_witnessFullField, inducedFastDynamics_witnessFullField, ?_, ?_⟩
  · intro p x₀
    rw [slowManifoldTangencyDefect_apply, (hasFDerivAt_witnessManifold p x₀).fderiv,
      inducedSlowDynamics_witnessFullField, inducedFastDynamics_witnessFullField]
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp only [witnessManifold, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Pi.zero_apply]
    ring
  · dsimp only
    intro t
    have hsf := witness_fin3_isSlowFastBiorthogonal.2.2.2.1
    let x_traj : ℝ → Fin 1 → ℝ := fun s _ ↦ Real.exp (-s)
    have hx : HasDerivAt x_traj
        (inducedSlowDynamics witnessVx witnessVy witnessWx (witnessFullField 1)
          (x_traj t) (witnessManifold 1 (x_traj t))) t := by
      rw [inducedSlowDynamics_witnessFullField, hasDerivAt_pi]
      intro i
      have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        convert (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t) using 1
        · rfl
        · ring
      simpa [x_traj] using hd
    have htang :
        inducedFastDynamics witnessVx witnessVy witnessWy (witnessFullField 1)
          (x_traj t) (witnessManifold 1 (x_traj t)) =
        ((2 * 1 * x_traj t 0) • ContinuousLinearMap.id ℝ (Fin 1 → ℝ))
          (inducedSlowDynamics witnessVx witnessVy witnessWx (witnessFullField 1)
            (x_traj t) (witnessManifold 1 (x_traj t))) := by
      rw [inducedSlowDynamics_witnessFullField, inducedFastDynamics_witnessFullField]
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      simp only [witnessManifold, Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_apply,
        ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    have hq_eq_pt : ∀ s, witnessVx *ᵥ x_traj s + witnessVy *ᵥ witnessManifold 1 (x_traj s) =
        witnessVx *ᵥ (fun _ ↦ Real.exp (-s)) + witnessVy *ᵥ (fun _ ↦ Real.exp (-2 * s)) := by
      intro s
      have hsq : Real.exp (-s) ^ 2 = Real.exp (-2 * s) := by
        rw [sq, ← Real.exp_add]
        ring_nf
      have hm : witnessManifold 1 (x_traj s) = fun _ ↦ Real.exp (-2 * s) := by
        ext k
        simp only [witnessManifold, x_traj, one_mul, hsq]
      rw [hm]
    have hq_eq : (fun s ↦ witnessVx *ᵥ x_traj s + witnessVy *ᵥ witnessManifold 1 (x_traj s)) =
        fun s ↦ witnessVx *ᵥ (fun _ ↦ Real.exp (-s)) +
          witnessVy *ᵥ (fun _ ↦ Real.exp (-2 * s)) :=
      funext hq_eq_pt
    have hrange_t : ∃ u v, witnessFullField 1
        (witnessVx *ᵥ x_traj t + witnessVy *ᵥ witnessManifold 1 (x_traj t)) =
        witnessVx *ᵥ u + witnessVy *ᵥ v :=
      ⟨_, _, rfl⟩
    obtain ⟨hsol, _, hrec_y⟩ := isFullStateSol_graph_of_tangency hsf hx
      (hasFDerivAt_witnessManifold 1 (x_traj t)) htang hrange_t
    rw [hq_eq] at hsol
    refine ⟨hsol, ?_⟩
    have hrec_x : witnessWxᵀ *ᵥ
        (witnessVx *ᵥ (fun _ ↦ Real.exp (-t)) + witnessVy *ᵥ (fun _ ↦ Real.exp (-2 * t))) =
        fun _ ↦ Real.exp (-t) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
        Matrix.isBiorthogonalPair_real_iff.mp hsf.1, hsf.2.2.2,
        Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
    have hrec_y_t := hrec_y t
    rw [hq_eq_pt t, hrec_x] at hrec_y_t
    rw [hrec_x]
    exact hrec_y_t

/-- Global `Dynamics.IsInvariantSlowManifoldOn` instantiation on `Set.univ` for the concrete
`Fin 3` oblique split and curved quadratic manifold. -/
theorem witness_fin3_isInvariantSlowManifoldOn :
    IsInvariantSlowManifoldOn (euclideanSlowProj witnessWx) (euclideanSlowIncl witnessVx)
      (fun qp : EuclideanSpace ℝ (Fin 3) × ℝ ↦ WithLp.toLp 2 (witnessFullField qp.2 qp.1.ofLp))
      Set.univ
      (fun xp : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        WithLp.toLp 2 (witnessVx *ᵥ xp.1.ofLp + witnessVy *ᵥ witnessManifold xp.2 xp.1.ofLp))
      (fun xp : EuclideanSpace ℝ (Fin 1) × ℝ ↦
        WithLp.toLp 2 (inducedSlowDynamics witnessVx witnessVy witnessWx
          (witnessFullField xp.2) xp.1.ofLp (witnessManifold xp.2 xp.1.ofLp))) := by
  have hbase := @isInvariantSlowManifoldOn_of_split_tangency 3 1 1
    witnessVx witnessWx witnessVy witnessWy witness_fin3_isSlowFastBiorthogonal.2.2.2.1
    ℝ _ (fun q p ↦ witnessFullField p q) (fun x p ↦ witnessManifold p x) Set.univ
    (fun x _ ↦ ⟨by ext i; simp [witnessManifold], by
      rw [inducedSlowDynamics_witnessFullField]; simp⟩)
    (fun x p _ ↦ (hasFDerivAt_witnessManifold p x.ofLp).differentiableAt)
    (fun x p _ ↦ witness_fin3_curved_slow_manifold.2.2.1 p x.ofLp)
    (fun x p _ ↦ ⟨Sum.elim (-p • (witnessWxᵀ *ᵥ (witnessVx *ᵥ x.ofLp + witnessVy *ᵥ
        witnessManifold p x.ofLp)))
      (-(witnessWyᵀ *ᵥ (witnessVx *ᵥ x.ofLp + witnessVy *ᵥ witnessManifold p x.ofLp)) +
        (p - 2 * p ^ 2) • fun _ ↦
          ((witnessWxᵀ *ᵥ (witnessVx *ᵥ x.ofLp + witnessVy *ᵥ
            witnessManifold p x.ofLp)) 0) ^ 2), by
      rw [Matrix.fromCols_mulVec_sumElim, witnessFullField]⟩)
  exact hbase

/-- Non-tautology witness for `slowManifoldTangencyDefect`: the flat manifold `h = 0`
has nonzero tangency defect `![-1] ≠ 0` at `x₀ = ![1]` for `witnessFullField 1`. -/
theorem witness_fin3_flat_manifold_not_tangent :
    slowManifoldTangencyDefect
        (inducedSlowDynamics witnessVx witnessVy witnessWx (witnessFullField 1))
        (inducedFastDynamics witnessVx witnessVy witnessWy (witnessFullField 1))
        0 ![1] ≠ 0 := by
  intro h0
  rw [slowManifoldTangencyDefect_apply, inducedFastDynamics_witnessFullField] at h0
  have hval := congrFun h0 0
  have h0f : fderiv ℝ (0 : (Fin 1 → ℝ) → Fin 1 → ℝ) ![1] = 0 := by
    change fderiv ℝ (fun _ : Fin 1 → ℝ ↦ (0 : Fin 1 → ℝ)) ![1] = 0
    exact fderiv_const_apply (0 : Fin 1 → ℝ)
  rw [h0f] at hval
  simp only [zero_apply, sub_zero, Pi.zero_apply, neg_zero, zero_add,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, one_pow, mul_one] at hval
  norm_num at hval

end ConcreteWitness

end Papers.arxiv_2507_00747
