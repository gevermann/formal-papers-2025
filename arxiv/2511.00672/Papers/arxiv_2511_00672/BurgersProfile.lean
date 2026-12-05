module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jun Eshima, Luc Deike, Howard A. Stone,
   "Similarity Solutions of Shock Formation for First-order Strictly Hyperbolic Systems",
   arXiv:2511.00672, https://arxiv.org/abs/2511.00672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.ConservationLaw
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Burgers Shock-Frame Similarity Profile

This module formalizes the self-similar Burgers background of Eshima, Deike, and Stone
(`arXiv:2511.00672`, Section 2 and the large-`|ξ|` asymptotic in Section 4.3).

## Main declarations

* `Papers.arxiv_2511_00672.IsBurgersSol` and `Papers.arxiv_2511_00672.isBurgersSol_iff_tauCeti`:
  classical solutions of the inviscid Burgers equation $\partial_t u + u\,\partial_x u = 0$ in
  $(x, t)$ coordinates, linked to `TauCeti.PDE.IsQuasilinearTransportSolution` for
  `TauCeti.PDE.burgersFlux`.
* `Papers.arxiv_2511_00672.IsScalarAdvectionSol` and
  `Papers.arxiv_2511_00672.isScalarAdvectionSol_travelingWave`: scalar linear advection equation
  $\partial_t u + u_*\,\partial_x u = 0$ solved by traveling waves $f(x - u_* t)$.
* `Papers.arxiv_2511_00672.IsBurgersShockFrameSol`,
  `Papers.arxiv_2511_00672.burgersShockFrame`, and
  `Papers.arxiv_2511_00672.isBurgersShockFrameSol_iff_isBurgersSol`: shock-frame change of
  variables $(\overline{x}, \tau) = (x - x_* + u_*(t_* - t), t_* - t)$ transforming
  $\partial_t u + u\,\partial_x u = 0$ into $\partial_\tau u' - u'\,\partial_{\overline{x}} u' = 0$.
* `Papers.arxiv_2511_00672.IsBurgersSimilarityODE`,
  `Papers.arxiv_2511_00672.burgersAnsatz`, and
  `Papers.arxiv_2511_00672.isBurgersShockFrameSol_burgersAnsatz_iff`: reduction of the
  self-similar ansatz $u'(\overline{x}, \tau) = \tau^{\alpha - 1} F(\overline{x}\tau^{-\alpha})$
  to the scaling ODE $(\alpha - 1) F - \alpha \xi F' - F F' = 0$, together with the $\alpha = 1$
  blow-up profile $F(\xi) = -\xi$, general $\alpha \neq 1$ positive-branch implicit differentiation,
  the smooth odd-power family `oddPowerProfile`, and sharpness witnesses for $K < 0$ and even $m$.
* `Papers.arxiv_2511_00672.cubicProfile` and `Papers.arxiv_2511_00672.burgersSimilarity`:
  the canonical cubic similarity profile $-\xi = F + K F^3$ ($K > 0$, $\alpha = 3/2$), its
  $C^\infty$ regularity, exact first and second derivatives, and the Burgers shock similarity
  solution on $\{t < t_*\}$.
* `Papers.arxiv_2511_00672.signedCbrt`,
  `Papers.arxiv_2511_00672.tendsto_cubicProfile_div_signedCbrt`, and
  `Papers.arxiv_2511_00672.not_tendsto_cubicProfile_eight_div_neg_rpow_one`:
  exact large-`$|\xi|$` asymptotic $F(\xi) \sim (-\xi / K)^{1/3}$ and disproof of the omitted
  $K^{-1/3}$ prefactor at `main.tex` line 225.

## Source correspondence

* `main.tex`, Section 2 (`subsec:background`, lines 78–115):
  `eq:burger`, `eq:advection`, `eq:burgers_shockframe`, `eq:ansatz_burgers`, `eq:burgersODE`, and
  the $\alpha = 3/2$ cubic profile and similarity solution.
* `main.tex`, Section 4.3 (`subsec:matching`, line 225):
  large-`$|\xi|$` asymptotic of the cubic profile $F$.

## Formalization Notes

* At `main.tex` line 225 (`subsec:matching`), the asymptotic for the cubic profile satisfying
  $-\xi = F + K F^3$ ($K > 0$) is stated as $F(\xi) \sim -\xi^{1/3}$ for $|\xi|$ large, omitting
  the factor $K^{-1/3}$. Theorem `tendsto_cubicProfile_div_signedCbrt` proves the exact
  asymptotic $F(\xi) / \mathrm{sgn}(-\xi/K)|-\xi/K|^{1/3} \to 1$ as $|\xi| \to \infty$, and
  `tendsto_cubicProfile_eight_div_neg_rpow_atTop` /
  `not_tendsto_cubicProfile_eight_div_neg_rpow_one` give an explicit counterexample at $K = 8$
  where $F(\xi) / (-\xi^{1/3}) \to 1/2 \neq 1$ as $\xi \to +\infty$.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2511_00672

/-! ### 1. Inviscid Burgers, linear advection, and shock-frame coordinates -/

section BurgersAndShockFrame

/-- A function `u : ℝ × ℝ → ℝ` (with arguments `(x, t)`) is a classical solution of the inviscid
Burgers equation `∂_t u + u ∂_x u = 0` on `U ⊆ ℝ × ℝ` if at every `(x, t) ∈ U` the spatial and
temporal slices `y ↦ u (y, t)` and `s ↦ u (x, s)` are differentiable and satisfy
`∂_t u (x, t) + u (x, t) * ∂_x u (x, t) = 0`. -/
def IsBurgersSol (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ U,
    DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
      deriv (fun s ↦ u (p.1, s)) p.2 + u p * deriv (fun y ↦ u (y, p.2)) p.1 = 0

/-- Definitional unfolding of `IsBurgersSol`. -/
@[grind =]
theorem isBurgersSol_iff {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsBurgersSol U u ↔
      ∀ p ∈ U,
        DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
          deriv (fun s ↦ u (p.1, s)) p.2 + u p * deriv (fun y ↦ u (y, p.2)) p.1 = 0 :=
  Iff.rfl

/-- Domain monotonicity for classical solutions of the inviscid Burgers equation. -/
theorem IsBurgersSol.mono {U₁ U₂ : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ}
    (h : IsBurgersSol U₂ u) (hU : U₁ ⊆ U₂) : IsBurgersSol U₁ u :=
  fun p hp ↦ h p (hU hp)

/-- Equivalence between `IsBurgersSol` in `(x, t)` coordinates on a product domain `Ω ×ˢ I` and
`TauCeti.PDE.IsQuasilinearTransportSolution TauCeti.PDE.burgersFlux I Ω` in `(t, x)` coordinates. -/
theorem isBurgersSol_iff_tauCeti {Ω I : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsBurgersSol (Ω ×ˢ I) u ↔
      TauCeti.PDE.IsQuasilinearTransportSolution
        TauCeti.PDE.burgersFlux I Ω (fun q ↦ u (q.2, q.1)) := by
  rw [TauCeti.PDE.isQuasilinearTransportSolution_iff]
  constructor
  · intro h t ht x hx
    obtain ⟨hx_diff, ht_diff, hpde⟩ := h (x, t) ⟨hx, ht⟩
    refine ⟨ht_diff, hx_diff, TauCeti.PDE.differentiable_burgersFlux (u (x, t)), ?_⟩
    rwa [TauCeti.PDE.deriv_burgersFlux]
  · intro h p hp
    rcases p with ⟨x, t⟩
    obtain ⟨ht_diff, hx_diff, _, hpde⟩ := h t hp.2 x hp.1
    rw [TauCeti.PDE.deriv_burgersFlux] at hpde
    exact ⟨hx_diff, ht_diff, hpde⟩

/-- A function `u : ℝ × ℝ → ℝ` (with arguments `(x, t)`) solves the scalar linear advection
equation `∂_t u + uStar ∂_x u = 0` on `U ⊆ ℝ × ℝ` if at every `(x, t) ∈ U` its spatial and
temporal slices are differentiable and satisfy `∂_t u (x, t) + uStar * ∂_x u (x, t) = 0`. -/
def IsScalarAdvectionSol (uStar : ℝ) (U : Set (ℝ × ℝ)) (u : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ U,
    DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
      deriv (fun s ↦ u (p.1, s)) p.2 + uStar * deriv (fun y ↦ u (y, p.2)) p.1 = 0

/-- Definitional unfolding of `IsScalarAdvectionSol`. -/
@[grind =]
theorem isScalarAdvectionSol_iff {uStar : ℝ} {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} :
    IsScalarAdvectionSol uStar U u ↔
      ∀ p ∈ U,
        DifferentiableAt ℝ (fun y ↦ u (y, p.2)) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ u (p.1, s)) p.2 ∧
          deriv (fun s ↦ u (p.1, s)) p.2 + uStar * deriv (fun y ↦ u (y, p.2)) p.1 = 0 :=
  Iff.rfl

/-- Equivalence between `IsScalarAdvectionSol` on `Ω ×ˢ I` and
`TauCeti.PDE.IsQuasilinearTransportSolution (fun v ↦ uStar * v) I Ω`. -/
theorem isScalarAdvectionSol_iff_tauCeti {uStar : ℝ} {Ω I : Set ℝ} {u : ℝ × ℝ → ℝ} :
    IsScalarAdvectionSol uStar (Ω ×ˢ I) u ↔
      TauCeti.PDE.IsQuasilinearTransportSolution
        (fun v ↦ uStar * v) I Ω (fun q ↦ u (q.2, q.1)) := by
  have hflux : ∀ v : ℝ, HasDerivAt (fun w : ℝ ↦ uStar * w) uStar v := fun v ↦
    ((hasDerivAt_id v).const_mul uStar).congr_deriv (by ring)
  rw [TauCeti.PDE.isQuasilinearTransportSolution_iff]
  constructor
  · intro h t ht x hx
    obtain ⟨hx_diff, ht_diff, hpde⟩ := h (x, t) ⟨hx, ht⟩
    refine ⟨ht_diff, hx_diff, (hflux (u (x, t))).differentiableAt, ?_⟩
    rwa [(hflux (u (x, t))).deriv]
  · intro h p hp
    rcases p with ⟨x, t⟩
    obtain ⟨ht_diff, hx_diff, _, hpde⟩ := h t hp.2 x hp.1
    rw [(hflux (u (x, t))).deriv] at hpde
    exact ⟨hx_diff, ht_diff, hpde⟩

/-- Every differentiable traveling wave `u(x, t) = f(x - uStar * t)` solves the scalar linear
advection equation `∂_t u + uStar ∂_x u = 0`. -/
theorem isScalarAdvectionSol_travelingWave {uStar : ℝ} {U : Set (ℝ × ℝ)} {f : ℝ → ℝ}
    (hf : ∀ p ∈ U, DifferentiableAt ℝ f (p.1 - uStar * p.2)) :
    IsScalarAdvectionSol uStar U (fun p ↦ f (p.1 - uStar * p.2)) := by
  intro p hp
  have hdf := (hf p hp).hasDerivAt
  have hx : HasDerivAt (fun y ↦ f (y - uStar * p.2)) (deriv f (p.1 - uStar * p.2) * 1) p.1 :=
    hdf.comp p.1 ((hasDerivAt_id p.1).sub_const (uStar * p.2))
  have ht : HasDerivAt (fun s ↦ f (p.1 - uStar * s))
      (deriv f (p.1 - uStar * p.2) * (-uStar)) p.2 := by
    have hs : HasDerivAt (fun s : ℝ ↦ p.1 - uStar * s) (-uStar) p.2 :=
      (((hasDerivAt_id p.2).const_mul uStar).const_sub p.1).congr_deriv (by ring)
    exact hdf.comp p.2 hs
  refine ⟨hx.differentiableAt, ht.differentiableAt, ?_⟩
  rw [ht.deriv, hx.deriv]
  ring

/-- A function `u' : ℝ × ℝ → ℝ` (with arguments `(xbar, τ)`) solves the shock-frame Burgers
equation `∂_τ u' - u' ∂_{xbar} u' = 0` on `V ⊆ ℝ × ℝ` if its spatial and temporal slices are
differentiable and satisfy `∂_τ u' (xbar, τ) - u' (xbar, τ) * ∂_{xbar} u' (xbar, τ) = 0`. -/
def IsBurgersShockFrameSol (V : Set (ℝ × ℝ)) (u' : ℝ × ℝ → ℝ) : Prop :=
  ∀ p ∈ V,
    DifferentiableAt ℝ (fun y ↦ u' (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ u' (p.1, s)) p.2 ∧
      deriv (fun s ↦ u' (p.1, s)) p.2 - u' p * deriv (fun y ↦ u' (y, p.2)) p.1 = 0

/-- Definitional unfolding of `IsBurgersShockFrameSol`. -/
@[grind =]
theorem isBurgersShockFrameSol_iff {V : Set (ℝ × ℝ)} {u' : ℝ × ℝ → ℝ} :
    IsBurgersShockFrameSol V u' ↔
      ∀ p ∈ V,
        DifferentiableAt ℝ (fun y ↦ u' (y, p.2)) p.1 ∧
          DifferentiableAt ℝ (fun s ↦ u' (p.1, s)) p.2 ∧
          deriv (fun s ↦ u' (p.1, s)) p.2 - u' p * deriv (fun y ↦ u' (y, p.2)) p.1 = 0 :=
  Iff.rfl

/-- Domain monotonicity for shock-frame Burgers solutions. -/
theorem IsBurgersShockFrameSol.mono {V₁ V₂ : Set (ℝ × ℝ)} {u' : ℝ × ℝ → ℝ}
    (h : IsBurgersShockFrameSol V₂ u') (hV : V₁ ⊆ V₂) : IsBurgersShockFrameSol V₁ u' :=
  fun p hp ↦ h p (hV hp)

/-- Shock-frame change of variables `u'(xbar, τ) = u(xStar + xbar - uStar * τ, tStar - τ) - uStar`
corresponding to `xbar = x - xStar + uStar * τ` and `τ = tStar - t`. -/
def burgersShockFrame (u : ℝ × ℝ → ℝ) (uStar xStar tStar : ℝ) (p : ℝ × ℝ) : ℝ :=
  u (xStar + p.1 - uStar * p.2, tStar - p.2) - uStar

/-- Evaluation formula for `burgersShockFrame`. -/
@[simp, grind =]
theorem burgersShockFrame_apply (u : ℝ × ℝ → ℝ) (uStar xStar tStar : ℝ) (p : ℝ × ℝ) :
    burgersShockFrame u uStar xStar tStar p =
      u (xStar + p.1 - uStar * p.2, tStar - p.2) - uStar :=
  rfl

private lemma burgersShockFrame_pointwise {u : ℝ × ℝ → ℝ} {uStar xStar tStar : ℝ} {p : ℝ × ℝ}
    (hu : DifferentiableAt ℝ u (xStar + p.1 - uStar * p.2, tStar - p.2)) :
    let q : ℝ × ℝ := (xStar + p.1 - uStar * p.2, tStar - p.2)
    let u' : ℝ × ℝ → ℝ := burgersShockFrame u uStar xStar tStar
    DifferentiableAt ℝ (fun y ↦ u' (y, p.2)) p.1 ∧
      DifferentiableAt ℝ (fun s ↦ u' (p.1, s)) p.2 ∧
      DifferentiableAt ℝ (fun y ↦ u (y, q.2)) q.1 ∧
      DifferentiableAt ℝ (fun s ↦ u (q.1, s)) q.2 ∧
      deriv (fun s ↦ u' (p.1, s)) p.2 - u' p * deriv (fun y ↦ u' (y, p.2)) p.1 =
        -(deriv (fun s ↦ u (q.1, s)) q.2 + u q * deriv (fun y ↦ u (y, q.2)) q.1) := by
  intro q u'
  have hγ1 : HasDerivAt (fun y : ℝ ↦ (xStar + y - uStar * p.2, tStar - p.2)) (1, 0) p.1 := by
    have hfst : HasDerivAt (fun y : ℝ ↦ xStar + y - uStar * p.2) 1 p.1 :=
      (((hasDerivAt_id p.1).const_add xStar).sub_const (uStar * p.2)).congr_deriv (by ring)
    exact hfst.prodMk (hasDerivAt_const p.1 (tStar - p.2))
  have hγ2 : HasDerivAt (fun s : ℝ ↦ (xStar + p.1 - uStar * s, tStar - s)) (-uStar, -1) p.2 := by
    have hfst : HasDerivAt (fun s : ℝ ↦ xStar + p.1 - uStar * s) (-uStar) p.2 :=
      (((hasDerivAt_id p.2).const_mul uStar).const_sub (xStar + p.1)).congr_deriv (by ring)
    have hsnd : HasDerivAt (fun s : ℝ ↦ tStar - s) (-1) p.2 :=
      ((hasDerivAt_id p.2).const_sub tStar).congr_deriv (by ring)
    exact hfst.prodMk hsnd
  have hu'1 : HasDerivAt (fun y ↦ u' (y, p.2)) (fderiv ℝ u q (1, 0)) p.1 :=
    (hu.hasFDerivAt.comp_hasDerivAt p.1 hγ1).sub_const uStar
  have hu'2 : HasDerivAt (fun s ↦ u' (p.1, s)) (fderiv ℝ u q (-uStar, -1)) p.2 :=
    (hu.hasFDerivAt.comp_hasDerivAt p.2 hγ2).sub_const uStar
  have hu1 : HasDerivAt (fun y ↦ u (y, q.2)) (fderiv ℝ u q (1, 0)) q.1 :=
    hu.hasFDerivAt.comp_hasDerivAt q.1 ((hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2))
  have hu2 : HasDerivAt (fun s ↦ u (q.1, s)) (fderiv ℝ u q (0, 1)) q.2 :=
    hu.hasFDerivAt.comp_hasDerivAt q.2 ((hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2))
  have hdecomp :
      ((-uStar : ℝ), (-1 : ℝ)) = (-uStar) • ((1 : ℝ), 0) + (-1 : ℝ) • (0, (1 : ℝ)) := by
    ext <;> simp
  have hlin : fderiv ℝ u q (-uStar, -1) = -uStar * fderiv ℝ u q (1, 0) - fderiv ℝ u q (0, 1) := by
    rw [hdecomp, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨hu'1.differentiableAt, hu'2.differentiableAt, hu1.differentiableAt,
    hu2.differentiableAt, ?_⟩
  rw [hu'2.deriv, hu'1.deriv, hu2.deriv, hu1.deriv, hlin]
  dsimp [u', burgersShockFrame, q]
  ring

/-- Shock-frame invariance of the inviscid Burgers equation: if `u` is Fréchet differentiable on
`U ⊆ ℝ × ℝ`, then `burgersShockFrame u uStar xStar tStar` satisfies `∂_τ u' - u' ∂_{xbar} u' = 0`
on `{p | (xStar + p.1 - uStar * p.2, tStar - p.2) ∈ U}` if and only if `u` satisfies
`∂_t u + u ∂_x u = 0` on `U`. -/
theorem isBurgersShockFrameSol_iff_isBurgersSol
    {U : Set (ℝ × ℝ)} {u : ℝ × ℝ → ℝ} {uStar xStar tStar : ℝ}
    (hu : ∀ q ∈ U, DifferentiableAt ℝ u q) :
    IsBurgersShockFrameSol
        {p : ℝ × ℝ | (xStar + p.1 - uStar * p.2, tStar - p.2) ∈ U}
        (burgersShockFrame u uStar xStar tStar) ↔
      IsBurgersSol U u := by
  constructor
  · intro h q hq
    let p : ℝ × ℝ := (q.1 - xStar + uStar * (tStar - q.2), tStar - q.2)
    have hq_eq : (xStar + p.1 - uStar * p.2, tStar - p.2) = q := by
      ext <;> dsimp [p] <;> ring
    have hp_mem : p ∈ {p : ℝ × ℝ | (xStar + p.1 - uStar * p.2, tStar - p.2) ∈ U} := by
      simpa [hq_eq] using hq
    obtain ⟨_, _, hpde'⟩ := h p hp_mem
    obtain ⟨_, _, hu1, hu2, hrel⟩ :=
      burgersShockFrame_pointwise (u := u) (uStar := uStar) (xStar := xStar) (tStar := tStar)
        (p := p) (by simpa [hq_eq] using hu q hq)
    rw [hq_eq] at hu1 hu2 hrel
    refine ⟨hu1, hu2, ?_⟩
    linarith
  · intro h p hp
    obtain ⟨hu'1, hu'2, _, _, hrel⟩ :=
      burgersShockFrame_pointwise (u := u) (uStar := uStar) (xStar := xStar) (tStar := tStar)
        (p := p) (hu _ hp)
    obtain ⟨_, _, hpde⟩ := h _ hp
    refine ⟨hu'1, hu'2, ?_⟩
    linarith

end BurgersAndShockFrame

/-! ### 2. Self-similar Burgers ansatz, scaling ODE, and odd-power smooth family -/

section SimilarityODE

/-- A function `F : ℝ → ℝ` satisfies the Burgers similarity ODE with scaling exponent `α` if `F`
is differentiable on `ℝ` and `(α - 1) * F ξ - α * ξ * F' ξ - F ξ * F' ξ = 0` for all `ξ ∈ ℝ`. -/
def IsBurgersSimilarityODE (α : ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ ξ, DifferentiableAt ℝ F ξ ∧ (α - 1) * F ξ - α * ξ * deriv F ξ - F ξ * deriv F ξ = 0

/-- Local version of `IsBurgersSimilarityODE` on a subset `S ⊆ ℝ`. -/
def IsBurgersSimilarityODEOn (α : ℝ) (S : Set ℝ) (F : ℝ → ℝ) : Prop :=
  ∀ ξ ∈ S, DifferentiableAt ℝ F ξ ∧ (α - 1) * F ξ - α * ξ * deriv F ξ - F ξ * deriv F ξ = 0

/-- Definitional unfolding of `IsBurgersSimilarityODE`. -/
@[grind =]
theorem isBurgersSimilarityODE_iff {α : ℝ} {F : ℝ → ℝ} :
    IsBurgersSimilarityODE α F ↔
      ∀ ξ, DifferentiableAt ℝ F ξ ∧ (α - 1) * F ξ - α * ξ * deriv F ξ - F ξ * deriv F ξ = 0 :=
  Iff.rfl

/-- Definitional unfolding of `IsBurgersSimilarityODEOn`. -/
@[grind =]
theorem isBurgersSimilarityODEOn_iff {α : ℝ} {S : Set ℝ} {F : ℝ → ℝ} :
    IsBurgersSimilarityODEOn α S F ↔
      ∀ ξ ∈ S, DifferentiableAt ℝ F ξ ∧
        (α - 1) * F ξ - α * ξ * deriv F ξ - F ξ * deriv F ξ = 0 :=
  Iff.rfl

/-- Self-similar Burgers shock-frame ansatz `u'(xbar, τ) = τ ^ (α - 1) * F(xbar * τ ^ (-α))`. -/
def burgersAnsatz (α : ℝ) (F : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.2 ^ (α - 1) * F (p.1 * p.2 ^ (-α))

/-- Evaluation formula for `burgersAnsatz`. -/
@[simp, grind =]
theorem burgersAnsatz_apply (α : ℝ) (F : ℝ → ℝ) (p : ℝ × ℝ) :
    burgersAnsatz α F p = p.2 ^ (α - 1) * F (p.1 * p.2 ^ (-α)) :=
  rfl

private lemma hasDerivAt_burgersAnsatz_xbar {α : ℝ} {F : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.2) (hF : DifferentiableAt ℝ F (p.1 * p.2 ^ (-α))) :
    HasDerivAt (fun y ↦ burgersAnsatz α F (y, p.2))
      (p.2 ^ (-1 : ℝ) * deriv F (p.1 * p.2 ^ (-α))) p.1 := by
  have harg : HasDerivAt (fun y : ℝ ↦ y * p.2 ^ (-α)) (p.2 ^ (-α)) p.1 := by
    simpa using (hasDerivAt_id p.1).mul_const (p.2 ^ (-α))
  have hcomp := (hF.hasDerivAt.comp p.1 harg).const_mul (p.2 ^ (α - 1))
  refine hcomp.congr_deriv ?_
  have hpow : p.2 ^ (α - 1) * p.2 ^ (-α) = p.2 ^ (-1 : ℝ) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  calc p.2 ^ (α - 1) * (deriv F (p.1 * p.2 ^ (-α)) * p.2 ^ (-α))
      = (p.2 ^ (α - 1) * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α)) := by ring
    _ = p.2 ^ (-1 : ℝ) * deriv F (p.1 * p.2 ^ (-α)) := by rw [hpow]

private lemma hasDerivAt_burgersAnsatz_tau {α : ℝ} {F : ℝ → ℝ} {p : ℝ × ℝ}
    (hp : 0 < p.2) (hF : DifferentiableAt ℝ F (p.1 * p.2 ^ (-α))) :
    HasDerivAt (fun s ↦ burgersAnsatz α F (p.1, s))
      (p.2 ^ (α - 2) *
        ((α - 1) * F (p.1 * p.2 ^ (-α)) -
          α * (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α)))) p.2 := by
  have hpow1 : HasDerivAt (fun s : ℝ ↦ s ^ (α - 1)) ((α - 1) * p.2 ^ (α - 2)) p.2 := by
    have h := (hasDerivAt_id p.2).rpow_const (p := α - 1) (Or.inl hp.ne')
    refine h.congr_deriv ?_
    dsimp
    rw [show α - 1 - 1 = α - 2 by ring]
    ring
  have hpow2 : HasDerivAt (fun s : ℝ ↦ s ^ (-α)) ((-α) * p.2 ^ (-α - 1)) p.2 := by
    have h := (hasDerivAt_id p.2).rpow_const (p := -α) (Or.inl hp.ne')
    refine h.congr_deriv ?_
    dsimp
    ring
  have hFcomp : HasDerivAt (fun s ↦ F (p.1 * s ^ (-α)))
      (deriv F (p.1 * p.2 ^ (-α)) * (p.1 * ((-α) * p.2 ^ (-α - 1)))) p.2 :=
    hF.hasDerivAt.comp p.2 (hpow2.const_mul p.1)
  have hprod := hpow1.fun_mul hFcomp
  refine hprod.congr_deriv ?_
  have hrpow : p.2 ^ (α - 1) * p.2 ^ (-α - 1) = p.2 ^ (α - 2) * p.2 ^ (-α) := by
    rw [← Real.rpow_add hp, ← Real.rpow_add hp]
    congr 1
    ring
  calc (α - 1) * p.2 ^ (α - 2) * F (p.1 * p.2 ^ (-α)) +
        p.2 ^ (α - 1) * (deriv F (p.1 * p.2 ^ (-α)) * (p.1 * ((-α) * p.2 ^ (-α - 1))))
      = p.2 ^ (α - 2) * ((α - 1) * F (p.1 * p.2 ^ (-α))) -
          α * p.1 * (p.2 ^ (α - 1) * p.2 ^ (-α - 1)) * deriv F (p.1 * p.2 ^ (-α)) := by ring
    _ = p.2 ^ (α - 2) *
          ((α - 1) * F (p.1 * p.2 ^ (-α)) -
            α * (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α))) := by
        rw [hrpow]
        ring

/-- Pointwise PDE-to-ODE equivalence for `burgersAnsatz`: at any `p = (xbar, τ)` with `τ > 0`
where `F` is differentiable at `ξ = xbar * τ ^ (-α)`, `burgersAnsatz α F` solves the shock-frame
Burgers equation at `p` if and only if `F` satisfies the similarity ODE at `ξ`. -/
theorem isBurgersShockFrameSol_burgersAnsatz_iff
    {α : ℝ} {F : ℝ → ℝ} {p : ℝ × ℝ} (hp : 0 < p.2)
    (hF : DifferentiableAt ℝ F (p.1 * p.2 ^ (-α))) :
    IsBurgersShockFrameSol {p} (burgersAnsatz α F) ↔
      (α - 1) * F (p.1 * p.2 ^ (-α)) -
        α * (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α)) -
        F (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α)) = 0 := by
  have hx := hasDerivAt_burgersAnsatz_xbar (α := α) hp hF
  have ht := hasDerivAt_burgersAnsatz_tau (α := α) hp hF
  have hpow : p.2 ^ (α - 1) * p.2 ^ (-1 : ℝ) = p.2 ^ (α - 2) := by
    rw [← Real.rpow_add hp]
    congr 1
    ring
  have hres : deriv (fun s ↦ burgersAnsatz α F (p.1, s)) p.2 -
      burgersAnsatz α F p * deriv (fun y ↦ burgersAnsatz α F (y, p.2)) p.1 =
      p.2 ^ (α - 2) *
        ((α - 1) * F (p.1 * p.2 ^ (-α)) -
          α * (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α)) -
          F (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α))) := by
    rw [ht.deriv, hx.deriv, burgersAnsatz_apply]
    calc p.2 ^ (α - 2) *
          ((α - 1) * F (p.1 * p.2 ^ (-α)) -
            α * (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α))) -
          p.2 ^ (α - 1) * F (p.1 * p.2 ^ (-α)) *
            (p.2 ^ (-1 : ℝ) * deriv F (p.1 * p.2 ^ (-α)))
        = p.2 ^ (α - 2) *
            ((α - 1) * F (p.1 * p.2 ^ (-α)) -
              α * (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α))) -
            (p.2 ^ (α - 1) * p.2 ^ (-1 : ℝ)) *
              (F (p.1 * p.2 ^ (-α)) * deriv F (p.1 * p.2 ^ (-α))) := by ring
      _ = _ := by rw [hpow]; ring
  have hpos : p.2 ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos hp (α - 2)).ne'
  constructor
  · intro h
    obtain ⟨_, _, hpde⟩ := h p rfl
    rw [hres, mul_eq_zero] at hpde
    exact hpde.resolve_left hpos
  · intro hode q hq
    subst hq
    refine ⟨hx.differentiableAt, ht.differentiableAt, ?_⟩
    rw [hres, hode, mul_zero]

/-- Global upper-half-plane equivalence between shock-frame Burgers solutions of ansatz form
`burgersAnsatz α F` on `{p | 0 < p.2}` and global solutions of `IsBurgersSimilarityODE α F`. -/
theorem isBurgersShockFrameSol_upperHalf_burgersAnsatz_iff {α : ℝ} {F : ℝ → ℝ} :
    IsBurgersShockFrameSol {p : ℝ × ℝ | 0 < p.2} (burgersAnsatz α F) ↔
      IsBurgersSimilarityODE α F := by
  constructor
  · intro h ξ
    have hp : (ξ, (1 : ℝ)) ∈ {p : ℝ × ℝ | 0 < p.2} := by simp
    obtain ⟨hx_diff, _, _⟩ := h (ξ, 1) hp
    have hslice : (fun y : ℝ ↦ burgersAnsatz α F (y, 1)) = F := funext fun y ↦ by
      simp [burgersAnsatz_apply]
    have hF_diff : DifferentiableAt ℝ F ξ := by rwa [hslice] at hx_diff
    have hsing : IsBurgersShockFrameSol {(ξ, (1 : ℝ))} (burgersAnsatz α F) :=
      h.mono (fun _ hq ↦ by rw [hq]; exact hp)
    have hode := (isBurgersShockFrameSol_burgersAnsatz_iff (α := α) (F := F)
      (p := (ξ, 1)) zero_lt_one (by simpa using hF_diff)).mp hsing
    simp only [Real.one_rpow, mul_one] at hode
    exact ⟨hF_diff, hode⟩
  · intro h p hp
    have hF := h (p.1 * p.2 ^ (-α))
    exact (isBurgersShockFrameSol_burgersAnsatz_iff (α := α) (F := F) (p := p) hp hF.1).mpr hF.2
      p rfl

/-- When `α = 1`, the similarity ODE simplifies to `(-ξ - F ξ) * F'(ξ) = 0`. -/
theorem isBurgersSimilarityODE_one_iff {F : ℝ → ℝ} (hF : Differentiable ℝ F) :
    IsBurgersSimilarityODE 1 F ↔ ∀ ξ, (-ξ - F ξ) * deriv F ξ = 0 := by
  refine ⟨fun h ξ ↦ ?_, fun h ξ ↦ ⟨hF ξ, ?_⟩⟩
  · have hξ := (h ξ).2
    linarith [show (1 - 1 : ℝ) * F ξ - 1 * ξ * deriv F ξ - F ξ * deriv F ξ =
      (-ξ - F ξ) * deriv F ξ by ring]
  · linear_combination h ξ

/-- The linear profile `F(ξ) = -ξ` solves the `α = 1` similarity ODE globally. -/
theorem isBurgersSimilarityODE_one_neg :
    IsBurgersSimilarityODE 1 (fun ξ : ℝ ↦ -ξ) := by
  rw [isBurgersSimilarityODE_one_iff (by fun_prop)]
  intro ξ
  ring

/-- Explicit formula for the `α = 1` linear-profile ansatz `u'(Δ, τ) = -Δ / τ` for `τ > 0`. -/
theorem burgersAnsatz_one_neg {Δ τ : ℝ} (hτ : 0 < τ) :
    burgersAnsatz 1 (fun ξ : ℝ ↦ -ξ) (Δ, τ) = -Δ / τ := by
  rw [burgersAnsatz_apply, sub_self, Real.rpow_zero, one_mul, Real.rpow_neg hτ.le,
    Real.rpow_one]
  ring

/-- For `α = 1` and `F(ξ) = -ξ`, at any fixed nonzero offset `Δ ≠ 0`, `|u'(Δ, τ)| → ∞` as
`τ → 0⁺`, so the `α = 1` profile cannot be matched onto a bounded outer region. -/
theorem tendsto_abs_burgersAnsatz_one_neg {Δ : ℝ} (hΔ : Δ ≠ 0) :
    Tendsto (fun τ ↦ |burgersAnsatz 1 (fun ξ : ℝ ↦ -ξ) (Δ, τ)|) (𝓝[>] 0) atTop := by
  have heq : (fun τ ↦ |burgersAnsatz 1 (fun ξ : ℝ ↦ -ξ) (Δ, τ)|) =ᶠ[𝓝[>] 0]
      fun τ ↦ |Δ| * τ⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    rw [burgersAnsatz_one_neg hτ, neg_div, abs_neg, abs_div, abs_of_pos hτ, div_eq_mul_inv]
  refine (Tendsto.const_mul_atTop (abs_pos.mpr hΔ) tendsto_inv_nhdsGT_zero).congr' heq.symm

/-- General `α ≠ 1` positive-branch implicit differentiation: if `F` is differentiable at `ξ` with
`F ξ > 0` and `-x = F x + K * (F x) ^ (α / (α - 1))` holds on a neighborhood of `ξ`, then `F`
satisfies the Burgers similarity ODE at `ξ`. -/
theorem burgersODE_of_rpow_implicit {α K ξ : ℝ} {F : ℝ → ℝ}
    (hα : α ≠ 1) (hF_diff : DifferentiableAt ℝ F ξ) (hF_pos : 0 < F ξ)
    (heq : ∀ᶠ x in 𝓝 ξ, -x = F x + K * F x ^ (α / (α - 1))) :
    (α - 1) * F ξ - α * ξ * deriv F ξ - F ξ * deriv F ξ = 0 := by
  let p : ℝ := α / (α - 1)
  have hα1 : α - 1 ≠ 0 := sub_ne_zero.mpr hα
  have hrpow : HasDerivAt (fun y : ℝ ↦ y ^ p) (p * F ξ ^ (p - 1)) (F ξ) :=
    ((hasDerivAt_id (F ξ)).rpow_const (Or.inl hF_pos.ne')).congr_deriv (by simp)
  have hcomp : HasDerivAt (fun x ↦ F x + K * F x ^ p)
      ((1 + K * p * F ξ ^ (p - 1)) * deriv F ξ) ξ := by
    have h := hF_diff.hasDerivAt.fun_add ((hrpow.comp ξ hF_diff.hasDerivAt).const_mul K)
    refine h.congr_deriv ?_
    ring
  have hneg : HasDerivAt (fun x : ℝ ↦ -x) (-1) ξ := by
    simpa using (hasDerivAt_id ξ).fun_neg
  have heq' : (fun x ↦ F x + K * F x ^ p) =ᶠ[𝓝 ξ] fun x ↦ -x :=
    heq.mono fun x hx ↦ hx.symm
  have hderiv_eq : (1 + K * p * F ξ ^ (p - 1)) * deriv F ξ = -1 :=
    (hcomp.congr_of_eventuallyEq heq'.symm).unique hneg
  have hFpow : F ξ * F ξ ^ (p - 1) = F ξ ^ p := by
    calc F ξ * F ξ ^ (p - 1) = F ξ ^ (1 : ℝ) * F ξ ^ (p - 1) := by rw [Real.rpow_one]
      _ = F ξ ^ (1 + (p - 1)) := (Real.rpow_add hF_pos 1 (p - 1)).symm
      _ = F ξ ^ p := by ring_nf
  have hξ : -ξ = F ξ + K * F ξ ^ p := heq.self_of_nhds
  have hscale : ((α - 1) * F ξ) * ((1 + K * p * F ξ ^ (p - 1)) * deriv F ξ) =
      ((α - 1) * F ξ) * (-1) := by rw [hderiv_eq]
  have hsimp : (α - 1) * F ξ * (1 + K * p * F ξ ^ (p - 1)) = -α * ξ - F ξ := by
    have hp_mul : (α - 1) * p = α := by
      dsimp [p]
      field_simp [hα1]
    calc (α - 1) * F ξ * (1 + K * p * F ξ ^ (p - 1))
        = (α - 1) * F ξ + (α - 1) * p * K * (F ξ * F ξ ^ (p - 1)) := by ring
      _ = (α - 1) * F ξ + α * (K * F ξ ^ p) := by rw [hp_mul, hFpow]; ring
      _ = (α - 1) * F ξ + α * (-ξ - F ξ) := by rw [show K * F ξ ^ p = -ξ - F ξ by linarith]
      _ = -α * ξ - F ξ := by ring
  rw [← mul_assoc, hsimp] at hscale
  linarith

private lemma strictMonoOn_rpow_pos_of_pos {p : ℝ} (hp : 0 < p) :
    StrictMonoOn (fun y : ℝ ↦ y ^ p) (Ici 0) := by
  intro a ha b hb hab
  exact Real.rpow_lt_rpow ha hab hp

/-- Existence and smoothness of the positive implicit branch solving `-ξ = F + K * F ^ (α/(α-1))`
and the Burgers similarity ODE on `(-∞, 0)` for arbitrary `α > 1` and `K > 0`. -/
theorem exists_pos_branch_burgersODE {α K : ℝ} (hα : 1 < α) (hK : 0 < K) :
    ∃ F : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) F (Iio 0) ∧
      IsBurgersSimilarityODEOn α (Iio 0) F ∧
      ∀ ξ < 0, 0 < F ξ ∧ -ξ = F ξ + K * F ξ ^ (α / (α - 1)) := by
  let p : ℝ := α / (α - 1)
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hp_pos : 0 < p := div_pos (lt_trans zero_lt_one hα) hα1
  let f : ℝ → ℝ := fun y ↦ -(y + K * y ^ p)
  have hf_cont : ContinuousOn f (Ici 0) :=
    (continuousOn_id.add (continuousOn_const.mul
      (continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le))).neg
  have hf_anti : StrictAntiOn f (Ici 0) := by
    intro a ha b hb hab
    have hr := (strictMonoOn_rpow_pos_of_pos hp_pos) ha hb hab
    dsimp [f]
    nlinarith
  have hf_zero : f 0 = 0 := by simp [f, hp_pos.ne']
  have hf_top : Tendsto f atTop atBot := by
    refine tendsto_atBot_mono' atTop (f₁ := fun y : ℝ ↦ -y) ?_ tendsto_neg_atTop_atBot
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
    have : 0 ≤ K * y ^ p := mul_nonneg hK.le (Real.rpow_nonneg hy p)
    dsimp [f]
    linarith
  have hex : ∀ ξ < 0, ∃! y : ℝ, 0 < y ∧ f y = ξ := by
    intro ξ hξ
    obtain ⟨M, hM_pos, hM_le⟩ : ∃ M : ℝ, 0 < M ∧ f M ≤ ξ := by
      have hEv := (hf_top.eventually_le_atBot ξ).and (eventually_gt_atTop (0 : ℝ))
      obtain ⟨M, h1, h2⟩ := hEv.exists
      exact ⟨M, h2, h1⟩
    have hmem : ξ ∈ Icc (f M) (f 0) := ⟨hM_le, by simpa [hf_zero] using hξ.le⟩
    have hivt := intermediate_value_Icc' hM_pos.le (hf_cont.mono Icc_subset_Ici_self) hmem
    obtain ⟨y, hy_mem, hy_eq⟩ := hivt
    have hy_pos : 0 < y := lt_of_le_of_ne hy_mem.1 fun h0 ↦ by
      rw [← h0, hf_zero] at hy_eq
      linarith
    refine ⟨y, ⟨hy_pos, hy_eq⟩, fun z hz ↦ ?_⟩
    exact hf_anti.injOn hz.1.le hy_pos.le (hz.2.trans hy_eq.symm)
  let F : ℝ → ℝ := fun ξ ↦ Classical.epsilon fun y ↦ 0 < y ∧ f y = ξ
  have hF_spec : ∀ ξ < 0, 0 < F ξ ∧ f (F ξ) = ξ := fun ξ hξ ↦ by
    obtain ⟨y, hy, _⟩ := hex ξ hξ
    exact Classical.epsilon_spec (p := fun y : ℝ ↦ 0 < y ∧ f y = ξ) ⟨y, hy⟩
  have hF_unique : ∀ {ξ y : ℝ}, ξ < 0 → 0 < y → f y = ξ → F ξ = y := by
    intro ξ y hξ hy hfy
    exact (hex ξ hξ).unique (hF_spec ξ hξ) ⟨hy, hfy⟩
  have hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (Iio 0) := by
    intro ξ hξ
    let y : ℝ := F ξ
    obtain ⟨hy_pos, hy_eq⟩ := hF_spec ξ hξ
    have hcd : ContDiffAt ℝ (⊤ : ℕ∞) f y := by
      have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ z ^ p) y :=
        contDiffAt_id.rpow_const_of_ne hy_pos.ne'
      exact (contDiffAt_id.add (contDiffAt_const.mul hr)).neg
    let d : ℝ := -(1 + K * p * y ^ (p - 1))
    have hd_pos : 0 < 1 + K * p * y ^ (p - 1) := by
      have := Real.rpow_pos_of_pos hy_pos (p - 1)
      positivity
    have hd_ne : d ≠ 0 := by dsimp [d]; linarith
    let L : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun v ↦ d * v
        invFun := fun v ↦ v / d
        left_inv := fun v ↦ by field_simp [hd_ne]
        right_inv := fun v ↦ by field_simp [hd_ne]
        map_add' := fun u v ↦ by ring
        map_smul' := fun c v ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    have hf' : HasFDerivAt f (L : ℝ →L[ℝ] ℝ) y := by
      have hd_deriv : HasDerivAt f d y := by
        have hr : HasDerivAt (fun z : ℝ ↦ z ^ p) (p * y ^ (p - 1)) y :=
          ((hasDerivAt_id y).rpow_const (p := p) (Or.inl hy_pos.ne')).congr_deriv (by simp)
        exact ((hasDerivAt_id y).fun_add (hr.const_mul K)).fun_neg.congr_deriv
          (by dsimp [d]; ring)
      refine hd_deriv.hasFDerivAt.congr_fderiv ?_
      apply ContinuousLinearMap.ext; intro v
      simp [L, smul_eq_mul, mul_comm]
    have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (hcd.localInverse hf' hne) ξ := by
      have h0 := hcd.to_localInverse hf' hne
      rwa [hy_eq] at h0
    have hright : ∀ᶠ z in 𝓝 ξ, f (hcd.localInverse hf' hne z) = z := by
      have h0 := (hcd.hasStrictFDerivAt hf' hne).eventually_right_inverse
      rwa [hy_eq] at h0
    have hloc_pos : ∀ᶠ z in 𝓝 ξ, 0 < hcd.localInverse hf' hne z := by
      have hc := (hinv.continuousAt).eventually (isOpen_Ioi.mem_nhds (by
        have h0 := hcd.localInverse_apply_image hf' hne
        rw [hy_eq] at h0
        simpa [h0] using hy_pos))
      exact hc
    have heq : F =ᶠ[𝓝 ξ] hcd.localInverse hf' hne := by
      filter_upwards [isOpen_Iio.mem_nhds hξ, hright, hloc_pos] with z hz hfz hzp
      exact hF_unique hz hzp hfz
    exact (hinv.congr_of_eventuallyEq heq).contDiffWithinAt
  refine ⟨F, hF_cd, fun ξ hξ ↦ ?_, fun ξ hξ ↦ ?_⟩
  · have hdiff : DifferentiableAt ℝ F ξ :=
      (hF_cd.contDiffAt (isOpen_Iio.mem_nhds hξ)).differentiableAt (by simp)
    have hmem : ∀ᶠ x in 𝓝 ξ, -x = F x + K * F x ^ p := by
      filter_upwards [isOpen_Iio.mem_nhds hξ] with x hx
      have hfx := (hF_spec x hx).2
      dsimp [f] at hfx
      linarith
    exact ⟨hdiff, burgersODE_of_rpow_implicit hα.ne' hdiff (hF_spec ξ hξ).1 hmem⟩
  · obtain ⟨hpos, hfeq⟩ := hF_spec ξ hξ
    dsimp [f] at hfeq
    exact ⟨hpos, by linarith⟩

/-- Forward algebraic map `y ↦ -(y + K * y ^ m)` associated with the odd-power similarity profile.
-/
def oddPowerForward (K : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  -(y + K * y ^ m)

/-- Evaluation formula for `oddPowerForward`. -/
@[simp, grind =]
theorem oddPowerForward_apply (K : ℝ) (m : ℕ) (y : ℝ) :
    oddPowerForward K m y = -(y + K * y ^ m) :=
  rfl

/-- `oddPowerForward K m` is $C^\infty$ on `ℝ`. -/
theorem contDiff_oddPowerForward (K : ℝ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (oddPowerForward K m) := by
  rw [show oddPowerForward K m = fun y ↦ -(y + K * y ^ m) from rfl]
  exact (contDiff_id.add (contDiff_const.mul (contDiff_id.pow m))).neg

/-- Exact derivative of `oddPowerForward K m`. -/
theorem hasDerivAt_oddPowerForward (K : ℝ) (m : ℕ) (y : ℝ) :
    HasDerivAt (oddPowerForward K m) (-(1 + K * (m : ℝ) * y ^ (m - 1))) y := by
  have hd := ((hasDerivAt_id y).fun_add ((hasDerivAt_pow m y).const_mul K)).fun_neg
  refine hd.congr_deriv ?_
  ring

/-- For `K > 0` and odd `m`, the derivative of `oddPowerForward K m` is bounded above by `-1`. -/
theorem deriv_oddPowerForward_le_neg_one {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) (y : ℝ) :
    deriv (oddPowerForward K m) y ≤ -1 := by
  rw [(hasDerivAt_oddPowerForward K m y).deriv]
  have heven : Even (m - 1) := by
    obtain ⟨k, rfl⟩ := hm
    exact ⟨k, by omega⟩
  have hpow : 0 ≤ y ^ (m - 1) := heven.pow_nonneg y
  have hmul : 0 ≤ K * (m : ℝ) * y ^ (m - 1) := by positivity
  linarith

/-- For `K > 0` and odd `m`, `oddPowerForward K m` is strictly decreasing on `ℝ`. -/
theorem strictAnti_oddPowerForward {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) :
    StrictAnti (oddPowerForward K m) := by
  refine strictAnti_of_deriv_neg fun y ↦ ?_
  linarith [deriv_oddPowerForward_le_neg_one hK hm y]

/-- `oddPowerForward K m` is continuous on `ℝ`. -/
theorem continuous_oddPowerForward (K : ℝ) (m : ℕ) :
    Continuous (oddPowerForward K m) :=
  (contDiff_oddPowerForward K m).continuous

/-- For `K > 0`, `oddPowerForward K m y → -∞` as `y → +∞`. -/
theorem tendsto_oddPowerForward_atTop_atBot {K : ℝ} (hK : 0 < K) (m : ℕ) :
    Tendsto (oddPowerForward K m) atTop atBot := by
  refine tendsto_atBot_mono' atTop (f₁ := fun y : ℝ ↦ -y) ?_ tendsto_neg_atTop_atBot
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with y hy
  have : 0 ≤ K * y ^ m := mul_nonneg hK.le (pow_nonneg hy m)
  rw [oddPowerForward_apply]
  linarith

/-- For `K > 0` and odd `m`, `oddPowerForward K m y → +∞` as `y → -∞`. -/
theorem tendsto_oddPowerForward_atBot_atTop {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) :
    Tendsto (oddPowerForward K m) atBot atTop := by
  refine tendsto_atTop_mono' atBot (f₁ := fun y : ℝ ↦ -y) ?_ tendsto_neg_atBot_atTop
  filter_upwards [eventually_le_atBot (0 : ℝ)] with y hy
  have : K * y ^ m ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hK.le (hm.pow_nonpos hy)
  rw [oddPowerForward_apply]
  linarith

/-- For `K > 0` and odd `m`, `oddPowerForward K m` is a bijection `ℝ → ℝ`. -/
theorem bijective_oddPowerForward {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) :
    Function.Bijective (oddPowerForward K m) := by
  refine ⟨(strictAnti_oddPowerForward hK hm).injective, fun ξ ↦ ?_⟩
  have hcont : Continuous (fun y ↦ -oddPowerForward K m y) :=
    (continuous_oddPowerForward K m).neg
  have htop : Tendsto (fun y ↦ -oddPowerForward K m y) atTop atTop :=
    tendsto_neg_atBot_atTop.comp (tendsto_oddPowerForward_atTop_atBot hK m)
  have hbot : Tendsto (fun y ↦ -oddPowerForward K m y) atBot atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_oddPowerForward_atBot_atTop hK hm)
  obtain ⟨y, hy⟩ := hcont.surjective htop hbot (-ξ)
  exact ⟨y, by linarith⟩

/-- Global odd-power similarity profile solving `-(F + K * F ^ m) = ξ` for `K > 0` and odd `m`.
-/
def oddPowerProfile (K : ℝ) (m : ℕ) (ξ : ℝ) : ℝ :=
  Classical.epsilon fun y : ℝ ↦ oddPowerForward K m y = ξ

/-- Defining algebraic identity `-(F + K * F ^ m) = ξ` for `oddPowerProfile`. -/
theorem oddPowerProfile_spec {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) (ξ : ℝ) :
    -(oddPowerProfile K m ξ + K * (oddPowerProfile K m ξ) ^ m) = ξ := by
  obtain ⟨y, hy⟩ := (bijective_oddPowerForward hK hm).surjective ξ
  exact Classical.epsilon_spec (p := fun z ↦ oddPowerForward K m z = ξ) ⟨y, hy⟩

/-- Left-inverse identity `oddPowerProfile K m (-(y + K * y ^ m)) = y`. -/
theorem oddPowerProfile_left_inv {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) (y : ℝ) :
    oddPowerProfile K m (oddPowerForward K m y) = y :=
  (strictAnti_oddPowerForward hK hm).injective
    ((oddPowerProfile_spec hK hm (oddPowerForward K m y)).trans rfl)

/-- Equivalence `oddPowerProfile K m ξ = y ↔ -(y + K * y ^ m) = ξ`. -/
theorem oddPowerProfile_eq_iff {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) {ξ y : ℝ} :
    oddPowerProfile K m ξ = y ↔ -(y + K * y ^ m) = ξ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact oddPowerProfile_spec hK hm ξ
  · rw [← oddPowerForward_apply K m y] at h
    rw [← h, oddPowerProfile_left_inv hK hm y]

/-- `oddPowerProfile K m` is $C^\infty$ on `ℝ` for `K > 0` and odd `m`. -/
theorem contDiff_oddPowerProfile {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) :
    ContDiff ℝ (⊤ : ℕ∞) (oddPowerProfile K m) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  let y : ℝ := oddPowerProfile K m ξ
  have hfy : oddPowerForward K m y = ξ := oddPowerProfile_spec hK hm ξ
  have hcd : ContDiffAt ℝ (⊤ : ℕ∞) (oddPowerForward K m) y :=
    (contDiff_oddPowerForward K m).contDiffAt
  let d : ℝ := -(1 + K * (m : ℝ) * y ^ (m - 1))
  have hd_le : d ≤ -1 := by
    have := deriv_oddPowerForward_le_neg_one hK hm y
    rwa [(hasDerivAt_oddPowerForward K m y).deriv] at this
  have hd_ne : d ≠ 0 := by linarith
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun v ↦ d * v
      invFun := fun v ↦ v / d
      left_inv := fun v ↦ by field_simp [hd_ne]
      right_inv := fun v ↦ by field_simp [hd_ne]
      map_add' := fun u v ↦ by ring
      map_smul' := fun c v ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hf' : HasFDerivAt (oddPowerForward K m) (L : ℝ →L[ℝ] ℝ) y := by
    refine (hasDerivAt_oddPowerForward K m y).hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v
    simp only [ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe,
      smul_eq_mul, L]
    dsimp [d]
    ring
  have hne : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ 0 := by simp
  have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (hcd.localInverse hf' hne) ξ := by
    have h0 := hcd.to_localInverse hf' hne
    rwa [hfy] at h0
  have hright : ∀ᶠ z in 𝓝 ξ, oddPowerForward K m (hcd.localInverse hf' hne z) = z := by
    have h0 := (hcd.hasStrictFDerivAt hf' hne).eventually_right_inverse
    rwa [hfy] at h0
  have heq : oddPowerProfile K m =ᶠ[𝓝 ξ] hcd.localInverse hf' hne :=
    hright.mono fun z hz ↦ (oddPowerProfile_eq_iff hK hm).mpr hz
  exact hinv.congr_of_eventuallyEq heq

/-- Exact derivative of `oddPowerProfile K m`. -/
theorem hasDerivAt_oddPowerProfile {K : ℝ} {m : ℕ} (hK : 0 < K) (hm : Odd m) (ξ : ℝ) :
    HasDerivAt (oddPowerProfile K m)
      (-(1 + K * (m : ℝ) * (oddPowerProfile K m ξ) ^ (m - 1))⁻¹) ξ := by
  let y : ℝ := oddPowerProfile K m ξ
  let D : ℝ := 1 + K * (m : ℝ) * y ^ (m - 1)
  have hD_ge : 1 ≤ D := by
    have := deriv_oddPowerForward_le_neg_one hK hm y
    rw [(hasDerivAt_oddPowerForward K m y).deriv] at this
    dsimp [D]
    linarith
  have hD_ne : D ≠ 0 := by linarith
  have hF_diff : DifferentiableAt ℝ (oddPowerProfile K m) ξ :=
    ((contDiff_oddPowerProfile hK hm).differentiable (by simp)).differentiableAt
  have hcomp := (hasDerivAt_oddPowerForward K m y).comp ξ hF_diff.hasDerivAt
  have hid : (oddPowerForward K m ∘ oddPowerProfile K m) = id :=
    funext (oddPowerProfile_spec hK hm)
  rw [hid] at hcomp
  have h1 := hcomp.unique (hasDerivAt_id ξ)
  have hderiv : deriv (oddPowerProfile K m) ξ = -D⁻¹ := by
    apply eq_of_sub_eq_zero
    have : (-D) * (deriv (oddPowerProfile K m) ξ - (-D⁻¹)) = 0 := by
      have : (-D) * (-D⁻¹) = 1 := by field_simp [hD_ne]
      dsimp [D] at h1 ⊢
      linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exfalso; exact hD_ne (by linarith)
    · exact h0
  exact hderiv ▸ hF_diff.hasDerivAt

/-- For `K > 0`, odd `m`, and `1 < m`, `oddPowerProfile K m` is a global smooth solution of the
Burgers similarity ODE with exponent `α = m / (m - 1)`. -/
theorem isBurgersSimilarityODE_oddPowerProfile {K : ℝ} {m : ℕ}
    (hK : 0 < K) (hm : Odd m) (hm1 : 1 < m) :
    IsBurgersSimilarityODE ((m : ℝ) / ((m : ℝ) - 1)) (oddPowerProfile K m) := by
  intro ξ
  have hF := hasDerivAt_oddPowerProfile hK hm ξ
  refine ⟨hF.differentiableAt, ?_⟩
  rw [hF.deriv]
  have hspec : -(oddPowerProfile K m ξ + K * (oddPowerProfile K m ξ) ^ m) = ξ :=
    oddPowerProfile_spec hK hm ξ
  generalize hy_eq : oddPowerProfile K m ξ = y at hspec ⊢
  let D : ℝ := 1 + K * (m : ℝ) * y ^ (m - 1)
  have hm_ne : (m : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < m := Nat.one_lt_cast.mpr hm1
    linarith
  have hD_ne : D ≠ 0 := by
    have := deriv_oddPowerForward_le_neg_one hK hm y
    rw [(hasDerivAt_oddPowerForward K m y).deriv] at this
    dsimp [D]
    linarith
  have hpow : y * y ^ (m - 1) = y ^ m := by
    have hm_pos : 1 ≤ m := le_of_lt hm1
    calc y * y ^ (m - 1) = y ^ 1 * y ^ (m - 1) := by rw [pow_one]
      _ = y ^ (1 + (m - 1)) := (pow_add y 1 (m - 1)).symm
      _ = y ^ m := by rw [Nat.add_sub_of_le hm_pos]
  rw [← hspec]
  have hLHS : ((m : ℝ) / ((m : ℝ) - 1) - 1) * y -
      (m : ℝ) / ((m : ℝ) - 1) * (-(y + K * y ^ m)) * (-D⁻¹) -
      y * (-D⁻¹) =
      (y * D - (m : ℝ) * (y + K * y ^ m) + ((m : ℝ) - 1) * y) / (((m : ℝ) - 1) * D) := by
    field_simp [hm_ne, hD_ne]
    ring
  rw [show (1 + K * (m : ℝ) * y ^ (m - 1)) = D from rfl, hLHS]
  have hnum : y * D - (m : ℝ) * (y + K * y ^ m) + ((m : ℝ) - 1) * y = 0 := by
    dsimp [D]
    calc y * (1 + K * (m : ℝ) * y ^ (m - 1)) - (m : ℝ) * (y + K * y ^ m) + ((m : ℝ) - 1) * y
        = y + K * (m : ℝ) * (y * y ^ (m - 1)) - (m : ℝ) * (y + K * y ^ m) +
            ((m : ℝ) - 1) * y := by ring
      _ = 0 := by rw [hpow]; ring
  rw [hnum, zero_div]

/-- Sharpness witness (`K < 0`): for negative `K`, the cubic algebraic forward map
`y ↦ -(y + K * y ^ 3)` fails to be injective (giving a multi-valued inverse). -/
theorem not_injective_cubicForward_of_neg {K : ℝ} (hK : K < 0) :
    ¬ Function.Injective (fun y : ℝ ↦ -(y + K * y ^ 3)) := by
  intro hinj
  let y : ℝ := Real.sqrt (-K⁻¹)
  have hpos : 0 < -K⁻¹ := neg_pos.mpr (inv_neg''.mpr hK)
  have hy_ne : y ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hy_sq : y ^ 2 = -K⁻¹ := Real.sq_sqrt hpos.le
  have heq : -(y + K * y ^ 3) = -(0 + K * (0 : ℝ) ^ 3) := by
    have hK_ne : K ≠ 0 := hK.ne
    calc -(y + K * y ^ 3) = -(y * (1 + K * y ^ 2)) := by ring
      _ = -(y * (1 + K * (-K⁻¹))) := by rw [hy_sq]
      _ = 0 := by field_simp [hK_ne]; ring
      _ = -(0 + K * (0 : ℝ) ^ 3) := by ring
  exact hy_ne (hinj heq)

/-- Sharpness witness (`Even m`): for `K > 0` and even `m ≥ 2`, `oddPowerForward K m` fails to be
injective (so only odd `m > 1` yields a globally single-valued smooth profile). -/
theorem not_injective_evenPowerForward {K : ℝ} {m : ℕ}
    (hK : 0 < K) (hm : Even m) (hm2 : 2 ≤ m) :
    ¬ Function.Injective (oddPowerForward K m) := by
  intro hinj
  let r : ℝ := (m : ℝ) - 1
  have hr_pos : 0 < r := by
    have : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm2
    dsimp [r]
    linarith
  let a : ℝ := (K⁻¹) ^ (r⁻¹)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (inv_pos.mpr hK) _
  let y : ℝ := -a
  have hy_ne : y ≠ 0 := neg_ne_zero.mpr ha_pos.ne'
  have hodd : Odd (m - 1) := by
    obtain ⟨k, rfl⟩ := hm
    have hk : 1 ≤ k := by omega
    exact ⟨k - 1, by omega⟩
  have ha_pow : a ^ (m - 1) = K⁻¹ := by
    have hcast : ((m - 1 : ℕ) : ℝ) = r := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]
      simp [r]
    calc a ^ (m - 1) = ((K⁻¹) ^ r⁻¹) ^ ((m - 1 : ℕ) : ℝ) := (Real.rpow_natCast a (m - 1)).symm
      _ = (K⁻¹) ^ (r⁻¹ * r) := by
          rw [← Real.rpow_mul (inv_pos.mpr hK).le, hcast]
      _ = K⁻¹ := by rw [inv_mul_cancel₀ hr_pos.ne', Real.rpow_one]
  have hy_pow : y ^ (m - 1) = -K⁻¹ := by
    dsimp [y]
    rw [hodd.neg_pow, ha_pow]
  have heq : oddPowerForward K m y = oddPowerForward K m 0 := by
    have hm_sub : m = (m - 1) + 1 := (Nat.sub_add_cancel (by omega : 1 ≤ m)).symm
    rw [oddPowerForward_apply, oddPowerForward_apply]
    calc -(y + K * y ^ m) = -(y + K * (y ^ (m - 1) * y)) := by conv_lhs => rw [hm_sub, pow_succ]
      _ = -(y * (1 + K * y ^ (m - 1))) := by ring
      _ = -(y * (1 + K * (-K⁻¹))) := by rw [hy_pow]
      _ = 0 := by field_simp [hK.ne']; ring
      _ = -(0 + K * (0 : ℝ) ^ m) := by
          rw [zero_pow (by omega : m ≠ 0), mul_zero, add_zero, neg_zero]
  exact hy_ne (hinj heq)

end SimilarityODE

/-! ### 3. Canonical cubic profile and Burgers shock similarity solution -/

section CubicProfile

/-- Forward cubic map `y ↦ -(y + K * y ^ 3)` (`m = 3`). -/
def cubicForward (K y : ℝ) : ℝ :=
  oddPowerForward K 3 y

/-- Evaluation formula for `cubicForward`. -/
@[simp, grind =]
theorem cubicForward_apply (K y : ℝ) : cubicForward K y = -(y + K * y ^ 3) :=
  rfl

/-- Canonical self-similar Burgers cubic profile `F(ξ)` solving `-ξ = F(ξ) + K * F(ξ) ^ 3` for
`K > 0`. -/
def cubicProfile (K ξ : ℝ) : ℝ :=
  oddPowerProfile K 3 ξ

/-- Definitional relation between `cubicProfile` and `oddPowerProfile`. -/
theorem cubicProfile_def (K ξ : ℝ) : cubicProfile K ξ = oddPowerProfile K 3 ξ :=
  rfl

private lemma odd_three : Odd 3 := ⟨1, rfl⟩

/-- Defining algebraic identity `-(F + K * F ^ 3) = ξ` for `cubicProfile`. -/
theorem cubicProfile_spec {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    -(cubicProfile K ξ + K * (cubicProfile K ξ) ^ 3) = ξ :=
  oddPowerProfile_spec hK odd_three ξ

/-- Rearranged algebraic identity `F + K * F ^ 3 = -ξ` for `cubicProfile`. -/
theorem cubicProfile_add_mul_cube {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    cubicProfile K ξ + K * (cubicProfile K ξ) ^ 3 = -ξ := by
  linarith [cubicProfile_spec hK ξ]

/-- Left-inverse identity `cubicProfile K (-(y + K * y ^ 3)) = y`. -/
theorem cubicProfile_left_inv {K : ℝ} (hK : 0 < K) (y : ℝ) :
    cubicProfile K (-(y + K * y ^ 3)) = y :=
  oddPowerProfile_left_inv hK odd_three y

/-- Equivalence `cubicProfile K ξ = y ↔ -(y + K * y ^ 3) = ξ`. -/
theorem cubicProfile_eq_iff {K : ℝ} (hK : 0 < K) {ξ y : ℝ} :
    cubicProfile K ξ = y ↔ -(y + K * y ^ 3) = ξ :=
  oddPowerProfile_eq_iff hK odd_three

/-- Zero value `cubicProfile K 0 = 0` for `K > 0`. -/
@[simp]
theorem cubicProfile_zero {K : ℝ} (hK : 0 < K) : cubicProfile K 0 = 0 :=
  (cubicProfile_eq_iff hK).mpr (by ring)

/-- Oddness `cubicProfile K (-ξ) = -cubicProfile K ξ` for `K > 0`. -/
@[simp]
theorem cubicProfile_neg {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    cubicProfile K (-ξ) = -cubicProfile K ξ := by
  rw [cubicProfile_eq_iff hK]
  linarith [cubicProfile_spec hK ξ,
    show -(-cubicProfile K ξ + K * (-cubicProfile K ξ) ^ 3) =
      cubicProfile K ξ + K * (cubicProfile K ξ) ^ 3 by ring]

/-- Strict antitonicity of `cubicProfile K` on `ℝ` for `K > 0`. -/
theorem strictAnti_cubicProfile {K : ℝ} (hK : 0 < K) :
    StrictAnti (cubicProfile K) := by
  intro ξ₁ ξ₂ hlt
  by_contra hle
  push Not at hle
  have hfw := (strictAnti_oddPowerForward hK odd_three).antitone hle
  rw [oddPowerForward_apply, oddPowerForward_apply, cubicProfile_spec hK ξ₁,
    cubicProfile_spec hK ξ₂] at hfw
  linarith

/-- Sign characterization `0 < cubicProfile K ξ ↔ ξ < 0` for `K > 0`. -/
theorem cubicProfile_pos_iff {K : ℝ} (hK : 0 < K) {ξ : ℝ} :
    0 < cubicProfile K ξ ↔ ξ < 0 := by
  conv_lhs => rw [← cubicProfile_zero hK]
  exact (strictAnti_cubicProfile hK).lt_iff_gt

/-- Sign characterization `cubicProfile K ξ < 0 ↔ 0 < ξ` for `K > 0`. -/
theorem cubicProfile_neg_iff {K : ℝ} (hK : 0 < K) {ξ : ℝ} :
    cubicProfile K ξ < 0 ↔ 0 < ξ := by
  conv_lhs => rw [← cubicProfile_zero hK]
  exact (strictAnti_cubicProfile hK).lt_iff_gt

/-- `cubicProfile K` is $C^\infty$ on `ℝ` for `K > 0`. -/
theorem contDiff_cubicProfile {K : ℝ} (hK : 0 < K) :
    ContDiff ℝ (⊤ : ℕ∞) (cubicProfile K) :=
  contDiff_oddPowerProfile hK odd_three

/-- Exact first derivative `F'(ξ) = -(1 + 3 * K * F(ξ) ^ 2)⁻¹` for `cubicProfile K`. -/
theorem hasDerivAt_cubicProfile {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    HasDerivAt (cubicProfile K) (-(1 + 3 * K * (cubicProfile K ξ) ^ 2)⁻¹) ξ :=
  (hasDerivAt_oddPowerProfile hK odd_three ξ).congr_deriv (by dsimp [cubicProfile_def]; ring)

/-- Exact first-derivative formula for `cubicProfile K`. -/
theorem deriv_cubicProfile {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    deriv (cubicProfile K) ξ = -(1 + 3 * K * (cubicProfile K ξ) ^ 2)⁻¹ :=
  (hasDerivAt_cubicProfile hK ξ).deriv

/-- Exact second derivative `HasDerivAt` for `deriv (cubicProfile K)`. -/
theorem hasDerivAt_deriv_cubicProfile {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    HasDerivAt (deriv (cubicProfile K))
      (-6 * K * cubicProfile K ξ / (1 + 3 * K * (cubicProfile K ξ) ^ 2) ^ 3) ξ := by
  rw [show deriv (cubicProfile K) =
      fun t ↦ -(1 + 3 * K * (cubicProfile K t) ^ 2)⁻¹ from funext (deriv_cubicProfile hK)]
  let y : ℝ := cubicProfile K ξ
  let D : ℝ := 1 + 3 * K * y ^ 2
  have hD_pos : 0 < D := by dsimp [D]; positivity
  have hF : HasDerivAt (cubicProfile K) (-D⁻¹) ξ := hasDerivAt_cubicProfile hK ξ
  have hFsq : HasDerivAt (fun t ↦ (cubicProfile K t) ^ 2) (2 * y * (-D⁻¹)) ξ := by
    have hpow := (hasDerivAt_pow 2 y).comp ξ hF
    refine hpow.congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, y]
  have hDen : HasDerivAt (fun t ↦ 1 + 3 * K * (cubicProfile K t) ^ 2)
      (3 * K * (2 * y * (-D⁻¹))) ξ :=
    ((hFsq.const_mul (3 * K)).const_add 1).congr_deriv (by ring)
  have hInv := (hDen.inv hD_pos.ne').fun_neg
  refine hInv.congr_deriv ?_
  have hD_ne : D ≠ 0 := hD_pos.ne'
  dsimp [y, D]
  field_simp [hD_ne]
  ring

/-- Exact second derivative `iteratedDeriv 2 (cubicProfile K) ξ`. -/
theorem iteratedDeriv_two_cubicProfile {K : ℝ} (hK : 0 < K) (ξ : ℝ) :
    iteratedDeriv 2 (cubicProfile K) ξ =
      -6 * K * cubicProfile K ξ / (1 + 3 * K * (cubicProfile K ξ) ^ 2) ^ 3 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact (hasDerivAt_deriv_cubicProfile hK ξ).deriv

/-- `cubicProfile K` satisfies the Burgers similarity ODE with `α = 3 / 2` globally on `ℝ`. -/
theorem cubicProfile_burgersODE {K : ℝ} (hK : 0 < K) :
    IsBurgersSimilarityODE (3 / 2) (cubicProfile K) := by
  have h := isBurgersSimilarityODE_oddPowerProfile hK odd_three (by decide : 1 < 3)
  rwa [show ((3 : ℕ) : ℝ) / (((3 : ℕ) : ℝ) - 1) = (3 / 2 : ℝ) by norm_num] at h

/-- Local `t < tStar` self-similar shock-formation solution of the inviscid Burgers equation:
`u(x, t) = uStar + (tStar - t)^(1/2) * F((x - xStar + uStar*(tStar - t)) / (tStar - t)^(3/2))`. -/
def burgersSimilarity (uStar xStar tStar K x t : ℝ) : ℝ :=
  uStar + (tStar - t) ^ (1 / 2 : ℝ) *
    cubicProfile K ((x - xStar + uStar * (tStar - t)) / (tStar - t) ^ (3 / 2 : ℝ))

/-- Evaluation formula for `burgersSimilarity`. -/
@[simp, grind =]
theorem burgersSimilarity_apply (uStar xStar tStar K x t : ℝ) :
    burgersSimilarity uStar xStar tStar K x t =
      uStar + (tStar - t) ^ (1 / 2 : ℝ) *
        cubicProfile K ((x - xStar + uStar * (tStar - t)) / (tStar - t) ^ (3 / 2 : ℝ)) :=
  rfl

/-- `burgersSimilarity` is $C^\infty$ jointly in `(x, t)` on the pre-shock region
`{p | p.2 < tStar}`. -/
theorem contDiffOn_burgersSimilarity {uStar xStar tStar K : ℝ} (hK : 0 < K) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ burgersSimilarity uStar xStar tStar K p.1 p.2)
      {p : ℝ × ℝ | p.2 < tStar} := by
  intro p hp
  have hdt : tStar - p.2 ≠ 0 := sub_ne_zero.mpr hp.ne'
  have ht1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ tStar - q.2) p :=
    contDiffAt_const.sub contDiffAt_snd
  have hr1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ (tStar - q.2) ^ (1 / 2 : ℝ)) p :=
    ht1.rpow_const_of_ne hdt
  have hr2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ ↦ (tStar - q.2) ^ (3 / 2 : ℝ)) p :=
    ht1.rpow_const_of_ne hdt
  have hr2_ne : (tStar - p.2) ^ (3 / 2 : ℝ) ≠ 0 :=
    (Real.rpow_pos_of_pos (sub_pos.mpr hp) _).ne'
  have harg : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ ↦ (q.1 - xStar + uStar * (tStar - q.2)) / (tStar - q.2) ^ (3 / 2 : ℝ)) p :=
    ((contDiffAt_fst.sub contDiffAt_const).add (contDiffAt_const.mul ht1)).div hr2 hr2_ne
  have hF : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun q : ℝ × ℝ ↦ cubicProfile K
        ((q.1 - xStar + uStar * (tStar - q.2)) / (tStar - q.2) ^ (3 / 2 : ℝ))) p :=
    (contDiff_cubicProfile hK).contDiffAt.comp p harg
  exact (contDiffAt_const.add (hr1.mul hF)).contDiffWithinAt

/-- Shock-frame transform of `burgersSimilarity` equals `burgersAnsatz (3 / 2) (cubicProfile K)`
for `τ > 0`. -/
theorem burgersShockFrame_burgersSimilarity
    {uStar xStar tStar K : ℝ} {p : ℝ × ℝ} (hp : 0 < p.2) :
    burgersShockFrame (fun q ↦ burgersSimilarity uStar xStar tStar K q.1 q.2)
        uStar xStar tStar p =
      burgersAnsatz (3 / 2) (cubicProfile K) p := by
  rw [burgersShockFrame_apply, burgersAnsatz_apply, burgersSimilarity_apply]
  rw [show tStar - (tStar - p.2) = p.2 by ring,
    show xStar + p.1 - uStar * p.2 - xStar + uStar * p.2 = p.1 by ring,
    add_sub_cancel_left, show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
    Real.rpow_neg hp.le, ← div_eq_mul_inv]

/-- For every `K > 0`, `burgersSimilarity` is a classical solution of the inviscid Burgers
equation `∂_t u + u ∂_x u = 0` on the pre-shock region `{p : ℝ × ℝ | p.2 < tStar}`. -/
theorem isBurgersSol_burgersSimilarity {uStar xStar tStar K : ℝ} (hK : 0 < K) :
    IsBurgersSol {p : ℝ × ℝ | p.2 < tStar}
      (fun p ↦ burgersSimilarity uStar xStar tStar K p.1 p.2) := by
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < tStar}
  let u : ℝ × ℝ → ℝ := fun p ↦ burgersSimilarity uStar xStar tStar K p.1 p.2
  have hopen : IsOpen U := isOpen_lt continuous_snd continuous_const
  have hu_diff : ∀ q ∈ U, DifferentiableAt ℝ u q := fun q hq ↦
    ((contDiffOn_burgersSimilarity (uStar := uStar) (xStar := xStar) (tStar := tStar) hK).contDiffAt
      (hopen.mem_nhds hq)).differentiableAt (by simp)
  rw [← isBurgersShockFrameSol_iff_isBurgersSol (uStar := uStar) (xStar := xStar)
    (tStar := tStar) hu_diff]
  have hV : {p : ℝ × ℝ | (xStar + p.1 - uStar * p.2, tStar - p.2) ∈ U} =
      {p : ℝ × ℝ | 0 < p.2} := by
    ext p
    simp [U]
  rw [hV]
  have hansatz := (isBurgersShockFrameSol_upperHalf_burgersAnsatz_iff
    (α := 3 / 2) (F := cubicProfile K)).mpr (cubicProfile_burgersODE hK)
  have heq : ∀ p ∈ {p : ℝ × ℝ | 0 < p.2},
      burgersShockFrame u uStar xStar tStar p = burgersAnsatz (3 / 2) (cubicProfile K) p :=
    fun _ hp ↦ burgersShockFrame_burgersSimilarity hp
  intro p hp
  have h1 := hansatz p hp
  have hx_eq : (fun y ↦ burgersShockFrame u uStar xStar tStar (y, p.2)) =
      fun y ↦ burgersAnsatz (3 / 2) (cubicProfile K) (y, p.2) :=
    funext fun y ↦ heq (y, p.2) hp
  have ht_eq : (fun s ↦ burgersShockFrame u uStar xStar tStar (p.1, s)) =ᶠ[𝓝 p.2]
      fun s ↦ burgersAnsatz (3 / 2) (cubicProfile K) (p.1, s) := by
    filter_upwards [isOpen_Ioi.mem_nhds hp] with s hs
    exact heq (p.1, s) hs
  have hx_diff :
      DifferentiableAt ℝ (fun y ↦ burgersShockFrame u uStar xStar tStar (y, p.2)) p.1 := by
    rw [hx_eq]; exact h1.1
  have ht_diff :
      DifferentiableAt ℝ (fun s ↦ burgersShockFrame u uStar xStar tStar (p.1, s)) p.2 :=
    h1.2.1.congr_of_eventuallyEq ht_eq
  refine ⟨hx_diff, ht_diff, ?_⟩
  rw [ht_eq.deriv_eq, hx_eq, heq p hp]
  exact h1.2.2

end CubicProfile

/-! ### 4. Signed cube root, large-`|ξ|` asymptotic, and L225 counterexample -/

section AsymptoticsAndErratum

/-- Odd real cube root `signedCbrt x = sgn(x) * |x| ^ (1 / 3)`. -/
def signedCbrt (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ))

/-- Evaluation formula for `signedCbrt`. -/
@[grind =]
theorem signedCbrt_apply (x : ℝ) :
    signedCbrt x = if 0 ≤ x then x ^ (1 / 3 : ℝ) else -((-x) ^ (1 / 3 : ℝ)) :=
  rfl

/-- `signedCbrt 0 = 0`. -/
@[simp]
theorem signedCbrt_zero : signedCbrt 0 = 0 := by
  simp [signedCbrt]

/-- `signedCbrt 1 = 1`. -/
@[simp]
theorem signedCbrt_one : signedCbrt 1 = 1 := by
  simp [signedCbrt]

/-- Oddness `signedCbrt (-x) = -signedCbrt x`. -/
@[simp]
theorem signedCbrt_neg (x : ℝ) : signedCbrt (-x) = -signedCbrt x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have h1 : 0 ≤ -x := by linarith
    have h2 : ¬ 0 ≤ x := not_le.mpr hx
    simp [signedCbrt, h1, h2]
  · simp
  · have h1 : ¬ 0 ≤ -x := by linarith
    have h2 : 0 ≤ x := hx.le
    simp [signedCbrt, h1, h2]

/-- Cube-root inverse property `(signedCbrt x) ^ 3 = x` for all `x ∈ ℝ`. -/
@[simp]
theorem signedCbrt_pow_three (x : ℝ) : (signedCbrt x) ^ 3 = x := by
  by_cases hx : 0 ≤ x
  · rw [signedCbrt_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
      ← Real.rpow_natCast (x ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hx]
    norm_num
  · have hneg : 0 ≤ -x := by linarith
    rw [signedCbrt_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hx,
      (by decide : Odd 3).neg_pow,
      ← Real.rpow_natCast ((-x) ^ (1 / 3 : ℝ)) 3, ← Real.rpow_mul hneg]
    norm_num

/-- Left-inverse property `signedCbrt (x ^ 3) = x` for all `x ∈ ℝ`. -/
@[simp]
theorem signedCbrt_pow_three_left (x : ℝ) : signedCbrt (x ^ 3) = x :=
  (by decide : Odd 3).strictMono_pow.injective (signedCbrt_pow_three (x ^ 3))

/-- Multiplicativity `signedCbrt (x * y) = signedCbrt x * signedCbrt y`. -/
theorem signedCbrt_mul (x y : ℝ) : signedCbrt (x * y) = signedCbrt x * signedCbrt y := by
  apply (by decide : Odd 3).strictMono_pow.injective
  dsimp only
  rw [signedCbrt_pow_three, mul_pow, signedCbrt_pow_three, signedCbrt_pow_three]

/-- Quotient compatibility `signedCbrt (x / y) = signedCbrt x / signedCbrt y`. -/
theorem signedCbrt_div (x y : ℝ) : signedCbrt (x / y) = signedCbrt x / signedCbrt y := by
  apply (by decide : Odd 3).strictMono_pow.injective
  dsimp only
  rw [signedCbrt_pow_three, div_pow, signedCbrt_pow_three, signedCbrt_pow_three]

/-- Continuity of `signedCbrt` on `ℝ`. -/
theorem continuous_signedCbrt : Continuous signedCbrt := by
  have h1 : ContinuousOn signedCbrt (Ici 0) :=
    (continuousOn_id.rpow_const (p := (1 / 3 : ℝ)) fun _ _ ↦ Or.inr (by norm_num)).congr
      fun x (hx : 0 ≤ x) ↦ by
        rw [signedCbrt_apply, ite_eq_left_iff.mpr fun h ↦ absurd hx h]; rfl
  have h2 : ContinuousOn signedCbrt (Iic 0) :=
    ((continuousOn_id.neg.rpow_const (p := (1 / 3 : ℝ))
      fun _ _ ↦ Or.inr (by norm_num)).neg).congr fun x hx ↦ by
        rcases eq_or_lt_of_le hx with rfl | hlt
        · simp
        · rw [signedCbrt_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hlt)]; rfl
  rw [← continuousOn_univ, show (univ : Set ℝ) = Ici 0 ∪ Iic 0 from (Ici_union_Iic).symm]
  exact h1.union_of_isClosed h2 isClosed_Ici isClosed_Iic

/-- As `|ξ| → ∞`, `|cubicProfile K ξ| → ∞` for `K > 0`. -/
theorem tendsto_abs_cubicProfile {K : ℝ} (hK : 0 < K) :
    Tendsto (fun ξ ↦ |cubicProfile K ξ|) (Filter.comap abs atTop) atTop := by
  rw [tendsto_atTop]
  intro R
  let R' : ℝ := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  refine Filter.mem_comap.mpr ⟨Ici (R' + K * R' ^ 3 + 1), Filter.mem_atTop _, fun ξ hξ ↦ ?_⟩
  change R ≤ |cubicProfile K ξ|
  by_contra hlt
  push Not at hlt
  have hle : |cubicProfile K ξ| ≤ R' := hlt.le.trans (le_max_left R 0)
  have hξ_eq : -ξ = cubicProfile K ξ + K * (cubicProfile K ξ) ^ 3 :=
    (cubicProfile_add_mul_cube hK ξ).symm
  have hbound : |ξ| ≤ R' + K * R' ^ 3 := by
    calc |ξ| = |-ξ| := (abs_neg ξ).symm
      _ = |cubicProfile K ξ + K * (cubicProfile K ξ) ^ 3| := by rw [hξ_eq]
      _ ≤ |cubicProfile K ξ| + |K * (cubicProfile K ξ) ^ 3| := abs_add_le _ _
      _ = |cubicProfile K ξ| + K * |cubicProfile K ξ| ^ 3 := by
          rw [abs_mul, abs_of_pos hK, abs_pow]
      _ ≤ R' + K * R' ^ 3 := by gcongr
  have hmem : R' + K * R' ^ 3 + 1 ≤ |ξ| := hξ
  linarith

/-- Exact large-`|ξ|` asymptotic of the cubic similarity profile: for `K > 0`,
`cubicProfile K ξ / signedCbrt (-ξ / K) → 1` as `|ξ| → ∞`. -/
theorem tendsto_cubicProfile_div_signedCbrt {K : ℝ} (hK : 0 < K) :
    Tendsto (fun ξ ↦ cubicProfile K ξ / signedCbrt (-ξ / K))
      (Filter.comap abs atTop) (𝓝 1) := by
  have habs := tendsto_abs_cubicProfile hK
  have hsq : Tendsto (fun ξ ↦ K * (cubicProfile K ξ) ^ 2) (Filter.comap abs atTop) atTop := by
    have hsq0 : Tendsto (fun ξ ↦ (cubicProfile K ξ) ^ 2) (Filter.comap abs atTop) atTop := by
      have : (fun ξ ↦ (cubicProfile K ξ) ^ 2) = fun ξ ↦ |cubicProfile K ξ| * |cubicProfile K ξ| :=
        funext fun ξ ↦ by rw [← sq, sq_abs]
      rw [this]
      exact habs.atTop_mul_atTop₀ habs
    exact Tendsto.const_mul_atTop hK hsq0
  have hinv : Tendsto (fun ξ ↦ (1 + (K * (cubicProfile K ξ) ^ 2)⁻¹)⁻¹)
      (Filter.comap abs atTop) (𝓝 1) := by
    have h0 : Tendsto (fun ξ ↦ (K * (cubicProfile K ξ) ^ 2)⁻¹) (Filter.comap abs atTop) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsq
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0
    rw [add_zero] at h1
    simpa using h1.inv₀ one_ne_zero
  have hcube_ev : (fun ξ ↦ (cubicProfile K ξ / signedCbrt (-ξ / K)) ^ 3) =ᶠ[Filter.comap abs atTop]
      fun ξ ↦ (1 + (K * (cubicProfile K ξ) ^ 2)⁻¹)⁻¹ := by
    have hF1 := habs.eventually_ge_atTop 1
    filter_upwards [hF1] with ξ hFξ
    have hF_ne : cubicProfile K ξ ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at hFξ
      norm_num at hFξ
    have hadd : -ξ = cubicProfile K ξ + K * (cubicProfile K ξ) ^ 3 :=
      (cubicProfile_add_mul_cube hK ξ).symm
    have hden : 1 + (K * (cubicProfile K ξ) ^ 2)⁻¹ ≠ 0 := by positivity
    rw [div_pow, signedCbrt_pow_three, hadd]
    field_simp [hK.ne', hF_ne]
    ring
  have hcube_lim : Tendsto (fun ξ ↦ (cubicProfile K ξ / signedCbrt (-ξ / K)) ^ 3)
      (Filter.comap abs atTop) (𝓝 1) :=
    hinv.congr' hcube_ev.symm
  have hcbrt := (continuous_signedCbrt.tendsto 1).comp hcube_lim
  simpa only [Function.comp_def, signedCbrt_pow_three_left, signedCbrt_one] using hcbrt

/-- Right-tail (`ξ → +∞`) specialization of `tendsto_cubicProfile_div_signedCbrt`. -/
theorem tendsto_cubicProfile_div_signedCbrt_atTop {K : ℝ} (hK : 0 < K) :
    Tendsto (fun ξ ↦ cubicProfile K ξ / signedCbrt (-ξ / K)) atTop (𝓝 1) :=
  (tendsto_cubicProfile_div_signedCbrt hK).comp tendsto_abs_atTop_atTop.le_comap

/-- Left-tail (`ξ → -∞`) specialization of `tendsto_cubicProfile_div_signedCbrt`. -/
theorem tendsto_cubicProfile_div_signedCbrt_atBot {K : ℝ} (hK : 0 < K) :
    Tendsto (fun ξ ↦ cubicProfile K ξ / signedCbrt (-ξ / K)) atBot (𝓝 1) :=
  (tendsto_cubicProfile_div_signedCbrt hK).comp tendsto_abs_atBot_atTop.le_comap

/-- Exact `ξ → +∞` asymptotic relative to `-ξ ^ (1 / 3)`: for every `K > 0`,
`cubicProfile K ξ / (-ξ ^ (1 / 3)) → K ^ (-(1 / 3))` (not `1` when `K ≠ 1`). -/
theorem tendsto_cubicProfile_div_neg_rpow_atTop {K : ℝ} (hK : 0 < K) :
    Tendsto (fun ξ ↦ cubicProfile K ξ / (-ξ ^ (1 / 3 : ℝ))) atTop (𝓝 (K ^ (-(1 / 3 : ℝ)))) := by
  have heq : (fun ξ ↦ cubicProfile K ξ / (-ξ ^ (1 / 3 : ℝ))) =ᶠ[atTop]
      fun ξ ↦ (cubicProfile K ξ / signedCbrt (-ξ / K)) * K ^ (-(1 / 3 : ℝ)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ξ hξ
    have hc : signedCbrt (-ξ / K) = (-ξ ^ (1 / 3 : ℝ)) * K ^ (-(1 / 3 : ℝ)) := by
      have hdiv_pos : 0 ≤ ξ / K := (div_pos hξ hK).le
      rw [show -ξ / K = -(ξ / K) by ring, signedCbrt_neg, signedCbrt_apply,
        ite_eq_left_iff.mpr fun h ↦ absurd hdiv_pos h, div_eq_mul_inv,
        Real.mul_rpow hξ.le (inv_pos.mpr hK).le, Real.inv_rpow hK.le,
        Real.rpow_neg hK.le]
      ring
    have hK_ne : K ^ (-(1 / 3 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hK _).ne'
    rw [hc]
    field_simp [hK_ne]
  have hlim := (tendsto_cubicProfile_div_signedCbrt_atTop hK).mul_const (K ^ (-(1 / 3 : ℝ)))
  rw [one_mul] at hlim
  exact hlim.congr' heq.symm

/-- Disproof of the unscaled large-argument approximation `F(ξ) ~ -ξ ^ (1 / 3)` for every
`K > 0` with `K ≠ 1`. -/
theorem not_tendsto_cubicProfile_div_neg_rpow_one_of_ne {K : ℝ} (hK : 0 < K) (hK1 : K ≠ 1) :
    ¬ Tendsto (fun ξ ↦ cubicProfile K ξ / (-ξ ^ (1 / 3 : ℝ))) atTop (𝓝 1) := by
  intro h
  have heq : K ^ (-(1 / 3 : ℝ)) = 1 :=
    tendsto_nhds_unique (tendsto_cubicProfile_div_neg_rpow_atTop hK) h
  have h3 : (K ^ (-(1 / 3 : ℝ))) ^ (-3 : ℝ) = (1 : ℝ) ^ (-3 : ℝ) := by rw [heq]
  rw [← Real.rpow_mul hK.le, Real.one_rpow] at h3
  norm_num at h3
  exact hK1 h3

/-- Explicit counterexample at `K = 8`: `cubicProfile 8 ξ / (-ξ ^ (1 / 3)) → 1 / 2` as
`ξ → +∞`. -/
theorem tendsto_cubicProfile_eight_div_neg_rpow_atTop :
    Tendsto (fun ξ ↦ cubicProfile 8 ξ / (-ξ ^ (1 / 3 : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hval : (8 : ℝ) ^ (-(1 / 3 : ℝ)) = 1 / 2 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two]
    norm_num
  rw [← hval]
  exact tendsto_cubicProfile_div_neg_rpow_atTop (by norm_num : (0 : ℝ) < 8)

/-- Explicit disproof at `K = 8` of `F(ξ) / (-ξ ^ (1 / 3)) → 1` as `ξ → +∞`. -/
theorem not_tendsto_cubicProfile_eight_div_neg_rpow_one :
    ¬ Tendsto (fun ξ ↦ cubicProfile 8 ξ / (-ξ ^ (1 / 3 : ℝ))) atTop (𝓝 1) :=
  not_tendsto_cubicProfile_div_neg_rpow_one_of_ne (by norm_num) (by norm_num)

end AsymptoticsAndErratum

end Papers.arxiv_2511_00672

end

end
