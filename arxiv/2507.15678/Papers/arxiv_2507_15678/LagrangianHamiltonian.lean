module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amine Mohamed Aboussalah, Abdessalam
   Ed-dib, "GeoHNNs: Geometric Hamiltonian Neural Networks", arXiv:2507.15678 (v1),
   https://arxiv.org/abs/2507.15678. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2507_15678.Defs
public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Hyperregular
public import TauCeti.Geometry.Symplectic.Hamiltonian.GeodesicFlow
public import TauCeti.Geometry.Symplectic.Hamiltonian.LagrangianAction

import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Geometry.Symplectic.Hamiltonian.Standard

/-!
# Lagrangian Variational Mechanics, Euler--Lagrange Dynamics, and Cotangent Hamiltonian Flow

This module formalizes in Lean with standard Lean axioms the variational Lagrangian, forced
Euler--Lagrange, matrix-inertia acceleration, Legendre-transform, and cotangent-bundle symplectic
Hamiltonian foundations of Aboussalah and Ed-dib, *GeoHNNs: Geometric Hamiltonian Neural Networks*
(`arXiv:2507.15678v1`), covering Sections 2.2--2.3 of the main text and Appendix A
(`Mathematical Formalism`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2507_15678`:
* `lagrangianAction_aut_eq`, `action_stationary_iff_eulerLagrange`,
  `action_stationary_aut_iff_eulerLagrange`: Hamilton's principle of stationary action and
  equivalence with the Euler--Lagrange equations.
* `hasDerivAt_lagrangianEnergy_zero_of_eulerLagrange`, `eulerLagrange_energy_conserved`,
  `eulerLagrange_energy_conserved_on`: energy conservation along autonomous Euler--Lagrange
  trajectories on $\mathbb{R}$ and preconnected intervals.
* `eulerLagrange_kineticLagrangian_eq_christoffel`, `forced_eulerLagrange_kineticSubPotential_iff`:
  geodesic / pure-kinetic and forced kinetic-minus-potential Euler--Lagrange equivalences with
  Christoffel symbols and explicit acceleration ODEs.
* `matrix_posDef_mulVec_eq_iff`, `posDefMatrix_mulVec_eq_iff`, `matrixCoriolisVector`,
  `matrix_mechanical_acceleration_eq`: SPD matrix inertia inversion and explicit second-order
  mechanical acceleration $\ddot{q} = M(q)^{-1}(F(q,\dot{q}) - C(q,\dot{q})\dot{q} - \nabla V(q))$.
* `hasDerivAt_linearLegendreMap_hamiltonian_iff`, `eulerLagrange_of_hamiltonianTrajectory`:
  equivalence of Hamilton's equations under the Legendre transform and projection of Hamiltonian
  trajectories to Euler--Lagrange solutions.
* `finrank_cotangentSpace_eq`, `cotangentBundle_isSmoothManifold`,
  `finrank_cotangentBundle_tangentSpace_eq_two_mul`, `mechanicalLagrangian_isHyperregular`,
  `mechanicalLegendreDiffeomorph`, `coe_mechanicalLegendreDiffeomorph`,
  `legendreMap_mechanical_snd`, `hamiltonian_mechanical_eq`,
  `isGreatest_legendreFenchel_mechanical`, `hamiltonian_mechanical_eq_ciSup`,
  `isMIntegralCurve_mechanicalLegendre_comp_iff`,
  `cotangentSymplecticForm_eq_neg_extDeriv_liouville`, `cotangentSymplecticForm_isSymplectic`,
  `interior_hamiltonianVectorField_cotangentSymplecticForm`, `hamiltonian_conserved_along_ivp`,
  `canonicalHamiltonianVectorField_eq_gradients`, `hasDerivAt_canonicalHamiltonEquations_iff`:
  cotangent bundle dimension $2n$, hyperregular mechanical Lagrangians, Legendre diffeomorphism,
  Legendre--Fenchel dual Hamiltonian, Lagrangian--Hamiltonian trajectory equivalence, canonical
  symplectic structure $\omega = -d\theta$, $\iota_{X_H}\omega = dH$, energy conservation, and
  canonical Hamilton's equations on $\mathbb{R}^n \times \mathbb{R}^n$.

## Source correspondence

* `Project/Sections/background.tex:49--88` and `mathematical_formalism.tex:180--200`:
  `lagrangianAction_aut_eq`, `action_stationary_iff_eulerLagrange`,
  `action_stationary_aut_iff_eulerLagrange`, `hasDerivAt_lagrangianEnergy_zero_of_eulerLagrange`,
  `eulerLagrange_energy_conserved`, `eulerLagrange_energy_conserved_on`,
  `eulerLagrange_kineticLagrangian_eq_christoffel`, `forced_eulerLagrange_kineticSubPotential_iff`,
  `matrix_posDef_mulVec_eq_iff`, `posDefMatrix_mulVec_eq_iff`, `matrixCoriolisVector`,
  `matrix_mechanical_acceleration_eq`, `hasDerivAt_linearLegendreMap_hamiltonian_iff`,
  `eulerLagrange_of_hamiltonianTrajectory`.
* `Project/Sections/background.tex:32--145` and `mathematical_formalism.tex:180--274`
  (Definitions A.22--A.25, Examples A.21, A.26, A.27): `finrank_cotangentSpace_eq`,
  `cotangentBundle_isSmoothManifold`, `finrank_cotangentBundle_tangentSpace_eq_two_mul`,
  `mechanicalLagrangian_isHyperregular`, `mechanicalLegendreDiffeomorph`,
  `legendreMap_mechanical_snd`, `hamiltonian_mechanical_eq`,
  `isGreatest_legendreFenchel_mechanical`, `hamiltonian_mechanical_eq_ciSup`,
  `isMIntegralCurve_mechanicalLegendre_comp_iff`,
  `cotangentSymplecticForm_eq_neg_extDeriv_liouville`, `cotangentSymplecticForm_isSymplectic`,
  `interior_hamiltonianVectorField_cotangentSymplecticForm`, `hamiltonian_conserved_along_ivp`,
  `canonicalHamiltonianVectorField_eq_gradients`, `hasDerivAt_canonicalHamiltonEquations_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_15678

open Bundle Set Matrix
open scoped ContDiff Manifold InnerProductSpace Gradient

/-! ### 1. Principle of Least Action, Euler--Lagrange Equations & Second-Order Mechanics -/

section ActionAndEulerLagrange
section ActionPrinciple
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Action functional $\mathcal{S}[q] = \int_a^b L_{\mathrm{aut}}(q(t), \dot{q}(t))\,dt$ for an
autonomous Lagrangian $L_{\mathrm{aut}} : E \times E \to \mathbb{R}$. -/
theorem lagrangianAction_aut_eq (L_aut : E × E → ℝ) (q : ℝ → E) (a b : ℝ) :
    TauCeti.lagrangianAction (fun _ ↦ L_aut) q a b = ∫ t in a..b, L_aut (q t, deriv q t) :=
  TauCeti.lagrangianAction_def (fun _ ↦ L_aut) q a b
/-- Principle of stationary action: a $C^n$ curve $q$ ($2 \le n \le \infty$) extremizes the action
functional $\int_a^b L(t, q(t), \dot{q}(t))\,dt$ among fixed-endpoint $C^n$ variations iff it
satisfies the Euler--Lagrange equations on $(a, b)$. -/
theorem action_stationary_iff_eulerLagrange {n : WithTop ℕ∞} {L : ℝ → E × E → ℝ} {q : ℝ → E}
    {a b : ℝ} (hn : 2 ≤ n) (hn' : n ≤ ∞) (hq : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ n q t)
    (hL : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 (Function.uncurry L) (t, (q t, deriv q t))) :
    TauCeti.IsActionStationary n L q a b ↔
      ∀ t ∈ Set.uIoo a b,
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L s (q s, u)) (deriv q s))
          (fderiv ℝ (fun y ↦ L t (y, deriv q t)) (q t)) t :=
  TauCeti.isActionStationary_iff_eulerLagrange hn hn' hq hL
/-- Autonomous principle of stationary action for $L_{\mathrm{aut}} : E \times E \to \mathbb{R}$. -/
theorem action_stationary_aut_iff_eulerLagrange {n : WithTop ℕ∞} {L_aut : E × E → ℝ} {q : ℝ → E}
    {a b : ℝ} (hn : 2 ≤ n) (hn' : n ≤ ∞) (hq : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ n q t)
    (hL : ∀ t ∈ Set.uIcc a b, ContDiffAt ℝ 2 L_aut (q t, deriv q t)) :
    TauCeti.IsActionStationary n (fun _ ↦ L_aut) q a b ↔
      ∀ t ∈ Set.uIoo a b,
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L_aut (q s, u)) (deriv q s))
          (fderiv ℝ (fun y ↦ L_aut (y, deriv q t)) (q t)) t :=
  action_stationary_iff_eulerLagrange hn hn' hq
    (fun t ht ↦ (hL t ht).comp (t, (q t, deriv q t)) contDiffAt_snd)
/-- Along an autonomous Euler--Lagrange trajectory at time $t$, the energy
$E(q, v) = \frac{\partial L}{\partial v}(q, v)v - L(q, v)$ has zero time derivative. -/
theorem hasDerivAt_lagrangianEnergy_zero_of_eulerLagrange {L : E × E → ℝ} {q v : ℝ → E} {t : ℝ}
    (hq : HasDerivAt q (v t) t)
    (hEL : HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t)
    (hL : DifferentiableAt ℝ L (q t, v t)) (hv : DifferentiableAt ℝ v t) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s) (v s) - L (q s, v s)) 0 t := by
  have hp := hEL.clm_apply hv.hasDerivAt
  have hLc := hL.hasFDerivAt.comp_hasDerivAt t (hq.prodMk hv.hasDerivAt)
  refine (hp.sub hLc).congr_deriv ?_
  have hsplit : fderiv ℝ L (q t, v t) (v t, deriv v t) =
      fderiv ℝ L (q t, v t) (v t, 0) + fderiv ℝ L (q t, v t) (0, deriv v t) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [hsplit, TauCeti.fderiv_slice_left hL, TauCeti.fderiv_slice_right hL]
  simp
/-- Conservation of energy $E(q, v) = \frac{\partial L}{\partial v}(q, v)v - L(q, v)$ globally
along an autonomous Euler--Lagrange trajectory. -/
theorem eulerLagrange_energy_conserved {L : E × E → ℝ} {q v : ℝ → E}
    (hq : ∀ t, HasDerivAt q (v t) t)
    (hEL : ∀ t, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t)
    (hL : ∀ t, DifferentiableAt ℝ L (q t, v t)) (hv : ∀ t, DifferentiableAt ℝ v t) (s t : ℝ) :
    fderiv ℝ (fun u ↦ L (q s, u)) (v s) (v s) - L (q s, v s) =
      fderiv ℝ (fun u ↦ L (q t, u)) (v t) (v t) - L (q t, v t) :=
  TauCeti.energy_eq_of_eulerLagrange hq hEL hL hv s t
/-- Conservation of energy along an autonomous Euler--Lagrange trajectory on any preconnected
time interval `calI`. -/
theorem eulerLagrange_energy_conserved_on {L : E × E → ℝ} {q v : ℝ → E} {calI : Set ℝ}
    (hconn : IsPreconnected calI) (hq : ∀ t ∈ calI, HasDerivAt q (v t) t)
    (hEL : ∀ t ∈ calI, HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
      (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t)
    (hL : ∀ t ∈ calI, DifferentiableAt ℝ L (q t, v t))
    (hv : ∀ t ∈ calI, DifferentiableAt ℝ v t) {s t : ℝ} (hs : s ∈ calI) (ht : t ∈ calI) :
    fderiv ℝ (fun u ↦ L (q s, u)) (v s) (v s) - L (q s, v s) =
      fderiv ℝ (fun u ↦ L (q t, u)) (v t) (v t) - L (q t, v t) := by
  let E_L : ℝ → ℝ := fun r ↦ fderiv ℝ (fun u ↦ L (q r, u)) (v r) (v r) - L (q r, v r)
  have hsub : Set.uIcc s t ⊆ calI := hconn.ordConnected.uIcc_subset hs ht
  have hderiv : ∀ r ∈ Set.uIcc s t, HasDerivAt E_L 0 r := fun r hr ↦
    hasDerivAt_lagrangianEnergy_zero_of_eulerLagrange
      (hq r (hsub hr)) (hEL r (hsub hr)) (hL r (hsub hr)) (hv r (hsub hr))
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (intervalIntegrable_const (c := (0 : ℝ)))
  simp only [intervalIntegral.integral_zero] at hint
  exact (sub_eq_zero.mp hint.symm).symm
end ActionPrinciple

section SecondOrderMechanics
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Geodesic / pure-kinetic Euler--Lagrange equivalence: for $L(q, v) = \frac{1}{2} g_q(v, v)$
with $q' = v$ and $v' = a$, the Euler--Lagrange equation at $t$ is equivalent both to the
covariant balance $g_{q(t)} a + \Gamma^\flat(q(t), v(t), v(t)) = 0$ and to the second-kind
geodesic acceleration equation $a = -\Gamma(q(t), v(t), v(t))$. -/
theorem eulerLagrange_kineticLagrangian_eq_christoffel {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {q v : ℝ → E} {t : ℝ} {a : E} (hsymm : ∀ᶠ y in nhds (q t), (g y).toBilinForm.IsSymm)
    (hnd : (g (q t)).toBilinForm.Nondegenerate) (hg : DifferentiableAt ℝ g (q t))
    (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    (HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian g (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian g (y, v t)) (q t)) t ↔
      g (q t) a + TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) = 0) ∧
    (HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian g (q s, u)) (v s))
        (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian g (y, v t)) (q t)) t ↔
      a = -TauCeti.Manifold.christoffelSecondKind g (q t) (v t) (v t)) := by
  have hgeod := TauCeti.eulerLagrange_kineticLagrangian_iff hsymm hnd hg hq hv
  have hcov : g (q t) a + TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) = 0 ↔
      a = -TauCeti.Manifold.christoffelSecondKind g (q t) (v t) (v t) := by
    constructor
    · intro h
      refine eq_neg_of_add_eq_zero_left (hnd.1 _ fun w ↦ ?_)
      have hw := DFunLike.congr_fun h w
      simpa only [add_apply, TauCeti.Manifold.apply_christoffelSecondKind hnd,
        ContinuousLinearMap.toBilinForm_apply, map_add, LinearMap.add_apply, zero_apply] using hw
    · intro ha
      ext w
      simp only [add_apply, zero_apply, ha, map_neg, neg_apply,
        TauCeti.Manifold.apply_christoffelSecondKind hnd, neg_add_cancel]
  exact ⟨hgeod.trans hcov.symm, hgeod⟩

/-- Forced kinetic-minus-potential Euler--Lagrange equivalence: for
$L(q, v) = \frac{1}{2} g_q(v, v) - V(q)$ and generalized external force $F(q, v)$, the forced
Euler--Lagrange equation $\frac{d}{dt}(D_v L) - D_q L = F(q, v)$ is equivalent both to
$g_{q(t)} a + \Gamma^\flat(q(t), v(t), v(t)) + DV(q(t)) = F(q(t), v(t))$ and to the explicit
acceleration ODE $a = g_{q(t)}^{-1}\bigl(F(q(t), v(t)) - \Gamma^\flat(q(t), v(t), v(t)) -
DV(q(t))\bigr)$. -/
theorem forced_eulerLagrange_kineticSubPotential_iff {g : E → E →L[ℝ] E →L[ℝ] ℝ}
    {V : E → ℝ} {F : E → E → (E →L[ℝ] ℝ)} {q v : ℝ → E} {t : ℝ} {a : E}
    (hsymm : ∀ᶠ y in nhds (q t), (g y).toBilinForm.IsSymm)
    (hnd : (g (q t)).toBilinForm.Nondegenerate) (hg : DifferentiableAt ℝ g (q t))
    (hV : DifferentiableAt ℝ V (q t)) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    (HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian g (q s, u) - V (q s)) (v s))
        (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian g (y, v t) - V y) (q t) + F (q t) (v t)) t ↔
      g (q t) a + TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) + fderiv ℝ V (q t) =
        F (q t) (v t)) ∧
    (HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian g (q s, u) - V (q s)) (v s))
        (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian g (y, v t) - V y) (q t) + F (q t) (v t)) t ↔
      a = (g (q t)).inverse (F (q t) (v t) -
        TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) - fderiv ℝ V (q t))) := by
  have hev :
      (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian g (q s, u) - V (q s)) (v s))
        =ᶠ[nhds t] fun s ↦ g (q s) (v s) :=
    (hq.continuousAt.eventually hsymm).mono fun s hs ↦ by
      dsimp only
      rw [fderiv_sub_const (f := fun u ↦ TauCeti.kineticLagrangian g (q s, u)) (V (q s)),
        TauCeti.fderiv_kineticLagrangian_snd hs (v s)]
  have hkin_fst : DifferentiableAt ℝ (fun y ↦ TauCeti.kineticLagrangian g (y, v t)) (q t) := by
    have hfun :
        (fun y ↦ TauCeti.kineticLagrangian g (y, v t)) = fun y ↦ 2⁻¹ * g y (v t) (v t) :=
      funext fun y ↦ by rw [TauCeti.kineticLagrangian_apply, div_eq_inv_mul]
    rw [hfun]
    exact ((hg.clm_apply (differentiableAt_const (v t))).clm_apply
      (differentiableAt_const (v t))).const_mul (2⁻¹ : ℝ)
  have hfst : fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian g (y, v t) - V y) (q t) =
      fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian g (y, v t)) (q t) - fderiv ℝ V (q t) :=
    fderiv_sub hkin_fst hV
  have hgq : HasDerivAt (fun s ↦ g (q s)) (fderiv ℝ g (q t) (v t)) t :=
    hg.hasFDerivAt.comp_hasDerivAt (l := g) t hq
  have hp : HasDerivAt (fun s ↦ g (q s) (v s)) (fderiv ℝ g (q t) (v t) (v t) + g (q t) a) t :=
    hgq.clm_apply hv
  have h1 : HasDerivAt
        (fun s ↦ fderiv ℝ (fun u ↦ TauCeti.kineticLagrangian g (q s, u) - V (q s)) (v s))
        (fderiv ℝ (fun y ↦ TauCeti.kineticLagrangian g (y, v t) - V y) (q t) + F (q t) (v t)) t ↔
      g (q t) a + TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) + fderiv ℝ V (q t) =
        F (q t) (v t) := by
    rw [hev.hasDerivAt_iff, hfst]
    constructor
    · intro h
      have heq := h.unique hp
      ext w
      have hw := DFunLike.congr_fun heq w
      simp only [add_apply, sub_apply, TauCeti.fderiv_kineticLagrangian_fst hg,
        TauCeti.Manifold.christoffelFirstKind_apply] at hw ⊢
      linarith
    · intro h
      convert hp using 1
      ext w
      have hw := DFunLike.congr_fun h w
      simp only [add_apply, sub_apply, TauCeti.fderiv_kineticLagrangian_fst hg,
        TauCeti.Manifold.christoffelFirstKind_apply] at hw ⊢
      linarith
  have hinv := ContinuousLinearMap.isInvertible_of_separatingLeft hnd.1
  have h2 : g (q t) a + TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) +
        fderiv ℝ V (q t) = F (q t) (v t) ↔
      a = (g (q t)).inverse (F (q t) (v t) -
        TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) - fderiv ℝ V (q t)) := by
    have hsub : g (q t) a + TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) +
          fderiv ℝ V (q t) = F (q t) (v t) ↔
        g (q t) a = F (q t) (v t) - TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) -
          fderiv ℝ V (q t) := by
      constructor <;> intro h <;> ext w <;> have hw := DFunLike.congr_fun h w <;>
        simp only [add_apply, sub_apply] at hw ⊢ <;> linarith
    rw [hsub]
    constructor
    · intro h
      rw [← h, hinv.inverse_apply_self]
    · intro h
      rw [h, hinv.self_apply_inverse]
  exact ⟨h1, h1.trans h2⟩

/-- Linear solve equivalence $M a = \mathrm{rhs} \iff a = M^{-1}\mathrm{rhs}$ for a positive
definite matrix $M$. -/
theorem matrix_posDef_mulVec_eq_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef)
    (a rhs : Fin d → ℝ) : M.mulVec a = rhs ↔ a = M⁻¹.mulVec rhs := by
  have hdet : IsUnit M.det := hM.det_pos.ne'.isUnit
  constructor
  · intro h
    rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
  · intro h
    rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]

/-- Linear solve equivalence $M a = \mathrm{rhs} \iff a = M^{-1}\mathrm{rhs}$ for an element of
`Matrix.PosDefMatrix (Fin d)`. -/
theorem posDefMatrix_mulVec_eq_iff {d : ℕ} (M : Matrix.PosDefMatrix (Fin d)) (a rhs : Fin d → ℝ) :
    (M : Matrix (Fin d) (Fin d) ℝ).mulVec a = rhs ↔
      a = ((M : Matrix (Fin d) (Fin d) ℝ)⁻¹).mulVec rhs :=
  matrix_posDef_mulVec_eq_iff M.prop a rhs

/-- Coriolis and centrifugal force vector $C(q, v)v \in \mathbb{R}^d$ induced by an inertia
matrix field $M : \mathbb{R}^d \to \mathbb{R}^{d \times d}$. -/
noncomputable def matrixCoriolisVector {d : ℕ}
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦
    2⁻¹ * ∑ j : Fin d, ∑ k : Fin d,
      (fderiv ℝ (fun y ↦ M y i j) q (EuclideanSpace.single k 1) +
        fderiv ℝ (fun y ↦ M y i k) q (EuclideanSpace.single j 1) -
        fderiv ℝ (fun y ↦ M y j k) q (EuclideanSpace.single i 1)) * v j * v k

theorem matrixCoriolisVector_def {d : ℕ}
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q v : EuclideanSpace ℝ (Fin d)) :
    matrixCoriolisVector M q v = WithLp.toLp 2 fun i ↦
      2⁻¹ * ∑ j : Fin d, ∑ k : Fin d,
        (fderiv ℝ (fun y ↦ M y i j) q (EuclideanSpace.single k 1) +
          fderiv ℝ (fun y ↦ M y i k) q (EuclideanSpace.single j 1) -
          fderiv ℝ (fun y ↦ M y j k) q (EuclideanSpace.single i 1)) * v j * v k := by
  rfl

@[simp] theorem matrixCoriolisVector_apply {d : ℕ}
    (M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (q v : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    matrixCoriolisVector M q v i =
      2⁻¹ * ∑ j : Fin d, ∑ k : Fin d,
        (fderiv ℝ (fun y ↦ M y i j) q (EuclideanSpace.single k 1) +
          fderiv ℝ (fun y ↦ M y i k) q (EuclideanSpace.single j 1) -
          fderiv ℝ (fun y ↦ M y j k) q (EuclideanSpace.single i 1)) * v j * v k := by
  rfl

private noncomputable def matrixBilinCLM {d : ℕ} :
    (Fin d → Fin d → ℝ) →L[ℝ]
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ (innerSL ℝ).comp (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of A))
      map_add' := fun A B ↦ by
        ext u w
        have h : Matrix.of (A + B) = Matrix.of A + Matrix.of B := rfl
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, add_apply,
          h, map_add, innerSL_apply_apply]
      map_smul' := fun c A ↦ by
        ext u w
        have h : Matrix.of (c • A) = c • Matrix.of A := rfl
        simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, RingHom.id_apply,
          smul_apply, h, map_smul, innerSL_apply_apply] }

private theorem matrixBilinCLM_apply_apply {d : ℕ} (A : Fin d → Fin d → ℝ)
    (u w : EuclideanSpace ℝ (Fin d)) :
    matrixBilinCLM A u w = w.ofLp ⬝ᵥ (Matrix.of A *ᵥ u.ofLp) := by
  change inner ℝ (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (Matrix.of A) u) w = _
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toEuclideanCLM_apply]
  rfl

/-- Explicit matrix kinetic-minus-potential forced Euler--Lagrange equation and acceleration solve:
for $L(q, \dot{q}) = \frac{1}{2}\dot{q}^\top M(q)\dot{q} - V(q)$ with SPD inertia $M(q)$, the
forced Euler--Lagrange equation equals $M(q)\ddot{q} + C(q, \dot{q})\dot{q} + \nabla V(q) =
F(q, \dot{q})$ and solves uniquely for $\ddot{q} = M(q)^{-1}\bigl(F(q, \dot{q}) -
C(q, \dot{q})\dot{q} - \nabla V(q)\bigr)$. -/
theorem matrix_mechanical_acceleration_eq {d : ℕ}
    {M : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {V : EuclideanSpace ℝ (Fin d) → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {q v : ℝ → EuclideanSpace ℝ (Fin d)} {t : ℝ} {a : EuclideanSpace ℝ (Fin d)}
    (hM_symm : ∀ᶠ y in nhds (q t), (M y).IsHermitian) (hM_pos : (M (q t)).PosDef)
    (hM_diff : DifferentiableAt ℝ (fun y i j ↦ M y i j) (q t))
    (hV : DifferentiableAt ℝ V (q t)) (hq : HasDerivAt q (v t) t) (hv : HasDerivAt v a t) :
    (HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦
          2⁻¹ * (u.ofLp ⬝ᵥ (M (q s) *ᵥ u.ofLp)) - V (q s)) (v s))
        (fderiv ℝ (fun y ↦ 2⁻¹ * ((v t).ofLp ⬝ᵥ (M y *ᵥ (v t).ofLp)) - V y) (q t) +
          innerSL ℝ (F (q t) (v t))) t ↔
      (M (q t)).mulVec a.ofLp + (matrixCoriolisVector M (q t) (v t)).ofLp + (∇ V (q t)).ofLp =
        (F (q t) (v t)).ofLp) ∧
    (HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦
          2⁻¹ * (u.ofLp ⬝ᵥ (M (q s) *ᵥ u.ofLp)) - V (q s)) (v s))
        (fderiv ℝ (fun y ↦ 2⁻¹ * ((v t).ofLp ⬝ᵥ (M y *ᵥ (v t).ofLp)) - V y) (q t) +
          innerSL ℝ (F (q t) (v t))) t ↔
      a.ofLp = (M (q t))⁻¹.mulVec ((F (q t) (v t)).ofLp -
        (matrixCoriolisVector M (q t) (v t)).ofLp - (∇ V (q t)).ofLp)) := by
  let g : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
    fun y ↦ matrixBilinCLM (fun i j ↦ M y i j)
  have hM_of : ∀ y, Matrix.of (fun i j ↦ M y i j) = M y := fun y ↦ by ext i j; rfl
  have hg_apply : ∀ y (u w : EuclideanSpace ℝ (Fin d)),
      g y u w = w.ofLp ⬝ᵥ (M y *ᵥ u.ofLp) := fun y u w ↦ by
    dsimp only [g]
    rw [matrixBilinCLM_apply_apply, hM_of y]
  have hkin_eq : ∀ y (u : EuclideanSpace ℝ (Fin d)),
      TauCeti.kineticLagrangian g (y, u) = 2⁻¹ * (u.ofLp ⬝ᵥ (M y *ᵥ u.ofLp)) := fun y u ↦ by
    rw [TauCeti.kineticLagrangian_apply, hg_apply]; ring
  have hsymm : ∀ᶠ y in nhds (q t), (g y).toBilinForm.IsSymm := hM_symm.mono fun y hy ↦ by
    rw [ContinuousLinearMap.isSymm_toBilinForm_iff]
    intro u w
    rw [hg_apply, hg_apply, dotProduct_comm u.ofLp]
    have hT : (M y).transpose = M y := hy.eq
    calc w.ofLp ⬝ᵥ (M y *ᵥ u.ofLp)
        = (M y).vecMul w.ofLp ⬝ᵥ u.ofLp := Matrix.dotProduct_mulVec _ _ _
      _ = (M y).transpose.vecMul w.ofLp ⬝ᵥ u.ofLp := by rw [hT]
      _ = (M y *ᵥ w.ofLp) ⬝ᵥ u.ofLp := by rw [Matrix.vecMul_transpose]
  have hnd : (g (q t)).toBilinForm.Nondegenerate := by
    have hsep : (g (q t)).toBilinForm.SeparatingLeft := fun u hu ↦ by
      by_contra hne
      have hne' : u.ofLp ≠ 0 := fun h ↦ hne (WithLp.ofLp_injective 2 h)
      have hpos := hM_pos.dotProduct_mulVec_pos hne'
      have huu := hu u
      simp only [ContinuousLinearMap.toBilinForm_apply, hg_apply] at huu
      rw [star_trivial] at hpos
      linarith
    refine ⟨hsep, fun w hw ↦ hsep w fun u ↦ ?_⟩
    have hs := ContinuousLinearMap.isSymm_toBilinForm_iff.mp hsymm.self_of_nhds u w
    simpa only [ContinuousLinearMap.toBilinForm_apply, hs] using hw u
  have hg : DifferentiableAt ℝ g (q t) := matrixBilinCLM.differentiableAt.comp (q t) hM_diff
  have hEL := (forced_eulerLagrange_kineticSubPotential_iff (F := fun x v ↦ innerSL ℝ (F x v))
    hsymm hnd hg hV hq hv).1
  simp_rw [hkin_eq] at hEL
  have hfderiv_g : ∀ u' v' w' : EuclideanSpace ℝ (Fin d),
      fderiv ℝ g (q t) u' v' w' =
        ∑ i : Fin d, ∑ j : Fin d,
          fderiv ℝ (fun y ↦ M y i j) (q t) u' * v' j * w' i := fun u' v' w' ↦ by
    have hf : fderiv ℝ g (q t) = matrixBilinCLM.comp (fderiv ℝ (fun y i j ↦ M y i j) (q t)) :=
      (matrixBilinCLM.hasFDerivAt.comp (q t) hM_diff.hasFDerivAt).fderiv
    rw [hf, ContinuousLinearMap.comp_apply, matrixBilinCLM_apply_apply]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
    have hcomp : ∀ i j : Fin d,
        fderiv ℝ (fun y i' j' ↦ M y i' j') (q t) u' i j =
          fderiv ℝ (fun y ↦ M y i j) (q t) u' := fun i j ↦ by
      have hproj : ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)) ∘
            (fun y i' j' ↦ M y i' j') = fun y ↦ M y i j := rfl
      have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ Fin d → ℝ) i)).hasFDerivAt.comp
          (q t) hM_diff.hasFDerivAt
      rw [hproj] at hfd
      exact (congrArg (fun φ : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ φ u') hfd.fderiv).symm
    simp_rw [hcomp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hbasis : ∀ x : EuclideanSpace ℝ (Fin d),
      x = ∑ k : Fin d, x k • EuclideanSpace.single k (1 : ℝ) := fun x ↦ by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr' x]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hC : ∀ i : Fin d,
      TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) (EuclideanSpace.single i 1) =
        (matrixCoriolisVector M (q t) (v t)) i := fun i ↦ by
    rw [TauCeti.Manifold.christoffelFirstKind_apply, hfderiv_g (v t) (v t),
      hfderiv_g (EuclideanSpace.single i 1) (v t) (v t), matrixCoriolisVector_apply]
    have hterm1 : (∑ i' : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun y ↦ M y i' j) (q t) (v t) * v t j * (EuclideanSpace.single i (1 : ℝ)) i') =
        ∑ j : Fin d, ∑ k : Fin d,
          fderiv ℝ (fun y ↦ M y i j) (q t) (EuclideanSpace.single k 1) * v t j * v t k := by
      rw [Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [hi']) (by simp)]
      simp only [PiLp.single_apply, ite_true, mul_one]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hv_eq : fderiv ℝ (fun y ↦ M y i j) (q t) (v t) =
          ∑ k : Fin d, v t k *
            fderiv ℝ (fun y ↦ M y i j) (q t) (EuclideanSpace.single k 1) := by
        conv_lhs => rw [hbasis (v t)]
        rw [map_sum]
        simp [smul_eq_mul]
      rw [hv_eq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm2 : (∑ i' : Fin d, ∑ j : Fin d,
        fderiv ℝ (fun y ↦ M y i' j) (q t) (v t) * v t j * (EuclideanSpace.single i (1 : ℝ)) i') =
        ∑ j : Fin d, ∑ k : Fin d,
          fderiv ℝ (fun y ↦ M y i k) (q t) (EuclideanSpace.single j 1) * v t j * v t k := by
      rw [hterm1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hterm3 : (∑ j : Fin d, ∑ k : Fin d,
        fderiv ℝ (fun y ↦ M y j k) (q t) (EuclideanSpace.single i 1) * v t k * v t j) =
        ∑ j : Fin d, ∑ k : Fin d,
          fderiv ℝ (fun y ↦ M y j k) (q t) (EuclideanSpace.single i 1) * v t j * v t k := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have h12 := congrArg₂ (· + ·) hterm1 hterm2
    rw [h12, hterm3]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, add_mul, sub_mul, div_eq_inv_mul]
  have hvec : g (q t) a + TauCeti.Manifold.christoffelFirstKind g (q t) (v t) (v t) +
        fderiv ℝ V (q t) = innerSL ℝ (F (q t) (v t)) ↔
      (M (q t)).mulVec a.ofLp + (matrixCoriolisVector M (q t) (v t)).ofLp + (∇ V (q t)).ofLp =
        (F (q t) (v t)).ofLp := by
    constructor
    · intro h
      ext i
      have hi := DFunLike.congr_fun h (EuclideanSpace.single i 1)
      simp only [add_apply, hg_apply, hC i, innerSL_apply_apply] at hi
      have hgrad : fderiv ℝ V (q t) (EuclideanSpace.single i 1) = (∇ V (q t)) i := by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
      have hF : inner ℝ (F (q t) (v t)) (EuclideanSpace.single i 1) = (F (q t) (v t)) i := by
        rw [EuclideanSpace.inner_single_right]; simp
      have hM : ((EuclideanSpace.single i (1 : ℝ)).ofLp ⬝ᵥ (M (q t) *ᵥ a.ofLp)) =
          (M (q t) *ᵥ a.ofLp) i := by
        simp [dotProduct]
      rw [hgrad, hF, hM] at hi
      exact hi
    · intro h
      ext w
      rw [hbasis w]
      simp only [map_sum, map_smul, smul_eq_mul, add_apply]
      refine Finset.sum_congr rfl fun i _ ↦ congrArg (w i * ·) ?_
      have hi := congrFun h i
      simp only [Pi.add_apply] at hi
      have hgrad : fderiv ℝ V (q t) (EuclideanSpace.single i 1) = (∇ V (q t)) i := by
        rw [← inner_gradient_left, EuclideanSpace.inner_single_right]; simp
      have hF : innerSL ℝ (F (q t) (v t)) (EuclideanSpace.single i 1) = (F (q t) (v t)) i := by
        rw [innerSL_apply_apply, EuclideanSpace.inner_single_right]; simp
      have hM : g (q t) a (EuclideanSpace.single i 1) = (M (q t) *ᵥ a.ofLp) i := by
        rw [hg_apply]; simp [dotProduct]
      rw [hM, hC i, hgrad, hF]
      exact hi
  have h1 := hEL.trans hvec
  have hsolve := matrix_posDef_mulVec_eq_iff hM_pos a.ofLp
    ((F (q t) (v t)).ofLp - (matrixCoriolisVector M (q t) (v t)).ofLp - (∇ V (q t)).ofLp)
  have hsub : (M (q t)).mulVec a.ofLp + (matrixCoriolisVector M (q t) (v t)).ofLp +
        (∇ V (q t)).ofLp = (F (q t) (v t)).ofLp ↔
      (M (q t)).mulVec a.ofLp =
        (F (q t) (v t)).ofLp - (matrixCoriolisVector M (q t) (v t)).ofLp - (∇ V (q t)).ofLp := by
    constructor <;> intro h <;> ext i <;> have hi := congrFun h i <;>
      simp only [Pi.add_apply, Pi.sub_apply] at hi ⊢ <;> linarith
  exact ⟨h1, h1.trans (hsub.trans hsolve)⟩

/-- Equivalence between Hamilton's equations on the Legendre lift and the Euler--Lagrange
equations. -/
theorem hasDerivAt_linearLegendreMap_hamiltonian_iff {L : E × E → ℝ}
    {w : E × StrongDual ℝ E → E} {q v : ℝ → E} {t : ℝ}
    (hw : DifferentiableAt ℝ w (TauCeti.linearLegendreMap L (q t, v t)))
    (hL : DifferentiableAt ℝ L (q t, v t))
    (hwv : w (TauCeti.linearLegendreMap L (q t, v t)) = v t) :
    HasDerivAt (fun s ↦ TauCeti.linearLegendreMap L (q s, v s))
        ((TauCeti.strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
          (TauCeti.legendreHamiltonian L w) (TauCeti.linearLegendreMap L (q t, v t))) t ↔
      HasDerivAt q (v t) t ∧
        HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L (q s, u)) (v s))
          (fderiv ℝ (fun y ↦ L (y, v t)) (q t)) t :=
  TauCeti.hasDerivAt_linearLegendreMap_iff hw hL hwv

/-- Every Hamiltonian trajectory $\gamma = (q, p)$ where $w$ recovers the velocity from the
momentum solves the second-order Euler--Lagrange equation for $(q, w \circ \gamma)$. -/
theorem eulerLagrange_of_hamiltonianTrajectory {L : E × E → ℝ} {w : E × StrongDual ℝ E → E}
    {γ : ℝ → E × StrongDual ℝ E} {t : ℝ}
    (hγ : HasDerivAt γ
      ((TauCeti.strongDualCotangentSymplecticForm (V := E)).hamiltonianVectorField
        (TauCeti.legendreHamiltonian L w) (γ t)) t)
    (hw : DifferentiableAt ℝ w (γ t)) (hL : DifferentiableAt ℝ L ((γ t).1, w (γ t)))
    (hp : ∀ᶠ s in nhds t, fderiv ℝ (fun v ↦ L ((γ s).1, v)) (w (γ s)) = (γ s).2) :
    HasDerivAt (fun s ↦ (γ s).1) (w (γ t)) t ∧
      TauCeti.linearLegendreMap L ((γ t).1, w (γ t)) = γ t ∧
      HasDerivAt (fun s ↦ fderiv ℝ (fun u ↦ L ((γ s).1, u)) (w (γ s)))
        (fderiv ℝ (fun y ↦ L (y, w (γ t))) (γ t).1) t :=
  TauCeti.eulerLagrange_of_hasDerivAt_hamiltonianVectorField hγ hw hL hp
end SecondOrderMechanics
end ActionAndEulerLagrange

/-! ### 2. Cotangent Bundle, Mechanical Lagrangian, Legendre Transform, and Hamiltonian Flow -/

section CotangentAndHamiltonian
/-- Every cotangent space $T^*_p M$ of an $n$-dimensional manifold $M$ has real dimension $n$. -/
theorem finrank_cotangentSpace_eq {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : M) :
    Module.finrank ℝ (TangentSpace (𝓡 n) p →L[ℝ] ℝ) = n := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) = n
  rw [← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq,
    finrank_euclideanSpace_fin]
/-- The cotangent bundle $T^*M$ of an $n$-dimensional smooth manifold $M$ is a smooth manifold. -/
theorem cotangentBundle_isSmoothManifold {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] :
    IsManifold ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) ∞
      (TauCeti.CotangentBundle (𝓡 n) M) := inferInstance
/-- Every tangent space of the cotangent bundle $T^*M$ of an $n$-dimensional smooth manifold $M$
has real dimension $2n$. -/
theorem finrank_cotangentBundle_tangentSpace_eq_two_mul {n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (z : TauCeti.CotangentBundle (𝓡 n) M) :
    Module.finrank ℝ
      (TangentSpace ((𝓡 n).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) z) = 2 * n := by
  change Module.finrank ℝ (EuclideanSpace ℝ (Fin n) × (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) = 2 * n
  rw [Module.finrank_prod, finrank_euclideanSpace_fin,
    ← LinearMap.toContinuousLinearMap.finrank_eq, Subspace.dual_finrank_eq,
    finrank_euclideanSpace_fin, two_mul]

section MechanicalSystem
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
/-- A mechanical Lagrangian $L(q, \dot{q}) = \frac{1}{2} g_q(\dot{q}, \dot{q}) - V(q)$ associated
with a smooth Riemannian metric $g$ and potential $V$ is hyperregular. -/
theorem mechanicalLagrangian_isHyperregular [FiniteDimensional ℝ E]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q)) (V : Q → ℝ) :
    TauCeti.IsHyperregularLagrangian (TauCeti.mechanicalLagrangian g.inner V) :=
  TauCeti.isHyperregularLagrangian_mechanicalLagrangian g.symm g.pos V
/-- Global Legendre diffeomorphism $\mathbb{F}L : TQ \simeq_{C^\infty} T^*Q$ induced by a smooth
mechanical Lagrangian $L(q, \dot{q}) = \frac{1}{2} g_q(\dot{q}, \dot{q}) - V(q)$. -/
noncomputable def mechanicalLegendreDiffeomorph [FiniteDimensional ℝ E]
    [BoundarylessManifold I.tangent (TangentBundle I Q)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q))
    {V : Q → ℝ} (hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ V) :
    TangentBundle I Q ≃ₘ⟮I.tangent, I.prod 𝓘(ℝ, E →L[ℝ] ℝ)⟯ TauCeti.CotangentBundle I Q :=
  (mechanicalLagrangian_isHyperregular g V).legendreDiffeomorph
    (TauCeti.contMDiff_mechanicalLagrangian g.contMDiff hV)
/-- The forward map of `mechanicalLegendreDiffeomorph` is the mechanical Legendre map. -/
@[simp] theorem coe_mechanicalLegendreDiffeomorph [FiniteDimensional ℝ E]
    [BoundarylessManifold I.tangent (TangentBundle I Q)]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q))
    {V : Q → ℝ} (hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ V) :
    ⇑(mechanicalLegendreDiffeomorph g hV) =
      TauCeti.legendreMap (TauCeti.mechanicalLagrangian g.inner V) :=
  (mechanicalLagrangian_isHyperregular g V).coe_legendreDiffeomorph
    (TauCeti.contMDiff_mechanicalLagrangian g.contMDiff hV)
/-- Fiberwise conjugate momentum $p = g_q(\dot{q}, \cdot)$ under the mechanical Legendre map. -/
theorem legendreMap_mechanical_snd
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q))
    (V : Q → ℝ) (v : TangentBundle I Q) :
    (TauCeti.legendreMap (TauCeti.mechanicalLagrangian g.inner V) v).2 = g.inner v.proj v.2 :=
  TauCeti.legendreMap_mechanicalLagrangian_snd g.symm V v
/-- Explicit mechanical Hamiltonian $H(q, p) = \frac{1}{2} p(g_q^{-1} p) + V(q)$ obtained as the
Legendre dual of $L(q, \dot{q}) = \frac{1}{2} g_q(\dot{q}, \dot{q}) - V(q)$. -/
theorem hamiltonian_mechanical_eq [FiniteDimensional ℝ E]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q))
    (V : Q → ℝ) (z : TauCeti.CotangentBundle I Q) :
    (mechanicalLagrangian_isHyperregular g V).hamiltonian z =
      2⁻¹ * z.2 ((g.inner z.proj).inverse z.2) + V z.proj :=
  (mechanicalLagrangian_isHyperregular g V).hamiltonian_mechanicalLagrangian g.symm z
/-- Variational Legendre--Fenchel characterization: $H(q, p)$ is the global maximum of
$\langle p, \dot{q}\rangle - L(q, \dot{q})$ over all velocities $\dot{q} \in T_q Q$. -/
theorem isGreatest_legendreFenchel_mechanical [FiniteDimensional ℝ E]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q))
    (V : Q → ℝ) (z : TauCeti.CotangentBundle I Q) :
    IsGreatest (Set.range fun v : TangentSpace I z.proj ↦
        z.2 v - TauCeti.mechanicalLagrangian g.inner V (TotalSpace.mk' E z.proj v))
      ((mechanicalLagrangian_isHyperregular g V).hamiltonian z) := by
  let q := z.proj
  let vStar : TangentSpace I q := (g.inner q).inverse z.2
  have hinv : (g.inner q).IsInvertible :=
    (TauCeti.isHyperregularLagrangian_mechanicalLagrangian_iff g.symm V).mp
      (mechanicalLagrangian_isHyperregular g V) q
  have hpair : ∀ w : TangentSpace I q, g.inner q vStar w = z.2 w := fun w ↦
    DFunLike.congr_fun (hinv.self_apply_inverse z.2) w
  refine ⟨⟨vStar, ?_⟩, ?_⟩
  · dsimp only; rw [TauCeti.mechanicalLagrangian_apply, hamiltonian_mechanical_eq]
    change z.2 vStar - (2⁻¹ * g.inner q vStar vStar - V q) = 2⁻¹ * z.2 vStar + V q
    rw [hpair vStar]; ring
  · rintro _ ⟨v, rfl⟩
    dsimp only; rw [TauCeti.mechanicalLagrangian_apply, hamiltonian_mechanical_eq]
    change z.2 v - (2⁻¹ * g.inner q v v - V q) ≤ 2⁻¹ * z.2 vStar + V q
    have hnonneg : 0 ≤ g.inner q (v - vStar) (v - vStar) := by
      by_cases hv : v - vStar = 0
      · simp [hv]
      · exact le_of_lt (g.pos q (v - vStar) hv)
    have hexpand : g.inner q (v - vStar) (v - vStar) =
        g.inner q v v - 2 * z.2 v + z.2 vStar := by
      simp only [map_sub, sub_apply]; rw [g.symm q v vStar, hpair v, hpair vStar]; ring
    linarith
/-- Supremum formula $H(q, p) = \sup_{\dot{q} \in T_q Q} (\langle p, \dot{q}\rangle -
L(q, \dot{q}))$ for the mechanical Hamiltonian. -/
theorem hamiltonian_mechanical_eq_ciSup [FiniteDimensional ℝ E]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q))
    (V : Q → ℝ) (z : TauCeti.CotangentBundle I Q) :
    (mechanicalLagrangian_isHyperregular g V).hamiltonian z = ⨆ v : TangentSpace I z.proj,
      (z.2 v - TauCeti.mechanicalLagrangian g.inner V (TotalSpace.mk' E z.proj v)) :=
  (isGreatest_legendreFenchel_mechanical g V z).csSup_eq.symm
/-- Equivalence of Lagrangian and Hamiltonian integral curves under the Legendre map $\mathbb{F}L$
on a boundaryless configuration manifold $Q$. -/
theorem isMIntegralCurve_mechanicalLegendre_comp_iff [FiniteDimensional ℝ E] [I.Boundaryless]
    (g : ContMDiffRiemannianMetric I ∞ E (fun q : Q ↦ TangentSpace I q))
    {V : Q → ℝ} (hV : ContMDiff I 𝓘(ℝ, ℝ) ∞ V) {γ : ℝ → TangentBundle I Q} :
    IsMIntegralCurve (TauCeti.legendreMap (TauCeti.mechanicalLagrangian g.inner V) ∘ γ)
        ((TauCeti.CotangentBundle.symplecticForm I Q).hamiltonianVectorField
          (mechanicalLagrangian_isHyperregular g V).hamiltonian) ↔
      IsMIntegralCurve γ ((TauCeti.cartanTwoForm (TauCeti.mechanicalLagrangian g.inner V)
          (TauCeti.contMDiff_mechanicalLagrangian g.contMDiff hV)).hamiltonianVectorField
        (TauCeti.lagrangianEnergy (TauCeti.mechanicalLagrangian g.inner V))) :=
  (mechanicalLagrangian_isHyperregular g V).isMIntegralCurve_legendreMap_comp_iff
    (hL := TauCeti.contMDiff_mechanicalLagrangian g.contMDiff hV)
/-- The canonical $2$-form on $T^*Q$ equals minus the exterior derivative $-d\theta$ of the
Liouville $1$-form $\theta$. -/
theorem cotangentSymplecticForm_eq_neg_extDeriv_liouville :
    TauCeti.CotangentBundle.symplecticForm I Q =
      -TauCeti.mextDerivₗ (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) 1 (TauCeti.CotangentBundle.liouvilleForm I Q) :=
  TauCeti.CotangentBundle.symplecticForm_eq_neg_mextDerivₗ
/-- The canonical $2$-form on the cotangent bundle $T^*Q$ is symplectic. -/
theorem cotangentSymplecticForm_isSymplectic :
    (TauCeti.CotangentBundle.symplecticForm I Q).IsSymplectic :=
  TauCeti.CotangentBundle.isSymplectic_symplecticForm
/-- Defining interior-product relation $\iota_{X_H} \omega = dH$ on the cotangent bundle $T^*Q$. -/
theorem interior_hamiltonianVectorField_cotangentSymplecticForm [FiniteDimensional ℝ E]
    (H_func : TauCeti.CotangentBundle I Q → ℝ) :
    TauCeti.RoughForm.interior
        ((TauCeti.CotangentBundle.symplecticForm I Q).hamiltonianVectorField H_func)
        (TauCeti.CotangentBundle.symplecticForm I Q).1 =
      TauCeti.mextDeriv (TauCeti.RoughForm.ofFunction (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) H_func) :=
  TauCeti.SmoothTwoForm.isHamiltonianVectorField_iff_interior_eq.mp
    ((TauCeti.CotangentBundle.isSymplectic_symplecticForm
      (I := I) (M := Q)).isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField H_func)
/-- Conservation of Hamiltonian energy along solutions of the Hamiltonian IVP on any preconnected
time interval. -/
theorem hamiltonian_conserved_along_ivp [FiniteDimensional ℝ E]
    {M_symp : Type*} [TopologicalSpace M_symp] [ChartedSpace H M_symp] [IsManifold I ∞ M_symp]
    {ω₀ : TauCeti.SmoothTwoForm I M_symp} (hω₀ : ω₀.IsSymplectic)
    {H_func : M_symp → ℝ} {calI : Set ℝ} {t₀ : ℝ} {z₀ : M_symp} {γ : ℝ → M_symp}
    (hconn : IsPreconnected calI) (ht₀ : t₀ ∈ calI)
    (hsol : IsManifoldIVPSolution I (ω₀.hamiltonianVectorField H_func) calI t₀ z₀ γ)
    (hH : ∀ t ∈ calI, MDifferentiableAt I 𝓘(ℝ, ℝ) H_func (γ t)) {t : ℝ} (ht : t ∈ calI) :
    H_func (γ t) = H_func z₀ := by
  rw [isManifoldIVPSolution_iff] at hsol; rw [← hsol.2]
  exact (hω₀.isNondegenerate.isHamiltonianVectorField_hamiltonianVectorField
    H_func).apply_eq_of_isMIntegralCurveOn hconn hsol.1 hH ht₀ ht
end MechanicalSystem

/-- In canonical coordinates $(q, p) \in \mathbb{R}^n \times \mathbb{R}^n$, the Hamiltonian vector
field of a differentiable Hamiltonian $H$ is $(\nabla_p H(q, p), -\nabla_q H(q, p))$. -/
theorem canonicalHamiltonianVectorField_eq_gradients {n : ℕ}
    {H_func : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {q p : EuclideanSpace ℝ (Fin n)} (hH : DifferentiableAt ℝ H_func (q, p)) :
    (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
      H_func (q, p) = (∇ (fun p' ↦ H_func (q, p')) p, -∇ (fun q' ↦ H_func (q', p)) q) := by
  let L := fderiv ℝ H_func (q, p)
  have hHq : HasFDerivAt (fun q' ↦ H_func (q', p))
      (L.comp (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) _)) q :=
    hH.hasFDerivAt.comp q ((hasFDerivAt_id q).prodMk (hasFDerivAt_const p q))
  have hHp : HasFDerivAt (fun p' ↦ H_func (q, p'))
      (L.comp (ContinuousLinearMap.inr ℝ _ (EuclideanSpace ℝ (Fin n)))) p :=
    hH.hasFDerivAt.comp p ((hasFDerivAt_const q p).prodMk (hasFDerivAt_id p))
  refine TauCeti.stdSymplecticForm_hamiltonianVectorField ?_
  convert hH.hasFDerivAt using 1
  apply ContinuousLinearMap.ext; intro v
  rw [ContinuousLinearMap.coprod_apply, innerSL_apply_apply, innerSL_apply_apply,
    inner_gradient_left, inner_gradient_left, hHq.fderiv, hHp.fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, ← L.map_add]
  congr 1; ext <;> simp
/-- Canonical Hamilton's equations $\dot{q}(t) = \nabla_p H(q(t), p(t))$, $\dot{p}(t) =
-\nabla_q H(q(t), p(t))$ on $\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem hasDerivAt_canonicalHamiltonEquations_iff {n : ℕ}
    {H_func : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {q p : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ} (hH : DifferentiableAt ℝ H_func (q t, p t)) :
    HasDerivAt (fun s ↦ (q s, p s))
        ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).hamiltonianVectorField
          H_func (q t, p t)) t ↔
      HasDerivAt q (∇ (fun p' ↦ H_func (q t, p')) (p t)) t ∧
        HasDerivAt p (-∇ (fun q' ↦ H_func (q', p t)) (q t)) t := by
  rw [canonicalHamiltonianVectorField_eq_gradients hH]
  exact ⟨fun h ↦ ⟨h.fst, h.snd⟩, fun ⟨hq, hp⟩ ↦ hq.prodMk hp⟩
end CotangentAndHamiltonian

end Papers.arxiv_2507_15678
