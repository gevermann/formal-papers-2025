module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed Al-Kobaisi, Dmitry Ammosov,
   Yalchin Efendiev, Wing Tat Leung, Buzheng Shan, "Dynamic nonlinear multicontinuum
   homogenization of systems with intrinsically evolving microstructure", arXiv:2511.11874,
   https://arxiv.org/abs/2511.11874. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2511_11874.Continua

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic

/-!
# Macroscopic Concentration Transport Derivations and Boundary Flux Expansion

This module formalizes under standard Lean axioms the macroscopic concentration derivations and
rectangular Green–Gauss flux identities of `arXiv:2511.11874` (`arXiv:2511.11874v1`), Section
2.2.1 (with the Lagrangian Appendix A characteristic balance in
`Papers.arxiv_2511_11874.CharacteristicBalance`):

1. **Macroscopic concentration derivation and boundary flux expansion**: differential
   renormalization $(\tilde{\psi} \circ c)_t + \langle v, \nabla(\tilde{\psi} \circ c) \rangle = 0$
   and level-set cancellation $(c \tilde{\psi}(c))_t + \mathrm{div}((c \tilde{\psi}(c)) v) = 0$
   under divergence-free velocity fields, the planar Green–Gauss divergence theorem on
   `planarRect`, Darcy-consistent vs. literal minus-sign velocity boundary flux expansions with an
   explicit coarse-block counterexample witness, single-pressure-continuum vanishing of the
   pressure-coupling flux, and the linearized macroscopic concentration PDE.

## Main declarations

* `Papers.arxiv_2511_11874.advectiveTransport_comp`,
  `Papers.arxiv_2511_11874.advectiveTransport_mul_comp_eq_deriv_add_div`,
  `Papers.arxiv_2511_11874.planarPt`, `Papers.arxiv_2511_11874.rectBoundaryFlux`,
  `Papers.arxiv_2511_11874.setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux`.
* `Papers.arxiv_2511_11874.concMinusVelExpansion`,
  `Papers.arxiv_2511_11874.concDarcyVelExpansion`,
  `Papers.arxiv_2511_11874.concExpandedBoundaryIntegrand`,
  `Papers.arxiv_2511_11874.concDarcyVelExpansion_boundaryIntegrand_eq_expanded`,
  `Papers.arxiv_2511_11874.concMinusVelExpansion_boundaryFlux_ne_expanded_witness`,
  `Papers.arxiv_2511_11874.IsMacroLinearTransportSolOn`.

## Source correspondence

* `paper6.tex`, lines 200–206, 324–330, and 435–467: `advectiveTransport_comp`,
  `advectiveTransport_mul_comp_eq_deriv_add_div`, `rectBoundaryFlux`,
  `setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux`, `concMinusVelExpansion`,
  `concDarcyVelExpansion`, `concExpandedBoundaryIntegrand`,
  `concMinusVelExpansion_boundaryFlux_ne_expanded_witness`, `IsMacroLinearTransportSolOn`.

## Formalization Notes

* `paper6.tex` (`arXiv:2511.11874v1`), Section 2.2.1, lines 455
  and 460–461: the velocity expansion on lines 455 and 460 writes a minus sign on the gravitational
  buoyancy term ($\phi_j^v V_j + \phi_j^{vp} P_j - \phi_j^c C_j e_1$), whereas expanding the
  Darcy relation $v = -\lambda(\nabla p - c e_1) = -\lambda \nabla p + \lambda c e_1$ (for unit
  mobility) gives a plus sign $+\phi_j^c C_j e_1$, which produces the positive third term
  $+(e_1 \cdot n)(\phi_k^c)^2 C_k^2$ written on line 461. Both expansions are formalized
  (`concMinusVelExpansion` and `concDarcyVelExpansion`), `concDarcyVelExpansion` is shown to match
  `concExpandedBoundaryIntegrand` identically, and
  `concMinusVelExpansion_boundaryFlux_ne_expanded_witness` exhibits a smooth concentration profile
  in $[0, 1]$ on `coarseBlockZero` under `dualContinuumIntervals` for which the boundary integrals
  of lines 460 and 461 have opposite strict signs ($-27/16 < 0$ vs. $+27/16 > 0$).
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2511_11874

open Function InnerProductSpace MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Matrix Topology

/-! ### Macroscopic concentration derivation, planar Green–Gauss, and boundary flux expansion -/

section MacroscopicConcentrationDerivation

variable {d N : ℕ}

/-- **Renormalized advective transport identity.** If $c$ satisfies `IsAdvectiveTransportOn` on
$I_t \times \Omega$ and $\tilde{\psi} : \mathbb{R} \to \mathbb{R}$ is differentiable everywhere,
then $\tilde{\psi} \circ c$ is temporally and spatially differentiable on $I_t \times \Omega$ and
satisfies $(\tilde{\psi}(c))_t + \langle v, \nabla(\tilde{\psi}(c)) \rangle = 0$. -/
theorem advectiveTransport_comp
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I_t : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hadv : IsAdvectiveTransportOn v c I_t Ω)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {t : ℝ} (ht : t ∈ I_t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    DifferentiableAt ℝ (fun τ ↦ ψ (c τ x)) t ∧
      DifferentiableAt ℝ (fun y ↦ ψ (c t y)) x ∧
      deriv (fun τ ↦ ψ (c τ x)) t + ⟪v t x, gradient (fun y ↦ ψ (c t y)) x⟫_ℝ = 0 := by
  rw [isAdvectiveTransportOn_iff] at hadv
  obtain ⟨hct, hcx, hpde⟩ := hadv t ht x hx
  have hψt : HasDerivAt (fun τ ↦ ψ (c τ x))
      (deriv ψ (c t x) * deriv (fun τ ↦ c τ x) t) t :=
    (hψ (c t x)).hasDerivAt.comp t hct.hasDerivAt
  have hψx : HasGradientAt (fun y ↦ ψ (c t y))
      (deriv ψ (c t x) • gradient (c t) x) x :=
    HasDerivAt.comp_hasGradientAt (x := x) (hψ (c t x)).hasDerivAt hcx.hasGradientAt
  refine ⟨hψt.differentiableAt, hψx.differentiableAt, ?_⟩
  rw [hψt.deriv, hψx.gradient, inner_smul_right]
  calc deriv ψ (c t x) * deriv (fun τ ↦ c τ x) t +
        deriv ψ (c t x) * ⟪v t x, gradient (c t) x⟫_ℝ
      = deriv ψ (c t x) * (deriv (fun τ ↦ c τ x) t + ⟪v t x, gradient (c t) x⟫_ℝ) := by ring
    _ = 0 := by rw [hpde, mul_zero]

/-- **Level-set advection cancellation.** Under `IsAdvectiveTransportOn v c I_t Ω` and
differentiable $\tilde{\psi} : \mathbb{R} \to \mathbb{R}$, the auxiliary terms
$-c (\tilde{\psi}(c))_t$ and $-\langle c v, \nabla(\tilde{\psi}(c)) \rangle$ cancel identically. -/
theorem levelSet_advection_cancellation
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I_t : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hadv : IsAdvectiveTransportOn v c I_t Ω)
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {t : ℝ} (ht : t ∈ I_t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) :
    -c t x * deriv (fun τ ↦ ψ (c τ x)) t -
      ⟪c t x • v t x, gradient (fun y ↦ ψ (c t y)) x⟫_ℝ = 0 := by
  have hren := (advectiveTransport_comp hadv hψ ht hx).2.2
  rw [inner_smul_left, starRingEnd_apply, star_trivial]
  calc -c t x * deriv (fun τ ↦ ψ (c τ x)) t -
        c t x * ⟪v t x, gradient (fun y ↦ ψ (c t y)) x⟫_ℝ
      = -c t x * (deriv (fun τ ↦ ψ (c τ x)) t +
          ⟪v t x, gradient (fun y ↦ ψ (c t y)) x⟫_ℝ) := by ring
    _ = 0 := by rw [hren, mul_zero]

/-- **Differential renormalization and conservative flux identity.** If $c$ solves
`IsAdvectiveTransportOn v c I_t Ω`, $v(t)$ is classically divergence-free on $\Omega$ and
Fréchet differentiable at $x \in \Omega$, and $\tilde{\psi} : \mathbb{R} \to \mathbb{R}$ is
differentiable, then $c_t \tilde{\psi}(c) + \langle v, \nabla c \rangle \tilde{\psi}(c)$ equals
$(c \tilde{\psi}(c))_t + \mathrm{div}((c \tilde{\psi}(c)) v)$ and both vanish at $(t, x)$. -/
theorem advectiveTransport_mul_comp_eq_deriv_add_div
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I_t : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hadv : IsAdvectiveTransportOn v c I_t Ω)
    (hdiv : ∀ t ∈ I_t, TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (v t))
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ)
    {t : ℝ} (ht : t ∈ I_t) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω)
    (hvx : DifferentiableAt ℝ (v t) x) :
    deriv (fun τ ↦ c τ x) t * ψ (c t x) + ⟪v t x, gradient (c t) x⟫_ℝ * ψ (c t x) =
      deriv (fun τ ↦ c τ x * ψ (c τ x)) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ (c t y * ψ (c t y)) • v t y) x ∧
    deriv (fun τ ↦ c τ x * ψ (c τ x)) t +
      TauCeti.PDE.pointwiseDiv (fun y ↦ (c t y * ψ (c t y)) • v t y) x = 0 := by
  have hadv' := hadv
  rw [isAdvectiveTransportOn_iff] at hadv'
  obtain ⟨hct, hcx, hpde⟩ := hadv' t ht x hx
  obtain ⟨hψt, hψx, hψpde⟩ := advectiveTransport_comp hadv hψ ht hx
  have hprod_t : deriv (fun τ ↦ c τ x * ψ (c τ x)) t =
      deriv (fun τ ↦ c τ x) t * ψ (c t x) + c t x * deriv (fun τ ↦ ψ (c τ x)) t :=
    (hct.hasDerivAt.mul hψt.hasDerivAt).deriv
  have hgrad_prod : gradient (fun y ↦ c t y * ψ (c t y)) x =
      ψ (c t x) • gradient (c t) x + c t x • gradient (fun y ↦ ψ (c t y)) x := by
    have hg := ((hcx.hasFDerivAt.mul hψx.hasFDerivAt).hasGradientAt).gradient
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm
        (c t x • fderiv ℝ (fun y ↦ ψ (c t y)) x + ψ (c t x) • fderiv ℝ (c t) x) =
        c t x • gradient (fun y ↦ ψ (c t y)) x + ψ (c t x) • gradient (c t) x := by
      simp [gradient]
    have hprod_eq : c t * (fun y ↦ ψ (c t y)) = fun y ↦ c t y * ψ (c t y) := rfl
    rw [hprod_eq] at hg
    rw [hg, hdual, add_comm]
  have hdiv_prod : TauCeti.PDE.pointwiseDiv (fun y ↦ (c t y * ψ (c t y)) • v t y) x =
      ⟪v t x, gradient (c t) x⟫_ℝ * ψ (c t x) +
        c t x * ⟪v t x, gradient (fun y ↦ ψ (c t y)) x⟫_ℝ := by
    rw [pointwiseDiv_smul_vec (φ := fun y ↦ c t y * ψ (c t y)) (hcx.mul hψx) hvx,
      (hdiv t ht).pointwiseDiv_eq_zero hx, mul_zero, zero_add, hgrad_prod, inner_add_right,
      inner_smul_right, inner_smul_right]
    ring
  have hsum : deriv (fun τ ↦ c τ x) t * ψ (c t x) + ⟪v t x, gradient (c t) x⟫_ℝ * ψ (c t x) =
      deriv (fun τ ↦ c τ x * ψ (c τ x)) t +
        TauCeti.PDE.pointwiseDiv (fun y ↦ (c t y * ψ (c t y)) • v t y) x := by
    rw [hprod_t, hdiv_prod]
    calc deriv (fun τ ↦ c τ x) t * ψ (c t x) + ⟪v t x, gradient (c t) x⟫_ℝ * ψ (c t x)
        = deriv (fun τ ↦ c τ x) t * ψ (c t x) +
            c t x * (deriv (fun τ ↦ ψ (c τ x)) t + ⟪v t x, gradient (fun y ↦ ψ (c t y)) x⟫_ℝ) +
            ⟪v t x, gradient (c t) x⟫_ℝ * ψ (c t x) := by rw [hψpde, mul_zero, add_zero]
      _ = _ := by ring
  refine ⟨hsum, ?_⟩
  rw [← hsum]
  calc deriv (fun τ ↦ c τ x) t * ψ (c t x) + ⟪v t x, gradient (c t) x⟫_ℝ * ψ (c t x)
      = (deriv (fun τ ↦ c τ x) t + ⟪v t x, gradient (c t) x⟫_ℝ) * ψ (c t x) := by ring
    _ = 0 := by rw [hpde, zero_mul]

/-- On an open domain $\Omega$, if $c$ solves `IsAdvectiveTransportOn v c I_t Ω`, $v(t)$ is
classically divergence-free on $\Omega$, and $\tilde{\psi}$ is differentiable, then
$(t, x) \mapsto c(t, x) \tilde{\psi}(c(t, x))$ solves `IsConservativeTransportOn`. -/
theorem isConservativeTransportOn_mul_comp_of_isOpen
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {c : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I_t : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    (hadv : IsAdvectiveTransportOn v c I_t Ω)
    (hdiv : ∀ t ∈ I_t, TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (v t))
    {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) :
    IsConservativeTransportOn v (fun t x ↦ c t x * ψ (c t x)) I_t Ω := by
  rw [isConservativeTransportOn_iff]
  intro t ht x hx
  have hvx : DifferentiableAt ℝ (v t) x :=
    (hdiv t ht).differentiableOn.differentiableAt (hΩ.mem_nhds hx)
  have hadv' := hadv
  rw [isAdvectiveTransportOn_iff] at hadv'
  obtain ⟨hct, hcx, _⟩ := hadv' t ht x hx
  obtain ⟨hψt, hψx, _⟩ := advectiveTransport_comp hadv hψ ht hx
  exact ⟨hct.mul hψt, (hcx.mul hψx).smul hvx,
    (advectiveTransport_mul_comp_eq_deriv_add_div hadv hdiv hψ ht hx hvx).2⟩

/-- Point $(x_0, x_1)$ in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
def planarPt (x₀ x₁ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x₀, x₁]

/-- Definitional formula for `planarPt`. -/
theorem planarPt_def (x₀ x₁ : ℝ) :
    planarPt x₀ x₁ = WithLp.toLp 2 ![x₀, x₁] := rfl

/-- First coordinate of `planarPt x₀ x₁`. -/
@[simp, grind =]
theorem planarPt_zero (x₀ x₁ : ℝ) : planarPt x₀ x₁ 0 = x₀ := rfl

/-- Second coordinate of `planarPt x₀ x₁`. -/
@[simp, grind =]
theorem planarPt_one (x₀ x₁ : ℝ) : planarPt x₀ x₁ 1 = x₁ := rfl

/-- Eta-reconstruction `planarPt (x 0) (x 1) = x` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =]
theorem planarPt_eta (x : EuclideanSpace ℝ (Fin 2)) : planarPt (x 0) (x 1) = x := by
  ext i; fin_cases i <;> rfl

/-- Smoothness ($C^\infty$) of the uncurried planar point constructor `planarPt`. -/
theorem contDiff_planarPt :
    ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ planarPt p.1 p.2) := by
  let L : (ℝ × ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun p ↦ planarPt p.1 p.2
      map_add' := fun p q ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun r p ↦ by ext i; fin_cases i <;> simp }
  exact L.toContinuousLinearMap.contDiff

/-- Compactness of any closed planar rectangle `planarRect a₀ b₀ a₁ b₁`. -/
theorem isCompact_planarRect (a₀ b₀ a₁ b₁ : ℝ) :
    IsCompact (planarRect a₀ b₀ a₁ b₁) := by
  have himg : planarRect a₀ b₀ a₁ b₁ =
      (fun p : ℝ × ℝ ↦ planarPt p.1 p.2) '' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁) := by
    ext x
    constructor
    · intro hx
      rw [mem_planarRect_iff] at hx
      exact ⟨(x 0, x 1), hx, planarPt_eta x⟩
    · rintro ⟨⟨p₀, p₁⟩, hp, rfl⟩
      rw [mem_planarRect_iff]
      exact ⟨by simpa using hp.1, by simpa using hp.2⟩
  rw [himg]
  exact (isCompact_Icc.prod isCompact_Icc).image contDiff_planarPt.continuous

/-- Product-measure representation of a set integral over `planarRect a₀ b₀ a₁ b₁`. -/
theorem setIntegral_planarRect_eq_prod (a₀ b₀ a₁ b₁ : ℝ)
    (g : EuclideanSpace ℝ (Fin 2) → ℝ) :
    (∫ x in planarRect a₀ b₀ a₁ b₁, g x) =
      ∫ p in Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁, g (planarPt p.1 p.2) := by
  have hpre1 : planarRect a₀ b₀ a₁ b₁ =
      (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹'
        ((@MeasurableEquiv.finTwoArrow ℝ _) ⁻¹' (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)) := by
    ext x
    rw [mem_planarRect_iff]
    exact Iff.rfl
  have hfun : ∀ x : EuclideanSpace ℝ (Fin 2),
      g x = (fun p : ℝ × ℝ ↦ g (planarPt p.1 p.2))
        (MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) := fun x ↦ by
    simp [planarPt_eta]
  rw [hpre1]
  have hfun' : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g x) =
      fun x ↦ (fun p : ℝ × ℝ ↦ g (planarPt p.1 p.2))
        (MeasurableEquiv.finTwoArrow (WithLp.ofLp x)) := funext hfun
  rw [hfun', setIntegral_preimage_ofLp _
    (fun y : Fin 2 → ℝ ↦ (fun p : ℝ × ℝ ↦ g (planarPt p.1 p.2)) (MeasurableEquiv.finTwoArrow y))]
  have hmp := volume_preserving_finTwoArrow ℝ
  exact hmp.setIntegral_preimage_emb MeasurableEquiv.finTwoArrow.measurableEmbedding
    (fun p : ℝ × ℝ ↦ g (planarPt p.1 p.2)) (Set.Icc a₀ b₀ ×ˢ Set.Icc a₁ b₁)

/-- First-coordinate curve derivative of `planarPt` along the $0$-th standard basis vector. -/
theorem hasDerivAt_planarPt_fst (x₀ x₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planarPt s x₁)
      (EuclideanSpace.basisFun (Fin 2) ℝ 0) x₀ := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have haff : (fun s : ℝ ↦ planarPt s x₁) = fun s ↦ L s + planarPt 0 x₁ := by
    ext s i
    fin_cases i <;> simp [L, EuclideanSpace.basisFun_apply]
  rw [haff]
  simpa [L] using (L.hasDerivAt (x := x₀)).add_const (planarPt 0 x₁)

/-- Second-coordinate curve derivative of `planarPt` along the $1$-st standard basis vector. -/
theorem hasDerivAt_planarPt_snd (x₀ x₁ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ planarPt x₀ s)
      (EuclideanSpace.basisFun (Fin 2) ℝ 1) x₁ := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  have haff : (fun s : ℝ ↦ planarPt x₀ s) = fun s ↦ L s + planarPt x₀ 0 := by
    ext s i
    fin_cases i <;> simp [L, EuclideanSpace.basisFun_apply]
  rw [haff]
  simpa [L] using (L.hasDerivAt (x := x₁)).add_const (planarPt x₀ 0)

/-- Outward normal boundary flux of a planar vector field $F : \mathbb{R}^2 \to \mathbb{R}^2$
across the boundary of $[a_0, b_0] \times [a_1, b_1]$:
$\int_{a_1}^{b_1} (F_0(b_0, x_1) - F_0(a_0, x_1))\,dx_1 +
\int_{a_0}^{b_0} (F_1(x_0, b_1) - F_1(x_0, a_1))\,dx_0$. -/
def rectBoundaryFlux (a₀ b₀ a₁ b₁ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ x₁ in a₁..b₁, (F (planarPt b₀ x₁) 0 - F (planarPt a₀ x₁) 0)) +
    ∫ x₀ in a₀..b₀, (F (planarPt x₀ b₁) 1 - F (planarPt x₀ a₁) 1)

/-- Pointwise evaluation formula for `rectBoundaryFlux`. -/
@[simp, grind =]
theorem rectBoundaryFlux_apply (a₀ b₀ a₁ b₁ : ℝ)
    (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) :
    rectBoundaryFlux a₀ b₀ a₁ b₁ F =
      (∫ x₁ in a₁..b₁, (F (planarPt b₀ x₁) 0 - F (planarPt a₀ x₁) 0)) +
        ∫ x₀ in a₀..b₀, (F (planarPt x₀ b₁) 1 - F (planarPt x₀ a₁) 1) := rfl

/-- Definitional alias for `rectBoundaryFlux_apply`. -/
alias rectBoundaryFlux_def := rectBoundaryFlux_apply

/-- **Planar Green–Gauss divergence theorem on `planarRect`.** For any $C^1$ planar vector field
$F : \mathbb{R}^2 \to \mathbb{R}^2$, when $a_0 \le b_0$ and $a_1 \le b_1$, the set integral of
$\mathrm{div}\,F$ over $[a_0, b_0] \times [a_1, b_1]$ equals `rectBoundaryFlux a₀ b₀ a₁ b₁ F`. -/
theorem setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux
    {a₀ b₀ a₁ b₁ : ℝ} (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁)
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hF : ContDiff ℝ 1 F) :
    (∫ x in planarRect a₀ b₀ a₁ b₁, TauCeti.PDE.pointwiseDiv F x) =
      rectBoundaryFlux a₀ b₀ a₁ b₁ F := by
  have hF_diff : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hcoord_cont : ∀ i : Fin 2,
      Continuous (fun x ↦ TauCeti.PDE.coordPartial (fun y ↦ F y i) i x) := fun i ↦ by
    have hFi : ContDiff ℝ 1 (fun y ↦ F y i) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
    have hcont := (ContinuousLinearMap.apply ℝ ℝ
      (EuclideanSpace.basisFun (Fin 2) ℝ i)).continuous.comp (hFi.continuous_fderiv one_ne_zero)
    exact hcont
  have hint : ∀ i : Fin 2, IntegrableOn
      (fun x ↦ TauCeti.PDE.coordPartial (fun y ↦ F y i) i x)
      (planarRect a₀ b₀ a₁ b₁) := fun i ↦
    (hcoord_cont i).continuousOn.integrableOn_compact (isCompact_planarRect a₀ b₀ a₁ b₁)
  have hdiv_eq : ∀ x, TauCeti.PDE.pointwiseDiv F x =
      TauCeti.PDE.coordPartial (fun y ↦ F y 0) 0 x +
        TauCeti.PDE.coordPartial (fun y ↦ F y 1) 1 x := fun x ↦ by
    rw [TauCeti.PDE.pointwiseDiv_eq_sum_coordPartial (hF_diff x), Fin.sum_univ_two]
  simp_rw [hdiv_eq]
  rw [MeasureTheory.integral_add (hint 0) (hint 1), rectBoundaryFlux_def]
  congr 1
  · rw [setIntegral_planarRect_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hprod_int : Integrable
        (fun p : ℝ × ℝ ↦ TauCeti.PDE.coordPartial (fun y ↦ F y 0) 0 (planarPt p.1 p.2))
        ((volume.restrict (Set.Icc a₀ b₀)).prod (volume.restrict (Set.Icc a₁ b₁))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hcoord_cont 0).comp contDiff_planarPt.continuous).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.integral_prod_symm _ hprod_int, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h₁]
    refine intervalIntegral.integral_congr fun x₁ _ ↦ ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₀]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x₀ ↦ F (planarPt x₀ x₁) 0) (fun x₀ _ ↦ ?_) ?_
    · have hF0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ F y 0)
          (fderiv ℝ (fun y ↦ F y 0) (planarPt x₀ x₁)) (planarPt x₀ x₁) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.comp
          (planarPt x₀ x₁) (hF_diff _)).hasFDerivAt
      have hc0 := HasFDerivAt.comp_hasDerivAt x₀ hF0 (hasDerivAt_planarPt_fst x₀ x₁)
      simpa [TauCeti.PDE.coordPartial_def, Function.comp_def] using hc0
    · exact (((hcoord_cont 0).comp contDiff_planarPt.continuous).comp
        (continuous_id.prodMk continuous_const)).intervalIntegrable a₀ b₀
  · rw [setIntegral_planarRect_eq_prod, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hprod_int : Integrable
        (fun p : ℝ × ℝ ↦ TauCeti.PDE.coordPartial (fun y ↦ F y 1) 1 (planarPt p.1 p.2))
        ((volume.restrict (Set.Icc a₀ b₀)).prod (volume.restrict (Set.Icc a₁ b₁))) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((hcoord_cont 1).comp contDiff_planarPt.continuous).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [MeasureTheory.integral_prod _ hprod_int, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le h₀]
    refine intervalIntegral.integral_congr fun x₀ _ ↦ ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h₁]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x₁ ↦ F (planarPt x₀ x₁) 1) (fun x₁ _ ↦ ?_) ?_
    · have hF1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ F y 1)
          (fderiv ℝ (fun y ↦ F y 1) (planarPt x₀ x₁)) (planarPt x₀ x₁) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt.comp
          (planarPt x₀ x₁) (hF_diff _)).hasFDerivAt
      have hc1 := HasFDerivAt.comp_hasDerivAt x₁ hF1 (hasDerivAt_planarPt_snd x₀ x₁)
      simpa [TauCeti.PDE.coordPartial_def, Function.comp_def] using hc1
    · exact (((hcoord_cont 1).comp contDiff_planarPt.continuous).comp
        (continuous_const.prodMk continuous_id)).intervalIntegrable a₁ b₁

/-- Literal minus-sign velocity ansatz
$\sum_j (\phi_j^v(x) V_j + P_j \phi_j^{vp}(x) - \phi_j^c(x) C_j e_1)$ on an RVE. -/
def concMinusVelExpansion [NeZero d]
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φvp : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φc : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin d)) (P C : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, (φv j x • V j + P j • φvp j x - (φc j x * C j) • gravityUnitVec d)

/-- Pointwise evaluation formula for `concMinusVelExpansion`. -/
@[simp, grind =]
theorem concMinusVelExpansion_apply [NeZero d]
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φvp : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φc : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin d)) (P C : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    concMinusVelExpansion φv φvp φc V P C x =
      ∑ j : Fin N, (φv j x • V j + P j • φvp j x - (φc j x * C j) • gravityUnitVec d) := rfl

/-- Definitional alias for `concMinusVelExpansion_apply`. -/
alias concMinusVelExpansion_def := concMinusVelExpansion_apply

/-- Darcy-consistent plus-sign velocity ansatz
$\sum_j (\phi_j^v(x) V_j + P_j \phi_j^{vp}(x) + \phi_j^c(x) C_j e_1)$ matching
$v = -\lambda(\nabla p - c e_1) = -\lambda \nabla p + \lambda c e_1$ at unit mobility. -/
def concDarcyVelExpansion [NeZero d]
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φvp : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φc : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin d)) (P C : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ j : Fin N, (φv j x • V j + P j • φvp j x + (φc j x * C j) • gravityUnitVec d)

/-- Pointwise evaluation formula for `concDarcyVelExpansion`. -/
@[simp, grind =]
theorem concDarcyVelExpansion_apply [NeZero d]
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φvp : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φc : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin d)) (P C : Fin N → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    concDarcyVelExpansion φv φvp φc V P C x =
      ∑ j : Fin N, (φv j x • V j + P j • φvp j x + (φc j x * C j) • gravityUnitVec d) := rfl

/-- Definitional alias for `concDarcyVelExpansion_apply`. -/
alias concDarcyVelExpansion_def := concDarcyVelExpansion_apply

/-- Expanded normal boundary-flux integrand
$\sum_j \phi_j^v(x) \phi_k^c(x) \langle V_j, n \rangle C_k +
\sum_j (\langle \phi_j^{vp}(x), n \rangle \phi_k^c(x)) P_j C_k +
\langle e_1, n \rangle (\phi_k^c(x))^2 C_k^2$ for the $k$-th continuum. -/
def concExpandedBoundaryIntegrand [NeZero d]
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φvp : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φc : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin d)) (P C : Fin N → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∑ j : Fin N, φv j x * φc k x * ⟪V j, n⟫_ℝ * C k) +
    (∑ j : Fin N, (⟪φvp j x, n⟫_ℝ * φc k x) * P j * C k) +
    ⟪gravityUnitVec d, n⟫_ℝ * (φc k x) ^ 2 * (C k) ^ 2

/-- Pointwise evaluation formula for `concExpandedBoundaryIntegrand`. -/
@[simp, grind =]
theorem concExpandedBoundaryIntegrand_apply [NeZero d]
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φvp : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (φc : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin N → EuclideanSpace ℝ (Fin d)) (P C : Fin N → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    concExpandedBoundaryIntegrand φv φvp φc V P C n k x =
      (∑ j : Fin N, φv j x * φc k x * ⟪V j, n⟫_ℝ * C k) +
        (∑ j : Fin N, (⟪φvp j x, n⟫_ℝ * φc k x) * P j * C k) +
        ⟪gravityUnitVec d, n⟫_ℝ * (φc k x) ^ 2 * (C k) ^ 2 := rfl

/-- Definitional alias for `concExpandedBoundaryIntegrand_apply`. -/
alias concExpandedBoundaryIntegrand_def := concExpandedBoundaryIntegrand_apply

/-- **Consistency of `concDarcyVelExpansion` with `darcyVelocity` at unit mobility.** When
$\lambda \equiv 1$, $p(x) = \sum_j \phi_j^p(x) P_j$ with differentiable $\phi_j^p$, and
$c_{\mathrm{exp}}(x) = \sum_j \phi_j^c(x) C_j$, `darcyVelocity` equals `concDarcyVelExpansion`
with $V = 0$ and $\phi_j^{vp} = -\nabla \phi_j^p$. -/
theorem darcyVelocity_unit_mob_eq_concDarcyVelExpansion [NeZero d]
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φp φc : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (P C : Fin N → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hφp : ∀ j, DifferentiableAt ℝ (φp j) x) :
    darcyVelocity (fun _ _ ↦ (1 : ℝ)) (fun y ↦ ∑ j, φc j y * C j)
      (fun y ↦ ∑ j, φp j y * P j) x =
      concDarcyVelExpansion φv (fun j y ↦ -gradient (φp j) y) φc 0 P C x := by
  have hsum_fderiv : HasFDerivAt (fun y ↦ ∑ j : Fin N, φp j y * P j)
      (∑ j : Fin N, P j • fderiv ℝ (φp j) x) x := by
    have hs := HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦
      ((hφp j).hasFDerivAt.mul_const (P j))
    simpa [smul_comm] using hs
  have hgrad : gradient (fun y ↦ ∑ j : Fin N, φp j y * P j) x =
      ∑ j : Fin N, P j • gradient (φp j) x := by
    apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).injective
    rw [toDual_gradient, hsum_fderiv.fderiv]
    simp [gradient]
  rw [darcyVelocity_def, hgrad, one_smul, concDarcyVelExpansion_def]
  simp only [Pi.zero_apply, smul_zero, zero_add, Finset.sum_smul, smul_neg,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

private lemma sum_piecewiseConstConcBasis_mul_indicator_eq {I : Fin N → Set ℝ}
    (hdisj : Pairwise (Disjoint on I)) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (C : Fin N → ℝ) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ m : Fin N, piecewiseConstConcBasis I R_ω c m x * C m) * continuumIndicator I k (c x) =
      piecewiseConstConcBasis I R_ω c k x * C k := by
  rw [Finset.sum_mul, Finset.sum_eq_single k]
  · rw [mul_right_comm, piecewiseConstConcBasis_mul_continuumIndicator_self]
  · intro m _ hmk
    have hzero : continuumIndicator I k (c x) * piecewiseConstConcBasis I R_ω c m x = 0 := by
      rw [continuumIndicator_mul_piecewiseConstConcBasis hdisj, ite_eq_right]
      intro h; exact absurd h hmk
    calc piecewiseConstConcBasis I R_ω c m x * C m * continuumIndicator I k (c x)
        = (continuumIndicator I k (c x) * piecewiseConstConcBasis I R_ω c m x) * C m := by ring
      _ = 0 := by rw [hzero, zero_mul]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma sum_piecewiseConstConcBasis_mul_self_eq {I : Fin N → Set ℝ}
    (hdisj : Pairwise (Disjoint on I)) (R_ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → ℝ) (C : Fin N → ℝ) (k : Fin N)
    (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin N, piecewiseConstConcBasis I R_ω c j x * C j) *
      (piecewiseConstConcBasis I R_ω c k x * C k) =
      (piecewiseConstConcBasis I R_ω c k x) ^ 2 * (C k) ^ 2 := by
  rw [Finset.sum_mul, Finset.sum_eq_single k]
  · ring
  · intro j _ hjk
    rw [piecewiseConstConcBasis_def I R_ω c j x, piecewiseConstConcBasis_def I R_ω c k x]
    have hzero := continuumIndicator_mul_eq_zero_of_ne hdisj hjk (c x)
    calc continuumScaleFactor I R_ω c j * continuumIndicator I j (c x) * C j *
          (continuumScaleFactor I R_ω c k * continuumIndicator I k (c x) * C k)
        = continuumScaleFactor I R_ω c j * continuumScaleFactor I R_ω c k * C j * C k *
            (continuumIndicator I j (c x) * continuumIndicator I k (c x)) := by ring
      _ = 0 := by rw [hzero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- **Pointwise agreement of `concDarcyVelExpansion` and `concExpandedBoundaryIntegrand`.** For
pairwise disjoint continuum intervals $I$ with $\phi_i^c = \mathrm{piecewiseConstConcBasis}\;I\;
R_\omega\;c\;i$, the Darcy-consistent boundary flux integrand equals
`concExpandedBoundaryIntegrand` identically at every point and normal vector. -/
theorem concDarcyVelExpansion_boundaryIntegrand_eq_expanded [NeZero d]
    {I : Fin N → Set ℝ} (hdisj : Pairwise (Disjoint on I))
    (R_ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φvp : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : Fin N → EuclideanSpace ℝ (Fin d)) (P C : Fin N → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪concDarcyVelExpansion φv φvp (piecewiseConstConcBasis I R_ω c) V P C x, n⟫_ℝ *
        (∑ m : Fin N, piecewiseConstConcBasis I R_ω c m x * C m) *
          continuumIndicator I k (c x) =
      concExpandedBoundaryIntegrand φv φvp (piecewiseConstConcBasis I R_ω c) V P C n k x := by
  rw [mul_assoc, sum_piecewiseConstConcBasis_mul_indicator_eq hdisj, concDarcyVelExpansion_def,
    concExpandedBoundaryIntegrand_def, sum_inner]
  simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    Finset.sum_add_distrib, add_mul, Finset.sum_mul]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · calc (∑ j : Fin N, piecewiseConstConcBasis I R_ω c j x * C j * ⟪gravityUnitVec d, n⟫_ℝ *
          (piecewiseConstConcBasis I R_ω c k x * C k))
        = (∑ j : Fin N, piecewiseConstConcBasis I R_ω c j x * C j) *
            (piecewiseConstConcBasis I R_ω c k x * C k) * ⟪gravityUnitVec d, n⟫_ℝ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ⟪gravityUnitVec d, n⟫_ℝ * (piecewiseConstConcBasis I R_ω c k x) ^ 2 * (C k) ^ 2 := by
          rw [sum_piecewiseConstConcBasis_mul_self_eq hdisj]; ring

/-- **Buoyancy sign discrepancy for `concMinusVelExpansion`.** Under pairwise disjoint continuum
intervals $I$ with $\phi_i^c = \mathrm{piecewiseConstConcBasis}\;I\;R_\omega\;c\;i$, the literal
minus-sign velocity ansatz produces $-\langle e_1, n \rangle (\phi_k^c(x))^2 C_k^2$ on the third
term rather than $+\langle e_1, n \rangle (\phi_k^c(x))^2 C_k^2$. -/
theorem concMinusVelExpansion_boundaryIntegrand_eq [NeZero d]
    {I : Fin N → Set ℝ} (hdisj : Pairwise (Disjoint on I))
    (R_ω : Set (EuclideanSpace ℝ (Fin d))) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φv : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (φvp : Fin N → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (V : Fin N → EuclideanSpace ℝ (Fin d)) (P C : Fin N → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (k : Fin N) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪concMinusVelExpansion φv φvp (piecewiseConstConcBasis I R_ω c) V P C x, n⟫_ℝ *
        (∑ m : Fin N, piecewiseConstConcBasis I R_ω c m x * C m) *
          continuumIndicator I k (c x) =
      (∑ j : Fin N, φv j x * piecewiseConstConcBasis I R_ω c k x * ⟪V j, n⟫_ℝ * C k) +
        (∑ j : Fin N, (⟪φvp j x, n⟫_ℝ * piecewiseConstConcBasis I R_ω c k x) * P j * C k) -
        ⟪gravityUnitVec d, n⟫_ℝ * (piecewiseConstConcBasis I R_ω c k x) ^ 2 * (C k) ^ 2 := by
  rw [mul_assoc, sum_piecewiseConstConcBasis_mul_indicator_eq hdisj, concMinusVelExpansion_def,
    sum_inner]
  simp only [inner_sub_left, inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, sub_mul, add_mul, Finset.sum_mul]
  congr 1
  · congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
  · calc (∑ j : Fin N, piecewiseConstConcBasis I R_ω c j x * C j * ⟪gravityUnitVec d, n⟫_ℝ *
          (piecewiseConstConcBasis I R_ω c k x * C k))
        = (∑ j : Fin N, piecewiseConstConcBasis I R_ω c j x * C j) *
            (piecewiseConstConcBasis I R_ω c k x * C k) * ⟪gravityUnitVec d, n⟫_ℝ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ⟪gravityUnitVec d, n⟫_ℝ * (piecewiseConstConcBasis I R_ω c k x) ^ 2 * (C k) ^ 2 := by
          rw [sum_piecewiseConstConcBasis_mul_self_eq hdisj]; ring

/-- **Single-pressure-continuum vanishing of the pressure-coupling boundary flux.** When a single
pressure continuum has unit basis $\phi_0^p \equiv 1$ and $\phi_0^{vp} = -\lambda \nabla \phi_0^p$,
the $P_j C_k$ coupling sum vanishes identically and `concExpandedBoundaryIntegrand` reduces to its
advective and buoyancy terms. -/
theorem concExpandedBoundaryIntegrand_single_pressure_vanish [NeZero d]
    (mob : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d) → ℝ)
    (φv φc : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : Fin 1 → EuclideanSpace ℝ (Fin d)) (P C : Fin 1 → ℝ)
    (n : EuclideanSpace ℝ (Fin d)) (k : Fin 1) (x : EuclideanSpace ℝ (Fin d)) :
    (∑ j : Fin 1,
        (⟪-(mob (c x) x • gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x), n⟫_ℝ *
          φc k x) * P j * C k) = 0 ∧
    concExpandedBoundaryIntegrand φv
        (fun _ y ↦ -(mob (c y) y • gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) y))
        φc V P C n k x =
      (∑ j : Fin 1, φv j x * φc k x * ⟪V j, n⟫_ℝ * C k) +
        ⟪gravityUnitVec d, n⟫_ℝ * (φc k x) ^ 2 * (C k) ^ 2 := by
  have hg : gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ)) x = 0 := by simp
  refine ⟨by simp [hg], ?_⟩
  rw [concExpandedBoundaryIntegrand_def]
  simp [hg]

/-- Smooth affine benchmark concentration $c(x) = \frac{10}{9} x_0$ mapping `coarseBlockZero`
into $[0, 1]$. -/
def coarseBlockLinearConc (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (10 / 9 : ℝ) * x 0

/-- Pointwise evaluation formula for `coarseBlockLinearConc`. -/
@[simp, grind =]
theorem coarseBlockLinearConc_apply (x : EuclideanSpace ℝ (Fin 2)) :
    coarseBlockLinearConc x = (10 / 9 : ℝ) * x 0 := rfl

/-- Definitional alias for `coarseBlockLinearConc_apply`. -/
alias coarseBlockLinearConc_def := coarseBlockLinearConc_apply

/-- **Standing-assumption boundary-flux counterexample for `concMinusVelExpansion`.** On
`coarseBlockZero` ($R_0 = [0, 9/10] \times [0, 3]$) with smooth concentration
$c(x) = \frac{10}{9} x_0 \in [0, 1]$, `dualContinuumIntervals`, $V = 0$, $P = 0$, $k = 0$, and
$C_i = \mathrm{macroscopicConcentration}\;\mathrm{dualContinuumIntervals}\;R_0\;c\;i$:
1. $c$ is $C^\infty$ and maps $R_0$ into $[0, 1]$;
2. `continuumVolume dualContinuumIntervals coarseBlockZero c 0 = 27 / 20 > 0` and
   `macroscopicConcentration dualContinuumIntervals coarseBlockZero c 0 = 81 / 80 > 0`;
3. the outward boundary flux of the `concMinusVelExpansion` flux vector across $\partial R_0$ is
   $-27 / 16 < 0$, whereas the outward boundary flux of the expanded flux vector across
   $\partial R_0$ is $+27 / 16 > 0$, hence the two boundary integrals are strictly unequal. -/
theorem concMinusVelExpansion_boundaryFlux_ne_expanded_witness :
    let c := coarseBlockLinearConc
    let φc := piecewiseConstConcBasis dualContinuumIntervals coarseBlockZero c
    let C := macroscopicConcentration dualContinuumIntervals coarseBlockZero c
    let F_minus : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      ((∑ m : Fin 2, φc m x * C m) * continuumIndicator dualContinuumIntervals 0 (c x)) •
        concMinusVelExpansion 0 0 φc 0 0 C x
    let F_exp : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x ↦
      ((φc 0 x) ^ 2 * (C 0) ^ 2) • gravityUnitVec 2
    ContDiff ℝ ∞ c ∧
    (∀ x ∈ coarseBlockZero, c x ∈ Set.Icc (0 : ℝ) 1) ∧
    continuumVolume dualContinuumIntervals coarseBlockZero c 0 = 27 / 20 ∧
    0 < continuumVolume dualContinuumIntervals coarseBlockZero c 0 ∧
    macroscopicConcentration dualContinuumIntervals coarseBlockZero c 0 = 81 / 80 ∧
    0 < macroscopicConcentration dualContinuumIntervals coarseBlockZero c 0 ∧
    (∀ n x, ⟪F_exp x, n⟫_ℝ = concExpandedBoundaryIntegrand 0 0 φc 0 0 C n 0 x) ∧
    rectBoundaryFlux 0 (9 / 10) 0 3 F_minus < 0 ∧
    0 < rectBoundaryFlux 0 (9 / 10) 0 3 F_exp ∧
    rectBoundaryFlux 0 (9 / 10) 0 3 F_minus ≠ rectBoundaryFlux 0 (9 / 10) 0 3 F_exp := by
  intro c φc C F_minus F_exp
  have hc_smooth : ContDiff ℝ ∞ c :=
    contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hc_Icc : ∀ x ∈ coarseBlockZero, c x ∈ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    rw [coarseBlockZero_def, Set.mem_ofPred_eq] at hx
    rw [Set.mem_Icc]
    have hcx : c x = (10 / 9 : ℝ) * x 0 := rfl
    rw [hcx]
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  let R_right := planarRect (9 / 20) (9 / 10) 0 3
  have hsub : R_right ⊆ coarseBlockZero := by
    intro x hx
    rw [mem_planarRect_iff] at hx
    rw [coarseBlockZero_def, Set.mem_ofPred_eq]
    exact ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
  have hind_on_right : ∀ x ∈ R_right, continuumIndicator dualContinuumIntervals 0 (c x) = 1 := by
    intro x hx
    rw [mem_planarRect_iff] at hx
    refine continuumIndicator_mem ?_
    rw [dualContinuumIntervals_zero, Set.mem_Icc]
    have hcx : c x = (10 / 9 : ℝ) * x 0 := rfl
    rw [hcx]
    exact ⟨by linarith [hx.1.1], by linarith [hx.1.2]⟩
  have hind_off_right : ∀ x ∈ coarseBlockZero, x ∉ R_right →
      continuumIndicator dualContinuumIntervals 0 (c x) = 0 := by
    intro x hx hnot
    rw [coarseBlockZero_def, Set.mem_ofPred_eq] at hx
    rw [mem_planarRect_iff, not_and] at hnot
    refine continuumIndicator_notMem fun hmem ↦ ?_
    rw [dualContinuumIntervals_zero, Set.mem_Icc] at hmem
    have hcx : c x = (10 / 9 : ℝ) * x 0 := rfl
    rw [hcx] at hmem
    exact hnot ⟨by linarith [hmem.1], hx.1.2⟩ hx.2
  have hvol : continuumVolume dualContinuumIntervals coarseBlockZero c 0 = 27 / 20 := by
    rw [continuumVolume_def]
    have hsdiff := MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (μ := volume) (f := fun x ↦ continuumIndicator dualContinuumIntervals 0 (c x))
      (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x hx ↦ hind_off_right x hx.1 hx.2)
    change ∫ x in coarseBlockZero, continuumIndicator dualContinuumIntervals 0 (c x) = 27 / 20
    change ∫ x in coarseBlockZero, continuumIndicator dualContinuumIntervals 0 (c x) =
      ∫ x in R_right, continuumIndicator dualContinuumIntervals 0 (c x) at hsdiff
    rw [hsdiff]
    have hcongr : (∫ x in R_right, continuumIndicator dualContinuumIntervals 0 (c x)) =
        ∫ _x in R_right, (1 : ℝ) :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) hind_on_right
    rw [hcongr, setIntegral_const_planarRect (by norm_num) (by norm_num)]
    norm_num
  have hconc : macroscopicConcentration dualContinuumIntervals coarseBlockZero c 0 = 81 / 80 := by
    rw [macroscopicConcentration_def]
    have hsdiff := MeasureTheory.setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
      (μ := volume) (f := fun x ↦ c x * continuumIndicator dualContinuumIntervals 0 (c x))
      (measurableSet_planarRect _ _ _ _).nullMeasurableSet hsub
      (Filter.Eventually.of_forall fun x hx ↦ by rw [hind_off_right x hx.1 hx.2, mul_zero])
    change ∫ x in coarseBlockZero, c x * continuumIndicator dualContinuumIntervals 0 (c x) =
      81 / 80
    change ∫ x in coarseBlockZero, c x * continuumIndicator dualContinuumIntervals 0 (c x) =
      ∫ x in R_right, c x * continuumIndicator dualContinuumIntervals 0 (c x) at hsdiff
    rw [hsdiff]
    have hcongr : (∫ x in R_right, c x * continuumIndicator dualContinuumIntervals 0 (c x)) =
        ∫ x in R_right, (10 / 9 : ℝ) * x 0 :=
      MeasureTheory.setIntegral_congr_fun (measurableSet_planarRect _ _ _ _) fun x hx ↦ by
        rw [hind_on_right x hx, mul_one]; rfl
    rw [hcongr]
    let G : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ ((5 / 9 : ℝ) * (x 0) ^ 2) • gravityUnitVec 2
    have hG_smooth : ContDiff ℝ 1 G :=
      ((contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.pow 2)).smul
        contDiff_const)
    have hG_div : ∀ x, TauCeti.PDE.pointwiseDiv G x = (10 / 9 : ℝ) * x 0 := by
      intro x
      have hsc : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (5 / 9 : ℝ) * (y 0) ^ 2)
          (((10 / 9 : ℝ) * x 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
        have hp : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0)
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
          rw [hasGradientAt_iff_hasFDerivAt]
          refine (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.congr_fderiv ?_
          ext v; simp [toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        have hd : HasDerivAt (fun s : ℝ ↦ (5 / 9 : ℝ) * s ^ 2) ((10 / 9 : ℝ) * x 0) (x 0) :=
          ((hasDerivAt_pow 2 (x 0)).const_mul (5 / 9 : ℝ)).congr_deriv (by ring)
        have hc := HasDerivAt.comp_hasGradientAt (f := fun s : ℝ ↦ (5 / 9 : ℝ) * s ^ 2)
          (x := x) hd hp
        simpa [Function.comp_def] using hc
      rw [pointwiseDiv_smul_vec hsc.differentiableAt (differentiableAt_const _),
        TauCeti.PDE.pointwiseDiv_const, mul_zero, zero_add, hsc.gradient, inner_smul_right,
        inner_gravityUnitVec_left, PiLp.single_apply]
      simp
    simp_rw [← hG_div]
    rw [setIntegral_pointwiseDiv_planarRect_eq_rectBoundaryFlux (by norm_num) (by norm_num)
      hG_smooth, rectBoundaryFlux_def]
    simp only [G, PiLp.smul_apply, smul_eq_mul, gravityUnitVec_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, mul_one, mul_zero, planarPt_zero, sub_self, intervalIntegral.integral_const,
      sub_zero, intervalIntegral.integral_zero, add_zero]
    norm_num
  have hF_exp_inner : ∀ n x, ⟪F_exp x, n⟫_ℝ =
      concExpandedBoundaryIntegrand 0 0 φc 0 0 C n 0 x := by
    intro n x
    simp [F_exp, inner_smul_left]
    ring
  have hφc_right : ∀ y : ℝ, φc 0 (planarPt (9 / 10) y) = 20 / 27 := by
    intro y
    change piecewiseConstConcBasis dualContinuumIntervals coarseBlockZero c 0
      (planarPt (9 / 10) y) = 20 / 27
    rw [piecewiseConstConcBasis_def, continuumScaleFactor_def, hvol]
    have hmem : c (planarPt (9 / 10) y) ∈ dualContinuumIntervals 0 := by
      rw [dualContinuumIntervals_zero, Set.mem_Icc]
      have hcx : c (planarPt (9 / 10) y) = (10 / 9 : ℝ) * planarPt (9 / 10) y 0 := rfl
      rw [hcx, planarPt_zero]
      norm_num
    rw [continuumIndicator_mem hmem]
    norm_num
  have hφc_left : ∀ y : ℝ, continuumIndicator dualContinuumIntervals 0 (c (planarPt 0 y)) = 0 := by
    intro y
    refine continuumIndicator_notMem ?_
    rw [dualContinuumIntervals_zero, Set.mem_Icc]
    have hcx : c (planarPt 0 y) = (10 / 9 : ℝ) * planarPt 0 y 0 := rfl
    rw [hcx, planarPt_zero]
    norm_num
  have h0_left : ∀ y : ℝ, φc 0 (planarPt 0 y) = 0 := fun y ↦ by
    change piecewiseConstConcBasis dualContinuumIntervals coarseBlockZero c 0 (planarPt 0 y) = 0
    rw [piecewiseConstConcBasis_def, hφc_left y, mul_zero]
  have hflux_exp : rectBoundaryFlux 0 (9 / 10) 0 3 F_exp = 27 / 16 := by
    rw [rectBoundaryFlux_def]
    have hC0 : C 0 = 81 / 80 := hconc
    simp only [F_exp, PiLp.smul_apply, smul_eq_mul, gravityUnitVec_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero, mul_one, mul_zero, sub_self, intervalIntegral.integral_zero, add_zero,
      hφc_right, h0_left, hC0]
    norm_num
  have hflux_minus : rectBoundaryFlux 0 (9 / 10) 0 3 F_minus = -27 / 16 := by
    have hF_minus_eq : ∀ x, F_minus x = -F_exp x := fun x ↦ by
      ext i
      simp only [F_minus, F_exp, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
      rw [sum_piecewiseConstConcBasis_mul_indicator_eq pairwise_disjoint_dualContinuumIntervals]
      rw [concMinusVelExpansion_def]
      simp only [Pi.zero_apply, zero_smul, add_zero, zero_sub, Finset.sum_neg_distrib,
        PiLp.neg_apply]
      have hsq := sum_piecewiseConstConcBasis_mul_self_eq
        pairwise_disjoint_dualContinuumIntervals coarseBlockZero c C 0 x
      fin_cases i
      · change (piecewiseConstConcBasis dualContinuumIntervals coarseBlockZero c 0 x * C 0) *
            (-(∑ j : Fin 2, (φc j x * C j) • gravityUnitVec 2) 0) =
          -(φc 0 x ^ 2 * C 0 ^ 2 * 1)
        have hsum0 : (∑ j : Fin 2, (φc j x * C j) • gravityUnitVec 2) 0 =
            ∑ j : Fin 2, φc j x * C j := by
          simp [gravityUnitVec_apply]
        rw [hsum0]
        have hsum_eq : (∑ j : Fin 2, φc j x * C j) *
            (piecewiseConstConcBasis dualContinuumIntervals coarseBlockZero c 0 x * C 0) =
            φc 0 x ^ 2 * C 0 ^ 2 := hsq
        nlinarith [hsum_eq]
      · change (piecewiseConstConcBasis dualContinuumIntervals coarseBlockZero c 0 x * C 0) *
            (-(∑ j : Fin 2, (φc j x * C j) • gravityUnitVec 2) 1) =
          -(φc 0 x ^ 2 * C 0 ^ 2 * 0)
        have hsum1 : (∑ j : Fin 2, (φc j x * C j) • gravityUnitVec 2) 1 = 0 := by
          rw [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
          simp [gravityUnitVec_apply]
        rw [hsum1]
        ring
    rw [rectBoundaryFlux_def]
    simp_rw [hF_minus_eq]
    have hC0 : C 0 = 81 / 80 := hconc
    simp only [F_exp, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, gravityUnitVec_apply,
      Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, mul_zero, neg_zero, sub_self,
      intervalIntegral.integral_zero, add_zero, hφc_right, h0_left, hC0]
    norm_num
  refine ⟨hc_smooth, hc_Icc, hvol, by linarith, hconc, by linarith, hF_exp_inner, ?_, ?_, ?_⟩ <;>
    linarith

/-- Linearized macroscopic multicontinuum concentration PDE
$(C_i)_t + \sum_j \zeta_{ij} C_j + \sum_{j, m} \eta_{ij}^m \partial_{x_m} C_j = f_i^c$ on
$I_t \times \Omega \subseteq \mathbb{R} \times \mathbb{R}^d$. -/
def IsMacroLinearTransportSolOn
    (ζ : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → Fin N → Fin d → ℝ)
    (fc : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (C : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I_t : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ t ∈ I_t, ∀ x ∈ Ω,
    (∀ j, DifferentiableAt ℝ (fun τ ↦ C j τ x) t) ∧
    (∀ j, DifferentiableAt ℝ (C j t) x) ∧
    ∀ i, deriv (fun τ ↦ C i τ x) t + ∑ j, ζ t x i j * C j t x +
      ∑ j, ∑ m, η t x i j m * TauCeti.PDE.coordPartial (C j t) m x = fc t x i

/-- Definitional formula for `IsMacroLinearTransportSolOn`. -/
theorem isMacroLinearTransportSolOn_def
    (ζ : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ)
    (η : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → Fin N → Fin d → ℝ)
    (fc : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → ℝ)
    (C : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I_t : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsMacroLinearTransportSolOn ζ η fc C I_t Ω =
      (∀ t ∈ I_t, ∀ x ∈ Ω,
        (∀ j, DifferentiableAt ℝ (fun τ ↦ C j τ x) t) ∧
        (∀ j, DifferentiableAt ℝ (C j t) x) ∧
        ∀ i, deriv (fun τ ↦ C i τ x) t + ∑ j, ζ t x i j * C j t x +
          ∑ j, ∑ m, η t x i j m * TauCeti.PDE.coordPartial (C j t) m x = fc t x i) := rfl

/-- Unfolding characterization of `IsMacroLinearTransportSolOn`. -/
@[simp, grind =]
theorem isMacroLinearTransportSolOn_iff
    {ζ : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → Fin N → Fin d → ℝ}
    {fc : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → ℝ}
    {C : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I_t : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))} :
    IsMacroLinearTransportSolOn ζ η fc C I_t Ω ↔
      ∀ t ∈ I_t, ∀ x ∈ Ω,
        (∀ j, DifferentiableAt ℝ (fun τ ↦ C j τ x) t) ∧
        (∀ j, DifferentiableAt ℝ (C j t) x) ∧
        ∀ i, deriv (fun τ ↦ C i τ x) t + ∑ j, ζ t x i j * C j t x +
          ∑ j, ∑ m, η t x i j m * TauCeti.PDE.coordPartial (C j t) m x = fc t x i := Iff.rfl

/-- Domain monotonicity for `IsMacroLinearTransportSolOn`. -/
theorem IsMacroLinearTransportSolOn.mono
    {ζ : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ}
    {η : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → Fin N → Fin d → ℝ}
    {fc : ℝ → EuclideanSpace ℝ (Fin d) → Fin N → ℝ}
    {C : Fin N → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {I₁ I₂ : Set ℝ} {Ω₁ Ω₂ : Set (EuclideanSpace ℝ (Fin d))}
    (h : IsMacroLinearTransportSolOn ζ η fc C I₂ Ω₂) (hI : I₁ ⊆ I₂) (hΩ : Ω₁ ⊆ Ω₂) :
    IsMacroLinearTransportSolOn ζ η fc C I₁ Ω₁ :=
  fun t ht x hx ↦ h t (hI ht) x (hΩ hx)

/-- **Single-continuum reduction of `IsMacroLinearTransportSolOn`.** For $N = 1$ with $\zeta = 0$,
$f^c = 0$, and $\eta_{0,0}^m(t, x) = v_m(t, x)$, `IsMacroLinearTransportSolOn` is equivalent to
`IsAdvectiveTransportOn v (C 0) I_t Ω`. -/
theorem isMacroLinearTransportSolOn_fin_one_iff_isAdvectiveTransportOn
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (C : Fin 1 → ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (I_t : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    IsMacroLinearTransportSolOn 0 (fun t x _ _ m ↦ v t x m) 0 C I_t Ω ↔
      IsAdvectiveTransportOn v (C 0) I_t Ω := by
  rw [isMacroLinearTransportSolOn_iff, isAdvectiveTransportOn_iff]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun x _ ↦ ?_
  have hinner : ∑ m : Fin d, v t x m * TauCeti.PDE.coordPartial (C 0 t) m x =
      ⟪v t x, gradient (C 0 t) x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, TauCeti.PDE.gradient_apply_eq_coordPartial]
    exact Finset.sum_congr rfl fun m _ ↦ mul_comm _ _
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Fin.sum_univ_one,
    Unique.forall_iff, Fin.default_eq_zero, hinner]

end MacroscopicConcentrationDerivation

end Papers.arxiv_2511_11874

end
