module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Stefano Di Gregorio, Guido Carnevale,
Giuseppe Notarstefano, "Nonlinear MPC for Feedback-Interconnected Systems: a Suboptimal and
Reduced-Order Model Approach", arXiv:2511.19336 (2026-04-02), https://arxiv.org/abs/2511.19336.
Original paper copyright (c) 2026 Stefano Di Gregorio, Guido Carnevale, Giuseppe Notarstefano,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv_2511_19336/README.md.
-/

public import Papers.arxiv_2511_19336.Setup

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Boundary-Layer System Analysis (`arXiv:2511.19336`)

Algebraic equivalence between the unfactored and factored boundary-layer updates, stationarity of
the fast Lyapunov gradient at the origin under global nonnegativity or equilibrium interiority, and
the composite boundary-layer Lyapunov theorem for the coupled fast plant and suboptimal MPC
optimizer dynamics (`arXiv:2511.19336`, Section 4.1).

## Main declarations

- `Papers.arxiv_2511_19336.boundaryLayerNextXiRaw_eq_boundaryLayerNextXi`: algebraic identity
  relating the unfactored boundary-layer fast update and the factored `tildeFast + deltaXiEq` form.
- `Papers.arxiv_2511_19336.erratum_bl_swapped_deltaXiEq`: concrete witness showing the swapped
  argument order in the compact boundary-layer equation differs from the unfactored dynamics.
- `Papers.arxiv_2511_19336.HasExpStableFastManifold.gradG_zero_of_nonneg`,
  `Papers.arxiv_2511_19336.HasExpStableFastManifold.gradG_zero_of_interior`,
  `Papers.arxiv_2511_19336.HasExpStableFastManifold.gradG_zero_of_univ`: Fermat stationarity
  `gradG 0 = 0` under global nonnegativity or equilibrium interiority.
- `Papers.arxiv_2511_19336.HasExpStableFastManifold.norm_tildeFast_le`,
  `Papers.arxiv_2511_19336.HasExpStableSuboptimalOptimizer.norm_tildeMPC_le`,
  `Papers.arxiv_2511_19336.norm_deltaXiEq_tildeMPC_le`: quadratic Lyapunov norm bounds on the
  boundary-layer iterates and equilibrium shift.
- `Papers.arxiv_2511_19336.lemma_bl_composite`: unconditional composite boundary-layer Lyapunov
  function satisfying quadratic sandwich bounds, uniform strict one-step decrease across
  `δ ∈ Ioo 0 (min δbar₁ δbar₂)`, and equilibrium-shift variation without assuming `gradG 0 = 0`.
- `Papers.arxiv_2511_19336.lemma_bl`, `Papers.arxiv_2511_19336.lemma_bl_of_nonneg`,
  `Papers.arxiv_2511_19336.lemma_bl_of_interior`, `Papers.arxiv_2511_19336.lemma_bl_univ`:
  composite boundary-layer Lyapunov function with global gradient-Lipschitz variation under
  `gradG 0 = 0` (or nonnegativity / interiority / unconstrained fast domain).
- `Papers.arxiv_2511_19336.boundaryLayerStep`, `Papers.arxiv_2511_19336.boundaryLayerFiber`,
  `Papers.arxiv_2511_19336.isDiscreteGloballyExpStableIn_boundaryLayer`: discrete-time global
  exponential stability of the origin for the boundary-layer system at every frozen slow state
  `x ∈ X`.

## Source correspondence

Corresponds to `final_sbm_arxiv_subopt_mpc_.tex`:
- Section 4.1, `\eqref{eq:BL_not_compact}`, `\eqref{eq:tilde_definitions}`,
  and `\eqref{eq:BL}`: `Papers.arxiv_2511_19336.boundaryLayerNextXiRaw_eq_boundaryLayerNextXi`,
  `Papers.arxiv_2511_19336.erratum_bl_swapped_deltaXiEq`,
  `Papers.arxiv_2511_19336.boundaryLayerStep`, `Papers.arxiv_2511_19336.boundaryLayerFiber`,
  `Papers.arxiv_2511_19336.isDiscreteGloballyExpStableIn_boundaryLayer`.
- Section 4.1, Lemma 1, `\eqref{eq:cU}`:
  `Papers.arxiv_2511_19336.lemma_bl_composite`, `Papers.arxiv_2511_19336.lemma_bl`,
  `Papers.arxiv_2511_19336.lemma_bl_of_nonneg`,
  `Papers.arxiv_2511_19336.lemma_bl_of_interior`, `Papers.arxiv_2511_19336.lemma_bl_univ`
  (counterexample without `gradG 0 = 0` in `BoundaryLayerWitnesses.lean`).

## Formalization Notes

- In `\eqref{eq:BL}`, the compact fast boundary-layer update writes
  `Δξ^{\mathrm{eq}}(x, z̃^{t+1}, z̃^t)`, which reverses the sign relative to
  `\eqref{eq:BL_not_compact}` and Lemma 1 (`Δξ^{\mathrm{eq}}(x, z̃, \tilde{\mathcal{A}}(z̃, x))`;
  refuted on an explicit system satisfying Assumptions 1–3 in
  `Papers.arxiv_2511_19336.erratum_bl_swapped_deltaXiEq`).
- Lemma 1 asserts a global gradient-Lipschitz variation estimate
  `\eqref{eq:cU_3}` without assuming `∇G(0) = 0` (or global nonnegativity of `G`);
  `Papers.arxiv_2511_19336.not_lemma_bl_without_gradG_zero` (`BoundaryLayerWitnesses.lean`)
  refutes this even on `boundaryLayerSet` for a system satisfying Assumptions 1–3 with `∇G(0) ≠ 0`,
  while `Papers.arxiv_2511_19336.lemma_bl_composite` shows the equilibrium-shift variation needed
  for closed-loop stability holds without `gradG 0 = 0`.
-/

@[expose] public section

open Filter Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2511_19336

section BoundaryLayerAlgebra

variable {n p T m : ℕ} [NeZero T]
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m))}
  {zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))}

/-- Algebraic equivalence between the unfactored boundary-layer fast update
`boundaryLayerNextXiRaw` and the factored decomposition
`tildeFast + deltaXiEq (x, zt, tildeMPC)`. -/
theorem boundaryLayerNextXiRaw_eq_boundaryLayerNextXi
    (ξt : EuclideanSpace ℝ (Fin p)) (x : EuclideanSpace ℝ (Fin n))
    (zt : EuclideanSpace ℝ (Fin (T * m))) (δ : ℝ) :
    boundaryLayerNextXiRaw g xiEq A zStar ξt x zt δ =
      boundaryLayerNextXi g xiEq A zStar ξt x zt δ := by
  rw [boundaryLayerNextXiRaw_def, boundaryLayerNextXi_def, tildeFast_def, deltaXiEq_def,
    tildeMPC_def]
  simp only [sub_add_cancel]
  abel

/-- Concrete scalar witness satisfying `IsSlowFastPlant`, `HasExpStableFastManifold`,
`HasExpStableSuboptimalOptimizer`, and `boundaryLayerSet` membership, showing that swapping the
arguments of `deltaXiEq` yields a vector distinct from `boundaryLayerNextXiRaw` and
`boundaryLayerNextXi` at `δ = 1 / 2`. -/
theorem erratum_bl_swapped_deltaXiEq :
    let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun x _ _ δ ↦ (1 - δ) • x
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun _ _ u _ ↦ u
    let xiEq : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) :=
      fun _ u ↦ u
    let A : EuclideanSpace ℝ (Fin (1 * 1)) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin (1 * 1)) :=
      fun _ _ ↦ 0
    let zStar : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin (1 * 1)) := fun _ ↦ 0
    let cG : EuclideanSpace ℝ (Fin 1) → ℝ := fun ξ ↦ ‖ξ‖ ^ 2 / 2
    let gradG : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let cL : EuclideanSpace ℝ (Fin (1 * 1)) → ℝ := fun z ↦ ‖z‖ ^ 2 / 2
    let gradL : EuclideanSpace ℝ (Fin (1 * 1)) → EuclideanSpace ℝ (Fin (1 * 1)) := id
    let zt : EuclideanSpace ℝ (Fin (1 * 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
    IsSlowFastPlant f g Set.univ Set.univ Set.univ 1 1 1 ∧
      HasExpStableFastManifold g xiEq cG gradG Set.univ Set.univ Set.univ 1 1
        (1 / 2) (1 / 2) (1 / 4) 1 ∧
      HasExpStableSuboptimalOptimizer A zStar cL gradL Set.univ Set.univ Set.univ
        (1 / 2) (1 / 2) (1 / 4) 1 ∧
      ((0 : EuclideanSpace ℝ (Fin 1)), (0 : EuclideanSpace ℝ (Fin 1)), zt) ∈
        boundaryLayerSet xiEq zStar Set.univ Set.univ Set.univ ∧
      boundaryLayerNextXiRaw g xiEq A zStar 0 0 zt (1 / 2) ≠
        tildeFast g xiEq zStar 0 0 zt (1 / 2) +
          deltaXiEq xiEq zStar 0 (tildeMPC A zStar zt 0) zt := by
  intro f g xiEq A zStar cG gradG cL gradL zt
  refine ⟨?_, ?_, ?_, ⟨trivial, trivial, trivial⟩, ?_⟩
  · refine ⟨zero_lt_one, zero_lt_one, zero_lt_one, fun _ _ _ _ _ _ _ _ ↦ trivial,
      fun _ _ _ _ _ _ _ _ ↦ trivial, fun δ hδ x _ _ _ _ _ _ _ _ _ ↦ ?_,
      fun _ _ _ _ _ _ _ _ u₁ _ u₂ _ ↦ ?_⟩
    · simp only [f, sub_self, norm_zero]
      exact mul_nonneg (mul_nonneg hδ.1.le zero_le_one)
        (add_nonneg (norm_nonneg _) (norm_nonneg _))
    · simp only [g, one_mul]
      exact le_add_of_nonneg_left (norm_nonneg _)
  · refine ⟨zero_le_one, zero_lt_one, by norm_num, by norm_num, by norm_num, zero_lt_one,
      fun _ _ _ _ ↦ trivial, fun x₁ _ x₂ _ u₁ _ u₂ _ ↦ ?_, fun _ _ u _ δ _ ↦ rfl,
      TauCeti.hasLipschitzGrad_half_norm_sq,
      fun _ _ _ _ _ _ ↦ ⟨by dsimp [cG]; linarith, by dsimp [cG]; linarith⟩,
      fun _ _ ξ _ x _ u _ ↦ ?_⟩
    · simp only [xiEq, one_mul]
      have hsq : ‖u₁ - u₂‖ ^ 2 ≤ ‖WithLp.toLp 2 (x₁ - x₂, u₁ - u₂)‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        exact le_add_of_nonneg_left (sq_nonneg _)
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    · simp only [cG, g, xiEq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, zero_div, zero_sub]
      nlinarith [sq_nonneg ‖ξ - u‖]
  · refine ⟨by norm_num, by norm_num, by norm_num, zero_lt_one,
      fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ ↦ rfl,
      fun z ↦ div_nonneg (sq_nonneg _) (by norm_num),
      TauCeti.hasLipschitzGrad_half_norm_sq,
      fun _ _ _ _ ↦ ⟨by dsimp [cL]; linarith, by dsimp [cL]; linarith⟩,
      fun z _ x _ ↦ ?_⟩
    simp only [cL, A, zStar, sub_zero, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_div, zero_sub]
    nlinarith [sq_nonneg ‖z‖]
  · intro h
    have hval := congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) h
    dsimp only [g, xiEq, A, zStar, zt, boundaryLayerNextXiRaw_def, tildeFast_def, deltaXiEq_def,
      tildeMPC_def] at hval
    have hproj : (horizonProj (WithLp.toLp 2 fun _ : Fin (1 * 1) ↦ (1 : ℝ))) 0 = 1 :=
      horizonProj_apply_coord _ 0
    simp only [PiLp.add_apply, PiLp.sub_apply, sub_zero, add_zero] at hval
    rw [hproj] at hval
    norm_num at hval

end BoundaryLayerAlgebra

section BoundaryLayerBounds

variable {n p T m : ℕ} [NeZero T]
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {cG : EuclideanSpace ℝ (Fin p) → ℝ}
  {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m))}
  {zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))}
  {cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ}
  {gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m))}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Xi : Set (EuclideanSpace ℝ (Fin p))}
  {Uset : Set (EuclideanSpace ℝ (Fin m))} {Z : Set (EuclideanSpace ℝ (Fin (T * m)))}
  {δbar₁ Lf Lg Lxi δbar₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}

/-- If `X` and `Uset` are nonempty and `cG` is globally nonnegative on `ℝᵖ`, then `gradG 0 = 0`. -/
theorem HasExpStableFastManifold.gradG_zero_of_nonneg
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hX : X.Nonempty) (hU : Uset.Nonempty) (hcG : ∀ ξ : EuclideanSpace ℝ (Fin p), 0 ≤ cG ξ) :
    gradG 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨u₀, hu₀⟩ := hU
  have hξ₀ : xiEq x₀ u₀ ∈ Xi := hFast.2.2.2.2.2.2.1 x₀ hx₀ u₀ hu₀
  have hsand := hFast.2.2.2.2.2.2.2.2.2.2.1 (xiEq x₀ u₀) hξ₀ x₀ hx₀ u₀ hu₀
  simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    mul_zero] at hsand
  have hcG0 : cG 0 = 0 := le_antisymm hsand.2 hsand.1
  exact hFast.2.2.2.2.2.2.2.2.2.1.grad_eq_zero_of_isMin fun ξ _ ↦ by
    simpa [hcG0] using hcG ξ

/-- If some equilibrium `xiEq x₀ u₀` lies in the interior of `Xi`, then `gradG 0 = 0`. -/
theorem HasExpStableFastManifold.gradG_zero_of_interior
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hint : ∃ x ∈ X, ∃ u ∈ Uset, xiEq x u ∈ interior Xi) :
    gradG 0 = 0 := by
  obtain ⟨x₀, hx₀, u₀, hu₀, hmem⟩ := hint
  have hnhds_xi : Xi ∈ 𝓝 (xiEq x₀ u₀) := mem_interior_iff_mem_nhds.mp hmem
  have hcont : Continuous fun y : EuclideanSpace ℝ (Fin p) ↦ y + xiEq x₀ u₀ := by fun_prop
  have hnhds_0 : (fun y ↦ y + xiEq x₀ u₀) ⁻¹' Xi ∈ 𝓝 (0 : EuclideanSpace ℝ (Fin p)) := by
    refine hcont.continuousAt.preimage_mem_nhds ?_
    simpa using hnhds_xi
  have hnonneg : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin p)), 0 ≤ cG y := by
    filter_upwards [hnhds_0] with y hy
    have hlow := (hFast.2.2.2.2.2.2.2.2.2.2.1 (y + xiEq x₀ u₀) hy x₀ hx₀ u₀ hu₀).1
    rw [add_sub_cancel_right] at hlow
    exact le_trans (mul_nonneg hFast.2.2.1.le (sq_nonneg _)) hlow
  have hupp : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin p)), cG y ≤ a₂ * ‖y - 0‖ ^ 2 := by
    filter_upwards [hnhds_0] with y hy
    have hhi := (hFast.2.2.2.2.2.2.2.2.2.2.1 (y + xiEq x₀ u₀) hy x₀ hx₀ u₀ hu₀).2
    rw [add_sub_cancel_right] at hhi
    simpa [sub_zero] using hhi
  exact Optimization.grad_eq_zero_of_nonneg_of_le_norm_sq_eventually
    (hFast.2.2.2.2.2.2.2.2.2.1.hasFDerivAt 0) hnonneg hupp

/-- When `Xi = Set.univ` and both `X` and `Uset` are nonempty, `gradG 0 = 0`. -/
theorem HasExpStableFastManifold.gradG_zero_of_univ
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Set.univ Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hX : X.Nonempty) (hU : Uset.Nonempty) :
    gradG 0 = 0 := by
  obtain ⟨x₀, hx₀⟩ := hX
  obtain ⟨u₀, hu₀⟩ := hU
  exact hFast.gradG_zero_of_interior ⟨x₀, hx₀, u₀, hu₀, by simp⟩

/-- Quadratic Lyapunov norm bound on the frozen-slow fast error update `tildeFast` inside
`boundaryLayerSet`. -/
theorem HasExpStableFastManifold.norm_tildeFast_le
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {ξt : EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin n)}
    {zt : EuclideanSpace ℝ (Fin (T * m))} {δ : ℝ}
    (hmem : (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z) (hδ : δ ∈ Ioo 0 δbar₂) :
    ‖tildeFast g xiEq zStar ξt x zt δ‖ ≤ Real.sqrt (a₂ / a₁) * ‖ξt‖ := by
  have hx : x ∈ X := hmem.1
  have hz : zt + zStar x ∈ Z := hmem.2.2
  have hu : horizonProj (zt + zStar x) ∈ Uset := hOpt.2.2.2.2.2.1 (zt + zStar x) hz
  have hξ : ξt + xiEq x (horizonProj (zt + zStar x)) ∈ Xi := hmem.2.1
  have ha₁ : 0 < a₁ := hFast.2.2.1
  have ha₂ : 0 < a₂ := hFast.2.2.2.1
  have ha₃ : 0 < a₃ := hFast.2.2.2.2.1
  have hg_mem : g (ξt + xiEq x (horizonProj (zt + zStar x))) x
      (horizonProj (zt + zStar x)) δ ∈ Xi :=
    hPlant.2.2.2.2.1 _ hξ x hx _ hu δ hδ.1
  have hdec := hFast.2.2.2.2.2.2.2.2.2.2.2 δ hδ
    (ξt + xiEq x (horizonProj (zt + zStar x))) hξ x hx (horizonProj (zt + zStar x)) hu
  have hupp := (hFast.2.2.2.2.2.2.2.2.2.2.1
    (ξt + xiEq x (horizonProj (zt + zStar x))) hξ x hx (horizonProj (zt + zStar x)) hu).2
  have hlow := (hFast.2.2.2.2.2.2.2.2.2.2.1
    (g (ξt + xiEq x (horizonProj (zt + zStar x))) x (horizonProj (zt + zStar x)) δ)
    hg_mem x hx (horizonProj (zt + zStar x)) hu).1
  rw [add_sub_cancel_right] at hdec hupp
  rw [← tildeFast_def] at hdec hlow
  have hle_a₂ : cG (tildeFast g xiEq zStar ξt x zt δ) ≤ a₂ * ‖ξt‖ ^ 2 := by
    nlinarith [sq_nonneg ‖ξt‖, ha₃]
  have hsq : ‖tildeFast g xiEq zStar ξt x zt δ‖ ^ 2 ≤ (a₂ / a₁) * ‖ξt‖ ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right (hlow.trans hle_a₂) ha₁.le
    rw [mul_div_cancel_left₀ _ ha₁.ne'] at hdiv
    simpa [mul_div_right_comm] using hdiv
  calc
    ‖tildeFast g xiEq zStar ξt x zt δ‖
        = Real.sqrt (‖tildeFast g xiEq zStar ξt x zt δ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((a₂ / a₁) * ‖ξt‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (a₂ / a₁) * ‖ξt‖ := by
        rw [Real.sqrt_mul (div_pos ha₂ ha₁).le, Real.sqrt_sq (norm_nonneg _)]

/-- Quadratic Lyapunov norm bound on the shifted optimizer update `tildeMPC`. -/
theorem HasExpStableSuboptimalOptimizer.norm_tildeMPC_le
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {x : EuclideanSpace ℝ (Fin n)} {zt : EuclideanSpace ℝ (Fin (T * m))}
    (hx : x ∈ X) (hz : zt + zStar x ∈ Z) :
    ‖tildeMPC A zStar zt x‖ ≤ Real.sqrt (b₂ / b₁) * ‖zt‖ := by
  have hb₁ : 0 < b₁ := hOpt.1
  have hb₂ : 0 < b₂ := hOpt.2.1
  have hb₃ : 0 < b₃ := hOpt.2.2.1
  have hAmem : A (zt + zStar x) x ∈ Z := hOpt.2.2.2.2.1 (zt + zStar x) hz x hx
  have hdec := hOpt.2.2.2.2.2.2.2.2.2.2.2 (zt + zStar x) hz x hx
  have hupp := (hOpt.2.2.2.2.2.2.2.2.2.2.1 (zt + zStar x) hz x hx).2
  have hlow := (hOpt.2.2.2.2.2.2.2.2.2.2.1 (A (zt + zStar x) x) hAmem x hx).1
  rw [add_sub_cancel_right] at hdec hupp
  rw [← tildeMPC_def] at hdec hlow
  have hle_b₂ : cL (tildeMPC A zStar zt x) ≤ b₂ * ‖zt‖ ^ 2 := by
    nlinarith [sq_nonneg ‖zt‖, hb₃]
  have hsq : ‖tildeMPC A zStar zt x‖ ^ 2 ≤ (b₂ / b₁) * ‖zt‖ ^ 2 := by
    have hdiv := div_le_div_of_nonneg_right (hlow.trans hle_b₂) hb₁.le
    rw [mul_div_cancel_left₀ _ hb₁.ne'] at hdiv
    simpa [mul_div_right_comm] using hdiv
  calc
    ‖tildeMPC A zStar zt x‖
        = Real.sqrt (‖tildeMPC A zStar zt x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((b₂ / b₁) * ‖zt‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt (b₂ / b₁) * ‖zt‖ := by
        rw [Real.sqrt_mul (div_pos hb₂ hb₁).le, Real.sqrt_sq (norm_nonneg _)]

/-- Lipschitz + quadratic-Lyapunov bound on `deltaXiEq` along one suboptimal MPC step. -/
theorem norm_deltaXiEq_tildeMPC_le
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {x : EuclideanSpace ℝ (Fin n)} {zt : EuclideanSpace ℝ (Fin (T * m))}
    (hx : x ∈ X) (hz : zt + zStar x ∈ Z) :
    ‖deltaXiEq xiEq zStar x zt (tildeMPC A zStar zt x)‖ ≤
      Lxi * (1 + Real.sqrt (b₂ / b₁)) * ‖zt‖ := by
  have hu₁ : horizonProj (zt + zStar x) ∈ Uset := hOpt.2.2.2.2.2.1 (zt + zStar x) hz
  have hAmem : A (zt + zStar x) x ∈ Z := hOpt.2.2.2.2.1 (zt + zStar x) hz x hx
  have hu₂ : horizonProj (tildeMPC A zStar zt x + zStar x) ∈ Uset := by
    rw [tildeMPC_def, sub_add_cancel]
    exact hOpt.2.2.2.2.2.1 (A (zt + zStar x) x) hAmem
  have hlip := hFast.norm_xiEq_sub_le_add hx hx hu₁ hu₂
  rw [sub_self, norm_zero, zero_add] at hlip
  have hproj : ‖horizonProj (zt + zStar x) - horizonProj (tildeMPC A zStar zt x + zStar x)‖ ≤
      ‖zt - tildeMPC A zStar zt x‖ := by
    have hdiff : (zt + zStar x) - (tildeMPC A zStar zt x + zStar x) =
        zt - tildeMPC A zStar zt x := by abel
    rw [← hdiff]
    exact norm_horizonProj_sub_le _ _
  have htri : ‖zt - tildeMPC A zStar zt x‖ ≤ (1 + Real.sqrt (b₂ / b₁)) * ‖zt‖ := by
    calc
      ‖zt - tildeMPC A zStar zt x‖ ≤ ‖zt‖ + ‖tildeMPC A zStar zt x‖ := norm_sub_le _ _
      _ ≤ ‖zt‖ + Real.sqrt (b₂ / b₁) * ‖zt‖ :=
          add_le_add_right (hOpt.norm_tildeMPC_le hx hz) ‖zt‖
      _ = (1 + Real.sqrt (b₂ / b₁)) * ‖zt‖ := by ring
  calc
    ‖deltaXiEq xiEq zStar x zt (tildeMPC A zStar zt x)‖
        ≤ Lxi * ‖horizonProj (zt + zStar x) - horizonProj (tildeMPC A zStar zt x + zStar x)‖ :=
          hlip
    _ ≤ Lxi * ‖zt - tildeMPC A zStar zt x‖ := mul_le_mul_of_nonneg_left hproj hFast.1
    _ ≤ Lxi * ((1 + Real.sqrt (b₂ / b₁)) * ‖zt‖) :=
        mul_le_mul_of_nonneg_left htri hFast.1
    _ = Lxi * (1 + Real.sqrt (b₂ / b₁)) * ‖zt‖ := by ring

end BoundaryLayerBounds

section LemmaBL

variable {n p T m : ℕ} [NeZero T]
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {cG : EuclideanSpace ℝ (Fin p) → ℝ}
  {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m))}
  {zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))}
  {cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ}
  {gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m))}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Xi : Set (EuclideanSpace ℝ (Fin p))}
  {Uset : Set (EuclideanSpace ℝ (Fin m))} {Z : Set (EuclideanSpace ℝ (Fin (T * m)))}
  {δbar₁ Lf Lg Lxi δbar₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}

omit [NeZero T] in
private lemma boundaryLayerError_components_le
    (e₁ e₂ : BoundaryLayerError p T m) :
    ‖(WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1‖ ≤ ‖e₁ - e₂‖ ∧
      ‖(WithLp.ofLp e₁).2 - (WithLp.ofLp e₂).2‖ ≤ ‖e₁ - e₂‖ ∧
      ‖(WithLp.ofLp e₁).1‖ ≤ ‖e₁‖ ∧ ‖(WithLp.ofLp e₂).1‖ ≤ ‖e₂‖ ∧
      ‖(WithLp.ofLp e₁).2‖ ≤ ‖e₁‖ ∧ ‖(WithLp.ofLp e₂).2‖ ≤ ‖e₂‖ := by
  have hfst : ∀ a b : BoundaryLayerError p T m,
      ‖(WithLp.ofLp a).1 - (WithLp.ofLp b).1‖ ≤ ‖a - b‖ := fun a b ↦ by
    have hsq : ‖(WithLp.ofLp a).1 - (WithLp.ofLp b).1‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_right (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hsnd : ∀ a b : BoundaryLayerError p T m,
      ‖(WithLp.ofLp a).2 - (WithLp.ofLp b).2‖ ≤ ‖a - b‖ := fun a b ↦ by
    have hsq : ‖(WithLp.ofLp a).2 - (WithLp.ofLp b).2‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      exact le_add_of_nonneg_left (sq_nonneg _)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have h10 := hfst e₁ 0
  have h20 := hfst e₂ 0
  have h30 := hsnd e₁ 0
  have h40 := hsnd e₂ 0
  simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, sub_zero] at h10 h20 h30 h40
  exact ⟨hfst e₁ e₂, hsnd e₁ e₂, h10, h20, h30, h40⟩

private lemma hasLipschitzGrad_sub_gradG_zero
    {cG : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {a₄ : ℝ} (hsmooth : TauCeti.HasLipschitzGrad a₄ cG gradG) :
    TauCeti.HasLipschitzGrad a₄ (fun y ↦ cG y - ⟪gradG 0, y⟫) (fun y ↦ gradG y - gradG 0) := by
  refine ⟨hsmooth.nonneg, fun y ↦ ?_, fun y₁ y₂ ↦ ?_⟩
  · have hf : HasFDerivAt (fun y ↦ cG y - ⟪gradG 0, y⟫)
        (innerSL ℝ (gradG y) - innerSL ℝ (gradG 0)) y :=
      HasFDerivAt.sub (hsmooth.hasFDerivAt y) ((innerSL ℝ (gradG 0)).hasFDerivAt)
    have hlin : innerSL ℝ (gradG y) - innerSL ℝ (gradG 0) = innerSL ℝ (gradG y - gradG 0) := by
      ext v
      simp
    simpa only [hlin] using hf
  · have hsub : (gradG y₁ - gradG 0) - (gradG y₂ - gradG 0) = gradG y₁ - gradG y₂ := by abel
    rw [hsub]
    exact hsmooth.lipschitz y₁ y₂

private lemma abs_inner_gradG_zero_sub_le
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} (hu₁ : u₁ ∈ Uset) (hu₂ : u₂ ∈ Uset) :
    |⟪gradG 0, xiEq x₁ u₁ - xiEq x₂ u₂⟫| ≤ (a₂ + a₄ / 2) * ‖xiEq x₁ u₁ - xiEq x₂ u₂‖ ^ 2 := by
  let cG0 : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ cG y - ⟪gradG 0, y⟫
  let gradG0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ gradG y - gradG 0
  have hsmooth0 := hasLipschitzGrad_sub_gradG_zero hFast.2.2.2.2.2.2.2.2.2.1
  have hgrad0 : gradG0 0 = 0 := sub_self (gradG 0)
  have hcG0_bound : ∀ y : EuclideanSpace ℝ (Fin p), |cG0 y| ≤ a₄ / 2 * ‖y‖ ^ 2 := by
    intro y
    have hxi₁ : xiEq x₁ u₁ ∈ Xi := hFast.2.2.2.2.2.2.1 x₁ hx₁ u₁ hu₁
    have hsand0 := hFast.2.2.2.2.2.2.2.2.2.2.1 (xiEq x₁ u₁) hxi₁ x₁ hx₁ u₁ hu₁
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero] at hsand0
    have hcG_zero : cG 0 = 0 := le_antisymm hsand0.2 hsand0.1
    have hvar := Optimization.abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad
      hsmooth0 hgrad0 y 0
    simpa [cG0, hcG_zero, sub_zero, add_zero, sq, mul_assoc] using hvar
  set Δ := xiEq x₁ u₁ - xiEq x₂ u₂
  have hxi₁ : xiEq x₁ u₁ ∈ Xi := hFast.2.2.2.2.2.2.1 x₁ hx₁ u₁ hu₁
  have hxi₂ : xiEq x₂ u₂ ∈ Xi := hFast.2.2.2.2.2.2.1 x₂ hx₂ u₂ hu₂
  have hupp_pos : cG Δ ≤ a₂ * ‖Δ‖ ^ 2 :=
    (hFast.2.2.2.2.2.2.2.2.2.2.1 (xiEq x₁ u₁) hxi₁ x₂ hx₂ u₂ hu₂).2
  have hupp_neg : cG (-Δ) ≤ a₂ * ‖Δ‖ ^ 2 := by
    have h := (hFast.2.2.2.2.2.2.2.2.2.2.1 (xiEq x₂ u₂) hxi₂ x₁ hx₁ u₁ hu₁).2
    have hneg : xiEq x₂ u₂ - xiEq x₁ u₁ = -Δ := by dsimp [Δ]; abel
    rwa [hneg, norm_neg] at h
  have h0_pos := (abs_le.mp (hcG0_bound Δ)).1
  have h0_neg := (abs_le.mp (hcG0_bound (-Δ))).1
  rw [norm_neg] at h0_neg
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have hc : cG (-Δ) = cG0 (-Δ) - ⟪gradG 0, Δ⟫ := by simp [cG0, inner_neg_right]
    linarith
  · have hc : cG Δ = cG0 Δ + ⟪gradG 0, Δ⟫ := by simp [cG0]
    linarith

omit [NeZero T] in
private lemma boundaryLayer_lyap_cont
    {cG : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m))}
    {a₄ b₄ α : ℝ}
    (hsG : TauCeti.HasLipschitzGrad a₄ cG gradG) (hsL : TauCeti.HasLipschitzGrad b₄ cL gradL) :
    Continuous (fun e : BoundaryLayerError p T m ↦
      α * cG (WithLp.ofLp e).1 + cL (WithLp.ofLp e).2) := by
  have h1 : Continuous fun e : BoundaryLayerError p T m ↦ (WithLp.ofLp e).1 := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    exact ⟨ε, hε, fun b hb ↦
      lt_of_le_of_lt (boundaryLayerError_components_le b a).1 (by simpa [dist_eq_norm] using hb)⟩
  have h2 : Continuous fun e : BoundaryLayerError p T m ↦ (WithLp.ofLp e).2 := by
    rw [continuous_iff_continuousAt]
    intro a
    rw [Metric.continuousAt_iff]
    intro ε hε
    exact ⟨ε, hε, fun b hb ↦
      lt_of_le_of_lt (boundaryLayerError_components_le b a).2.1
        (by simpa [dist_eq_norm] using hb)⟩
  exact (continuous_const.mul (hsG.continuous.comp h1)).add (hsL.continuous.comp h2)

omit [NeZero T] in
private lemma boundaryLayer_lyap_cU3_global
    {cG : EuclideanSpace ℝ (Fin p) → ℝ}
    {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ}
    {gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m))}
    {a₄ b₄ α : ℝ} (hα : 0 < α)
    (hsG : TauCeti.HasLipschitzGrad a₄ cG gradG) (hgradG0 : gradG 0 = 0)
    (hsL : TauCeti.HasLipschitzGrad b₄ cL gradL) (hgradL0 : gradL 0 = 0)
    (e₁ e₂ : BoundaryLayerError p T m) :
    |(α * cG (WithLp.ofLp e₁).1 + cL (WithLp.ofLp e₁).2) -
        (α * cG (WithLp.ofLp e₂).1 + cL (WithLp.ofLp e₂).2)| ≤
      (α * (a₄ / 2) + b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
  have ha₄ : 0 ≤ a₄ := hsG.nonneg
  have hb₄ : 0 ≤ b₄ := hsL.nonneg
  obtain ⟨hfst_diff, hsnd_diff, hfst1, hfst2, hsnd1, hsnd2⟩ :=
    boundaryLayerError_components_le e₁ e₂
  have hvarG := Optimization.abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad
    hsG hgradG0 (WithLp.ofLp e₁).1 (WithLp.ofLp e₂).1
  have hvarL := Optimization.abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad
    hsL hgradL0 (WithLp.ofLp e₁).2 (WithLp.ofLp e₂).2
  simp only [sub_zero] at hvarG hvarL
  have hU_sub :
      (α * cG (WithLp.ofLp e₁).1 + cL (WithLp.ofLp e₁).2) -
        (α * cG (WithLp.ofLp e₂).1 + cL (WithLp.ofLp e₂).2) =
      α * (cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1) +
        (cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2) := by ring
  have hG_bd : α * |cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1| ≤
      α * (a₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
    calc
      α * |cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1|
          ≤ α * (a₄ / 2 * ‖(WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1‖ *
              (‖(WithLp.ofLp e₁).1‖ + ‖(WithLp.ofLp e₂).1‖)) :=
            mul_le_mul_of_nonneg_left hvarG hα.le
      _ ≤ α * (a₄ / 2 * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) := by
            have hadd : ‖(WithLp.ofLp e₁).1‖ + ‖(WithLp.ofLp e₂).1‖ ≤ ‖e₁‖ + ‖e₂‖ :=
              add_le_add hfst1 hfst2
            gcongr
      _ = α * (a₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by ring
  have hL_bd : |cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2| ≤
      (b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
    calc
      |cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2|
          ≤ b₄ / 2 * ‖(WithLp.ofLp e₁).2 - (WithLp.ofLp e₂).2‖ *
              (‖(WithLp.ofLp e₁).2‖ + ‖(WithLp.ofLp e₂).2‖) := hvarL
      _ ≤ b₄ / 2 * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
            have hadd : ‖(WithLp.ofLp e₁).2‖ + ‖(WithLp.ofLp e₂).2‖ ≤ ‖e₁‖ + ‖e₂‖ :=
              add_le_add hsnd1 hsnd2
            gcongr
      _ = (b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by ring
  calc
    |(α * cG (WithLp.ofLp e₁).1 + cL (WithLp.ofLp e₁).2) -
        (α * cG (WithLp.ofLp e₂).1 + cL (WithLp.ofLp e₂).2)|
        ≤ |α * (cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1)| +
            |cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2| := by
          rw [hU_sub]; exact abs_add_le _ _
    _ = α * |cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1| +
          |cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2| := by
        rw [abs_mul, abs_of_pos hα]
    _ ≤ α * (a₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) +
          (b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := add_le_add hG_bd hL_bd
    _ = (α * (a₄ / 2) + b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by ring

private lemma boundaryLayer_lyap_cU3_shift
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {α : ℝ} (hα : 0 < α) (hgradL0 : gradL 0 = 0)
    {x₁ x₂ : EuclideanSpace ℝ (Fin n)} (hx₁ : x₁ ∈ X) (hx₂ : x₂ ∈ X)
    {u₁ u₂ : EuclideanSpace ℝ (Fin m)} (hu₁ : u₁ ∈ Uset) (hu₂ : u₂ ∈ Uset)
    {e₁ e₂ : BoundaryLayerError p T m}
    (hdiff : (WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1 = xiEq x₁ u₁ - xiEq x₂ u₂) :
    |(α * cG (WithLp.ofLp e₁).1 + cL (WithLp.ofLp e₁).2) -
        (α * cG (WithLp.ofLp e₂).1 + cL (WithLp.ofLp e₂).2)| ≤
      (α * (a₂ + a₄) + b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
  have hb₄ : 0 ≤ b₄ := hOpt.2.2.2.1.le
  let cG0 : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ cG y - ⟪gradG 0, y⟫
  let gradG0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ gradG y - gradG 0
  have hsG0 := hasLipschitzGrad_sub_gradG_zero hFast.2.2.2.2.2.2.2.2.2.1
  have hgradG0' : gradG0 0 = 0 := sub_self (gradG 0)
  have hcG0_id : ∀ y : EuclideanSpace ℝ (Fin p), cG y = cG0 y + ⟪gradG 0, y⟫ := fun y ↦ by
    dsimp [cG0]; ring
  have hvar0 := Optimization.abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad
    hsG0 hgradG0' (WithLp.ofLp e₁).1 (WithLp.ofLp e₂).1
  simp only [sub_zero] at hvar0
  have hlin := abs_inner_gradG_zero_sub_le hFast hx₁ hx₂ hu₁ hu₂
  rw [← hdiff] at hlin
  obtain ⟨hfst_diff, hsnd_diff, hfst1, hfst2, hsnd1, hsnd2⟩ :=
    boundaryLayerError_components_le e₁ e₂
  have hnorm_sum : ‖(WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1‖ ^ 2 ≤
      ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
    have htri : ‖(WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1‖ ≤
        ‖(WithLp.ofLp e₁).1‖ + ‖(WithLp.ofLp e₂).1‖ := norm_sub_le _ _
    have hsum : ‖(WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1‖ ≤ ‖e₁‖ + ‖e₂‖ :=
      htri.trans (add_le_add hfst1 hfst2)
    rw [sq]
    exact mul_le_mul hfst_diff hsum (norm_nonneg _) (norm_nonneg _)
  have hcG_var : |cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1| ≤
      (a₂ + a₄) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
    have h0_bd : |cG0 (WithLp.ofLp e₁).1 - cG0 (WithLp.ofLp e₂).1| ≤
        (a₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
      have ha₄ : 0 ≤ a₄ := hFast.2.2.2.2.2.1.le
      calc
        |cG0 (WithLp.ofLp e₁).1 - cG0 (WithLp.ofLp e₂).1|
            ≤ a₄ / 2 * ‖(WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1‖ *
                (‖(WithLp.ofLp e₁).1‖ + ‖(WithLp.ofLp e₂).1‖) := hvar0
        _ ≤ a₄ / 2 * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
              have hadd : ‖(WithLp.ofLp e₁).1‖ + ‖(WithLp.ofLp e₂).1‖ ≤ ‖e₁‖ + ‖e₂‖ :=
                add_le_add hfst1 hfst2
              gcongr
    have hlin_bd : |⟪gradG 0, (WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1⟫| ≤
        (a₂ + a₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
      have hc : 0 ≤ a₂ + a₄ / 2 := by linarith [hFast.2.2.2.1, hFast.2.2.2.2.2.1]
      exact (hlin.trans (mul_le_mul_of_nonneg_left hnorm_sum hc)).trans_eq (by ring)
    have hsplit : cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1 =
        (cG0 (WithLp.ofLp e₁).1 - cG0 (WithLp.ofLp e₂).1) +
          ⟪gradG 0, (WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1⟫ := by
      rw [hcG0_id (WithLp.ofLp e₁).1, hcG0_id (WithLp.ofLp e₂).1, inner_sub_right]
      ring
    rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add h0_bd hlin_bd).trans_eq (by ring))
  have hvarL := Optimization.abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad
    hOpt.2.2.2.2.2.2.2.2.2.1 hgradL0 (WithLp.ofLp e₁).2 (WithLp.ofLp e₂).2
  simp only [sub_zero] at hvarL
  have hL_bd : |cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2| ≤
      (b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
    calc
      |cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2|
          ≤ b₄ / 2 * ‖(WithLp.ofLp e₁).2 - (WithLp.ofLp e₂).2‖ *
              (‖(WithLp.ofLp e₁).2‖ + ‖(WithLp.ofLp e₂).2‖) := hvarL
      _ ≤ b₄ / 2 * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by
            have hadd : ‖(WithLp.ofLp e₁).2‖ + ‖(WithLp.ofLp e₂).2‖ ≤ ‖e₁‖ + ‖e₂‖ :=
              add_le_add hsnd1 hsnd2
            gcongr
      _ = (b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by ring
  have hU_sub :
      (α * cG (WithLp.ofLp e₁).1 + cL (WithLp.ofLp e₁).2) -
        (α * cG (WithLp.ofLp e₂).1 + cL (WithLp.ofLp e₂).2) =
      α * (cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1) +
        (cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2) := by ring
  rw [hU_sub]
  calc
    |α * (cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1) +
        (cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2)|
        ≤ |α * (cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1)| +
            |cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2| := abs_add_le _ _
    _ = α * |cG (WithLp.ofLp e₁).1 - cG (WithLp.ofLp e₂).1| +
          |cL (WithLp.ofLp e₁).2 - cL (WithLp.ofLp e₂).2| := by rw [abs_mul, abs_of_pos hα]
    _ ≤ α * ((a₂ + a₄) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) +
          (b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) :=
        add_le_add (mul_le_mul_of_nonneg_left hcG_var hα.le) hL_bd
    _ = (α * (a₂ + a₄) + b₄ / 2) * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖) := by ring

private lemma boundaryLayer_lyap_sandwich
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {α : ℝ} (hα : 0 < α)
    {ξt : EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin n)}
    {zt : EuclideanSpace ℝ (Fin (T * m))}
    (hmem : (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z) :
    min (α * a₁) b₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ α * cG ξt + cL zt ∧
      α * cG ξt + cL zt ≤ max (α * a₂) b₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) := by
  have hx : x ∈ X := hmem.1
  have hz : zt + zStar x ∈ Z := hmem.2.2
  have hξ : ξt + xiEq x (horizonProj (zt + zStar x)) ∈ Xi := hmem.2.1
  have hu : horizonProj (zt + zStar x) ∈ Uset := hOpt.2.2.2.2.2.1 (zt + zStar x) hz
  have hGsand := hFast.2.2.2.2.2.2.2.2.2.2.1
    (ξt + xiEq x (horizonProj (zt + zStar x))) hξ x hx (horizonProj (zt + zStar x)) hu
  have hLsand := hOpt.2.2.2.2.2.2.2.2.2.2.1 (zt + zStar x) hz x hx
  rw [add_sub_cancel_right] at hGsand hLsand
  refine ⟨?_, ?_⟩
  · have hd₁G : min (α * a₁) b₁ * ‖ξt‖ ^ 2 ≤ α * cG ξt := by
      calc
        min (α * a₁) b₁ * ‖ξt‖ ^ 2 ≤ (α * a₁) * ‖ξt‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
        _ = α * (a₁ * ‖ξt‖ ^ 2) := by ring
        _ ≤ α * cG ξt := mul_le_mul_of_nonneg_left hGsand.1 hα.le
    have hd₁L : min (α * a₁) b₁ * ‖zt‖ ^ 2 ≤ cL zt :=
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hLsand.1
    linarith
  · have hd₂G : α * cG ξt ≤ max (α * a₂) b₂ * ‖ξt‖ ^ 2 := by
      calc
        α * cG ξt ≤ α * (a₂ * ‖ξt‖ ^ 2) := mul_le_mul_of_nonneg_left hGsand.2 hα.le
        _ = (α * a₂) * ‖ξt‖ ^ 2 := by ring
        _ ≤ max (α * a₂) b₂ * ‖ξt‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    have hd₂L : cL zt ≤ max (α * a₂) b₂ * ‖zt‖ ^ 2 :=
      hLsand.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    linarith

private noncomputable def blQz (Lxi a₁ a₂ a₃ a₄ b₁ b₂ : ℝ) : ℝ :=
  let Kxi : ℝ := Real.sqrt (a₂ / a₁)
  let M : ℝ := Lxi * (1 + Real.sqrt (b₂ / b₁))
  let C₁ : ℝ := a₄ * M * Kxi
  let C₂ : ℝ := (a₂ + a₄) * M ^ 2
  C₂ + C₁ ^ 2 / (2 * a₃) + 1

private noncomputable def blAlpha (Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃ : ℝ) : ℝ :=
  min 1 (b₃ / (2 * blQz Lxi a₁ a₂ a₃ a₄ b₁ b₂))

private lemma blQz_pos {Lxi a₁ a₂ a₃ a₄ b₁ b₂ : ℝ} (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₄ : 0 < a₄) : 0 < blQz Lxi a₁ a₂ a₃ a₄ b₁ b₂ := by
  dsimp [blQz]; positivity

private lemma blAlpha_pos {Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃ : ℝ} (ha₂ : 0 < a₂) (ha₃ : 0 < a₃)
    (ha₄ : 0 < a₄) (hb₃ : 0 < b₃) : 0 < blAlpha Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃ :=
  lt_min zero_lt_one (div_pos hb₃ (mul_pos two_pos (blQz_pos ha₂ ha₃ ha₄)))

private lemma blAlpha_mul_blQz_le {Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃ : ℝ} (ha₂ : 0 < a₂)
    (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) :
    blAlpha Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃ * blQz Lxi a₁ a₂ a₃ a₄ b₁ b₂ ≤ b₃ / 2 := by
  have hQz := blQz_pos (Lxi := Lxi) (a₁ := a₁) (b₁ := b₁) (b₂ := b₂) ha₂ ha₃ ha₄
  calc
    blAlpha Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃ * blQz Lxi a₁ a₂ a₃ a₄ b₁ b₂
        ≤ (b₃ / (2 * blQz Lxi a₁ a₂ a₃ a₄ b₁ b₂)) * blQz Lxi a₁ a₂ a₃ a₄ b₁ b₂ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hQz.le
    _ = b₃ / 2 := by field_simp [hQz.ne']

private lemma boundaryLayer_lyap_decrease
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂))
    {ξt : EuclideanSpace ℝ (Fin p)} {x : EuclideanSpace ℝ (Fin n)}
    {zt : EuclideanSpace ℝ (Fin (T * m))}
    (hmem : (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z) :
    let α : ℝ := blAlpha Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃
    (α * cG (boundaryLayerNextXi g xiEq A zStar ξt x zt δ) + cL (tildeMPC A zStar zt x)) -
        (α * cG ξt + cL zt) ≤
      -(min (α * a₃ / 2) (b₃ / 2)) * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) := by
  intro α
  have hx : x ∈ X := hmem.1
  have hz : zt + zStar x ∈ Z := hmem.2.2
  have hξ : ξt + xiEq x (horizonProj (zt + zStar x)) ∈ Xi := hmem.2.1
  have hu : horizonProj (zt + zStar x) ∈ Uset := hOpt.2.2.2.2.2.1 (zt + zStar x) hz
  have huNext : horizonProj (tildeMPC A zStar zt x + zStar x) ∈ Uset := by
    rw [tildeMPC_def, sub_add_cancel]
    exact hOpt.2.2.2.2.2.1 (A (zt + zStar x) x) (hOpt.2.2.2.2.1 (zt + zStar x) hz x hx)
  have hδ₂ : δ ∈ Ioo (0 : ℝ) δbar₂ := ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
  have ha₁ : 0 < a₁ := hFast.2.2.1
  have ha₂ : 0 < a₂ := hFast.2.2.2.1
  have ha₃ : 0 < a₃ := hFast.2.2.2.2.1
  have ha₄ : 0 < a₄ := hFast.2.2.2.2.2.1
  have hb₁ : 0 < b₁ := hOpt.1
  have hb₂ : 0 < b₂ := hOpt.2.1
  have hb₃ : 0 < b₃ := hOpt.2.2.1
  let Kxi : ℝ := Real.sqrt (a₂ / a₁)
  let M : ℝ := Lxi * (1 + Real.sqrt (b₂ / b₁))
  let C₁ : ℝ := a₄ * M * Kxi
  let C₂ : ℝ := (a₂ + a₄) * M ^ 2
  let Qz : ℝ := blQz Lxi a₁ a₂ a₃ a₄ b₁ b₂
  have hKxi : 0 ≤ Kxi := Real.sqrt_nonneg _
  have hM : 0 ≤ M := mul_nonneg hFast.1 (by positivity)
  have hC₁ : 0 ≤ C₁ := mul_nonneg (mul_nonneg ha₄.le hM) hKxi
  have hα_pos : 0 < α := blAlpha_pos ha₂ ha₃ ha₄ hb₃
  have hα_le : α * Qz ≤ b₃ / 2 := blAlpha_mul_blQz_le ha₂ ha₃ ha₄
  set tfast := tildeFast g xiEq zStar ξt x zt δ
  set Δ := deltaXiEq xiEq zStar x zt (tildeMPC A zStar zt x)
  have hGdec := hFast.2.2.2.2.2.2.2.2.2.2.2 δ hδ₂
    (ξt + xiEq x (horizonProj (zt + zStar x))) hξ x hx (horizonProj (zt + zStar x)) hu
  have hLdec := hOpt.2.2.2.2.2.2.2.2.2.2.2 (zt + zStar x) hz x hx
  rw [add_sub_cancel_right] at hGdec hLdec
  rw [← tildeFast_def] at hGdec
  rw [← tildeMPC_def] at hLdec
  have htf_norm : ‖tfast‖ ≤ Kxi * ‖ξt‖ := hFast.norm_tildeFast_le hPlant hOpt hmem hδ₂
  have hΔ_norm : ‖Δ‖ ≤ M * ‖zt‖ := norm_deltaXiEq_tildeMPC_le hFast hOpt hx hz
  let cG0 : EuclideanSpace ℝ (Fin p) → ℝ := fun y ↦ cG y - ⟪gradG 0, y⟫
  let gradG0 : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p) := fun y ↦ gradG y - gradG 0
  have hsG0 := hasLipschitzGrad_sub_gradG_zero hFast.2.2.2.2.2.2.2.2.2.1
  have hgrad0 : gradG0 0 = 0 := sub_self (gradG 0)
  have hvar0 := Optimization.abs_sub_le_half_mul_norm_mul_add_of_hasLipschitzGrad
    hsG0 hgrad0 (tfast + Δ) tfast
  simp only [sub_zero, add_sub_cancel_left] at hvar0
  have hlin := abs_inner_gradG_zero_sub_le hFast hx hx hu huNext
  have hΔ_eq : xiEq x (horizonProj (zt + zStar x)) -
      xiEq x (horizonProj (tildeMPC A zStar zt x + zStar x)) = Δ := rfl
  rw [hΔ_eq] at hlin
  have hGpert : cG (tfast + Δ) - cG tfast ≤ C₁ * ‖ξt‖ * ‖zt‖ + C₂ * ‖zt‖ ^ 2 := by
    have hsplit : cG (tfast + Δ) - cG tfast = (cG0 (tfast + Δ) - cG0 tfast) + ⟪gradG 0, Δ⟫ := by
      dsimp [cG0]
      rw [inner_add_right]
      ring
    have hsum_bd : ‖tfast + Δ‖ + ‖tfast‖ ≤ 2 * Kxi * ‖ξt‖ + M * ‖zt‖ := by
      have h1 : ‖tfast + Δ‖ ≤ ‖tfast‖ + ‖Δ‖ := norm_add_le _ _
      linarith
    have hmul_bd : a₄ / 2 * ‖Δ‖ * (‖tfast + Δ‖ + ‖tfast‖) ≤
        a₄ / 2 * (M * ‖zt‖) * (2 * Kxi * ‖ξt‖ + M * ‖zt‖) := by gcongr
    have h0_bd : cG0 (tfast + Δ) - cG0 tfast ≤
        C₁ * ‖ξt‖ * ‖zt‖ + (a₄ / 2) * M ^ 2 * ‖zt‖ ^ 2 := by
      have hle := le_trans (le_abs_self _) hvar0
      have hid : a₄ / 2 * (M * ‖zt‖) * (2 * Kxi * ‖ξt‖ + M * ‖zt‖) =
          C₁ * ‖ξt‖ * ‖zt‖ + (a₄ / 2) * M ^ 2 * ‖zt‖ ^ 2 := by dsimp [C₁]; ring
      linarith
    have hlin_bd : ⟪gradG 0, Δ⟫ ≤ (a₂ + a₄ / 2) * M ^ 2 * ‖zt‖ ^ 2 := by
      have hc : 0 ≤ a₂ + a₄ / 2 := by positivity
      have hsq : ‖Δ‖ ^ 2 ≤ (M * ‖zt‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΔ_norm 2
      have h2 := (le_abs_self ⟪gradG 0, Δ⟫).trans hlin
      calc
        ⟪gradG 0, Δ⟫ ≤ (a₂ + a₄ / 2) * ‖Δ‖ ^ 2 := h2
        _ ≤ (a₂ + a₄ / 2) * (M * ‖zt‖) ^ 2 := mul_le_mul_of_nonneg_left hsq hc
        _ = (a₂ + a₄ / 2) * M ^ 2 * ‖zt‖ ^ 2 := by ring
    have hC2_id : (a₄ / 2) * M ^ 2 * ‖zt‖ ^ 2 + (a₂ + a₄ / 2) * M ^ 2 * ‖zt‖ ^ 2 =
        C₂ * ‖zt‖ ^ 2 := by dsimp [C₂]; ring
    linarith
  have hyoung : C₁ * ‖ξt‖ * ‖zt‖ ≤ a₃ / 2 * ‖ξt‖ ^ 2 + C₁ ^ 2 / (2 * a₃) * ‖zt‖ ^ 2 := by
    have hsq : 0 ≤ (a₃ * ‖ξt‖ - C₁ * ‖zt‖) ^ 2 := sq_nonneg _
    have hdiv := div_le_div_of_nonneg_right hsq (show (0 : ℝ) ≤ 2 * a₃ by positivity)
    have hid : (a₃ * ‖ξt‖ - C₁ * ‖zt‖) ^ 2 / (2 * a₃) =
        a₃ / 2 * ‖ξt‖ ^ 2 - C₁ * ‖ξt‖ * ‖zt‖ + C₁ ^ 2 / (2 * a₃) * ‖zt‖ ^ 2 := by
      field_simp [ha₃.ne']; ring
    rw [zero_div, hid] at hdiv
    linarith
  have hGcomb : cG (tfast + Δ) - cG ξt ≤ -(a₃ / 2) * ‖ξt‖ ^ 2 + Qz * ‖zt‖ ^ 2 := by
    have hnn : (0 : ℝ) ≤ ‖zt‖ ^ 2 := sq_nonneg _
    dsimp [Qz, blQz]
    linarith
  have hLcomb : α * Qz * ‖zt‖ ^ 2 - b₃ * ‖zt‖ ^ 2 ≤ -(b₃ / 2) * ‖zt‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_right hα_le (sq_nonneg ‖zt‖)
    linarith
  have hstep1 : α * (cG (tfast + Δ) - cG ξt) + (cL (tildeMPC A zStar zt x) - cL zt) ≤
      -(α * a₃ / 2) * ‖ξt‖ ^ 2 - (b₃ / 2) * ‖zt‖ ^ 2 := by
    have hmul_α := mul_le_mul_of_nonneg_left hGcomb hα_pos.le
    have hid1 : α * (-(a₃ / 2) * ‖ξt‖ ^ 2 + Qz * ‖zt‖ ^ 2) =
        -(α * a₃ / 2) * ‖ξt‖ ^ 2 + α * Qz * ‖zt‖ ^ 2 := by ring
    linarith
  have hd₃_bd : -(α * a₃ / 2) * ‖ξt‖ ^ 2 - (b₃ / 2) * ‖zt‖ ^ 2 ≤
      -(min (α * a₃ / 2) (b₃ / 2)) * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) := by
    have h1 : min (α * a₃ / 2) (b₃ / 2) ≤ α * a₃ / 2 := min_le_left _ _
    have h2 : min (α * a₃ / 2) (b₃ / 2) ≤ b₃ / 2 := min_le_right _ _
    nlinarith [sq_nonneg ‖ξt‖, sq_nonneg ‖zt‖]
  rw [boundaryLayerNextXi_def]
  change (α * cG (tfast + Δ) + cL (tildeMPC A zStar zt x)) - (α * cG ξt + cL zt) ≤ _
  linarith

private lemma lemma_bl_empty
    (hEmpty : boundaryLayerSet xiEq zStar X Xi Z = ∅) :
    ∃ U : BoundaryLayerError p T m → ℝ, Continuous U ∧
      ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
        (∀ e₁ e₂ : BoundaryLayerError p T m,
          |U e₁ - U e₂| ≤ d₄ * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) ∧
        ∀ δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂), ∀ ξt x zt,
          (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z →
            (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
              U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
            U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
                (tildeMPC A zStar zt x)) -
              U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) := by
  refine ⟨fun e ↦ ‖e‖ ^ 2, by fun_prop, 1, zero_lt_one, 1, zero_lt_one,
    1, zero_lt_one, 1, zero_lt_one, fun e₁ e₂ ↦ ?_, fun δ _ ξt x zt hmem ↦ ?_⟩
  · have hdiff : |‖e₁‖ ^ 2 - ‖e₂‖ ^ 2| = |‖e₁‖ - ‖e₂‖| * (‖e₁‖ + ‖e₂‖) := by
      have hid : ‖e₁‖ ^ 2 - ‖e₂‖ ^ 2 = (‖e₁‖ - ‖e₂‖) * (‖e₁‖ + ‖e₂‖) := by ring
      rw [hid, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg e₁) (norm_nonneg e₂))]
    have hrev : |‖e₁‖ - ‖e₂‖| ≤ ‖e₁ - e₂‖ := abs_norm_sub_norm_le e₁ e₂
    rw [hdiff, one_mul]
    exact mul_le_mul_of_nonneg_right hrev (add_nonneg (norm_nonneg e₁) (norm_nonneg e₂))
  · exfalso
    rw [hEmpty] at hmem
    exact hmem

/-- Unconditional composite boundary-layer Lyapunov function under `IsSlowFastPlant`,
`HasExpStableFastManifold`, and `HasExpStableSuboptimalOptimizer`, providing quadratic sandwich
bounds, strict one-step quadratic decrease on `boundaryLayerSet`, and equilibrium-shift quadratic
variation bounds without requiring `gradG 0 = 0`. -/
theorem lemma_bl_composite
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄) :
    ∃ U : BoundaryLayerError p T m → ℝ, Continuous U ∧
      ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
        (∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ u₁ ∈ Uset, ∀ u₂ ∈ Uset,
          ∀ e₁ e₂ : BoundaryLayerError p T m,
            (WithLp.ofLp e₁).1 - (WithLp.ofLp e₂).1 = xiEq x₁ u₁ - xiEq x₂ u₂ →
            |U e₁ - U e₂| ≤ d₄ * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) ∧
        ∀ δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂), ∀ ξt x zt,
          (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z →
            (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
              U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
            U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
                (tildeMPC A zStar zt x)) -
              U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) := by
  by_cases hS : (boundaryLayerSet xiEq zStar X Xi Z).Nonempty
  · obtain ⟨⟨ξ₀, x₀, z₀⟩, hx₀, _, _⟩ := hS
    have hgradL0 : gradL 0 = 0 := hOpt.gradL_zero ⟨x₀, hx₀⟩
    let α : ℝ := blAlpha Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃
    have hα : 0 < α :=
      blAlpha_pos hFast.2.2.2.1 hFast.2.2.2.2.1 hFast.2.2.2.2.2.1 hOpt.2.2.1
    let U : BoundaryLayerError p T m → ℝ :=
      fun e ↦ α * cG (WithLp.ofLp e).1 + cL (WithLp.ofLp e).2
    refine ⟨U, boundaryLayer_lyap_cont hFast.2.2.2.2.2.2.2.2.2.1 hOpt.2.2.2.2.2.2.2.2.2.1,
      min (α * a₁) b₁, lt_min (mul_pos hα hFast.2.2.1) hOpt.1,
      max (α * a₂) b₂, lt_max_of_lt_right hOpt.2.1,
      min (α * a₃ / 2) (b₃ / 2), lt_min (by linarith [hFast.2.2.2.2.1, mul_pos hα hFast.2.2.2.2.1])
        (half_pos hOpt.2.2.1),
      α * (a₂ + a₄) + b₄ / 2,
      add_pos (mul_pos hα (add_pos hFast.2.2.2.1 hFast.2.2.2.2.2.1)) (half_pos hOpt.2.2.2.1),
      fun x₁ hx₁ x₂ hx₂ u₁ hu₁ u₂ hu₂ e₁ e₂ hdiff ↦
        boundaryLayer_lyap_cU3_shift hFast hOpt hα hgradL0 hx₁ hx₂ hu₁ hu₂ hdiff,
      fun δ hδ ξt x zt hmem ↦ ⟨boundaryLayer_lyap_sandwich hFast hOpt hα hmem,
        boundaryLayer_lyap_decrease hPlant hFast hOpt hδ hmem⟩⟩
  · rw [not_nonempty_iff_eq_empty] at hS
    obtain ⟨U, hU, d₁, hd₁, d₂, hd₂, d₃, hd₃, d₄, hd₄, hvar, hbl⟩ := lemma_bl_empty
      (g := g) (A := A) (δbar₁ := δbar₁) (δbar₂ := δbar₂) hS
    exact ⟨U, hU, d₁, hd₁, d₂, hd₂, d₃, hd₃, d₄, hd₄,
      fun _ _ _ _ _ _ _ _ e₁ e₂ _ ↦ hvar e₁ e₂, hbl⟩

/-- Composite boundary-layer Lyapunov function under `IsSlowFastPlant`,
`HasExpStableFastManifold`, `HasExpStableSuboptimalOptimizer`, and `gradG 0 = 0`, satisfying
quadratic sandwich bounds and strict one-step decrease on `boundaryLayerSet`, together with global
gradient-Lipschitz variation. -/
theorem lemma_bl
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hgradG0 : gradG 0 = 0) :
    ∃ U : BoundaryLayerError p T m → ℝ, Continuous U ∧
      ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
        (∀ e₁ e₂ : BoundaryLayerError p T m,
          |U e₁ - U e₂| ≤ d₄ * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) ∧
        ∀ δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂), ∀ ξt x zt,
          (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z →
            (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
              U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
            U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
                (tildeMPC A zStar zt x)) -
              U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) := by
  by_cases hS : (boundaryLayerSet xiEq zStar X Xi Z).Nonempty
  · obtain ⟨⟨ξ₀, x₀, z₀⟩, hx₀, _, _⟩ := hS
    have hgradL0 : gradL 0 = 0 := hOpt.gradL_zero ⟨x₀, hx₀⟩
    let α : ℝ := blAlpha Lxi a₁ a₂ a₃ a₄ b₁ b₂ b₃
    have hα : 0 < α :=
      blAlpha_pos hFast.2.2.2.1 hFast.2.2.2.2.1 hFast.2.2.2.2.2.1 hOpt.2.2.1
    let U : BoundaryLayerError p T m → ℝ :=
      fun e ↦ α * cG (WithLp.ofLp e).1 + cL (WithLp.ofLp e).2
    refine ⟨U, boundaryLayer_lyap_cont hFast.2.2.2.2.2.2.2.2.2.1 hOpt.2.2.2.2.2.2.2.2.2.1,
      min (α * a₁) b₁, lt_min (mul_pos hα hFast.2.2.1) hOpt.1,
      max (α * a₂) b₂, lt_max_of_lt_right hOpt.2.1,
      min (α * a₃ / 2) (b₃ / 2), lt_min (by linarith [hFast.2.2.2.2.1, mul_pos hα hFast.2.2.2.2.1])
        (half_pos hOpt.2.2.1),
      α * (a₄ / 2) + b₄ / 2,
      add_pos (mul_pos hα (half_pos hFast.2.2.2.2.2.1)) (half_pos hOpt.2.2.2.1),
      fun e₁ e₂ ↦ boundaryLayer_lyap_cU3_global hα
        hFast.2.2.2.2.2.2.2.2.2.1 hgradG0 hOpt.2.2.2.2.2.2.2.2.2.1 hgradL0 e₁ e₂,
      fun δ hδ ξt x zt hmem ↦ ⟨boundaryLayer_lyap_sandwich hFast hOpt hα hmem,
        boundaryLayer_lyap_decrease hPlant hFast hOpt hδ hmem⟩⟩
  · rw [not_nonempty_iff_eq_empty] at hS
    exact lemma_bl_empty hS

/-- Corollary of `lemma_bl` discharging `gradG 0 = 0` from global nonnegativity `∀ ξ, 0 ≤ cG ξ`.
If `boundaryLayerSet` is empty, the theorem holds vacuously without `X.Nonempty`. -/
theorem lemma_bl_of_nonneg
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hcG : ∀ ξ : EuclideanSpace ℝ (Fin p), 0 ≤ cG ξ) :
    ∃ U : BoundaryLayerError p T m → ℝ, Continuous U ∧
      ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
        (∀ e₁ e₂ : BoundaryLayerError p T m,
          |U e₁ - U e₂| ≤ d₄ * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) ∧
        ∀ δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂), ∀ ξt x zt,
          (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z →
            (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
              U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
            U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
                (tildeMPC A zStar zt x)) -
              U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) := by
  by_cases hS : (boundaryLayerSet xiEq zStar X Xi Z).Nonempty
  · obtain ⟨⟨ξ₀, x₀, z₀⟩, hx₀, _, hz₀⟩ := hS
    have hu₀ : horizonProj (z₀ + zStar x₀) ∈ Uset := hOpt.2.2.2.2.2.1 (z₀ + zStar x₀) hz₀
    exact lemma_bl hPlant hFast hOpt (hFast.gradG_zero_of_nonneg ⟨x₀, hx₀⟩ ⟨_, hu₀⟩ hcG)
  · rw [not_nonempty_iff_eq_empty] at hS
    exact lemma_bl_empty hS

/-- Corollary of `lemma_bl` discharging `gradG 0 = 0` when at least one equilibrium `xiEq x₀ u₀`
lies in the interior of `Xi`. -/
theorem lemma_bl_of_interior
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    (hint : ∃ x ∈ X, ∃ u ∈ Uset, xiEq x u ∈ interior Xi) :
    ∃ U : BoundaryLayerError p T m → ℝ, Continuous U ∧
      ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
        (∀ e₁ e₂ : BoundaryLayerError p T m,
          |U e₁ - U e₂| ≤ d₄ * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) ∧
        ∀ δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂), ∀ ξt x zt,
          (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Xi Z →
            (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
              U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
            U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
                (tildeMPC A zStar zt x)) -
              U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) :=
  lemma_bl hPlant hFast hOpt (hFast.gradG_zero_of_interior hint)

/-- Unconditional specialization of `lemma_bl` when the fast state space is unconstrained
(`Xi = Set.univ`). -/
theorem lemma_bl_univ
    (hPlant : IsSlowFastPlant f g X Set.univ Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Set.univ Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄) :
    ∃ U : BoundaryLayerError p T m → ℝ, Continuous U ∧
      ∃ d₁ > (0 : ℝ), ∃ d₂ > (0 : ℝ), ∃ d₃ > (0 : ℝ), ∃ d₄ > (0 : ℝ),
        (∀ e₁ e₂ : BoundaryLayerError p T m,
          |U e₁ - U e₂| ≤ d₄ * ‖e₁ - e₂‖ * (‖e₁‖ + ‖e₂‖)) ∧
        ∀ δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂), ∀ ξt x zt,
          (ξt, x, zt) ∈ boundaryLayerSet xiEq zStar X Set.univ Z →
            (d₁ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) ≤ U (mkBoundaryLayerError ξt zt) ∧
              U (mkBoundaryLayerError ξt zt) ≤ d₂ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2)) ∧
            U (mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
                (tildeMPC A zStar zt x)) -
              U (mkBoundaryLayerError ξt zt) ≤ -d₃ * (‖ξt‖ ^ 2 + ‖zt‖ ^ 2) := by
  by_cases hS : (boundaryLayerSet xiEq zStar X Set.univ Z).Nonempty
  · obtain ⟨⟨ξ₀, x₀, z₀⟩, hx₀, _, hz₀⟩ := hS
    have hu₀ : horizonProj (z₀ + zStar x₀) ∈ Uset := hOpt.2.2.2.2.2.1 (z₀ + zStar x₀) hz₀
    exact lemma_bl hPlant hFast hOpt (hFast.gradG_zero_of_univ ⟨x₀, hx₀⟩ ⟨_, hu₀⟩)
  · rw [not_nonempty_iff_eq_empty] at hS
    exact lemma_bl_empty hS

end LemmaBL

section BoundaryLayerDynamics

variable {n p T m : ℕ} [NeZero T]
  (g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p))
  (xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m)))
  (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m)))

/-- One-step boundary-layer update map on `BoundaryLayerError p T m` at frozen slow state `x` and
timescale parameter `δ`. -/
noncomputable def boundaryLayerStep (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (e : BoundaryLayerError p T m) : BoundaryLayerError p T m :=
  mkBoundaryLayerError
    (boundaryLayerNextXi g xiEq A zStar (WithLp.ofLp e).1 x (WithLp.ofLp e).2 δ)
    (tildeMPC A zStar (WithLp.ofLp e).2 x)

/-- Definitional equality for `Papers.arxiv_2511_19336.boundaryLayerStep`. -/
theorem boundaryLayerStep_def (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (e : BoundaryLayerError p T m) :
    boundaryLayerStep g xiEq A zStar x δ e =
      mkBoundaryLayerError
        (boundaryLayerNextXi g xiEq A zStar (WithLp.ofLp e).1 x (WithLp.ofLp e).2 δ)
        (tildeMPC A zStar (WithLp.ofLp e).2 x) := rfl

@[simp]
theorem boundaryLayerStep_mkBoundaryLayerError (x : EuclideanSpace ℝ (Fin n)) (δ : ℝ)
    (ξt : EuclideanSpace ℝ (Fin p)) (zt : EuclideanSpace ℝ (Fin (T * m))) :
    boundaryLayerStep g xiEq A zStar x δ (mkBoundaryLayerError ξt zt) =
      mkBoundaryLayerError (boundaryLayerNextXi g xiEq A zStar ξt x zt δ)
        (tildeMPC A zStar zt x) := rfl

end BoundaryLayerDynamics

section BoundaryLayerFiber

variable {n p T m : ℕ} [NeZero T]
  (xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
  (zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m)))

/-- Frozen-slow slice of `boundaryLayerSet` consisting of all error pairs `(ξt, zt)` admissible at
slow state `x`. -/
def boundaryLayerFiber (Xi : Set (EuclideanSpace ℝ (Fin p)))
    (Z : Set (EuclideanSpace ℝ (Fin (T * m)))) (x : EuclideanSpace ℝ (Fin n)) :
    Set (BoundaryLayerError p T m) :=
  {e | (WithLp.ofLp e).1 + xiEq x (horizonProj ((WithLp.ofLp e).2 + zStar x)) ∈ Xi ∧
    (WithLp.ofLp e).2 + zStar x ∈ Z}

/-- Definitional equality for `Papers.arxiv_2511_19336.boundaryLayerFiber`. -/
theorem boundaryLayerFiber_def (Xi : Set (EuclideanSpace ℝ (Fin p)))
    (Z : Set (EuclideanSpace ℝ (Fin (T * m)))) (x : EuclideanSpace ℝ (Fin n)) :
    boundaryLayerFiber xiEq zStar Xi Z x =
      {e | (WithLp.ofLp e).1 + xiEq x (horizonProj ((WithLp.ofLp e).2 + zStar x)) ∈ Xi ∧
        (WithLp.ofLp e).2 + zStar x ∈ Z} := rfl

@[simp, grind =]
theorem mem_boundaryLayerFiber_iff {Xi : Set (EuclideanSpace ℝ (Fin p))}
    {Z : Set (EuclideanSpace ℝ (Fin (T * m)))} {x : EuclideanSpace ℝ (Fin n)}
    {e : BoundaryLayerError p T m} :
    e ∈ boundaryLayerFiber xiEq zStar Xi Z x ↔
      (WithLp.ofLp e).1 + xiEq x (horizonProj ((WithLp.ofLp e).2 + zStar x)) ∈ Xi ∧
        (WithLp.ofLp e).2 + zStar x ∈ Z := Iff.rfl

end BoundaryLayerFiber

section BoundaryLayerGES

variable {n p T m : ℕ} [NeZero T]
  {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
  {g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin p)}
  {xiEq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
  {cG : EuclideanSpace ℝ (Fin p) → ℝ}
  {gradG : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {A : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin (T * m))}
  {zStar : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (T * m))}
  {cL : EuclideanSpace ℝ (Fin (T * m)) → ℝ}
  {gradL : EuclideanSpace ℝ (Fin (T * m)) → EuclideanSpace ℝ (Fin (T * m))}
  {X : Set (EuclideanSpace ℝ (Fin n))} {Xi : Set (EuclideanSpace ℝ (Fin p))}
  {Uset : Set (EuclideanSpace ℝ (Fin m))} {Z : Set (EuclideanSpace ℝ (Fin (T * m)))}
  {δbar₁ Lf Lg Lxi δbar₂ a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℝ}

/-- For every fixed slow state `x ∈ X` and timescale parameter `δ ∈ Ioo 0 (min δbar₁ δbar₂)`, the
origin `0 : BoundaryLayerError p T m` is discrete-time globally exponentially stable in
`boundaryLayerFiber xiEq zStar Xi Z x` under `boundaryLayerStep g xiEq A zStar x δ`. -/
theorem isDiscreteGloballyExpStableIn_boundaryLayer
    (hPlant : IsSlowFastPlant f g X Xi Uset δbar₁ Lf Lg)
    (hFast : HasExpStableFastManifold g xiEq cG gradG X Xi Uset Lxi δbar₂ a₁ a₂ a₃ a₄)
    (hOpt : HasExpStableSuboptimalOptimizer A zStar cL gradL X Z Uset b₁ b₂ b₃ b₄)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ X)
    {δ : ℝ} (hδ : δ ∈ Ioo (0 : ℝ) (min δbar₁ δbar₂)) :
    Dynamics.IsDiscreteGloballyExpStableIn (boundaryLayerStep g xiEq A zStar x δ)
      (boundaryLayerFiber xiEq zStar Xi Z x) 0 := by
  obtain ⟨U, _, d₁, hd₁, d₂, hd₂, d₃, hd₃, _, _, _, hUbl⟩ := lemma_bl_composite hPlant hFast hOpt
  refine Dynamics.isDiscreteGloballyExpStableIn_of_quadratic_lyapunov (V := U) hd₁ hd₂ hd₃
    (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_) (fun e he ↦ ?_)
  · rw [mem_boundaryLayerFiber_iff] at he ⊢
    obtain ⟨hξ, hz⟩ := he
    have hu : horizonProj ((WithLp.ofLp e).2 + zStar x) ∈ Uset := hOpt.2.2.2.2.2.1 _ hz
    have hAmem : A ((WithLp.ofLp e).2 + zStar x) x ∈ Z := hOpt.2.2.2.2.1 _ hz x hx
    have hraw := (boundaryLayerNextXiRaw_eq_boundaryLayerNextXi
      (g := g) (xiEq := xiEq) (A := A) (zStar := zStar)
      (WithLp.ofLp e).1 x (WithLp.ofLp e).2 δ).symm
    change boundaryLayerNextXi g xiEq A zStar (WithLp.ofLp e).1 x (WithLp.ofLp e).2 δ +
        xiEq x (horizonProj (tildeMPC A zStar (WithLp.ofLp e).2 x + zStar x)) ∈ Xi ∧
      tildeMPC A zStar (WithLp.ofLp e).2 x + zStar x ∈ Z
    rw [tildeMPC_def, sub_add_cancel, hraw, boundaryLayerNextXiRaw_def, sub_add_cancel]
    exact ⟨hPlant.2.2.2.2.1 _ hξ x hx _ hu δ hδ.1, hAmem⟩
  · have hmem : ((WithLp.ofLp e).1, x, (WithLp.ofLp e).2) ∈
        boundaryLayerSet xiEq zStar X Xi Z := ⟨hx, he.1, he.2⟩
    have hlow := (hUbl δ hδ _ _ _ hmem).1.1
    have heq : mkBoundaryLayerError (WithLp.ofLp e).1 (WithLp.ofLp e).2 = e := rfl
    have hnorm : ‖e - 0‖ ^ 2 = ‖(WithLp.ofLp e).1‖ ^ 2 + ‖(WithLp.ofLp e).2‖ ^ 2 := by
      rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]; rfl
    rwa [heq, ← hnorm] at hlow
  · have hmem : ((WithLp.ofLp e).1, x, (WithLp.ofLp e).2) ∈
        boundaryLayerSet xiEq zStar X Xi Z := ⟨hx, he.1, he.2⟩
    have hupp := (hUbl δ hδ _ _ _ hmem).1.2
    have heq : mkBoundaryLayerError (WithLp.ofLp e).1 (WithLp.ofLp e).2 = e := rfl
    have hnorm : ‖e - 0‖ ^ 2 = ‖(WithLp.ofLp e).1‖ ^ 2 + ‖(WithLp.ofLp e).2‖ ^ 2 := by
      rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]; rfl
    rwa [heq, ← hnorm] at hupp
  · have hmem : ((WithLp.ofLp e).1, x, (WithLp.ofLp e).2) ∈
        boundaryLayerSet xiEq zStar X Xi Z := ⟨hx, he.1, he.2⟩
    have hdec := (hUbl δ hδ _ _ _ hmem).2
    have heq : mkBoundaryLayerError (WithLp.ofLp e).1 (WithLp.ofLp e).2 = e := rfl
    have hnorm : ‖e - 0‖ ^ 2 = ‖(WithLp.ofLp e).1‖ ^ 2 + ‖(WithLp.ofLp e).2‖ ^ 2 := by
      rw [sub_zero, WithLp.prod_norm_sq_eq_of_L2]; rfl
    rw [boundaryLayerStep_def]
    rwa [heq, ← hnorm] at hdec

end BoundaryLayerGES

end Papers.arxiv_2511_19336
