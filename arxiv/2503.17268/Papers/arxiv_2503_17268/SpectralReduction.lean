/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bisna Mary Eldo, Sarbendu Rakshit, Naoki
   Masuda, "Dimensional reduction of dynamical systems on graphons", arXiv:2503.17268,
   https://arxiv.org/abs/2503.17268. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Papers.arxiv_2503_17268.Defs
public import Papers.arxiv_2503_17268.InvariantDomain

import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Spectral Reduction for Dynamical Systems on Graphons (Section 4.2 & Appendix D)

This module formalizes the discrete and continuum spectral reduction observables, the reduced
one-dimensional ODE, the exact inner-product time-derivative and first-order Taylor decomposition
of the spectral observable, quadratic remainder bounds under degree regularity, and a rank-1
non-regular witness separating the two Appendix D spectral conditions for `arXiv:2503.17268v2`,
together with bounded-domain (`v2` Assumptions 1–2) spectral reduction results.

## Main declarations

- **Observables and reduced 1D equation**: `spectralDiscreteOp`,
  `spectralDiscreteOp_eq_spectralOp_stepFun`, `spectralReducedRHS`, `IsSpectralReducedSolution`.
- **Inner-product representation and derivative**: `spectralOp_eq_inner`, `hasDerivAt_spectralOp`.
- **Appendix D identities and bounds**: `spectral_linear_f_term_vanishes`,
  `spectral_eigenpair_double_integral`, `spectral_J2_term_vanishes`, `spectral_J1_term_eq`,
  `spectral_taylor_decomposition`, `spectral_taylor_remainder_bound`,
  `spectral_taylor_remainder_bound_of_bounded`, `hasDerivAt_spectralOp_sub_reducedRHS_le`.
- **Non-regular eigenpair separation**: `nonregularRankOneGraphon`, `nonregularEigenfunction`,
  `nonregular_eigenpair_exists`.
- **Bounded-domain spectral reduction (`v2` Assumptions 1–2)**: `hasDerivWithinAt_spectralOp_on`,
  `spectral_taylor_decomposition_on`, `spectral_taylor_remainder_bound_on`,
  `spectral_taylor_remainder_bound_of_bounded_on`,
  `hasDerivWithinAt_spectralOp_sub_reducedRHS_le_on`, `witness_sis_erGraphon_spectral_on`.

## Source correspondence

- `arXiv_v2.tex` (`arXiv:2503.17268v2`):
  - Section 4.2 (`\eqref{eq:def-R}`, `\eqref{eq:SM-original}`).
  - Appendix D (`\label{sec:derivation-SM-graphon}`, `\eqref{eq:spectral-method-Taylor-1}`,
    `\eqref{eq_SM-taylor}`, `\eqref{eq:SM-graphon-condition-1}`,
    `\eqref{eq:SM-graphon-condition-2}`, `\eqref{eq_49}`).
  - `nonregular_eigenpair_exists` witnesses the paper's statement (`arXiv_v2.tex:1156`) that
    `\eqref{eq:SM-graphon-condition-1}` and `\eqref{eq:SM-graphon-condition-2}` cannot be
    simultaneously satisfied in general.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti.DenseGraphLimits TauCeti.unitInterval
open scoped ENNReal InnerProductSpace NNReal Topology unitInterval

namespace Papers.arxiv_2503_17268

/-! ### 1. Discrete and Continuum Spectral Observables and Reduced ODE -/

section Observables

/-- Discrete spectral reduction linear functional `\eqref{eq:def-R}`:
$\tilde{\mathcal{L}}_N(\mathbf{u}) = \sum_{i=1}^N a_i u_i$. -/
def spectralDiscreteOp {N : ℕ} (a u : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, a i * u i

theorem spectralDiscreteOp_def {N : ℕ} (a : Fin N → ℝ) :
    spectralDiscreteOp a = fun u ↦ ∑ i : Fin N, a i * u i := by
  funext u
  rw [spectralDiscreteOp]

@[simp, grind =]
theorem spectralDiscreteOp_apply {N : ℕ} (a u : Fin N → ℝ) :
    spectralDiscreteOp a u = ∑ i : Fin N, a i * u i := by
  rw [spectralDiscreteOp]

/-- Scaling bridge between the discrete spectral functional `\eqref{eq:def-R}` and the continuum
spectral observable `spectralOp` evaluated on step embeddings. -/
theorem spectralDiscreteOp_eq_spectralOp_stepFun {N : ℕ} [NeZero N] (a u : Fin N → ℝ) :
    spectralDiscreteOp (fun i ↦ (N : ℝ)⁻¹ * a i) u =
      spectralOp (stepFun a) (stepFunLp 2 u) := by
  rw [spectralOp_def]
  have hcongr : (fun y : I ↦ stepFun a y * (stepFunLp 2 u : I → ℝ) y) =ᵐ[volume]
      stepFun (fun i ↦ a i * u i) := by
    filter_upwards [coeFn_stepFunLp 2 u] with y hy
    rw [hy, stepFun_apply, stepFun_apply, stepFun_apply]
  rw [integral_congr_ae hcongr, integral_stepFun, Finset.mul_sum]
  simp only [spectralDiscreteOp_apply, mul_assoc]

/-- Right-hand side of the one-dimensional spectral reduced ODE `\eqref{eq:SM-original}` /
`\eqref{eq_49}`: $R \mapsto f(R) + \alpha G(R, R)$. -/
def spectralReducedRHS (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (α R : ℝ) : ℝ :=
  gbbReducedRHS f G α R

theorem spectralReducedRHS_def (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (α : ℝ) :
    spectralReducedRHS f G α = gbbReducedRHS f G α := by
  funext R
  rw [spectralReducedRHS]

@[simp, grind =]
theorem spectralReducedRHS_apply (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (α R : ℝ) :
    spectralReducedRHS f G α R = f R + α * G R R := by
  rw [spectralReducedRHS, gbbReducedRHS_def]

/-- Solution predicate for the one-dimensional spectral reduced ODE `\eqref{eq:SM-original}` /
`\eqref{eq_49}`. -/
def IsSpectralReducedSolution (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (α R₀ : ℝ) (R : ℝ → ℝ) : Prop :=
  IsGBBReducedSolution f G α R₀ R

/-- Equivalence between `IsSpectralReducedSolution` and `IsGBBReducedSolution`. -/
theorem isSpectralReducedSolution_eq_gbb (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (α R₀ : ℝ)
    (R : ℝ → ℝ) :
    IsSpectralReducedSolution f G α R₀ R ↔ IsGBBReducedSolution f G α R₀ R :=
  Iff.rfl

@[simp, grind =]
theorem isSpectralReducedSolution_iff (f : ℝ → ℝ) (G : ℝ → ℝ → ℝ) (α R₀ : ℝ)
    (R : ℝ → ℝ) :
    IsSpectralReducedSolution f G α R₀ R ↔
      R 0 = R₀ ∧ ∀ t : ℝ, HasDerivAt R (f (R t) + α * G (R t) (R t)) t := by
  rw [IsSpectralReducedSolution, isGBBReducedSolution_iff]
  simp_rw [gbbReducedRHS_def]

end Observables

/-! ### 2. $L^2$ Inner-Product Representation and Time Derivative of $R(t)$ -/

section Derivative

/-- Pointwise product of an $L^2(I)$ weight function and an $L^2(I)$ state is integrable on $I$. -/
theorem integrable_mul_of_memLp_two {a : I → ℝ} (ha : MemLp a 2 (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    Integrable (fun y : I ↦ a y * u y) (volume : Measure I) :=
  ha.integrable_mul (Lp.memLp u)

private lemma integrable_fst_mul_graphon {a : I → ℝ} (ha : Integrable a (volume : Measure I))
    (W : Graphon I (volume : Measure I)) :
    Integrable (fun p : I × I ↦ a p.1 * W p.1 p.2)
      ((volume : Measure I).prod (volume : Measure I)) := by
  have hmeas : AEStronglyMeasurable (fun p : I × I ↦ a p.1 * W p.1 p.2)
      ((volume : Measure I).prod (volume : Measure I)) :=
    (ha.aestronglyMeasurable.comp_fst).mul W.measurable.aestronglyMeasurable
  have hdom : Integrable (fun p : I × I ↦ ‖a p.1‖ * (1 : ℝ))
      ((volume : Measure I).prod (volume : Measure I)) :=
    ha.norm.mul_prod (integrable_const (1 : ℝ))
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg p.1 p.2), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (W.le_one p.1 p.2) (abs_nonneg _)

private lemma integrable_fst_mul_graphon_mul_fst {a v : I → ℝ}
    (hav : Integrable (fun y : I ↦ a y * v y) (volume : Measure I))
    (W : Graphon I (volume : Measure I)) :
    Integrable (fun p : I × I ↦ a p.1 * W p.1 p.2 * v p.1)
      ((volume : Measure I).prod (volume : Measure I)) := by
  have hrew : (fun p : I × I ↦ a p.1 * W p.1 p.2 * v p.1) =
      fun p : I × I ↦ (a p.1 * v p.1) * W p.1 p.2 := by
    funext p
    ring
  rw [hrew]
  exact integrable_fst_mul_graphon hav W

private lemma integrable_fst_mul_graphon_mul_snd {a v : I → ℝ}
    (ha : Integrable a (volume : Measure I)) (hv : Integrable v (volume : Measure I))
    (W : Graphon I (volume : Measure I)) :
    Integrable (fun p : I × I ↦ a p.1 * W p.1 p.2 * v p.2)
      ((volume : Measure I).prod (volume : Measure I)) := by
  have hmeas : AEStronglyMeasurable (fun p : I × I ↦ a p.1 * W p.1 p.2 * v p.2)
      ((volume : Measure I).prod (volume : Measure I)) :=
    ((ha.aestronglyMeasurable.comp_fst).mul W.measurable.aestronglyMeasurable).mul
      hv.aestronglyMeasurable.comp_snd
  have hdom : Integrable (fun p : I × I ↦ ‖a p.1‖ * ‖v p.2‖)
      ((volume : Measure I).prod (volume : Measure I)) :=
    ha.norm.mul_prod hv.norm
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (W.nonneg p.1 p.2)]
  calc |a p.1| * W p.1 p.2 * |v p.2|
      ≤ |a p.1| * 1 * |v p.2| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (W.le_one p.1 p.2) (abs_nonneg _)) (abs_nonneg _)
    _ = |a p.1| * |v p.2| := by ring

/-- Inner-product representation of `spectralOp a u` in $L^2(I)$ when $a \in L^2(I)$. -/
theorem spectralOp_eq_inner {a : I → ℝ} (ha : MemLp a 2 (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    spectralOp a u = ⟪ha.toLp a, u⟫_ℝ := by
  rw [spectralOp_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ha.coeFn_toLp] with y hy
  rw [hy, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Time derivative of the spectral observable $R(t) = \int_0^1 a(y) x(y, t)\,dy$ along an
$L^2(I)$ solution of the graphon dynamical system. -/
theorem hasDerivAt_spectralOp {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {W : Graphon I (volume : Measure I)} {g : Lp ℝ 2 (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)}
    (hx : IsGraphonSolution f G hf hG W 2 g x)
    {a : I → ℝ} (ha : MemLp a 2 (volume : Measure I)) (t : ℝ) :
    HasDerivAt (fun s ↦ spectralOp a (x s))
      (∫ y : I, a y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y'))) t := by
  have hx' : HasDerivAt x (graphonRHSLp f G hf hG W 2 (x t)) t :=
    ((isGraphonSolution_iff f G hf hG W 2 g x).mp hx).2 t
  let L : Lp ℝ 2 (volume : Measure I) →L[ℝ] ℝ := innerSL ℝ (ha.toLp a)
  have hL : HasDerivAt (fun s ↦ L (x s)) (L (graphonRHSLp f G hf hG W 2 (x t))) t :=
    L.hasFDerivAt.comp_hasDerivAt t hx'
  have hfun : (fun s ↦ L (x s)) = fun s ↦ spectralOp a (x s) := by
    funext s
    exact (spectralOp_eq_inner ha (x s)).symm
  have hval : L (graphonRHSLp f G hf hG W 2 (x t)) =
      ∫ y : I, a y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y')) := by
    change ⟪ha.toLp a, graphonRHSLp f G hf hG W 2 (x t)⟫_ℝ = _
    rw [← spectralOp_eq_inner ha, spectralOp_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_graphonRHSLp f G hf hG W 2 (x t)] with y hy
    rw [hy, graphonRHSMap_def, graphonCouplingMap_def]
  rwa [hfun, hval] at hL

end Derivative

/-! ### 3. Eigenpair Identities and Appendix D Taylor Decomposition -/

section TaylorDecomposition

/-- Vanishing of the first-order self-dynamics perturbation integral
(`\eqref{eq:spectral-method-Taylor-1}`): $\int_0^1 a(y) (u(y) - R)\,dy = 0$ when
$\int_0^1 a = 1$ and $a u \in L^1(I)$. -/
theorem spectral_linear_f_term_vanishes {a : I → ℝ} (ha_int : Integrable a (volume : Measure I))
    (ha_one : ∫ y : I, a y = 1) (u : Lp ℝ 2 (volume : Measure I))
    (hau : Integrable (fun y : I ↦ a y * u y) (volume : Measure I)) :
    ∫ y : I, a y * (u y - spectralOp a u) = 0 := by
  have hsub : (fun y : I ↦ a y * (u y - spectralOp a u)) =
      fun y : I ↦ a y * u y - a y * spectralOp a u := by
    funext y
    ring
  rw [hsub, integral_sub hau (ha_int.mul_const (spectralOp a u)), integral_mul_const, ha_one,
    one_mul, ← spectralOp_def, sub_self]

/-- Normalization identity for the graphon eigenpair weight:
$\int_{I^2} a(y) W(y, y')\,dy\,dy' = \alpha$. -/
theorem spectral_eigenpair_double_integral {W : Graphon I (volume : Measure I)} {α : ℝ}
    {a : I → ℝ} (hEig : IsGraphonEigenpair W α a) :
    ∫ p : I × I, a p.1 * W p.1 p.2 ∂((volume : Measure I).prod (volume : Measure I)) = α := by
  rcases (isGraphonEigenpair_iff W α a).mp hEig with ⟨ha_int, ha_one, ha_eig⟩
  have hint := integrable_fst_mul_graphon ha_int W
  rw [integral_prod_symm _ hint]
  have hcongr : (fun y' : I ↦ ∫ y : I, a y * W y y') =ᵐ[volume] fun y' : I ↦ α * a y' := by
    filter_upwards [ha_eig] with y' hy'
    calc ∫ y : I, a y * W y y' = ∫ y : I, W y y' * a y := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
      _ = α * a y' := hy'
  rw [integral_congr_ae hcongr, integral_const_mul, ha_one, mul_one]

/-- Vanishing of the $J_2 G$ linear perturbation integral in Appendix D under the eigenpair
condition `\eqref{eq:SM-graphon-condition-2}`:
$\int_{I^2} a(y) W(y, y') (u(y') - R)\,dy\,dy' = 0$. -/
theorem spectral_J2_term_vanishes {W : Graphon I (volume : Measure I)} {α : ℝ} {a : I → ℝ}
    (hEig : IsGraphonEigenpair W α a) (ha : MemLp a 2 (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    ∫ p : I × I, a p.1 * W p.1 p.2 * (u p.2 - spectralOp a u)
      ∂((volume : Measure I).prod (volume : Measure I)) = 0 := by
  have ha_int : Integrable a (volume : Measure I) := ha.integrable one_le_two
  have hv_int : Integrable (fun y' : I ↦ u y' - spectralOp a u) (volume : Measure I) :=
    ((Lp.memLp u).integrable one_le_two).sub (integrable_const _)
  have hint := integrable_fst_mul_graphon_mul_snd ha_int hv_int W
  rcases (isGraphonEigenpair_iff W α a).mp hEig with ⟨_, ha_one, ha_eig⟩
  rw [integral_prod_symm _ hint]
  have hcongr : (fun y' : I ↦ ∫ y : I, a y * W y y' * (u y' - spectralOp a u)) =ᵐ[volume]
      fun y' : I ↦ α * (a y' * (u y' - spectralOp a u)) := by
    filter_upwards [ha_eig] with y' hy'
    have hmul : (fun y : I ↦ a y * W y y' * (u y' - spectralOp a u)) =
        fun y : I ↦ (W y y' * a y) * (u y' - spectralOp a u) := by
      funext y
      ring
    rw [hmul, integral_mul_const, hy']
    ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    spectral_linear_f_term_vanishes ha_int ha_one u (integrable_mul_of_memLp_two ha u), mul_zero]

/-- Exact evaluation of the $J_1 G$ linear perturbation integral in Appendix D:
$\int_{I^2} a(y) W(y, y') (u(y) - R)\,dy\,dy' = \int_0^1 a(y) (s(y) - \alpha) u(y)\,dy$. -/
theorem spectral_J1_term_eq {W : Graphon I (volume : Measure I)} {α : ℝ} {a : I → ℝ}
    (hEig : IsGraphonEigenpair W α a) (ha : MemLp a 2 (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    ∫ p : I × I, a p.1 * W p.1 p.2 * (u p.1 - spectralOp a u)
      ∂((volume : Measure I).prod (volume : Measure I)) =
      ∫ y : I, a y * (graphonWeightedDegree W y - α) * u y := by
  have ha_int : Integrable a (volume : Measure I) := ha.integrable one_le_two
  have hau : Integrable (fun y : I ↦ a y * u y) (volume : Measure I) :=
    integrable_mul_of_memLp_two ha u
  have hav : Integrable (fun y : I ↦ a y * (u y - spectralOp a u)) (volume : Measure I) := by
    have hrew : (fun y : I ↦ a y * (u y - spectralOp a u)) =
        fun y : I ↦ a y * u y - a y * spectralOp a u := by
      funext y
      ring
    rw [hrew]
    exact hau.sub (ha_int.mul_const _)
  have hint := integrable_fst_mul_graphon_mul_fst hav W
  rw [integral_prod _ hint]
  have hinner : (fun y : I ↦ ∫ y' : I, a y * W y y' * (u y - spectralOp a u)) =
      fun y : I ↦ a y * graphonWeightedDegree W y * u y -
        spectralOp a u * (a y * graphonWeightedDegree W y) := by
    funext y
    have hmul : (fun y' : I ↦ a y * W y y' * (u y - spectralOp a u)) =
        fun y' : I ↦ W y y' * (a y * (u y - spectralOp a u)) := by
      funext y'
      ring
    have hdeg : ∫ y' : I, W y y' = graphonWeightedDegree W y := by
      rw [graphonWeightedDegree_def]
    rw [hmul, integral_mul_const, hdeg]
    ring
  have hint_su : Integrable (fun y : I ↦ a y * graphonWeightedDegree W y * u y)
      (volume : Measure I) := by
    have hrew : (fun y : I ↦ a y * graphonWeightedDegree W y * u y) =
        fun y : I ↦ graphonWeightedDegree W y * (a y * u y) := by
      funext y
      ring
    rw [hrew]
    exact hau.mul_of_top_right (memLp_graphonWeightedDegree W ⊤)
  have hint_s : Integrable (fun y : I ↦ a y * graphonWeightedDegree W y)
      (volume : Measure I) := by
    have hrew : (fun y : I ↦ a y * graphonWeightedDegree W y) =
        fun y : I ↦ graphonWeightedDegree W y * a y := by
      funext y
      ring
    rw [hrew]
    exact ha_int.mul_of_top_right (memLp_graphonWeightedDegree W ⊤)
  have hint_s_eq : ∫ y : I, a y * graphonWeightedDegree W y = α := by
    have hrew : (fun y : I ↦ a y * graphonWeightedDegree W y) =
        fun y : I ↦ ∫ y' : I, a y * W y y' := by
      funext y
      rw [graphonWeightedDegree_def, integral_const_mul]
    rw [hrew, ← integral_prod _ (integrable_fst_mul_graphon ha_int W)]
    exact spectral_eigenpair_double_integral hEig
  have hR_eq : spectralOp a u * α = ∫ y : I, a y * α * u y := by
    rw [spectralOp_def, ← integral_mul_const]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    ring
  have hint_au_alpha : Integrable (fun y : I ↦ a y * α * u y) (volume : Measure I) := by
    have hrew : (fun y : I ↦ a y * α * u y) = fun y : I ↦ (a y * u y) * α := by
      funext y
      ring
    rw [hrew]
    exact hau.mul_const α
  rw [hinner, integral_sub hint_su (hint_s.const_mul (spectralOp a u)), integral_const_mul,
    hint_s_eq, hR_eq, ← integral_sub hint_su hint_au_alpha]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  ring

private lemma integrable_prod_coupling {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) (W : Graphon I (volume : Measure I))
    {a : I → ℝ} (ha : MemLp a 2 (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) :
    Integrable (fun p : I × I ↦ a p.1 * W p.1 p.2 * G (u p.1) (u p.2))
      ((volume : Measure I).prod (volume : Measure I)) := by
  have ha_int : Integrable a (volume : Measure I) := ha.integrable one_le_two
  have hu_int : Integrable (u : I → ℝ) (volume : Measure I) :=
    (Lp.memLp u).integrable one_le_two
  have hau : Integrable (fun y : I ↦ a y * u y) (volume : Measure I) :=
    integrable_mul_of_memLp_two ha u
  have hmeas_G : AEStronglyMeasurable (fun p : I × I ↦ G (u p.1) (u p.2))
      ((volume : Measure I).prod (volume : Measure I)) :=
    hG.continuous.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable u).comp_fst.prodMk (Lp.aestronglyMeasurable u).comp_snd)
  have hmeas : AEStronglyMeasurable (fun p : I × I ↦ a p.1 * W p.1 p.2 * G (u p.1) (u p.2))
      ((volume : Measure I).prod (volume : Measure I)) :=
    ((ha.aestronglyMeasurable.comp_fst).mul W.measurable.aestronglyMeasurable).mul hmeas_G
  have h1 : Integrable (fun y : I ↦ |G 0 0| * |a y| + LG * |a y * u y|)
      (volume : Measure I) :=
    (ha_int.norm.const_mul |G 0 0|).add (hau.norm.const_mul LG)
  have hdom : Integrable
      (fun p : I × I ↦
        (|G 0 0| * |a p.1| + LG * |a p.1 * u p.1|) * (1 : ℝ) + (LG * |a p.1|) * |u p.2|)
      ((volume : Measure I).prod (volume : Measure I)) :=
    (h1.mul_prod (integrable_const (1 : ℝ))).add
      ((ha_int.norm.const_mul LG).mul_prod hu_int.norm)
  refine hdom.mono' hmeas (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (W.nonneg p.1 p.2)]
  calc |a p.1| * W p.1 p.2 * |G (u p.1) (u p.2)|
      ≤ |a p.1| * 1 * |G (u p.1) (u p.2)| :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (W.le_one p.1 p.2) (abs_nonneg _)) (abs_nonneg _)
    _ = |a p.1| * |G (u p.1) (u p.2)| := by ring
    _ ≤ |a p.1| * (|G 0 0| + LG * (|u p.1| + |u p.2|)) :=
        mul_le_mul_of_nonneg_left (hG.abs_le (u p.1) (u p.2)) (abs_nonneg _)
    _ = (|G 0 0| * |a p.1| + LG * (|a p.1| * |u p.1|)) * 1 + (LG * |a p.1|) * |u p.2| := by
        ring
    _ = (|G 0 0| * |a p.1| + LG * |a p.1 * u p.1|) * 1 + (LG * |a p.1|) * |u p.2| := by
        rw [abs_mul]

private lemma integrable_f_taylor_remainder {f : ℝ → ℝ} {Lf : ℝ} (hf : IsSelfLipschitz f Lf)
    {a : I → ℝ} (ha : MemLp a 2 (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (f' : ℝ) :
    Integrable (fun y : I ↦ a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u))))
      (volume : Measure I) := by
  have ha_int : Integrable a (volume : Measure I) := ha.integrable one_le_two
  have hau : Integrable (fun y : I ↦ a y * u y) (volume : Measure I) :=
    integrable_mul_of_memLp_two ha u
  have hf0 : Integrable (fun y : I ↦ a y * f (u y)) (volume : Measure I) :=
    ha.integrable_mul (memLp_comp_selfLipschitz hf u)
  have hf1 : Integrable (fun y : I ↦ a y * f (spectralOp a u)) (volume : Measure I) :=
    ha_int.mul_const _
  have hf2 : Integrable (fun y : I ↦ f' * (a y * (u y - spectralOp a u)))
      (volume : Measure I) := by
    have hrew : (fun y : I ↦ a y * (u y - spectralOp a u)) =
        fun y : I ↦ a y * u y - a y * spectralOp a u := by
      funext y
      ring
    exact ((hau.sub (ha_int.mul_const _)).congr (ae_of_all _ fun y ↦ (congrFun hrew y).symm))
      |>.const_mul f'
  have hrew : (fun y : I ↦
        a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u)))) =
      fun y : I ↦ a y * f (u y) -
        (a y * f (spectralOp a u) + f' * (a y * (u y - spectralOp a u))) := by
    funext y
    ring
  rw [hrew]
  exact hf0.sub (hf1.add hf2)

private lemma integrable_G_taylor_remainder {G : ℝ → ℝ → ℝ} {LG : ℝ}
    (hG : IsCouplingLipschitz G LG) (W : Graphon I (volume : Measure I))
    {a : I → ℝ} (ha : MemLp a 2 (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (J₁ J₂ : ℝ) :
    Integrable
      (fun p : I × I ↦ a p.1 * W p.1 p.2 *
        (G (u p.1) (u p.2) -
          (G (spectralOp a u) (spectralOp a u) +
            J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u))))
      ((volume : Measure I).prod (volume : Measure I)) := by
  have ha_int : Integrable a (volume : Measure I) := ha.integrable one_le_two
  have hau : Integrable (fun y : I ↦ a y * u y) (volume : Measure I) :=
    integrable_mul_of_memLp_two ha u
  have hG0 := integrable_prod_coupling hG W ha u
  have hG1 : Integrable
      (fun p : I × I ↦ G (spectralOp a u) (spectralOp a u) * (a p.1 * W p.1 p.2))
      ((volume : Measure I).prod (volume : Measure I)) :=
    (integrable_fst_mul_graphon ha_int W).const_mul _
  have hG2 : Integrable
      (fun p : I × I ↦ J₁ * (a p.1 * W p.1 p.2 * (u p.1 - spectralOp a u)))
      ((volume : Measure I).prod (volume : Measure I)) := by
    have hav : Integrable (fun y : I ↦ a y * (u y - spectralOp a u)) (volume : Measure I) := by
      have hrew : (fun y : I ↦ a y * (u y - spectralOp a u)) =
          fun y : I ↦ a y * u y - a y * spectralOp a u := by
        funext y
        ring
      rw [hrew]
      exact hau.sub (ha_int.mul_const _)
    exact (integrable_fst_mul_graphon_mul_fst hav W).const_mul J₁
  have hG3 : Integrable
      (fun p : I × I ↦ J₂ * (a p.1 * W p.1 p.2 * (u p.2 - spectralOp a u)))
      ((volume : Measure I).prod (volume : Measure I)) :=
    (integrable_fst_mul_graphon_mul_snd ha_int
      (((Lp.memLp u).integrable one_le_two).sub (integrable_const _)) W).const_mul J₂
  have hrew : (fun p : I × I ↦ a p.1 * W p.1 p.2 *
        (G (u p.1) (u p.2) -
          (G (spectralOp a u) (spectralOp a u) +
            J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u)))) =
      fun p : I × I ↦ a p.1 * W p.1 p.2 * G (u p.1) (u p.2) -
        ((G (spectralOp a u) (spectralOp a u) * (a p.1 * W p.1 p.2) +
          J₁ * (a p.1 * W p.1 p.2 * (u p.1 - spectralOp a u))) +
          J₂ * (a p.1 * W p.1 p.2 * (u p.2 - spectralOp a u))) := by
    funext p
    ring
  rw [hrew]
  exact hG0.sub ((hG1.add hG2).add hG3)

/-- Exact Appendix D first-order Taylor decomposition of the spectral observable RHS around
$R = \tilde{\mathcal{L}}(u)$, for any expansion slopes $f', J_1, J_2 \in \mathbb{R}$. -/
theorem spectral_taylor_decomposition {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {W : Graphon I (volume : Measure I)} {α : ℝ} {a : I → ℝ}
    (hEig : IsGraphonEigenpair W α a) (ha : MemLp a 2 (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I)) (f' J₁ J₂ : ℝ) :
    ∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y')) =
      (f (spectralOp a u) + α * G (spectralOp a u) (spectralOp a u)) +
        J₁ * (∫ y : I, a y * (graphonWeightedDegree W y - α) * u y) +
        (∫ y : I, a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u)))) +
        (∫ p : I × I, a p.1 * W p.1 p.2 *
          (G (u p.1) (u p.2) -
            (G (spectralOp a u) (spectralOp a u) +
              J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u)))
          ∂((volume : Measure I).prod (volume : Measure I))) := by
  have ha_int : Integrable a (volume : Measure I) := ha.integrable one_le_two
  have hau : Integrable (fun y : I ↦ a y * u y) (volume : Measure I) :=
    integrable_mul_of_memLp_two ha u
  rcases (isGraphonEigenpair_iff W α a).mp hEig with ⟨_, ha_one, _⟩
  have hint_f : Integrable (fun y : I ↦ a y * f (u y)) (volume : Measure I) :=
    ha.integrable_mul (memLp_comp_selfLipschitz hf u)
  have hint_K : Integrable (fun y : I ↦ a y * ∫ y' : I, W y y' * G (u y) (u y'))
      (volume : Measure I) := by
    have hK := ha.integrable_mul (memLp_graphonCouplingMap hG W u)
    exact hK.congr (ae_of_all _ fun y ↦ by simp [graphonCouplingMap_def])
  have hint_f0 : Integrable (fun y : I ↦ a y * f (spectralOp a u)) (volume : Measure I) :=
    ha_int.mul_const _
  have hint_f1 : Integrable (fun y : I ↦ f' * (a y * (u y - spectralOp a u)))
      (volume : Measure I) := by
    have hrew : (fun y : I ↦ a y * (u y - spectralOp a u)) =
        fun y : I ↦ a y * u y - a y * spectralOp a u := by
      funext y
      ring
    exact ((hau.sub (ha_int.mul_const _)).congr (ae_of_all _ fun y ↦ (congrFun hrew y).symm))
      |>.const_mul f'
  have hint_f01 : Integrable
      (fun y : I ↦ a y * f (spectralOp a u) + f' * (a y * (u y - spectralOp a u)))
      (volume : Measure I) :=
    hint_f0.add hint_f1
  have hint_f_rem := integrable_f_taylor_remainder hf ha u f'
  have hf_decomp : ∫ y : I, a y * f (u y) =
      f (spectralOp a u) +
        ∫ y : I, a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u))) := by
    have hpt : (fun y : I ↦ a y * f (u y)) =
        fun y : I ↦ (a y * f (spectralOp a u) + f' * (a y * (u y - spectralOp a u))) +
          a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u))) := by
      funext y
      ring
    rw [hpt, integral_add hint_f01 hint_f_rem, integral_add hint_f0 hint_f1,
      integral_mul_const, ha_one, one_mul, integral_const_mul,
      spectral_linear_f_term_vanishes ha_int ha_one u hau, mul_zero, add_zero]
  have hint_prod := integrable_prod_coupling hG W ha u
  have hK_prod : ∫ y : I, a y * ∫ y' : I, W y y' * G (u y) (u y') =
      ∫ p : I × I, a p.1 * W p.1 p.2 * G (u p.1) (u p.2)
        ∂((volume : Measure I).prod (volume : Measure I)) := by
    rw [integral_prod _ hint_prod]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y' ↦ ?_)
    ring
  have hint_G0 : Integrable
      (fun p : I × I ↦ G (spectralOp a u) (spectralOp a u) * (a p.1 * W p.1 p.2))
      ((volume : Measure I).prod (volume : Measure I)) :=
    (integrable_fst_mul_graphon ha_int W).const_mul _
  have hint_G1 : Integrable
      (fun p : I × I ↦ J₁ * (a p.1 * W p.1 p.2 * (u p.1 - spectralOp a u)))
      ((volume : Measure I).prod (volume : Measure I)) := by
    have hav : Integrable (fun y : I ↦ a y * (u y - spectralOp a u)) (volume : Measure I) := by
      have hrew : (fun y : I ↦ a y * (u y - spectralOp a u)) =
          fun y : I ↦ a y * u y - a y * spectralOp a u := by
        funext y
        ring
      rw [hrew]
      exact hau.sub (ha_int.mul_const _)
    exact (integrable_fst_mul_graphon_mul_fst hav W).const_mul J₁
  have hint_G2 : Integrable
      (fun p : I × I ↦ J₂ * (a p.1 * W p.1 p.2 * (u p.2 - spectralOp a u)))
      ((volume : Measure I).prod (volume : Measure I)) := by
    have hv : Integrable (fun y' : I ↦ u y' - spectralOp a u) (volume : Measure I) :=
      ((Lp.memLp u).integrable one_le_two).sub (integrable_const _)
    exact (integrable_fst_mul_graphon_mul_snd ha_int hv W).const_mul J₂
  have hint_G01 : Integrable
      (fun p : I × I ↦ G (spectralOp a u) (spectralOp a u) * (a p.1 * W p.1 p.2) +
        J₁ * (a p.1 * W p.1 p.2 * (u p.1 - spectralOp a u)))
      ((volume : Measure I).prod (volume : Measure I)) :=
    hint_G0.add hint_G1
  have hint_G012 : Integrable
      (fun p : I × I ↦ (G (spectralOp a u) (spectralOp a u) * (a p.1 * W p.1 p.2) +
        J₁ * (a p.1 * W p.1 p.2 * (u p.1 - spectralOp a u))) +
        J₂ * (a p.1 * W p.1 p.2 * (u p.2 - spectralOp a u)))
      ((volume : Measure I).prod (volume : Measure I)) :=
    hint_G01.add hint_G2
  have hint_G_rem := integrable_G_taylor_remainder hG W ha u J₁ J₂
  have hG_decomp :
      ∫ p : I × I, a p.1 * W p.1 p.2 * G (u p.1) (u p.2)
          ∂((volume : Measure I).prod (volume : Measure I)) =
        α * G (spectralOp a u) (spectralOp a u) +
          J₁ * (∫ y : I, a y * (graphonWeightedDegree W y - α) * u y) +
          (∫ p : I × I, a p.1 * W p.1 p.2 *
            (G (u p.1) (u p.2) -
              (G (spectralOp a u) (spectralOp a u) +
                J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u)))
            ∂((volume : Measure I).prod (volume : Measure I))) := by
    have hpt : (fun p : I × I ↦ a p.1 * W p.1 p.2 * G (u p.1) (u p.2)) =
        fun p : I × I ↦
          ((G (spectralOp a u) (spectralOp a u) * (a p.1 * W p.1 p.2) +
            J₁ * (a p.1 * W p.1 p.2 * (u p.1 - spectralOp a u))) +
            J₂ * (a p.1 * W p.1 p.2 * (u p.2 - spectralOp a u))) +
          a p.1 * W p.1 p.2 *
            (G (u p.1) (u p.2) -
              (G (spectralOp a u) (spectralOp a u) +
                J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u))) := by
      funext p
      ring
    rw [hpt, integral_add hint_G012 hint_G_rem, integral_add hint_G01 hint_G2,
      integral_add hint_G0 hint_G1, integral_const_mul, spectral_eigenpair_double_integral hEig,
      integral_const_mul, spectral_J1_term_eq hEig ha u,
      integral_const_mul, spectral_J2_term_vanishes hEig ha u, mul_zero, add_zero]
    ring
  have hsum_rew : (fun y : I ↦ a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) =
      fun y : I ↦ a y * f (u y) + a y * ∫ y' : I, W y y' * G (u y) (u y') := by
    funext y
    ring
  rw [hsum_rew, integral_add hint_f hint_K, hf_decomp, hK_prod, hG_decomp]
  ring

end TaylorDecomposition

/-! ### 4. Quadratic Remainder Bounds Under Degree Regularity -/

section RemainderBounds

private lemma memLp_sq_two_of_memLp_four {v : I → ℝ} (hv : MemLp v 4 (volume : Measure I)) :
    MemLp (fun y : I ↦ v y ^ 2) 2 (volume : Measure I) := by
  have h442 : ENNReal.HolderTriple 4 4 2 :=
    ⟨by
      have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
      rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
        ← two_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have hmul : MemLp (v * v) 2 (volume : Measure I) := hv.mul hv
  exact hmul.ae_eq (ae_of_all _ fun y ↦ (sq (v y)).symm)

private lemma integrable_sq_of_memLp_two {v : I → ℝ} (hv : MemLp v 2 (volume : Measure I)) :
    Integrable (fun y : I ↦ v y ^ 2) (volume : Measure I) :=
  (hv.integrable_mul hv).congr (ae_of_all _ fun y ↦ (sq (v y)).symm)

private lemma integrable_abs_mul_sq_of_memLp_four {a : I → ℝ}
    (ha : MemLp a 2 (volume : Measure I)) (u : Lp ℝ 2 (volume : Measure I))
    (hu4 : MemLp (u : I → ℝ) 4 (volume : Measure I)) :
    Integrable (fun y : I ↦ |a y| * (u y - spectralOp a u) ^ 2) (volume : Measure I) := by
  have hv4 : MemLp (fun y : I ↦ u y - spectralOp a u) 4 (volume : Measure I) :=
    hu4.sub (memLp_const (spectralOp a u))
  exact ha.norm.integrable_mul (memLp_sq_two_of_memLp_four hv4)

private lemma integrable_prod_abs_mul_graphon_mul_sq_sum {a : I → ℝ}
    (ha : MemLp a 2 (volume : Measure I)) (W : Graphon I (volume : Measure I))
    (u : Lp ℝ 2 (volume : Measure I))
    (h_int : Integrable (fun y : I ↦ |a y| * (u y - spectralOp a u) ^ 2) (volume : Measure I))
    (hv_sq : Integrable (fun y : I ↦ (u y - spectralOp a u) ^ 2) (volume : Measure I)) :
    Integrable
      (fun p : I × I ↦ |a p.1| * W p.1 p.2 *
        ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2))
      ((volume : Measure I).prod (volume : Measure I)) := by
  have ha_abs_int : Integrable (fun y : I ↦ |a y|) (volume : Measure I) :=
    (ha.integrable one_le_two).norm
  have h1 : Integrable (fun p : I × I ↦ |a p.1| * W p.1 p.2 * (u p.1 - spectralOp a u) ^ 2)
      ((volume : Measure I).prod (volume : Measure I)) := by
    have hrew : (fun p : I × I ↦ |a p.1| * W p.1 p.2 * (u p.1 - spectralOp a u) ^ 2) =
        fun p : I × I ↦ (|a p.1| * (u p.1 - spectralOp a u) ^ 2) * W p.1 p.2 := by
      funext p
      ring
    rw [hrew]
    exact (h_int.mul_prod (integrable_const (1 : ℝ))).mono'
      ((h_int.aestronglyMeasurable.comp_fst).mul W.measurable.aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, mul_one, abs_mul,
          abs_of_nonneg (W.nonneg p.1 p.2),
          abs_of_nonneg (mul_nonneg (abs_nonneg (a p.1)) (sq_nonneg (u p.1 - spectralOp a u)))]
        calc |a p.1| * (u p.1 - spectralOp a u) ^ 2 * W p.1 p.2
            ≤ |a p.1| * (u p.1 - spectralOp a u) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left (W.le_one p.1 p.2)
                (mul_nonneg (abs_nonneg _) (sq_nonneg _))
          _ = |a p.1| * (u p.1 - spectralOp a u) ^ 2 := mul_one _)
  have h2 : Integrable (fun p : I × I ↦ |a p.1| * W p.1 p.2 * (u p.2 - spectralOp a u) ^ 2)
      ((volume : Measure I).prod (volume : Measure I)) :=
    (ha_abs_int.norm.mul_prod hv_sq.norm).mono'
      (((ha_abs_int.aestronglyMeasurable.comp_fst).mul W.measurable.aestronglyMeasurable).mul
        hv_sq.aestronglyMeasurable.comp_snd)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_abs,
          abs_of_nonneg (W.nonneg p.1 p.2),
          abs_of_nonneg (sq_nonneg (u p.2 - spectralOp a u))]
        calc |a p.1| * W p.1 p.2 * (u p.2 - spectralOp a u) ^ 2
            ≤ |a p.1| * 1 * (u p.2 - spectralOp a u) ^ 2 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (W.le_one p.1 p.2) (abs_nonneg _)) (sq_nonneg _)
          _ = |a p.1| * (u p.2 - spectralOp a u) ^ 2 := by ring)
  have hsum : (fun p : I × I ↦ |a p.1| * W p.1 p.2 *
        ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)) =
      fun p : I × I ↦
        |a p.1| * W p.1 p.2 * (u p.1 - spectralOp a u) ^ 2 +
          |a p.1| * W p.1 p.2 * (u p.2 - spectralOp a u) ^ 2 := by
    funext p
    ring
  rw [hsum]
  exact h1.add h2

/-- General quadratic Taylor remainder bound for the spectral reduction under degree regularity
(`graphonWeightedDegree W =ᵐ[volume] α`) and eigenpair normalization (`IsGraphonEigenpair W α a`),
assuming integrability of `|a| * (u - R)^2`. -/
theorem spectral_taylor_remainder_bound_of_integrable {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {W : Graphon I (volume : Measure I)} {α : ℝ} {a : I → ℝ}
    (hEig : IsGraphonEigenpair W α a) (ha : MemLp a 2 (volume : Measure I))
    (hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α)
    (u : Lp ℝ 2 (volume : Measure I))
    (h_int : Integrable (fun y : I ↦ |a y| * (u y - spectralOp a u) ^ 2) (volume : Measure I))
    {f' J₁ J₂ Mf MG : ℝ}
    (hf_err : ∀ᵐ y : I ∂volume,
      |f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u))| ≤
        Mf * (u y - spectralOp a u) ^ 2)
    (hG_err : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (u p.1) (u p.2) -
          (G (spectralOp a u) (spectralOp a u) +
            J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u))| ≤
        MG * ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)) :
    |(∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
        (f (spectralOp a u) + α * G (spectralOp a u) (spectralOp a u))| ≤
      Mf * (∫ y : I, |a y| * (u y - spectralOp a u) ^ 2) +
        MG * (∫ p : I × I, |a p.1| * W p.1 p.2 *
          ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
          ∂((volume : Measure I).prod (volume : Measure I))) := by
  have hv_sq : Integrable (fun y : I ↦ (u y - spectralOp a u) ^ 2) (volume : Measure I) :=
    integrable_sq_of_memLp_two ((Lp.memLp u).sub (memLp_const (spectralOp a u)))
  have hJ1_zero : ∫ y : I, a y * (graphonWeightedDegree W y - α) * u y = 0 := by
    have h0 : (fun y : I ↦ a y * (graphonWeightedDegree W y - α) * u y) =ᵐ[volume]
        fun _ ↦ (0 : ℝ) := by
      filter_upwards [hreg] with y hy
      simp [hy]
    rw [integral_congr_ae h0, integral_zero]
  have hdecomp := spectral_taylor_decomposition hf hG hEig ha u f' J₁ J₂
  rw [hJ1_zero, mul_zero, add_zero] at hdecomp
  have hsub : (∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
        (f (spectralOp a u) + α * G (spectralOp a u) (spectralOp a u)) =
      (∫ y : I, a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u)))) +
        (∫ p : I × I, a p.1 * W p.1 p.2 *
          (G (u p.1) (u p.2) -
            (G (spectralOp a u) (spectralOp a u) +
              J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u)))
          ∂((volume : Measure I).prod (volume : Measure I))) := by
    rw [hdecomp]
    ring
  have hint_f_rem := integrable_f_taylor_remainder hf ha u f'
  have hint_G_rem := integrable_G_taylor_remainder hG W ha u J₁ J₂
  have hint_prod_dom := integrable_prod_abs_mul_graphon_mul_sq_sum ha W u h_int hv_sq
  have hbound_f : |∫ y : I, a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u)))| ≤
      Mf * ∫ y : I, |a y| * (u y - spectralOp a u) ^ 2 := by
    have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure I))
      (fun y : I ↦ a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u))))
    simp only [Real.norm_eq_abs] at hnorm
    calc |∫ y : I, a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u)))|
        ≤ ∫ y : I, |a y * (f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u)))| :=
          hnorm
      _ ≤ ∫ y : I, Mf * (|a y| * (u y - spectralOp a u) ^ 2) := by
          refine integral_mono_ae hint_f_rem.norm (h_int.const_mul Mf) ?_
          filter_upwards [hf_err] with y hy
          rw [abs_mul, ← mul_assoc, mul_comm Mf |a y|, mul_assoc]
          exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
      _ = Mf * ∫ y : I, |a y| * (u y - spectralOp a u) ^ 2 := integral_const_mul _ _
  have hbound_G : |∫ p : I × I, a p.1 * W p.1 p.2 *
        (G (u p.1) (u p.2) -
          (G (spectralOp a u) (spectralOp a u) +
            J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u)))
        ∂((volume : Measure I).prod (volume : Measure I))| ≤
      MG * ∫ p : I × I, |a p.1| * W p.1 p.2 *
        ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
        ∂((volume : Measure I).prod (volume : Measure I)) := by
    have hnorm := norm_integral_le_integral_norm
      (μ := (volume : Measure I).prod (volume : Measure I))
      (fun p : I × I ↦ a p.1 * W p.1 p.2 *
        (G (u p.1) (u p.2) -
          (G (spectralOp a u) (spectralOp a u) +
            J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u))))
    simp only [Real.norm_eq_abs] at hnorm
    calc |∫ p : I × I, a p.1 * W p.1 p.2 *
            (G (u p.1) (u p.2) -
              (G (spectralOp a u) (spectralOp a u) +
                J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u)))
            ∂((volume : Measure I).prod (volume : Measure I))|
        ≤ ∫ p : I × I, |a p.1 * W p.1 p.2 *
            (G (u p.1) (u p.2) -
              (G (spectralOp a u) (spectralOp a u) +
                J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u)))|
            ∂((volume : Measure I).prod (volume : Measure I)) := hnorm
      _ ≤ ∫ p : I × I, MG * (|a p.1| * W p.1 p.2 *
            ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2))
            ∂((volume : Measure I).prod (volume : Measure I)) := by
          refine integral_mono_ae hint_G_rem.norm (hint_prod_dom.const_mul MG) ?_
          filter_upwards [hG_err] with p hp
          rw [abs_mul, abs_mul, abs_of_nonneg (W.nonneg p.1 p.2)]
          calc |a p.1| * W p.1 p.2 *
                |G (u p.1) (u p.2) -
                  (G (spectralOp a u) (spectralOp a u) +
                    J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u))|
              ≤ |a p.1| * W p.1 p.2 *
                  (MG * ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)) :=
                mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg _) (W.nonneg p.1 p.2))
            _ = MG * (|a p.1| * W p.1 p.2 *
                  ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)) := by ring
      _ = MG * ∫ p : I × I, |a p.1| * W p.1 p.2 *
            ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
            ∂((volume : Measure I).prod (volume : Measure I)) := integral_const_mul _ _
  rw [hsub]
  exact (abs_add_le _ _).trans (add_le_add hbound_f hbound_G)

/-- Quadratic Taylor remainder bound for `u ∈ L^4(I)` under degree regularity and the eigenpair
condition. -/
theorem spectral_taylor_remainder_bound {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {W : Graphon I (volume : Measure I)} {α : ℝ} {a : I → ℝ}
    (hEig : IsGraphonEigenpair W α a) (ha : MemLp a 2 (volume : Measure I))
    (hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α)
    (u : Lp ℝ 2 (volume : Measure I)) (hu4 : MemLp (u : I → ℝ) 4 (volume : Measure I))
    {f' J₁ J₂ Mf MG : ℝ}
    (hf_err : ∀ᵐ y : I ∂volume,
      |f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u))| ≤
        Mf * (u y - spectralOp a u) ^ 2)
    (hG_err : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (u p.1) (u p.2) -
          (G (spectralOp a u) (spectralOp a u) +
            J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u))| ≤
        MG * ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)) :
    |(∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
        (f (spectralOp a u) + α * G (spectralOp a u) (spectralOp a u))| ≤
      Mf * (∫ y : I, |a y| * (u y - spectralOp a u) ^ 2) +
        MG * (∫ p : I × I, |a p.1| * W p.1 p.2 *
          ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
          ∂((volume : Measure I).prod (volume : Measure I))) :=
  spectral_taylor_remainder_bound_of_integrable hf hG hEig ha hreg u
    (integrable_abs_mul_sq_of_memLp_four ha u hu4) hf_err hG_err

/-- Simplified $L^2(I)$ deviation remainder bound when the eigenfunction $a$ is bounded a.e. by
$A_0$: the deviation from the reduced 1D vector field is bounded by
$(M_f + 2 M_G) A_0 \lVert u - R \rVert_{L^2(I)}^2$. -/
theorem spectral_taylor_remainder_bound_of_bounded {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {W : Graphon I (volume : Measure I)} {α : ℝ} {a : I → ℝ}
    (hEig : IsGraphonEigenpair W α a) (ha : MemLp a 2 (volume : Measure I))
    (hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α)
    {A₀ : ℝ} (ha_bd : ∀ᵐ y : I ∂volume, |a y| ≤ A₀)
    (u : Lp ℝ 2 (volume : Measure I))
    {f' J₁ J₂ Mf MG : ℝ} (hMf : 0 ≤ Mf) (hMG : 0 ≤ MG)
    (hf_err : ∀ᵐ y : I ∂volume,
      |f (u y) - (f (spectralOp a u) + f' * (u y - spectralOp a u))| ≤
        Mf * (u y - spectralOp a u) ^ 2)
    (hG_err : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (u p.1) (u p.2) -
          (G (spectralOp a u) (spectralOp a u) +
            J₁ * (u p.1 - spectralOp a u) + J₂ * (u p.2 - spectralOp a u))| ≤
        MG * ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)) :
    |(∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
        (f (spectralOp a u) + α * G (spectralOp a u) (spectralOp a u))| ≤
      (Mf + 2 * MG) * A₀ *
        ‖u - Lp.const 2 (volume : Measure I) (spectralOp a u)‖ ^ 2 := by
  have hv_sq : Integrable (fun y : I ↦ (u y - spectralOp a u) ^ 2) (volume : Measure I) :=
    integrable_sq_of_memLp_two ((Lp.memLp u).sub (memLp_const (spectralOp a u)))
  have h_int : Integrable (fun y : I ↦ |a y| * (u y - spectralOp a u) ^ 2)
      (volume : Measure I) := by
    have ha_top : MemLp a ⊤ (volume : Measure I) :=
      MemLp.of_bound ha.aestronglyMeasurable A₀
        (by filter_upwards [ha_bd] with y hy; simpa [Real.norm_eq_abs] using hy)
    exact (hv_sq.mul_of_top_left ha_top.norm).congr
      (ae_of_all _ fun y ↦ by simp [Real.norm_eq_abs, mul_comm])
  have hcore := spectral_taylor_remainder_bound_of_integrable hf hG hEig ha hreg u h_int
    hf_err hG_err
  have hf_le : ∫ y : I, |a y| * (u y - spectralOp a u) ^ 2 ≤
      A₀ * ∫ y : I, (u y - spectralOp a u) ^ 2 := by
    rw [← integral_const_mul]
    refine integral_mono_ae h_int (hv_sq.const_mul A₀) ?_
    filter_upwards [ha_bd] with y hy
    exact mul_le_mul_of_nonneg_right hy (sq_nonneg _)
  have ha_bd_prod1 : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |a p.1| ≤ A₀ :=
    Measure.quasiMeasurePreserving_fst.ae ha_bd
  have hprod_dom : Integrable
      (fun p : I × I ↦ A₀ * ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2))
      ((volume : Measure I).prod (volume : Measure I)) :=
    (((hv_sq.mul_prod (integrable_const (1 : ℝ))).congr
      (ae_of_all _ fun p ↦ by simp)).add
      (((integrable_const (1 : ℝ)).mul_prod hv_sq).congr
        (ae_of_all _ fun p ↦ by simp))).const_mul A₀
  have hprod_int := integrable_prod_abs_mul_graphon_mul_sq_sum ha W u h_int hv_sq
  have hprod_le : ∫ p : I × I, |a p.1| * W p.1 p.2 *
        ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
        ∂((volume : Measure I).prod (volume : Measure I)) ≤
      2 * A₀ * ∫ y : I, (u y - spectralOp a u) ^ 2 := by
    have hmono : ∫ p : I × I, |a p.1| * W p.1 p.2 *
          ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
          ∂((volume : Measure I).prod (volume : Measure I)) ≤
        ∫ p : I × I, A₀ * ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
          ∂((volume : Measure I).prod (volume : Measure I)) := by
      refine integral_mono_ae hprod_int hprod_dom ?_
      filter_upwards [ha_bd_prod1] with p hp
      have hsq : 0 ≤ (u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2 := by positivity
      have hAW : |a p.1| * W p.1 p.2 ≤ A₀ := by
        calc |a p.1| * W p.1 p.2 ≤ |a p.1| * 1 :=
              mul_le_mul_of_nonneg_left (W.le_one p.1 p.2) (abs_nonneg _)
          _ = |a p.1| := mul_one _
          _ ≤ A₀ := hp
      exact mul_le_mul_of_nonneg_right hAW hsq
    have hcalc : ∫ p : I × I,
          A₀ * ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
          ∂((volume : Measure I).prod (volume : Measure I)) =
        2 * A₀ * ∫ y : I, (u y - spectralOp a u) ^ 2 := by
      have h1 : Integrable (fun p : I × I ↦ (u p.1 - spectralOp a u) ^ 2)
          ((volume : Measure I).prod (volume : Measure I)) :=
        (hv_sq.mul_prod (integrable_const (1 : ℝ))).congr (ae_of_all _ fun p ↦ by simp)
      have h2 : Integrable (fun p : I × I ↦ (u p.2 - spectralOp a u) ^ 2)
          ((volume : Measure I).prod (volume : Measure I)) :=
        ((integrable_const (1 : ℝ)).mul_prod hv_sq).congr (ae_of_all _ fun p ↦ by simp)
      rw [integral_const_mul, integral_add h1 h2, integral_prod _ h1, integral_prod_symm _ h2]
      simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
      ring
    exact hmono.trans_eq hcalc
  have hnorm_sq : ∫ y : I, (u y - spectralOp a u) ^ 2 =
      ‖u - Lp.const 2 (volume : Measure I) (spectralOp a u)‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub u (Lp.const 2 (volume : Measure I) (spectralOp a u)),
      Lp.coeFn_const 2 (volume : Measure I) (spectralOp a u)] with y hy hc
    rw [hy, Pi.sub_apply, hc, Function.const_apply, Real.norm_eq_abs, sq_abs]
  calc |(∫ y : I, a y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
        (f (spectralOp a u) + α * G (spectralOp a u) (spectralOp a u))|
      ≤ Mf * (∫ y : I, |a y| * (u y - spectralOp a u) ^ 2) +
          MG * (∫ p : I × I, |a p.1| * W p.1 p.2 *
            ((u p.1 - spectralOp a u) ^ 2 + (u p.2 - spectralOp a u) ^ 2)
            ∂((volume : Measure I).prod (volume : Measure I))) := hcore
    _ ≤ Mf * (A₀ * ∫ y : I, (u y - spectralOp a u) ^ 2) +
          MG * (2 * A₀ * ∫ y : I, (u y - spectralOp a u) ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hf_le hMf) (mul_le_mul_of_nonneg_left hprod_le hMG)
    _ = (Mf + 2 * MG) * A₀ *
          ‖u - Lp.const 2 (volume : Measure I) (spectralOp a u)‖ ^ 2 := by
        rw [hnorm_sq]
        ring

/-- Along an $L^2(I)$ solution $x$ of `\eqref{eq4}`, under degree regularity and an a.e.
bounded graphon eigenpair $(\alpha, a)$ (`|a y| ≤ A₀` a.e.), the time derivative of
$R(t) = \tilde{\mathcal{L}}(x(t))$ deviates from `spectralReducedRHS f G α (R(t))` by at most
$(M_f + 2 M_G) A_0 \lVert x(t) - R(t) \rVert_{L^2(I)}^2$. -/
theorem hasDerivAt_spectralOp_sub_reducedRHS_le {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitz f Lf) (hG : IsCouplingLipschitz G LG)
    {W : Graphon I (volume : Measure I)} {g : Lp ℝ 2 (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)}
    (hx : IsGraphonSolution f G hf hG W 2 g x)
    {α : ℝ} {a : I → ℝ} (hEig : IsGraphonEigenpair W α a)
    (ha : MemLp a 2 (volume : Measure I))
    (hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α)
    {A₀ : ℝ} (ha_bd : ∀ᵐ y : I ∂volume, |a y| ≤ A₀) (t : ℝ)
    {f' J₁ J₂ Mf MG : ℝ} (hMf : 0 ≤ Mf) (hMG : 0 ≤ MG)
    (hf_err : ∀ᵐ y : I ∂volume,
      |f (x t y) - (f (spectralOp a (x t)) + f' * (x t y - spectralOp a (x t)))| ≤
        Mf * (x t y - spectralOp a (x t)) ^ 2)
    (hG_err : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (x t p.1) (x t p.2) -
          (G (spectralOp a (x t)) (spectralOp a (x t)) +
            J₁ * (x t p.1 - spectralOp a (x t)) + J₂ * (x t p.2 - spectralOp a (x t)))| ≤
        MG * ((x t p.1 - spectralOp a (x t)) ^ 2 + (x t p.2 - spectralOp a (x t)) ^ 2)) :
    HasDerivAt (fun s ↦ spectralOp a (x s))
      (∫ y : I, a y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y'))) t ∧
      |(∫ y : I, a y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y'))) -
          spectralReducedRHS f G α (spectralOp a (x t))| ≤
        (Mf + 2 * MG) * A₀ *
          ‖x t - Lp.const 2 (volume : Measure I) (spectralOp a (x t))‖ ^ 2 := by
  refine ⟨hasDerivAt_spectralOp hf hG hx ha t, ?_⟩
  rw [spectralReducedRHS_apply]
  exact spectral_taylor_remainder_bound_of_bounded hf hG hEig ha hreg ha_bd (x t) hMf hMG
    hf_err hG_err

end RemainderBounds

/-! ### 5. Separation of the Two Appendix D Conditions via a Rank-1 Graphon -/

section NonregularCounterexample

private def nonregularPhi (i : Fin 2) : ℝ :=
  if i = 0 then 1 / 2 else 1

/-- Symmetric $2 \times 2$ rank-1 block matrix $A_{ij} = \phi_i \phi_j$ with $\phi = (1/2, 1)$. -/
def nonregularBlockMatrix (i j : Fin 2) : I :=
  ⟨nonregularPhi i * nonregularPhi j,
    by fin_cases i <;> fin_cases j <;> norm_num [nonregularPhi],
    by fin_cases i <;> fin_cases j <;> norm_num [nonregularPhi]⟩

/-- `nonregularBlockMatrix` is symmetric. -/
theorem nonregularBlockMatrix_symm (i j : Fin 2) :
    nonregularBlockMatrix i j = nonregularBlockMatrix j i :=
  Subtype.ext (mul_comm (nonregularPhi i) (nonregularPhi j))

/-- Separable rank-1 step graphon on $I^2$ with nonconstant weighted degree $s(y)$ taking values
$3/8$ on $[0, 1/2)$ and $3/4$ on $[1/2, 1]$. -/
def nonregularRankOneGraphon : Graphon I (volume : Measure I) :=
  stepGraphonMap nonregularBlockMatrix nonregularBlockMatrix_symm

theorem nonregularRankOneGraphon_def :
    nonregularRankOneGraphon = stepGraphonMap nonregularBlockMatrix nonregularBlockMatrix_symm := by
  rw [nonregularRankOneGraphon]

@[simp, grind =]
theorem nonregularRankOneGraphon_apply (y y' : I) :
    nonregularRankOneGraphon y y' =
      (nonregularBlockMatrix (cellFin 2 y) (cellFin 2 y') : ℝ) := by
  rw [nonregularRankOneGraphon_def, stepGraphonMap_apply]

/-- Normalized eigenfunction $a = \tilde{\eta}(2/3, 4/3)$ associated with eigenvalue
$\alpha = 5/8$ of `nonregularRankOneGraphon`. -/
def nonregularEigenfunction : I → ℝ :=
  stepFun (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else 4 / 3)

theorem nonregularEigenfunction_def :
    nonregularEigenfunction = stepFun (fun i : Fin 2 ↦ if i = 0 then (2 / 3 : ℝ) else 4 / 3) := by
  rw [nonregularEigenfunction]

@[simp, grind =]
theorem nonregularEigenfunction_apply (y : I) :
    nonregularEigenfunction y = if cellFin 2 y = 0 then (2 / 3 : ℝ) else 4 / 3 := by
  rw [nonregularEigenfunction_def, stepFun_apply]

private lemma cellFin_two_cases (y : I) : cellFin 2 y = 0 ∨ cellFin 2 y = 1 := by
  generalize cellFin 2 y = i
  fin_cases i <;> simp

/-- `nonregularEigenfunction` and `5 / 8` form a normalized graphon eigenpair of
`nonregularRankOneGraphon`. -/
theorem isGraphonEigenpair_nonregularRankOneGraphon :
    IsGraphonEigenpair nonregularRankOneGraphon (5 / 8) nonregularEigenfunction := by
  rw [isGraphonEigenpair_iff]
  refine ⟨(memLp_stepFun 1 _).integrable le_rfl, ?_, ?_⟩
  · rw [nonregularEigenfunction_def, integral_stepFun]
    norm_num [Fin.sum_univ_two]
  · refine ae_of_all _ fun y' ↦ ?_
    have hfun : (fun y : I ↦ nonregularRankOneGraphon y y' * nonregularEigenfunction y) =
        stepFun (fun i : Fin 2 ↦
          (nonregularBlockMatrix i (cellFin 2 y') : ℝ) *
            (if i = 0 then (2 / 3 : ℝ) else 4 / 3)) := by
      funext y
      rw [nonregularRankOneGraphon_apply, nonregularEigenfunction_apply, stepFun_apply]
    rw [hfun, integral_stepFun, nonregularEigenfunction_apply]
    rcases cellFin_two_cases y' with hj | hj <;>
      simp [hj, Fin.sum_univ_two, nonregularBlockMatrix, nonregularPhi] <;>
      norm_num

/-- Exact cell-wise formula for the weighted degree of `nonregularRankOneGraphon`. -/
theorem graphonWeightedDegree_nonregularRankOneGraphon (y : I) :
    graphonWeightedDegree nonregularRankOneGraphon y =
      if cellFin 2 y = 0 then 3 / 8 else 3 / 4 := by
  rw [graphonWeightedDegree_def]
  dsimp only
  have hfun : (fun y' : I ↦ nonregularRankOneGraphon y y') =
      stepFun (fun j : Fin 2 ↦ (nonregularBlockMatrix (cellFin 2 y) j : ℝ)) := by
    funext y'
    rw [nonregularRankOneGraphon_apply, stepFun_apply]
  rw [hfun, integral_stepFun]
  rcases cellFin_two_cases y with hi | hi <;>
    simp [hi, Fin.sum_univ_two, nonregularBlockMatrix, nonregularPhi] <;>
    norm_num

/-- `nonregularRankOneGraphon` is almost everywhere continuous on $I^2$. -/
theorem isGraphonAEContinuous_nonregularRankOneGraphon :
    IsGraphonAEContinuous nonregularRankOneGraphon := by
  have hhalf : (1 / 2 : ℝ) ∈ I := ⟨by norm_num, by norm_num⟩
  have hmeas_fst : ((volume : Measure I).prod (volume : Measure I))
      {p : I × I | (p.1 : ℝ) = 1 / 2} = 0 := by
    have hsub : {p : I × I | (p.1 : ℝ) = 1 / 2} = {y : I | (y : ℝ) = 1 / 2} ×ˢ Set.univ := by
      ext p; simp
    rw [hsub, Measure.prod_prod]
    have hsing : ({y : I | (y : ℝ) = 1 / 2} : Set I) = {⟨1 / 2, hhalf⟩} := by
      ext y; simp [Subtype.ext_iff]
    rw [hsing, measure_singleton, zero_mul]
  have hmeas_snd : ((volume : Measure I).prod (volume : Measure I))
      {p : I × I | (p.2 : ℝ) = 1 / 2} = 0 := by
    have hsub : {p : I × I | (p.2 : ℝ) = 1 / 2} = Set.univ ×ˢ {y : I | (y : ℝ) = 1 / 2} := by
      ext p; simp
    rw [hsub, Measure.prod_prod]
    have hsing : ({y : I | (y : ℝ) = 1 / 2} : Set I) = {⟨1 / 2, hhalf⟩} := by
      ext y; simp [Subtype.ext_iff]
    rw [hsing, measure_singleton, mul_zero]
  have hcell0 : ∀ y : I, (y : ℝ) < 1 / 2 → cellFin 2 y = 0 := fun y hy ↦ by
    apply Fin.ext
    rw [coe_cellFin, Fin.val_zero, cellIdx_eq_iff_of_succ_lt (i := 0) (m := 2) (by norm_num)]
    norm_num
    exact ⟨y.2.1, hy⟩
  have hcell1 : ∀ y : I, 1 / 2 < (y : ℝ) → cellFin 2 y = 1 := fun y hy ↦ by
    apply Fin.ext
    rw [coe_cellFin, Fin.val_one, show (1 : ℕ) = 2 - 1 by rfl,
      cellIdx_eq_sub_one_iff (m := 2) (by norm_num)]
    norm_num
    exact hy.le
  rw [isGraphonAEContinuous_iff, ae_iff]
  refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null hmeas_fst hmeas_snd)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  apply hp
  rcases lt_trichotomy (p.1 : ℝ) (1 / 2) with h1 | h1 | h1
  · rcases lt_trichotomy (p.2 : ℝ) (1 / 2) with h2 | h2 | h2
    · have hopen : IsOpen {q : I × I | (q.1 : ℝ) < 1 / 2 ∧ (q.2 : ℝ) < 1 / 2} :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
      refine (continuousAt_const (y := (nonregularBlockMatrix 0 0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
      rw [nonregularRankOneGraphon_apply, hcell0 q.1 hq.1, hcell0 q.2 hq.2]
    · exact absurd h2 hnot.2
    · have hopen : IsOpen {q : I × I | (q.1 : ℝ) < 1 / 2 ∧ 1 / 2 < (q.2 : ℝ)} :=
        (isOpen_lt (continuous_subtype_val.comp continuous_fst) continuous_const).inter
          (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
      refine (continuousAt_const (y := (nonregularBlockMatrix 0 1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
      rw [nonregularRankOneGraphon_apply, hcell0 q.1 hq.1, hcell1 q.2 hq.2]
  · exact absurd h1 hnot.1
  · rcases lt_trichotomy (p.2 : ℝ) (1 / 2) with h2 | h2 | h2
    · have hopen : IsOpen {q : I × I | 1 / 2 < (q.1 : ℝ) ∧ (q.2 : ℝ) < 1 / 2} :=
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
          (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
      refine (continuousAt_const (y := (nonregularBlockMatrix 1 0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
      rw [nonregularRankOneGraphon_apply, hcell1 q.1 hq.1, hcell0 q.2 hq.2]
    · exact absurd h2 hnot.2
    · have hopen : IsOpen {q : I × I | 1 / 2 < (q.1 : ℝ) ∧ 1 / 2 < (q.2 : ℝ)} :=
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst)).inter
          (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_snd))
      refine (continuousAt_const (y := (nonregularBlockMatrix 1 1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds ⟨h1, h2⟩] with q hq
      rw [nonregularRankOneGraphon_apply, hcell1 q.1 hq.1, hcell1 q.2 hq.2]

private lemma exists_mem_cell_two {P : I → Prop} (hP : ∀ᵐ y : I ∂volume, P y) (i : Fin 2) :
    ∃ y : I, cellFin 2 y = i ∧ P y := by
  have hne : (volume : Measure I) (cellFin 2 ⁻¹' {i}) ≠ 0 := by
    rw [preimage_cellFin_singleton, volume_preimage_cellIdx i.isLt]
    simp
  rw [ae_iff] at hP
  by_contra hnone
  push Not at hnone
  have hsub : cellFin 2 ⁻¹' {i} ⊆ {y : I | ¬ P y} := fun y hy ↦ hnone y hy
  exact hne (measure_mono_null hsub hP)

/-- Counterexample witnessing the remark after `\eqref{eq:SM-graphon-condition-1}` and
`\eqref{eq:SM-graphon-condition-2}`: there exists an a.e. continuous symmetric rank-1 graphon $W$
and an $L^2$-normalized positive eigenpair $(\alpha, a)$ (`IsGraphonEigenpair W α a`) whose
weighted degree $s(y)$ is not constant a.e. ($s(0) \neq s(1/2)$), so
`\eqref{eq:SM-graphon-condition-1}` fails a.e. while `\eqref{eq:SM-graphon-condition-2}` holds. -/
theorem nonregular_eigenpair_exists :
    ∃ (W : Graphon I (volume : Measure I)) (α : ℝ) (a : I → ℝ),
      IsGraphonAEContinuous W ∧
      IsGraphonEigenpair W α a ∧
      MemLp a 2 (volume : Measure I) ∧
      (∀ y : I, 0 < a y) ∧
      graphonWeightedDegree W 0 ≠ graphonWeightedDegree W ⟨1 / 2, by norm_num, by norm_num⟩ ∧
      (¬ ∃ c : ℝ, ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = c) ∧
      ¬ ∀ᵐ y : I ∂volume, (∫ y' : I, W y y' * a y) = α * a y := by
  refine ⟨nonregularRankOneGraphon, 5 / 8, nonregularEigenfunction,
    isGraphonAEContinuous_nonregularRankOneGraphon, isGraphonEigenpair_nonregularRankOneGraphon,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [nonregularEigenfunction_def]
    exact memLp_stepFun 2 _
  · intro y
    rw [nonregularEigenfunction_apply]
    rcases cellFin_two_cases y with hi | hi <;> simp [hi]
  · have h0 : cellFin 2 0 = 0 := by
      apply Fin.ext
      rw [coe_cellFin, Fin.val_zero, cellIdx_eq_iff_of_succ_lt (i := 0) (m := 2) (by norm_num)]
      norm_num
    have h1 : cellFin 2 ⟨1 / 2, by norm_num, by norm_num⟩ = 1 := by
      apply Fin.ext
      rw [coe_cellFin, Fin.val_one]
      exact (cellIdx_eq_sub_one_iff (m := 2) (by norm_num)
        ⟨1 / 2, by norm_num, by norm_num⟩).mpr (by norm_num)
    rw [graphonWeightedDegree_nonregularRankOneGraphon,
      graphonWeightedDegree_nonregularRankOneGraphon, h0, h1]
    norm_num
  · rintro ⟨c, hc⟩
    obtain ⟨y₀, hy₀, hc₀⟩ := exists_mem_cell_two hc 0
    obtain ⟨y₁, hy₁, hc₁⟩ := exists_mem_cell_two hc 1
    rw [graphonWeightedDegree_nonregularRankOneGraphon, hy₀] at hc₀
    rw [graphonWeightedDegree_nonregularRankOneGraphon, hy₁] at hc₁
    simp only [Fin.isValue, one_ne_zero, ↓reduceIte] at hc₀ hc₁
    linarith
  · intro h1
    obtain ⟨y₀, hy₀, heq⟩ := exists_mem_cell_two h1 0
    have hdeg : ∫ y' : I, nonregularRankOneGraphon y₀ y' =
        graphonWeightedDegree nonregularRankOneGraphon y₀ := by
      rw [graphonWeightedDegree_def]
    rw [integral_mul_const, hdeg, graphonWeightedDegree_nonregularRankOneGraphon, hy₀,
      nonregularEigenfunction_apply, hy₀] at heq
    norm_num at heq

end NonregularCounterexample

/-! ### 6. Bounded-Domain Spectral Reduction (`v2` Assumptions 1–2) -/

section BoundedDomainSpectral

private lemma spectral_integral_congr_invariant {a b : ℝ} {W : Graphon I (volume : Measure I)}
    {aFn : I → ℝ} {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2)
    {f fExt : ℝ → ℝ} {G GExt : ℝ → ℝ → ℝ} (hf : ∀ x ∈ Icc a b, fExt x = f x)
    (hG : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, GExt x y = G x y) :
    ∫ y : I, aFn y * (fExt (u y) + ∫ y' : I, W y y' * GExt (u y) (u y')) =
      ∫ y : I, aFn y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y')) := by
  have hu' : ∀ᵐ y : I ∂volume, (u : I → ℝ) y ∈ Icc a b := (mem_invariantDomain_iff _ _ _).mp hu
  refine integral_congr_ae (hu'.mono fun y hy ↦ by
    dsimp only; rw [hf (u y) hy]; congr 2
    exact integral_congr_ae (hu'.mono fun y' hy' ↦ by dsimp only; rw [hG _ hy _ hy']))

/-- Time derivative of the spectral observable $R(t) = \int_0^1 a(y) x(y, t)\,dy$ along an
intrinsic bounded-domain $L^2(I)$ solution of `\eqref{eq4}` on `[0, T]`. -/
theorem hasDerivWithinAt_spectralOp_on {Ω : Set ℝ} {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    {W : Graphon I (volume : Measure I)} {T : ℝ} {g : Lp ℝ 2 (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)} (hx : IsGraphonSolutionOn Ω f G W 2 T g x)
    {a : I → ℝ} (ha : MemLp a 2 (volume : Measure I)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (fun s ↦ spectralOp a (x s))
      (∫ y : I, a y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y'))) (Icc 0 T) t := by
  obtain ⟨v, hv_deriv, hv_ae⟩ := ((isGraphonSolutionOn_iff Ω f G W 2 T g x).mp hx).2.2 t ht
  let L : Lp ℝ 2 (volume : Measure I) →L[ℝ] ℝ := innerSL ℝ (ha.toLp a)
  have hL : HasDerivWithinAt (fun s ↦ L (x s)) (L v) (Icc 0 T) t :=
    L.hasFDerivAt.comp_hasDerivWithinAt t hv_deriv
  have hval : L v = ∫ y : I, a y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y')) := by
    change ⟪ha.toLp a, v⟫_ℝ = _
    rw [← spectralOp_eq_inner ha, spectralOp_def]
    exact integral_congr_ae (hv_ae.mono fun y hy ↦ by
      dsimp only; rw [hy, graphonRHSMap_def, graphonCouplingMap_def])
  rwa [show (fun s ↦ L (x s)) = fun s ↦ spectralOp a (x s) from
    funext fun s ↦ (spectralOp_eq_inner ha (x s)).symm, hval] at hL

/-- Bounded-domain Appendix D first-order Taylor decomposition of the spectral observable RHS
around $R = \tilde{\mathcal{L}}(u)$ for $u \in S \subset L^2(I)$ and slopes $f', J_1, J_2 \in
\mathbb{R}$. -/
theorem spectral_taylor_decomposition_on {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {W : Graphon I (volume : Measure I)} {α : ℝ} {aFn : I → ℝ}
    (hEig : IsGraphonEigenpair W α aFn) (ha : MemLp aFn 2 (volume : Measure I))
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) (f' J₁ J₂ : ℝ) :
    ∫ y : I, aFn y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y')) =
      (f (spectralOp aFn u) + α * G (spectralOp aFn u) (spectralOp aFn u)) +
        J₁ * (∫ y : I, aFn y * (graphonWeightedDegree W y - α) * u y) +
        (∫ y : I, aFn y * (f (u y) - (f (spectralOp aFn u) + f' * (u y - spectralOp aFn u)))) +
        (∫ p : I × I, aFn p.1 * W p.1 p.2 * (G (u p.1) (u p.2) -
          (G (spectralOp aFn u) (spectralOp aFn u) +
            J₁ * (u p.1 - spectralOp aFn u) + J₂ * (u p.2 - spectralOp aFn u)))
          ∂((volume : Measure I).prod (volume : Measure I))) := by
  let fExt := extendSelfIcc a b f; let GExt := extendCouplingIcc a b G; let R := spectralOp aFn u
  have hfExt := isSelfLipschitz_extendSelfIcc hab hf
  have hGExt := isCouplingLipschitz_extendCouplingIcc hab hG
  have hdecomp := spectral_taylor_decomposition hfExt hGExt hEig ha u f' J₁ J₂
  have hu' : ∀ᵐ y : I ∂volume, (u : I → ℝ) y ∈ Icc a b := (mem_invariantDomain_iff _ _ _).mp hu
  have ha_int : Integrable aFn (volume : Measure I) := ha.integrable one_le_two
  rcases (isGraphonEigenpair_iff W α aFn).mp hEig with ⟨_, ha_one, _⟩
  have hLHS := spectral_integral_congr_invariant (W := W) (aFn := aFn) hu
    (fun _ hx ↦ extendSelfIcc_eq_of_mem f hx) (fun _ hx _ hy ↦ extendCouplingIcc_eq_of_mem G hx hy)
  have hf_shift : (∫ y : I, aFn y * (fExt (u y) - (fExt R + f' * (u y - R)))) =
      (∫ y : I, aFn y * (f (u y) - (f R + f' * (u y - R)))) + (f R - fExt R) := by
    have hae : (fun y : I ↦ aFn y * (f (u y) - (f R + f' * (u y - R)))) =ᵐ[volume]
        fun y : I ↦ aFn y * (fExt (u y) - (fExt R + f' * (u y - R))) -
          (f R - fExt R) * aFn y :=
      hu'.mono fun y hy ↦ by dsimp only [fExt]; rw [extendSelfIcc_eq_of_mem f hy]; ring
    rw [integral_congr_ae hae, integral_sub (integrable_f_taylor_remainder hfExt ha u f')
      (ha_int.const_mul _), integral_const_mul, ha_one, mul_one]; ring
  have hG_shift : (∫ p : I × I, aFn p.1 * W p.1 p.2 * (GExt (u p.1) (u p.2) -
          (GExt R R + J₁ * (u p.1 - R) + J₂ * (u p.2 - R))) ∂((volume : Measure I).prod volume)) =
      (∫ p : I × I, aFn p.1 * W p.1 p.2 * (G (u p.1) (u p.2) -
          (G R R + J₁ * (u p.1 - R) + J₂ * (u p.2 - R))) ∂((volume : Measure I).prod volume)) +
        α * (G R R - GExt R R) := by
    have hae : (fun p : I × I ↦ aFn p.1 * W p.1 p.2 * (G (u p.1) (u p.2) -
          (G R R + J₁ * (u p.1 - R) + J₂ * (u p.2 - R)))) =ᵐ[
            (volume : Measure I).prod volume]
        fun p : I × I ↦ aFn p.1 * W p.1 p.2 * (GExt (u p.1) (u p.2) -
          (GExt R R + J₁ * (u p.1 - R) + J₂ * (u p.2 - R))) -
          (G R R - GExt R R) * (aFn p.1 * W p.1 p.2) := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu',
        Measure.quasiMeasurePreserving_snd.ae hu'] with p hp1 hp2
      dsimp only [GExt]; rw [extendCouplingIcc_eq_of_mem G hp1 hp2]; ring
    rw [integral_congr_ae hae, integral_sub (integrable_G_taylor_remainder hGExt W ha u J₁ J₂)
      ((integrable_fst_mul_graphon ha_int W).const_mul _), integral_const_mul,
      spectral_eigenpair_double_integral hEig]; ring
  rw [hLHS] at hdecomp; rw [hdecomp, hf_shift, hG_shift]; ring

private lemma exists_lipschitz_extensions_with_pt {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ} (hf : IsSelfLipschitzOn (Icc a b) f Lf)
    (hG : IsCouplingLipschitzOn (Icc a b) G LG) (R : ℝ) :
    ∃ (fExt : ℝ → ℝ) (GExt : ℝ → ℝ → ℝ) (Lf' LG' : ℝ),
      IsSelfLipschitz fExt Lf' ∧ IsCouplingLipschitz GExt LG' ∧
      (∀ x ∈ Icc a b, fExt x = f x) ∧ fExt R = f R ∧
      (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, GExt x y = G x y) ∧ GExt R R = G R R := by
  let f₀ := extendSelfIcc a b f; let G₀ := extendCouplingIcc a b G
  have hf₀ := isSelfLipschitz_extendSelfIcc hab hf
  have hG₀ := isCouplingLipschitz_extendCouplingIcc hab hG
  by_cases hR : R ∈ Icc a b
  · exact ⟨f₀, G₀, Lf, LG, hf₀, hG₀, fun _ hx ↦ extendSelfIcc_eq_of_mem f hx,
      extendSelfIcc_eq_of_mem f hR, fun _ hx _ hy ↦ extendCouplingIcc_eq_of_mem G hx hy,
      extendCouplingIcc_eq_of_mem G hR hR⟩
  · let δ : ℝ := |R - clampIcc a b R|
    have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ hR (h ▸ clampIcc_mem hab R))
    let θ : ℝ → ℝ := fun x ↦ min 1 (|x - clampIcc a b x| / δ)
    have hθ_lip : ∀ x y : ℝ, |θ x - θ y| ≤ (2 / δ) * |x - y| := fun x y ↦ by
      have hmin := abs_min_sub_min_le_max (1 : ℝ) (|x - clampIcc a b x| / δ) 1
        (|y - clampIcc a b y| / δ)
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)] at hmin
      have htri : |(|x - clampIcc a b x| - |y - clampIcc a b y|)| ≤ 2 * |x - y| :=
        (abs_abs_sub_abs_le_abs_sub _ _).trans <| by
          rw [show x - clampIcc a b x - (y - clampIcc a b y) =
            (x - y) - (clampIcc a b x - clampIcc a b y) by ring]
          exact (abs_sub _ _).trans (by linarith [abs_clampIcc_sub_le a b x y])
      refine hmin.trans ?_; rw [← sub_div, abs_div, abs_of_pos hδ]
      exact (div_le_div_of_nonneg_right htri hδ.le).trans_eq (by ring)
    have hθ_mem : ∀ x ∈ Icc a b, θ x = 0 := fun x hx ↦ by
      dsimp only [θ]
      rw [clampIcc_eq_self hx, sub_self, abs_zero, zero_div, min_eq_right zero_le_one]
    have hθ_R : θ R = 1 := by dsimp only [θ, δ]; rw [div_self hδ.ne', min_self]
    let cf := f R - f₀ R; let cG := G R R - G₀ R R
    refine ⟨fun x ↦ f₀ x + cf * θ x, fun x y ↦ G₀ x y + cG * θ x,
      Lf + |cf| * (2 / δ), LG + |cG| * (2 / δ), (isSelfLipschitz_iff _ _).mpr fun x x' ↦ ?_,
      (isCouplingLipschitz_iff _ _).mpr fun x₁ y₁ x₂ y₂ ↦ ?_,
      fun x hx ↦ by dsimp only; rw [hθ_mem x hx, mul_zero, add_zero]; exact
        extendSelfIcc_eq_of_mem f hx, by dsimp only [cf]; rw [hθ_R, mul_one]; ring,
      fun x hx y hy ↦ by dsimp only; rw [hθ_mem x hx, mul_zero, add_zero]; exact
        extendCouplingIcc_eq_of_mem G hx hy, by dsimp only [cG]; rw [hθ_R, mul_one]; ring⟩
    · rw [show f₀ x + cf * θ x - (f₀ x' + cf * θ x') = (f₀ x - f₀ x') + cf * (θ x - θ x') by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      exact (add_le_add ((isSelfLipschitz_iff _ _).mp hf₀ x x')
        (mul_le_mul_of_nonneg_left (hθ_lip x x') (abs_nonneg _))).trans_eq (by ring)
    · have hx12 : |x₁ - x₂| ≤ Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm.trans_le
          (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      rw [show G₀ x₁ y₁ + cG * θ x₁ - (G₀ x₂ y₂ + cG * θ x₂) =
        (G₀ x₁ y₁ - G₀ x₂ y₂) + cG * (θ x₁ - θ x₂) by ring]
      refine (abs_add_le _ _).trans ?_; rw [abs_mul]
      exact (add_le_add ((isCouplingLipschitz_iff _ _).mp hG₀ x₁ y₁ x₂ y₂)
        (mul_le_mul_of_nonneg_left ((hθ_lip x₁ x₂).trans
          (mul_le_mul_of_nonneg_left hx12 (by positivity))) (abs_nonneg _))).trans_eq (by ring)

/-- Bounded-domain quadratic Taylor remainder bound for `u ∈ invariantDomain (Icc a b) 2` under
degree regularity (`graphonWeightedDegree W =ᵐ[volume] α`) and eigenpair normalization. -/
theorem spectral_taylor_remainder_bound_on {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {W : Graphon I (volume : Measure I)} {α : ℝ} {aFn : I → ℝ}
    (hEig : IsGraphonEigenpair W α aFn) (ha : MemLp aFn 2 (volume : Measure I))
    (hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α)
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2) {f' J₁ J₂ Mf MG : ℝ}
    (hf_err : ∀ᵐ y : I ∂volume, |f (u y) - (f (spectralOp aFn u) +
      f' * (u y - spectralOp aFn u))| ≤ Mf * (u y - spectralOp aFn u) ^ 2)
    (hG_err : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (u p.1) (u p.2) - (G (spectralOp aFn u) (spectralOp aFn u) +
          J₁ * (u p.1 - spectralOp aFn u) + J₂ * (u p.2 - spectralOp aFn u))| ≤
        MG * ((u p.1 - spectralOp aFn u) ^ 2 + (u p.2 - spectralOp aFn u) ^ 2)) :
    |(∫ y : I, aFn y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
        (f (spectralOp aFn u) + α * G (spectralOp aFn u) (spectralOp aFn u))| ≤
      Mf * (∫ y : I, |aFn y| * (u y - spectralOp aFn u) ^ 2) +
        MG * (∫ p : I × I, |aFn p.1| * W p.1 p.2 * ((u p.1 - spectralOp aFn u) ^ 2 +
          (u p.2 - spectralOp aFn u) ^ 2) ∂((volume : Measure I).prod (volume : Measure I))) := by
  obtain ⟨fExt, GExt, _, _, hfExt, hGExt, hf_on, hf_R, hG_on, hG_R⟩ :=
    exists_lipschitz_extensions_with_pt hab hf hG (spectralOp aFn u)
  have hu' : ∀ᵐ y : I ∂volume, (u : I → ℝ) y ∈ Icc a b := (mem_invariantDomain_iff _ _ _).mp hu
  have hbound := spectral_taylor_remainder_bound hfExt hGExt hEig ha hreg u
    ((memLp_top_of_mem_invariantDomain u hu).mono_exponent le_top)
    (by filter_upwards [hf_err, hu'] with y hy hyu; rwa [hf_on (u y) hyu, hf_R])
    (by filter_upwards [hG_err, Measure.quasiMeasurePreserving_fst.ae hu',
        Measure.quasiMeasurePreserving_snd.ae hu'] with p hp hp1 hp2
        rwa [hG_on (u p.1) hp1 (u p.2) hp2, hG_R])
  rwa [spectral_integral_congr_invariant hu hf_on hG_on, hf_R, hG_R] at hbound

/-- Simplified bounded-domain $L^2(I)$ deviation remainder bound when `|aFn y| ≤ A₀` a.e. and
`u ∈ invariantDomain (Icc a b) 2`. -/
theorem spectral_taylor_remainder_bound_of_bounded_on {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {W : Graphon I (volume : Measure I)} {α : ℝ} {aFn : I → ℝ}
    (hEig : IsGraphonEigenpair W α aFn) (ha : MemLp aFn 2 (volume : Measure I))
    (hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α)
    {A₀ : ℝ} (ha_bd : ∀ᵐ y : I ∂volume, |aFn y| ≤ A₀)
    {u : Lp ℝ 2 (volume : Measure I)} (hu : u ∈ invariantDomain (Icc a b) 2)
    {f' J₁ J₂ Mf MG : ℝ} (hMf : 0 ≤ Mf) (hMG : 0 ≤ MG)
    (hf_err : ∀ᵐ y : I ∂volume, |f (u y) - (f (spectralOp aFn u) +
      f' * (u y - spectralOp aFn u))| ≤ Mf * (u y - spectralOp aFn u) ^ 2)
    (hG_err : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (u p.1) (u p.2) - (G (spectralOp aFn u) (spectralOp aFn u) +
          J₁ * (u p.1 - spectralOp aFn u) + J₂ * (u p.2 - spectralOp aFn u))| ≤
        MG * ((u p.1 - spectralOp aFn u) ^ 2 + (u p.2 - spectralOp aFn u) ^ 2)) :
    |(∫ y : I, aFn y * (f (u y) + ∫ y' : I, W y y' * G (u y) (u y'))) -
        (f (spectralOp aFn u) + α * G (spectralOp aFn u) (spectralOp aFn u))| ≤
      (Mf + 2 * MG) * A₀ * ‖u - Lp.const 2 (volume : Measure I) (spectralOp aFn u)‖ ^ 2 := by
  obtain ⟨fExt, GExt, _, _, hfExt, hGExt, hf_on, hf_R, hG_on, hG_R⟩ :=
    exists_lipschitz_extensions_with_pt hab hf hG (spectralOp aFn u)
  have hu' : ∀ᵐ y : I ∂volume, (u : I → ℝ) y ∈ Icc a b := (mem_invariantDomain_iff _ _ _).mp hu
  have hbound := spectral_taylor_remainder_bound_of_bounded hfExt hGExt hEig ha hreg ha_bd u
    hMf hMG
    (by filter_upwards [hf_err, hu'] with y hy hyu; rwa [hf_on (u y) hyu, hf_R])
    (by filter_upwards [hG_err, Measure.quasiMeasurePreserving_fst.ae hu',
        Measure.quasiMeasurePreserving_snd.ae hu'] with p hp hp1 hp2
        rwa [hG_on (u p.1) hp1 (u p.2) hp2, hG_R])
  rwa [spectral_integral_congr_invariant hu hf_on hG_on, hf_R, hG_R] at hbound

/-- Along an intrinsic bounded-domain $L^2(I)$ solution $x$ of `\eqref{eq4}` on `[0, T]`, under
degree regularity and a bounded eigenpair $(\alpha, a_{\mathrm{Fn}})$ (`|aFn y| ≤ A₀` a.e.), the
time derivative of $R(t) = \tilde{\mathcal{L}}(x(t))$ deviates from
`spectralReducedRHS f G α (R(t))` by at most
$(M_f + 2 M_G) A_0 \lVert x(t) - R(t) \rVert_{L^2(I)}^2$. -/
theorem hasDerivWithinAt_spectralOp_sub_reducedRHS_le_on {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} {G : ℝ → ℝ → ℝ} {Lf LG : ℝ}
    (hf : IsSelfLipschitzOn (Icc a b) f Lf) (hG : IsCouplingLipschitzOn (Icc a b) G LG)
    {W : Graphon I (volume : Measure I)} {T : ℝ} {g : Lp ℝ 2 (volume : Measure I)}
    {x : ℝ → Lp ℝ 2 (volume : Measure I)} (hx : IsGraphonSolutionOn (Icc a b) f G W 2 T g x)
    {α : ℝ} {aFn : I → ℝ} (hEig : IsGraphonEigenpair W α aFn)
    (ha : MemLp aFn 2 (volume : Measure I))
    (hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = α)
    {A₀ : ℝ} (ha_bd : ∀ᵐ y : I ∂volume, |aFn y| ≤ A₀) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    {f' J₁ J₂ Mf MG : ℝ} (hMf : 0 ≤ Mf) (hMG : 0 ≤ MG)
    (hf_err : ∀ᵐ y : I ∂volume, |f (x t y) - (f (spectralOp aFn (x t)) +
      f' * (x t y - spectralOp aFn (x t)))| ≤ Mf * (x t y - spectralOp aFn (x t)) ^ 2)
    (hG_err : ∀ᵐ p : I × I ∂((volume : Measure I).prod (volume : Measure I)),
      |G (x t p.1) (x t p.2) - (G (spectralOp aFn (x t)) (spectralOp aFn (x t)) +
          J₁ * (x t p.1 - spectralOp aFn (x t)) + J₂ * (x t p.2 - spectralOp aFn (x t)))| ≤
        MG * ((x t p.1 - spectralOp aFn (x t)) ^ 2 + (x t p.2 - spectralOp aFn (x t)) ^ 2)) :
    HasDerivWithinAt (fun s ↦ spectralOp aFn (x s))
      (∫ y : I, aFn y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y'))) (Icc 0 T) t ∧
      |(∫ y : I, aFn y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y'))) -
          spectralReducedRHS f G α (spectralOp aFn (x t))| ≤
        (Mf + 2 * MG) * A₀ * ‖x t - Lp.const 2 (volume : Measure I) (spectralOp aFn (x t))‖ ^ 2 :=
  ⟨hasDerivWithinAt_spectralOp_on hx ha ht, by
    rw [spectralReducedRHS_apply]
    exact spectral_taylor_remainder_bound_of_bounded_on hab hf hG hEig ha hreg ha_bd
      (((isGraphonSolutionOn_iff (Icc a b) f G W 2 T g x).mp hx).2.1 t ht) hMf hMG hf_err hG_err⟩

/-- Non-vacuity witness instantiating `hasDerivWithinAt_spectralOp_sub_reducedRHS_le_on` on
the non-globally-Lipschitz SIS model ($f(x) = -x$, $G(x, x') = (1 - x) x'$), the Erdős–Rényi
graphon $W \equiv 1 / 10$, eigenpair $(1 / 10, \mathbf{1})$, and invariant domain $[0, 1]$. -/
theorem witness_sis_erGraphon_spectral_on :
    let f : ℝ → ℝ := fun x ↦ -x; let G : ℝ → ℝ → ℝ := fun x x' ↦ (1 - x) * x'
    let W : Graphon I (volume : Measure I) :=
      Graphon.const volume ⟨1 / 10, by norm_num, by norm_num⟩
    let aFn : I → ℝ := fun _ ↦ 1
    let g : Lp ℝ 2 (volume : Measure I) :=
      stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)
    ∃ (hf : IsSelfLipschitzOn (Icc (0 : ℝ) 1) f 1) (hG : IsCouplingLipschitzOn (Icc (0 : ℝ) 1) G 2),
      ¬ (∃ LG, IsCouplingLipschitz G LG) ∧
        IsPositivelyInvariantDomain 0 1 zero_le_one f G hf hG W 2 ∧
      IsGraphonEigenpair W (1 / 10) aFn ∧ g ∈ invariantDomain (Icc (0 : ℝ) 1) 2 ∧
      let x := graphonSolutionOn 0 1 zero_le_one f G hf hG W 2 g
      IsGraphonSolutionOn (Icc 0 1) f G W 2 1 g x ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s ↦ spectralOp aFn (x s))
          (∫ y : I, aFn y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y'))) (Icc 0 1) t ∧
        |(∫ y : I, aFn y * (f (x t y) + ∫ y' : I, W y y' * G (x t y) (x t y'))) -
            spectralReducedRHS f G (1 / 10) (spectralOp aFn (x t))| ≤ (0 + 2 * (1 / 2 : ℝ)) * 1 *
            ‖x t - Lp.const 2 (volume : Measure I) (spectralOp aFn (x t))‖ ^ 2 := by
  intro f G W aFn g
  have hf : IsSelfLipschitzOn (Icc (0 : ℝ) 1) f 1 := (isSelfLipschitzOn_iff _ _ _).mpr ⟨zero_le_one,
    fun x _ x' _ ↦ by dsimp only [f]; rw [neg_sub_neg, abs_sub_comm, one_mul]⟩
  have hG : IsCouplingLipschitzOn (Icc (0 : ℝ) 1) G 2 := (isCouplingLipschitzOn_iff _ _ _).mpr
    ⟨by norm_num, fun x₁ hx₁ y₁ _ x₂ _ y₂ hy₂ ↦ by
      have h1 : |1 - x₁| ≤ 1 := abs_le.mpr ⟨by linarith [hx₁.2], by linarith [hx₁.1]⟩
      have h2 : |y₂| ≤ 1 := abs_le.mpr ⟨by linarith [hy₂.1], hy₂.2⟩
      have htri : |G x₁ y₁ - G x₂ y₂| ≤ |y₁ - y₂| + |x₁ - x₂| := by
        rw [show G x₁ y₁ - G x₂ y₂ = (1 - x₁) * (y₁ - y₂) - y₂ * (x₁ - x₂) by dsimp only [G]; ring]
        refine (abs_sub _ _).trans ?_; rw [abs_mul, abs_mul]
        linarith [mul_le_mul_of_nonneg_right h1 (abs_nonneg (y₁ - y₂)),
          mul_le_mul_of_nonneg_right h2 (abs_nonneg (x₁ - x₂))]
      have hle := fun u v : ℝ ↦ (Real.sqrt_sq_eq_abs u).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg v)))
      linarith [hle (x₁ - x₂) (y₁ - y₂), (hle (y₁ - y₂) (x₁ - x₂)).trans_eq (by rw [add_comm])]⟩
  have hG_not_global : ¬ (∃ LG, IsCouplingLipschitz G LG) := fun ⟨LG, hLG⟩ ↦ by
    have h := (isCouplingLipschitz_iff G LG).mp hLG 0 (LG + 1) 1 (LG + 1)
    rw [show G 0 (LG + 1) - G 1 (LG + 1) = LG + 1 by dsimp only [G]; ring, abs_of_pos (by
      linarith [hLG.nonneg]), show (0 - 1 : ℝ) ^ 2 + (LG + 1 - (LG + 1)) ^ 2 = 1 by ring,
      Real.sqrt_one, mul_one] at h; linarith
  have hinv : IsPositivelyInvariantDomain 0 1 zero_le_one f G hf hG W 2 :=
    isPositivelyInvariantDomain_of_inward_pointwise zero_le_one f G hf hG W 2
      (fun s hs v hv ↦ by dsimp only [f, G]; nlinarith [hs.1, hv.1])
      (fun s _ v _ ↦ by dsimp only [f, G]; norm_num)
  have hEig : IsGraphonEigenpair W (1 / 10) aFn := (isGraphonEigenpair_iff _ _ _).mpr
    ⟨integrable_const 1, by simp [aFn], ae_of_all _ fun y' ↦ by simp [W, aFn]⟩
  have hg : g ∈ invariantDomain (Icc (0 : ℝ) 1) 2 := (mem_invariantDomain_iff _ _ _).mpr <| by
    filter_upwards [coeFn_stepFunLp 2 (fun i : Fin 2 ↦ if i = 0 then (0 : ℝ) else 1)] with y hy
    rw [hy, stepFun_apply]; split_ifs <;> norm_num
  have hx := isGraphonSolutionOn_graphonSolutionOn 0 1 zero_le_one f G hf hG W 2 hinv 1 hg
  have hreg : ∀ᵐ y : I ∂volume, graphonWeightedDegree W y = 1 / 10 := ae_of_all _ fun y ↦ by
    rw [graphonWeightedDegree_def]; simp [W]
  refine ⟨hf, hG, hG_not_global, hinv, hEig, hg, hx, fun t ht ↦ ?_⟩
  let x := graphonSolutionOn 0 1 zero_le_one f G hf hG W 2 g; let R := spectralOp aFn (x t)
  refine hasDerivWithinAt_spectralOp_sub_reducedRHS_le_on zero_le_one hf hG hx hEig
    (memLp_const 1) hreg (ae_of_all _ fun _ ↦ by simp [aFn]) ht
    (f' := -1) (J₁ := -R) (J₂ := 1 - R) le_rfl (by norm_num)
    (ae_of_all _ fun y ↦ by rw [show f (x t y) - (f R + (-1 : ℝ) * (x t y - R)) = 0 by
      dsimp only [f]; ring, abs_zero, zero_mul])
    (ae_of_all _ fun p ↦ by
      rw [show G (x t p.1) (x t p.2) - (G R R + (-R) * (x t p.1 - R) +
        (1 - R) * (x t p.2 - R)) = -(x t p.1 - R) * (x t p.2 - R) by dsimp only [G]; ring,
        abs_mul, abs_neg, ← sq_abs (x t p.1 - R), ← sq_abs (x t p.2 - R)]
      nlinarith [sq_nonneg (|x t p.1 - R| - |x t p.2 - R|)])

end BoundedDomainSpectral

end Papers.arxiv_2503_17268
