module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Irene Gómez-Bueno, Manuel Jesús Castro
   Díaz, Carlos Parés, "High-order well-balanced methods for systems of balance laws: a
   control-based approach", arXiv:2505.02047, https://arxiv.org/abs/2505.02047, DOI:
   https://doi.org/10.1016/j.amc.2020.125820. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2505_02047.ControlAdjoint

import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# Open-Domain Localization, Flow Invariance, and Small-Cell Invertibility

Extends the globally Lipschitz control-adjoint framework (`ControlAdjoint.lean`) to balance-law
ODE fields `G(x, U)` that are $C^1$ only on an open subset $\Omega \subset \mathbb{R}^N$ (such
as the non-sonic shallow water and Euler domains):

1. **Smooth compactly supported cutoff field**: `smoothCutoffField b G` multiplies `G` by a smooth
   bump function `b : ContDiffBump U_ref` supported inside $\Omega$. On `closedBall U_ref b.rIn`
   it agrees identically with `G` (and on `ball U_ref b.rIn` its Fréchet derivative agrees with
   `fderiv ℝ (G τ)`), while vanishing identically outside `ball U_ref b.rOut` and preserving any
   zero coordinate `G τ U k = 0`.
2. **Global regularity and Lipschitz localization**: `continuousOn_smoothCutoffField`,
   `contDiff_smoothCutoffField`, `continuousOn_fderiv_smoothCutoffField`, and
   `exists_bound_smoothCutoffField_and_fderiv` deduce all global `ControlAdjoint` hypotheses on
   `Icc 0 T ×ˢ univ` purely from local $C^1$ regularity on `Icc 0 T ×ˢ Ω`.
3. **Invariant trajectories inside $\Omega$**: for small `dx > 0` (`M * dx < b.rIn / 2`) and
   initial states `U₀ ∈ closedBall U_ref (b.rIn / 2)`, `controlFlow (smoothCutoffField b G) dx U₀`
   remains inside `ball U_ref b.rIn ⊆ Ω` (`controlFlow_smoothCutoffField_mem_ball`), solves the
   exact open-domain ODE `U'(x) = G x (U x)` (`hasDerivWithinAt_controlFlow_smoothCutoffField`),
   and yields the exact open-domain adjoint ODE and Fréchet gradient formula
   (`hasDerivAt_adjointVar_smoothCutoffField`, `exists_localControlModel_of_open`).
4. **Small-cell nonsingularity of the adjoint matrix**: `adjointMatrix_det_ne_zero_of_bound`
   proves `(adjointMatrix G dx U₀ hdx.le 0).det ≠ 0` and the first-column lower bound
   `dx / 2 ≤ adjointVar G dx U₀ hdx.le 0 0 0` for small `dx > 0` from a uniform `fderiv` bound.

## Main declarations

- `Papers.arxiv_2505_02047.smoothCutoffField`,
  `Papers.arxiv_2505_02047.smoothCutoffField_eq_of_mem_closedBall`,
  `Papers.arxiv_2505_02047.smoothCutoffField_eq_zero_of_notMem_ball`,
  `Papers.arxiv_2505_02047.smoothCutoffField_coord_eq_zero`,
  `Papers.arxiv_2505_02047.fderiv_smoothCutoffField_eq_of_mem_ball`.
- `Papers.arxiv_2505_02047.continuousOn_smoothCutoffField`,
  `Papers.arxiv_2505_02047.contDiff_smoothCutoffField`,
  `Papers.arxiv_2505_02047.continuousOn_fderiv_smoothCutoffField`,
  `Papers.arxiv_2505_02047.exists_bound_smoothCutoffField_and_fderiv`.
- `Papers.arxiv_2505_02047.controlFlow_smoothCutoffField_mem_ball`,
  `Papers.arxiv_2505_02047.hasDerivWithinAt_controlFlow_smoothCutoffField`,
  `Papers.arxiv_2505_02047.hasDerivAt_adjointVar_smoothCutoffField`.
- `Papers.arxiv_2505_02047.norm_adjointVar_sub_dx_single_le`,
  `Papers.arxiv_2505_02047.adjointMatrix_det_ne_zero_of_bound`,
  `Papers.arxiv_2505_02047.exists_localControlModel_of_open`.

## Source correspondence

- `2019_wbcontrol.tex`: Section 2 (`lines 196–317`),
  Section 3.1 (`lines 321–357`), Section 5.4 (`lines 2162–2266`), and Section 5.5
  (`lines 2786–2787`), where $G : \Omega \times \mathbb{R} \to \mathbb{R}^N$ is defined on an
  open convex set $\Omega \subset \mathbb{R}^N$.
-/

@[expose] public section

open Filter Function intervalIntegral MeasureTheory Metric Real Set Topology
open scoped ContDiff Matrix InnerProductSpace

namespace Papers.arxiv_2505_02047

/-! ### 1. Smooth Bump Cutoff of an Open-Domain Vector Field -/

section SmoothCutoff

variable {N : ℕ}

/-- Smoothly localized ODE field `b U • G τ U` multiplying `G` by a smooth bump function
`b : ContDiffBump U_ref`. -/
noncomputable def smoothCutoffField {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : ℝ) (U : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  b U • G τ U

/-- Unfolding equality for `Papers.arxiv_2505_02047.smoothCutoffField`. -/
theorem smoothCutoffField_def {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) :
    smoothCutoffField b G = fun τ U ↦ b U • G τ U := rfl

/-- Pointwise evaluation of `Papers.arxiv_2505_02047.smoothCutoffField`. -/
@[simp, grind =]
theorem smoothCutoffField_apply {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : ℝ) (U : EuclideanSpace ℝ (Fin N)) :
    smoothCutoffField b G τ U = b U • G τ U := rfl

/-- Inside `closedBall U_ref b.rIn`, `smoothCutoffField b G` agrees identically with `G`. -/
theorem smoothCutoffField_eq_of_mem_closedBall {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : ℝ) {U : EuclideanSpace ℝ (Fin N)} (hU : U ∈ closedBall U_ref b.rIn) :
    smoothCutoffField b G τ U = G τ U := by
  rw [smoothCutoffField_apply, b.one_of_mem_closedBall hU, one_smul]

/-- Outside `ball U_ref b.rOut`, `smoothCutoffField b G` vanishes identically. -/
theorem smoothCutoffField_eq_zero_of_notMem_ball {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : ℝ) {U : EuclideanSpace ℝ (Fin N)} (hU : U ∉ ball U_ref b.rOut) :
    smoothCutoffField b G τ U = 0 := by
  rw [mem_ball, not_lt] at hU
  rw [smoothCutoffField_apply, b.zero_of_le_dist hU, zero_smul]

/-- Scaling by `b` preserves any identically vanishing coordinate `G τ U k = 0` everywhere. -/
theorem smoothCutoffField_coord_eq_zero {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {k : Fin N}
    (hk : ∀ τ U, G τ U k = 0) (τ : ℝ) (U : EuclideanSpace ℝ (Fin N)) :
    smoothCutoffField b G τ U k = 0 := by
  rw [smoothCutoffField_apply, PiLp.smul_apply, smul_eq_mul, hk τ U, mul_zero]

/-- On `ball U_ref b.rIn`, the Fréchet derivative of `smoothCutoffField b G τ` equals
`fderiv ℝ (G τ) U`. -/
theorem fderiv_smoothCutoffField_eq_of_mem_ball {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : ℝ) {U : EuclideanSpace ℝ (Fin N)} (hU : U ∈ ball U_ref b.rIn) :
    fderiv ℝ (smoothCutoffField b G τ) U = fderiv ℝ (G τ) U := by
  have hev : smoothCutoffField b G τ =ᶠ[𝓝 U] G τ := by
    filter_upwards [b.eventuallyEq_one_of_mem_ball hU] with V hV
    rw [smoothCutoffField_apply, hV, Pi.one_apply, one_smul]
  exact hev.fderiv_eq

end SmoothCutoff

/-! ### 2. Global Regularity and Uniform Bounds from Open-Domain Regularity -/

section OpenDomainRegularity

variable {N : ℕ}

private lemma eventuallyEq_zero_smoothCutoffField_compl {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    (G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (τ : ℝ) {U : EuclideanSpace ℝ (Fin N)} (hU : U ∈ (closedBall U_ref b.rOut)ᶜ) :
    smoothCutoffField b G τ =ᶠ[𝓝 U] 0 := by
  filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hU] with V hV
  exact smoothCutoffField_eq_zero_of_notMem_ball b G τ fun hball ↦ hV (ball_subset_closedBall hball)

/-- Joint continuity of `uncurry (smoothCutoffField b G)` on `Icc 0 T ×ˢ univ` from local
continuity on `Icc 0 T ×ˢ Ω` whenever `closedBall U_ref R' ⊆ Ω` and `b.rOut < R'`. -/
theorem continuousOn_smoothCutoffField {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {T R' : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hR' : b.rOut < R')
    (hball : closedBall U_ref R' ⊆ Ω) (hG_cont : ContinuousOn (uncurry G) (Icc 0 T ×ˢ Ω)) :
    ContinuousOn (uncurry (smoothCutoffField b G)) (Icc 0 T ×ˢ univ) := by
  intro ⟨τ, U⟩ ⟨hτ, _⟩
  by_cases hU : U ∈ ball U_ref R'
  · have hsub : Icc 0 T ×ˢ ball U_ref R' ⊆ Icc 0 T ×ˢ Ω :=
      Set.prod_mono_right (ball_subset_closedBall.trans hball)
    have hcont_ball : ContinuousOn (uncurry (smoothCutoffField b G)) (Icc 0 T ×ˢ ball U_ref R') :=
      (b.continuous.comp continuous_snd).continuousOn.smul (hG_cont.mono hsub)
    have hmem : Icc 0 T ×ˢ ball U_ref R' ∈ 𝓝[Icc 0 T ×ˢ univ] (τ, U) := by
      rw [← Set.univ_inter (Icc 0 T ×ˢ ball U_ref R'),
        show (univ ∩ (Icc 0 T ×ˢ ball U_ref R')) =
          (Icc 0 T ×ˢ univ) ∩ (univ ×ˢ ball U_ref R') by ext ⟨a, c⟩; simp]
      exact inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hU⟩))
    exact (hcont_ball (τ, U) ⟨hτ, hU⟩).mono_of_mem_nhdsWithin hmem
  · have hU' : U ∈ (closedBall U_ref b.rOut)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, not_le]
      exact hR'.trans_le (not_lt.mp (by simpa [mem_ball] using hU))
    have hev : uncurry (smoothCutoffField b G) =ᶠ[𝓝 (τ, U)] 0 := by
      have hopen : IsOpen (univ ×ˢ (closedBall U_ref b.rOut)ᶜ :
          Set (ℝ × EuclideanSpace ℝ (Fin N))) :=
        isOpen_univ.prod isClosed_closedBall.isOpen_compl
      filter_upwards [hopen.mem_nhds ⟨mem_univ _, hU'⟩] with ⟨s, V⟩ ⟨_, hV⟩
      exact smoothCutoffField_eq_zero_of_notMem_ball b G s fun hb ↦ hV (ball_subset_closedBall hb)
    exact (continuousWithinAt_const : ContinuousWithinAt
        (fun _ : ℝ × EuclideanSpace ℝ (Fin N) ↦ (0 : EuclideanSpace ℝ (Fin N)))
        (Icc 0 T ×ˢ univ) (τ, U)).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) (hev.self_of_nhds)

/-- Global `ContDiff ℝ 1` spatial regularity of `smoothCutoffField b G τ` for `τ ∈ Icc 0 T`
from local `ContDiffOn ℝ 1` regularity on `Ω`. -/
theorem contDiff_smoothCutoffField {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {T R' : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hR' : b.rOut < R')
    (hball : closedBall U_ref R' ⊆ Ω)
    (hG_smooth : ∀ τ ∈ Icc 0 T, ContDiffOn ℝ 1 (G τ) Ω)
    {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    ContDiff ℝ 1 (smoothCutoffField b G τ) := by
  rw [contDiff_iff_contDiffAt]
  intro U
  by_cases hU : U ∈ ball U_ref R'
  · have hG_at : ContDiffAt ℝ 1 (G τ) U :=
      ((hG_smooth τ hτ).mono (ball_subset_closedBall.trans hball)).contDiffAt
        (isOpen_ball.mem_nhds hU)
    exact (b.contDiffAt (n := 1)).smul hG_at
  · have hU' : U ∈ (closedBall U_ref b.rOut)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, not_le]
      exact hR'.trans_le (not_lt.mp (by simpa [mem_ball] using hU))
    exact contDiffAt_const.congr_of_eventuallyEq
      (eventuallyEq_zero_smoothCutoffField_compl b G τ hU')

/-- Joint continuity of `(τ, U) ↦ fderiv ℝ (smoothCutoffField b G τ) U` on `Icc 0 T ×ˢ univ`
from local regularity on `Icc 0 T ×ˢ Ω`. -/
theorem continuousOn_fderiv_smoothCutoffField {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {T R' : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hR' : b.rOut < R')
    (hball : closedBall U_ref R' ⊆ Ω)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 T ×ˢ Ω))
    (hG_smooth : ∀ τ ∈ Icc 0 T, ContDiffOn ℝ 1 (G τ) Ω)
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 T ×ˢ Ω)) :
    ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (smoothCutoffField b G p.1) p.2)
      (Icc 0 T ×ˢ univ) := by
  let F_ball : ℝ × EuclideanSpace ℝ (Fin N) →
      EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fun p ↦ b p.2 • fderiv ℝ (G p.1) p.2 + (fderiv ℝ b p.2).smulRight (G p.1 p.2)
  have hF_ball_cont : ContinuousOn F_ball (Icc 0 T ×ˢ ball U_ref R') := by
    have hsub : Icc 0 T ×ˢ ball U_ref R' ⊆ Icc 0 T ×ˢ Ω :=
      Set.prod_mono_right (ball_subset_closedBall.trans hball)
    have hb_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ b p.2 :=
      b.continuous.comp continuous_snd
    have hfb_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ b p.2 :=
      ((b.contDiff (n := 1)).continuous_fderiv (by simp)).comp continuous_snd
    have h1 := hb_cont.continuousOn.smul (hG_fderiv.mono hsub)
    have h2 : ContinuousOn
        (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ (fderiv ℝ b p.2).smulRight (G p.1 p.2))
        (Icc 0 T ×ˢ ball U_ref R') :=
      (ContinuousLinearMap.smulRightL ℝ
        (EuclideanSpace ℝ (Fin N)) (EuclideanSpace ℝ (Fin N))).continuous₂.comp_continuousOn
        (hfb_cont.continuousOn.prodMk (hG_cont.mono hsub))
    exact h1.add h2
  have heq_ball : EqOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (smoothCutoffField b G p.1) p.2)
      F_ball (Icc 0 T ×ˢ ball U_ref R') := by
    intro ⟨τ, U⟩ ⟨hτ, hU⟩
    have hb_fd : HasFDerivAt (fun V ↦ b V) (fderiv ℝ b U) U :=
      (b.contDiffAt (n := 1)).differentiableAt (by simp) |>.hasFDerivAt
    have hG_at : ContDiffAt ℝ 1 (G τ) U :=
      ((hG_smooth τ hτ).mono (ball_subset_closedBall.trans hball)).contDiffAt
        (isOpen_ball.mem_nhds hU)
    have hG_fd : HasFDerivAt (G τ) (fderiv ℝ (G τ) U) U :=
      (hG_at.differentiableAt (by simp)).hasFDerivAt
    exact (hb_fd.smul hG_fd).fderiv
  intro ⟨τ, U⟩ ⟨hτ, _⟩
  by_cases hU : U ∈ ball U_ref R'
  · have hmem : Icc 0 T ×ˢ ball U_ref R' ∈ 𝓝[Icc 0 T ×ˢ univ] (τ, U) := by
      rw [show Icc 0 T ×ˢ ball U_ref R' = (Icc 0 T ×ˢ univ) ∩ (univ ×ˢ ball U_ref R') by
        ext ⟨a, c⟩; simp]
      exact inter_mem self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds ((isOpen_univ.prod isOpen_ball).mem_nhds ⟨mem_univ _, hU⟩))
    exact ((hF_ball_cont.congr heq_ball) (τ, U) ⟨hτ, hU⟩).mono_of_mem_nhdsWithin hmem
  · have hU' : U ∈ (closedBall U_ref b.rOut)ᶜ := by
      rw [mem_compl_iff, mem_closedBall, not_le]
      exact hR'.trans_le (not_lt.mp (by simpa [mem_ball] using hU))
    have hev : (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (smoothCutoffField b G p.1) p.2) =ᶠ[𝓝 (τ, U)] 0 := by
      have hopen : IsOpen (univ ×ˢ (closedBall U_ref b.rOut)ᶜ :
          Set (ℝ × EuclideanSpace ℝ (Fin N))) :=
        isOpen_univ.prod isClosed_closedBall.isOpen_compl
      filter_upwards [hopen.mem_nhds ⟨mem_univ _, hU'⟩] with ⟨s, V⟩ ⟨_, hV⟩
      exact (eventuallyEq_zero_smoothCutoffField_compl b G s hV).fderiv_eq.trans
        (fderiv_const_apply (0 : EuclideanSpace ℝ (Fin N)))
    exact (continuousWithinAt_const : ContinuousWithinAt
        (fun _ : ℝ × EuclideanSpace ℝ (Fin N) ↦
          (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N)))
        (Icc 0 T ×ˢ univ) (τ, U)).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) (hev.self_of_nhds)

/-- Existence of uniform nonnegative bounds on `smoothCutoffField b G` and its spatial Fréchet
derivative across `Icc 0 T ×ˢ univ`, yielding a global Lipschitz constant on `Icc 0 T ×ˢ univ`. -/
theorem exists_bound_smoothCutoffField_and_fderiv {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {T R' : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (hR' : b.rOut < R')
    (hball : closedBall U_ref R' ⊆ Ω)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 T ×ˢ Ω))
    (hG_smooth : ∀ τ ∈ Icc 0 T, ContDiffOn ℝ 1 (G τ) Ω)
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 T ×ˢ Ω)) :
    ∃ (M K : ℝ), 0 ≤ M ∧ 0 ≤ K ∧
      (∀ τ ∈ Icc 0 T, ∀ U, ‖smoothCutoffField b G τ U‖ ≤ M) ∧
      (∀ τ ∈ Icc 0 T, ∀ U, ‖fderiv ℝ (smoothCutoffField b G τ) U‖ ≤ K) ∧
      (∀ τ ∈ Icc 0 T, ∀ x y,
        ‖smoothCutoffField b G τ x - smoothCutoffField b G τ y‖ ≤ K * ‖x - y‖) := by
  have hcpt : IsCompact (Icc 0 T ×ˢ closedBall U_ref R') :=
    isCompact_Icc.prod (isCompact_closedBall U_ref R')
  have hsub : Icc 0 T ×ˢ closedBall U_ref R' ⊆ Icc 0 T ×ˢ univ :=
    Set.prod_mono_right (subset_univ _)
  have hcont_G := continuousOn_smoothCutoffField b hR' hball hG_cont
  have hcont_Df := continuousOn_fderiv_smoothCutoffField b hR' hball hG_cont hG_smooth hG_fderiv
  obtain ⟨M₀, hM₀⟩ := hcpt.exists_bound_of_continuousOn (hcont_G.mono hsub)
  obtain ⟨K₀, hK₀⟩ := hcpt.exists_bound_of_continuousOn (hcont_Df.mono hsub)
  refine ⟨max M₀ 0, max K₀ 0, le_max_right _ _, le_max_right _ _, ?_, ?_, ?_⟩
  · intro τ hτ U
    by_cases hU : U ∈ closedBall U_ref R'
    · exact (hM₀ (τ, U) ⟨hτ, hU⟩).trans (le_max_left _ _)
    · have hU_ball : U ∉ ball U_ref b.rOut := fun hb ↦
        hU (closedBall_subset_closedBall hR'.le (ball_subset_closedBall hb))
      rw [smoothCutoffField_eq_zero_of_notMem_ball b G τ hU_ball, norm_zero]
      exact le_max_right _ _
  · intro τ hτ U
    by_cases hU : U ∈ closedBall U_ref R'
    · exact (hK₀ (τ, U) ⟨hτ, hU⟩).trans (le_max_left _ _)
    · have hU' : U ∈ (closedBall U_ref b.rOut)ᶜ := by
        rw [mem_compl_iff, mem_closedBall, not_le]
        rw [mem_closedBall, not_le] at hU
        exact hR'.trans hU
      have hfd0 : fderiv ℝ (smoothCutoffField b G τ) U = 0 :=
        (eventuallyEq_zero_smoothCutoffField_compl b G τ hU').fderiv_eq.trans
          (fderiv_const_apply (0 : EuclideanSpace ℝ (Fin N)))
      rw [hfd0, norm_zero]
      exact le_max_right _ _
  · intro τ hτ x y
    have hdiff : ∀ z ∈ univ, DifferentiableAt ℝ (smoothCutoffField b G τ) z := fun z _ ↦
      (contDiff_smoothCutoffField b hR' hball hG_smooth hτ).differentiable (by simp) z
    have hbd : ∀ z ∈ univ, ‖fderiv ℝ (smoothCutoffField b G τ) z‖ ≤ max K₀ 0 := fun z _ ↦ by
      by_cases hU : z ∈ closedBall U_ref R'
      · exact (hK₀ (τ, z) ⟨hτ, hU⟩).trans (le_max_left _ _)
      · have hU' : z ∈ (closedBall U_ref b.rOut)ᶜ := by
          rw [mem_compl_iff, mem_closedBall, not_le]
          rw [mem_closedBall, not_le] at hU
          exact hR'.trans hU
        have hfd0 : fderiv ℝ (smoothCutoffField b G τ) z = 0 :=
          (eventuallyEq_zero_smoothCutoffField_compl b G τ hU').fderiv_eq.trans
            (fderiv_const_apply (0 : EuclideanSpace ℝ (Fin N)))
        rw [hfd0, norm_zero]
        exact le_max_right _ _
    exact convex_univ.norm_image_sub_le_of_norm_fderiv_le hdiff hbd (mem_univ x) (mem_univ y)

end OpenDomainRegularity

/-! ### 3. Flow Invariance Inside $\Omega$ and Small-Cell Adjoint Nonsingularity -/

section InvariantFlowAndNonsingularity

variable {N : ℕ}

/-- When `smoothCutoffField b G` is bounded by `M` on `Icc 0 dx ×ˢ univ`, `U₀ ∈ closedBall U_ref
(b.rIn / 2)`, and `M * dx < b.rIn / 2`, the trajectory `controlFlow (smoothCutoffField b G) dx U₀`
remains inside `ball U_ref b.rIn` for all `x ∈ Icc 0 dx`. -/
theorem controlFlow_smoothCutoffField_mem_ball {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K M : ℝ} (hdx : 0 ≤ dx)
    (hcont : ContinuousOn (uncurry (smoothCutoffField b G)) (Icc 0 dx ×ˢ univ))
    (hlip : ∀ τ ∈ Icc 0 dx, ∀ x y,
      ‖smoothCutoffField b G τ x - smoothCutoffField b G τ y‖ ≤ K * ‖x - y‖)
    (hM : ∀ τ ∈ Icc 0 dx, ∀ U, ‖smoothCutoffField b G τ U‖ ≤ M) (hM_nn : 0 ≤ M)
    {U₀ : EuclideanSpace ℝ (Fin N)} (hU₀ : U₀ ∈ closedBall U_ref (b.rIn / 2))
    (hstep : M * dx < b.rIn / 2) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    controlFlow (smoothCutoffField b G) dx U₀ x ∈ ball U_ref b.rIn := by
  have hint := controlFlow_eq_integral hdx hcont hlip U₀ hx
  have hflow_cont := continuousOn_controlFlow hdx hcont hlip U₀
  have hnorm_sub : ‖controlFlow (smoothCutoffField b G) dx U₀ x - U₀‖ ≤ M * dx := by
    rw [hint, add_sub_cancel_left]
    have h1 : ‖∫ s in (0 : ℝ)..x,
        smoothCutoffField b G s (controlFlow (smoothCutoffField b G) dx U₀ s)‖ ≤
        ∫ _ in (0 : ℝ)..x, M :=
      intervalIntegral.norm_integral_le_of_norm_le hx.1
        (Eventually.of_forall fun s hs ↦
          hM s ⟨hs.1.le, hs.2.trans hx.2⟩ _)
        (continuous_const.intervalIntegrable 0 x)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
    nlinarith [hx.2, hM_nn]
  rw [mem_ball, dist_eq_norm]
  rw [mem_closedBall, dist_eq_norm] at hU₀
  calc ‖controlFlow (smoothCutoffField b G) dx U₀ x - U_ref‖
      ≤ ‖controlFlow (smoothCutoffField b G) dx U₀ x - U₀‖ + ‖U₀ - U_ref‖ := by
          simpa using norm_add_le (controlFlow (smoothCutoffField b G) dx U₀ x - U₀) (U₀ - U_ref)
    _ ≤ M * dx + b.rIn / 2 := add_le_add hnorm_sub hU₀
    _ < b.rIn / 2 + b.rIn / 2 := by linarith
    _ = b.rIn := by ring

/-- Under the invariance bound `M * dx < b.rIn / 2`, `controlFlow (smoothCutoffField b G) dx U₀`
solves the exact open-domain differential equation `U'(x) = G x (U x)` on `[0, dx]`. -/
theorem hasDerivWithinAt_controlFlow_smoothCutoffField {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K M : ℝ} (hdx : 0 ≤ dx)
    (hcont : ContinuousOn (uncurry (smoothCutoffField b G)) (Icc 0 dx ×ˢ univ))
    (hlip : ∀ τ ∈ Icc 0 dx, ∀ x y,
      ‖smoothCutoffField b G τ x - smoothCutoffField b G τ y‖ ≤ K * ‖x - y‖)
    (hM : ∀ τ ∈ Icc 0 dx, ∀ U, ‖smoothCutoffField b G τ U‖ ≤ M) (hM_nn : 0 ≤ M)
    {U₀ : EuclideanSpace ℝ (Fin N)} (hU₀ : U₀ ∈ closedBall U_ref (b.rIn / 2))
    (hstep : M * dx < b.rIn / 2) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    HasDerivWithinAt (controlFlow (smoothCutoffField b G) dx U₀)
      (G x (controlFlow (smoothCutoffField b G) dx U₀ x)) (Icc 0 dx) x := by
  have hmem := controlFlow_smoothCutoffField_mem_ball b hdx hcont hlip hM hM_nn hU₀ hstep hx
  rw [← smoothCutoffField_eq_of_mem_closedBall b G x (ball_subset_closedBall hmem)]
  exact hasDerivWithinAt_controlFlow hdx hcont hlip U₀ hx

/-- Under the invariance bound `M * dx < b.rIn / 2`, `adjointVar (smoothCutoffField b G)` solves
the exact open-domain backward adjoint equation using `fderiv ℝ (G x)` on `[0, dx]`. -/
theorem hasDerivAt_adjointVar_smoothCutoffField {U_ref : EuclideanSpace ℝ (Fin N)}
    (b : ContDiffBump U_ref)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K M : ℝ} (hdx : 0 ≤ dx)
    (hcont : ContinuousOn (uncurry (smoothCutoffField b G)) (Icc 0 dx ×ˢ univ))
    (hfderiv : ContinuousOn
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (smoothCutoffField b G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hlip : ∀ τ ∈ Icc 0 dx, ∀ x y,
      ‖smoothCutoffField b G τ x - smoothCutoffField b G τ y‖ ≤ K * ‖x - y‖)
    (hM : ∀ τ ∈ Icc 0 dx, ∀ U, ‖smoothCutoffField b G τ U‖ ≤ M) (hM_nn : 0 ≤ M)
    {U₀ : EuclideanSpace ℝ (Fin N)} (hU₀ : U₀ ∈ closedBall U_ref (b.rIn / 2))
    (hstep : M * dx < b.rIn / 2) (j : Fin N) {x : ℝ} (hx : x ∈ Icc 0 dx) :
    HasDerivAt (adjointVar (smoothCutoffField b G) dx U₀ hdx j)
      (-EuclideanSpace.single j (1 : ℝ) -
        (fderiv ℝ (G x) (controlFlow (smoothCutoffField b G) dx U₀ x)).adjoint
          (adjointVar (smoothCutoffField b G) dx U₀ hdx j x)) x := by
  have hmem := controlFlow_smoothCutoffField_mem_ball b hdx hcont hlip hM hM_nn hU₀ hstep hx
  have hflow_cont := continuousOn_controlFlow hdx hcont hlip U₀
  have hM_op := continuous_adjointLinearOp hdx hfderiv hflow_cont
  rw [← fderiv_smoothCutoffField_eq_of_mem_ball b G x hmem]
  exact hasDerivAt_adjointVar hdx hM_op j hx

/-- Quantitative estimate `‖adjointVar G dx U₀ hdx.le j 0 - dx • e_j‖ ≤ 2 * K_f * dx ^ 2`
whenever `‖fderiv ℝ (G τ) V‖ ≤ K_f` on `[0, dx]` and `K_f * dx ≤ 1 / 2`. -/
theorem norm_adjointVar_sub_dx_single_le
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K K_f : ℝ} (hdx : 0 ≤ dx) (hKf_nn : 0 ≤ K_f)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hKf : ∀ τ ∈ Icc 0 dx, ∀ V, ‖fderiv ℝ (G τ) V‖ ≤ K_f)
    (hsmall : K_f * dx ≤ 1 / 2) (U₀ : EuclideanSpace ℝ (Fin N)) (j : Fin N) :
    ‖adjointVar G dx U₀ hdx j 0 - dx • EuclideanSpace.single j (1 : ℝ)‖ ≤
      2 * K_f * dx ^ 2 := by
  have hflow_cont := continuousOn_controlFlow hdx hG_cont hG_lip U₀
  have hM := continuous_adjointLinearOp hdx hG_fderiv hflow_cont
  let lam := adjointVar G dx U₀ hdx j
  have hlam_cont : Continuous lam := continuous_adjointVar hdx hM j
  have hlam_deriv : ∀ t ∈ Icc 0 dx, HasDerivAt lam
      (-EuclideanSpace.single j (1 : ℝ) -
        (fderiv ℝ (G t) (controlFlow G dx U₀ t)).adjoint (lam t)) t := fun _ ht ↦
    hasDerivAt_adjointVar hdx hM j ht
  have hder_cont : ContinuousOn (fun t ↦ -EuclideanSpace.single j (1 : ℝ) -
      (fderiv ℝ (G t) (controlFlow G dx U₀ t)).adjoint (lam t)) (Icc 0 dx) := by
    have hL : ContinuousOn (fun t ↦ (fderiv ℝ (G t) (controlFlow G dx U₀ t)).adjoint)
        (Icc 0 dx) :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
        (F := EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn
        (hG_fderiv.comp (continuousOn_id.prodMk hflow_cont) fun _ ht ↦ ⟨ht, mem_univ _⟩)
    exact continuousOn_const.sub (hL.clm_apply hlam_cont.continuousOn)
  have hnorm_adj : ∀ t ∈ Icc 0 dx,
      ‖(fderiv ℝ (G t) (controlFlow G dx U₀ t)).adjoint (lam t)‖ ≤ K_f * ‖lam t‖ := fun t ht ↦ by
    refine ((fderiv ℝ (G t) (controlFlow G dx U₀ t)).adjoint.le_opNorm _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_right (hKf t ht _) (norm_nonneg _)
  obtain ⟨t₀, ht₀, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, hdx⟩⟩
    (hlam_cont.norm.continuousOn)
  let C : ℝ := ‖lam t₀‖
  have hC_nn : 0 ≤ C := norm_nonneg _
  have hftc₀ : lam dx - lam t₀ = ∫ s in t₀..dx, (-EuclideanSpace.single j (1 : ℝ) -
      (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s)) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht₀.2 (hlam_cont.continuousOn.mono
      (Icc_subset_Icc_left ht₀.1)) (fun s hs ↦ hlam_deriv s ⟨ht₀.1.trans hs.1.le, hs.2.le⟩)
      ((hder_cont.mono (Icc_subset_Icc_left ht₀.1)).intervalIntegrable_of_Icc ht₀.2)).symm
  have hlam_t₀_eq : lam t₀ = ∫ s in t₀..dx, (EuclideanSpace.single j (1 : ℝ) +
      (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s)) := by
    have hdx0 : lam dx = 0 := adjointVar_right_end G dx U₀ hdx j
    rw [hdx0, zero_sub] at hftc₀
    have hneg := congrArg Neg.neg hftc₀
    rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
    refine hneg.trans (intervalIntegral.integral_congr fun s _ ↦ ?_)
    abel
  have hC_bd : C ≤ dx * (1 + K_f * C) := by
    have hsub : ‖lam t₀‖ ≤ ∫ _ in t₀..dx, (1 + K_f * C) := by
      rw [hlam_t₀_eq]
      refine intervalIntegral.norm_integral_le_of_norm_le ht₀.2
        (Eventually.of_forall fun s hs ↦ ?_) (continuous_const.intervalIntegrable t₀ dx)
      have hsIcc : s ∈ Icc 0 dx := ⟨ht₀.1.trans hs.1.le, hs.2⟩
      have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ ≤ 1 := by simp
      have hlam_s : ‖lam s‖ ≤ C := hmax hsIcc
      calc ‖EuclideanSpace.single j (1 : ℝ) +
            (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s)‖
          ≤ ‖EuclideanSpace.single j (1 : ℝ)‖ +
            ‖(fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s)‖ := norm_add_le _ _
        _ ≤ 1 + K_f * ‖lam s‖ := add_le_add hej (hnorm_adj s hsIcc)
        _ ≤ 1 + K_f * C := by nlinarith [hlam_s, hKf_nn]
    rw [intervalIntegral.integral_const, smul_eq_mul] at hsub
    exact hsub.trans (mul_le_mul_of_nonneg_right (by linarith [ht₀.1]) (by positivity))
  have hC_le : C ≤ 2 * dx := by
    have h1 : C ≤ dx + (1 / 2 : ℝ) * C := by nlinarith [hsmall, hC_bd, hC_nn]
    linarith
  have hftc_full : lam dx - lam 0 = ∫ s in (0 : ℝ)..dx, (-EuclideanSpace.single j (1 : ℝ) -
      (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s)) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hdx hlam_cont.continuousOn
      (fun s hs ↦ hlam_deriv s ⟨hs.1.le, hs.2.le⟩) (hder_cont.intervalIntegrable_of_Icc hdx) |>.symm
  have hlam0_sub : lam 0 - dx • EuclideanSpace.single j (1 : ℝ) =
      ∫ s in (0 : ℝ)..dx, (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s) := by
    have hdx0 : lam dx = 0 := adjointVar_right_end G dx U₀ hdx j
    rw [hdx0, zero_sub] at hftc_full
    have hneg := congrArg Neg.neg hftc_full
    rw [neg_neg, ← intervalIntegral.integral_neg] at hneg
    have hL_cont : ContinuousOn
        (fun s ↦ (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s)) (Icc 0 dx) := by
      have hL : ContinuousOn (fun t ↦ (fderiv ℝ (G t) (controlFlow G dx U₀ t)).adjoint)
          (Icc 0 dx) :=
        (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin N))
          (F := EuclideanSpace ℝ (Fin N))).continuous.comp_continuousOn
          (hG_fderiv.comp (continuousOn_id.prodMk hflow_cont) fun _ ht ↦ ⟨ht, mem_univ _⟩)
      exact hL.clm_apply hlam_cont.continuousOn
    have hsplit : lam 0 = ∫ s in (0 : ℝ)..dx,
        (EuclideanSpace.single j (1 : ℝ) +
          (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s)) :=
      hneg.trans (intervalIntegral.integral_congr fun s _ ↦ by abel)
    rw [hsplit, intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 dx)
      (hL_cont.intervalIntegrable_of_Icc hdx), intervalIntegral.integral_const, sub_zero,
      add_sub_cancel_left]
  rw [hlam0_sub]
  have hfin : ‖∫ s in (0 : ℝ)..dx,
      (fderiv ℝ (G s) (controlFlow G dx U₀ s)).adjoint (lam s)‖ ≤
      ∫ _ in (0 : ℝ)..dx, (K_f * (2 * dx)) :=
    intervalIntegral.norm_integral_le_of_norm_le hdx
      (Eventually.of_forall fun s hs ↦
        (hnorm_adj s ⟨hs.1.le, hs.2⟩).trans
          (mul_le_mul_of_nonneg_left ((hmax ⟨hs.1.le, hs.2⟩).trans hC_le) hKf_nn))
      (continuous_const.intervalIntegrable 0 dx)
  have hconst : ∫ _ in (0 : ℝ)..dx, (K_f * (2 * dx)) = dx * (K_f * (2 * dx)) := by
    simp [smul_eq_mul]; ring
  rw [hconst] at hfin
  nlinarith [hfin, hKf_nn, hdx]

/-- For `0 < dx`, uniform derivative bound `‖fderiv ℝ (G τ) V‖ ≤ K_f` on `[0, dx]`, and
`2 * K_f * (N : ℝ) * dx ≤ 1 / 2`, the adjoint matrix `(adjointMatrix G dx U₀ hdx.le 0)` is
nonsingular (`det ≠ 0`) at every `U₀`. -/
theorem adjointMatrix_det_ne_zero_of_bound
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {dx K K_f : ℝ} (hdx : 0 < dx) (hKf_nn : 0 ≤ K_f)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 dx ×ˢ univ))
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 dx ×ˢ univ))
    (hG_lip : ∀ τ ∈ Icc 0 dx, ∀ x y, ‖G τ x - G τ y‖ ≤ K * ‖x - y‖)
    (hKf : ∀ τ ∈ Icc 0 dx, ∀ V, ‖fderiv ℝ (G τ) V‖ ≤ K_f)
    (hsmall : 2 * K_f * (N : ℝ) * dx ≤ 1 / 2) (U₀ : EuclideanSpace ℝ (Fin N)) :
    (adjointMatrix G dx U₀ hdx.le 0).det ≠ 0 := by
  by_cases hN : N = 0
  · subst hN; simp
  have hN_ge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hsmall₁ : K_f * dx ≤ 1 / 2 := by nlinarith [hsmall, hKf_nn, hdx.le, hN_ge]
  let M : Matrix (Fin N) (Fin N) ℝ := (adjointMatrix G dx U₀ hdx.le 0)ᵀ
  have hM_inj : Function.Injective (Matrix.toEuclideanLin M) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hv_ne
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hdiff_coord : ∀ j : Fin N,
        |(Matrix.toEuclideanLin M v - dx • v) j| ≤ 2 * K_f * dx ^ 2 * ‖v‖ := fun j ↦ by
      have hcoord : (Matrix.toEuclideanLin M v) j =
          ⟪adjointVar G dx U₀ hdx.le j 0, v⟫_ℝ :=
        toEuclideanLin_transpose_adjointMatrix_apply G dx U₀ hdx.le 0 v j
      have hvj : (dx • v) j = ⟪dx • EuclideanSpace.single j (1 : ℝ), v⟫_ℝ := by
        rw [PiLp.smul_apply, smul_eq_mul, real_inner_smul_left, EuclideanSpace.inner_single_left,
          starRingEnd_apply, star_one, one_mul]
      rw [PiLp.sub_apply, hcoord, hvj, ← inner_sub_left]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right
          (norm_adjointVar_sub_dx_single_le hdx.le hKf_nn hG_cont hG_fderiv hG_lip hKf hsmall₁
            U₀ j)
          (norm_nonneg v))
    have hdiff_sq : ‖Matrix.toEuclideanLin M v - dx • v‖ ^ 2 ≤
        (N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin N, ‖(Matrix.toEuclideanLin M v - dx • v) j‖ ^ 2
          ≤ ∑ _j : Fin N, (2 * K_f * dx ^ 2 * ‖v‖) ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [Real.norm_eq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) (hdiff_coord j) 2
        _ = (N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖) ^ 2 := by
              simp [Finset.sum_const, nsmul_eq_mul]
    have hN_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have hdiff_le : ‖Matrix.toEuclideanLin M v - dx • v‖ ≤
        (N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖) := by
      have hsq2 : ‖Matrix.toEuclideanLin M v - dx • v‖ ^ 2 ≤
          ((N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖)) ^ 2 := by
        calc ‖Matrix.toEuclideanLin M v - dx • v‖ ^ 2
            ≤ (N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖) ^ 2 := hdiff_sq
          _ ≤ (N : ℝ) ^ 2 * (2 * K_f * dx ^ 2 * ‖v‖) ^ 2 :=
              mul_le_mul_of_nonneg_right hN_sq (sq_nonneg _)
          _ = ((N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖)) ^ 2 := by ring
      nlinarith [norm_nonneg (Matrix.toEuclideanLin M v - dx • v),
        show 0 ≤ (N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖) by positivity]
    have hhalf : (N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖) ≤ (dx / 2) * ‖v‖ := by
      calc (N : ℝ) * (2 * K_f * dx ^ 2 * ‖v‖)
          = (2 * K_f * (N : ℝ) * dx) * (dx * ‖v‖) := by ring
        _ ≤ (1 / 2 : ℝ) * (dx * ‖v‖) :=
            mul_le_mul_of_nonneg_right hsmall (mul_nonneg hdx.le (norm_nonneg v))
        _ = (dx / 2) * ‖v‖ := by ring
    have hMv_norm : ‖Matrix.toEuclideanLin M v‖ = ‖dx • v‖ := by
      have hsub : Matrix.toEuclideanLin M v - dx • v = -(dx • v) := by rw [hv, zero_sub]
      rw [hv, norm_zero]
      have hle : ‖dx • v‖ ≤ (dx / 2) * ‖v‖ := by
        simpa [hsub, norm_neg] using hdiff_le.trans hhalf
      rw [norm_smul, Real.norm_of_nonneg hdx.le] at hle
      nlinarith
    have := hMv_norm
    rw [hv, norm_zero, norm_smul, Real.norm_of_nonneg hdx.le] at this
    nlinarith
  intro hdet0
  have hdetT0 : M.det = 0 := by simpa [M, Matrix.det_transpose] using hdet0
  obtain ⟨u, hu_ne, hu_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdetT0
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 u
  have hv_map : Matrix.toEuclideanLin M v = 0 := by ext k; exact congrFun hu_mul k
  have hv0 : v = 0 := hM_inj (hv_map.trans (map_zero _).symm)
  exact hu_ne (funext fun k ↦ congrArg (fun V : EuclideanSpace ℝ (Fin N) ↦ V k) hv0)

/-- Combined open-domain localization theorem: given an open set `Ω ⊆ ℝ^N`, `U_ref ∈ Ω`, `T > 0`,
and any `G` locally $C^1$ on `Icc 0 T ×ˢ Ω`, there exist a smooth bump `b : ContDiffBump U_ref`
(with `ball U_ref b.rIn ⊆ Ω`) and `dx ∈ (0, T]` such that for every
`U₀ ∈ closedBall U_ref (b.rIn / 2)`:
1. `smoothCutoffField b G` satisfies all global `ControlAdjoint` regularity and Lipschitz
   conditions;
2. `controlFlow (smoothCutoffField b G) dx U₀` stays in `ball U_ref b.rIn ⊆ Ω` and solves the exact
   open-domain ODE `U'(x) = G x (U x)` on `[0, dx]`;
3. `adjointVar (smoothCutoffField b G)` solves the exact open-domain backward adjoint ODE with
   `fderiv ℝ (G x)`;
4. `controlFunctional (smoothCutoffField b G) dx` is Fréchet differentiable at `U₀` with derivative
   `dx⁻¹ • (adjointMatrix ... 0)ᵀ`;
5. `(adjointMatrix (smoothCutoffField b G) dx U₀ _ 0).det ≠ 0` and
   `‖adjointVar ... j 0 - dx • e_j‖ ≤ dx / 2`. -/
theorem exists_localControlModel_of_open {U_ref : EuclideanSpace ℝ (Fin N)}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hU_ref : U_ref ∈ Ω)
    {G : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {T : ℝ} (hT : 0 < T)
    (hG_cont : ContinuousOn (uncurry G) (Icc 0 T ×ˢ Ω))
    (hG_smooth : ∀ τ ∈ Icc 0 T, ContDiffOn ℝ 1 (G τ) Ω)
    (hG_fderiv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ fderiv ℝ (G p.1) p.2)
      (Icc 0 T ×ˢ Ω)) :
    ∃ (b : ContDiffBump U_ref) (dx K M K_f : ℝ),
      0 < dx ∧ dx ≤ T ∧ 0 ≤ M ∧ 0 ≤ K_f ∧ ball U_ref b.rIn ⊆ Ω ∧
      ContinuousOn (uncurry (smoothCutoffField b G)) (Icc 0 dx ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (smoothCutoffField b G τ)) ∧
      ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
        fderiv ℝ (smoothCutoffField b G p.1) p.2) (Icc 0 dx ×ˢ univ) ∧
      (∀ τ ∈ Icc 0 dx, ∀ x y,
        ‖smoothCutoffField b G τ x - smoothCutoffField b G τ y‖ ≤ K * ‖x - y‖) ∧
      (∀ U₀ ∈ closedBall U_ref (b.rIn / 2), ∀ x ∈ Icc 0 dx,
        controlFlow (smoothCutoffField b G) dx U₀ x ∈ ball U_ref b.rIn ∧
        HasDerivWithinAt (controlFlow (smoothCutoffField b G) dx U₀)
          (G x (controlFlow (smoothCutoffField b G) dx U₀ x)) (Icc 0 dx) x) ∧
      (∀ U₀ ∈ closedBall U_ref (b.rIn / 2), ∀ hdx_nn : 0 ≤ dx,
        ∀ (j : Fin N), ∀ x ∈ Icc 0 dx,
        HasDerivAt (adjointVar (smoothCutoffField b G) dx U₀ hdx_nn j)
          (-EuclideanSpace.single j (1 : ℝ) -
            (fderiv ℝ (G x) (controlFlow (smoothCutoffField b G) dx U₀ x)).adjoint
              (adjointVar (smoothCutoffField b G) dx U₀ hdx_nn j x)) x) ∧
      (∀ U₀ ∈ closedBall U_ref (b.rIn / 2), ∀ hdx_nn : 0 ≤ dx,
        HasFDerivAt (controlFunctional (smoothCutoffField b G) dx)
          (dx⁻¹ • (Matrix.toEuclideanLin
            (adjointMatrix (smoothCutoffField b G) dx U₀ hdx_nn 0)ᵀ).toContinuousLinearMap)
          U₀ ∧
        (adjointMatrix (smoothCutoffField b G) dx U₀ hdx_nn 0).det ≠ 0 ∧
        ∀ j : Fin N, ‖adjointVar (smoothCutoffField b G) dx U₀ hdx_nn j 0 -
          dx • EuclideanSpace.single j (1 : ℝ)‖ ≤ dx / 2) := by
  obtain ⟨R', hR'_pos, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hΩ.mem_nhds hU_ref)
  let b : ContDiffBump U_ref := ⟨R' / 4, R' / 2, by positivity, by linarith⟩
  have hrOut_lt : b.rOut < R' := by dsimp [b]; linarith
  obtain ⟨M, K, hM_nn, hK_nn, hM_bd, hKf_bd, hK_lip⟩ :=
    exists_bound_smoothCutoffField_and_fderiv b hrOut_lt hball hG_cont hG_smooth hG_fderiv
  let D : ℝ := max (1 / T) (max ((4 * M) / b.rIn) (4 * K * (N : ℝ) + 4 * K + 1))
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let dx : ℝ := 1 / D
  have hdx_pos : 0 < dx := div_pos one_pos hD_pos
  have hdx_le_T : dx ≤ T := by
    calc dx = 1 / D := rfl
      _ ≤ 1 / (1 / T) := one_div_le_one_div_of_le (by positivity) (le_max_left _ _)
      _ = T := one_div_one_div T
  have hsubIcc : Icc 0 dx ⊆ Icc 0 T := Icc_subset_Icc_right hdx_le_T
  have hsubProd : (Icc 0 dx ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N)))) ⊆
      Icc 0 T ×ˢ (univ : Set (EuclideanSpace ℝ (Fin N))) :=
    Set.prod_mono_left hsubIcc
  have hcont := (continuousOn_smoothCutoffField b hrOut_lt hball hG_cont).mono hsubProd
  have hcd : ∀ τ ∈ Icc 0 dx, ContDiff ℝ 1 (smoothCutoffField b G τ) := fun τ hτ ↦
    contDiff_smoothCutoffField b hrOut_lt hball hG_smooth (hsubIcc hτ)
  have hfd := (continuousOn_fderiv_smoothCutoffField b hrOut_lt hball hG_cont hG_smooth
    hG_fderiv).mono hsubProd
  have hlip : ∀ τ ∈ Icc 0 dx, ∀ x y,
      ‖smoothCutoffField b G τ x - smoothCutoffField b G τ y‖ ≤ K * ‖x - y‖ :=
    fun τ hτ ↦ hK_lip τ (hsubIcc hτ)
  have hM_dx : ∀ τ ∈ Icc 0 dx, ∀ U, ‖smoothCutoffField b G τ U‖ ≤ M :=
    fun τ hτ ↦ hM_bd τ (hsubIcc hτ)
  have hKf_dx : ∀ τ ∈ Icc 0 dx, ∀ U, ‖fderiv ℝ (smoothCutoffField b G τ) U‖ ≤ K :=
    fun τ hτ ↦ hKf_bd τ (hsubIcc hτ)
  have hstep : M * dx < b.rIn / 2 := by
    have h4M : 4 * M / b.rIn ≤ D := le_trans (le_max_left _ _) (le_max_right _ _)
    have hrIn_pos : 0 < b.rIn := b.rIn_pos
    have hmul : 4 * M / b.rIn * dx ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h4M hdx_pos.le
      simpa [dx, mul_inv_cancel₀ hD_pos.ne'] using this
    have hle : M * dx ≤ b.rIn / 4 := by
      have := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ b.rIn / 4)
      calc M * dx = (4 * M / b.rIn * dx) * (b.rIn / 4) := by field_simp [hrIn_pos.ne']
        _ ≤ 1 * (b.rIn / 4) := this
        _ = b.rIn / 4 := one_mul _
    linarith
  have h4K_dx : (4 * K * (N : ℝ) + 4 * K + 1) * dx ≤ 1 := by
    have h4K : 4 * K * (N : ℝ) + 4 * K + 1 ≤ D := le_trans (le_max_right _ _) (le_max_right _ _)
    have := mul_le_mul_of_nonneg_right h4K hdx_pos.le
    simpa [dx, mul_inv_cancel₀ hD_pos.ne'] using this
  have hNN : 0 ≤ 4 * K * (N : ℝ) * dx := by positivity
  have hsmallN : 2 * K * (N : ℝ) * dx ≤ 1 / 2 := by nlinarith [h4K_dx, hK_nn, hdx_pos.le, hNN]
  have hsmall1 : K * dx ≤ 1 / 4 := by nlinarith [h4K_dx, hdx_pos.le, hNN]
  refine ⟨b, dx, K, M, K, hdx_pos, hdx_le_T, hM_nn, hK_nn,
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by dsimp [b]; linarith))).trans
      hball,
    hcont, hcd, hfd, hlip, ?_, ?_, ?_⟩
  · intro U₀ hU₀ x hx
    exact ⟨controlFlow_smoothCutoffField_mem_ball b hdx_pos.le hcont hlip hM_dx hM_nn hU₀ hstep hx,
      hasDerivWithinAt_controlFlow_smoothCutoffField b hdx_pos.le hcont hlip hM_dx hM_nn hU₀
        hstep hx⟩
  · intro U₀ hU₀ hdx_nn j x hx
    exact hasDerivAt_adjointVar_smoothCutoffField b hdx_nn hcont hfd hlip hM_dx hM_nn hU₀
      hstep j hx
  · intro U₀ _ hdx_nn
    have hdet := adjointMatrix_det_ne_zero_of_bound hdx_pos hK_nn hcont hfd hlip hKf_dx hsmallN U₀
    have hgrad := hasFDerivAt_controlFunctional hdx_pos hcont hcd hfd hlip U₀
    refine ⟨by simpa only [Subsingleton.elim hdx_nn hdx_pos.le] using hgrad,
      by simpa only [Subsingleton.elim hdx_nn hdx_pos.le] using hdet, fun j ↦ ?_⟩
    have hbd := norm_adjointVar_sub_dx_single_le hdx_nn hK_nn hcont hfd hlip hKf_dx
      (by linarith) U₀ j
    have h2 : 2 * K * dx ^ 2 ≤ dx / 2 := by
      calc 2 * K * dx ^ 2 = (2 * K * dx) * dx := by ring
        _ ≤ (1 / 2 : ℝ) * dx := mul_le_mul_of_nonneg_right (by linarith) hdx_pos.le
        _ = dx / 2 := by ring
    exact hbd.trans h2

end InvariantFlowAndNonsingularity

end Papers.arxiv_2505_02047
