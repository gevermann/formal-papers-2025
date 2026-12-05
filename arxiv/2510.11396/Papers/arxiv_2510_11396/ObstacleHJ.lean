module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achraf Bouhmady, Othman Cherkaoui Dekkaki,
   "Hamilton-Jacobi Reachability for Viability Analysis of Constrained Waste-to-Energy Systems
   under Adversarial Uncertainty", arXiv:2510.11396, https://arxiv.org/abs/2510.11396, DOI:
   https://doi.org/10.1016/j.ejcon.2026.101501. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Viscosity.HamiltonJacobi

import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Gradient

/-!
# Evolutionary Obstacle Hamilton–Jacobi Viscosity Solutions

General backward evolutionary obstacle Hamilton–Jacobi viscosity theory on real Hilbert spaces and
comparison principles on finite-dimensional real inner product spaces.

The repaired backward obstacle Hamilton–Jacobi equation on `[0, T) ×ˢ Ω` with obstacle `g : E → ℝ`
and Hamiltonian `H : E → E → ℝ` is
$$\min\{-\partial_t u(t, x) - H(x, \nabla_x u(t, x)),\; u(t, x) - g(x)\} = 0.$$

## Main declarations (all inside `namespace Papers.arxiv_2510_11396`)

* `IsObstacleHJSubsolution`, `IsObstacleHJSupersolution`, `IsObstacleHJSolution`: viscosity
  subsolutions, supersolutions, and solutions of the backward obstacle Hamilton–Jacobi equation on
  `Set.Ico 0 T ×ˢ Ω`, with `_def`, `@[simp, grind =]` `_iff`, open-subdomain `.mono`, `.congr`,
  strict-touching equivalences (`isObstacleHJSubsolution_iff_strict`,
  `isObstacleHJSupersolution_iff_strict`), and classical $C^1$ characterizations
  (`IsObstacleHJSolution.classical_on_Ioo`, `isObstacleHJSolution_iff_classical_Ico`,
  `isObstacleHJSolution_iff_classical`).
* `IsLiteralHJBSubsolution`, `IsLiteralHJBSupersolution`, `IsLiteralHJBSolution`: literal-sign
  predicates matching Eq. `\eqref{eq:HJB}` (`-\partial_t u + H(x, \nabla_x u)`) together with
  `_def`, `@[simp, grind =]` `_iff`, negation bridge to the repaired predicates, and classical $C^1$
  equivalences on `(0, T) ×ˢ Ω`.
* `obstacleHJ_comparison`, `eqOn_of_isObstacleHJSolution`: finite-dimensional comparison principle
  and uniqueness on `Set.Icc 0 T ×ˢ Set.univ` for bounded uniformly continuous viscosity solutions
  under uniformly continuous obstacle `g` and Lipschitz-growth Hamiltonian `H`.
* `exists_isObstacleHJSolution_witness_real`: concrete non-vacuity witness on `ℝ` with
  `H(x, p) = p`, `g(x) = -2`, `T = 1`, and `u(t, x) = Real.sin (x + (1 - t))`.

## Source correspondence

Corresponds to `elsarticle-template-num.tex` (`arXiv:2510.11396`):
* Theorem 3.6 and Eq. `\eqref{eq:HJB}`: `IsObstacleHJSubsolution`,
  `IsObstacleHJSupersolution`, `IsObstacleHJSolution`, `obstacleHJ_comparison`,
  `eqOn_of_isObstacleHJSolution`.
* Literal Eq. `\eqref{eq:HJB}` sign predicate for formal counterexamples:
  `IsLiteralHJBSubsolution`, `IsLiteralHJBSupersolution`, `IsLiteralHJBSolution`.

## Formalization Notes

* In `elsarticle-template-num.tex`, Eq. `\eqref{eq:HJB}` and Step 1
  of the proof of `\label{thm:HJB}` write `-\partial_t V + H(y, \nabla V)` alongside
  `H(y, p) = \min_{\mathbf{u}} \max_{\eta} \langle p, f(y, \eta, \mathbf{u}) \rangle`, whereas
  dynamic programming on `[0, T)` with terminal datum at `t = T` requires
  `-\partial_t V - H(y, \nabla V)`. `IsLiteralHJBSubsolution`, `IsLiteralHJBSupersolution`, and
  `IsLiteralHJBSolution` isolate the literal sign for counterexamples, while
  `IsObstacleHJSubsolution`, `IsObstacleHJSupersolution`, and `IsObstacleHJSolution` formulate the
  repaired obstacle PDE.
-/

@[expose] public section

namespace Papers.arxiv_2510_11396

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Gradient

section GeneralHelpers

private lemma nhdsWithin_Ico_prod_le {E : Type*} [TopologicalSpace E] {I : Set ℝ} {Ω Ω' : Set E}
    {t₀ : ℝ} {x₀ : E} (hΩ' : IsOpen Ω') (hx₀ : x₀ ∈ Ω') :
    𝓝[I ×ˢ Ω] (t₀, x₀) ≤ 𝓝[I ×ˢ Ω'] (t₀, x₀) := by
  have hmem : (Set.univ ×ˢ Ω' : Set (ℝ × E)) ∈ 𝓝 (t₀, x₀) :=
    (isOpen_univ.prod hΩ').mem_nhds ⟨trivial, hx₀⟩
  rw [← nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds hmem)]
  exact nhdsWithin_mono _ fun _ hq ↦ ⟨hq.1.1, hq.2.2⟩

private lemma contDiff_spaceTimeQuad {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (t₀ : ℝ) (x₀ : E) : ContDiff ℝ ⊤ (fun q : ℝ × E ↦ (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) :=
  ((contDiff_fst.sub contDiff_const).pow 2).add
    ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const))

private lemma spaceTimeQuad_pos {E : Type*} [NormedAddCommGroup E] {q : ℝ × E} {t₀ : ℝ}
    {x₀ : E} (hne : q ≠ (t₀, x₀)) : 0 < (q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2 := by
  have hne' : q.1 ≠ t₀ ∨ q.2 ≠ x₀ := by
    by_contra hnot; push Not at hnot; exact hne (Prod.ext hnot.1 hnot.2)
  rcases hne' with ht | hx
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr ht)) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _)
      (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))

private lemma deriv_add_smul_spaceTimeQuad {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → E → ℝ) (s t₀ : ℝ) (x₀ : E) (hφt : DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀) :
    deriv (fun t ↦ φ t x₀ + s * ((t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2)) t₀ =
      deriv (fun t ↦ φ t x₀) t₀ := by
  have hq : HasDerivAt (fun t : ℝ ↦ s * ((t - t₀) ^ 2 + ‖x₀ - x₀‖ ^ 2)) 0 t₀ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - t₀) ^ 2) ((2 : ℕ) * (t₀ - t₀) ^ (2 - 1) * 1) t₀ :=
      h1.pow 2
    convert (h2.add_const (‖x₀ - x₀‖ ^ 2)).const_mul s using 1
    simp
  exact (hφt.hasDerivAt.add hq).deriv.trans (add_zero _)

private lemma gradient_add_smul_spaceTimeQuad {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (φ : ℝ → E → ℝ) (s t₀ : ℝ) (x₀ : E)
    (hφx : DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀) :
    gradient (fun x ↦ φ t₀ x + s * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      gradient (φ t₀) x₀ := by
  have hnorm : HasFDerivAt (fun x : E ↦ ‖x - x₀‖ ^ 2) (0 : E →L[ℝ] ℝ) x₀ := by
    simpa using ((hasFDerivAt_id x₀).sub_const x₀).norm_sq
  have hq : HasFDerivAt (fun x : E ↦ s * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) (0 : E →L[ℝ] ℝ) x₀ := by
    convert (hnorm.const_add ((t₀ - t₀) ^ 2)).const_mul s using 1; simp
  have htot : fderiv ℝ (fun x ↦ φ t₀ x + s * ((t₀ - t₀) ^ 2 + ‖x - x₀‖ ^ 2)) x₀ =
      fderiv ℝ (fun x ↦ φ t₀ x) x₀ := (hφx.hasFDerivAt.add hq).fderiv.trans (add_zero _)
  rw [gradient, gradient, htot]

private lemma slice_differentiableAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀)) :
    DifferentiableAt ℝ (fun t ↦ φ t x₀) t₀ ∧ DifferentiableAt ℝ (fun x ↦ φ t₀ x) x₀ := by
  have hd := hφ.differentiableAt one_ne_zero
  have ht : DifferentiableAt ℝ (fun t : ℝ ↦ (t, x₀)) t₀ :=
    differentiableAt_id.prodMk (differentiableAt_const x₀)
  have hx : DifferentiableAt ℝ (fun x : E ↦ (t₀, x)) x₀ :=
    (differentiableAt_const t₀).prodMk differentiableAt_id
  exact ⟨by simpa [Function.comp_def] using hd.comp t₀ ht,
    by simpa [Function.comp_def] using hd.comp x₀ hx⟩

end GeneralHelpers

/-! ### Section 1: Repaired Backward Obstacle Hamilton–Jacobi Viscosity Solutions -/

section ObstacleHJ

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- `u : ℝ → E → ℝ` is a viscosity **subsolution** of the backward obstacle Hamilton–Jacobi
equation `min (-∂ₜ u - H(x, ∇ u), u - g(x)) = 0` on `[0, T) ×ˢ Ω`. -/
def IsObstacleHJSubsolution (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
    min (-deriv (fun t ↦ φ t x₀) t₀ - H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0

/-- `u : ℝ → E → ℝ` is a viscosity **supersolution** of the backward obstacle Hamilton–Jacobi
equation `min (-∂ₜ u - H(x, ∇ u), u - g(x)) = 0` on `[0, T) ×ˢ Ω`. -/
def IsObstacleHJSupersolution (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
    0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ - H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀)

/-- `u : ℝ → E → ℝ` is a viscosity **solution** of the backward obstacle Hamilton–Jacobi equation
`min (-∂ₜ u - H(x, ∇ u), u - g(x)) = 0` on `[0, T) ×ˢ Ω`. -/
def IsObstacleHJSolution (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  IsObstacleHJSubsolution H g T Ω u ∧ IsObstacleHJSupersolution H g T Ω u

/-- Definitional unfolding of `IsObstacleHJSubsolution`. -/
theorem isObstacleHJSubsolution_def (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : IsObstacleHJSubsolution H g T Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        min (-deriv (fun t ↦ φ t x₀) t₀ - H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0) := by
  rw [IsObstacleHJSubsolution]

/-- Definitional unfolding of `IsObstacleHJSupersolution`. -/
theorem isObstacleHJSupersolution_def (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : IsObstacleHJSupersolution H g T Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ - H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀)) := by
  rw [IsObstacleHJSupersolution]

/-- Definitional unfolding of `IsObstacleHJSolution`. -/
theorem isObstacleHJSolution_def (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : IsObstacleHJSolution H g T Ω u =
      (IsObstacleHJSubsolution H g T Ω u ∧ IsObstacleHJSupersolution H g T Ω u) := by
  rw [IsObstacleHJSolution]

@[simp, grind =]
theorem isObstacleHJSubsolution_iff {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} : IsObstacleHJSubsolution H g T Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        min (-deriv (fun t ↦ φ t x₀) t₀ - H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 := by
  rw [isObstacleHJSubsolution_def]

@[simp, grind =]
theorem isObstacleHJSupersolution_iff {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} : IsObstacleHJSupersolution H g T Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ - H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) := by
  rw [isObstacleHJSupersolution_def]

@[simp, grind =]
theorem isObstacleHJSolution_iff {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} : IsObstacleHJSolution H g T Ω u ↔
      IsObstacleHJSubsolution H g T Ω u ∧ IsObstacleHJSupersolution H g T Ω u := by
  rw [isObstacleHJSolution_def]

/-- Open-spatial-subdomain monotonicity for `IsObstacleHJSubsolution`. -/
theorem IsObstacleHJSubsolution.mono {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsObstacleHJSubsolution H g T Ω u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsObstacleHJSubsolution H g T Ω' u := by
  rw [isObstacleHJSubsolution_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  exact h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr
    ⟨ht.1, hsub ht.2.1, ht.2.2.1, ht.2.2.2.filter_mono (nhdsWithin_Ico_prod_le hΩ' ht.2.1)⟩)

/-- Open-spatial-subdomain monotonicity for `IsObstacleHJSupersolution`. -/
theorem IsObstacleHJSupersolution.mono {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsObstacleHJSupersolution H g T Ω u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsObstacleHJSupersolution H g T Ω' u := by
  rw [isObstacleHJSupersolution_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht
  exact h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
    ⟨ht.1, hsub ht.2.1, ht.2.2.1, ht.2.2.2.filter_mono (nhdsWithin_Ico_prod_le hΩ' ht.2.1)⟩)

/-- Open-spatial-subdomain monotonicity for `IsObstacleHJSolution`. -/
theorem IsObstacleHJSolution.mono {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω Ω' : Set E}
    {u : ℝ → E → ℝ} (h : IsObstacleHJSolution H g T Ω u) (hΩ' : IsOpen Ω') (hsub : Ω' ⊆ Ω) :
    IsObstacleHJSolution H g T Ω' u := ⟨h.1.mono hΩ' hsub, h.2.mono hΩ' hsub⟩

/-- Congruence of `IsObstacleHJSubsolution` under Hamiltonians and obstacles agreeing on `Ω` and
functions agreeing on `Set.Ico 0 T ×ˢ Ω`. -/
theorem IsObstacleHJSubsolution.congr {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ} {T : ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsObstacleHJSubsolution H₁ g₁ T Ω u₁)
    (hH : ∀ x ∈ Ω, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ Ω, g₁ x = g₂ x)
    (hu : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsObstacleHJSubsolution H₂ g₂ T Ω u₂ := by
  rw [isObstacleHJSubsolution_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  have hsub := h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr
    ⟨ht.1, ht.2.1, (hu t₀ ht.1 x₀ ht.2.1).trans ht.2.2.1, by
      filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hmem
      rwa [hu q.1 hmem.1 q.2 hmem.2]⟩)
  rwa [← hH x₀ ht.2.1 (gradient (φ t₀) x₀), ← hg x₀ ht.2.1, ← hu t₀ ht.1 x₀ ht.2.1]

/-- Congruence of `IsObstacleHJSupersolution` under Hamiltonians and obstacles agreeing on `Ω`
and functions agreeing on `Set.Ico 0 T ×ˢ Ω`. -/
theorem IsObstacleHJSupersolution.congr {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ} {T : ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsObstacleHJSupersolution H₁ g₁ T Ω u₁)
    (hH : ∀ x ∈ Ω, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ Ω, g₁ x = g₂ x)
    (hu : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsObstacleHJSupersolution H₂ g₂ T Ω u₂ := by
  rw [isObstacleHJSupersolution_iff] at h ⊢
  intro t₀ x₀ φ hφ ht
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht
  have hsup := h t₀ x₀ φ hφ (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
    ⟨ht.1, ht.2.1, (hu t₀ ht.1 x₀ ht.2.1).trans ht.2.2.1, by
      filter_upwards [ht.2.2.2, self_mem_nhdsWithin] with q hq hmem
      rwa [hu q.1 hmem.1 q.2 hmem.2]⟩)
  rwa [← hH x₀ ht.2.1 (gradient (φ t₀) x₀), ← hg x₀ ht.2.1, ← hu t₀ ht.1 x₀ ht.2.1]

/-- Congruence of `IsObstacleHJSolution` under Hamiltonians and obstacles agreeing on `Ω` and
functions agreeing on `Set.Ico 0 T ×ˢ Ω`. -/
theorem IsObstacleHJSolution.congr {H₁ H₂ : E → E → ℝ} {g₁ g₂ : E → ℝ} {T : ℝ} {Ω : Set E}
    {u₁ u₂ : ℝ → E → ℝ} (h : IsObstacleHJSolution H₁ g₁ T Ω u₁)
    (hH : ∀ x ∈ Ω, ∀ p, H₁ x p = H₂ x p) (hg : ∀ x ∈ Ω, g₁ x = g₂ x)
    (hu : ∀ t ∈ Set.Ico 0 T, ∀ x ∈ Ω, u₁ t x = u₂ t x) :
    IsObstacleHJSolution H₂ g₂ T Ω u₂ := ⟨h.1.congr hH hg hu, h.2.congr hH hg hu⟩

/-- **Strict-touching equivalence for obstacle HJ subsolutions**. -/
theorem isObstacleHJSubsolution_iff_strict {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} : IsObstacleHJSubsolution H g T Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.StrictTouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        min (-deriv (fun t ↦ φ t x₀) t₀ - H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 := by
  rw [isObstacleHJSubsolution_iff]
  refine ⟨fun h t₀ x₀ φ hφ ht ↦ h t₀ x₀ φ hφ ht.touchesEvoFromAboveOn, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + 1 * ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ Function.uncurry φ q + 1 * ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)) (t₀, x₀)
    exact hφ.add (contDiffAt_const.mul ((contDiff_spaceTimeQuad t₀ x₀).contDiffAt.of_le (by simp)))
  have hψ_st : TauCeti.PDE.StrictTouchesEvoFromAboveOn (Set.Ico 0 T) Ω u ψ t₀ x₀ := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
    rw [TauCeti.PDE.strictTouchesEvoFromAboveOn_iff]
    refine ⟨ht.1, ht.2.1, by simp [ψ, ht.2.2.1], ht.2.2.2.mono fun q hq hne ↦ ?_⟩
    have := spaceTimeQuad_pos hne
    change u q.1 q.2 < φ q.1 q.2 + 1 * ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2); linarith
  obtain ⟨hφt, hφx⟩ := slice_differentiableAt hφ
  have hres := h t₀ x₀ ψ hψ_cd hψ_st
  rwa [deriv_add_smul_spaceTimeQuad φ 1 t₀ x₀ hφt,
    gradient_add_smul_spaceTimeQuad φ 1 t₀ x₀ hφx] at hres

/-- **Strict-touching equivalence for obstacle HJ supersolutions**. -/
theorem isObstacleHJSupersolution_iff_strict {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} : IsObstacleHJSupersolution H g T Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.StrictTouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ - H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) := by
  rw [isObstacleHJSupersolution_iff]
  refine ⟨fun h t₀ x₀ φ hφ ht ↦ h t₀ x₀ φ hφ ht.touchesEvoFromBelowOn, fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  let ψ : ℝ → E → ℝ := fun t x ↦ φ t x + (-1) * ((t - t₀) ^ 2 + ‖x - x₀‖ ^ 2)
  have hψ_cd : ContDiffAt ℝ 1 (Function.uncurry ψ) (t₀, x₀) := by
    change ContDiffAt ℝ 1
      (fun q : ℝ × E ↦ Function.uncurry φ q + (-1) * ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2)) (t₀, x₀)
    exact hφ.add (contDiffAt_const.mul ((contDiff_spaceTimeQuad t₀ x₀).contDiffAt.of_le (by simp)))
  have hψ_st : TauCeti.PDE.StrictTouchesEvoFromBelowOn (Set.Ico 0 T) Ω u ψ t₀ x₀ := by
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff] at ht
    rw [TauCeti.PDE.strictTouchesEvoFromBelowOn_iff]
    refine ⟨ht.1, ht.2.1, by simp [ψ, ht.2.2.1], ht.2.2.2.mono fun q hq hne ↦ ?_⟩
    have := spaceTimeQuad_pos hne
    change φ q.1 q.2 + (-1) * ((q.1 - t₀) ^ 2 + ‖q.2 - x₀‖ ^ 2) < u q.1 q.2; linarith
  obtain ⟨hφt, hφx⟩ := slice_differentiableAt hφ
  have hres := h t₀ x₀ ψ hψ_cd hψ_st
  rwa [deriv_add_smul_spaceTimeQuad φ (-1) t₀ x₀ hφt,
    gradient_add_smul_spaceTimeQuad φ (-1) t₀ x₀ hφx] at hres

private lemma gradient_eq_of_touchesEvoFromAboveOn_Ico {T : ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hΩ : IsOpen Ω)
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀) :
    gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, _, hle⟩
  obtain ⟨_, hux⟩ := slice_differentiableAt hu
  obtain ⟨_, hφx⟩ := slice_differentiableAt hφ
  have htend : Tendsto (fun x : E ↦ (t₀, x)) (𝓝 x₀) (𝓝[Set.Ico 0 T ×ˢ Ω] (t₀, x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_const.prodMk continuous_id).continuousAt.tendsto)
      (Filter.eventually_of_mem (hΩ.mem_nhds hx₀) fun _ hx ↦ ⟨ht₀, hx⟩)
  have hmax_x : IsLocalMax (fun x ↦ u t₀ x - φ t₀ x) x₀ :=
    (htend.eventually hle).mono fun x hx_le ↦ by linarith
  have hf_eq : fderiv ℝ (fun x ↦ φ t₀ x) x₀ = fderiv ℝ (fun x ↦ u t₀ x) x₀ :=
    (sub_eq_zero.mp ((fderiv_sub hux hφx).symm.trans hmax_x.fderiv_eq_zero)).symm
  simp only [gradient, hf_eq]

omit [CompleteSpace E] in
private lemma deriv_eq_of_touchesEvoFromAboveOn_Ioo {T : ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (ht₀ : t₀ ∈ Set.Ioo 0 T) (hx₀ : x₀ ∈ Ω)
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (heq : u t₀ x₀ = φ t₀ x₀)
    (hle : ∀ᶠ q : ℝ × E in 𝓝[Set.Ico 0 T ×ˢ Ω] (t₀, x₀), u q.1 q.2 ≤ φ q.1 q.2) :
    deriv (fun t ↦ φ t x₀) t₀ = deriv (fun t ↦ u t x₀) t₀ := by
  obtain ⟨hut, _⟩ := slice_differentiableAt hu
  obtain ⟨hφt, _⟩ := slice_differentiableAt hφ
  have htend : Tendsto (fun t : ℝ ↦ (t, x₀)) (𝓝 t₀) (𝓝[Set.Ico 0 T ×ˢ Ω] (t₀, x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_id.prodMk continuous_const).continuousAt.tendsto)
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun _ ht ↦
        ⟨Set.Ioo_subset_Ico_self ht, hx₀⟩)
  have hmax_t : IsLocalMax (fun t ↦ u t x₀ - φ t x₀) t₀ :=
    (htend.eventually hle).mono fun t ht_le ↦ by linarith
  linarith [hmax_t.deriv_eq_zero, (hut.hasDerivAt.fun_sub hφt.hasDerivAt).deriv]

omit [CompleteSpace E] in
private lemma deriv_le_of_touchesEvoFromAboveOn_Ico {T : ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀) :
    deriv (fun t ↦ u t x₀) t₀ ≤ deriv (fun t ↦ φ t x₀) t₀ := by
  rw [TauCeti.PDE.touchesEvoFromAboveOn_iff] at ht
  rcases ht with ⟨ht₀, hx₀, heq, hle⟩
  rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
  · subst h0
    obtain ⟨hut, _⟩ := slice_differentiableAt hu
    obtain ⟨hφt, _⟩ := slice_differentiableAt hφ
    have htend : Tendsto (fun t : ℝ ↦ (t, x₀)) (𝓝[>] 0) (𝓝[Set.Ico 0 T ×ˢ Ω] (0, x₀)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht₀.2) fun _ hm ↦
          ⟨Set.Ioo_subset_Ico_self hm, hx₀⟩)
    have hnonneg : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ (φ t x₀ - u t x₀) / t := by
      filter_upwards [self_mem_nhdsWithin, htend.eventually hle] with t hgt hle'
      exact div_nonneg (sub_nonneg.mpr hle') (le_of_lt (Set.mem_Ioi.mp hgt))
    have hdiff := hφt.hasDerivAt.sub hut.hasDerivAt
    have hslope : Tendsto (fun t ↦ (φ t x₀ - u t x₀) / t) (𝓝[>] 0)
        (𝓝 (deriv (fun t ↦ φ t x₀) 0 - deriv (fun t ↦ u t x₀) 0)) := by
      have hsl := hdiff.tendsto_slope.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ hm ↦ ne_of_gt (Set.mem_Ioi.mp hm))
      exact hsl.congr fun t ↦ by simp [slope, heq, sub_zero, smul_eq_mul, inv_mul_eq_div]
    linarith [ge_of_tendsto hslope hnonneg]
  · exact (deriv_eq_of_touchesEvoFromAboveOn_Ioo ⟨hpos, ht₀.2⟩ hx₀ hu hφ heq hle).ge

omit [CompleteSpace E] in
private lemma contDiffAt_uncurry_neg {u : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀)) :
    ContDiffAt ℝ 1 (Function.uncurry (fun t x ↦ -u t x)) (t₀, x₀) := hu.neg

omit [CompleteSpace E] in
private lemma deriv_ge_of_touchesEvoFromBelowOn_Ico {T : ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀) :
    deriv (fun t ↦ φ t x₀) t₀ ≤ deriv (fun t ↦ u t x₀) t₀ := by
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff_neg] at ht
  have hle := deriv_le_of_touchesEvoFromAboveOn_Ico
    (contDiffAt_uncurry_neg hu) (contDiffAt_uncurry_neg hφ) ht
  have hd_u : deriv (fun t ↦ -u t x₀) t₀ = -deriv (fun t ↦ u t x₀) t₀ := deriv.neg
  have hd_φ : deriv (fun t ↦ -φ t x₀) t₀ = -deriv (fun t ↦ φ t x₀) t₀ := deriv.neg
  linarith

private lemma gradient_eq_of_touchesEvoFromBelowOn_Ico {T : ℝ} {Ω : Set E}
    {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E} (hΩ : IsOpen Ω)
    (hu : ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (ht : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀) :
    gradient (φ t₀) x₀ = gradient (u t₀) x₀ := by
  rw [TauCeti.PDE.touchesEvoFromBelowOn_iff_neg] at ht
  have hg := gradient_eq_of_touchesEvoFromAboveOn_Ico hΩ
    (contDiffAt_uncurry_neg hu) (contDiffAt_uncurry_neg hφ) ht
  have hg1 : gradient (fun x ↦ -φ t₀ x) x₀ = -gradient (φ t₀) x₀ := TauCeti.gradient_neg
  have hg2 : gradient (fun x ↦ -u t₀ x) x₀ = -gradient (u t₀) x₀ := TauCeti.gradient_neg
  change gradient (fun x ↦ -φ t₀ x) x₀ = gradient (fun x ↦ -u t₀ x) x₀ at hg
  rw [hg1, hg2] at hg
  exact neg_inj.mp hg

private lemma tendsto_zero_right_deriv_gradient {T : ℝ} {u : ℝ → E → ℝ} {x₀ : E}
    (hu0 : ContDiffAt ℝ 1 (Function.uncurry u) (0, x₀)) :
    Tendsto (fun t ↦ u t x₀) (𝓝[Set.Ioo 0 T] 0) (𝓝 (u 0 x₀)) ∧
      Tendsto (fun t ↦ deriv (fun s ↦ u s x₀) t) (𝓝[Set.Ioo 0 T] 0)
        (𝓝 (deriv (fun s ↦ u s x₀) 0)) ∧
      Tendsto (fun t ↦ gradient (u t) x₀) (𝓝[Set.Ioo 0 T] 0) (𝓝 (gradient (u 0) x₀)) := by
  let Φ : ℝ × E → ℝ := Function.uncurry u
  have hline : Tendsto (fun t : ℝ ↦ (t, x₀)) (𝓝[Set.Ioo 0 T] 0) (𝓝 (0, x₀)) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hΦ_ev : ∀ᶠ q in 𝓝 (0, x₀), ContDiffAt ℝ 1 Φ q := hu0.eventually (by simp)
  have hΦ_fd : ContinuousAt (fderiv ℝ Φ) (0, x₀) := (hu0.fderiv_right (m := 0) le_rfl).continuousAt
  have hd_eq : ∀ q : ℝ × E, ContDiffAt ℝ 1 Φ q →
      deriv (fun s ↦ u s q.2) q.1 = fderiv ℝ Φ q (1, 0) := fun q hq ↦ by
    have hln : HasDerivAt (fun s : ℝ ↦ (s, q.2)) (1, 0) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact ((hq.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt q.1 hln).deriv
  have hg_eq : ∀ q : ℝ × E, ContDiffAt ℝ 1 Φ q →
      gradient (u q.1) q.2 = (InnerProductSpace.toDual ℝ E).symm
        ((fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ E)) := fun q hq ↦ by
    have hinr : HasFDerivAt (fun x : E ↦ (q.1, x)) (ContinuousLinearMap.inr ℝ ℝ E) q.2 :=
      (hasFDerivAt_const q.1 q.2).prodMk (hasFDerivAt_id q.2)
    have hslice := (hq.differentiableAt one_ne_zero).hasFDerivAt.comp q.2 hinr
    rw [gradient, show fderiv ℝ (u q.1) q.2 =
      (fderiv ℝ Φ q).comp (ContinuousLinearMap.inr ℝ ℝ E) from hslice.fderiv]
  refine ⟨(hu0.continuousAt.tendsto).comp hline, ?_, ?_⟩
  · have hlim : Tendsto (fun t ↦ fderiv ℝ Φ (t, x₀) (1, 0)) (𝓝[Set.Ioo 0 T] 0)
        (𝓝 (fderiv ℝ Φ (0, x₀) (1, 0))) :=
      (((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.continuousAt.comp
        hΦ_fd).tendsto).comp hline
    rw [hd_eq (0, x₀) hu0]
    exact hlim.congr' ((hline.eventually hΦ_ev).mono fun t ht ↦ (hd_eq (t, x₀) ht).symm)
  · let L : (ℝ × E →L[ℝ] ℝ) →L[ℝ] E :=
      ((InnerProductSpace.toDual ℝ E).symm.toLinearIsometry.toContinuousLinearMap).comp
        (ContinuousLinearMap.compL ℝ E (ℝ × E) ℝ |>.flip (ContinuousLinearMap.inr ℝ ℝ E))
    have hlim := (L.continuous.continuousAt.comp hΦ_fd).tendsto.comp hline
    rw [hg_eq (0, x₀) hu0]
    exact hlim.congr' ((hline.eventually hΦ_ev).mono fun t ht ↦ (hg_eq (t, x₀) ht).symm)

/-- Classical $C^1$ necessary condition on `(0, T) ×ˢ Ω` for `IsObstacleHJSubsolution`. -/
theorem IsObstacleHJSubsolution.classical_on_Ioo {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (h : IsObstacleHJSubsolution H g T Ω u) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 T ×ˢ Ω)) :
    ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 :=
  fun t₀ ht₀ x₀ hx₀ ↦ (isObstacleHJSubsolution_iff.mp h) t₀ x₀ u
    (hu.contDiffAt ((isOpen_Ioo.prod hΩ).mem_nhds (Set.mk_mem_prod ht₀ hx₀)))
    (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr
      ⟨Set.Ioo_subset_Ico_self ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)

/-- Classical $C^1$ necessary condition on `(0, T) ×ˢ Ω` for `IsObstacleHJSupersolution`. -/
theorem IsObstacleHJSupersolution.classical_on_Ioo {H : E → E → ℝ} {g : E → ℝ} {T : ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (h : IsObstacleHJSupersolution H g T Ω u) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 T ×ˢ Ω)) :
    ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      0 ≤ min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) :=
  fun t₀ ht₀ x₀ hx₀ ↦ (isObstacleHJSupersolution_iff.mp h) t₀ x₀ u
    (hu.contDiffAt ((isOpen_Ioo.prod hΩ).mem_nhds (Set.mk_mem_prod ht₀ hx₀)))
    (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr
      ⟨Set.Ioo_subset_Ico_self ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩)

/-- Classical $C^1$ necessary condition on `(0, T) ×ˢ Ω` for `IsObstacleHJSolution`. -/
theorem IsObstacleHJSolution.classical_on_Ioo {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (h : IsObstacleHJSolution H g T Ω u) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 T ×ˢ Ω)) :
    ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) = 0 :=
  fun t₀ ht₀ x₀ hx₀ ↦ le_antisymm
    (h.1.classical_on_Ioo hΩ hu t₀ ht₀ x₀ hx₀) (h.2.classical_on_Ioo hΩ hu t₀ ht₀ x₀ hx₀)

/-- **Classical $C^1$ equivalence on `[0, T) ×ˢ Ω` for subsolutions**. -/
theorem isObstacleHJSubsolution_iff_classical_Ico {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀)) :
    IsObstacleHJSubsolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 := by
  rw [isObstacleHJSubsolution_iff]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ h t₀ x₀ u (hu t₀ ht₀ x₀ hx₀)
      (TauCeti.PDE.touchesEvoFromAboveOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩),
    fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  have hm := TauCeti.PDE.touchesEvoFromAboveOn_iff.mp ht
  have hu_at := hu t₀ hm.1 x₀ hm.2.1
  have hd := deriv_le_of_touchesEvoFromAboveOn_Ico hu_at hφ ht
  rw [gradient_eq_of_touchesEvoFromAboveOn_Ico hΩ hu_at hφ ht]
  exact le_trans (min_le_min_right _ (by linarith)) (h t₀ hm.1 x₀ hm.2.1)

/-- **Classical $C^1$ equivalence on `[0, T) ×ˢ Ω` for supersolutions**. -/
theorem isObstacleHJSupersolution_iff_classical_Ico {H : E → E → ℝ} {g : E → ℝ} {T : ℝ}
    {Ω : Set E} {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀)) :
    IsObstacleHJSupersolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω,
      0 ≤ min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) := by
  rw [isObstacleHJSupersolution_iff]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ h t₀ x₀ u (hu t₀ ht₀ x₀ hx₀)
      (TauCeti.PDE.touchesEvoFromBelowOn_iff.mpr ⟨ht₀, hx₀, rfl, .of_forall fun _ ↦ le_rfl⟩),
    fun h t₀ x₀ φ hφ ht ↦ ?_⟩
  have hm := TauCeti.PDE.touchesEvoFromBelowOn_iff.mp ht
  have hu_at := hu t₀ hm.1 x₀ hm.2.1
  have hd := deriv_ge_of_touchesEvoFromBelowOn_Ico hu_at hφ ht
  rw [gradient_eq_of_touchesEvoFromBelowOn_Ico hΩ hu_at hφ ht]
  exact le_trans (h t₀ hm.1 x₀ hm.2.1) (min_le_min_right _ (by linarith))

/-- **Classical $C^1$ equivalence on `[0, T) ×ˢ Ω` for solutions**. -/
theorem isObstacleHJSolution_iff_classical_Ico {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀)) :
    IsObstacleHJSolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) = 0 := by
  rw [isObstacleHJSolution_iff, isObstacleHJSubsolution_iff_classical_Ico hΩ hu,
    isObstacleHJSupersolution_iff_classical_Ico hΩ hu]
  exact ⟨fun ⟨h1, h2⟩ t₀ ht₀ x₀ hx₀ ↦ le_antisymm (h1 t₀ ht₀ x₀ hx₀) (h2 t₀ ht₀ x₀ hx₀),
    fun h ↦ ⟨fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).le,
      fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).ge⟩⟩

private lemma tendsto_pde_expr_at_zero {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (x₀ : E) (hx₀ : x₀ ∈ Ω)
    (hu0 : ContDiffAt ℝ 1 (Function.uncurry u) (0, x₀))
    (hH : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ)) :
    Tendsto (fun t ↦ min (-deriv (fun s ↦ u s x₀) t - H x₀ (gradient (u t) x₀))
        (u t x₀ - g x₀))
      (𝓝[Set.Ioo 0 T] 0)
      (𝓝 (min (-deriv (fun s ↦ u s x₀) 0 - H x₀ (gradient (u 0) x₀)) (u 0 x₀ - g x₀))) := by
  obtain ⟨hu_cont, hd_tend, hg_tend⟩ := tendsto_zero_right_deriv_gradient (T := T) hu0
  have hpair : Tendsto (fun t ↦ (x₀, gradient (u t) x₀)) (𝓝[Set.Ioo 0 T] 0)
      (𝓝[Ω ×ˢ Set.univ] (x₀, gradient (u 0) x₀)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.prodMk_nhds hg_tend) (.of_forall fun _ ↦ ⟨hx₀, trivial⟩)
  have hH_tend := (hH (x₀, gradient (u 0) x₀) ⟨hx₀, trivial⟩).tendsto.comp hpair
  exact (hd_tend.neg.sub hH_tend).min (hu_cont.sub tendsto_const_nhds)

private lemma neBot_nhdsWithin_Ioo_zero {T : ℝ} (hT : 0 < T) : (𝓝[Set.Ioo 0 T] 0).NeBot := by
  rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT.ne]; exact ⟨le_rfl, hT.le⟩

/-- **Classical $C^1$ characterization on `(0, T) ×ˢ Ω` for subsolutions**. -/
theorem isObstacleHJSubsolution_iff_classical {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hH : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ)) :
    IsObstacleHJSubsolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 := by
  rw [isObstacleHJSubsolution_iff_classical_Ico hΩ hu]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ h t₀ (Set.Ioo_subset_Ico_self ht₀) x₀ hx₀, fun h t₀ ht₀ x₀ hx₀ ↦ ?_⟩
  rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
  · subst h0; have : (𝓝[Set.Ioo 0 T] 0).NeBot := neBot_nhdsWithin_Ioo_zero ht₀.2
    exact le_of_tendsto (tendsto_pde_expr_at_zero (T := T) x₀ hx₀ (hu 0 ht₀ x₀ hx₀) hH)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ h t ht x₀ hx₀)
  · exact h t₀ ⟨hpos, ht₀.2⟩ x₀ hx₀

/-- **Classical $C^1$ characterization on `(0, T) ×ˢ Ω` for supersolutions**. -/
theorem isObstacleHJSupersolution_iff_classical {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hH : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ)) :
    IsObstacleHJSupersolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      0 ≤ min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) := by
  rw [isObstacleHJSupersolution_iff_classical_Ico hΩ hu]
  refine ⟨fun h t₀ ht₀ x₀ hx₀ ↦ h t₀ (Set.Ioo_subset_Ico_self ht₀) x₀ hx₀, fun h t₀ ht₀ x₀ hx₀ ↦ ?_⟩
  rcases eq_or_lt_of_le ht₀.1 with h0 | hpos
  · subst h0; have : (𝓝[Set.Ioo 0 T] 0).NeBot := neBot_nhdsWithin_Ioo_zero ht₀.2
    exact ge_of_tendsto (tendsto_pde_expr_at_zero (T := T) x₀ hx₀ (hu 0 ht₀ x₀ hx₀) hH)
      (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ h t ht x₀ hx₀)
  · exact h t₀ ⟨hpos, ht₀.2⟩ x₀ hx₀

/-- **Classical $C^1$ characterization on `(0, T) ×ˢ Ω` for solutions**. -/
theorem isObstacleHJSolution_iff_classical {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hH : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ)) :
    IsObstacleHJSolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ - H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) = 0 := by
  rw [isObstacleHJSolution_iff, isObstacleHJSubsolution_iff_classical hΩ hu hH,
    isObstacleHJSupersolution_iff_classical hΩ hu hH]
  exact ⟨fun ⟨h1, h2⟩ t₀ ht₀ x₀ hx₀ ↦ le_antisymm (h1 t₀ ht₀ x₀ hx₀) (h2 t₀ ht₀ x₀ hx₀),
    fun h ↦ ⟨fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).le,
      fun t₀ ht₀ x₀ hx₀ ↦ (h t₀ ht₀ x₀ hx₀).ge⟩⟩

end ObstacleHJ

/-! ### Section 2: Literal Sign Predicates for the Unrepaired Equation -/

section LiteralHJB

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Literal-sign viscosity **subsolution** predicate matching the un-negated Hamiltonian sign
`-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)` on `Set.Ico 0 T ×ˢ Ω`. -/
def IsLiteralHJBSubsolution (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
    min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0

/-- Literal-sign viscosity **supersolution** predicate matching the un-negated Hamiltonian sign
`-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)` on `Set.Ico 0 T ×ˢ Ω`. -/
def IsLiteralHJBSupersolution (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : Prop :=
  ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
    TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
    0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀)

/-- Literal-sign viscosity **solution** predicate matching the un-negated Hamiltonian sign on
`Set.Ico 0 T ×ˢ Ω`. -/
def IsLiteralHJBSolution (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E) (u : ℝ → E → ℝ) : Prop :=
  IsLiteralHJBSubsolution H g T Ω u ∧ IsLiteralHJBSupersolution H g T Ω u

/-- Definitional unfolding of `IsLiteralHJBSubsolution`. -/
theorem isLiteralHJBSubsolution_def (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : IsLiteralHJBSubsolution H g T Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0) := by
  rw [IsLiteralHJBSubsolution]

/-- Definitional unfolding of `IsLiteralHJBSupersolution`. -/
theorem isLiteralHJBSupersolution_def (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : IsLiteralHJBSupersolution H g T Ω u =
      (∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀)) := by
  rw [IsLiteralHJBSupersolution]

/-- Definitional unfolding of `IsLiteralHJBSolution`. -/
theorem isLiteralHJBSolution_def (H : E → E → ℝ) (g : E → ℝ) (T : ℝ) (Ω : Set E)
    (u : ℝ → E → ℝ) : IsLiteralHJBSolution H g T Ω u =
      (IsLiteralHJBSubsolution H g T Ω u ∧ IsLiteralHJBSupersolution H g T Ω u) := by
  rw [IsLiteralHJBSolution]

@[simp, grind =]
theorem isLiteralHJBSubsolution_iff {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} : IsLiteralHJBSubsolution H g T Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 := by
  rw [isLiteralHJBSubsolution_def]

@[simp, grind =]
theorem isLiteralHJBSupersolution_iff {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} : IsLiteralHJBSupersolution H g T Ω u ↔
      ∀ t₀ x₀ (φ : ℝ → E → ℝ), ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) →
        TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Ω u φ t₀ x₀ →
        0 ≤ min (-deriv (fun t ↦ φ t x₀) t₀ + H x₀ (gradient (φ t₀) x₀)) (u t₀ x₀ - g x₀) := by
  rw [isLiteralHJBSupersolution_def]

@[simp, grind =]
theorem isLiteralHJBSolution_iff {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} : IsLiteralHJBSolution H g T Ω u ↔
      IsLiteralHJBSubsolution H g T Ω u ∧ IsLiteralHJBSupersolution H g T Ω u := by
  rw [isLiteralHJBSolution_def]

/-- Equivalence between `IsLiteralHJBSubsolution H` and `IsObstacleHJSubsolution (-H)`. -/
theorem isLiteralHJBSubsolution_iff_isObstacleHJSubsolution_neg {H : E → E → ℝ} {g : E → ℝ}
    {T : ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsLiteralHJBSubsolution H g T Ω u ↔ IsObstacleHJSubsolution (fun x p ↦ -H x p) g T Ω u := by
  simp only [isLiteralHJBSubsolution_iff, isObstacleHJSubsolution_iff, sub_neg_eq_add]

/-- Equivalence between `IsLiteralHJBSupersolution H` and `IsObstacleHJSupersolution (-H)`. -/
theorem isLiteralHJBSupersolution_iff_isObstacleHJSupersolution_neg {H : E → E → ℝ} {g : E → ℝ}
    {T : ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsLiteralHJBSupersolution H g T Ω u ↔
      IsObstacleHJSupersolution (fun x p ↦ -H x p) g T Ω u := by
  simp only [isLiteralHJBSupersolution_iff, isObstacleHJSupersolution_iff, sub_neg_eq_add]

/-- Equivalence between `IsLiteralHJBSolution H` and `IsObstacleHJSolution (-H)`. -/
theorem isLiteralHJBSolution_iff_isObstacleHJSolution_neg {H : E → E → ℝ} {g : E → ℝ}
    {T : ℝ} {Ω : Set E} {u : ℝ → E → ℝ} :
    IsLiteralHJBSolution H g T Ω u ↔ IsObstacleHJSolution (fun x p ↦ -H x p) g T Ω u := by
  simp only [isLiteralHJBSolution_iff, isObstacleHJSolution_iff,
    isLiteralHJBSubsolution_iff_isObstacleHJSubsolution_neg,
    isLiteralHJBSupersolution_iff_isObstacleHJSupersolution_neg]

/-- Classical $C^1$ necessary condition on `(0, T) ×ˢ Ω` for `IsLiteralHJBSubsolution`. -/
theorem IsLiteralHJBSubsolution.classical_on_Ioo {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (h : IsLiteralHJBSubsolution H g T Ω u) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 T ×ˢ Ω)) :
    ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 := by
  simpa only [sub_neg_eq_add] using
    (isLiteralHJBSubsolution_iff_isObstacleHJSubsolution_neg.mp h).classical_on_Ioo hΩ hu

/-- Classical $C^1$ necessary condition on `(0, T) ×ˢ Ω` for `IsLiteralHJBSupersolution`. -/
theorem IsLiteralHJBSupersolution.classical_on_Ioo {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (h : IsLiteralHJBSupersolution H g T Ω u) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 T ×ˢ Ω)) :
    ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      0 ≤ min (-deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) := by
  simpa only [sub_neg_eq_add] using
    (isLiteralHJBSupersolution_iff_isObstacleHJSupersolution_neg.mp h).classical_on_Ioo hΩ hu

/-- Classical $C^1$ necessary condition on `(0, T) ×ˢ Ω` for `IsLiteralHJBSolution`. -/
theorem IsLiteralHJBSolution.classical_on_Ioo {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (h : IsLiteralHJBSolution H g T Ω u) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Set.Ioo 0 T ×ˢ Ω)) :
    ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) = 0 := by
  simpa only [sub_neg_eq_add] using
    (isLiteralHJBSolution_iff_isObstacleHJSolution_neg.mp h).classical_on_Ioo hΩ hu

/-- Interior classical $C^1$ equivalence on `(0, T) ×ˢ Ω` for `IsLiteralHJBSubsolution`. -/
theorem isLiteralHJBSubsolution_iff_classical {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hH : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ)) :
    IsLiteralHJBSubsolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) ≤ 0 := by
  rw [isLiteralHJBSubsolution_iff_isObstacleHJSubsolution_neg]
  simpa only [sub_neg_eq_add] using
    isObstacleHJSubsolution_iff_classical (H := fun x p ↦ -H x p) hΩ hu hH.neg

/-- Interior classical $C^1$ equivalence on `(0, T) ×ˢ Ω` for `IsLiteralHJBSupersolution`. -/
theorem isLiteralHJBSupersolution_iff_classical {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hH : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ)) :
    IsLiteralHJBSupersolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      0 ≤ min (-deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) := by
  rw [isLiteralHJBSupersolution_iff_isObstacleHJSupersolution_neg]
  simpa only [sub_neg_eq_add] using
    isObstacleHJSupersolution_iff_classical (H := fun x p ↦ -H x p) hΩ hu hH.neg

/-- Interior classical $C^1$ equivalence on `(0, T) ×ˢ Ω` for `IsLiteralHJBSolution`. -/
theorem isLiteralHJBSolution_iff_classical {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {Ω : Set E}
    {u : ℝ → E → ℝ} (hΩ : IsOpen Ω)
    (hu : ∀ t₀ ∈ Set.Ico 0 T, ∀ x₀ ∈ Ω, ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀))
    (hH : ContinuousOn (fun q : E × E ↦ H q.1 q.2) (Ω ×ˢ Set.univ)) :
    IsLiteralHJBSolution H g T Ω u ↔ ∀ t₀ ∈ Set.Ioo 0 T, ∀ x₀ ∈ Ω,
      min (-deriv (fun t ↦ u t x₀) t₀ + H x₀ (gradient (u t₀) x₀)) (u t₀ x₀ - g x₀) = 0 := by
  rw [isLiteralHJBSolution_iff_isObstacleHJSolution_neg]
  simpa only [sub_neg_eq_add] using
    isObstacleHJSolution_iff_classical (H := fun x p ↦ -H x p) hΩ hu hH.neg

end LiteralHJB

/-! ### Section 3: Comparison Principle and Uniqueness -/

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private def doublingObj (T α ε σ : ℝ) (u v : ℝ → E → ℝ) (q : ℝ × ℝ × E × E) : ℝ :=
  u q.1 q.2.2.1 - v q.2.1 q.2.2.2 - (1 / (2 * α)) * ‖q.2.2.1 - q.2.2.2‖ ^ 2 -
    (1 / (2 * α)) * (q.1 - q.2.1) ^ 2 - (ε / 2) * (‖q.2.2.1‖ ^ 2 + ‖q.2.2.2‖ ^ 2) -
    σ * (T - q.1) - σ * (T - q.2.1)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma doublingObj_le_sub {T α ε σ : ℝ} {u v : ℝ → E → ℝ} (hα : 0 < α) (hε : 0 < ε)
    (hσ : 0 < σ) {t s : ℝ} (ht : t ≤ T) (hs : s ≤ T) (x y : E) :
    doublingObj T α ε σ u v (t, s, x, y) ≤ u t x - v s y := by
  have h1 : 0 ≤ (1 / (2 * α)) * ‖x - y‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / (2 * α)) * (t - s) ^ 2 := by positivity
  have h3 : 0 ≤ (ε / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by positivity
  have h4 : 0 ≤ σ * (T - t) := mul_nonneg hσ.le (sub_nonneg.mpr ht)
  have h5 : 0 ≤ σ * (T - s) := mul_nonneg hσ.le (sub_nonneg.mpr hs)
  dsimp only [doublingObj]; linarith

private lemma obstacleHJ_doubling_maximizer {T B θ σ ε α : ℝ} {u v : ℝ → E → ℝ}
    {tStar : ℝ} {xStar : E} (hB : 0 < B) (hσ : 0 < σ) (hε : 0 < ε) (hα : 0 < α)
    (htStar : tStar ∈ Set.Icc 0 T) (hθ_eq : θ = u tStar xStar - v tStar xStar)
    (huv_bd : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, u t x - v s y ≤ B)
    (hu_cont : ContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_cont : ContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hε_x : ε * ‖xStar‖ ^ 2 ≤ θ / 4) (hσT : 2 * σ * T ≤ θ / 4) :
    ∃ t₀ s₀ : ℝ, ∃ x₀ y₀ : E, t₀ ∈ Set.Icc 0 T ∧ s₀ ∈ Set.Icc 0 T ∧
      θ / 2 ≤ doublingObj T α ε σ u v (t₀, s₀, x₀, y₀) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E,
        doublingObj T α ε σ u v (t, s, x, y) ≤ doublingObj T α ε σ u v (t₀, s₀, x₀, y₀)) ∧
      ‖x₀ - y₀‖ ≤ Real.sqrt (2 * α * B) ∧ |t₀ - s₀| ≤ Real.sqrt (2 * α * B) ∧
      ε * (‖x₀‖ + ‖y₀‖) ≤ 2 * Real.sqrt (ε * B) ∧ ε * ‖y₀‖ ≤ Real.sqrt (2 * ε * B) := by
  have hΦ_star : θ / 2 ≤ doublingObj T α ε σ u v (tStar, tStar, xStar, xStar) := by
    have hσ_le : σ * (T - tStar) + σ * (T - tStar) ≤ θ / 4 := by nlinarith [htStar.1, htStar.2]
    dsimp only [doublingObj]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero]
    linarith
  set R : ℝ := ‖xStar‖ + Real.sqrt (2 * B / ε) + 1
  have hR0 : 0 ≤ R := by dsimp only [R]; positivity
  have hR_xStar : ‖xStar‖ ≤ R := by dsimp only [R]; linarith [Real.sqrt_nonneg (2 * B / ε)]
  have hR_sq : 2 * B / ε < R ^ 2 := by
    have hlt : Real.sqrt (2 * B / ε) < R := by dsimp only [R]; linarith [norm_nonneg xStar]
    have hsq := sq_lt_sq' (by linarith [hR0, Real.sqrt_nonneg (2 * B / ε)]) hlt
    rwa [Real.sq_sqrt (by positivity)] at hsq
  set K : Set (ℝ × ℝ × E × E) :=
    Set.Icc 0 T ×ˢ Set.Icc 0 T ×ˢ Metric.closedBall 0 R ×ˢ Metric.closedBall 0 R
  have hK_compact : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod
    ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R)))
  have hstar_mem : (tStar, tStar, xStar, xStar) ∈ K :=
    ⟨htStar, htStar, mem_closedBall_zero_iff.mpr hR_xStar, mem_closedBall_zero_iff.mpr hR_xStar⟩
  have hΦ_cont : ContinuousOn (doublingObj T α ε σ u v) K := by
    have hu1 : ContinuousOn (fun q : ℝ × ℝ × E × E ↦ u q.1 q.2.2.1) K :=
      hu_cont.comp (continuous_fst.prodMk continuous_snd.snd.fst).continuousOn
        fun _ hq ↦ ⟨hq.1, trivial⟩
    have hv1 : ContinuousOn (fun q : ℝ × ℝ × E × E ↦ v q.2.1 q.2.2.2) K :=
      hv_cont.comp (continuous_snd.fst.prodMk continuous_snd.snd.snd).continuousOn
        fun _ hq ↦ ⟨hq.2.1, trivial⟩
    have hpen : Continuous (fun q : ℝ × ℝ × E × E ↦
        (1 / (2 * α)) * ‖q.2.2.1 - q.2.2.2‖ ^ 2 + (1 / (2 * α)) * (q.1 - q.2.1) ^ 2 +
          (ε / 2) * (‖q.2.2.1‖ ^ 2 + ‖q.2.2.2‖ ^ 2) + σ * (T - q.1) + σ * (T - q.2.1)) := by
      fun_prop
    have heq : doublingObj T α ε σ u v = fun q ↦ (u q.1 q.2.2.1 - v q.2.1 q.2.2.2) -
        ((1 / (2 * α)) * ‖q.2.2.1 - q.2.2.2‖ ^ 2 + (1 / (2 * α)) * (q.1 - q.2.1) ^ 2 +
          (ε / 2) * (‖q.2.2.1‖ ^ 2 + ‖q.2.2.2‖ ^ 2) + σ * (T - q.1) + σ * (T - q.2.1)) := by
      ext q; dsimp only [doublingObj]; ring
    rw [heq]; exact (hu1.sub hv1).sub hpen.continuousOn
  obtain ⟨⟨t₀, s₀, x₀, y₀⟩, hq₀_K, hq₀_max⟩ := hK_compact.exists_isMaxOn ⟨_, hstar_mem⟩ hΦ_cont
  have hΦ_ge : θ / 2 ≤ doublingObj T α ε σ u v (t₀, s₀, x₀, y₀) := hΦ_star.trans (hq₀_max hstar_mem)
  have hθ0 : 0 ≤ θ := by have := hε_x.trans' (mul_nonneg hε.le (sq_nonneg ‖xStar‖)); linarith
  have h_glob : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E,
      doublingObj T α ε σ u v (t, s, x, y) ≤ doublingObj T α ε σ u v (t₀, s₀, x₀, y₀) := by
    intro t ht s hs x y
    by_cases hxy : x ∈ Metric.closedBall (0 : E) R ∧ y ∈ Metric.closedBall (0 : E) R
    · exact hq₀_max ⟨ht, hs, hxy.1, hxy.2⟩
    · have hlt : 2 * B / ε < ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
        rw [not_and_or, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_le, not_le] at hxy
        rcases hxy with hxR | hyR
        · linarith [sq_lt_sq' (by linarith) hxR, sq_nonneg ‖y‖]
        · linarith [sq_lt_sq' (by linarith) hyR, sq_nonneg ‖x‖]
      have hε_gt : B < (ε / 2) * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
        have hmul := mul_lt_mul_of_pos_left hlt (half_pos hε)
        rwa [show (ε / 2) * (2 * B / ε) = B by field_simp [hε.ne']] at hmul
      have h1 : 0 ≤ (1 / (2 * α)) * ‖x - y‖ ^ 2 := by positivity
      have h2 : 0 ≤ (1 / (2 * α)) * (t - s) ^ 2 := by positivity
      have h3 : 0 ≤ σ * (T - t) := mul_nonneg hσ.le (sub_nonneg.mpr ht.2)
      have h4 : 0 ≤ σ * (T - s) := mul_nonneg hσ.le (sub_nonneg.mpr hs.2)
      have hΦ_neg : doublingObj T α ε σ u v (t, s, x, y) < 0 := by
        dsimp only [doublingObj]; linarith [huv_bd t ht s hs x y]
      linarith
  have hpen_le : (1 / (2 * α)) * ‖x₀ - y₀‖ ^ 2 + (1 / (2 * α)) * (t₀ - s₀) ^ 2 +
      (ε / 2) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤ B := by
    have h1 : 0 ≤ σ * (T - t₀) := mul_nonneg hσ.le (sub_nonneg.mpr hq₀_K.1.2)
    have h2 : 0 ≤ σ * (T - s₀) := mul_nonneg hσ.le (sub_nonneg.mpr hq₀_K.2.1.2)
    have hbd := huv_bd t₀ hq₀_K.1 s₀ hq₀_K.2.1 x₀ y₀
    dsimp only [doublingObj] at hΦ_ge; linarith
  have h1_nn : 0 ≤ (1 / (2 * α)) * ‖x₀ - y₀‖ ^ 2 := by positivity
  have h2_nn : 0 ≤ (1 / (2 * α)) * (t₀ - s₀) ^ 2 := by positivity
  have h3_nn : 0 ≤ (ε / 2) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) := by positivity
  have hdx_sq : ‖x₀ - y₀‖ ^ 2 ≤ 2 * α * B := by
    have hm := mul_le_mul_of_nonneg_left (show (1 / (2 * α)) * ‖x₀ - y₀‖ ^ 2 ≤ B by linarith)
      (by positivity : 0 ≤ 2 * α)
    rwa [show 2 * α * (1 / (2 * α) * ‖x₀ - y₀‖ ^ 2) = ‖x₀ - y₀‖ ^ 2 by field_simp [hα.ne']] at hm
  have hdt_sq : (t₀ - s₀) ^ 2 ≤ 2 * α * B := by
    have hm := mul_le_mul_of_nonneg_left (show (1 / (2 * α)) * (t₀ - s₀) ^ 2 ≤ B by linarith)
      (by positivity : 0 ≤ 2 * α)
    rwa [show 2 * α * (1 / (2 * α) * (t₀ - s₀) ^ 2) = (t₀ - s₀) ^ 2 by field_simp [hα.ne']] at hm
  have hxy_sq : ε * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) ≤ 2 * B := by linarith
  have hsum : ε * (‖x₀‖ + ‖y₀‖) ≤ 2 * Real.sqrt (ε * B) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    calc (ε * (‖x₀‖ + ‖y₀‖)) ^ 2 ≤ ε ^ 2 * (2 * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) := by
          rw [mul_pow]; exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖x₀‖ - ‖y₀‖)])
            (sq_nonneg ε)
      _ = 2 * ε * (ε * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2)) := by ring
      _ ≤ 2 * ε * (2 * B) := mul_le_mul_of_nonneg_left hxy_sq (by positivity)
      _ = (2 * Real.sqrt (ε * B)) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hy_bd : ε * ‖y₀‖ ≤ Real.sqrt (2 * ε * B) := Real.le_sqrt_of_sq_le <| by
    have h1 : ε * ‖y₀‖ ^ 2 ≤ 2 * B := by nlinarith [sq_nonneg ‖x₀‖]
    calc (ε * ‖y₀‖) ^ 2 = ε * (ε * ‖y₀‖ ^ 2) := by ring
      _ ≤ ε * (2 * B) := mul_le_mul_of_nonneg_left h1 hε.le
      _ = 2 * ε * B := by ring
  exact ⟨t₀, s₀, x₀, y₀, hq₀_K.1, hq₀_K.2.1, hΦ_ge, h_glob, Real.le_sqrt_of_sq_le hdx_sq,
    Real.le_sqrt_of_sq_le (by simpa only [sq_abs] using hdt_sq), hsum, hy_bd⟩

private lemma gradient_quad_pair {α ε : ℝ} (hα : 0 < α) (z₀ x : E) :
    gradient (fun y : E ↦ (1 / (2 * α)) * ‖y - z₀‖ ^ 2 + (ε / 2) * ‖y‖ ^ 2) x =
      (1 / α) • (x - z₀) + ε • x := by
  have h1 : HasGradientAt (fun y : E ↦ (1 / (2 * α)) * ‖y - z₀‖ ^ 2) ((1 / α) • (x - z₀)) x := by
    have hfd := (TauCeti.hasGradientAt_norm_sq_sub z₀ x).hasFDerivAt.const_mul (1 / (2 * α))
    rw [hasGradientAt_iff_hasFDerivAt]
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    field_simp [hα.ne']
  have h2 : HasGradientAt (fun y : E ↦ (ε / 2) * ‖y‖ ^ 2) (ε • x) x := by
    simpa [sub_zero, add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add ε 0 x
  change gradient ((fun y : E ↦ (1 / (2 * α)) * ‖y - z₀‖ ^ 2) +
    fun y : E ↦ (ε / 2) * ‖y‖ ^ 2) x = _
  rw [TauCeti.gradient_add h1.hasFDerivAt.differentiableAt h2.hasFDerivAt.differentiableAt,
    h1.gradient, h2.gradient]

private lemma obstacleHJ_touch_sub {H : E → E → ℝ} {g : E → ℝ} {T α ε σ t₀ s₀ : ℝ}
    {x₀ y₀ : E} {u v : ℝ → E → ℝ} (hα : 0 < α)
    (hu_sub : IsObstacleHJSubsolution H g T Set.univ u)
    (ht₀ : t₀ ∈ Set.Ico 0 T) (hs₀ : s₀ ∈ Set.Icc 0 T)
    (h_glob : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E,
      doublingObj T α ε σ u v (t, s, x, y) ≤ doublingObj T α ε σ u v (t₀, s₀, x₀, y₀)) :
    -((t₀ - s₀) / α - σ) - H x₀ ((1 / α) • (x₀ - y₀) + ε • x₀) ≤ 0 ∨ u t₀ x₀ - g x₀ ≤ 0 := by
  let c : ℝ := doublingObj T α ε σ u v (t₀, s₀, x₀, y₀) + v s₀ y₀ + σ * (T - s₀)
  let φ : ℝ → E → ℝ := fun t x ↦ c + (1 / (2 * α)) * ‖x - y₀‖ ^ 2 +
    (1 / (2 * α)) * (t - s₀) ^ 2 + (ε / 2) * (‖x‖ ^ 2 + ‖y₀‖ ^ 2) + σ * (T - t)
  have hcd : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀) := by
    have hcont : ContDiff ℝ ⊤ (fun q : ℝ × E ↦ c + (1 / (2 * α)) * ‖q.2 - y₀‖ ^ 2 +
        (1 / (2 * α)) * (q.1 - s₀) ^ 2 + (ε / 2) * (‖q.2‖ ^ 2 + ‖y₀‖ ^ 2) + σ * (T - q.1)) :=
      ((((contDiff_const.add
          (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_snd.sub contDiff_const)))).add
          (contDiff_const.mul ((contDiff_fst.sub contDiff_const).pow 2))).add
          (contDiff_const.mul ((contDiff_norm_sq ℝ).comp contDiff_snd |>.add contDiff_const))).add
          (contDiff_const.mul (contDiff_const.sub contDiff_fst)))
    exact hcont.contDiffAt.of_le (by simp)
  have hd : deriv (fun t ↦ φ t x₀) t₀ = (t₀ - s₀) / α - σ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (t - s₀) ^ 2) (2 * (t₀ - s₀)) t₀ := by
      have hp : HasDerivAt (fun t : ℝ ↦ (t - s₀) ^ 2) ((2 : ℕ) * (t₀ - s₀) ^ (2 - 1) * 1) t₀ :=
        ((hasDerivAt_id t₀).sub_const s₀).fun_pow 2
      convert hp using 1; ring
    have h2 : HasDerivAt (fun t : ℝ ↦ σ * (T - t)) (-σ) t₀ := by
      simpa using ((hasDerivAt_const t₀ T).fun_sub (hasDerivAt_id t₀)).const_mul σ
    have h3 : HasDerivAt (fun t ↦ φ t x₀) (0 + (1 / (2 * α)) * (2 * (t₀ - s₀)) + (-σ)) t₀ :=
      (((hasDerivAt_const t₀ (c + (1 / (2 * α)) * ‖x₀ - y₀‖ ^ 2)).fun_add
        (h1.const_mul (1 / (2 * α)))).add_const ((ε / 2) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2))).fun_add h2
    rw [h3.deriv]; field_simp [hα.ne']; ring
  have hg : gradient (φ t₀) x₀ = (1 / α) • (x₀ - y₀) + ε • x₀ := by
    have heq : φ t₀ = fun x : E ↦ ((1 / (2 * α)) * ‖x - y₀‖ ^ 2 + (ε / 2) * ‖x‖ ^ 2) +
        (c + (1 / (2 * α)) * (t₀ - s₀) ^ 2 + (ε / 2) * ‖y₀‖ ^ 2 + σ * (T - t₀)) := by
      ext x; dsimp only [φ]; ring
    rw [heq]; simp only [gradient, fderiv_add_const]; exact gradient_quad_pair hα y₀ x₀
  have htouch : TauCeti.PDE.TouchesEvoFromAboveOn (Set.Ico 0 T) Set.univ u φ t₀ x₀ := by
    rw [TauCeti.PDE.touchesEvoFromAboveOn_iff]
    refine ⟨ht₀, trivial, by dsimp only [φ, c, doublingObj]; ring, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hle := h_glob q.1 (Set.Ico_subset_Icc_self hq.1) s₀ hs₀ q.2 y₀
    dsimp only [φ, c, doublingObj] at hle ⊢; linarith
  have hineq := (isObstacleHJSubsolution_iff.mp hu_sub) t₀ x₀ φ hcd htouch
  rw [hd, hg] at hineq; exact min_le_iff.mp hineq

private lemma obstacleHJ_touch_sup {H : E → E → ℝ} {g : E → ℝ} {T α ε σ t₀ s₀ : ℝ}
    {x₀ y₀ : E} {u v : ℝ → E → ℝ} (hα : 0 < α)
    (hv_sup : IsObstacleHJSupersolution H g T Set.univ v)
    (ht₀ : t₀ ∈ Set.Icc 0 T) (hs₀ : s₀ ∈ Set.Ico 0 T)
    (h_glob : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E,
      doublingObj T α ε σ u v (t, s, x, y) ≤ doublingObj T α ε σ u v (t₀, s₀, x₀, y₀)) :
    0 ≤ -((t₀ - s₀) / α + σ) - H y₀ ((1 / α) • (x₀ - y₀) - ε • y₀) ∧ 0 ≤ v s₀ y₀ - g y₀ := by
  let c : ℝ := -(doublingObj T α ε σ u v (t₀, s₀, x₀, y₀)) + u t₀ x₀ - σ * (T - t₀)
  let φ : ℝ → E → ℝ := fun s y ↦ c - (1 / (2 * α)) * ‖x₀ - y‖ ^ 2 -
    (1 / (2 * α)) * (t₀ - s) ^ 2 - (ε / 2) * (‖x₀‖ ^ 2 + ‖y‖ ^ 2) - σ * (T - s)
  have hcd : ContDiffAt ℝ 1 (Function.uncurry φ) (s₀, y₀) := by
    have hcont : ContDiff ℝ ⊤ (fun q : ℝ × E ↦ c - (1 / (2 * α)) * ‖x₀ - q.2‖ ^ 2 -
        (1 / (2 * α)) * (t₀ - q.1) ^ 2 - (ε / 2) * (‖x₀‖ ^ 2 + ‖q.2‖ ^ 2) - σ * (T - q.1)) :=
      ((((contDiff_const.sub
          (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_snd)))).sub
          (contDiff_const.mul ((contDiff_const.sub contDiff_fst).pow 2))).sub
          (contDiff_const.mul (contDiff_const.add ((contDiff_norm_sq ℝ).comp contDiff_snd)))).sub
          (contDiff_const.mul (contDiff_const.sub contDiff_fst)))
    exact hcont.contDiffAt.of_le (by simp)
  have hd : deriv (fun s ↦ φ s y₀) s₀ = (t₀ - s₀) / α + σ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (t₀ - s) ^ 2) (-(2 * (t₀ - s₀))) s₀ := by
      have hp : HasDerivAt (fun s : ℝ ↦ (t₀ - s) ^ 2)
          ((2 : ℕ) * (t₀ - s₀) ^ (2 - 1) * (0 - 1)) s₀ :=
        ((hasDerivAt_const s₀ t₀).fun_sub (hasDerivAt_id s₀)).fun_pow 2
      simpa [show ((2 : ℕ) : ℝ) * (t₀ - s₀) ^ (2 - 1) * (0 - 1) = -(2 * (t₀ - s₀)) by ring]
        using hp
    have h2 : HasDerivAt (fun s : ℝ ↦ σ * (T - s)) (-σ) s₀ := by
      simpa using ((hasDerivAt_const s₀ T).fun_sub (hasDerivAt_id s₀)).const_mul σ
    have h3 : HasDerivAt (fun s ↦ φ s y₀) (0 - (1 / (2 * α)) * -(2 * (t₀ - s₀)) - (-σ)) s₀ :=
      (((hasDerivAt_const s₀ (c - (1 / (2 * α)) * ‖x₀ - y₀‖ ^ 2)).fun_sub
        (h1.const_mul (1 / (2 * α)))).sub_const ((ε / 2) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2))).fun_sub h2
    rw [h3.deriv]; field_simp [hα.ne']; ring
  have hg : gradient (φ s₀) y₀ = (1 / α) • (x₀ - y₀) - ε • y₀ := by
    have heq : φ s₀ = fun y : E ↦ -((1 / (2 * α)) * ‖y - x₀‖ ^ 2 + (ε / 2) * ‖y‖ ^ 2) +
        (c - (1 / (2 * α)) * (t₀ - s₀) ^ 2 - (ε / 2) * ‖x₀‖ ^ 2 - σ * (T - s₀)) := by
      ext y; dsimp only [φ]; rw [norm_sub_rev x₀ y]; ring
    rw [heq]; simp only [gradient, fderiv_add_const]
    change gradient (-(fun y : E ↦ (1 / (2 * α)) * ‖y - x₀‖ ^ 2 + (ε / 2) * ‖y‖ ^ 2)) y₀ = _
    rw [TauCeti.gradient_neg, gradient_quad_pair hα x₀ y₀, neg_add, ← smul_neg, neg_sub]
    abel
  have htouch : TauCeti.PDE.TouchesEvoFromBelowOn (Set.Ico 0 T) Set.univ v φ s₀ y₀ := by
    rw [TauCeti.PDE.touchesEvoFromBelowOn_iff]
    refine ⟨hs₀, trivial, by dsimp only [φ, c, doublingObj]; ring, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hle := h_glob t₀ ht₀ q.1 (Set.Ico_subset_Icc_self hq.1) x₀ q.2
    dsimp only [φ, c, doublingObj] at hle ⊢; linarith
  have hineq := (isObstacleHJSupersolution_iff.mp hv_sup) s₀ y₀ φ hcd htouch
  rw [hd, hg] at hineq; exact le_min_iff.mp hineq

omit [FiniteDimensional ℝ E] in
private lemma obstacleHJ_lip_contradiction {H : E → E → ℝ} {T B σ ε α η M L : ℝ}
    {u v : ℝ → E → ℝ} {t₀ s₀ : ℝ} {x₀ y₀ : E}
    (hB : 0 < B) (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα : 0 < α) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hHp : ∀ x p q, |H x p - H x q| ≤ M * ‖p - q‖)
    (hHx : ∀ x y p, |H x p - H y p| ≤ L * ‖x - y‖ * (1 + ‖p‖))
    (h_glob_s : doublingObj T α ε σ u v (s₀, s₀, y₀, y₀) ≤
      doublingObj T α ε σ u v (t₀, s₀, x₀, y₀))
    (hdx : ‖x₀ - y₀‖ ≤ Real.sqrt (2 * α * B)) (hdt : |t₀ - s₀| ≤ Real.sqrt (2 * α * B))
    (hsum : ε * (‖x₀‖ + ‖y₀‖) ≤ 2 * Real.sqrt (ε * B)) (hy_bd : ε * ‖y₀‖ ≤ Real.sqrt (2 * ε * B))
    (hε_M : 2 * M * Real.sqrt (ε * B) ≤ σ / 2) (hu_close : |u t₀ x₀ - u s₀ y₀| < η)
    (hη_bd : 2 * L * η < σ / 2)
    (hC₁_lt : (L * Real.sqrt (2 * B) + 2 * L * B + 2 * L * B * Real.sqrt 2 +
      2 * L * σ * Real.sqrt (2 * B)) * Real.sqrt α < σ / 2)
    (hpde_sub : -((t₀ - s₀) / α - σ) - H x₀ ((1 / α) • (x₀ - y₀) + ε • x₀) ≤ 0)
    (hpde_sup : 0 ≤ -((t₀ - s₀) / α + σ) - H y₀ ((1 / α) • (x₀ - y₀) - ε • y₀)) : False := by
  set p : E := (1 / α) • (x₀ - y₀) + ε • x₀
  set q : E := (1 / α) • (x₀ - y₀) - ε • y₀
  have h2σ : 2 * σ ≤ H x₀ p - H y₀ q := by linarith only [hpde_sub, hpde_sup]
  have hpq : ‖p - q‖ ≤ 2 * Real.sqrt (ε * B) := by
    have heq : p - q = ε • (x₀ + y₀) := by dsimp only [p, q]; rw [smul_add]; abel
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hε]
    exact (mul_le_mul_of_nonneg_left (norm_add_le x₀ y₀) hε.le).trans hsum
  have hq_norm : ‖q‖ ≤ (1 / α) * ‖x₀ - y₀‖ + ε * ‖y₀‖ := by
    calc ‖q‖ ≤ ‖(1 / α) • (x₀ - y₀)‖ + ‖ε • y₀‖ := norm_sub_le _ _
      _ = (1 / α) * ‖x₀ - y₀‖ + ε * ‖y₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_pos (one_div_pos.mpr hα), abs_of_pos hε]
  have href : (1 / (2 * α)) * ‖x₀ - y₀‖ ^ 2 ≤
      (u t₀ x₀ - u s₀ y₀) + (ε / 2) * (‖y₀‖ ^ 2 - ‖x₀‖ ^ 2) + σ * (t₀ - s₀) := by
    dsimp only [doublingObj] at h_glob_s
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, sub_zero] at h_glob_s
    have hlin : σ * (T - s₀) - σ * (T - t₀) = σ * (t₀ - s₀) := by ring
    have hε_eq : (ε / 2) * (‖y₀‖ ^ 2 + ‖y₀‖ ^ 2) - (ε / 2) * (‖x₀‖ ^ 2 + ‖y₀‖ ^ 2) =
        (ε / 2) * (‖y₀‖ ^ 2 - ‖x₀‖ ^ 2) := by ring
    have h0 : 0 ≤ (1 / (2 * α)) * (t₀ - s₀) ^ 2 := by positivity
    linarith only [h_glob_s, hlin, hε_eq, h0]
  have hsq_diff : (ε / 2) * (‖y₀‖ ^ 2 - ‖x₀‖ ^ 2) ≤ B * Real.sqrt (2 * α) := by
    have h2 : 0 ≤ ε * (‖x₀‖ + ‖y₀‖) := by positivity
    have hε_rt : Real.sqrt (ε * B) ≤ Real.sqrt B := Real.sqrt_le_sqrt (by nlinarith)
    have hmul := mul_le_mul (norm_sub_norm_le y₀ x₀) hsum h2 (norm_nonneg _)
    calc (ε / 2) * (‖y₀‖ ^ 2 - ‖x₀‖ ^ 2)
        = (1 / 2 : ℝ) * ((‖y₀‖ - ‖x₀‖) * (ε * (‖x₀‖ + ‖y₀‖))) := by ring
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt (2 * α * B) * (2 * Real.sqrt (ε * B))) := by
          gcongr; exact (norm_sub_norm_le y₀ x₀).trans (by rw [norm_sub_rev]; exact hdx)
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt (2 * α * B) * (2 * Real.sqrt B)) := by gcongr
      _ = (Real.sqrt (2 * α) * Real.sqrt B) * Real.sqrt B := by
          rw [Real.sqrt_mul (by positivity : 0 ≤ 2 * α)]; ring
      _ = B * Real.sqrt (2 * α) := by rw [mul_assoc, Real.mul_self_sqrt hB.le, mul_comm]
  have hdx_split : ‖x₀ - y₀‖ ≤ Real.sqrt (2 * B) * Real.sqrt α := by
    simpa [show 2 * α * B = (2 * B) * α by ring,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * B)] using hdx
  have hdt_split : t₀ - s₀ ≤ Real.sqrt (2 * B) * Real.sqrt α :=
    (le_abs_self _).trans <| hdt.trans_eq <| by
      rw [show 2 * α * B = (2 * B) * α by ring, Real.sqrt_mul (by positivity)]
  have href2 : (L / α) * ‖x₀ - y₀‖ ^ 2 ≤ 2 * L * η + 2 * L * B * Real.sqrt 2 * Real.sqrt α +
      2 * L * σ * Real.sqrt (2 * B) * Real.sqrt α := by
    have hsqrt2 : Real.sqrt (2 * α) = Real.sqrt 2 * Real.sqrt α :=
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2) α
    calc (L / α) * ‖x₀ - y₀‖ ^ 2
        = 2 * L * ((1 / (2 * α)) * ‖x₀ - y₀‖ ^ 2) := by field_simp [hα.ne']
      _ ≤ 2 * L * (η + B * Real.sqrt (2 * α) + σ * (Real.sqrt (2 * B) * Real.sqrt α)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith only [href, (abs_lt.mp hu_close).2, hsq_diff,
            mul_le_mul_of_nonneg_left hdt_split hσ.le]
      _ = 2 * L * η + 2 * L * B * Real.sqrt 2 * Real.sqrt α +
            2 * L * σ * Real.sqrt (2 * B) * Real.sqrt α := by rw [hsqrt2]; ring
  have hterm1 : M * ‖p - q‖ ≤ σ / 2 :=
    (mul_le_mul_of_nonneg_left hpq hM).trans (by linarith only [hε_M])
  have hterm2 : L * ‖x₀ - y₀‖ ≤ L * Real.sqrt (2 * B) * Real.sqrt α :=
    (mul_le_mul_of_nonneg_left hdx_split hL).trans_eq (by ring)
  have hterm3 : L * ‖x₀ - y₀‖ * (ε * ‖y₀‖) ≤ 2 * L * B * Real.sqrt α := by
    have h2 : ε * ‖y₀‖ ≤ Real.sqrt (2 * B) := hy_bd.trans (Real.sqrt_le_sqrt (by nlinarith))
    calc L * ‖x₀ - y₀‖ * (ε * ‖y₀‖)
        ≤ L * (Real.sqrt (2 * B) * Real.sqrt α) * Real.sqrt (2 * B) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hdx_split hL) h2 (by positivity) (by positivity)
      _ = L * (Real.sqrt (2 * B) * Real.sqrt (2 * B)) * Real.sqrt α := by ring
      _ = 2 * L * B * Real.sqrt α := by rw [Real.mul_self_sqrt (by positivity)]; ring
  have hH_est : H x₀ p - H y₀ q ≤ M * ‖p - q‖ + L * ‖x₀ - y₀‖ +
      L * ‖x₀ - y₀‖ * (ε * ‖y₀‖) + (L / α) * ‖x₀ - y₀‖ ^ 2 := by
    have hp_est := (le_abs_self _).trans (hHp x₀ p q)
    have hq_est := (le_abs_self _).trans (hHx x₀ y₀ q)
    have hmul : L * ‖x₀ - y₀‖ * (1 + ‖q‖) ≤
        L * ‖x₀ - y₀‖ + L * ‖x₀ - y₀‖ * (ε * ‖y₀‖) + (L / α) * ‖x₀ - y₀‖ ^ 2 := by
      have hle := mul_le_mul_of_nonneg_left (add_le_add_right hq_norm 1)
        (by positivity : 0 ≤ L * ‖x₀ - y₀‖)
      nlinarith [show L * ‖x₀ - y₀‖ * (1 + ((1 / α) * ‖x₀ - y₀‖ + ε * ‖y₀‖)) =
        L * ‖x₀ - y₀‖ + L * ‖x₀ - y₀‖ * (ε * ‖y₀‖) + (L / α) * ‖x₀ - y₀‖ ^ 2 by
          field_simp [hα.ne']; ring]
    linarith only [hp_est, hq_est, hmul]
  have hC₁_eq : (L * Real.sqrt (2 * B) + 2 * L * B + 2 * L * B * Real.sqrt 2 +
      2 * L * σ * Real.sqrt (2 * B)) * Real.sqrt α =
      L * Real.sqrt (2 * B) * Real.sqrt α + 2 * L * B * Real.sqrt α +
      2 * L * B * Real.sqrt 2 * Real.sqrt α + 2 * L * σ * Real.sqrt (2 * B) * Real.sqrt α := by
    ring
  linarith only [hσ, h2σ, hH_est, hterm1, hterm2, hterm3, href2, hη_bd, hC₁_lt, hC₁_eq]

private lemma obstacleHJ_comparison_core
    {H : E → E → ℝ} {g : E → ℝ} {T B θ σ ε η δ_u δ_v δ_g δ α M L : ℝ}
    {u v : ℝ → E → ℝ} {tStar : ℝ} {xStar : E}
    (hT : 0 < T) (hB : 0 < B) (hθ : 0 < θ) (hσ : 0 < σ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hα : 0 < α) (hM : 0 ≤ M) (hL : 0 ≤ L) (htStar : tStar ∈ Set.Icc 0 T)
    (hθ_eq : θ = u tStar xStar - v tStar xStar)
    (huv_bd : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, u t x - v s y ≤ B)
    (hε_x : ε * ‖xStar‖ ^ 2 ≤ θ / 4) (hσT : 2 * σ * T ≤ θ / 4)
    (hε_M : 2 * M * Real.sqrt (ε * B) ≤ σ / 2)
    (hη_le : η ≤ θ / 4) (hLη : 2 * L * η < σ / 2)
    (hδ_min : δ ≤ δ_u ∧ δ ≤ δ_v ∧ δ ≤ δ_g) (hrad_lt : Real.sqrt (2 * α * B) < δ)
    (hC₁_lt : (L * Real.sqrt (2 * B) + 2 * L * B + 2 * L * B * Real.sqrt 2 +
      2 * L * σ * Real.sqrt (2 * B)) * Real.sqrt α < σ / 2)
    (hHp : ∀ x p q, |H x p - H x q| ≤ M * ‖p - q‖)
    (hHx : ∀ x y p, |H x p - H y p| ≤ L * ‖x - y‖ * (1 + ‖p‖))
    (hu_uc : UniformContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_unif : ∀ a ∈ Set.Icc 0 T ×ˢ (Set.univ : Set E),
      ∀ b ∈ Set.Icc 0 T ×ˢ (Set.univ : Set E),
        dist a b < δ_u → dist (Function.uncurry u a) (Function.uncurry u b) < η)
    (hv_unif : ∀ a ∈ Set.Icc 0 T ×ˢ (Set.univ : Set E),
      ∀ b ∈ Set.Icc 0 T ×ˢ (Set.univ : Set E),
        dist a b < δ_v → dist (Function.uncurry v a) (Function.uncurry v b) < θ / 4)
    (hg_unif : ∀ a b : E, dist a b < δ_g → dist (g a) (g b) < θ / 4)
    (hu_sub : IsObstacleHJSubsolution H g T Set.univ u)
    (hv_sup : IsObstacleHJSupersolution H g T Set.univ v)
    (hterm : ∀ x : E, u T x ≤ v T x) : False := by
  obtain ⟨t₀, s₀, x₀, y₀, ht₀, hs₀, hΦ_ge, h_glob, hdx, hdt, hsum, hy_bd⟩ :=
    obstacleHJ_doubling_maximizer hB hσ hε hα htStar hθ_eq huv_bd
      hu_uc.continuousOn hv_uc.continuousOn hε_x hσT
  have hdx_lt : dist x₀ y₀ < δ := lt_of_le_of_lt (by simpa [dist_eq_norm] using hdx) hrad_lt
  have hdt_lt : dist t₀ s₀ < δ := lt_of_le_of_lt (by simpa [Real.dist_eq] using hdt) hrad_lt
  have hΦ_le : doublingObj T α ε σ u v (t₀, s₀, x₀, y₀) ≤ u t₀ x₀ - v s₀ y₀ :=
    doublingObj_le_sub hα hε hσ ht₀.2 hs₀.2 x₀ y₀
  have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀.2 fun htT ↦ by
    have hdist : dist (T, x₀) (s₀, y₀) < δ_v := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨htT ▸ hdt_lt.trans_le hδ_min.2.1, hdx_lt.trans_le hδ_min.2.1⟩
    have hv_diff := hv_unif (T, x₀) ⟨⟨hT.le, le_rfl⟩, trivial⟩ (s₀, y₀) ⟨hs₀, trivial⟩ hdist
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, abs_lt] at hv_diff
    rw [htT] at hΦ_ge hΦ_le; linarith only [hθ, hΦ_ge, hΦ_le, hterm x₀, hv_diff.2]
  have hs₀_lt : s₀ < T := lt_of_le_of_ne hs₀.2 fun hsT ↦ by
    have hdist : dist (t₀, x₀) (T, y₀) < δ_u := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hsT ▸ hdt_lt.trans_le hδ_min.1, hdx_lt.trans_le hδ_min.1⟩
    have hu_diff := hu_unif (t₀, x₀) ⟨ht₀, trivial⟩ (T, y₀) ⟨⟨hT.le, le_rfl⟩, trivial⟩ hdist
    rw [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq, abs_lt] at hu_diff
    rw [hsT] at hΦ_ge hΦ_le; linarith only [hθ, hΦ_ge, hΦ_le, hterm y₀, hu_diff.2, hη_le]
  rcases obstacleHJ_touch_sub hα hu_sub ⟨ht₀.1, ht₀_lt⟩ hs₀ h_glob with hpde_sub | hobs_sub
  · obtain ⟨hsup_pde, _⟩ := obstacleHJ_touch_sup hα hv_sup ht₀ ⟨hs₀.1, hs₀_lt⟩ h_glob
    have hu_close : |u t₀ x₀ - u s₀ y₀| < η := by
      have hdist : dist (t₀, x₀) (s₀, y₀) < δ_u := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hdt_lt.trans_le hδ_min.1, hdx_lt.trans_le hδ_min.1⟩
      have hd := hu_unif (t₀, x₀) ⟨ht₀, trivial⟩ (s₀, y₀) ⟨hs₀, trivial⟩ hdist
      rwa [Function.uncurry_apply_pair, Function.uncurry_apply_pair, Real.dist_eq] at hd
    exact obstacleHJ_lip_contradiction hB hσ hε hε1 hα hM hL hHp hHx
      (h_glob s₀ hs₀ s₀ hs₀ y₀ y₀) hdx hdt hsum hy_bd hε_M hu_close hLη hC₁_lt hpde_sub hsup_pde
  · obtain ⟨_, hsup_obs⟩ := obstacleHJ_touch_sup hα hv_sup ht₀ ⟨hs₀.1, hs₀_lt⟩ h_glob
    have hg_diff := hg_unif x₀ y₀ (hdx_lt.trans_le hδ_min.2.2)
    rw [Real.dist_eq, abs_lt] at hg_diff
    linarith only [hθ, hΦ_ge, hΦ_le, hobs_sub, hsup_obs, hg_diff.2]

/-- **Comparison principle for backward obstacle Hamilton–Jacobi viscosity solutions**: if `u` is a
bounded uniformly continuous viscosity subsolution and `v` is a bounded uniformly continuous
viscosity supersolution on `[0, T) ×ˢ Set.univ`, `g` is uniformly continuous, `H` satisfies the
standard Lipschitz-in-`p` and linear-in-`p` spatial Lipschitz bounds, and `u T x ≤ v T x` for all
`x : E`, then `u t x ≤ v t x` for all `t ∈ Set.Icc 0 T` and `x : E`. -/
theorem obstacleHJ_comparison
    {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {u v : ℝ → E → ℝ}
    (hT : 0 < T) (hg_uc : UniformContinuous g)
    (hH_lip_p : ∃ M ≥ 0, ∀ x p q, |H x p - H x q| ≤ M * ‖p - q‖)
    (hH_lip_x : ∃ L ≥ 0, ∀ x y p, |H x p - H y p| ≤ L * ‖x - y‖ * (1 + ‖p‖))
    (hu_bdd : ∃ B_u, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ B_u)
    (hu_uc : UniformContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sub : IsObstacleHJSubsolution H g T Set.univ u)
    (hv_bdd : ∃ B_v, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ B_v)
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sup : IsObstacleHJSupersolution H g T Set.univ v)
    (hterm : ∀ x : E, u T x ≤ v T x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : E, u t x ≤ v t x := by
  by_contra hnot; push Not at hnot
  rcases hnot with ⟨tStar, htStar, xStar, hlt_star⟩
  obtain ⟨M, hM, hHp⟩ := hH_lip_p; obtain ⟨L, hL, hHx⟩ := hH_lip_x
  obtain ⟨B_u, huB⟩ := hu_bdd; obtain ⟨B_v, hvB⟩ := hv_bdd
  set θ : ℝ := u tStar xStar - v tStar xStar
  have hθ : 0 < θ := sub_pos.mpr hlt_star
  set B : ℝ := B_u + B_v
  have huv_bd : ∀ t ∈ Set.Icc 0 T, ∀ s ∈ Set.Icc 0 T, ∀ x y : E, u t x - v s y ≤ B :=
    fun t ht s hs x y ↦ by linarith [(abs_le.mp (huB t ht x)).2, (abs_le.mp (hvB s hs y)).1]
  have hB : 0 < B := lt_of_lt_of_le hθ (huv_bd tStar htStar tStar htStar xStar xStar)
  set σ : ℝ := θ / (8 * T)
  have hσ : 0 < σ := div_pos hθ (by positivity)
  have hσT : 2 * σ * T ≤ θ / 4 := by
    rw [show 2 * (θ / (8 * T)) * T = θ / 4 by field_simp [hT.ne']; norm_num]
  set ε : ℝ := min 1 (min (θ / (4 * (‖xStar‖ ^ 2 + 1))) (σ ^ 2 / (16 * (M + 1) ^ 2 * B)))
  have hε : 0 < ε := lt_min one_pos (lt_min (div_pos hθ (by positivity))
    (div_pos (sq_pos_of_ne_zero hσ.ne') (by positivity)))
  have hε_x : ε * ‖xStar‖ ^ 2 ≤ θ / 4 := by
    have h1 : ε ≤ θ / (4 * (‖xStar‖ ^ 2 + 1)) := (min_le_right _ _).trans (min_le_left _ _)
    calc ε * ‖xStar‖ ^ 2 ≤ (θ / (4 * (‖xStar‖ ^ 2 + 1))) * (‖xStar‖ ^ 2 + 1) :=
          mul_le_mul h1 (by linarith) (sq_nonneg _) (by positivity)
      _ = θ / 4 := by field_simp [show ‖xStar‖ ^ 2 + 1 ≠ 0 by positivity]
  have hε_M : 2 * M * Real.sqrt (ε * B) ≤ σ / 2 := by
    have h1 : ε ≤ σ ^ 2 / (16 * (M + 1) ^ 2 * B) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hsq : ε * B ≤ (σ / (4 * (M + 1))) ^ 2 := by
      calc ε * B ≤ (σ ^ 2 / (16 * (M + 1) ^ 2 * B)) * B := mul_le_mul_of_nonneg_right h1 hB.le
        _ = (σ / (4 * (M + 1))) ^ 2 := by field_simp [hB.ne']; ring
    have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    calc 2 * M * Real.sqrt (ε * B) ≤ 2 * (M + 1) * (σ / (4 * (M + 1))) := by gcongr; linarith
      _ = σ / 2 := by field_simp [show M + 1 ≠ 0 by positivity]; ring
  set η : ℝ := min (θ / 4) (σ / (4 * (L + 1)))
  have hη : 0 < η := lt_min (by positivity) (div_pos hσ (by positivity))
  obtain ⟨δ_u, hδ_u, hu_unif⟩ := Metric.uniformContinuousOn_iff.mp hu_uc η hη
  obtain ⟨δ_v, hδ_v, hv_unif⟩ := Metric.uniformContinuousOn_iff.mp hv_uc (θ / 4) (by positivity)
  obtain ⟨δ_g, hδ_g, hg_unif⟩ := Metric.uniformContinuous_iff.mp hg_uc (θ / 4) (by positivity)
  set δ : ℝ := min δ_u (min δ_v δ_g)
  have hδ : 0 < δ := lt_min hδ_u (lt_min hδ_v hδ_g)
  set C₁ : ℝ := L * Real.sqrt (2 * B) + 2 * L * B + 2 * L * B * Real.sqrt 2 +
    2 * L * σ * Real.sqrt (2 * B)
  have hC₁ : 0 ≤ C₁ := by positivity
  set α : ℝ := min (δ ^ 2 / (4 * B)) (σ ^ 2 / (8 * (C₁ + 1) ^ 2))
  have hα : 0 < α := lt_min (div_pos (sq_pos_of_ne_zero hδ.ne') (by positivity))
    (div_pos (sq_pos_of_ne_zero hσ.ne') (by positivity))
  have hrad_lt : Real.sqrt (2 * α * B) < δ := by
    have h2 : 2 * α * B ≤ δ ^ 2 / 2 := by
      have hm := mul_le_mul_of_nonneg_right (min_le_left _ _ : α ≤ δ ^ 2 / (4 * B)) hB.le
      calc 2 * α * B ≤ 2 * ((δ ^ 2 / (4 * B)) * B) := by linarith
        _ = δ ^ 2 / 2 := by field_simp [hB.ne']; ring
    exact (Real.sqrt_lt' hδ).mpr (by linarith [sq_pos_of_ne_zero hδ.ne'])
  have hC₁_lt : C₁ * Real.sqrt α < σ / 2 := by
    have hsq : α ≤ (σ / (2 * Real.sqrt 2 * (C₁ + 1))) ^ 2 := by
      refine (min_le_right _ _).trans_eq ?_
      conv_rhs => rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      dsimp only [σ]; field_simp [hT.ne', show C₁ + 1 ≠ 0 by positivity]; ring
    have hrt := (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
    have hrt2 : 1 < Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    calc C₁ * Real.sqrt α ≤ C₁ * (σ / (2 * Real.sqrt 2 * (C₁ + 1))) :=
          mul_le_mul_of_nonneg_left hrt hC₁
      _ < (C₁ + 1) * (σ / (2 * 1 * (C₁ + 1))) := by
          have hp1 : 0 < σ / (2 * Real.sqrt 2 * (C₁ + 1)) := by positivity
          have hp2 : σ / (2 * Real.sqrt 2 * (C₁ + 1)) < σ / (2 * 1 * (C₁ + 1)) :=
            div_lt_div_of_pos_left hσ (by positivity) (by nlinarith)
          nlinarith
      _ = σ / 2 := by field_simp [show C₁ + 1 ≠ 0 by positivity]
  have hLη : 2 * L * η < σ / 2 := by
    have h1 : η ≤ σ / (4 * (L + 1)) := min_le_right _ _
    calc 2 * L * η ≤ 2 * L * (σ / (4 * (L + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ < 2 * (L + 1) * (σ / (4 * (L + 1))) := by
          have : 0 < σ / (4 * (L + 1)) := by positivity
          nlinarith
      _ = σ / 2 := by field_simp [show L + 1 ≠ 0 by positivity]; ring
  exact obstacleHJ_comparison_core hT hB hθ hσ hε (min_le_left _ _) hα hM hL htStar rfl huv_bd
    hε_x hσT hε_M (min_le_left _ _) hLη ⟨min_le_left _ _,
    (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
    hrad_lt hC₁_lt hHp hHx hu_uc hv_uc hu_unif hv_unif (fun a b hab ↦ hg_unif hab)
    hu_sub hv_sup hterm

/-- **Uniqueness for bounded uniformly continuous viscosity solutions of the backward obstacle
Hamilton–Jacobi equation**: two bounded uniformly continuous viscosity solutions on
`[0, T) ×ˢ Set.univ` with equal terminal values at `t = T` coincide on `Set.Icc 0 T ×ˢ Set.univ`.
-/
theorem eqOn_of_isObstacleHJSolution
    {H : E → E → ℝ} {g : E → ℝ} {T : ℝ} {u v : ℝ → E → ℝ}
    (hT : 0 < T) (hg_uc : UniformContinuous g)
    (hH_lip_p : ∃ M ≥ 0, ∀ x p q, |H x p - H x q| ≤ M * ‖p - q‖)
    (hH_lip_x : ∃ L ≥ 0, ∀ x y p, |H x p - H y p| ≤ L * ‖x - y‖ * (1 + ‖p‖))
    (hu_bdd : ∃ B_u, ∀ t ∈ Set.Icc 0 T, ∀ x, |u t x| ≤ B_u)
    (hu_uc : UniformContinuousOn (Function.uncurry u) (Set.Icc 0 T ×ˢ Set.univ))
    (hu_sol : IsObstacleHJSolution H g T Set.univ u)
    (hv_bdd : ∃ B_v, ∀ t ∈ Set.Icc 0 T, ∀ x, |v t x| ≤ B_v)
    (hv_uc : UniformContinuousOn (Function.uncurry v) (Set.Icc 0 T ×ˢ Set.univ))
    (hv_sol : IsObstacleHJSolution H g T Set.univ v)
    (hterm : ∀ x : E, u T x = v T x) :
    ∀ t ∈ Set.Icc 0 T, ∀ x : E, u t x = v t x := fun t ht x ↦
  le_antisymm
    (obstacleHJ_comparison hT hg_uc hH_lip_p hH_lip_x hu_bdd hu_uc hu_sol.1
      hv_bdd hv_uc hv_sol.2 (fun y ↦ (hterm y).le) t ht x)
    (obstacleHJ_comparison hT hg_uc hH_lip_p hH_lip_x hv_bdd hv_uc hv_sol.1
      hu_bdd hu_uc hu_sol.2 (fun y ↦ (hterm y).ge) t ht x)

end Comparison

/-! ### Section 4: Concrete Non-Vacuity Witness on ℝ -/

section Witness

/-- Concrete non-vacuity witness on `ℝ`: for `H(x, p) = p`, `g(x) = -2`, and `T = 1`, the smooth
oscillating profile `u(t, x) = Real.sin (x + (1 - t))` is a nontrivial viscosity solution of the
backward obstacle Hamilton–Jacobi equation. -/
theorem exists_isObstacleHJSolution_witness_real :
    ∃ u : ℝ → ℝ → ℝ,
      IsObstacleHJSolution (fun _ p : ℝ ↦ p) (fun _ ↦ (-2 : ℝ)) 1 Set.univ u ∧
        ∃ t x, u t x ≠ 0 := by
  let u : ℝ → ℝ → ℝ := fun t x ↦ Real.sin (x + (1 - t))
  have hu_cd : ∀ t₀ ∈ Set.Ico (0 : ℝ) 1, ∀ x₀ ∈ (Set.univ : Set ℝ),
      ContDiffAt ℝ 1 (Function.uncurry u) (t₀, x₀) := fun _ _ _ _ ↦
    (Real.contDiff_sin.comp (contDiff_snd.add (contDiff_const.sub contDiff_fst))).contDiffAt
  have hH_cont : ContinuousOn (fun q : ℝ × ℝ ↦ q.2) ((Set.univ : Set ℝ) ×ˢ Set.univ) :=
    continuous_snd.continuousOn
  refine ⟨u, (isObstacleHJSolution_iff_classical isOpen_univ hu_cd hH_cont).mpr
      fun t₀ _ x₀ _ ↦ ?_, 1, Real.pi / 2, ?_⟩
  · have hd : deriv (fun t ↦ u t x₀) t₀ = -Real.cos (x₀ + (1 - t₀)) := by
      have harg : HasDerivAt (fun t : ℝ ↦ x₀ + (1 - t)) (-1) t₀ := by
        simpa using (hasDerivAt_const t₀ x₀).fun_add
          ((hasDerivAt_const t₀ 1).fun_sub (hasDerivAt_id t₀))
      simpa only [Function.comp_def, mul_neg, mul_one] using
        ((Real.hasDerivAt_sin (x₀ + (1 - t₀))).comp t₀ harg).deriv
    have hg : gradient (u t₀) x₀ = Real.cos (x₀ + (1 - t₀)) := by
      have harg : HasDerivAt (fun x : ℝ ↦ x + (1 - t₀)) 1 x₀ := by
        simpa using (hasDerivAt_id x₀).add_const (1 - t₀)
      have hdx : HasDerivAt (u t₀) (Real.cos (x₀ + (1 - t₀))) x₀ := by
        simpa only [Function.comp_def, mul_one] using
          (Real.hasDerivAt_sin (x₀ + (1 - t₀))).comp x₀ harg
      rw [gradient_eq_deriv', hdx.deriv]
    rw [hd, hg, neg_neg, sub_self]
    exact min_eq_left (by linarith [Real.neg_one_le_sin (x₀ + (1 - t₀))])
  · simp [u]

end Witness

end

end Papers.arxiv_2510_11396
