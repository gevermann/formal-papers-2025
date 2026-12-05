module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Jaure, Christopher Maulen, "Existence
   and uniqueness of Remotely Almost Periodic solutions of differential equations and
   applications", arXiv:2509.11069, https://arxiv.org/abs/2509.11069. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2509_11069.DichotomyRoughness
public import Papers.arxiv_2509_11069.GreenBiRAP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.NumberTheory.Real.Irrational

/-!
# Perturbed Remotely Almost Periodic Differential Systems

This module formalizes under standard Lean axioms Section 2 (lines 258–526) of Diego Jaure and
Christopher Maulén, *Existence and uniqueness of Remotely Almost Periodic solutions of differential
equations and applications* (`arXiv:2509.11069v1`), covering hypotheses `(H.1)`–`(H.4)` and
`(H.1')`, uniqueness of bounded solutions, variational roughness, Theorem 2.1, the
linear-in-parameter `ν • g₀(t, x)` remark, Corollary 2.2, an explicit scalar counterexample to the
omitted parameter-continuity hypothesis on `A_ν` in Corollary 2.2, and a planar non-vacuity witness
on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2509_11069.HypothesisH1`, `Papers.arxiv_2509_11069.HypothesisH2`,
  `Papers.arxiv_2509_11069.HypothesisH3`, `Papers.arxiv_2509_11069.HypothesisH4`,
  `Papers.arxiv_2509_11069.HypothesisH1Prime`: Section 2 hypotheses on real normed spaces `E`.
- `Papers.arxiv_2509_11069.eq_of_isODESolution_add_of_H1_H2`,
  `Papers.arxiv_2509_11069.existsUnique_rapSol_in_closedBall_of_H1_H2`,
  `Papers.arxiv_2509_11069.variational_dichotomy_of_H1_H3`: uniqueness of bounded solutions under
  `(H.1)`–`(H.2)`, closed-ball existence and uniqueness, and variational roughness under `(H.1)`
  and `(H.3)`.
- `Papers.arxiv_2509_11069.perturbed_rap_existence_uniqueness`,
  `Papers.arxiv_2509_11069.hypothesisH4_of_linear_smul`,
  `Papers.arxiv_2509_11069.perturbed_rap_linear_in_nu`,
  `Papers.arxiv_2509_11069.perturbed_rap_forced_matrix`: Theorem 2.1, linear-in-parameter
  `ν • g₀(t, x)` specialization, and Corollary 2.2 (with repaired uniform continuity of `A_ν`).
- `Papers.arxiv_2509_11069.counterexample_forced_matrix_discontinuous_in_nu`: scalar
  counterexample witnessing discontinuity of `ψ_ν` on `(0, ν₁]` when `A_ν` converges uniformly to
  `A₀` as `ν → 0⁺` (`(H.1')`) and `g_ν` is uniformly continuous, without continuity of `ν ↦ A_ν`
  at `ν > 0`.
- `Papers.arxiv_2509_11069.nonvacuity_perturbed_rap_2d`: planar saddle system on
  `EuclideanSpace ℝ (Fin 2)` jointly inhabiting `(H.1)`–`(H.4)` with nontrivial stable/unstable
  projections (`P ≠ 0`, `P ≠ id`), nonlinear `C²` drift `f`, and non-Bohr-almost-periodic `RAP`
  forcing `g`.

## Source correspondence

- Section 2 (`arXiv:2509.11069v1`, lines 258–526): `(H.1)`–`(H.4)`, Theorem 2.1, Remark (lines
  460–462), `(H.1')`, and Corollary 2.2.

## Formalization Notes

In `arXiv:2509.11069v1`, the continuity conclusion of Corollary 2.2
(`\label{corolario_aplicar_average}`, lines 493–494) states that `ψ_ν` is continuous in
`ν ∈ [0, ν₀]` assuming only uniform continuity of `g_ν` and uniform convergence `A_ν ⇉ A₀` as
`ν → 0`, without requiring continuity of `ν ↦ A_ν` at `ν > 0`. When `A_ν` has rational/irrational
jumps of amplitude `O(ν²)` away from `0`, `(H.1')` and `(H.2)`–`(H.4)` hold with uniformly
continuous `g_ν`, yet `ν ↦ ψ_ν(0)` is discontinuous on `(0, ν₁]` for every `r > 0` and
`ν₁ ∈ (0, ν₀]`, as proved in
`Papers.arxiv_2509_11069.counterexample_forced_matrix_discontinuous_in_nu` and repaired in
`Papers.arxiv_2509_11069.perturbed_rap_forced_matrix`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction Topology

namespace Papers.arxiv_2509_11069

/-! ### 1. Section 2 hypotheses `(H.1)`–`(H.4)` and `(H.1')` -/

section Hypotheses

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Hypothesis `(H.1)`: `A` is remotely almost periodic, `z' = A(t) z` has an `(α, K, P)`-
exponential dichotomy, and the associated Green kernel is integrable bi-remotely almost periodic. -/
def HypothesisH1 (A : ℝ → E →L[ℝ] E) (α K : ℝ) (P : E →L[ℝ] E) : Prop :=
  IsRemotelyAlmostPeriodic A ∧ HasExpDichotomy A α K P ∧ IsIntegrableBiRAP (greenKernel A P)

lemma hypothesisH1_def (A : ℝ → E →L[ℝ] E) (α K : ℝ) (P : E →L[ℝ] E) :
    HypothesisH1 A α K P =
      (IsRemotelyAlmostPeriodic A ∧ HasExpDichotomy A α K P ∧
        IsIntegrableBiRAP (greenKernel A P)) := rfl

@[simp, grind =]
lemma hypothesisH1_iff {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} :
    HypothesisH1 A α K P ↔
      IsRemotelyAlmostPeriodic A ∧ HasExpDichotomy A α K P ∧
        IsIntegrableBiRAP (greenKernel A P) := Iff.rfl

/-- Hypothesis `(H.2)`: `f : ℝ → E → E` is uniformly remotely almost periodic in `t` on every
compact subset `K₀ ⊆ E`, and on every closed ball `closedBall 0 r` (`r > 0`) `f` is `M(r)`-
Lipschitz in `x` with `0 < M(r) < α / (2 K)`. -/
def HypothesisH2 (f : ℝ → E → E) (α K : ℝ) : Prop :=
  (∀ K₀ : Set E, IsCompact K₀ → IsUniformlyRAPOn K₀ f) ∧
    (∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 < M ∧ M < α / (2 * K) ∧
      ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
        ‖f t x - f t y‖ ≤ M * ‖x - y‖)

omit [NormedSpace ℝ E] in
lemma hypothesisH2_def (f : ℝ → E → E) (α K : ℝ) :
    HypothesisH2 f α K =
      ((∀ K₀ : Set E, IsCompact K₀ → IsUniformlyRAPOn K₀ f) ∧
        (∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 < M ∧ M < α / (2 * K) ∧
          ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
            ‖f t x - f t y‖ ≤ M * ‖x - y‖)) := rfl

omit [NormedSpace ℝ E] in
@[simp, grind =]
lemma hypothesisH2_iff {f : ℝ → E → E} {α K : ℝ} :
    HypothesisH2 f α K ↔
      (∀ K₀ : Set E, IsCompact K₀ → IsUniformlyRAPOn K₀ f) ∧
        (∀ r : ℝ, 0 < r → ∃ M : ℝ, 0 < M ∧ M < α / (2 * K) ∧
          ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
            ‖f t x - f t y‖ ≤ M * ‖x - y‖) := Iff.rfl

/-- Hypothesis `(H.3)`: for every `t`, `f t` is `C²` in `x`, the second derivative
`x ↦ fderiv ℝ (fderiv ℝ (f t)) x` is locally bounded and Lipschitz in `x` uniformly in `t` on
closed balls, and along `ξ : ℝ → E`, the linearization `t ↦ fderiv ℝ (f t) (ξ t)` is remotely
almost periodic with `⨆ t, ‖fderiv ℝ (f t) (ξ t)‖ < α / (4 K²)`. -/
def HypothesisH3 (f : ℝ → E → E) (ξ : ℝ → E) (α K : ℝ) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (f t)) ∧
    (∀ r : ℝ, 0 < r →
      (∃ N₁ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
        ‖fderiv ℝ (fderiv ℝ (f t)) x‖ ≤ N₁) ∧
      (∃ N₂ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
        ‖fderiv ℝ (fderiv ℝ (f t)) x - fderiv ℝ (fderiv ℝ (f t)) y‖ ≤ N₂ * ‖x - y‖)) ∧
    IsRemotelyAlmostPeriodic (fun t ↦ fderiv ℝ (f t) (ξ t)) ∧
    (⨆ t : ℝ, ‖fderiv ℝ (f t) (ξ t)‖) < α / (4 * K ^ 2)

lemma hypothesisH3_def (f : ℝ → E → E) (ξ : ℝ → E) (α K : ℝ) :
    HypothesisH3 f ξ α K =
      ((∀ t : ℝ, ContDiff ℝ 2 (f t)) ∧
        (∀ r : ℝ, 0 < r →
          (∃ N₁ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
            ‖fderiv ℝ (fderiv ℝ (f t)) x‖ ≤ N₁) ∧
          (∃ N₂ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
            ‖fderiv ℝ (fderiv ℝ (f t)) x - fderiv ℝ (fderiv ℝ (f t)) y‖ ≤ N₂ * ‖x - y‖)) ∧
        IsRemotelyAlmostPeriodic (fun t ↦ fderiv ℝ (f t) (ξ t)) ∧
        (⨆ t : ℝ, ‖fderiv ℝ (f t) (ξ t)‖) < α / (4 * K ^ 2)) := rfl

@[simp, grind =]
lemma hypothesisH3_iff {f : ℝ → E → E} {ξ : ℝ → E} {α K : ℝ} :
    HypothesisH3 f ξ α K ↔
      (∀ t : ℝ, ContDiff ℝ 2 (f t)) ∧
        (∀ r : ℝ, 0 < r →
          (∃ N₁ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
            ‖fderiv ℝ (fderiv ℝ (f t)) x‖ ≤ N₁) ∧
          (∃ N₂ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
            ‖fderiv ℝ (fderiv ℝ (f t)) x - fderiv ℝ (fderiv ℝ (f t)) y‖ ≤ N₂ * ‖x - y‖)) ∧
        IsRemotelyAlmostPeriodic (fun t ↦ fderiv ℝ (f t) (ξ t)) ∧
        (⨆ t : ℝ, ‖fderiv ℝ (f t) (ξ t)‖) < α / (4 * K ^ 2) := Iff.rfl

/-- Hypothesis `(H.4)`: `ν₀ > 0`, `g(·, ·, 0) ≡ 0`, for each `ν ∈ [0, ν₀]` the map
`g(·, ·, ν)` is uniformly remotely almost periodic in `t` on compact subsets `K₀ ⊆ E`, and on
every `closedBall 0 r` (`r > 0`) both `sup ‖g(t, x, ν)‖` and the spatial Lipschitz constant of
`g(t, ·, ν)` converge to `0` as `ν → 0⁺`. -/
def HypothesisH4 (g : ℝ → E → ℝ → E) (ν₀ : ℝ) : Prop :=
  0 < ν₀ ∧
    (∀ t : ℝ, ∀ x : E, g t x 0 = 0) ∧
    (∀ ν ∈ Icc 0 ν₀, ∀ K₀ : Set E, IsCompact K₀ →
      IsUniformlyRAPOn K₀ (fun t x ↦ g t x ν)) ∧
    (∀ r : ℝ, 0 < r →
      (∀ ν ∈ Icc 0 ν₀, ∃ B : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖g t x ν‖ ≤ B) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
        ‖g t x ν‖ ≤ ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
        ∀ y ∈ closedBall (0 : E) r, ‖g t x ν - g t y ν‖ ≤ ε * ‖x - y‖))

omit [NormedSpace ℝ E] in
lemma hypothesisH4_def (g : ℝ → E → ℝ → E) (ν₀ : ℝ) :
    HypothesisH4 g ν₀ =
      (0 < ν₀ ∧
        (∀ t : ℝ, ∀ x : E, g t x 0 = 0) ∧
        (∀ ν ∈ Icc 0 ν₀, ∀ K₀ : Set E, IsCompact K₀ →
          IsUniformlyRAPOn K₀ (fun t x ↦ g t x ν)) ∧
        (∀ r : ℝ, 0 < r →
          (∀ ν ∈ Icc 0 ν₀, ∃ B : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖g t x ν‖ ≤ B) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
            ‖g t x ν‖ ≤ ε) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
            ∀ y ∈ closedBall (0 : E) r, ‖g t x ν - g t y ν‖ ≤ ε * ‖x - y‖))) := rfl

omit [NormedSpace ℝ E] in
@[simp, grind =]
lemma hypothesisH4_iff {g : ℝ → E → ℝ → E} {ν₀ : ℝ} :
    HypothesisH4 g ν₀ ↔
      0 < ν₀ ∧
        (∀ t : ℝ, ∀ x : E, g t x 0 = 0) ∧
        (∀ ν ∈ Icc 0 ν₀, ∀ K₀ : Set E, IsCompact K₀ →
          IsUniformlyRAPOn K₀ (fun t x ↦ g t x ν)) ∧
        (∀ r : ℝ, 0 < r →
          (∀ ν ∈ Icc 0 ν₀, ∃ B : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖g t x ν‖ ≤ B) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
            ‖g t x ν‖ ≤ ε) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
            ∀ y ∈ closedBall (0 : E) r, ‖g t x ν - g t y ν‖ ≤ ε * ‖x - y‖)) := Iff.rfl

/-- Hypothesis `(H.1')`: `A₀` satisfies `(H.1)` with parameters `(α, K, P)`, each `A ν`
(`ν ∈ [0, ν₀]`) is remotely almost periodic, and `A ν` converges uniformly on `ℝ` to `A₀` as
`ν → 0⁺`. -/
def HypothesisH1Prime (A : ℝ → ℝ → E →L[ℝ] E) (A₀ : ℝ → E →L[ℝ] E)
    (α K : ℝ) (P : E →L[ℝ] E) (ν₀ : ℝ) : Prop :=
  HypothesisH1 A₀ α K P ∧
    (∀ ν ∈ Icc 0 ν₀, IsRemotelyAlmostPeriodic (A ν)) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖A ν t - A₀ t‖ ≤ ε)

lemma hypothesisH1Prime_def (A : ℝ → ℝ → E →L[ℝ] E) (A₀ : ℝ → E →L[ℝ] E)
    (α K : ℝ) (P : E →L[ℝ] E) (ν₀ : ℝ) :
    HypothesisH1Prime A A₀ α K P ν₀ =
      (HypothesisH1 A₀ α K P ∧
        (∀ ν ∈ Icc 0 ν₀, IsRemotelyAlmostPeriodic (A ν)) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖A ν t - A₀ t‖ ≤ ε)) := rfl

@[simp, grind =]
lemma hypothesisH1Prime_iff {A : ℝ → ℝ → E →L[ℝ] E} {A₀ : ℝ → E →L[ℝ] E}
    {α K : ℝ} {P : E →L[ℝ] E} {ν₀ : ℝ} :
    HypothesisH1Prime A A₀ α K P ν₀ ↔
      HypothesisH1 A₀ α K P ∧
        (∀ ν ∈ Icc 0 ν₀, IsRemotelyAlmostPeriodic (A ν)) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖A ν t - A₀ t‖ ≤ ε) := Iff.rfl

end Hypotheses


/-! ### 2. Uniqueness, variational roughness, and second-order Taylor estimates -/

section PreliminaryLemmas

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Uniqueness of bounded solutions of `y' = A(t) y + f(t, y)` under `(H.1)` and `(H.2)`:
if `y₁, y₂` are bounded solutions on `ℝ` such that `t ↦ f t (yᵢ t)` is continuous, then
`y₁ = y₂`. -/
theorem eq_of_isODESolution_add_of_H1_H2 {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {f : ℝ → E → E} (h1 : HypothesisH1 A α K P) (h2 : HypothesisH2 f α K)
    {y₁ y₂ : ℝ → E}
    (hy₁ : IsODESolution (fun t x ↦ A t x + f t x) y₁)
    (hy₂ : IsODESolution (fun t x ↦ A t x + f t x) y₂)
    (hb₁ : ∃ C₁ : ℝ, ∀ t : ℝ, ‖y₁ t‖ ≤ C₁) (hb₂ : ∃ C₂ : ℝ, ∀ t : ℝ, ‖y₂ t‖ ≤ C₂)
    (hcont₁ : Continuous fun t ↦ f t (y₁ t)) (hcont₂ : Continuous fun t ↦ f t (y₂ t)) :
    y₁ = y₂ := by
  rcases h1 with ⟨_, hd, _⟩; rcases hb₁ with ⟨C₁, hC₁⟩; rcases hb₂ with ⟨C₂, hC₂⟩
  set r : ℝ := max (max C₁ C₂) 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rcases h2.2 r hr with ⟨M, hM_pos, hM_lt, hflip⟩
  have hy₁_in : ∀ t : ℝ, y₁ t ∈ closedBall (0 : E) r := fun t ↦
    mem_closedBall_zero_iff.mpr ((hC₁ t).trans ((le_max_left C₁ C₂).trans (le_max_left _ 1)))
  have hy₂_in : ∀ t : ℝ, y₂ t ∈ closedBall (0 : E) r := fun t ↦
    mem_closedBall_zero_iff.mpr ((hC₂ t).trans ((le_max_right C₁ C₂).trans (le_max_left _ 1)))
  set g : ℝ → E := fun t ↦ f t (y₁ t) - f t (y₂ t)
  have hdiff_bdd : ∃ B : ℝ, ∀ t : ℝ, ‖y₁ t - y₂ t‖ ≤ B :=
    ⟨2 * r, fun t ↦ (norm_sub_le _ _).trans (by
      linarith [mem_closedBall_zero_iff.mp (hy₁_in t), mem_closedBall_zero_iff.mp (hy₂_in t)])⟩
  have hg_bdd : ∃ B : ℝ, ∀ t : ℝ, ‖g t‖ ≤ B :=
    ⟨M * (2 * r), fun t ↦ (hflip t (y₁ t) (hy₁_in t) (y₂ t) (hy₂_in t)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
        linarith [mem_closedBall_zero_iff.mp (hy₁_in t), mem_closedBall_zero_iff.mp (hy₂_in t)]))
        hM_pos.le)⟩
  have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ y₁ s - y₂ s) (A t (y₁ t - y₂ t) + g t) t :=
    fun t ↦ ((hy₁ t).sub (hy₂ t)).congr_deriv (by simp only [g, map_sub]; abel)
  have hg_cont : Continuous g := hcont₁.sub hcont₂
  have hint_eq := (hd.isBoundedSol_iff_eq_greenIntegral hg_cont hg_bdd).mp
    ⟨hdiff_deriv, hdiff_bdd⟩
  set S : ℝ := ⨆ t : ℝ, ‖y₁ t - y₂ t‖
  have hS_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖y₁ t - y₂ t‖) := by
    rcases hdiff_bdd with ⟨B, hB⟩; exact ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t⟩
  have hS_nonneg : 0 ≤ S := le_ciSup_of_le hS_bdd 0 (norm_nonneg _)
  have hS_ge : ∀ t : ℝ, ‖y₁ t - y₂ t‖ ≤ S := fun t ↦ le_ciSup hS_bdd t
  have hg_S : ∀ t : ℝ, ‖g t‖ ≤ M * S := fun t ↦
    (hflip t (y₁ t) (hy₁_in t) (y₂ t) (hy₂_in t)).trans
      (mul_le_mul_of_nonneg_left (hS_ge t) hM_pos.le)
  have hS_le : S ≤ (2 * K * M / α) * S := ciSup_le fun t ↦ by
    calc ‖y₁ t - y₂ t‖ = ‖∫ s : ℝ, greenKernel A P t s (g s)‖ := by rw [congrFun hint_eq t]
      _ ≤ (2 * K / α) * (M * S) :=
          hd.norm_integral_greenKernel_apply_le (mul_nonneg hM_pos.le hS_nonneg) hg_S t
      _ = (2 * K * M / α) * S := by ring
  have hratio : 2 * K * M / α < 1 := by
    rw [div_lt_one hd.rate_pos]
    have hmul := mul_lt_mul_of_pos_left hM_lt (by positivity [hd.const_pos] : 0 < 2 * K)
    have hrhs : 2 * K * (α / (2 * K)) = α := by field_simp [hd.const_pos.ne']
    linarith
  have hS0 : S = 0 := by
    by_contra hne
    have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hne)
    linarith [mul_lt_mul_of_pos_right hratio hS_pos]
  ext t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hS_ge t).trans_eq hS0))

omit [CompleteSpace E] in
/-- Existence and uniqueness of a remotely almost periodic solution of `y' = A(t) y + f(t, y)`
on `closedBall 0 r` whenever `‖f(t, 0)‖ ≤ (α / (2 K) - M) r` in finite dimensions. -/
theorem existsUnique_rapSol_in_closedBall_of_H1_H2 [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} {f : ℝ → E → E}
    (h1 : HypothesisH1 A α K P) (h2 : HypothesisH2 f α K) {r : ℝ} (hr : 0 < r)
    (hball : ∃ M : ℝ, 0 ≤ M ∧ M < α / (2 * K) ∧
      (∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
        ‖f t x - f t y‖ ≤ M * ‖x - y‖) ∧
      (∀ t : ℝ, ‖f t 0‖ ≤ (α / (2 * K) - M) * r)) :
    ∃! ξ : ℝ → E, IsRAPSolution (fun t x ↦ A t x + f t x) ξ ∧
      (∀ t : ℝ, ξ t ∈ closedBall (0 : E) r) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  rcases hball with ⟨M, hM0, hM_lt, hflip, hf0_le⟩
  have hf_rap := h2.1 (closedBall (0 : E) r) (isCompact_closedBall (0 : E) r)
  refine existsUnique_rapSol_green_contraction h1.2.1 h1.1 hr
    (fun _ hu hb ↦ hf_rap.comp_rap hu hb) (fun t x hx ↦ ?_) ⟨M, hM0, hM_lt, hflip⟩
  calc ‖f t x‖ = ‖(f t x - f t 0) + f t 0‖ := by rw [sub_add_cancel]
    _ ≤ ‖f t x - f t 0‖ + ‖f t 0‖ := norm_add_le _ _
    _ ≤ M * ‖x - 0‖ + (α / (2 * K) - M) * r :=
        add_le_add (hflip t x hx 0 (mem_closedBall_zero_iff.mpr
          (by simpa only [norm_zero] using hr.le))) (hf0_le t)
    _ ≤ M * r + (α / (2 * K) - M) * r := by
        gcongr; simpa only [sub_zero] using mem_closedBall_zero_iff.mp hx
    _ = (α / (2 * K)) * r := by ring

/-- Under `(H.1)` and `(H.3)`, the variational system
`u'(t) = (A(t) + D_x f(t, ξ(t))) u(t)` has an `((α - 2 K δ), 5 K^2 / 2, Q)`-exponential dichotomy
and its Green kernel is integrable bi-remotely almost periodic, where
`δ = ⨆ t, ‖fderiv ℝ (f t) (ξ t)‖`. -/
theorem variational_dichotomy_of_H1_H3 {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {f : ℝ → E → E} {ξ : ℝ → E} (h1 : HypothesisH1 A α K P) (h3 : HypothesisH3 f ξ α K) :
    let B : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (f t) (ξ t)
    let δ : ℝ := ⨆ t : ℝ, ‖B t‖
    ∃ Q : E →L[ℝ] E,
      HasExpDichotomy (fun t ↦ A t + B t) (α - 2 * K * δ) (5 * K ^ 2 / 2) Q ∧
      IsIntegrableBiRAP (greenKernel (fun t ↦ A t + B t) Q) ∧
      (∀ Q' : E →L[ℝ] E,
        HasExpDichotomy (fun t ↦ A t + B t) (α - 2 * K * δ) (5 * K ^ 2 / 2) Q' → Q' = Q) ∧
      ∃ J : E ≃L[ℝ] E, Q = (J : E →L[ℝ] E).comp (P.comp (J.symm : E →L[ℝ] E)) := by
  intro B δ
  rcases h1 with ⟨hA_rap, hd, _⟩
  rcases h3 with ⟨_, _, hB_rap, hδ⟩
  have hB_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖B t‖) := by
    rcases hB_rap.1.2 with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩
  obtain ⟨Q, hdQ, hQ_uniq, hJ⟩ := roughness_expDichotomy hd hB_rap.1.1.continuous hB_bdd hδ
  have hAB_rap : IsRemotelyAlmostPeriodic (fun t ↦ A t + B t) := hA_rap.add hB_rap
  exact ⟨Q, hdQ, hdQ.isIntegrableBiRAP_greenKernel_of_rap hAB_rap, hQ_uniq, hJ⟩

omit [CompleteSpace E] in
private lemma second_order_remainder_bounds {f : ℝ → E → E} {ξ : ℝ → E} {α K : ℝ}
    (h3 : HypothesisH3 f ξ α K) (hξ_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖ξ t‖ ≤ C) :
    ∃ N₁ N₂ : ℝ, 0 ≤ N₁ ∧ 0 ≤ N₂ ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      (∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r,
        ‖f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u‖ ≤ N₁ * ‖u‖ ^ 2) ∧
      (∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r, ∀ v ∈ closedBall (0 : E) r,
        ‖(f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u) -
          (f t (v + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) v)‖ ≤
          (N₁ * r + N₂ * r ^ 2 / 2) * ‖u - v‖) := by
  rcases hξ_bdd with ⟨Cξ, hCξ⟩
  set R : ℝ := 1 + max Cξ 0 + 1
  have hR : 0 < R := by positivity
  rcases h3.2.1 R hR with ⟨⟨N₁₀, hN₁⟩, ⟨N₂₀, hN₂⟩⟩
  set N₁ : ℝ := max N₁₀ 0
  set N₂ : ℝ := max N₂₀ 0
  have hN₁0 : 0 ≤ N₁ := le_max_right _ _
  have hN₂0 : 0 ≤ N₂ := le_max_right _ _
  have hC2 : ∀ t : ℝ, ContDiff ℝ 2 (f t) := h3.1
  refine ⟨N₁, N₂, hN₁0, hN₂0, fun r ⟨hr, hr1⟩ ↦ ?_⟩
  have hball_pt : ∀ t : ℝ, ∀ w : E, ‖w‖ ≤ r → ∀ θ ∈ Icc (0 : ℝ) 1,
      w + ξ t ∈ closedBall (0 : E) R ∧ (θ • w) + ξ t ∈ closedBall (0 : E) R := by
    intro t w hw θ hθ
    have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · calc ‖w + ξ t‖ ≤ ‖w‖ + ‖ξ t‖ := norm_add_le _ _
        _ ≤ 1 + max Cξ 0 := add_le_add (hw.trans hr1) ((hCξ t).trans (le_max_left _ _))
        _ ≤ R := by dsimp [R]; linarith
    · calc ‖θ • w + ξ t‖ ≤ ‖θ • w‖ + ‖ξ t‖ := norm_add_le _ _
        _ = |θ| * ‖w‖ + ‖ξ t‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ ≤ 1 * 1 + max Cξ 0 :=
            add_le_add (mul_le_mul hθ1 (hw.trans hr1) (norm_nonneg _) zero_le_one)
              ((hCξ t).trans (le_max_left _ _))
        _ ≤ R := by dsimp [R]; linarith
  have hf_lip_deriv : ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ N₁ * ‖x - y‖ := fun t x hx y hy ↦ by
    have hf1 : ContDiff ℝ 1 (fderiv ℝ (f t)) :=
      (contDiff_succ_iff_fderiv.mp (hC2 t)).2.2
    refine (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ (hf1.differentiable (by norm_num) z))
      (fun z hz ↦ (hN₁ t z hz).trans (le_max_left _ _)) hy hx
  have h_quad : ∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r,
      ‖f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u‖ ≤ N₁ * ‖u‖ ^ 2 := by
    intro t u hu
    have hu_r : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
    have hdiff_f : Differentiable ℝ (f t) := (hC2 t).differentiable (by norm_num)
    have hγ : ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ f t (s • u + ξ t) - s • fderiv ℝ (f t) (ξ t) u)
        ((fderiv ℝ (f t) (θ • u + ξ t) - fderiv ℝ (f t) (ξ t)) u) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • u + ξ t) u θ := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id θ).smul_const u).add_const (ξ t)
      have h2 : HasDerivAt (fun s : ℝ ↦ f t (s • u + ξ t))
          (fderiv ℝ (f t) (θ • u + ξ t) u) θ :=
        (hdiff_f (θ • u + ξ t)).hasFDerivAt.comp_hasDerivAt θ h1
      have h3 : HasDerivAt (fun s : ℝ ↦ s • fderiv ℝ (f t) (ξ t) u)
          (fderiv ℝ (f t) (ξ t) u) θ := by
        simpa only [one_smul, id_eq] using (hasDerivAt_id θ).smul_const (fderiv ℝ (f t) (ξ t) u)
      exact h2.fun_sub h3
    have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := (0 : ℝ)) (b := 1)
      (fun θ _ ↦ (hγ θ).hasDerivWithinAt) (C := N₁ * ‖u‖ ^ 2) (fun θ hθ ↦ ?_) 1
      (right_mem_Icc.mpr zero_le_one)
    · have h_eq : (f t ((1 : ℝ) • u + ξ t) - (1 : ℝ) • fderiv ℝ (f t) (ξ t) u) -
          (f t ((0 : ℝ) • u + ξ t) - (0 : ℝ) • fderiv ℝ (f t) (ξ t) u) =
          f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u := by
        simp only [one_smul, zero_smul, zero_add]
        abel
      calc ‖f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u‖
          = ‖(f t ((1 : ℝ) • u + ξ t) - (1 : ℝ) • fderiv ℝ (f t) (ξ t) u) -
              (f t ((0 : ℝ) • u + ξ t) - (0 : ℝ) • fderiv ℝ (f t) (ξ t) u)‖ :=
            congrArg norm h_eq.symm
        _ ≤ N₁ * ‖u‖ ^ 2 * (1 - 0) := hseg
        _ = N₁ * ‖u‖ ^ 2 := by ring
    · have hθ_in : θ • u + ξ t ∈ closedBall (0 : E) R :=
        (hball_pt t u hu_r θ (Ico_subset_Icc_self hθ)).2
      have hξ_in : ξ t ∈ closedBall (0 : E) R := by
        have := (hball_pt t 0 (norm_zero.le.trans hr.le) 0 (left_mem_Icc.mpr zero_le_one)).1
        simpa only [zero_add] using this
      calc ‖(fderiv ℝ (f t) (θ • u + ξ t) - fderiv ℝ (f t) (ξ t)) u‖
          ≤ ‖fderiv ℝ (f t) (θ • u + ξ t) - fderiv ℝ (f t) (ξ t)‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (N₁ * ‖(θ • u + ξ t) - ξ t‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hf_lip_deriv t _ hθ_in _ hξ_in) (norm_nonneg _)
        _ = (N₁ * (|θ| * ‖u‖)) * ‖u‖ := by
            rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
        _ ≤ (N₁ * (1 * ‖u‖)) * ‖u‖ := by
            have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2.le⟩
            gcongr
        _ = N₁ * ‖u‖ ^ 2 := by ring
  refine ⟨h_quad, fun t u hu v hv ↦ ?_⟩
  let F₂ : E → E := fun w ↦ f t (w + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) w
  have hF₂_deriv : ∀ w : E, HasFDerivAt F₂
      (fderiv ℝ (f t) (w + ξ t) - fderiv ℝ (f t) (ξ t)) w := fun w ↦ by
    have hdiff_f : DifferentiableAt ℝ (f t) (w + ξ t) :=
      (hC2 t).differentiable (by norm_num) (w + ξ t)
    have h1 : HasFDerivAt (fun z : E ↦ f t (z + ξ t)) (fderiv ℝ (f t) (w + ξ t)) w := by
      have htr : HasFDerivAt (fun z : E ↦ z + ξ t) (ContinuousLinearMap.id ℝ E) w :=
        (hasFDerivAt_id w).add_const (ξ t)
      have hcomp : HasFDerivAt (f t ∘ fun z : E ↦ z + ξ t)
          ((fderiv ℝ (f t) (w + ξ t)).comp (ContinuousLinearMap.id ℝ E)) w :=
        hdiff_f.hasFDerivAt.comp w htr
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hcomp
    exact (h1.sub_const (f t (ξ t))).sub (fderiv ℝ (f t) (ξ t)).hasFDerivAt
  have hbound_w : ∀ w ∈ closedBall (0 : E) r,
      ‖fderiv ℝ (f t) (w + ξ t) - fderiv ℝ (f t) (ξ t)‖ ≤ N₁ * r + N₂ * r ^ 2 / 2 := by
    intro w hw
    have hw_r : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
    have hw_in : w + ξ t ∈ closedBall (0 : E) R :=
      (hball_pt t w hw_r 0 (left_mem_Icc.mpr zero_le_one)).1
    have hξ_in : ξ t ∈ closedBall (0 : E) R := by
      have := (hball_pt t 0 (norm_zero.le.trans hr.le) 0 (left_mem_Icc.mpr zero_le_one)).1
      simpa only [zero_add] using this
    calc ‖fderiv ℝ (f t) (w + ξ t) - fderiv ℝ (f t) (ξ t)‖
        ≤ N₁ * ‖(w + ξ t) - ξ t‖ := hf_lip_deriv t _ hw_in _ hξ_in
      _ = N₁ * ‖w‖ := by rw [add_sub_cancel_right]
      _ ≤ N₁ * r := mul_le_mul_of_nonneg_left hw_r hN₁0
      _ ≤ N₁ * r + N₂ * r ^ 2 / 2 := le_add_of_nonneg_right (by positivity)
  exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ ↦ (hF₂_deriv w).hasFDerivWithinAt) hbound_w hv hu

end PreliminaryLemmas

/-! ### 4. Perturbed RAP existence, linear-in-parameter remark, and forced matrices -/

section MainTheorems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Under `(H.1)`–`(H.4)`, given a remotely almost periodic solution `ξ` of `y' = A(t) y + f(t, y)`,
there exist `r > 0` and `ν₁ ∈ (0, ν₀]` such that for every `ν ∈ [0, ν₁]`, the perturbed system
`x'(t) = A(t) x(t) + f(t, x(t)) + g(t, x(t), ν)` admits a unique remotely almost periodic
solution `ψ ν` in `{x | ∀ t, ‖x t - ξ t‖ ≤ r}`. Moreover, `lim_{ν → 0⁺} ‖ψ ν - ξ‖_∞ = 0`,
and if `g` is uniformly continuous in `ν ∈ [0, ν₁]` uniformly over `ℝ × closedBall 0 r`, then
`ν ↦ ψ ν` is continuous on `[0, ν₁]` in the uniform metric. -/
theorem perturbed_rap_existence_uniqueness [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {f : ℝ → E → E} {g : ℝ → E → ℝ → E} {ν₀ : ℝ} {ξ : ℝ → E}
    (hξ_sol : IsRAPSolution (fun t x ↦ A t x + f t x) ξ)
    (h1 : HypothesisH1 A α K P) (h2 : HypothesisH2 f α K)
    (h3 : HypothesisH3 f ξ α K) (h4 : HypothesisH4 g ν₀) :
    ∃ r > 0, ∃ ν₁ ∈ Ioc 0 ν₀,
      (∀ ν ∈ Icc 0 ν₁, ∃! ψ : ℝ → E,
        IsRAPSolution (fun t x ↦ A t x + f t x + g t x ν) ψ ∧
        (∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r)) ∧
      (∀ ψ : ℝ → ℝ → E,
        (∀ ν ∈ Icc 0 ν₁, IsRAPSolution (fun t x ↦ A t x + f t x + g t x ν) (ψ ν) ∧
          (∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r)) →
        (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₁ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) ∧
        ((∀ ε > 0, ∃ η > 0, ∀ ν₁' ∈ Icc 0 ν₁, ∀ ν₂' ∈ Icc 0 ν₁, |ν₁' - ν₂'| < η →
            ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖g t x ν₁' - g t x ν₂'‖ ≤ ε) →
          ∀ ν' ∈ Icc 0 ν₁, ∀ ε > 0, ∃ η > 0, ∀ ν ∈ Icc 0 ν₁, |ν - ν'| < η →
            ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ ε)) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set B : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (f t) (ξ t)
  set δB : ℝ := ⨆ t : ℝ, ‖B t‖
  obtain ⟨Q, hdQ, _, _, _⟩ := variational_dichotomy_of_H1_H3 h1 h3
  set α_tilde : ℝ := α - 2 * K * δB
  set K_tilde : ℝ := 5 * K ^ 2 / 2
  have hα_tilde : 0 < α_tilde := hdQ.rate_pos
  have hK_tilde : 0 < K_tilde := hdQ.const_pos
  have hAB_rap : IsRemotelyAlmostPeriodic (fun t ↦ A t + B t) := h1.1.add h3.2.2.1
  rcases hξ_sol.2.1.exists_nonneg_bound with ⟨Cξ, hCξ0, hCξ⟩
  obtain ⟨N₁, N₂, hN₁0, hN₂0, hrem⟩ := second_order_remainder_bounds h3 ⟨Cξ, hCξ⟩
  set denom : ℝ := max (8 * K_tilde * (N₁ + N₂ + 1)) 1
  have hdenom : 0 < denom := by positivity
  set r₀ : ℝ := min 1 (α_tilde / denom)
  have hr₀ : 0 < r₀ := lt_min zero_lt_one (div_pos hα_tilde hdenom)
  have hr₀_le1 : r₀ ≤ 1 := min_le_left _ _
  have hr₀_le_d : r₀ ≤ α_tilde / denom := min_le_right _ _
  obtain ⟨hquad, hlip_f₂⟩ := hrem r₀ ⟨hr₀, hr₀_le1⟩
  have hN₁_r : N₁ * r₀ ≤ α_tilde / (8 * K_tilde) := by
    refine (mul_le_mul_of_nonneg_left hr₀_le_d hN₁0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hdenom (by positivity)]
    have hd_ge : 8 * K_tilde * N₁ ≤ denom :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (le_max_left _ _)
    calc N₁ * α_tilde * (8 * K_tilde) = α_tilde * (8 * K_tilde * N₁) := by ring
      _ ≤ α_tilde * denom := mul_le_mul_of_nonneg_left hd_ge hα_tilde.le
  have hL_f₂ : N₁ * r₀ + N₂ * r₀ ^ 2 / 2 ≤ α_tilde / (4 * K_tilde) := by
    have hr2 : r₀ ^ 2 ≤ r₀ := by nlinarith
    refine ((by nlinarith : N₁ * r₀ + N₂ * r₀ ^ 2 / 2 ≤ (N₁ + N₂ + 1) * r₀).trans
      (mul_le_mul_of_nonneg_left hr₀_le_d (by positivity))).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hdenom (by positivity)]
    have hd_ge : 4 * K_tilde * (N₁ + N₂ + 1) ≤ denom :=
      (by nlinarith : 4 * K_tilde * (N₁ + N₂ + 1) ≤ 8 * K_tilde * (N₁ + N₂ + 1)).trans
        (le_max_left _ _)
    calc (N₁ + N₂ + 1) * α_tilde * (4 * K_tilde) = α_tilde * (4 * K_tilde * (N₁ + N₂ + 1)) := by
          ring
      _ ≤ α_tilde * denom := mul_le_mul_of_nonneg_left hd_ge hα_tilde.le
  set r : ℝ := r₀ + Cξ + 1
  have hr : 0 < r := by positivity
  set R_tube : ℝ := r + Cξ + 1
  have hR_tube : 0 < R_tube := by positivity
  have hr₀_le_r : r₀ ≤ r := by dsimp [r]; linarith
  obtain ⟨M_f, hM_f0, hM_f_lt, hM_flip⟩ := h2.2 R_tube hR_tube
  have hgap : 0 < α / (2 * K) - M_f := sub_pos.mpr hM_f_lt
  set ε_g : ℝ := (α_tilde / (4 * K_tilde)) * r₀ / 2
  set L_g0 : ℝ := α_tilde / (8 * K_tilde)
  set L_g1 : ℝ := (α / (2 * K) - M_f) / 2
  obtain ⟨δ_g1, hδ_g1, hg_small⟩ := (h4.2.2.2 r hr).2.1 ε_g (by positivity)
  obtain ⟨δ_g2, hδ_g2, hg_lip⟩ := (h4.2.2.2 R_tube hR_tube).2.2 (min L_g0 L_g1) (by positivity)
  set ν₁ : ℝ := min ν₀ (min δ_g1 δ_g2)
  have hν₁_pos : 0 < ν₁ := lt_min h4.1 (lt_min hδ_g1 hδ_g2)
  have hν₁_le : ν₁ ≤ ν₀ := min_le_left _ _
  have hu_shift_in : ∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r₀, u + ξ t ∈ closedBall (0 : E) r :=
    fun t u hu ↦ mem_closedBall_zero_iff.mpr <|
      (norm_add_le _ _).trans (by dsimp [r]; linarith [mem_closedBall_zero_iff.mp hu, hCξ t])
  have hu_shift_tube : ∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r,
      u + ξ t ∈ closedBall (0 : E) R_tube :=
    fun t u hu ↦ mem_closedBall_zero_iff.mpr <|
      (norm_add_le _ _).trans (by dsimp [R_tube]; linarith [mem_closedBall_zero_iff.mp hu, hCξ t])
  have hr_le_R : r ≤ R_tube := by dsimp [R_tube]; linarith
  let H : ℝ → ℝ → E → E := fun ν t u ↦
    (f t (u + ξ t) - f t (ξ t) - B t u) + g t (u + ξ t) ν
  have hH_bound : ∀ ν ∈ Icc 0 ν₁, ∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r₀,
      ‖H ν t u‖ ≤ (α_tilde / (2 * K_tilde)) * r₀ := fun ν hν t u hu ↦ by
    have hu_r : ‖u‖ ≤ r₀ := mem_closedBall_zero_iff.mp hu
    have h2 : N₁ * ‖u‖ ^ 2 ≤ (α_tilde / (8 * K_tilde)) * r₀ :=
      (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg u] : ‖u‖ ^ 2 ≤ r₀ ^ 2) hN₁0).trans
        (by simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right hN₁_r hr₀.le)
    have h4' := hg_small ν ⟨hν.1, hν.2.trans (min_le_min_left ν₀ (min_le_left _ _))⟩
      t _ (hu_shift_in t u hu)
    calc ‖H ν t u‖ ≤ ‖f t (u + ξ t) - f t (ξ t) - B t u‖ + ‖g t (u + ξ t) ν‖ := norm_add_le _ _
      _ ≤ N₁ * ‖u‖ ^ 2 + ε_g := add_le_add (hquad t u hu) h4'
      _ ≤ (α_tilde / (8 * K_tilde)) * r₀ + ε_g := add_le_add h2 le_rfl
      _ = (1 / 4) * ((α_tilde / K_tilde) * r₀) := by dsimp [ε_g]; ring
      _ ≤ (1 / 2) * ((α_tilde / K_tilde) * r₀) :=
          mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (α_tilde / (2 * K_tilde)) * r₀ := by ring
  have hH_lip : ∀ ν ∈ Icc 0 ν₁, ∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r₀, ∀ v ∈ closedBall (0 : E) r₀,
      ‖H ν t u - H ν t v‖ ≤ (3 * α_tilde / (8 * K_tilde)) * ‖u - v‖ :=
    fun ν hν t u hu v hv ↦ by
      have h2 := hg_lip ν ⟨hν.1, hν.2.trans (min_le_min_left ν₀ (min_le_right _ _))⟩
        t (u + ξ t) (hu_shift_tube t u (closedBall_subset_closedBall hr₀_le_r hu))
        (v + ξ t) (hu_shift_tube t v (closedBall_subset_closedBall hr₀_le_r hv))
      rw [add_sub_add_right_eq_sub] at h2
      have hdiff_eq : H ν t u - H ν t v =
          ((f t (u + ξ t) - f t (ξ t) - B t u) - (f t (v + ξ t) - f t (ξ t) - B t v)) +
            (g t (u + ξ t) ν - g t (v + ξ t) ν) := by dsimp [H]; abel
      rw [hdiff_eq]
      calc ‖((f t (u + ξ t) - f t (ξ t) - B t u) - (f t (v + ξ t) - f t (ξ t) - B t v)) +
              (g t (u + ξ t) ν - g t (v + ξ t) ν)‖
          ≤ (N₁ * r₀ + N₂ * r₀ ^ 2 / 2) * ‖u - v‖ + min L_g0 L_g1 * ‖u - v‖ :=
            (norm_add_le _ _).trans (add_le_add (hlip_f₂ t u hu v hv) h2)
        _ ≤ (α_tilde / (4 * K_tilde)) * ‖u - v‖ + L_g0 * ‖u - v‖ := by
            gcongr; exact min_le_left _ _
        _ = (3 * α_tilde / (8 * K_tilde)) * ‖u - v‖ := by dsimp [L_g0]; ring
  have hf_rap_r := h2.1 (closedBall (0 : E) r) (isCompact_closedBall (0 : E) r)
  have hH_rap : ∀ ν ∈ Icc 0 ν₁, ∀ u : ℝ → E, IsRemotelyAlmostPeriodic u →
      (∀ t : ℝ, u t ∈ closedBall (0 : E) r₀) →
      IsRemotelyAlmostPeriodic (fun t ↦ H ν t (u t)) := fun ν hν u hu_rap hu_ball ↦ by
    have hu_sh := hu_rap.add hξ_sol.2
    have hf_sh := hf_rap_r.comp_rap hu_sh fun t ↦ hu_shift_in t (u t) (hu_ball t)
    have hf_xi := hf_rap_r.comp_rap hξ_sol.2 fun t ↦ mem_closedBall_zero_iff.mpr
      (by dsimp [r]; linarith [hCξ t])
    have hg_rap := h4.2.2.1 ν ⟨hν.1, hν.2.trans hν₁_le⟩ (closedBall (0 : E) r)
      (isCompact_closedBall (0 : E) r)
    exact ((hf_sh.sub hf_xi).sub (h3.2.2.1.clm_apply hu_rap)).add
      (hg_rap.comp_rap hu_sh fun t ↦ hu_shift_in t (u t) (hu_ball t))
  have h_equiv_sol : ∀ ν : ℝ, ∀ ψ : ℝ → E,
      (IsRAPSolution (fun t x ↦ A t x + f t x + g t x ν) ψ ∧ ∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r₀) ↔
      (IsRAPSolution (fun t x ↦ (A t + B t) x + H ν t x) (fun t ↦ ψ t - ξ t) ∧
        ∀ t : ℝ, (ψ t - ξ t) ∈ closedBall (0 : E) r₀) := fun ν ψ ↦ by
    constructor
    · rintro ⟨⟨hψ_ode, hψ_rap⟩, hψ_tube⟩
      refine ⟨⟨fun t ↦ ((hψ_ode t).sub (hξ_sol.1 t)).congr_deriv ?_, hψ_rap.sub hξ_sol.2⟩,
        fun t ↦ mem_closedBall_zero_iff.mpr (hψ_tube t)⟩
      simp only [H, add_apply, map_sub, sub_add_cancel]; abel
    · rintro ⟨⟨hu_ode, hu_rap⟩, hu_ball⟩
      have hψ_eq : ψ = fun t ↦ (ψ t - ξ t) + ξ t := by ext t; abel
      refine ⟨⟨fun t ↦ ?_, by rw [hψ_eq]; exact hu_rap.add hξ_sol.2⟩,
        fun t ↦ mem_closedBall_zero_iff.mp (hu_ball t)⟩
      rw [hψ_eq]
      refine ((hu_ode t).add (hξ_sol.1 t)).congr_deriv ?_
      simp only [H, add_apply, map_sub, sub_add_cancel]; abel
  have h_exist_uniq_shifted : ∀ ν ∈ Icc 0 ν₁,
      ∃! u : ℝ → E, IsRAPSolution (fun t x ↦ (A t + B t) x + H ν t x) u ∧
        (∀ t : ℝ, u t ∈ closedBall (0 : E) r₀) := fun ν hν ↦
    existsUnique_rapSol_green_contraction hdQ hAB_rap hr₀ (hH_rap ν hν) (hH_bound ν hν)
      ⟨3 * α_tilde / (8 * K_tilde), by positivity, by
        calc 3 * α_tilde / (8 * K_tilde) = (3 / 8) * (α_tilde / K_tilde) := by ring
          _ < (1 / 2) * (α_tilde / K_tilde) :=
              mul_lt_mul_of_pos_right (by norm_num) (div_pos hα_tilde hK_tilde)
          _ = α_tilde / (2 * K_tilde) := by ring, hH_lip ν hν⟩
  have h_uniq_full : ∀ ν ∈ Icc 0 ν₁, ∀ ψ₁ ψ₂ : ℝ → E,
      IsRAPSolution (fun t x ↦ A t x + f t x + g t x ν) ψ₁ →
      (∀ t : ℝ, ‖ψ₁ t - ξ t‖ ≤ r) →
      IsRAPSolution (fun t x ↦ A t x + f t x + g t x ν) ψ₂ →
      (∀ t : ℝ, ‖ψ₂ t - ξ t‖ ≤ r) → ψ₁ = ψ₂ := fun ν hν ψ₁ ψ₂ hψ₁ hbd₁ hψ₂ hbd₂ ↦ by
    have hψ₁_in : ∀ t : ℝ, ψ₁ t ∈ closedBall (0 : E) R_tube := fun t ↦
      mem_closedBall_zero_iff.mpr <|
        (sub_add_cancel (ψ₁ t) (ξ t) ▸ norm_add_le (ψ₁ t - ξ t) (ξ t)).trans
          (by dsimp [R_tube]; linarith [hbd₁ t, hCξ t])
    have hψ₂_in : ∀ t : ℝ, ψ₂ t ∈ closedBall (0 : E) R_tube := fun t ↦
      mem_closedBall_zero_iff.mpr <|
        (sub_add_cancel (ψ₂ t) (ξ t) ▸ norm_add_le (ψ₂ t - ξ t) (ξ t)).trans
          (by dsimp [R_tube]; linarith [hbd₂ t, hCξ t])
    set M_tot : ℝ := M_f + L_g1
    have hM_tot0 : 0 ≤ M_tot := by dsimp [M_tot, L_g1]; linarith
    have hM_tot_lt : M_tot < α / (2 * K) := by dsimp [M_tot, L_g1]; linarith
    set dF : ℝ → E := fun t ↦ (f t (ψ₁ t) + g t (ψ₁ t) ν) - (f t (ψ₂ t) + g t (ψ₂ t) ν)
    have hdF_lip : ∀ t : ℝ, ‖dF t‖ ≤ M_tot * ‖ψ₁ t - ψ₂ t‖ := fun t ↦ by
      have hfg := (norm_add_le (f t (ψ₁ t) - f t (ψ₂ t)) (g t (ψ₁ t) ν - g t (ψ₂ t) ν)).trans
        (add_le_add (hM_flip t (ψ₁ t) (hψ₁_in t) (ψ₂ t) (hψ₂_in t))
          ((hg_lip ν ⟨hν.1, hν.2.trans (min_le_min_left ν₀ (min_le_right _ _))⟩ t
            (ψ₁ t) (hψ₁_in t) (ψ₂ t) (hψ₂_in t)).trans
            (mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _))))
      simpa only [dF, M_tot, add_sub_add_comm, add_mul] using hfg
    have hdiff_bdd : ∃ B : ℝ, ∀ t : ℝ, ‖ψ₁ t - ψ₂ t‖ ≤ B :=
      ⟨2 * R_tube, fun t ↦ (norm_sub_le _ _).trans (by
        linarith [mem_closedBall_zero_iff.mp (hψ₁_in t), mem_closedBall_zero_iff.mp (hψ₂_in t)])⟩
    have hdF_bdd : ∃ B : ℝ, ∀ t : ℝ, ‖dF t‖ ≤ B :=
      ⟨M_tot * (2 * R_tube), fun t ↦ (hdF_lip t).trans
        (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by
          linarith [mem_closedBall_zero_iff.mp (hψ₁_in t),
            mem_closedBall_zero_iff.mp (hψ₂_in t)])) hM_tot0)⟩
    have hf_rap_R := h2.1 (closedBall (0 : E) R_tube) (isCompact_closedBall (0 : E) R_tube)
    have hg_rap_R := h4.2.2.1 ν ⟨hν.1, hν.2.trans hν₁_le⟩
      (closedBall (0 : E) R_tube) (isCompact_closedBall (0 : E) R_tube)
    have hdF_cont : Continuous dF :=
      (((hf_rap_R.comp_rap hψ₁.2 hψ₁_in).add (hg_rap_R.comp_rap hψ₁.2 hψ₁_in)).sub
        ((hf_rap_R.comp_rap hψ₂.2 hψ₂_in).add (hg_rap_R.comp_rap hψ₂.2 hψ₂_in))).1.1.continuous
    have hdiff_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ ψ₁ s - ψ₂ s) (A t (ψ₁ t - ψ₂ t) + dF t) t :=
      fun t ↦ ((hψ₁.1 t).sub (hψ₂.1 t)).congr_deriv (by simp only [dF, map_sub]; abel)
    have hint_eq := (h1.2.1.isBoundedSol_iff_eq_greenIntegral hdF_cont hdF_bdd).mp
      ⟨hdiff_deriv, hdiff_bdd⟩
    set S : ℝ := ⨆ t : ℝ, ‖ψ₁ t - ψ₂ t‖
    have hS_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖ψ₁ t - ψ₂ t‖) := by
      rcases hdiff_bdd with ⟨B, hB⟩; exact ⟨B, by rintro _ ⟨t, rfl⟩; exact hB t⟩
    have hS_nonneg : 0 ≤ S := le_ciSup_of_le hS_bdd 0 (norm_nonneg _)
    have hS_ge : ∀ t : ℝ, ‖ψ₁ t - ψ₂ t‖ ≤ S := fun t ↦ le_ciSup hS_bdd t
    have hdF_S : ∀ t : ℝ, ‖dF t‖ ≤ M_tot * S := fun t ↦
      (hdF_lip t).trans (mul_le_mul_of_nonneg_left (hS_ge t) hM_tot0)
    have hS_le : S ≤ (2 * K * M_tot / α) * S := ciSup_le fun t ↦ by
      calc ‖ψ₁ t - ψ₂ t‖ = ‖∫ s : ℝ, greenKernel A P t s (dF s)‖ := by rw [congrFun hint_eq t]
        _ ≤ (2 * K / α) * (M_tot * S) :=
            h1.2.1.norm_integral_greenKernel_apply_le (mul_nonneg hM_tot0 hS_nonneg) hdF_S t
        _ = (2 * K * M_tot / α) * S := by ring
    have hratio : 2 * K * M_tot / α < 1 := by
      rw [div_lt_one h1.2.1.rate_pos]
      have hmul := mul_lt_mul_of_pos_left hM_tot_lt (by positivity [h1.2.1.const_pos] : 0 < 2 * K)
      have hrhs : 2 * K * (α / (2 * K)) = α := by field_simp [h1.2.1.const_pos.ne']
      linarith
    have hS0 : S = 0 := by
      by_contra hne
      have hS_pos : 0 < S := lt_of_le_of_ne hS_nonneg (Ne.symm hne)
      linarith [mul_lt_mul_of_pos_right hratio hS_pos]
    ext t
    exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hS_ge t).trans_eq hS0))
  refine ⟨r, hr, ν₁, ⟨hν₁_pos, hν₁_le⟩, fun ν hν ↦ ?_, fun ψ hψ ↦ ?_⟩
  · obtain ⟨u, hu_prop, hu_uniq⟩ := h_exist_uniq_shifted ν hν
    refine ⟨fun t ↦ u t + ξ t, ?_, fun ψ' ⟨hψ'_sol, hψ'_bd⟩ ↦ ?_⟩
    · have h_in := (h_equiv_sol ν (fun t ↦ u t + ξ t)).mpr
        (by simpa only [add_sub_cancel_right] using hu_prop)
      exact ⟨h_in.1, fun t ↦ (h_in.2 t).trans hr₀_le_r⟩
    · exact h_uniq_full ν hν ψ' (fun t ↦ u t + ξ t) hψ'_sol hψ'_bd
        ((h_equiv_sol ν (fun t ↦ u t + ξ t)).mpr
          (by simpa only [add_sub_cancel_right] using hu_prop)).1
        fun t ↦ ((h_equiv_sol ν (fun t ↦ u t + ξ t)).mpr
          (by simpa only [add_sub_cancel_right] using hu_prop)).2 t |>.trans hr₀_le_r
  · have hu_small : ∀ ν ∈ Icc 0 ν₁, ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r₀ := fun ν hν t ↦ by
      obtain ⟨u, hu_prop, _⟩ := h_exist_uniq_shifted ν hν
      have h_eq := h_uniq_full ν hν (ψ ν) (fun s ↦ u s + ξ s) (hψ ν hν).1 (hψ ν hν).2
        ((h_equiv_sol ν (fun s ↦ u s + ξ s)).mpr
          (by simpa only [add_sub_cancel_right] using hu_prop)).1
        fun s ↦ ((h_equiv_sol ν (fun s ↦ u s + ξ s)).mpr
          (by simpa only [add_sub_cancel_right] using hu_prop)).2 s |>.trans hr₀_le_r
      rw [h_eq]; simpa only [add_sub_cancel_right] using mem_closedBall_zero_iff.mp (hu_prop.2 t)
    have h_diff_bound : ∀ ν ∈ Icc 0 ν₁, ∀ ν' ∈ Icc 0 ν₁,
        ∀ η : ℝ, (∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖g t x ν - g t x ν'‖ ≤ η) →
        ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ (8 * K_tilde / α_tilde) * η := by
      intro ν hν ν' hν' η hη
      set u := fun t ↦ ψ ν t - ξ t
      set u' := fun t ↦ ψ ν' t - ξ t
      obtain ⟨⟨hu_ode, hu_rap⟩, hu_ball⟩ := (h_equiv_sol ν (ψ ν)).mp ⟨(hψ ν hν).1, hu_small ν hν⟩
      obtain ⟨⟨hu'_ode, hu'_rap⟩, hu'_ball⟩ :=
        (h_equiv_sol ν' (ψ ν')).mp ⟨(hψ ν' hν').1, hu_small ν' hν'⟩
      have hcu := hH_rap ν hν u hu_rap hu_ball
      have hcu' := hH_rap ν' hν' u' hu'_rap hu'_ball
      have hu_eq := (hdQ.isRAPSol_iff_eq_greenIntegral hAB_rap hcu).mp ⟨hu_ode, hu_rap⟩
      have hu'_eq := (hdQ.isRAPSol_iff_eq_greenIntegral hAB_rap hcu').mp ⟨hu'_ode, hu'_rap⟩
      set S : ℝ := ⨆ t : ℝ, ‖u t - u' t‖
      have hS_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖u t - u' t‖) := ⟨2 * r₀, by
        rintro _ ⟨t, rfl⟩
        exact (norm_sub_le _ _).trans
          (by linarith [mem_closedBall_zero_iff.mp (hu_ball t),
            mem_closedBall_zero_iff.mp (hu'_ball t)])⟩
      have hS_nonneg : 0 ≤ S := le_ciSup_of_le hS_bdd 0 (norm_nonneg _)
      have hS_ge : ∀ t : ℝ, ‖u t - u' t‖ ≤ S := fun t ↦ le_ciSup hS_bdd t
      have hη_nonneg : 0 ≤ η := (norm_nonneg _).trans
        (hη 0 0 (mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hr.le)))
      have hS_le : S ≤ (3 / 4) * S + (2 * K_tilde / α_tilde) * η := ciSup_le fun t ↦ by
        have hiu := hdQ.integrable_greenKernel_apply hcu.1.1.continuous hcu.1.2 t
        have hiu' := hdQ.integrable_greenKernel_apply hcu'.1.1.continuous hcu'.1.2 t
        have hdiff_int : u t - u' t =
            ∫ s : ℝ, greenKernel (fun r ↦ A r + B r) Q t s (H ν s (u s) - H ν' s (u' s)) := by
          have h1 : u t - u' t =
              (∫ s : ℝ, greenKernel (fun r ↦ A r + B r) Q t s (H ν s (u s))) -
                (∫ s : ℝ, greenKernel (fun r ↦ A r + B r) Q t s (H ν' s (u' s))) := by
            dsimp only [u, u']
            rw [congrFun hu_eq t, congrFun hu'_eq t]
          rw [h1, ← integral_sub hiu hiu']
          exact integral_congr_ae (Eventually.of_forall fun s ↦ by dsimp only; rw [map_sub])
        rw [hdiff_int]
        have hH_split : ∀ s : ℝ, ‖H ν s (u s) - H ν' s (u' s)‖ ≤
            (3 * α_tilde / (8 * K_tilde)) * S + η := fun s ↦ by
          have h1 := hH_lip ν hν s (u s) (hu_ball s) (u' s) (hu'_ball s)
          have h2 : ‖H ν s (u' s) - H ν' s (u' s)‖ ≤ η := by
            rw [show H ν s (u' s) - H ν' s (u' s) = g s (u' s + ξ s) ν - g s (u' s + ξ s) ν' by
              dsimp [H]; abel]
            exact hη s _ (hu_shift_in s (u' s) (hu'_ball s))
          exact (norm_sub_le_norm_sub_add_norm_sub _ (H ν s (u' s)) _).trans
            ((add_le_add h1 h2).trans (by gcongr; exact hS_ge s))
        calc ‖∫ s : ℝ, greenKernel (fun r ↦ A r + B r) Q t s (H ν s (u s) - H ν' s (u' s))‖
            ≤ (2 * K_tilde / α_tilde) * ((3 * α_tilde / (8 * K_tilde)) * S + η) :=
              hdQ.norm_integral_greenKernel_apply_le (by positivity) hH_split t
          _ = (3 / 4) * S + (2 * K_tilde / α_tilde) * η := by
              field_simp [hα_tilde.ne', hK_tilde.ne']; ring
      have hS_final : S ≤ (8 * K_tilde / α_tilde) * η := by
        have h4 : (8 * K_tilde / α_tilde) * η = 4 * ((2 * K_tilde / α_tilde) * η) := by ring
        linarith
      intro t
      rw [show ψ ν t - ψ ν' t = u t - u' t by dsimp [u, u']; abel]
      exact (hS_ge t).trans hS_final
    constructor
    · intro ε hε
      set η : ℝ := ε * α_tilde / (8 * K_tilde)
      obtain ⟨δ, hδ, hg_δ⟩ := (h4.2.2.2 r hr).2.1 η (by positivity)
      refine ⟨δ, hδ, fun ν hν t ↦ ?_⟩
      have h0_mem : (0 : ℝ) ∈ Icc 0 ν₁ := ⟨le_rfl, hν₁_pos.le⟩
      have hν_in : ν ∈ Icc 0 ν₁ := ⟨hν.1, hν.2.trans (min_le_left _ _)⟩
      have hψ0_eq : ψ 0 = ξ := by
        obtain ⟨_, _, huniq⟩ := h_exist_uniq_shifted 0 h0_mem
        have h1 := huniq (fun t ↦ ψ 0 t - ξ t)
          ((h_equiv_sol 0 (ψ 0)).mp ⟨(hψ 0 h0_mem).1, hu_small 0 h0_mem⟩)
        have h0_sol : IsRAPSolution (fun t x ↦ (A t + B t) x + H 0 t x) 0 ∧
            (∀ t : ℝ, (0 : E) ∈ closedBall (0 : E) r₀) := by
          refine ⟨⟨fun t ↦ ?_, isRemotelyAlmostPeriodic_const (0 : E)⟩, fun _ ↦
            mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hr₀.le)⟩
          have hH0 : H 0 t 0 = 0 := by
            dsimp [H]; simp only [zero_add, map_zero, sub_self, h4.2.1 t (ξ t), add_zero]
          change HasDerivAt (fun _ : ℝ ↦ (0 : E)) ((A t + B t) (0 : E) + H 0 t 0) t
          simpa only [map_zero, hH0, add_zero] using hasDerivAt_const t (0 : E)
        ext t
        exact sub_eq_zero.mp (congrFun (h1.trans (huniq 0 h0_sol).symm) t)
      rw [← hψ0_eq]
      have hg_diff0 : ∀ s : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖g s x ν - g s x 0‖ ≤ η :=
        fun s x hx ↦ by
          rw [h4.2.1 s x, sub_zero]
          exact hg_δ ν ⟨hν.1, hν.2.trans (min_le_min_right δ hν₁_le)⟩ s x hx
      exact (h_diff_bound ν hν_in 0 h0_mem η hg_diff0 t).trans_eq
        (by dsimp [η]; field_simp [hα_tilde.ne', hK_tilde.ne'])
    · intro hg_uc ν' hν' ε hε
      set η_g : ℝ := ε * α_tilde / (8 * K_tilde)
      obtain ⟨δ, hδ, hg_δ⟩ := hg_uc η_g (by positivity)
      refine ⟨δ, hδ, fun ν hν hdist t ↦
        (h_diff_bound ν hν ν' hν' η_g (hg_δ ν hν ν' hν' hdist) t).trans_eq
          (by dsimp [η_g]; field_simp [hα_tilde.ne', hK_tilde.ne'])⟩

omit [CompleteSpace E] in
/-- Linear-in-parameter perturbations `g(t, x, ν) = ν • g₀(t, x)` satisfy `HypothesisH4` whenever
`g₀` is uniformly remotely almost periodic on compact sets and bounded and Lipschitz on closed
balls. -/
theorem hypothesisH4_of_linear_smul {g₀ : ℝ → E → E} {ν₀ : ℝ} (hν₀ : 0 < ν₀)
    (hg₀_rap : ∀ K₀ : Set E, IsCompact K₀ → IsUniformlyRAPOn K₀ g₀)
    (hg₀_lip : ∀ r : ℝ, 0 < r →
      (∃ B : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖g₀ t x‖ ≤ B) ∧
      (∃ L : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
        ‖g₀ t x - g₀ t y‖ ≤ L * ‖x - y‖)) :
    HypothesisH4 (fun t x ν ↦ ν • g₀ t x) ν₀ := by
  refine ⟨hν₀, fun t x ↦ zero_smul ℝ _, fun ν _ K₀ hK₀ ↦ (hg₀_rap K₀ hK₀).const_smul ν,
    fun r hr ↦ ?_⟩
  rcases hg₀_lip r hr with ⟨⟨B, hB⟩, ⟨L₀, hL₀⟩⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB 0 0 (mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hr.le)))
  set L : ℝ := max L₀ 0
  have hL_pos : 0 ≤ L := le_max_right _ _
  have hL : ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖g₀ t x - g₀ t y‖ ≤ L * ‖x - y‖ := fun t x hx y hy ↦
    (hL₀ t x hx y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  refine ⟨fun ν hν ↦ ⟨ν * B, fun t x hx ↦ ?_⟩,
    fun ε hε ↦ ⟨ε / (B + 1), by positivity, fun ν hν t x hx ↦ ?_⟩,
    fun ε hε ↦ ⟨ε / (L + 1), by positivity, fun ν hν t x hx y hy ↦ ?_⟩⟩
  · dsimp only
    rw [norm_smul, Real.norm_of_nonneg hν.1]
    exact mul_le_mul_of_nonneg_left (hB t x hx) hν.1
  · dsimp only
    rw [norm_smul, Real.norm_of_nonneg hν.1]
    refine (mul_le_mul (hν.2.trans (min_le_right _ _)) (hB t x hx) (norm_nonneg _)
      (by positivity)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  · dsimp only
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hν.1]
    refine ((mul_le_mul_of_nonneg_left (hL t x hx y hy) hν.1).trans
      (mul_le_mul_of_nonneg_right (hν.2.trans (min_le_right _ _))
        (mul_nonneg hL_pos (norm_nonneg _)))).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

omit [CompleteSpace E] in
/-- Perturbed existence, uniqueness, and automatic uniform continuity in `ν` for linear-in-parameter
perturbations `x'(t) = A(t) x(t) + f(t, x(t)) + ν • g₀(t, x(t))`. -/
theorem perturbed_rap_linear_in_nu [FiniteDimensional ℝ E]
    {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {f g₀ : ℝ → E → E} {ν₀ : ℝ} {ξ : ℝ → E}
    (hξ_sol : IsRAPSolution (fun t x ↦ A t x + f t x) ξ) (hν₀ : 0 < ν₀)
    (h1 : HypothesisH1 A α K P) (h2 : HypothesisH2 f α K) (h3 : HypothesisH3 f ξ α K)
    (hg₀_rap : ∀ K₀ : Set E, IsCompact K₀ → IsUniformlyRAPOn K₀ g₀)
    (hg₀_lip : ∀ r : ℝ, 0 < r →
      (∃ B : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖g₀ t x‖ ≤ B) ∧
      (∃ L : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
        ‖g₀ t x - g₀ t y‖ ≤ L * ‖x - y‖)) :
    ∃ r > 0, ∃ ν₁ ∈ Ioc 0 ν₀,
      (∀ ν ∈ Icc 0 ν₁, ∃! ψ : ℝ → E,
        IsRAPSolution (fun t x ↦ A t x + f t x + ν • g₀ t x) ψ ∧
        (∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r)) ∧
      (∀ ψ : ℝ → ℝ → E,
        (∀ ν ∈ Icc 0 ν₁, IsRAPSolution (fun t x ↦ A t x + f t x + ν • g₀ t x) (ψ ν) ∧
          (∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r)) →
        (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₁ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) ∧
        (∀ ν' ∈ Icc 0 ν₁, ∀ ε > 0, ∃ η > 0, ∀ ν ∈ Icc 0 ν₁, |ν - ν'| < η →
          ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ ε)) := by
  obtain ⟨r, hr, ν₁, hν₁, hex, hcont⟩ := perturbed_rap_existence_uniqueness hξ_sol h1 h2 h3
    (hypothesisH4_of_linear_smul hν₀ hg₀_rap hg₀_lip)
  refine ⟨r, hr, ν₁, hν₁, hex, fun ψ hψ ↦ ?_⟩
  obtain ⟨hlim, hc⟩ := hcont ψ hψ
  refine ⟨hlim, hc fun ε hε ↦ ?_⟩
  rcases (hg₀_lip r hr).1 with ⟨B, hB⟩
  have hB0 : 0 ≤ B := (norm_nonneg _).trans
    (hB 0 0 (mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hr.le)))
  refine ⟨ε / (B + 1), by positivity, fun ν₁' _ ν₂' _ hdist t x hx ↦ ?_⟩
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  refine (mul_le_mul hdist.le (hB t x hx) (norm_nonneg _) (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith

omit [CompleteSpace E] in
/-- Forced-matrix perturbation theorem under `(H.1')` and `(H.2)`–`(H.4)`: for a remotely almost
periodic solution `ξ` of `z' = A₀(t) z + f(t, z)`, there exist `r > 0` and `ν₁ ∈ (0, ν₀]` such that
`x'(t) = A_ν(t) x(t) + f(t, x(t)) + g(t, x(t), ν)` admits a unique remotely almost periodic
solution `ψ ν` in the `r`-tube around `ξ` for all `ν ∈ [0, ν₁]`, with `lim_{ν → 0⁺} ‖ψ ν - ξ‖_∞ = 0`
and uniform continuity in `ν` whenever `(t, x, ν) ↦ A_ν(t) x + g(t, x, ν)` is uniformly continuous
in `ν` on `ℝ × closedBall 0 r × [0, ν₁]`. -/
theorem perturbed_rap_forced_matrix [FiniteDimensional ℝ E]
    {A : ℝ → ℝ → E →L[ℝ] E} {A₀ : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {f : ℝ → E → E} {g : ℝ → E → ℝ → E} {ν₀ : ℝ} {ξ : ℝ → E}
    (hξ_sol : IsRAPSolution (fun t x ↦ A₀ t x + f t x) ξ)
    (h1' : HypothesisH1Prime A A₀ α K P ν₀) (h2 : HypothesisH2 f α K)
    (h3 : HypothesisH3 f ξ α K) (h4 : HypothesisH4 g ν₀) :
    ∃ r > 0, ∃ ν₁ ∈ Ioc 0 ν₀,
      (∀ ν ∈ Icc 0 ν₁, ∃! ψ : ℝ → E,
        IsRAPSolution (fun t x ↦ A ν t x + f t x + g t x ν) ψ ∧
        (∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r)) ∧
      (∀ ψ : ℝ → ℝ → E,
        (∀ ν ∈ Icc 0 ν₁, IsRAPSolution (fun t x ↦ A ν t x + f t x + g t x ν) (ψ ν) ∧
          (∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r)) →
        (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₁ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) ∧
        ((∀ ε > 0, ∃ η > 0, ∀ ν₁' ∈ Icc 0 ν₁, ∀ ν₂' ∈ Icc 0 ν₁, |ν₁' - ν₂'| < η →
            ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
              ‖(A ν₁' t x + g t x ν₁') - (A ν₂' t x + g t x ν₂')‖ ≤ ε) →
          ∀ ν' ∈ Icc 0 ν₁, ∀ ε > 0, ∃ η > 0, ∀ ν ∈ Icc 0 ν₁, |ν - ν'| < η →
            ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ ε)) := by
  let g_eff : ℝ → E → ℝ → E := fun t x ν ↦ (A ν t - A₀ t) x + g t x ν
  have hA0 : ∀ t : ℝ, A 0 t = A₀ t := fun t ↦ sub_eq_zero.mp <| norm_le_zero_iff.mp <|
    le_of_forall_pos_le_add fun ε hε ↦ by
      rw [zero_add]
      obtain ⟨δ, hδ, hA_δ⟩ := h1'.2.2 ε hε
      exact hA_δ 0 ⟨le_rfl, le_min h4.1.le hδ.le⟩ t
  have hg_eff_eq : ∀ t : ℝ, ∀ x : E, ∀ ν : ℝ,
      A ν t x + f t x + g t x ν = A₀ t x + f t x + g_eff t x ν := fun t x ν ↦ by
    dsimp only [g_eff]; rw [sub_apply]; abel
  have hA_diff_rap : ∀ ν ∈ Icc 0 ν₀, IsRemotelyAlmostPeriodic (fun t ↦ A ν t - A₀ t) :=
    fun ν hν ↦ (h1'.2.1 ν hν).sub h1'.1.1
  have hg_eff_H4 : HypothesisH4 g_eff ν₀ := by
    refine ⟨h4.1, fun t x ↦ by
        dsimp only [g_eff]; rw [hA0 t, sub_self, zero_apply, h4.2.1, zero_add],
      fun ν hν K₀ hK₀ ↦ ((hA_diff_rap ν hν).isUniformlyRAPOn_apply hK₀.isBounded).add
        (h4.2.2.1 ν hν K₀ hK₀), fun r hr ↦ ⟨fun ν hν ↦ ?_, fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩⟩
    · rcases (hA_diff_rap ν hν).1.exists_nonneg_bound with ⟨MA, hMA0, hMA⟩
      rcases (h4.2.2.2 r hr).1 ν hν with ⟨Bg, hBg⟩
      refine ⟨MA * r + Bg, fun t x hx ↦ (norm_add_le _ _).trans ?_⟩
      exact add_le_add (((A ν t - A₀ t).le_opNorm x).trans
        (mul_le_mul (hMA t) (mem_closedBall_zero_iff.mp hx) (norm_nonneg _) hMA0)) (hBg t x hx)
    · obtain ⟨δ₁, hδ₁, hA_δ⟩ := h1'.2.2 (ε / (2 * r)) (by positivity)
      obtain ⟨δ₂, hδ₂, hg_δ⟩ := (h4.2.2.2 r hr).2.1 (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ν hν t x hx ↦ (norm_add_le _ _).trans ?_⟩
      have hAx : ‖(A ν t - A₀ t) x‖ ≤ ε / 2 :=
        (((A ν t - A₀ t).le_opNorm x).trans
          (mul_le_mul (hA_δ ν ⟨hν.1, hν.2.trans (min_le_min_left ν₀ (min_le_left _ _))⟩ t)
            (mem_closedBall_zero_iff.mp hx) (norm_nonneg _) (by positivity))).trans_eq
          (by field_simp [hr.ne'])
      exact (add_le_add hAx
        (hg_δ ν ⟨hν.1, hν.2.trans (min_le_min_left ν₀ (min_le_right _ _))⟩ t x hx)).trans_eq
        (add_halves ε)
    · obtain ⟨δ₁, hδ₁, hA_δ⟩ := h1'.2.2 (ε / 2) (half_pos hε)
      obtain ⟨δ₂, hδ₂, hg_δ⟩ := (h4.2.2.2 r hr).2.2 (ε / 2) (half_pos hε)
      refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun ν hν t x hx y hy ↦ ?_⟩
      rw [show g_eff t x ν - g_eff t y ν =
          (A ν t - A₀ t) (x - y) + (g t x ν - g t y ν) by dsimp only [g_eff]; rw [map_sub]; abel]
      refine (norm_add_le _ _).trans ((add_le_add
        (((A ν t - A₀ t).le_opNorm _).trans (mul_le_mul_of_nonneg_right
          (hA_δ ν ⟨hν.1, hν.2.trans (min_le_min_left ν₀ (min_le_left _ _))⟩ t) (norm_nonneg _)))
        (hg_δ ν ⟨hν.1, hν.2.trans (min_le_min_left ν₀ (min_le_right _ _))⟩ t x hx y hy)).trans_eq
        (by ring))
  obtain ⟨r, hr, ν₁, hν₁, h_exist, h_cont⟩ :=
    perturbed_rap_existence_uniqueness hξ_sol h1'.1 h2 h3 hg_eff_H4
  refine ⟨r, hr, ν₁, hν₁, fun ν hν ↦ by simpa only [hg_eff_eq] using h_exist ν hν, fun ψ hψ ↦ ?_⟩
  obtain ⟨hlim, hcont'⟩ := h_cont ψ fun ν hν ↦ by simpa only [← hg_eff_eq] using hψ ν hν
  refine ⟨hlim, fun huc ↦ hcont' fun ε hε ↦ ?_⟩
  obtain ⟨η, hη, huc_η⟩ := huc ε hε
  refine ⟨η, hη, fun ν₁' hν₁' ν₂' hν₂' hdist t x hx ↦ ?_⟩
  rw [show g_eff t x ν₁' - g_eff t x ν₂' = (A ν₁' t x + g t x ν₁') - (A ν₂' t x + g t x ν₂') by
    dsimp only [g_eff]; rw [sub_apply, sub_apply]; abel]
  exact huc_η ν₁' hν₁' ν₂' hν₂' hdist t x hx

end MainTheorems

/-! ### 5. Discontinuity counterexample and planar non-vacuity witness -/

section ExamplesAndCounterexamples

private noncomputable def scalarJumpCoeff (ν : ℝ) : ℝ :=
  -(1 + @ite ℝ (∃ q : ℚ, (q : ℝ) = ν) (Classical.propDecidable _) (ν ^ 2) 0)

/-- Scalar counterexample showing that under `(H.1')` and `(H.2)`–`(H.4)`, uniform continuity of
`(t, x, ν) ↦ g(t, x, ν)` alone does not imply continuity of `ν ↦ ψ ν` on `[0, ν₁]` when `ν ↦ A ν`
is discontinuous away from `0`: for `A_ν(t) = -(1 + 1_ℚ(ν) ν²) id`, `A₀(t) = -id`, `f = 0`,
`g(t, x, ν) = ν`, and `ξ = 0`, all hypotheses hold, yet for every `r > 0` and `ν₁ ∈ (0, 1]`, any
family `ψ` of `RAP` solutions in the `r`-tube fails to be continuous on `[0, ν₁]`. -/
theorem counterexample_forced_matrix_discontinuous_in_nu :
    ∃ (A : ℝ → ℝ → ℝ →L[ℝ] ℝ) (A₀ : ℝ → ℝ →L[ℝ] ℝ) (α K : ℝ) (P : ℝ →L[ℝ] ℝ)
      (f : ℝ → ℝ → ℝ) (g : ℝ → ℝ → ℝ → ℝ) (ν₀ : ℝ) (ξ : ℝ → ℝ),
      IsRAPSolution (fun t x ↦ A₀ t x + f t x) ξ ∧
      HypothesisH1Prime A A₀ α K P ν₀ ∧
      HypothesisH2 f α K ∧ HypothesisH3 f ξ α K ∧ HypothesisH4 g ν₀ ∧
      UniformContinuous (fun p : ℝ × ℝ × Icc 0 ν₀ ↦ g p.1 p.2.1 p.2.2.1) ∧
      ∀ r > 0, ∀ ν₁ ∈ Ioc 0 ν₀, ∀ ψ : ℝ → ℝ → ℝ,
        (∀ ν ∈ Icc 0 ν₁, IsRAPSolution (fun t x ↦ A ν t x + f t x + g t x ν) (ψ ν) ∧
          (∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r)) →
        ¬ ContinuousOn (fun ν ↦ ψ ν 0) (Icc 0 ν₁) := by
  let A₀ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ
  let A : ℝ → ℝ → ℝ →L[ℝ] ℝ := fun ν _ ↦ scalarJumpCoeff ν • ContinuousLinearMap.id ℝ ℝ
  let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  let g : ℝ → ℝ → ℝ → ℝ := fun _ _ ν ↦ ν
  have hA₀_cont : Continuous A₀ := continuous_const
  have hΦ : ∀ t s x : ℝ, fundamentalOp A₀ t (fundamentalOpInv A₀ s x) =
      Real.exp (-(t - s)) * x := fun t s x ↦ by
    have hderiv : ∀ τ : ℝ, HasDerivAt (fun τ ↦ Real.exp (-(τ - s)) * x)
        (A₀ τ (Real.exp (-(τ - s)) * x)) τ := fun τ ↦ by
      have h := ((Real.hasDerivAt_exp (-(τ - s))).comp τ
        ((hasDerivAt_id τ).sub_const s).neg).mul_const x
      exact h.congr_deriv (by simp [A₀])
    have heq := eq_fundamentalOp_of_hasDerivAt hA₀_cont hderiv t s
    simpa only [sub_self, neg_zero, Real.exp_zero, one_mul] using heq.symm
  have hdA₀ : HasExpDichotomy A₀ 1 1 P := by
    refine ⟨one_pos, one_pos, by rw [IsIdempotentElem]; ext; simp [P], hA₀_cont,
      fun t s _ ↦ ?_, fun t s _ ↦ ?_⟩
    · rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg zero_le_one (Real.exp_nonneg _))]
      intro x
      dsimp [P]
      rw [hΦ t s x, abs_mul, abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul]
    · have h0 : (fundamentalOp A₀ t).comp ((ContinuousLinearMap.id ℝ ℝ - P).comp
          (fundamentalOpInv A₀ s)) = 0 := by ext; simp [P]
      rw [h0, norm_zero]
      exact mul_nonneg zero_le_one (Real.exp_nonneg _)
  have h1 : HypothesisH1 A₀ 1 1 P :=
    ⟨isRemotelyAlmostPeriodic_const _, hdA₀,
      hdA₀.isIntegrableBiRAP_greenKernel_of_rap (isRemotelyAlmostPeriodic_const _)⟩
  have h1' : HypothesisH1Prime A A₀ 1 1 P 1 := by
    refine ⟨h1, fun ν _ ↦ isRemotelyAlmostPeriodic_const _, fun ε hε ↦
      ⟨min 1 ε, lt_min one_pos hε, fun ν hν t ↦ ?_⟩⟩
    have hν1 : ν ≤ 1 := hν.2.trans (min_le_left _ _)
    have hνε : ν ≤ ε := hν.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [ContinuousLinearMap.opNorm_le_iff hε.le]
    intro x
    have hval : |scalarJumpCoeff ν + 1| ≤ ε := by
      dsimp [scalarJumpCoeff]
      split_ifs
      · rw [show -(1 + ν ^ 2) + 1 = -(ν ^ 2) by ring, abs_neg, abs_of_nonneg (sq_nonneg ν)]
        nlinarith [hν.1]
      · simp [hε.le]
    calc ‖(A ν t - A₀ t) x‖ = |(scalarJumpCoeff ν + 1) * x| := by
          simp [A, A₀, Real.norm_eq_abs, add_mul]
      _ = |scalarJumpCoeff ν + 1| * ‖x‖ := by rw [abs_mul, Real.norm_eq_abs]
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hval (norm_nonneg x)
  have h2 : HypothesisH2 f 1 1 :=
    ⟨fun K₀ _ ↦ (isRemotelyAlmostPeriodic_const (0 : ℝ)).isUniformlyRAPOn_const_snd K₀,
      fun _ _ ↦ ⟨1 / 4, by norm_num, by norm_num, fun _ _ _ _ _ ↦ by
        simp only [f, sub_self, norm_zero]; positivity⟩⟩
  have h3 : HypothesisH3 f 0 1 1 := by
    have hf' : ∀ t : ℝ, fderiv ℝ (f t) = 0 := fun _ ↦ funext fun _ ↦ fderiv_const_apply 0
    have hf'' : ∀ t : ℝ, fderiv ℝ (fderiv ℝ (f t)) = 0 := fun t ↦ by
      rw [hf' t]; exact funext fun _ ↦ fderiv_const_apply 0
    refine ⟨fun _ ↦ contDiff_const, fun _ _ ↦ ⟨⟨0, fun t _ _ ↦ by simp [hf'' t]⟩,
      ⟨0, fun t _ _ _ _ ↦ by simp [hf'' t]⟩⟩, ?_, ?_⟩
    · have h0_eq : (fun t : ℝ ↦ fderiv ℝ (f t) ((0 : ℝ → ℝ) t)) = fun _ ↦ 0 :=
        funext fun t ↦ by simp [hf' t]
      rw [h0_eq]; exact isRemotelyAlmostPeriodic_const 0
    · simp only [hf', Pi.zero_apply, norm_zero, ciSup_const]; norm_num
  have h4 : HypothesisH4 g 1 := by
    simpa only [g, smul_eq_mul, mul_one] using
      hypothesisH4_of_linear_smul (E := ℝ) (g₀ := fun _ _ ↦ 1) one_pos
        (fun K₀ _ ↦ (isRemotelyAlmostPeriodic_const (1 : ℝ)).isUniformlyRAPOn_const_snd K₀)
        (fun _ _ ↦ ⟨⟨1, fun _ _ _ ↦ by norm_num⟩, ⟨0, fun _ _ _ _ _ ↦ by simp⟩⟩)
  have hξ : IsRAPSolution (fun t x ↦ A₀ t x + f t x) 0 :=
    ⟨fun t ↦ by simp [A₀, f], isRemotelyAlmostPeriodic_const (0 : ℝ)⟩
  refine ⟨A, A₀, 1, 1, P, f, g, 1, 0, hξ, h1', h2, h3, h4,
    uniformContinuous_subtype_val.comp (uniformContinuous_snd.comp uniformContinuous_snd), ?_⟩
  intro r hr ν₁ hν₁ ψ hψ hcont_on
  have hψ_val : ∀ ν ∈ Icc 0 ν₁, ψ ν 0 = ν / (-scalarJumpCoeff ν) := fun ν hν ↦ by
    set c : ℝ := -scalarJumpCoeff ν
    have hc1 : 1 ≤ c := by
      dsimp [c, scalarJumpCoeff]; rw [neg_neg]; split_ifs <;> nlinarith [sq_nonneg ν]
    let w : ℝ → ℝ := fun t ↦ Real.exp (c * t) * (ψ ν t - ν / c)
    have hw_deriv : ∀ t : ℝ, HasDerivAt w 0 t := fun t ↦ by
      have h1_d : HasDerivAt (fun s ↦ Real.exp (c * s)) (c * Real.exp (c * t)) t :=
        ((Real.hasDerivAt_exp (c * t)).comp t ((hasDerivAt_id t).const_mul c)).congr_deriv (by ring)
      have h2_d : HasDerivAt (fun s ↦ ψ ν s - ν / c) (-c * ψ ν t + ν) t := by
        have := ((hψ ν hν).1.1 t).sub_const (ν / c)
        exact this.congr_deriv (by simp [A, f, g, c])
      exact (h1_d.mul h2_d).congr_deriv (by field_simp [(by linarith : c ≠ 0)]; ring)
    have hw_const : ∀ t : ℝ, w t = w 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun s ↦ (hw_deriv s).differentiableAt)
        (fun s ↦ (hw_deriv s).deriv) t 0
    suffices h0 : ψ ν 0 - ν / c = 0 by linarith
    by_contra hne
    set d : ℝ := |ψ ν 0 - ν / c|
    have hd : 0 < d := abs_pos.mpr hne
    set S : ℝ := max 0 (Real.log ((r + 2) / d) + 1)
    have hS0 : 0 ≤ S := le_max_left _ _
    have hlog : Real.log ((r + 2) / d) < S :=
      (lt_add_of_pos_right _ zero_lt_one).trans_le (le_max_right _ _)
    have hexpS : (r + 2) / d < Real.exp S :=
      (Real.log_lt_iff_lt_exp (by positivity)).mp hlog
    have hr2_lt : r + 2 < Real.exp S * d := (div_lt_iff₀ hd).mp hexpS
    have hwS : d = Real.exp (c * (-S)) * |ψ ν (-S) - ν / c| := by
      have := congrArg abs (hw_const (-S)).symm
      simpa only [w, mul_zero, Real.exp_zero, one_mul, abs_mul, abs_of_pos (Real.exp_pos _), d]
        using this
    have hν_le1 : ν ≤ 1 := hν.2.trans hν₁.2
    have hνc : |ν / c| ≤ 1 := by
      rw [abs_of_nonneg (div_nonneg hν.1 (by linarith))]
      exact (div_le_one (by linarith)).mpr (by linarith)
    have hψ_le : |ψ ν (-S) - ν / c| ≤ r + 1 := by
      have h_abs : |ψ ν (-S)| ≤ r := by simpa [Real.norm_eq_abs] using (hψ ν hν).2 (-S)
      linarith [abs_sub (ψ ν (-S)) (ν / c)]
    have hexp_le : Real.exp (c * (-S)) ≤ Real.exp (-S) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hd_le : Real.exp S * d ≤ r + 1 := by
      calc Real.exp S * d = d * Real.exp S := mul_comm _ _
        _ ≤ (Real.exp (-S) * (r + 1)) * Real.exp S := by
            rw [hwS]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hexp_le hψ_le (abs_nonneg _) (Real.exp_nonneg _)) (Real.exp_pos S).le
        _ = (Real.exp (-S) * Real.exp S) * (r + 1) := by ring
        _ = r + 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    linarith
  let m : ℕ := ⌊2 / ν₁⌋₊ + 3
  have hm_pos : (0 : ℝ) < m := by positivity
  set ν' : ℝ := 1 / (m : ℝ)
  have hν'_pos : 0 < ν' := by positivity
  have hν'_lt : ν' < ν₁ := by
    have hm_gt : 2 / ν₁ < (m : ℝ) :=
      (Nat.lt_floor_add_one (2 / ν₁)).trans (by dsimp [m]; push_cast; linarith)
    have h1 : 2 < (m : ℝ) * ν₁ := (div_lt_iff₀ hν₁.1).mp hm_gt
    rw [div_lt_iff₀ hm_pos]; linarith [hν₁.1]
  have hν'_mem : ν' ∈ Icc 0 ν₁ := ⟨hν'_pos.le, hν'_lt.le⟩
  have hν'_rat : ∃ q : ℚ, (q : ℝ) = ν' := ⟨1 / (m : ℚ), by simp [ν']⟩
  have hψ_ν' : ψ ν' 0 = ν' / (1 + ν' ^ 2) := by
    rw [hψ_val ν' hν'_mem]
    dsimp [scalarJumpCoeff]
    rw [neg_neg, ite_eq_left hν'_rat]
  set ε : ℝ := (ν' - ν' / (1 + ν' ^ 2)) / 2
  have hε_pos : 0 < ε := by
    have : ν' / (1 + ν' ^ 2) < ν' :=
      div_lt_self hν'_pos (by nlinarith [sq_pos_of_pos hν'_pos])
    dsimp [ε]; linarith
  rcases Metric.continuousOn_iff.mp hcont_on ν' hν'_mem ε hε_pos with ⟨δ, hδ, hδ_cont⟩
  let k : ℕ := ⌊2 / min δ (ν₁ - ν')⌋₊ + 3
  have hk_pos : (0 : ℝ) < k := by positivity
  set z : ℝ := ν' + Real.sqrt 2 / (k : ℝ)
  have hsqrt2_lt : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hstep_pos : 0 < Real.sqrt 2 / (k : ℝ) := div_pos (Real.sqrt_pos.mpr two_pos) hk_pos
  have hstep_lt : Real.sqrt 2 / (k : ℝ) < min δ (ν₁ - ν') := by
    have hk_gt : 2 / min δ (ν₁ - ν') < (k : ℝ) :=
      (Nat.lt_floor_add_one _).trans (by dsimp [k]; push_cast; linarith)
    have hmin_pos : 0 < min δ (ν₁ - ν') := lt_min hδ (sub_pos.mpr hν'_lt)
    have h2 : 2 / (k : ℝ) < min δ (ν₁ - ν') := (div_lt_comm₀ hmin_pos hk_pos).mp hk_gt
    exact (div_lt_div_of_pos_right hsqrt2_lt hk_pos).trans h2
  have hz_mem : z ∈ Icc 0 ν₁ :=
    ⟨by dsimp [z]; linarith, by dsimp [z]; linarith [hstep_lt.trans_le (min_le_right _ _)]⟩
  have hz_dist : dist z ν' < δ := by
    rw [Real.dist_eq, show z - ν' = Real.sqrt 2 / (k : ℝ) by dsimp [z]; ring,
      abs_of_pos hstep_pos]
    exact hstep_lt.trans_le (min_le_left _ _)
  have hz_irrat : ¬ ∃ q : ℚ, (q : ℝ) = z := by
    rintro ⟨q, hq⟩
    refine irrational_sqrt_two ⟨(k : ℚ) * (q - 1 / (m : ℚ)), ?_⟩
    push_cast
    have hsub : (q : ℝ) - ν' = Real.sqrt 2 / (k : ℝ) := by dsimp [z] at hq; linarith
    calc (k : ℝ) * ((q : ℝ) - 1 / (m : ℝ)) = (k : ℝ) * (Real.sqrt 2 / (k : ℝ)) := by
          dsimp [ν'] at hsub; rw [hsub]
      _ = Real.sqrt 2 := mul_div_cancel₀ _ hk_pos.ne'
  have hψ_z : ψ z 0 = z := by
    rw [hψ_val z hz_mem]
    dsimp [scalarJumpCoeff]
    rw [neg_neg, ite_eq_right hz_irrat, add_zero, div_one]
  have hclose := hδ_cont z hz_mem hz_dist
  rw [Real.dist_eq, hψ_z, hψ_ν'] at hclose
  have hgt : 2 * ε < z - ν' / (1 + ν' ^ 2) := by dsimp [z, ε]; linarith
  linarith [le_abs_self (z - ν' / (1 + ν' ^ 2))]

/-- Planar non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting `(H.1)`–`(H.4)`
with nontrivial stable and unstable projections (`P ≠ 0`, `P ≠ id`), genuinely nonlinear `C²`
vector field `f` (`D²f ≠ 0`), and non-Bohr-almost-periodic remotely almost periodic forcing `g`. -/
theorem nonvacuity_perturbed_rap_2d :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (α K : ℝ)
      (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2))
      (ν₀ : ℝ) (ξ : ℝ → EuclideanSpace ℝ (Fin 2)),
      P ≠ 0 ∧ P ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      fderiv ℝ (fderiv ℝ (f 0)) ((Real.pi / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 ∧
      ¬ ODE.IsBohrAlmostPeriodic (fun t ↦ g t 0 1) ∧
      IsRAPSolution (fun t x ↦ A t x + f t x) ξ ∧
      HypothesisH1 A α K P ∧ HypothesisH2 f α K ∧
      HypothesisH3 f ξ α K ∧ HypothesisH4 g ν₀ := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let π0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let li0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := (ContinuousLinearMap.id ℝ ℝ).smulRight e0
  let A₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    -(π0.smulRight e0) + π1.smulRight e1
  let P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := π0.smulRight e0
  let L₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := li0.comp π0
  let L₁ : ℝ →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight L₀
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun _ x ↦ li0 ((1 / 16 : ℝ) * Real.sin (π0 x))
  let g₀ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t _ ↦ ((1 + t ^ 2)⁻¹) • e0
  let g : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t x ν ↦ ν • g₀ t x
  have he0_0 : e0 0 = 1 := by simp [e0]
  have he0_1 : e0 1 = 0 := by simp [e0]
  have he1_0 : e1 0 = 0 := by simp [e1]
  have he1_1 : e1 1 = 1 := by simp [e1]
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he1_norm : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  have hP_ne0 : P ≠ 0 := fun h ↦ by
    have := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ T e0 0) h
    simp [P, π0, he0_0] at this
  have hP_ne_id : P ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun h ↦ by
    have := congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) ↦ T e1 1) h
    simp [P, π0, he1_0, he1_1] at this
  have hA_cont : Continuous (fun _ : ℝ ↦ A₀) := continuous_const
  have hΦ_A : ∀ t s : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      fundamentalOp (fun _ ↦ A₀) t (fundamentalOpInv (fun _ ↦ A₀) s x) =
        (Real.exp (-(t - s)) * x 0) • e0 + (Real.exp (t - s) * x 1) • e1 := by
    intro t s x
    let φ : ℝ → EuclideanSpace ℝ (Fin 2) := fun τ ↦
      (Real.exp (-(τ - s)) * x 0) • e0 + (Real.exp (τ - s) * x 1) • e1
    have hφ_deriv : ∀ τ : ℝ, HasDerivAt φ (A₀ (φ τ)) τ := fun τ ↦ by
      have hd0 : HasDerivAt (fun τ ↦ Real.exp (-(τ - s)) * x 0)
          (-(Real.exp (-(τ - s)) * x 0)) τ := by
        simpa [mul_comm] using
          ((Real.hasDerivAt_exp (-(τ - s))).comp τ ((hasDerivAt_id τ).sub_const s).neg).mul_const
            (x 0)
      have hd1 : HasDerivAt (fun τ ↦ Real.exp (τ - s) * x 1) (Real.exp (τ - s) * x 1) τ := by
        simpa using
          ((Real.hasDerivAt_exp (τ - s)).comp τ ((hasDerivAt_id τ).sub_const s)).mul_const (x 1)
      refine ((hd0.smul_const e0).add (hd1.smul_const e1)).congr_deriv ?_
      ext i; fin_cases i <;> simp [φ, A₀, π0, π1, he0_0, he0_1, he1_0, he1_1]
    have hφ_s : φ s = x := by ext i; fin_cases i <;> simp [φ, he0_0, he0_1, he1_0, he1_1]
    have h_eq := eq_fundamentalOp_of_hasDerivAt hA_cont hφ_deriv t s
    rw [hφ_s] at h_eq; exact h_eq.symm
  have hdA : HasExpDichotomy (fun _ ↦ A₀) 1 1 P := by
    refine ⟨one_pos, one_pos, by rw [IsIdempotentElem]; ext x i; fin_cases i <;>
      simp [P, π0, he0_0, he0_1], hA_cont, fun t s _ ↦ ?_, fun t s _ ↦ ?_⟩
    · rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg zero_le_one (Real.exp_nonneg _))]
      intro x
      have h0 := hΦ_A 0 s x
      rw [fundamentalOp_zero hA_cont, ContinuousLinearMap.id_apply, zero_sub, neg_neg] at h0
      have hP_ev : P ((Real.exp s * x 0) • e0 + (Real.exp (-s) * x 1) • e1) =
          (Real.exp s * x 0) • e0 := by ext i; fin_cases i <;> simp [P, π0, he0_0, he0_1, he1_0]
      have ht0 := hΦ_A t 0 ((Real.exp s * x 0) • e0)
      rw [fundamentalOpInv_zero hA_cont, ContinuousLinearMap.id_apply] at ht0
      have h_ev : (fundamentalOp (fun _ ↦ A₀) t).comp (P.comp (fundamentalOpInv (fun _ ↦ A₀) s)) x =
          (Real.exp (-(t - s)) * x 0) • e0 := by
        simp only [ContinuousLinearMap.comp_apply, h0, hP_ev, ht0]
        ext i; fin_cases i
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he0_0, he0_1, mul_one, mul_zero,
            sub_zero, zero_mul, add_zero]
          calc Real.exp (-t) * (Real.exp s * x 0) * e0 0
              = (Real.exp (-t) * Real.exp s) * x 0 * e0 0 := by ring
            _ = Real.exp (-(t - s)) * x 0 * e0 0 := by rw [← Real.exp_add]; congr 3; ring
        · simp [he0_1]
      rw [h_ev, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0)
        (Real.exp_nonneg _)
    · rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg zero_le_one (Real.exp_nonneg _))]
      intro x
      have h0 := hΦ_A 0 s x
      rw [fundamentalOp_zero hA_cont, ContinuousLinearMap.id_apply, zero_sub, neg_neg] at h0
      have hQ_ev : ((Real.exp s * x 0) • e0 + (Real.exp (-s) * x 1) • e1) -
          P ((Real.exp s * x 0) • e0 + (Real.exp (-s) * x 1) • e1) =
          (Real.exp (-s) * x 1) • e1 := by ext i; fin_cases i <;> simp [P, π0, he0_0, he1_0, he1_1]
      have ht0 := hΦ_A t 0 ((Real.exp (-s) * x 1) • e1)
      rw [fundamentalOpInv_zero hA_cont, ContinuousLinearMap.id_apply] at ht0
      have h_ev : (fundamentalOp (fun _ ↦ A₀) t).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) - P).comp
            (fundamentalOpInv (fun _ ↦ A₀) s)) x =
          (Real.exp (t - s) * x 1) • e1 := by
        simp only [ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, h0,
          hQ_ev, ht0]
        ext i; fin_cases i
        · simp [he1_0]
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, he1_0, he1_1, mul_zero, mul_one,
            sub_zero, zero_mul, zero_add]
          calc Real.exp t * (Real.exp (-s) * x 1) * e1 1
              = (Real.exp t * Real.exp (-s)) * x 1 * e1 1 := by ring
            _ = Real.exp (t - s) * x 1 * e1 1 := by rw [← Real.exp_add, sub_eq_add_neg]
      rw [h_ev, norm_smul, he1_norm, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul, neg_sub]
      exact mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 1)
        (Real.exp_nonneg _)
  have h1 : HypothesisH1 (fun _ ↦ A₀) 1 1 P :=
    ⟨isRemotelyAlmostPeriodic_const _, hdA,
      hdA.isIntegrableBiRAP_greenKernel_of_rap (isRemotelyAlmostPeriodic_const _)⟩
  have hπ0_norm : ∀ x : EuclideanSpace ℝ (Fin 2), |π0 x| ≤ ‖x‖ := fun x ↦ by
    simpa [π0, Real.norm_eq_abs] using PiLp.norm_apply_le x 0
  have hL₀_norm : ‖L₀‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro x
    simpa [L₀, li0, norm_smul, he0_norm, Real.norm_eq_abs] using hπ0_norm x
  have hf_lip_glob : ∀ t : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 2),
      ‖f t x - f t y‖ ≤ (1 / 16 : ℝ) * ‖x - y‖ := fun _ x y ↦ by
    have h_eq : f 0 x - f 0 y = ((1 / 16 : ℝ) * (Real.sin (π0 x) - Real.sin (π0 y))) • e0 := by
      simp [f, li0, sub_smul, mul_sub]
    change ‖f 0 x - f 0 y‖ ≤ _
    rw [h_eq, norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    exact mul_le_mul_of_nonneg_left
      ((Real.abs_sin_sub_sin_le (π0 x) (π0 y)).trans (by simpa [map_sub] using hπ0_norm (x - y)))
      (by norm_num)
  have hf_bdd_glob : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2), ‖f t x‖ ≤ 1 / 16 := fun _ x ↦ by
    dsimp [f, li0]
    rw [norm_smul, he0_norm, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 16)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (π0 x))
      (by norm_num : (0 : ℝ) ≤ 1 / 16)
  have h2 : HypothesisH2 f 1 1 := by
    refine ⟨fun K₀ _ ↦ ⟨⟨1 / 16, fun t x _ ↦ hf_bdd_glob t x⟩, ?_, fun ε hε ↦ ?_⟩,
      fun _ _ ↦ ⟨1 / 16, by norm_num, by norm_num, fun t x _ y _ ↦ hf_lip_glob t x y⟩⟩
    · refine Metric.uniformContinuous_iff.mpr fun ε hε ↦ ⟨ε, hε, fun p q hpq ↦ ?_⟩
      rw [dist_eq_norm]
      have hx : ‖p.2.1 - q.2.1‖ < ε := by
        simpa only [Subtype.dist_eq, dist_eq_norm] using (le_max_right _ _).trans_lt hpq
      exact (hf_lip_glob 0 p.2.1 q.2.1).trans_lt (by linarith [norm_nonneg (p.2.1 - q.2.1)])
    · refine ⟨1, one_pos, fun x ↦ ⟨x, ⟨0, hε, 1, one_pos, fun _ _ _ _ ↦ ?_⟩,
        le_rfl, le_add_of_nonneg_right zero_le_one⟩⟩
      simp [f]
  have hf_fderiv1 : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (f t) (((1 / 16 : ℝ) * Real.cos (π0 x)) • L₀) x := fun _ x ↦ by
    have h1_d : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 16 : ℝ) * Real.sin (π0 z))
        (((1 / 16 : ℝ) * Real.cos (π0 x)) • π0) x :=
      ((Real.hasDerivAt_sin (π0 x)).const_mul (1 / 16 : ℝ)).comp_hasFDerivAt x π0.hasFDerivAt
    exact (li0.hasFDerivAt.comp x h1_d).congr_fderiv (by ext v; simp [L₀, li0])
  have hf_fderiv1_eq : ∀ t : ℝ, fderiv ℝ (f t) = fun x ↦ ((1 / 16 : ℝ) * Real.cos (π0 x)) • L₀ :=
    fun t ↦ funext fun x ↦ (hf_fderiv1 t x).fderiv
  have hf_fderiv2 : ∀ t : ℝ, ∀ x : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ (f t)) x = (-(1 / 16 : ℝ) * Real.sin (π0 x)) • (L₁.comp π0) :=
    fun t x ↦ by
      rw [hf_fderiv1_eq t]
      have hcos : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 16 : ℝ) * Real.cos (π0 z))
          ((-(1 / 16 : ℝ) * Real.sin (π0 x)) • π0) x := by
        have hc := ((Real.hasDerivAt_cos (π0 x)).const_mul (1 / 16 : ℝ)).comp_hasFDerivAt x
          π0.hasFDerivAt
        exact hc.congr_fderiv (by ext v; simp)
      have hcomp : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
          L₁ ((1 / 16 : ℝ) * Real.cos (π0 z)))
          ((-(1 / 16 : ℝ) * Real.sin (π0 x)) • (L₁.comp π0)) x :=
        (L₁.hasFDerivAt.comp x hcos).congr_fderiv (by ext v w; simp [L₁])
      exact hcomp.fderiv
  have hL₁_norm : ‖L₁.comp π0‖ ≤ 1 := by
    rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
    intro x
    simp only [L₁, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs, one_mul]
    exact (mul_le_mul (hπ0_norm x) hL₀_norm (norm_nonneg L₀) (norm_nonneg x)).trans_eq (mul_one _)
  have h3 : HypothesisH3 f 0 1 1 := by
    refine ⟨fun _ ↦ li0.contDiff.comp
      ((contDiff_const.mul Real.contDiff_sin).comp π0.contDiff), fun _ _ ↦ ⟨⟨1 / 16,
      fun t x _ ↦ ?_⟩, ⟨1 / 16, fun t x _ y _ ↦ ?_⟩⟩, ?_, ?_⟩
    · rw [hf_fderiv2 t x, norm_smul, Real.norm_eq_abs, abs_mul,
        show |-(1 / 16 : ℝ)| = 1 / 16 by norm_num]
      exact (mul_le_mul (mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one _))
        hL₁_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · rw [hf_fderiv2 t x, hf_fderiv2 t y, ← sub_smul, norm_smul, Real.norm_eq_abs,
        show -(1 / 16 : ℝ) * Real.sin (π0 x) - -(1 / 16 : ℝ) * Real.sin (π0 y) =
          -(1 / 16 : ℝ) * (Real.sin (π0 x) - Real.sin (π0 y)) by ring,
        abs_mul, show |-(1 / 16 : ℝ)| = 1 / 16 by norm_num]
      have hsin : |Real.sin (π0 x) - Real.sin (π0 y)| ≤ ‖x - y‖ :=
        (Real.abs_sin_sub_sin_le _ _).trans (by simpa [map_sub] using hπ0_norm (x - y))
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hsin (by norm_num))
        hL₁_norm (norm_nonneg _) (by positivity)).trans (by ring_nf; exact le_rfl)
    · have h0_eq : (fun t : ℝ ↦ fderiv ℝ (f t) ((0 : ℝ → EuclideanSpace ℝ (Fin 2)) t)) =
          fun _ ↦ (1 / 16 : ℝ) • L₀ := by ext t v; simp [hf_fderiv1_eq t]
      rw [h0_eq]; exact isRemotelyAlmostPeriodic_const _
    · have h0_eq : (fun t : ℝ ↦ ‖fderiv ℝ (f t) ((0 : ℝ → EuclideanSpace ℝ (Fin 2)) t)‖) =
          fun _ ↦ ‖(1 / 16 : ℝ) • L₀‖ := by ext t; simp [hf_fderiv1_eq t]
      rw [h0_eq, ciSup_const, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith [mul_le_of_le_one_right (by norm_num : (0 : ℝ) ≤ 1 / 16) hL₀_norm]
  have hg₀_rap_const : IsRemotelyAlmostPeriodic (fun t : ℝ ↦ ((1 + t ^ 2)⁻¹) • e0) :=
    isRemotelyAlmostPeriodic_inv_one_add_sq.smul (isRemotelyAlmostPeriodic_const e0)
  have h4 : HypothesisH4 g 1 :=
    hypothesisH4_of_linear_smul one_pos
      (fun K₀ _ ↦ hg₀_rap_const.isUniformlyRAPOn_const_snd K₀)
      (fun _ _ ↦ ⟨⟨1, fun t _ _ ↦ by
        have hnn : 0 ≤ (1 + t ^ 2)⁻¹ := inv_nonneg.mpr (by positivity)
        simp only [g₀, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg hnn]
        exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])⟩,
        ⟨0, fun _ _ _ _ _ ↦ by simp [g₀]⟩⟩)
  have hf2_ne0 : fderiv ℝ (fderiv ℝ (f 0)) ((Real.pi / 2) • e0) ≠ 0 := by
    intro h0
    have hev : (fderiv ℝ (fderiv ℝ (f 0)) ((Real.pi / 2) • e0) e0 e0) 0 = 0 := by rw [h0]; rfl
    rw [hf_fderiv2 0] at hev
    have hπ_e0 : π0 e0 = 1 := he0_0
    have hπ_pi : π0 ((Real.pi / 2) • e0) = Real.pi / 2 := by
      rw [map_smul, hπ_e0, smul_eq_mul, mul_one]
    simp only [smul_apply, ContinuousLinearMap.comp_apply, L₁, L₀, li0,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, hπ_pi, hπ_e0,
      Real.sin_pi_div_two, mul_one, one_smul, PiLp.smul_apply, smul_eq_mul, he0_0] at hev
    norm_num at hev
  have hg_not_ap : ¬ ODE.IsBohrAlmostPeriodic (fun t ↦ g t 0 1) := by
    rw [ODE.isBohrAlmostPeriodic_iff]
    rintro ⟨_, hrel⟩
    refine not_odeIsBohrAlmostPeriodic_inv_one_add_sq (ODE.isBohrAlmostPeriodic_iff.mpr
      ⟨lipschitzWith_inv_one_add_sq.uniformContinuous.continuous, fun ε hε ↦ ?_⟩)
    obtain ⟨L, hL, hrel'⟩ := hrel ε hε
    refine ⟨L, hL, fun a ↦ ?_⟩
    obtain ⟨τ, hτ, hb⟩ := hrel' a
    refine ⟨τ, hτ, fun t ↦ ?_⟩
    simpa only [g, g₀, one_smul, ← sub_smul, norm_smul, he0_norm, mul_one] using hb t
  have hξ : IsRAPSolution (fun t x ↦ A₀ x + f t x) 0 :=
    ⟨fun t ↦ by simp [f, li0], isRemotelyAlmostPeriodic_const (0 : EuclideanSpace ℝ (Fin 2))⟩
  exact ⟨fun _ ↦ A₀, 1, 1, P, f, g, 1, 0, hP_ne0, hP_ne_id, hf2_ne0, hg_not_ap,
    hξ, h1, h2, h3, h4⟩

end ExamplesAndCounterexamples

end Papers.arxiv_2509_11069
