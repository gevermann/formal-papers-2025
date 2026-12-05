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
public import Papers.arxiv_2509_11069.PerturbedSystems

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Delayed Remotely Almost Periodic Differential Systems

This module formalizes in Lean under standard Lean axioms Section 2 (lines 527–629) of Diego Jaure
and Christopher Maulén, *Existence and uniqueness of Remotely Almost Periodic solutions of
differential equations and applications* (`arXiv:2509.11069v1`), covering delayed differential
equations with remotely almost periodic forcing and nonlinearities: hypothesis `(H.4')`,
Theorem 2.3, hypothesis `(H.2'')`, two scalar counterexamples
documenting statement discrepancies in the unlabelled nonlinear delayed theorem (lines 610–628),
the repaired nonlinear delayed theorem, and a planar saddle non-vacuity witness on
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2509_11069.IsDelayedODESolution`,
  `Papers.arxiv_2509_11069.IsDelayedRAPSolution`,
  `Papers.arxiv_2509_11069.HypothesisH4Prime`,
  `Papers.arxiv_2509_11069.HypothesisH2DoublePrime`,
  `Papers.arxiv_2509_11069.HypothesisH3Smooth`: delayed ODE and `RAP` solution predicates,
  `(H.4')`, variational dichotomy `(H.2'')`, and the `C²` regularity core of `(H.3)`.
- `Papers.arxiv_2509_11069.existsUnique_rapSol_linear_generator`,
  `Papers.arxiv_2509_11069.existsUnique_delayedRapSol_green_contraction`,
  `Papers.arxiv_2509_11069.delayed_linear_rap_existence_uniqueness`,
  `Papers.arxiv_2509_11069.delayed_linear_rap_of_rap_forcing`: unique `RAP` solvability of
  `z' = A(t) z + h(t)`, Banach Green contraction for delayed systems, and Theorem 2.3.
- `Papers.arxiv_2509_11069.delayed_nonlinear_rap_existence_uniqueness`: repaired nonlinear
  delayed `RAP` existence, uniqueness, uniform parameter continuity, and zero-perturbation limit.
- `Papers.arxiv_2509_11069.not_hypothesisH2DoublePrime_and_hypothesisH3`,
  `Papers.arxiv_2509_11069.exists_hypothesisH2DoublePrime_not_hypothesisH3`,
  `Papers.arxiv_2509_11069.counterexample_delayed_nonlinear_missing_rap`: mutual inconsistency
  of `(H.2'')` and `(H.3)` on nontrivial spaces, satisfiability of `(H.2'')` with smooth `f`, and
  failure of the nonlinear delayed theorem when uniform `RAP` of `f(t, x)` in `t` is omitted.
- `Papers.arxiv_2509_11069.nonvacuity_delayed_rap_2d`: planar saddle system on
  `EuclideanSpace ℝ (Fin 2)` jointly inhabiting all hypotheses of Theorem 2.3 and the repaired
  nonlinear delayed theorem with nontrivial stable/unstable projections, nonlinear `C²` drift,
  genuine delay coupling, and non-Bohr-almost-periodic `RAP` forcing.

## Source correspondence

- Section 2 (`arXiv:2509.11069v1`, lines 527–629): `(H.4')`, Theorem 2.3, `(H.2'')`, and the
  unlabelled nonlinear delayed theorem at
  lines 610–628.

## Formalization Notes

In `arXiv:2509.11069v1`:
1. Line 541 writes `\alpha > 0` for the discrete state delay `y(t - \alpha)` while `(H.1)` uses
   `\alpha` for the dichotomy decay rate; we formalize an independent delay `τ : ℝ`, generalizing
   `τ = α > 0`.
2. In the unlabelled nonlinear delayed theorem (lines 610–628), assuming `(H.2'')` together with
   `(H.3)` is vacuous on every nontrivial complete normed space because `(H.2'')` forces `1 ≤ K`
   and `α ≤ ⨆ t, ‖D_x f(t, ξ(t))‖` while `(H.3)` requires `⨆ t, ‖D_x f(t, ξ(t))‖ < α / (4 K^2)`
   (`Papers.arxiv_2509_11069.not_hypothesisH2DoublePrime_and_hypothesisH3`). Line 611 also lists
   `(H.1)` (unused in (598)–(599)) while omitting uniform `RAP` of `f(t, x)` in `t` from `(H.2)`,
   without which delayed `RAP` solutions can fail to exist for arbitrarily small `ν > 0`
   (`Papers.arxiv_2509_11069.counterexample_delayed_nonlinear_missing_rap`). Replacing `(H.3)` by
   `HypothesisH3Smooth` and restoring closed-ball uniform `RAP` of `f` yields
   `Papers.arxiv_2509_11069.delayed_nonlinear_rap_existence_uniqueness`.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped BoundedContinuousFunction Topology

namespace Papers.arxiv_2509_11069

/-! ### 1. Delayed ODE and RAP predicates and hypotheses -/

section DelayedNormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Delayed perturbation hypothesis: for every `r > 0`, `(t, x, y) ↦ g t x y` is uniformly
remotely almost periodic in `t` on `closedBall 0 r ×ˢ closedBall 0 r` and locally Lipschitz in
`(x, y)` uniformly in `t ∈ ℝ` on `closedBall 0 r ×ˢ closedBall 0 r`. -/
def HypothesisH4Prime (g : ℝ → E → E → E) : Prop :=
  (∀ r : ℝ, 0 < r →
    IsUniformlyRAPOn (closedBall (0 : E) r ×ˢ closedBall (0 : E) r) (fun t p ↦ g t p.1 p.2)) ∧
  (∀ r : ℝ, 0 < r → ∃ M₁ : ℝ, 0 ≤ M₁ ∧
    ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ∀ z ∈ closedBall (0 : E) r, ∀ v ∈ closedBall (0 : E) r,
        ‖g t x y - g t z v‖ ≤ M₁ * (‖x - z‖ + ‖y - v‖))

/-- Definitional unfolding of `HypothesisH4Prime`. -/
lemma hypothesisH4Prime_def (g : ℝ → E → E → E) :
    HypothesisH4Prime g = ((∀ r : ℝ, 0 < r →
      IsUniformlyRAPOn (closedBall (0 : E) r ×ˢ closedBall (0 : E) r) (fun t p ↦ g t p.1 p.2)) ∧
      (∀ r : ℝ, 0 < r → ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
        ∀ y ∈ closedBall (0 : E) r, ∀ z ∈ closedBall (0 : E) r, ∀ v ∈ closedBall (0 : E) r,
          ‖g t x y - g t z v‖ ≤ M₁ * (‖x - z‖ + ‖y - v‖))) := rfl

/-- Characterization of `HypothesisH4Prime`. -/
@[simp, grind =]
lemma hypothesisH4Prime_iff {g : ℝ → E → E → E} :
    HypothesisH4Prime g ↔ (∀ r : ℝ, 0 < r →
      IsUniformlyRAPOn (closedBall (0 : E) r ×ˢ closedBall (0 : E) r) (fun t p ↦ g t p.1 p.2)) ∧
      (∀ r : ℝ, 0 < r → ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
        ∀ y ∈ closedBall (0 : E) r, ∀ z ∈ closedBall (0 : E) r, ∀ v ∈ closedBall (0 : E) r,
          ‖g t x y - g t z v‖ ≤ M₁ * (‖x - z‖ + ‖y - v‖)) := Iff.rfl

/-- Under `HypothesisH4Prime`, `g` admits a nonnegative uniform norm bound on
`ℝ × closedBall 0 r × closedBall 0 r` for every `r > 0`. -/
theorem HypothesisH4Prime.exists_nonneg_bound {g : ℝ → E → E → E} (hg : HypothesisH4Prime g)
    {r : ℝ} (hr : 0 < r) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖g t x y‖ ≤ B := by
  rcases (hg.1 r hr).1 with ⟨C, hC⟩
  exact ⟨max C 0, le_max_right C 0, fun t x hx y hy ↦
    (hC t (x, y) ⟨hx, hy⟩).trans (le_max_left C 0)⟩

/-- Under `HypothesisH4Prime`, substituting remotely almost periodic curves `u, v : ℝ → E` valued
in `closedBall 0 r` (`r > 0`) produces a remotely almost periodic, globally bounded curve
`t ↦ g t (u t) (v t)`. -/
theorem HypothesisH4Prime.comp_rap {g : ℝ → E → E → E} (hg : HypothesisH4Prime g)
    {r : ℝ} (hr : 0 < r) {u v : ℝ → E}
    (hu : IsRemotelyAlmostPeriodic u) (hv : IsRemotelyAlmostPeriodic v)
    (hu_ball : ∀ t : ℝ, u t ∈ closedBall (0 : E) r)
    (hv_ball : ∀ t : ℝ, v t ∈ closedBall (0 : E) r) :
    IsRemotelyAlmostPeriodic (fun t ↦ g t (u t) (v t)) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ‖g t (u t) (v t)‖ ≤ B := by
  have hrap : IsRemotelyAlmostPeriodic (fun t ↦ g t (u t) (v t)) :=
    (hg.1 r hr).comp_rap (hu.prodMk hv) fun t ↦ ⟨hu_ball t, hv_ball t⟩
  exact ⟨hrap, hrap.1.exists_nonneg_bound⟩

/-- Pointwise convergence as `ν → 0⁺` along `Icc 0 ν₀` follows from uniform convergence on
`Icc 0 (min ν₀ δ)`. -/
private lemma tendsto_nhdsWithin_of_uniform_zero {ν₀ : ℝ}
    {ψ : ℝ → ℝ → E} {ξ : ℝ → E}
    (hunif : ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) (t : ℝ) :
    Tendsto (fun ν ↦ ψ ν t) (nhdsWithin 0 (Icc 0 ν₀)) (nhds (ξ t)) := by
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hbound⟩ := hunif (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun ν hν hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hν.1] at hdist
  rw [dist_eq_norm]
  exact (hbound ν ⟨hν.1, le_min hν.2 hdist.le⟩ t).trans_lt (half_lt_self hε)

/-- A family `ν ↦ ψ ν` satisfying `ψ 0 = ξ` and `‖ψ ν t - ψ ν' t‖ ≤ C |ν - ν'|` uniformly in `t`
on `Icc 0 ν₀` is uniformly continuous in `ν` and converges uniformly and pointwise to `ξ` as
`ν → 0⁺`. -/
private lemma uniform_cont_and_zero_limit_of_lip {ν₀ C : ℝ} (hC0 : 0 ≤ C)
    {ψ : ℝ → ℝ → E} {ξ : ℝ → E} (h0_mem : (0 : ℝ) ∈ Icc 0 ν₀) (hψ0 : ψ 0 = ξ)
    (hlip : ∀ ν ∈ Icc 0 ν₀, ∀ ν' ∈ Icc 0 ν₀, ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ C * |ν - ν'|) :
    (∀ ν' ∈ Icc 0 ν₀, ∀ ε > 0, ∃ η > 0, ∀ ν ∈ Icc 0 ν₀, |ν - ν'| < η →
      ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ ε) ∧
    (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) ∧
    (∀ t : ℝ, Tendsto (fun ν ↦ ψ ν t) (nhdsWithin 0 (Icc 0 ν₀)) (nhds (ξ t))) := by
  set C₁ : ℝ := C + 1
  have hC₁_pos : 0 < C₁ := by linarith
  have hunif_zero : ∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε :=
    fun ε hε ↦ ⟨ε / C₁, div_pos hε hC₁_pos, fun ν hν t ↦ by
      rw [← hψ0]
      have hν_in : ν ∈ Icc 0 ν₀ := ⟨hν.1, hν.2.trans (min_le_left _ _)⟩
      have hν_δ : ν ≤ ε / C₁ := hν.2.trans (min_le_right _ _)
      calc ‖ψ ν t - ψ 0 t‖ ≤ C * |ν - 0| := hlip ν hν_in 0 h0_mem t
        _ = C * ν := by rw [sub_zero, abs_of_nonneg hν.1]
        _ ≤ C₁ * (ε / C₁) := (by dsimp [C₁]; nlinarith [hν.1] : C * ν ≤ C₁ * ν).trans
            (mul_le_mul_of_nonneg_left hν_δ hC₁_pos.le)
        _ = ε := mul_div_cancel₀ ε hC₁_pos.ne'⟩
  refine ⟨fun ν' hν' ε hε ↦ ⟨ε / C₁, div_pos hε hC₁_pos, fun ν hν hdist t ↦ ?_⟩,
    hunif_zero, tendsto_nhdsWithin_of_uniform_zero hunif_zero⟩
  calc ‖ψ ν t - ψ ν' t‖ ≤ C * |ν - ν'| := hlip ν hν ν' hν' t
    _ ≤ C₁ * (ε / C₁) := (by dsimp [C₁]; nlinarith [abs_nonneg (ν - ν')] :
        C * |ν - ν'| ≤ C₁ * |ν - ν'|).trans (mul_le_mul_of_nonneg_left hdist.le hC₁_pos.le)
    _ = ε := mul_div_cancel₀ ε hC₁_pos.ne'

end DelayedNormedGroup

section DelayedNormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `IsDelayedODESolution F τ y` holds when `y : ℝ → E` satisfies the delayed differential
equation `y'(t) = F t (y t) (y (t - τ))` everywhere on `ℝ`. -/
def IsDelayedODESolution (F : ℝ → E → E → E) (τ : ℝ) (y : ℝ → E) : Prop :=
  ∀ t : ℝ, HasDerivAt y (F t (y t) (y (t - τ))) t

/-- Definitional unfolding of `IsDelayedODESolution`. -/
lemma isDelayedODESolution_def (F : ℝ → E → E → E) (τ : ℝ) (y : ℝ → E) :
    IsDelayedODESolution F τ y = (∀ t : ℝ, HasDerivAt y (F t (y t) (y (t - τ))) t) := rfl

/-- Characterization of `IsDelayedODESolution`. -/
@[simp, grind =]
lemma isDelayedODESolution_iff {F : ℝ → E → E → E} {τ : ℝ} {y : ℝ → E} :
    IsDelayedODESolution F τ y ↔ ∀ t : ℝ, HasDerivAt y (F t (y t) (y (t - τ))) t := Iff.rfl

/-- `IsDelayedRAPSolution F τ y` holds when `y : ℝ → E` is a remotely almost periodic solution of
the delayed differential equation `y'(t) = F t (y t) (y (t - τ))`. -/
def IsDelayedRAPSolution (F : ℝ → E → E → E) (τ : ℝ) (y : ℝ → E) : Prop :=
  IsDelayedODESolution F τ y ∧ IsRemotelyAlmostPeriodic y

/-- Definitional unfolding of `IsDelayedRAPSolution`. -/
lemma isDelayedRAPSolution_def (F : ℝ → E → E → E) (τ : ℝ) (y : ℝ → E) :
    IsDelayedRAPSolution F τ y = (IsDelayedODESolution F τ y ∧ IsRemotelyAlmostPeriodic y) := rfl

/-- Characterization of `IsDelayedRAPSolution`. -/
@[simp, grind =]
lemma isDelayedRAPSolution_iff {F : ℝ → E → E → E} {τ : ℝ} {y : ℝ → E} :
    IsDelayedRAPSolution F τ y ↔ IsDelayedODESolution F τ y ∧ IsRemotelyAlmostPeriodic y := Iff.rfl

/-- Variational dichotomy hypothesis along `ξ : ℝ → E`: the linearization
`t ↦ fderiv ℝ (f t) (ξ t)` is remotely almost periodic, admits an `(α, K, P)`-exponential
dichotomy, and has an integrable bi-remotely almost periodic Green kernel. -/
def HypothesisH2DoublePrime (f : ℝ → E → E) (ξ : ℝ → E) (α K : ℝ) (P : E →L[ℝ] E) : Prop :=
  IsRemotelyAlmostPeriodic (fun t ↦ fderiv ℝ (f t) (ξ t)) ∧
    HasExpDichotomy (fun t ↦ fderiv ℝ (f t) (ξ t)) α K P ∧
    IsIntegrableBiRAP (greenKernel (fun t ↦ fderiv ℝ (f t) (ξ t)) P)

/-- Definitional unfolding of `HypothesisH2DoublePrime`. -/
lemma hypothesisH2DoublePrime_def (f : ℝ → E → E) (ξ : ℝ → E) (α K : ℝ) (P : E →L[ℝ] E) :
    HypothesisH2DoublePrime f ξ α K P = (IsRemotelyAlmostPeriodic (fun t ↦ fderiv ℝ (f t) (ξ t)) ∧
      HasExpDichotomy (fun t ↦ fderiv ℝ (f t) (ξ t)) α K P ∧
      IsIntegrableBiRAP (greenKernel (fun t ↦ fderiv ℝ (f t) (ξ t)) P)) := rfl

/-- Characterization of `HypothesisH2DoublePrime`. -/
@[simp, grind =]
lemma hypothesisH2DoublePrime_iff {f : ℝ → E → E} {ξ : ℝ → E} {α K : ℝ} {P : E →L[ℝ] E} :
    HypothesisH2DoublePrime f ξ α K P ↔ IsRemotelyAlmostPeriodic (fun t ↦ fderiv ℝ (f t) (ξ t)) ∧
      HasExpDichotomy (fun t ↦ fderiv ℝ (f t) (ξ t)) α K P ∧
      IsIntegrableBiRAP (greenKernel (fun t ↦ fderiv ℝ (f t) (ξ t)) P) := Iff.rfl

/-- `HypothesisH2DoublePrime` is equivalent to `HypothesisH1` for the variational operator family
`t ↦ fderiv ℝ (f t) (ξ t)`. -/
lemma hypothesisH2DoublePrime_iff_hypothesisH1 {f : ℝ → E → E} {ξ : ℝ → E} {α K : ℝ}
    {P : E →L[ℝ] E} :
    HypothesisH2DoublePrime f ξ α K P ↔
      HypothesisH1 (fun t ↦ fderiv ℝ (f t) (ξ t)) α K P := by
  simp only [hypothesisH2DoublePrime_iff, hypothesisH1_iff]

/-- Smoothness and second-derivative regularity hypothesis on `f : ℝ → E → E`: for every `t`,
`f t` is `C²` in `x`, and on every closed ball `closedBall 0 r` (`r > 0`) the second Fréchet
derivative `x ↦ fderiv ℝ (fderiv ℝ (f t)) x` is bounded and Lipschitz uniformly in `t ∈ ℝ`. -/
def HypothesisH3Smooth (f : ℝ → E → E) : Prop :=
  (∀ t : ℝ, ContDiff ℝ 2 (f t)) ∧ ∀ r : ℝ, 0 < r →
    (∃ N₁ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖fderiv ℝ (fderiv ℝ (f t)) x‖ ≤ N₁) ∧
    (∃ N₂ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖fderiv ℝ (fderiv ℝ (f t)) x - fderiv ℝ (fderiv ℝ (f t)) y‖ ≤ N₂ * ‖x - y‖)

/-- Definitional unfolding of `HypothesisH3Smooth`. -/
lemma hypothesisH3Smooth_def (f : ℝ → E → E) :
    HypothesisH3Smooth f = ((∀ t : ℝ, ContDiff ℝ 2 (f t)) ∧ ∀ r : ℝ, 0 < r →
      (∃ N₁ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖fderiv ℝ (fderiv ℝ (f t)) x‖ ≤ N₁) ∧
      (∃ N₂ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
        ‖fderiv ℝ (fderiv ℝ (f t)) x - fderiv ℝ (fderiv ℝ (f t)) y‖ ≤ N₂ * ‖x - y‖)) := rfl

/-- Characterization of `HypothesisH3Smooth`. -/
@[simp, grind =]
lemma hypothesisH3Smooth_iff {f : ℝ → E → E} :
    HypothesisH3Smooth f ↔ (∀ t : ℝ, ContDiff ℝ 2 (f t)) ∧ ∀ r : ℝ, 0 < r →
      (∃ N₁ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ‖fderiv ℝ (fderiv ℝ (f t)) x‖ ≤ N₁) ∧
      (∃ N₂ : ℝ, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
        ‖fderiv ℝ (fderiv ℝ (f t)) x - fderiv ℝ (fderiv ℝ (f t)) y‖ ≤ N₂ * ‖x - y‖) := Iff.rfl

/-- `HypothesisH3` implies its `C²` and local second-derivative regularity projection
`HypothesisH3Smooth`. -/
theorem HypothesisH3.hypothesisH3Smooth {f : ℝ → E → E} {ξ : ℝ → E} {α K : ℝ}
    (h3 : HypothesisH3 f ξ α K) : HypothesisH3Smooth f := by
  rw [hypothesisH3_iff] at h3
  exact ⟨h3.1, h3.2.1⟩

end DelayedNormedSpace

/-! ### 2. Linear generator, delayed Banach Green contraction, and linear delayed systems -/

section LinearDelayedSystems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Under `HypothesisH1 A α K P` and remotely almost periodic forcing `h`, the nonautonomous
inhomogeneous linear system `z'(t) = A(t) z(t) + h(t)` admits a unique remotely almost periodic
solution, given by the whole-line Green integral `t ↦ ∫ s, greenKernel A P t s (h s)`. -/
theorem existsUnique_rapSol_linear_generator {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {h : ℝ → E} (h1 : HypothesisH1 A α K P) (hh : IsRemotelyAlmostPeriodic h) :
    ∃! ξ : ℝ → E, IsRAPSolution (fun t z ↦ A t z + h t) ξ := by
  rw [hypothesisH1_iff] at h1
  have hchar : ∀ ξ : ℝ → E, IsRAPSolution (fun t z ↦ A t z + h t) ξ ↔
      ξ = fun t ↦ ∫ s : ℝ, greenKernel A P t s (h s) := fun ξ ↦ by
    simpa only [isRAPSolution_iff, isODESolution_iff] using
      h1.2.1.isRAPSol_iff_eq_greenIntegral h1.1 hh (u := ξ)
  exact ⟨fun t ↦ ∫ s : ℝ, greenKernel A P t s (h s), (hchar _).mpr rfl,
    fun ξ hξ ↦ (hchar ξ).mp hξ⟩

/-- Quantitative Green-integral stability estimate for delayed remotely almost periodic solutions
in `closedBall 0 r`: if `u` and `u'` solve `u' = L(t) u + F(t, u(t), u(t - τ))` and
`u'' = L(t) u' + F'(t, u'(t), u'(t - τ))` in `closedBall 0 r`, `F` has spatial Lipschitz
constants `M₁, M₂ ≥ 0` with `q = 2 K (M₁ + M₂) / α < 1`, and `‖F - F'‖ ≤ η` along `u'`, then
`‖u t - u' t‖ ≤ ((2 K / α) / (1 - q)) η` for all `t ∈ ℝ`. -/
private lemma norm_sub_le_of_isDelayedRAPSolution
    {L : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} {F F' : ℝ → E → E → E} {τ r : ℝ}
    (hd : HasExpDichotomy L α K P) (hL_rap : IsRemotelyAlmostPeriodic L)
    {M₁ M₂ : ℝ} (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hM_lt : M₁ + M₂ < α / (2 * K))
    (hflip : ∀ t : ℝ, ∀ x₁ ∈ closedBall (0 : E) r, ∀ y₁ ∈ closedBall (0 : E) r,
      ∀ x₂ ∈ closedBall (0 : E) r, ∀ y₂ ∈ closedBall (0 : E) r,
        ‖F t x₁ y₁ - F t x₂ y₂‖ ≤ M₁ * ‖x₁ - x₂‖ + M₂ * ‖y₁ - y₂‖)
    {u u' : ℝ → E}
    (hu : IsDelayedRAPSolution (fun t x y ↦ L t x + F t x y) τ u)
    (hu' : IsDelayedRAPSolution (fun t x y ↦ L t x + F' t x y) τ u')
    (hu_ball : ∀ t : ℝ, u t ∈ closedBall (0 : E) r)
    (hu'_ball : ∀ t : ℝ, u' t ∈ closedBall (0 : E) r)
    (hFu_rap : IsRemotelyAlmostPeriodic (fun t ↦ F t (u t) (u (t - τ))))
    (hFu'_rap : IsRemotelyAlmostPeriodic (fun t ↦ F' t (u' t) (u' (t - τ))))
    {η : ℝ} (hη0 : 0 ≤ η)
    (hFF' : ∀ t : ℝ, ‖F t (u' t) (u' (t - τ)) - F' t (u' t) (u' (t - τ))‖ ≤ η) :
    ∀ t : ℝ, ‖u t - u' t‖ ≤
      ((2 * K / α) / (1 - 2 * K * (M₁ + M₂) / α)) * η := by
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  set q : ℝ := 2 * K * (M₁ + M₂) / α
  have hq_lt : q < 1 := by
    rw [div_lt_one hα]
    have hmul := mul_lt_mul_of_pos_left hM_lt (by positivity : 0 < 2 * K)
    have hrhs : 2 * K * (α / (2 * K)) = α := by field_simp [hK.ne']
    linarith
  have h1q : 0 < 1 - q := sub_pos.mpr hq_lt
  have hu_eq := (hd.isRAPSol_iff_eq_greenIntegral hL_rap hFu_rap).mp ⟨hu.1, hu.2⟩
  have hu'_eq := (hd.isRAPSol_iff_eq_greenIntegral hL_rap hFu'_rap).mp ⟨hu'.1, hu'.2⟩
  set S : ℝ := ⨆ t : ℝ, ‖u t - u' t‖
  have hS_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖u t - u' t‖) := ⟨2 * r, by
    rintro _ ⟨t, rfl⟩
    exact (norm_sub_le _ _).trans
      (by linarith [mem_closedBall_zero_iff.mp (hu_ball t),
        mem_closedBall_zero_iff.mp (hu'_ball t)])⟩
  have hS_nonneg : 0 ≤ S := le_ciSup_of_le hS_bdd 0 (norm_nonneg _)
  have hS_ge : ∀ t : ℝ, ‖u t - u' t‖ ≤ S := fun t ↦ le_ciSup hS_bdd t
  have hS_le : S ≤ q * S + (2 * K / α) * η := ciSup_le fun t ↦ by
    have hiu := hd.integrable_greenKernel_apply hFu_rap.1.1.continuous hFu_rap.1.2 t
    have hiu' := hd.integrable_greenKernel_apply hFu'_rap.1.1.continuous hFu'_rap.1.2 t
    have hdiff_int : u t - u' t = ∫ s : ℝ, greenKernel L P t s
        (F s (u s) (u (s - τ)) - F' s (u' s) (u' (s - τ))) := by
      have h1 : u t - u' t =
          (∫ s : ℝ, greenKernel L P t s (F s (u s) (u (s - τ)))) -
            (∫ s : ℝ, greenKernel L P t s (F' s (u' s) (u' (s - τ)))) := by
        rw [congrFun hu_eq t, congrFun hu'_eq t]
      rw [h1, ← integral_sub hiu hiu']
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by dsimp only; rw [map_sub])
    rw [hdiff_int]
    have hsplit : ∀ s : ℝ,
        ‖F s (u s) (u (s - τ)) - F' s (u' s) (u' (s - τ))‖ ≤ (M₁ + M₂) * S + η := fun s ↦ by
      have h1 := hflip s (u s) (hu_ball s) (u (s - τ)) (hu_ball (s - τ))
        (u' s) (hu'_ball s) (u' (s - τ)) (hu'_ball (s - τ))
      have h1' : M₁ * ‖u s - u' s‖ + M₂ * ‖u (s - τ) - u' (s - τ)‖ ≤ (M₁ + M₂) * S := by
        calc M₁ * ‖u s - u' s‖ + M₂ * ‖u (s - τ) - u' (s - τ)‖
            ≤ M₁ * S + M₂ * S := add_le_add
              (mul_le_mul_of_nonneg_left (hS_ge s) hM₁)
              (mul_le_mul_of_nonneg_left (hS_ge (s - τ)) hM₂)
          _ = (M₁ + M₂) * S := by ring
      exact (norm_sub_le_norm_sub_add_norm_sub _ (F s (u' s) (u' (s - τ))) _).trans
        (add_le_add (h1.trans h1') (hFF' s))
    calc ‖∫ s : ℝ, greenKernel L P t s (F s (u s) (u (s - τ)) - F' s (u' s) (u' (s - τ)))‖
        ≤ (2 * K / α) * ((M₁ + M₂) * S + η) :=
          hd.norm_integral_greenKernel_apply_le (by positivity) hsplit t
      _ = q * S + (2 * K / α) * η := by dsimp [q]; ring
  have hS_bound : S ≤ ((2 * K / α) / (1 - q)) * η := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1q]
    linarith
  exact fun t ↦ (hS_ge t).trans hS_bound

/-- General Banach contraction theorem for delayed remotely almost periodic solutions in
`closedBall 0 r`: if `L` is remotely almost periodic with an `(α, K, P)`-exponential dichotomy and
`F : ℝ → E → E → E` maps delayed `RAP` pairs `(u(t), u(t - τ))` in `closedBall 0 r` to `RAP`
curves with `‖F t x y‖ ≤ (α / (2 K)) r` and Lipschitz constants `M₁ + M₂ < α / (2 K)` on
`closedBall 0 r`, then `u'(t) = L(t) u(t) + F(t, u(t), u(t - τ))` has a unique delayed `RAP`
solution in `closedBall 0 r`. -/
theorem existsUnique_delayedRapSol_green_contraction
    {L : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} {F : ℝ → E → E → E} {τ r : ℝ}
    (hd : HasExpDichotomy L α K P) (hL_rap : IsRemotelyAlmostPeriodic L) (hr : 0 < r)
    (hF_rap : ∀ u : ℝ → E, IsRemotelyAlmostPeriodic u →
      (∀ t : ℝ, u t ∈ closedBall (0 : E) r) →
      IsRemotelyAlmostPeriodic (fun t ↦ F t (u t) (u (t - τ))))
    (hF_bdd : ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖F t x y‖ ≤ (α / (2 * K)) * r)
    (hF_lip : ∃ M₁ M₂ : ℝ, 0 ≤ M₁ ∧ 0 ≤ M₂ ∧ M₁ + M₂ < α / (2 * K) ∧
      ∀ t : ℝ, ∀ x₁ ∈ closedBall (0 : E) r, ∀ y₁ ∈ closedBall (0 : E) r,
        ∀ x₂ ∈ closedBall (0 : E) r, ∀ y₂ ∈ closedBall (0 : E) r,
          ‖F t x₁ y₁ - F t x₂ y₂‖ ≤ M₁ * ‖x₁ - x₂‖ + M₂ * ‖y₁ - y₂‖) :
    ∃! u : ℝ → E, IsDelayedRAPSolution (fun t x y ↦ L t x + F t x y) τ u ∧
      (∀ t : ℝ, u t ∈ closedBall (0 : E) r) := by
  rcases hF_lip with ⟨M₁, M₂, hM₁, hM₂, hM_lt, hflip⟩
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  let B₀ : Set (rapSubmodule ℝ E) := {φ | ∀ t : ℝ, ‖(φ : ℝ →ᵇ E) t‖ ≤ r}
  have hB₀_eq : B₀ = closedBall (0 : rapSubmodule ℝ E) r := by
    ext φ
    simp only [B₀, Set.mem_ofPred_eq, mem_closedBall_zero_iff]
    exact (BoundedContinuousFunction.norm_le hr.le).symm
  have hB₀_closed : IsClosed B₀ := hB₀_eq ▸ isClosed_closedBall
  have hmap_in : ∀ φ ∈ B₀,
      IsRemotelyAlmostPeriodic
        (fun t ↦ ∫ s : ℝ, greenKernel L P t s
          (F s ((φ : ℝ →ᵇ E) s) ((φ : ℝ →ᵇ E) (s - τ)))) ∧
      (∀ t : ℝ, ‖∫ s : ℝ, greenKernel L P t s
        (F s ((φ : ℝ →ᵇ E) s) ((φ : ℝ →ᵇ E) (s - τ)))‖ ≤ r) := fun φ hφ ↦ by
    have hcomp := hF_rap (φ : ℝ →ᵇ E) φ.2 fun t ↦ mem_closedBall_zero_iff.mpr (hφ t)
    refine ⟨((hd.isRAPSol_iff_eq_greenIntegral hL_rap hcomp).mpr rfl).2, fun t ↦ ?_⟩
    calc ‖∫ s : ℝ, greenKernel L P t s (F s ((φ : ℝ →ᵇ E) s) ((φ : ℝ →ᵇ E) (s - τ)))‖
        ≤ (2 * K / α) * ((α / (2 * K)) * r) :=
          hd.norm_integral_greenKernel_apply_le (by positivity)
            (fun s ↦ hF_bdd s _ (mem_closedBall_zero_iff.mpr (hφ s)) _
              (mem_closedBall_zero_iff.mpr (hφ (s - τ)))) t
      _ = r := by field_simp [hα.ne', hK.ne']
  let T : B₀ → B₀ := fun φ ↦ ⟨(hmap_in φ.1 φ.2).1.toRapSubmodule ℝ, (hmap_in φ.1 φ.2).2⟩
  set q : ℝ := 2 * K * (M₁ + M₂) / α
  have hq_nonneg : 0 ≤ q := by positivity
  have hq_lt : q < 1 := by
    rw [div_lt_one hα]
    have hmul := mul_lt_mul_of_pos_left hM_lt (by positivity : 0 < 2 * K)
    have hrhs : 2 * K * (α / (2 * K)) = α := by field_simp [hK.ne']
    linarith
  have hT_contr : ContractingWith ⟨q, hq_nonneg⟩ T := by
    refine ⟨hq_lt, LipschitzWith.of_dist_le_mul fun φ₁ φ₂ ↦ ?_⟩
    change dist ((hmap_in φ₁.1 φ₁.2).1.toRapSubmodule ℝ : ℝ →ᵇ E)
        ((hmap_in φ₂.1 φ₂.2).1.toRapSubmodule ℝ : ℝ →ᵇ E) ≤
        q * dist (φ₁.1 : ℝ →ᵇ E) (φ₂.1 : ℝ →ᵇ E)
    rw [dist_eq_norm, dist_eq_norm,
      BoundedContinuousFunction.norm_le (mul_nonneg hq_nonneg (norm_nonneg _))]
    intro t
    have hc₁ := hF_rap (φ₁.1 : ℝ →ᵇ E) φ₁.1.2 fun s ↦ mem_closedBall_zero_iff.mpr (φ₁.2 s)
    have hc₂ := hF_rap (φ₂.1 : ℝ →ᵇ E) φ₂.1.2 fun s ↦ mem_closedBall_zero_iff.mpr (φ₂.2 s)
    have hi₁ := hd.integrable_greenKernel_apply hc₁.1.1.continuous hc₁.1.2 t
    have hi₂ := hd.integrable_greenKernel_apply hc₂.1.1.continuous hc₂.1.2 t
    have hsub_eq : (((hmap_in φ₁.1 φ₁.2).1.toRapSubmodule ℝ : ℝ →ᵇ E) -
        ((hmap_in φ₂.1 φ₂.2).1.toRapSubmodule ℝ : ℝ →ᵇ E)) t =
        ∫ s : ℝ, greenKernel L P t s
          (F s ((φ₁.1 : ℝ →ᵇ E) s) ((φ₁.1 : ℝ →ᵇ E) (s - τ)) -
            F s ((φ₂.1 : ℝ →ᵇ E) s) ((φ₂.1 : ℝ →ᵇ E) (s - τ))) := by
      simp only [FunLike.coe_sub, Pi.sub_apply,
        IsRemotelyAlmostPeriodic.coe_toRapSubmodule_apply]
      rw [← integral_sub hi₁ hi₂]
      exact integral_congr_ae (Filter.Eventually.of_forall fun s ↦ by
        dsimp only; rw [← (greenKernel L P t s).map_sub])
    rw [hsub_eq]
    set D : ℝ := ‖(φ₁.1 : ℝ →ᵇ E) - (φ₂.1 : ℝ →ᵇ E)‖
    have hlip_s : ∀ s : ℝ,
        ‖F s ((φ₁.1 : ℝ →ᵇ E) s) ((φ₁.1 : ℝ →ᵇ E) (s - τ)) -
          F s ((φ₂.1 : ℝ →ᵇ E) s) ((φ₂.1 : ℝ →ᵇ E) (s - τ))‖ ≤ (M₁ + M₂) * D := fun s ↦ by
      have h1 := hflip s _ (mem_closedBall_zero_iff.mpr (φ₁.2 s))
        _ (mem_closedBall_zero_iff.mpr (φ₁.2 (s - τ)))
        _ (mem_closedBall_zero_iff.mpr (φ₂.2 s))
        _ (mem_closedBall_zero_iff.mpr (φ₂.2 (s - τ)))
      have hd1 := BoundedContinuousFunction.norm_coe_le_norm
        ((φ₁.1 : ℝ →ᵇ E) - (φ₂.1 : ℝ →ᵇ E)) s
      have hd2 := BoundedContinuousFunction.norm_coe_le_norm
        ((φ₁.1 : ℝ →ᵇ E) - (φ₂.1 : ℝ →ᵇ E)) (s - τ)
      refine h1.trans ?_
      calc M₁ * ‖(φ₁.1 : ℝ →ᵇ E) s - (φ₂.1 : ℝ →ᵇ E) s‖ +
              M₂ * ‖(φ₁.1 : ℝ →ᵇ E) (s - τ) - (φ₂.1 : ℝ →ᵇ E) (s - τ)‖
          ≤ M₁ * D + M₂ * D := add_le_add (mul_le_mul_of_nonneg_left hd1 hM₁)
              (mul_le_mul_of_nonneg_left hd2 hM₂)
        _ = (M₁ + M₂) * D := by ring
    calc ‖∫ s : ℝ, greenKernel L P t s
            (F s ((φ₁.1 : ℝ →ᵇ E) s) ((φ₁.1 : ℝ →ᵇ E) (s - τ)) -
              F s ((φ₂.1 : ℝ →ᵇ E) s) ((φ₂.1 : ℝ →ᵇ E) (s - τ)))‖
        ≤ (2 * K / α) * ((M₁ + M₂) * D) :=
          hd.norm_integral_greenKernel_apply_le
            (mul_nonneg (add_nonneg hM₁ hM₂) (norm_nonneg _)) hlip_s t
      _ = q * D := by dsimp [q]; ring
  have : Nonempty B₀ := ⟨⟨0, fun _ ↦ by simp [hr.le]⟩⟩
  have : CompleteSpace B₀ := hB₀_closed.isComplete.completeSpace_coe
  let uB : B₀ := hT_contr.fixedPoint T
  have hu_eq : (uB.1 : ℝ →ᵇ E) = fun t ↦
      ∫ s : ℝ, greenKernel L P t s
        (F s ((uB.1 : ℝ →ᵇ E) s) ((uB.1 : ℝ →ᵇ E) (s - τ))) := by
    ext t
    simpa only [T, IsRemotelyAlmostPeriodic.coe_toRapSubmodule_apply] using
      congrArg (fun x : B₀ ↦ (x.1 : ℝ →ᵇ E) t) hT_contr.fixedPoint_isFixedPt.symm
  have hcomp_u := hF_rap (uB.1 : ℝ →ᵇ E) uB.1.2 fun t ↦ mem_closedBall_zero_iff.mpr (uB.2 t)
  have hu_sol := (hd.isRAPSol_iff_eq_greenIntegral hL_rap hcomp_u).mpr hu_eq
  have hu_del : IsDelayedRAPSolution (fun t x y ↦ L t x + F t x y) τ (uB.1 : ℝ →ᵇ E) :=
    ⟨hu_sol.1, hu_sol.2⟩
  have hu_ball : ∀ t : ℝ, (uB.1 : ℝ →ᵇ E) t ∈ closedBall (0 : E) r :=
    fun t ↦ mem_closedBall_zero_iff.mpr (uB.2 t)
  refine ⟨(uB.1 : ℝ →ᵇ E), ⟨hu_del, hu_ball⟩, fun v ⟨hv_del, hv_ball⟩ ↦ ?_⟩
  have hzero := norm_sub_le_of_isDelayedRAPSolution hd hL_rap hM₁ hM₂ hM_lt hflip
    hv_del hu_del hv_ball hu_ball (hF_rap v hv_del.2 hv_ball) hcomp_u le_rfl
    (fun t ↦ by simp only [sub_self, norm_zero, le_rfl])
  ext t
  exact sub_eq_zero.mp (norm_le_zero_iff.mp ((hzero t).trans_eq (mul_zero _)))

private lemma existsUnique_shifted_delayed_family
    {L : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {G F : ℝ → ℝ → E → E → E} {ξ : ℝ → E} {τ r ν₀ M₁ M₂ Bg : ℝ}
    (hd : HasExpDichotomy L α K P) (hL_rap : IsRemotelyAlmostPeriodic L)
    (hξ_ode : ∀ t : ℝ, HasDerivAt ξ (G 0 t (ξ t) (ξ (t - τ))) t)
    (hξ_rap : IsRemotelyAlmostPeriodic ξ)
    (hr : 0 < r) (hν₀ : 0 < ν₀) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hBg0 : 0 ≤ Bg)
    (hsum_lt : M₁ + M₂ < α / (2 * K))
    (hGF : ∀ ν t y w, G ν t y w =
      G 0 t (ξ t) (ξ (t - τ)) + (L t (y - ξ t) + F ν t (y - ξ t) (w - ξ (t - τ))))
    (hF_rap : ∀ ν : ℝ, ∀ u : ℝ → E, IsRemotelyAlmostPeriodic u →
      (∀ t : ℝ, u t ∈ closedBall (0 : E) r) →
      IsRemotelyAlmostPeriodic (fun t ↦ F ν t (u t) (u (t - τ))))
    (hF_bdd : ∀ ν ∈ Icc 0 ν₀, ∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r,
      ∀ w ∈ closedBall (0 : E) r, ‖F ν t u w‖ ≤ (α / (2 * K)) * r)
    (hF_lip : ∀ ν ∈ Icc 0 ν₀, ∀ t : ℝ,
      ∀ x₁ ∈ closedBall (0 : E) r, ∀ y₁ ∈ closedBall (0 : E) r,
      ∀ x₂ ∈ closedBall (0 : E) r, ∀ y₂ ∈ closedBall (0 : E) r,
        ‖F ν t x₁ y₁ - F ν t x₂ y₂‖ ≤ M₁ * ‖x₁ - x₂‖ + M₂ * ‖y₁ - y₂‖)
    (hF_ν : ∀ ν ∈ Icc 0 ν₀, ∀ ν' ∈ Icc 0 ν₀, ∀ t : ℝ,
      ∀ u ∈ closedBall (0 : E) r, ∀ w ∈ closedBall (0 : E) r,
        ‖F ν t u w - F ν' t u w‖ ≤ |ν - ν'| * Bg) :
    (∀ ν ∈ Icc 0 ν₀, ∃! ψ : ℝ → E,
      IsDelayedRAPSolution (G ν) τ ψ ∧ (∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r)) ∧
    (∀ ψ : ℝ → ℝ → E,
      (∀ ν ∈ Icc 0 ν₀, IsDelayedRAPSolution (G ν) τ (ψ ν) ∧ (∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r)) →
      (∀ ν' ∈ Icc 0 ν₀, ∀ ε > 0, ∃ η > 0, ∀ ν ∈ Icc 0 ν₀, |ν - ν'| < η →
        ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ ε) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) ∧
      (∀ t : ℝ, Tendsto (fun ν ↦ ψ ν t) (nhdsWithin 0 (Icc 0 ν₀)) (nhds (ξ t)))) := by
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  have h1q : 0 < 1 - 2 * K * (M₁ + M₂) / α := sub_pos.mpr <| (div_lt_one hα).mpr <| by
    have hmul := mul_lt_mul_of_pos_left hsum_lt (by positivity : 0 < 2 * K)
    have hrhs : 2 * K * (α / (2 * K)) = α := by field_simp [hK.ne']
    linarith
  have h_equiv : ∀ ν : ℝ, ∀ ψ : ℝ → E,
      (IsDelayedRAPSolution (G ν) τ ψ ∧ ∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r) ↔
      (IsDelayedRAPSolution (fun t x y ↦ L t x + F ν t x y) τ (fun t ↦ ψ t - ξ t) ∧
        ∀ t : ℝ, ψ t - ξ t ∈ closedBall (0 : E) r) := fun ν ψ ↦ by
    constructor
    · rintro ⟨⟨hψ_ode, hψ_rap⟩, hψ_tube⟩
      refine ⟨⟨fun t ↦ ((hψ_ode t).sub (hξ_ode t)).congr_deriv ?_, hψ_rap.sub hξ_rap⟩,
        fun t ↦ mem_closedBall_zero_iff.mpr (hψ_tube t)⟩
      rw [hGF ν t (ψ t) (ψ (t - τ))]; exact add_sub_cancel_left _ _
    · rintro ⟨⟨hu_ode, hu_rap⟩, hu_ball⟩
      have hψ_eq : ψ = fun t ↦ (ψ t - ξ t) + ξ t := by ext t; exact (sub_add_cancel _ _).symm
      refine ⟨⟨fun t ↦ ?_, by rw [hψ_eq]; exact hu_rap.add hξ_rap⟩,
        fun t ↦ mem_closedBall_zero_iff.mp (hu_ball t)⟩
      rw [hψ_eq]
      refine ((hu_ode t).add (hξ_ode t)).congr_deriv ?_
      rw [hGF ν t ((ψ t - ξ t) + ξ t) ((ψ (t - τ) - ξ (t - τ)) + ξ (t - τ))]
      simp only [add_sub_cancel_right]; exact add_comm _ _
  have h_exist : ∀ ν ∈ Icc 0 ν₀, ∃! u : ℝ → E,
      IsDelayedRAPSolution (fun t x y ↦ L t x + F ν t x y) τ u ∧
        (∀ t : ℝ, u t ∈ closedBall (0 : E) r) := fun ν hν ↦
    existsUnique_delayedRapSol_green_contraction hd hL_rap hr (hF_rap ν) (hF_bdd ν hν)
      ⟨M₁, M₂, hM₁, hM₂, hsum_lt, hF_lip ν hν⟩
  refine ⟨fun ν hν ↦ ?_, fun ψ hψ ↦ ?_⟩
  · obtain ⟨u, hu_prop, hu_uniq⟩ := h_exist ν hν
    refine ⟨fun t ↦ u t + ξ t, (h_equiv ν (fun t ↦ u t + ξ t)).mpr
      (by simpa only [add_sub_cancel_right] using hu_prop), fun ψ' hψ' ↦ ?_⟩
    ext t; exact sub_eq_iff_eq_add.mp (congrFun (hu_uniq _ ((h_equiv ν ψ').mp hψ')) t)
  · set C : ℝ := ((2 * K / α) / (1 - 2 * K * (M₁ + M₂) / α)) * Bg
    have h0_mem : (0 : ℝ) ∈ Icc 0 ν₀ := ⟨le_rfl, hν₀.le⟩
    have hψ0_eq : ψ 0 = ξ := by
      obtain ⟨_, _, huniq⟩ := h_exist 0 h0_mem
      have h1_u := huniq (fun t ↦ ψ 0 t - ξ t) ((h_equiv 0 (ψ 0)).mp (hψ 0 h0_mem))
      have h0_sol : IsDelayedRAPSolution (fun t x y ↦ L t x + F 0 t x y) τ 0 ∧
          (∀ t : ℝ, (0 : E) ∈ closedBall (0 : E) r) := by
        refine ⟨⟨fun t ↦ ?_, isRemotelyAlmostPeriodic_const (0 : E)⟩, fun _ ↦
          mem_closedBall_zero_iff.mpr (by simpa only [norm_zero] using hr.le)⟩
        have hzero : L t 0 + F 0 t 0 0 = 0 := by
          have h0 := hGF 0 t (ξ t) (ξ (t - τ)); simp only [sub_self] at h0
          simpa only [add_sub_cancel_left, sub_self] using
            congrArg (fun z ↦ z - G 0 t (ξ t) (ξ (t - τ))) h0.symm
        change HasDerivAt (fun _ : ℝ ↦ (0 : E)) (L t 0 + F 0 t 0 0) t
        simpa only [hzero] using hasDerivAt_const t (0 : E)
      ext t; exact sub_eq_zero.mp (congrFun (h1_u.trans (huniq 0 h0_sol).symm) t)
    refine uniform_cont_and_zero_limit_of_lip (by positivity : 0 ≤ C) h0_mem hψ0_eq
      fun ν hν ν' hν' t ↦ ?_
    obtain ⟨hu_sol, hu_b⟩ := (h_equiv ν (ψ ν)).mp (hψ ν hν)
    obtain ⟨hu'_sol, hu'_b⟩ := (h_equiv ν' (ψ ν')).mp (hψ ν' hν')
    have hbd := norm_sub_le_of_isDelayedRAPSolution hd hL_rap hM₁ hM₂ hsum_lt (hF_lip ν hν)
      hu_sol hu'_sol hu_b hu'_b (hF_rap ν _ hu_sol.2 hu_b) (hF_rap ν' _ hu'_sol.2 hu'_b)
      (mul_nonneg (abs_nonneg _) hBg0)
      (fun s ↦ hF_ν ν hν ν' hν' s _ (hu'_b s) _ (hu'_b (s - τ))) t
    rw [show ψ ν t - ψ ν' t = (ψ ν t - ξ t) - (ψ ν' t - ξ t) by abel]
    exact hbd.trans_eq (by dsimp [C]; ring)

/-- Perturbation of a linear remotely almost periodic system by a small delayed nonlinearity:
given `HypothesisH1 A α K P`, `HypothesisH4Prime g`, a remotely almost periodic solution `ξ` of
`z'(t) = A(t) z(t) + h(t)`, any delay `τ : ℝ`, and any fixed tube radius `r > 0`, there exists
`ν₀ > 0` such that for every `ν ∈ [0, ν₀]`, the delayed system
`y'(t) = A(t) y(t) + h(t) + ν • g(t, y(t), y(t - τ))` admits a unique delayed remotely almost
periodic solution `ψ` in `{ψ | ∀ t, ‖ψ t - ξ t‖ ≤ r}`; moreover, any such solution family
`ν ↦ ψ ν` is uniformly continuous in `ν ∈ [0, ν₀]` in the supremum norm and converges uniformly
(hence pointwise) to `ξ` as `ν → 0⁺`. -/
theorem delayed_linear_rap_existence_uniqueness
    {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {h : ℝ → E} {g : ℝ → E → E → E} {ξ : ℝ → E}
    (h1 : HypothesisH1 A α K P) (hg : HypothesisH4Prime g)
    (hξ_sol : IsRAPSolution (fun t z ↦ A t z + h t) ξ) (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ν₀ > 0,
      (∀ ν ∈ Icc 0 ν₀, ∃! ψ : ℝ → E,
        IsDelayedRAPSolution (fun t y w ↦ A t y + h t + ν • g t y w) τ ψ ∧
        (∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r)) ∧
      (∀ ψ : ℝ → ℝ → E,
        (∀ ν ∈ Icc 0 ν₀,
          IsDelayedRAPSolution (fun t y w ↦ A t y + h t + ν • g t y w) τ (ψ ν) ∧
          (∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r)) →
        (∀ ν' ∈ Icc 0 ν₀, ∀ ε > 0, ∃ η > 0, ∀ ν ∈ Icc 0 ν₀, |ν - ν'| < η →
          ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ ε) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) ∧
        (∀ t : ℝ, Tendsto (fun ν ↦ ψ ν t) (nhdsWithin 0 (Icc 0 ν₀)) (nhds (ξ t)))) := by
  rcases h1 with ⟨hA_rap, hd, _⟩
  have hα : 0 < α := hd.rate_pos
  have hK : 0 < K := hd.const_pos
  rcases hξ_sol.2.1.exists_nonneg_bound with ⟨Cξ, hCξ0, hCξ⟩
  set r_tilde : ℝ := r + Cξ + 1
  have hr_tilde : 0 < r_tilde := by positivity
  obtain ⟨Bg, hBg0, hBg⟩ := hg.exists_nonneg_bound hr_tilde
  obtain ⟨M₁, hM₁0, hM₁_lip⟩ := hg.2 r_tilde hr_tilde
  set ν₀ : ℝ := min 1 (min (((α / (2 * K)) * r) / (Bg + 1)) ((α / (8 * K)) / (M₁ + 1)))
  have hν₀_pos : 0 < ν₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hshift_in : ∀ s : ℝ, ∀ u : E, u ∈ closedBall (0 : E) r →
      u + ξ s ∈ closedBall (0 : E) r_tilde := fun s u hu ↦ mem_closedBall_zero_iff.mpr <|
    (norm_add_le _ _).trans (by dsimp [r_tilde]; linarith [mem_closedBall_zero_iff.mp hu, hCξ s])
  let F : ℝ → ℝ → E → E → E := fun ν t u w ↦ ν • g t (u + ξ t) (w + ξ (t - τ))
  have hF_rap : ∀ ν : ℝ, ∀ u : ℝ → E, IsRemotelyAlmostPeriodic u →
      (∀ t : ℝ, u t ∈ closedBall (0 : E) r) →
      IsRemotelyAlmostPeriodic (fun t ↦ F ν t (u t) (u (t - τ))) := fun ν u hu hu_b ↦ by
    have hu_sh := hu.add hξ_sol.2
    have hw_sh := (hu.comp_sub_right τ).add (hξ_sol.2.comp_sub_right τ)
    exact ((hg.comp_rap hr_tilde hu_sh hw_sh (fun t ↦ hshift_in t (u t) (hu_b t))
      (fun t ↦ hshift_in (t - τ) (u (t - τ)) (hu_b (t - τ)))).1).const_smul ν
  have hF_bdd : ∀ ν ∈ Icc 0 ν₀, ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) r,
      ∀ y ∈ closedBall (0 : E) r, ‖F ν t x y‖ ≤ (α / (2 * K)) * r := fun ν hν t x hx y hy ↦ by
    have hν_le : ν ≤ ((α / (2 * K)) * r) / (Bg + 1) :=
      hν.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    rw [norm_smul, Real.norm_of_nonneg hν.1]
    calc ν * ‖g t (x + ξ t) (y + ξ (t - τ))‖
        ≤ ν * Bg := mul_le_mul_of_nonneg_left
          (hBg t _ (hshift_in t x hx) _ (hshift_in (t - τ) y hy)) hν.1
      _ ≤ (((α / (2 * K)) * r) / (Bg + 1)) * (Bg + 1) :=
          mul_le_mul hν_le (by linarith) hBg0 (by positivity)
      _ = (α / (2 * K)) * r := div_mul_cancel₀ _ (by positivity : (0 : ℝ) < Bg + 1).ne'
  have hν_M₁_le : ∀ ν ∈ Icc 0 ν₀, ν * M₁ ≤ α / (8 * K) := fun ν hν ↦ by
    have hν_le : ν ≤ (α / (8 * K)) / (M₁ + 1) :=
      hν.2.trans ((min_le_right _ _).trans (min_le_right _ _))
    calc ν * M₁ ≤ ((α / (8 * K)) / (M₁ + 1)) * (M₁ + 1) :=
          mul_le_mul hν_le (by linarith) hM₁0 (by positivity)
      _ = α / (8 * K) := div_mul_cancel₀ _ (by positivity : (0 : ℝ) < M₁ + 1).ne'
  have hF_lip : ∀ ν ∈ Icc 0 ν₀, ∀ t : ℝ,
      ∀ x₁ ∈ closedBall (0 : E) r, ∀ y₁ ∈ closedBall (0 : E) r,
      ∀ x₂ ∈ closedBall (0 : E) r, ∀ y₂ ∈ closedBall (0 : E) r,
        ‖F ν t x₁ y₁ - F ν t x₂ y₂‖ ≤
          (α / (8 * K)) * ‖x₁ - x₂‖ + (α / (8 * K)) * ‖y₁ - y₂‖ :=
    fun ν hν t x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ by
      have hg_d := hM₁_lip t _ (hshift_in t x₁ hx₁) _ (hshift_in (t - τ) y₁ hy₁)
        _ (hshift_in t x₂ hx₂) _ (hshift_in (t - τ) y₂ hy₂)
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at hg_d
      dsimp only [F]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hν.1]
      calc ν * ‖g t (x₁ + ξ t) (y₁ + ξ (t - τ)) - g t (x₂ + ξ t) (y₂ + ξ (t - τ))‖
          ≤ ν * (M₁ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) := mul_le_mul_of_nonneg_left hg_d hν.1
        _ = (ν * M₁) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by ring
        _ ≤ (α / (8 * K)) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
            mul_le_mul_of_nonneg_right (hν_M₁_le ν hν) (by positivity)
        _ = (α / (8 * K)) * ‖x₁ - x₂‖ + (α / (8 * K)) * ‖y₁ - y₂‖ := by ring
  have hsum_lt : α / (8 * K) + α / (8 * K) < α / (2 * K) := by
    calc α / (8 * K) + α / (8 * K) = (1 / 4) * (α / K) := by ring
      _ < (1 / 2) * (α / K) := mul_lt_mul_of_pos_right (by norm_num) (div_pos hα hK)
      _ = α / (2 * K) := by ring
  refine ⟨ν₀, hν₀_pos, existsUnique_shifted_delayed_family hd hA_rap
    (fun t ↦ (hξ_sol.1 t).congr_deriv (by simp)) hξ_sol.2 hr hν₀_pos (by positivity)
    (by positivity) hBg0 hsum_lt
    (fun ν t y w ↦ by dsimp only [F]; simp only [map_sub, sub_add_cancel, zero_smul]; abel)
    hF_rap hF_bdd hF_lip (fun ν _ ν' _ s u hu w hw ↦ ?_)⟩
  dsimp only [F]
  rw [← sub_smul, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hBg s _ (hshift_in s u hu) _ (hshift_in (s - τ) w hw))
    (abs_nonneg _)

/-- Combined linear generator and delayed perturbation theorem under `HypothesisH1 A α K P`,
`IsRemotelyAlmostPeriodic h`, and `HypothesisH4Prime g`: `z' = A(t) z + h(t)` admits a unique
remotely almost periodic solution `ξ`, and for any `r > 0` and delay `τ : ℝ` there exists
`ν₀ > 0` such that `y'(t) = A(t) y(t) + h(t) + ν • g(t, y(t), y(t - τ))` has a unique delayed
`RAP` solution in the `r`-tube around `ξ` for all `ν ∈ [0, ν₀]`, varying uniformly continuously
in `ν` and converging uniformly to `ξ` as `ν → 0⁺`. -/
theorem delayed_linear_rap_of_rap_forcing
    {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    {h : ℝ → E} {g : ℝ → E → E → E}
    (h1 : HypothesisH1 A α K P) (hh : IsRemotelyAlmostPeriodic h)
    (hg : HypothesisH4Prime g) (τ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ ξ : ℝ → E,
      (IsRAPSolution (fun t z ↦ A t z + h t) ξ ∧
        ∀ z : ℝ → E, IsRAPSolution (fun t y ↦ A t y + h t) z → z = ξ) ∧
      ∃ ν₀ > 0,
        (∀ ν ∈ Icc 0 ν₀, ∃! ψ : ℝ → E,
          IsDelayedRAPSolution (fun t y w ↦ A t y + h t + ν • g t y w) τ ψ ∧
          (∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r)) ∧
        (∀ ψ : ℝ → ℝ → E,
          (∀ ν ∈ Icc 0 ν₀,
            IsDelayedRAPSolution (fun t y w ↦ A t y + h t + ν • g t y w) τ (ψ ν) ∧
            (∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r)) →
          (∀ ν' ∈ Icc 0 ν₀, ∀ ε > 0, ∃ η > 0, ∀ ν ∈ Icc 0 ν₀, |ν - ν'| < η →
            ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ ε) ∧
          (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) ∧
          (∀ t : ℝ, Tendsto (fun ν ↦ ψ ν t) (nhdsWithin 0 (Icc 0 ν₀)) (nhds (ξ t)))) := by
  obtain ⟨ξ, hξ_sol, hξ_uniq⟩ := existsUnique_rapSol_linear_generator h1 hh
  exact ⟨ξ, ⟨hξ_sol, hξ_uniq⟩, delayed_linear_rap_existence_uniqueness h1 hg hξ_sol τ hr⟩

end LinearDelayedSystems

/-! ### 3. Repaired nonlinear delayed theorem -/

section NonlinearDelayedTaylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Under `HypothesisH3Smooth f` and boundedness of `ξ`, the second-order Taylor remainder
`f₂(t, u) = f(t, u + ξ(t)) - f(t, ξ(t)) - D_x f(t, ξ(t)) u` satisfies quadratic norm bounds and
`O(r)` Lipschitz bounds uniformly in `t ∈ ℝ` on `closedBall 0 r` for all `r ∈ (0, 1]`. -/
private lemma second_order_remainder_bounds_smooth {f : ℝ → E → E} {ξ : ℝ → E}
    (h3s : HypothesisH3Smooth f) (hξ_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖ξ t‖ ≤ C) :
    ∃ N₁ N₂ : ℝ, 0 ≤ N₁ ∧ 0 ≤ N₂ ∧ ∀ r ∈ Ioc (0 : ℝ) 1,
      (∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r,
        ‖f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u‖ ≤ N₁ * ‖u‖ ^ 2) ∧
      (∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r, ∀ v ∈ closedBall (0 : E) r,
        ‖(f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u) -
          (f t (v + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) v)‖ ≤
          (N₁ * r + N₂ * r ^ 2 / 2) * ‖u - v‖) := by
  rcases hξ_bdd with ⟨Cξ, hCξ⟩
  set R : ℝ := 1 + max Cξ 0 + 1
  rcases h3s.2 R (by positivity) with ⟨⟨N₁₀, hN₁⟩, ⟨N₂₀, _⟩⟩
  set N₁ : ℝ := max N₁₀ 0
  set N₂ : ℝ := max N₂₀ 0
  have hN₁0 : 0 ≤ N₁ := le_max_right _ _
  have hN₂0 : 0 ≤ N₂ := le_max_right _ _
  refine ⟨N₁, N₂, hN₁0, hN₂0, fun r ⟨hr, hr1⟩ ↦ ?_⟩
  have hball_pt : ∀ t : ℝ, ∀ w : E, ‖w‖ ≤ r → ∀ θ ∈ Icc (0 : ℝ) 1,
      w + ξ t ∈ closedBall (0 : E) R ∧ (θ • w) + ξ t ∈ closedBall (0 : E) R := by
    intro t w hw θ hθ
    have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2⟩
    refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr ?_⟩
    · calc ‖w + ξ t‖ ≤ ‖w‖ + ‖ξ t‖ := norm_add_le _ _
        _ ≤ 1 + max Cξ 0 := add_le_add (hw.trans hr1) ((hCξ t).trans (le_max_left _ _))
        _ ≤ R := by dsimp [R]; linarith
    · calc ‖θ • w + ξ t‖ ≤ |θ| * ‖w‖ + ‖ξ t‖ := by
            simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le (θ • w) (ξ t)
        _ ≤ 1 * 1 + max Cξ 0 :=
            add_le_add (mul_le_mul hθ1 (hw.trans hr1) (norm_nonneg _) zero_le_one)
              ((hCξ t).trans (le_max_left _ _))
        _ ≤ R := by dsimp [R]; linarith
  have hf_lip_deriv : ∀ t : ℝ, ∀ x ∈ closedBall (0 : E) R, ∀ y ∈ closedBall (0 : E) R,
      ‖fderiv ℝ (f t) x - fderiv ℝ (f t) y‖ ≤ N₁ * ‖x - y‖ := fun t x hx y hy ↦ by
    have hf1 : ContDiff ℝ 1 (fderiv ℝ (f t)) := (contDiff_succ_iff_fderiv.mp (h3s.1 t)).2.2
    exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hf1.differentiable (by norm_num) z)
      (fun z hz ↦ (hN₁ t z hz).trans (le_max_left _ _)) hy hx
  have h_quad : ∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r,
      ‖f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u‖ ≤ N₁ * ‖u‖ ^ 2 := by
    intro t u hu
    have hu_r : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
    have hdiff_f : Differentiable ℝ (f t) := (h3s.1 t).differentiable (by norm_num)
    have hγ : ∀ θ : ℝ, HasDerivAt (fun s : ℝ ↦ f t (s • u + ξ t) - s • fderiv ℝ (f t) (ξ t) u)
        ((fderiv ℝ (f t) (θ • u + ξ t) - fderiv ℝ (f t) (ξ t)) u) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ s • u + ξ t) u θ := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id θ).smul_const u).add_const (ξ t)
      have h2 := (hdiff_f (θ • u + ξ t)).hasFDerivAt.comp_hasDerivAt θ h1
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
        simp only [one_smul, zero_smul, zero_add]; abel
      calc ‖f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u‖
          = ‖(f t ((1 : ℝ) • u + ξ t) - (1 : ℝ) • fderiv ℝ (f t) (ξ t) u) -
              (f t ((0 : ℝ) • u + ξ t) - (0 : ℝ) • fderiv ℝ (f t) (ξ t) u)‖ :=
            congrArg norm h_eq.symm
        _ ≤ N₁ * ‖u‖ ^ 2 * (1 - 0) := hseg
        _ = N₁ * ‖u‖ ^ 2 := by ring
    · have hθ_in := (hball_pt t u hu_r θ (Ico_subset_Icc_self hθ)).2
      have hξ_in : ξ t ∈ closedBall (0 : E) R := by
        simpa only [zero_add] using
          (hball_pt t 0 (norm_zero.le.trans hr.le) 0 (left_mem_Icc.mpr zero_le_one)).1
      have hθ1 : |θ| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.1], hθ.2.le⟩
      calc ‖(fderiv ℝ (f t) (θ • u + ξ t) - fderiv ℝ (f t) (ξ t)) u‖
          ≤ ‖fderiv ℝ (f t) (θ • u + ξ t) - fderiv ℝ (f t) (ξ t)‖ * ‖u‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (N₁ * ‖(θ • u + ξ t) - ξ t‖) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (hf_lip_deriv t _ hθ_in _ hξ_in) (norm_nonneg _)
        _ = (N₁ * (|θ| * ‖u‖)) * ‖u‖ := by
            rw [add_sub_cancel_right, norm_smul, Real.norm_eq_abs]
        _ ≤ (N₁ * (1 * ‖u‖)) * ‖u‖ := by gcongr
        _ = N₁ * ‖u‖ ^ 2 := by ring
  refine ⟨h_quad, fun t u hu v hv ↦ ?_⟩
  let F₂ : E → E := fun w ↦ f t (w + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) w
  have hF₂_deriv : ∀ w : E, HasFDerivAt F₂
      (fderiv ℝ (f t) (w + ξ t) - fderiv ℝ (f t) (ξ t)) w := fun w ↦ by
    have hdiff_f := (h3s.1 t).differentiable (by norm_num) (w + ξ t)
    have h1 : HasFDerivAt (fun z : E ↦ f t (z + ξ t)) (fderiv ℝ (f t) (w + ξ t)) w := by
      have htr : HasFDerivAt (fun z : E ↦ z + ξ t) (ContinuousLinearMap.id ℝ E) w :=
        (hasFDerivAt_id w).add_const (ξ t)
      simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using
        hdiff_f.hasFDerivAt.comp w htr
    exact (h1.sub_const (f t (ξ t))).sub (fderiv ℝ (f t) (ξ t)).hasFDerivAt
  have hbound_w : ∀ w ∈ closedBall (0 : E) r,
      ‖fderiv ℝ (f t) (w + ξ t) - fderiv ℝ (f t) (ξ t)‖ ≤ N₁ * r + N₂ * r ^ 2 / 2 := by
    intro w hw
    have hw_r : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
    have hw_in := (hball_pt t w hw_r 0 (left_mem_Icc.mpr zero_le_one)).1
    have hξ_in : ξ t ∈ closedBall (0 : E) R := by
      simpa only [zero_add] using
        (hball_pt t 0 (norm_zero.le.trans hr.le) 0 (left_mem_Icc.mpr zero_le_one)).1
    calc ‖fderiv ℝ (f t) (w + ξ t) - fderiv ℝ (f t) (ξ t)‖
        ≤ N₁ * ‖(w + ξ t) - ξ t‖ := hf_lip_deriv t _ hw_in _ hξ_in
      _ = N₁ * ‖w‖ := by rw [add_sub_cancel_right]
      _ ≤ N₁ * r := mul_le_mul_of_nonneg_left hw_r hN₁0
      _ ≤ N₁ * r + N₂ * r ^ 2 / 2 := le_add_of_nonneg_right (by positivity)
  exact (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun w _ ↦ (hF₂_deriv w).hasFDerivWithinAt) hbound_w hv hu

/-- Small-radius selection for the second-order Taylor remainder: given `α > 0` and `K > 0`,
there exists `r > 0` on which the remainder has norm at most `(α / (8 K)) r` and spatial Lipschitz
constant at most `α / (4 K)`. -/
private lemma exists_taylor_tube_radius {f : ℝ → E → E} {ξ : ℝ → E} {α K : ℝ}
    (hα : 0 < α) (hK : 0 < K) (h3s : HypothesisH3Smooth f)
    (hξ_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖ξ t‖ ≤ C) :
    ∃ r > 0,
      (∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r,
        ‖f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u‖ ≤ (α / (8 * K)) * r) ∧
      (∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r, ∀ v ∈ closedBall (0 : E) r,
        ‖(f t (u + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) u) -
          (f t (v + ξ t) - f t (ξ t) - fderiv ℝ (f t) (ξ t) v)‖ ≤
          (α / (4 * K)) * ‖u - v‖) := by
  obtain ⟨N₁, N₂, hN₁0, hN₂0, hrem⟩ := second_order_remainder_bounds_smooth h3s hξ_bdd
  set denom : ℝ := max (8 * K * (N₁ + N₂ + 1)) 1
  have hdenom : 0 < denom := by positivity
  set r : ℝ := min 1 (α / denom)
  have hr : 0 < r := lt_min zero_lt_one (div_pos hα hdenom)
  have hr_le1 : r ≤ 1 := min_le_left _ _
  have hr_le_d : r ≤ α / denom := min_le_right _ _
  obtain ⟨hquad, hlip_f₂⟩ := hrem r ⟨hr, hr_le1⟩
  have hN₁_r : N₁ * r ≤ α / (8 * K) := by
    refine (mul_le_mul_of_nonneg_left hr_le_d hN₁0).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hdenom (by positivity)]
    have hd_ge : 8 * K * N₁ ≤ denom :=
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans (le_max_left _ _)
    calc N₁ * α * (8 * K) = α * (8 * K * N₁) := by ring
      _ ≤ α * denom := mul_le_mul_of_nonneg_left hd_ge hα.le
  have hL_f₂ : N₁ * r + N₂ * r ^ 2 / 2 ≤ α / (4 * K) := by
    have hr2 : r ^ 2 ≤ r := by nlinarith
    refine ((by nlinarith : N₁ * r + N₂ * r ^ 2 / 2 ≤ (N₁ + N₂ + 1) * r).trans
      (mul_le_mul_of_nonneg_left hr_le_d (by positivity))).trans ?_
    rw [mul_div_assoc', div_le_div_iff₀ hdenom (by positivity)]
    have hd_ge : 4 * K * (N₁ + N₂ + 1) ≤ denom :=
      (by nlinarith : 4 * K * (N₁ + N₂ + 1) ≤ 8 * K * (N₁ + N₂ + 1)).trans (le_max_left _ _)
    calc (N₁ + N₂ + 1) * α * (4 * K) = α * (4 * K * (N₁ + N₂ + 1)) := by ring
      _ ≤ α * denom := mul_le_mul_of_nonneg_left hd_ge hα.le
  refine ⟨r, hr, fun t u hu ↦ ?_, fun t u hu v hv ↦
    (hlip_f₂ t u hu v hv).trans (mul_le_mul_of_nonneg_right hL_f₂ (norm_nonneg _))⟩
  have hu_r : ‖u‖ ≤ r := mem_closedBall_zero_iff.mp hu
  exact (hquad t u hu).trans <|
    (mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg u] : ‖u‖ ^ 2 ≤ r ^ 2) hN₁0).trans
      (by simpa only [sq, mul_assoc] using mul_le_mul_of_nonneg_right hN₁_r hr.le)

end NonlinearDelayedTaylor

section NonlinearDelayedSystems

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Repaired nonlinear delayed remotely almost periodic perturbation theorem: given a remotely
almost periodic solution `ξ` of `z'(t) = f(t, z(t))`, variational dichotomy hypothesis
`HypothesisH2DoublePrime f ξ α K P`, uniform remote almost periodicity of `f` on `closedBall 0 R`
for every `R > 0`, `C²` smoothness `HypothesisH3Smooth f`, delayed perturbation hypothesis
`HypothesisH4Prime g`, and any delay `τ : ℝ`, there exist `r > 0` and `ν₀ > 0` such that for all
`ν ∈ [0, ν₀]`, `y'(t) = f(t, y(t)) + ν • g(t, y(t), y(t - τ))` admits a unique delayed `RAP`
solution `ψ` in `{ψ | ∀ t, ‖ψ t - ξ t‖ ≤ r}`, varying uniformly continuously in `ν` and
converging uniformly (hence pointwise) to `ξ` as `ν → 0⁺`. -/
theorem delayed_nonlinear_rap_existence_uniqueness
    {f : ℝ → E → E} {ξ : ℝ → E} {α K : ℝ} {P : E →L[ℝ] E} {g : ℝ → E → E → E}
    (hξ_sol : IsRAPSolution f ξ)
    (h2'' : HypothesisH2DoublePrime f ξ α K P)
    (hf_rap : ∀ R : ℝ, 0 < R → IsUniformlyRAPOn (closedBall (0 : E) R) f)
    (h3s : HypothesisH3Smooth f)
    (hg : HypothesisH4Prime g) (τ : ℝ) :
    ∃ r > 0, ∃ ν₀ > 0,
      (∀ ν ∈ Icc 0 ν₀, ∃! ψ : ℝ → E,
        IsDelayedRAPSolution (fun t y w ↦ f t y + ν • g t y w) τ ψ ∧
        (∀ t : ℝ, ‖ψ t - ξ t‖ ≤ r)) ∧
      (∀ ψ : ℝ → ℝ → E,
        (∀ ν ∈ Icc 0 ν₀,
          IsDelayedRAPSolution (fun t y w ↦ f t y + ν • g t y w) τ (ψ ν) ∧
          (∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ r)) →
        (∀ ν' ∈ Icc 0 ν₀, ∀ ε > 0, ∃ η > 0, ∀ ν ∈ Icc 0 ν₀, |ν - ν'| < η →
          ∀ t : ℝ, ‖ψ ν t - ψ ν' t‖ ≤ ε) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ ν ∈ Icc 0 (min ν₀ δ), ∀ t : ℝ, ‖ψ ν t - ξ t‖ ≤ ε) ∧
        (∀ t : ℝ, Tendsto (fun ν ↦ ψ ν t) (nhdsWithin 0 (Icc 0 ν₀)) (nhds (ξ t)))) := by
  set B : ℝ → E →L[ℝ] E := fun t ↦ fderiv ℝ (f t) (ξ t)
  rcases h2'' with ⟨hB_rap, hdB, _⟩
  have hα : 0 < α := hdB.rate_pos
  have hK : 0 < K := hdB.const_pos
  rcases hξ_sol.2.1.exists_nonneg_bound with ⟨Cξ, hCξ0, hCξ⟩
  obtain ⟨r, hr, hquad_r, hlip_f₂⟩ := exists_taylor_tube_radius hα hK h3s ⟨Cξ, hCξ⟩
  set r_tilde : ℝ := r + Cξ + 1
  have hr_tilde : 0 < r_tilde := by positivity
  obtain ⟨Bg, hBg0, hBg⟩ := hg.exists_nonneg_bound hr_tilde
  obtain ⟨M₁, hM₁0, hM₁_lip⟩ := hg.2 r_tilde hr_tilde
  set ν₀ : ℝ := min 1 (min (((α / (8 * K)) * r) / (Bg + 1)) ((α / (16 * K)) / (M₁ + 1)))
  have hν₀_pos : 0 < ν₀ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hshift_in : ∀ s : ℝ, ∀ u : E, u ∈ closedBall (0 : E) r →
      u + ξ s ∈ closedBall (0 : E) r_tilde := fun s u hu ↦ mem_closedBall_zero_iff.mpr <|
    (norm_add_le _ _).trans (by dsimp [r_tilde]; linarith [mem_closedBall_zero_iff.mp hu, hCξ s])
  let F : ℝ → ℝ → E → E → E := fun ν t u w ↦
    (f t (u + ξ t) - f t (ξ t) - B t u) + ν • g t (u + ξ t) (w + ξ (t - τ))
  have hF_rap : ∀ ν : ℝ, ∀ u : ℝ → E, IsRemotelyAlmostPeriodic u →
      (∀ t : ℝ, u t ∈ closedBall (0 : E) r) →
      IsRemotelyAlmostPeriodic (fun t ↦ F ν t (u t) (u (t - τ))) := fun ν u hu hu_b ↦ by
    have hu_sh := hu.add hξ_sol.2
    have hw_sh := (hu.comp_sub_right τ).add (hξ_sol.2.comp_sub_right τ)
    have hf_rt := hf_rap r_tilde hr_tilde
    have hf_sh := hf_rt.comp_rap hu_sh fun t ↦ hshift_in t (u t) (hu_b t)
    have hf_xi := hf_rt.comp_rap hξ_sol.2 fun t ↦ mem_closedBall_zero_iff.mpr
      (by dsimp [r_tilde]; linarith [hCξ t])
    have hg_sh := (hg.comp_rap hr_tilde hu_sh hw_sh (fun t ↦ hshift_in t (u t) (hu_b t))
      (fun t ↦ hshift_in (t - τ) (u (t - τ)) (hu_b (t - τ)))).1
    exact ((hf_sh.sub hf_xi).sub (hB_rap.clm_apply hu)).add (hg_sh.const_smul ν)
  have hF_bdd : ∀ ν ∈ Icc 0 ν₀, ∀ t : ℝ, ∀ u ∈ closedBall (0 : E) r,
      ∀ w ∈ closedBall (0 : E) r, ‖F ν t u w‖ ≤ (α / (2 * K)) * r := fun ν hν t u hu w hw ↦ by
    have hν_le : ν ≤ ((α / (8 * K)) * r) / (Bg + 1) :=
      hν.2.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hg_u : ‖ν • g t (u + ξ t) (w + ξ (t - τ))‖ ≤ (α / (8 * K)) * r := by
      rw [norm_smul, Real.norm_of_nonneg hν.1]
      calc ν * ‖g t (u + ξ t) (w + ξ (t - τ))‖
          ≤ ν * Bg := mul_le_mul_of_nonneg_left
            (hBg t _ (hshift_in t u hu) _ (hshift_in (t - τ) w hw)) hν.1
        _ ≤ (((α / (8 * K)) * r) / (Bg + 1)) * (Bg + 1) :=
            mul_le_mul hν_le (by linarith) hBg0 (by positivity)
        _ = (α / (8 * K)) * r := div_mul_cancel₀ _ (by positivity : (0 : ℝ) < Bg + 1).ne'
    calc ‖F ν t u w‖ ≤ ‖f t (u + ξ t) - f t (ξ t) - B t u‖ +
            ‖ν • g t (u + ξ t) (w + ξ (t - τ))‖ := norm_add_le _ _
      _ ≤ (α / (8 * K)) * r + (α / (8 * K)) * r := add_le_add (hquad_r t u hu) hg_u
      _ = (1 / 4) * ((α / K) * r) := by ring
      _ ≤ (1 / 2) * ((α / K) * r) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = (α / (2 * K)) * r := by ring
  have hF_lip : ∀ ν ∈ Icc 0 ν₀, ∀ t : ℝ,
      ∀ x₁ ∈ closedBall (0 : E) r, ∀ y₁ ∈ closedBall (0 : E) r,
      ∀ x₂ ∈ closedBall (0 : E) r, ∀ y₂ ∈ closedBall (0 : E) r,
        ‖F ν t x₁ y₁ - F ν t x₂ y₂‖ ≤
          (5 * α / (16 * K)) * ‖x₁ - x₂‖ + (α / (16 * K)) * ‖y₁ - y₂‖ :=
    fun ν hν t x₁ hx₁ y₁ hy₁ x₂ hx₂ y₂ hy₂ ↦ by
      have hν_M₁ : ν * M₁ ≤ α / (16 * K) := by
        have hν_le : ν ≤ (α / (16 * K)) / (M₁ + 1) :=
          hν.2.trans ((min_le_right _ _).trans (min_le_right _ _))
        calc ν * M₁ ≤ ((α / (16 * K)) / (M₁ + 1)) * (M₁ + 1) :=
              mul_le_mul hν_le (by linarith) hM₁0 (by positivity)
          _ = α / (16 * K) := div_mul_cancel₀ _ (by positivity : (0 : ℝ) < M₁ + 1).ne'
      have hg_d := hM₁_lip t _ (hshift_in t x₁ hx₁) _ (hshift_in (t - τ) y₁ hy₁)
        _ (hshift_in t x₂ hx₂) _ (hshift_in (t - τ) y₂ hy₂)
      rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub] at hg_d
      have hsplit : F ν t x₁ y₁ - F ν t x₂ y₂ =
          ((f t (x₁ + ξ t) - f t (ξ t) - B t x₁) - (f t (x₂ + ξ t) - f t (ξ t) - B t x₂)) +
            ν • (g t (x₁ + ξ t) (y₁ + ξ (t - τ)) - g t (x₂ + ξ t) (y₂ + ξ (t - τ))) := by
        dsimp only [F]; rw [smul_sub]; abel
      rw [hsplit]
      have h2 : ‖ν • (g t (x₁ + ξ t) (y₁ + ξ (t - τ)) - g t (x₂ + ξ t) (y₂ + ξ (t - τ)))‖ ≤
          (α / (16 * K)) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) := by
        rw [norm_smul, Real.norm_of_nonneg hν.1]
        exact (mul_le_mul_of_nonneg_left hg_d hν.1).trans
          ((by ring : ν * (M₁ * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) =
            (ν * M₁) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖)) ▸
            mul_le_mul_of_nonneg_right hν_M₁ (by positivity))
      calc ‖((f t (x₁ + ξ t) - f t (ξ t) - B t x₁) - (f t (x₂ + ξ t) - f t (ξ t) - B t x₂)) +
              ν • (g t (x₁ + ξ t) (y₁ + ξ (t - τ)) - g t (x₂ + ξ t) (y₂ + ξ (t - τ)))‖
          ≤ (α / (4 * K)) * ‖x₁ - x₂‖ + (α / (16 * K)) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖) :=
            (norm_add_le _ _).trans (add_le_add (hlip_f₂ t x₁ hx₁ x₂ hx₂) h2)
        _ = (5 * α / (16 * K)) * ‖x₁ - x₂‖ + (α / (16 * K)) * ‖y₁ - y₂‖ := by ring
  have hsum_lt : 5 * α / (16 * K) + α / (16 * K) < α / (2 * K) := by
    calc 5 * α / (16 * K) + α / (16 * K) = (3 / 8) * (α / K) := by ring
      _ < (1 / 2) * (α / K) := mul_lt_mul_of_pos_right (by norm_num) (div_pos hα hK)
      _ = α / (2 * K) := by ring
  refine ⟨r, hr, ν₀, hν₀_pos, existsUnique_shifted_delayed_family hdB hB_rap
    (fun t ↦ (hξ_sol.1 t).congr_deriv (by simp)) hξ_sol.2 hr hν₀_pos (by positivity)
    (by positivity) hBg0 hsum_lt
    (fun ν t y w ↦ by dsimp only [F]; simp only [map_sub, sub_add_cancel, zero_smul]; abel)
    hF_rap hF_bdd hF_lip (fun ν _ ν' _ s u hu w hw ↦ ?_)⟩
  rw [show F ν s u w - F ν' s u w = (ν - ν') • g s (u + ξ s) (w + ξ (s - τ)) by
    dsimp only [F]; rw [sub_smul]; abel, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hBg s _ (hshift_in s u hu) _ (hshift_in (s - τ) w hw))
    (abs_nonneg _)

end NonlinearDelayedSystems

/-! ### 4. Statement discrepancy counterexamples and planar non-vacuity witness -/

section InconsistencyTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [Nontrivial E]

/-- On every nontrivial complete normed space, `HypothesisH2DoublePrime f ξ α K P` and
`HypothesisH3 f ξ α K` are mutually inconsistent: the `(α, K, P)`-exponential dichotomy of
`B(t) = fderiv ℝ (f t) (ξ t)` forces `1 ≤ K` and `α ≤ ⨆ t, ‖B t‖`, contradicting
`⨆ t, ‖B t‖ < α / (4 K^2)`. -/
theorem not_hypothesisH2DoublePrime_and_hypothesisH3
    {f : ℝ → E → E} {ξ : ℝ → E} {α K : ℝ} {P : E →L[ℝ] E} :
    ¬ (HypothesisH2DoublePrime f ξ α K P ∧ HypothesisH3 f ξ α K) := by
  rintro ⟨⟨_, hdB, _⟩, ⟨_, _, hB_rap, hδ_lt⟩⟩
  have hB_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖fderiv ℝ (f t) (ξ t)‖) := by
    rcases hB_rap.1.2 with ⟨M, hM⟩
    exact ⟨M, by rintro _ ⟨t, rfl⟩; exact hM t⟩
  exact hdB.not_sup_lt_quarter_div_sq (⨆ t : ℝ, ‖fderiv ℝ (f t) (ξ t)‖)
    (fun t ↦ le_ciSup hB_bdd t) hδ_lt

end InconsistencyTheorem

section CounterexamplesAndNonvacuity

private lemma isUniformlyRAPOn_const_fst {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] {K : Set X} {Φ : X → F}
    (hbdd : ∃ C : ℝ, ∀ x ∈ K, ‖Φ x‖ ≤ C) (huc : UniformContinuous Φ) :
    IsUniformlyRAPOn K (fun _ : ℝ ↦ Φ) := by
  rcases hbdd with ⟨C, hC⟩
  refine ⟨⟨C, fun _ x hx ↦ hC x hx⟩,
    huc.comp (uniformContinuous_subtype_val.comp uniformContinuous_snd),
    fun ε hε ↦ isRelativelyDense_univ.mono fun _ _ ↦
      ⟨0, hε, 1, one_pos, fun _ _ _ _ ↦ by simp only [sub_self, norm_zero, le_rfl]⟩⟩

private lemma hasExpDichotomy_neg_id_real :
    HasExpDichotomy (fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ) 1 1
      (ContinuousLinearMap.id ℝ ℝ) := by
  let A₀ : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ -ContinuousLinearMap.id ℝ ℝ
  let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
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
  refine ⟨one_pos, one_pos, by rw [IsIdempotentElem]; ext; simp, hA₀_cont,
    fun t s _ ↦ ?_, fun t s _ ↦ ?_⟩
  · rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg zero_le_one (Real.exp_nonneg _))]
    intro x; dsimp [P]
    rw [hΦ t s x, abs_mul, abs_of_pos (Real.exp_pos _), one_mul, neg_one_mul]
  · have h0 : (fundamentalOp A₀ t).comp ((ContinuousLinearMap.id ℝ ℝ - P).comp
        (fundamentalOpInv A₀ s)) = 0 := by ext; simp [P]
    rw [h0, norm_zero]
    exact mul_nonneg zero_le_one (Real.exp_nonneg _)

/-- Concrete scalar witness showing that `IsRAPSolution f ξ`, `HypothesisH2DoublePrime f ξ α K P`,
closed-ball uniform `RAP` of `f`, `HypothesisH3Smooth f`, and `HypothesisH4Prime g` are jointly
satisfiable while `HypothesisH3 f ξ α K` fails solely on its `< α / (4 K^2)` norm clause. -/
theorem exists_hypothesisH2DoublePrime_not_hypothesisH3 :
    ∃ (f : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (α K : ℝ) (P : ℝ →L[ℝ] ℝ) (g : ℝ → ℝ → ℝ → ℝ),
      IsRAPSolution f ξ ∧ HypothesisH2DoublePrime f ξ α K P ∧
      (∀ R : ℝ, 0 < R → IsUniformlyRAPOn (closedBall (0 : ℝ) R) f) ∧
      HypothesisH3Smooth f ∧ HypothesisH4Prime g ∧ ¬ HypothesisH3 f ξ α K := by
  let f : ℝ → ℝ → ℝ := fun _ x ↦ -x
  let P : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let g : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
  have hf_fderiv : ∀ t x : ℝ, fderiv ℝ (f t) x = -ContinuousLinearMap.id ℝ ℝ := fun _ x ↦
    (hasFDerivAt_id x).neg.fderiv
  have hf_fderiv2 : ∀ t : ℝ, fderiv ℝ (fderiv ℝ (f t)) = 0 := fun t ↦ by
    rw [funext (hf_fderiv t)]; exact funext fun _ ↦ fderiv_const_apply _
  have hdA₀ := hasExpDichotomy_neg_id_real
  have hB_eq : (fun t : ℝ ↦ fderiv ℝ (f t) ((0 : ℝ → ℝ) t)) =
      fun _ : ℝ ↦ -ContinuousLinearMap.id ℝ ℝ := funext fun t ↦ hf_fderiv t 0
  have h2'' : HypothesisH2DoublePrime f 0 1 1 P := by
    rw [hypothesisH2DoublePrime_iff, hB_eq]
    exact ⟨isRemotelyAlmostPeriodic_const _, hdA₀,
      hdA₀.isIntegrableBiRAP_greenKernel_of_rap (isRemotelyAlmostPeriodic_const _)⟩
  have hf_rap : ∀ R : ℝ, 0 < R → IsUniformlyRAPOn (closedBall (0 : ℝ) R) f := fun R _ ↦
    isUniformlyRAPOn_const_fst
      ⟨R, fun x hx ↦ by simpa only [f, norm_neg] using mem_closedBall_zero_iff.mp hx⟩
      uniformContinuous_neg
  have h3s : HypothesisH3Smooth f := ⟨fun _ ↦ contDiff_id.neg, fun _ _ ↦
    ⟨⟨0, fun t _ _ ↦ by simp [hf_fderiv2 t]⟩, ⟨0, fun t _ _ _ _ ↦ by simp [hf_fderiv2 t]⟩⟩⟩
  have hg : HypothesisH4Prime g :=
    ⟨fun _ _ ↦ (isRemotelyAlmostPeriodic_const (1 : ℝ)).isUniformlyRAPOn_const_snd _,
      fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ ↦ by simp [g]⟩⟩
  exact ⟨f, 0, 1, 1, P, g, ⟨fun t ↦ by simp [f], isRemotelyAlmostPeriodic_const (0 : ℝ)⟩,
    h2'', hf_rap, h3s, hg, fun h3 ↦ not_hypothesisH2DoublePrime_and_hypothesisH3 ⟨h2'', h3⟩⟩

private noncomputable def missingRapDrift (t x : ℝ) : ℝ :=
  -x + (1 / 4 : ℝ) * tentSquares t * (Real.sin x) ^ 2

private lemma missingRapDrift_smooth_and_dichotomy :
    IsRAPSolution missingRapDrift 0 ∧ (∀ z : ℝ → ℝ, IsRAPSolution missingRapDrift z → z = 0) ∧
      HypothesisH2DoublePrime missingRapDrift 0 1 1 (ContinuousLinearMap.id ℝ ℝ) ∧
      HypothesisH3Smooth missingRapDrift := by
  let L₀ : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let L₁ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := L₀.smulRight L₀
  have hL₁_norm : ‖L₁‖ ≤ 1 := ContinuousLinearMap.opNorm_le_iff zero_le_one |>.mpr fun c ↦ by
    simp [L₁, L₀, norm_smul]
  have hdA₀ := hasExpDichotomy_neg_id_real
  have hsin2_deriv : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ (Real.sin z) ^ 2) (Real.sin (2 * x)) x :=
    fun x ↦ ((Real.hasDerivAt_sin x).pow 2).congr_deriv (by rw [Real.sin_two_mul]; ring)
  have hf_fderiv1 : ∀ t x : ℝ, fderiv ℝ (missingRapDrift t) x =
      (-1 + (1 / 4 : ℝ) * tentSquares t * Real.sin (2 * x)) • L₀ := fun t x ↦ by
    have hd : HasDerivAt (missingRapDrift t)
        (-1 + (1 / 4 : ℝ) * tentSquares t * Real.sin (2 * x)) x :=
      (hasDerivAt_id x).neg.add (by
        simpa only [mul_assoc] using (hsin2_deriv x).const_mul ((1 / 4 : ℝ) * tentSquares t))
    exact (hd.hasFDerivAt.congr_fderiv (by ext; simp [L₀, mul_comm])).fderiv
  have hf_fderiv2 : ∀ t x : ℝ, fderiv ℝ (fderiv ℝ (missingRapDrift t)) x =
      ((1 / 2 : ℝ) * tentSquares t * Real.cos (2 * x)) • (L₁.comp L₀) := fun t x ↦ by
    rw [funext (hf_fderiv1 t)]
    have hs : HasDerivAt (fun z : ℝ ↦ Real.sin (2 * z)) (Real.cos (2 * x) * 2) x :=
      (Real.hasDerivAt_sin (2 * x)).comp x (((hasDerivAt_id x).const_mul 2).congr_deriv (by ring))
    have h1 := ((hasDerivAt_const x (-1 : ℝ)).add
      (hs.const_mul ((1 / 4 : ℝ) * tentSquares t))).congr_deriv
      (show 0 + (1 / 4 : ℝ) * tentSquares t * (Real.cos (2 * x) * 2) =
        (1 / 2 : ℝ) * tentSquares t * Real.cos (2 * x) by ring)
    exact (L₁.hasFDerivAt.comp x h1.hasFDerivAt).fderiv.trans (by ext; simp [L₁, L₀, mul_comm])
  have h_uniq : ∀ z : ℝ → ℝ, IsRAPSolution missingRapDrift z → z = 0 := fun z ⟨hz_ode, hz_rap⟩ ↦ by
    let q : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * tentSquares t * (Real.sin (z t)) ^ 2
    have hq_cont : Continuous q :=
      (continuous_const.mul lipschitzWith_tentSquares.uniformContinuous.continuous).mul
        ((Real.continuous_sin.comp hz_rap.1.1.continuous).pow 2)
    have hq_abs : ∀ t : ℝ, ‖q t‖ ≤ (1 / 4 : ℝ) * ‖z t‖ := fun t ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (tentSquares_nonneg t))
        (sq_nonneg _)), Real.norm_eq_abs]
      have hsin_le : |Real.sin (z t)| ≤ |z t| := by
        simpa only [Real.sin_zero, sub_zero] using Real.abs_sin_sub_sin_le (z t) 0
      have hsin_sq : (Real.sin (z t)) ^ 2 ≤ |z t| := by
        rw [← sq_abs, sq]
        exact (mul_le_mul (Real.abs_sin_le_one _) hsin_le (abs_nonneg _) zero_le_one).trans_eq
          (one_mul _)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (tentSquares_le_one t) (by norm_num)) hsin_sq
        (sq_nonneg _) (by norm_num)).trans_eq (by ring)
    rcases hz_rap.1.exists_nonneg_bound with ⟨Cz, _, hCz⟩
    have hz_eq := (hdA₀.isBoundedSol_iff_eq_greenIntegral hq_cont
      ⟨(1 / 4 : ℝ) * Cz, fun t ↦ (hq_abs t).trans (by gcongr; exact hCz t)⟩).mp
      ⟨fun t ↦ (hz_ode t).congr_deriv (by simp [missingRapDrift, q]), ⟨Cz, hCz⟩⟩
    set S : ℝ := ⨆ t : ℝ, ‖z t‖
    have hS_bdd : BddAbove (Set.range fun t : ℝ ↦ ‖z t‖) := ⟨Cz, by rintro _ ⟨t, rfl⟩; exact hCz t⟩
    have hS_ge : ∀ t : ℝ, ‖z t‖ ≤ S := fun t ↦ le_ciSup hS_bdd t
    have hS_le : S ≤ (1 / 2 : ℝ) * S := ciSup_le fun t ↦ by
      rw [congrFun hz_eq t]
      exact (hdA₀.norm_integral_greenKernel_apply_le
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) (le_ciSup_of_le hS_bdd 0 (norm_nonneg _)))
        (fun s ↦ (hq_abs s).trans (by gcongr; exact hS_ge s)) t).trans_eq (by ring)
    ext t; exact norm_le_zero_iff.mp ((hS_ge t).trans_eq (by linarith [hS_ge 0, norm_nonneg (z 0)]))
  have hB_eq : (fun t : ℝ ↦ fderiv ℝ (missingRapDrift t) ((0 : ℝ → ℝ) t)) = fun _ ↦ -L₀ :=
    funext fun t ↦ by simp [hf_fderiv1 t, L₀]
  have h2'' : HypothesisH2DoublePrime missingRapDrift 0 1 1 L₀ := by
    rw [hypothesisH2DoublePrime_iff, hB_eq]
    exact ⟨isRemotelyAlmostPeriodic_const _, hdA₀,
      hdA₀.isIntegrableBiRAP_greenKernel_of_rap (isRemotelyAlmostPeriodic_const _)⟩
  have hL₁0_norm : ‖L₁.comp L₀‖ ≤ 1 := by
    simpa only [L₀, ContinuousLinearMap.comp_id] using hL₁_norm
  have h3s : HypothesisH3Smooth missingRapDrift := by
    refine ⟨fun t ↦ contDiff_id.neg.add (contDiff_const.mul (Real.contDiff_sin.pow 2)),
      fun _ _ ↦ ⟨⟨1 / 2, fun t x _ ↦ ?_⟩, ⟨1, fun t x _ y _ ↦ ?_⟩⟩⟩
    · rw [hf_fderiv2 t x, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (by norm_num) (tentSquares_nonneg t))]
      have h1 : (1 / 2 : ℝ) * tentSquares t * |Real.cos (2 * x)| ≤ 1 / 2 := by
        nlinarith [tentSquares_le_one t, Real.abs_cos_le_one (2 * x), abs_nonneg (Real.cos (2 * x))]
      exact (mul_le_mul h1 hL₁0_norm (norm_nonneg _) (by norm_num)).trans (by norm_num)
    · rw [hf_fderiv2 t x, hf_fderiv2 t y, ← sub_smul, norm_smul, Real.norm_eq_abs,
        show (1 / 2 : ℝ) * tentSquares t * Real.cos (2 * x) -
          (1 / 2 : ℝ) * tentSquares t * Real.cos (2 * y) =
          (1 / 2 : ℝ) * tentSquares t * (Real.cos (2 * x) - Real.cos (2 * y)) by ring,
        abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (tentSquares_nonneg t))]
      have hcos : |Real.cos (2 * x) - Real.cos (2 * y)| ≤ 2 * ‖x - y‖ :=
        (Real.abs_cos_sub_cos_le (2 * x) (2 * y)).trans_eq
          (by rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_pos two_pos])
      have h1 : (1 / 2 : ℝ) * tentSquares t * |Real.cos (2 * x) - Real.cos (2 * y)| ≤
          1 * ‖x - y‖ := by
        nlinarith [tentSquares_nonneg t, tentSquares_le_one t, hcos,
          abs_nonneg (Real.cos (2 * x) - Real.cos (2 * y))]
      exact (mul_le_mul h1 hL₁0_norm (norm_nonneg _) (by positivity)).trans_eq (by ring)
  exact ⟨⟨fun t ↦ by simp [missingRapDrift], isRemotelyAlmostPeriodic_const 0⟩, h_uniq, h2'', h3s⟩

private lemma le_of_hasDerivAt_neg_id_add {ψ q : ℝ → ℝ} {a C : ℝ}
    (hbdd : ∀ t : ℝ, |ψ t| ≤ C) (hderiv : ∀ t : ℝ, HasDerivAt ψ (-ψ t + q t) t)
    (hqa : ∀ t : ℝ, a ≤ q t) (t : ℝ) : a ≤ ψ t := by
  let w : ℝ → ℝ := fun s ↦ Real.exp s * (ψ s - a)
  have hw_deriv : ∀ s : ℝ, HasDerivAt w (Real.exp s * (q s - a)) s := fun s ↦
    ((Real.hasDerivAt_exp s).mul ((hderiv s).sub_const a)).congr_deriv (by ring)
  have hw_mono : Monotone w := monotone_of_deriv_nonneg
    (fun s ↦ (hw_deriv s).differentiableAt) fun s ↦ by
      rw [(hw_deriv s).deriv]; exact mul_nonneg (Real.exp_nonneg s) (sub_nonneg.mpr (hqa s))
  have htend : Tendsto w atBot (nhds 0) := by
    refine squeeze_zero_norm (a := fun s ↦ Real.exp s * (|C| + |a|)) (fun s ↦ ?_)
      (by simpa only [zero_mul] using Real.tendsto_exp_atBot.mul_const (|C| + |a|))
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos s)]
    exact mul_le_mul_of_nonneg_left
      ((abs_sub _ _).trans (add_le_add ((hbdd s).trans (le_abs_self C)) le_rfl)) (Real.exp_nonneg s)
  have hw_nonneg : 0 ≤ w t := le_of_tendsto_of_tendsto htend tendsto_const_nhds
    ((eventually_le_atBot t).mono fun s hst ↦ hw_mono hst)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hw_nonneg (Real.exp_pos t))

/-- Scalar counterexample showing that without uniform remote almost periodicity of `f(t, x)` in
`t`, the nonlinear delayed existence conclusion fails even when `ξ = 0` is the globally unique
`RAP` solution of `z' = f(t, z)`, `HypothesisH2DoublePrime` holds, `HypothesisH3Smooth f` holds,
and `g` satisfies `HypothesisH4Prime` and global uniform continuity: for
`f(t, x) = -x + (1/4) tentSquares(t) sin²(x)` and `g ≡ 1`, for every `ν₀ > 0` there exists
`ν ∈ [0, ν₀]` admitting no delayed `RAP` solution at all (hence none in any `r`-tube around `ξ`). -/
theorem counterexample_delayed_nonlinear_missing_rap :
    ∃ (f : ℝ → ℝ → ℝ) (ξ : ℝ → ℝ) (α K : ℝ) (P : ℝ →L[ℝ] ℝ) (g : ℝ → ℝ → ℝ → ℝ) (τ : ℝ),
      0 < τ ∧
      IsRAPSolution f ξ ∧
      (∀ z : ℝ → ℝ, IsRAPSolution f z → z = ξ) ∧
      HypothesisH2DoublePrime f ξ α K P ∧
      HypothesisH3Smooth f ∧
      HypothesisH4Prime g ∧
      UniformContinuous (fun p : ℝ × ℝ × ℝ ↦ g p.1 p.2.1 p.2.2) ∧
      ∀ ν₀ : ℝ, 0 < ν₀ → ∃ ν ∈ Icc 0 ν₀,
        ¬ ∃ ψ : ℝ → ℝ, IsDelayedRAPSolution (fun t y w ↦ f t y + ν • g t y w) τ ψ := by
  obtain ⟨hξ, h_uniq, h2'', h3s⟩ := missingRapDrift_smooth_and_dichotomy
  let g : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 1
  have hg : HypothesisH4Prime g :=
    ⟨fun _ _ ↦ (isRemotelyAlmostPeriodic_const (1 : ℝ)).isUniformlyRAPOn_const_snd _,
      fun _ _ ↦ ⟨0, le_rfl, fun _ _ _ _ _ _ _ _ _ ↦ by simp [g]⟩⟩
  refine ⟨missingRapDrift, 0, 1, 1, ContinuousLinearMap.id ℝ ℝ, g, 1, zero_lt_one, hξ, h_uniq,
    h2'', h3s, hg, uniformContinuous_const, fun ν₀ hν₀ ↦ ?_⟩
  set ν : ℝ := min (ν₀ / 2) (1 / 2)
  have hν_pos : 0 < ν := lt_min (half_pos hν₀) (by norm_num)
  have hν_le_half : ν ≤ 1 / 2 := min_le_right _ _
  refine ⟨ν, ⟨hν_pos.le, (min_le_left _ _).trans (half_le_self hν₀.le)⟩, ?_⟩
  rintro ⟨ψ, hψ_ode, hψ_rap⟩
  rcases hψ_rap.1.exists_nonneg_bound with ⟨Cψ, _, hCψ⟩
  let q : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * tentSquares t * (Real.sin (ψ t)) ^ 2 + ν
  have hψ_d : ∀ t : ℝ, HasDerivAt ψ (-ψ t + q t) t := fun t ↦
    (hψ_ode t).congr_deriv (by simp [missingRapDrift, g, q, add_assoc])
  have hsin_sq_le : ∀ z : ℝ, (Real.sin z) ^ 2 ≤ 1 := fun z ↦ by
    rw [← sq_abs, sq]
    nlinarith [Real.abs_sin_le_one z, abs_nonneg (Real.sin z)]
  have hts_bdd : ∀ t : ℝ, 0 ≤ (1 / 4 : ℝ) * tentSquares t * (Real.sin (ψ t)) ^ 2 ∧
      (1 / 4 : ℝ) * tentSquares t * (Real.sin (ψ t)) ^ 2 ≤ 1 / 4 := fun t ↦
    ⟨mul_nonneg (mul_nonneg (by norm_num) (tentSquares_nonneg t)) (sq_nonneg _),
      by nlinarith [tentSquares_nonneg t, tentSquares_le_one t, hsin_sq_le (ψ t)]⟩
  have hψ_lo : ∀ t : ℝ, ν ≤ ψ t := le_of_hasDerivAt_neg_id_add
    (fun t ↦ by simpa only [Real.norm_eq_abs] using hCψ t) hψ_d
    (fun t ↦ le_add_of_nonneg_left (hts_bdd t).1)
  have hψ_hi : ∀ t : ℝ, ψ t ≤ 3 / 4 := fun t ↦ by
    have hneg := le_of_hasDerivAt_neg_id_add (ψ := fun s ↦ -ψ s) (q := fun s ↦ -q s)
      (a := -(3 / 4 : ℝ)) (C := Cψ)
      (fun s ↦ by simpa only [abs_neg, Real.norm_eq_abs] using hCψ s)
      (fun s ↦ (hψ_d s).neg.congr_deriv (by ring))
      (fun s ↦ by dsimp [q]; linarith [(hts_bdd s).2]) t
    linarith
  let s : ℝ → ℝ := fun t ↦ (1 / 4 : ℝ) * (Real.sin (ψ t)) ^ 2
  have hs_nonneg_le : ∀ t : ℝ, 0 ≤ s t ∧ s t ≤ 1 := fun t ↦
    ⟨by dsimp [s]; positivity, by dsimp [s]; linarith [hsin_sq_le (ψ t)]⟩
  have hs_rap : IsRemotelyAlmostPeriodic s := by
    have hsin_rap : IsRemotelyAlmostPeriodic (fun t ↦ Real.sin (ψ t)) :=
      hψ_rap.comp_uniformContinuousOn (S := univ) (fun _ ↦ trivial)
        (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
          simpa [Real.dist_eq] using
            Real.abs_sin_sub_sin_le x y).uniformContinuous.uniformContinuousOn
        ⟨1, fun x _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one x⟩
    have hs_eq : s = fun t ↦ (1 / 4 : ℝ) • (Real.sin (ψ t) * Real.sin (ψ t)) := by
      ext t; simp [s, sq]
    rw [hs_eq]; exact (hsin_rap.mul hsin_rap).const_smul (1 / 4 : ℝ)
  have hts_s_norm : ∀ t : ℝ, ‖tentSquares t * s t‖ ≤ 1 := fun t ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (tentSquares_nonneg t) (hs_nonneg_le t).1)]
    nlinarith [tentSquares_nonneg t, tentSquares_le_one t, (hs_nonneg_le t).2]
  have hprod_buc : IsBoundedUniformlyContinuous (fun t ↦ tentSquares t * s t) := by
    refine ⟨Metric.uniformContinuous_iff.mpr fun ε hε ↦ ?_, 1, hts_s_norm⟩
    rcases Metric.uniformContinuous_iff.mp isBoundedUniformlyContinuous_tentSquares.1
      (ε / 2) (half_pos hε) with ⟨δ₁, hδ₁, huc₁⟩
    rcases Metric.uniformContinuous_iff.mp hs_rap.1.1 (ε / 2) (half_pos hε) with ⟨δ₂, hδ₂, huc₂⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun x y hxy ↦ ?_⟩
    have d1 : |tentSquares x - tentSquares y| < ε / 2 := by
      simpa [Real.dist_eq] using huc₁ (hxy.trans_le (min_le_left _ _))
    have d2 : |s x - s y| < ε / 2 := by
      simpa [Real.dist_eq] using huc₂ (hxy.trans_le (min_le_right _ _))
    have hs1 : |s x| ≤ 1 := by rw [abs_of_nonneg (hs_nonneg_le x).1]; exact (hs_nonneg_le x).2
    have ht1 : |tentSquares y| ≤ 1 := by
      rw [abs_of_nonneg (tentSquares_nonneg y)]; exact tentSquares_le_one y
    rw [Real.dist_eq, show tentSquares x * s x - tentSquares y * s y =
        (tentSquares x - tentSquares y) * s x + tentSquares y * (s x - s y) by ring]
    calc |(tentSquares x - tentSquares y) * s x + tentSquares y * (s x - s y)|
        ≤ |tentSquares x - tentSquares y| * |s x| + |tentSquares y| * |s x - s y| :=
          (abs_add_le _ _).trans (by rw [← abs_mul, ← abs_mul])
      _ ≤ |tentSquares x - tentSquares y| * 1 + 1 * |s x - s y| := add_le_add
          (mul_le_mul_of_nonneg_left hs1 (abs_nonneg _))
          (mul_le_mul_of_nonneg_right ht1 (abs_nonneg _))
      _ < ε := by linarith
  have hψ'_buc : IsBoundedUniformlyContinuous (fun t ↦ -ψ t + q t) := by
    have hq_eq : q = fun t ↦ tentSquares t * s t + ν := by ext t; dsimp [q, s]; ring
    refine ⟨hψ_rap.1.1.neg.add (hq_eq ▸ hprod_buc.1.add uniformContinuous_const),
      Cψ + (1 + |ν|), fun t ↦ (norm_add_le _ _).trans (add_le_add (by simpa using hCψ t) ?_)⟩
    rw [congrFun hq_eq t]
    exact (norm_add_le _ _).trans (add_le_add (hts_s_norm t) (by simp [Real.norm_eq_abs]))
  have hψ'_rap := hψ_rap.deriv_of_isBoundedUniformlyContinuous hψ_d hψ'_buc
  have hts_s_rap : IsRemotelyAlmostPeriodic (fun t ↦ tentSquares t * s t) := by
    have heq : (fun t ↦ tentSquares t * s t) =
        fun t ↦ ((-ψ t + q t) + ψ t) - ν := by ext t; dsimp [q, s]; ring
    rw [heq]; exact (hψ'_rap.add hψ_rap).sub (isRemotelyAlmostPeriodic_const ν)
  have hsin_ν_pos : 0 < Real.sin ν :=
    Real.sin_pos_of_pos_of_lt_pi hν_pos (by linarith [Real.two_le_pi])
  set c : ℝ := (1 / 4 : ℝ) * (Real.sin ν) ^ 2
  have hc_pos : 0 < c := by positivity
  have hs_ge_c : ∀ t : ℝ, s t ∈ Ici c := fun t ↦ by
    have hsin_le : Real.sin ν ≤ Real.sin (ψ t) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.two_le_pi])
        (by linarith [hψ_hi t, Real.two_le_pi]) (hψ_lo t)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hsin_ν_pos.le hsin_le 2) (by norm_num)
  have hs_inv_rap : IsRemotelyAlmostPeriodic (fun t ↦ (s t)⁻¹) := by
    refine hs_rap.comp_uniformContinuousOn (S := Ici c) hs_ge_c
      (Metric.uniformContinuousOn_iff.mpr fun ε hε ↦
        ⟨ε * c ^ 2, by positivity, fun x hx y hy hxy ↦ ?_⟩)
      ⟨c⁻¹, fun x (hx : c ≤ x) ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc_pos.le.trans hx))]
        exact inv_anti₀ hc_pos hx⟩
    have hx_pos : 0 < x := hc_pos.trans_le hx
    have hy_pos : 0 < y := hc_pos.trans_le hy
    rw [Real.dist_eq] at hxy ⊢
    rw [inv_sub_inv hx_pos.ne' hy_pos.ne', abs_div, abs_sub_comm,
      abs_of_pos (mul_pos hx_pos hy_pos), div_lt_iff₀ (mul_pos hx_pos hy_pos)]
    exact hxy.trans_le (mul_le_mul_of_nonneg_left
      (by rw [sq]; exact mul_le_mul hx hy hc_pos.le hx_pos.le) hε.le)
  refine not_isRemotelyAlmostPeriodic_tentSquares ?_
  have heq : tentSquares = fun t ↦ (tentSquares t * s t) * (s t)⁻¹ := by
    ext t; exact (mul_inv_cancel_right₀ (hc_pos.trans_le (hs_ge_c t)).ne' _).symm
  rw [heq]; exact hts_s_rap.mul hs_inv_rap

/-- Planar saddle non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` jointly inhabiting all
hypotheses of both `delayed_linear_rap_existence_uniqueness` and
`delayed_nonlinear_rap_existence_uniqueness`, with nontrivial stable and unstable projections
(`P ≠ 0`, `P ≠ id`, `Q ≠ 0`, `Q ≠ id`), genuinely nonlinear `C²` drift `f` (`D²f ≠ 0`), genuine
dependence of `g(t, x, z)` on the delayed state `z`, and non-Bohr-almost-periodic `RAP` forcing. -/
theorem nonvacuity_delayed_rap_2d :
    ∃ (A : ℝ → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) (α K : ℝ)
      (P : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (h : ℝ → EuclideanSpace ℝ (Fin 2)) (ξ_lin : ℝ → EuclideanSpace ℝ (Fin 2))
      (f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ξ_nl : ℝ → EuclideanSpace ℝ (Fin 2)) (α' K' : ℝ)
      (Q : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (g : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (τ : ℝ),
      0 < τ ∧ P ≠ 0 ∧ P ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      Q ≠ 0 ∧ Q ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      fderiv ℝ (fderiv ℝ (f 0))
        ((Real.pi / 2) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) ≠ 0 ∧
      g 0 0 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≠ g 0 0 0 ∧
      ¬ ODE.IsBohrAlmostPeriodic h ∧
      ¬ ODE.IsBohrAlmostPeriodic (fun t ↦ g t 0 0) ∧
      HypothesisH1 A α K P ∧ IsRemotelyAlmostPeriodic h ∧
      IsRAPSolution (fun t z ↦ A t z + h t) ξ_lin ∧
      IsRAPSolution f ξ_nl ∧ HypothesisH2DoublePrime f ξ_nl α' K' Q ∧
      (∀ R : ℝ, 0 < R → IsUniformlyRAPOn (closedBall 0 R) f) ∧
      HypothesisH3Smooth f ∧ HypothesisH4Prime g := by
  obtain ⟨A, α, K, P, f₀, _, _, ξ_nl, hP0, hPid, hf₀2_ne, _, hξ_nl, h1, h2, h3, _⟩ :=
    nonvacuity_perturbed_rap_2d
  obtain ⟨Q, hdQ, hbiQ, _, ⟨J, hQ_conj⟩⟩ := variational_dichotomy_of_H1_H3 h1 h3
  have hQ0 : Q ≠ 0 := fun h0 ↦ hP0 <| ContinuousLinearMap.ext fun v ↦ by
    simpa [hQ_conj] using congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2) ↦ J.symm (T (J v))) h0
  have hQid : Q ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := fun hid ↦
    hPid <| ContinuousLinearMap.ext fun v ↦ by
      simpa [hQ_conj] using congrArg (fun T : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2) ↦ J.symm (T (J v))) hid
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he0_norm : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  let h : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ ((1 + t ^ 2)⁻¹) • e0
  have hh_rap : IsRemotelyAlmostPeriodic h :=
    isRemotelyAlmostPeriodic_inv_one_add_sq.smul (isRemotelyAlmostPeriodic_const e0)
  obtain ⟨ξ_lin, hξ_lin, _⟩ := existsUnique_rapSol_linear_generator h1 hh_rap
  have hh_not_ap : ¬ ODE.IsBohrAlmostPeriodic h := by
    rw [ODE.isBohrAlmostPeriodic_iff]
    rintro ⟨_, hrel⟩
    refine not_odeIsBohrAlmostPeriodic_inv_one_add_sq (ODE.isBohrAlmostPeriodic_iff.mpr
      ⟨lipschitzWith_inv_one_add_sq.uniformContinuous.continuous, fun ε hε ↦ ?_⟩)
    obtain ⟨L, hL, hrel'⟩ := hrel ε hε
    refine ⟨L, hL, fun a ↦ ?_⟩
    obtain ⟨τ, hτ, hb⟩ := hrel' a
    refine ⟨τ, hτ, fun t ↦ ?_⟩
    simpa only [h, ← sub_smul, norm_smul, he0_norm, mul_one] using hb t
  let f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x ↦ A t x + f₀ t x
  have hf_fderiv1 : ∀ t : ℝ, fderiv ℝ (f t) = fun x ↦ A t + fderiv ℝ (f₀ t) x := fun t ↦
    funext fun x ↦ ((A t).hasFDerivAt.add ((h3.1 t).differentiable (by norm_num) x).hasFDerivAt
      ).fderiv
  have hf_fderiv2 : ∀ t : ℝ, fderiv ℝ (fderiv ℝ (f t)) = fderiv ℝ (fderiv ℝ (f₀ t)) := fun t ↦ by
    rw [hf_fderiv1 t]
    funext x
    have hf₀1 : ContDiff ℝ 1 (fderiv ℝ (f₀ t)) := (contDiff_succ_iff_fderiv.mp (h3.1 t)).2.2
    exact (((hasFDerivAt_const (A t) x).add
      (hf₀1.differentiable (by norm_num) x).hasFDerivAt).congr_fderiv (zero_add _)).fderiv
  have h2'' : HypothesisH2DoublePrime f ξ_nl (α - 2 * K * ⨆ t, ‖fderiv ℝ (f₀ t) (ξ_nl t)‖)
      (5 * K ^ 2 / 2) Q := by
    have hB_eq : (fun t : ℝ ↦ fderiv ℝ (f t) (ξ_nl t)) =
        fun t ↦ A t + fderiv ℝ (f₀ t) (ξ_nl t) := funext fun t ↦ congrFun (hf_fderiv1 t) (ξ_nl t)
    rw [hypothesisH2DoublePrime_iff, hB_eq]
    exact ⟨h1.1.add h3.2.2.1, hdQ, hbiQ⟩
  have hf_rap : ∀ R : ℝ, 0 < R → IsUniformlyRAPOn (closedBall 0 R) f := fun R _ ↦
    (h1.1.isUniformlyRAPOn_apply isBounded_closedBall).add
      (h2.1 (closedBall 0 R) (isCompact_closedBall 0 R))
  have h3s : HypothesisH3Smooth f := by
    refine ⟨fun t ↦ (A t).contDiff.add (h3.1 t), fun r hr ↦ ?_⟩
    simpa only [hf_fderiv2] using h3.hypothesisH3Smooth.2 r hr
  let g : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t x z ↦ h t + (1 / 2 : ℝ) • x + z
  have hg_delay : g 0 0 e1 ≠ g 0 0 0 := fun heq ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq
    simp [g, h, e0, e1] at this
  have hg : HypothesisH4Prime g := by
    refine ⟨fun r _ ↦ ?_, fun _ _ ↦ ⟨1, zero_le_one, fun t x _ y _ z _ v _ ↦ ?_⟩⟩
    · have h_part1 := hh_rap.isUniformlyRAPOn_const_snd
        (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ×ˢ
          closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
      have h_part2 : IsUniformlyRAPOn
          (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ×ˢ
            closedBall (0 : EuclideanSpace ℝ (Fin 2)) r)
          (fun _ p ↦ (1 / 2 : ℝ) • p.1 + p.2) :=
        isUniformlyRAPOn_const_fst ⟨(3 / 2 : ℝ) * r, fun p hp ↦ (norm_add_le _ _).trans <| by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
            linarith [mem_closedBall_zero_iff.mp hp.1, mem_closedBall_zero_iff.mp hp.2]⟩
          ((uniformContinuous_fst.const_smul (1 / 2 : ℝ)).add uniformContinuous_snd)
      simpa only [g, add_assoc] using h_part1.add h_part2
    · rw [show g t x y - g t z v = (1 / 2 : ℝ) • (x - z) + (y - v) by
        dsimp [g]; rw [smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (by norm_num), one_mul]
      linarith [norm_nonneg (x - z)]
  have hg_not_ap : ¬ ODE.IsBohrAlmostPeriodic (fun t ↦ g t 0 0) := by
    simpa only [g, smul_zero, add_zero] using hh_not_ap
  refine ⟨A, α, K, P, h, ξ_lin, f, ξ_nl, _, _, Q, g, 1, one_pos, hP0, hPid, hQ0, hQid, ?_,
    hg_delay, hh_not_ap, hg_not_ap, h1, hh_rap, hξ_lin, hξ_nl, h2'', hf_rap, h3s, hg⟩
  rwa [hf_fderiv2 0]

end CounterexamplesAndNonvacuity

end Papers.arxiv_2509_11069
