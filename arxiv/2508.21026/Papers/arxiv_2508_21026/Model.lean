module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Domínguez Corella, David
   González-Sánchez, "A first-order condition for discrete-time distribution steering",
   arXiv:2508.21026, https://arxiv.org/abs/2508.21026. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.MeasureTheory.MeasurableSpace.Selection

/-!
# Discrete-Time Distribution Steering Model and Feasibility

This module formalizes the discrete-time distribution steering problem from Section 2.1 and
Section 3.1 of Corella and González-Sánchez (arXiv:2508.21026), together with the
partial-derivative and Jacobian-matrix bridges on finite-dimensional Euclidean spaces used
throughout the variational principle and synthetic gradient modules.

## Main declarations

- `Papers.arxiv_2508_21026.IsMarkovPolicy`: Borel feedback policy taking values in `U`.
- `Papers.arxiv_2508_21026.closedLoopState`: closed-loop state trajectory via
  `Dynamics.stateRollout`.
- `Papers.arxiv_2508_21026.steeringCost`: extended nonnegative quadratic steering cost
  $\mathcal{J}(\varphi) \in [0, +\infty]$.
- `Papers.arxiv_2508_21026.IsOptimalPolicy`: optimal Markov policy with finite cost.
- `Papers.arxiv_2508_21026.exists_finite_steeringCost_policy`: existence of a Markov policy
  with finite cost under compactness, continuity, and linear-growth selection hypotheses.
- `Papers.arxiv_2508_21026.partialX`, `Papers.arxiv_2508_21026.partialU`,
  `Papers.arxiv_2508_21026.jacobianMatrix`: partial Fréchet derivatives and Jacobian matrices
  along Euclidean coordinates.

## Source correspondence

- Section 2.1: `IsMarkovPolicy`, `closedLoopState`,
  `steeringCost`, `IsOptimalPolicy`.
- Proposition `\label{Propp}` (and Section 3.1 proof): `exists_finite_steeringCost_policy`.
- Notation (`\partial f / \partial x`, `\partial f / \partial u`, transpose):
  `partialX`, `partialU`, `jacobianMatrix`, `toEuclideanLin_jacobianMatrix`,
  `toEuclideanLin_jacobianMatrix_transpose`.

## Formalization Notes

None for Section 2.1 / Proposition `\label{Propp}` (note: Section 2.1 writes `\mathbb{R}^d`
for the state space `\mathbb{R}^n` in item (ii) and in the Section 3.1 proof; formalized
consistently on `EuclideanSpace ℝ (Fin n)`).
-/

@[expose] public section

open PaperLib MeasureTheory Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace Matrix

namespace Papers.arxiv_2508_21026

/-! ### Markov Policies, Closed-Loop State Rollout, and Steering Cost -/

section ModelDefs

variable {n m : ℕ}

/-- A Markov policy over time horizon `T` is a sequence `φ` of functions `φ_t : ℝ^n → ℝ^m`
that are Borel measurable and take values in `U` for all `t < T`. -/
def IsMarkovPolicy (T : ℕ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t < T, Measurable (φ t) ∧ ∀ x, φ t x ∈ U

/-- Definitional unfolding of `IsMarkovPolicy`. -/
theorem isMarkovPolicy_def (T : ℕ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsMarkovPolicy T U φ ↔ ∀ t < T, Measurable (φ t) ∧ ∀ x, φ t x ∈ U := Iff.rfl

/-- Characterization of `IsMarkovPolicy`. -/
@[simp, grind =]
lemma isMarkovPolicy_iff (T : ℕ) (U : Set (EuclideanSpace ℝ (Fin m)))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsMarkovPolicy T U φ ↔ ∀ t < T, Measurable (φ t) ∧ ∀ x, φ t x ∈ U := Iff.rfl

lemma IsMarkovPolicy.measurable {T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsMarkovPolicy T U φ) {t : ℕ} (ht : t < T) : Measurable (φ t) :=
  (hφ t ht).1

lemma IsMarkovPolicy.mem {T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsMarkovPolicy T U φ) {t : ℕ} (ht : t < T) (x : EuclideanSpace ℝ (Fin n)) :
    φ t x ∈ U :=
  (hφ t ht).2 x

/-- Convex combinations of Markov policies into a convex control set remain Markov policies. -/
theorem IsMarkovPolicy.convex_comb {T : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))}
    (hU : Convex ℝ U) {φ ψ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hφ : IsMarkovPolicy T U φ) (hψ : IsMarkovPolicy T U ψ) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    IsMarkovPolicy T U (fun t x ↦ (1 - ε) • φ t x + ε • ψ t x) := by
  intro t ht
  refine ⟨?_, fun x ↦ ?_⟩
  · exact ((hφ.measurable ht).const_smul (1 - ε)).add ((hψ.measurable ht).const_smul ε)
  · exact hU (hφ.mem ht x) (hψ.mem ht x) (sub_nonneg.mpr hε1) hε0 (sub_add_cancel 1 ε)

/-- Closed-loop state trajectory `x_t^φ` starting from `x₀`, defined via `Dynamics.stateRollout`. -/
def closedLoopState
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin n) :=
  Dynamics.stateRollout (fun s x (_ : PUnit.{1}) ↦ f s x (φ s x)) x₀
    (fun _ ↦ PUnit.unit) t

/-- Definitional unfolding of `closedLoopState`. -/
theorem closedLoopState_def
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    closedLoopState f φ x₀ =
      Dynamics.stateRollout (fun s x (_ : PUnit.{1}) ↦ f s x (φ s x)) x₀
        (fun _ ↦ PUnit.unit) :=
  rfl

/-- At `t = 0`, `closedLoopState` equals the initial state `x₀`. -/
@[simp, grind =]
lemma closedLoopState_zero
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    closedLoopState f φ x₀ 0 = x₀ := rfl

/-- One-step transition identity `x_{t+1}^φ = f_t(x_t^φ, φ_t(x_t^φ))`. -/
@[simp, grind =]
lemma closedLoopState_succ
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    closedLoopState f φ x₀ (t + 1) =
      f t (closedLoopState f φ x₀ t) (φ t (closedLoopState f φ x₀ t)) := rfl

/-- Time-shift (Markov semigroup) identity for `closedLoopState`. -/
theorem closedLoopState_add
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x₀ : EuclideanSpace ℝ (Fin n)) (k l : ℕ) :
    closedLoopState f φ x₀ (k + l) =
      closedLoopState (fun s ↦ f (k + s)) (fun s ↦ φ (k + s))
        (closedLoopState f φ x₀ k) l :=
  Dynamics.stateRollout_add (fun s x (_ : PUnit.{1}) ↦ f s x (φ s x)) x₀
    (fun _ ↦ PUnit.unit) k l

/-- Strict causality: `closedLoopState f φ x₀ t` depends only on `φ s` for `s < t`. -/
theorem closedLoopState_congr
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ₁ φ₂ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (x₀ : EuclideanSpace ℝ (Fin n)) {t : ℕ}
    (hφ : ∀ s < t, φ₁ s = φ₂ s) :
    closedLoopState f φ₁ x₀ t = closedLoopState f φ₂ x₀ t :=
  Dynamics.stateRollout_congr (fun s hs ↦ by rw [hφ s hs]) (fun _ _ ↦ rfl)

/-- Measurability of the rolled-out state `x ↦ closedLoopState f φ x t`. -/
theorem measurable_closedLoopState
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {t : ℕ} (hf : ∀ s < t, Measurable (Function.uncurry (f s)))
    (hφ : ∀ s < t, Measurable (φ s)) :
    Measurable (fun x ↦ closedLoopState f φ x t) := by
  induction t with
  | zero => exact measurable_id
  | succ t ih =>
    have iht := ih (fun s hs ↦ hf s (Nat.lt_succ_of_lt hs))
      (fun s hs ↦ hφ s (Nat.lt_succ_of_lt hs))
    simp_rw [closedLoopState_succ]
    exact (hf t (Nat.lt_succ_self t)).comp
      (iht.prodMk ((hφ t (Nat.lt_succ_self t)).comp iht))

/-- Extended nonnegative distribution-steering objective functional
$\mathcal{J}(\varphi) = \frac{1}{2} \mathbb{E}|x_T^\varphi - \mathfrak{t}(x_0)|^2 \in [0, +\infty]$.
Using `lintegral` avoids Bochner-integral totalization to `0` on non-integrable policies. -/
noncomputable def steeringCost {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : ℝ≥0∞ :=
  (2⁻¹ : ℝ≥0∞) * ∫⁻ ω, (‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ₑ) ^ (2 : ℕ) ∂P

/-- Definitional unfolding of `steeringCost`. -/
theorem steeringCost_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ)
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    steeringCost P T f x₀ tgt φ =
      (2⁻¹ : ℝ≥0∞) * ∫⁻ ω, (‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ₑ) ^ (2 : ℕ) ∂P :=
  rfl

/-- Finiteness of `steeringCost` is equivalent to `MemLp · 2 P` whenever the terminal residual
is `AEStronglyMeasurable`. -/
theorem steeringCost_lt_top_iff_memLp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hm : AEStronglyMeasurable (fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)) P) :
    steeringCost P T f x₀ tgt φ < ⊤ ↔
      MemLp (fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)) 2 P := by
  rw [steeringCost_def, ENNReal.mul_lt_top_iff]
  have h2_ne_zero : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_ne_top : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hinv_ne_zero : (2⁻¹ : ℝ≥0∞) ≠ 0 := by norm_num
  have hinv_lt_top : (2⁻¹ : ℝ≥0∞) < ⊤ := by norm_num
  have hcast :
      (fun ω ↦ (‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ₑ) ^ (2 : ℕ)) =
        fun ω ↦ (‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ₑ) ^ ((2 : ℝ≥0∞).toReal) := by
    ext ω; simp
  constructor
  · intro h
    have hlt_int : ∫⁻ ω, (‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ₑ) ^ (2 : ℕ) ∂P < ⊤ := by
      rcases h with ⟨-, hlt⟩ | h0 | h0
      · exact hlt
      · exact absurd h0 hinv_ne_zero
      · simp only [h0]; exact ENNReal.zero_lt_top
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top h2_ne_zero h2_ne_top hm]
    simpa only [hcast] using hlt_int
  · intro h
    exact Or.inl ⟨hinv_lt_top, by
      simpa only [hcast] using
        lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top h2_ne_zero h2_ne_top h.eLpNorm_lt_top⟩

/-- Under finite steering cost, `(steeringCost ...).toReal` equals the Bochner expectation
$\frac{1}{2} \mathbb{E}|x_T^\varphi - \mathfrak{t}(x_0)|^2$. -/
theorem steeringCost_toReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : ℕ}
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)}
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hm : AEStronglyMeasurable (fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)) P)
    (hfin : steeringCost P T f x₀ tgt φ < ⊤) :
    (steeringCost P T f x₀ tgt φ).toReal =
      (2⁻¹ : ℝ) * ∫ ω, ‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ ^ 2 ∂P := by
  have hmem : MemLp (fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)) 2 P :=
    (steeringCost_lt_top_iff_memLp hm).mp hfin
  have hint : Integrable (fun ω ↦ ‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hm).mp hmem
  rw [steeringCost_def, ENNReal.toReal_mul, show (2⁻¹ : ℝ≥0∞).toReal = (2⁻¹ : ℝ) by norm_num]
  congr 1
  have heq : (fun ω ↦ (‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ₑ) ^ (2 : ℕ)) =
      fun ω ↦ ENNReal.ofReal (‖closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)‖ ^ 2) := by
    ext ω
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [heq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
    hint.aestronglyMeasurable]

/-- An optimal Markov policy for problem `(P)` has finite steering cost and minimizes
`steeringCost` among all Markov policies `ψ` in `Φ`. -/
def IsOptimalPolicy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsMarkovPolicy T U φ ∧ steeringCost P T f x₀ tgt φ < ⊤ ∧
    ∀ ψ, IsMarkovPolicy T U ψ → steeringCost P T f x₀ tgt φ ≤ steeringCost P T f x₀ tgt ψ

/-- Definitional unfolding of `IsOptimalPolicy`. -/
theorem isOptimalPolicy_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsOptimalPolicy P T U f x₀ tgt φ ↔
      IsMarkovPolicy T U φ ∧ steeringCost P T f x₀ tgt φ < ⊤ ∧
        ∀ ψ, IsMarkovPolicy T U ψ → steeringCost P T f x₀ tgt φ ≤ steeringCost P T f x₀ tgt ψ :=
  Iff.rfl

/-- Characterization of `IsOptimalPolicy`. -/
@[simp, grind =]
lemma isOptimalPolicy_iff {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (T : ℕ)
    (U : Set (EuclideanSpace ℝ (Fin m)))
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x₀ : Ω → EuclideanSpace ℝ (Fin n))
    (tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsOptimalPolicy P T U f x₀ tgt φ ↔
      IsMarkovPolicy T U φ ∧ steeringCost P T f x₀ tgt φ < ⊤ ∧
        ∀ ψ, IsMarkovPolicy T U ψ → steeringCost P T f x₀ tgt φ ≤ steeringCost P T f x₀ tgt ψ :=
  Iff.rfl

end ModelDefs

/-! ### Proposition 2.1: Existence of a Finite-Cost Markov Policy -/

section Proposition2_1

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma isClosed_of_compact_sublevel {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hg_compact : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      IsCompact {u ∈ U | ‖g x u‖ ≤ r})
    (hg_cont : Continuous (Function.uncurry g)) :
    IsClosed U := by
  rw [← isSeqClosed_iff_isClosed]
  intro u_seq u hu_seq hu_lim
  have hg0 : Continuous (fun v : EuclideanSpace ℝ (Fin m) ↦ ‖g 0 v‖) :=
    (hg_cont.comp (continuous_const.prodMk continuous_id)).norm
  have hlim : Tendsto (fun k ↦ ‖g 0 (u_seq k)‖) atTop (𝓝 ‖g 0 u‖) :=
    (hg0.continuousAt.tendsto).comp hu_lim
  have hev : ∀ᶠ k in atTop, ‖g 0 (u_seq k)‖ < ‖g 0 u‖ + 1 :=
    hlim.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let r : ℝ := ‖g 0 u‖ + 1
  have hr : 0 < r := by positivity
  let S : Set (EuclideanSpace ℝ (Fin m)) := {v ∈ U | ‖g 0 v‖ ≤ r}
  have hS_closed : IsClosed S := (hg_compact 0 r hr).isClosed
  have hmem_S : ∀ k, u_seq (k + N) ∈ S := fun k ↦
    ⟨hu_seq (k + N), (hN (k + N) (Nat.le_add_left N k)).le⟩
  have hu_lim' : Tendsto (fun k ↦ u_seq (k + N)) atTop (𝓝 u) :=
    hu_lim.comp (tendsto_add_atTop_nat N)
  exact (hS_closed.mem_of_tendsto hu_lim' (Eventually.of_forall hmem_S)).1

private lemma exists_measurable_policy_step {n m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hg_compact : ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      IsCompact {u ∈ U | ‖g x u‖ ≤ r})
    (hg_cont : Continuous (Function.uncurry g))
    {c : ℝ} (hc : 0 < c)
    (hg_growth : ∀ x : EuclideanSpace ℝ (Fin n), ∃ u ∈ U, ‖g x u‖ ≤ c * (1 + ‖x‖)) :
    ∃ φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      Measurable φ ∧ (∀ x, φ x ∈ U) ∧ ∀ x, ‖g x (φ x)‖ ≤ c * (1 + ‖x‖) := by
  have hU_closed : IsClosed U := isClosed_of_compact_sublevel hg_compact hg_cont
  let M : EuclideanSpace ℝ (Fin n) → Set (EuclideanSpace ℝ (Fin m)) :=
    fun x ↦ {u ∈ U | ‖g x u‖ ≤ c * (1 + ‖x‖)}
  have hM_ne : ∀ x, (M x).Nonempty := hg_growth
  have hM_closed : ∀ x, IsClosed (M x) := fun x ↦
    (hg_compact x (c * (1 + ‖x‖)) (by positivity)).isClosed
  have hgraph : IsClosed
      {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) | q.2 ∈ M q.1} := by
    have h1 : IsClosed {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) | q.2 ∈ U} :=
      hU_closed.preimage continuous_snd
    have h2 : IsClosed {q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) |
        ‖g q.1 q.2‖ ≤ c * (1 + ‖q.1‖)} :=
      isClosed_le hg_cont.norm (continuous_const.mul (continuous_const.add continuous_fst.norm))
    exact h1.inter h2
  have hK : ∀ {K : Set (EuclideanSpace ℝ (Fin m))},
      IsCompact K → IsClosed {x | (M x ∩ K).Nonempty} := by
    intro K hK_comp
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
    have hsub : IsClosed
        {q : EuclideanSpace ℝ (Fin n) × K | (q.2 : EuclideanSpace ℝ (Fin m)) ∈ M q.1} :=
      hgraph.preimage (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    convert isClosedMap_fst_of_compactSpace _ hsub using 1
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists, exists_and_right, exists_eq_right,
      Subtype.exists, exists_prop]
    exact ⟨fun ⟨u, huM, huK⟩ ↦ ⟨u, huK, huM⟩, fun ⟨u, huK, huM⟩ ↦ ⟨u, huM, huK⟩⟩
  have hM_meas : ∀ V : Set (EuclideanSpace ℝ (Fin m)),
      IsOpen V → MeasurableSet {x | (M x ∩ V).Nonempty} := by
    intro V hV
    obtain ⟨C, hCc, -, hCV, -⟩ := hV.exists_iUnion_isClosed
    let K : ℕ → ℕ → Set (EuclideanSpace ℝ (Fin m)) :=
      fun a b ↦ C a ∩ compactCovering (EuclideanSpace ℝ (Fin m)) b
    have hKc : ∀ a b, IsCompact (K a b) := fun a b ↦
      (isCompact_compactCovering (EuclideanSpace ℝ (Fin m)) b).inter_left (hCc a)
    have hKV : {x | (M x ∩ V).Nonempty} = ⋃ a, ⋃ b, {x | (M x ∩ K a b).Nonempty} := by
      ext x
      simp only [K, Set.mem_ofPred_eq, Set.mem_iUnion, ← Set.nonempty_iUnion,
        ← Set.inter_iUnion, iUnion_compactCovering, Set.inter_univ, ← hCV]
    rw [hKV]
    exact MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦
      (hK (hKc a b)).measurableSet
  obtain ⟨φ, hφ_meas, hφ_mem⟩ := TauCeti.exists_measurable_forall_mem hM_closed hM_ne hM_meas
  exact ⟨φ, hφ_meas, fun x ↦ (hφ_mem x).1, fun x ↦ (hφ_mem x).2⟩

/-- **Existence of a finite-cost Markov policy**: under sublevel compactness, joint continuity,
and linear-growth feasible controls, there exists a Markov policy `φ` with `steeringCost < ⊤`. -/
theorem exists_finite_steeringCost_policy
    (P : Measure Ω) [IsProbabilityMeasure P]
    {T n m : ℕ} {U : Set (EuclideanSpace ℝ (Fin m))} (hU_ne : U.Nonempty)
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin n)} (hx₀_meas : Measurable x₀)
    (hx₀_memLp : MemLp x₀ 2 P)
    {tgt : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (htgt_meas : Measurable tgt)
    (htgt_memLp : MemLp tgt 2 (P.map x₀))
    (hf_compact : ∀ t < T, ∀ (x : EuclideanSpace ℝ (Fin n)) (r : ℝ), 0 < r →
      IsCompact {u ∈ U | ‖f t x u‖ ≤ r})
    (hf_cont : ∀ t < T, Continuous (Function.uncurry (f t)))
    (hf_growth : ∀ t < T, ∃ m_t : ℝ, 0 < m_t ∧
      ∀ x : EuclideanSpace ℝ (Fin n), ∃ u ∈ U, ‖f t x u‖ ≤ m_t * (1 + ‖x‖)) :
    ∃ φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      IsMarkovPolicy T U φ ∧ steeringCost P T f x₀ tgt φ < ⊤ := by
  classical
  let u₀ := hU_ne.some
  have hu₀ : u₀ ∈ U := hU_ne.some_mem
  have hstep : ∀ t, ∃ φ_t : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m),
      Measurable φ_t ∧ (∀ x, φ_t x ∈ U) ∧
        (∀ ht : t < T, ∃ m_t : ℝ, 0 < m_t ∧ ∀ x, ‖f t x (φ_t x)‖ ≤ m_t * (1 + ‖x‖)) := by
    intro t
    by_cases ht : t < T
    · obtain ⟨m_t, hm_pos, hm_bd⟩ := hf_growth t ht
      obtain ⟨φ_t, hφ_meas, hφ_U, hφ_bd⟩ :=
        exists_measurable_policy_step (hf_compact t ht) (hf_cont t ht) hm_pos hm_bd
      exact ⟨φ_t, hφ_meas, hφ_U, fun _ ↦ ⟨m_t, hm_pos, hφ_bd⟩⟩
    · exact ⟨fun _ ↦ u₀, measurable_const, fun _ ↦ hu₀, fun h ↦ absurd h ht⟩
  let φ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) :=
    fun t ↦ (hstep t).choose
  have hφ_pol : IsMarkovPolicy T U φ := fun t _ ↦
    ⟨(hstep t).choose_spec.1, (hstep t).choose_spec.2.1⟩
  have hφ_memLp : ∀ t ≤ T, MemLp (fun ω ↦ closedLoopState f φ (x₀ ω) t) 2 P := by
    intro t ht
    induction t with
    | zero => simpa only [closedLoopState_zero] using hx₀_memLp
    | succ t ih =>
      have ht_lt : t < T := ht
      have iht := ih (Nat.le_of_succ_le ht)
      obtain ⟨m_t, hm_pos, hm_bd⟩ := (hstep t).choose_spec.2.2 ht_lt
      have hx_meas : Measurable (fun ω ↦ closedLoopState f φ (x₀ ω) (t + 1)) :=
        (measurable_closedLoopState (t := t + 1)
          (fun s hs ↦ (hf_cont s (hs.trans_le ht)).measurable)
          (fun s hs ↦ hφ_pol.measurable (hs.trans_le ht))).comp hx₀_meas
      have hdom : MemLp (fun ω ↦ m_t * (1 + ‖closedLoopState f φ (x₀ ω) t‖)) 2 P :=
        ((memLp_const (1 : ℝ)).add iht.norm).const_mul m_t
      refine hdom.mono' hx_meas.aestronglyMeasurable ?_
      refine ae_of_all P fun ω ↦ ?_
      rw [closedLoopState_succ]
      exact hm_bd (closedLoopState f φ (x₀ ω) t)
  have hres_meas : AEStronglyMeasurable
      (fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)) P :=
    (((measurable_closedLoopState (t := T) (fun s hs ↦ (hf_cont s hs).measurable)
      (fun s hs ↦ hφ_pol.measurable hs)).comp hx₀_meas).sub
      (htgt_meas.comp hx₀_meas)).aestronglyMeasurable
  have htgt_comp : MemLp (fun ω ↦ tgt (x₀ ω)) 2 P :=
    (memLp_map_measure_iff htgt_meas.aestronglyMeasurable hx₀_meas.aemeasurable).mp htgt_memLp
  have hdiff_memLp : MemLp (fun ω ↦ closedLoopState f φ (x₀ ω) T - tgt (x₀ ω)) 2 P :=
    (hφ_memLp T le_rfl).sub htgt_comp
  exact ⟨φ, hφ_pol, (steeringCost_lt_top_iff_memLp hres_meas).mpr hdiff_memLp⟩

end Proposition2_1

/-! ### Partial Derivatives and Euclidean Jacobian Matrices -/

section PartialDerivatives

/-- Partial Fréchet derivative of `f : ℝ^n × ℝ^m → ℝ^n` with respect to `x` at `(x, u)`. -/
noncomputable def partialX {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun y ↦ f y u) x

/-- Definitional unfolding of `partialX`. -/
theorem partialX_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    partialX f x u = fderiv ℝ (fun y ↦ f y u) x := rfl

/-- Partial Fréchet derivative of `f : ℝ^n × ℝ^m → ℝ^n` with respect to `u` at `(x, u)`. -/
noncomputable def partialU {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  fderiv ℝ (fun v ↦ f x v) u

/-- Definitional unfolding of `partialU`. -/
theorem partialU_def {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    partialU f x u = fderiv ℝ (fun v ↦ f x v) u := rfl

/-- The Jacobian matrix `[∂g_i / ∂x_j (x)]` of a map `g : ℝ^a → ℝ^b` at `x`. -/
noncomputable def jacobianMatrix {a b : ℕ}
    (g : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b))
    (x : EuclideanSpace ℝ (Fin a)) : Matrix (Fin b) (Fin a) ℝ :=
  Matrix.of fun i j ↦ (fderiv ℝ g x (EuclideanSpace.basisFun (Fin a) ℝ j)) i

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {a b : ℕ}
    (g : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b))
    (x : EuclideanSpace ℝ (Fin a)) :
    jacobianMatrix g x = Matrix.of fun i j ↦
      (fderiv ℝ g x (EuclideanSpace.basisFun (Fin a) ℝ j)) i := rfl

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =]
lemma jacobianMatrix_apply {a b : ℕ}
    (g : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b))
    (x : EuclideanSpace ℝ (Fin a)) (i : Fin b) (j : Fin a) :
    jacobianMatrix g x i j = (fderiv ℝ g x (EuclideanSpace.basisFun (Fin a) ℝ j)) i := rfl

/-- `Matrix.toEuclideanLin` sends `jacobianMatrix g x` to the linear map of `fderiv ℝ g x`. -/
theorem toEuclideanLin_jacobianMatrix {a b : ℕ}
    (g : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b))
    (x : EuclideanSpace ℝ (Fin a)) :
    (jacobianMatrix g x).toEuclideanLin = (fderiv ℝ g x).toLinearMap := by
  refine (EuclideanSpace.basisFun (Fin a) ℝ).toBasis.ext fun j ↦ ?_
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_single,
    jacobianMatrix_apply]

/-- The transpose of `jacobianMatrix g x` induces `(fderiv ℝ g x).adjoint`. -/
theorem toEuclideanLin_jacobianMatrix_transpose {a b : ℕ}
    (g : EuclideanSpace ℝ (Fin a) → EuclideanSpace ℝ (Fin b))
    (x : EuclideanSpace ℝ (Fin a)) :
    ((jacobianMatrix g x)ᵀ).toEuclideanLin = (fderiv ℝ g x).adjoint.toLinearMap := by
  have hconj : ((jacobianMatrix g x)ᵀ).toEuclideanLin =
      ((jacobianMatrix g x).toEuclideanLin).adjoint := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint (jacobianMatrix g x)
  rw [hconj]
  ext v i
  have h := LinearMap.ext_iff.mp (toEuclideanLin_jacobianMatrix g x)
  have hadj : ((jacobianMatrix g x).toEuclideanLin).adjoint v =
      (fderiv ℝ g x).adjoint v := by
    apply ext_inner_right ℝ
    intro w
    rw [LinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_left]
    simp only [h w, ContinuousLinearMap.coe_coe]
  simp only [hadj, ContinuousLinearMap.coe_coe]

/-- Chain rule for closed-loop composition `y ↦ f y (φ y)`:
$D_y[f(y, \varphi(y))](x) = \partial_x f(x, \varphi(x)) +
\partial_u f(x, \varphi(x)) \circ D\varphi(x)$. -/
theorem fderiv_comp_policy {n m : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x, φ x))
    (hφ : DifferentiableAt ℝ φ x) :
    fderiv ℝ (fun y ↦ f y (φ y)) x =
      partialX f x (φ x) + (partialU f x (φ x)).comp (fderiv ℝ φ x) := by
  have hpair : HasFDerivAt (fun y ↦ (y, φ y))
      ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ φ x)) x :=
    (hasFDerivAt_id x).prodMk hφ.hasFDerivAt
  have hcomp : HasFDerivAt (fun y ↦ f y (φ y))
      ((fderiv ℝ (Function.uncurry f) (x, φ x)).comp
        ((ContinuousLinearMap.id ℝ _).prod (fderiv ℝ φ x))) x :=
    HasFDerivAt.comp x (g := Function.uncurry f) hf.hasFDerivAt hpair
  have hX : partialX f x (φ x) =
      (fderiv ℝ (Function.uncurry f) (x, φ x)).comp
        (ContinuousLinearMap.inl ℝ _ (EuclideanSpace ℝ (Fin m))) := by
    have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, φ x))
        (ContinuousLinearMap.inl ℝ _ (EuclideanSpace ℝ (Fin m))) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const (φ x) x)
    exact (hf.hasFDerivAt.comp x hinl).fderiv
  have hU : partialU f x (φ x) =
      (fderiv ℝ (Function.uncurry f) (x, φ x)).comp
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) _) := by
    have hinr : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin m) ↦ (x, v))
        (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin n)) _) (φ x) :=
      (hasFDerivAt_const x (φ x)).prodMk (hasFDerivAt_id (φ x))
    exact (hf.hasFDerivAt.comp (φ x) hinr).fderiv
  rw [hcomp.fderiv, hX, hU]
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, add_apply, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply]
  have hsum : (v, (fderiv ℝ φ x) v) = (v, 0) + (0, (fderiv ℝ φ x) v) := by
    ext <;> simp
  rw [hsum, map_add]

end PartialDerivatives

end Papers.arxiv_2508_21026

