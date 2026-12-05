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

public import PaperLib.Dynamics.NonautonomousDichotomy.LinearPropagator
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall

/-!
# Exponential Dichotomy, Green's Kernel, and Resolvent Perturbation Identity

This module develops the whole-line exponential dichotomy theory, Green's operator kernel, unique
bounded solvability of inhomogeneous nonautonomous linear differential equations, and resolvent
perturbation identities under standard Lean axioms for nonautonomous linear differential systems
`x' = A(t) x` on complete real normed spaces `E`.

## Main declarations

- `Papers.arxiv_2509_11069.fundamentalOp`, `Papers.arxiv_2509_11069.fundamentalOpInv`:
  fundamental operator `Φ(t) = T(t, 0)` normalized by `Φ(0) = Id` and its inverse `Φ⁻¹(s) = T(0, s)`
  built from `Dynamics.linearODEEvol`.
- `Papers.arxiv_2509_11069.HasExpDichotomy`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.norm_unstable_le`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.one_le_const`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.rate_le_bound`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.not_sup_lt_quarter_div_sq`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.proj_unique`: whole-line `(α, K, P)` exponential
  dichotomy predicate, continuity extension of the unstable bound to `t ≤ s`, uniqueness of `P`,
  and automatic inequalities `1 ≤ K` and `α ≤ M` on nontrivial spaces.
- `Papers.arxiv_2509_11069.greenKernel`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.norm_greenKernel_le`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.integrable_norm_greenKernel`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.integral_norm_greenKernel_le`,
  `Papers.arxiv_2509_11069.HasExpDichotomy.isBoundedSol_iff_eq_greenIntegral`,
  `Papers.arxiv_2509_11069.greenKernel_perturbation_eq`,
  `Papers.arxiv_2509_11069.kerEquiv_of_conj`: piecewise Green's kernel, `2 K / α` integral
  bound, whole-line variation-of-constants characterization of bounded solutions of
  `u' = A(t) u + g(t)`, resolvent identity for two systems with exponential dichotomy, and
  null-space equivalence induced by conjugation of projections.

## Source correspondence

Corresponds to Section 1 (`\label{eq:lineal}` and `\label{(1.1)}`–`\label{(1.2)}`) of
`main.tex` (`arXiv:2509.11069v1`).
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2509_11069

/-! ### 1. Fundamental operator, exponential dichotomy, and automatic norm bounds -/

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Fundamental operator `Φ(t) = T(t, 0)` of the nonautonomous linear differential equation
`x' = A(t) x` normalized by `Φ(0) = Id`. -/
noncomputable def fundamentalOp (A : ℝ → E →L[ℝ] E) (t : ℝ) : E →L[ℝ] E :=
  Dynamics.linearODEEvol A t 0

lemma fundamentalOp_def (A : ℝ → E →L[ℝ] E) (t : ℝ) :
    fundamentalOp A t = Dynamics.linearODEEvol A t 0 := rfl

lemma fundamentalOp_apply (A : ℝ → E →L[ℝ] E) (t : ℝ) (x : E) :
    fundamentalOp A t x = Dynamics.linearODEEvol A t 0 x := rfl

/-- Inverse fundamental operator `Φ⁻¹(s) = T(0, s)` of `x' = A(t) x`. -/
noncomputable def fundamentalOpInv (A : ℝ → E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  Dynamics.linearODEEvol A 0 s

lemma fundamentalOpInv_def (A : ℝ → E →L[ℝ] E) (s : ℝ) :
    fundamentalOpInv A s = Dynamics.linearODEEvol A 0 s := rfl

lemma fundamentalOpInv_apply (A : ℝ → E →L[ℝ] E) (s : ℝ) (x : E) :
    fundamentalOpInv A s x = Dynamics.linearODEEvol A 0 s x := rfl

/-- Whole-line `(α, K, P)`-exponential dichotomy for the linear differential system `x' = A(t) x`:
`α > 0`, `K > 0`, `P` is a bounded linear projection (`P ∘ P = P`), `A` is continuous,
`‖Φ(t) P Φ⁻¹(s)‖ ≤ K e^{-α(t - s)}` for `s ≤ t`, and
`‖Φ(t) (Id - P) Φ⁻¹(s)‖ ≤ K e^{-α(s - t)}` for `t < s`. -/
def HasExpDichotomy (A : ℝ → E →L[ℝ] E) (α K : ℝ) (P : E →L[ℝ] E) : Prop :=
  0 < α ∧ 0 < K ∧ IsIdempotentElem P ∧ Continuous A ∧
    (∀ t s : ℝ, s ≤ t →
      ‖(fundamentalOp A t).comp (P.comp (fundamentalOpInv A s))‖ ≤
        K * Real.exp (-α * (t - s))) ∧
    (∀ t s : ℝ, t < s →
      ‖(fundamentalOp A t).comp ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))‖ ≤
        K * Real.exp (-α * (s - t)))

lemma hasExpDichotomy_def (A : ℝ → E →L[ℝ] E) (α K : ℝ) (P : E →L[ℝ] E) :
    HasExpDichotomy A α K P =
      (0 < α ∧ 0 < K ∧ IsIdempotentElem P ∧ Continuous A ∧
        (∀ t s : ℝ, s ≤ t →
          ‖(fundamentalOp A t).comp (P.comp (fundamentalOpInv A s))‖ ≤
            K * Real.exp (-α * (t - s))) ∧
        (∀ t s : ℝ, t < s →
          ‖(fundamentalOp A t).comp
            ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))‖ ≤
            K * Real.exp (-α * (s - t)))) := rfl

@[simp, grind =]
lemma hasExpDichotomy_iff {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} :
    HasExpDichotomy A α K P ↔
      0 < α ∧ 0 < K ∧ IsIdempotentElem P ∧ Continuous A ∧
        (∀ t s : ℝ, s ≤ t →
          ‖(fundamentalOp A t).comp (P.comp (fundamentalOpInv A s))‖ ≤
            K * Real.exp (-α * (t - s))) ∧
        (∀ t s : ℝ, t < s →
          ‖(fundamentalOp A t).comp
            ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))‖ ≤
            K * Real.exp (-α * (s - t))) := Iff.rfl

namespace HasExpDichotomy

lemma rate_pos {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} (h : HasExpDichotomy A α K P) :
    0 < α := h.1

lemma const_pos {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} (h : HasExpDichotomy A α K P) :
    0 < K := h.2.1

lemma idempotent {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E} (h : HasExpDichotomy A α K P) :
    IsIdempotentElem P := h.2.2.1

lemma continuous_gen {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) : Continuous A := h.2.2.2.1

lemma norm_stable_le {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) {t s : ℝ} (hst : s ≤ t) :
    ‖(fundamentalOp A t).comp (P.comp (fundamentalOpInv A s))‖ ≤
      K * Real.exp (-α * (t - s)) :=
  h.2.2.2.2.1 t s hst

lemma norm_unstable_lt_le {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) {t s : ℝ} (hts : t < s) :
    ‖(fundamentalOp A t).comp ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))‖ ≤
      K * Real.exp (-α * (s - t)) :=
  h.2.2.2.2.2 t s hts

lemma proj_comp_self {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) : P.comp P = P := h.idempotent.eq

lemma proj_apply_self {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) (x : E) : P (P x) = P x :=
  DFunLike.congr_fun h.proj_comp_self x

end HasExpDichotomy

/-- Green's operator kernel associated to `A` and a projection `P`:
`G(t, s) = Φ(t) P Φ⁻¹(s)` for `s ≤ t` and `G(t, s) = -Φ(t) (Id - P) Φ⁻¹(s)` for `t < s`. -/
noncomputable def greenKernel (A : ℝ → E →L[ℝ] E) (P : E →L[ℝ] E) (t s : ℝ) : E →L[ℝ] E :=
  if s ≤ t then (fundamentalOp A t).comp (P.comp (fundamentalOpInv A s))
  else -(fundamentalOp A t).comp ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))

lemma greenKernel_def (A : ℝ → E →L[ℝ] E) (P : E →L[ℝ] E) (t s : ℝ) :
    greenKernel A P t s =
      if s ≤ t then (fundamentalOp A t).comp (P.comp (fundamentalOpInv A s))
      else -(fundamentalOp A t).comp
        ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) := rfl

lemma greenKernel_of_le (A : ℝ → E →L[ℝ] E) (P : E →L[ℝ] E) {t s : ℝ} (hst : s ≤ t) :
    greenKernel A P t s = (fundamentalOp A t).comp (P.comp (fundamentalOpInv A s)) := by
  rw [greenKernel_def, ite_eq_left hst]

lemma greenKernel_of_lt (A : ℝ → E →L[ℝ] E) (P : E →L[ℝ] E) {t s : ℝ} (hts : t < s) :
    greenKernel A P t s =
      -(fundamentalOp A t).comp ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) := by
  rw [greenKernel_def, ite_eq_right (not_le.mpr hts)]

/-- Two-sided exponential decay estimate `‖G(t, s)‖ ≤ K e^{-α |t - s|}` for Green's kernel. -/
theorem HasExpDichotomy.norm_greenKernel_le {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) (t s : ℝ) :
    ‖greenKernel A P t s‖ ≤ K * Real.exp (-α * |t - s|) := by
  by_cases hst : s ≤ t
  · rw [greenKernel_of_le A P hst, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact h.norm_stable_le hst
  · have hts : t < s := lt_of_not_ge hst
    rw [greenKernel_of_lt A P hts, norm_neg, abs_of_neg (sub_neg.mpr hts), neg_sub]
    exact h.norm_unstable_lt_le hts

/-- Conjugating a projection `Q` by a continuous linear equivalence `J` (`Q = J ∘ P ∘ J⁻¹`)
induces a continuous linear equivalence `ker Q ≃L[ℝ] ker P` between their null spaces. -/
def kerEquiv_of_conj {P Q : E →L[ℝ] E} (J : E ≃L[ℝ] E)
    (hQ : Q = (J : E →L[ℝ] E).comp (P.comp (J.symm : E →L[ℝ] E))) :
    LinearMap.ker (Q : E →ₗ[ℝ] E) ≃L[ℝ] LinearMap.ker (P : E →ₗ[ℝ] E) :=
  ContinuousLinearEquiv.equivOfInverse
    (((J.symm : E →L[ℝ] E).comp (LinearMap.ker (Q : E →ₗ[ℝ] E)).subtypeL).codRestrict
      (LinearMap.ker (P : E →ₗ[ℝ] E)) fun ⟨x, hx⟩ ↦ by
        change P (J.symm x) = 0
        have hQx : Q x = 0 := hx
        rw [hQ] at hQx
        exact J.injective (by simpa using hQx))
    (((J : E →L[ℝ] E).comp (LinearMap.ker (P : E →ₗ[ℝ] E)).subtypeL).codRestrict
      (LinearMap.ker (Q : E →ₗ[ℝ] E)) fun ⟨y, hy⟩ ↦ by
        change Q (J y) = 0
        have hPy : P y = 0 := hy
        simp [hQ, hPy])
    (fun ⟨x, _⟩ ↦ Subtype.ext (by simp))
    (fun ⟨y, _⟩ ↦ Subtype.ext (by simp))

end Defs

section FundamentalAndGreenComplete

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Initial condition `Φ(0) = Id` for continuous `A`. -/
@[simp]
theorem fundamentalOp_zero {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    fundamentalOp A 0 = ContinuousLinearMap.id ℝ E :=
  (Dynamics.isLinearODEEvol_linearODEEvol hA).diag 0

/-- Initial condition `Φ⁻¹(0) = Id` for continuous `A`. -/
@[simp]
theorem fundamentalOpInv_zero {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    fundamentalOpInv A 0 = ContinuousLinearMap.id ℝ E :=
  (Dynamics.isLinearODEEvol_linearODEEvol hA).diag 0

/-- Time derivative `∂_t Φ(t) = A(t) ∘ Φ(t)` for continuous `A`. -/
theorem hasDerivAt_fundamentalOp {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (t : ℝ) :
    HasDerivAt (fundamentalOp A) ((A t).comp (fundamentalOp A t)) t :=
  (Dynamics.isLinearODEEvol_linearODEEvol hA).hasDerivAt_fst t 0

/-- Time derivative `∂_s Φ⁻¹(s) = -(Φ⁻¹(s) ∘ A(s))` for continuous `A`. -/
theorem hasDerivAt_fundamentalOpInv {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (s : ℝ) :
    HasDerivAt (fundamentalOpInv A) (-((fundamentalOpInv A s).comp (A s))) s :=
  (Dynamics.isLinearODEEvol_linearODEEvol hA).hasDerivAt_snd hA 0 s

/-- Continuity of `t ↦ Φ(t)` for continuous `A`. -/
theorem continuous_fundamentalOp {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    Continuous (fundamentalOp A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_fundamentalOp hA t).continuousAt

/-- Continuity of `s ↦ Φ⁻¹(s)` for continuous `A`. -/
theorem continuous_fundamentalOpInv {A : ℝ → E →L[ℝ] E} (hA : Continuous A) :
    Continuous (fundamentalOpInv A) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_fundamentalOpInv hA s).continuousAt

/-- Factorization `Φ(t) ∘ Φ⁻¹(s) = T(t, s)` of the two-parameter propagator. -/
theorem fundamentalOp_comp_fundamentalOpInv {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (t s : ℝ) :
    (fundamentalOp A t).comp (fundamentalOpInv A s) = Dynamics.linearODEEvol A t s :=
  (Dynamics.isLinearODEEvol_linearODEEvol hA).comp hA t 0 s

/-- Right-inverse identity `Φ(t) ∘ Φ⁻¹(t) = Id` for continuous `A`. -/
@[simp]
theorem fundamentalOp_comp_fundamentalOpInv_self {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (t : ℝ) :
    (fundamentalOp A t).comp (fundamentalOpInv A t) = ContinuousLinearMap.id ℝ E :=
  (fundamentalOp_comp_fundamentalOpInv hA t t).trans
    ((Dynamics.isLinearODEEvol_linearODEEvol hA).diag t)

/-- Left-inverse identity `Φ⁻¹(t) ∘ Φ(t) = Id` for continuous `A`. -/
@[simp]
theorem fundamentalOpInv_comp_fundamentalOp_self {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (t : ℝ) :
    (fundamentalOpInv A t).comp (fundamentalOp A t) = ContinuousLinearMap.id ℝ E :=
  (Dynamics.isLinearODEEvol_linearODEEvol hA).comp_symm hA 0 t

/-- Pointwise right-inverse identity `Φ(t) (Φ⁻¹(t) x) = x`. -/
@[simp]
lemma fundamentalOp_fundamentalOpInv_self {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (t : ℝ)
    (x : E) :
    fundamentalOp A t (fundamentalOpInv A t x) = x :=
  DFunLike.congr_fun (fundamentalOp_comp_fundamentalOpInv_self hA t) x

/-- Pointwise left-inverse identity `Φ⁻¹(t) (Φ(t) x) = x`. -/
@[simp]
lemma fundamentalOpInv_fundamentalOp_self {A : ℝ → E →L[ℝ] E} (hA : Continuous A) (t : ℝ)
    (x : E) :
    fundamentalOpInv A t (fundamentalOp A t x) = x :=
  DFunLike.congr_fun (fundamentalOpInv_comp_fundamentalOp_self hA t) x

/-- Uniqueness of homogeneous solutions: if `u' = A(t) u` everywhere on `ℝ`, then
`u(t) = Φ(t) (Φ⁻¹(s) (u s))` for all `t, s ∈ ℝ`. -/
theorem eq_fundamentalOp_of_hasDerivAt {A : ℝ → E →L[ℝ] E} (hA : Continuous A) {u : ℝ → E}
    (hu : ∀ t : ℝ, HasDerivAt u (A t (u t)) t) (t s : ℝ) :
    u t = fundamentalOp A t (fundamentalOpInv A s (u s)) := by
  have hw : ∀ τ : ℝ,
      HasDerivAt (fun τ ↦ fundamentalOp A τ (fundamentalOpInv A s (u s)))
        (A τ (fundamentalOp A τ (fundamentalOpInv A s (u s)))) τ := fun τ ↦ by
    simpa only [ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hasDerivAt_fundamentalOp hA τ).clm_apply (hasDerivAt_const τ (fundamentalOpInv A s (u s)))
  exact congrFun (hA.eq_of_hasDerivAt_clm_apply hu hw
    (fundamentalOp_fundamentalOpInv_self hA s (u s)).symm) t

namespace HasExpDichotomy

/-- Extension of the unstable dichotomy estimate from `t < s` to all `t ≤ s` by right-continuity
in `s`. -/
theorem norm_unstable_le {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) {t s : ℝ} (hts : t ≤ s) :
    ‖(fundamentalOp A t).comp ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))‖ ≤
      K * Real.exp (-α * (s - t)) := by
  rcases hts.eq_or_lt with rfl | hlt
  · have hcontL : Continuous fun σ : ℝ ↦
        ‖(fundamentalOp A t).comp
          ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A σ))‖ := by
      have hc1 : Continuous fun σ : ℝ ↦
          (ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A σ) :=
        (ContinuousLinearMap.compL ℝ E E E (ContinuousLinearMap.id ℝ E - P)).continuous.comp
          (continuous_fundamentalOpInv h.continuous_gen)
      exact continuous_norm.comp
        ((ContinuousLinearMap.compL ℝ E E E (fundamentalOp A t)).continuous.comp hc1)
    have hcontR : Continuous fun σ : ℝ ↦ K * Real.exp (-α * (σ - t)) := by fun_prop
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hseq : Tendsto (fun n : ℕ ↦ t + (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using tendsto_const_nhds.add h0
    have hle := le_of_tendsto_of_tendsto (hcontL.continuousAt.tendsto.comp hseq)
      (hcontR.continuousAt.tendsto.comp hseq) <| Eventually.of_forall fun n ↦ by
        apply h.norm_unstable_lt_le
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    simpa using hle
  · exact h.norm_unstable_lt_le hlt

/-- On any nontrivial space `E`, the dichotomy constant satisfies `1 ≤ K`. -/
theorem one_le_const [Nontrivial E] {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) : 1 ≤ K := by
  by_cases hP0 : P = 0
  · have hu := h.norm_unstable_le (t := 0) (s := 0) le_rfl
    simpa [hP0, fundamentalOp_zero h.continuous_gen, fundamentalOpInv_zero h.continuous_gen,
      ContinuousLinearMap.norm_id] using hu
  · have hP_pos : 0 < ‖P‖ := norm_pos_iff.mpr hP0
    have hP_le_sq : 1 * ‖P‖ ≤ ‖P‖ * ‖P‖ := by
      rw [one_mul]
      calc ‖P‖ = ‖P.comp P‖ := by rw [h.proj_comp_self]
        _ ≤ ‖P‖ * ‖P‖ := ContinuousLinearMap.opNorm_comp_le P P
    have hs := h.norm_stable_le (t := 0) (s := 0) le_rfl
    exact (le_of_mul_le_mul_right hP_le_sq hP_pos).trans
      (by simpa [fundamentalOp_zero h.continuous_gen, fundamentalOpInv_zero h.continuous_gen]
        using hs)

private lemma norm_proj_orbit_contra {A : ℝ → E →L[ℝ] E} {α K M : ℝ}
    (hA : Continuous A) (hM : ∀ t : ℝ, ‖A t‖ ≤ M) {R : E →L[ℝ] E} {w : E}
    (hw_pos : 0 < ‖w‖) (hw_fix : R w = w) {t s : ℝ} (ht_abs : |t| = s)
    (hbd : ‖(fundamentalOp A t).comp (R.comp (fundamentalOpInv A 0))‖ ≤ K * Real.exp (-α * s)) :
    1 ≤ K * Real.exp ((M - α) * s) := by
  have hT := Dynamics.isLinearODEEvol_linearODEEvol hA
  have hstep : ‖w‖ ≤ Real.exp (M * s) * ‖fundamentalOp A t w‖ := by
    calc ‖w‖ = ‖Dynamics.linearODEEvol A 0 t (fundamentalOp A t w)‖ := by
          rw [← fundamentalOpInv_def, fundamentalOpInv_fundamentalOp_self hA t]
      _ ≤ ‖Dynamics.linearODEEvol A 0 t‖ * ‖fundamentalOp A t w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ Real.exp (M * |0 - t|) * ‖fundamentalOp A t w‖ :=
          mul_le_mul_of_nonneg_right (hT.norm_le_exp hM 0 t) (norm_nonneg _)
      _ = Real.exp (M * s) * ‖fundamentalOp A t w‖ := by rw [zero_sub, abs_neg, ht_abs]
  have hfu : ‖fundamentalOp A t w‖ ≤ K * Real.exp (-α * s) * ‖w‖ := by
    have happ : fundamentalOp A t w =
        (fundamentalOp A t).comp (R.comp (fundamentalOpInv A 0)) w := by
      rw [fundamentalOpInv_zero hA, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.comp_apply, hw_fix]
    calc ‖fundamentalOp A t w‖
        = ‖(fundamentalOp A t).comp (R.comp (fundamentalOpInv A 0)) w‖ := by rw [← happ]
      _ ≤ ‖(fundamentalOp A t).comp (R.comp (fundamentalOpInv A 0))‖ * ‖w‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * Real.exp (-α * s) * ‖w‖ := mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
  have hcomb : 1 * ‖w‖ ≤ (K * Real.exp ((M - α) * s)) * ‖w‖ := by
    rw [one_mul]
    calc ‖w‖ ≤ Real.exp (M * s) * (K * Real.exp (-α * s) * ‖w‖) :=
          hstep.trans (mul_le_mul_of_nonneg_left hfu (Real.exp_nonneg _))
      _ = K * (Real.exp (M * s) * Real.exp (-α * s)) * ‖w‖ := by ring
      _ = (K * Real.exp ((M - α) * s)) * ‖w‖ := by rw [← Real.exp_add]; ring_nf
  exact le_of_mul_le_mul_right hcomb hw_pos

/-- On any nontrivial space `E`, if `‖A(t)‖ ≤ M` for all `t ∈ ℝ`, then the dichotomy exponent
satisfies `α ≤ M`. -/
theorem rate_le_bound [Nontrivial E] {A : ℝ → E →L[ℝ] E} {α K M : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) (hM : ∀ t : ℝ, ‖A t‖ ≤ M) : α ≤ M := by
  by_contra! hlt
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hexp_contra : ∀ s : ℝ, 0 ≤ s → 1 ≤ K * Real.exp ((M - α) * s) := fun s hs ↦ by
    by_cases hPv : P v = 0
    · refine norm_proj_orbit_contra h.continuous_gen hM
        (R := ContinuousLinearMap.id ℝ E - P) (w := (ContinuousLinearMap.id ℝ E - P) v)
        (norm_pos_iff.mpr (by simpa [hPv] using hv)) (by simp [h.proj_apply_self]) (t := -s)
        (by rw [abs_neg, abs_of_nonneg hs]) ?_
      simpa using h.norm_unstable_le (t := -s) (s := 0) (by linarith)
    · refine norm_proj_orbit_contra h.continuous_gen hM (R := P) (w := P v)
        (norm_pos_iff.mpr hPv) (h.proj_apply_self v) (t := s) (abs_of_nonneg hs) ?_
      simpa using h.norm_stable_le (t := s) (s := 0) hs
  set s₀ : ℝ := max 0 ((Real.log K + 1) / (α - M))
  have h1 := hexp_contra s₀ (le_max_left _ _)
  have hmul_le : (M - α) * s₀ ≤ -(Real.log K + 1) := by
    have := (div_le_iff₀ (sub_pos.mpr hlt)).mp (le_max_right 0 ((Real.log K + 1) / (α - M)))
    linarith
  have hexp_lt : K * Real.exp ((M - α) * s₀) < 1 := by
    calc K * Real.exp ((M - α) * s₀)
        ≤ K * Real.exp (-(Real.log K + 1)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul_le) h.const_pos.le
      _ = K * (Real.exp (-Real.log K) * Real.exp (-1)) := by rw [← Real.exp_add]; ring_nf
      _ = Real.exp (-1) := by
          rw [Real.exp_neg, Real.exp_log h.const_pos, ← mul_assoc,
            mul_inv_cancel₀ h.const_pos.ne', one_mul]
      _ < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- No generator `B` admitting an `(α, K, P)`-exponential dichotomy on a nontrivial space can also
satisfy the smallness bound `‖B(t)‖ ≤ δ < α / (4 K^2)`. -/
theorem not_sup_lt_quarter_div_sq [Nontrivial E] {B : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy B α K P) (δ : ℝ) (hδ : ∀ t : ℝ, ‖B t‖ ≤ δ) :
    ¬ (δ < α / (4 * K ^ 2)) := by
  intro hlt
  have hK1 : 1 ≤ K := h.one_le_const
  have hαδ : α ≤ δ := h.rate_le_bound hδ
  have hdiv : α / (4 * K ^ 2) ≤ α / 4 :=
    div_le_div_of_nonneg_left h.rate_pos.le (by norm_num) (by nlinarith)
  linarith [h.rate_pos]

/-- Every bounded whole-line solution of the homogeneous system `u' = A(t) u` with an exponential
dichotomy is identically zero. -/
theorem eq_zero_of_hasDerivAt_of_bdd {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) {u : ℝ → E} (hu : ∀ t : ℝ, HasDerivAt u (A t (u t)) t)
    (hbdd : ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C) : u = 0 := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  set C : ℝ := max C₀ 0
  have hC : ∀ t : ℝ, ‖u t‖ ≤ C := fun t ↦ (hC₀ t).trans (le_max_left C₀ 0)
  have hu_eq : ∀ t : ℝ, u t = fundamentalOp A t (u 0) := fun t ↦ by
    simpa [fundamentalOpInv_zero h.continuous_gen] using
      eq_fundamentalOp_of_hasDerivAt h.continuous_gen hu t 0
  have htend : Tendsto (fun s : ℝ ↦ K * C * Real.exp (-α * s)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun s : ℝ ↦ α * s) atTop atTop :=
      Filter.Tendsto.const_mul_atTop h.rate_pos tendsto_id
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (K * C)
  have hQ0 : (ContinuousLinearMap.id ℝ E - P) (u 0) = 0 := by
    apply norm_le_zero_iff.mp
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hid_eq : (ContinuousLinearMap.id ℝ E - P) (u 0) =
        (fundamentalOp A 0).comp
          ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) (u s) := by
      rw [hu_eq s, fundamentalOp_zero h.continuous_gen, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_apply, fundamentalOpInv_fundamentalOp_self h.continuous_gen]
    calc ‖(ContinuousLinearMap.id ℝ E - P) (u 0)‖
        = ‖(fundamentalOp A 0).comp
            ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) (u s)‖ := by
            rw [← hid_eq]
      _ ≤ ‖(fundamentalOp A 0).comp
            ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))‖ * ‖u s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * (s - 0))) * C :=
          mul_le_mul (h.norm_unstable_lt_le hs) (hC s) (norm_nonneg _)
            (mul_nonneg h.const_pos.le (Real.exp_nonneg _))
      _ = K * C * Real.exp (-α * s) := by rw [sub_zero]; ring
  have hP0 : P (u 0) = 0 := by
    apply norm_le_zero_iff.mp
    refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with s hs
    have hs_lt : -s ≤ (0 : ℝ) := by linarith [mem_Ioi.mp hs]
    have hid_eq : P (u 0) =
        (fundamentalOp A 0).comp (P.comp (fundamentalOpInv A (-s))) (u (-s)) := by
      rw [hu_eq (-s), fundamentalOp_zero h.continuous_gen, ContinuousLinearMap.id_comp,
        ContinuousLinearMap.comp_apply, fundamentalOpInv_fundamentalOp_self h.continuous_gen]
    calc ‖P (u 0)‖
        = ‖(fundamentalOp A 0).comp (P.comp (fundamentalOpInv A (-s))) (u (-s))‖ := by
            rw [← hid_eq]
      _ ≤ ‖(fundamentalOp A 0).comp (P.comp (fundamentalOpInv A (-s)))‖ * ‖u (-s)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K * Real.exp (-α * (0 - (-s)))) * C :=
          mul_le_mul (h.norm_stable_le hs_lt) (hC (-s)) (norm_nonneg _)
            (mul_nonneg h.const_pos.le (Real.exp_nonneg _))
      _ = K * C * Real.exp (-α * s) := by rw [zero_sub, neg_neg]; ring
  have hu0 : u 0 = 0 := by
    calc u 0 = P (u 0) + (ContinuousLinearMap.id ℝ E - P) (u 0) := by simp
      _ = 0 := by rw [hP0, hQ0, add_zero]
  ext t
  rw [hu_eq t, hu0, map_zero, Pi.zero_apply]

/-- Uniqueness of the exponential dichotomy projection on `ℝ`: if `x' = A(t) x` has both an
`(α, K, P)`-dichotomy and an `(α', K', Q)`-dichotomy, then `P = Q`. -/
theorem proj_unique {A : ℝ → E →L[ℝ] E} {α K α' K' : ℝ} {P Q : E →L[ℝ] E}
    (hP : HasExpDichotomy A α K P) (hQ : HasExpDichotomy A α' K' Q) : P = Q := by
  ext v
  set u : ℝ → E := fun t ↦ fundamentalOp A t (P v - Q v)
  have hu_deriv : ∀ t : ℝ, HasDerivAt u (A t (u t)) t := fun t ↦ by
    simpa only [u, ContinuousLinearMap.comp_apply, map_zero, add_zero] using
      (hasDerivAt_fundamentalOp hP.continuous_gen t).clm_apply (hasDerivAt_const t (P v - Q v))
  have hu_bdd : ∃ C : ℝ, ∀ t : ℝ, ‖u t‖ ≤ C := by
    refine ⟨(K + K') * ‖v‖, fun t ↦ ?_⟩
    by_cases ht : 0 ≤ t
    · have heq : u t =
          (fundamentalOp A t).comp (P.comp (fundamentalOpInv A 0)) v -
            (fundamentalOp A t).comp (Q.comp (fundamentalOpInv A 0)) v := by
        simp [u, fundamentalOpInv_zero hP.continuous_gen]
      have hexp1 : Real.exp (-α * (t - 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hP.rate_pos])
      have hexp2 : Real.exp (-α' * (t - 0)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hQ.rate_pos])
      rw [heq]
      calc ‖(fundamentalOp A t).comp (P.comp (fundamentalOpInv A 0)) v -
              (fundamentalOp A t).comp (Q.comp (fundamentalOpInv A 0)) v‖
          ≤ ‖(fundamentalOp A t).comp (P.comp (fundamentalOpInv A 0))‖ * ‖v‖ +
              ‖(fundamentalOp A t).comp (Q.comp (fundamentalOpInv A 0))‖ * ‖v‖ :=
            (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
              (ContinuousLinearMap.le_opNorm _ _))
        _ ≤ (K * 1) * ‖v‖ + (K' * 1) * ‖v‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                ((hP.norm_stable_le ht).trans (mul_le_mul_of_nonneg_left hexp1 hP.const_pos.le))
                (norm_nonneg v))
              (mul_le_mul_of_nonneg_right
                ((hQ.norm_stable_le ht).trans (mul_le_mul_of_nonneg_left hexp2 hQ.const_pos.le))
                (norm_nonneg v))
        _ = (K + K') * ‖v‖ := by ring
    · have ht_lt : t < 0 := lt_of_not_ge ht
      have heq : u t =
          (fundamentalOp A t).comp
              ((ContinuousLinearMap.id ℝ E - Q).comp (fundamentalOpInv A 0)) v -
            (fundamentalOp A t).comp
              ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A 0)) v := by
        simp only [u, fundamentalOpInv_zero hP.continuous_gen, ContinuousLinearMap.comp_id,
          ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub]
        abel
      have hexp1 : Real.exp (-α' * (0 - t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hQ.rate_pos])
      have hexp2 : Real.exp (-α * (0 - t)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hP.rate_pos])
      rw [heq]
      calc ‖(fundamentalOp A t).comp
              ((ContinuousLinearMap.id ℝ E - Q).comp (fundamentalOpInv A 0)) v -
            (fundamentalOp A t).comp
              ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A 0)) v‖
          ≤ ‖(fundamentalOp A t).comp
              ((ContinuousLinearMap.id ℝ E - Q).comp (fundamentalOpInv A 0))‖ * ‖v‖ +
            ‖(fundamentalOp A t).comp
              ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A 0))‖ * ‖v‖ :=
            (norm_sub_le _ _).trans (add_le_add (ContinuousLinearMap.le_opNorm _ _)
              (ContinuousLinearMap.le_opNorm _ _))
        _ ≤ (K' * 1) * ‖v‖ + (K * 1) * ‖v‖ :=
            add_le_add
              (mul_le_mul_of_nonneg_right
                ((hQ.norm_unstable_lt_le ht_lt).trans
                  (mul_le_mul_of_nonneg_left hexp1 hQ.const_pos.le))
                (norm_nonneg v))
              (mul_le_mul_of_nonneg_right
                ((hP.norm_unstable_lt_le ht_lt).trans
                  (mul_le_mul_of_nonneg_left hexp2 hP.const_pos.le))
                (norm_nonneg v))
        _ = (K + K') * ‖v‖ := by ring
  have hu0 := congrFun (hP.eq_zero_of_hasDerivAt_of_bdd hu_deriv hu_bdd) 0
  simpa [u, fundamentalOp_zero hP.continuous_gen, sub_eq_zero] using hu0

end HasExpDichotomy

end FundamentalAndGreenComplete

section ScalarIntegrals

/-- Scalar improper integral `∫ s, exp (-r |t - s|) ds = 2 / r` for `r > 0`. -/
lemma integrable_and_integral_exp_neg_mul_abs {r : ℝ} (hr : 0 < r) (t : ℝ) :
    Integrable (fun s : ℝ ↦ Real.exp (-r * |t - s|)) ∧
      (∫ s : ℝ, Real.exp (-r * |t - s|)) = 2 / r := by
  have hIic_eq : EqOn (fun s : ℝ ↦ Real.exp (-r * |t - s|))
      (fun s : ℝ ↦ Real.exp (-r * t) * Real.exp (r * s)) (Iic t) := fun s hs ↦ by
    dsimp only
    rw [abs_of_nonneg (sub_nonneg.mpr hs), ← Real.exp_add]
    congr 1; ring
  have hIoi_eq : EqOn (fun s : ℝ ↦ Real.exp (-r * |t - s|))
      (fun s : ℝ ↦ Real.exp (r * t) * Real.exp (-r * s)) (Ioi t) := fun s hs ↦ by
    dsimp only
    rw [abs_of_neg (sub_neg.mpr hs), ← Real.exp_add]
    congr 1; ring
  have hi_Iic : IntegrableOn (fun s : ℝ ↦ Real.exp (-r * |t - s|)) (Iic t) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hr t).const_mul (Real.exp (-r * t)))
      hIic_eq.symm measurableSet_Iic
  have hi_Ioi : IntegrableOn (fun s : ℝ ↦ Real.exp (-r * |t - s|)) (Ioi t) :=
    IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) t).const_mul (Real.exp (r * t)))
      hIoi_eq.symm measurableSet_Ioi
  have hi_univ : Integrable (fun s : ℝ ↦ Real.exp (-r * |t - s|)) := by
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := t)]
    exact hi_Iic.union hi_Ioi
  refine ⟨hi_univ, ?_⟩
  have hv_Iic : (∫ s in Iic t, Real.exp (-r * |t - s|)) = 1 / r := by
    rw [setIntegral_congr_fun measurableSet_Iic hIic_eq, MeasureTheory.integral_const_mul,
      integral_exp_mul_Iic hr t]
    have hc : Real.exp (-r * t) * Real.exp (r * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (-r * t) * (Real.exp (r * t) / r)
        = (Real.exp (-r * t) * Real.exp (r * t)) / r := by ring
      _ = 1 / r := by rw [hc]
  have hv_Ioi : (∫ s in Ioi t, Real.exp (-r * |t - s|)) = 1 / r := by
    rw [setIntegral_congr_fun measurableSet_Ioi hIoi_eq, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hr) t]
    have hc : Real.exp (r * t) * Real.exp (-r * t) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    calc Real.exp (r * t) * (-Real.exp (-r * t) / -r)
        = (Real.exp (r * t) * Real.exp (-r * t)) / r := by ring
      _ = 1 / r := by rw [hc]
  have hsplit := integral_add_compl (s := Iic t) measurableSet_Iic hi_univ
  rw [compl_Iic] at hsplit
  rw [← hsplit, hv_Iic, hv_Ioi]
  ring

private lemma integral_split_three {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : Integrable f) {a b : ℝ} (hab : a ≤ b) :
    (∫ x : ℝ, f x) = (∫ x in Iic a, f x) + (∫ x in Ioc a b, f x) + (∫ x in Ioi b, f x) := by
  have h1 := (integral_add_compl (s := Iic b) measurableSet_Iic hf).symm
  rw [compl_Iic] at h1
  have h2 : (∫ x in Iic b, f x) = (∫ x in Iic a, f x) + (∫ x in Ioc a b, f x) := by
    rw [← Iic_union_Ioc_eq_Iic hab,
      setIntegral_union (Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hf.integrableOn hf.integrableOn]
  rw [h1, h2]

/-- Convolution of two bilateral decaying exponentials on `ℝ`. -/
lemma exp_convolution_eq {α γ : ℝ} (hγ : 0 < γ) (hγα : γ < α) (t s : ℝ) :
    Integrable (fun τ : ℝ ↦ Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|)) ∧
      (∫ τ : ℝ, Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|)) =
        (2 * α / (α ^ 2 - γ ^ 2)) * Real.exp (-γ * |t - s|) -
          (2 * γ / (α ^ 2 - γ ^ 2)) * Real.exp (-α * |t - s|) := by
  have hα : 0 < α := hγ.trans hγα
  have hsum_pos : 0 < α + γ := by linarith
  have hdiff_pos : 0 < α - γ := sub_pos.mpr hγα
  have hsq_ne : α ^ 2 - γ ^ 2 ≠ 0 := by
    have : α ^ 2 - γ ^ 2 = (α - γ) * (α + γ) := by ring
    rw [this]; exact mul_ne_zero hdiff_pos.ne' hsum_pos.ne'
  set f : ℝ → ℝ := fun τ ↦ Real.exp (-α * |t - τ|) * Real.exp (-γ * |τ - s|)
  set a := min t s
  set b := max t s
  have hab : a ≤ b := min_le_max
  have heq1 : EqOn f (fun τ ↦ Real.exp (-α * t - γ * s) * Real.exp ((α + γ) * τ)) (Iic a) :=
    fun τ hτ ↦ by
      dsimp only [f]
      rw [abs_of_nonneg (sub_nonneg.mpr (hτ.trans (min_le_left t s))),
        abs_of_nonpos (sub_nonpos.mpr (hτ.trans (min_le_right t s))),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
  have heq3 : EqOn f (fun τ ↦ Real.exp (α * t + γ * s) * Real.exp (-(α + γ) * τ)) (Ioi b) :=
    fun τ hτ ↦ by
      dsimp only [f]
      rw [abs_of_neg (sub_neg.mpr ((le_max_left t s).trans_lt hτ)),
        abs_of_nonneg (sub_nonneg.mpr ((le_max_right t s).trans hτ.le)),
        ← Real.exp_add, ← Real.exp_add]
      congr 1; ring
  have hi1 : IntegrableOn f (Iic a) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic hsum_pos a).const_mul _)
      heq1.symm measurableSet_Iic
  have hi2 : IntegrableOn f (Ioc a b) := (by fun_prop : Continuous f).integrableOn_Ioc
  have hi3 : IntegrableOn f (Ioi b) :=
    IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hsum_pos) b).const_mul _)
      heq3.symm measurableSet_Ioi
  have hi : Integrable f := by
    rw [← integrableOn_univ]
    have hunion : (univ : Set ℝ) = (Iic a ∪ Ioc a b) ∪ Ioi b := by
      rw [Iic_union_Ioc_eq_Iic hab, Iic_union_Ioi]
    rw [hunion]
    exact (hi1.union hi2).union hi3
  refine ⟨hi, ?_⟩
  rw [integral_split_three hi hab]
  have hv1 : (∫ τ in Iic a, f τ) =
      Real.exp (-α * t - γ * s + (α + γ) * a) / (α + γ) := by
    rw [setIntegral_congr_fun measurableSet_Iic heq1, MeasureTheory.integral_const_mul,
      integral_exp_mul_Iic hsum_pos a]
    rw [← mul_div_assoc, ← Real.exp_add]
  have hv3 : (∫ τ in Ioi b, f τ) =
      Real.exp (α * t + γ * s - (α + γ) * b) / (α + γ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi heq3, MeasureTheory.integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr hsum_pos) b]
    have hmul_exp : Real.exp (α * t + γ * s) * Real.exp (-(α + γ) * b) =
        Real.exp (α * t + γ * s - (α + γ) * b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hmul_exp]
    have hden : -(α + γ) ≠ 0 := neg_ne_zero.mpr hsum_pos.ne'
    field_simp [hsum_pos.ne', hden]
  have eval_exp_iv : ∀ (c r x y : ℝ), r ≠ 0 → x ≤ y →
      (∫ τ in Ioc x y, c * Real.exp (r * τ)) =
        c * (Real.exp (r * y) - Real.exp (r * x)) / r := fun c r x y hr hxy ↦ by
    rw [← intervalIntegral.integral_of_le hxy]
    let prim (τ : ℝ) : ℝ := c * (Real.exp (r * τ) / r)
    have hd : ∀ τ ∈ uIcc x y, HasDerivAt prim (c * Real.exp (r * τ)) τ := fun τ _ ↦ by
      have hd1 : HasDerivAt (fun u : ℝ ↦ Real.exp (r * u)) (Real.exp (r * τ) * r) τ := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_exp (r * τ)).comp τ ((hasDerivAt_id τ).const_mul r)
      exact ((hd1.div_const r).const_mul c).congr_deriv (by rw [mul_div_cancel_right₀ _ hr])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable x y)]
    dsimp only [prim]; ring
  rcases le_total s t with hst | hts
  · have ha : a = s := min_eq_right hst
    have hb : b = t := max_eq_left hst
    have heq2 : EqOn f (fun τ ↦ Real.exp (-α * t + γ * s) * Real.exp ((α - γ) * τ)) (Ioc a b) :=
      fun τ hτ ↦ by
        dsimp only [f]
        rw [abs_of_nonneg (sub_nonneg.mpr (hb ▸ hτ.2)),
          abs_of_nonneg (sub_nonneg.mpr (ha ▸ hτ.1.le)), ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    rw [hv1, hv3, setIntegral_congr_fun measurableSet_Ioc heq2,
      eval_exp_iv _ _ a b hdiff_pos.ne' hab, ha, hb, abs_of_nonneg (sub_nonneg.mpr hst)]
    have h_e1 : Real.exp (-α * t - γ * s + (α + γ) * s) = Real.exp (-α * (t - s)) := by
      congr 1; ring
    have h_e2 : Real.exp (-α * t + γ * s) * (Real.exp ((α - γ) * t) - Real.exp ((α - γ) * s)) =
        Real.exp (-γ * (t - s)) - Real.exp (-α * (t - s)) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> (congr 1; ring)
    have h_e3 : Real.exp (α * t + γ * s - (α + γ) * t) = Real.exp (-γ * (t - s)) := by
      congr 1; ring
    rw [h_e1, h_e2, h_e3]
    field_simp [hsum_pos.ne', hdiff_pos.ne', hsq_ne]; ring
  · have ha : a = t := min_eq_left hts
    have hb : b = s := max_eq_right hts
    have heq2 : EqOn f (fun τ ↦ Real.exp (α * t - γ * s) * Real.exp ((γ - α) * τ)) (Ioc a b) :=
      fun τ hτ ↦ by
        dsimp only [f]
        rw [abs_of_neg (sub_neg.mpr (ha ▸ hτ.1)),
          abs_of_nonpos (sub_nonpos.mpr (hb ▸ hτ.2)), ← Real.exp_add, ← Real.exp_add]
        congr 1; ring
    have hga_ne : γ - α ≠ 0 := sub_ne_zero.mpr hγα.ne
    rw [hv1, hv3, setIntegral_congr_fun measurableSet_Ioc heq2,
      eval_exp_iv _ _ a b hga_ne hab, ha, hb,
      abs_of_nonpos (sub_nonpos.mpr hts), neg_sub]
    have h_e1 : Real.exp (-α * t - γ * s + (α + γ) * t) = Real.exp (-γ * (s - t)) := by
      congr 1; ring
    have h_e2 : Real.exp (α * t - γ * s) *
        (Real.exp ((γ - α) * s) - Real.exp ((γ - α) * t)) =
        Real.exp (-α * (s - t)) - Real.exp (-γ * (s - t)) := by
      rw [mul_sub, ← Real.exp_add, ← Real.exp_add]
      congr 1 <;> (congr 1; ring)
    have h_e3 : Real.exp (α * t + γ * s - (α + γ) * s) = Real.exp (-α * (s - t)) := by
      congr 1; ring
    rw [h_e1, h_e2, h_e3]
    field_simp [hsum_pos.ne', hga_ne, hsq_ne]; ring

private lemma hasDerivAt_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : ℝ → F →L[ℝ] F} {U' V' : F →L[ℝ] F} {t : ℝ}
    (hU : HasDerivAt U U' t) (hV : HasDerivAt V V' t) :
    HasDerivAt (fun s ↦ (U s).comp (V s)) (U'.comp (V t) + (U t).comp V') t :=
  ((ContinuousLinearMap.compL ℝ F F F).hasDerivAt_of_bilinear
    (fun _ ↦ hU) (fun _ ↦ hV)).congr_deriv (add_comm _ _)

end ScalarIntegrals

/-! ### 2. Green's kernel, whole-line variation of constants, and resolvent identity -/

section GreenTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Strong measurability of `s ↦ greenKernel A P t s`. -/
lemma stronglyMeasurable_greenKernel_snd {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (P : E →L[ℝ] E) (t : ℝ) : StronglyMeasurable (fun s ↦ greenKernel A P t s) := by
  have hc1 : Continuous fun s : ℝ ↦ (fundamentalOp A t).comp (P.comp (fundamentalOpInv A s)) :=
    (ContinuousLinearMap.compL ℝ E E E (fundamentalOp A t)).continuous.comp
      ((ContinuousLinearMap.compL ℝ E E E P).continuous.comp (continuous_fundamentalOpInv hA))
  have hc2 : Continuous fun s : ℝ ↦
      -(fundamentalOp A t).comp
        ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) :=
    ((ContinuousLinearMap.compL ℝ E E E (fundamentalOp A t)).continuous.comp
      ((ContinuousLinearMap.compL ℝ E E E (ContinuousLinearMap.id ℝ E - P)).continuous.comp
        (continuous_fundamentalOpInv hA))).neg
  have heq : (fun s ↦ greenKernel A P t s) =
      (Iic t).piecewise
        (fun s ↦ (fundamentalOp A t).comp (P.comp (fundamentalOpInv A s)))
        (fun s ↦ -(fundamentalOp A t).comp
          ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))) := by
    ext s; simp [Set.piecewise, mem_Iic, greenKernel_def]
  rw [heq]
  exact StronglyMeasurable.piecewise measurableSet_Iic hc1.stronglyMeasurable hc2.stronglyMeasurable

/-- Strong measurability of `t ↦ greenKernel A P t s`. -/
lemma stronglyMeasurable_greenKernel_fst {A : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (P : E →L[ℝ] E) (s : ℝ) : StronglyMeasurable (fun t ↦ greenKernel A P t s) := by
  have hc1 : Continuous fun t : ℝ ↦ (fundamentalOp A t).comp (P.comp (fundamentalOpInv A s)) :=
    ((ContinuousLinearMap.compL ℝ E E E).flip (P.comp (fundamentalOpInv A s))).continuous.comp
      (continuous_fundamentalOp hA)
  have hc2 : Continuous fun t : ℝ ↦
      -(fundamentalOp A t).comp
        ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s)) :=
    (((ContinuousLinearMap.compL ℝ E E E).flip
      ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))).continuous.comp
      (continuous_fundamentalOp hA)).neg
  have heq : (fun t ↦ greenKernel A P t s) =
      (Ici s).piecewise
        (fun t ↦ (fundamentalOp A t).comp (P.comp (fundamentalOpInv A s)))
        (fun t ↦ -(fundamentalOp A t).comp
          ((ContinuousLinearMap.id ℝ E - P).comp (fundamentalOpInv A s))) := by
    ext t; simp [Set.piecewise, mem_Ici, greenKernel_def]
  rw [heq]
  exact StronglyMeasurable.piecewise measurableSet_Ici hc1.stronglyMeasurable hc2.stronglyMeasurable

private lemma hasDerivAt_integral_Ioi {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (hf_cont : Continuous f)
    (hf_int : ∀ s : ℝ, IntegrableOn f (Ioi s)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in Ioi s, f τ) (-f t) t := by
  have heq : (fun s ↦ ∫ τ in Ioi s, f τ) =
      fun s ↦ (∫ τ in Ioi 0, f τ) - ∫ τ in (0 : ℝ)..s, f τ :=
    funext fun s ↦
      eq_sub_of_add_eq' (intervalIntegral.integral_interval_add_Ioi (hf_int 0) (hf_int s))
  rw [heq]
  exact ((hasDerivAt_const t _).sub
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt)).congr_deriv
    (zero_sub _)

private lemma hasDerivAt_integral_Iic {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℝ → F} (hf_cont : Continuous f)
    (hf_int : ∀ s : ℝ, IntegrableOn f (Iic s)) (t : ℝ) :
    HasDerivAt (fun s ↦ ∫ τ in Iic s, f τ) (f t) t := by
  have heq : (fun s ↦ ∫ τ in Iic s, f τ) =
      fun s ↦ (∫ τ in Iic 0, f τ) + ∫ τ in (0 : ℝ)..s, f τ :=
    funext fun s ↦ eq_add_of_sub_eq' (intervalIntegral.integral_Iic_sub_Iic (hf_int 0) (hf_int s))
  rw [heq]
  exact ((hasDerivAt_const t _).add
    (intervalIntegral.integral_hasDerivAt_right (hf_cont.intervalIntegrable 0 t)
      (hf_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hf_cont.continuousAt)).congr_deriv
    (zero_add _)

namespace HasExpDichotomy

/-- Integrability of `s ↦ ‖greenKernel A P t s‖` over `ℝ`. -/
theorem integrable_norm_greenKernel {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) (t : ℝ) :
    Integrable (fun s : ℝ ↦ ‖greenKernel A P t s‖) := by
  refine ((integrable_and_integral_exp_neg_mul_abs h.rate_pos t).1.const_mul K).mono'
    (stronglyMeasurable_greenKernel_snd h.continuous_gen P t).norm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun s ↦ by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact h.norm_greenKernel_le t s

/-- Integral norm bound `∫ s, ‖greenKernel A P t s‖ ≤ 2 K / α`. -/
theorem integral_norm_greenKernel_le {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) (t : ℝ) :
    (∫ s : ℝ, ‖greenKernel A P t s‖) ≤ 2 * K / α := by
  obtain ⟨hi, hv⟩ := integrable_and_integral_exp_neg_mul_abs h.rate_pos t
  calc (∫ s : ℝ, ‖greenKernel A P t s‖)
      ≤ ∫ s : ℝ, K * Real.exp (-α * |t - s|) :=
        integral_mono (h.integrable_norm_greenKernel t) (hi.const_mul K) (h.norm_greenKernel_le t)
    _ = K * (2 / α) := by rw [MeasureTheory.integral_const_mul, hv]
    _ = 2 * K / α := by ring

/-- Bochner integrability of `s ↦ greenKernel A P t s (g s)` for continuous bounded `g : ℝ → E`. -/
theorem integrable_greenKernel_apply {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) {g : ℝ → E} (hg_cont : Continuous g)
    (hg_bdd : ∃ C : ℝ, ∀ s : ℝ, ‖g s‖ ≤ C) (t : ℝ) :
    Integrable (fun s : ℝ ↦ greenKernel A P t s (g s)) := by
  obtain ⟨C₀, hC₀⟩ := hg_bdd
  set C : ℝ := max C₀ 0
  have hsm : StronglyMeasurable (fun s : ℝ ↦ greenKernel A P t s (g s)) :=
    isBoundedBilinearMap_apply.continuous.comp_stronglyMeasurable
      ((stronglyMeasurable_greenKernel_snd h.continuous_gen P t).prodMk hg_cont.stronglyMeasurable)
  refine ((h.integrable_norm_greenKernel t).mul_const C).mono' hsm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun s ↦
    ((greenKernel A P t s).le_opNorm (g s)).trans
      (mul_le_mul_of_nonneg_left ((hC₀ s).trans (le_max_left C₀ 0)) (norm_nonneg _))

/-- Norm estimate `‖∫ s, greenKernel A P t s (g s)‖ ≤ (2 K / α) C` for bounded `g : ℝ → E`. -/
theorem norm_integral_greenKernel_apply_le {A : ℝ → E →L[ℝ] E} {α K C : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) {g : ℝ → E} (hC : 0 ≤ C)
    (hg_bdd : ∀ s : ℝ, ‖g s‖ ≤ C) (t : ℝ) :
    ‖∫ s : ℝ, greenKernel A P t s (g s)‖ ≤ (2 * K / α) * C := by
  have hdom : ∀ s : ℝ, ‖greenKernel A P t s (g s)‖ ≤ ‖greenKernel A P t s‖ * C := fun s ↦
    ((greenKernel A P t s).le_opNorm (g s)).trans
      (mul_le_mul_of_nonneg_left (hg_bdd s) (norm_nonneg _))
  calc ‖∫ s : ℝ, greenKernel A P t s (g s)‖
      ≤ ∫ s : ℝ, ‖greenKernel A P t s‖ * C :=
        norm_integral_le_of_norm_le ((h.integrable_norm_greenKernel t).mul_const C)
          (Eventually.of_forall hdom)
    _ = (∫ s : ℝ, ‖greenKernel A P t s‖) * C := integral_mul_const C _
    _ ≤ (2 * K / α) * C := mul_le_mul_of_nonneg_right (h.integral_norm_greenKernel_le t) hC

/-- Green's integral `u(t) = ∫ s, G(t, s) g(s) ds` differentiates to `u'(t) = A(t) u(t) + g(t)`
for every continuous bounded forcing `g : ℝ → E`. -/
theorem hasDerivAt_greenIntegral {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) {g : ℝ → E} (hg_cont : Continuous g)
    (hg_bdd : ∃ C : ℝ, ∀ s : ℝ, ‖g s‖ ≤ C) (t : ℝ) :
    HasDerivAt (fun τ ↦ ∫ s : ℝ, greenKernel A P τ s (g s))
      (A t (∫ s : ℝ, greenKernel A P t s (g s)) + g t) t := by
  set f₁ : ℝ → E := fun s ↦ P (fundamentalOpInv A s (g s))
  set f₂ : ℝ → E := fun s ↦ (ContinuousLinearMap.id ℝ E - P) (fundamentalOpInv A s (g s))
  have hf_inv_cont : Continuous fun s : ℝ ↦ fundamentalOpInv A s (g s) :=
    isBoundedBilinearMap_apply.continuous.comp
      ((continuous_fundamentalOpInv h.continuous_gen).prodMk hg_cont)
  have hf₁_cont : Continuous f₁ := P.continuous.comp hf_inv_cont
  have hf₂_cont : Continuous f₂ := (ContinuousLinearMap.id ℝ E - P).continuous.comp hf_inv_cont
  have hf₁_int : ∀ τ : ℝ, IntegrableOn f₁ (Iic τ) := fun τ ↦ by
    have hi := (h.integrable_greenKernel_apply hg_cont hg_bdd τ).integrableOn (s := Iic τ)
    refine IntegrableOn.congr_fun ((fundamentalOpInv A τ).integrable_comp hi)
      (fun s hs ↦ ?_) measurableSet_Iic
    dsimp only [Function.comp_def, f₁]
    rw [greenKernel_of_le A P hs, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, fundamentalOpInv_fundamentalOp_self h.continuous_gen]
  have hf₂_int : ∀ τ : ℝ, IntegrableOn f₂ (Ioi τ) := fun τ ↦ by
    have hi := (h.integrable_greenKernel_apply hg_cont hg_bdd τ).neg.integrableOn (s := Ioi τ)
    refine IntegrableOn.congr_fun ((fundamentalOpInv A τ).integrable_comp hi)
      (fun s hs ↦ ?_) measurableSet_Ioi
    dsimp only [Function.comp_def, Pi.neg_apply, f₂]
    rw [greenKernel_of_lt A P hs, neg_apply, neg_neg,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      fundamentalOpInv_fundamentalOp_self h.continuous_gen]
  have hsplit : ∀ τ : ℝ, (∫ s : ℝ, greenKernel A P τ s (g s)) =
      fundamentalOp A τ ((∫ s in Iic τ, f₁ s) - (∫ s in Ioi τ, f₂ s)) := fun τ ↦ by
    have hi := h.integrable_greenKernel_apply hg_cont hg_bdd τ
    have hadd := (integral_add_compl (s := Iic τ) measurableSet_Iic hi).symm
    rw [compl_Iic] at hadd
    have hIic : (∫ s in Iic τ, greenKernel A P τ s (g s)) =
        fundamentalOp A τ (∫ s in Iic τ, f₁ s) := by
      rw [← (fundamentalOp A τ).integral_comp_comm (hf₁_int τ)]
      exact setIntegral_congr_fun measurableSet_Iic fun s hs ↦ by
        simp [f₁, greenKernel_of_le A P hs]
    have hIoi : (∫ s in Ioi τ, greenKernel A P τ s (g s)) =
        -fundamentalOp A τ (∫ s in Ioi τ, f₂ s) := by
      rw [← (fundamentalOp A τ).integral_comp_comm (hf₂_int τ), ← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ by
        simp [f₂, greenKernel_of_lt A P hs]
    rw [hadd, hIic, hIoi, map_sub, sub_eq_add_neg]
  have hd_inner : HasDerivAt (fun τ ↦ (∫ s in Iic τ, f₁ s) - (∫ s in Ioi τ, f₂ s))
      (fundamentalOpInv A t (g t)) t := by
    refine ((hasDerivAt_integral_Iic hf₁_cont hf₁_int t).sub
      (hasDerivAt_integral_Ioi hf₂_cont hf₂_int t)).congr_deriv ?_
    simp [f₁, f₂]
  have hd_prod := (hasDerivAt_fundamentalOp h.continuous_gen t).clm_apply hd_inner
  rw [funext hsplit]
  refine hd_prod.congr_deriv ?_
  rw [ContinuousLinearMap.comp_apply, ← hsplit t,
    fundamentalOp_fundamentalOpInv_self h.continuous_gen]

/-- Whole-line variation-of-constants equivalence: under an `(α, K, P)`-exponential dichotomy and
continuous bounded forcing `g`, a function `u : ℝ → E` is a bounded whole-line solution of
`u'(t) = A(t) u(t) + g(t)` if and only if `u(t) = ∫ s, greenKernel A P t s (g s)`. -/
theorem isBoundedSol_iff_eq_greenIntegral {A : ℝ → E →L[ℝ] E} {α K : ℝ} {P : E →L[ℝ] E}
    (h : HasExpDichotomy A α K P) {g : ℝ → E} (hg_cont : Continuous g)
    (hg_bdd : ∃ C : ℝ, ∀ s : ℝ, ‖g s‖ ≤ C) {u : ℝ → E} :
    ((∀ t : ℝ, HasDerivAt u (A t (u t) + g t) t) ∧ (∃ M : ℝ, ∀ t : ℝ, ‖u t‖ ≤ M)) ↔
      u = fun t ↦ ∫ s : ℝ, greenKernel A P t s (g s) := by
  set uG : ℝ → E := fun t ↦ ∫ s : ℝ, greenKernel A P t s (g s)
  obtain ⟨C₀, hC₀⟩ := hg_bdd
  have huG_bdd : ∀ t : ℝ, ‖uG t‖ ≤ (2 * K / α) * max C₀ 0 := fun t ↦
    h.norm_integral_greenKernel_apply_le (le_max_right C₀ 0)
      (fun s ↦ (hC₀ s).trans (le_max_left C₀ 0)) t
  have huG_deriv : ∀ t : ℝ, HasDerivAt uG (A t (uG t) + g t) t :=
    h.hasDerivAt_greenIntegral hg_cont ⟨C₀, hC₀⟩
  constructor
  · rintro ⟨hu_deriv, M, hM⟩
    have hw_deriv : ∀ t : ℝ, HasDerivAt (fun τ ↦ u τ - uG τ) (A t (u t - uG t)) t := fun t ↦ by
      refine ((hu_deriv t).sub (huG_deriv t)).congr_deriv ?_
      rw [map_sub]; abel
    have hw_bdd : ∃ B : ℝ, ∀ t : ℝ, ‖u t - uG t‖ ≤ B :=
      ⟨M + (2 * K / α) * max C₀ 0, fun t ↦
        (norm_sub_le _ _).trans (add_le_add (hM t) (huG_bdd t))⟩
    have hw0 := h.eq_zero_of_hasDerivAt_of_bdd hw_deriv hw_bdd
    ext t
    exact sub_eq_zero.mp (congrFun hw0 t)
  · rintro rfl
    exact ⟨huG_deriv, ⟨(2 * K / α) * max C₀ 0, huG_bdd⟩⟩

end HasExpDichotomy

private lemma hasDerivAt_propagator_sandwich {A A' : ℝ → E →L[ℝ] E} (hA : Continuous A)
    (hA' : Continuous A') (L R : E →L[ℝ] E) (τ : ℝ) :
    HasDerivAt (fun u ↦ (L.comp (fundamentalOpInv A u)).comp ((fundamentalOp A' u).comp R))
      ((L.comp (fundamentalOpInv A τ)).comp
        ((A' τ - A τ).comp ((fundamentalOp A' τ).comp R))) τ := by
  have hdL : HasDerivAt (fun u ↦ L.comp (fundamentalOpInv A u))
      (-(L.comp ((fundamentalOpInv A τ).comp (A τ)))) τ := by
    refine (hasDerivAt_comp_clm (hasDerivAt_const τ L)
      (hasDerivAt_fundamentalOpInv hA τ)).congr_deriv ?_
    simp
  have hdR : HasDerivAt (fun u ↦ (fundamentalOp A' u).comp R)
      (((A' τ).comp (fundamentalOp A' τ)).comp R) τ := by
    refine (hasDerivAt_comp_clm (hasDerivAt_fundamentalOp hA' τ)
      (hasDerivAt_const τ R)).congr_deriv ?_
    simp
  refine (hasDerivAt_comp_clm hdL hdR).congr_deriv ?_
  ext x
  simp only [ContinuousLinearMap.comp_apply, add_apply, neg_apply, sub_apply, map_sub]
  abel

/-- Bochner integrability of the resolvent integrand
`τ ↦ greenKernel A P t τ ∘ (A' τ - A τ) ∘ greenKernel A' P' τ s`. -/
theorem integrable_greenKernel_perturbation {A A' : ℝ → E →L[ℝ] E} {α K α' K' : ℝ}
    {P P' : E →L[ℝ] E} (hd : HasExpDichotomy A α K P) (hd' : HasExpDichotomy A' α' K' P')
    (hdiff_bdd : ∃ M : ℝ, ∀ τ : ℝ, ‖A' τ - A τ‖ ≤ M) (t s : ℝ) :
    Integrable (fun τ : ℝ ↦
      (greenKernel A P t τ).comp ((A' τ - A τ).comp (greenKernel A' P' τ s))) := by
  obtain ⟨M₀, hM₀⟩ := hdiff_bdd
  set M : ℝ := max M₀ 0
  have hsm_mid : StronglyMeasurable fun τ : ℝ ↦ (A' τ - A τ).comp (greenKernel A' P' τ s) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
      ((hd'.continuous_gen.sub hd.continuous_gen).stronglyMeasurable.prodMk
        (stronglyMeasurable_greenKernel_fst hd'.continuous_gen P' s))
  have hsm : StronglyMeasurable fun τ : ℝ ↦
      (greenKernel A P t τ).comp ((A' τ - A τ).comp (greenKernel A' P' τ s)) :=
    (ContinuousLinearMap.compL ℝ E E E).continuous₂.comp_stronglyMeasurable
      ((stronglyMeasurable_greenKernel_snd hd.continuous_gen P t).prodMk hsm_mid)
  refine ((hd.integrable_norm_greenKernel t).mul_const (M * K')).mono' hsm.aestronglyMeasurable ?_
  exact Eventually.of_forall fun τ ↦ by
    have hexp_le : Real.exp (-α' * |τ - s|) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd'.rate_pos.le)
        (abs_nonneg _))
    have hnorm' : ‖greenKernel A' P' τ s‖ ≤ K' :=
      (hd'.norm_greenKernel_le τ s).trans
        ((mul_le_mul_of_nonneg_left hexp_le hd'.const_pos.le).trans_eq (mul_one K'))
    have hM_le : ‖A' τ - A τ‖ ≤ M := (hM₀ τ).trans (le_max_left M₀ 0)
    calc ‖(greenKernel A P t τ).comp ((A' τ - A τ).comp (greenKernel A' P' τ s))‖
        ≤ ‖greenKernel A P t τ‖ * ‖(A' τ - A τ).comp (greenKernel A' P' τ s)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖greenKernel A P t τ‖ * (‖A' τ - A τ‖ * ‖greenKernel A' P' τ s‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖greenKernel A P t τ‖ * (M * K') :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hM_le hnorm' (norm_nonneg _) (le_max_right _ _)) (norm_nonneg _)

/-- Resolvent perturbation identity (left-unperturbed form): for any two systems `A, A'` with
exponential dichotomies whose difference `A' - A` is bounded on `ℝ`,
`G_{A'}(t, s) - G_A(t, s) = ∫ τ, G_A(t, τ) ∘ (A'(τ) - A(τ)) ∘ G_{A'}(τ, s)`. -/
theorem greenKernel_perturbation_left_eq {A A' : ℝ → E →L[ℝ] E} {α K α' K' : ℝ}
    {P P' : E →L[ℝ] E} (hd : HasExpDichotomy A α K P) (hd' : HasExpDichotomy A' α' K' P')
    (hdiff_bdd : ∃ M : ℝ, ∀ τ : ℝ, ‖A' τ - A τ‖ ≤ M) (t s : ℝ) :
    greenKernel A' P' t s - greenKernel A P t s =
      ∫ τ : ℝ, (greenKernel A P t τ).comp ((A' τ - A τ).comp (greenKernel A' P' τ s)) := by
  have hint := integrable_greenKernel_perturbation hd hd' hdiff_bdd t s
  set L_pos : E →L[ℝ] E := (fundamentalOp A t).comp P
  set L_neg : E →L[ℝ] E := -((fundamentalOp A t).comp (ContinuousLinearMap.id ℝ E - P))
  set R_pos : E →L[ℝ] E := P'.comp (fundamentalOpInv A' s)
  set R_neg : E →L[ℝ] E := -((ContinuousLinearMap.id ℝ E - P').comp (fundamentalOpInv A' s))
  let sand (L R : E →L[ℝ] E) (u : ℝ) : E →L[ℝ] E :=
    (L.comp (fundamentalOpInv A u)).comp ((fundamentalOp A' u).comp R)
  let sand' (L R : E →L[ℝ] E) (u : ℝ) : E →L[ℝ] E :=
    (L.comp (fundamentalOpInv A u)).comp ((A' u - A u).comp ((fundamentalOp A' u).comp R))
  have hsand_deriv : ∀ L R u, HasDerivAt (sand L R) (sand' L R u) u := fun L R u ↦
    hasDerivAt_propagator_sandwich hd.continuous_gen hd'.continuous_gen L R u
  have hL_pos_eq : ∀ u, u ≤ t → L_pos.comp (fundamentalOpInv A u) = greenKernel A P t u :=
    fun u hu ↦ by simp [L_pos, greenKernel_of_le A P hu, ContinuousLinearMap.comp_assoc]
  have hL_neg_eq : ∀ u, t < u → L_neg.comp (fundamentalOpInv A u) = greenKernel A P t u :=
    fun u hu ↦ by simp [L_neg, greenKernel_of_lt A P hu, ContinuousLinearMap.comp_assoc]
  have hR_pos_eq : ∀ u, s ≤ u → (fundamentalOp A' u).comp R_pos = greenKernel A' P' u s :=
    fun u hu ↦ by simp [R_pos, greenKernel_of_le A' P' hu]
  have hR_neg_eq : ∀ u, u < s → (fundamentalOp A' u).comp R_neg = greenKernel A' P' u s :=
    fun u hu ↦ by simp [R_neg, greenKernel_of_lt A' P' hu]
  have hne_s : ∀ᵐ u : ℝ ∂volume, u ≠ s := ae_iff.mpr (by simp)
  have htend_bot : Tendsto (sand L_pos R_neg) atBot (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ ↦ K * K' * Real.exp (-α * (t - u))) atBot (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ α * (t - u)) atBot atTop := by
        simpa only [sub_eq_add_neg, id_eq] using
          (tendsto_const_nhds.add_atTop tendsto_neg_atBot_atTop).const_mul_atTop hd.rate_pos
      simpa only [Function.comp_def, neg_mul, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (K * K')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Iic_mem_atBot (min t s)] with u hu
    have hut : u ≤ t := hu.trans (min_le_left t s)
    have hus : u ≤ s := hu.trans (min_le_right t s)
    have hexp' : Real.exp (-α' * (s - u)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hd'.rate_pos])
    have hb1 : ‖L_pos.comp (fundamentalOpInv A u)‖ ≤ K * Real.exp (-α * (t - u)) := by
      rw [hL_pos_eq u hut]
      exact (hd.norm_greenKernel_le t u).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hut)])
    have hb2 : ‖(fundamentalOp A' u).comp R_neg‖ ≤ K' * 1 := by
      rw [show (fundamentalOp A' u).comp R_neg =
        -((fundamentalOp A' u).comp
          ((ContinuousLinearMap.id ℝ E - P').comp (fundamentalOpInv A' s))) by
        simp [R_neg], norm_neg]
      exact (hd'.norm_unstable_le hus).trans (mul_le_mul_of_nonneg_left hexp' hd'.const_pos.le)
    calc ‖sand L_pos R_neg u‖
        ≤ ‖L_pos.comp (fundamentalOpInv A u)‖ * ‖(fundamentalOp A' u).comp R_neg‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K * Real.exp (-α * (t - u))) * (K' * 1) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (mul_nonneg hd.const_pos.le (Real.exp_nonneg _))
      _ = K * K' * Real.exp (-α * (t - u)) := by ring
  have htend_top : Tendsto (sand L_neg R_pos) atTop (𝓝 0) := by
    have hlim : Tendsto (fun u : ℝ ↦ K * K' * Real.exp (-α * (u - t))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ ↦ α * (u - t)) atTop atTop := by
        simpa only [sub_eq_add_neg, id_eq] using
          (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hd.rate_pos
      simpa only [Function.comp_def, neg_mul, mul_zero] using
        (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (K * K')
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [Ioi_mem_atTop (max t s)] with u hu
    have htu : t < u := (le_max_left t s).trans_lt hu
    have hsu : s ≤ u := (le_max_right t s).trans hu.le
    have hexp' : Real.exp (-α' * (u - s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hd'.rate_pos])
    have hb1 : ‖L_neg.comp (fundamentalOpInv A u)‖ ≤ K * Real.exp (-α * (u - t)) := by
      rw [hL_neg_eq u htu]
      exact (hd.norm_greenKernel_le t u).trans_eq
        (by rw [abs_of_neg (sub_neg.mpr htu), neg_sub])
    have hb2 : ‖(fundamentalOp A' u).comp R_pos‖ ≤ K' * 1 :=
      (hd'.norm_stable_le hsu).trans (mul_le_mul_of_nonneg_left hexp' hd'.const_pos.le)
    calc ‖sand L_neg R_pos u‖
        ≤ ‖L_neg.comp (fundamentalOpInv A u)‖ * ‖(fundamentalOp A' u).comp R_pos‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ (K * Real.exp (-α * (u - t))) * (K' * 1) :=
          mul_le_mul hb1 hb2 (norm_nonneg _) (mul_nonneg hd.const_pos.le (Real.exp_nonneg _))
      _ = K * K' * Real.exp (-α * (u - t)) := by ring
  have hjump_t : ∀ R : E →L[ℝ] E,
      sand L_pos R t - sand L_neg R t = (fundamentalOp A' t).comp R := fun R ↦ by
    have hsum : L_pos.comp (fundamentalOpInv A t) - L_neg.comp (fundamentalOpInv A t) =
        ContinuousLinearMap.id ℝ E := by
      ext x
      simp only [L_pos, L_neg, ContinuousLinearMap.comp_apply, sub_apply, neg_apply,
        sub_neg_eq_add, ← map_add, add_sub_cancel, ContinuousLinearMap.id_apply,
        fundamentalOp_fundamentalOpInv_self hd.continuous_gen]
    rw [← ContinuousLinearMap.sub_comp, hsum, ContinuousLinearMap.id_comp]
  have hjump_s : ∀ L : E →L[ℝ] E,
      sand L R_neg s - sand L R_pos s = -(L.comp (fundamentalOpInv A s)) := fun L ↦ by
    have hsum : (fundamentalOp A' s).comp R_neg - (fundamentalOp A' s).comp R_pos =
        -ContinuousLinearMap.id ℝ E := by
      ext x
      simp only [R_neg, R_pos, ContinuousLinearMap.comp_apply, sub_apply, neg_apply,
        map_neg, ContinuousLinearMap.id_apply, map_sub,
        fundamentalOp_fundamentalOpInv_self hd'.continuous_gen]
      abel
    rw [← ContinuousLinearMap.comp_sub, hsum, ContinuousLinearMap.comp_neg,
      ContinuousLinearMap.comp_id]
  rcases le_or_gt s t with hst | hts
  · rw [integral_split_three hint hst]
    have hae1 : ∀ᵐ u ∂volume, u ∈ Iic s →
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s)) =
          sand' L_pos R_neg u := by
      filter_upwards [hne_s] with u hu hus
      have hus_lt : u < s := lt_of_le_of_ne hus hu
      simp only [sand', hL_pos_eq u (hus.trans hst), hR_neg_eq u hus_lt]
    have hi1 : IntegrableOn (sand' L_pos R_neg) (Iic s) :=
      hint.integrableOn.congr (ae_restrict_iff' measurableSet_Iic |>.mpr hae1)
    have hv1 : (∫ u in Iic s,
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s))) =
          sand L_pos R_neg s := by
      rw [setIntegral_congr_ae measurableSet_Iic hae1,
        integral_Iic_of_hasDerivAt_of_tendsto' (fun u _ ↦ hsand_deriv L_pos R_neg u) hi1 htend_bot,
        sub_zero]
    have heq2 : EqOn (fun u ↦
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s)))
        (sand' L_pos R_pos) (Ioc s t) := fun u hu ↦ by
      simp only [sand', hL_pos_eq u hu.2, hR_pos_eq u hu.1.le]
    have hi2 : IntervalIntegrable (sand' L_pos R_pos) volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst]
      exact IntegrableOn.congr_fun hint.integrableOn heq2 measurableSet_Ioc
    have hv2 : (∫ u in Ioc s t,
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s))) =
          sand L_pos R_pos t - sand L_pos R_pos s := by
      rw [setIntegral_congr_fun measurableSet_Ioc heq2, ← intervalIntegral.integral_of_le hst]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hsand_deriv L_pos R_pos u) hi2
    have heq3 : EqOn (fun u ↦
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s)))
        (sand' L_neg R_pos) (Ioi t) := fun u hu ↦ by
      simp only [sand', hL_neg_eq u hu, hR_pos_eq u (hst.trans hu.le)]
    have hi3 : IntegrableOn (sand' L_neg R_pos) (Ioi t) :=
      IntegrableOn.congr_fun hint.integrableOn heq3 measurableSet_Ioi
    have hv3 : (∫ u in Ioi t,
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s))) =
          -sand L_neg R_pos t := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq3,
        integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hsand_deriv L_neg R_pos u) hi3 htend_top,
        zero_sub]
    rw [hv1, hv2, hv3]
    have hrearr : sand L_pos R_neg s + (sand L_pos R_pos t - sand L_pos R_pos s) +
        -sand L_neg R_pos t =
        (sand L_pos R_pos t - sand L_neg R_pos t) + (sand L_pos R_neg s - sand L_pos R_pos s) := by
      abel
    rw [hrearr, hjump_t R_pos, hjump_s L_pos, hR_pos_eq t hst, hL_pos_eq s hst, sub_eq_add_neg]
  · rw [integral_split_three hint hts.le]
    have heq1 : EqOn (fun u ↦
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s)))
        (sand' L_pos R_neg) (Iic t) := fun u hu ↦ by
      simp only [sand', hL_pos_eq u hu, hR_neg_eq u (hu.trans_lt hts)]
    have hi1 : IntegrableOn (sand' L_pos R_neg) (Iic t) :=
      IntegrableOn.congr_fun hint.integrableOn heq1 measurableSet_Iic
    have hv1 : (∫ u in Iic t,
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s))) =
          sand L_pos R_neg t := by
      rw [setIntegral_congr_fun measurableSet_Iic heq1,
        integral_Iic_of_hasDerivAt_of_tendsto' (fun u _ ↦ hsand_deriv L_pos R_neg u) hi1 htend_bot,
        sub_zero]
    have hae2 : ∀ᵐ u ∂volume, u ∈ Ioc t s →
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s)) =
          sand' L_neg R_neg u := by
      filter_upwards [hne_s] with u hu hus
      have hus_lt : u < s := lt_of_le_of_ne hus.2 hu
      simp only [sand', hL_neg_eq u hus.1, hR_neg_eq u hus_lt]
    have hi2 : IntervalIntegrable (sand' L_neg R_neg) volume t s := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hts.le]
      exact hint.integrableOn.congr (ae_restrict_iff' measurableSet_Ioc |>.mpr hae2)
    have hv2 : (∫ u in Ioc t s,
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s))) =
          sand L_neg R_neg s - sand L_neg R_neg t := by
      rw [setIntegral_congr_ae measurableSet_Ioc hae2, ← intervalIntegral.integral_of_le hts.le]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun u _ ↦ hsand_deriv L_neg R_neg u) hi2
    have heq3 : EqOn (fun u ↦
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s)))
        (sand' L_neg R_pos) (Ioi s) := fun u hu ↦ by
      simp only [sand', hL_neg_eq u (hts.trans hu), hR_pos_eq u hu.le]
    have hi3 : IntegrableOn (sand' L_neg R_pos) (Ioi s) :=
      IntegrableOn.congr_fun hint.integrableOn heq3 measurableSet_Ioi
    have hv3 : (∫ u in Ioi s,
        (greenKernel A P t u).comp ((A' u - A u).comp (greenKernel A' P' u s))) =
          -sand L_neg R_pos s := by
      rw [setIntegral_congr_fun measurableSet_Ioi heq3,
        integral_Ioi_of_hasDerivAt_of_tendsto' (fun u _ ↦ hsand_deriv L_neg R_pos u) hi3 htend_top,
        zero_sub]
    rw [hv1, hv2, hv3]
    have hrearr : sand L_pos R_neg t + (sand L_neg R_neg s - sand L_neg R_neg t) +
        -sand L_neg R_pos s =
        (sand L_pos R_neg t - sand L_neg R_neg t) + (sand L_neg R_neg s - sand L_neg R_pos s) := by
      abel
    rw [hrearr, hjump_t R_neg, hjump_s L_neg, hR_neg_eq t hts, hL_neg_eq s hts, sub_eq_add_neg]

/-- Resolvent perturbation identity: for any two systems `A, A'` with exponential dichotomies
whose difference `A' - A` is bounded on `ℝ`,
`G_{A'}(t, s) - G_A(t, s) = ∫ τ, G_{A'}(t, τ) ∘ (A'(τ) - A(τ)) ∘ G_A(τ, s)`. -/
theorem greenKernel_perturbation_eq {A A' : ℝ → E →L[ℝ] E} {α K α' K' : ℝ}
    {P P' : E →L[ℝ] E} (hd : HasExpDichotomy A α K P) (hd' : HasExpDichotomy A' α' K' P')
    (hdiff_bdd : ∃ M : ℝ, ∀ τ : ℝ, ‖A' τ - A τ‖ ≤ M) (t s : ℝ) :
    greenKernel A' P' t s - greenKernel A P t s =
      ∫ τ : ℝ, (greenKernel A' P' t τ).comp ((A' τ - A τ).comp (greenKernel A P τ s)) := by
  obtain ⟨M, hM⟩ := hdiff_bdd
  have hswap := greenKernel_perturbation_left_eq hd' hd
    ⟨M, fun τ ↦ by rw [norm_sub_rev]; exact hM τ⟩ t s
  have hneg : (fun τ : ℝ ↦
      (greenKernel A' P' t τ).comp ((A τ - A' τ).comp (greenKernel A P τ s))) =
      fun τ : ℝ ↦ -((greenKernel A' P' t τ).comp ((A' τ - A τ).comp (greenKernel A P τ s))) := by
    ext τ v
    simp only [ContinuousLinearMap.comp_apply, sub_apply, neg_apply, ← map_neg, neg_sub]
  rw [hneg, integral_neg] at hswap
  calc greenKernel A' P' t s - greenKernel A P t s
      = -(greenKernel A P t s - greenKernel A' P' t s) := by abel
    _ = - -(∫ τ : ℝ, (greenKernel A' P' t τ).comp ((A' τ - A τ).comp (greenKernel A P τ s))) := by
        rw [hswap]
    _ = ∫ τ : ℝ, (greenKernel A' P' t τ).comp ((A' τ - A τ).comp (greenKernel A P τ s)) :=
        neg_neg _

end GreenTheory

end Papers.arxiv_2509_11069
