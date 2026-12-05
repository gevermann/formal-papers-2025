module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ignacio Huerta, Pablo Monzón,
   "Detectability via observability in a nonuniform framework: dual relationship with
   controllability and stabilizability", arXiv:2508.09918v1, https://arxiv.org/abs/2508.09918.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_09918.NonuniformObservability
public import Papers.arxiv_2508_09918.RiccatiBasic

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Nonuniform Exponential Stability, Detectability, and Auxiliary Stabilization Bounds

Stability and detectability definitions (Definitions 9–13, Remark 9), adjoint and dual stability
duality (Theorem 8, repaired under strong NUES `δ < β`), state-energy Gramian bounds under NUBG
and the nonuniform Kalman property (Lemma 2 and shifted variants), Lyapunov differential-inequality
stability (Proposition 3 in Carathéodory AC and `C¹` forms), and shifted NUCC invariance (Lemma 3)
for `arXiv:2508.09918v1`.

## Main declarations

- **Stability and detectability (Definitions 9–13)**: `IsUES`, `IsUED`, `IsNUESForwardWith`,
  `IsNUESForward`, `IsStrongNUESForward`, `IsNUESBackwardWith`, `IsNUESBackward`,
  `IsStrongNUESBackward`, `IsNUED`, `IsStrongNUED`.
- **Adjoint and dual stability (Theorem 8)**: `theorem_8_forward_to_adjoint_backward`,
  `theorem_8_strong_forward_imp_adjoint_backward`, `theorem_8_adjoint_backward_to_forward`,
  `theorem_8_adjoint_strong_backward_imp_forward`, `theorem_8_forward_to_dual_forward`,
  `theorem_8_strong_forward_imp_dual_forward`, `theorem_8_dual_forward_to_forward`,
  `theorem_8_dual_strong_forward_imp_forward`,
  `theorem_8_dual_very_strong_forward_imp_strong_forward`.
- **Auxiliary stabilization results (Section 6.1)**: `lemma_2_state_energy_bounds`,
  `lemma_2_shifted_state_energy_bounds`, `lemma_2_shifted_state_energy_bounds_of_kalman`,
  `proposition_3_lyapunov_nues_ac`, `proposition_3_lyapunov_nues`,
  `shifted_ctrlGramian_bounds`, `lemma_3_shifted_nucc`.

## Source correspondence

Corresponds to Section 5 and the first part of Section 6.1 of Huerta & Monzón
(`arXiv:2508.09918v1`):
- Definitions 9–13, Remark 9, Remark 10: `IsUES`, `IsUED`, `IsNUESForward`,
  `IsNUESBackward`, `IsNUED`.
- Theorem 8: `theorem_8_*`.
- Lemma 2 (`\label{evolutionoperatorresult}`, Eq. (6.3) `\label{integralPhi}`), Proposition 3
  (`\label{T3}`, Eqs. (6.4)–(6.5)), Lemma 3 (`\label{L1}`, Eq. (6.6) `\label{LTV-l}`):
  `lemma_2_state_energy_bounds`, `lemma_2_shifted_state_energy_bounds`,
  `lemma_2_shifted_state_energy_bounds_of_kalman`, `proposition_3_lyapunov_nues_ac`,
  `proposition_3_lyapunov_nues`, `shifted_ctrlGramian_bounds`, `lemma_3_shifted_nucc`.

## Formalization Notes

- **Erratum 3 (Theorem 8, `arXiv:2508.09918v1`)**: Theorem 8 omits `\delta < \beta` and reverses
  the triangle inequality; repaired under strong NUES (`\delta < \beta`, rate `\beta - \delta`).
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator NNReal Topology

/-! ### 1. Stability and Detectability Definitions (Section 5, Definitions 9–13) -/

section StabilityDefinitions

variable {ι μ : Type*} [Fintype ι] [Fintype μ] [DecidableEq ι] [DecidableEq μ]

/-- Uniform exponential stability (UES, Definition 9 `\label{ALS}`). -/
def IsUES (V : ℝ → Matrix ι ι ℝ) : Prop :=
  ∃ β > 0, ∃ M ≥ 1, ∀ s t : ℝ, s ≤ t →
    ‖transitionMatrix V t s‖ ≤ M * Real.exp (-β * (t - s))

/-- Definitional unfolding of `IsUES`. -/
theorem isUES_def (V : ℝ → Matrix ι ι ℝ) :
    IsUES V ↔ ∃ β > 0, ∃ M ≥ 1, ∀ s t : ℝ, s ≤ t →
      ‖transitionMatrix V t s‖ ≤ M * Real.exp (-β * (t - s)) := Iff.rfl

/-- Equivalence characterization of `IsUES`. -/
alias isUES_iff := isUES_def

/-- Uniform exponential detectability (UED, Definition 10 `\label{DetExpNU}`). -/
def IsUED (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) : Prop :=
  ∃ L : ℝ → Matrix ι μ ℝ, IsLocallyBoundedMeasurable L ∧
    (∃ K : ℝ, ∀ t : ℝ, ‖L t‖ ≤ K) ∧ IsUES (fun t ↦ A t - L t * C t)

/-- Definitional unfolding of `IsUED`. -/
theorem isUED_def (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) :
    IsUED A C ↔ ∃ L : ℝ → Matrix ι μ ℝ, IsLocallyBoundedMeasurable L ∧
      (∃ K : ℝ, ∀ t : ℝ, ‖L t‖ ≤ K) ∧ IsUES (fun t ↦ A t - L t * C t) := Iff.rfl

/-- Equivalence characterization of `IsUED`. -/
alias isUED_iff := isUED_def

/-- Quantitative NUES forward (Definition 11 `\label{NUESInfinito}`) with constants `(M, β, δ)`. -/
def IsNUESForwardWith (V : ℝ → Matrix ι ι ℝ) (M β δ : ℝ) : Prop :=
  1 ≤ M ∧ 0 < β ∧ 0 ≤ δ ∧ ∀ s t : ℝ, s ≤ t →
    ‖transitionMatrix V t s‖ ≤ M * Real.exp (δ * |s|) * Real.exp (-β * (t - s))

/-- Definitional unfolding of `IsNUESForwardWith`. -/
theorem isNUESForwardWith_def (V : ℝ → Matrix ι ι ℝ) (M β δ : ℝ) :
    IsNUESForwardWith V M β δ ↔ 1 ≤ M ∧ 0 < β ∧ 0 ≤ δ ∧ ∀ s t : ℝ, s ≤ t →
      ‖transitionMatrix V t s‖ ≤ M * Real.exp (δ * |s|) * Real.exp (-β * (t - s)) := Iff.rfl

/-- Equivalence characterization of `IsNUESForwardWith`. -/
alias isNUESForwardWith_iff := isNUESForwardWith_def

/-- Nonuniform exponential stability forward (Definition 11 `\label{NUESInfinito}`). -/
def IsNUESForward (V : ℝ → Matrix ι ι ℝ) : Prop :=
  ∃ M β δ : ℝ, IsNUESForwardWith V M β δ

/-- Definitional unfolding of `IsNUESForward`. -/
theorem isNUESForward_def (V : ℝ → Matrix ι ι ℝ) :
    IsNUESForward V ↔ ∃ M β δ : ℝ, IsNUESForwardWith V M β δ := Iff.rfl

/-- Equivalence characterization of `IsNUESForward`. -/
alias isNUESForward_iff := isNUESForward_def

/-- Strong NUES forward (`δ < β`, Remark 9 / `[HMR]` Def. 15(ii)). -/
def IsStrongNUESForward (V : ℝ → Matrix ι ι ℝ) : Prop :=
  ∃ M β δ : ℝ, IsNUESForwardWith V M β δ ∧ δ < β

/-- Definitional unfolding of `IsStrongNUESForward`. -/
theorem isStrongNUESForward_def (V : ℝ → Matrix ι ι ℝ) :
    IsStrongNUESForward V ↔ ∃ M β δ : ℝ, IsNUESForwardWith V M β δ ∧ δ < β := Iff.rfl

/-- Equivalence characterization of `IsStrongNUESForward`. -/
alias isStrongNUESForward_iff := isStrongNUESForward_def

/-- Quantitative NUES backward (Definition 12 `\label{NUESMenosInfinito}`). -/
def IsNUESBackwardWith (V : ℝ → Matrix ι ι ℝ) (M β δ : ℝ) : Prop :=
  1 ≤ M ∧ 0 < β ∧ 0 < δ ∧ ∀ s t : ℝ, t ≤ s →
    ‖transitionMatrix V t s‖ ≤ M * Real.exp (δ * |s|) * Real.exp (β * (t - s))

/-- Definitional unfolding of `IsNUESBackwardWith`. -/
theorem isNUESBackwardWith_def (V : ℝ → Matrix ι ι ℝ) (M β δ : ℝ) :
    IsNUESBackwardWith V M β δ ↔ 1 ≤ M ∧ 0 < β ∧ 0 < δ ∧ ∀ s t : ℝ, t ≤ s →
      ‖transitionMatrix V t s‖ ≤ M * Real.exp (δ * |s|) * Real.exp (β * (t - s)) := Iff.rfl

/-- Equivalence characterization of `IsNUESBackwardWith`. -/
alias isNUESBackwardWith_iff := isNUESBackwardWith_def

/-- Nonuniform exponential stability backward (Definition 12 `\label{NUESMenosInfinito}`). -/
def IsNUESBackward (V : ℝ → Matrix ι ι ℝ) : Prop :=
  ∃ M β δ : ℝ, IsNUESBackwardWith V M β δ

/-- Definitional unfolding of `IsNUESBackward`. -/
theorem isNUESBackward_def (V : ℝ → Matrix ι ι ℝ) :
    IsNUESBackward V ↔ ∃ M β δ : ℝ, IsNUESBackwardWith V M β δ := Iff.rfl

/-- Equivalence characterization of `IsNUESBackward`. -/
alias isNUESBackward_iff := isNUESBackward_def

/-- Strong NUES backward (`δ < β`). -/
def IsStrongNUESBackward (V : ℝ → Matrix ι ι ℝ) : Prop :=
  ∃ M β δ : ℝ, IsNUESBackwardWith V M β δ ∧ δ < β

/-- Definitional unfolding of `IsStrongNUESBackward`. -/
theorem isStrongNUESBackward_def (V : ℝ → Matrix ι ι ℝ) :
    IsStrongNUESBackward V ↔ ∃ M β δ : ℝ, IsNUESBackwardWith V M β δ ∧ δ < β := Iff.rfl

/-- Equivalence characterization of `IsStrongNUESBackward`. -/
alias isStrongNUESBackward_iff := isStrongNUESBackward_def

/-- Nonuniform exponential detectability (NUED, Definition 13). -/
def IsNUED (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) : Prop :=
  ∃ L : ℝ → Matrix ι μ ℝ, IsLocallyBoundedMeasurable L ∧
    IsNUESForward (fun t ↦ A t - L t * C t)

/-- Definitional unfolding of `IsNUED`. -/
theorem isNUED_def (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) :
    IsNUED A C ↔ ∃ L : ℝ → Matrix ι μ ℝ, IsLocallyBoundedMeasurable L ∧
      IsNUESForward (fun t ↦ A t - L t * C t) := Iff.rfl

/-- Equivalence characterization of `IsNUED`. -/
alias isNUED_iff := isNUED_def

/-- Strong nonuniform exponential detectability (`δ < β` for `A - L C`). -/
def IsStrongNUED (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) : Prop :=
  ∃ L : ℝ → Matrix ι μ ℝ, IsLocallyBoundedMeasurable L ∧
    IsStrongNUESForward (fun t ↦ A t - L t * C t)

/-- Definitional unfolding of `IsStrongNUED`. -/
theorem isStrongNUED_def (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) :
    IsStrongNUED A C ↔ ∃ L : ℝ → Matrix ι μ ℝ, IsLocallyBoundedMeasurable L ∧
      IsStrongNUESForward (fun t ↦ A t - L t * C t) := Iff.rfl

/-- Equivalence characterization of `IsStrongNUED`. -/
alias isStrongNUED_iff := isStrongNUED_def

/-- UES implies strong NUES forward (with `δ = 0 < β`). -/
theorem IsUES.isStrongNUESForward {V : ℝ → Matrix ι ι ℝ} (h : IsUES V) :
    IsStrongNUESForward V := by
  obtain ⟨β, hβ, M, hM, hbd⟩ := h
  exact ⟨M, β, 0, ⟨hM, hβ, le_rfl, fun s t hst ↦ by simpa using hbd s t hst⟩, hβ⟩

/-- Strong NUES forward implies NUES forward. -/
theorem IsStrongNUESForward.isNUESForward {V : ℝ → Matrix ι ι ℝ} (h : IsStrongNUESForward V) :
    IsNUESForward V := by
  obtain ⟨M, β, δ, hV, _⟩ := h; exact ⟨M, β, δ, hV⟩

/-- UES implies NUES forward. -/
theorem IsUES.isNUESForward {V : ℝ → Matrix ι ι ℝ} (h : IsUES V) : IsNUESForward V :=
  h.isStrongNUESForward.isNUESForward

/-- Strong NUES backward implies NUES backward. -/
theorem IsStrongNUESBackward.isNUESBackward {V : ℝ → Matrix ι ι ℝ} (h : IsStrongNUESBackward V) :
    IsNUESBackward V := by
  obtain ⟨M, β, δ, hV, _⟩ := h; exact ⟨M, β, δ, hV⟩

/-- Strong NUED implies NUED. -/
theorem IsStrongNUED.isNUED {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ} (h : IsStrongNUED A C) :
    IsNUED A C := by
  obtain ⟨L, hL, hst⟩ := h; exact ⟨L, hL, hst.isNUESForward⟩

/-- UED implies strong NUED. -/
theorem IsUED.isStrongNUED {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ} (h : IsUED A C) :
    IsStrongNUED A C := by
  obtain ⟨L, hL, _, hues⟩ := h; exact ⟨L, hL, hues.isStrongNUESForward⟩

/-- UED implies NUED. -/
theorem IsUED.isNUED {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ} (h : IsUED A C) :
    IsNUED A C := h.isStrongNUED.isNUED

end StabilityDefinitions

/-! ### 2. Adjoint and Dual Stability Relations (Section 5, Theorem 8 — Erratum 3 Repaired) -/

section Theorem8

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma abs_le_abs_add_sub {a b : ℝ} (hab : a ≤ b) : |b| ≤ |a| + (b - a) := by
  have h := abs_sub_abs_le_abs_sub b a
  rw [abs_of_nonneg (sub_nonneg.mpr hab)] at h; linarith

/-- Quantitative Theorem 8 (`i ⟹ ii`): if `V` satisfies `IsNUESForwardWith V M β δ` with `δ < β`,
then `adjointA V` satisfies `IsNUESBackwardWith (adjointA V) M (β - δ) (max δ (β / 2))`. -/
theorem theorem_8_forward_to_adjoint_backward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) {M β δ : ℝ}
    (hfwd : IsNUESForwardWith V M β δ) (hδ_lt : δ < β) :
    IsNUESBackwardWith (adjointA V) M (β - δ) (max δ (β / 2)) := by
  obtain ⟨hM, hβ, hδ, hbd⟩ := hfwd
  refine ⟨hM, sub_pos.mpr hδ_lt, lt_of_lt_of_le (half_pos hβ) (le_max_right _ _), fun s t hts ↦ ?_⟩
  rw [norm_transitionMatrix_adjoint hV t s]
  have htri : |t| ≤ |s| + (s - t) := by
    simpa only [abs_neg, neg_sub_neg] using abs_le_abs_add_sub (neg_le_neg hts)
  have hexp : Real.exp (δ * |t|) * Real.exp (-β * (s - t)) ≤
      Real.exp (max δ (β / 2) * |s|) * Real.exp ((β - δ) * (t - s)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    have h1 : δ * |s| ≤ max δ (β / 2) * |s| :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg s)
    exact Real.exp_le_exp.mpr (by nlinarith)
  exact ((by simpa only [mul_assoc] using hbd t s hts :
    ‖transitionMatrix V s t‖ ≤ M * (Real.exp (δ * |t|) * Real.exp (-β * (s - t)))).trans
    (mul_le_mul_of_nonneg_left hexp (by linarith))).trans_eq (by ring)

/-- Theorem 8 (`i ⟹ ii`, Erratum 3 repaired). -/
theorem theorem_8_strong_forward_imp_adjoint_backward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) (hfwd : IsStrongNUESForward V) :
    IsNUESBackward (adjointA V) := by
  obtain ⟨M, β, δ, hV_with, hδ_lt⟩ := hfwd
  exact ⟨M, β - δ, max δ (β / 2), theorem_8_forward_to_adjoint_backward hV hV_with hδ_lt⟩

/-- Quantitative Theorem 8 (`ii ⟹ i`). -/
theorem theorem_8_adjoint_backward_to_forward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) {M β δ : ℝ}
    (hbwd : IsNUESBackwardWith (adjointA V) M β δ) (hδ_lt : δ < β) :
    IsNUESForwardWith V M (β - δ) δ := by
  obtain ⟨hM, _, hδ, hbd⟩ := hbwd
  refine ⟨hM, sub_pos.mpr hδ_lt, hδ.le, fun s t hst ↦ ?_⟩
  have h1 := hbd t s hst
  rw [norm_transitionMatrix_adjoint hV s t] at h1
  have htri : |t| ≤ |s| + (t - s) := abs_le_abs_add_sub hst
  have hexp : Real.exp (δ * |t|) * Real.exp (β * (s - t)) ≤
      Real.exp (δ * |s|) * Real.exp (-(β - δ) * (t - s)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [hδ.le])
  exact ((by simpa only [mul_assoc] using h1 :
    ‖transitionMatrix V t s‖ ≤ M * (Real.exp (δ * |t|) * Real.exp (β * (s - t)))).trans
    (mul_le_mul_of_nonneg_left hexp (by linarith))).trans_eq (by ring)

/-- Theorem 8 (`ii ⟹ i`, Erratum 3 repaired). -/
theorem theorem_8_adjoint_strong_backward_imp_forward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) (hbwd : IsStrongNUESBackward (adjointA V)) :
    IsNUESForward V := by
  obtain ⟨M, β, δ, hb, hδ_lt⟩ := hbwd
  exact ⟨M, β - δ, δ, theorem_8_adjoint_backward_to_forward hV hb hδ_lt⟩

/-- Quantitative Theorem 8 (`i ⟹ iii`). -/
theorem theorem_8_forward_to_dual_forward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) {M β δ : ℝ}
    (hfwd : IsNUESForwardWith V M β δ) (hδ_lt : δ < β) :
    IsNUESForwardWith (dualA V) M (β - δ) δ := by
  obtain ⟨hM, _, hδ, hbd⟩ := hfwd
  refine ⟨hM, sub_pos.mpr hδ_lt, hδ, fun s t hst ↦ ?_⟩
  rw [norm_transitionMatrix_dual hV t s]
  have h1 := hbd (-t) (-s) (neg_le_neg hst)
  rw [abs_neg, show -s - -t = t - s by ring] at h1
  have htri : |t| ≤ |s| + (t - s) := abs_le_abs_add_sub hst
  have hexp : Real.exp (δ * |t|) * Real.exp (-β * (t - s)) ≤
      Real.exp (δ * |s|) * Real.exp (-(β - δ) * (t - s)) := by
    rw [← Real.exp_add, ← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact ((by simpa only [mul_assoc] using h1 :
    ‖transitionMatrix V (-s) (-t)‖ ≤ M * (Real.exp (δ * |t|) * Real.exp (-β * (t - s)))).trans
    (mul_le_mul_of_nonneg_left hexp (by linarith))).trans_eq (by ring)

/-- Theorem 8 (`i ⟹ iii`, Erratum 3 repaired). -/
theorem theorem_8_strong_forward_imp_dual_forward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) (hfwd : IsStrongNUESForward V) :
    IsNUESForward (dualA V) := by
  obtain ⟨M, β, δ, hV_with, hδ_lt⟩ := hfwd
  exact ⟨M, β - δ, δ, theorem_8_forward_to_dual_forward hV hV_with hδ_lt⟩

/-- Quantitative Theorem 8 (`iii ⟹ i`). -/
theorem theorem_8_dual_forward_to_forward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) {M β δ : ℝ}
    (hdual : IsNUESForwardWith (dualA V) M β δ) (hδ_lt : δ < β) :
    IsNUESForwardWith V M (β - δ) δ := by
  have h := theorem_8_forward_to_dual_forward (isLocallyBoundedMeasurable_dualA hV) hdual hδ_lt
  rwa [show dualA (dualA V) = V from funext (dualA_dualA V)] at h

/-- Theorem 8 (`iii ⟹ i`, Erratum 3 repaired). -/
theorem theorem_8_dual_strong_forward_imp_forward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) (hdual : IsStrongNUESForward (dualA V)) :
    IsNUESForward V := by
  obtain ⟨M, β, δ, hd, hδ_lt⟩ := hdual
  exact ⟨M, β - δ, δ, theorem_8_dual_forward_to_forward hV hd hδ_lt⟩

/-- Strengthened Theorem 8 (`iii ⟹ i` with `2 δ < β`): preserves strong NUES forward. -/
theorem theorem_8_dual_very_strong_forward_imp_strong_forward {V : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) {M β δ : ℝ}
    (hdual : IsNUESForwardWith (dualA V) M β δ) (h2δ : 2 * δ < β) :
    IsStrongNUESForward V := by
  have hδ_lt : δ < β := by linarith [hdual.2.2.1]
  exact ⟨M, β - δ, δ, theorem_8_dual_forward_to_forward hV hdual hδ_lt, by linarith⟩

end Theorem8

/-! ### 3. Auxiliary Stabilization Results (Section 6.1: Lemma 2, Proposition 3, Lemma 3) -/

section AuxiliaryResults

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

private lemma intervalIntegral_mul_exp_sub (r c t σ : ℝ) (hr : r ≠ 0) :
    (∫ s in t..(t + σ), c * Real.exp (r * (s - t))) = c * ((Real.exp (r * σ) - 1) / r) := by
  let F : ℝ → ℝ := fun s ↦ c * (Real.exp (r * (s - t)) / r)
  have hF : ∀ s : ℝ, HasDerivAt F (c * Real.exp (r * (s - t))) s := fun s ↦ by
    have hlin : HasDerivAt (fun u ↦ r * (u - t)) r s := by
      simpa using ((hasDerivAt_id s).sub_const t).const_mul r
    refine ((((Real.hasDerivAt_exp _).comp s hlin).div_const r).const_mul c).congr_deriv ?_
    field_simp [hr]
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hF s)
    ((by fun_prop : Continuous fun s ↦ c * Real.exp (r * (s - t))).intervalIntegrable t (t + σ))
  rw [hint]; dsimp only [F]
  rw [show t + σ - t = σ by ring, sub_self, mul_zero, Real.exp_zero]; ring

/-- Lemma 2 (`\label{evolutionoperatorresult}`, Eq. (6.3) `\label{integralPhi}`): under NUBG `(H1)`
with constants `(K₀, a, η)`, the state-energy Gramian satisfies explicit two-sided exponential
bounds. -/
theorem lemma_2_state_energy_bounds {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) {K₀ a η : ℝ}
    (hK₀ : 0 < K₀) (ha : 0 < a) (hη : 0 < η)
    (hbd : ∀ t τ : ℝ, ‖transitionMatrix A t τ‖ ≤
      K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|)) :
    let ζ₁ : ℝ → ℝ := fun σ ↦
      (1 - Real.exp (-2 * (a + η) * σ)) / (K₀ ^ 2 * (2 * (a + η)))
    let ζ₂ : ℝ → ℝ := fun σ ↦ K₀ ^ 2 / (2 * a) * (Real.exp (2 * a * σ) - 1)
    ∀ σ > 0, ∀ t : ℝ,
      0 < ζ₁ σ ∧ 0 < ζ₂ σ ∧
        (ζ₁ σ * Real.exp (-2 * η * |t|)) • (1 : Matrix ι ι ℝ) ≤
          stateEnergyGramian A 0 t (t + σ) ∧
        stateEnergyGramian A 0 t (t + σ) ≤
          (ζ₂ σ * Real.exp (2 * η * |t|)) • (1 : Matrix ι ι ℝ) := by
  intro ζ₁ ζ₂ σ hσ t
  have haη : 0 < a + η := add_pos ha hη
  have hζ₁ : 0 < ζ₁ σ := div_pos
    (by linarith [Real.exp_lt_one_iff.mpr (show -2 * (a + η) * σ < 0 by nlinarith)]) (by positivity)
  have hζ₂ : 0 < ζ₂ σ := mul_pos (div_pos (sq_pos_of_pos hK₀) (by positivity))
    (by linarith [Real.one_lt_exp_iff.mpr (show 0 < 2 * a * σ by positivity)])
  have hY_herm : (stateEnergyGramian A 0 t (t + σ)).IsHermitian :=
    (posSemidef_stateEnergyGramian hA 0 (show t ≤ t + σ by linarith)).isHermitian
  have h0A : (fun r ↦ A r + (0 : ℝ) • (1 : Matrix ι ι ℝ)) = A := funext fun r ↦ by simp
  have hg_cont : ∀ x : EuclideanSpace ℝ ι, Continuous fun s : ℝ ↦
      ‖(EuclideanSpace.equiv ι ℝ).symm
        (transitionMatrix (fun r ↦ A r + (0 : ℝ) • 1) s t *ᵥ x.ofLp)‖ ^ 2 := fun x ↦
    (((mulVecBilin (ι := ι) (κ := ι)).continuous.comp
      ((continuous_transitionMatrix_left
        (hA.add (isLocallyBoundedMeasurable_const _)) t).prodMk continuous_const)).norm.pow 2)
  refine ⟨hζ₁, hζ₂, (smul_one_le_iff_inner hY_herm _).mpr fun x ↦ ?_,
    (le_smul_one_iff_inner hY_herm _).mpr fun x ↦ ?_⟩
  · rw [inner_toEuclideanLin_stateEnergyGramian hA 0 t (t + σ) x]
    let c₀ : ℝ := Real.exp (-2 * η * |t|) * ‖x‖ ^ 2 / K₀ ^ 2
    have hfg : ∀ s ∈ Icc t (t + σ), c₀ * Real.exp (-2 * (a + η) * (s - t)) ≤
        ‖(EuclideanSpace.equiv ι ℝ).symm
          (transitionMatrix (fun r ↦ A r + (0 : ℝ) • 1) s t *ᵥ x.ofLp)‖ ^ 2 := by
      intro s hs
      rw [h0A]
      set y : EuclideanSpace ℝ ι :=
        (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix A s t *ᵥ x.ofLp)
      have hx_eq : x = (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix A t s *ᵥ y.ofLp) := by
        apply WithLp.ofLp_injective 2
        change x.ofLp = transitionMatrix A t s *ᵥ (transitionMatrix A s t *ᵥ x.ofLp)
        rw [Matrix.mulVec_mulVec, transitionMatrix_mul_symm hA t s, Matrix.one_mulVec]
      have htri : |s| ≤ |t| + (s - t) := abs_le_abs_add_sub hs.1
      have hexp_le : K₀ * Real.exp (η * |s|) * Real.exp (a * |t - s|) ≤
          K₀ * Real.exp (η * |t|) * Real.exp ((a + η) * (s - t)) := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1), mul_assoc, mul_assoc,
          ← Real.exp_add, ← Real.exp_add]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hK₀.le
      have hx_le : ‖x‖ ≤ (K₀ * Real.exp (η * |t|) * Real.exp ((a + η) * (s - t))) * ‖y‖ := by
        calc ‖x‖ ≤ ‖transitionMatrix A t s‖ * ‖y‖ := by
              rw [hx_eq]; exact Matrix.l2_opNorm_mulVec _ y
          _ ≤ (K₀ * Real.exp (η * |t|) * Real.exp ((a + η) * (s - t))) * ‖y‖ :=
              mul_le_mul_of_nonneg_right ((hbd t s).trans hexp_le) (norm_nonneg y)
      have hsq : ‖x‖ ^ 2 ≤
          (K₀ ^ 2 * Real.exp (2 * η * |t|) * Real.exp (2 * (a + η) * (s - t))) * ‖y‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg x) hx_le 2).trans_eq (by
          rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf)
      dsimp only [c₀]
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hK₀)]
      have he1 : Real.exp (-2 * η * |t|) * Real.exp (2 * η * |t|) = 1 := by
        rw [← Real.exp_add, show -2 * η * |t| + 2 * η * |t| = 0 by ring, Real.exp_zero]
      have he2 : Real.exp (-2 * (a + η) * (s - t)) * Real.exp (2 * (a + η) * (s - t)) = 1 := by
        rw [← Real.exp_add,
          show -2 * (a + η) * (s - t) + 2 * (a + η) * (s - t) = 0 by ring, Real.exp_zero]
      calc Real.exp (-2 * η * |t|) * ‖x‖ ^ 2 * Real.exp (-2 * (a + η) * (s - t))
          ≤ Real.exp (-2 * η * |t|) *
              ((K₀ ^ 2 * Real.exp (2 * η * |t|) * Real.exp (2 * (a + η) * (s - t))) * ‖y‖ ^ 2) *
              Real.exp (-2 * (a + η) * (s - t)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le) (Real.exp_pos _).le
        _ = K₀ ^ 2 * (Real.exp (-2 * η * |t|) * Real.exp (2 * η * |t|)) *
              (Real.exp (-2 * (a + η) * (s - t)) * Real.exp (2 * (a + η) * (s - t))) * ‖y‖ ^ 2 := by
            ring
        _ = ‖y‖ ^ 2 * K₀ ^ 2 := by rw [he1, he2]; ring
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) (show t ≤ t + σ by linarith)
      ((by fun_prop : Continuous fun s ↦ c₀ * Real.exp (-2 * (a + η) * (s - t))).intervalIntegrable
        t (t + σ))
      ((hg_cont x).intervalIntegrable t (t + σ)) hfg
    rw [intervalIntegral_mul_exp_sub (-2 * (a + η)) c₀ t σ (by positivity)] at hint_le
    have heval : c₀ * ((Real.exp (-2 * (a + η) * σ) - 1) / (-2 * (a + η))) =
        ζ₁ σ * Real.exp (-2 * η * |t|) * ‖x‖ ^ 2 := by
      dsimp only [c₀, ζ₁]
      have hne1 : 2 * (a + η) ≠ 0 := by positivity
      have hne2 : K₀ ^ 2 ≠ 0 := (sq_pos_of_pos hK₀).ne'
      field_simp [hne1, hne2]; ring
    linarith
  · rw [inner_toEuclideanLin_stateEnergyGramian hA 0 t (t + σ) x]
    let c₁ : ℝ := K₀ ^ 2 * Real.exp (2 * η * |t|) * ‖x‖ ^ 2
    have hgh : ∀ s ∈ Icc t (t + σ),
        ‖(EuclideanSpace.equiv ι ℝ).symm
          (transitionMatrix (fun r ↦ A r + (0 : ℝ) • 1) s t *ᵥ x.ofLp)‖ ^ 2 ≤
          c₁ * Real.exp (2 * a * (s - t)) := by
      intro s hs
      rw [h0A]
      have hnorm : ‖(EuclideanSpace.equiv ι ℝ).symm (transitionMatrix A s t *ᵥ x.ofLp)‖ ≤
          (K₀ * Real.exp (η * |t|) * Real.exp (a * (s - t))) * ‖x‖ :=
        (Matrix.l2_opNorm_mulVec _ x).trans
          ((mul_le_mul_of_nonneg_right (hbd s t) (norm_nonneg x)).trans_eq (by
            rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]))
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by
        dsimp only [c₁]
        rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf)
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) (show t ≤ t + σ by linarith)
      ((hg_cont x).intervalIntegrable t (t + σ))
      ((by fun_prop : Continuous fun s ↦ c₁ * Real.exp (2 * a * (s - t))).intervalIntegrable
        t (t + σ)) hgh
    rw [intervalIntegral_mul_exp_sub (2 * a) c₁ t σ (by positivity)] at hint_le
    have heval : c₁ * ((Real.exp (2 * a * σ) - 1) / (2 * a)) =
        ζ₂ σ * Real.exp (2 * η * |t|) * ‖x‖ ^ 2 := by
      dsimp only [c₁, ζ₂]; ring
    linarith

/-- Shifted state-energy Gramian bounds (`Y_ℓ(t, t + σ)`) under NUBG `(H1)` for any `ℓ ≥ 0`. -/
theorem lemma_2_shifted_state_energy_bounds {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) {K₀ a η ℓ : ℝ}
    (hK₀ : 0 < K₀) (ha : 0 < a) (hη : 0 < η) (hℓ : 0 ≤ ℓ)
    (hbd : ∀ t τ : ℝ, ‖transitionMatrix A t τ‖ ≤
      K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|)) :
    let ζ₁ : ℝ → ℝ := fun σ ↦
      (1 - Real.exp (-2 * (a + ℓ + η) * σ)) / (K₀ ^ 2 * (2 * (a + ℓ + η)))
    let ζ₂ : ℝ → ℝ := fun σ ↦
      K₀ ^ 2 / (2 * (a + ℓ)) * (Real.exp (2 * (a + ℓ) * σ) - 1)
    ∀ σ > 0, ∀ t : ℝ,
      0 < ζ₁ σ ∧ 0 < ζ₂ σ ∧
        (ζ₁ σ * Real.exp (-2 * η * |t|)) • (1 : Matrix ι ι ℝ) ≤
          stateEnergyGramian A ℓ t (t + σ) ∧
        stateEnergyGramian A ℓ t (t + σ) ≤
          (ζ₂ σ * Real.exp (2 * η * |t|)) • (1 : Matrix ι ι ℝ) := by
  have hAℓ : IsLocallyBoundedMeasurable (fun r ↦ A r + ℓ • (1 : Matrix ι ι ℝ)) :=
    hA.add (isLocallyBoundedMeasurable_const _)
  have hbdℓ : ∀ t τ : ℝ, ‖transitionMatrix (fun r ↦ A r + ℓ • 1) t τ‖ ≤
      K₀ * Real.exp (η * |τ|) * Real.exp ((a + ℓ) * |t - τ|) := fun t τ ↦ by
    rw [transitionMatrix_add_smul_one hA ℓ t τ, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (ℓ * (t - τ)) * ‖transitionMatrix A t τ‖
        ≤ Real.exp (ℓ * |t - τ|) * (K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|)) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hℓ))
            (hbd t τ) (norm_nonneg _) (Real.exp_pos _).le
      _ = K₀ * Real.exp (η * |τ|) * Real.exp ((a + ℓ) * |t - τ|) := by
          rw [add_mul, Real.exp_add]; ring
  have h0 := lemma_2_state_energy_bounds hAℓ hK₀ (by linarith) hη hbdℓ
  have heq : ∀ t σ : ℝ,
      stateEnergyGramian (fun r ↦ A r + ℓ • 1) 0 t (t + σ) = stateEnergyGramian A ℓ t (t + σ) :=
    fun t σ ↦ by simp only [stateEnergyGramian_def, zero_smul, add_zero]
  intro ζ₁ ζ₂ σ hσ t
  simpa only [heq t σ] using h0 σ hσ t

/-- Shifted state-energy Gramian bounds (`Y_ℓ(t, t + σ)`) at fixed horizon `σ > 0` under only
the nonuniform Kalman property `HasNonuniformKalmanOn A univ` with exponent `ν > 0`. -/
theorem lemma_2_shifted_state_energy_bounds_of_kalman {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) {ν : ℝ} (hν : 0 < ν) {α : ℝ → ℝ}
    (hα_bdd : MapsBoundedToBounded α)
    (hbd : ∀ t τ : ℝ, ‖transitionMatrix A t τ‖ ≤ Real.exp (ν * |τ|) * α |t - τ|)
    {ℓ σ : ℝ} (hℓ : 0 ≤ ℓ) (hσ : 0 < σ) :
    ∃ ζ₁ > 0, ∃ ζ₂ > 0, ∀ t : ℝ,
      (ζ₁ * Real.exp (-2 * ν * |t|)) • (1 : Matrix ι ι ℝ) ≤ stateEnergyGramian A ℓ t (t + σ) ∧
        stateEnergyGramian A ℓ t (t + σ) ≤
          (ζ₂ * Real.exp (2 * ν * |t|)) • (1 : Matrix ι ι ℝ) := by
  obtain ⟨K₀, hK₀⟩ := (mapsBoundedToBounded_def α).mp hα_bdd σ hσ.le
  set K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hα_le : ∀ r ∈ Icc 0 σ, α r ≤ K := fun r hr ↦ (hK₀ ⟨r, hr, rfl⟩).trans (le_max_left _ _)
  let ζ₁ : ℝ := σ / (K ^ 2 * Real.exp (2 * ν * σ))
  let ζ₂ : ℝ := σ * K ^ 2 * Real.exp (2 * ℓ * σ)
  have hζ₁ : 0 < ζ₁ := div_pos hσ (by positivity)
  have hζ₂ : 0 < ζ₂ := by positivity
  refine ⟨ζ₁, hζ₁, ζ₂, hζ₂, fun t ↦ ?_⟩
  have hAℓ : IsLocallyBoundedMeasurable (fun r ↦ A r + ℓ • (1 : Matrix ι ι ℝ)) :=
    hA.add (isLocallyBoundedMeasurable_const _)
  have hY_herm : (stateEnergyGramian A ℓ t (t + σ)).IsHermitian :=
    (posSemidef_stateEnergyGramian hA ℓ (show t ≤ t + σ by linarith)).isHermitian
  have hg_cont : ∀ x : EuclideanSpace ℝ ι, Continuous fun s : ℝ ↦
      ‖(EuclideanSpace.equiv ι ℝ).symm
        (transitionMatrix (fun r ↦ A r + ℓ • 1) s t *ᵥ x.ofLp)‖ ^ 2 := fun x ↦
    ((mulVecBilin (ι := ι) (κ := ι)).continuous.comp
      ((continuous_transitionMatrix_left hAℓ t).prodMk continuous_const)).norm.pow 2
  refine ⟨(smul_one_le_iff_inner hY_herm _).mpr fun x ↦ ?_,
    (le_smul_one_iff_inner hY_herm _).mpr fun x ↦ ?_⟩
  · rw [inner_toEuclideanLin_stateEnergyGramian hA ℓ t (t + σ) x]
    let c₀ : ℝ := Real.exp (-2 * ν * |t|) * ‖x‖ ^ 2 / (K ^ 2 * Real.exp (2 * ν * σ))
    have hfg : ∀ s ∈ Icc t (t + σ), c₀ ≤
        ‖(EuclideanSpace.equiv ι ℝ).symm
          (transitionMatrix (fun r ↦ A r + ℓ • 1) s t *ᵥ x.ofLp)‖ ^ 2 := by
      intro s hs
      set y : EuclideanSpace ℝ ι :=
        (EuclideanSpace.equiv ι ℝ).symm (transitionMatrix (fun r ↦ A r + ℓ • 1) s t *ᵥ x.ofLp)
      have hx_eq : x = (EuclideanSpace.equiv ι ℝ).symm
          (transitionMatrix (fun r ↦ A r + ℓ • 1) t s *ᵥ y.ofLp) := by
        apply WithLp.ofLp_injective 2
        change x.ofLp = transitionMatrix (fun r ↦ A r + ℓ • 1) t s *ᵥ
          (transitionMatrix (fun r ↦ A r + ℓ • 1) s t *ᵥ x.ofLp)
        rw [Matrix.mulVec_mulVec, transitionMatrix_mul_symm hAℓ t s, Matrix.one_mulVec]
      have hst_abs : |t - s| ∈ Icc 0 σ := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
      have htri : |s| ≤ |t| + (s - t) := abs_le_abs_add_sub hs.1
      have hnorm_ts : ‖transitionMatrix (fun r ↦ A r + ℓ • 1) t s‖ ≤
          K * Real.exp (ν * σ) * Real.exp (ν * |t|) := by
        rw [transitionMatrix_add_smul_one hA ℓ t s, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        have hexp_ℓ : Real.exp (ℓ * (t - s)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hs.1])
        have hexp_ν : Real.exp (ν * |s|) ≤ Real.exp (ν * |t|) * Real.exp (ν * σ) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by nlinarith [hs.2])
        calc Real.exp (ℓ * (t - s)) * ‖transitionMatrix A t s‖
            ≤ 1 * (Real.exp (ν * |s|) * α |t - s|) :=
              mul_le_mul hexp_ℓ (hbd t s) (norm_nonneg _) zero_le_one
          _ ≤ (Real.exp (ν * |t|) * Real.exp (ν * σ)) * K := by
              rw [one_mul]
              exact mul_le_mul hexp_ν (hα_le _ hst_abs) (by
                have := hbd t s
                have : 0 ≤ Real.exp (ν * |s|) * α |t - s| := (norm_nonneg _).trans this
                exact nonneg_of_mul_nonneg_right this (Real.exp_pos _)) (by positivity)
          _ = K * Real.exp (ν * σ) * Real.exp (ν * |t|) := by ring
      have hx_le : ‖x‖ ≤ (K * Real.exp (ν * σ) * Real.exp (ν * |t|)) * ‖y‖ := by
        calc ‖x‖ ≤ ‖transitionMatrix (fun r ↦ A r + ℓ • 1) t s‖ * ‖y‖ := by
              rw [hx_eq]; exact Matrix.l2_opNorm_mulVec _ y
          _ ≤ (K * Real.exp (ν * σ) * Real.exp (ν * |t|)) * ‖y‖ :=
              mul_le_mul_of_nonneg_right hnorm_ts (norm_nonneg y)
      have hsq : ‖x‖ ^ 2 ≤
          (K ^ 2 * Real.exp (2 * ν * σ) * Real.exp (2 * ν * |t|)) * ‖y‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg x) hx_le 2).trans_eq (by
          simp only [mul_pow, ← Real.exp_nat_mul]; ring_nf)
      dsimp only [c₀]
      rw [div_le_iff₀ (by positivity)]
      have he : Real.exp (-2 * ν * |t|) * Real.exp (2 * ν * |t|) = 1 := by
        rw [← Real.exp_add, show -2 * ν * |t| + 2 * ν * |t| = 0 by ring, Real.exp_zero]
      calc Real.exp (-2 * ν * |t|) * ‖x‖ ^ 2
          ≤ Real.exp (-2 * ν * |t|) *
              ((K ^ 2 * Real.exp (2 * ν * σ) * Real.exp (2 * ν * |t|)) * ‖y‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
        _ = (K ^ 2 * Real.exp (2 * ν * σ)) *
              (Real.exp (-2 * ν * |t|) * Real.exp (2 * ν * |t|)) * ‖y‖ ^ 2 := by ring
        _ = ‖y‖ ^ 2 * (K ^ 2 * Real.exp (2 * ν * σ)) := by rw [he]; ring
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) (show t ≤ t + σ by linarith)
      intervalIntegrable_const ((hg_cont x).intervalIntegrable t (t + σ)) hfg
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint_le
    exact hint_le.trans_eq' (by dsimp only [c₀, ζ₁]; ring)
  · rw [inner_toEuclideanLin_stateEnergyGramian hA ℓ t (t + σ) x]
    let c₁ : ℝ := K ^ 2 * Real.exp (2 * ℓ * σ) * Real.exp (2 * ν * |t|) * ‖x‖ ^ 2
    have hgh : ∀ s ∈ Icc t (t + σ),
        ‖(EuclideanSpace.equiv ι ℝ).symm
          (transitionMatrix (fun r ↦ A r + ℓ • 1) s t *ᵥ x.ofLp)‖ ^ 2 ≤ c₁ := by
      intro s hs
      have hst_abs : |s - t| ∈ Icc 0 σ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
      have hnorm_st : ‖transitionMatrix (fun r ↦ A r + ℓ • 1) s t‖ ≤
          K * Real.exp (ℓ * σ) * Real.exp (ν * |t|) := by
        rw [transitionMatrix_add_smul_one hA ℓ s t, norm_smul, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _)]
        have hexp_ℓ : Real.exp (ℓ * (s - t)) ≤ Real.exp (ℓ * σ) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith [hs.2]) hℓ)
        calc Real.exp (ℓ * (s - t)) * ‖transitionMatrix A s t‖
            ≤ Real.exp (ℓ * σ) * (Real.exp (ν * |t|) * α |s - t|) :=
              mul_le_mul hexp_ℓ (hbd s t) (norm_nonneg _) (Real.exp_pos _).le
          _ ≤ Real.exp (ℓ * σ) * (Real.exp (ν * |t|) * K) := by
              gcongr; exact hα_le _ hst_abs
          _ = K * Real.exp (ℓ * σ) * Real.exp (ν * |t|) := by ring
      have hnorm : ‖(EuclideanSpace.equiv ι ℝ).symm
          (transitionMatrix (fun r ↦ A r + ℓ • 1) s t *ᵥ x.ofLp)‖ ≤
          (K * Real.exp (ℓ * σ) * Real.exp (ν * |t|)) * ‖x‖ :=
        (Matrix.l2_opNorm_mulVec _ x).trans (mul_le_mul_of_nonneg_right hnorm_st (norm_nonneg x))
      exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by
        dsimp only [c₁]
        rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]; ring_nf)
    have hint_le := intervalIntegral.integral_mono_on (μ := volume) (show t ≤ t + σ by linarith)
      ((hg_cont x).intervalIntegrable t (t + σ)) intervalIntegrable_const hgh
    rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at hint_le
    exact hint_le.trans_eq (by dsimp only [c₁, ζ₂]; ring)

private lemma absolutelyContinuousOnInterval_of_hasDerivAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {f f' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hdiff : ∀ t, HasDerivAt f (f' t) t) (hf' : Continuous f') :
    AbsolutelyContinuousOnInterval f a b := by
  have hint := (isLocallyBoundedMeasurable_of_continuous hf').integrableOn_Icc a b
  exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hint).mpr fun r _ ↦ eq_add_of_sub_eq' (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hdiff s) (hf'.intervalIntegrable a r)).symm).1

/-- Proposition 3 (`\label{T3}`, Carathéodory version): sufficient Lyapunov differential inequality
condition for NUES forward. -/
theorem proposition_3_lyapunov_nues_ac {V S : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) (hS_sym : ∀ t : ℝ, (S t)ᵀ = S t)
    (hS_ac : ∀ a b : ℝ, a ≤ b → AbsolutelyContinuousOnInterval S a b)
    {C₁ C₂ φ₁ φ₂ ℒ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂)
    (hS_bd : ∀ t : ℝ,
      (C₁ * Real.exp (-2 * φ₁ * |t|)) • (1 : Matrix ι ι ℝ) ≤ S t ∧
        S t ≤ (C₂ * Real.exp (2 * φ₂ * |t|)) • (1 : Matrix ι ι ℝ))
    (hℒ : 2 * φ₁ < ℒ)
    (hlyap : ∀ᵐ t : ℝ, ∃ S' : Matrix ι ι ℝ, HasDerivAt S S' t ∧
      S' + (V t)ᵀ * S t + S t * V t ≤ -((1 : Matrix ι ι ℝ) + ℒ • S t)) :
    IsNUESForwardWith V (max 1 (Real.sqrt (C₂ / C₁))) (ℒ / 2 - φ₁) (φ₁ + φ₂) := by
  set M : ℝ := max 1 (Real.sqrt (C₂ / C₁))
  refine ⟨le_max_left _ _, by linarith, add_nonneg hφ₁ hφ₂, fun s t hst ↦ ?_⟩
  have hS_herm : ∀ r : ℝ, (S r).IsHermitian := fun r ↦ by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hS_sym r
  rw [Matrix.l2_opNorm_def]
  have hbound_nn : 0 ≤ M * Real.exp ((φ₁ + φ₂) * |s|) * Real.exp (-(ℒ / 2 - φ₁) * (t - s)) := by
    have hM1 : 1 ≤ M := le_max_left _ _; positivity
  refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun x ↦ ?_
  let Rx : Matrix ι ι ℝ →L[ℝ] EuclideanSpace ℝ ι :=
    ({ toFun := fun P ↦ (EuclideanSpace.equiv ι ℝ).symm (P *ᵥ x.ofLp)
       map_add' := fun P Q ↦ by apply WithLp.ofLp_injective 2; exact Matrix.add_mulVec P Q x.ofLp
       map_smul' := fun c P ↦ by
         apply WithLp.ofLp_injective 2; exact Matrix.smul_mulVec c P x.ofLp } :
      Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι).toContinuousLinearMap
  let z : ℝ → EuclideanSpace ℝ ι := fun r ↦ Rx (transitionMatrix V r s)
  let L : Matrix ι ι ℝ →L[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :=
    ({ toFun := fun P ↦ Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) P
       map_add' := fun P Q ↦ map_add (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) P Q
       map_smul' := fun c P ↦ map_smul (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) c P } :
      Matrix ι ι ℝ →ₗ[ℝ] (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)).toContinuousLinearMap
  let h : ℝ → ℝ := fun r ↦ inner ℝ (z r) ((S r).toEuclideanLin (z r))
  let e : ℝ → ℝ := fun r ↦ Real.exp (ℒ * (r - s))
  let g : ℝ → ℝ := fun r ↦ e r * h r
  have hz_ac : AbsolutelyContinuousOnInterval z s t :=
    Rx.lipschitzWith.comp_absolutelyContinuousOnInterval
      (absolutelyContinuousOnInterval_transitionMatrix hV s s t)
  have hh_ac : AbsolutelyContinuousOnInterval h s t := by
    have hSz_ac : AbsolutelyContinuousOnInterval (fun r ↦ (L (S r)) (z r)) s t :=
      ((L.lipschitzWith.comp_absolutelyContinuousOnInterval (hS_ac s t hst)).prodMk
        hz_ac).comp_of_contDiffAt
        (φ := fun p : (EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) × EuclideanSpace ℝ ι ↦ p.1 p.2)
        fun _ _ ↦ isBoundedBilinearMap_apply.contDiff.contDiffAt.of_le le_top
    exact (hz_ac.prodMk hSz_ac).comp_of_contDiffAt
      (φ := fun q : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ inner ℝ q.1 q.2)
      fun _ _ ↦ contDiff_inner.contDiffAt.of_le le_top
  have he' : ∀ r : ℝ, HasDerivAt e (ℒ * e r) r := fun r ↦ by
    have hlin : HasDerivAt (fun u ↦ ℒ * (u - s)) ℒ r := by
      simpa using ((hasDerivAt_id r).sub_const s).const_mul ℒ
    exact ((Real.hasDerivAt_exp (ℒ * (r - s))).comp r hlin).congr_deriv (mul_comm _ _)
  have hg_ac : AbsolutelyContinuousOnInterval g s t :=
    (absolutelyContinuousOnInterval_of_hasDerivAt hst he' (by fun_prop)).smul hh_ac
  have hftc : ∫ r in s..t, deriv g r = g t - g s := hg_ac.integral_deriv_eq_sub
  have hae_nonpos : ∀ᵐ r, r ∈ Icc s t → deriv g r ≤ 0 := by
    filter_upwards [ae_hasDerivAt_transitionMatrix hV s, hlyap] with r hΦ' ⟨S', hS', hle⟩ _
    let vr : EuclideanSpace ℝ ι := (V r).toEuclideanLin (z r)
    have hz' : HasDerivAt z vr r := by
      refine (Rx.hasFDerivAt.comp_hasDerivAt r hΦ').congr_deriv ?_
      apply WithLp.ofLp_injective 2
      change (V r * transitionMatrix V r s) *ᵥ x.ofLp = V r *ᵥ (transitionMatrix V r s *ᵥ x.ofLp)
      rw [Matrix.mulVec_mulVec]
    have hSz' : HasDerivAt (fun u ↦ (L (S u)) (z u)) ((L S') (z r) + (L (S r)) vr) r :=
      (L.hasFDerivAt.comp_hasDerivAt r hS').clm_apply hz'
    have hh' : HasDerivAt h
        (inner ℝ (z r) (S'.toEuclideanLin (z r) + (S r).toEuclideanLin vr) +
          inner ℝ vr ((S r).toEuclideanLin (z r))) r := by
      simpa only [h, L, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Matrix.toEuclideanCLM_apply] using hz'.inner ℝ hSz'
    have hg' : HasDerivAt g (ℒ * e r * h r + e r *
        (inner ℝ (z r) (S'.toEuclideanLin (z r) + (S r).toEuclideanLin vr) +
          inner ℝ vr ((S r).toEuclideanLin (z r)))) r :=
      (he' r).mul hh'
    rw [hg'.deriv]
    have hS'_sym : S'ᵀ = S' := by
      let Lt : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℝ :=
        ({ toFun := Matrix.transpose, map_add' := Matrix.transpose_add,
           map_smul' := fun c P ↦ Matrix.transpose_smul c P } :
          Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ).toContinuousLinearMap
      have hLtS' := Lt.hasFDerivAt.comp_hasDerivAt r hS'
      have hST : Lt ∘ S = S := funext hS_sym
      rw [hST] at hLtS'
      exact hLtS'.unique hS'
    have hQ_sym : (S' + (V r)ᵀ * S r + S r * V r)ᵀ = S' + (V r)ᵀ * S r + S r * V r := by
      simp only [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_transpose,
        hS'_sym, hS_sym r]; abel
    have hR_sym : (-((1 : Matrix ι ι ℝ) + ℒ • S r))ᵀ = -((1 : Matrix ι ι ℝ) + ℒ • S r) := by
      simp only [Matrix.transpose_neg, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_smul, hS_sym r]
    have hquad_le := (loewner_le_iff_inner_toEuclideanLin hQ_sym hR_sym).mp hle (z r)
    have hvr1 : inner ℝ vr ((S r).toEuclideanLin (z r)) =
        inner ℝ (z r) (((V r)ᵀ * S r).toEuclideanLin (z r)) := by
      rw [inner_toEuclideanLin_transpose_left, inner_toEuclideanLin_dotProduct,
        inner_toEuclideanLin_dotProduct]
      change (z r).ofLp ⬝ᵥ ((V r)ᵀ *ᵥ (S r *ᵥ (z r).ofLp)) =
        (z r).ofLp ⬝ᵥ (((V r)ᵀ * S r) *ᵥ (z r).ofLp)
      rw [Matrix.mulVec_mulVec]
    have hvr2 : inner ℝ (z r) ((S r).toEuclideanLin vr) =
        inner ℝ (z r) ((S r * V r).toEuclideanLin (z r)) := by
      rw [inner_toEuclideanLin_dotProduct, inner_toEuclideanLin_dotProduct]
      change (z r).ofLp ⬝ᵥ (S r *ᵥ (V r *ᵥ (z r).ofLp)) =
        (z r).ofLp ⬝ᵥ ((S r * V r) *ᵥ (z r).ofLp)
      rw [Matrix.mulVec_mulVec]
    have hquad_lhs : inner ℝ (z r) (S'.toEuclideanLin (z r) + (S r).toEuclideanLin vr) +
        inner ℝ vr ((S r).toEuclideanLin (z r)) =
        inner ℝ (z r) ((S' + (V r)ᵀ * S r + S r * V r).toEuclideanLin (z r)) := by
      rw [inner_add_right, hvr1, hvr2]
      simp only [map_add, LinearMap.add_apply, inner_add_right]; ring
    have hquad_rhs : inner ℝ (z r) ((-((1 : Matrix ι ι ℝ) + ℒ • S r)).toEuclideanLin (z r)) =
        -(‖z r‖ ^ 2 + ℒ * h r) := by
      have h1 : inner ℝ (z r) ((1 : Matrix ι ι ℝ).toEuclideanLin (z r)) = ‖z r‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq]; simp [Matrix.toEuclideanLin, Matrix.toLpLin_one]
      simp only [map_neg, map_add, map_smul, LinearMap.neg_apply, LinearMap.add_apply,
        LinearMap.smul_apply, inner_neg_right, inner_add_right, real_inner_smul_right, h1, h]
    rw [hquad_lhs]
    have hmul := mul_le_mul_of_nonneg_left (hquad_le.trans_eq hquad_rhs)
      (Real.exp_pos (ℒ * (r - s))).le
    dsimp only [e] at hmul ⊢
    exact (show ℒ * Real.exp (ℒ * (r - s)) * h r +
        Real.exp (ℒ * (r - s)) *
          inner ℝ (z r) ((S' + (V r)ᵀ * S r + S r * V r).toEuclideanLin (z r)) ≤
        Real.exp (ℒ * (r - s)) * (-(‖z r‖ ^ 2)) by linarith).trans
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (ℒ * (r - s))).le
        (neg_nonpos.mpr (sq_nonneg _)))
  have hint_nonpos : ∫ r in s..t, deriv g r ≤ 0 := by
    simpa using intervalIntegral.integral_mono_ae_restrict hst
      hg_ac.intervalIntegrable_deriv (intervalIntegrable_const (c := (0 : ℝ)))
      ((ae_restrict_iff' measurableSet_Icc).mpr hae_nonpos)
  have hht_le : h t ≤ Real.exp (-ℒ * (t - s)) * h s := by
    have hexp_inv : Real.exp (-ℒ * (t - s)) * e t = 1 := by
      dsimp only [e]
      rw [← Real.exp_add, show -ℒ * (t - s) + ℒ * (t - s) = 0 by ring, Real.exp_zero]
    have hmul := mul_le_mul_of_nonneg_left (show g t ≤ g s by linarith)
      (Real.exp_pos (-ℒ * (t - s))).le
    dsimp only [g] at hmul
    rwa [← mul_assoc, hexp_inv, one_mul, show e s = 1 by simp [e], one_mul] at hmul
  have hzs_eq : z s = x := by
    apply WithLp.ofLp_injective 2
    change transitionMatrix V s s *ᵥ x.ofLp = x.ofLp
    rw [transitionMatrix_self hV s, Matrix.one_mulVec]
  have hlo_t := (smul_one_le_iff_inner (hS_herm t) _).mp (hS_bd t).1 (z t)
  have hhi_s : h s ≤ C₂ * Real.exp (2 * φ₂ * |s|) * ‖x‖ ^ 2 := by
    dsimp only [h]; rw [hzs_eq]; exact (le_smul_one_iff_inner (hS_herm s) _).mp (hS_bd s).2 x
  have hcomb : C₁ * Real.exp (-2 * φ₁ * |t|) * ‖z t‖ ^ 2 ≤
      Real.exp (-ℒ * (t - s)) * (C₂ * Real.exp (2 * φ₂ * |s|) * ‖x‖ ^ 2) :=
    hlo_t.trans (hht_le.trans (mul_le_mul_of_nonneg_left hhi_s (Real.exp_pos _).le))
  have htri : |t| ≤ |s| + (t - s) := abs_le_abs_add_sub hst
  have hzt_sq : ‖z t‖ ^ 2 ≤
      (M * Real.exp ((φ₁ + φ₂) * |s|) * Real.exp (-(ℒ / 2 - φ₁) * (t - s)) * ‖x‖) ^ 2 := by
    have h1 : ‖z t‖ ^ 2 ≤
        (C₂ / C₁) * Real.exp (2 * φ₁ * |t| + 2 * φ₂ * |s| - ℒ * (t - s)) * ‖x‖ ^ 2 := by
      rw [← le_div_iff₀' (mul_pos hC₁ (Real.exp_pos _))] at hcomb
      refine hcomb.trans_eq ?_
      have heq_exp : Real.exp (-ℒ * (t - s)) * Real.exp (2 * φ₂ * |s|) /
          Real.exp (-2 * φ₁ * |t|) = Real.exp (2 * φ₁ * |t| + 2 * φ₂ * |s| - ℒ * (t - s)) := by
        rw [← Real.exp_add, ← Real.exp_sub]; congr 1; ring
      calc Real.exp (-ℒ * (t - s)) * (C₂ * Real.exp (2 * φ₂ * |s|) * ‖x‖ ^ 2) /
            (C₁ * Real.exp (-2 * φ₁ * |t|))
          = (C₂ / C₁) * (Real.exp (-ℒ * (t - s)) * Real.exp (2 * φ₂ * |s|) /
              Real.exp (-2 * φ₁ * |t|)) * ‖x‖ ^ 2 := by ring
        _ = (C₂ / C₁) * Real.exp (2 * φ₁ * |t| + 2 * φ₂ * |s| - ℒ * (t - s)) * ‖x‖ ^ 2 := by
            rw [heq_exp]
    have hexp_le : Real.exp (2 * φ₁ * |t| + 2 * φ₂ * |s| - ℒ * (t - s)) ≤
        (Real.exp ((φ₁ + φ₂) * |s|) * Real.exp (-(ℒ / 2 - φ₁) * (t - s))) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_; norm_num; nlinarith
    have hM_sq : C₂ / C₁ ≤ M ^ 2 :=
      (Real.sq_sqrt (div_nonneg hC₂.le hC₁.le)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
    calc ‖z t‖ ^ 2
        ≤ (C₂ / C₁) * Real.exp (2 * φ₁ * |t| + 2 * φ₂ * |s| - ℒ * (t - s)) * ‖x‖ ^ 2 := h1
      _ ≤ M ^ 2 * (Real.exp ((φ₁ + φ₂) * |s|) * Real.exp (-(ℒ / 2 - φ₁) * (t - s))) ^ 2 *
            ‖x‖ ^ 2 := by gcongr
      _ = (M * Real.exp ((φ₁ + φ₂) * |s|) * Real.exp (-(ℒ / 2 - φ₁) * (t - s)) * ‖x‖) ^ 2 := by
          ring
  exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg hbound_nn (norm_nonneg x)) hzt_sq

/-- Proposition 3 (`\label{T3}`, exact `C¹` specialization). -/
theorem proposition_3_lyapunov_nues {V S : ℝ → Matrix ι ι ℝ}
    (hV : IsLocallyBoundedMeasurable V) (hS_c1 : ContDiff ℝ 1 S)
    (hS_sym : ∀ t : ℝ, (S t)ᵀ = S t) {C₁ C₂ φ₁ φ₂ ℒ : ℝ}
    (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (hφ₁ : 0 ≤ φ₁) (hφ₂ : 0 ≤ φ₂)
    (hS_bd : ∀ t : ℝ,
      (C₁ * Real.exp (-2 * φ₁ * |t|)) • (1 : Matrix ι ι ℝ) ≤ S t ∧
        S t ≤ (C₂ * Real.exp (2 * φ₂ * |t|)) • (1 : Matrix ι ι ℝ))
    (hℒ : 2 * φ₁ < ℒ)
    (hlyap : ∀ t : ℝ,
      deriv S t + (V t)ᵀ * S t + S t * V t ≤ -((1 : Matrix ι ι ℝ) + ℒ • S t)) :
    IsNUESForwardWith V (max 1 (Real.sqrt (C₂ / C₁))) (ℒ / 2 - φ₁) (φ₁ + φ₂) :=
  proposition_3_lyapunov_nues_ac hV hS_sym
    (fun _ _ hab ↦ absolutelyContinuousOnInterval_of_hasDerivAt hab
      (fun t ↦ (hS_c1.differentiable one_ne_zero t).hasDerivAt)
      (hS_c1.continuous_deriv le_rfl))
    hC₁ hC₂ hφ₁ hφ₂ hS_bd hℒ
    (Eventually.of_forall fun t ↦
      ⟨deriv S t, (hS_c1.differentiable one_ne_zero t).hasDerivAt, hlyap t⟩)

/-- Quantitative shifted controllability Gramian bounds for `W_ℓ(t, t + σ)` (`ℓ ≥ 0`, `σ ≥ 0`). -/
theorem shifted_ctrlGramian_bounds [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {ℓ t σ c C : ℝ} (hℓ : 0 ≤ ℓ) (hσ : 0 ≤ σ)
    (hlo : c • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ))
    (hhi : ctrlGramian A B t (t + σ) ≤ C • (1 : Matrix ι ι ℝ)) :
    (Real.exp (-2 * ℓ * σ) * c) • (1 : Matrix ι ι ℝ) ≤
        ctrlGramian (fun r ↦ A r + ℓ • 1) B t (t + σ) ∧
      ctrlGramian (fun r ↦ A r + ℓ • 1) B t (t + σ) ≤ C • (1 : Matrix ι ι ℝ) := by
  have hAℓ : IsLocallyBoundedMeasurable (fun r ↦ A r + ℓ • (1 : Matrix ι ι ℝ)) :=
    hA.add (isLocallyBoundedMeasurable_const _)
  have hW_herm := (posSemidef_ctrlGramian hA hB (show t ≤ t + σ by linarith)).isHermitian
  have hWℓ_herm := (posSemidef_ctrlGramian hAℓ hB (show t ≤ t + σ by linarith)).isHermitian
  have hint_eq : ∀ x : EuclideanSpace ℝ ι, ∀ s : ℝ,
      ‖(EuclideanSpace.equiv κ ℝ).symm
        ((B s)ᵀ *ᵥ ((transitionMatrix (fun r ↦ A r + ℓ • 1) t s)ᵀ *ᵥ x.ofLp))‖ ^ 2 =
      Real.exp (2 * ℓ * (t - s)) *
        ‖(EuclideanSpace.equiv κ ℝ).symm
          ((B s)ᵀ *ᵥ ((transitionMatrix A t s)ᵀ *ᵥ x.ofLp))‖ ^ 2 := fun x s ↦ by
    rw [transitionMatrix_add_smul_one hA ℓ t s, Matrix.transpose_smul, Matrix.smul_mulVec,
      Matrix.mulVec_smul]
    have hsmul : (EuclideanSpace.equiv κ ℝ).symm
        (Real.exp (ℓ * (t - s)) • ((B s)ᵀ *ᵥ ((transitionMatrix A t s)ᵀ *ᵥ x.ofLp))) =
        Real.exp (ℓ * (t - s)) •
          (EuclideanSpace.equiv κ ℝ).symm ((B s)ᵀ *ᵥ ((transitionMatrix A t s)ᵀ *ᵥ x.ofLp)) := rfl
    rw [hsmul, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow,
      ← Real.exp_nat_mul]; ring_nf
  have hf_int : ∀ (P : ℝ → Matrix ι ι ℝ), IsLocallyBoundedMeasurable P →
      ∀ x : EuclideanSpace ℝ ι,
        IntervalIntegrable (fun s ↦
          ‖(EuclideanSpace.equiv κ ℝ).symm
            ((B s)ᵀ *ᵥ ((transitionMatrix P t s)ᵀ *ᵥ x.ofLp))‖ ^ 2) volume t (t + σ) := by
    intro P hP x
    have htr :=
      isLocallyBoundedMeasurable_transpose (isLocallyBoundedMeasurable_transitionMatrix_right hP t)
    have hloc : IsLocallyBoundedMeasurable
        (fun s ↦ (EuclideanSpace.equiv κ ℝ).symm
          ((B s)ᵀ *ᵥ ((transitionMatrix P t s)ᵀ *ᵥ x.ofLp))) :=
      isLocallyBoundedMeasurable_mulVec (isLocallyBoundedMeasurable_transpose hB)
        (isLocallyBoundedMeasurable_mulVec htr (isLocallyBoundedMeasurable_const x))
    simpa only [sq, smul_eq_mul] using (hloc.norm.smul_fun hloc.norm).intervalIntegrable t (t + σ)
  refine ⟨(smul_one_le_iff_inner hWℓ_herm _).mpr fun x ↦ ?_,
    (le_smul_one_iff_inner hWℓ_herm _).mpr fun x ↦ ?_⟩
  · have hx_lo := (smul_one_le_iff_inner hW_herm c).mp hlo x
    rw [inner_toEuclideanLin_ctrlGramian hA hB t (t + σ) x] at hx_lo
    rw [inner_toEuclideanLin_ctrlGramian hAℓ hB t (t + σ) x]
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (show t ≤ t + σ by linarith)
      ((hf_int A hA x).const_mul (Real.exp (-2 * ℓ * σ))) (hf_int _ hAℓ x) fun s hs ↦ by
        dsimp only; rw [hint_eq x s]
        exact mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by nlinarith [hs.1, hs.2])) (sq_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hmono
    have h1 : Real.exp (-2 * ℓ * σ) * c * ‖x‖ ^ 2 ≤
        Real.exp (-2 * ℓ * σ) *
          ∫ s in t..(t + σ), ‖(EuclideanSpace.equiv κ ℝ).symm
            ((B s)ᵀ *ᵥ ((transitionMatrix A t s)ᵀ *ᵥ x.ofLp))‖ ^ 2 := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hx_lo (Real.exp_pos _).le
    exact h1.trans hmono
  · have hx_hi := (le_smul_one_iff_inner hW_herm C).mp hhi x
    rw [inner_toEuclideanLin_ctrlGramian hA hB t (t + σ) x] at hx_hi
    rw [inner_toEuclideanLin_ctrlGramian hAℓ hB t (t + σ) x]
    refine (intervalIntegral.integral_mono_on (μ := volume) (show t ≤ t + σ by linarith)
      (hf_int _ hAℓ x) (hf_int A hA x) fun s hs ↦ ?_).trans hx_hi
    rw [hint_eq x s]
    exact (mul_le_mul_of_nonneg_right
      (Real.exp_le_one_iff.mpr (by nlinarith [hs.1])) (sq_nonneg _)).trans_eq (one_mul _)

/-- Lemma 3 (`\label{L1}`, Eq. (6.6) `\label{LTV-l}`): if `(A, B)` is NUCC on `ℝ` and `ℓ > 0`,
then `(A + ℓ I, B)` is also NUCC on `ℝ`. -/
theorem lemma_3_shifted_nucc [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    (hnucc : IsNUCCOn A B univ) {ℓ : ℝ} (hℓ : 0 < ℓ) :
    IsNUCCOn (fun t ↦ A t + ℓ • 1) B univ := by
  have hAℓ : IsLocallyBoundedMeasurable (fun t ↦ A t + ℓ • (1 : Matrix ι ι ℝ)) :=
    hA.add (isLocallyBoundedMeasurable_const _)
  obtain ⟨hW_bounds, _⟩ := (isNUCCOn_iff_bounds A B univ).mp hnucc
  have hkal : HasNonuniformKalmanOn A univ := lemma_1_nucc_kalman hA hB (Or.inl rfl) hnucc
  have hkalℓ : HasNonuniformKalmanOn (fun t ↦ A t + ℓ • 1) univ := by
    rw [hasNonuniformKalmanOn_def] at hkal ⊢
    obtain ⟨ν, hν, α, hα_pos, hα_bdd, hbd⟩ := hkal
    have hexp_bdd : MapsBoundedToBounded (fun r ↦ Real.exp (ℓ * r)) := by
      simpa only [one_mul] using mapsBoundedToBounded_exp_mul 1 ℓ
    refine ⟨ν, hν, fun r ↦ Real.exp (ℓ * r) * α r,
      fun r hr ↦ mul_pos (Real.exp_pos _) (hα_pos r hr),
      mapsBoundedToBounded_mul_nonneg hexp_bdd hα_bdd
        (fun _ _ ↦ (Real.exp_pos _).le) (fun r hr ↦ (hα_pos r hr).le),
      fun t _ τ _ ↦ ?_⟩
    rw [transitionMatrix_add_smul_one hA ℓ t τ, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    calc Real.exp (ℓ * (t - τ)) * ‖transitionMatrix A t τ‖
        ≤ Real.exp (ℓ * |t - τ|) * (Real.exp (ν * |τ|) * α |t - τ|) :=
          mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_abs_self _) hℓ.le))
            (hbd t trivial τ trivial) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (ν * |τ|) * (Real.exp (ℓ * |t - τ|) * α |t - τ|) := by ring
  have hWℓ : HasNUCCGramianBoundsOn (fun t ↦ A t + ℓ • 1) B univ := by
    rw [hasNUCCGramianBoundsOn_def] at hW_bounds ⊢
    obtain ⟨μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, σ₀, hσ₀, hW⟩ := hW_bounds
    refine ⟨μ₀, μ₁, hμ₀, hμ₁, fun σ ↦ Real.exp (-2 * ℓ * σ) * α₀ σ, α₁,
      fun σ hσ ↦ mul_pos (Real.exp_pos _) (hα₀ σ hσ), hα₁, σ₀, hσ₀, fun t _ σ hσ ↦ ?_⟩
    have hsh := shifted_ctrlGramian_bounds hA hB hℓ.le (hσ₀.le.trans hσ)
      (hW t trivial σ hσ).1 (hW t trivial σ hσ).2
    refine ⟨?_, hsh.2⟩
    simpa only [show Real.exp (-2 * ℓ * σ) * (Real.exp (-2 * μ₀ * |t|) * α₀ σ) =
        Real.exp (-2 * μ₀ * |t|) * (Real.exp (-2 * ℓ * σ) * α₀ σ) by ring] using hsh.1
  exact (isNUCCOn_iff_bounds _ B univ).mpr
    ⟨hWℓ, (theorem_2_nucc_iff hAℓ hB (Or.inl rfl)).2.1 ⟨hWℓ, hkalℓ⟩⟩

end AuxiliaryResults

end Papers.arxiv_2508_09918
