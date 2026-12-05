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

public import Papers.arxiv_2508_09918.Observability

import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Nonuniform Bounded Growth, Uniform & Nonuniform Observability, and Duality

Nonuniform bounded growth (NUBG), the nonuniform Kalman property, uniform complete observability
(UCO), nonuniform complete controllability (NUCC), nonuniform complete observability (NUCO), and
their adjoint/dual relationships for `arXiv:2508.09918v1`.

## Main declarations

- **Bounded growth & nonuniform Kalman property**: `HasNUBGOn`, `HasNonuniformKalmanOn`,
  `HasNUBGOn.hasNonuniformKalmanOn`, `HasUBGOn.hasNUBGOn`, `hasKalmanConditionOn_adjoint_iff`,
  `hasKalmanConditionOn_dual_iff`, `hasNUBGOn_adjoint_iff`, `hasNUBGOn_dual_iff`,
  `hasNonuniformKalmanOn_adjoint_iff`, `hasNonuniformKalmanOn_dual_iff`.
- **Uniform complete observability**: `HasUCOGramianBoundsAt`, `HasUCOBackwardGramianBoundsAt`,
  `IsUCOOnAt`, `IsUCOOn`, `IsBackwardUCOOn`, `IsBackwardUCCOn`, `theorem_uco_adjoint_iff`,
  `theorem_uco_dual_iff`, `theorem_uco_dual_halfline_iff_backward`, `theorem_4_uco_iff`.
- **Nonuniform controllability & observability**: `HasNUCCGramianBoundsOn`,
  `HasNUCCForwardGramianBoundsOn`, `IsNUCCOn`, `HasNUCOGramianBoundsOn`,
  `HasNUCOBackwardGramianBoundsOn`, `IsNUCOOn`, `IsPointwiseNUCCOn`, `IsPointwiseNUCOOn`,
  `IsBackwardNUCCOn`, `IsBackwardNUCOOn`, `IsUCCOn.isNUCCOn`, `IsUCOOn.isNUCOOn`,
  `IsNUCCOn.isCompletelyControllableOn`, `IsNUCOOn.isCompletelyObservableOn`.
- **Core equivalence & duality theorems**: `lemma_1_nucc_kalman`, `theorem_1_nucc_iff_r0plus`,
  `theorem_2_nucc_iff`, `theorem_5_adjoint_nuco_iff_nucc`, `theorem_6_dual_nuco_iff_nucc`,
  `theorem_6_dual_halfline_iff_backward`, `figure_1_nuco_nucc_square`,
  `figure_1_halfline_square`, `theorem_7_nuco_iff`.

## Source correspondence

Corresponds to Sections 2.2 and 3 of Huerta & Monzón (`arXiv:2508.09918v1`):
- Def. 4, Remark 3: `HasNUBGOn`,
  `HasNonuniformKalmanOn`, `HasNUBGOn.hasNonuniformKalmanOn`.
- Defs. 5 & 6, Lemma 1,
  Theorems 1–2: `IsNUCCOn`, `IsPointwiseNUCCOn`,
  `lemma_1_nucc_kalman`, `theorem_1_nucc_iff_r0plus`, `theorem_2_nucc_iff`.
- Def. 7, Theorem 4, Remark 6: `IsUCOOn`, `theorem_4_uco_iff`,
  `theorem_uco_adjoint_iff`, `theorem_uco_dual_iff`.
- Def. 8 (`\label{Mobserv}`–`\label{Mobserv2}`), Remark 4, Theorems 5–7, Remark 5, and Figure 1:
  `IsNUCOOn`,
  `IsPointwiseNUCOOn`, `theorem_5_adjoint_nuco_iff_nucc`, `theorem_6_dual_nuco_iff_nucc`,
  `theorem_6_dual_halfline_iff_backward`, `figure_1_nuco_nucc_square`, `theorem_7_nuco_iff`.

## Formalization Notes

In `arXiv:2508.09918v1`, Definitions 5, 6, and 8 quantify `σ₀(t) > 0` pointwise in `t ∈ J`, which
breaks Lemma 1 and Theorems 1, 2, 6, and 7; this module formalizes both the repaired uniform
threshold (`IsNUCCOn`, `IsNUCOOn`) and the literal pointwise threshold (`IsPointwiseNUCCOn`,
`IsPointwiseNUCOOn`). On half-lines `Ici c`, dualization maps forward windows `[t, t + σ]` to
backward windows `[s - σ, s]` on `Iic (-c)` (Remark 5), captured by `IsBackwardUCCOn`,
`IsBackwardNUCCOn`, and `IsBackwardNUCOOn`.
-/

public section

namespace Papers.arxiv_2508_09918

open Filter MeasureTheory Set intervalIntegral
open scoped InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator Topology

/-! ### 1. Nonuniform Bounded Growth, Nonuniform Kalman Property, and Duality -/

section NonuniformGrowth

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonuniform bounded growth (NUBG, Def. 4 `\label{NUBGT}`) on `J ⊆ ℝ`: there exist
`K₀, a, η > 0` such that `‖Φ_A(t, τ)‖ ≤ K₀ * exp (η * |τ|) * exp (a * |t - τ|)` on `J`. -/
def HasNUBGOn (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) : Prop :=
  ∃ K₀ a η : ℝ, 0 < K₀ ∧ 0 < a ∧ 0 < η ∧ ∀ t ∈ J, ∀ τ ∈ J,
    ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|)

@[simp, grind =]
theorem hasNUBGOn_iff (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) :
    HasNUBGOn A J ↔ ∃ K₀ a η : ℝ, 0 < K₀ ∧ 0 < a ∧ 0 < η ∧ ∀ t ∈ J, ∀ τ ∈ J,
      ‖transitionMatrix A t τ‖ ≤ K₀ * Real.exp (η * |τ|) * Real.exp (a * |t - τ|) := Iff.rfl

/-- Definitional unfolding of `HasNUBGOn`. -/
alias hasNUBGOn_def := hasNUBGOn_iff

/-- Nonuniform Kalman property (Eq. (2.10) `\label{crec-acot}`) on `J ⊆ ℝ`: there exist `ν > 0`
and a strictly positive `α ∈ ℬ` such that `‖Φ_A(t, τ)‖ ≤ exp (ν * |τ|) * α(|t - τ|)` on `J`. -/
def HasNonuniformKalmanOn (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) : Prop :=
  ∃ ν : ℝ, 0 < ν ∧ ∃ α : ℝ → ℝ, (∀ r ≥ 0, 0 < α r) ∧ MapsBoundedToBounded α ∧
    ∀ t ∈ J, ∀ τ ∈ J, ‖transitionMatrix A t τ‖ ≤ Real.exp (ν * |τ|) * α |t - τ|

@[simp, grind =]
theorem hasNonuniformKalmanOn_iff (A : ℝ → Matrix ι ι ℝ) (J : Set ℝ) :
    HasNonuniformKalmanOn A J ↔
      ∃ ν : ℝ, 0 < ν ∧ ∃ α : ℝ → ℝ, (∀ r ≥ 0, 0 < α r) ∧ MapsBoundedToBounded α ∧
        ∀ t ∈ J, ∀ τ ∈ J, ‖transitionMatrix A t τ‖ ≤ Real.exp (ν * |τ|) * α |t - τ| := Iff.rfl

/-- Definitional unfolding of `HasNonuniformKalmanOn`. -/
alias hasNonuniformKalmanOn_def := hasNonuniformKalmanOn_iff

/-- Remark 3: NUBG implies the nonuniform Kalman property on `J`. -/
theorem HasNUBGOn.hasNonuniformKalmanOn {A : ℝ → Matrix ι ι ℝ} {J : Set ℝ}
    (h : HasNUBGOn A J) : HasNonuniformKalmanOn A J := by
  obtain ⟨K₀, a, η, hK₀, _, hη, hbd⟩ := h
  refine ⟨η, hη, fun r ↦ K₀ * Real.exp (a * r), fun _ _ ↦ mul_pos hK₀ (Real.exp_pos _),
    mapsBoundedToBounded_exp_mul K₀ a, fun t ht τ hτ ↦ ?_⟩
  linarith [hbd t ht τ hτ]

/-- Uniform bounded growth implies nonuniform bounded growth on any `J ⊆ ℝ`. -/
theorem HasUBGOn.hasNUBGOn {A : ℝ → Matrix ι ι ℝ} {J : Set ℝ}
    (h : HasUBGOn A J) : HasNUBGOn A J := by
  rw [hasUBGOn_def] at h
  obtain ⟨K₀, hK₀, a, ha, hbd⟩ := h
  refine ⟨K₀, a, 1, hK₀, ha, zero_lt_one, fun t ht τ hτ ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (1 * |τ|) := Real.one_le_exp (by positivity)
  have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hK₀.le)
    (Real.exp_pos (a * |t - τ|)).le
  linarith [hbd t ht τ hτ]

/-- Uniform Kalman condition implies the nonuniform Kalman property on any `J ⊆ ℝ`. -/
theorem HasKalmanConditionOn.hasNonuniformKalmanOn {A : ℝ → Matrix ι ι ℝ} {J : Set ℝ}
    (h : HasKalmanConditionOn A J) : HasNonuniformKalmanOn A J := by
  rw [hasKalmanConditionOn_def] at h
  obtain ⟨α, hα_pos, hα_bdd, hbd⟩ := h
  refine ⟨1, zero_lt_one, α, hα_pos, hα_bdd, fun t ht τ hτ ↦ ?_⟩
  have hexp : 1 ≤ Real.exp (1 * |τ|) := Real.one_le_exp (by positivity)
  have hmul := mul_le_mul_of_nonneg_right hexp (hα_pos |t - τ| (abs_nonneg _)).le
  linarith [hbd t ht τ hτ]

/-- Kalman's condition is invariant under passing to the adjoint system `adjointA A` on `J`. -/
theorem hasKalmanConditionOn_adjoint_iff {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (J : Set ℝ) :
    HasKalmanConditionOn (adjointA A) J ↔ HasKalmanConditionOn A J := by
  simp only [hasKalmanConditionOn_def]
  constructor <;> rintro ⟨α, hα_pos, hα_bdd, hbd⟩ <;>
    refine ⟨α, hα_pos, hα_bdd, fun t ht τ hτ ↦ ?_⟩
  · simpa only [norm_transitionMatrix_adjoint hA τ t, abs_sub_comm τ t] using hbd τ hτ t ht
  · simpa only [norm_transitionMatrix_adjoint hA t τ, abs_sub_comm τ t] using hbd τ hτ t ht

private lemma hasKalmanConditionOn_dual_of_neg {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) {J K : Set ℝ} (hJK : ∀ t, t ∈ J ↔ -t ∈ K) :
    HasKalmanConditionOn (dualA A) K ↔ HasKalmanConditionOn A J := by
  simp only [hasKalmanConditionOn_def]
  constructor <;> rintro ⟨α, hα_pos, hα_bdd, hbd⟩ <;>
    refine ⟨α, hα_pos, hα_bdd, fun t ht τ hτ ↦ ?_⟩
  · have h := hbd (-τ) ((hJK τ).mp hτ) (-t) ((hJK t).mp ht)
    rwa [norm_transitionMatrix_dual hA (-τ) (-t), neg_neg, neg_neg,
      show -τ - -t = t - τ by ring] at h
  · rw [norm_transitionMatrix_dual hA t τ, show t - τ = -τ - -t by ring]
    exact hbd (-τ) ((hJK (-τ)).mpr (by simpa using hτ)) (-t) ((hJK (-t)).mpr (by simpa using ht))

/-- Kalman's condition on `ℝ` is invariant under passing to the dual system `dualA A`. -/
theorem hasKalmanConditionOn_dual_iff {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) :
    HasKalmanConditionOn (dualA A) univ ↔ HasKalmanConditionOn A univ :=
  hasKalmanConditionOn_dual_of_neg hA fun _ ↦ Iff.rfl

/-- Kalman's condition on `Iic (-c)` for `dualA A` is equivalent to Kalman's condition on `Ici c`
for `A`. -/
theorem hasKalmanConditionOn_dual_halfline_iff {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (c : ℝ) :
    HasKalmanConditionOn (dualA A) (Iic (-c)) ↔ HasKalmanConditionOn A (Ici c) :=
  hasKalmanConditionOn_dual_of_neg hA fun _ ↦ by simp only [mem_Ici, mem_Iic, neg_le_neg_iff]

private lemma nubg_swap_step {K₀ a η x t τ : ℝ} (hK₀ : 0 ≤ K₀) (hη : 0 ≤ η)
    (hx : x ≤ K₀ * Real.exp (η * |t|) * Real.exp (a * |τ - t|)) :
    x ≤ K₀ * Real.exp (η * |τ|) * Real.exp ((a + η) * |t - τ|) := by
  have hexp : Real.exp (η * |t|) * Real.exp (a * |τ - t|) ≤
      Real.exp (η * |τ|) * Real.exp ((a + η) * |t - τ|) := by
    rw [← Real.exp_add, ← Real.exp_add, abs_sub_comm τ t]
    exact Real.exp_le_exp.mpr (by
      have htri : |t| ≤ |τ| + |t - τ| := by linarith [abs_sub_abs_le_abs_sub t τ]
      nlinarith)
  linarith [mul_le_mul_of_nonneg_left hexp hK₀]

private lemma hasNUBGOn_adjoint_of {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) {J : Set ℝ} (h : HasNUBGOn A J) :
    HasNUBGOn (adjointA A) J := by
  obtain ⟨K₀, a, η, hK₀, ha, hη, hbd⟩ := h
  refine ⟨K₀, a + η, η, hK₀, add_pos ha hη, hη, fun t ht τ hτ ↦ ?_⟩
  rw [norm_transitionMatrix_adjoint hA t τ]
  exact nubg_swap_step hK₀.le hη.le (hbd τ hτ t ht)

/-- Nonuniform bounded growth is invariant under passing to `adjointA A` on any `J ⊆ ℝ`. -/
theorem hasNUBGOn_adjoint_iff {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A)
    (J : Set ℝ) : HasNUBGOn (adjointA A) J ↔ HasNUBGOn A J := by
  refine ⟨fun h ↦ ?_, hasNUBGOn_adjoint_of hA⟩
  have h' := hasNUBGOn_adjoint_of (isLocallyBoundedMeasurable_adjointA hA) h
  rwa [show adjointA (adjointA A) = A from funext (adjointA_adjointA A)] at h'

private lemma hasNUBGOn_dual_of_neg {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) {J K : Set ℝ} (hJK : ∀ t, t ∈ J ↔ -t ∈ K) :
    HasNUBGOn (dualA A) K ↔ HasNUBGOn A J := by
  constructor <;> rintro ⟨K₀, a, η, hK₀, ha, hη, hbd⟩ <;>
    refine ⟨K₀, a + η, η, hK₀, add_pos ha hη, hη, fun t ht τ hτ ↦ ?_⟩
  · have h1 := hbd (-τ) ((hJK τ).mp hτ) (-t) ((hJK t).mp ht)
    rw [norm_transitionMatrix_dual hA (-τ) (-t), neg_neg, neg_neg, abs_neg,
      show -τ - -t = -(τ - t) by ring, abs_neg] at h1
    exact nubg_swap_step hK₀.le hη.le h1
  · rw [norm_transitionMatrix_dual hA t τ]
    have h1 := hbd (-τ) ((hJK (-τ)).mpr (by simpa using hτ))
      (-t) ((hJK (-t)).mpr (by simpa using ht))
    rw [abs_neg, show -τ - -t = -(τ - t) by ring, abs_neg] at h1
    exact nubg_swap_step hK₀.le hη.le h1

/-- Nonuniform bounded growth on `ℝ` is invariant under passing to `dualA A`. -/
theorem hasNUBGOn_dual_iff {A : ℝ → Matrix ι ι ℝ} (hA : IsLocallyBoundedMeasurable A) :
    HasNUBGOn (dualA A) univ ↔ HasNUBGOn A univ :=
  hasNUBGOn_dual_of_neg hA fun _ ↦ Iff.rfl

/-- Nonuniform bounded growth on `Iic (-c)` for `dualA A` is equivalent to NUBG on `Ici c` for
`A`. -/
theorem hasNUBGOn_dual_halfline_iff {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (c : ℝ) :
    HasNUBGOn (dualA A) (Iic (-c)) ↔ HasNUBGOn A (Ici c) :=
  hasNUBGOn_dual_of_neg hA fun _ ↦ by simp only [mem_Ici, mem_Iic, neg_le_neg_iff]

private lemma mapsBoundedToBounded_exp_mul_fn {ν : ℝ} (hν : 0 ≤ ν) {α : ℝ → ℝ}
    (hα_pos : ∀ r ≥ 0, 0 < α r) (hα_bdd : MapsBoundedToBounded α) :
    MapsBoundedToBounded (fun r ↦ Real.exp (ν * r) * α r) :=
  mapsBoundedToBounded_mul_nonneg
    (mapsBoundedToBounded_of_monotone (α := fun r ↦ Real.exp (ν * r)) fun _ _ h ↦
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hν))
    hα_bdd (fun _ _ ↦ (Real.exp_pos _).le) (fun r hr ↦ (hα_pos r hr).le)

private lemma nonuniformKalman_swap_step {ν x t τ : ℝ} {α : ℝ → ℝ} (hν : 0 ≤ ν)
    (hα : 0 ≤ α |t - τ|) (hx : x ≤ Real.exp (ν * |t|) * α |t - τ|) :
    x ≤ Real.exp (ν * |τ|) * (Real.exp (ν * |t - τ|) * α |t - τ|) := by
  have htri : |t| ≤ |τ| + |t - τ| := by linarith [abs_sub_abs_le_abs_sub t τ]
  calc x ≤ Real.exp (ν * |t|) * α |t - τ| := hx
    _ ≤ Real.exp (ν * (|τ| + |t - τ|)) * α |t - τ| :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hν)) hα
    _ = Real.exp (ν * |τ|) * (Real.exp (ν * |t - τ|) * α |t - τ|) := by
      rw [mul_add, Real.exp_add, mul_assoc]

private lemma hasNonuniformKalmanOn_adjoint_of {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) {J : Set ℝ} (h : HasNonuniformKalmanOn A J) :
    HasNonuniformKalmanOn (adjointA A) J := by
  obtain ⟨ν, hν, α, hα_pos, hα_bdd, hbd⟩ := h
  refine ⟨ν, hν, fun r ↦ Real.exp (ν * r) * α r,
    fun r hr ↦ mul_pos (Real.exp_pos _) (hα_pos r hr),
    mapsBoundedToBounded_exp_mul_fn hν.le hα_pos hα_bdd, fun t ht τ hτ ↦ ?_⟩
  rw [norm_transitionMatrix_adjoint hA t τ]
  have h1 := hbd τ hτ t ht
  rw [abs_sub_comm] at h1
  exact nonuniformKalman_swap_step hν.le (hα_pos _ (abs_nonneg _)).le h1

/-- The nonuniform Kalman property is invariant under passing to `adjointA A` on any `J ⊆ ℝ`. -/
theorem hasNonuniformKalmanOn_adjoint_iff {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (J : Set ℝ) :
    HasNonuniformKalmanOn (adjointA A) J ↔ HasNonuniformKalmanOn A J := by
  refine ⟨fun h ↦ ?_, hasNonuniformKalmanOn_adjoint_of hA⟩
  have h' := hasNonuniformKalmanOn_adjoint_of (isLocallyBoundedMeasurable_adjointA hA) h
  rwa [show adjointA (adjointA A) = A from funext (adjointA_adjointA A)] at h'

private lemma hasNonuniformKalmanOn_dual_of_neg {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) {J K : Set ℝ} (hJK : ∀ t, t ∈ J ↔ -t ∈ K) :
    HasNonuniformKalmanOn (dualA A) K ↔ HasNonuniformKalmanOn A J := by
  constructor <;> rintro ⟨ν, hν, α, hα_pos, hα_bdd, hbd⟩ <;>
    refine ⟨ν, hν, fun r ↦ Real.exp (ν * r) * α r,
      fun r hr ↦ mul_pos (Real.exp_pos _) (hα_pos r hr),
      mapsBoundedToBounded_exp_mul_fn hν.le hα_pos hα_bdd, fun t ht τ hτ ↦ ?_⟩
  · have h1 := hbd (-τ) ((hJK τ).mp hτ) (-t) ((hJK t).mp ht)
    rw [norm_transitionMatrix_dual hA (-τ) (-t), neg_neg, neg_neg, abs_neg,
      show -τ - -t = t - τ by ring] at h1
    exact nonuniformKalman_swap_step hν.le (hα_pos _ (abs_nonneg _)).le h1
  · rw [norm_transitionMatrix_dual hA t τ]
    have h1 := hbd (-τ) ((hJK (-τ)).mpr (by simpa using hτ))
      (-t) ((hJK (-t)).mpr (by simpa using ht))
    rw [abs_neg, show -τ - -t = t - τ by ring] at h1
    exact nonuniformKalman_swap_step hν.le (hα_pos _ (abs_nonneg _)).le h1

/-- The nonuniform Kalman property on `ℝ` is invariant under passing to `dualA A`. -/
theorem hasNonuniformKalmanOn_dual_iff {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) :
    HasNonuniformKalmanOn (dualA A) univ ↔ HasNonuniformKalmanOn A univ :=
  hasNonuniformKalmanOn_dual_of_neg hA fun _ ↦ Iff.rfl

/-- The nonuniform Kalman property on `Iic (-c)` for `dualA A` is equivalent to the nonuniform
Kalman property on `Ici c` for `A`. -/
theorem hasNonuniformKalmanOn_dual_halfline_iff {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (c : ℝ) :
    HasNonuniformKalmanOn (dualA A) (Iic (-c)) ↔ HasNonuniformKalmanOn A (Ici c) :=
  hasNonuniformKalmanOn_dual_of_neg hA fun _ ↦ by simp only [mem_Ici, mem_Iic, neg_le_neg_iff]

end NonuniformGrowth

/-! ### 2. Uniform Complete Observability, Remark 6, and Theorem 4 -/

section UniformObservability

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]

/-- Two-sided uniform observability bound on `M(t, t + σ)` (Eq. (3.1) `\label{UCO1}`) for `σ > 0`.
-/
def HasUCOGramianBoundsAt (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ)
    (σ : ℝ) : Prop :=
  0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ t ∈ J,
    α₀ • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧ obsGramian A C t (t + σ) ≤ α₁ • 1

@[simp, grind =]
theorem hasUCOGramianBoundsAt_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ)
    (σ : ℝ) : HasUCOGramianBoundsAt A C J σ ↔ 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧
      ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
        obsGramian A C t (t + σ) ≤ α₁ • 1 := Iff.rfl

/-- Definitional unfolding of `HasUCOGramianBoundsAt`. -/
alias hasUCOGramianBoundsAt_def := hasUCOGramianBoundsAt_iff

/-- Two-sided uniform observability bound on `N(t, t + σ)` (Eq. (3.2) `\label{UCO2}`) for `σ > 0`.
-/
def HasUCOBackwardGramianBoundsAt (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ)
    (σ : ℝ) : Prop :=
  0 < σ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J,
    β₀ • (1 : Matrix ι ι ℝ) ≤ obsBackwardGramian A C t (t + σ) ∧
    obsBackwardGramian A C t (t + σ) ≤ β₁ • 1

@[simp, grind =]
theorem hasUCOBackwardGramianBoundsAt_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ)
    (J : Set ℝ) (σ : ℝ) :
    HasUCOBackwardGramianBoundsAt A C J σ ↔
      0 < σ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J,
        β₀ • (1 : Matrix ι ι ℝ) ≤ obsBackwardGramian A C t (t + σ) ∧
        obsBackwardGramian A C t (t + σ) ≤ β₁ • 1 := Iff.rfl

/-- Definitional unfolding of `HasUCOBackwardGramianBoundsAt`. -/
alias hasUCOBackwardGramianBoundsAt_def := hasUCOBackwardGramianBoundsAt_iff

/-- Uniform complete observability (UCO) on `J ⊆ ℝ` with fixed window `σ > 0`. -/
def IsUCOOnAt (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧
    ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
      obsGramian A C t (t + σ) ≤ α₁ • 1 ∧
      β₀ • 1 ≤ obsBackwardGramian A C t (t + σ) ∧ obsBackwardGramian A C t (t + σ) ≤ β₁ • 1

@[simp, grind =]
theorem isUCOOnAt_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) (σ : ℝ) :
    IsUCOOnAt A C J σ ↔
      0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧
        ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
          obsGramian A C t (t + σ) ≤ α₁ • 1 ∧
          β₀ • 1 ≤ obsBackwardGramian A C t (t + σ) ∧
          obsBackwardGramian A C t (t + σ) ≤ β₁ • 1 := Iff.rfl

/-- Definitional unfolding of `IsUCOOnAt`. -/
alias isUCOOnAt_def := isUCOOnAt_iff

/-- Equivalence between `IsUCOOnAt` and the conjunction of `M` and `N` uniform bounds. -/
theorem isUCOOnAt_iff_bounds (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) (σ : ℝ) :
    IsUCOOnAt A C J σ ↔ HasUCOGramianBoundsAt A C J σ ∧ HasUCOBackwardGramianBoundsAt A C J σ := by
  constructor
  · rintro ⟨hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁, h⟩
    exact ⟨⟨hσ, α₀, hα₀, α₁, hα₁, fun t ht ↦ ⟨(h t ht).1, (h t ht).2.1⟩⟩,
      ⟨hσ, β₀, hβ₀, β₁, hβ₁, fun t ht ↦ ⟨(h t ht).2.2.1, (h t ht).2.2.2⟩⟩⟩
  · rintro ⟨⟨hσ, α₀, hα₀, α₁, hα₁, hM⟩, ⟨_, β₀, hβ₀, β₁, hβ₁, hN⟩⟩
    exact ⟨hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁,
      fun t ht ↦ ⟨(hM t ht).1, (hM t ht).2, (hN t ht).1, (hN t ht).2⟩⟩

/-- Uniform complete observability (UCO, Def. 7 `\label{UCO}`) on `J ⊆ ℝ`. -/
def IsUCOOn (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧
    ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
      obsGramian A C t (t + σ) ≤ α₁ • 1 ∧
      β₀ • 1 ≤ obsBackwardGramian A C t (t + σ) ∧ obsBackwardGramian A C t (t + σ) ≤ β₁ • 1

@[simp, grind =]
theorem isUCOOn_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsUCOOn A C J ↔
      ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
        ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
          obsGramian A C t (t + σ) ≤ α₁ • 1 ∧
          β₀ • 1 ≤ obsBackwardGramian A C t (t + σ) ∧
          obsBackwardGramian A C t (t + σ) ≤ β₁ • 1 := Iff.rfl

/-- Definitional unfolding of `IsUCOOn`. -/
alias isUCOOn_def := isUCOOn_iff

/-- Characterization of `IsUCOOn` as existence of a uniform window `σ > 0` satisfying `IsUCOOnAt`.
-/
theorem isUCOOn_iff_exists_isUCOOnAt (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsUCOOn A C J ↔ ∃ σ, IsUCOOnAt A C J σ := Iff.rfl

/-- Backward-window UCO on `J ⊆ ℝ`, using windows `[t - σ, t]` (Remark 5 / Examples 2–3). -/
def IsBackwardUCOOn (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧
    ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ obsGramian A C (t - σ) t ∧
      obsGramian A C (t - σ) t ≤ α₁ • 1 ∧
      β₀ • 1 ≤ obsBackwardGramian A C (t - σ) t ∧ obsBackwardGramian A C (t - σ) t ≤ β₁ • 1

@[simp, grind =]
theorem isBackwardUCOOn_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsBackwardUCOOn A C J ↔
      ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
        ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ obsGramian A C (t - σ) t ∧
          obsGramian A C (t - σ) t ≤ α₁ • 1 ∧
          β₀ • 1 ≤ obsBackwardGramian A C (t - σ) t ∧
          obsBackwardGramian A C (t - σ) t ≤ β₁ • 1 := Iff.rfl

/-- Definitional unfolding of `IsBackwardUCOOn`. -/
alias isBackwardUCOOn_def := isBackwardUCOOn_iff

/-- Backward-window UCC on `J ⊆ ℝ`, using windows `[t - σ, t]` (Remark 5 / Examples 2–3). -/
def IsBackwardUCCOn (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) : Prop :=
  ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧ ∃ β₁ : ℝ, 0 < β₁ ∧
    ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B (t - σ) t ∧
      ctrlGramian A B (t - σ) t ≤ α₁ • 1 ∧
      β₀ • 1 ≤ ctrlForwardGramian A B (t - σ) t ∧ ctrlForwardGramian A B (t - σ) t ≤ β₁ • 1

@[simp, grind =]
theorem isBackwardUCCOn_iff (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsBackwardUCCOn A B J ↔
      ∃ σ : ℝ, 0 < σ ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ α₁ : ℝ, 0 < α₁ ∧ ∃ β₀ : ℝ, 0 < β₀ ∧
        ∃ β₁ : ℝ, 0 < β₁ ∧ ∀ t ∈ J, α₀ • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B (t - σ) t ∧
          ctrlGramian A B (t - σ) t ≤ α₁ • 1 ∧
          β₀ • 1 ≤ ctrlForwardGramian A B (t - σ) t ∧
          ctrlForwardGramian A B (t - σ) t ≤ β₁ • 1 := Iff.rfl

/-- Definitional unfolding of `IsBackwardUCCOn`. -/
alias isBackwardUCCOn_def := isBackwardUCCOn_iff

/-- Equivalence between `M`-Gramian UCO bounds for `(A, C)` and `W`-Gramian UCC bounds for the
adjoint system `(adjointA A, adjointB C)`. -/
theorem hasUCOGramianBoundsAt_adjoint_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) (σ : ℝ) :
    HasUCOGramianBoundsAt A C J σ ↔ HasUCCGramianBoundsAt (adjointA A) (adjointB C) J σ := by
  simp only [hasUCOGramianBoundsAt_def, hasUCCGramianBoundsAt_def,
    fun t ↦ (theorem_3_gramian_duality hA hC t σ).1.1]

/-- Equivalence between `N`-Gramian UCO bounds for `(A, C)` and `K`-Gramian UCC bounds for the
adjoint system `(adjointA A, adjointB C)`. -/
theorem hasUCOBackwardGramianBoundsAt_adjoint_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) (σ : ℝ) :
    HasUCOBackwardGramianBoundsAt A C J σ ↔
      HasUCCForwardGramianBoundsAt (adjointA A) (adjointB C) J σ := by
  simp only [hasUCOBackwardGramianBoundsAt_def, hasUCCForwardGramianBoundsAt_def,
    fun t ↦ (theorem_3_gramian_duality hA hC t σ).2.1]

/-- Equivalence between `IsUCOOnAt` for `(A, C)` and `IsUCCOnAt` for its adjoint system. -/
theorem isUCOOnAt_adjoint_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) (σ : ℝ) :
    IsUCOOnAt A C J σ ↔ IsUCCOnAt (adjointA A) (adjointB C) J σ := by
  rw [isUCOOnAt_iff_bounds, isUCCOnAt_iff_bounds,
    hasUCOGramianBoundsAt_adjoint_iff hA hC J σ,
    hasUCOBackwardGramianBoundsAt_adjoint_iff hA hC J σ]

/-- Monotonicity of `IsUCOOnAt` in the window length `σ ≤ σ'` on `univ`, `Ici c`, or `Iic c`. -/
theorem isUCOOnAt_mono_sigma {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    {σ σ' : ℝ} (huco : IsUCOOnAt A C J σ) (hσσ' : σ ≤ σ') : IsUCOOnAt A C J σ' := by
  classical
  rw [isUCOOnAt_adjoint_iff hA hC J σ']
  exact proposition_1_ucc_mono_sigma (isLocallyBoundedMeasurable_adjointA hA)
    (isLocallyBoundedMeasurable_adjointB hC) hJ_cases
    ((isUCOOnAt_adjoint_iff hA hC J σ).mp huco) hσσ'

/-- Remark 6 (`\label{RelacionContObsUniforme}`, adjoint): `(A, C)` is UCO on any `J ⊆ ℝ` iff
its adjoint system `(adjointA A, adjointB C)` is UCC on `J`. -/
theorem theorem_uco_adjoint_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) :
    IsUCOOn A C J ↔ IsUCCOn (adjointA A) (adjointB C) J := by
  rw [isUCOOn_iff_exists_isUCOOnAt, isUCCOn_iff_exists_isUCCOnAt]
  exact exists_congr fun σ ↦ isUCOOnAt_adjoint_iff hA hC J σ

/-- Remark 6 (`\label{RelacionContObsUniforme}`, dual on `ℝ`): `(A, C)` is UCO on `ℝ` iff its
dual system `(dualA A, dualB C)` is UCC on `ℝ`. -/
theorem theorem_uco_dual_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) :
    IsUCOOn A C univ ↔ IsUCCOn (dualA A) (dualB C) univ := by
  rw [isUCOOn_def, isUCCOn_def]
  constructor <;> rintro ⟨σ, hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁, h⟩ <;>
    refine ⟨σ, hσ, β₀, hβ₀, β₁, hβ₁, α₀, hα₀, α₁, hα₁, fun s _ ↦ ?_⟩
  · have hdu := theorem_3_gramian_duality hA hC (-s - σ) σ
    rw [show -(-s - σ) - σ = s by ring, show -(-s - σ) = s + σ by ring] at hdu
    have hs := h (-s - σ) trivial
    rw [hdu.1.2, hdu.2.2] at hs
    exact ⟨hs.2.2.1, hs.2.2.2, hs.1, hs.2.1⟩
  · have hdu := theorem_3_gramian_duality hA hC s σ
    have hs := h (-s - σ) trivial
    rw [show -s - σ + σ = -s by ring] at hs
    rw [hdu.1.2, hdu.2.2]
    exact ⟨hs.2.2.1, hs.2.2.2, hs.1, hs.2.1⟩

/-- Half-line uniform duality (Remarks 5–6): `(A, C)` is UCO on `Ici c` iff its dual system
`(dualA A, dualB C)` is backward-window UCC on `Iic (-c)`. -/
theorem theorem_uco_dual_halfline_iff_backward {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (c : ℝ) :
    IsUCOOn A C (Ici c) ↔ IsBackwardUCCOn (dualA A) (dualB C) (Iic (-c)) := by
  constructor <;> rintro ⟨σ, hσ, α₀, hα₀, α₁, hα₁, β₀, hβ₀, β₁, hβ₁, h⟩ <;>
    refine ⟨σ, hσ, β₀, hβ₀, β₁, hβ₁, α₀, hα₀, α₁, hα₁, fun s hs ↦ ?_⟩
  · have hdu := theorem_3_gramian_duality hA hC (-s) σ
    rw [neg_neg] at hdu
    have ht := h (-s) (show c ≤ -s by linarith [show s ≤ -c from hs])
    rw [hdu.1.2, hdu.2.2] at ht
    exact ⟨ht.2.2.1, ht.2.2.2, ht.1, ht.2.1⟩
  · have hdu := theorem_3_gramian_duality hA hC s σ
    have ht := h (-s) (show -s ≤ -c by linarith [show c ≤ s from hs])
    rw [hdu.1.2, hdu.2.2]
    exact ⟨ht.2.2.1, ht.2.2.2, ht.1, ht.2.1⟩

/-- Theorem 4: On `J = univ`, `J = Ici c`, or `J = Iic c` and any `σ`, any
two of `HasUCOGramianBoundsAt`, `HasUCOBackwardGramianBoundsAt`, and `HasKalmanConditionOn` imply
the third. -/
theorem theorem_4_uco_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c)) (σ : ℝ) :
    ((HasUCOGramianBoundsAt A C J σ ∧ HasUCOBackwardGramianBoundsAt A C J σ →
        HasKalmanConditionOn A J) ∧
      (HasUCOGramianBoundsAt A C J σ ∧ HasKalmanConditionOn A J →
        HasUCOBackwardGramianBoundsAt A C J σ) ∧
      (HasUCOBackwardGramianBoundsAt A C J σ ∧ HasKalmanConditionOn A J →
        HasUCOGramianBoundsAt A C J σ)) := by
  classical
  have hprop := proposition_2_ucc_iff (isLocallyBoundedMeasurable_adjointA hA)
    (isLocallyBoundedMeasurable_adjointB hC) hJ_cases σ
  rw [hasUCOGramianBoundsAt_adjoint_iff hA hC J σ,
    hasUCOBackwardGramianBoundsAt_adjoint_iff hA hC J σ,
    ← hasKalmanConditionOn_adjoint_iff hA J]
  exact hprop

end UniformObservability

/-! ### 3. Nonuniform Complete Controllability and Observability Definitions -/

section NonuniformDefinitions

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]

/-- Uniform-threshold two-sided nonuniform controllability bound on `W(t, t + σ)` on `J ⊆ ℝ`. -/
def HasNUCCGramianBoundsOn (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) : Prop :=
  ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ ∃ α₀ α₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧ (∀ σ ≥ 0, 0 < α₁ σ) ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
      ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • 1

@[simp, grind =]
theorem hasNUCCGramianBoundsOn_iff (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    HasNUCCGramianBoundsOn A B J ↔
      ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ ∃ α₀ α₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧
        (∀ σ ≥ 0, 0 < α₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
          (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
          ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `HasNUCCGramianBoundsOn`. -/
alias hasNUCCGramianBoundsOn_def := hasNUCCGramianBoundsOn_iff

/-- Uniform-threshold two-sided nonuniform controllability bound on `K(t, t + σ)` on `J ⊆ ℝ`. -/
def HasNUCCForwardGramianBoundsOn (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (J : Set ℝ) : Prop :=
  ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ ∃ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < β₀ σ) ∧ (∀ σ ≥ 0, 0 < β₁ σ) ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * β₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlForwardGramian A B t (t + σ) ∧
      ctrlForwardGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * β₁ σ) • 1

@[simp, grind =]
theorem hasNUCCForwardGramianBoundsOn_iff (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ)
    (J : Set ℝ) :
    HasNUCCForwardGramianBoundsOn A B J ↔
      ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ ∃ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < β₀ σ) ∧
        (∀ σ ≥ 0, 0 < β₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
          (Real.exp (-2 * μ₀ * |t|) * β₀ σ) • (1 : Matrix ι ι ℝ) ≤
            ctrlForwardGramian A B t (t + σ) ∧
          ctrlForwardGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * β₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `HasNUCCForwardGramianBoundsOn`. -/
alias hasNUCCForwardGramianBoundsOn_def := hasNUCCForwardGramianBoundsOn_iff

/-- Uniform-threshold NUCC (repaired Defs. 5 & 6) on `J ⊆ ℝ`. -/
def IsNUCCOn (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) : Prop :=
  ∃ μ₀ μ₁ μt₀ μt₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μt₀ ∧ 0 ≤ μt₁ ∧
    ∃ α₀ α₁ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧ (∀ σ ≥ 0, 0 < α₁ σ) ∧
    (∀ σ ≥ 0, 0 < β₀ σ) ∧ (∀ σ ≥ 0, 0 < β₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
      ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • 1 ∧
      (Real.exp (-2 * μt₀ * |t|) * β₀ σ) • 1 ≤ ctrlForwardGramian A B t (t + σ) ∧
      ctrlForwardGramian A B t (t + σ) ≤ (Real.exp (2 * μt₁ * |t|) * β₁ σ) • 1

@[simp, grind =]
theorem isNUCCOn_iff (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsNUCCOn A B J ↔
      ∃ μ₀ μ₁ μt₀ μt₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μt₀ ∧ 0 ≤ μt₁ ∧
        ∃ α₀ α₁ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧ (∀ σ ≥ 0, 0 < α₁ σ) ∧
        (∀ σ ≥ 0, 0 < β₀ σ) ∧ (∀ σ ≥ 0, 0 < β₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
          (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
          ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • 1 ∧
          (Real.exp (-2 * μt₀ * |t|) * β₀ σ) • 1 ≤ ctrlForwardGramian A B t (t + σ) ∧
          ctrlForwardGramian A B t (t + σ) ≤ (Real.exp (2 * μt₁ * |t|) * β₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `IsNUCCOn`. -/
alias isNUCCOn_def := isNUCCOn_iff

/-- Equivalence between `IsNUCCOn` and the conjunction of `W` and `K` nonuniform bounds. -/
theorem isNUCCOn_iff_bounds (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsNUCCOn A B J ↔ HasNUCCGramianBoundsOn A B J ∧ HasNUCCForwardGramianBoundsOn A B J := by
  constructor
  · rintro ⟨μ₀, μ₁, μt₀, μt₁, hμ₀, hμ₁, hμt₀, hμt₁, α₀, α₁, β₀, β₁, hα₀, hα₁, hβ₀, hβ₁,
      σ₀, hσ₀, h⟩
    exact ⟨⟨μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, σ₀, hσ₀,
        fun t ht σ hσ ↦ ⟨(h t ht σ hσ).1, (h t ht σ hσ).2.1⟩⟩,
      ⟨μt₀, μt₁, hμt₀, hμt₁, β₀, β₁, hβ₀, hβ₁, σ₀, hσ₀,
        fun t ht σ hσ ↦ ⟨(h t ht σ hσ).2.2.1, (h t ht σ hσ).2.2.2⟩⟩⟩
  · rintro ⟨⟨μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, σ₁, hσ₁, hW⟩,
      ⟨μt₀, μt₁, hμt₀, hμt₁, β₀, β₁, hβ₀, hβ₁, σ₂, hσ₂, hK⟩⟩
    refine ⟨μ₀, μ₁, μt₀, μt₁, hμ₀, hμ₁, hμt₀, hμt₁, α₀, α₁, β₀, β₁, hα₀, hα₁, hβ₀, hβ₁,
      max σ₁ σ₂, lt_of_lt_of_le hσ₁ (le_max_left _ _), fun t ht σ hσ ↦ ?_⟩
    have h1 := hW t ht σ ((le_max_left _ _).trans hσ)
    have h2 := hK t ht σ ((le_max_right _ _).trans hσ)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- On `Ici 0`, `|t| = t`, so `HasNUCCGramianBoundsOn A B (Ici 0)` matches Eq. (2.8) verbatim. -/
theorem hasNUCCGramianBoundsOn_Ici_zero_iff (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) :
    HasNUCCGramianBoundsOn A B (Ici 0) ↔
      ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ ∃ α₀ α₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧
        (∀ σ ≥ 0, 0 < α₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ≥ 0, ∀ σ ≥ σ₀,
          (Real.exp (-2 * μ₀ * t) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
          ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * t) * α₁ σ) • 1 := by
  rw [hasNUCCGramianBoundsOn_def]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  have ht0 : 0 ≤ t := ht; simp only [abs_of_nonneg ht0]

/-- On `Ici 0`, `|t| = t`, so `HasNUCCForwardGramianBoundsOn A B (Ici 0)` matches Eq. (2.9)
verbatim. -/
theorem hasNUCCForwardGramianBoundsOn_Ici_zero_iff (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) :
    HasNUCCForwardGramianBoundsOn A B (Ici 0) ↔
      ∃ μ₀ μ₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ ∃ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < β₀ σ) ∧
        (∀ σ ≥ 0, 0 < β₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ≥ 0, ∀ σ ≥ σ₀,
          (Real.exp (-2 * μ₀ * t) * β₀ σ) • (1 : Matrix ι ι ℝ) ≤
            ctrlForwardGramian A B t (t + σ) ∧
          ctrlForwardGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * t) * β₁ σ) • 1 := by
  rw [hasNUCCForwardGramianBoundsOn_def]
  refine exists_congr fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ exists_congr fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ exists_congr fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun t ↦ forall_congr' fun ht ↦ ?_
  have ht0 : 0 ≤ t := ht; simp only [abs_of_nonneg ht0]

/-- Uniform-threshold two-sided nonuniform observability bound on `M(t, t + σ)` on `J ⊆ ℝ`. -/
def HasNUCOGramianBoundsOn (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) : Prop :=
  ∃ ν₀ ν₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ ∃ ϑ₀ ϑ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϑ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϑ₁ σ) ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
      (Real.exp (-2 * ν₀ * |t|) * ϑ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
      obsGramian A C t (t + σ) ≤ (Real.exp (2 * ν₁ * |t|) * ϑ₁ σ) • 1

@[simp, grind =]
theorem hasNUCOGramianBoundsOn_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    HasNUCOGramianBoundsOn A C J ↔
      ∃ ν₀ ν₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ ∃ ϑ₀ ϑ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϑ₀ σ) ∧
        (∀ σ ≥ 0, 0 < ϑ₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
          (Real.exp (-2 * ν₀ * |t|) * ϑ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
          obsGramian A C t (t + σ) ≤ (Real.exp (2 * ν₁ * |t|) * ϑ₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `HasNUCOGramianBoundsOn`. -/
alias hasNUCOGramianBoundsOn_def := hasNUCOGramianBoundsOn_iff

/-- Uniform-threshold two-sided nonuniform observability bound on `N(t, t + σ)` on `J ⊆ ℝ`. -/
def HasNUCOBackwardGramianBoundsOn (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ)
    (J : Set ℝ) : Prop :=
  ∃ ν₀ ν₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ ∃ ϱ₀ ϱ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϱ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϱ₁ σ) ∧
    ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
      (Real.exp (-2 * ν₀ * |t|) * ϱ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsBackwardGramian A C t (t + σ) ∧
      obsBackwardGramian A C t (t + σ) ≤ (Real.exp (2 * ν₁ * |t|) * ϱ₁ σ) • 1

@[simp, grind =]
theorem hasNUCOBackwardGramianBoundsOn_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ)
    (J : Set ℝ) :
    HasNUCOBackwardGramianBoundsOn A C J ↔
      ∃ ν₀ ν₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ ∃ ϱ₀ ϱ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϱ₀ σ) ∧
        (∀ σ ≥ 0, 0 < ϱ₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
          (Real.exp (-2 * ν₀ * |t|) * ϱ₀ σ) • (1 : Matrix ι ι ℝ) ≤
            obsBackwardGramian A C t (t + σ) ∧
          obsBackwardGramian A C t (t + σ) ≤ (Real.exp (2 * ν₁ * |t|) * ϱ₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `HasNUCOBackwardGramianBoundsOn`. -/
alias hasNUCOBackwardGramianBoundsOn_def := hasNUCOBackwardGramianBoundsOn_iff

/-- Uniform-threshold NUCO (repaired Def. 8) on `J ⊆ ℝ`. -/
def IsNUCOOn (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) : Prop :=
  ∃ ν₀ ν₁ νb₀ νb₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ νb₀ ∧ 0 ≤ νb₁ ∧
    ∃ ϑ₀ ϑ₁ ϱ₀ ϱ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϑ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϑ₁ σ) ∧
    (∀ σ ≥ 0, 0 < ϱ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϱ₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
      (Real.exp (-2 * ν₀ * |t|) * ϑ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
      obsGramian A C t (t + σ) ≤ (Real.exp (2 * ν₁ * |t|) * ϑ₁ σ) • 1 ∧
      (Real.exp (-2 * νb₀ * |t|) * ϱ₀ σ) • 1 ≤ obsBackwardGramian A C t (t + σ) ∧
      obsBackwardGramian A C t (t + σ) ≤ (Real.exp (2 * νb₁ * |t|) * ϱ₁ σ) • 1

@[simp, grind =]
theorem isNUCOOn_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsNUCOOn A C J ↔
      ∃ ν₀ ν₁ νb₀ νb₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ νb₀ ∧ 0 ≤ νb₁ ∧
        ∃ ϑ₀ ϑ₁ ϱ₀ ϱ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϑ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϑ₁ σ) ∧
        (∀ σ ≥ 0, 0 < ϱ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϱ₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
          (Real.exp (-2 * ν₀ * |t|) * ϑ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
          obsGramian A C t (t + σ) ≤ (Real.exp (2 * ν₁ * |t|) * ϑ₁ σ) • 1 ∧
          (Real.exp (-2 * νb₀ * |t|) * ϱ₀ σ) • 1 ≤ obsBackwardGramian A C t (t + σ) ∧
          obsBackwardGramian A C t (t + σ) ≤ (Real.exp (2 * νb₁ * |t|) * ϱ₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `IsNUCOOn`. -/
alias isNUCOOn_def := isNUCOOn_iff

/-- Equivalence between `IsNUCOOn` and the conjunction of `M` and `N` nonuniform bounds. -/
theorem isNUCOOn_iff_bounds (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsNUCOOn A C J ↔ HasNUCOGramianBoundsOn A C J ∧ HasNUCOBackwardGramianBoundsOn A C J := by
  constructor
  · rintro ⟨ν₀, ν₁, νb₀, νb₁, hν₀, hν₁, hνb₀, hνb₁, ϑ₀, ϑ₁, ϱ₀, ϱ₁, hϑ₀, hϑ₁, hϱ₀, hϱ₁,
      σ₀, hσ₀, h⟩
    exact ⟨⟨ν₀, ν₁, hν₀, hν₁, ϑ₀, ϑ₁, hϑ₀, hϑ₁, σ₀, hσ₀,
        fun t ht σ hσ ↦ ⟨(h t ht σ hσ).1, (h t ht σ hσ).2.1⟩⟩,
      ⟨νb₀, νb₁, hνb₀, hνb₁, ϱ₀, ϱ₁, hϱ₀, hϱ₁, σ₀, hσ₀,
        fun t ht σ hσ ↦ ⟨(h t ht σ hσ).2.2.1, (h t ht σ hσ).2.2.2⟩⟩⟩
  · rintro ⟨⟨ν₀, ν₁, hν₀, hν₁, ϑ₀, ϑ₁, hϑ₀, hϑ₁, σ₁, hσ₁, hM⟩,
      ⟨νb₀, νb₁, hνb₀, hνb₁, ϱ₀, ϱ₁, hϱ₀, hϱ₁, σ₂, hσ₂, hN⟩⟩
    refine ⟨ν₀, ν₁, νb₀, νb₁, hν₀, hν₁, hνb₀, hνb₁, ϑ₀, ϑ₁, ϱ₀, ϱ₁, hϑ₀, hϑ₁, hϱ₀, hϱ₁,
      max σ₁ σ₂, lt_of_lt_of_le hσ₁ (le_max_left _ _), fun t ht σ hσ ↦ ?_⟩
    have h1 := hM t ht σ ((le_max_left _ _).trans hσ)
    have h2 := hN t ht σ ((le_max_right _ _).trans hσ)
    exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Literal pointwise-threshold NUCC (Defs. 5 & 6), where `σ₀(t) > 0` may depend on `t ∈ J`. -/
def IsPointwiseNUCCOn (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) : Prop :=
  ∃ μ₀ μ₁ μt₀ μt₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μt₀ ∧ 0 ≤ μt₁ ∧
    ∃ α₀ α₁ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧ (∀ σ ≥ 0, 0 < α₁ σ) ∧
    (∀ σ ≥ 0, 0 < β₀ σ) ∧ (∀ σ ≥ 0, 0 < β₁ σ) ∧ ∀ t ∈ J, ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
      ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • 1 ∧
      (Real.exp (-2 * μt₀ * |t|) * β₀ σ) • 1 ≤ ctrlForwardGramian A B t (t + σ) ∧
      ctrlForwardGramian A B t (t + σ) ≤ (Real.exp (2 * μt₁ * |t|) * β₁ σ) • 1

@[simp, grind =]
theorem isPointwiseNUCCOn_iff (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsPointwiseNUCCOn A B J ↔
      ∃ μ₀ μ₁ μt₀ μt₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μt₀ ∧ 0 ≤ μt₁ ∧
        ∃ α₀ α₁ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧ (∀ σ ≥ 0, 0 < α₁ σ) ∧
        (∀ σ ≥ 0, 0 < β₀ σ) ∧ (∀ σ ≥ 0, 0 < β₁ σ) ∧ ∀ t ∈ J, ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ≥ σ₀,
          (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
          ctrlGramian A B t (t + σ) ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • 1 ∧
          (Real.exp (-2 * μt₀ * |t|) * β₀ σ) • 1 ≤ ctrlForwardGramian A B t (t + σ) ∧
          ctrlForwardGramian A B t (t + σ) ≤ (Real.exp (2 * μt₁ * |t|) * β₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `IsPointwiseNUCCOn`. -/
alias isPointwiseNUCCOn_def := isPointwiseNUCCOn_iff

/-- Literal pointwise-threshold NUCO (Def. 8), where `σ₀(t) > 0` may depend on `t ∈ J`. -/
def IsPointwiseNUCOOn (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) : Prop :=
  ∃ ν₀ ν₁ νb₀ νb₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ νb₀ ∧ 0 ≤ νb₁ ∧
    ∃ ϑ₀ ϑ₁ ϱ₀ ϱ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϑ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϑ₁ σ) ∧
    (∀ σ ≥ 0, 0 < ϱ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϱ₁ σ) ∧ ∀ t ∈ J, ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ≥ σ₀,
      (Real.exp (-2 * ν₀ * |t|) * ϑ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
      obsGramian A C t (t + σ) ≤ (Real.exp (2 * ν₁ * |t|) * ϑ₁ σ) • 1 ∧
      (Real.exp (-2 * νb₀ * |t|) * ϱ₀ σ) • 1 ≤ obsBackwardGramian A C t (t + σ) ∧
      obsBackwardGramian A C t (t + σ) ≤ (Real.exp (2 * νb₁ * |t|) * ϱ₁ σ) • 1

@[simp, grind =]
theorem isPointwiseNUCOOn_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsPointwiseNUCOOn A C J ↔
      ∃ ν₀ ν₁ νb₀ νb₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ νb₀ ∧ 0 ≤ νb₁ ∧
        ∃ ϑ₀ ϑ₁ ϱ₀ ϱ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϑ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϑ₁ σ) ∧
        (∀ σ ≥ 0, 0 < ϱ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϱ₁ σ) ∧ ∀ t ∈ J, ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ σ ≥ σ₀,
          (Real.exp (-2 * ν₀ * |t|) * ϑ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsGramian A C t (t + σ) ∧
          obsGramian A C t (t + σ) ≤ (Real.exp (2 * ν₁ * |t|) * ϑ₁ σ) • 1 ∧
          (Real.exp (-2 * νb₀ * |t|) * ϱ₀ σ) • 1 ≤ obsBackwardGramian A C t (t + σ) ∧
          obsBackwardGramian A C t (t + σ) ≤ (Real.exp (2 * νb₁ * |t|) * ϱ₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `IsPointwiseNUCOOn`. -/
alias isPointwiseNUCOOn_def := isPointwiseNUCOOn_iff

/-- Uniform-threshold NUCC implies literal pointwise-threshold NUCC. -/
theorem IsNUCCOn.isPointwiseNUCCOn {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ} {J : Set ℝ}
    (h : IsNUCCOn A B J) : IsPointwiseNUCCOn A B J := by
  obtain ⟨μ₀, μ₁, μt₀, μt₁, hμ₀, hμ₁, hμt₀, hμt₁, α₀, α₁, β₀, β₁, hα₀, hα₁, hβ₀, hβ₁,
    σ₀, hσ₀, hbd⟩ := h
  exact ⟨μ₀, μ₁, μt₀, μt₁, hμ₀, hμ₁, hμt₀, hμt₁, α₀, α₁, β₀, β₁, hα₀, hα₁, hβ₀, hβ₁,
    fun t ht ↦ ⟨σ₀, hσ₀, hbd t ht⟩⟩

/-- Uniform-threshold NUCO implies literal pointwise-threshold NUCO. -/
theorem IsNUCOOn.isPointwiseNUCOOn {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ} {J : Set ℝ}
    (h : IsNUCOOn A C J) : IsPointwiseNUCOOn A C J := by
  obtain ⟨ν₀, ν₁, νb₀, νb₁, hν₀, hν₁, hνb₀, hνb₁, ϑ₀, ϑ₁, ϱ₀, ϱ₁, hϑ₀, hϑ₁, hϱ₀, hϱ₁,
    σ₀, hσ₀, hbd⟩ := h
  exact ⟨ν₀, ν₁, νb₀, νb₁, hν₀, hν₁, hνb₀, hνb₁, ϑ₀, ϑ₁, ϱ₀, ϱ₁, hϑ₀, hϑ₁, hϱ₀, hϱ₁,
    fun t ht ↦ ⟨σ₀, hσ₀, hbd t ht⟩⟩

/-- Backward-window uniform-threshold NUCC on `J ⊆ ℝ`, using windows `[t - σ, t]` (Remark 5). -/
def IsBackwardNUCCOn (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) : Prop :=
  ∃ μ₀ μ₁ μt₀ μt₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μt₀ ∧ 0 ≤ μt₁ ∧
    ∃ α₀ α₁ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧ (∀ σ ≥ 0, 0 < α₁ σ) ∧
    (∀ σ ≥ 0, 0 < β₀ σ) ∧ (∀ σ ≥ 0, 0 < β₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
      (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B (t - σ) t ∧
      ctrlGramian A B (t - σ) t ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • 1 ∧
      (Real.exp (-2 * μt₀ * |t|) * β₀ σ) • 1 ≤ ctrlForwardGramian A B (t - σ) t ∧
      ctrlForwardGramian A B (t - σ) t ≤ (Real.exp (2 * μt₁ * |t|) * β₁ σ) • 1

@[simp, grind =]
theorem isBackwardNUCCOn_iff (A : ℝ → Matrix ι ι ℝ) (B : ℝ → Matrix ι κ ℝ) (J : Set ℝ) :
    IsBackwardNUCCOn A B J ↔
      ∃ μ₀ μ₁ μt₀ μt₁ : ℝ, 0 ≤ μ₀ ∧ 0 ≤ μ₁ ∧ 0 ≤ μt₀ ∧ 0 ≤ μt₁ ∧
        ∃ α₀ α₁ β₀ β₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < α₀ σ) ∧ (∀ σ ≥ 0, 0 < α₁ σ) ∧
        (∀ σ ≥ 0, 0 < β₀ σ) ∧ (∀ σ ≥ 0, 0 < β₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
          (Real.exp (-2 * μ₀ * |t|) * α₀ σ) • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B (t - σ) t ∧
          ctrlGramian A B (t - σ) t ≤ (Real.exp (2 * μ₁ * |t|) * α₁ σ) • 1 ∧
          (Real.exp (-2 * μt₀ * |t|) * β₀ σ) • 1 ≤ ctrlForwardGramian A B (t - σ) t ∧
          ctrlForwardGramian A B (t - σ) t ≤ (Real.exp (2 * μt₁ * |t|) * β₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `IsBackwardNUCCOn`. -/
alias isBackwardNUCCOn_def := isBackwardNUCCOn_iff

/-- Backward-window uniform-threshold NUCO on `J ⊆ ℝ`, using windows `[t - σ, t]` (Remark 5). -/
def IsBackwardNUCOOn (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) : Prop :=
  ∃ ν₀ ν₁ νb₀ νb₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ νb₀ ∧ 0 ≤ νb₁ ∧
    ∃ ϑ₀ ϑ₁ ϱ₀ ϱ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϑ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϑ₁ σ) ∧
    (∀ σ ≥ 0, 0 < ϱ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϱ₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
      (Real.exp (-2 * ν₀ * |t|) * ϑ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsGramian A C (t - σ) t ∧
      obsGramian A C (t - σ) t ≤ (Real.exp (2 * ν₁ * |t|) * ϑ₁ σ) • 1 ∧
      (Real.exp (-2 * νb₀ * |t|) * ϱ₀ σ) • 1 ≤ obsBackwardGramian A C (t - σ) t ∧
      obsBackwardGramian A C (t - σ) t ≤ (Real.exp (2 * νb₁ * |t|) * ϱ₁ σ) • 1

@[simp, grind =]
theorem isBackwardNUCOOn_iff (A : ℝ → Matrix ι ι ℝ) (C : ℝ → Matrix μ ι ℝ) (J : Set ℝ) :
    IsBackwardNUCOOn A C J ↔
      ∃ ν₀ ν₁ νb₀ νb₁ : ℝ, 0 ≤ ν₀ ∧ 0 ≤ ν₁ ∧ 0 ≤ νb₀ ∧ 0 ≤ νb₁ ∧
        ∃ ϑ₀ ϑ₁ ϱ₀ ϱ₁ : ℝ → ℝ, (∀ σ ≥ 0, 0 < ϑ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϑ₁ σ) ∧
        (∀ σ ≥ 0, 0 < ϱ₀ σ) ∧ (∀ σ ≥ 0, 0 < ϱ₁ σ) ∧ ∃ σ₀ : ℝ, 0 < σ₀ ∧ ∀ t ∈ J, ∀ σ ≥ σ₀,
          (Real.exp (-2 * ν₀ * |t|) * ϑ₀ σ) • (1 : Matrix ι ι ℝ) ≤ obsGramian A C (t - σ) t ∧
          obsGramian A C (t - σ) t ≤ (Real.exp (2 * ν₁ * |t|) * ϑ₁ σ) • 1 ∧
          (Real.exp (-2 * νb₀ * |t|) * ϱ₀ σ) • 1 ≤ obsBackwardGramian A C (t - σ) t ∧
          obsBackwardGramian A C (t - σ) t ≤ (Real.exp (2 * νb₁ * |t|) * ϱ₁ σ) • 1 := Iff.rfl

/-- Definitional unfolding of `IsBackwardNUCOOn`. -/
alias isBackwardNUCOOn_def := isBackwardNUCOOn_iff

/-- Uniform complete controllability on `univ`, `Ici c`, or `Iic c` implies uniform-threshold NUCC
(with zero exponents). -/
theorem IsUCCOn.isNUCCOn [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    (hucc : IsUCCOn A B J) : IsNUCCOn A B J := by
  obtain ⟨σ₀, hucc_at⟩ := (isUCCOn_iff_exists_isUCCOnAt A B J).mp hucc
  have hσ₀ : 0 < σ₀ := ((isUCCOnAt_def A B J σ₀).mp hucc_at).1
  have hex : ∀ σ : ℝ, ∃ q : (ℝ × ℝ) × (ℝ × ℝ),
      0 < q.1.1 ∧ 0 < q.1.2 ∧ 0 < q.2.1 ∧ 0 < q.2.2 ∧
      (σ₀ ≤ σ → ∀ t ∈ J,
        q.1.1 • (1 : Matrix ι ι ℝ) ≤ ctrlGramian A B t (t + σ) ∧
        ctrlGramian A B t (t + σ) ≤ q.1.2 • 1 ∧
        q.2.1 • 1 ≤ ctrlForwardGramian A B t (t + σ) ∧
        ctrlForwardGramian A B t (t + σ) ≤ q.2.2 • 1) := by
    intro σ
    by_cases hσ : σ₀ ≤ σ
    · obtain ⟨_, a₀, ha₀, a₁, ha₁, b₀, hb₀, b₁, hb₁, hbd⟩ :=
        (isUCCOnAt_def A B J σ).mp (proposition_1_ucc_mono_sigma hA hB hJ_cases hucc_at hσ)
      exact ⟨((a₀, a₁), (b₀, b₁)), ha₀, ha₁, hb₀, hb₁, fun _ ↦ hbd⟩
    · exact ⟨((1, 1), (1, 1)), zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one,
        fun h ↦ absurd h hσ⟩
  choose q hq1 hq2 hq3 hq4 hqbd using hex
  refine ⟨0, 0, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl,
    fun σ ↦ (q σ).1.1, fun σ ↦ (q σ).1.2, fun σ ↦ (q σ).2.1, fun σ ↦ (q σ).2.2,
    fun σ _ ↦ hq1 σ, fun σ _ ↦ hq2 σ, fun σ _ ↦ hq3 σ, fun σ _ ↦ hq4 σ,
    σ₀, hσ₀, fun t ht σ hσ ↦ ?_⟩
  simpa only [mul_zero, zero_mul, Real.exp_zero, one_mul] using hqbd σ hσ t ht

/-- Pointwise NUCC implies complete controllability on any `J ⊆ ℝ`. -/
theorem IsPointwiseNUCCOn.isCompletelyControllableOn [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} (h : IsPointwiseNUCCOn A B J) : IsCompletelyControllableOn A B J := by
  obtain ⟨μ₀, _, _, _, _, _, _, _, α₀, _, _, _, hα₀, _, _, _, hbd⟩ := h
  rw [isCompletelyControllableOn_def]
  intro t ht
  obtain ⟨σ₀, hσ₀, hσ⟩ := hbd t ht
  rw [controllableAt_iff_exists_posDef_ctrlGramian hA hB t]
  exact ⟨t + σ₀, by linarith, Matrix.posDef_of_smul_one_le
    (mul_pos (Real.exp_pos _) (hα₀ σ₀ hσ₀.le)) (hσ σ₀ le_rfl).1⟩

/-- Uniform-threshold NUCC implies complete controllability on any `J ⊆ ℝ`. -/
theorem IsNUCCOn.isCompletelyControllableOn [DecidableEq κ]
    {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} (h : IsNUCCOn A B J) : IsCompletelyControllableOn A B J :=
  h.isPointwiseNUCCOn.isCompletelyControllableOn hA hB

/-- Pointwise NUCO implies complete observability on any `J ⊆ ℝ`. -/
theorem IsPointwiseNUCOOn.isCompletelyObservableOn {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    {J : Set ℝ} (h : IsPointwiseNUCOOn A C J) : IsCompletelyObservableOn A C J := by
  obtain ⟨ν₀, _, _, _, _, _, _, _, ϑ₀, _, _, _, hϑ₀, _, _, _, hbd⟩ := h
  rw [isCompletelyObservableOn_def]
  intro t ht
  obtain ⟨σ₀, hσ₀, hσ⟩ := hbd t ht
  rw [observableAt_def]
  exact ⟨t + σ₀, by linarith, Matrix.posDef_of_smul_one_le
    (mul_pos (Real.exp_pos _) (hϑ₀ σ₀ hσ₀.le)) (hσ σ₀ le_rfl).1⟩

/-- Remark 4: uniform-threshold NUCO implies complete observability on any
`J ⊆ ℝ`. -/
theorem IsNUCOOn.isCompletelyObservableOn {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    {J : Set ℝ} (h : IsNUCOOn A C J) : IsCompletelyObservableOn A C J :=
  h.isPointwiseNUCOOn.isCompletelyObservableOn

end NonuniformDefinitions

/-! ### 4. Lemma 1, Theorems 1–2, Theorems 5–7, and Figure 1 -/

section MainTheorems

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι]

/-- Antitonicity of `ctrlForwardGramian` in the left endpoint: `a₁ ≤ a₂ → K(a₂, b) ≤ K(a₁, b)`.
-/
lemma ctrlForwardGramian_mono_left [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {a₁ a₂ b : ℝ} (ha : a₁ ≤ a₂) :
    ctrlForwardGramian A B a₂ b ≤ ctrlForwardGramian A B a₁ b := by
  rw [← ctrlGramianAt_self_right hA hB a₂ b, ← ctrlGramianAt_self_right hA hB a₁ b]
  exact ctrlGramianAt_mono_domain hA hB b ha le_rfl

private lemma mapsBoundedToBounded_comp_ceil_div (f : ℕ → ℝ) {σ₀ : ℝ} (hσ₀ : 0 < σ₀) :
    MapsBoundedToBounded (fun r ↦ f (Nat.ceil (r / σ₀) + 1)) := by
  rw [mapsBoundedToBounded_def]
  intro R _
  let s : Finset ℕ := Finset.range (Nat.ceil (R / σ₀) + 2)
  have hs : s.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  refine ⟨s.sup' hs f, ?_⟩
  rintro y ⟨r, hr, rfl⟩
  exact Finset.le_sup' f (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.add_le_add_right
    (Nat.ceil_mono (div_le_div_of_nonneg_right hr.2 hσ₀.le)) 1)))

private lemma sqrt_exp_ratio (a b c d x : ℝ) :
    Real.sqrt ((Real.exp (2 * a * x) * c) / (Real.exp (-2 * b * x) * d)) =
      Real.exp ((a + b) * x) * Real.sqrt (c / d) := by
  have hrew : (Real.exp (2 * a * x) * c) / (Real.exp (-2 * b * x) * d) =
      (Real.exp ((a + b) * x)) ^ 2 * (c / d) := by
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_mul_comm, ← Real.exp_sub]; congr 2; ring
  rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]

/-- Lemma 1: On `J = univ`, `J = Ici c`, or `J = Iic c`, nonuniform
complete controllability implies the nonuniform Kalman property. -/
theorem lemma_1_nucc_kalman [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    (hnucc : IsNUCCOn A B J) : HasNonuniformKalmanOn A J := by
  obtain ⟨μ₀, μ₁, _, μt₁, hμ₀, hμ₁, _, hμt₁, α₀, α₁, _, β₁, hα₀, hα₁, _, hβ₁,
    σ₀, hσ₀, hJ⟩ := hnucc
  let kOf : ℝ → ℕ := fun h ↦ Nat.ceil (h / σ₀) + 1
  let C₁ : ℝ → ℝ := fun h ↦
    Real.sqrt (Real.exp (2 * μ₁ * h) * α₁ ((kOf h : ℝ) * σ₀) / α₀ σ₀)
  let C₂ : ℕ → ℝ := fun k ↦ Real.sqrt (β₁ ((k : ℝ) * σ₀) / α₀ σ₀)
  have hC₁_pos : ∀ h ≥ 0, 0 < C₁ h := fun h _ ↦
    Real.sqrt_pos.mpr (div_pos (mul_pos (Real.exp_pos _)
      (hα₁ _ (mul_nonneg (Nat.cast_nonneg _) hσ₀.le))) (hα₀ σ₀ hσ₀.le))
  have hC₁_bdd : MapsBoundedToBounded C₁ := by
    have hmul := mapsBoundedToBounded_mul_nonneg
      (mapsBoundedToBounded_of_monotone (α := fun r ↦ Real.exp (2 * μ₁ * r)) fun _ _ h ↦
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left h (by linarith)))
      (mapsBoundedToBounded_comp_ceil_div (fun k ↦ α₁ ((k : ℝ) * σ₀) / α₀ σ₀) hσ₀)
      (fun _ _ ↦ (Real.exp_pos _).le)
      (fun r _ ↦ div_nonneg (hα₁ _ (mul_nonneg (Nat.cast_nonneg _) hσ₀.le)).le
        (hα₀ σ₀ hσ₀.le).le)
    rw [mapsBoundedToBounded_def] at hmul ⊢
    intro R hR
    obtain ⟨M, hM⟩ := hmul R hR
    refine ⟨Real.sqrt M, ?_⟩
    rintro y ⟨r, hr, rfl⟩
    exact Real.sqrt_le_sqrt (by simpa only [mul_div_assoc] using hM ⟨r, hr, rfl⟩)
  have hback : ∀ t ∈ J, ∀ τ ∈ J, t ≤ τ →
      ‖transitionMatrix A t τ‖ ≤ Real.exp ((μ₁ + μ₀) * |τ|) * C₁ (τ - t) := by
    intro t ht τ hτ htτ
    let h := τ - t; let k := kOf h
    have hk_ge : σ₀ ≤ (k : ℝ) * σ₀ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_pos (Nat.ceil (h / σ₀))
      nlinarith
    have hτ_le : τ + σ₀ ≤ t + (k : ℝ) * σ₀ := by
      have hceil : h ≤ (Nat.ceil (h / σ₀) : ℝ) * σ₀ := (div_le_iff₀ hσ₀).mp (Nat.le_ceil _)
      have hk_eq : (k : ℝ) * σ₀ = (Nat.ceil (h / σ₀) : ℝ) * σ₀ + σ₀ := by
        simp only [k, kOf, Nat.cast_add, Nat.cast_one]; ring
      linarith
    have hPWP_le_W : transitionMatrix A t τ * ctrlGramian A B τ (τ + σ₀) *
          (transitionMatrix A t τ)ᵀ ≤ ctrlGramian A B t (t + (k : ℝ) * σ₀) := by
      refine (loewner_mul_transpose_mono
        (ctrlGramian_mono_right hA hB hτ_le) (transitionMatrix A t τ)).trans ?_
      rw [Matrix.le_iff, ctrlGramian_add hA hB t τ (t + (k : ℝ) * σ₀), add_sub_cancel_right]
      exact posSemidef_ctrlGramian hA hB htτ
    have htri : |t| ≤ |τ| + h := by
      have := abs_sub_abs_le_abs_sub t τ
      rw [abs_of_nonpos (sub_nonpos.mpr htτ)] at this; linarith
    have hW_hi : ctrlGramian A B t (t + (k : ℝ) * σ₀) ≤
        (Real.exp (2 * μ₁ * |τ|) * (Real.exp (2 * μ₁ * h) * α₁ ((k : ℝ) * σ₀))) •
          (1 : Matrix ι ι ℝ) := by
      refine (hJ t ht ((k : ℝ) * σ₀) hk_ge).2.1.trans
        (smul_le_smul_of_nonneg_right ?_ Matrix.PosSemidef.one.nonneg)
      rw [← mul_assoc, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
        (hα₁ _ (by linarith)).le
    have hsand := l2_opNorm_le_of_congruence_sandwich
      (mul_pos (Real.exp_pos _) (hα₀ σ₀ hσ₀.le))
      (mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hα₁ _ (by linarith)).le))
      (hJ τ hτ σ₀ le_rfl).1 (hPWP_le_W.trans hW_hi)
    rwa [sqrt_exp_ratio] at hsand
  have hstep : ∀ u ∈ J, ∀ k : ℕ, 1 ≤ k →
      ‖transitionMatrix A (u + (k : ℝ) * σ₀) u‖ ≤ Real.exp ((μt₁ + μ₀) * |u|) * C₂ k := by
    intro u hu k hk
    have hk_ge : σ₀ ≤ (k : ℝ) * σ₀ := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      nlinarith
    have hW_lo : (Real.exp (-2 * μ₀ * |u|) * α₀ σ₀) • (1 : Matrix ι ι ℝ) ≤
        ctrlGramian A B u (u + (k : ℝ) * σ₀) :=
      (hJ u hu σ₀ le_rfl).1.trans (ctrlGramian_mono_right hA hB (by linarith))
    have hK_hi : transitionMatrix A (u + (k : ℝ) * σ₀) u * ctrlGramian A B u (u + (k : ℝ) * σ₀) *
          (transitionMatrix A (u + (k : ℝ) * σ₀) u)ᵀ ≤
        (Real.exp (2 * μt₁ * |u|) * β₁ ((k : ℝ) * σ₀)) • (1 : Matrix ι ι ℝ) := by
      simpa only [← ctrlForwardGramian_def] using (hJ u hu ((k : ℝ) * σ₀) hk_ge).2.2.2
    have hsand := l2_opNorm_le_of_congruence_sandwich
      (mul_pos (Real.exp_pos _) (hα₀ σ₀ hσ₀.le))
      (mul_nonneg (Real.exp_pos _).le (hβ₁ _ (by linarith)).le) hW_lo hK_hi
    rwa [sqrt_exp_ratio] at hsand
  obtain ⟨M₀, hM₀⟩ := (mapsBoundedToBounded_def C₁).mp hC₁_bdd (2 * σ₀) (by linarith)
  let M₁ : ℝ := max M₀ 1
  have hM₁_pos : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC₁_le_M₁ : ∀ r ∈ Icc 0 (2 * σ₀), C₁ r ≤ M₁ := fun r hr ↦
    (hM₀ ⟨r, hr, rfl⟩).trans (le_max_left _ _)
  let μmax : ℝ := max (μ₁ + μ₀) (μt₁ + μ₀)
  let ν : ℝ := μ₁ + μt₁ + 2 * μ₀ + 1
  let α : ℝ → ℝ := fun r ↦
    max (C₁ r) (Real.exp (μmax * ((kOf r : ℝ) * σ₀)) * M₁ * C₂ (kOf r))
  refine ⟨ν, by positivity, α, fun r hr ↦ (hC₁_pos r hr).trans_le (le_max_left _ _),
    mapsBoundedToBounded_max hC₁_bdd
      (mapsBoundedToBounded_comp_ceil_div
        (fun k ↦ Real.exp (μmax * ((k : ℝ) * σ₀)) * M₁ * C₂ k) hσ₀),
    fun t ht τ hτ ↦ ?_⟩
  rcases le_total t τ with htτ | hτt
  · have habs : |t - τ| = τ - t := by rw [abs_of_nonpos (sub_nonpos.mpr htτ)]; ring
    rw [habs]
    exact (hback t ht τ hτ htτ).trans (mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
      (le_max_left _ _) (hC₁_pos _ (sub_nonneg.mpr htτ)).le (Real.exp_pos _).le)
  · let h := t - τ; let k := kOf h
    have hh : 0 ≤ h := sub_nonneg.mpr hτt
    have habs : |t - τ| = h := abs_of_nonneg hh
    have hk1 : 1 ≤ k := Nat.succ_pos _
    have hk_eq : (k : ℝ) * σ₀ = (Nat.ceil (h / σ₀) : ℝ) * σ₀ + σ₀ := by
      simp only [k, kOf, Nat.cast_add, Nat.cast_one]; ring
    have hh_le_k : h ≤ (k : ℝ) * σ₀ := by
      have := (div_le_iff₀ hσ₀).mp (Nat.le_ceil (h / σ₀)); linarith
    have hk_sub_le : (k : ℝ) * σ₀ - h ≤ 2 * σ₀ := by
      have hlt : (Nat.ceil (h / σ₀) : ℝ) < h / σ₀ + 1 := Nat.ceil_lt_add_one (div_nonneg hh hσ₀.le)
      have hmul := mul_lt_mul_of_pos_right hlt hσ₀
      rw [add_mul, one_mul, div_mul_cancel₀ _ hσ₀.ne'] at hmul; linarith
    have hrem_mem : (k : ℝ) * σ₀ - h ∈ Icc 0 (2 * σ₀) := ⟨by linarith, hk_sub_le⟩
    have hright : τ + (k : ℝ) * σ₀ ∈ J → ‖transitionMatrix A t τ‖ ≤
        Real.exp ((μ₁ + μt₁ + 2 * μ₀) * |τ|) *
          (Real.exp (μmax * ((k : ℝ) * σ₀)) * M₁ * C₂ k) := by
      intro hw_mem
      let w := τ + (k : ℝ) * σ₀
      have hw_abs : |w| ≤ |τ| + (k : ℝ) * σ₀ :=
        (abs_add_le τ ((k : ℝ) * σ₀)).trans_eq
          (by rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg k) hσ₀.le)])
      have h1 : ‖transitionMatrix A t w‖ ≤
          Real.exp ((μ₁ + μ₀) * |τ|) * Real.exp (μmax * ((k : ℝ) * σ₀)) * M₁ := by
        have hb := hback t ht w hw_mem (by dsimp only [w, h] at *; linarith)
        rw [show w - t = (k : ℝ) * σ₀ - h by dsimp only [w, h]; ring] at hb
        have hexp : Real.exp ((μ₁ + μ₀) * |w|) ≤
            Real.exp ((μ₁ + μ₀) * |τ|) * Real.exp (μmax * ((k : ℝ) * σ₀)) := by
          rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by
            have : μ₁ + μ₀ ≤ μmax := le_max_left _ _
            nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hσ₀.le])
        exact hb.trans (mul_le_mul hexp (hC₁_le_M₁ _ hrem_mem)
          (Real.sqrt_nonneg _) (by positivity))
      rw [← transitionMatrix_mul hA t w τ]
      calc ‖transitionMatrix A t w * transitionMatrix A w τ‖
          ≤ ‖transitionMatrix A t w‖ * ‖transitionMatrix A w τ‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (Real.exp ((μ₁ + μ₀) * |τ|) * Real.exp (μmax * ((k : ℝ) * σ₀)) * M₁) *
              (Real.exp ((μt₁ + μ₀) * |τ|) * C₂ k) :=
          mul_le_mul h1 (hstep τ hτ k hk1) (norm_nonneg _) (by positivity)
        _ = Real.exp ((μ₁ + μt₁ + 2 * μ₀) * |τ|) *
              (Real.exp (μmax * ((k : ℝ) * σ₀)) * M₁ * C₂ k) := by
          rw [show (μ₁ + μt₁ + 2 * μ₀) * |τ| = (μ₁ + μ₀) * |τ| + (μt₁ + μ₀) * |τ| by ring,
            Real.exp_add]; ring
    have hprod_bound : ‖transitionMatrix A t τ‖ ≤
        Real.exp ((μ₁ + μt₁ + 2 * μ₀) * |τ|) *
          (Real.exp (μmax * ((k : ℝ) * σ₀)) * M₁ * C₂ k) := by
      rcases hJ_cases with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
      · exact hright trivial
      · exact hright (show c ≤ τ + (k : ℝ) * σ₀ by
          linarith [show c ≤ τ from hτ, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hσ₀.le])
      · let u := t - (k : ℝ) * σ₀
        have hu_mem : u ∈ Iic c := show t - (k : ℝ) * σ₀ ≤ c by
          linarith [show t ≤ c from ht, mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hσ₀.le]
        have hτu : τ - u = (k : ℝ) * σ₀ - h := by dsimp only [u, h]; ring
        have hu_abs : |u| ≤ |τ| + (k : ℝ) * σ₀ := by
          have := abs_sub_abs_le_abs_sub u τ
          rw [abs_sub_comm u τ, hτu, abs_of_nonneg (sub_nonneg.mpr hh_le_k)] at this; linarith
        have h1 : ‖transitionMatrix A t u‖ ≤
            Real.exp ((μt₁ + μ₀) * |τ|) * Real.exp (μmax * ((k : ℝ) * σ₀)) * C₂ k := by
          have hs := hstep u hu_mem k hk1
          rw [show u + (k : ℝ) * σ₀ = t by dsimp only [u]; ring] at hs
          have hexp : Real.exp ((μt₁ + μ₀) * |u|) ≤
              Real.exp ((μt₁ + μ₀) * |τ|) * Real.exp (μmax * ((k : ℝ) * σ₀)) := by
            rw [← Real.exp_add]
            exact Real.exp_le_exp.mpr (by
              have : μt₁ + μ₀ ≤ μmax := le_max_right _ _
              nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hσ₀.le])
          exact hs.trans (mul_le_mul_of_nonneg_right hexp (Real.sqrt_nonneg _))
        have h2 : ‖transitionMatrix A u τ‖ ≤ Real.exp ((μ₁ + μ₀) * |τ|) * M₁ := by
          have hb := hback u hu_mem τ hτ (by dsimp only [u, h] at *; linarith)
          rw [hτu] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left (hC₁_le_M₁ _ hrem_mem) (Real.exp_pos _).le)
        rw [← transitionMatrix_mul hA t u τ]
        calc ‖transitionMatrix A t u * transitionMatrix A u τ‖
            ≤ ‖transitionMatrix A t u‖ * ‖transitionMatrix A u τ‖ := Matrix.l2_opNorm_mul _ _
          _ ≤ (Real.exp ((μt₁ + μ₀) * |τ|) * Real.exp (μmax * ((k : ℝ) * σ₀)) * C₂ k) *
                (Real.exp ((μ₁ + μ₀) * |τ|) * M₁) :=
            mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
          _ = Real.exp ((μ₁ + μt₁ + 2 * μ₀) * |τ|) *
                (Real.exp (μmax * ((k : ℝ) * σ₀)) * M₁ * C₂ k) := by
            rw [show (μ₁ + μt₁ + 2 * μ₀) * |τ| = (μ₁ + μ₀) * |τ| + (μt₁ + μ₀) * |τ| by ring,
              Real.exp_add]; ring
    rw [habs]
    exact hprod_bound.trans (mul_le_mul
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)))
      (le_max_right _ _) (by positivity) (Real.exp_pos _).le)

/-- Nonuniform shift norm bound for `Φ_A(t + σ, t)` and `Φ_A(t, t + σ)` on `univ`, `Ici c`, or
`Iic c` under the nonuniform Kalman property. -/
lemma nub_transitionMatrix_shift_on_cases {A : ℝ → Matrix ι ι ℝ}
    (hA : IsLocallyBoundedMeasurable A)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    (hkal : HasNonuniformKalmanOn A J) :
    ∃ ν : ℝ, 0 < ν ∧ ∃ M : ℝ → ℝ, (∀ σ ≥ 0, 0 < M σ) ∧ ∀ σ ≥ 0, ∀ t ∈ J,
      ‖transitionMatrix A (t + σ) t‖ ≤ Real.exp (ν * |t|) * M σ ∧
      ‖transitionMatrix A t (t + σ)‖ ≤ Real.exp (ν * |t|) * M σ := by
  obtain ⟨ν, hν, γ, hγ_pos, _, hbd⟩ := hkal
  have hshift_in : ∀ {σ t : ℝ}, 0 ≤ σ → t ∈ J → t + σ ∈ J →
      ‖transitionMatrix A (t + σ) t‖ ≤ Real.exp (ν * |t|) * (Real.exp (ν * σ) * γ σ) ∧
      ‖transitionMatrix A t (t + σ)‖ ≤ Real.exp (ν * |t|) * (Real.exp (ν * σ) * γ σ) := by
    intro σ t hσ ht htσ
    have h1 := hbd (t + σ) htσ t ht
    have h2 := hbd t ht (t + σ) htσ
    simp only [add_sub_cancel_left, sub_add_cancel_left, abs_neg, abs_of_nonneg hσ] at h1 h2
    have hexp1 : 1 ≤ Real.exp (ν * σ) := Real.one_le_exp (mul_nonneg hν.le hσ)
    have htri : |t + σ| ≤ |t| + σ := (abs_add_le t σ).trans (by rw [abs_of_nonneg hσ])
    refine ⟨h1.trans ?_, h2.trans ?_⟩
    · have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hexp1 (hγ_pos σ hσ).le) (Real.exp_pos (ν * |t|)).le
      linarith
    · calc Real.exp (ν * |t + σ|) * γ σ
          ≤ Real.exp (ν * (|t| + σ)) * γ σ := mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htri hν.le)) (hγ_pos σ hσ).le
        _ = Real.exp (ν * |t|) * (Real.exp (ν * σ) * γ σ) := by
          rw [mul_add, Real.exp_add, mul_assoc]
  rcases hJ_cases with rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩
  · exact ⟨ν, hν, fun σ ↦ Real.exp (ν * σ) * γ σ,
      fun σ hσ ↦ mul_pos (Real.exp_pos _) (hγ_pos σ hσ),
      fun σ hσ t _ ↦ hshift_in hσ trivial trivial⟩
  · exact ⟨ν, hν, fun σ ↦ Real.exp (ν * σ) * γ σ,
      fun σ hσ ↦ mul_pos (Real.exp_pos _) (hγ_pos σ hσ),
      fun σ hσ t ht ↦ hshift_in hσ ht (show c ≤ t + σ by linarith [show c ≤ t from ht])⟩
  · choose Mloc hMloc1 hMloc using fun σ : ℝ ↦
      exists_bound_transitionMatrix_Icc hA (c - σ) (c + σ)
    refine ⟨ν, hν, fun σ ↦ max (Real.exp (ν * σ) * γ σ) (Mloc σ),
      fun σ hσ ↦ (mul_pos (Real.exp_pos _) (hγ_pos σ hσ)).trans_le (le_max_left _ _),
      fun σ hσ t ht ↦ ?_⟩
    rcases le_or_gt (t + σ) c with htσ | htσ
    · have hin := hshift_in hσ ht htσ
      exact ⟨hin.1.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le),
        hin.2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)⟩
    · have ht_le : t ≤ c := ht
      have ht_mem : t ∈ Icc (c - σ) (c + σ) := ⟨by linarith, by linarith⟩
      have htσ_mem : t + σ ∈ Icc (c - σ) (c + σ) := ⟨by linarith, by linarith⟩
      have hexp : 1 ≤ Real.exp (ν * |t|) := Real.one_le_exp (mul_nonneg hν.le (abs_nonneg _))
      have hle_max : Mloc σ ≤ Real.exp (ν * |t|) * max (Real.exp (ν * σ) * γ σ) (Mloc σ) := by
        have := mul_le_mul hexp (le_max_right (Real.exp (ν * σ) * γ σ) (Mloc σ))
          (by linarith [hMloc1 σ]) (Real.exp_pos _).le
        linarith
      exact ⟨(hMloc σ (t + σ) htσ_mem t ht_mem).trans hle_max,
        (hMloc σ t ht_mem (t + σ) htσ_mem).trans hle_max⟩

private lemma nucc_congruence_transfer {P Q X : Matrix ι ι ℝ} {μ₀ μ₁ ν f₀ f₁ M t : ℝ}
    (hf₀ : 0 < f₀) (hf₁ : 0 < f₁) (hM : 0 < M) (hX : X.IsHermitian)
    (hlo : (Real.exp (-2 * μ₀ * |t|) * f₀) • (1 : Matrix ι ι ℝ) ≤ X)
    (hhi : X ≤ (Real.exp (2 * μ₁ * |t|) * f₁) • 1) (hPQ : P * Q = 1)
    (hP : ‖P‖ ≤ Real.exp (ν * |t|) * M) (hQ : ‖Q‖ ≤ Real.exp (ν * |t|) * M) :
    (Real.exp (-2 * (μ₀ + ν) * |t|) * (f₀ / M ^ 2)) • (1 : Matrix ι ι ℝ) ≤ P * X * Pᵀ ∧
      P * X * Pᵀ ≤ (Real.exp (2 * (μ₁ + ν) * |t|) * (f₁ * M ^ 2)) • 1 := by
  have hcongr := congruence_sandwich_of_l2_opNorm (mul_nonneg (Real.exp_pos _).le hf₀.le)
    (mul_nonneg (Real.exp_pos _).le hf₁.le) (mul_pos (Real.exp_pos _) hM)
    hX hlo hhi hPQ hP hQ
  have hlo_eq : (Real.exp (-2 * μ₀ * |t|) * f₀) / (Real.exp (ν * |t|) * M) ^ 2 =
      Real.exp (-2 * (μ₀ + ν) * |t|) * (f₀ / M ^ 2) := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_mul_comm, ← Real.exp_sub]
    congr 2; ring
  have hhi_eq : (Real.exp (2 * μ₁ * |t|) * f₁) * (Real.exp (ν * |t|) * M) ^ 2 =
      Real.exp (2 * (μ₁ + ν) * |t|) * (f₁ * M ^ 2) := by
    rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    have hmul : Real.exp (2 * μ₁ * |t|) * Real.exp (2 * (ν * |t|)) =
        Real.exp (2 * (μ₁ + ν) * |t|) := by rw [← Real.exp_add]; congr 1; ring
    linear_combination (f₁ * M ^ 2) * hmul
  rwa [hlo_eq, hhi_eq] at hcongr

/-- Theorem 2: On `J = univ`, `J = Ici c`, or `J = Iic c`, any two of
`HasNUCCGramianBoundsOn`, `HasNUCCForwardGramianBoundsOn`, and `HasNonuniformKalmanOn` imply the
third. -/
theorem theorem_2_nucc_iff [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c)) :
    ((HasNUCCGramianBoundsOn A B J ∧ HasNUCCForwardGramianBoundsOn A B J →
        HasNonuniformKalmanOn A J) ∧
      (HasNUCCGramianBoundsOn A B J ∧ HasNonuniformKalmanOn A J →
        HasNUCCForwardGramianBoundsOn A B J) ∧
      (HasNUCCForwardGramianBoundsOn A B J ∧ HasNonuniformKalmanOn A J →
        HasNUCCGramianBoundsOn A B J)) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hW, hK⟩
    exact lemma_1_nucc_kalman hA hB hJ_cases ((isNUCCOn_iff_bounds A B J).mpr ⟨hW, hK⟩)
  · rintro ⟨⟨μ₀, μ₁, hμ₀, hμ₁, α₀, α₁, hα₀, hα₁, σ₀, hσ₀, hW⟩, hkal⟩
    obtain ⟨ν, hν, M, hM_pos, hM⟩ := nub_transitionMatrix_shift_on_cases hA hJ_cases hkal
    refine ⟨μ₀ + ν, μ₁ + ν, by linarith, by linarith,
      fun σ ↦ α₀ σ / (M σ) ^ 2, fun σ ↦ α₁ σ * (M σ) ^ 2,
      fun σ hσ ↦ div_pos (hα₀ σ hσ) (sq_pos_of_pos (hM_pos σ hσ)),
      fun σ hσ ↦ mul_pos (hα₁ σ hσ) (sq_pos_of_pos (hM_pos σ hσ)),
      σ₀, hσ₀, fun t ht σ hσ ↦ ?_⟩
    have hσ_nn : 0 ≤ σ := hσ₀.le.trans hσ
    simpa only [← ctrlForwardGramian_def] using nucc_congruence_transfer
      (hα₀ σ hσ_nn) (hα₁ σ hσ_nn) (hM_pos σ hσ_nn)
      (posSemidef_ctrlGramian hA hB (by linarith)).isHermitian
      (hW t ht σ hσ).1 (hW t ht σ hσ).2 (transitionMatrix_mul_symm hA (t + σ) t)
      (hM σ hσ_nn t ht).1 (hM σ hσ_nn t ht).2
  · rintro ⟨⟨μt₀, μt₁, hμt₀, hμt₁, β₀, β₁, hβ₀, hβ₁, σ₀, hσ₀, hK⟩, hkal⟩
    obtain ⟨ν, hν, M, hM_pos, hM⟩ := nub_transitionMatrix_shift_on_cases hA hJ_cases hkal
    refine ⟨μt₀ + ν, μt₁ + ν, by linarith, by linarith,
      fun σ ↦ β₀ σ / (M σ) ^ 2, fun σ ↦ β₁ σ * (M σ) ^ 2,
      fun σ hσ ↦ div_pos (hβ₀ σ hσ) (sq_pos_of_pos (hM_pos σ hσ)),
      fun σ hσ ↦ mul_pos (hβ₁ σ hσ) (sq_pos_of_pos (hM_pos σ hσ)),
      σ₀, hσ₀, fun t ht σ hσ ↦ ?_⟩
    have hσ_nn : 0 ≤ σ := hσ₀.le.trans hσ
    have hW_eq : ctrlGramian A B t (t + σ) =
        transitionMatrix A t (t + σ) * ctrlForwardGramian A B t (t + σ) *
          (transitionMatrix A t (t + σ))ᵀ := by
      have hcong := ctrlGramian_left_congruence hA B t t (t + σ)
      rwa [transitionMatrix_self hA t, Matrix.one_mul, Matrix.transpose_one,
        Matrix.mul_one] at hcong
    rw [hW_eq]
    exact nucc_congruence_transfer (hβ₀ σ hσ_nn) (hβ₁ σ hσ_nn) (hM_pos σ hσ_nn)
      (posSemidef_ctrlForwardGramian hA hB (by linarith)).isHermitian
      (hK t ht σ hσ).1 (hK t ht σ hσ).2 (transitionMatrix_mul_symm hA t (t + σ))
      (hM σ hσ_nn t ht).2 (hM σ hσ_nn t ht).1

/-- Theorem 1: On `J = Ici 0` (`ℝ₀⁺`), any two of Eqs. (2.8), (2.9), and (2.10)
imply the third. -/
theorem theorem_1_nucc_iff_r0plus [DecidableEq κ] {A : ℝ → Matrix ι ι ℝ} {B : ℝ → Matrix ι κ ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hB : IsLocallyBoundedMeasurable B) :
    ((HasNUCCGramianBoundsOn A B (Ici 0) ∧ HasNUCCForwardGramianBoundsOn A B (Ici 0) →
        HasNonuniformKalmanOn A (Ici 0)) ∧
      (HasNUCCGramianBoundsOn A B (Ici 0) ∧ HasNonuniformKalmanOn A (Ici 0) →
        HasNUCCForwardGramianBoundsOn A B (Ici 0)) ∧
      (HasNUCCForwardGramianBoundsOn A B (Ici 0) ∧ HasNonuniformKalmanOn A (Ici 0) →
        HasNUCCGramianBoundsOn A B (Ici 0))) :=
  theorem_2_nucc_iff hA hB (Or.inr (Or.inl ⟨0, rfl⟩))

/-- Equivalence between `M`-Gramian NUCO bounds for `(A, C)` and `W`-Gramian NUCC bounds for the
adjoint system `(adjointA A, adjointB C)`. -/
theorem hasNUCOGramianBoundsOn_adjoint_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) :
    HasNUCOGramianBoundsOn A C J ↔ HasNUCCGramianBoundsOn (adjointA A) (adjointB C) J := by
  simp only [hasNUCOGramianBoundsOn_def, hasNUCCGramianBoundsOn_def,
    fun t σ ↦ (theorem_3_gramian_duality hA hC t σ).1.1]

/-- Equivalence between `N`-Gramian NUCO bounds for `(A, C)` and `K`-Gramian NUCC bounds for the
adjoint system `(adjointA A, adjointB C)`. -/
theorem hasNUCOBackwardGramianBoundsOn_adjoint_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) :
    HasNUCOBackwardGramianBoundsOn A C J ↔
      HasNUCCForwardGramianBoundsOn (adjointA A) (adjointB C) J := by
  simp only [hasNUCOBackwardGramianBoundsOn_def, hasNUCCForwardGramianBoundsOn_def,
    fun t σ ↦ (theorem_3_gramian_duality hA hC t σ).2.1]

/-- Theorem 5 (`\label{adjuntoNU}`, uniform threshold): `(A, C)` is NUCO on any `J ⊆ ℝ` iff its
adjoint system `(adjointA A, adjointB C)` is NUCC on `J`. -/
theorem theorem_5_adjoint_nuco_iff_nucc {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) :
    IsNUCOOn A C J ↔ IsNUCCOn (adjointA A) (adjointB C) J := by
  rw [isNUCOOn_iff_bounds, isNUCCOn_iff_bounds,
    hasNUCOGramianBoundsOn_adjoint_iff hA hC J,
    hasNUCOBackwardGramianBoundsOn_adjoint_iff hA hC J]

/-- Theorem 5 (`\label{adjuntoNU}`, literal pointwise threshold): `(A, C)` is pointwise NUCO on
any `J ⊆ ℝ` iff `(adjointA A, adjointB C)` is pointwise NUCC on `J`. -/
theorem theorem_5_adjoint_pointwise_nuco_iff_nucc {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) :
    IsPointwiseNUCOOn A C J ↔ IsPointwiseNUCCOn (adjointA A) (adjointB C) J := by
  simp only [isPointwiseNUCOOn_def, isPointwiseNUCCOn_def,
    fun t σ ↦ (theorem_3_gramian_duality hA hC t σ).1.1,
    fun t σ ↦ (theorem_3_gramian_duality hA hC t σ).2.1]

/-- Remark 4: UCO on `univ`, `Ici c`, or `Iic c` implies NUCO. -/
theorem IsUCOOn.isNUCOOn {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    (huco : IsUCOOn A C J) : IsNUCOOn A C J := by
  classical
  rw [theorem_5_adjoint_nuco_iff_nucc hA hC J]
  exact ((theorem_uco_adjoint_iff hA hC J).mp huco).isNUCCOn
    (isLocallyBoundedMeasurable_adjointA hA) (isLocallyBoundedMeasurable_adjointB hC) hJ_cases

/-- Equivalence between backward-window NUCO for `(A, C)` and backward-window NUCC for its
adjoint system `(adjointA A, adjointB C)` on any `J ⊆ ℝ`. -/
theorem isBackwardNUCOOn_adjoint_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (J : Set ℝ) :
    IsBackwardNUCOOn A C J ↔ IsBackwardNUCCOn (adjointA A) (adjointB C) J := by
  have h1 : ∀ t σ : ℝ, obsGramian A C (t - σ) t =
      ctrlGramian (adjointA A) (adjointB C) (t - σ) t := fun t σ ↦ by
    simpa only [sub_add_cancel] using (theorem_3_gramian_duality hA hC (t - σ) σ).1.1
  have h2 : ∀ t σ : ℝ, obsBackwardGramian A C (t - σ) t =
      ctrlForwardGramian (adjointA A) (adjointB C) (t - σ) t := fun t σ ↦ by
    simpa only [sub_add_cancel] using (theorem_3_gramian_duality hA hC (t - σ) σ).2.1
  simp only [isBackwardNUCOOn_def, isBackwardNUCCOn_def, h1, h2]

private lemma nucc_exp_shift_lo {γ : Type*} [Finite γ] [DecidableEq γ]
    {X : Matrix γ γ ℝ} {μ f s σ : ℝ} (hμ : 0 ≤ μ) (hf : 0 ≤ f) (hσ : 0 ≤ σ)
    (h : (Real.exp (-2 * μ * |s + σ|) * f) • (1 : Matrix γ γ ℝ) ≤ X) :
    (Real.exp (-2 * μ * |s|) * (Real.exp (-2 * μ * σ) * f)) • (1 : Matrix γ γ ℝ) ≤ X := by
  have := Fintype.ofFinite γ
  have htri : |s + σ| ≤ |s| + σ := (abs_add_le s σ).trans (by rw [abs_of_nonneg hσ])
  have hexp : Real.exp (-2 * μ * |s|) * Real.exp (-2 * μ * σ) ≤ Real.exp (-2 * μ * |s + σ|) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hsc : Real.exp (-2 * μ * |s|) * (Real.exp (-2 * μ * σ) * f) ≤
      Real.exp (-2 * μ * |s + σ|) * f := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hexp hf
  exact (smul_le_smul_of_nonneg_right hsc Matrix.PosSemidef.one.nonneg).trans h

private lemma nucc_exp_shift_hi {γ : Type*} [Finite γ] [DecidableEq γ]
    {X : Matrix γ γ ℝ} {μ f s σ : ℝ} (hμ : 0 ≤ μ) (hf : 0 ≤ f) (hσ : 0 ≤ σ)
    (h : X ≤ (Real.exp (2 * μ * |s + σ|) * f) • (1 : Matrix γ γ ℝ)) :
    X ≤ (Real.exp (2 * μ * |s|) * (Real.exp (2 * μ * σ) * f)) • (1 : Matrix γ γ ℝ) := by
  have := Fintype.ofFinite γ
  have htri : |s + σ| ≤ |s| + σ := (abs_add_le s σ).trans (by rw [abs_of_nonneg hσ])
  have hexp : Real.exp (2 * μ * |s + σ|) ≤ Real.exp (2 * μ * |s|) * Real.exp (2 * μ * σ) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
  have hsc : Real.exp (2 * μ * |s + σ|) * f ≤
      Real.exp (2 * μ * |s|) * (Real.exp (2 * μ * σ) * f) := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hexp hf
  exact h.trans (smul_le_smul_of_nonneg_right hsc Matrix.PosSemidef.one.nonneg)

/-- Theorem 6: On `ℝ`, `(A, C)` is NUCO iff `(dualA A, dualB C)` is NUCC. -/
theorem theorem_6_dual_nuco_iff_nucc {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) :
    IsNUCOOn A C univ ↔ IsNUCCOn (dualA A) (dualB C) univ := by
  constructor <;> rintro ⟨a₀, a₁, b₀, b₁, ha₀, ha₁, hb₀, hb₁, f₀, f₁, g₀, g₁, hf₀, hf₁, hg₀, hg₁,
      σ₀, hσ₀, h⟩ <;>
    refine ⟨b₀, b₁, a₀, a₁, hb₀, hb₁, ha₀, ha₁,
      fun σ ↦ Real.exp (-2 * b₀ * σ) * g₀ σ, fun σ ↦ Real.exp (2 * b₁ * σ) * g₁ σ,
      fun σ ↦ Real.exp (-2 * a₀ * σ) * f₀ σ, fun σ ↦ Real.exp (2 * a₁ * σ) * f₁ σ,
      fun σ hσ ↦ mul_pos (Real.exp_pos _) (hg₀ σ hσ),
      fun σ hσ ↦ mul_pos (Real.exp_pos _) (hg₁ σ hσ),
      fun σ hσ ↦ mul_pos (Real.exp_pos _) (hf₀ σ hσ),
      fun σ hσ ↦ mul_pos (Real.exp_pos _) (hf₁ σ hσ), σ₀, hσ₀, fun s _ σ hσ ↦ ?_⟩
  · have hσ_nn : 0 ≤ σ := hσ₀.le.trans hσ
    have hdu := theorem_3_gramian_duality hA hC (-s - σ) σ
    rw [show -(-s - σ) - σ = s by ring, show -(-s - σ) = s + σ by ring] at hdu
    have hs := h (-s - σ) trivial σ hσ
    rw [hdu.1.2, hdu.2.2, show |-s - σ| = |s + σ| by
      rw [show -s - σ = -(s + σ) by ring, abs_neg]] at hs
    exact ⟨nucc_exp_shift_lo hb₀ (hg₀ σ hσ_nn).le hσ_nn hs.2.2.1,
      nucc_exp_shift_hi hb₁ (hg₁ σ hσ_nn).le hσ_nn hs.2.2.2,
      nucc_exp_shift_lo ha₀ (hf₀ σ hσ_nn).le hσ_nn hs.1,
      nucc_exp_shift_hi ha₁ (hf₁ σ hσ_nn).le hσ_nn hs.2.1⟩
  · have hσ_nn : 0 ≤ σ := hσ₀.le.trans hσ
    have hdu := theorem_3_gramian_duality hA hC s σ
    have ht := h (-s - σ) trivial σ hσ
    rw [show -s - σ + σ = -s by ring, show |-s - σ| = |s + σ| by
      rw [show -s - σ = -(s + σ) by ring, abs_neg]] at ht
    rw [hdu.1.2, hdu.2.2]
    exact ⟨nucc_exp_shift_lo hb₀ (hg₀ σ hσ_nn).le hσ_nn ht.2.2.1,
      nucc_exp_shift_hi hb₁ (hg₁ σ hσ_nn).le hσ_nn ht.2.2.2,
      nucc_exp_shift_lo ha₀ (hf₀ σ hσ_nn).le hσ_nn ht.1,
      nucc_exp_shift_hi ha₁ (hf₁ σ hσ_nn).le hσ_nn ht.2.1⟩

/-- Half-line duality (Remark 5 `\label{relacionintervalos}`): `(A, C)` is NUCO on `Ici c` iff
its dual system `(dualA A, dualB C)` is backward-window NUCC on `Iic (-c)`. -/
theorem theorem_6_dual_halfline_iff_backward {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (c : ℝ) :
    IsNUCOOn A C (Ici c) ↔ IsBackwardNUCCOn (dualA A) (dualB C) (Iic (-c)) := by
  constructor <;> rintro ⟨a₀, a₁, b₀, b₁, ha₀, ha₁, hb₀, hb₁, f₀, f₁, g₀, g₁, hf₀, hf₁, hg₀, hg₁,
      σ₀, hσ₀, h⟩ <;>
    refine ⟨b₀, b₁, a₀, a₁, hb₀, hb₁, ha₀, ha₁, g₀, g₁, f₀, f₁, hg₀, hg₁, hf₀, hf₁,
      σ₀, hσ₀, fun s hs σ hσ ↦ ?_⟩
  · have hdu := theorem_3_gramian_duality hA hC (-s) σ
    rw [neg_neg] at hdu
    have ht := h (-s) (show c ≤ -s by linarith [show s ≤ -c from hs]) σ hσ
    rw [hdu.1.2, hdu.2.2, abs_neg] at ht
    exact ⟨ht.2.2.1, ht.2.2.2, ht.1, ht.2.1⟩
  · have hdu := theorem_3_gramian_duality hA hC s σ
    have ht := h (-s) (show -s ≤ -c by linarith [show c ≤ s from hs]) σ hσ
    rw [abs_neg] at ht; rw [hdu.1.2, hdu.2.2]
    exact ⟨ht.2.2.1, ht.2.2.2, ht.1, ht.2.1⟩

private lemma adjointA_neg_comp_neg {α : Type*} (A : ℝ → Matrix α α ℝ) :
    adjointA (fun t ↦ -A (-t)) = dualA A :=
  funext fun t ↦ by simp only [adjointA_apply, dualA_apply, Matrix.transpose_neg, neg_neg]

private lemma adjointB_neg_comp_neg {α β : Type*} (C : ℝ → Matrix β α ℝ) :
    adjointB (fun t ↦ -C (-t)) = dualB C :=
  funext fun t ↦ by simp only [adjointB_apply, dualB_apply, Matrix.transpose_neg, neg_neg]

/-- Figure 1: Full four-way equivalence square on `ℝ` connecting NUCO
of `(A, C)`, NUCC of its adjoint `(-Aᵀ, -Cᵀ)`, NUCC of its dual `(A(-·)ᵀ, C(-·)ᵀ)`, and NUCO of
the adjoint of the dual `(-A(-·), -C(-·))`. -/
theorem figure_1_nuco_nucc_square {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) :
    (IsNUCOOn A C univ ↔ IsNUCCOn (adjointA A) (adjointB C) univ) ∧
    (IsNUCOOn A C univ ↔ IsNUCCOn (dualA A) (dualB C) univ) ∧
    (IsNUCOOn (fun t ↦ -A (-t)) (fun t ↦ -C (-t)) univ ↔ IsNUCCOn (dualA A) (dualB C) univ) ∧
    (IsNUCOOn A C univ ↔ IsNUCOOn (fun t ↦ -A (-t)) (fun t ↦ -C (-t)) univ) ∧
    (IsNUCCOn (adjointA A) (adjointB C) univ ↔ IsNUCCOn (dualA A) (dualB C) univ) := by
  have h12 := theorem_5_adjoint_nuco_iff_nucc hA hC univ
  have h13 := theorem_6_dual_nuco_iff_nucc hA hC
  have h43 : IsNUCOOn (fun t ↦ -A (-t)) (fun t ↦ -C (-t)) univ ↔
      IsNUCCOn (dualA A) (dualB C) univ := by
    have h := theorem_5_adjoint_nuco_iff_nucc hA.comp_neg.neg hC.comp_neg.neg univ
    rwa [adjointA_neg_comp_neg A, adjointB_neg_comp_neg C] at h
  exact ⟨h12, h13, h43, h13.trans h43.symm, h12.symm.trans h13⟩

/-- Half-line version of Figure 1: `(A, C)` is NUCO on `Ici c` iff the adjoint of the dual
`(-A(-·), -C(-·))` is backward-window NUCO on `Iic (-c)`. -/
theorem figure_1_halfline_square {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C) (c : ℝ) :
    IsNUCOOn A C (Ici c) ↔
      IsBackwardNUCOOn (fun t ↦ -A (-t)) (fun t ↦ -C (-t)) (Iic (-c)) := by
  have h43 : IsBackwardNUCOOn (fun t ↦ -A (-t)) (fun t ↦ -C (-t)) (Iic (-c)) ↔
      IsBackwardNUCCOn (dualA A) (dualB C) (Iic (-c)) := by
    have h := isBackwardNUCOOn_adjoint_iff hA.comp_neg.neg hC.comp_neg.neg (Iic (-c))
    rwa [adjointA_neg_comp_neg A, adjointB_neg_comp_neg C] at h
  exact (theorem_6_dual_halfline_iff_backward hA hC c).trans h43.symm

/-- Theorem 7: On `J = univ`, `J = Ici c`, or `J = Iic c`, any two
of `HasNUCOGramianBoundsOn`, `HasNUCOBackwardGramianBoundsOn`, and `HasNonuniformKalmanOn` imply
the third. -/
theorem theorem_7_nuco_iff {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c)) :
    ((HasNUCOGramianBoundsOn A C J ∧ HasNUCOBackwardGramianBoundsOn A C J →
        HasNonuniformKalmanOn A J) ∧
      (HasNUCOGramianBoundsOn A C J ∧ HasNonuniformKalmanOn A J →
        HasNUCOBackwardGramianBoundsOn A C J) ∧
      (HasNUCOBackwardGramianBoundsOn A C J ∧ HasNonuniformKalmanOn A J →
        HasNUCOGramianBoundsOn A C J)) := by
  classical
  have hthm := theorem_2_nucc_iff (isLocallyBoundedMeasurable_adjointA hA)
    (isLocallyBoundedMeasurable_adjointB hC) hJ_cases
  rw [hasNUCOGramianBoundsOn_adjoint_iff hA hC J,
    hasNUCOBackwardGramianBoundsOn_adjoint_iff hA hC J,
    ← hasNonuniformKalmanOn_adjoint_iff hA J]
  exact hthm

/-- Direct corollary of Theorem 7: NUCO on `univ`, `Ici c`, or `Iic c` implies the nonuniform
Kalman property. -/
theorem IsNUCOOn.hasNonuniformKalmanOn {A : ℝ → Matrix ι ι ℝ} {C : ℝ → Matrix μ ι ℝ}
    (hA : IsLocallyBoundedMeasurable A) (hC : IsLocallyBoundedMeasurable C)
    {J : Set ℝ} (hJ_cases : J = univ ∨ (∃ c, J = Ici c) ∨ (∃ c, J = Iic c))
    (hnuco : IsNUCOOn A C J) : HasNonuniformKalmanOn A J :=
  (theorem_7_nuco_iff hA hC hJ_cases).1 ((isNUCOOn_iff_bounds A C J).mp hnuco)

end MainTheorems

end Papers.arxiv_2508_09918
