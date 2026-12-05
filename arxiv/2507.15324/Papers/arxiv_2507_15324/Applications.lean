module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. M. Heidema, H. J. van Waarde, B.
   Besselink, "Learning in Memristive Neural Networks", arXiv:2507.15324,
   https://arxiv.org/abs/2507.15324v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Papers.arxiv_2507_15324.AcademicExample
public import Papers.arxiv_2507_15324.ParallelSchedules
public import Papers.arxiv_2507_15324.Reading
public import Papers.arxiv_2507_15324.SignedNetwork
public import Papers.arxiv_2507_15324.Writing
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Applications: Signed-Weight Practical Realization, MNIST, and Parallel/Signed Witnesses

This module formalizes Section VII-B (`Application2.tex`) and Remark 4/6/7 instantiations of
Heidema, van Waarde, and Besselink (`arXiv:2507.15324v1`), building on Section VII-A
(`Papers.arxiv_2507_15324.AcademicExample`) to establish the practical `(784, 10, 10)` MNIST
activation properties, switched and unswitched signed memristor-pair weight ranges, multi-layer
signed-pair inference theorems, and parallel-schedule and positive/negative-half signed-pair
reading and writing witnesses on the `(2, 3, 2)` network.

## Main declarations

- `Papers.arxiv_2507_15324.practicalWidths`,
  `Papers.arxiv_2507_15324.practicalActivation`,
  `Papers.arxiv_2507_15324.practicalActivation_eq_three_sigmoid_sub`,
  `Papers.arxiv_2507_15324.practicalActivation_eq_three_real_sigmoid_sub`,
  `Papers.arxiv_2507_15324.practicalActivation_eq_tanh`,
  `Papers.arxiv_2507_15324.isActivationFunction_practicalActivation`,
  `Papers.arxiv_2507_15324.signedCrossbarRowCurrent_sub_eq_mulVec`,
  `Papers.arxiv_2507_15324.range_academicMemductance_pair_sub`,
  `Papers.arxiv_2507_15324.range_academicMemductance_switched_pair`,
  `Papers.arxiv_2507_15324.mnist_weight_intervals_subset`,
  `Papers.arxiv_2507_15324.tan_academicMemductance_sub_two`: scaled-sigmoid activation
  (`Real.sigmoid` and `Real.tanh` equivalences), inverse flux formula, differential crossbar row
  currents, and unswitched/switched memristor-pair signed weight ranges.
- `Papers.arxiv_2507_15324.not_mem_realizableMemductanceSet_of_nonpos_entry`,
  `Papers.arxiv_2507_15324.not_mnist_signed_matrix_mem_realizable`,
  `Papers.arxiv_2507_15324.mnistSampleNegativeWeightMatrix`,
  `Papers.arxiv_2507_15324.mnistSampleNegativeWeightMatrix_not_mem_realizable`,
  `Papers.arxiv_2507_15324.PracticalSignedFluxRestored`,
  `Papers.arxiv_2507_15324.PracticalDoubledCrossbarCorrect`,
  `Papers.arxiv_2507_15324.practical_network_signed_inference_allClosed`,
  `Papers.arxiv_2507_15324.mnist_allClosed_inference_of_intervals`,
  `Papers.arxiv_2507_15324.switchedPairFluxPos`,
  `Papers.arxiv_2507_15324.switchedPairFluxNeg`,
  `Papers.arxiv_2507_15324.switchedPairSwitchPos`,
  `Papers.arxiv_2507_15324.switchedPairSwitchNeg`,
  `Papers.arxiv_2507_15324.academicMemductance_switchedPair_eq`,
  `Papers.arxiv_2507_15324.practical_network_signed_inference_switched`,
  `Papers.arxiv_2507_15324.mnist_network_signed_inference_switched`,
  `Papers.arxiv_2507_15324.mnist_signed_inference_witness`: negative-weight non-realizability
  counterexamples and multi-layer signed-pair MNIST inference theorems (`τ = 5`).
- `Papers.arxiv_2507_15324.academic_parallel_schedules_witness`,
  `Papers.arxiv_2507_15324.academic_signed_reading_writing_witness`,
  `Papers.arxiv_2507_15324.academic_signed_neg_reading_writing_witness`: parallel column-reading
  and diagonal-writing witnesses (`τ = 5`, `T = 1`) and positive-half and negative-half signed-pair
  reading and writing witnesses on the `(2, 3, 2)` network.

## Source correspondence

- `Applications/Application1.tex` (`\label{sec:application 1}`, lines 1--173): Section VII-A
  academic `(2, 3, 2)` model (imported from `Papers.arxiv_2507_15324.AcademicExample`) and
  instantiated with parallel and signed-pair reading/writing witnesses.
- `Memristors/ANN_in_hardware.tex` (`\label{remark: pair of memristors}`, lines 44--56): Remark
  4 on signed synaptic weights via pairs
  of memristors.
- `Applications/Application2.tex` (`\label{sec: mnist example}`, lines 1--46): Section VII-B
  practical `(784, 10, 10)` MNIST activation, inverse flux initialization, switched memristor-pair
  range, and signed-pair non-invasive inference at `τ = 5` (`t = 10`).
- `Memristors/crossbar_arrays.tex` (`\label{eqn: Jbar = MP}`, line 106): grounded crossbar readout
  equation typo noted below (`Defs.crossbarGroundedRowCurrent_eq_mulVec`).

## Formalization notes

1. **Negative MNIST weights vs. `D^ℓ` and circular `\varphi_0^ℓ` (`Applications/Application2.tex`,
   lines 19--21)**: line 19 states `\hat{M}^\ell \in \mathcal{D}^\ell` even though the MNIST
   weights contain negative entries (`(-1.8640, 1.8539)` and `(-0.5586, 0.5140)`, line 13), while
   `\mathcal{D}^\ell` (`realizableMemductanceSet`) contains strictly entrywise positive matrices
   (`not_mem_realizableMemductanceSet_of_nonpos_entry`, `not_mnist_signed_matrix_mem_realizable`,
   `mnistSampleNegativeWeightMatrix_not_mem_realizable`); line 21 writes the circular identity
   `\varphi_0^\ell = \tan(W(\varphi^\ell(0)) - 2)` (`tan_academicMemductance_sub_two`), where
   evaluating `\tan(w - 2)` on the component memductance value `w ∈ (W_min, W_max)` is intended
   (`academicMemductance_tan_sub_two`, `switchedPairFluxPos`, `switchedPairFluxNeg`).
2. **Crossbar readout notation (`Memristors/crossbar_arrays.tex`, line 106)**: unnumbered display
   `\label{eqn: Jbar = MP}` writes `(W(\varphi) \odot S \odot (\mathds{1}_n P^\top) \mathds{1}_n`
   with a missing closing parenthesis and `\mathds{1}_n` instead of `\mathds{1}_m`
   (`Defs.crossbarGroundedRowCurrent_eq_mulVec`).
-/

public section

namespace Papers.arxiv_2507_15324

open MeasureTheory Set
open scoped Matrix NNReal

/-! ### Section VII-B & Signed Memristor-Pair Realization: Activation and Weight Ranges -/

section PracticalAndSignedWeights

/-- Layer widths `(n_0, n_1, n_2) = (784, 10, 10)` of the MNIST network (`Application2.tex`,
line 5). -/
@[expose]
def practicalWidths : Fin 3 → ℕ := ![784, 10, 10]

theorem practicalWidths_def : practicalWidths = ![784, 10, 10] := by rfl

@[simp] theorem practicalWidths_zero : practicalWidths 0 = 784 := by rfl
@[simp] theorem practicalWidths_one : practicalWidths 1 = 10 := by rfl
@[simp] theorem practicalWidths_two : practicalWidths 2 = 10 := by rfl

/-- Every layer width of `practicalWidths` is strictly positive. -/
theorem practicalWidths_pos : ∀ κ : Fin 3, 0 < practicalWidths κ
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => Nat.zero_lt_succ _
  | ⟨_ + 3, h⟩ => absurd h (by omega)

/-- Scaled-and-shifted logistic activation `σ(x) = (1.5 - 1.5 e^{-x}) / (1 + e^{-x})` of Section
VII-B (`Application2.tex`, line 7). -/
noncomputable def practicalActivation (x : ℝ) : ℝ :=
  (1.5 - 1.5 * Real.exp (-x)) / (1 + Real.exp (-x))

theorem practicalActivation_def (x : ℝ) :
    practicalActivation x = (1.5 - 1.5 * Real.exp (-x)) / (1 + Real.exp (-x)) := by rfl

/-- Equivalence `3 / (1 + e^{-x}) - 1.5 = practicalActivation x` with the shifted-sigmoid formula
in `Application2.tex` (line 7). -/
theorem practicalActivation_eq_three_sigmoid_sub (x : ℝ) :
    3 * (1 / (1 + Real.exp (-x))) - 1.5 = practicalActivation x := by
  rw [practicalActivation_def]
  have hpos : 1 + Real.exp (-x) ≠ 0 := by positivity
  field_simp
  ring

/-- Equivalence `3 * Real.sigmoid x - 1.5 = practicalActivation x` directly connecting
`Application2.tex` (line 7) to Mathlib's `Real.sigmoid`. -/
theorem practicalActivation_eq_three_real_sigmoid_sub (x : ℝ) :
    3 * Real.sigmoid x - 1.5 = practicalActivation x := by
  rw [Real.sigmoid_def, ← one_div, practicalActivation_eq_three_sigmoid_sub]

/-- Hyperbolic-tangent representation `practicalActivation x = (3 / 2) * tanh(x / 2)`. -/
theorem practicalActivation_eq_tanh (x : ℝ) :
    practicalActivation x = (3 / 2 : ℝ) * Real.tanh (x / 2) := by
  rw [practicalActivation_def, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  set t := Real.exp (-(x / 2))
  have hexp_neg : Real.exp (-x) = t ^ 2 := by
    dsimp [t]
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hexp_pos : Real.exp (x / 2) = t⁻¹ := by
    dsimp [t]
    rw [Real.exp_neg, inv_inv]
  have ht : 0 < t := Real.exp_pos _
  rw [hexp_neg, hexp_pos]
  field_simp
  ring

/-- `practicalActivation` satisfies `IsActivationFunction` with Lipschitz constant `η = 3 / 4`. -/
theorem isActivationFunction_practicalActivation :
    IsActivationFunction practicalActivation (3 / 4) := by
  have heq : practicalActivation = fun x : ℝ ↦ (3 / 2 : ℝ) * Real.tanh (x / 2) :=
    funext practicalActivation_eq_tanh
  rw [heq]
  refine isActivationFunction_iff.mpr ⟨?_, ?_, ?_, by norm_num, ?_⟩
  · exact contDiff_const.mul (Real.contDiff_tanh.comp (contDiff_id.div_const 2))
  · intro x
    dsimp only
    rw [neg_div, Real.tanh_neg]
    ring
  · intro x y hxy
    exact mul_lt_mul_of_pos_left (Real.tanh_strictMono (by linarith)) (by norm_num)
  · intro x y
    have hlip := isActivationFunction_tanh.abs_sub_le (x / 2) (y / 2)
    rw [show (3 / 2 : ℝ) * Real.tanh (x / 2) - (3 / 2 : ℝ) * Real.tanh (y / 2) =
        (3 / 2 : ℝ) * (Real.tanh (x / 2) - Real.tanh (y / 2)) by ring,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]
    have hsub : |x / 2 - y / 2| = |x - y| / 2 := by
      rw [show x / 2 - y / 2 = (x - y) / 2 by ring, abs_div]
      norm_num
    linarith

/-- Subtracting the row currents of two crossbar halves `(φ₀⁺, S⁺)` and `(φ₀⁻, S⁻)` driven by the
same column potentials `P` realizes matrix-vector multiplication by the signed effective weight
matrix `W(φ⁺(t)) ⊙ S⁺(t) - W(φ⁻(t)) ⊙ S⁻(t)` (`\label{remark: pair of memristors}`,
`ANN_in_hardware.tex`, lines 47--55; `Application2.tex`, lines 16, 24). -/
theorem signedCrossbarRowCurrent_sub_eq_mulVec (W : ℝ → ℝ) {n m : ℕ}
    (φ₀_pos φ₀_neg : Matrix (Fin n) (Fin m) ℝ)
    (S_pos S_neg : ℝ → Matrix (Fin n) (Fin m) ℝ) (P : ℝ → Fin m → ℝ) (t : ℝ) :
    crossbarRowCurrent W φ₀_pos S_pos P t - crossbarRowCurrent W φ₀_neg S_neg P t =
      (memductanceMatrix W (crossbarFluxTrajectory φ₀_pos S_pos P t) ⊙ S_pos t -
        memductanceMatrix W (crossbarFluxTrajectory φ₀_neg S_neg P t) ⊙ S_neg t) *ᵥ P t := by
  rw [crossbarRowCurrent_def, crossbarRowCurrent_def, Matrix.sub_mulVec]

/-- Unswitched pair-of-memristors signed weight range (`\eqref{eqn: pair of memristors}`):
`{W(φ⁺) - W(φ⁻) | φ⁺, φ⁻ ∈ ℝ} = (-π, π)`. -/
theorem range_academicMemductance_pair_sub :
    {w : ℝ | ∃ φ_pos φ_neg : ℝ, w = academicMemductance φ_pos - academicMemductance φ_neg} =
      Ioo (-Real.pi) Real.pi := by
  ext w
  simp only [mem_ofPred_eq, mem_Ioo]
  refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rintro ⟨φ_pos, φ_neg, rfl⟩
    rw [academicMemductance_def, academicMemductance_def]
    exact ⟨by linarith [Real.neg_pi_div_two_lt_arctan φ_pos, Real.arctan_lt_pi_div_two φ_neg],
      by linarith [Real.arctan_lt_pi_div_two φ_pos, Real.neg_pi_div_two_lt_arctan φ_neg]⟩
  · refine ⟨Real.tan (w / 2), Real.tan (-(w / 2)), ?_⟩
    rw [academicMemductance_def, academicMemductance_def,
      Real.arctan_tan (by linarith) (by linarith), Real.arctan_tan (by linarith) (by linarith)]
    ring

/-- Switched pair-of-memristors signed weight range (`Application2.tex`, lines 16--18):
`{W(φ⁺) S⁺ - W(φ⁻) S⁻ | φ⁺, φ⁻ ∈ ℝ, S⁺, S⁻ ∈ {0, 1}} = (-W_max, W_max) = (-2 - π/2, 2 + π/2)`. -/
theorem range_academicMemductance_switched_pair :
    {w : ℝ | ∃ (φ_pos φ_neg s_pos s_neg : ℝ),
      (s_pos = 0 ∨ s_pos = 1) ∧ (s_neg = 0 ∨ s_neg = 1) ∧
        w = academicMemductance φ_pos * s_pos - academicMemductance φ_neg * s_neg} =
      Ioo (-academicWMax) academicWMax := by
  ext w
  simp only [mem_ofPred_eq, mem_Ioo]
  refine ⟨?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
  · rintro ⟨φ_pos, φ_neg, s_pos, s_neg, hs_pos, hs_neg, rfl⟩
    have hpos_bd : 0 ≤ academicMemductance φ_pos * s_pos ∧
        academicMemductance φ_pos * s_pos < academicWMax := by
      have hm := academicMemductance_mem_Ioo φ_pos
      rcases hs_pos with rfl | rfl
      · simp [lt_trans academicWMin_pos academicWMin_lt_academicWMax]
      · simp [le_of_lt (lt_trans academicWMin_pos hm.1), hm.2]
    have hneg_bd : 0 ≤ academicMemductance φ_neg * s_neg ∧
        academicMemductance φ_neg * s_neg < academicWMax := by
      have hm := academicMemductance_mem_Ioo φ_neg
      rcases hs_neg with rfl | rfl
      · simp [lt_trans academicWMin_pos academicWMin_lt_academicWMax]
      · simp [le_of_lt (lt_trans academicWMin_pos hm.1), hm.2]
    exact ⟨by linarith, by linarith⟩
  · by_cases hw_neg : w < -2
    · have hnw : -w ∈ Ioo academicWMin academicWMax := by
        rw [mem_Ioo, academicWMin_def]
        exact ⟨by linarith [Real.pi_gt_three], by linarith⟩
      refine ⟨0, Real.tan (-w - 2), 0, 1, Or.inl rfl, Or.inr rfl, ?_⟩
      rw [academicMemductance_tan_sub_two hnw]
      ring
    · by_cases hw_pos : 2 < w
      · have hw_mem : w ∈ Ioo academicWMin academicWMax := by
          rw [mem_Ioo, academicWMin_def]
          exact ⟨by linarith [Real.pi_gt_three], hhi⟩
        refine ⟨Real.tan (w - 2), 0, 1, 0, Or.inr rfl, Or.inl rfl, ?_⟩
        rw [academicMemductance_tan_sub_two hw_mem]
        ring
      · have hw_pi : w ∈ Ioo (-Real.pi) Real.pi :=
          ⟨by linarith [Real.pi_gt_three], by linarith [Real.pi_gt_three]⟩
        rw [← range_academicMemductance_pair_sub] at hw_pi
        obtain ⟨φ_pos, φ_neg, rfl⟩ := hw_pi
        exact ⟨φ_pos, φ_neg, 1, 1, Or.inr rfl, Or.inr rfl, by ring⟩

/-- Both empirical MNIST weight intervals `(-1.8640, 1.8539)` and `(-0.5586, 0.5140)` of Section
VII-B (`Application2.tex`, line 13) lie strictly inside `(-π, π) ⊆ (-academicWMax, academicWMax)`.
-/
theorem mnist_weight_intervals_subset :
    Ioo (-1.8640 : ℝ) 1.8539 ⊆ Ioo (-Real.pi) Real.pi ∧
    Ioo (-0.5586 : ℝ) 0.5140 ⊆ Ioo (-Real.pi) Real.pi ∧
    Ioo (-Real.pi) Real.pi ⊆ Ioo (-academicWMax) academicWMax := by
  refine ⟨fun w hw ↦ ⟨by linarith [hw.1, Real.pi_gt_three], by linarith [hw.2, Real.pi_gt_three]⟩,
    fun w hw ↦ ⟨by linarith [hw.1, Real.pi_gt_three], by linarith [hw.2, Real.pi_gt_three]⟩,
    fun w hw ↦ ?_⟩
  rw [mem_Ioo, academicWMax_def]
  exact ⟨by linarith [hw.1, Real.pi_lt_four], by linarith [hw.2, Real.pi_lt_four]⟩

/-- Left inverse identity showing why `\varphi_0 = \tan(W(\varphi_0) - 2)`
(`Application2.tex`, line 21) reduces tautologically to `\varphi_0 = \varphi_0`. -/
theorem tan_academicMemductance_sub_two (φ : ℝ) :
    Real.tan (academicMemductance φ - 2) = φ := by
  rw [academicMemductance_def, add_sub_cancel_left, Real.tan_arctan]

/-- Any matrix with at least one nonpositive entry lies outside
`realizableMemductanceSet W` (`D^ℓ`). -/
theorem not_mem_realizableMemductanceSet_of_nonpos_entry (W : ℝ → ℝ) {m k : Type*}
    {X : Matrix m k ℝ} {i : m} {j : k} (hle : X i j ≤ 0) :
    X ∉ realizableMemductanceSet W m k := by
  intro h
  rw [mem_realizableMemductanceSet_iff] at h
  exact (not_le_of_gt (h.1 i j)) hle

/-- Any `(784, 10, 10)` MNIST weight matrix containing a nonpositive entry is not in
`realizableMemductanceSet academicMemductance` (`Application2.tex`, line 19 realizability note). -/
theorem not_mnist_signed_matrix_mem_realizable (ℓ : Fin 2)
    {M_hat : Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ}
    (hneg : ∃ k j, M_hat k j ≤ 0) :
    M_hat ∉ realizableMemductanceSet academicMemductance
      (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) := by
  obtain ⟨k, j, hle⟩ := hneg
  exact not_mem_realizableMemductanceSet_of_nonpos_entry academicMemductance hle

/-- Concrete `(784, 10, 10)` signed weight matrices with constant entry `-1 / 2`, lying strictly
inside the MNIST weight intervals yet failing `M_hat ℓ ∈ D^ℓ`. -/
noncomputable def mnistSampleNegativeWeightMatrix (ℓ : Fin 2) :
    Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
  Matrix.of fun _ _ ↦ -1 / 2

theorem mnistSampleNegativeWeightMatrix_def (ℓ : Fin 2) :
    mnistSampleNegativeWeightMatrix ℓ = Matrix.of (fun _ _ ↦ (-1 / 2 : ℝ)) := by rfl

theorem mnistSampleNegativeWeightMatrix_apply (ℓ : Fin 2)
    (k : Fin (practicalWidths ℓ.succ)) (j : Fin (practicalWidths ℓ.castSucc)) :
    mnistSampleNegativeWeightMatrix ℓ k j = -1 / 2 := by rfl

/-- `mnistSampleNegativeWeightMatrix` satisfies both MNIST empirical weight interval inclusions
while lying outside `realizableMemductanceSet academicMemductance` at every layer. -/
theorem mnistSampleNegativeWeightMatrix_not_mem_realizable :
    (∀ k j, mnistSampleNegativeWeightMatrix 0 k j ∈ Ioo (-1.8640 : ℝ) 1.8539) ∧
    (∀ k j, mnistSampleNegativeWeightMatrix 1 k j ∈ Ioo (-0.5586 : ℝ) 0.5140) ∧
    ∀ ℓ : Fin 2, mnistSampleNegativeWeightMatrix ℓ ∉
      realizableMemductanceSet academicMemductance
        (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) := by
  refine ⟨fun _ _ ↦ ?_, fun _ _ ↦ ?_,
    fun ℓ ↦ not_mnist_signed_matrix_mem_realizable ℓ
      ⟨⟨0, practicalWidths_pos ℓ.succ⟩, ⟨0, practicalWidths_pos ℓ.castSucc⟩, by
        rw [mnistSampleNegativeWeightMatrix_apply]; norm_num⟩⟩
  · rw [mnistSampleNegativeWeightMatrix_apply]; exact ⟨by norm_num, by norm_num⟩
  · rw [mnistSampleNegativeWeightMatrix_apply]; exact ⟨by norm_num, by norm_num⟩

/-- Flux restoration at both inference midpoint `t = 10` (`2τ`) and terminal time `t = 20`
(`4τ`) for both positive and negative crossbar halves on the `(784, 10, 10)` network. -/
def PracticalSignedFluxRestored
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin 2, ℝ →
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (practicalWidths 0) → ℝ) : Prop :=
  ∀ ℓ : Fin 2,
    hardwareSignedFluxPos practicalActivation academicMemductance φ₀_pos φ₀_neg
      S_pos S_neg u ℓ 10 = φ₀_pos ℓ ∧
    hardwareSignedFluxPos practicalActivation academicMemductance φ₀_pos φ₀_neg
      S_pos S_neg u ℓ 20 = φ₀_pos ℓ ∧
    hardwareSignedFluxNeg practicalActivation academicMemductance φ₀_pos φ₀_neg
      S_pos S_neg u ℓ 10 = φ₀_neg ℓ ∧
    hardwareSignedFluxNeg practicalActivation academicMemductance φ₀_pos φ₀_neg
      S_pos S_neg u ℓ 20 = φ₀_neg ℓ

theorem practicalSignedFluxRestored_def
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin 2, ℝ →
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (practicalWidths 0) → ℝ) :
    PracticalSignedFluxRestored φ₀_pos φ₀_neg S_pos S_neg u =
      (∀ ℓ : Fin 2,
        hardwareSignedFluxPos practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ 10 = φ₀_pos ℓ ∧
        hardwareSignedFluxPos practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ 20 = φ₀_pos ℓ ∧
        hardwareSignedFluxNeg practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ 10 = φ₀_neg ℓ ∧
        hardwareSignedFluxNeg practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ 20 = φ₀_neg ℓ) := by rfl

@[simp]
theorem practicalSignedFluxRestored_iff
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (S_pos S_neg : ∀ ℓ : Fin 2, ℝ →
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (practicalWidths 0) → ℝ) :
    PracticalSignedFluxRestored φ₀_pos φ₀_neg S_pos S_neg u ↔
      (∀ ℓ : Fin 2,
        hardwareSignedFluxPos practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ 10 = φ₀_pos ℓ ∧
        hardwareSignedFluxPos practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ 20 = φ₀_pos ℓ ∧
        hardwareSignedFluxNeg practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ 10 = φ₀_neg ℓ ∧
        hardwareSignedFluxNeg practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ 20 = φ₀_neg ℓ) := by rfl

/-- Exact doubled-row crossbar differential activation law
`P_k^ℓ(t) = σ(J_dbl_k(t) - J_dbl_{k + n_ℓ}(t))` (`Application2.tex`, line 24) across every layer
and time `t` on the `(784, 10, 10)` network. -/
def PracticalDoubledCrossbarCorrect
    (φ₀_pos φ₀_neg Sp Sn : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (practicalWidths 0) → ℝ) : Prop :=
  let S_pos : ∀ ℓ : Fin 2, ℝ →
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
    fun ℓ _ ↦ Sp ℓ
  let S_neg : ∀ ℓ : Fin 2, ℝ →
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
    fun ℓ _ ↦ Sn ℓ
  ∀ (ℓ : Fin 2) (t : ℝ) (k : Fin (practicalWidths ℓ.succ)),
    let φ_dbl := doubledCrossbarFlux (φ₀_pos ℓ) (φ₀_neg ℓ)
    let S_dbl : ℝ →
      Matrix (Fin (practicalWidths ℓ.succ + practicalWidths ℓ.succ))
        (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun _ ↦ doubledCrossbarSwitches (Sp ℓ) (Sn ℓ)
    let J_dbl := crossbarRowCurrent academicMemductance φ_dbl S_dbl
      (hardwareSignedVoltage practicalActivation academicMemductance φ₀_pos φ₀_neg
        S_pos S_neg u ℓ.castSucc) t
    hardwareSignedVoltage practicalActivation academicMemductance φ₀_pos φ₀_neg
      S_pos S_neg u ℓ.succ t k =
      practicalActivation (J_dbl ⟨k.val, by omega⟩ -
        J_dbl ⟨k.val + practicalWidths ℓ.succ, by omega⟩)

theorem practicalDoubledCrossbarCorrect_def
    (φ₀_pos φ₀_neg Sp Sn : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (u : ℝ → Fin (practicalWidths 0) → ℝ) :
    PracticalDoubledCrossbarCorrect φ₀_pos φ₀_neg Sp Sn u =
      (∀ (ℓ : Fin 2) (t : ℝ) (k : Fin (practicalWidths ℓ.succ)),
        let S_pos : ∀ ℓ : Fin 2, ℝ →
            Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
          fun ℓ _ ↦ Sp ℓ
        let S_neg : ∀ ℓ : Fin 2, ℝ →
            Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
          fun ℓ _ ↦ Sn ℓ
        let φ_dbl := doubledCrossbarFlux (φ₀_pos ℓ) (φ₀_neg ℓ)
        let S_dbl : ℝ →
            Matrix (Fin (practicalWidths ℓ.succ + practicalWidths ℓ.succ))
              (Fin (practicalWidths ℓ.castSucc)) ℝ :=
          fun _ ↦ doubledCrossbarSwitches (Sp ℓ) (Sn ℓ)
        let J_dbl := crossbarRowCurrent academicMemductance φ_dbl S_dbl
          (hardwareSignedVoltage practicalActivation academicMemductance φ₀_pos φ₀_neg
            S_pos S_neg u ℓ.castSucc) t
        hardwareSignedVoltage practicalActivation academicMemductance φ₀_pos φ₀_neg
          S_pos S_neg u ℓ.succ t k =
          practicalActivation (J_dbl ⟨k.val, by omega⟩ -
            J_dbl ⟨k.val + practicalWidths ℓ.succ, by omega⟩)) := by rfl

private lemma practical_signed_restoration_of_switches
    (φ₀_pos φ₀_neg : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    {S_pos S_neg : ∀ ℓ : Fin 2, ℝ →
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ}
    (hSp : ∀ ℓ t, S_pos ℓ t = S_pos ℓ 0) (hSn : ∀ ℓ t, S_neg ℓ t = S_neg ℓ 0)
    (u_hat : Fin (practicalWidths 0) → ℝ) :
    PracticalSignedFluxRestored φ₀_pos φ₀_neg S_pos S_neg (inferenceEncode 5 u_hat) := by
  let u := inferenceEncode 5 u_hat
  have hσ := isActivationFunction_practicalActivation
  have hW := isBoundedMonotoneMemductance_academicMemductance
  have hτ : (0 : ℝ) < 5 := by norm_num
  have h20 : (0 : ℝ) < 20 := by norm_num
  have hhalf : (20 : ℝ) / 2 = 10 := by norm_num
  have hSp_meas : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S_pos ℓ t a b) := fun ℓ a b ↦ by
    have heq : (fun t ↦ S_pos ℓ t a b) = fun _ ↦ S_pos ℓ 0 a b :=
      funext fun t ↦ congrFun (congrFun (hSp ℓ t) a) b
    exact heq ▸ isLocallyBoundedMeasurable_const _
  have hSn_meas : ∀ ℓ a b, IsLocallyBoundedMeasurable (fun t ↦ S_neg ℓ t a b) := fun ℓ a b ↦ by
    have heq : (fun t ↦ S_neg ℓ t a b) = fun _ ↦ S_neg ℓ 0 a b :=
      funext fun t ↦ congrFun (congrFun (hSn ℓ t) a) b
    exact heq ▸ isLocallyBoundedMeasurable_const _
  have hV_meas := isLocallyBoundedMeasurable_hardwareSignedVoltage hσ.continuous hW.continuous
    φ₀_pos φ₀_neg (S_pos := S_pos) (S_neg := S_neg) (u := u)
    hSp_meas hSn_meas (isLocallyBoundedMeasurable_inferenceEncode 5 u_hat)
  have hOdd0_1 : IsOddOnInterval
      (hardwareSignedVoltage practicalActivation academicMemductance φ₀_pos φ₀_neg
        S_pos S_neg u 0) 0 (20 / 2) := by
    rw [hardwareSignedVoltage_zero, hhalf, show (10 : ℝ) = 2 * 5 by norm_num]
    exact isOddOnInterval_inferenceEncode_left hτ u_hat
  have hOdd0_2 : IsOddOnInterval
      (hardwareSignedVoltage practicalActivation academicMemductance φ₀_pos φ₀_neg
        S_pos S_neg u 0) (20 / 2) 20 := by
    rw [hardwareSignedVoltage_zero, hhalf, show (10 : ℝ) = 2 * 5 by norm_num,
      show (20 : ℝ) = 4 * 5 by norm_num]
    exact isOddOnInterval_inferenceEncode_right hτ u_hat
  have hL0 := lemma_signed_odd_voltage hσ.odd φ₀_pos φ₀_neg (S_pos := S_pos) (S_neg := S_neg)
    (u := u) (0 : Fin 2) h20 (fun t _ ↦ hSp 0 t) (fun t _ ↦ hSn 0 t)
    (hV_meas 0) hOdd0_1 hOdd0_2
  have hL1 := lemma_signed_odd_voltage hσ.odd φ₀_pos φ₀_neg (S_pos := S_pos) (S_neg := S_neg)
    (u := u) (1 : Fin 2) h20 (fun t _ ↦ hSp 1 t) (fun t _ ↦ hSn 1 t)
    (hV_meas 1) hL0.2.2.2.1 hL0.2.2.2.2
  rw [practicalSignedFluxRestored_iff]
  intro ℓ
  rcases ℓ with ⟨_ | _ | _, hℓ⟩
  · simpa [u, hhalf] using hL0.2.2.1
  · simpa [u, hhalf] using hL1.2.2.1
  · omega

/-- **Remark 4 & Section VII-B All-Closed Signed Inference**: on the `(784, 10, 10)` network with
`practicalActivation`, `academicMemductance`, and `τ = 5`, `(inferenceEncode 5, inferenceDecode 20)`
solves `SolvesSignedInferenceProblem` at `T = 20` (`t = 10` output readout). -/
theorem practical_network_signed_inference_allClosed
    (M_hat : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ) :
    SolvesSignedInferenceProblem (n := practicalWidths) practicalActivation academicMemductance
      M_hat 20 (inferenceEncode 5) (inferenceDecode 20)
      allClosedSwitches allClosedSwitches := by
  have hinf := theorem_signed_inference_allClosed isActivationFunction_practicalActivation
    isBoundedMonotoneMemductance_academicMemductance.continuous M_hat (by norm_num : (0 : ℝ) < 5)
  simpa [show (4 : ℝ) * 5 = 20 by norm_num] using hinf

/-- **Section VII-B Unswitched Signed MNIST Inference**: any `(784, 10, 10)` weight matrices with
layer-1 entries in `(-1.8640, 1.8539)` and layer-2 entries in `(-0.5586, 0.5140)` are explicitly
realized with all switches closed by `φ₀⁺ = tan(M_hat / 2)` and `φ₀⁻ = tan(-M_hat / 2)`, yielding
exact `annEval` output at `t = 10` and full flux restoration at `t = 10` and `t = 20`. -/
theorem mnist_allClosed_inference_of_intervals
    (M_hat : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (h0 : ∀ k j, M_hat 0 k j ∈ Ioo (-1.8640 : ℝ) 1.8539)
    (h1 : ∀ k j, M_hat 1 k j ∈ Ioo (-0.5586 : ℝ) 0.5140) :
    let φ₀_pos : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ Real.tan (M_hat ℓ k j / 2)
    let φ₀_neg : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ Real.tan (-M_hat ℓ k j / 2)
    (∀ ℓ : Fin 2,
      memductanceMatrix academicMemductance (φ₀_pos ℓ) -
        memductanceMatrix academicMemductance (φ₀_neg ℓ) = M_hat ℓ) ∧
    ∀ u_hat : Fin (practicalWidths 0) → ℝ,
      let u := inferenceEncode 5 u_hat
      let S := allClosedSwitches (n := practicalWidths)
      hardwareSignedOutput practicalActivation academicMemductance φ₀_pos φ₀_neg S S u 10 =
        annEval practicalActivation M_hat u_hat ∧
      PracticalSignedFluxRestored φ₀_pos φ₀_neg S S u := by
  intro φ₀_pos φ₀_neg
  have hpi : ∀ (ℓ : Fin 2) (k : Fin (practicalWidths ℓ.succ))
      (j : Fin (practicalWidths ℓ.castSucc)), M_hat ℓ k j ∈ Ioo (-Real.pi) Real.pi := by
    intro ℓ k j
    rcases ℓ with ⟨_ | _ | _, hℓ⟩
    · exact mnist_weight_intervals_subset.1 (h0 k j)
    · exact mnist_weight_intervals_subset.2.1 (h1 k j)
    · omega
  have hreal : ∀ ℓ : Fin 2,
      memductanceMatrix academicMemductance (φ₀_pos ℓ) -
        memductanceMatrix academicMemductance (φ₀_neg ℓ) = M_hat ℓ := fun ℓ ↦ by
    ext k j
    have hmem := hpi ℓ k j
    rw [mem_Ioo] at hmem
    simp only [Matrix.sub_apply, memductanceMatrix_apply, φ₀_pos, φ₀_neg, Matrix.of_apply,
      academicMemductance_def]
    rw [Real.arctan_tan (by linarith) (by linarith),
      Real.arctan_tan (by linarith) (by linarith)]
    ring
  refine ⟨hreal, fun u_hat ↦ ?_⟩
  have hinf := practical_network_signed_inference_allClosed M_hat
  rw [solvesSignedInferenceProblem_def] at hinf
  have hsw_real : ∀ ℓ : Fin 2,
      memductanceMatrix academicMemductance (φ₀_pos ℓ) ⊙
        allClosedSwitches (n := practicalWidths) ℓ (20 / 2) -
      memductanceMatrix academicMemductance (φ₀_neg ℓ) ⊙
        allClosedSwitches (n := practicalWidths) ℓ (20 / 2) = M_hat ℓ := fun ℓ ↦ by
    rw [← hreal ℓ]; ext k j; simp [allClosedSwitches_apply]
  have hout := (hinf.2.2.2 u_hat φ₀_pos φ₀_neg hsw_real).2.2.2.1
  rw [inferenceDecode_def, show (20 : ℝ) / 2 = 10 by norm_num] at hout
  have hrest := practical_signed_restoration_of_switches φ₀_pos φ₀_neg
    (S_pos := allClosedSwitches (n := practicalWidths))
    (S_neg := allClosedSwitches (n := practicalWidths))
    (fun _ _ ↦ by ext a b; simp [allClosedSwitches_apply])
    (fun _ _ ↦ by ext a b; simp [allClosedSwitches_apply]) u_hat
  exact ⟨hout, hrest⟩

/-- Explicit positive-half initial flux realizing a switched memristor-pair weight
`w ∈ (-academicWMax, academicWMax)` (`Application2.tex`, lines 16--21). -/
noncomputable def switchedPairFluxPos (w : ℝ) : ℝ :=
  if w < -2 then 0 else if 2 < w then Real.tan (w - 2) else Real.tan (w / 2)

theorem switchedPairFluxPos_def (w : ℝ) :
    switchedPairFluxPos w =
      if w < -2 then 0 else if 2 < w then Real.tan (w - 2) else Real.tan (w / 2) := by rfl

/-- Explicit negative-half initial flux realizing a switched memristor-pair weight
`w ∈ (-academicWMax, academicWMax)` (`Application2.tex`, lines 16--21). -/
noncomputable def switchedPairFluxNeg (w : ℝ) : ℝ :=
  if w < -2 then Real.tan (-w - 2) else if 2 < w then 0 else Real.tan (-w / 2)

theorem switchedPairFluxNeg_def (w : ℝ) :
    switchedPairFluxNeg w =
      if w < -2 then Real.tan (-w - 2) else if 2 < w then 0 else Real.tan (-w / 2) := by rfl

/-- Binary switch setting `S⁺ ∈ {0, 1}` paired with `switchedPairFluxPos`. -/
noncomputable def switchedPairSwitchPos (w : ℝ) : ℝ :=
  if w < -2 then 0 else 1

theorem switchedPairSwitchPos_def (w : ℝ) :
    switchedPairSwitchPos w = if w < -2 then 0 else 1 := by rfl

/-- Binary switch setting `S⁻ ∈ {0, 1}` paired with `switchedPairFluxNeg`. -/
noncomputable def switchedPairSwitchNeg (w : ℝ) : ℝ :=
  if w < -2 then 1 else if 2 < w then 0 else 1

theorem switchedPairSwitchNeg_def (w : ℝ) :
    switchedPairSwitchNeg w = if w < -2 then 1 else if 2 < w then 0 else 1 := by rfl

theorem switchedPairSwitchPos_binary (w : ℝ) :
    switchedPairSwitchPos w = 0 ∨ switchedPairSwitchPos w = 1 := by
  rw [switchedPairSwitchPos_def]; split_ifs <;> simp

theorem switchedPairSwitchNeg_binary (w : ℝ) :
    switchedPairSwitchNeg w = 0 ∨ switchedPairSwitchNeg w = 1 := by
  rw [switchedPairSwitchNeg_def]; split_ifs <;> simp

/-- Exact scalar realization `W(φ⁺) S⁺ - W(φ⁻) S⁻ = w` for every
`w ∈ (-academicWMax, academicWMax)`. -/
theorem academicMemductance_switchedPair_eq {w : ℝ} (hw : w ∈ Ioo (-academicWMax) academicWMax) :
    academicMemductance (switchedPairFluxPos w) * switchedPairSwitchPos w -
      academicMemductance (switchedPairFluxNeg w) * switchedPairSwitchNeg w = w := by
  rw [mem_Ioo, academicWMax_def] at hw
  rw [switchedPairFluxPos_def, switchedPairFluxNeg_def, switchedPairSwitchPos_def,
    switchedPairSwitchNeg_def]
  by_cases hw_neg : w < -2
  · have hnw : -w ∈ Ioo academicWMin academicWMax := by
      rw [mem_Ioo, academicWMin_def, academicWMax_def]
      exact ⟨by linarith [Real.pi_gt_three], by linarith⟩
    simp only [hw_neg, ↓reduceIte, mul_zero, zero_sub, mul_one]
    rw [academicMemductance_tan_sub_two hnw, neg_neg]
  · by_cases hw_pos : 2 < w
    · have hw_mem : w ∈ Ioo academicWMin academicWMax := by
        rw [mem_Ioo, academicWMin_def, academicWMax_def]
        exact ⟨by linarith [Real.pi_gt_three], hw.2⟩
      simp only [hw_neg, ↓reduceIte, hw_pos, mul_one, mul_zero, sub_zero]
      exact academicMemductance_tan_sub_two hw_mem
    · simp only [hw_neg, ↓reduceIte, hw_pos, mul_one]
      rw [academicMemductance_def, academicMemductance_def,
        Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three]),
        Real.arctan_tan (by linarith [Real.pi_gt_three]) (by linarith [Real.pi_gt_three])]
      ring

/-- **Section VII-B Multi-Layer Switched Signed-Pair Inference**: for any `(784, 10, 10)` weight
matrices `M_hat` with all entries in `(-academicWMax, academicWMax)` (`(-2 - π/2, 2 + π/2)`),
the explicit switched memristor-pair circuit (`switchedPairFluxPos`, `switchedPairFluxNeg`,
`switchedPairSwitchPos`, `switchedPairSwitchNeg`) satisfies `IsSwitchMatrix`, realizes `M_hat` via
`W(φ₀⁺) ⊙ S⁺ - W(φ₀⁻) ⊙ S⁻ = M_hat`, solves `SolvesSignedInferenceProblem` at `τ = 5` (`T = 20`),
implements the doubled-row crossbar differential activation `P_k^ℓ = σ(J_dbl_k - J_dbl_{k+n_ℓ})`
(`Application2.tex`, line 24), and restores both flux matrices at `t = 10` and `t = 20`. -/
theorem practical_network_signed_inference_switched
    (M_hat : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (hM : ∀ (ℓ : Fin 2) (k : Fin (practicalWidths ℓ.succ))
      (j : Fin (practicalWidths ℓ.castSucc)), M_hat ℓ k j ∈ Ioo (-academicWMax) academicWMax) :
    let φ₀_pos : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxPos (M_hat ℓ k j)
    let φ₀_neg : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxNeg (M_hat ℓ k j)
    let Sp : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ switchedPairSwitchPos (M_hat ℓ k j)
    let Sn : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ switchedPairSwitchNeg (M_hat ℓ k j)
    (∀ ℓ : Fin 2, IsSwitchMatrix (Sp ℓ) ∧ IsSwitchMatrix (Sn ℓ)) ∧
    (∀ ℓ : Fin 2,
      memductanceMatrix academicMemductance (φ₀_pos ℓ) ⊙ Sp ℓ -
        memductanceMatrix academicMemductance (φ₀_neg ℓ) ⊙ Sn ℓ = M_hat ℓ) ∧
    SolvesSignedInferenceProblem (n := practicalWidths) practicalActivation academicMemductance
      M_hat 20 (inferenceEncode 5) (inferenceDecode 20) (fun ℓ _ ↦ Sp ℓ) (fun ℓ _ ↦ Sn ℓ) ∧
    ∀ u_hat : Fin (practicalWidths 0) → ℝ,
      let u := inferenceEncode 5 u_hat
      let S_pos : ∀ ℓ : Fin 2, ℝ →
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
        fun ℓ _ ↦ Sp ℓ
      let S_neg : ∀ ℓ : Fin 2, ℝ →
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
        fun ℓ _ ↦ Sn ℓ
      hardwareSignedOutput practicalActivation academicMemductance φ₀_pos φ₀_neg
        S_pos S_neg u 10 = annEval practicalActivation M_hat u_hat ∧
      PracticalDoubledCrossbarCorrect φ₀_pos φ₀_neg Sp Sn u ∧
      PracticalSignedFluxRestored φ₀_pos φ₀_neg S_pos S_neg u := by
  intro φ₀_pos φ₀_neg Sp Sn
  have hSw : ∀ ℓ : Fin 2, IsSwitchMatrix (Sp ℓ) ∧ IsSwitchMatrix (Sn ℓ) := fun ℓ ↦
    ⟨isSwitchMatrix_iff.mpr fun k j ↦ switchedPairSwitchPos_binary _,
     isSwitchMatrix_iff.mpr fun k j ↦ switchedPairSwitchNeg_binary _⟩
  have hreal : ∀ ℓ : Fin 2,
      memductanceMatrix academicMemductance (φ₀_pos ℓ) ⊙ Sp ℓ -
        memductanceMatrix academicMemductance (φ₀_neg ℓ) ⊙ Sn ℓ = M_hat ℓ := fun ℓ ↦ by
    ext k j
    simpa [φ₀_pos, φ₀_neg, Sp, Sn] using academicMemductance_switchedPair_eq (hM ℓ k j)
  have hinf := theorem_signed_inference_of_switches
    isActivationFunction_practicalActivation.continuous
    isActivationFunction_practicalActivation.odd
    isBoundedMonotoneMemductance_academicMemductance.continuous
    M_hat (by norm_num : (0 : ℝ) < 5) Sp Sn (fun ℓ ↦ (hSw ℓ).1) (fun ℓ ↦ (hSw ℓ).2)
  rw [show (4 : ℝ) * 5 = 20 by norm_num] at hinf
  refine ⟨hSw, hreal, hinf, fun u_hat ↦ ?_⟩
  rw [solvesSignedInferenceProblem_def] at hinf
  have hout := (hinf.2.2.2 u_hat φ₀_pos φ₀_neg hreal).2.2.2.1
  rw [inferenceDecode_def, show (20 : ℝ) / 2 = 10 by norm_num] at hout
  refine ⟨hout, fun ℓ t k ↦ ?_,
    practical_signed_restoration_of_switches φ₀_pos φ₀_neg (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) u_hat⟩
  exact (hardwareSigned_eq_doubledCrossbar practicalActivation academicMemductance φ₀_pos φ₀_neg
    (fun ℓ _ ↦ Sp ℓ) (fun ℓ _ ↦ Sn ℓ) (inferenceEncode 5 u_hat) ℓ t k).2.2.2

/-- **Section VII-B MNIST Switched Signed-Pair Theorem**: specializes
`practical_network_signed_inference_switched` to the empirical MNIST layer intervals
`(-1.8640, 1.8539)` (layer 1) and `(-0.5586, 0.5140)` (layer 2). -/
theorem mnist_network_signed_inference_switched
    (M_hat : ∀ ℓ : Fin 2,
      Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ)
    (h0 : ∀ k j, M_hat 0 k j ∈ Ioo (-1.8640 : ℝ) 1.8539)
    (h1 : ∀ k j, M_hat 1 k j ∈ Ioo (-0.5586 : ℝ) 0.5140) :
    let φ₀_pos : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxPos (M_hat ℓ k j)
    let φ₀_neg : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxNeg (M_hat ℓ k j)
    let Sp : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ switchedPairSwitchPos (M_hat ℓ k j)
    let Sn : ∀ ℓ : Fin 2,
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
      fun ℓ ↦ Matrix.of fun k j ↦ switchedPairSwitchNeg (M_hat ℓ k j)
    (∀ ℓ : Fin 2, IsSwitchMatrix (Sp ℓ) ∧ IsSwitchMatrix (Sn ℓ)) ∧
    (∀ ℓ : Fin 2,
      memductanceMatrix academicMemductance (φ₀_pos ℓ) ⊙ Sp ℓ -
        memductanceMatrix academicMemductance (φ₀_neg ℓ) ⊙ Sn ℓ = M_hat ℓ) ∧
    SolvesSignedInferenceProblem (n := practicalWidths) practicalActivation academicMemductance
      M_hat 20 (inferenceEncode 5) (inferenceDecode 20) (fun ℓ _ ↦ Sp ℓ) (fun ℓ _ ↦ Sn ℓ) ∧
    ∀ u_hat : Fin (practicalWidths 0) → ℝ,
      let u := inferenceEncode 5 u_hat
      let S_pos : ∀ ℓ : Fin 2, ℝ →
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
        fun ℓ _ ↦ Sp ℓ
      let S_neg : ∀ ℓ : Fin 2, ℝ →
        Matrix (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc)) ℝ :=
        fun ℓ _ ↦ Sn ℓ
      hardwareSignedOutput practicalActivation academicMemductance φ₀_pos φ₀_neg
        S_pos S_neg u 10 = annEval practicalActivation M_hat u_hat ∧
      PracticalDoubledCrossbarCorrect φ₀_pos φ₀_neg Sp Sn u ∧
      PracticalSignedFluxRestored φ₀_pos φ₀_neg S_pos S_neg u :=
  practical_network_signed_inference_switched M_hat fun ℓ k j ↦ by
    rcases ℓ with ⟨_ | _ | _, hℓ⟩
    · exact mnist_weight_intervals_subset.2.2 (mnist_weight_intervals_subset.1 (h0 k j))
    · exact mnist_weight_intervals_subset.2.2 (mnist_weight_intervals_subset.2.1 (h1 k j))
    · omega

/-- Unconditional non-degenerate witness instantiating both unswitched and switched multi-layer
signed-pair MNIST inference (`mnist_allClosed_inference_of_intervals` and
`mnist_network_signed_inference_switched`) on `mnistSampleNegativeWeightMatrix` (`-1 / 2` in every
entry, `Application2.tex`, lines 13--28). -/
theorem mnist_signed_inference_witness :
    let M_hat := mnistSampleNegativeWeightMatrix
    (∀ ℓ : Fin 2, M_hat ℓ ∉
      realizableMemductanceSet academicMemductance
        (Fin (practicalWidths ℓ.succ)) (Fin (practicalWidths ℓ.castSucc))) ∧
    (∀ u_hat : Fin (practicalWidths 0) → ℝ,
      let u := inferenceEncode 5 u_hat
      let S_all := allClosedSwitches (n := practicalWidths)
      hardwareSignedOutput practicalActivation academicMemductance
        (fun ℓ ↦ Matrix.of fun k j ↦ Real.tan (M_hat ℓ k j / 2))
        (fun ℓ ↦ Matrix.of fun k j ↦ Real.tan (-M_hat ℓ k j / 2))
        S_all S_all u 10 = annEval practicalActivation M_hat u_hat ∧
      PracticalSignedFluxRestored
        (fun ℓ ↦ Matrix.of fun k j ↦ Real.tan (M_hat ℓ k j / 2))
        (fun ℓ ↦ Matrix.of fun k j ↦ Real.tan (-M_hat ℓ k j / 2))
        S_all S_all u) ∧
    (∀ u_hat : Fin (practicalWidths 0) → ℝ,
      let u := inferenceEncode 5 u_hat
      hardwareSignedOutput practicalActivation academicMemductance
        (fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxPos (M_hat ℓ k j))
        (fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxNeg (M_hat ℓ k j))
        (fun ℓ _ ↦ Matrix.of fun k j ↦ switchedPairSwitchPos (M_hat ℓ k j))
        (fun ℓ _ ↦ Matrix.of fun k j ↦ switchedPairSwitchNeg (M_hat ℓ k j))
        u 10 = annEval practicalActivation M_hat u_hat ∧
      PracticalDoubledCrossbarCorrect
        (fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxPos (M_hat ℓ k j))
        (fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxNeg (M_hat ℓ k j))
        (fun ℓ ↦ Matrix.of fun k j ↦ switchedPairSwitchPos (M_hat ℓ k j))
        (fun ℓ ↦ Matrix.of fun k j ↦ switchedPairSwitchNeg (M_hat ℓ k j)) u ∧
      PracticalSignedFluxRestored
        (fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxPos (M_hat ℓ k j))
        (fun ℓ ↦ Matrix.of fun k j ↦ switchedPairFluxNeg (M_hat ℓ k j))
        (fun ℓ _ ↦ Matrix.of fun k j ↦ switchedPairSwitchPos (M_hat ℓ k j))
        (fun ℓ _ ↦ Matrix.of fun k j ↦ switchedPairSwitchNeg (M_hat ℓ k j)) u) := by
  obtain ⟨h0, h1, hnot⟩ := mnistSampleNegativeWeightMatrix_not_mem_realizable
  have hall := mnist_allClosed_inference_of_intervals mnistSampleNegativeWeightMatrix h0 h1
  have hsw := mnist_network_signed_inference_switched mnistSampleNegativeWeightMatrix h0 h1
  exact ⟨hnot, hall.2, hsw.2.2.2⟩

/-- Unconditional non-degenerate witness instantiating `corollary_reading_parallel_full` (horizon
`4 * 5 * 3 = 60`) and `parallelDiagonalWriting_of_wide_prefix` (`3 + 3 = 6` diagonal batches) on
the `(2, 3, 2)` academic network (`academicWidths` satisfies `min n_ℓ n_{ℓ+1} ≤ n_κ` for all
`κ ≤ ℓ`). -/
theorem academic_parallel_schedules_witness :
    SolvesReadingProblem (n := academicWidths) Real.tanh academicMemductance
      60 (readingParallelFullInput academicWidths 5)
      (readingParallelFullSwitches academicWidths_pos 5) ∧
    ∃ (T_batch : ∀ ℓ : Fin 2,
        Fin (max (academicWidths ℓ.castSucc) (academicWidths ℓ.succ)) → ℝ)
      (P₀ : ℝ → Fin (academicWidths 0) → ℝ)
      (S : ∀ ℓ : Fin 2, ℝ → Matrix (Fin (academicWidths ℓ.succ))
        (Fin (academicWidths ℓ.castSucc)) ℝ),
      (∀ ℓ r, 0 ≤ T_batch ℓ r) ∧
      SolvesWritingProblem Real.tanh academicMemductance (1 / 20) academicWeightMatrix
        (fun _ ↦ 0)
        (∑ ℓ : Fin 2, ∑ r : Fin (max (academicWidths ℓ.castSucc) (academicWidths ℓ.succ)),
          T_batch ℓ r) P₀ S := by
  have hσ := isActivationFunction_tanh
  have hW := isBoundedMonotoneMemductance_academicMemductance
  have hmax : maxInputWidth academicWidths = 3 := by
    refine le_antisymm ?_ (by simpa using le_maxInputWidth academicWidths 1)
    rw [maxInputWidth_def]
    refine Finset.sup_le fun κ _ ↦ ?_
    fin_cases κ <;> decide
  have hread := corollary_reading_parallel_full hσ hW.continuous hW.pos academicWidths_pos
    (by norm_num : (0 : ℝ) < 5)
  rw [hmax, show (4 : ℝ) * 5 * (3 : ℕ) = 60 by norm_num] at hread
  have hwide : ∀ (ℓ : Fin 2) (κ : Fin (ℓ.val + 1)),
      min (academicWidths ℓ.succ) (academicWidths ℓ.castSucc) ≤
        academicWidths ⟨κ.val, by omega⟩ := by
    intro ℓ κ
    fin_cases ℓ <;> fin_cases κ <;> decide
  have hwrite := parallelDiagonalWriting_of_wide_prefix hσ hW (by norm_num : (0 : ℝ) < 1 / 20)
    academicWeightMatrix_mem_realizable (α := fun _ ↦ academicAlpha) (T := fun _ ↦ 1)
    (fun ℓ ↦ ⟨academicAlpha_pos, zero_lt_one, academic_step_bound ℓ⟩) hwide (fun _ ↦ 0)
  exact ⟨hread, hwrite⟩

/-- Unconditional non-degenerate witness instantiating Remark 4 signed-pair reading
(`hardwareSigned_reading_pos_of_neg_zero`) and writing (`hardwareSigned_writing_pos_of_neg_zero`)
on the `(2, 3, 2)` network with `φ₀_pos = 0` and `φ₀_neg = 0`. -/
theorem academic_signed_reading_writing_witness :
    let φ₀ : ∀ ℓ : Fin 2,
        Matrix (Fin (academicWidths ℓ.succ)) (Fin (academicWidths ℓ.castSucc)) ℝ := fun _ ↦ 0
    let u_r := readingFullInput academicWidths_pos 5
    let S_r := readingFullSwitches academicWidths_pos 5
    ((∀ ℓ : Fin 2,
      hardwareSignedFluxPos Real.tanh academicMemductance φ₀ φ₀ S_r (fun _ _ ↦ 0) u_r ℓ 240 =
        φ₀ ℓ ∧
      hardwareSignedFluxNeg Real.tanh academicMemductance φ₀ φ₀ S_r (fun _ _ ↦ 0) u_r ℓ 240 =
        φ₀ ℓ) ∧
    (∀ φ₀_bar : ∀ ℓ : Fin 2,
        Matrix (Fin (academicWidths ℓ.succ)) (Fin (academicWidths ℓ.castSucc)) ℝ,
      (∀ (ℓ : Fin 2), ∀ t ∈ Icc 0 240,
        hardwareSignedCurrentPos Real.tanh academicMemductance φ₀ φ₀ S_r (fun _ _ ↦ 0) u_r ℓ t =
          hardwareSignedCurrentPos Real.tanh academicMemductance
            φ₀_bar φ₀ S_r (fun _ _ ↦ 0) u_r ℓ t) →
      ∀ ℓ : Fin 2, memductanceMatrix academicMemductance (φ₀ ℓ) =
        memductanceMatrix academicMemductance (φ₀_bar ℓ))) ∧
    ∃ (T_hat : ∀ ℓ : Fin 2,
        Matrix (Fin (academicWidths ℓ.succ)) (Fin (academicWidths ℓ.castSucc)) ℝ)
      (P₀ : ℝ → Fin (academicWidths 0) → ℝ)
      (S : ∀ ℓ : Fin 2, ℝ → Matrix (Fin (academicWidths ℓ.succ))
        (Fin (academicWidths ℓ.castSucc)) ℝ),
      let T_tot := ∑ ℓ : Fin 2, ∑ k, ∑ j, T_hat ℓ k j
      (∀ ℓ k j, 0 ≤ T_hat ℓ k j) ∧ 0 ≤ T_tot ∧
      (∀ (ℓ : Fin 2), ∀ t ∈ Icc 0 T_tot, IsSwitchMatrix (S ℓ t)) ∧
      (∀ ℓ k j,
        |academicWeightMatrix ℓ k j -
          academicMemductance (hardwareSignedFluxPos Real.tanh academicMemductance
            φ₀ φ₀ S (fun _ _ ↦ 0) P₀ ℓ T_tot k j)| ≤ 1 / 20) ∧
      (∀ ℓ, hardwareSignedFluxNeg Real.tanh academicMemductance
        φ₀ φ₀ S (fun _ _ ↦ 0) P₀ ℓ T_tot = φ₀ ℓ) := by
  have hσ := isActivationFunction_tanh
  have hW := isBoundedMonotoneMemductance_academicMemductance
  have hr := hardwareSigned_reading_pos_of_neg_zero hσ hW.continuous hW.pos academicWidths_pos
    (by norm_num : (0 : ℝ) < 5) (fun _ ↦ 0) (fun _ ↦ 0)
  rw [totalMemristorCount_academicWidths, show (4 : ℝ) * 5 * (12 : ℕ) = 240 by norm_num] at hr
  have hw := hardwareSigned_writing_pos_of_neg_zero hσ hW academicWidths_pos
    (by norm_num : (0 : ℝ) < 1 / 20) academicWeightMatrix_mem_realizable
    (α := fun _ ↦ academicAlpha) (T := fun _ ↦ 1)
    (fun ℓ ↦ ⟨academicAlpha_pos, zero_lt_one, academic_step_bound ℓ⟩) (fun _ ↦ 0) (fun _ ↦ 0)
  exact ⟨hr, hw⟩

/-- Unconditional non-degenerate witness instantiating Remark 4 negative-half single-memristor
reading (`hardwareSigned_reading_neg_single`) and writing (`hardwareSigned_writing_neg_single`)
on `academicWidths`, `Real.tanh`, `academicMemductance`, and `academicPathLayer2`
(`ℓ = 1, k = 1, j = 2`) with `τ = 5`, `α = academicAlpha`, `T = 1`, `ε = 1 / 20`,
`φ₀_pos = 0`, `φ₀_neg = 0`, `x₀ = 1`, and `W_d_neg = academicWeightMatrix 1`. -/
theorem academic_signed_neg_reading_writing_witness :
    let φ₀ : ∀ κ : Fin 2,
        Matrix (Fin (academicWidths κ.succ)) (Fin (academicWidths κ.castSucc)) ℝ := fun _ ↦ 0
    let k₂ : Fin (academicWidths (1 : Fin 2).succ) := ⟨1, by decide⟩
    let j₂ : Fin (academicWidths (1 : Fin 2).castSucc) := ⟨2, by decide⟩
    let S := pathSwitchSchedule academicPathLayer2
    let Sp : ∀ κ : Fin 2,
        ℝ → Matrix (Fin (academicWidths κ.succ)) (Fin (academicWidths κ.castSucc)) ℝ :=
      fun κ ↦ if κ = 1 then 0 else S κ
    let Sn : ∀ κ : Fin 2,
        ℝ → Matrix (Fin (academicWidths κ.succ)) (Fin (academicWidths κ.castSucc)) ℝ :=
      fun κ ↦ if h : κ = 1 then h ▸ S 1 else 0
    let u_r := readingSingleInput 5 academicPathLayer2
    ((∀ κ : Fin 2,
      hardwareSignedFluxPos Real.tanh academicMemductance φ₀ φ₀ Sp Sn u_r κ 10 = φ₀ κ ∧
      hardwareSignedFluxPos Real.tanh academicMemductance φ₀ φ₀ Sp Sn u_r κ 20 = φ₀ κ ∧
      hardwareSignedFluxNeg Real.tanh academicMemductance φ₀ φ₀ Sp Sn u_r κ 10 = φ₀ κ ∧
      hardwareSignedFluxNeg Real.tanh academicMemductance φ₀ φ₀ Sp Sn u_r κ 20 = φ₀ κ) ∧
    0 < hardwareSignedVoltage Real.tanh academicMemductance
      φ₀ φ₀ Sp Sn u_r (1 : Fin 2).castSucc 10 j₂ ∧
    academicMemductance (φ₀ 1 k₂ j₂) =
      hardwareSignedCurrentNeg Real.tanh academicMemductance φ₀ φ₀ Sp Sn u_r 1 10 k₂ /
        hardwareSignedVoltage Real.tanh academicMemductance
          φ₀ φ₀ Sp Sn u_r (1 : Fin 2).castSucc 10 j₂ ∧
    (∀ φ₀_neg_bar : ∀ κ : Fin 2,
        Matrix (Fin (academicWidths κ.succ)) (Fin (academicWidths κ.castSucc)) ℝ,
      (∀ t ∈ Icc 0 20,
        hardwareSignedCurrentNeg Real.tanh academicMemductance φ₀ φ₀ Sp Sn u_r 1 t =
          hardwareSignedCurrentNeg Real.tanh academicMemductance
            φ₀ φ₀_neg_bar Sp Sn u_r 1 t) →
      academicMemductance (φ₀ 1 k₂ j₂) = academicMemductance (φ₀_neg_bar 1 k₂ j₂))) ∧
    ∃ m : ℕ, 1 ≤ m ∧
      let T_hat : ℝ := (m : ℝ) * 1
      let u := writingSingleInput Real.tanh academicMemductance φ₀ academicPathLayer2
        academicAlpha 1 (academicWeightMatrix 1 k₂ j₂) 1 m
      0 ≤ T_hat ∧
        |academicWeightMatrix 1 k₂ j₂ -
          academicMemductance (hardwareSignedFluxNeg Real.tanh academicMemductance
            φ₀ φ₀ Sp Sn u 1 T_hat k₂ j₂)| ≤ 1 / 20 ∧
        hardwareSignedFluxPos Real.tanh academicMemductance φ₀ φ₀ Sp Sn u 1 T_hat = φ₀ 1 ∧
        (∀ κ : Fin 2, (1 : Fin 2).val < κ.val →
          hardwareSignedFluxPos Real.tanh academicMemductance φ₀ φ₀ Sp Sn u κ T_hat = φ₀ κ ∧
          hardwareSignedFluxNeg Real.tanh academicMemductance φ₀ φ₀ Sp Sn u κ T_hat = φ₀ κ) ∧
        (∀ κ : Fin 2, κ.val < (1 : Fin 2).val →
          hardwareSignedFluxNeg Real.tanh academicMemductance φ₀ φ₀ Sp Sn u κ T_hat = φ₀ κ) ∧
        (∀ (k' : Fin (academicWidths (1 : Fin 2).succ))
            (j' : Fin (academicWidths (1 : Fin 2).castSucc)),
          (k', j') ≠ (k₂, j₂) →
          hardwareSignedFluxNeg Real.tanh academicMemductance φ₀ φ₀ Sp Sn u 1 T_hat k' j' =
            φ₀ 1 k' j') := by
  intro φ₀ k₂ j₂ S Sp Sn u_r
  have hσ := isActivationFunction_tanh
  have hW := isBoundedMonotoneMemductance_academicMemductance
  have hr := hardwareSigned_reading_neg_single hσ hW.continuous hW.pos
    (by norm_num : (0 : ℝ) < 5) academicPathLayer2 φ₀ φ₀
  dsimp only at hr
  rw [show (2 : ℝ) * 5 = 10 by norm_num, show (4 : ℝ) * 5 = 20 by norm_num] at hr
  have hw := hardwareSigned_writing_neg_single hσ hW (by norm_num : (0 : ℝ) < 1 / 20)
    (1 : Fin 2) k₂ j₂ (academicWeightMatrix_mem_realizable 1)
    academicAlpha_pos zero_lt_one (academic_step_bound 1) academicPathLayer2 one_ne_zero φ₀ φ₀
  have hφ_mix : (fun κ : Fin 2 ↦ if h : κ = 1 then h ▸ φ₀ 1 else φ₀ κ) = φ₀ := by
    funext κ
    split_ifs with h
    · subst h; rfl
    · rfl
  dsimp only at hw
  rw [hφ_mix] at hw
  exact ⟨hr, hw⟩

end PracticalAndSignedWeights

end Papers.arxiv_2507_15324
