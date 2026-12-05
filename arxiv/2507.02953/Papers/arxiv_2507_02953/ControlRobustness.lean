module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksym Shamrai, "Closed-Form Robustness
   Bounds for Second-Order Pruning of Neural Controller Policies", arXiv:2507.02953 (v1),
   https://arxiv.org/abs/2507.02953. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02953.MultiLayerPerturbation

import Mathlib.MeasureTheory.Measure.Dirac.Basic
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Uniform State-Space Bounds and Closed-Loop Pruning Robustness Guarantees

Formalizes the uniform state-space bounds (`thm:robust`, `cor:multi`), the closed-loop trajectory
control-error bridges (`eq:control-bound`), and a concrete intended-domain non-vacuity witness for
Maksym Shamrai, *Closed-Form Robustness Bounds for Second-Order Pruning of Neural Controller
Policies* (`arXiv:2507.02953v1`), under standard Lean axioms.

## Source correspondence

`main.tex` (`sec:results`, `sec:setup`):
* `thm:robust` (uniform state-space & control-error bounds): `uniformLayerSensitivity`,
  `uniformLayerSensitivity_def`, `uniformLayerSensitivity_nonneg`, `layerSensitivity_le_uniform`,
  `uniformLayerSensitivity_eq_sSup`, `singleLayer_robustness_uniform_bound`,
  `eUniformLayerSensitivity`, `eUniformLayerSensitivity_def`, `eLayerSensitivity_le_eUniform`,
  `eSingleLayer_robustness_uniform_bound`, `satisfiesControlErrorBound_perturbLayer`,
  `singleLayer_satisfiesControlErrorBound`, `singleWeight_zeroEntry_satisfiesControlErrorBound`,
  `closedLoopTraj_oneStep_pruning_deviation_le`.
* `cor:multi` (uniform state-space & control-error bounds): `uniformLayerSensitivityMax`,
  `uniformLayerSensitivityMax_def`, `uniformLayerSensitivityMax_nonneg`,
  `layerSensitivityMax_le_uniform`, `uniformLayerSensitivityMax_eq_sSup`,
  `uniformLayerSensitivityAdd`, `uniformLayerSensitivityAdd_def`,
  `uniformLayerSensitivityAdd_nonneg`, `layerSensitivityAdd_le_uniform`,
  `uniformLayerSensitivityAdd_eq_sSup`, `multiLayer_robustness_uniform_max_bound`,
  `multiLayer_robustness_uniform_add_bound`,
  `multiLayer_robustness_uniform_of_spectral_nonexpansive`,
  `multiLayer_max_satisfiesControlErrorBound`, `multiLayer_add_satisfiesControlErrorBound`.
* Non-vacuity witnesses: `intended_domain_nonvacuity_witness`,
  `standing_hypotheses_nonvacuity_witness`.

## Formalization notes

See `Papers/arxiv_2507_02953/README.md` (`## Formalization Notes` and `## Refuted Key Results`),
`MultiLayerPerturbation.lean`, and `Counterexamples.lean` regarding unpruned multi-layer
sensitivities in `cor:multi`.
-/

public section

namespace Papers.arxiv_2507_02953

open NeuralNetwork
open scoped ENNReal NNReal Matrix.Norms.L2Operator

/-! ### 1. Uniform State-Space Sensitivities and Robustness Bounds -/

section UniformRobustness

private lemma sSup_norm_image_nonneg {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n))) :
    0 ≤ sSup (norm '' X) :=
  Real.sSup_nonneg fun _ ⟨s, _, hs⟩ ↦ hs ▸ norm_nonneg s

private lemma norm_le_sSup_image {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
    {s : EuclideanSpace ℝ (Fin n)} (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    ‖s‖ ≤ sSup (norm '' X) :=
  le_csSup hbdd ⟨s, hs, rfl⟩

private lemma uniformSensitivityWith_nonneg {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    {w : Fin L → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) (k : Fin L)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) :
    0 ≤ sSup (norm '' X) * (∏ ℓ ∈ Finset.univ.erase k, w ℓ) +
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), w ℓ) * ‖(θ i).2‖ :=
  add_nonneg
    (mul_nonneg (sSup_norm_image_nonneg X) (Finset.prod_nonneg fun ℓ _ ↦ hw ℓ))
    (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦ hw ℓ) (norm_nonneg (θ i).2))

private lemma sensitivity_le_uniform_aux {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    {w : Fin L → ℝ} (hw : ∀ ℓ, 0 ≤ w ℓ) (k : Fin L)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))}
    (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k, w ℓ) +
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), w ℓ) * ‖(θ i).2‖ ≤
    sSup (norm '' X) * (∏ ℓ ∈ Finset.univ.erase k, w ℓ) +
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), w ℓ) * ‖(θ i).2‖ :=
  add_le_add_left
    (mul_le_mul_of_nonneg_right (norm_le_sSup_image hs hbdd)
      (Finset.prod_nonneg fun ℓ _ ↦ hw ℓ)) _

private lemma sSup_image_norm_mul_add {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : X.Nonempty) (hbdd : BddAbove (norm '' X))
    {P : ℝ} (hP : 0 ≤ P) (B : ℝ) :
    sSup (norm '' X) * P + B = sSup ((fun s ↦ ‖s‖ * P + B) '' X) := by
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun s ↦ ‖s‖ * P + B
  have hbdd_f : BddAbove (f '' X) := by
    obtain ⟨M₀, hM₀⟩ := hbdd
    refine ⟨M₀ * P + B, ?_⟩
    rintro z ⟨s, hs, rfl⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_right (hM₀ ⟨s, hs, rfl⟩) hP) B
  refine le_antisymm ?_ ?_
  · rcases eq_or_lt_of_le hP with rfl | hP_pos
    · obtain ⟨s₀, hs₀⟩ := hX
      have hle : f s₀ ≤ sSup (f '' X) := le_csSup hbdd_f ⟨s₀, hs₀, rfl⟩
      simpa [f] using hle
    · have hsup_le : sSup (norm '' X) ≤ (sSup (f '' X) - B) / P := by
        refine csSup_le (hX.image norm) ?_
        rintro y ⟨s, hs, rfl⟩
        have hle : ‖s‖ * P + B ≤ sSup (f '' X) := le_csSup hbdd_f ⟨s, hs, rfl⟩
        exact (le_div_iff₀ hP_pos).mpr (by linarith)
      have hmul : sSup (norm '' X) * P ≤ sSup (f '' X) - B :=
        (le_div_iff₀ hP_pos).mp hsup_le
      linarith
  · refine csSup_le (hX.image f) ?_
    rintro z ⟨s, hs, rfl⟩
    exact add_le_add_left (mul_le_mul_of_nonneg_right (norm_le_sSup_image hs hbdd) hP) B

/-- Uniform state-space layer sensitivity over a set `X`, obtained by replacing `‖s‖` with
`sSup (norm '' X)` in `layerSensitivity M θ k s`. -/
@[expose] noncomputable def uniformLayerSensitivity {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) : ℝ :=
  sSup (norm '' X) * (∏ ℓ ∈ Finset.univ.erase k, ‖(θ ℓ).1‖) +
    ∑ i ∈ Finset.univ.filter (· < k),
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), ‖(θ ℓ).1‖) * ‖(θ i).2‖

/-- Definitional unfolding of `uniformLayerSensitivity`. -/
theorem uniformLayerSensitivity_def {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) :
    uniformLayerSensitivity M θ k X =
      sSup (norm '' X) * (∏ ℓ ∈ Finset.univ.erase k, ‖(θ ℓ).1‖) +
        ∑ i ∈ Finset.univ.filter (· < k),
          (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), ‖(θ ℓ).1‖) * ‖(θ i).2‖ :=
  rfl

/-- `uniformLayerSensitivity` is always nonnegative. -/
theorem uniformLayerSensitivity_nonneg {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) :
    0 ≤ uniformLayerSensitivity M θ k X := by
  rw [uniformLayerSensitivity_def]
  exact uniformSensitivityWith_nonneg M θ (fun ℓ ↦ norm_nonneg (θ ℓ).1) k X

/-- For any `s ∈ X` with `BddAbove (norm '' X)`, `layerSensitivity M θ k s` is bounded above by
`uniformLayerSensitivity M θ k X`. -/
theorem layerSensitivity_le_uniform {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))}
    (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    layerSensitivity M θ k s ≤ uniformLayerSensitivity M θ k X := by
  rw [layerSensitivity_def, uniformLayerSensitivity_def]
  exact sensitivity_le_uniform_aux M θ (fun ℓ ↦ norm_nonneg (θ ℓ).1) k hs hbdd

/-- On any nonempty norm-bounded set `X`, `uniformLayerSensitivity M θ k X` equals
`sSup ((fun s ↦ layerSensitivity M θ k s) '' X)`. -/
theorem uniformLayerSensitivity_eq_sSup {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    (hX : X.Nonempty) (hbdd : BddAbove (norm '' X)) :
    uniformLayerSensitivity M θ k X = sSup ((fun s ↦ layerSensitivity M θ k s) '' X) := by
  rw [uniformLayerSensitivity_def]
  simp_rw [layerSensitivity_def]
  exact sSup_image_norm_mul_add hX hbdd
    (Finset.prod_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1) _

/-- **Single-layer pruning robustness bound (uniform state-space form)**: for any `s ∈ X` with
`BddAbove (norm '' X)`, the output deviation is bounded by `‖δW‖ * layerSensitivity M θ k s`,
which in turn is bounded by `‖δW‖ * uniformLayerSensitivity M θ k X`. -/
theorem singleLayer_robustness_uniform_bound {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))}
    (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    ‖M.eval θ s - M.eval (perturbLayer M θ k δW) s‖ ≤ ‖δW‖ * layerSensitivity M θ k s ∧
      ‖δW‖ * layerSensitivity M θ k s ≤ ‖δW‖ * uniformLayerSensitivity M θ k X :=
  ⟨singleLayer_robustness_bound M θ hact k δW s,
    mul_le_mul_of_nonneg_left (layerSensitivity_le_uniform M θ k hs hbdd) (norm_nonneg δW)⟩

/-- Unconditional `ℝ≥0∞`-valued uniform layerwise sensitivity over `X`, using
`⨆ s ∈ X, (‖s‖₊ : ℝ≥0∞)` without any boundedness assumption on `X`. -/
@[expose] noncomputable def eUniformLayerSensitivity {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) : ℝ≥0∞ :=
  (⨆ s ∈ X, (‖s‖₊ : ℝ≥0∞)) * (∏ ℓ ∈ Finset.univ.erase k, (‖(θ ℓ).1‖₊ : ℝ≥0∞)) +
    ∑ i ∈ Finset.univ.filter (· < k),
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), (‖(θ ℓ).1‖₊ : ℝ≥0∞)) *
        (‖(θ i).2‖₊ : ℝ≥0∞)

/-- Definitional unfolding of `eUniformLayerSensitivity`. -/
theorem eUniformLayerSensitivity_def {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) :
    eUniformLayerSensitivity M θ k X =
      (⨆ s ∈ X, (‖s‖₊ : ℝ≥0∞)) * (∏ ℓ ∈ Finset.univ.erase k, (‖(θ ℓ).1‖₊ : ℝ≥0∞)) +
        ∑ i ∈ Finset.univ.filter (· < k),
          (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), (‖(θ ℓ).1‖₊ : ℝ≥0∞)) *
            (‖(θ i).2‖₊ : ℝ≥0∞) :=
  rfl

private lemma ofReal_norm_eq {E : Type*} [SeminormedAddCommGroup E] (v : E) :
    ENNReal.ofReal ‖v‖ = (‖v‖₊ : ℝ≥0∞) := by
  rw [← coe_nnNorm v, ENNReal.ofReal_coe_nnreal]

/-- For any `s ∈ X` (with no boundedness assumption), `ENNReal.ofReal (layerSensitivity M θ k s)`
is bounded above by `eUniformLayerSensitivity M θ k X`. -/
theorem eLayerSensitivity_le_eUniform {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (k : Fin L)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))} (hs : s ∈ X) :
    ENNReal.ofReal (layerSensitivity M θ k s) ≤ eUniformLayerSensitivity M θ k X := by
  rw [layerSensitivity_def, eUniformLayerSensitivity_def]
  have hterm1_nonneg : 0 ≤ ‖s‖ * (∏ ℓ ∈ Finset.univ.erase k, ‖(θ ℓ).1‖) :=
    mul_nonneg (norm_nonneg s) (Finset.prod_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1)
  have hterm2_nonneg : ∀ i ∈ Finset.univ.filter (· < k),
      0 ≤ (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), ‖(θ ℓ).1‖) * ‖(θ i).2‖ :=
    fun i _ ↦ mul_nonneg (Finset.prod_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1) (norm_nonneg (θ i).2)
  rw [ENNReal.ofReal_add hterm1_nonneg (Finset.sum_nonneg hterm2_nonneg)]
  rw [ENNReal.ofReal_mul (norm_nonneg s), ofReal_norm_eq]
  have hprod1 :
      ENNReal.ofReal (∏ ℓ ∈ Finset.univ.erase k, ‖(θ ℓ).1‖) =
        ∏ ℓ ∈ Finset.univ.erase k, (‖(θ ℓ).1‖₊ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_prod_of_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1]
    exact Finset.prod_congr rfl fun ℓ _ ↦ ofReal_norm_eq (θ ℓ).1
  have hsum2 :
      ENNReal.ofReal (∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), ‖(θ ℓ).1‖) * ‖(θ i).2‖) =
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), (‖(θ ℓ).1‖₊ : ℝ≥0∞)) *
          (‖(θ i).2‖₊ : ℝ≥0∞) := by
    rw [ENNReal.ofReal_sum_of_nonneg hterm2_nonneg]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ENNReal.ofReal_mul (Finset.prod_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1),
      ENNReal.ofReal_prod_of_nonneg fun ℓ _ ↦ norm_nonneg (θ ℓ).1,
      ofReal_norm_eq (θ i).2]
    congr 1
    exact Finset.prod_congr rfl fun ℓ _ ↦ ofReal_norm_eq (θ ℓ).1
  rw [hprod1, hsum2]
  exact add_le_add_left
    (mul_le_mul_of_nonneg_right (le_biSup (fun x ↦ (‖x‖₊ : ℝ≥0∞)) hs) zero_le) _

/-- **Unconditional `ℝ≥0∞` uniform single-layer pruning robustness bound**: for any `s ∈ X`
(with zero boundedness assumptions on `X`), the `ℝ≥0∞` output deviation is at most
`(‖δW‖₊ : ℝ≥0∞) * eUniformLayerSensitivity M θ k X`. -/
theorem eSingleLayer_robustness_uniform_bound {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))} (hs : s ∈ X) :
    (‖M.eval θ s - M.eval (perturbLayer M θ k δW) s‖₊ : ℝ≥0∞) ≤
      (‖δW‖₊ : ℝ≥0∞) * eUniformLayerSensitivity M θ k X := by
  have hle := ENNReal.ofReal_le_ofReal (singleLayer_robustness_bound M θ hact k δW s)
  rw [ofReal_norm_eq, ENNReal.ofReal_mul (norm_nonneg δW), ofReal_norm_eq] at hle
  exact hle.trans (mul_le_mul_of_nonneg_left (eLayerSensitivity_le_eUniform M θ k hs) zero_le)

/-- Uniform state-space multi-layer sensitivity (max form) over a set `X`. -/
@[expose] noncomputable def uniformLayerSensitivityMax {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) : ℝ :=
  let w : Fin L → ℝ := fun ℓ ↦
    if ℓ ∈ S then max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖ else ‖(θ ℓ).1‖
  sSup (norm '' X) * (∏ ℓ ∈ Finset.univ.erase k, w ℓ) +
    ∑ i ∈ Finset.univ.filter (· < k),
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), w ℓ) * ‖(θ i).2‖

/-- Definitional unfolding of `uniformLayerSensitivityMax`. -/
theorem uniformLayerSensitivityMax_def {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) :
    uniformLayerSensitivityMax M θ S δW k X =
      sSup (norm '' X) * (∏ ℓ ∈ Finset.univ.erase k,
        if ℓ ∈ S then max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖ else ‖(θ ℓ).1‖) +
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k),
          if ℓ ∈ S then max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖ else ‖(θ ℓ).1‖) * ‖(θ i).2‖ :=
  rfl

private lemma weightMax_nonneg {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (ℓ : Fin L) :
    0 ≤ if ℓ ∈ S then max ‖(θ ℓ).1‖ ‖(θ ℓ).1 + δW ℓ‖ else ‖(θ ℓ).1‖ := by
  split_ifs <;> positivity

/-- `uniformLayerSensitivityMax` is always nonnegative. -/
theorem uniformLayerSensitivityMax_nonneg {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) :
    0 ≤ uniformLayerSensitivityMax M θ S δW k X := by
  rw [uniformLayerSensitivityMax_def]
  exact uniformSensitivityWith_nonneg M θ (weightMax_nonneg M θ S δW) k X

/-- For any `s ∈ X` with `BddAbove (norm '' X)`, `layerSensitivityMax M θ S δW k s` is bounded
above by `uniformLayerSensitivityMax M θ S δW k X`. -/
theorem layerSensitivityMax_le_uniform {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))}
    (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    layerSensitivityMax M θ S δW k s ≤ uniformLayerSensitivityMax M θ S δW k X := by
  rw [layerSensitivityMax_def, uniformLayerSensitivityMax_def]
  exact sensitivity_le_uniform_aux M θ (weightMax_nonneg M θ S δW) k hs hbdd

/-- On any nonempty norm-bounded set `X`, `uniformLayerSensitivityMax M θ S δW k X` equals
`sSup ((fun s ↦ layerSensitivityMax M θ S δW k s) '' X)`. -/
theorem uniformLayerSensitivityMax_eq_sSup {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    (hX : X.Nonempty) (hbdd : BddAbove (norm '' X)) :
    uniformLayerSensitivityMax M θ S δW k X =
      sSup ((fun s ↦ layerSensitivityMax M θ S δW k s) '' X) := by
  rw [uniformLayerSensitivityMax_def]
  simp_rw [layerSensitivityMax_def]
  exact sSup_image_norm_mul_add hX hbdd
    (Finset.prod_nonneg fun ℓ _ ↦ weightMax_nonneg M θ S δW ℓ) _

/-- Uniform state-space multi-layer sensitivity (additive form) over a set `X`. -/
@[expose] noncomputable def uniformLayerSensitivityAdd {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) : ℝ :=
  let w : Fin L → ℝ := fun ℓ ↦
    if ℓ ∈ S then ‖(θ ℓ).1‖ + ‖δW ℓ‖ else ‖(θ ℓ).1‖
  sSup (norm '' X) * (∏ ℓ ∈ Finset.univ.erase k, w ℓ) +
    ∑ i ∈ Finset.univ.filter (· < k),
      (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), w ℓ) * ‖(θ i).2‖

/-- Definitional unfolding of `uniformLayerSensitivityAdd`. -/
theorem uniformLayerSensitivityAdd_def {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) :
    uniformLayerSensitivityAdd M θ S δW k X =
      sSup (norm '' X) * (∏ ℓ ∈ Finset.univ.erase k,
        if ℓ ∈ S then ‖(θ ℓ).1‖ + ‖δW ℓ‖ else ‖(θ ℓ).1‖) +
      ∑ i ∈ Finset.univ.filter (· < k),
        (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k),
          if ℓ ∈ S then ‖(θ ℓ).1‖ + ‖δW ℓ‖ else ‖(θ ℓ).1‖) * ‖(θ i).2‖ :=
  rfl

private lemma weightAdd_nonneg {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (ℓ : Fin L) :
    0 ≤ if ℓ ∈ S then ‖(θ ℓ).1‖ + ‖δW ℓ‖ else ‖(θ ℓ).1‖ := by
  split_ifs <;> positivity

/-- `uniformLayerSensitivityAdd` is always nonnegative. -/
theorem uniformLayerSensitivityAdd_nonneg {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) :
    0 ≤ uniformLayerSensitivityAdd M θ S δW k X := by
  rw [uniformLayerSensitivityAdd_def]
  exact uniformSensitivityWith_nonneg M θ (weightAdd_nonneg M θ S δW) k X

/-- For any `s ∈ X` with `BddAbove (norm '' X)`, `layerSensitivityAdd M θ S δW k s` is bounded
above by `uniformLayerSensitivityAdd M θ S δW k X`. -/
theorem layerSensitivityAdd_le_uniform {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))}
    (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    layerSensitivityAdd M θ S δW k s ≤ uniformLayerSensitivityAdd M θ S δW k X := by
  rw [layerSensitivityAdd_def, uniformLayerSensitivityAdd_def]
  exact sensitivity_le_uniform_aux M θ (weightAdd_nonneg M θ S δW) k hs hbdd

/-- On any nonempty norm-bounded set `X`, `uniformLayerSensitivityAdd M θ S δW k X` equals
`sSup ((fun s ↦ layerSensitivityAdd M θ S δW k s) '' X)`. -/
theorem uniformLayerSensitivityAdd_eq_sSup {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (k : Fin L) {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    (hX : X.Nonempty) (hbdd : BddAbove (norm '' X)) :
    uniformLayerSensitivityAdd M θ S δW k X =
      sSup ((fun s ↦ layerSensitivityAdd M θ S δW k s) '' X) := by
  rw [uniformLayerSensitivityAdd_def]
  simp_rw [layerSensitivityAdd_def]
  exact sSup_image_norm_mul_add hX hbdd
    (Finset.prod_nonneg fun ℓ _ ↦ weightAdd_nonneg M θ S δW ℓ) _

/-- **Repaired multi-layer pruning robustness bound (max form, uniform state-space)**: for any
`s ∈ X` with `BddAbove (norm '' X)`, the output deviation is bounded by the state-dependent sum
`∑ k ∈ S, ‖δW k‖ * layerSensitivityMax M θ S δW k s`, which in turn is bounded by
`∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivityMax M θ S δW k X`. -/
theorem multiLayer_robustness_uniform_max_bound {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))}
    (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ ≤
      ∑ k ∈ S, ‖δW k‖ * layerSensitivityMax M θ S δW k s ∧
    ∑ k ∈ S, ‖δW k‖ * layerSensitivityMax M θ S δW k s ≤
      ∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivityMax M θ S δW k X :=
  ⟨multiLayer_robustness_max_bound M θ hact S δW s,
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (layerSensitivityMax_le_uniform M θ S δW k hs hbdd)
        (norm_nonneg (δW k))⟩

/-- **Repaired multi-layer pruning robustness bound (additive form, uniform state-space)**: for
any `s ∈ X` with `BddAbove (norm '' X)`, the output deviation is bounded by
`∑ k ∈ S, ‖δW k‖ * layerSensitivityAdd M θ S δW k s`, which in turn is bounded by
`∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivityAdd M θ S δW k X`. -/
theorem multiLayer_robustness_uniform_add_bound {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))}
    (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ ≤
      ∑ k ∈ S, ‖δW k‖ * layerSensitivityAdd M θ S δW k s ∧
    ∑ k ∈ S, ‖δW k‖ * layerSensitivityAdd M θ S δW k s ≤
      ∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivityAdd M θ S δW k X :=
  ⟨multiLayer_robustness_add_bound M θ hact S δW s,
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (layerSensitivityAdd_le_uniform M θ S δW k hs hbdd)
        (norm_nonneg (δW k))⟩

/-- **Multi-layer pruning robustness bound under non-expansive weight updates (uniform
state-space)**: when `‖(θ ℓ).1 + δW ℓ‖ ≤ ‖(θ ℓ).1‖` for all `ℓ ∈ S`, for any `s ∈ X` with
`BddAbove (norm '' X)`, the output deviation is bounded by
`∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s`, which in turn is bounded by
`∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivity M θ k X`. -/
theorem multiLayer_robustness_uniform_of_spectral_nonexpansive {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    (hnorm : ∀ ℓ ∈ S, ‖(θ ℓ).1 + δW ℓ‖ ≤ ‖(θ ℓ).1‖)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))}
    {s : EuclideanSpace ℝ (Fin (M.width 0))}
    (hs : s ∈ X) (hbdd : BddAbove (norm '' X)) :
    ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ ≤
      ∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s ∧
    ∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s ≤
      ∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivity M θ k X :=
  ⟨multiLayer_robustness_of_spectral_nonexpansive M θ hact S δW hnorm s,
    Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_left (layerSensitivity_le_uniform M θ k hs hbdd)
        (norm_nonneg (δW k))⟩

end UniformRobustness

/-! ### 3. Closed-Loop Control-Error Bridges (`eq:control-bound`) -/

section ControlBridges

/-- Single-layer weight pruning `perturbLayer M θ k δW` satisfies `SatisfiesControlErrorBound` on
any norm-bounded state set `X` with explicit spectral-norm budget `‖δW‖ * C_max`. -/
theorem satisfiesControlErrorBound_perturbLayer {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M)
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))) {R : ℝ}
    (hX : ∀ x ∈ X, ‖x‖ ≤ R) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ) :
    SatisfiesControlErrorBound M X θ (perturbLayer M θ k δW)
      (‖δW‖ * (R * (∏ ℓ ∈ Finset.univ.erase k, ‖(θ ℓ).1‖) +
        ∑ i ∈ Finset.univ.filter (· < k),
          (∏ ℓ ∈ Finset.univ.filter (fun ℓ ↦ i < ℓ ∧ ℓ ≠ k), ‖(θ ℓ).1‖) *
            ‖(θ i).2‖)) := by
  intro x hx
  rw [neuralPolicy_apply, neuralPolicy_apply]
  refine (singleLayer_robustness_bound M θ hact k δW x).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg δW)
  rw [layerSensitivity_def]
  gcongr
  exact hX x hx

/-- Single-layer weight pruning satisfies `SatisfiesControlErrorBound` with the closed-form
uniform worst-case budget `‖δW‖ * uniformLayerSensitivity M θ k X`. -/
theorem singleLayer_satisfiesControlErrorBound {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))} (hbdd : BddAbove (norm '' X)) :
    SatisfiesControlErrorBound M X θ (perturbLayer M θ k δW)
      (‖δW‖ * uniformLayerSensitivity M θ k X) := by
  intro x hx
  rw [neuralPolicy_apply, neuralPolicy_apply]
  have h := singleLayer_robustness_uniform_bound M θ hact k δW hx hbdd
  exact h.1.trans h.2

/-- Single-weight OBD entry-zeroing pruning satisfies `SatisfiesControlErrorBound` on any
norm-bounded state space `X` with budget `|(θ k).1 p q| * uniformLayerSensitivity M θ k X`. -/
theorem singleWeight_zeroEntry_satisfiesControlErrorBound {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (k : Fin L)
    (p : Fin (M.width k.succ)) (q : Fin (M.width k.castSucc))
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))} (hbdd : BddAbove (norm '' X)) :
    SatisfiesControlErrorBound M X θ
      (perturbLayer M θ k (zeroEntry (θ k).1 p q - (θ k).1))
      (|(θ k).1 p q| * uniformLayerSensitivity M θ k X) := by
  have hnorm : ‖zeroEntry (θ k).1 p q - (θ k).1‖ = |(θ k).1 p q| := by
    rw [zeroEntry_sub_self, l2_opNorm_single, abs_neg]
  exact (singleLayer_satisfiesControlErrorBound M θ hact k
    (zeroEntry (θ k).1 p q - (θ k).1) hbdd).mono
    (mul_le_mul_of_nonneg_right hnorm.le (uniformLayerSensitivity_nonneg M θ k X))

/-- Simultaneous multi-layer pruning satisfies `SatisfiesControlErrorBound` with the max-envelope
uniform worst-case budget `∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivityMax M θ S δW k X`. -/
theorem multiLayer_max_satisfiesControlErrorBound {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))} (hbdd : BddAbove (norm '' X)) :
    SatisfiesControlErrorBound M X θ (perturbLayers M θ S δW)
      (∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivityMax M θ S δW k X) := by
  intro x hx
  rw [neuralPolicy_apply, neuralPolicy_apply]
  have h := multiLayer_robustness_uniform_max_bound M θ hact S δW hx hbdd
  exact h.1.trans h.2

/-- Simultaneous multi-layer pruning satisfies `SatisfiesControlErrorBound` with the
additive-envelope uniform budget `∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivityAdd M θ S δW k X`. -/
theorem multiLayer_add_satisfiesControlErrorBound {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M) (S : Finset (Fin L))
    (δW : (k : Fin L) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {X : Set (EuclideanSpace ℝ (Fin (M.width 0)))} (hbdd : BddAbove (norm '' X)) :
    SatisfiesControlErrorBound M X θ (perturbLayers M θ S δW)
      (∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivityAdd M θ S δW k X) := by
  intro x hx
  rw [neuralPolicy_apply, neuralPolicy_apply]
  have h := multiLayer_robustness_uniform_add_bound M θ hact S δW hx hbdd
  exact h.1.trans h.2

/-- Along any closed-loop trajectory `x_t = closedLoopTraj f (neuralPolicy M θ) x₀ t` remaining
in a norm-bounded invariant state space `X`, single-layer pruning of layer `k` by `δW` perturbs
the one-step transition `f(x_t, ·)` by at most `Lu * (‖δW‖ * uniformLayerSensitivity M θ k X)` at
every time step `t : ℕ`. -/
theorem closedLoopTraj_oneStep_pruning_deviation_le {L : ℕ}
    (M : EuclideanMLP L) (θ : M.Params)
    (hact : IsReLUTypeActivations M)
    (f : EuclideanSpace ℝ (Fin (M.width 0)) →
      EuclideanSpace ℝ (Fin (M.width (Fin.last L))) →
      EuclideanSpace ℝ (Fin (M.width 0)))
    (X : Set (EuclideanSpace ℝ (Fin (M.width 0))))
    (U : Set (EuclideanSpace ℝ (Fin (M.width (Fin.last L)))))
    (hf_inv : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X)
    (hπ_mem : ∀ x ∈ X, neuralPolicy M θ x ∈ U)
    {Lu : ℝ} (hf_lip : ∀ x u₁ u₂, ‖f x u₁ - f x u₂‖ ≤ Lu * ‖u₁ - u₂‖) (hLu : 0 ≤ Lu)
    (hbdd : BddAbove (norm '' X)) (k : Fin L)
    (δW : Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
    {x₀ : EuclideanSpace ℝ (Fin (M.width 0))} (hx₀ : x₀ ∈ X) (t : ℕ) :
    let x_t := closedLoopTraj f (neuralPolicy M θ) x₀ t
    ‖f x_t (neuralPolicy M θ x_t) - f x_t (neuralPolicy M (perturbLayer M θ k δW) x_t)‖ ≤
      Lu * (‖δW‖ * uniformLayerSensitivity M θ k X) :=
  oneStep_transition_deviation_le M f X θ (perturbLayer M θ k δW) hf_lip hLu
    (singleLayer_satisfiesControlErrorBound M θ hact k δW hbdd)
    (closedLoopTraj_mem f (neuralPolicy M θ) X U hf_inv hπ_mem hx₀ t)

end ControlBridges

/-! ### 4. Intended-Domain Non-Vacuity Witness -/

section NonvacuityWitness

/-- Explicit non-degenerate 2-layer ReLU MLP controller with widths `2 → 2 → 2`, non-zero weight
matrices `W₀, W₁`, non-zero bias vectors `b₀, b₁`, nonempty bounded state space
`X = Metric.closedBall 0 1`, and non-zero weight perturbation `δW`, simultaneously satisfying all
hypotheses of the robustness bounds with strictly positive sensitivities. -/
theorem intended_domain_nonvacuity_witness :
    ∃ (M : EuclideanMLP 2) (θ : M.Params)
      (X : Set (EuclideanSpace ℝ (Fin (M.width 0))))
      (s : EuclideanSpace ℝ (Fin (M.width 0)))
      (δW : Matrix (Fin (M.width (0 : Fin 2).succ))
        (Fin (M.width (0 : Fin 2).castSucc)) ℝ),
      M.width = (fun _ ↦ 2) ∧
      (θ 0).1 ≠ 0 ∧ (θ 1).1 ≠ 0 ∧
      (θ 0).2 ≠ 0 ∧ (θ 1).2 ≠ 0 ∧
      IsReLUTypeActivations M ∧
      X = Metric.closedBall 0 1 ∧
      s ∈ X ∧
      X.Nonempty ∧
      BddAbove (norm '' X) ∧
      δW ≠ 0 ∧
      0 < ‖δW‖ ∧
      0 < layerSensitivity M θ 0 s ∧
      0 < uniformLayerSensitivity M θ 0 X := by
  let M : EuclideanMLP 2 :=
    { width := fun _ ↦ 2
      activation := fun _ ↦ Real.relu }
  let W₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1]]
  let W₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
  let b₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let b₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  let θ : M.Params := fun ℓ ↦ if ℓ = 0 then (W₀, b₀) else (W₁, b₁)
  let X : Set (EuclideanSpace ℝ (Fin (M.width 0))) := Metric.closedBall 0 1
  let s : EuclideanSpace ℝ (Fin (M.width 0)) := !₂[1, 0]
  let δW : Matrix (Fin (M.width (0 : Fin 2).succ))
      (Fin (M.width (0 : Fin 2).castSucc)) ℝ :=
    Matrix.of ![![1 / 2, 0], ![0, 0]]
  have hW₀_ne : (θ 0).1 ≠ 0 := by
    intro h
    have h00 : (θ 0).1 0 0 = 0 := congrFun (congrFun h 0) 0
    simp [θ, W₀] at h00
  have hW₁_ne : (θ 1).1 ≠ 0 := by
    intro h
    have h00 : (θ 1).1 0 0 = 0 := congrFun (congrFun h 0) 0
    simp [θ, W₁] at h00
  have hb₀_ne : (θ 0).2 ≠ 0 := by
    intro h
    have h0 : (θ 0).2 0 = 0 := congrArg (fun v ↦ v 0) h
    simp [θ, b₀] at h0
  have hb₁_ne : (θ 1).2 ≠ 0 := by
    intro h
    have h1 : (θ 1).2 1 = 0 := congrArg (fun v ↦ v 1) h
    simp [θ, b₁] at h1
  have hs_norm : ‖s‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [s, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_two]
    norm_num
  have hs_mem : s ∈ X := by
    change s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
    rw [Metric.mem_closedBall, dist_zero_right, hs_norm]
  have hbdd : BddAbove (norm '' X) := by
    refine ⟨1, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 at hx
    simpa [dist_zero_right] using Metric.mem_closedBall.mp hx
  have hδW_ne : δW ≠ 0 := by
    intro h
    have h00 : δW 0 0 = 0 := congrFun (congrFun h 0) 0
    simp [δW] at h00
  have hδW_norm : 0 < ‖δW‖ := by
    have hle := Matrix.norm_apply_le_l2_opNorm δW 0 0
    have hval : ‖δW 0 0‖ = 1 / 2 := by simp [δW]
    linarith
  have hW₁_norm : 1 ≤ ‖(θ 1).1‖ := by
    have hle := Matrix.norm_apply_le_l2_opNorm (θ 1).1 0 0
    have hval : ‖(θ 1).1 0 0‖ = 1 := by simp [θ, W₁]
    linarith
  have hsens_pos : 0 < layerSensitivity M θ 0 s := by
    rw [layerSensitivity_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hfilt : (Finset.univ : Finset (Fin 2)).filter (· < (0 : Fin 2)) = ∅ := by decide
    rw [herase, hfilt, Finset.prod_singleton, Finset.sum_empty, add_zero]
    change 0 < ‖s‖ * ‖(θ 1).1‖
    rw [hs_norm, one_mul]
    linarith
  have hunif_pos : 0 < uniformLayerSensitivity M θ 0 X :=
    lt_of_lt_of_le hsens_pos (layerSensitivity_le_uniform M θ 0 hs_mem hbdd)
  exact ⟨M, θ, X, s, δW, rfl, hW₀_ne, hW₁_ne, hb₀_ne, hb₁_ne, relu_isReLUType (fun _ ↦ 2),
    rfl, hs_mem, ⟨s, hs_mem⟩, hbdd, hδW_ne, hδW_norm, hsens_pos, hunif_pos⟩

/-- Explicit non-degenerate witness simultaneously satisfying all standing hypotheses of the paper
(controlled dynamics, invariant state/action balls, neural feedback policy, discounted return with
probability initial measure and bounded reward, entry-zeroing pruning, and strictly positive
pointwise and uniform layer sensitivities). -/
theorem standing_hypotheses_nonvacuity_witness :
    ∃ (M : EuclideanMLP 2) (θ : M.Params)
      (f : EuclideanSpace ℝ (Fin (M.width 0)) →
        EuclideanSpace ℝ (Fin (M.width (Fin.last 2))) →
        EuclideanSpace ℝ (Fin (M.width 0)))
      (X : Set (EuclideanSpace ℝ (Fin (M.width 0))))
      (U : Set (EuclideanSpace ℝ (Fin (M.width (Fin.last 2)))))
      (r : EuclideanSpace ℝ (Fin (M.width 0)) →
        EuclideanSpace ℝ (Fin (M.width (Fin.last 2))) → ℝ)
      (γ : ℝ)
      (μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (M.width 0))))
      (s : EuclideanSpace ℝ (Fin (M.width 0)))
      (δW : Matrix (Fin (M.width (0 : Fin 2).succ))
        (Fin (M.width (0 : Fin 2).castSucc)) ℝ),
      M.width = (fun _ ↦ 2) ∧
      IsReLUTypeActivations M ∧
      Continuous (Function.uncurry f) ∧
      X = Metric.closedBall 0 2 ∧
      U = Metric.closedBall 0 4 ∧
      X.Nonempty ∧
      BddAbove (norm '' X) ∧
      (∀ x ∈ X, ∀ a ∈ U, f x a ∈ X) ∧
      (∀ x ∈ X, neuralPolicy M θ x ∈ U) ∧
      γ = 1 / 2 ∧
      0 ≤ γ ∧ γ < 1 ∧
      MeasureTheory.IsProbabilityMeasure μ ∧
      (∀ᵐ x₀ ∂μ, x₀ ∈ X) ∧
      Continuous (Function.uncurry r) ∧
      (∀ x a, |r x a| ≤ 1) ∧
      IsEntryZeroingPruning ((θ 0).1 + δW) (θ 0).1 ∧
      δW ≠ 0 ∧
      0 < ‖δW‖ ∧
      s ∈ X ∧
      0 < layerSensitivity M θ 0 s ∧
      0 < uniformLayerSensitivity M θ 0 X := by
  let M : EuclideanMLP 2 :=
    { width := fun _ ↦ 2
      activation := fun _ ↦ Real.relu }
  let W : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  let θ : M.Params := fun _ ↦ (W, (0 : EuclideanSpace ℝ (Fin 2)))
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x u ↦ (1 / 2 : ℝ) • x + (1 / 4 : ℝ) • u
  let X : Set (EuclideanSpace ℝ (Fin (M.width 0))) := Metric.closedBall 0 2
  let U : Set (EuclideanSpace ℝ (Fin (M.width (Fin.last 2)))) := Metric.closedBall 0 4
  let r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ (1 : ℝ)
  let s : EuclideanSpace ℝ (Fin (M.width 0)) := !₂[1, 0]
  let μ : MeasureTheory.Measure (EuclideanSpace ℝ (Fin (M.width 0))) :=
    MeasureTheory.Measure.dirac s
  let δW : Matrix (Fin (M.width (0 : Fin 2).succ))
      (Fin (M.width (0 : Fin 2).castSucc)) ℝ :=
    zeroEntry (θ 0).1 0 0 - (θ 0).1
  have hW_norm : ‖W‖ = 1 / 2 := by
    rw [show W = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from rfl,
      norm_smul, Real.norm_eq_abs, norm_one]
    norm_num
  have hs_norm : ‖s‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [s, Real.norm_eq_abs, sq_abs]
    rw [Fin.sum_univ_two]
    norm_num
  have hs_mem : s ∈ X := by
    change s ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    rw [Metric.mem_closedBall, dist_zero_right, hs_norm]
    norm_num
  have hbdd : BddAbove (norm '' X) := by
    refine ⟨2, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 at hx
    simpa [dist_zero_right] using Metric.mem_closedBall.mp hx
  have hf_cont : Continuous (Function.uncurry f) := by
    change Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      (1 / 2 : ℝ) • p.1 + (1 / 4 : ℝ) • p.2)
    fun_prop
  have hf_inv : ∀ x ∈ X, ∀ a ∈ U, f x a ∈ X := by
    intro x hx a ha
    change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 at hx
    change a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4 at ha
    rw [Metric.mem_closedBall, dist_zero_right] at hx ha
    change f x a ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖(1 / 2 : ℝ) • x + (1 / 4 : ℝ) • a‖
        ≤ ‖(1 / 2 : ℝ) • x‖ + ‖(1 / 4 : ℝ) • a‖ := norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖x‖ + (1 / 4 : ℝ) * ‖a‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
          norm_num
      _ ≤ (1 / 2 : ℝ) * 2 + (1 / 4 : ℝ) * 4 := by linarith
      _ = 2 := by norm_num
  have hπ_zero : neuralPolicy M θ 0 = 0 := by
    rw [neuralPolicy_apply, M.eval_def]
    change M.evalPrefix θ 0 (Fin.succ 1) = 0
    rw [M.evalPrefix_succ]
    change EuclideanSpace.compMap (M.activation 1)
      (WithLp.toLp 2 (Matrix.mulVec (θ 1).1 (M.evalPrefix θ 0 (Fin.succ 0))) + (θ 1).2) = 0
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero]
    ext i
    simp [M, θ, Real.relu_def]
  have hπ_mem : ∀ x ∈ X, neuralPolicy M θ x ∈ U := by
    intro x hx
    change x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 at hx
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    change neuralPolicy M θ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 4
    rw [Metric.mem_closedBall, dist_zero_right]
    have hlip := lipschitzWith_neuralPolicy M θ (relu_isReLUType (fun _ ↦ 2)).2
    have hdist := hlip.dist_le_mul x 0
    rw [hπ_zero, dist_zero_right, dist_zero_right] at hdist
    have hprod : ((∏ ℓ : Fin 2, ‖(θ ℓ).1‖₊ : ℝ≥0) : ℝ) = 1 / 4 := by
      rw [Fin.prod_univ_two]
      push_cast
      change ‖W‖ * ‖W‖ = 1 / 4
      rw [hW_norm]
      norm_num
    rw [hprod] at hdist
    linarith
  have hμ_prob : MeasureTheory.IsProbabilityMeasure μ := inferInstance
  have hμ_ae : ∀ᵐ x₀ ∂μ, x₀ ∈ X := by
    change ∀ᵐ x₀ ∂MeasureTheory.Measure.dirac s, x₀ ∈ X
    rw [MeasureTheory.ae_dirac_eq]
    exact hs_mem
  have hprun : IsEntryZeroingPruning ((θ 0).1 + δW) (θ 0).1 := by
    have hadd : (θ 0).1 + δW = zeroEntry (θ 0).1 0 0 := add_sub_cancel (θ 0).1 _
    rw [hadd]
    exact zeroEntry_isEntryZeroingPruning (θ 0).1 0 0
  have hδW00 : δW 0 0 = -(1 / 2 : ℝ) := by
    change (zeroEntry (θ 0).1 0 0 - (θ 0).1) 0 0 = -(1 / 2 : ℝ)
    simp [θ, W]
  have hδW_ne : δW ≠ 0 := by
    intro h
    have h00 : δW 0 0 = 0 := congrFun (congrFun h 0) 0
    linarith
  have hδW_norm : 0 < ‖δW‖ := by
    have hle := Matrix.norm_apply_le_l2_opNorm δW 0 0
    rw [hδW00, Real.norm_eq_abs] at hle
    norm_num at hle
    linarith
  have hsens_pos : 0 < layerSensitivity M θ 0 s := by
    rw [layerSensitivity_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hfilt : (Finset.univ : Finset (Fin 2)).filter (· < (0 : Fin 2)) = ∅ := by decide
    rw [herase, hfilt, Finset.prod_singleton, Finset.sum_empty, add_zero]
    change 0 < ‖s‖ * ‖W‖
    rw [hs_norm, hW_norm]
    norm_num
  have hunif_pos : 0 < uniformLayerSensitivity M θ 0 X :=
    lt_of_lt_of_le hsens_pos (layerSensitivity_le_uniform M θ 0 hs_mem hbdd)
  exact ⟨M, θ, f, X, U, r, 1 / 2, μ, s, δW, rfl, relu_isReLUType (fun _ ↦ 2), hf_cont, rfl, rfl,
    ⟨s, hs_mem⟩, hbdd, hf_inv, hπ_mem, rfl, by norm_num, by norm_num, hμ_prob, hμ_ae,
    continuous_const, fun _ _ ↦ by norm_num [r], hprun, hδW_ne, hδW_norm, hs_mem, hsens_pos,
    hunif_pos⟩

end NonvacuityWitness

end Papers.arxiv_2507_02953
