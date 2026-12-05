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

public import Papers.arxiv_2507_02953.ControlRobustness

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Counterexamples for Closed-Form Robustness Bounds under Neural Policy Pruning

Formalizes explicit counterexamples on genuine Euclidean multilayer perceptrons and real
activations for three claims in Maksym Shamrai, *Closed-Form Robustness Bounds for Second-Order
Pruning of Neural Controller Policies* (`arXiv:2507.02953v1`), proved under standard Lean axioms:

1. **Max-ELU non-Lipschitzness, non-expansiveness, and robustness violation**: the max-formula
   variant `x ↦ max x (α * (exp x - 1))` fails global `1`-Lipschitz continuity
   (`maxElu_not_lipschitzWith_one`), scalar pointwise non-expansiveness `|φ(x)| ≤ |x|`
   (`exists_maxElu_not_nonexpansive`), vector componentwise non-expansiveness
   (`exists_compMap_maxElu_not_nonexpansive`), and the single-layer spectral-norm perturbation
   bound (`exists_maxElu_singleLayer_robustness_violation`) for every `α > 0`.
2. **GELU `1`-Lipschitzness and single-layer robustness bound failure**: `Real.gelu` has
   derivative strictly exceeding `1` at `x = 1` (`gelu_deriv_at_one_gt_one`,
   `not_abs_deriv_gelu_le_one`), fails global `1`-Lipschitz continuity
   (`gelu_not_lipschitzWith_one`), and violates both the pointwise and uniform single-layer
   spectral-norm robustness bounds on a depth-`1` GELU network
   (`exists_gelu_singleLayer_robustness_violation`, `exists_gelu_uniform_robustness_violation`).
3. **Multi-layer pruning bound with unpruned sensitivities**: simultaneous multi-layer weight
   perturbations (`exists_unpruned_multiLayer_bound_counterexample`) and literal entry-zeroing
   weight pruning (`exists_entryZeroing_multiLayer_bound_counterexample`,
   `exists_entryZeroing_uniform_multiLayer_bound_counterexample`) can cause the network output
   change to strictly exceed the unpruned-norm sensitivity sum.

## Source correspondence

`main.tex` (`arXiv:2507.02953v1`, `sec:results`):
* ELU max-formula expression: `maxElu`, `maxElu_def`, `maxElu_zero`,
  `maxElu_not_lipschitzWith_one`, `exists_maxElu_not_nonexpansive`,
  `exists_compMap_maxElu_not_nonexpansive`,
  `exists_maxElu_singleLayer_robustness_violation`.
* GELU `1`-Lipschitzness and `thm:robust`: `gelu_deriv_at_one_gt_one`,
  `not_abs_deriv_gelu_le_one`, `gelu_not_lipschitzWith_one`,
  `exists_gelu_singleLayer_robustness_violation`, `exists_gelu_uniform_robustness_violation`.
* Corollary `cor:multi` (`eq:Ck`, `eq:multi-bound`):
  `exists_unpruned_multiLayer_bound_counterexample`,
  `exists_entryZeroing_multiLayer_bound_counterexample`,
  `exists_entryZeroing_uniform_multiLayer_bound_counterexample`.

## Formalization notes

See `Papers/arxiv_2507_02953/README.md` (`## Formalization Notes` and `## Refuted Key Results`)
for detailed mathematical analysis and repaired formulations.
-/

public section

namespace Papers.arxiv_2507_02953

open Matrix NeuralNetwork
open scoped NNReal Matrix Matrix.Norms.L2Operator

/-! ### 1. Max-ELU Activation Counterexamples -/

/-- The max-formula activation `x ↦ max x (α * (exp x - 1))`. -/
@[expose] noncomputable def maxElu (α x : ℝ) : ℝ := max x (α * (Real.exp x - 1))

/-- Definitional unfolding of `maxElu`. -/
theorem maxElu_def (α x : ℝ) : maxElu α x = max x (α * (Real.exp x - 1)) := rfl

/-- `maxElu` vanishes at `0` for every parameter `α`. -/
@[simp, grind =]
theorem maxElu_zero (α : ℝ) : maxElu α 0 = 0 := by
  simp [maxElu_def]

/-- For every `α > 0`, `maxElu α` fails to be globally `1`-Lipschitz on `ℝ`. -/
theorem maxElu_not_lipschitzWith_one {α : ℝ} (hα : 0 < α) :
    ¬ LipschitzWith 1 (maxElu α) :=
  Real.not_lipschitzWith_one_max_exp hα

/-- For every `α > 0`, `maxElu α` fails the pointwise non-expansiveness property
`|φ(x)| ≤ |x|`, witnessed at `x = max 1 (2 / α)`. -/
theorem exists_maxElu_not_nonexpansive {α : ℝ} (hα : 0 < α) :
    ∃ x : ℝ, |x| < |maxElu α x| := by
  set x : ℝ := max 1 (2 / α)
  refine ⟨x, ?_⟩
  have hx1 : 1 ≤ x := le_max_left 1 (2 / α)
  have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hxα : 2 ≤ α * x := (div_le_iff₀' hα).mp (le_max_right 1 (2 / α))
  have hsum : ∑ k ∈ Finset.range 3, x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg hxpos.le 3
  have hpoly : 1 + x + x ^ 2 / 2 ≤ Real.exp x := by
    simpa [Finset.sum_range_succ, Nat.factorial] using hsum
  have hexp_sub : x ^ 2 / 2 < Real.exp x - 1 := by linarith
  have hquad : x ≤ α * (x ^ 2 / 2) := by
    have hmul : 2 * (x / 2) ≤ (α * x) * (x / 2) :=
      mul_le_mul_of_nonneg_right hxα (by positivity)
    linarith
  have hgt : x < α * (Real.exp x - 1) := by
    have hmul : α * (x ^ 2 / 2) < α * (Real.exp x - 1) :=
      mul_lt_mul_of_pos_left hexp_sub hα
    linarith
  rw [maxElu_def, max_eq_right hgt.le, abs_of_pos hxpos, abs_of_pos (hxpos.trans hgt)]
  exact hgt

/-- For every `α > 0`, the componentwise application of `maxElu α` fails vector non-expansiveness
`‖EuclideanSpace.compMap (maxElu α) x‖ ≤ ‖x‖` on `EuclideanSpace ℝ (Fin 1)`. -/
theorem exists_compMap_maxElu_not_nonexpansive {α : ℝ} (hα : 0 < α) :
    ∃ x : EuclideanSpace ℝ (Fin 1), ‖x‖ < ‖EuclideanSpace.compMap (maxElu α) x‖ := by
  obtain ⟨x₀, hx₀⟩ := exists_maxElu_not_nonexpansive hα
  refine ⟨!₂[x₀], ?_⟩
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_one, EuclideanSpace.compMap_apply, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs]
  simpa using hx₀

/-- For every `α > 0`, a depth-`1` MLP with `maxElu α` activation satisfies `σ(0) = 0`, yet
violates the single-layer spectral-norm perturbation bound
`‖M.eval θ s - M.eval (perturbLayer M θ 0 δW) s‖ ≤ ‖δW‖ * layerSensitivity M θ 0 s`. -/
theorem exists_maxElu_singleLayer_robustness_violation {α : ℝ} (hα : 0 < α) :
    ∃ (M : EuclideanMLP 1) (θ : M.Params)
      (δW : Matrix (Fin (M.width (0 : Fin 1).succ))
        (Fin (M.width (0 : Fin 1).castSucc)) ℝ)
      (s : EuclideanSpace ℝ (Fin (M.width 0))),
      (∀ ℓ, M.activation ℓ = maxElu α) ∧
      (∀ ℓ, M.activation ℓ 0 = 0) ∧
      ‖δW‖ * layerSensitivity M θ 0 s <
        ‖M.eval θ s - M.eval (perturbLayer M θ 0 δW) s‖ := by
  obtain ⟨x, hx⟩ := exists_maxElu_not_nonexpansive hα
  let M : EuclideanMLP 1 :=
    { width := fun _ ↦ 1
      activation := fun _ ↦ maxElu α }
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![0]]
  let b₀ : EuclideanSpace ℝ (Fin 1) := 0
  let θ : M.Params := fun _ ↦ (W₀, b₀)
  let δW : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![x]]
  let s : EuclideanSpace ℝ (Fin 1) := !₂[1]
  refine ⟨M, θ, δW, s, fun _ ↦ rfl, fun _ ↦ maxElu_zero α, ?_⟩
  have hδW_norm : ‖δW‖ = |x| := by
    simpa [δW] using Matrix.l2_opNorm_finOne δW
  have hs_norm : ‖s‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [s]
  have hsens : layerSensitivity M θ 0 s = 1 := by
    rw [layerSensitivity_def]
    have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    have hfilt : (Finset.univ : Finset (Fin 1)).filter (· < 0) = ∅ := by decide
    rw [herase, hfilt, Finset.prod_empty, Finset.sum_empty, add_zero, mul_one, hs_norm]
  have heval_orig : M.eval θ s = !₂[0] := by
    rw [M.eval_def]
    change M.evalPrefix θ s (Fin.succ 0) = !₂[0]
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero]
    ext i
    fin_cases i
    simp [M, θ, W₀, b₀, maxElu_zero]
  have heval_pert : M.eval (perturbLayer M θ 0 δW) s = !₂[maxElu α x] := by
    rw [M.eval_def]
    change M.evalPrefix (perturbLayer M θ 0 δW) s (Fin.succ 0) = !₂[maxElu α x]
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero, perturbLayer_apply_self]
    ext i
    fin_cases i
    simp [M, θ, W₀, δW, b₀, s]
  have hdiff : ‖M.eval θ s - M.eval (perturbLayer M θ 0 δW) s‖ = |maxElu α x| := by
    rw [heval_orig, heval_pert, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
  rw [hδW_norm, hsens, mul_one, hdiff]
  exact hx

/-! ### 2. GELU `1`-Lipschitzness and Single-Layer Robustness Violation -/

private lemma closedBall_norm_props {n : ℕ} {s : EuclideanSpace ℝ (Fin n)} (hs : s ≠ 0) :
    let X := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ‖s‖
    s ∈ X ∧ (interior X).Nonempty ∧ BddAbove (norm '' X) ∧ sSup (norm '' X) = ‖s‖ := by
  intro X
  have hs_mem : s ∈ X := by
    rw [Metric.mem_closedBall, dist_zero_right]
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have h0_ball : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ‖s‖ :=
    Metric.mem_ball_self hs_pos
  have hball_sub :
      Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ‖s‖ ⊆ interior X :=
    Metric.isOpen_ball.subset_interior_iff.mpr Metric.ball_subset_closedBall
  have hint : (interior X).Nonempty := ⟨0, hball_sub h0_ball⟩
  have hbdd : BddAbove (norm '' X) := by
    refine ⟨‖s‖, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (dist_zero_right x).symm.trans_le (Metric.mem_closedBall.mp hx)
  have hsup : sSup (norm '' X) = ‖s‖ := by
    refine le_antisymm ?_ (le_csSup hbdd ⟨s, hs_mem, rfl⟩)
    refine csSup_le ⟨‖s‖, ⟨s, hs_mem, rfl⟩⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (dist_zero_right x).symm.trans_le (Metric.mem_closedBall.mp hx)
  exact ⟨hs_mem, hint, hbdd, hsup⟩

/-- The derivative of `Real.gelu` at `x = 1` strictly exceeds `1`. -/
theorem gelu_deriv_at_one_gt_one : 1 < deriv Real.gelu 1 :=
  Real.one_lt_deriv_gelu_one

/-- The derivative of `Real.gelu` does not satisfy `|deriv Real.gelu x| ≤ 1` everywhere on `ℝ`. -/
theorem not_abs_deriv_gelu_le_one : ¬ ∀ x : ℝ, |deriv Real.gelu x| ≤ 1 := by
  intro h
  have h1 := h 1
  linarith [gelu_deriv_at_one_gt_one, le_abs_self (deriv Real.gelu 1)]

/-- `Real.gelu` is not globally `1`-Lipschitz on `ℝ`. -/
theorem gelu_not_lipschitzWith_one : ¬ LipschitzWith 1 Real.gelu :=
  Real.not_lipschitzWith_one_gelu

/-- A depth-`1` GELU multilayer perceptron satisfies the zero-anchor condition `σ(0) = 0`, yet
violates the single-layer spectral-norm perturbation bound
`‖M.eval θ s - M.eval (perturbLayer M θ 0 δW) s‖ ≤ ‖δW‖ * layerSensitivity M θ 0 s` at a
nonzero input `s ≠ 0`. -/
theorem exists_gelu_singleLayer_robustness_violation :
    ∃ (M : EuclideanMLP 1) (θ : M.Params)
      (δW : Matrix (Fin (M.width (0 : Fin 1).succ))
        (Fin (M.width (0 : Fin 1).castSucc)) ℝ)
      (s : EuclideanSpace ℝ (Fin (M.width 0))),
      s ≠ 0 ∧
      (∀ ℓ, M.activation ℓ = Real.gelu) ∧
      (∀ ℓ, M.activation ℓ 0 = 0) ∧
      ‖δW‖ * layerSensitivity M θ 0 s <
        ‖M.eval θ s - M.eval (perturbLayer M θ 0 δW) s‖ := by
  have hd : HasDerivAt Real.gelu (deriv Real.gelu 1) 1 :=
    (Real.hasDerivAt_gelu 1).deriv ▸ Real.hasDerivAt_gelu 1
  have hmem : {y : ℝ | 1 < slope Real.gelu 1 y} ∈ nhdsWithin (1 : ℝ) {(1 : ℝ)}ᶜ :=
    hd.tendsto_slope (Ioi_mem_nhds Real.one_lt_deriv_gelu_one)
  obtain ⟨y, hy_mem, hy1⟩ := Filter.nonempty_of_mem (Filter.inter_mem hmem self_mem_nhdsWithin)
  have hslope : 1 < (Real.gelu y - Real.gelu 1) / (y - 1) := by
    simpa [slope_def_field] using hy_mem
  have habs_pos : 0 < |y - 1| := abs_pos.mpr (sub_ne_zero.mpr hy1)
  have h1 : 1 < |Real.gelu y - Real.gelu 1| / |y - 1| := by
    rw [← abs_div]
    exact lt_of_lt_of_le hslope (le_abs_self _)
  have hlt : |y - 1| < |Real.gelu y - Real.gelu 1| := (one_lt_div habs_pos).mp h1
  let M : EuclideanMLP 1 :=
    { width := fun _ ↦ 1
      activation := fun _ ↦ Real.gelu }
  let W₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let b₀ : EuclideanSpace ℝ (Fin 1) := 0
  let θ : M.Params := fun _ ↦ (W₀, b₀)
  let δW : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![y - 1]]
  let s : EuclideanSpace ℝ (Fin 1) := !₂[1]
  have hs_ne : s ≠ 0 := by
    intro h
    have h0 := congrArg (fun v ↦ v 0) h
    norm_num [s] at h0
  refine ⟨M, θ, δW, s, hs_ne, fun _ ↦ rfl, fun _ ↦ Real.gelu_zero, ?_⟩
  have hδW_norm : ‖δW‖ = |y - 1| := by
    simpa [δW] using Matrix.l2_opNorm_finOne δW
  have hs_norm : ‖s‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [s]
  have hsens : layerSensitivity M θ 0 s = 1 := by
    rw [layerSensitivity_def]
    have herase : (Finset.univ : Finset (Fin 1)).erase 0 = ∅ := by decide
    have hfilt : (Finset.univ : Finset (Fin 1)).filter (· < 0) = ∅ := by decide
    rw [herase, hfilt, Finset.prod_empty, Finset.sum_empty, add_zero, mul_one, hs_norm]
  have heval_orig : M.eval θ s = !₂[Real.gelu 1] := by
    rw [M.eval_def]
    change M.evalPrefix θ s (Fin.succ 0) = !₂[Real.gelu 1]
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero]
    ext i
    fin_cases i
    simp [M, θ, W₀, b₀, s]
  have heval_pert : M.eval (perturbLayer M θ 0 δW) s = !₂[Real.gelu y] := by
    rw [M.eval_def]
    change M.evalPrefix (perturbLayer M θ 0 δW) s (Fin.succ 0) = !₂[Real.gelu y]
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero, perturbLayer_apply_self]
    ext i
    fin_cases i
    simp [M, θ, W₀, δW, b₀, s]
  have hdiff : ‖M.eval θ s - M.eval (perturbLayer M θ 0 δW) s‖ = |Real.gelu y - Real.gelu 1| := by
    rw [heval_orig, heval_pert, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs, abs_sub_comm]
  rw [hδW_norm, hsens, mul_one, hdiff]
  exact hlt

/-- A depth-`1` GELU MLP satisfies `σ(0) = 0` on a norm-bounded state space `X` with nonempty
interior, yet violates the uniform control-error bound of `thm:robust` with unadjusted
`uniformLayerSensitivity`. -/
theorem exists_gelu_uniform_robustness_violation :
    ∃ (M : EuclideanMLP 1) (θ : M.Params)
      (δW : Matrix (Fin (M.width (0 : Fin 1).succ))
        (Fin (M.width (0 : Fin 1).castSucc)) ℝ)
      (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))),
      (∀ ℓ, M.activation ℓ = Real.gelu) ∧
      (∀ ℓ, M.activation ℓ 0 = 0) ∧
      (interior X).Nonempty ∧
      BddAbove (norm '' X) ∧
      ¬ SatisfiesControlErrorBound M X θ (perturbLayer M θ 0 δW)
          (‖δW‖ * uniformLayerSensitivity M θ 0 X) := by
  obtain ⟨M, θ, δW, s, hs_ne, hact, hzero, hlt⟩ := exists_gelu_singleLayer_robustness_violation
  obtain ⟨hs_mem, hint, hbdd, hsup⟩ := closedBall_norm_props hs_ne
  refine ⟨M, θ, δW, Metric.closedBall 0 ‖s‖, hact, hzero, hint, hbdd, ?_⟩
  intro hbound
  have hs := hbound s hs_mem
  rw [neuralPolicy_apply, neuralPolicy_apply] at hs
  have hunif :
      uniformLayerSensitivity M θ 0 (Metric.closedBall 0 ‖s‖) = layerSensitivity M θ 0 s := by
    rw [uniformLayerSensitivity_def, layerSensitivity_def, hsup]
  rw [hunif] at hs
  linarith

/-! ### 3. Multi-Layer Pruning Bound Counterexamples -/

/-- Simultaneous perturbation of two layers in a depth-`2` ReLU network where expanding both
weight matrices produces an output change of `3`, strictly exceeding the unpruned-norm sensitivity
sum `2`. -/
theorem exists_unpruned_multiLayer_bound_counterexample :
    ∃ (M : EuclideanMLP 2) (θ : M.Params) (S : Finset (Fin 2))
      (δW : (k : Fin 2) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
      (s : EuclideanSpace ℝ (Fin (M.width 0))),
      IsReLUTypeActivations M ∧
      ∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s <
        ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ := by
  let M : EuclideanMLP 2 :=
    { width := fun _ ↦ 1
      activation := fun _ ↦ Real.relu }
  let W1 : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let b1 : EuclideanSpace ℝ (Fin 1) := !₂[0]
  let θ : M.Params := fun _ ↦ (W1, b1)
  let δW : (k : Fin 2) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ :=
    fun _ ↦ W1
  let s : EuclideanSpace ℝ (Fin 1) := !₂[1]
  refine ⟨M, θ, Finset.univ, δW, s, relu_isReLUType (fun _ ↦ 1), ?_⟩
  have hW1_norm : ‖W1‖ = 1 := by
    simpa [W1] using Matrix.l2_opNorm_finOne W1
  have hb1_norm : ‖b1‖ = 0 := by
    simp [b1]
  have hs_norm : ‖s‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [s]
  have hsens0 : layerSensitivity M θ 0 s = 1 := by
    rw [layerSensitivity_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hfilt : (Finset.univ : Finset (Fin 2)).filter (· < 0) = ∅ := by decide
    rw [herase, hfilt, Finset.prod_singleton, Finset.sum_empty, add_zero]
    simp [θ, hs_norm, hW1_norm]
  have hsens1 : layerSensitivity M θ 1 s = 1 := by
    rw [layerSensitivity_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hfilt : (Finset.univ : Finset (Fin 2)).filter (· < 1) = {0} := by decide
    rw [herase, hfilt, Finset.prod_singleton, Finset.sum_singleton]
    simp [θ, hs_norm, hW1_norm, hb1_norm]
  have hsum_val : ∑ k ∈ (Finset.univ : Finset (Fin 2)),
      ‖δW k‖ * layerSensitivity M θ k s = 2 := by
    rw [Fin.sum_univ_two, hsens0, hsens1]
    simp [δW, hW1_norm]
    norm_num
  have heval_orig : M.eval θ s = !₂[1] := by
    rw [M.eval_def]
    change M.evalPrefix θ s (Fin.succ 1) = !₂[1]
    rw [M.evalPrefix_succ]
    change EuclideanSpace.compMap (M.activation 1)
      (WithLp.toLp 2 ((θ 1).1 *ᵥ M.evalPrefix θ s (Fin.succ 0)) + (θ 1).2) = !₂[1]
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero]
    ext i
    fin_cases i
    simp only [M, θ, W1, b1, s, Real.relu_def, EuclideanSpace.compMap_apply, PiLp.add_apply,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero]
    norm_num
  have heval_pert : M.eval (perturbLayers M θ Finset.univ δW) s = !₂[4] := by
    rw [M.eval_def]
    change M.evalPrefix (perturbLayers M θ Finset.univ δW) s (Fin.succ 1) = !₂[4]
    rw [M.evalPrefix_succ]
    change EuclideanSpace.compMap (M.activation 1)
      (WithLp.toLp 2 (((perturbLayers M θ Finset.univ δW 1).1) *ᵥ
        M.evalPrefix (perturbLayers M θ Finset.univ δW) s (Fin.succ 0)) +
        (perturbLayers M θ Finset.univ δW 1).2) = !₂[4]
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero]
    ext i
    fin_cases i
    simp only [M, θ, W1, δW, b1, s, Real.relu_def, perturbLayers_apply_mem, Finset.mem_univ,
      EuclideanSpace.compMap_apply, PiLp.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero]
    norm_num
  have hdiff_norm : ‖M.eval θ s - M.eval (perturbLayers M θ Finset.univ δW) s‖ = 3 := by
    rw [heval_orig, heval_pert, EuclideanSpace.norm_eq]
    simp [Real.sqrt_sq_eq_abs]
    norm_num
  linarith

/-- Even under literal entry-zeroing weight pruning (`(θ ℓ).1 i j + δW ℓ i j = (θ ℓ).1 i j` or
`0`), simultaneously pruning two layers of a depth-`2` ReLU network with `4 × 4` weight matrices
`J₄ - 2 I₄` at a nonzero input `s ≠ 0` yields an output perturbation of `10`, strictly exceeding
the unpruned sensitivity sum `8`. -/
theorem exists_entryZeroing_multiLayer_bound_counterexample :
    ∃ (M : EuclideanMLP 2) (θ : M.Params) (S : Finset (Fin 2))
      (δW : (k : Fin 2) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
      (s : EuclideanSpace ℝ (Fin (M.width 0))),
      s ≠ 0 ∧
      IsReLUTypeActivations M ∧
      (∀ ℓ, IsEntryZeroingPruning ((θ ℓ).1 + δW ℓ) (θ ℓ).1) ∧
      ∑ k ∈ S, ‖δW k‖ * layerSensitivity M θ k s <
        ‖M.eval θ s - M.eval (perturbLayers M θ S δW) s‖ := by
  let M : EuclideanMLP 2 :=
    { width := fun _ ↦ 4
      activation := fun _ ↦ Real.relu }
  let W₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (fun i j ↦ if i = j then (-1 : ℝ) else 1)
  let b₀ : EuclideanSpace ℝ (Fin 4) := 0
  let θ : M.Params := fun _ ↦ (W₀, b₀)
  let δW : (k : Fin 2) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ :=
    fun _ ↦ (1 : Matrix (Fin 4) (Fin 4) ℝ)
  let s : EuclideanSpace ℝ (Fin 4) := !₂[1, 1, 1, 1]
  have hs_ne : s ≠ 0 := by
    intro h
    have h0 := congrArg (fun v ↦ v 0) h
    norm_num [s] at h0
  refine ⟨M, θ, Finset.univ, δW, s, hs_ne, relu_isReLUType (fun _ ↦ 4), ?_, ?_⟩
  · intro ℓ i j
    by_cases hij : i = j
    · right
      simp [θ, W₀, δW, hij]
    · left
      simp [θ, δW, hij]
  have hs_sq : ‖s‖ ^ 2 = 4 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
    simp [s]
    norm_num
  have hs_norm : ‖s‖ = 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg s) (by norm_num), hs_sq]
    norm_num
  have hW₀_norm : ‖W₀‖ = 2 := by
    refine le_antisymm ?_ ?_
    · refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
      change ‖(EuclideanSpace.equiv (Fin 4) ℝ).symm (W₀ *ᵥ x)‖ ≤ 2 * ‖x‖
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
      have hcoord : ∀ i : Fin 4,
          ((EuclideanSpace.equiv (Fin 4) ℝ).symm (W₀ *ᵥ x)) i = (W₀ *ᵥ x) i :=
        fun _ ↦ rfl
      simp only [hcoord, Fin.sum_univ_four, Matrix.mulVec, dotProduct, W₀, Matrix.of_apply,
        Real.norm_eq_abs, sq_abs]
      norm_num
      linarith [le_of_eq (by ring :
        (-x 0 + x 1 + x 2 + x 3) ^ 2 + (x 0 - x 1 + x 2 + x 3) ^ 2 +
          (x 0 + x 1 - x 2 + x 3) ^ 2 + (x 0 + x 1 + x 2 - x 3) ^ 2 =
        2 ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2))]
    · have hop := W₀.l2_opNorm_mulVec s
      change ‖WithLp.toLp 2 (W₀ *ᵥ s)‖ ≤ ‖W₀‖ * ‖s‖ at hop
      have hWs : WithLp.toLp 2 (W₀ *ᵥ s) = !₂[2, 2, 2, 2] := by
        ext i
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, W₀, Matrix.of_apply]
        fin_cases i <;> simp [s, Fin.ext_iff] <;> norm_num
      have hWs_sq : ‖(!₂[2, 2, 2, 2] : EuclideanSpace ℝ (Fin 4))‖ ^ 2 = 16 := by
        rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
        simp
        norm_num
      have hWs_norm : ‖WithLp.toLp 2 (W₀ *ᵥ s)‖ = 4 := by
        rw [hWs, ← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hWs_sq]
        norm_num
      rw [hWs_norm, hs_norm] at hop
      linarith
  have hI_norm : ‖(1 : Matrix (Fin 4) (Fin 4) ℝ)‖ = 1 := norm_one
  have hsens0 : layerSensitivity M θ 0 s = 4 := by
    rw [layerSensitivity_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    have hfilt : (Finset.univ : Finset (Fin 2)).filter (· < 0) = ∅ := by decide
    rw [herase, hfilt, Finset.prod_singleton, Finset.sum_empty, add_zero]
    simp [θ, hs_norm, hW₀_norm]
    norm_num
  have hsens1 : layerSensitivity M θ 1 s = 4 := by
    rw [layerSensitivity_def]
    have herase : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    have hfilt : (Finset.univ : Finset (Fin 2)).filter (· < 1) = {0} := by decide
    rw [herase, hfilt, Finset.prod_singleton, Finset.sum_singleton]
    simp [θ, hs_norm, hW₀_norm, b₀]
    norm_num
  have hsum_val :
      ∑ k ∈ (Finset.univ : Finset (Fin 2)), ‖δW k‖ * layerSensitivity M θ k s = 8 := by
    rw [Fin.sum_univ_two, hsens0, hsens1]
    simp [δW, hI_norm]
    norm_num
  have hpre0 : M.evalPrefix θ s (Fin.succ 0) = !₂[2, 2, 2, 2] := by
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero]
    ext i
    simp only [M, θ, W₀, b₀, Real.relu_def, EuclideanSpace.compMap_apply, add_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply]
    fin_cases i <;> simp [s, Fin.ext_iff] <;> norm_num
  have heval_orig : M.eval θ s = !₂[4, 4, 4, 4] := by
    rw [M.eval_def]
    change M.evalPrefix θ s (Fin.succ 1) = !₂[4, 4, 4, 4]
    rw [M.evalPrefix_succ]
    change EuclideanSpace.compMap (M.activation 1)
      (WithLp.toLp 2 ((θ 1).1 *ᵥ M.evalPrefix θ s (Fin.succ 0)) + (θ 1).2) = !₂[4, 4, 4, 4]
    rw [hpre0]
    ext i
    simp only [M, θ, W₀, b₀, Real.relu_def, EuclideanSpace.compMap_apply, add_zero,
      Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.of_apply]
    fin_cases i <;> simp [Fin.ext_iff] <;> norm_num
  let θ' := perturbLayers M θ Finset.univ δW
  have hpre0' : M.evalPrefix θ' s (Fin.succ 0) = !₂[3, 3, 3, 3] := by
    rw [M.evalPrefix_succ]
    simp only [Fin.castSucc_zero, M.evalPrefix_zero]
    ext i
    simp only [θ', M, θ, W₀, δW, b₀, Real.relu_def, EuclideanSpace.compMap_apply, add_zero,
      perturbLayers_apply_mem, Finset.mem_univ, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> simp [s, Fin.ext_iff] <;> norm_num
  have heval_pert : M.eval θ' s = !₂[9, 9, 9, 9] := by
    rw [M.eval_def]
    change M.evalPrefix θ' s (Fin.succ 1) = !₂[9, 9, 9, 9]
    rw [M.evalPrefix_succ]
    change EuclideanSpace.compMap (M.activation 1)
      (WithLp.toLp 2 ((θ' 1).1 *ᵥ M.evalPrefix θ' s (Fin.succ 0)) + (θ' 1).2) = !₂[9, 9, 9, 9]
    rw [hpre0']
    ext i
    simp only [θ', M, θ, W₀, δW, b₀, Real.relu_def, EuclideanSpace.compMap_apply, add_zero,
      perturbLayers_apply_mem, Finset.mem_univ, Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      Matrix.add_apply, Matrix.of_apply, Matrix.one_apply]
    fin_cases i <;> simp [Fin.ext_iff] <;> norm_num
  have hdiff_norm : ‖M.eval θ s - M.eval θ' s‖ = 10 := by
    rw [heval_orig, heval_pert]
    have hsq :
        ‖(!₂[4, 4, 4, 4] : EuclideanSpace ℝ (Fin 4)) - !₂[9, 9, 9, 9]‖ ^ 2 = 100 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_four]
      simp
      norm_num
    rw [← sq_eq_sq₀ (norm_nonneg _) (by norm_num), hsq]
    norm_num
  change ∑ k ∈ (Finset.univ : Finset (Fin 2)), ‖δW k‖ * layerSensitivity M θ k s <
    ‖M.eval θ s - M.eval θ' s‖
  rw [hsum_val, hdiff_norm]
  norm_num

/-- Under all standing hypotheses of `cor:multi` (ReLU activations, literal OBD entry-zeroing
pruning, norm-bounded state space `X` with nonempty interior), the uniform multi-layer
control-error bound with unpruned `uniformLayerSensitivity` fails. -/
theorem exists_entryZeroing_uniform_multiLayer_bound_counterexample :
    ∃ (M : EuclideanMLP 2) (θ : M.Params) (S : Finset (Fin 2))
      (δW : (k : Fin 2) → Matrix (Fin (M.width k.succ)) (Fin (M.width k.castSucc)) ℝ)
      (X : Set (EuclideanSpace ℝ (Fin (M.width 0)))),
      IsReLUTypeActivations M ∧
      (∀ ℓ, IsEntryZeroingPruning ((θ ℓ).1 + δW ℓ) (θ ℓ).1) ∧
      (interior X).Nonempty ∧
      BddAbove (norm '' X) ∧
      ¬ SatisfiesControlErrorBound M X θ (perturbLayers M θ S δW)
          (∑ k ∈ S, ‖δW k‖ * uniformLayerSensitivity M θ k X) := by
  obtain ⟨M, θ, S, δW, s, hs_ne, hact, hzero, hlt⟩ :=
    exists_entryZeroing_multiLayer_bound_counterexample
  obtain ⟨hs_mem, hint, hbdd, hsup⟩ := closedBall_norm_props hs_ne
  refine ⟨M, θ, S, δW, Metric.closedBall 0 ‖s‖, hact, hzero, hint, hbdd, ?_⟩
  intro hbound
  have hs := hbound s hs_mem
  rw [neuralPolicy_apply, neuralPolicy_apply] at hs
  have hunif :
      ∀ k : Fin 2,
        uniformLayerSensitivity M θ k (Metric.closedBall 0 ‖s‖) = layerSensitivity M θ k s :=
    fun k ↦ by
      rw [uniformLayerSensitivity_def, layerSensitivity_def, hsup]
  simp_rw [hunif] at hs
  linarith

end Papers.arxiv_2507_02953
