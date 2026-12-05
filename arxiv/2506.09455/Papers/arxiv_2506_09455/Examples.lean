module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yizhak Yisrael Elboher, Omri Isac, Guy
   Katz, Tobias Ladner, Haoze Wu, "Abstraction-Based Proof Production in Formal Verification of
   Neural Networks", arXiv:2506.09455, https://arxiv.org/abs/2506.09455. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09455.MarabouEncoding
public import Papers.arxiv_2506_09455.ProofRules

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Running Example, End-to-End Abstract Proofs, and Non-Vacuity Witnesses

This module formalizes a complete, concrete realization of the running example from Sections 2.2,
4, 5.1, and 5.2 (`main.tex:277, 491, 526–539, 641–679`) of Yizhak Yisrael Elboher, Omri Isac,
Guy Katz, Tobias Ladner, and Haoze Wu, *Abstraction-Based Proof Production in Formal Verification
of Neural Networks* (`arXiv:2506.09455`), and provides intended-domain joint non-vacuity witnesses
for all main theorems, Marabou encodings, CORA proof rules, and Algorithm 1.

## Main definitions

* `Papers.arxiv_2506_09455.exampleDNN`: 2-layer ReLU DNN (`4 → 5 → 1`) with output weights
  `(1, 1, -5, -5, 1)` matching the exact hidden bounds `[0, 0]`, `[0, 0]`, `[0.09, 0.11]`,
  `[0.18, 0.22]`, `[1.4, 2.0]` on `exampleInputBox = [0.9, 1.1]³ × [1, 1]`.
* `Papers.arxiv_2506_09455.exampleMerged`: CORA abstraction merging bucket `{0, 1, 2}` (1-based
  `{1, 2, 3}`), yielding output bias error interval `[-0.55, -0.45]`.
* `Papers.arxiv_2506_09455.exampleRefined`: refined CORA abstraction merging `{0, 1}` (3 hidden
  neurons), sufficient to certify `unsat` via `abs-proof`.

## Main results

* `Papers.arxiv_2506_09455.exampleDNN_ibpHiddenBox_eq`: verifies the exact 5 hidden-layer IBP
  bounds from `main.tex:491`.
* `Papers.arxiv_2506_09455.exampleMerged_errBox_eq`: verifies `Î₂ = [-0.55, -0.45]`
  (`main.tex:491, 641`).
* `Papers.arxiv_2506_09455.exampleMerged_output_range`: verifies the exact output range
  `[-0.05, 0.45]` of `exampleMerged` on `exampleInputBox` (`main.tex:491`), contrasted with
  `exampleMerged_uncorrelated_ibp_eq` (`[-0.25, 0.65]`).
* `Papers.arxiv_2506_09455.exampleMerged_spurious_counterexample`: exhibits the spurious
  counterexample `(0.9, 1, 1, 1)` for `exampleMerged` while `exampleDNN_unsat` holds.
* `Papers.arxiv_2506_09455.exampleRefined_end_to_end_proof`, `exampleRefined_marabou_encodings`,
  and `example_alg1_cegar_run`: end-to-end `CoraProof`, Marabou encodings, and a 2-step CEGAR run
  of Algorithm 1 witnessing joint non-vacuity of the entire framework.
-/

public section

namespace Papers.arxiv_2506_09455

open Matrix

/-! ### Running example network (`4 → 5 → 1`, `main.tex:277, 491, 641–679`) -/

/-- Helper: `orderEmbOfFin` on a 2-element finset `{a, b}` (`a < b`) returns `a` then `b`. -/
private theorem ex_orderEmbOfFin_pair {n : ℕ} {S : Finset (Fin n)} {a b : Fin n}
    (hS : S = {a, b}) (hab : a < b) (h0 : 0 < S.card) (h1 : 1 < S.card) :
    S.orderEmbOfFin rfl ⟨0, h0⟩ = a ∧ S.orderEmbOfFin rfl ⟨1, h1⟩ = b := by
  have hm0 : S.orderEmbOfFin rfl ⟨0, h0⟩ ∈ ({a, b} : Finset (Fin n)) :=
    hS ▸ S.orderEmbOfFin_mem rfl ⟨0, h0⟩
  have hm1 : S.orderEmbOfFin rfl ⟨1, h1⟩ ∈ ({a, b} : Finset (Fin n)) :=
    hS ▸ S.orderEmbOfFin_mem rfl ⟨1, h1⟩
  have hlt : S.orderEmbOfFin rfl ⟨0, h0⟩ < S.orderEmbOfFin rfl ⟨1, h1⟩ :=
    (S.orderEmbOfFin rfl).strictMono (by change (0 : ℕ) < 1; omega)
  rw [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1
  rcases hm0 with h0a | h0b <;> rcases hm1 with h1a | h1b
  · rw [h0a, h1a] at hlt; exact absurd hlt (lt_irrefl a)
  · exact ⟨h0a, h1b⟩
  · rw [h0b, h1a] at hlt; exact absurd (lt_trans hab hlt) (lt_irrefl a)
  · rw [h0b, h1b] at hlt; exact absurd hlt (lt_irrefl b)

/-- Helper: `orderEmbOfFin` on a 3-element finset `{a, b, c}` (`a < b < c`) returns
`a`, `b`, `c`. -/
private theorem ex_orderEmbOfFin_triple {n : ℕ} {S : Finset (Fin n)} {a b c : Fin n}
    (hS : S = {a, b, c}) (hab : a < b) (hbc : b < c)
    (h0 : 0 < S.card) (h1 : 1 < S.card) (h2 : 2 < S.card) :
    S.orderEmbOfFin rfl ⟨0, h0⟩ = a ∧ S.orderEmbOfFin rfl ⟨1, h1⟩ = b ∧
      S.orderEmbOfFin rfl ⟨2, h2⟩ = c := by
  have hm0 : S.orderEmbOfFin rfl ⟨0, h0⟩ ∈ ({a, b, c} : Finset (Fin n)) :=
    hS ▸ S.orderEmbOfFin_mem rfl ⟨0, h0⟩
  have hm1 : S.orderEmbOfFin rfl ⟨1, h1⟩ ∈ ({a, b, c} : Finset (Fin n)) :=
    hS ▸ S.orderEmbOfFin_mem rfl ⟨1, h1⟩
  have hm2 : S.orderEmbOfFin rfl ⟨2, h2⟩ ∈ ({a, b, c} : Finset (Fin n)) :=
    hS ▸ S.orderEmbOfFin_mem rfl ⟨2, h2⟩
  have hlt01 : S.orderEmbOfFin rfl ⟨0, h0⟩ < S.orderEmbOfFin rfl ⟨1, h1⟩ :=
    (S.orderEmbOfFin rfl).strictMono (by change (0 : ℕ) < 1; omega)
  have hlt12 : S.orderEmbOfFin rfl ⟨1, h1⟩ < S.orderEmbOfFin rfl ⟨2, h2⟩ :=
    (S.orderEmbOfFin rfl).strictMono (by change (1 : ℕ) < 2; omega)
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
  rcases hm0 with h0' | h0' | h0' <;> rcases hm1 with h1' | h1' | h1' <;>
    rcases hm2 with h2' | h2' | h2' <;>
    (rw [h0', h1'] at hlt01; rw [h1', h2'] at hlt12)
  all_goals
    first
    | exact ⟨h0', h1', h2'⟩
    | omega

/-- First (hidden) layer `4 → 5` of the running example with ReLU activation. -/
noncomputable def exampleLayer1 : Layer 4 5 where
  weight := Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => -1
    | 1, 1 => -1
    | 2, 0 => 1 / 10
    | 3, 0 => 1 / 5
    | 4, 0 => 3
    | 4, 3 => -(13 / 10)
    | _, _ => 0
  bias := 0
  act := relu

/-- Second (output) layer `5 → 1` of the running example with weights `(1, 1, -5, -5, 1)` and
zero bias (`main.tex:491, 526`). -/
noncomputable def exampleLayer2 : Layer 5 1 where
  weight := Matrix.of fun _ j ↦
    match j.val with
    | 0 => 1
    | 1 => 1
    | 2 => -5
    | 3 => -5
    | _ => 1
  bias := 0
  act := id

/-- The 2-layer running-example DNN `f : ℝ⁴ → ℝ¹` (`4 → 5 → 1`). Exposed so dependent widths
`exampleDNN.width k` reduce definitionally in example theorem statements. -/
@[expose]
noncomputable def exampleDNN : DNN 2 4 1 :=
  .cons exampleLayer1 (.cons exampleLayer2 .nil)

/-- Monotonicity of activations in `exampleDNN` (`relu` on layer 1, `id` on layer 2). -/
theorem exampleDNN_allMonotone : exampleDNN.AllMonotone :=
  ⟨relu_monotone, monotone_id, trivial⟩

/-- Input hyperrectangle `𝒫₁ = [0.9, 1.1]³ × [1, 1]` (`main.tex:277`). -/
noncomputable def exampleInputBox : Box 4 where
  lower i := if i.val = 3 then 1 else 9 / 10
  upper i := if i.val = 3 then 1 else 11 / 10
  lower_le i := by fin_cases i <;> norm_num

/-- Undesired output property `𝒬₁ = ℝ_{≤ 0}` (`main.tex:277`). -/
def exampleOutputProp : Set (Fin 1 → ℝ) := {y | y 0 ≤ 0}

/-- Merge bucket `ℬ = {1, 2, 3}` (0-indexed `{0, 1, 2}`) from `main.tex:491, 662`. -/
def exampleBucket : Finset (Fin 5) := {0, 1, 2}

/-- Refined merge bucket `ℬ' = {1, 2}` (0-indexed `{0, 1}`) un-merging the third neuron. -/
def exampleRefinedBucket : Finset (Fin 5) := {0, 1}

/-- Computed IBP box for hidden layer 1 of `exampleDNN` on `exampleInputBox`. -/
noncomputable def exampleHiddenIBP : Box 5 :=
  exampleDNN.toBoxAbstract.ibpHiddenBox
    (exampleDNN.allMonotone_toBoxAbstract exampleDNN_allMonotone) exampleInputBox 1

/-- Exact values of the 5 hidden-layer IBP bounds (`main.tex:491`):
`[0, 0]`, `[0, 0]`, `[0.09, 0.11]`, `[0.18, 0.22]`, `[1.4, 2.0]`. -/
theorem exampleDNN_ibpHiddenBox_eq :
    (exampleHiddenIBP.lower 0 = 0 ∧ exampleHiddenIBP.upper 0 = 0) ∧
    (exampleHiddenIBP.lower 1 = 0 ∧ exampleHiddenIBP.upper 1 = 0) ∧
    (exampleHiddenIBP.lower 2 = 9 / 100 ∧ exampleHiddenIBP.upper 2 = 11 / 100) ∧
    (exampleHiddenIBP.lower 3 = 18 / 100 ∧ exampleHiddenIBP.upper 3 = 22 / 100) ∧
    (exampleHiddenIBP.lower 4 = 14 / 10 ∧ exampleHiddenIBP.upper 4 = 2) := by
  have hact12 : (BoxAbstractDNN.cons exampleLayer1.toBoxAbstract
      (.cons exampleLayer2.toBoxAbstract .nil)).AllMonotone :=
    exampleDNN.allMonotone_toBoxAbstract exampleDNN_allMonotone
  have hbox : exampleHiddenIBP =
      exampleLayer1.toBoxAbstract.ibpStep hact12.1 exampleInputBox := by
    change (BoxAbstractDNN.cons exampleLayer1.toBoxAbstract
      (.cons exampleLayer2.toBoxAbstract .nil)).ibpHiddenBox hact12 exampleInputBox (Fin.succ 0) = _
    rw [BoxAbstractDNN.ibpHiddenBox_cons_succ, BoxAbstractDNN.ibpHiddenBox_cons_zero]
  rw [hbox]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp [BoxAbstractLayer.ibpStep_lower, BoxAbstractLayer.ibpStep_upper, exampleLayer1,
      exampleInputBox, Box.ibpAffine_lower, Box.ibpAffine_upper, Box.ibpMul_lower,
      Box.ibpMul_upper, applyAct_apply, relu_eq, Fin.sum_univ_four] <;>
    norm_num

/-- Abstract network obtained by merging bucket `{0, 1, 2}` in `exampleDNN` (`main.tex:491`).
Exposed so dependent layer widths reduce definitionally in example theorems. -/
@[expose]
noncomputable def exampleMerged : BoxAbstractDNN 2 4 1 :=
  exampleDNN.toBoxAbstract.mergeAtIBP 0 exampleBucket exampleHiddenIBP

/-- Refined abstract network obtained by merging only dead-ReLU bucket `{0, 1}` (3 hidden
neurons). Exposed so dependent layer widths reduce definitionally in example theorems. -/
@[expose]
noncomputable def exampleRefined : BoxAbstractDNN 2 4 1 :=
  exampleDNN.toBoxAbstract.mergeAtIBP 0 exampleRefinedBucket exampleHiddenIBP

/-- Exact output bias-error interval `Î₂ = [-0.55, -0.45]` for `exampleMerged`
(`main.tex:491, 641`). -/
theorem exampleMerged_errBox_eq :
    let err2 : Box 1 := exampleMerged.layerErrBoxAt 1
    err2.lower 0 = -(55 / 100) ∧ err2.upper 0 = -(45 / 100) := by
  intro err2
  have herr2 : err2 = (exampleHiddenIBP.restrict exampleBucket).ibpMul
      (restrictCols exampleBucket exampleLayer2.weight) := by
    change (BoxAbstractDNN.cons (mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleBucket)
      (.cons (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP)
        .nil)).layerErrBoxAt (Fin.succ 0) = _
    simp only [BoxAbstractDNN.layerErrBoxAt_cons_cons_succ,
      BoxAbstractDNN.layerErrBoxAt_cons_nil_zero, mergeBoxLayerSecond_errBox,
      Layer.toBoxAbstract_weight]
    rfl
  have htr := ex_orderEmbOfFin_triple (by rfl : exampleBucket = {0, 1, 2})
    (by decide : (0 : Fin 5) < 1) (by decide : (1 : Fin 5) < 2)
    (by decide) (by decide) (by decide)
  have h0 : (exampleBucket.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 5) = 0 := htr.1
  have h1 : (exampleBucket.orderEmbOfFin rfl ⟨1, by decide⟩ : Fin 5) = 1 := htr.2.1
  have h2 : (exampleBucket.orderEmbOfFin rfl ⟨2, by decide⟩ : Fin 5) = 2 := htr.2.2
  have hsum : ∀ f : Fin exampleBucket.card → ℝ,
      ∑ j : Fin exampleBucket.card, f j =
        f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
    intro f
    have hu : (Finset.univ : Finset (Fin exampleBucket.card)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  have hibp := exampleDNN_ibpHiddenBox_eq
  rw [herr2]
  constructor
  · rw [Box.ibpMul_lower, hsum]
    simp only [restrictCols_apply, Box.restrict_lower, Box.restrict_upper, restrictVec_apply,
      h0, h1, h2, exampleLayer2, Matrix.of_apply]
    rw [hibp.1.1, hibp.1.2, hibp.2.1.1, hibp.2.1.2, hibp.2.2.1.1, hibp.2.2.1.2]
    norm_num
  · rw [Box.ibpMul_upper, hsum]
    simp only [restrictCols_apply, Box.restrict_lower, Box.restrict_upper, restrictVec_apply,
      h0, h1, h2, exampleLayer2, Matrix.of_apply]
    rw [hibp.1.1, hibp.1.2, hibp.2.1.1, hibp.2.1.2, hibp.2.2.1.1, hibp.2.2.1.2]
    norm_num

/-- Helper: identify `exampleMerged.layerErrBoxAt 1` with the merged output layer's `errBox`. -/
private theorem exampleMerged_layerErrBoxAt_eq :
    (exampleMerged.layerErrBoxAt 1 : Box 1) =
      (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP).errBox := by
  change (BoxAbstractDNN.cons (mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleBucket)
    (.cons (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP)
      .nil)).layerErrBoxAt (Fin.succ 0) = _
  rw [BoxAbstractDNN.layerErrBoxAt_cons_cons_succ, BoxAbstractDNN.layerErrBoxAt_cons_nil_zero]

/-- Helper: exact evaluation formula for `exampleDNN` on any `x ∈ exampleInputBox`. -/
theorem exampleDNN_eval_of_mem {x : Fin 4 → ℝ} (hx : x ∈ exampleInputBox) :
    exampleDNN.eval x 0 = (3 / 2 : ℝ) * x 0 - 13 / 10 := by
  have hx0_lo : (9 / 10 : ℝ) ≤ x 0 := hx.1 0
  have hx1_lo : (9 / 10 : ℝ) ≤ x 1 := hx.1 1
  have hx3_eq : x 3 = 1 := le_antisymm (hx.2 3) (hx.1 3)
  have hsimp : exampleDNN.eval x 0 =
      max 0 (-x 0) + max 0 (-x 1) + -(5 * max 0 (1 / 10 * x 0)) + -(5 * max 0 (1 / 5 * x 0)) +
        max 0 (3 * x 0 + -(13 / 10)) := by
    simp [exampleDNN, DNN.eval_cons, DNN.eval_nil, Layer.eval_apply, exampleLayer1,
      exampleLayer2, relu_eq, mulVec, dotProduct, Fin.sum_univ_five, Fin.sum_univ_four, hx3_eq]
  rw [hsimp, max_eq_left (by linarith), max_eq_left (by linarith),
    max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- The concrete running-example DNN `exampleDNN` is safe (`unsat`) on `(𝒫₁, 𝒬₁)`: every output
is at least `0.05 > 0`. -/
theorem exampleDNN_unsat :
    exampleDNN.Unsat (exampleInputBox : Set (Fin 4 → ℝ)) exampleOutputProp := by
  rw [DNN.unsat_iff]
  intro x hx hyQ
  have heval := exampleDNN_eval_of_mem hx
  have hx0_lo : (9 / 10 : ℝ) ≤ x 0 := hx.1 0
  have hle : exampleDNN.eval x 0 ≤ 0 := hyQ
  linarith

/-- Helper: exact membership formula for `exampleMerged.toAbstractDNN.eval x` when
`x ∈ exampleInputBox`: `y 0 ∈ [2 * x 0 - 1.85, 2 * x 0 - 1.75]`. -/
private theorem mem_exampleMerged_eval_iff {x : Fin 4 → ℝ} (hx : x ∈ exampleInputBox)
    (y : Fin 1 → ℝ) :
    y ∈ exampleMerged.toAbstractDNN.eval x ↔
      2 * x 0 - 185 / 100 ≤ y 0 ∧ y 0 ≤ 2 * x 0 - 175 / 100 := by
  have hx0_lo : (9 / 10 : ℝ) ≤ x 0 := hx.1 0
  have hx3_eq : x 3 = 1 := le_antisymm (hx.2 3) (hx.1 3)
  have hpr := ex_orderEmbOfFin_pair (by decide : exampleBucketᶜ = {3, 4})
    (by decide : (3 : Fin 5) < 4) (by decide) (by decide)
  have h3 : (exampleBucketᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 5) = 3 := hpr.1
  have h4 : (exampleBucketᶜ.orderEmbOfFin rfl ⟨1, by decide⟩ : Fin 5) = 4 := hpr.2
  have hsum2 : ∀ f : Fin exampleBucketᶜ.card → ℝ,
      ∑ j : Fin exampleBucketᶜ.card, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
    intro f
    have hu : (Finset.univ : Finset (Fin exampleBucketᶜ.card)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)]
  have herr := exampleMerged_errBox_eq
  rw [exampleMerged_layerErrBoxAt_eq] at herr
  have hmerg : exampleMerged.toAbstractDNN =
      .cons (mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleBucket).toAbstractLayer
      (.cons (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket
        exampleHiddenIBP).toAbstractLayer .nil) := rfl
  rw [hmerg, AbstractDNN.eval_cons, AbstractDNN.evalSet_cons, AbstractDNN.evalSet_nil,
    AbstractLayer.mem_evalSet_iff]
  constructor
  · rintro ⟨h₁, hh₁, e₂, he₂, rfl⟩
    rw [AbstractLayer.mem_evalSet_iff] at hh₁
    rcases hh₁ with ⟨x', hx', e₁, he₁, rfl⟩
    rw [Set.mem_singleton_iff] at hx'
    rw [hx']
    have he₁0 : e₁ = 0 := by
      funext j
      rw [BoxAbstractLayer.toAbstractLayer_errBound] at he₁
      have hlo := he₁.1 j
      have hhi := he₁.2 j
      simp only [mergeBoxLayerFirst_errBox, Layer.toBoxAbstract_errBox, Box.restrict_lower,
        Box.restrict_upper, Box.zero_lower, Box.zero_upper, restrictVec_zero, Pi.zero_apply]
        at hlo hhi
      exact le_antisymm hhi hlo
    rw [he₁0]
    rw [BoxAbstractLayer.toAbstractLayer_errBound] at he₂
    have he₂lo : -(55 / 100 : ℝ) ≤ e₂ 0 := by
      have h := he₂.1 0
      rw [← herr.1]
      exact h
    have he₂hi : e₂ 0 ≤ -(45 / 100 : ℝ) := by
      have h := he₂.2 0
      rw [← herr.2]
      exact h
    have hval : applyAct
        (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket
          exampleHiddenIBP).toAbstractLayer.act
        ((mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket
            exampleHiddenIBP).toAbstractLayer.weight *ᵥ
          applyAct (mergeBoxLayerFirst exampleLayer1.toBoxAbstract
              exampleBucket).toAbstractLayer.act
            ((mergeBoxLayerFirst exampleLayer1.toBoxAbstract
                exampleBucket).toAbstractLayer.weight *ᵥ x +
              (mergeBoxLayerFirst exampleLayer1.toBoxAbstract
                exampleBucket).toAbstractLayer.bias + 0) +
          (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket
            exampleHiddenIBP).toAbstractLayer.bias + e₂) 0 =
        -(5 * max 0 (1 / 5 * x 0)) + max 0 (3 * x 0 + -(13 / 10)) + e₂ 0 := by
      simp only [applyAct_apply, BoxAbstractLayer.toAbstractLayer_act,
        BoxAbstractLayer.toAbstractLayer_weight, BoxAbstractLayer.toAbstractLayer_bias,
        mergeBoxLayerSecond_act, mergeBoxLayerSecond_weight, mergeBoxLayerSecond_bias,
        mergeBoxLayerFirst_act, mergeBoxLayerFirst_weight, mergeBoxLayerFirst_bias,
        Layer.toBoxAbstract_act, Layer.toBoxAbstract_weight, Layer.toBoxAbstract_bias,
        mulVec, dotProduct, restrictCols_apply, restrictRows_apply, restrictVec_apply,
        Pi.add_apply, add_zero]
      rw [hsum2, h3, h4]
      simp [exampleLayer1, exampleLayer2, relu_eq, Fin.sum_univ_four, hx3_eq]
    rw [hval, max_eq_right (by linarith), max_eq_right (by linarith)]
    constructor <;> linarith
  · rintro ⟨hlo, hhi⟩
    let h₁ : Fin exampleBucketᶜ.card → ℝ :=
      applyAct relu (restrictRows exampleBucketᶜ exampleLayer1.weight *ᵥ x + 0 + 0)
    refine ⟨h₁, ?_, fun _ ↦ y 0 - (2 * x 0 - 13 / 10), ?_, ?_⟩
    · rw [AbstractLayer.mem_evalSet_iff]
      refine ⟨x, rfl, 0, ?_, ?_⟩
      · rw [BoxAbstractLayer.toAbstractLayer_errBound]
        refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;>
          simp [mergeBoxLayerFirst_errBox, Layer.toBoxAbstract_errBox]
      · simp [h₁, exampleLayer1]
    · rw [BoxAbstractLayer.toAbstractLayer_errBound]
      constructor <;> intro i <;> rw [Fin.eq_zero i]
      · rw [herr.1]
        linarith
      · rw [herr.2]
        linarith
    · funext i
      rw [Fin.eq_zero i]
      have hval : applyAct
          (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket
            exampleHiddenIBP).toAbstractLayer.act
          ((mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket
              exampleHiddenIBP).toAbstractLayer.weight *ᵥ h₁ +
            (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket
              exampleHiddenIBP).toAbstractLayer.bias +
            fun _ ↦ y 0 - (2 * x 0 - 13 / 10)) 0 =
          -(5 * max 0 (1 / 5 * x 0)) + max 0 (3 * x 0 + -(13 / 10)) +
            (y 0 - (2 * x 0 - 13 / 10)) := by
        simp only [applyAct_apply, BoxAbstractLayer.toAbstractLayer_act,
          BoxAbstractLayer.toAbstractLayer_weight, BoxAbstractLayer.toAbstractLayer_bias,
          mergeBoxLayerSecond_act, mergeBoxLayerSecond_weight, mergeBoxLayerSecond_bias,
          Layer.toBoxAbstract_act, Layer.toBoxAbstract_weight, Layer.toBoxAbstract_bias, h₁,
          relu_eq, mulVec, dotProduct, restrictCols_apply, restrictRows_apply, Pi.add_apply,
          add_zero]
        rw [hsum2, h3, h4]
        simp [exampleLayer1, exampleLayer2, Fin.sum_univ_four, hx3_eq]
      rw [hval, max_eq_right (by linarith), max_eq_right (by linarith)]
      ring

/-- Exact correlated output range of `exampleMerged` on `exampleInputBox` (`main.tex:491`):
every output lies in `[-0.05, 0.45]`, and both endpoints `-0.05` and `0.45` are attained. -/
theorem exampleMerged_output_range :
    (∀ x ∈ exampleInputBox, ∀ y ∈ exampleMerged.toAbstractDNN.eval x,
      -(5 / 100 : ℝ) ≤ y 0 ∧ y 0 ≤ 45 / 100) ∧
    (∃ x ∈ exampleInputBox,
      (fun _ : Fin 1 ↦ -(5 / 100 : ℝ)) ∈ exampleMerged.toAbstractDNN.eval x) ∧
    (∃ x ∈ exampleInputBox,
      (fun _ : Fin 1 ↦ (45 / 100 : ℝ)) ∈ exampleMerged.toAbstractDNN.eval x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy
    have h := (mem_exampleMerged_eval_iff hx y).mp hy
    have hx0_lo : (9 / 10 : ℝ) ≤ x 0 := hx.1 0
    have hx0_hi : x 0 ≤ 11 / 10 := hx.2 0
    constructor <;> linarith
  · let xLo : Fin 4 → ℝ := fun i ↦ if i.val = 3 then 1 else 9 / 10
    have hxLo : xLo ∈ exampleInputBox :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [xLo, exampleInputBox],
       fun i ↦ by fin_cases i <;> norm_num [xLo, exampleInputBox]⟩
    refine ⟨xLo, hxLo, (mem_exampleMerged_eval_iff hxLo _).mpr ?_⟩
    simp only [xLo]
    norm_num
  · let xHi : Fin 4 → ℝ := fun i ↦ if i.val = 3 then 1 else 11 / 10
    have hxHi : xHi ∈ exampleInputBox :=
      ⟨fun i ↦ by fin_cases i <;> norm_num [xHi, exampleInputBox],
       fun i ↦ by fin_cases i <;> norm_num [xHi, exampleInputBox]⟩
    refine ⟨xHi, hxHi, (mem_exampleMerged_eval_iff hxHi _).mpr ?_⟩
    simp only [xHi]
    norm_num

/-- Uncorrelated interval arithmetic on the remaining hidden neurons `[0.18, 0.22]` and `[1.4, 2]`
plus `[-0.55, -0.45]` yields `[-0.25, 0.65]` (strictly wider than the correlated output range
`[-0.05, 0.45]` noted in `main.tex:491`). -/
theorem exampleMerged_uncorrelated_ibp_eq :
    let outBox : Box 1 := exampleMerged.ibpHiddenBox
      (exampleDNN.toBoxAbstract.allMonotone_mergeAtIBP
        (exampleDNN.allMonotone_toBoxAbstract exampleDNN_allMonotone) 0 exampleBucket
        exampleHiddenIBP) exampleInputBox 2
    outBox.lower 0 = -(25 / 100) ∧ outBox.upper 0 = 65 / 100 := by
  intro outBox
  have hpr := ex_orderEmbOfFin_pair (by decide : exampleBucketᶜ = {3, 4})
    (by decide : (3 : Fin 5) < 4) (by decide) (by decide)
  have h3 : (exampleBucketᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 5) = 3 := hpr.1
  have h4 : (exampleBucketᶜ.orderEmbOfFin rfl ⟨1, by decide⟩ : Fin 5) = 4 := hpr.2
  have hsum2 : ∀ f : Fin exampleBucketᶜ.card → ℝ,
      ∑ j : Fin exampleBucketᶜ.card, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
    intro f
    have hu : (Finset.univ : Finset (Fin exampleBucketᶜ.card)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)]
  have herr := exampleMerged_errBox_eq
  rw [exampleMerged_layerErrBoxAt_eq] at herr
  have hm : (BoxAbstractDNN.cons (mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleBucket)
      (.cons (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP)
        .nil)).AllMonotone :=
    exampleDNN.toBoxAbstract.allMonotone_mergeAtIBP
      (exampleDNN.allMonotone_toBoxAbstract exampleDNN_allMonotone) 0 exampleBucket exampleHiddenIBP
  have hout : outBox = (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket
      exampleHiddenIBP).ibpStep hm.2.1
      ((mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleBucket).ibpStep
        hm.1 exampleInputBox) := by
    change (BoxAbstractDNN.cons (mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleBucket)
      (.cons (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP)
        .nil)).ibpHiddenBox hm exampleInputBox (Fin.succ (Fin.succ 0)) = _
    rw [BoxAbstractDNN.ibpHiddenBox_cons_succ, BoxAbstractDNN.ibpHiddenBox_cons_succ,
      BoxAbstractDNN.ibpHiddenBox_nil]
  rw [hout]
  constructor
  · rw [BoxAbstractLayer.ibpStep_lower, applyAct_apply, mergeBoxLayerSecond_act,
      Layer.toBoxAbstract_act, show exampleLayer2.act = id from rfl, id_eq, Pi.add_apply, herr.1]
    have haff : (((mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleBucket).ibpStep hm.1
        exampleInputBox).ibpAffine
        (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP).weight
        (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP).bias).lower
        0 = 3 / 10 := by
      simp [BoxAbstractLayer.ibpStep_lower, BoxAbstractLayer.ibpStep_upper,
        Box.ibpAffine_lower, Box.ibpAffine_upper, Box.ibpMul_lower, Box.ibpMul_upper,
        restrictCols_apply, restrictRows_apply, applyAct_apply, hsum2, h3, h4,
        exampleLayer1, exampleLayer2, exampleInputBox, relu_eq, Fin.sum_univ_four]
      norm_num
    rw [haff]
    norm_num
  · rw [BoxAbstractLayer.ibpStep_upper, applyAct_apply, mergeBoxLayerSecond_act,
      Layer.toBoxAbstract_act, show exampleLayer2.act = id from rfl, id_eq, Pi.add_apply, herr.2]
    have haff : (((mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleBucket).ibpStep hm.1
        exampleInputBox).ibpAffine
        (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP).weight
        (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleBucket exampleHiddenIBP).bias).upper
        0 = 11 / 10 := by
      simp [BoxAbstractLayer.ibpStep_lower, BoxAbstractLayer.ibpStep_upper,
        Box.ibpAffine_lower, Box.ibpAffine_upper, Box.ibpMul_lower, Box.ibpMul_upper,
        restrictCols_apply, restrictRows_apply, applyAct_apply, hsum2, h3, h4,
        exampleLayer1, exampleLayer2, exampleInputBox, relu_eq, Fin.sum_univ_four]
      norm_num
    rw [haff]
    norm_num

/-- The point `x = (0.9, 0.9, 0.9, 1) ∈ 𝒫₁` is a genuine **spurious counterexample** for
`exampleMerged`: `-0.05 ∈ exampleMerged(x) ∩ 𝒬₁`, whereas `exampleDNN(x) = 0.05 ∉ 𝒬₁`. -/
theorem exampleMerged_spurious_counterexample :
    let x₀ : Fin 4 → ℝ := fun i ↦ if i.val = 3 then 1 else 9 / 10
    AbstractDNN.IsSpuriousCounterexample exampleDNN exampleMerged.toAbstractDNN
      (exampleInputBox : Set (Fin 4 → ℝ)) exampleOutputProp x₀ := by
  intro x₀
  rw [AbstractDNN.isSpuriousCounterexample_iff]
  have hx₀ : x₀ ∈ exampleInputBox := ⟨fun i ↦ by fin_cases i <;> norm_num [x₀, exampleInputBox],
    fun i ↦ by fin_cases i <;> norm_num [x₀, exampleInputBox]⟩
  refine ⟨hx₀, ⟨fun _ ↦ -(5 / 100 : ℝ), (mem_exampleMerged_eval_iff hx₀ _).mpr ?_, ?_⟩, ?_⟩
  · simp only [x₀]
    norm_num
  · change -(5 / 100 : ℝ) ≤ 0
    norm_num
  · exact (DNN.unsat_iff.mp exampleDNN_unsat) x₀ hx₀

/-! ### Refined abstraction (`exampleRefined`), end-to-end `CoraProof`, Marabou & Algorithm 1 -/

/-- Exact bias-error box of `exampleRefined` (merging only dead neurons `{0, 1}`) is `[0, 0]`. -/
theorem exampleRefined_errBox_eq :
    let err2 : Box 1 := exampleRefined.layerErrBoxAt 1
    err2.lower 0 = 0 ∧ err2.upper 0 = 0 := by
  intro err2
  have herr2 : err2 = (exampleHiddenIBP.restrict exampleRefinedBucket).ibpMul
      (restrictCols exampleRefinedBucket exampleLayer2.weight) := by
    change (BoxAbstractDNN.cons (mergeBoxLayerFirst exampleLayer1.toBoxAbstract
      exampleRefinedBucket) (.cons (mergeBoxLayerSecond exampleLayer2.toBoxAbstract
        exampleRefinedBucket exampleHiddenIBP) .nil)).layerErrBoxAt (Fin.succ 0) = _
    simp only [BoxAbstractDNN.layerErrBoxAt_cons_cons_succ,
      BoxAbstractDNN.layerErrBoxAt_cons_nil_zero, mergeBoxLayerSecond_errBox,
      Layer.toBoxAbstract_weight]
    rfl
  have hpr := ex_orderEmbOfFin_pair (by rfl : exampleRefinedBucket = {0, 1})
    (by decide : (0 : Fin 5) < 1) (by decide) (by decide)
  have h0 : (exampleRefinedBucket.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 5) = 0 := hpr.1
  have h1 : (exampleRefinedBucket.orderEmbOfFin rfl ⟨1, by decide⟩ : Fin 5) = 1 := hpr.2
  have hsum2 : ∀ f : Fin exampleRefinedBucket.card → ℝ,
      ∑ j : Fin exampleRefinedBucket.card, f j = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ := by
    intro f
    have hu : (Finset.univ : Finset (Fin exampleRefinedBucket.card)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩} := by decide
    rw [hu, Finset.sum_pair (by decide)]
  have hibp := exampleDNN_ibpHiddenBox_eq
  rw [herr2]
  constructor
  · rw [Box.ibpMul_lower, hsum2]
    simp only [restrictCols_apply, Box.restrict_lower, Box.restrict_upper, restrictVec_apply,
      h0, h1, exampleLayer2, Matrix.of_apply]
    rw [hibp.1.1, hibp.1.2, hibp.2.1.1, hibp.2.1.2]
    norm_num
  · rw [Box.ibpMul_upper, hsum2]
    simp only [restrictCols_apply, Box.restrict_lower, Box.restrict_upper, restrictVec_apply,
      h0, h1, exampleLayer2, Matrix.of_apply]
    rw [hibp.1.1, hibp.1.2, hibp.2.1.1, hibp.2.1.2]
    norm_num

/-- Helper: identify `exampleRefined.layerErrBoxAt 1` with the refined output layer's `errBox`. -/
private theorem exampleRefined_layerErrBoxAt_eq :
    (exampleRefined.layerErrBoxAt 1 : Box 1) =
      (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleRefinedBucket
        exampleHiddenIBP).errBox := by
  change (BoxAbstractDNN.cons (mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleRefinedBucket)
    (.cons (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleRefinedBucket exampleHiddenIBP)
      .nil)).layerErrBoxAt (Fin.succ 0) = _
  rw [BoxAbstractDNN.layerErrBoxAt_cons_cons_succ, BoxAbstractDNN.layerErrBoxAt_cons_nil_zero]

/-- The 3-hidden-neuron refined abstraction `exampleRefined` is `unsat` on `(𝒫₁, 𝒬₁)`. -/
theorem exampleRefined_unsat :
    exampleRefined.toAbstractDNN.Unsat (exampleInputBox : Set (Fin 4 → ℝ)) exampleOutputProp := by
  rw [AbstractDNN.unsat_iff]
  intro x hx
  ext y
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hy hyQ
  have hx0_lo : (9 / 10 : ℝ) ≤ x 0 := hx.1 0
  have hx3_eq : x 3 = 1 := le_antisymm (hx.2 3) (hx.1 3)
  have htr := ex_orderEmbOfFin_triple (by decide : exampleRefinedBucketᶜ = {2, 3, 4})
    (by decide : (2 : Fin 5) < 3) (by decide : (3 : Fin 5) < 4)
    (by decide) (by decide) (by decide)
  have h2 : (exampleRefinedBucketᶜ.orderEmbOfFin rfl ⟨0, by decide⟩ : Fin 5) = 2 := htr.1
  have h3 : (exampleRefinedBucketᶜ.orderEmbOfFin rfl ⟨1, by decide⟩ : Fin 5) = 3 := htr.2.1
  have h4 : (exampleRefinedBucketᶜ.orderEmbOfFin rfl ⟨2, by decide⟩ : Fin 5) = 4 := htr.2.2
  have hsum3 : ∀ f : Fin exampleRefinedBucketᶜ.card → ℝ,
      ∑ j : Fin exampleRefinedBucketᶜ.card, f j =
        f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := by
    intro f
    have hu : (Finset.univ : Finset (Fin exampleRefinedBucketᶜ.card)) =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩} := by decide
    rw [hu, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  have herr := exampleRefined_errBox_eq
  rw [exampleRefined_layerErrBoxAt_eq] at herr
  have href : exampleRefined.toAbstractDNN =
      .cons (mergeBoxLayerFirst exampleLayer1.toBoxAbstract exampleRefinedBucket).toAbstractLayer
      (.cons (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleRefinedBucket
        exampleHiddenIBP).toAbstractLayer .nil) := rfl
  rw [href, AbstractDNN.eval_cons, AbstractDNN.evalSet_cons, AbstractDNN.evalSet_nil,
    AbstractLayer.mem_evalSet_iff] at hy
  rcases hy with ⟨h₁, hh₁, e₂, he₂, rfl⟩
  rw [AbstractLayer.mem_evalSet_iff] at hh₁
  rcases hh₁ with ⟨x', hx', e₁, he₁, rfl⟩
  rw [Set.mem_singleton_iff] at hx'
  rw [hx'] at hyQ
  have he₁0 : e₁ = 0 := by
    funext j
    rw [BoxAbstractLayer.toAbstractLayer_errBound] at he₁
    have hlo := he₁.1 j
    have hhi := he₁.2 j
    simp only [mergeBoxLayerFirst_errBox, Layer.toBoxAbstract_errBox, Box.restrict_lower,
      Box.restrict_upper, Box.zero_lower, Box.zero_upper, restrictVec_zero, Pi.zero_apply]
      at hlo hhi
    exact le_antisymm hhi hlo
  rw [he₁0] at hyQ
  rw [BoxAbstractLayer.toAbstractLayer_errBound] at he₂
  have he₂0 : e₂ 0 = 0 := by
    have hlo := he₂.1 0
    have hhi := he₂.2 0
    rw [herr.1] at hlo
    rw [herr.2] at hhi
    exact le_antisymm hhi hlo
  have hle : applyAct _ _ 0 ≤ 0 := hyQ
  have hval : applyAct
      (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleRefinedBucket
        exampleHiddenIBP).toAbstractLayer.act
      ((mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleRefinedBucket
          exampleHiddenIBP).toAbstractLayer.weight *ᵥ
        applyAct (mergeBoxLayerFirst exampleLayer1.toBoxAbstract
            exampleRefinedBucket).toAbstractLayer.act
          ((mergeBoxLayerFirst exampleLayer1.toBoxAbstract
              exampleRefinedBucket).toAbstractLayer.weight *ᵥ x +
            (mergeBoxLayerFirst exampleLayer1.toBoxAbstract
              exampleRefinedBucket).toAbstractLayer.bias + 0) +
        (mergeBoxLayerSecond exampleLayer2.toBoxAbstract exampleRefinedBucket
          exampleHiddenIBP).toAbstractLayer.bias + e₂) 0 =
      -(5 * max 0 (1 / 10 * x 0)) + -(5 * max 0 (1 / 5 * x 0)) +
        max 0 (3 * x 0 + -(13 / 10)) := by
    simp only [applyAct_apply, BoxAbstractLayer.toAbstractLayer_act,
      BoxAbstractLayer.toAbstractLayer_weight, BoxAbstractLayer.toAbstractLayer_bias,
      mergeBoxLayerSecond_act, mergeBoxLayerSecond_weight, mergeBoxLayerSecond_bias,
      mergeBoxLayerFirst_act, mergeBoxLayerFirst_weight, mergeBoxLayerFirst_bias,
      Layer.toBoxAbstract_act, Layer.toBoxAbstract_weight, Layer.toBoxAbstract_bias,
      mulVec, dotProduct, restrictCols_apply, restrictRows_apply, restrictVec_apply, Pi.add_apply,
      add_zero]
    rw [hsum3, h2, h3, h4, he₂0]
    simp [exampleLayer1, exampleLayer2, relu_eq, Fin.sum_univ_four, hx3_eq]
  rw [hval, max_eq_right (by linarith), max_eq_right (by linarith),
    max_eq_right (by linarith)] at hle
  linarith

/-- Complete end-to-end `CoraProof` (`abs-proof` + `CORA-L` + `l_1-abs` + `triv-abs`) certifying
`exampleDNN.Unsat exampleInputBox exampleOutputProp` via the 3-neuron abstraction
`exampleRefined`. -/
noncomputable def exampleRefined_end_to_end_proof :
    CoraProof (.unsat exampleDNN (exampleInputBox : Set (Fin 4 → ℝ)) exampleOutputProp) :=
  .absProof
    (coraProof_of_mergeAtIBP exampleDNN exampleDNN_allMonotone exampleInputBox exampleOutputProp 0
      exampleRefinedBucket)
    (.verifyAbs exampleRefined_unsat)

/-- Both Marabou encodings (linear inequality constraints and hyperrectangle skip-connection
auxiliary inputs) are satisfied/unsatisfied identically on `exampleRefined`, witnessing joint
non-vacuity of `unsat_iff_ineqUnsat`, `unsat_iff_skipUnsat`, and `coe_extendedInputBox`. -/
theorem exampleRefined_marabou_encodings :
    IneqUnsat exampleRefined (exampleInputBox : Set (Fin 4 → ℝ)) exampleOutputProp ∧
    (∀ z ∈ extendedInputBox exampleRefined exampleInputBox,
      skipNetworkEval exampleRefined.toAbstractDNN z ∉ exampleOutputProp) := by
  refine ⟨(unsat_iff_ineqUnsat exampleRefined _ _).mp exampleRefined_unsat, ?_⟩
  intro z hz
  have hz' : z ∈ extendedInputSet exampleRefined.toAbstractDNN (exampleInputBox : Set _) := by
    rw [← coe_extendedInputBox]
    exact hz
  exact (unsat_iff_skipUnsat exampleRefined.toAbstractDNN _ _).mp exampleRefined_unsat z hz'

/-- Non-vacuity witness of a genuine 2-iteration CEGAR execution of Algorithm 1
(`alg:verify-then-prove-once`): iteration 1 receives the spurious counterexample `(0.9,0.9,0.9,1)`
on `exampleMerged`, rejects it, and refines to `exampleRefined`; iteration 2 receives `unsat`,
constructs both `p_a` and `p_q`, and returns `.provedUnsat` certifying `exampleDNN.Unsat`. -/
theorem example_alg1_cegar_run :
    ∃ (verify : AbstractDNN 2 4 1 → VerifyOutcome 4)
      (proveOver : (g : AbstractDNN 2 4 1) →
        Option (CoraProof (.overApprox exampleDNN g (exampleInputBox : Set _) exampleOutputProp)))
      (verifyProof : (g : AbstractDNN 2 4 1) →
        Option (CoraProof (.unsatAbs g (exampleInputBox : Set _) exampleOutputProp)))
      (refine : AbstractDNN 2 4 1 → AbstractDNN 2 4 1)
      (p_a : CoraProof (.overApprox exampleDNN exampleRefined.toAbstractDNN
        (exampleInputBox : Set _) exampleOutputProp))
      (p_q : CoraProof (.unsatAbs exampleRefined.toAbstractDNN
        (exampleInputBox : Set _) exampleOutputProp)),
      verifyThenProveOnce exampleDNN (exampleInputBox : Set _) exampleOutputProp
        exampleMerged.toAbstractDNN verify proveOver verifyProof refine 2 =
          .provedUnsat exampleRefined.toAbstractDNN p_a p_q ∧
      exampleDNN.Unsat (exampleInputBox : Set _) exampleOutputProp := by
  classical
  let xSpurious : Fin 4 → ℝ := fun i ↦ if i.val = 3 then 1 else 9 / 10
  let p_a : CoraProof (.overApprox exampleDNN exampleRefined.toAbstractDNN
      (exampleInputBox : Set _) exampleOutputProp) :=
    coraProof_of_mergeAtIBP exampleDNN exampleDNN_allMonotone exampleInputBox exampleOutputProp 0
      exampleRefinedBucket
  let p_q : CoraProof (.unsatAbs exampleRefined.toAbstractDNN
      (exampleInputBox : Set _) exampleOutputProp) :=
    .verifyAbs exampleRefined_unsat
  let verify : AbstractDNN 2 4 1 → VerifyOutcome 4 := fun g ↦
    if g = exampleRefined.toAbstractDNN then .unsat else .sat xSpurious
  let proveOver : (g : AbstractDNN 2 4 1) →
      Option (CoraProof (.overApprox exampleDNN g (exampleInputBox : Set _) exampleOutputProp)) :=
    fun g ↦ if h : g = exampleRefined.toAbstractDNN then some (h ▸ p_a) else none
  let verifyProof : (g : AbstractDNN 2 4 1) →
      Option (CoraProof (.unsatAbs g (exampleInputBox : Set _) exampleOutputProp)) :=
    fun g ↦ if h : g = exampleRefined.toAbstractDNN then some (h ▸ p_q) else none
  let refine : AbstractDNN 2 4 1 → AbstractDNN 2 4 1 := fun _ ↦ exampleRefined.toAbstractDNN
  have hne : exampleMerged.toAbstractDNN ≠ exampleRefined.toAbstractDNN := by
    intro heq
    have hsp := AbstractDNN.isSpuriousCounterexample_iff.mp exampleMerged_spurious_counterexample
    rw [heq] at hsp
    rcases hsp.2.1 with ⟨y, hy⟩
    rw [(AbstractDNN.unsat_iff.mp exampleRefined_unsat) xSpurious hsp.1] at hy
    exact hy
  have hnotSat : ¬ (xSpurious ∈ (exampleInputBox : Set _) ∧
      exampleDNN.eval xSpurious ∈ exampleOutputProp) := by
    rintro ⟨hx, hQ⟩
    exact (DNN.unsat_iff.mp exampleDNN_unsat) xSpurious hx hQ
  refine ⟨verify, proveOver, verifyProof, refine, p_a, p_q, ?_,
    exampleRefined_end_to_end_proof.sound⟩
  rw [verifyThenProveOnce_succ_sat_spurious _ _ _ _ _ _ _ _ 1 (by simp [verify, hne]) hnotSat]
  exact verifyThenProveOnce_succ_unsat_some _ _ _ _ _ _ _ _ 0 (by simp [refine, verify])
    (by simp [refine, proveOver]) (by simp [refine, verifyProof])

/-- Joint non-vacuity witness for multi-layer sequential IBP CORA abstraction (`coraSequentialIBP`
and `coraProof_of_sequentialIBP`) on a genuine 3-layer ReLU DNN (`2 → 3 → 3 → 1`) with nontrivial
merge buckets in both hidden layers. -/
theorem witness_three_layer_sequential_cora :
    ∃ (f : DNN 3 2 1) (hact : f.AllMonotone) (P : Box 2) (Q : Set (Fin 1 → ℝ))
      (buckets : SequentialBuckets f.toBoxAbstract),
      let g := coraSequentialIBP (f.allMonotone_toBoxAbstract hact) P buckets
      Nonempty (CoraProof (.overApprox f g.toAbstractDNN (P : Set _) Q)) ∧
      (∀ x ∈ P, f.eval x ∈ g.toAbstractDNN.eval x) ∧
      g.toAbstractDNN.Unsat (P : Set _) Q ∧
      f.Unsat (P : Set _) Q := by
  let l₁ : Layer 2 3 := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0, relu⟩
  let l₂ : Layer 3 3 := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0, relu⟩
  let l₃ : Layer 3 1 := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0, relu⟩
  let f : DNN 3 2 1 := .cons l₁ (.cons l₂ (.cons l₃ .nil))
  have hact : f.AllMonotone := ⟨relu_monotone, relu_monotone, relu_monotone, trivial⟩
  let P : Box 2 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
  let Q : Set (Fin 1 → ℝ) := {y | y 0 < 0}
  let buckets : SequentialBuckets f.toBoxAbstract :=
    .cons l₁.toBoxAbstract (.cons l₂.toBoxAbstract (.cons l₃.toBoxAbstract .nil)) {0}
      (.cons l₂.toBoxAbstract (.cons l₃.toBoxAbstract .nil) {0}
        (.single l₃.toBoxAbstract))
  let g := coraSequentialIBP (f.allMonotone_toBoxAbstract hact) P buckets
  have hproof := coraProof_of_sequentialIBP f hact P Q buckets
  have hmem := (coraSequentialIBP_overApprox f hact P Q buckets).1
  have hgUnsat : g.toAbstractDNN.Unsat (P : Set _) Q := by
    rw [AbstractDNN.unsat_iff]
    intro x _
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hyQ
    change y 0 < 0 at hyQ
    -- The final layer of `g` applies `relu`, so every output coordinate is nonnegative.
    have hy0 : 0 ≤ y 0 := by
      have hg_eval : ∀ z, z ∈ g.toAbstractDNN.eval x → 0 ≤ z 0 := by
        intro z hz
        have hact123 : (BoxAbstractDNN.cons l₁.toBoxAbstract
            (.cons l₂.toBoxAbstract (.cons l₃.toBoxAbstract .nil))).AllMonotone :=
          f.allMonotone_toBoxAbstract hact
        have hstep1 := coraSequentialIBP_cons_cons l₁.toBoxAbstract l₂.toBoxAbstract
          (.cons l₃.toBoxAbstract .nil) hact123 P {0} {0} (.single l₃.toBoxAbstract)
        let I₁ := l₁.toBoxAbstract.ibpStep hact123.1 P
        let l₂' := mergeBoxLayerSecondAccum l₂.toBoxAbstract {0} I₁
        have hact23 : (BoxAbstractDNN.cons l₂' (.cons l₃.toBoxAbstract .nil)).AllMonotone :=
          ⟨(mergeBoxLayerSecondAccum_act l₂.toBoxAbstract {0} I₁).symm ▸ hact123.2.1, hact123.2.2⟩
        have hstep2 := coraSequentialIBP_cons_single l₂' l₃.toBoxAbstract hact23
          (I₁.restrict {0}ᶜ) {0}
        have hz' : z ∈ (BoxAbstractDNN.cons (mergeBoxLayerFirst l₁.toBoxAbstract {0})
            (coraSequentialIBP hact23 (I₁.restrict {0}ᶜ)
              (.cons l₂' (.cons l₃.toBoxAbstract .nil) {0}
                (.single l₃.toBoxAbstract)))).toAbstractDNN.eval x := by
          have h0 : z ∈ (coraSequentialIBP (g := .cons l₁.toBoxAbstract
              (.cons l₂.toBoxAbstract (.cons l₃.toBoxAbstract .nil))) hact123 P
              (.cons l₁.toBoxAbstract (.cons l₂.toBoxAbstract (.cons l₃.toBoxAbstract .nil)) {0}
                (.cons l₂.toBoxAbstract (.cons l₃.toBoxAbstract .nil) {0}
                  (.single l₃.toBoxAbstract)))).toAbstractDNN.eval x := hz
          exact hstep1 ▸ h0
        rw [hstep2] at hz'
        simp only [BoxAbstractDNN.toAbstractDNN_cons, BoxAbstractDNN.toAbstractDNN_nil,
          AbstractDNN.eval_cons, AbstractDNN.evalSet_cons, AbstractDNN.evalSet_nil,
          AbstractLayer.mem_evalSet_iff] at hz'
        rcases hz' with ⟨_, _, _, _, rfl⟩
        simp only [applyAct_apply, BoxAbstractLayer.toAbstractLayer_act,
          mergeBoxLayerSecondAccum_act, Layer.toBoxAbstract_act, l₃]
        exact relu_nonneg _
      exact hg_eval y hy
    linarith
  exact ⟨f, hact, P, Q, buckets, ⟨hproof⟩, hmem, hgUnsat,
    (AbstractDNN.overApprox_iff.mp hproof.sound) hgUnsat⟩

end Papers.arxiv_2506_09455
