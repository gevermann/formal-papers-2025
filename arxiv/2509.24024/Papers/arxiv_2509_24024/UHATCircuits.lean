module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony W. Lin, Pablo Barcelo, "The Role of
   Logic and Automata in Understanding Transformers", arXiv:2509.24024,
   https://arxiv.org/abs/2509.24024. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.AC0
public import Papers.arxiv_2509_24024.Defs
public import Papers.arxiv_2509_24024.Logics

import CslibFrontier.Computability.Circuit.Boolean.Majority
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Circuit Upper Bound for Unique Hard Attention Transformers (Theorem 1, Part 1)

This module proves the `AC0` upper bound of **Theorem 1** of `arXiv:2509.24024`
(`main.tex:468-513`):

- `mixedUHAT_PE_subset_AC0` and `uhat_PE_subset_AC0`: every language over `Bool` recognized by a
  UHAT with arbitrary position embeddings (unmasked or masked, leftmost or rightmost) lies in
  `Cslib.Circuits.Boolean.AC0`, via a polynomial-size constant-depth one-hot indicator circuit.
- `parity_notMem_uhat_PE` and `majority_notMem_uhat_PE`: neither `PARITY` nor `MAJ` belongs to
  `UHAT_PE` (`main.tex:512-513`).

The strict separation `UHAT_PE ⊊ AC0` is proved in `Papers.arxiv_2509_24024.UHATSeparation`.
-/

public section

namespace Papers.arxiv_2509_24024

open Cslib Cslib.Circuits Cslib.Circuits.Boolean PiecewiseLinear

/-! ### Unbounded fan-in Boolean circuit combinators -/

private def wireCircuit (m : ℕ) (idx : Fin m) : Circuit Unbounded.signature m 1 :=
  Circuit.wiring Unbounded.signature (fun _ => idx)

private def notWireCircuit (m : ℕ) (idx : Fin m) : Circuit Unbounded.signature m 1 :=
  Unbounded.notCircuit (Signature.Hom.id _) (wireCircuit m idx)

private theorem eval_wireCircuit (m : ℕ) (idx : Fin m) (x : BitString m) :
    (wireCircuit m idx).eval Unbounded.interpretation x 0 = x idx := by
  simp [wireCircuit]

private theorem eval_notWireCircuit (m : ℕ) (idx : Fin m) (x : BitString m) :
    (notWireCircuit m idx).eval Unbounded.interpretation x 0 = !x idx := by
  simp [notWireCircuit, wireCircuit, Unbounded.eval_notCircuit]

private theorem depth_notWireCircuit_le (m : ℕ) (idx : Fin m) :
    (notWireCircuit m idx).depth ≤ 1 := by
  have h := Unbounded.depth_notCircuit_le (φ := Signature.Hom.id _) (wireCircuit m idx)
  simpa [notWireCircuit, wireCircuit] using h

private theorem size_notWireCircuit (m : ℕ) (idx : Fin m) :
    (notWireCircuit m idx).size = 1 := by
  simp [notWireCircuit, wireCircuit, Unbounded.size_notCircuit]

/-- Unbounded-fan-in conjunction `⋀_{i ∈ pos} x_i ∧ ⋀_{j ∈ neg} ¬x_j` of depth `≤ 2`. -/
private def andPosNegCircuit (m : ℕ) (pos neg : List (Fin m)) :
    Circuit Unbounded.signature m 1 :=
  let inputs : Fin (pos.length + neg.length) → Circuit Unbounded.signature m 1 :=
    Fin.addCases (fun a => wireCircuit m pos[a]) (fun b => notWireCircuit m neg[b])
  (Circuit.oneGate (σ := Unbounded.signature) (.and (pos.length + neg.length)) id).comp
    (Circuit.pi inputs)

private theorem eval_andPosNegCircuit (m : ℕ) (pos neg : List (Fin m)) (x : BitString m) :
    (andPosNegCircuit m pos neg).eval Unbounded.interpretation x 0 =
      decide ((∀ i ∈ pos, x i = true) ∧ (∀ j ∈ neg, x j = false)) := by
  simp only [andPosNegCircuit, Circuit.eval_comp, Circuit.eval_oneGate,
    Unbounded.interpretation_and, id_eq, Circuit.eval_pi]
  apply decide_eq_decide.mpr
  constructor
  · intro h
    refine ⟨fun i hi => ?_, fun j hj => ?_⟩
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
      have h1 := h (Fin.castAdd neg.length ⟨k, hk⟩)
      rw [Fin.addCases_left, eval_wireCircuit] at h1
      exact h1
    · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hj
      have h1 := h (Fin.natAdd pos.length ⟨k, hk⟩)
      rw [Fin.addCases_right, eval_notWireCircuit] at h1
      simpa using h1
  · rintro ⟨hp, hn⟩ idx
    refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
    · simp only [Fin.addCases_left, eval_wireCircuit]
      exact hp _ (List.getElem_mem a.isLt)
    · simp only [Fin.addCases_right, eval_notWireCircuit]
      simp [hn _ (List.getElem_mem b.isLt)]

private theorem depth_andPosNegCircuit_le (m : ℕ) (pos neg : List (Fin m)) :
    (andPosNegCircuit m pos neg).depth ≤ 2 := by
  have h1 := Circuit.depth_comp_le
    (Circuit.oneGate (σ := Unbounded.signature) (.and (pos.length + neg.length)) id)
    (Circuit.pi (Fin.addCases (fun a : Fin pos.length => wireCircuit m pos[a])
      (fun b : Fin neg.length => notWireCircuit m neg[b])))
  have h2 : (Circuit.pi (Fin.addCases (fun a : Fin pos.length => wireCircuit m pos[a])
      (fun b : Fin neg.length => notWireCircuit m neg[b]))).depth ≤ 1 := by
    refine Circuit.depth_pi_le _ fun idx => ?_
    refine Fin.addCases (fun a => ?_) (fun b => ?_) idx
    · simp [wireCircuit]
    · simpa [Fin.addCases_right] using depth_notWireCircuit_le m neg[b]
  have h3 := Circuit.depth_oneGate (σ := Unbounded.signature)
    (.and (pos.length + neg.length)) id
  rw [h3] at h1
  exact le_trans h1 (by omega)

private theorem size_andPosNegCircuit (m : ℕ) (pos neg : List (Fin m)) :
    (andPosNegCircuit m pos neg).size = neg.length + 1 := by
  simp only [andPosNegCircuit, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi,
    Fin.sum_univ_add, Fin.addCases_left, Fin.addCases_right, wireCircuit, Circuit.size_wiring,
    size_notWireCircuit, Finset.sum_const_zero, zero_add, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, mul_one]

/-- Unbounded-fan-in disjunction `⋁_{i ∈ pos} x_i` of depth `1` and size `1`. -/
private def orListCircuit (m : ℕ) (pos : List (Fin m)) : Circuit Unbounded.signature m 1 :=
  Circuit.oneGate (σ := Unbounded.signature) (.or pos.length) (fun a => pos[a])

private theorem eval_orListCircuit (m : ℕ) (pos : List (Fin m)) (x : BitString m) (j : Fin 1) :
    (orListCircuit m pos).eval Unbounded.interpretation x j =
      decide (∃ i ∈ pos, x i = true) := by
  simp only [orListCircuit, Circuit.eval_oneGate, Unbounded.interpretation_or]
  apply decide_eq_decide.mpr
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨pos[a], List.getElem_mem a.isLt, ha⟩
  · rintro ⟨i, hi, hx⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hi
    exact ⟨⟨k, hk⟩, hx⟩

private theorem depth_orListCircuit (m : ℕ) (pos : List (Fin m)) :
    (orListCircuit m pos).depth = 1 :=
  Circuit.depth_oneGate _ _

private theorem size_orListCircuit (m : ℕ) (pos : List (Fin m)) :
    (orListCircuit m pos).size = 1 :=
  Circuit.size_oneGate _ _

/-! ### Bit-string input sequences and length-cast invariance -/

/-- The input vector sequence of a Boolean transformer on a `BitString n` (with trailing `none`
delimiter at index `n`). -/
@[expose] def inputSeqOfBitString {d : ℕ} (em : Option Bool → Fin d → ℝ)
    (pe : PositionEmbedding d) {n : ℕ} (x : BitString n) : Fin (n + 1) → Fin d → ℝ :=
  fun i =>
    let tok : Option Bool := if h : i.val < n then some (x ⟨i.val, h⟩) else none
    fun c => em tok c + pe i.val (n + 1) c

/-- Agreement between `Transformer.inputSeq (List.ofFn x)` and `inputSeqOfBitString`. -/
theorem inputSeq_ofFn_eq {d s : ℕ} (T : Transformer Bool d s) {n : ℕ} (x : BitString n) :
    T.inputSeq (List.ofFn x) =
      fun i : Fin ((List.ofFn x).length + 1) =>
        inputSeqOfBitString T.tokenEm T.pe x (Fin.cast (by simp) i) := by
  funext i c
  simp only [Transformer.inputSeq_eq_add, inputSeqOfBitString, List.length_ofFn, Fin.val_cast]
  split_ifs with h
  · simp [List.getElem_ofFn]
  · rfl

/-- Evaluating any `LayerStack` commutes with casting the sequence length along an equality
`h : n₁ = n₂`. -/
theorem eval_stack_cast_eq {d s n₁ n₂ : ℕ} (h : n₁ = n₂) (wt : WeightNormalizer)
    (st : LayerStack d s) (f : Fin (n₁ + 1) → Fin d → ℝ) (g : Fin (n₂ + 1) → Fin d → ℝ)
    (hfg : ∀ i, f i = g (Fin.cast (congrArg (· + 1) h) i)) :
    ∀ i, st.eval wt f i = st.eval wt g (Fin.cast (congrArg (· + 1) h) i) := by
  subst h
  have hf : f = g := funext fun i => hfg i
  subst hf
  intro i
  rfl

/-! ### Theorem 1 (⊆): Every UHAT with PEs lies in `AC0` (`main.tex:468-513`) -/

/-- Number of candidate symbolic vectors per position at each layer of a `LayerStack`. -/
private noncomputable abbrev candCount (n : ℕ) {d s : ℕ} (st : LayerStack d s) : ℕ :=
  LayerStack.rec (motive := fun _ _ => ℕ) 2 (fun _ _ _ S => S * (n + 1) * S) st

private theorem candCount_pos {d s : ℕ} (st : LayerStack d s) (n : ℕ) :
    0 < candCount n st := by
  induction st with
  | nil => simp [candCount]
  | snoc prev _ _ ih =>
    simp only [candCount]
    exact Nat.mul_pos (Nat.mul_pos ih (Nat.succ_pos n)) ih

private theorem polynomiallyBounded_candCount {d s : ℕ} (st : LayerStack d s) :
    PolynomiallyBounded (fun n => candCount n st) := by
  induction st with
  | nil => exact PolynomiallyBounded.const 2
  | snoc prev _ _ ih =>
    exact (ih.mul (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1))).mul ih

/-- Candidate vector indexed by `(i, a)` at each layer of a UHAT stack for fixed length `n`. -/
private noncomputable def candVec {d : ℕ} (em : Option Bool → Fin d → ℝ)
    (pe : PositionEmbedding d) (n : ℕ) :
    {s : ℕ} → (st : LayerStack d s) → Fin (n + 1) → Fin (candCount n st) → Fin s → ℝ
  | _, .nil _, i, a =>
    if i.val < n then
      fun c => em (some (a.val == 1)) c + pe i.val (n + 1) c
    else
      fun c => em none c + pe i.val (n + 1) c
  | _, .snoc prev layer mode, i, idx =>
    let S := candCount n prev
    let p₁ : Fin (S * (n + 1)) × Fin S := finProdFinEquiv.symm idx
    let p₂ : Fin S × Fin (n + 1) := finProdFinEquiv.symm p₁.1
    let u := candVec em pe n prev i p₂.1
    if mode = .futureMasked ∧ i.val = 0 then
      layer.C.eval (appendVec u 0)
    else
      layer.C.eval (appendVec u (candVec em pe n prev p₂.2 p₁.2))

private def allowedPos (mode : MaskMode) {N : ℕ} (i j : Fin N) : Bool :=
  match mode with
  | .unmasked => true
  | .futureMasked => decide (j.val < i.val)

private noncomputable def beatsCand {r s : ℕ} (layer : AttentionLayer r s) (isRight : Bool)
    (mode : MaskMode) {N S : ℕ} (cand : Fin N → Fin S → Fin r → ℝ)
    (i : Fin N) (a : Fin S) (j : Fin N) (b : Fin S) (j' : Fin N) (b' : Fin S) : Bool := by
  classical
  let sc₁ := layer.score (cand i a) (cand j' b')
  let sc₂ := layer.score (cand i a) (cand j b)
  let tie : Prop := if isRight then j.val < j'.val else j'.val < j.val
  exact allowedPos mode i j' && decide (sc₂ < sc₁ ∨ (sc₁ = sc₂ ∧ tie))

private theorem eval_stack_uhat_ac0 {d s : ℕ} (em : Option Bool → Fin d → ℝ)
    (pe : PositionEmbedding d) (isRight : Bool) (st : LayerStack d s) :
    let wt : WeightNormalizer :=
      fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)
    ∃ (D : ℕ) (sz : ℕ → ℕ), PolynomiallyBounded sz ∧
      ∀ n : ℕ, ∃ C : Circuit Unbounded.signature n ((n + 1) * candCount n st),
        C.depth ≤ D ∧ C.size ≤ sz n ∧
        ∀ (x : BitString n) (i : Fin (n + 1)),
          (∃! a : Fin (candCount n st),
            C.eval Unbounded.interpretation x (finProdFinEquiv (i, a)) = true) ∧
          (∀ a : Fin (candCount n st),
            C.eval Unbounded.interpretation x (finProdFinEquiv (i, a)) = true →
            st.eval wt (inputSeqOfBitString em pe x) i = candVec em pe n st i a) := by
  classical
  intro wt
  induction st with
  | nil =>
    refine ⟨1, fun n => 2 * (n + 1),
      (PolynomiallyBounded.const 2).mul
        (PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)),
      fun n => ?_⟩
    let outC : Fin ((n + 1) * 2) → Circuit Unbounded.signature n 1 := fun idx =>
      let p := finProdFinEquiv.symm idx
      if h : p.1.val < n then
        if p.2.val = 1 then wireCircuit n ⟨p.1.val, h⟩
        else notWireCircuit n ⟨p.1.val, h⟩
      else
        Unbounded.constCircuit (Signature.Hom.id _) (decide (p.2.val = 0))
    refine ⟨Circuit.pi outC, ?_, ?_, ?_⟩
    · refine Circuit.depth_pi_le _ fun idx => ?_
      dsimp only [outC]
      split_ifs
      · simp [wireCircuit]
      · exact depth_notWireCircuit_le _ _
      · exact Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) _
    · rw [Circuit.size_pi]
      calc ∑ idx : Fin ((n + 1) * 2), (outC idx).size
          ≤ ∑ _idx : Fin ((n + 1) * 2), 1 := by
            refine Finset.sum_le_sum fun idx _ => ?_
            dsimp only [outC]
            split_ifs
            · simp [wireCircuit]
            · simp [size_notWireCircuit]
            · simp [Unbounded.size_constCircuit]
        _ = (n + 1) * 2 := by simp
        _ ≤ 2 * (n + 1) := by omega
    · intro x i
      have heval : ∀ a : Fin 2,
          (Circuit.pi outC).eval Unbounded.interpretation x (finProdFinEquiv (i, a)) =
            if h : i.val < n then
              if a.val = 1 then x ⟨i.val, h⟩ else !x ⟨i.val, h⟩
            else decide (a.val = 0) := by
        intro a
        simp only [Circuit.eval_pi, outC, Equiv.symm_apply_apply]
        split_ifs
        · exact eval_wireCircuit _ _ _
        · exact eval_notWireCircuit _ _ _
        · exact Unbounded.eval_constCircuit (φ := Signature.Hom.id _) _ _ _
      by_cases hi : i.val < n
      · let a₀ : Fin 2 := if x ⟨i.val, hi⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
        constructor
        · refine ⟨a₀, ?_, ?_⟩
          · dsimp only
            rw [heval a₀]
            cases hx : x ⟨i.val, hi⟩ <;> simp [a₀, hi, hx]
          · intro a ha
            rw [heval a] at ha
            cases hx : x ⟨i.val, hi⟩ <;> fin_cases a <;> simp [a₀, hi, hx] at ha ⊢
        · intro a ha
          rw [heval a] at ha
          funext c
          simp only [LayerStack.eval_nil, inputSeqOfBitString, candVec, hi, ↓reduceDIte, ↓reduceIte]
          cases hx : x ⟨i.val, hi⟩ <;> fin_cases a <;> simp [hi, hx] at ha ⊢
      · constructor
        · refine ⟨(⟨0, by decide⟩ : Fin 2), ?_, ?_⟩
          · dsimp only
            rw [heval]
            simp [hi]
          · intro a ha
            rw [heval a] at ha
            fin_cases a <;> simp [hi] at ha ⊢
        · intro a ha
          rw [heval a] at ha
          funext c
          simp [LayerStack.eval_nil, inputSeqOfBitString, candVec, hi]
  | snoc prev layer mode ih =>
    obtain ⟨Dprev, szPrev, hpolyPrev, hCprev⟩ := ih
    let stepSz : ℕ → ℕ := fun n =>
      let S := candCount n prev
      ((n + 1) * (S * (n + 1) * S)) * ((n + 1) * S + 1)
    have hpolyStep : PolynomiallyBounded stepSz := by
      have hS := polynomiallyBounded_candCount prev
      have hN : PolynomiallyBounded (fun n => n + 1) :=
        PolynomiallyBounded.id.add (PolynomiallyBounded.const 1)
      exact (hN.mul ((hS.mul hN).mul hS)).mul ((hN.mul hS).add (PolynomiallyBounded.const 1))
    refine ⟨Dprev + 2, fun n => szPrev n + stepSz n, hpolyPrev.add hpolyStep, fun n => ?_⟩
    obtain ⟨Cprev, hDprev, hSzPrev, hSpecPrev⟩ := hCprev n
    let N := n + 1
    let S := candCount n prev
    let cand := candVec em pe n prev
    let m := N * S
    let allPrevWires : List (Fin m) := List.finRange m
    let stepOut : Fin (N * (S * N * S)) → Circuit Unbounded.signature m 1 := fun outIdx =>
      let outer := finProdFinEquiv.symm outIdx
      let i : Fin N := outer.1
      let p₁ : Fin (S * N) × Fin S := finProdFinEquiv.symm outer.2
      let p₂ : Fin S × Fin N := finProdFinEquiv.symm p₁.1
      let a : Fin S := p₂.1
      let j : Fin N := p₂.2
      let b : Fin S := p₁.2
      if mode = .futureMasked ∧ i.val = 0 then
        if j.val = 0 ∧ b.val = 0 then wireCircuit m (finProdFinEquiv (i, a))
        else Unbounded.constCircuit (Signature.Hom.id _) false
      else if allowedPos mode i j = false then
        Unbounded.constCircuit (Signature.Hom.id _) false
      else
        let negs := allPrevWires.filter fun w =>
          let q := finProdFinEquiv.symm w
          beatsCand layer isRight mode cand i a j b q.1 q.2
        andPosNegCircuit m [finProdFinEquiv (i, a), finProdFinEquiv (j, b)] negs
    let stepC : Circuit Unbounded.signature m (N * (S * N * S)) := Circuit.pi stepOut
    refine ⟨stepC.comp Cprev, ?_, ?_, ?_⟩
    · have hstepD : stepC.depth ≤ 2 := by
        refine Circuit.depth_pi_le _ fun idx => ?_
        dsimp only [stepOut]
        split_ifs
        · simp [wireCircuit]
        · exact le_trans (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) _) (by omega)
        · exact le_trans (Unbounded.depth_constCircuit_le (φ := Signature.Hom.id _) _) (by omega)
        · exact depth_andPosNegCircuit_le _ _ _
      have hcomp := Circuit.depth_comp_le stepC Cprev
      omega
    · rw [Circuit.size_comp, Circuit.size_pi]
      have hstepS : (∑ idx : Fin (N * (S * N * S)), (stepOut idx).size) ≤ stepSz n := by
        calc ∑ idx : Fin (N * (S * N * S)), (stepOut idx).size
            ≤ ∑ _idx : Fin (N * (S * N * S)), (m + 1) := by
              refine Finset.sum_le_sum fun idx _ => ?_
              dsimp only [stepOut]
              split_ifs
              · simp [wireCircuit]
              · simp [Unbounded.size_constCircuit]
              · simp [Unbounded.size_constCircuit]
              · rw [size_andPosNegCircuit]
                exact Nat.add_le_add_right
                  ((List.length_filter_le _ allPrevWires).trans_eq List.length_finRange) 1
          _ = (N * (S * N * S)) * (m + 1) := by simp
          _ = stepSz n := rfl
      exact Nat.add_le_add hSzPrev hstepS
    · intro x i
      set prevOut := prev.eval wt (inputSeqOfBitString em pe x)
      have hprevEx : ∀ k : Fin N, ∃! c : Fin S,
          Cprev.eval Unbounded.interpretation x (finProdFinEquiv (k, c)) = true :=
        fun k => (hSpecPrev x k).1
      choose act hact_true hact_uniq using hprevEx
      have hact_iff : ∀ k : Fin N, ∀ c : Fin S,
          Cprev.eval Unbounded.interpretation x (finProdFinEquiv (k, c)) = true ↔ c = act k :=
        fun k c => ⟨fun hc => hact_uniq k c hc, fun hc => hc ▸ hact_true k⟩
      have hact_val : ∀ k : Fin N, prevOut k = cand k (act k) :=
        fun k => (hSpecPrev x k).2 (act k) (hact_true k)
      have hSpos : 0 < S := candCount_pos prev n
      by_cases hEmpty : mode = .futureMasked ∧ i.val = 0
      · let a₀ : Fin (S * N * S) :=
          finProdFinEquiv (finProdFinEquiv (act i, ⟨0, Nat.succ_pos n⟩), ⟨0, hSpos⟩)
        have hstepEval : ∀ idx : Fin (S * N * S),
            (stepC.comp Cprev).eval Unbounded.interpretation x (finProdFinEquiv (i, idx)) = true ↔
              idx = a₀ := by
          intro idx
          simp only [stepC, Circuit.eval_comp, Circuit.eval_pi, stepOut, Equiv.symm_apply_apply,
            hEmpty, and_self, ↓reduceIte]
          set p₁ := finProdFinEquiv.symm idx
          set p₂ := finProdFinEquiv.symm p₁.1
          split_ifs with hjb
          · rw [eval_wireCircuit, hact_iff]
            constructor
            · intro ha
              have hp₂ : p₂ = (act i, ⟨0, Nat.succ_pos n⟩) :=
                Prod.ext ha (Fin.ext hjb.1)
              have hp₁ : p₁ = (finProdFinEquiv (act i, ⟨0, Nat.succ_pos n⟩), ⟨0, hSpos⟩) := by
                refine Prod.ext ?_ (Fin.ext hjb.2)
                rw [← hp₂, Equiv.apply_symm_apply]
              have hidx : idx = a₀ := by
                dsimp only [a₀]
                rw [← hp₁, Equiv.apply_symm_apply]
              exact hidx
            · rintro rfl
              simp only [p₁, p₂, a₀, Equiv.symm_apply_apply]
          · simp only [Unbounded.eval_constCircuit, Bool.false_eq_true, false_iff]
            rintro rfl
            exact hjb ⟨by simp only [p₁, p₂, a₀, Equiv.symm_apply_apply],
              by simp only [p₁, a₀, Equiv.symm_apply_apply]⟩
        constructor
        · refine ⟨a₀, (hstepEval a₀).mpr rfl, fun idx hidx => (hstepEval idx).mp hidx⟩
        · intro idx hidx
          obtain rfl := (hstepEval idx).mp hidx
          rcases hEmpty with ⟨rfl, hi0⟩
          rw [LayerStack.eval_snoc]
          change layer.eval wt .futureMasked prevOut i = _
          simp only [AttentionLayer.eval_futureMasked, candVec, a₀,
            Equiv.symm_apply_apply, hi0, and_self, ↓reduceIte, hact_val i]
          congr 1; congr 1
          funext c
          exact Finset.sum_eq_zero fun j _ => absurd j.isLt (by omega)
      · have hwin : ∃ j₀ : Fin N, allowedPos mode i j₀ = true ∧
            (∀ j' : Fin N, allowedPos mode i j' = true →
              layer.score (prevOut i) (prevOut j') ≤ layer.score (prevOut i) (prevOut j₀)) ∧
            (∀ j' : Fin N, allowedPos mode i j' = true →
              (if isRight then j₀.val < j'.val else j'.val < j₀.val) →
              layer.score (prevOut i) (prevOut j') < layer.score (prevOut i) (prevOut j₀)) ∧
            layer.eval wt mode prevOut i = layer.C.eval (appendVec (prevOut i) (prevOut j₀)) := by
          cases mode with
          | unmasked =>
            cases isRight with
            | false =>
              obtain ⟨j₀, ⟨hm, hl⟩, _⟩ := existsUnique_leftmost_max (Nat.succ_pos n)
                (fun j => layer.score (prevOut i) (prevOut j))
              refine ⟨j₀, rfl, fun j' _ => hm j', fun j' _ hj => hl j' hj, ?_⟩
              simp only [AttentionLayer.eval_unmasked, wt, Bool.false_eq_true, ↓reduceIte]
              rw [sum_uhaLeft_smul _ prevOut j₀ hm hl]
            | true =>
              obtain ⟨j₀, ⟨hm, hr⟩, _⟩ := existsUnique_rightmost_max (Nat.succ_pos n)
                (fun j => layer.score (prevOut i) (prevOut j))
              refine ⟨j₀, rfl, fun j' _ => hm j', fun j' _ hj => hr j' hj, ?_⟩
              simp only [AttentionLayer.eval_unmasked, wt, ↓reduceIte]
              rw [sum_uhaRight_smul _ prevOut j₀ hm hr]
          | futureMasked =>
            have hipos : 0 < i.val := by
              by_contra h0; exact hEmpty ⟨rfl, by omega⟩
            cases isRight with
            | false =>
              obtain ⟨j₀, ⟨hm, hl⟩, _⟩ := existsUnique_leftmost_max hipos
                (fun j : Fin i.val =>
                  layer.score (prevOut i) (prevOut ⟨j.val, j.isLt.trans i.isLt⟩))
              let jStar : Fin N := ⟨j₀.val, j₀.isLt.trans i.isLt⟩
              refine ⟨jStar, by simp [allowedPos, jStar, j₀.isLt],
                fun j' hj' => by
                  have hjlt : j'.val < i.val := by simpa [allowedPos] using hj'
                  exact hm ⟨j'.val, hjlt⟩,
                fun j' hj' hlt => by
                  have hjlt : j'.val < i.val := by simpa [allowedPos] using hj'
                  exact hl ⟨j'.val, hjlt⟩ hlt, ?_⟩
              simp only [AttentionLayer.eval_futureMasked, wt, Bool.false_eq_true, ↓reduceIte]
              rw [sum_uhaLeft_smul _ (fun j : Fin i.val => prevOut ⟨j.val, j.isLt.trans i.isLt⟩)
                j₀ hm hl]
            | true =>
              obtain ⟨j₀, ⟨hm, hr⟩, _⟩ := existsUnique_rightmost_max hipos
                (fun j : Fin i.val =>
                  layer.score (prevOut i) (prevOut ⟨j.val, j.isLt.trans i.isLt⟩))
              let jStar : Fin N := ⟨j₀.val, j₀.isLt.trans i.isLt⟩
              refine ⟨jStar, by simp [allowedPos, jStar, j₀.isLt],
                fun j' hj' => by
                  have hjlt : j'.val < i.val := by simpa [allowedPos] using hj'
                  exact hm ⟨j'.val, hjlt⟩,
                fun j' hj' hgt => by
                  have hjlt : j'.val < i.val := by simpa [allowedPos] using hj'
                  exact hr ⟨j'.val, hjlt⟩ hgt, ?_⟩
              simp only [AttentionLayer.eval_futureMasked, wt, ↓reduceIte]
              rw [sum_uhaRight_smul _ (fun j : Fin i.val => prevOut ⟨j.val, j.isLt.trans i.isLt⟩)
                j₀ hm hr]
        obtain ⟨j₀, hj₀_allow, hj₀_max, hj₀_tie, hj₀_eval⟩ := hwin
        let a₀ : Fin (S * N * S) :=
          finProdFinEquiv (finProdFinEquiv (act i, j₀), act j₀)
        have hstepEval : ∀ idx : Fin (S * N * S),
            (stepC.comp Cprev).eval Unbounded.interpretation x (finProdFinEquiv (i, idx)) = true ↔
              idx = a₀ := by
          intro idx
          simp only [stepC, Circuit.eval_comp, Circuit.eval_pi, stepOut, Equiv.symm_apply_apply,
            hEmpty, ↓reduceIte]
          set p₁ := finProdFinEquiv.symm idx
          set p₂ := finProdFinEquiv.symm p₁.1
          split_ifs with hall
          · simp only [Unbounded.eval_constCircuit, Bool.false_eq_true, false_iff]
            rintro rfl
            have : allowedPos mode i j₀ = false := by
              simp only [p₁, p₂, a₀, Equiv.symm_apply_apply] at hall
              exact hall
            rw [hj₀_allow] at this
            exact Bool.noConfusion this
          · have hj_allow : allowedPos mode i p₂.2 = true := by
              cases h : allowedPos mode i p₂.2
              · exact absurd h hall
              · rfl
            rw [eval_andPosNegCircuit, decide_eq_true_eq]
            constructor
            · rintro ⟨hpos, hneg⟩
              have ha : p₂.1 = act i := (hact_iff i p₂.1).mp (hpos _ (by simp))
              have hb : p₁.2 = act p₂.2 := (hact_iff p₂.2 p₁.2).mp (hpos _ (by simp))
              have hj_eq : p₂.2 = j₀ := by
                by_contra hne
                have hbeat :
                    beatsCand layer isRight mode cand i p₂.1 p₂.2 p₁.2 j₀ (act j₀) = true := by
                  simp only [beatsCand, hj₀_allow, Bool.true_and, decide_eq_true_eq]
                  rw [ha, hb, ← hact_val i, ← hact_val p₂.2, ← hact_val j₀]
                  have hle := hj₀_max p₂.2 hj_allow
                  rcases lt_or_eq_of_le hle with hlt | heq
                  · exact Or.inl hlt
                  · refine Or.inr ⟨heq.symm, ?_⟩
                    have hval_ne : p₂.2.val ≠ j₀.val := fun hv => hne (Fin.ext hv)
                    cases isRight with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rcases lt_or_gt_of_ne hval_ne with hlt' | hgt'
                      · exact absurd heq (ne_of_lt (hj₀_tie p₂.2 hj_allow hlt'))
                      · exact hgt'
                    | true =>
                      simp only [↓reduceIte]
                      rcases lt_or_gt_of_ne hval_ne with hlt' | hgt'
                      · exact hlt'
                      · exact absurd heq (ne_of_lt (hj₀_tie p₂.2 hj_allow hgt'))
                have hmem : finProdFinEquiv (j₀, act j₀) ∈ allPrevWires.filter (fun w =>
                    let q := finProdFinEquiv.symm w
                    beatsCand layer isRight mode cand i p₂.1 p₂.2 p₁.2 q.1 q.2) := by
                  rw [List.mem_filter]
                  exact ⟨List.mem_finRange _, by simpa using hbeat⟩
                have hfalse := hneg _ hmem
                have htrue := hact_true j₀
                rw [htrue] at hfalse
                exact Bool.noConfusion hfalse
              have hp₂ : p₂ = (act i, j₀) := Prod.ext ha hj_eq
              have hp₁ : p₁ = (finProdFinEquiv (act i, j₀), act j₀) := by
                refine Prod.ext ?_ (by rw [hb, hj_eq])
                rw [← hp₂, Equiv.apply_symm_apply]
              dsimp only [a₀]
              rw [← hp₁, Equiv.apply_symm_apply]
            · rintro rfl
              have hp₂1 : p₂.1 = act i := by simp only [p₁, p₂, a₀, Equiv.symm_apply_apply]
              have hp₂2 : p₂.2 = j₀ := by simp only [p₁, p₂, a₀, Equiv.symm_apply_apply]
              have hp₁2 : p₁.2 = act j₀ := by simp only [p₁, a₀, Equiv.symm_apply_apply]
              rw [hp₂1, hp₂2, hp₁2]
              refine ⟨?_, ?_⟩
              · intro w hw
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
                rcases hw with rfl | rfl
                · exact hact_true i
                · exact hact_true j₀
              · intro w hw
                rw [List.mem_filter] at hw
                by_contra hne
                have hwt : Cprev.eval Unbounded.interpretation x w = true := by
                  cases h : Cprev.eval Unbounded.interpretation x w
                  · exact absurd h hne
                  · rfl
                set q := finProdFinEquiv.symm w
                have hq_eq : finProdFinEquiv q = w := Equiv.apply_symm_apply _ _
                rw [← hq_eq] at hwt
                have hqb : q.2 = act q.1 := (hact_iff q.1 q.2).mp hwt
                have hbeat := hw.2
                simp only [beatsCand, Bool.and_eq_true, decide_eq_true_eq] at hbeat
                rw [hqb, ← hact_val i, ← hact_val j₀, ← hact_val q.1] at hbeat
                rcases hbeat.2 with hlt | ⟨heq, htie⟩
                · exact not_le_of_gt hlt (hj₀_max q.1 hbeat.1)
                · exact (ne_of_lt (hj₀_tie q.1 hbeat.1 htie)) heq
        constructor
        · refine ⟨a₀, (hstepEval a₀).mpr rfl, fun idx hidx => (hstepEval idx).mp hidx⟩
        · intro idx hidx
          obtain rfl := (hstepEval idx).mp hidx
          rw [LayerStack.eval_snoc]
          change layer.eval wt mode prevOut i = _
          rw [hj₀_eval]
          simp only [candVec, a₀, Equiv.symm_apply_apply, hEmpty, ↓reduceIte,
            hact_val i, hact_val j₀]
          rfl

/-- **Theorem 1 (`main.tex:468-513`), upper bound (general mixed-masking UHAT)**:
Every language over `Bool` recognized by a UHAT (with arbitrary PEs, any masking modes, leftmost
or rightmost tie-breaking) belongs to `Cslib.Circuits.Boolean.AC0`. -/
theorem mixedUHAT_PE_subset_AC0 {d s : ℕ} (T : Transformer Bool d s) (isRight : Bool) :
    let wt : WeightNormalizer :=
      fun {k} => if isRight then uhaRight (n := k) else uhaLeft (n := k)
    T.accepts wt ∈ AC0 := by
  classical
  intro wt
  obtain ⟨D, sz, hpoly, hC⟩ := eval_stack_uhat_ac0 T.tokenEm T.pe isRight T.layers
  rw [AC0, ConstDepth.mem_iff]
  refine ⟨D + 1, fun n => sz n + 1, hpoly.add (PolynomiallyBounded.const 1), fun n => ?_⟩
  obtain ⟨C, hD, hSz, hSpec⟩ := hC n
  let S := candCount n T.layers
  let accIndices : List (Fin ((n + 1) * S)) :=
    (List.finRange S).filterMap fun a =>
      if 0 < dot T.acceptVec (candVec T.tokenEm T.pe n T.layers (Fin.last n) a) then
        some (finProdFinEquiv (Fin.last n, a))
      else none
  let outC := (orListCircuit ((n + 1) * S) accIndices).comp C
  refine ⟨outC, ?_, ?_, ?_⟩
  · intro x
    funext j
    fin_cases j
    simp only [outC, Circuit.eval_comp, eval_orListCircuit, single_apply]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Language.slice_eq_true_iff]
    obtain ⟨a₀, ha₀_true, ha₀_uniq⟩ := (hSpec x (Fin.last n)).1
    have hval := (hSpec x (Fin.last n)).2 a₀ ha₀_true
    have hin : T.eval wt (List.ofFn x) (Fin.last (List.ofFn x).length) =
        T.layers.eval wt (inputSeqOfBitString T.tokenEm T.pe x) (Fin.last n) := by
      have hfin : Fin.cast (congrArg (· + 1) (List.length_ofFn (f := x)))
          (Fin.last (List.ofFn x).length) = Fin.last n := Fin.ext (by simp)
      rw [Transformer.eval_eq_layers, eval_stack_cast_eq (List.length_ofFn (f := x)) wt T.layers _ _
        (fun i => congrFun (inputSeq_ofFn_eq T x) i) (Fin.last _), hfin]
    change (∃ w ∈ accIndices, C.eval Unbounded.interpretation x w = true) ↔
      0 < dot T.acceptVec (T.eval wt (List.ofFn x) (Fin.last (List.ofFn x).length))
    rw [hin, hval]
    constructor
    · rintro ⟨w, hw, hCx⟩
      simp only [accIndices, List.mem_filterMap, List.mem_finRange, true_and] at hw
      obtain ⟨a, ha⟩ := hw
      split_ifs at ha with hpos
      obtain rfl := Option.some.inj ha
      have ha_eq : a = a₀ := ha₀_uniq a hCx
      rwa [← ha_eq]
    · intro hpos
      refine ⟨finProdFinEquiv (Fin.last n, a₀), ?_, ha₀_true⟩
      simp only [accIndices, List.mem_filterMap, List.mem_finRange, true_and]
      exact ⟨a₀, by simp [hpos]⟩
  · dsimp only [outC]
    have hcomp := Circuit.depth_comp_le (orListCircuit ((n + 1) * S) accIndices) C
    rw [depth_orListCircuit] at hcomp
    omega
  · dsimp only [outC]
    rw [Circuit.size_comp, size_orListCircuit]
    exact Nat.add_le_add_right hSz 1

/-- **Theorem 1 (`main.tex:468-513`), `UHAT_PE ⊆ AC0`**. -/
theorem uhat_PE_subset_AC0 {L : Language Bool} (h : InUHAT_PE L) : L ∈ AC0 := by
  obtain ⟨_, _, T, _, rfl⟩ := h
  exact mixedUHAT_PE_subset_AC0 T false

/-- `PARITY ∉ UHAT_PE` (`main.tex:512-513`). -/
theorem parity_notMem_uhat_PE : ¬ InUHAT_PE parityLang := by
  intro h
  have hAC0 : parityLang ∈ AC0 := uhat_PE_subset_AC0 h
  rw [parityLang_eq_compl_cslib] at hAC0
  have hcompl : (_root_.Language.ofSlices Cslib.parity)ᶜᶜ ∈ AC0 :=
    ConstDepth.compl (Signature.Hom.id _) hAC0
  rw [compl_compl] at hcompl
  exact parity_notMem_AC0 hcompl

/-- `MAJ ∉ UHAT_PE` (`main.tex:512-513`). -/
theorem majority_notMem_uhat_PE : ¬ InUHAT_PE majorityLang := by
  intro h
  have hAC0 : majorityLang ∈ AC0 := uhat_PE_subset_AC0 h
  rw [majorityLang_eq_cslib] at hAC0
  exact majority_notMem_AC0 hAC0

theorem inputSeqOfBitString_eq_add {d n : ℕ} (em : Option Bool → Fin d → ℝ)
    (pe : PositionEmbedding d) (x : BitString n) (i : Fin (n + 1)) (c : Fin d) :
    inputSeqOfBitString em pe x i c =
      em (if h : i.val < n then some (x ⟨i.val, h⟩) else none) c + pe i.val (n + 1) c := rfl

end Papers.arxiv_2509_24024
