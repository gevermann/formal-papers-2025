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

public import Papers.arxiv_2506_09455.NeuronMerging

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CORA Abstraction Proof Rules and Abstraction-Refinement Algorithm

This module formalizes the modular proof calculus (`fig:absproofrule`, `fig:CORArule`) and
Algorithm 1 (`alg:verify-then-prove-once`) from Sections 3 and 5.2 of Yizhak Yisrael Elboher,
Omri Isac, Guy Katz, Tobias Ladner, and Haoze Wu, *Abstraction-Based Proof Production in Formal
Verification of Neural Networks* (`arXiv:2506.09455`), together with a concrete counterexample
and sharp repairs for the literal `base-abs` premise in Figure 2.

## Main definitions

* `Papers.arxiv_2506_09455.CoraJudgment` and `Papers.arxiv_2506_09455.CoraProof`: an
  inductive proof calculus formalizing `triv-abs`, repaired `base-abs`, `l_k-abs` (for all hidden
  layers `k ∈ {1, …, L - 1}`), `CORA-L`, and `abs-proof`.
* `Papers.arxiv_2506_09455.coraProof_of_mergeAtIBP` and `coraProof_of_sequentialIBP`:
  constructive CORA over-approximation proof generators (`prove-over-approximation`).
* `Papers.arxiv_2506_09455.VerifyOutcome`, `AlgOutcome`, and `verifyThenProveOnce`: bounded-step
  formalization of Algorithm 1 (`alg:verify-then-prove-once`).

## Main results

* `Papers.arxiv_2506_09455.counterexample_baseAbs_literal`: concrete ReLU DNN counterexample
  showing that `x ∈ P ⊆ Î₁` alone does not imply `f̂₀(x) ⊆ f̂₁(x)` when `0 ∉ Î₁`.
* `Papers.arxiv_2506_09455.baseAbs_of_zero_mem` and `baseAbs_inputBox`: sharp repairs of
  `base-abs` under (i) `0 ∈ Î₁` and (ii) input-hyperrectangle over-approximation `P ⊆ I₀`.
* `Papers.arxiv_2506_09455.CoraProof.sound`: soundness of the complete CORA + `abs-proof`
  calculus.
* `Papers.arxiv_2506_09455.verifyThenProveOnce_sound`: soundness of Algorithm 1 (even when the
  underlying `verify`, `abstract`, and `refine` procedures are untrusted).
* `Papers.arxiv_2506_09455.verifyThenProveOnce_terminates_of_exact_refinement`: termination and
  decision completeness of Algorithm 1 when iterative refinement reaches the exact abstraction.
-/

public section

namespace Papers.arxiv_2506_09455

open Matrix

/-! ### Repaired `base-abs` and Case-1 Counterexample (`fig:CORArule`, `main.tex:578–588`) -/

/-- **Repaired `base-abs` (Bias-Error Form)**: replacing layer 1's trivial error `{0}` with an
error set `I₁` satisfies `∀ x, f̂₀(x) ⊆ f̂₁(x)` whenever `0 ∈ I₁`. -/
theorem baseAbs_of_zero_mem {L n₀ n₁ n₂ : ℕ} (l₁ : Layer n₀ n₁) (rest : DNN L n₁ n₂)
    (I₁ : Set (Fin n₁ → ℝ)) (h0 : (0 : Fin n₁ → ℝ) ∈ I₁) :
    let f := DNN.cons l₁ rest
    let g₁ : AbstractDNN (L + 1) n₀ n₂ :=
      .cons ⟨l₁.weight, l₁.bias, I₁, l₁.act⟩ rest.toAbstract
    ∀ x : Fin n₀ → ℝ, f.toAbstract.eval x ⊆ g₁.eval x := by
  intro f g₁ x
  simp only [f, g₁, DNN.toAbstract_cons, AbstractDNN.eval_cons]
  refine rest.toAbstract.evalSet_mono ?_
  refine AbstractLayer.evalSet_mono_errBound
    l₁.toAbstract_weight l₁.toAbstract_bias l₁.toAbstract_act ?_ {x}
  rw [l₁.toAbstract_errBound, Set.singleton_subset_iff]
  exact h0

/-- **Repaired `base-abs` (Input-Bounding-Box Form)**: if `P ⊆ I₀` for a hyperrectangle `I₀`,
then every `x ∈ P` satisfies `f̂₀(x) ⊆ f̂₀(I₀)`. -/
theorem baseAbs_inputBox {L nIn nOut : ℕ} (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (I₀ : Box nIn) (hPI : P ⊆ (I₀ : Set (Fin nIn → ℝ))) :
    ∀ x ∈ P, f.toAbstract.eval x ⊆ f.toAbstract.evalSet (I₀ : Set (Fin nIn → ℝ)) := by
  intro x hx
  rw [AbstractDNN.eval_eq_evalSet]
  exact f.toAbstract.evalSet_mono (Set.singleton_subset_iff.mpr (hPI hx))

/-- **Counterexample 3 to Literal `base-abs` (`fig:CORArule`, `main.tex:578–588`)**:
on a genuine 1-layer ReLU DNN `f : DNN 1 1 1` and non-degenerate hyperrectangle `P = [1, 2]`,
setting layer 1's bias-error set `Î₁ := P` satisfies the literal premise `P ⊆ Î₁` yet violates
`f̂₀(x) ⊆ f̂₁(x)` for every `x ∈ P` and breaks `unsat(f̂₁) → unsat(f̂₀)`. -/
theorem counterexample_baseAbs_literal :
    ∃ (l₁ : Layer 1 1) (P : Box 1) (Q : Set (Fin 1 → ℝ)),
      Monotone l₁.act ∧
      let f : DNN 1 1 1 := .cons l₁ .nil
      let g₁ : AbstractDNN 1 1 1 := .cons ⟨l₁.weight, l₁.bias, (P : Set _), l₁.act⟩ .nil
      (P : Set (Fin 1 → ℝ)) ⊆ (P : Set (Fin 1 → ℝ)) ∧
      (∀ x ∈ P, ¬ (f.toAbstract.eval x ⊆ g₁.eval x)) ∧
      g₁.Unsat (P : Set _) Q ∧ ¬ f.toAbstract.Unsat (P : Set _) Q := by
  let l₁ : Layer 1 1 := ⟨Matrix.of fun _ _ ↦ (1 : ℝ), 0, relu⟩
  let P : Box 1 := ⟨fun _ ↦ 1, fun _ ↦ 2, fun _ ↦ by norm_num⟩
  let Q : Set (Fin 1 → ℝ) := {y | y 0 ≤ (3 / 2 : ℝ)}
  refine ⟨l₁, P, Q, relu_monotone, Set.Subset.rfl, ?_, ?_, ?_⟩
  · intro x hx hsub
    have hxlo : 1 ≤ x 0 := hx.1 0
    have hfx : (fun _ : Fin 1 ↦ x 0) ∈ (DNN.cons l₁ .nil).toAbstract.eval x := by
      rw [DNN.toAbstract_eval, Set.mem_singleton_iff]
      funext i
      rw [Fin.eq_zero i]
      simp only [DNN.eval_cons, DNN.eval_nil, Layer.eval_apply, l₁, relu_eq, mulVec, dotProduct,
        Matrix.of_apply, Pi.zero_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, one_mul, add_zero]
      exact (max_eq_right (by linarith)).symm
    have hg₁ := hsub hfx
    simp only [AbstractDNN.eval_cons, AbstractDNN.evalSet_nil, AbstractLayer.mem_evalSet_iff] at hg₁
    rcases hg₁ with ⟨x', hx', e, he, heq⟩
    rw [Set.mem_singleton_iff] at hx'
    rcases hx' with rfl
    have helo : 1 ≤ e 0 := he.1 0
    have h0 := congrFun heq 0
    simp only [applyAct_apply, l₁, relu_eq, mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      add_zero] at h0
    rw [max_eq_right (by linarith)] at h0
    linarith
  · rw [AbstractDNN.unsat_iff]
    intro x hx
    ext y
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hy hyQ
    simp only [AbstractDNN.eval_cons, AbstractDNN.evalSet_nil, AbstractLayer.mem_evalSet_iff] at hy
    rcases hy with ⟨x', hx', e, he, rfl⟩
    rw [Set.mem_singleton_iff] at hx'
    subst x'
    have hxlo : 1 ≤ x 0 := hx.1 0
    have helo : 1 ≤ e 0 := he.1 0
    have hle : applyAct l₁.act (l₁.weight *ᵥ x + l₁.bias + e) 0 ≤ (3 / 2 : ℝ) := hyQ
    simp only [applyAct_apply, l₁, relu_eq, mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul,
      add_zero] at hle
    rw [max_eq_right (by linarith)] at hle
    linarith
  · intro hunsat
    rw [AbstractDNN.unsat_iff] at hunsat
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    have hx₀ : x₀ ∈ P := ⟨fun _ ↦ le_rfl, fun _ ↦ by norm_num⟩
    have hmem : (fun _ : Fin 1 ↦ (1 : ℝ)) ∈ (DNN.cons l₁ .nil).toAbstract.eval x₀ ∩ Q := by
      refine ⟨?_, by change (1 : ℝ) ≤ 3 / 2; norm_num⟩
      rw [DNN.toAbstract_eval, Set.mem_singleton_iff]
      funext i
      rw [Fin.eq_zero i]
      simp [DNN.eval_cons, DNN.eval_nil, Layer.eval_apply, l₁, relu_eq, mulVec, dotProduct, x₀]
    rw [hunsat x₀ hx₀] at hmem
    exact hmem

/-! ### Formal CORA + `abs-proof` Inductive Proof System (`fig:absproofrule`, `fig:CORArule`) -/

/-- Judgments of the abstraction-based verification proof calculus (`fig:absproofrule`,
`fig:CORArule`). -/
inductive CoraJudgment (L nIn nOut : ℕ) : Type
  | mem (f : DNN L nIn nOut) (g : AbstractDNN L nIn nOut) (P : Set (Fin nIn → ℝ))
  | subset (g₁ g₂ : AbstractDNN L nIn nOut) (P : Set (Fin nIn → ℝ))
  | overApprox (f : DNN L nIn nOut) (g : AbstractDNN L nIn nOut)
      (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
  | unsatAbs (g : AbstractDNN L nIn nOut) (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
  | unsat (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))

namespace CoraJudgment

/-- Semantic truth of a `CoraJudgment`. Exposed so `CoraProof.sound` reduces directly to the
underlying verification judgment (`DNN.Unsat`, `AbstractDNN.OverApprox`, etc.). -/
@[expose]
def Holds {L nIn nOut : ℕ} : CoraJudgment L nIn nOut → Prop
  | .mem f g P => ∀ x ∈ P, f.eval x ∈ g.eval x
  | .subset g₁ g₂ P => ∀ x ∈ P, g₁.eval x ⊆ g₂.eval x
  | .overApprox f g P Q => AbstractDNN.OverApprox f g P Q
  | .unsatAbs g P Q => g.Unsat P Q
  | .unsat f P Q => f.Unsat P Q

end CoraJudgment

/-- Inductive proof derivations for the modular abstraction-based DNN verification calculus
(`fig:absproofrule` and `fig:CORArule`). -/
inductive CoraProof : {L nIn nOut : ℕ} → CoraJudgment L nIn nOut → Type
  /-- `triv-abs` (`fig:CORArule`): `∀ x ∈ P, f(x) ∈ f̂₀(x)`. -/
  | trivAbs {L nIn nOut : ℕ} (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ)) :
      CoraProof (.mem f f.toAbstract P)
  /-- Repaired `base-abs` (`fig:CORArule`): widening layer-1 bias error with `0 ∈ I₁` gives
  `∀ x ∈ P, f̂₀(x) ⊆ f̂₁(x)`. -/
  | baseAbsZero {L n₀ n₁ n₂ : ℕ} (l₁ : Layer n₀ n₁) (rest : DNN L n₁ n₂)
      (I₁ : Set (Fin n₁ → ℝ)) (h0 : (0 : Fin n₁ → ℝ) ∈ I₁) (P : Set (Fin n₀ → ℝ)) :
      CoraProof (.subset (DNN.cons l₁ rest).toAbstract
        (.cons ⟨l₁.weight, l₁.bias, I₁, l₁.act⟩ rest.toAbstract) P)
  /-- `l_k-abs` (`fig:CORArule`, fresh-layer form for all hidden layers `k ∈ {1, …, L - 1}`):
  merges bucket `B` at layer `k` when `Î_{k+1} = {0}` and `ℋ̂_k(P) ⊆ I`. -/
  | layerMergeAbs {L nIn nOut : ℕ} (g : AbstractDNN (L + 2) nIn nOut)
      (P : Set (Fin nIn → ℝ)) (k : Fin (L + 1))
      (B : Finset (Fin (g.width k.castSucc.succ)))
      (I : Set (Fin (g.width k.castSucc.succ) → ℝ))
      (h0 : g.layerErrBoundAt k.succ = {0})
      (hI : g.evalHiddenSet P k.castSucc.succ ⊆ I) :
      CoraProof (.subset g (g.mergeAt k B I) P)
  /-- Accumulating `l_k-abs`: merges bucket `B` at layer `k` adding to existing `Î_{k+1}`
  whenever `ℋ̂_k(P) ⊆ I`. -/
  | layerMergeAccumAbs {L nIn nOut : ℕ} (g : AbstractDNN (L + 2) nIn nOut)
      (P : Set (Fin nIn → ℝ)) (k : Fin (L + 1))
      (B : Finset (Fin (g.width k.castSucc.succ)))
      (I : Set (Fin (g.width k.castSucc.succ) → ℝ))
      (hI : g.evalHiddenSet P k.castSucc.succ ⊆ I) :
      CoraProof (.subset g (g.mergeAtAccum k B I) P)
  /-- Hyperrectangle IBP `l_k-abs`: merges bucket `B` at layer `k` of a monotone `BoxAbstractDNN`
  using its computed IBP hidden box. -/
  | layerMergeIBPAbs {L nIn nOut : ℕ} (g : BoxAbstractDNN (L + 2) nIn nOut)
      (hact : g.AllMonotone) (P : Box nIn) (k : Fin (L + 1))
      (B : Finset (Fin (g.width k.castSucc.succ)))
      (h0 : g.layerErrBoxAt k.succ = Box.zero _) :
      CoraProof (.subset g.toAbstractDNN
        (g.mergeAtIBP k B (g.ibpHiddenBox hact P k.castSucc.succ)).toAbstractDNN
        (P : Set (Fin nIn → ℝ)))
  /-- Sequential IBP CORA abstraction across all hidden layers of a monotone `BoxAbstractDNN`. -/
  | sequentialIBPAbs {L nIn nOut : ℕ} (g : BoxAbstractDNN L nIn nOut)
      (hact : g.AllMonotone) (P : Box nIn) (buckets : SequentialBuckets g) :
      CoraProof (.subset g.toAbstractDNN
        (coraSequentialIBP hact P buckets).toAbstractDNN (P : Set (Fin nIn → ℝ)))
  /-- Reflexivity of abstract inclusion. -/
  | subsetRefl {L nIn nOut : ℕ} (g : AbstractDNN L nIn nOut) (P : Set (Fin nIn → ℝ)) :
      CoraProof (.subset g g P)
  /-- Transitivity of abstract inclusion, chaining `f̂₀ ⊆ f̂₁ ⊆ … ⊆ f̂_L`. -/
  | subsetTrans {L nIn nOut : ℕ} {g₁ g₂ g₃ : AbstractDNN L nIn nOut} {P : Set (Fin nIn → ℝ)}
      (h₁₂ : CoraProof (.subset g₁ g₂ P)) (h₂₃ : CoraProof (.subset g₂ g₃ P)) :
      CoraProof (.subset g₁ g₃ P)
  /-- `CORA-L` (`fig:CORArule`): concludes `unsat(f̂) → unsat(f)` from `f(x) ∈ f̂₀(x)` and a
  chained inclusion proof `f̂₀(x) ⊆ f̂(x)`. -/
  | coraL {L nIn nOut : ℕ} {f : DNN L nIn nOut} {g₀ g : AbstractDNN L nIn nOut}
      {P : Set (Fin nIn → ℝ)} (Q : Set (Fin nOut → ℝ))
      (hmem : CoraProof (.mem f g₀ P)) (hsub : CoraProof (.subset g₀ g P)) :
      CoraProof (.overApprox f g P Q)
  /-- Abstract verification proof leaf (`verify-with-proofs`, e.g., Marabou proof tree). -/
  | verifyAbs {L nIn nOut : ℕ} {g : AbstractDNN L nIn nOut} {P : Set (Fin nIn → ℝ)}
      {Q : Set (Fin nOut → ℝ)} (hunsat : g.Unsat P Q) :
      CoraProof (.unsatAbs g P Q)
  /-- `abs-proof` (`fig:absproofrule`): combines an over-approximation proof and an abstract
  unsatisfiability proof to conclude `unsat(⟨f, P, Q⟩)`. -/
  | absProof {L nIn nOut : ℕ} {f : DNN L nIn nOut} {g : AbstractDNN L nIn nOut}
      {P : Set (Fin nIn → ℝ)} {Q : Set (Fin nOut → ℝ)}
      (hOver : CoraProof (.overApprox f g P Q)) (hAbs : CoraProof (.unsatAbs g P Q)) :
      CoraProof (.unsat f P Q)

namespace CoraProof

/-- **Soundness of the CORA + `abs-proof` Calculus**: every derivable `CoraProof` witnesses the
semantic truth of its judgment. -/
theorem sound {L nIn nOut : ℕ} {J : CoraJudgment L nIn nOut} (π : CoraProof J) : J.Holds := by
  induction π with
  | trivAbs f P =>
    intro x _
    exact f.eval_mem_toAbstract x
  | baseAbsZero l₁ rest I₁ h0 P =>
    intro x _
    exact baseAbs_of_zero_mem l₁ rest I₁ h0 x
  | layerMergeAbs g P k B I h0 hI =>
    exact (cor_abstraction_correctness_fresh g P ∅ k B I h0 hI).1
  | layerMergeAccumAbs g P k B I hI =>
    exact (cor_abstraction_correctness_accum g P ∅ k B I hI).1
  | layerMergeIBPAbs g hact P k B h0 =>
    exact g.mergeAtIBP_of_ibpHiddenBox_subset hact P k B h0
  | sequentialIBPAbs g hact P buckets =>
    exact coraSequentialIBP_subset hact P buckets
  | subsetRefl g P =>
    intro x _
    exact Set.Subset.rfl
  | subsetTrans _ _ ih₁₂ ih₂₃ =>
    intro x hx
    exact (ih₁₂ x hx).trans (ih₂₃ x hx)
  | coraL Q _ _ ihMem ihSub =>
    exact AbstractDNN.overApprox_of_mem (fun x hx ↦ ihSub x hx (ihMem x hx))
  | verifyAbs hunsat =>
    exact hunsat
  | absProof _ _ ihOver ihAbs =>
    exact abs_proof_sound ihOver ihAbs

end CoraProof

/-- A finite chain of step-by-step abstract inclusion proofs `g₀ ⊆ g₁ ⊆ … ⊆ g_m`, modeling the
multi-premise `CORA-L` rule in `fig:CORArule`. -/
inductive CoraChain {L nIn nOut : ℕ} (P : Set (Fin nIn → ℝ)) :
    AbstractDNN L nIn nOut → AbstractDNN L nIn nOut → Type
  | nil (g : AbstractDNN L nIn nOut) : CoraChain P g g
  | cons {g₁ g₂ g₃ : AbstractDNN L nIn nOut}
      (step : CoraProof (.subset g₁ g₂ P)) (rest : CoraChain P g₂ g₃) :
      CoraChain P g₁ g₃

/-- Collapse a `CoraChain` into a single `CoraProof (.subset g₀ g P)`. -/
def CoraChain.toSubsetProof {L nIn nOut : ℕ} {P : Set (Fin nIn → ℝ)}
    {g₀ g : AbstractDNN L nIn nOut} : CoraChain P g₀ g → CoraProof (.subset g₀ g P)
  | .nil g => .subsetRefl g P
  | .cons step rest => .subsetTrans step rest.toSubsetProof

/-- Multi-premise `CORA-L` derivation (`fig:CORArule`): constructs `CoraProof (.overApprox f g P Q)`
from `triv-abs` and any chain `f̂₀ ⊆ f̂₁ ⊆ … ⊆ f̂`. -/
def coraProof_of_chain {L nIn nOut : ℕ} (f : DNN L nIn nOut) {g : AbstractDNN L nIn nOut}
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (chain : CoraChain P f.toAbstract g) :
    CoraProof (.overApprox f g P Q) :=
  .coraL Q (.trivAbs f P) chain.toSubsetProof

/-- Constructive CORA over-approximation proof (`prove-over-approximation`) for single-layer
hyperrectangle IBP neuron merging. -/
def coraProof_of_mergeAtIBP {L nIn nOut : ℕ} (f : DNN (L + 2) nIn nOut)
    (hact : f.AllMonotone) (P : Box nIn) (Q : Set (Fin nOut → ℝ)) (k : Fin (L + 1))
    (B : Finset (Fin (f.toBoxAbstract.width k.castSucc.succ))) :
    let g₀ := f.toBoxAbstract
    let I := g₀.ibpHiddenBox (f.allMonotone_toBoxAbstract hact) P k.castSucc.succ
    CoraProof (.overApprox f (g₀.mergeAtIBP k B I).toAbstractDNN (P : Set (Fin nIn → ℝ)) Q) :=
  let g₀ := f.toBoxAbstract
  let h0 : g₀.layerErrBoxAt k.succ = Box.zero _ := toBoxAbstract_layerErrBoxAt f k.succ
  let htriv : CoraProof (.mem f g₀.toAbstractDNN (P : Set _)) :=
    f.toBoxAbstract_toAbstractDNN.symm ▸ .trivAbs f (P : Set _)
  .coraL Q htriv (.layerMergeIBPAbs g₀ (f.allMonotone_toBoxAbstract hact) P k B h0)

/-- Constructive CORA over-approximation proof (`prove-over-approximation`) for multi-layer
sequential IBP neuron merging across all hidden layers. -/
def coraProof_of_sequentialIBP {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (hact : f.AllMonotone) (P : Box nIn) (Q : Set (Fin nOut → ℝ))
    (buckets : SequentialBuckets f.toBoxAbstract) :
    CoraProof (.overApprox f
      (coraSequentialIBP (f.allMonotone_toBoxAbstract hact) P buckets).toAbstractDNN
      (P : Set (Fin nIn → ℝ)) Q) :=
  let htriv : CoraProof (.mem f f.toBoxAbstract.toAbstractDNN (P : Set _)) :=
    f.toBoxAbstract_toAbstractDNN.symm ▸ .trivAbs f (P : Set _)
  .coraL Q htriv (.sequentialIBPAbs f.toBoxAbstract (f.allMonotone_toBoxAbstract hact) P buckets)

/-! ### Algorithm 1: Proof Production with Abstraction (`alg:verify-then-prove-once`) -/

/-- Outcome of the untrusted abstract verifier `verify(f̂, P, Q)` in Algorithm 1. -/
inductive VerifyOutcome (nIn : ℕ) : Type
  | sat (exampleInput : Fin nIn → ℝ)
  | unsat
  | unknown

/-- Output of Algorithm 1 (`alg:verify-then-prove-once`, `main.tex:353–374`) under a finite
iteration budget `fuel`: either a verified concrete counterexample, a verified modular UNSAT proof
pair `⟨p_a, p_q⟩`, or fuel exhaustion. -/
inductive AlgOutcome {L nIn nOut : ℕ} (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ))
    (Q : Set (Fin nOut → ℝ)) : Type
  | counterexample (x : Fin nIn → ℝ)
  | provedUnsat (g : AbstractDNN L nIn nOut)
      (p_a : CoraProof (.overApprox f g P Q)) (p_q : CoraProof (.unsatAbs g P Q))
  | outOfFuel (lastAbs : AbstractDNN L nIn nOut)

/-- Inner CEGAR loop of Algorithm 1 (`alg:verify-then-prove-once`, lines 2–13), parameterized by
iteration budget `fuel` and explicit `verify`, `proveOverApprox`, `verifyWithProofs`, and `refine`
procedures. Spurious counterexamples are rejected via the concrete check `x ∈ P ∧ f(x) ∈ Q`. -/
noncomputable def verifyThenProveOnceLoop {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (verify : AbstractDNN L nIn nOut → VerifyOutcome nIn)
    (proveOverApprox : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.overApprox f g P Q)))
    (verifyWithProofs : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.unsatAbs g P Q)))
    (refine : AbstractDNN L nIn nOut → AbstractDNN L nIn nOut) :
    ℕ → AbstractDNN L nIn nOut → AlgOutcome f P Q
  | 0, g => .outOfFuel g
  | fuel + 1, g =>
      match verify g with
      | .sat x =>
          @ite _ (x ∈ P ∧ f.eval x ∈ Q) (Classical.propDecidable _)
            (.counterexample x)
            (verifyThenProveOnceLoop f P Q verify proveOverApprox verifyWithProofs refine fuel
              (refine g))
      | .unsat =>
          match proveOverApprox g, verifyWithProofs g with
          | some p_a, some p_q => .provedUnsat g p_a p_q
          | _, _ =>
              verifyThenProveOnceLoop f P Q verify proveOverApprox verifyWithProofs refine fuel
                (refine g)
      | .unknown =>
          verifyThenProveOnceLoop f P Q verify proveOverApprox verifyWithProofs refine fuel
            (refine g)

/-- **Algorithm 1 (`alg:verify-then-prove-once`, `main.tex:353–374`)**:
generates an initial abstraction `g₀ = abstract(f, P)` and runs the verify-then-prove-once
abstraction-refinement loop. -/
noncomputable def verifyThenProveOnce {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (abstract : AbstractDNN L nIn nOut)
    (verify : AbstractDNN L nIn nOut → VerifyOutcome nIn)
    (proveOverApprox : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.overApprox f g P Q)))
    (verifyWithProofs : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.unsatAbs g P Q)))
    (refine : AbstractDNN L nIn nOut → AbstractDNN L nIn nOut)
    (fuel : ℕ) : AlgOutcome f P Q :=
  verifyThenProveOnceLoop f P Q verify proveOverApprox verifyWithProofs refine fuel abstract

/-- Spurious-counterexample step of Algorithm 1: when `verify abstract = .sat x` fails the
concrete check `x ∈ P ∧ f(x) ∈ Q`, one iteration refines `abstract` to `refine abstract`. -/
theorem verifyThenProveOnce_succ_sat_spurious {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (abstract : AbstractDNN L nIn nOut)
    (verify : AbstractDNN L nIn nOut → VerifyOutcome nIn)
    (proveOverApprox : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.overApprox f g P Q)))
    (verifyWithProofs : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.unsatAbs g P Q)))
    (refine : AbstractDNN L nIn nOut → AbstractDNN L nIn nOut)
    (fuel : ℕ) {x : Fin nIn → ℝ} (hver : verify abstract = .sat x)
    (hspur : ¬ (x ∈ P ∧ f.eval x ∈ Q)) :
    verifyThenProveOnce f P Q abstract verify proveOverApprox verifyWithProofs refine (fuel + 1) =
      verifyThenProveOnce f P Q (refine abstract) verify proveOverApprox verifyWithProofs refine
        fuel := by
  simp only [verifyThenProveOnce, verifyThenProveOnceLoop, hver, hspur, ↓reduceIte]

/-- Successful `unsat` proof-production step of Algorithm 1: when `verify abstract = .unsat` and
both `proveOverApprox` and `verifyWithProofs` succeed, Algorithm 1 immediately returns
`.provedUnsat abstract p_a p_q`. -/
theorem verifyThenProveOnce_succ_unsat_some {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (abstract : AbstractDNN L nIn nOut)
    (verify : AbstractDNN L nIn nOut → VerifyOutcome nIn)
    (proveOverApprox : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.overApprox f g P Q)))
    (verifyWithProofs : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.unsatAbs g P Q)))
    (refine : AbstractDNN L nIn nOut → AbstractDNN L nIn nOut)
    (fuel : ℕ) (hver : verify abstract = .unsat)
    {p_a : CoraProof (.overApprox f abstract P Q)}
    {p_q : CoraProof (.unsatAbs abstract P Q)}
    (hpa : proveOverApprox abstract = some p_a) (hpq : verifyWithProofs abstract = some p_q) :
    verifyThenProveOnce f P Q abstract verify proveOverApprox verifyWithProofs refine (fuel + 1) =
      .provedUnsat abstract p_a p_q := by
  simp only [verifyThenProveOnce, verifyThenProveOnceLoop, hver, hpa, hpq]

/-- Helper: soundness of the inner CEGAR loop for any starting abstraction `g`. -/
private theorem verifyThenProveOnceLoop_sound {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (verify : AbstractDNN L nIn nOut → VerifyOutcome nIn)
    (proveOverApprox : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.overApprox f g P Q)))
    (verifyWithProofs : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.unsatAbs g P Q)))
    (refine : AbstractDNN L nIn nOut → AbstractDNN L nIn nOut)
    (fuel : ℕ) (g : AbstractDNN L nIn nOut) :
    match verifyThenProveOnceLoop f P Q verify proveOverApprox verifyWithProofs refine fuel g with
    | .counterexample x => x ∈ P ∧ f.eval x ∈ Q ∧ f.Sat P Q
    | .provedUnsat _ _ _ => Nonempty (CoraProof (.unsat f P Q)) ∧ f.Unsat P Q
    | .outOfFuel _ => True := by
  induction fuel generalizing g with
  | zero =>
    simp [verifyThenProveOnceLoop]
  | succ fuel ih =>
    simp only [verifyThenProveOnceLoop]
    cases hv : verify g with
    | sat x =>
      dsimp only
      split_ifs with hsat
      · exact ⟨hsat.1, hsat.2, f.sat_iff.mpr ⟨x, hsat.1, hsat.2⟩⟩
      · exact ih (refine g)
    | unsat =>
      dsimp only
      cases hp : proveOverApprox g with
      | none => exact ih (refine g)
      | some p_a =>
        cases hq : verifyWithProofs g with
        | none => exact ih (refine g)
        | some p_q =>
          exact ⟨⟨CoraProof.absProof p_a p_q⟩, (CoraProof.absProof p_a p_q).sound⟩
    | unknown =>
      dsimp only
      exact ih (refine g)

/-- **Soundness of Algorithm 1 (`alg:verify-then-prove-once`)**:
regardless of how `abstract`, `verify`, or `refine` behave (even if untrusted), every
`.counterexample x` returned is a genuine counterexample (`x ∈ P ∧ f(x) ∈ Q`), and every
`.provedUnsat g p_a p_q` returned yields a sound `CoraProof (.unsat f P Q)` certifying
`f.Unsat P Q`. -/
theorem verifyThenProveOnce_sound {L nIn nOut : ℕ} (f : DNN L nIn nOut)
    (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (abstract : AbstractDNN L nIn nOut)
    (verify : AbstractDNN L nIn nOut → VerifyOutcome nIn)
    (proveOverApprox : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.overApprox f g P Q)))
    (verifyWithProofs : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.unsatAbs g P Q)))
    (refine : AbstractDNN L nIn nOut → AbstractDNN L nIn nOut)
    (fuel : ℕ) :
    (∀ x, verifyThenProveOnce f P Q abstract verify proveOverApprox verifyWithProofs refine fuel =
        .counterexample x → x ∈ P ∧ f.eval x ∈ Q ∧ f.Sat P Q) ∧
    (∀ g p_a p_q,
      verifyThenProveOnce f P Q abstract verify proveOverApprox verifyWithProofs refine fuel =
        .provedUnsat g p_a p_q → f.Unsat P Q) := by
  have h := verifyThenProveOnceLoop_sound f P Q verify proveOverApprox verifyWithProofs refine
    fuel abstract
  constructor
  · intro x hx
    rw [verifyThenProveOnce] at hx
    rw [hx] at h
    exact h
  · intro g p_a p_q hres
    rw [verifyThenProveOnce] at hres
    rw [hres] at h
    exact h.2

/-- **Termination and Decision Completeness of Algorithm 1 under Finite Exact Refinement**:
if after `N` refinement steps `refine^[N] abstract = f.toAbstract`, and on the exact abstraction
`f.toAbstract` the verifier + proof producers are complete (returning a concrete counterexample
when `f.Sat P Q` and `unsat` with valid proof objects when `f.Unsat P Q`), then for any
`fuel ≥ N + 1`, Algorithm 1 never runs out of fuel and decides `f.Sat P Q` vs `f.Unsat P Q`. -/
theorem verifyThenProveOnce_terminates_of_exact_refinement {L nIn nOut : ℕ}
    (f : DNN L nIn nOut) (P : Set (Fin nIn → ℝ)) (Q : Set (Fin nOut → ℝ))
    (abstract : AbstractDNN L nIn nOut)
    (verify : AbstractDNN L nIn nOut → VerifyOutcome nIn)
    (proveOverApprox : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.overApprox f g P Q)))
    (verifyWithProofs : (g : AbstractDNN L nIn nOut) → Option (CoraProof (.unsatAbs g P Q)))
    (refine : AbstractDNN L nIn nOut → AbstractDNN L nIn nOut)
    (N fuel : ℕ) (hfuel : N + 1 ≤ fuel)
    (hExact : refine^[N] abstract = f.toAbstract)
    (hCompleteSat : f.Sat P Q → ∃ x ∈ P, f.eval x ∈ Q ∧ verify f.toAbstract = .sat x)
    (hCompleteUnsat : f.Unsat P Q →
      verify f.toAbstract = .unsat ∧
      (proveOverApprox f.toAbstract).isSome ∧
      (verifyWithProofs f.toAbstract).isSome) :
    ∀ lastAbs,
      verifyThenProveOnce f P Q abstract verify proveOverApprox verifyWithProofs refine fuel ≠
        .outOfFuel lastAbs := by
  -- Prove by induction on `N` generalizing `abstract` and `fuel`.
  suffices hloop : ∀ (N fuel : ℕ) (g : AbstractDNN L nIn nOut), N + 1 ≤ fuel →
      refine^[N] g = f.toAbstract →
      ∀ lastAbs,
        verifyThenProveOnceLoop f P Q verify proveOverApprox verifyWithProofs refine fuel g ≠
          .outOfFuel lastAbs from
    hloop N fuel abstract hfuel hExact
  intro N
  induction N with
  | zero =>
    intro fuel g hfuel hEq lastAbs
    cases fuel with
    | zero => omega
    | succ fuel' =>
      simp only [Function.iterate_zero, id_eq] at hEq
      subst hEq
      simp only [verifyThenProveOnceLoop]
      by_cases hsat : f.Sat P Q
      · rcases hCompleteSat hsat with ⟨x, hxP, hfxQ, hvy⟩
        rw [hvy]
        simp only [hxP, hfxQ, and_self, ↓reduceIte]
        intro hcontra
        cases hcontra
      · have hunsat : f.Unsat P Q := (f.unsat_iff_not_sat P Q).mpr hsat
        rcases hCompleteUnsat hunsat with ⟨hvy, hpa, hpq⟩
        rw [hvy]
        dsimp only
        rcases Option.isSome_iff_exists.mp hpa with ⟨p_a, hp_a⟩
        rcases Option.isSome_iff_exists.mp hpq with ⟨p_q, hp_q⟩
        rw [hp_a, hp_q]
        intro hcontra
        cases hcontra
  | succ N ih =>
    intro fuel g hfuel hEq lastAbs
    cases fuel with
    | zero => omega
    | succ fuel' =>
      have hfuel' : N + 1 ≤ fuel' := by omega
      have hEq' : refine^[N] (refine g) = f.toAbstract := by
        simpa only [Function.iterate_succ_apply] using hEq
      simp only [verifyThenProveOnceLoop]
      cases hv : verify g with
      | sat x =>
        dsimp only
        split_ifs with hsat
        · intro hcontra
          cases hcontra
        · exact ih fuel' (refine g) hfuel' hEq' lastAbs
      | unsat =>
        dsimp only
        cases hp : proveOverApprox g with
        | none => exact ih fuel' (refine g) hfuel' hEq' lastAbs
        | some p_a =>
          cases hq : verifyWithProofs g with
          | none => exact ih fuel' (refine g) hfuel' hEq' lastAbs
          | some p_q =>
            intro hcontra
            cases hcontra
      | unknown =>
        exact ih fuel' (refine g) hfuel' hEq' lastAbs

end Papers.arxiv_2506_09455
