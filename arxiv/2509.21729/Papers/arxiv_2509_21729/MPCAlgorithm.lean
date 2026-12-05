module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Slobodan Mitrović, Theodore Pan, Mahdi
   Qaempanah, Mohammad Amin Raeisi, "New Parallel and Streaming Algorithms for Directed Densest
   Subgraph", arXiv:2509.21729, https://arxiv.org/abs/2509.21729. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2509_21729.Sampling
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2509_21729.BaseAlgorithm

/-!
# MPC Sparsification Algorithm and Convergence Analysis (Algorithm 2 & Lemma 4.2)

Formalization of Algorithm 2 (`alg:mpc`) and Lemma 4.2 (`lemma:mpc-converge`) of
*New Parallel and Streaming Algorithms for Directed Densest Subgraph* (`arXiv:2509.21729`).

## Main definitions

* `Papers.arxiv_2509_21729.MPCAlgResult`: output `(left, right, returnedEarly)` of Algorithm 2.
* `Papers.arxiv_2509_21729.mpcAlphaRepaired`, `mpcAlphaLiteral`: the freezing threshold
  parameter `α = (1+ε)^√(δ log_{1+ε} n)` (matching the proof at `main.tex:732,734,769`) and the
  literal pseudocode formula `(1+ε)^√(log_{1+ε} n)` (`main.tex:586`).
* `Papers.arxiv_2509_21729.mpcSteps`, `mpcGamma`: step count `t = ⌊√(δ log_{1+ε} n) / 2⌋`
  and size-reduction factor `γ = (1+ε)^(√(δ log_{1+ε} n) / 8)`.
* `Papers.arxiv_2509_21729.algMPCWithAlpha`, `algMPC`, `algMPCLiteral`: randomized Algorithm 2.

## Main results

* `lemma_mpc_converge_gen`, `lemma_mpc_converge`, `lemma_mpc_converge_literal`: **Lemma 4.2
  (`lemma:mpc-converge`)** under the explicit large-`n` threshold `4 / ε ≤ mpcGamma n ε δ`
  (explicitly invoked in the source proof at `main.tex:739`), proved for both repaired and literal
  `α` with the corrected recurrence fixed point `((1+ε)/ε) · fᵢ`.
-/

public section

namespace Papers.arxiv_2509_21729

open Finset Cslib.Probability.PMF
open scoped ENNReal

section Definitions

variable {V : Type*}

/-- Output of Algorithm 2 (`alg:mpc`): surviving vertex sets `(left, right)` together with a flag
recording whether the algorithm returned early (`main.tex:598-600,618-624`). -/
@[ext]
structure MPCAlgResult (V : Type*) where
  /-- Surviving left vertex subset `S'`. -/
  left : Finset V
  /-- Surviving right vertex subset `T'`. -/
  right : Finset V
  /-- `true` if Algorithm 2 terminated early (a "potential vertex sets" pair in Theorem 4.3). -/
  returnedEarly : Bool

/-- Repaired freezing factor `α = (1 + ε)^√(δ log_{1+ε} n)`, matching the proof inequalities in
`main.tex:732,734,769`. -/
noncomputable def mpcAlphaRepaired (n : ℕ) (ε δ : ℝ) : ℝ :=
  (1 + ε) ^ Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ))

/-- Literal freezing factor `α = (1 + ε)^√(log_{1+ε} n)` written in Algorithm 2 Line 1
(`main.tex:586`). -/
noncomputable def mpcAlphaLiteral (n : ℕ) (ε : ℝ) : ℝ :=
  (1 + ε) ^ Real.sqrt (Real.logb (1 + ε) (n : ℝ))

/-- Number of peeling steps `t = ⌊√(δ log_{1+ε} n) / 2⌋` in Algorithm 2 (`main.tex:606`). -/
noncomputable def mpcSteps (n : ℕ) (ε δ : ℝ) : ℕ :=
  ⌊Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2⌋₊

/-- Size-reduction factor `γ = (1 + ε)^(√(δ log_{1+ε} n) / 8)` from Lemma 4.2 (`main.tex:710`). -/
noncomputable def mpcGamma (n : ℕ) (ε δ : ℝ) : ℝ :=
  (1 + ε) ^ (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 8)

/-- Frozen left vertices `{u ∈ S | d_G(u) > k_S · α}` (Algorithm 2, Line 2). -/
noncomputable def frozenLeft (G : Digraph V) (S T : Finset V) (kS α : ℝ) : Finset V :=
  let _ : DecidablePred (fun u ↦ kS * α < (degLeft G T u : ℝ)) := Classical.decPred _
  S.filter fun u ↦ kS * α < (degLeft G T u : ℝ)

/-- Frozen right vertices `{v ∈ T | d_G(v) > k_T · α}` (Algorithm 2, Line 3). -/
noncomputable def frozenRight (G : Digraph V) (S T : Finset V) (kT α : ℝ) : Finset V :=
  let _ : DecidablePred (fun v ↦ kT * α < (degRight G S v : ℝ)) := Classical.decPred _
  T.filter fun v ↦ kT * α < (degRight G S v : ℝ)

/-- Non-frozen edges of `E_G(S, T)`: edges not having both endpoints frozen
(Algorithm 2, Line 4). -/
noncomputable def nonFrozenEdges (G : Digraph V) (S T F₁ F₂ : Finset V) : Finset (V × V) :=
  let _ : DecidablePred (fun e : V × V ↦ ¬(e.1 ∈ F₁ ∧ e.2 ∈ F₂)) := Classical.decPred _
  (edgesBetween G S T).filter fun e ↦ ¬(e.1 ∈ F₁ ∧ e.2 ∈ F₂)

/-- Initial frozen-count early-return condition (Algorithm 2, Lines 7–8, `main.tex:598-600`). -/
def mpcFrozenEarlyCond (S T F₁ F₂ : Finset V) (z α : ℝ) : Prop :=
  z * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / α ≤ (F₁.card : ℝ) ∨
  Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / (z * α) ≤ (F₂.card : ℝ)

/-- In-loop early-return condition (Algorithm 2, Lines 17–20, `main.tex:618-624`). -/
def mpcStepEarlyCond (S T A B : Finset V) (f₁ f₂ : ℕ) (ε z : ℝ) : Prop :=
  ((S.card : ℝ) ≥ z ^ 2 * (T.card : ℝ) ∧
    (A.card : ℝ) ≤ ε / (1 + ε) * (S.card : ℝ) - (f₁ : ℝ)) ∨
  ((S.card : ℝ) ≤ z ^ 2 * (T.card : ℝ) ∧
    (B.card : ℝ) ≤ ε / (1 + ε) * (T.card : ℝ) - (f₂ : ℝ))

/-- Non-frozen left vertices peeled in one step of Algorithm 2 (`main.tex:614`). -/
noncomputable def mpcPeelLeft (G₁ : Digraph V) (S T F₁ : Finset V) (p₁ kS : ℝ) : Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun u ↦ (degLeft G₁ T u : ℝ) < p₁ * kS) := Classical.decPred _
  (S \ F₁).filter fun u ↦ (degLeft G₁ T u : ℝ) < p₁ * kS

/-- Non-frozen right vertices peeled in one step of Algorithm 2 (`main.tex:616`). -/
noncomputable def mpcPeelRight (G₂ : Digraph V) (S T F₂ : Finset V) (p₂ kT : ℝ) : Finset V :=
  let _ : DecidableEq V := Classical.decEq V
  let _ : DecidablePred (fun v ↦ (degRight G₂ S v : ℝ) < p₂ * kT) := Classical.decPred _
  (T \ F₂).filter fun v ↦ (degRight G₂ S v : ℝ) < p₂ * kT

/-- Deterministic transition of one peeling iteration of Algorithm 2 given sampled subgraphs
`G₁` and `G₂`. -/
noncomputable def algMPCStepDet (S T F₁ F₂ : Finset V) (G₁ G₂ : Digraph V)
    (ε D z p₁ p₂ : ℝ) : MPCAlgResult V :=
  let _ : DecidableEq V := Classical.decEq V
  let A := mpcPeelLeft G₁ S T F₁ p₁ (D / (2 * z))
  let B := mpcPeelRight G₂ S T F₂ p₂ (D * z / 2)
  let _ := Classical.propDecidable (mpcStepEarlyCond S T A B F₁.card F₂.card ε z)
  if mpcStepEarlyCond S T A B F₁.card F₂.card ε z then
    ⟨S, T, true⟩
  else
    ⟨S \ A, T \ B, false⟩

/-- One randomized peeling step of Algorithm 2 (`main.tex:610-627`). -/
@[expose] noncomputable def algMPCStepPMF (G : Digraph V) (F₁ F₂ : Finset V) (n : ℕ) (ε D z : ℝ)
    (st : MPCAlgResult V) : PMF (MPCAlgResult V) :=
  if st.returnedEarly then
    PMF.pure st
  else
    let kS := D / (2 * z)
    let kT := D * z / 2
    let p₁ := sampleProb n ε kS
    let p₂ := sampleProb n ε kT
    let E := nonFrozenEdges G st.left st.right F₁ F₂
    (sampleSubgraphPMF E p₁).bind fun G₁ ↦
      (sampleSubgraphPMF E p₂).map fun G₂ ↦
        algMPCStepDet st.left st.right F₁ F₂ G₁ G₂ ε D z p₁ p₂

/-- Execute `r` sequential randomized peeling steps of Algorithm 2. -/
@[expose] noncomputable def algMPCIterPMF (G : Digraph V) (F₁ F₂ : Finset V) (n : ℕ) (ε D z : ℝ) :
    ℕ → MPCAlgResult V → PMF (MPCAlgResult V)
  | 0, st => PMF.pure st
  | r + 1, st => (algMPCIterPMF G F₁ F₂ n ε D z r st).bind (algMPCStepPMF G F₁ F₂ n ε D z)

/-- **Algorithm 2 (`alg:mpc`)** parameterized by freezing factor `α`. -/
@[expose] noncomputable def algMPCWithAlpha (G : Digraph V) (S T : Finset V) (n : ℕ)
    (ε δ D z α : ℝ) : PMF (MPCAlgResult V) :=
  let kS := D / (2 * z)
  let kT := D * z / 2
  let F₁ := frozenLeft G S T kS α
  let F₂ := frozenRight G S T kT α
  let _ := Classical.propDecidable (mpcFrozenEarlyCond S T F₁ F₂ z α)
  if mpcFrozenEarlyCond S T F₁ F₂ z α then
    PMF.pure ⟨S, T, true⟩
  else
    algMPCIterPMF G F₁ F₂ n ε D z (mpcSteps n ε δ) ⟨S, T, false⟩

/-- **Algorithm 2 (`alg:mpc`)** with repaired freezing parameter
`α = (1 + ε)^√(δ log_{1+ε} n)`. -/
noncomputable def algMPC (G : Digraph V) (S T : Finset V) (n : ℕ) (ε δ D z : ℝ) :
    PMF (MPCAlgResult V) :=
  algMPCWithAlpha G S T n ε δ D z (mpcAlphaRepaired n ε δ)

/-- **Algorithm 2 (`alg:mpc`)** with the literal pseudocode freezing parameter
`α = (1 + ε)^√(log_{1+ε} n)` from `main.tex:586`. -/
noncomputable def algMPCLiteral (G : Digraph V) (S T : Finset V) (n : ℕ) (ε δ D z : ℝ) :
    PMF (MPCAlgResult V) :=
  algMPCWithAlpha G S T n ε δ D z (mpcAlphaLiteral n ε)

end Definitions

section NonFrozenHelpers

variable {V : Type*}

/-- Membership characterization for `frozenLeft`. -/
theorem mem_frozenLeft {G : Digraph V} {S T : Finset V} {kS α : ℝ} {u : V} :
    u ∈ frozenLeft G S T kS α ↔ u ∈ S ∧ kS * α < (degLeft G T u : ℝ) := by
  classical
  simp only [frozenLeft, mem_filter]

/-- Membership characterization for `frozenRight`. -/
theorem mem_frozenRight {G : Digraph V} {S T : Finset V} {kT α : ℝ} {v : V} :
    v ∈ frozenRight G S T kT α ↔ v ∈ T ∧ kT * α < (degRight G S v : ℝ) := by
  classical
  simp only [frozenRight, mem_filter]

/-- Membership characterization for `nonFrozenEdges`. -/
theorem mem_nonFrozenEdges {G : Digraph V} {S T F₁ F₂ : Finset V} {e : V × V} :
    e ∈ nonFrozenEdges G S T F₁ F₂ ↔
      e ∈ edgesBetween G S T ∧ ¬(e.1 ∈ F₁ ∧ e.2 ∈ F₂) := by
  classical
  simp only [nonFrozenEdges, mem_filter]

/-- `nonFrozenEdges G S T F₁ F₂ ⊆ S ×ˢ T`. -/
theorem nonFrozenEdges_subset_product (G : Digraph V) (S T F₁ F₂ : Finset V) :
    nonFrozenEdges G S T F₁ F₂ ⊆ S ×ˢ T := by
  intro e he
  obtain ⟨hu, hv, _⟩ := mem_edgesBetween.mp (mem_nonFrozenEdges.mp he).1
  exact mem_product.mpr ⟨hu, hv⟩

/-- Every non-frozen vertex `u ∈ S \ F₁` keeps all its edges in `nonFrozenEdges`. -/
theorem edgeDegLeft_nonFrozenEdges (G : Digraph V) {S T F₁ F₂ : Finset V} {u : V}
    (hu : u ∈ S) (hnot : u ∉ F₁) :
    edgeDegLeft (nonFrozenEdges G S T F₁ F₂) u = degLeft G T u := by
  classical
  rw [← edgeDegLeft_edgesBetween G hu, edgeDegLeft_eq_card_filter, edgeDegLeft_eq_card_filter]
  refine congrArg Finset.card ?_
  ext e
  simp only [mem_filter, mem_nonFrozenEdges]
  constructor
  · rintro ⟨⟨he, _⟩, rfl⟩
    exact ⟨he, rfl⟩
  · rintro ⟨he, rfl⟩
    exact ⟨⟨he, fun h ↦ hnot h.1⟩, rfl⟩

/-- Every non-frozen vertex `v ∈ T \ F₂` keeps all its edges in `nonFrozenEdges`. -/
theorem edgeDegRight_nonFrozenEdges (G : Digraph V) {S T F₁ F₂ : Finset V} {v : V}
    (hv : v ∈ T) (hnot : v ∉ F₂) :
    edgeDegRight (nonFrozenEdges G S T F₁ F₂) v = degRight G S v := by
  classical
  rw [← edgeDegRight_edgesBetween G hv, edgeDegRight_eq_card_filter, edgeDegRight_eq_card_filter]
  refine congrArg Finset.card ?_
  ext e
  simp only [mem_filter, mem_nonFrozenEdges]
  constructor
  · rintro ⟨⟨he, _⟩, rfl⟩
    exact ⟨he, rfl⟩
  · rintro ⟨he, rfl⟩
    exact ⟨⟨he, fun h ↦ hnot h.2⟩, rfl⟩

/-- Every non-frozen vertex `u ∈ S \ frozenLeft G S T kS α` has `degLeft G T u ≤ kS * α`. -/
theorem degLeft_le_of_not_mem_frozenLeft (G : Digraph V) {S T : Finset V} {kS α : ℝ} {u : V}
    (hu : u ∈ S) (hnot : u ∉ frozenLeft G S T kS α) :
    (degLeft G T u : ℝ) ≤ kS * α := by
  rw [mem_frozenLeft] at hnot
  push Not at hnot
  exact hnot hu

/-- Every non-frozen vertex `v ∈ T \ frozenRight G S T kT α` has `degRight G S v ≤ kT * α`. -/
theorem degRight_le_of_not_mem_frozenRight (G : Digraph V) {S T : Finset V} {kT α : ℝ} {v : V}
    (hv : v ∈ T) (hnot : v ∉ frozenRight G S T kT α) :
    (degRight G S v : ℝ) ≤ kT * α := by
  rw [mem_frozenRight] at hnot
  push Not at hnot
  exact hnot hv

/-- Characterization of `mpcFrozenEarlyCond`. -/
theorem mpcFrozenEarlyCond_iff (S T F₁ F₂ : Finset V) (z α : ℝ) :
    mpcFrozenEarlyCond S T F₁ F₂ z α ↔
      z * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / α ≤ (F₁.card : ℝ) ∨
      Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / (z * α) ≤ (F₂.card : ℝ) := by
  rfl

/-- Characterization of `mpcStepEarlyCond`. -/
theorem mpcStepEarlyCond_iff (S T A B : Finset V) (f₁ f₂ : ℕ) (ε z : ℝ) :
    mpcStepEarlyCond S T A B f₁ f₂ ε z ↔
      ((S.card : ℝ) ≥ z ^ 2 * (T.card : ℝ) ∧
        (A.card : ℝ) ≤ ε / (1 + ε) * (S.card : ℝ) - (f₁ : ℝ)) ∨
      ((S.card : ℝ) ≤ z ^ 2 * (T.card : ℝ) ∧
        (B.card : ℝ) ≤ ε / (1 + ε) * (T.card : ℝ) - (f₂ : ℝ)) := by
  rfl

/-- Reduction of `algMPCWithAlpha` when the frozen early-return condition holds. -/
theorem algMPCWithAlpha_eq_pure_of_early (G : Digraph V) (S T : Finset V) (n : ℕ)
    (ε δ D z α : ℝ)
    (h : mpcFrozenEarlyCond S T (frozenLeft G S T (D / (2 * z)) α)
      (frozenRight G S T (D * z / 2) α) z α) :
    algMPCWithAlpha G S T n ε δ D z α = PMF.pure ⟨S, T, true⟩ := by
  unfold algMPCWithAlpha
  dsimp only
  exact ite_eq_left h

/-- Reduction of `algMPCWithAlpha` when the frozen early-return condition fails. -/
theorem algMPCWithAlpha_eq_iter_of_not_early (G : Digraph V) (S T : Finset V) (n : ℕ)
    (ε δ D z α : ℝ)
    (hnot : ¬mpcFrozenEarlyCond S T (frozenLeft G S T (D / (2 * z)) α)
      (frozenRight G S T (D * z / 2) α) z α) :
    algMPCWithAlpha G S T n ε δ D z α =
      algMPCIterPMF G (frozenLeft G S T (D / (2 * z)) α)
        (frozenRight G S T (D * z / 2) α) n ε D z (mpcSteps n ε δ) ⟨S, T, false⟩ := by
  unfold algMPCWithAlpha
  dsimp only
  exact ite_eq_right hnot

/-- `algMPCStepPMF` is a point mass at `st` once `st.returnedEarly = true`. -/
theorem algMPCStepPMF_of_returnedEarly (G : Digraph V) (F₁ F₂ : Finset V) (n : ℕ) (ε D z : ℝ)
    {st : MPCAlgResult V} (h : st.returnedEarly = true) :
    algMPCStepPMF G F₁ F₂ n ε D z st = PMF.pure st := by
  unfold algMPCStepPMF
  rw [h, ite_eq_left rfl]

/-- `algMPCStepPMF` samples `G₁, G₂` and applies `algMPCStepDet` when `st.returnedEarly = false`.
-/
theorem algMPCStepPMF_of_not_returnedEarly (G : Digraph V) (F₁ F₂ : Finset V) (n : ℕ) (ε D z : ℝ)
    {st : MPCAlgResult V} (h : st.returnedEarly = false) :
    algMPCStepPMF G F₁ F₂ n ε D z st =
      let kS := D / (2 * z)
      let kT := D * z / 2
      let p₁ := sampleProb n ε kS
      let p₂ := sampleProb n ε kT
      let E := nonFrozenEdges G st.left st.right F₁ F₂
      (sampleSubgraphPMF E p₁).bind fun G₁ ↦
        (sampleSubgraphPMF E p₂).map fun G₂ ↦
          algMPCStepDet st.left st.right F₁ F₂ G₁ G₂ ε D z p₁ p₂ := by
  unfold algMPCStepPMF
  rw [h]
  simp only [Bool.false_eq_true, ↓reduceIte]

/-- `algMPCStepDet` returns `⟨S, T, true⟩` when `mpcStepEarlyCond` holds. -/
theorem algMPCStepDet_of_early (S T F₁ F₂ : Finset V) (G₁ G₂ : Digraph V)
    (ε D z p₁ p₂ : ℝ)
    (h : mpcStepEarlyCond S T (mpcPeelLeft G₁ S T F₁ p₁ (D / (2 * z)))
      (mpcPeelRight G₂ S T F₂ p₂ (D * z / 2)) F₁.card F₂.card ε z) :
    algMPCStepDet S T F₁ F₂ G₁ G₂ ε D z p₁ p₂ = ⟨S, T, true⟩ := by
  unfold algMPCStepDet
  dsimp only
  exact ite_eq_left h

/-- `algMPCStepDet` peels `A` and `B` and returns `returnedEarly = false` when
`mpcStepEarlyCond` fails. -/
theorem algMPCStepDet_of_not_early [DecidableEq V] (S T F₁ F₂ : Finset V) (G₁ G₂ : Digraph V)
    (ε D z p₁ p₂ : ℝ)
    (h : ¬mpcStepEarlyCond S T (mpcPeelLeft G₁ S T F₁ p₁ (D / (2 * z)))
      (mpcPeelRight G₂ S T F₂ p₂ (D * z / 2)) F₁.card F₂.card ε z) :
    algMPCStepDet S T F₁ F₂ G₁ G₂ ε D z p₁ p₂ =
      ⟨S \ mpcPeelLeft G₁ S T F₁ p₁ (D / (2 * z)),
        T \ mpcPeelRight G₂ S T F₂ p₂ (D * z / 2), false⟩ := by
  unfold algMPCStepDet
  dsimp only
  rw [ite_eq_right h]
  have hsd : ∀ s a : Finset V,
      @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V)) s a = s \ a := by
    intro s a; ext x; simp [Finset.mem_sdiff]
  simp [hsd]

/-- `algMPC` equals `algMPCWithAlpha` at `mpcAlphaRepaired`. -/
theorem algMPC_eq (G : Digraph V) (S T : Finset V) (n : ℕ) (ε δ D z : ℝ) :
    algMPC G S T n ε δ D z = algMPCWithAlpha G S T n ε δ D z (mpcAlphaRepaired n ε δ) := by
  rfl

/-- `algMPCIterPMF` for `0` steps returns `PMF.pure st`. -/
@[simp]
theorem algMPCIterPMF_zero (G : Digraph V) (F₁ F₂ : Finset V) (n : ℕ) (ε D z : ℝ)
    (st : MPCAlgResult V) :
    algMPCIterPMF G F₁ F₂ n ε D z 0 st = PMF.pure st := by
  rfl

/-- Inductive step for `algMPCIterPMF`. -/
theorem algMPCIterPMF_succ (G : Digraph V) (F₁ F₂ : Finset V) (n : ℕ) (ε D z : ℝ)
    (r : ℕ) (st : MPCAlgResult V) :
    algMPCIterPMF G F₁ F₂ n ε D z (r + 1) st =
      (algMPCIterPMF G F₁ F₂ n ε D z r st).bind (algMPCStepPMF G F₁ F₂ n ε D z) :=
  rfl

/-- Formula for `mpcGamma`. -/
theorem mpcGamma_eq (n : ℕ) (ε δ : ℝ) :
    mpcGamma n ε δ = (1 + ε) ^ (Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 8) := by
  rfl

/-- Formula for `mpcSteps`. -/
theorem mpcSteps_eq (n : ℕ) (ε δ : ℝ) :
    mpcSteps n ε δ = ⌊Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) / 2⌋₊ := by
  rfl

/-- Formula for `mpcAlphaRepaired`. -/
theorem mpcAlphaRepaired_eq (n : ℕ) (ε δ : ℝ) :
    mpcAlphaRepaired n ε δ = (1 + ε) ^ Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ)) := by
  rfl

/-- Formula for `mpcAlphaLiteral`. -/
theorem mpcAlphaLiteral_eq (n : ℕ) (ε : ℝ) :
    mpcAlphaLiteral n ε = (1 + ε) ^ Real.sqrt (Real.logb (1 + ε) (n : ℝ)) := by
  rfl

end NonFrozenHelpers

section Lemma42

variable {V : Type*}

/-- Early return at Line 7–8 (`mpcFrozenEarlyCond`) guarantees `D / (2 * (1+ε)^2) ≤ density G S T`
(in fact `D / 2 ≤ density G S T`). -/
private theorem density_ge_of_mpcFrozenEarlyCond (G : Digraph V) {S T : Finset V}
    {ε D z α : ℝ} (hε0 : 0 < ε) (hDpos : 0 < D)
    (hz : 0 < z) (hα : 0 < α) (hS : S.Nonempty) (hT : T.Nonempty)
    (hearly : mpcFrozenEarlyCond S T (frozenLeft G S T (D / (2 * z)) α)
      (frozenRight G S T (D * z / 2) α) z α) :
    D / (2 * (1 + ε) ^ 2) ≤ density G S T := by
  classical
  set kS := D / (2 * z)
  set kT := D * z / 2
  set F₁ := frozenLeft G S T kS α
  set F₂ := frozenRight G S T kT α
  have hden : D / 2 ≤ density G S T := by
    rw [le_density_iff G hS hT]
    rcases hearly with h1 | h2
    · have hF1sub : F₁ ⊆ S := filter_subset _ S
      have hE : (F₁.card : ℝ) * (kS * α) ≤ ((edgesBetween G S T).card : ℝ) := by
        rw [← sum_degLeft_eq_card_edgesBetween, Nat.cast_sum]
        calc (F₁.card : ℝ) * (kS * α)
            = ∑ _u ∈ F₁, (kS * α) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ u ∈ F₁, (degLeft G T u : ℝ) :=
              sum_le_sum fun u hu ↦ le_of_lt (mem_frozenLeft.mp hu).2
          _ ≤ ∑ u ∈ S, (degLeft G T u : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hF1sub fun _ _ _ ↦ Nat.cast_nonneg _
      have hmul : D / 2 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤
          (F₁.card : ℝ) * (kS * α) := by
        have hid : (z * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / α) * (kS * α) =
            D / 2 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
          simp only [kS]
          field_simp [hz.ne', hα.ne']
        rw [← hid]
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      exact hmul.trans hE
    · have hF2sub : F₂ ⊆ T := filter_subset _ T
      have hE : (F₂.card : ℝ) * (kT * α) ≤ ((edgesBetween G S T).card : ℝ) := by
        rw [← sum_degRight_eq_card_edgesBetween, Nat.cast_sum]
        calc (F₂.card : ℝ) * (kT * α)
            = ∑ _v ∈ F₂, (kT * α) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ∑ v ∈ F₂, (degRight G S v : ℝ) :=
              sum_le_sum fun v hv ↦ le_of_lt (mem_frozenRight.mp hv).2
          _ ≤ ∑ v ∈ T, (degRight G S v : ℝ) :=
              sum_le_sum_of_subset_of_nonneg hF2sub fun _ _ _ ↦ Nat.cast_nonneg _
      have hmul : D / 2 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤
          (F₂.card : ℝ) * (kT * α) := by
        have hid : (Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) / (z * α)) * (kT * α) =
            D / 2 * Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) := by
          simp only [kT]
          field_simp [hz.ne', hα.ne']
        rw [← hid]
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
      exact hmul.trans hE
  have h1εsq : (1 : ℝ) ≤ (1 + ε) ^ 2 := by nlinarith
  have hle : D / (2 * (1 + ε) ^ 2) ≤ D / 2 :=
    div_le_div_of_nonneg_left hDpos.le (by positivity) (by linarith)
  exact hle.trans hden

/-- Membership characterization for `mpcPeelLeft`. -/
theorem mem_mpcPeelLeft {G₁ : Digraph V} {S T F₁ : Finset V} {p₁ kS : ℝ} {u : V} :
    u ∈ mpcPeelLeft G₁ S T F₁ p₁ kS ↔ u ∈ S ∧ u ∉ F₁ ∧ (degLeft G₁ T u : ℝ) < p₁ * kS := by
  classical
  simp only [mpcPeelLeft, mem_filter, mem_sdiff, and_assoc]

/-- Membership characterization for `mpcPeelRight`. -/
theorem mem_mpcPeelRight {G₂ : Digraph V} {S T F₂ : Finset V} {p₂ kT : ℝ} {v : V} :
    v ∈ mpcPeelRight G₂ S T F₂ p₂ kT ↔ v ∈ T ∧ v ∉ F₂ ∧ (degRight G₂ S v : ℝ) < p₂ * kT := by
  classical
  simp only [mpcPeelRight, mem_filter, mem_sdiff, and_assoc]

/-- `mpcPeelLeft` is a subset of `S \ F₁`. -/
theorem mpcPeelLeft_subset [DecidableEq V] (G₁ : Digraph V) (S T F₁ : Finset V) (p₁ kS : ℝ) :
    mpcPeelLeft G₁ S T F₁ p₁ kS ⊆ S \ F₁ := by
  intro u hu
  obtain ⟨hS, hF, _⟩ := mem_mpcPeelLeft.mp hu
  exact mem_sdiff.mpr ⟨hS, hF⟩

/-- `mpcPeelRight` is a subset of `T \ F₂`. -/
theorem mpcPeelRight_subset [DecidableEq V] (G₂ : Digraph V) (S T F₂ : Finset V) (p₂ kT : ℝ) :
    mpcPeelRight G₂ S T F₂ p₂ kT ⊆ T \ F₂ := by
  intro v hv
  obtain ⟨hT, hF, _⟩ := mem_mpcPeelRight.mp hv
  exact mem_sdiff.mpr ⟨hT, hF⟩

/-- Early return inside the loop (`mpcStepEarlyCond`) under good samples guarantees
`D / (2 * (1+ε)^2) ≤ density G S T`. -/
private theorem density_ge_of_mpcStepEarlyCond [DecidableEq V] (G G₁ G₂ : Digraph V)
    {S T F₁ F₂ : Finset V}
    (hF₁ : F₁ ⊆ S) (hF₂ : F₂ ⊆ T) (hS : S.Nonempty) (hT : T.Nonempty)
    {ε D z p₁ p₂ : ℝ} (hε0 : 0 < ε) (hDpos : 0 < D)
    (hz : 0 < z)
    (hgood₁ : LeftSampleGood G G₁ (S \ F₁) T ε (D / (2 * z)) p₁)
    (hgood₂ : RightSampleGood G G₂ S (T \ F₂) ε (D * z / 2) p₂)
    (hearly : mpcStepEarlyCond S T (mpcPeelLeft G₁ S T F₁ p₁ (D / (2 * z)))
      (mpcPeelRight G₂ S T F₂ p₂ (D * z / 2)) F₁.card F₂.card ε z) :
    D / (2 * (1 + ε) ^ 2) ≤ density G S T := by
  set kS := D / (2 * z)
  set kT := D * z / 2
  set A := mpcPeelLeft G₁ S T F₁ p₁ kS
  set B := mpcPeelRight G₂ S T F₂ p₂ kT
  have h1ε : 0 < 1 + ε := by linarith
  have hDnonneg : 0 ≤ D := hDpos.le
  rw [le_density_iff G hS hT]
  rcases hearly with ⟨hge, hAle⟩ | ⟨hle, hBle⟩
  · have hAsub : A ⊆ S \ F₁ := mpcPeelLeft_subset G₁ S T F₁ p₁ kS
    have hcard_rem : (S.card : ℝ) / (1 + ε) ≤ (((S \ F₁) \ A).card : ℝ) := by
      have h1 : (((S \ F₁) \ A).card : ℝ) = ((S \ F₁).card : ℝ) - (A.card : ℝ) := by
        rw [card_sdiff_of_subset hAsub, Nat.cast_sub (card_le_card hAsub)]
      have h2 : ((S \ F₁).card : ℝ) = (S.card : ℝ) - (F₁.card : ℝ) := by
        rw [card_sdiff_of_subset hF₁, Nat.cast_sub (card_le_card hF₁)]
      have hid : (S.card : ℝ) - ε / (1 + ε) * (S.card : ℝ) = (S.card : ℝ) / (1 + ε) := by
        field_simp [h1ε.ne']
        ring
      linarith
    have hE : (((S \ F₁) \ A).card : ℝ) * (kS / (1 + ε)) ≤ ((edgesBetween G S T).card : ℝ) := by
      rw [← sum_degLeft_eq_card_edgesBetween, Nat.cast_sum]
      calc (((S \ F₁) \ A).card : ℝ) * (kS / (1 + ε))
          = ∑ _u ∈ (S \ F₁) \ A, (kS / (1 + ε)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ u ∈ (S \ F₁) \ A, (degLeft G T u : ℝ) := by
            refine sum_le_sum fun u hu ↦ ?_
            rw [mem_sdiff] at hu
            by_contra hlt
            have hle' : (degLeft G T u : ℝ) ≤ kS / (1 + ε) := le_of_lt (not_le.mp hlt)
            have hlt_samp : (degLeft G₁ T u : ℝ) < p₁ * kS := hgood₁.lt_of_le u hu.1 hle'
            have huSF := mem_sdiff.mp hu.1
            exact hu.2 (mem_mpcPeelLeft.mpr ⟨huSF.1, huSF.2, hlt_samp⟩)
        _ ≤ ∑ u ∈ S, (degLeft G T u : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sdiff_subset)
              fun _ _ _ ↦ Nat.cast_nonneg _
    have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ (S.card : ℝ) / z := by
      rw [Real.sqrt_le_left (by positivity), div_pow, le_div_iff₀ (sq_pos_of_pos hz)]
      nlinarith
    calc D / (2 * (1 + ε) ^ 2) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
        ≤ D / (2 * (1 + ε) ^ 2) * ((S.card : ℝ) / z) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((S.card : ℝ) / (1 + ε)) * (kS / (1 + ε)) := by
          simp only [kS]; field_simp [h1ε.ne', hz.ne']
      _ ≤ (((S \ F₁) \ A).card : ℝ) * (kS / (1 + ε)) :=
          mul_le_mul_of_nonneg_right hcard_rem (by positivity)
      _ ≤ ((edgesBetween G S T).card : ℝ) := hE
  · have hBsub : B ⊆ T \ F₂ := mpcPeelRight_subset G₂ S T F₂ p₂ kT
    have hcard_rem : (T.card : ℝ) / (1 + ε) ≤ (((T \ F₂) \ B).card : ℝ) := by
      have h1 : (((T \ F₂) \ B).card : ℝ) = ((T \ F₂).card : ℝ) - (B.card : ℝ) := by
        rw [card_sdiff_of_subset hBsub, Nat.cast_sub (card_le_card hBsub)]
      have h2 : ((T \ F₂).card : ℝ) = (T.card : ℝ) - (F₂.card : ℝ) := by
        rw [card_sdiff_of_subset hF₂, Nat.cast_sub (card_le_card hF₂)]
      have hid : (T.card : ℝ) - ε / (1 + ε) * (T.card : ℝ) = (T.card : ℝ) / (1 + ε) := by
        field_simp [h1ε.ne']
        ring
      linarith
    have hE : (((T \ F₂) \ B).card : ℝ) * (kT / (1 + ε)) ≤ ((edgesBetween G S T).card : ℝ) := by
      rw [← sum_degRight_eq_card_edgesBetween, Nat.cast_sum]
      calc (((T \ F₂) \ B).card : ℝ) * (kT / (1 + ε))
          = ∑ _v ∈ (T \ F₂) \ B, (kT / (1 + ε)) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ v ∈ (T \ F₂) \ B, (degRight G S v : ℝ) := by
            refine sum_le_sum fun v hv ↦ ?_
            rw [mem_sdiff] at hv
            by_contra hlt
            have hle' : (degRight G S v : ℝ) ≤ kT / (1 + ε) := le_of_lt (not_le.mp hlt)
            have hlt_samp : (degRight G₂ S v : ℝ) < p₂ * kT := hgood₂.lt_of_le v hv.1 hle'
            have hvTF := mem_sdiff.mp hv.1
            exact hv.2 (mem_mpcPeelRight.mpr ⟨hvTF.1, hvTF.2, hlt_samp⟩)
        _ ≤ ∑ v ∈ T, (degRight G S v : ℝ) :=
            sum_le_sum_of_subset_of_nonneg (sdiff_subset.trans sdiff_subset)
              fun _ _ _ ↦ Nat.cast_nonneg _
    have hsq : Real.sqrt ((S.card : ℝ) * (T.card : ℝ)) ≤ z * (T.card : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    calc D / (2 * (1 + ε) ^ 2) * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))
        ≤ D / (2 * (1 + ε) ^ 2) * (z * (T.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = ((T.card : ℝ) / (1 + ε)) * (kT / (1 + ε)) := by
          simp only [kT]; field_simp [h1ε.ne']
      _ ≤ (((T \ F₂) \ B).card : ℝ) * (kT / (1 + ε)) :=
          mul_le_mul_of_nonneg_right hcard_rem (by positivity)
      _ ≤ ((edgesBetween G S T).card : ℝ) := hE

/-- Helper upgrading `D / (2 * (1+ε)^2) ≤ density G S T` to `IsApproxDensestSubgraph G (2*(1+ε)^6)`
whenever `density G Sstar Tstar / (1+ε)^3 ≤ D`. -/
theorem isApprox_of_density_ge_D (G : Digraph V) {Sstar Tstar S T : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar) {ε D : ℝ}
    (hε0 : 0 < ε) (hD_low : density G Sstar Tstar / (1 + ε) ^ 3 ≤ D)
    (hS : S.Nonempty) (hT : T.Nonempty) (hden : D / (2 * (1 + ε) ^ 2) ≤ density G S T) :
    IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) S T := by
  rw [isApproxDensestSubgraph_iff_of_isDensestSubgraph hstar]
  refine ⟨hS, hT, ?_⟩
  have h1 : density G Sstar Tstar ≤ (1 + ε) ^ 3 * D := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < (1 + ε) ^ 3)).mp hD_low
    linarith
  have h2 : D ≤ 2 * (1 + ε) ^ 2 * density G S T := by
    have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (1 + ε) ^ 2)).mp hden
    linarith
  have h3 : (1 + ε) ^ 3 * (2 * (1 + ε) ^ 2 * density G S T) =
      2 * (1 + ε) ^ 5 * density G S T := by ring
  have hpow : (1 + ε) ^ 5 ≤ (1 + ε) ^ 6 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h4 : 2 * (1 + ε) ^ 5 * density G S T ≤ 2 * (1 + ε) ^ 6 * density G S T := by
    nlinarith [density_nonneg G S T]
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))).trans (h3 ▸ h4)

/-- Inductive loop invariant for `algMPCIterPMF` after `r` steps. -/
private def mpcLoopInv (G : Digraph V) (Sstar Tstar S₀ T₀ F₁ F₂ : Finset V) (ε D z : ℝ)
    (r : ℕ) (st : MPCAlgResult V) : Prop :=
  (st.returnedEarly = true ∧ st.left.Nonempty ∧ st.right.Nonempty ∧
    D / (2 * (1 + ε) ^ 2) ≤ density G st.left st.right) ∨
  (st.returnedEarly = false ∧
    Sstar ⊆ st.left ∧ Tstar ⊆ st.right ∧
    st.left ⊆ S₀ ∧ st.right ⊆ T₀ ∧
    F₁ ⊆ st.left ∧ F₂ ⊆ st.right ∧
    ∃ cS cT : ℕ, cS + cT = r ∧
      (st.left.card : ℝ) ≤ (S₀.card : ℝ) / (1 + ε) ^ cS + (1 + ε) / ε * (F₁.card : ℝ) ∧
      (st.right.card : ℝ) ≤ (T₀.card : ℝ) / (1 + ε) ^ cT + (1 + ε) / ε * (F₂.card : ℝ) ∧
      (0 < cT → (st.left.card : ℝ) ≤ z ^ 2 * (T₀.card : ℝ)) ∧
      (0 < cS → (st.right.card : ℝ) ≤ (S₀.card : ℝ) / z ^ 2))

/-- Preservation of `mpcLoopInv` across one good peeling step. -/
private theorem mpcLoopInv_step [DecidableEq V] (G : Digraph V) {Sstar Tstar S₀ T₀ F₁ F₂ : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    {ε D z : ℝ} (hε0 : 0 < ε) (hDpos : 0 < D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar)
    {r : ℕ} {st : MPCAlgResult V} (hinv : mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z r st)
    (hnot_early : st.returnedEarly = false)
    {G₁ G₂ : Digraph V} {p₁ p₂ : ℝ}
    (hgood₁ : LeftSampleGood G G₁ (st.left \ F₁) st.right ε (D / (2 * z)) p₁)
    (hgood₂ : RightSampleGood G G₂ st.left (st.right \ F₂) ε (D * z / 2) p₂) :
    mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z (r + 1)
      (algMPCStepDet st.left st.right F₁ F₂ G₁ G₂ ε D z p₁ p₂) := by
  have h1ε : 0 < 1 + ε := by linarith
  have hzstar : 0 < ratio Sstar Tstar := ratio_pos hstar.left_nonempty hstar.right_nonempty
  have hz : 0 < z := lt_of_lt_of_le (div_pos hzstar h1ε) hz_low
  rcases hinv with ⟨heq, _⟩ | ⟨_, hSs, hTs, hS0, hT0, hF1, hF2, cS, cT, hsum, hcS, hcT, hltT, hltS⟩
  · simp [hnot_early] at heq
  set kS := D / (2 * z)
  set kT := D * z / 2
  unfold algMPCStepDet
  dsimp only
  have hsd_eq : ∀ s t : Finset V, @SDiff.sdiff (Finset V) (@Finset.instSDiff V (Classical.decEq V))
      s t = s \ t := fun s t ↦ by
    ext x; simp [Finset.mem_sdiff]
  simp only [hsd_eq]
  set A := mpcPeelLeft G₁ st.left st.right F₁ p₁ kS
  set B := mpcPeelRight G₂ st.left st.right F₂ p₂ kT
  split_ifs with hearly
  · refine Or.inl ⟨rfl, hstar.left_nonempty.mono hSs, hstar.right_nonempty.mono hTs, ?_⟩
    exact density_ge_of_mpcStepEarlyCond G G₁ G₂ hF1 hF2
      (hstar.left_nonempty.mono hSs) (hstar.right_nonempty.mono hTs)
      hε0 hDpos hz hgood₁ hgood₂ hearly
  · refine Or.inr ?_
    obtain ⟨hdegSstar, hdegTstar⟩ := lemma_existence_self G hstar
    have hkS_upper : (1 + ε) * kS ≤ density G Sstar Tstar / (2 * ratio Sstar Tstar) := by
      have h1 : D * (1 + ε) ≤ density G Sstar Tstar / (1 + ε) := by
        have := (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ε) ^ 2)).mp hD_high
        rw [le_div_iff₀ h1ε]
        nlinarith
      have h2 : ratio Sstar Tstar ≤ z * (1 + ε) := (div_le_iff₀ h1ε).mp hz_low
      simp only [kS]
      rw [show (1 + ε) * (D / (2 * z)) = (D * (1 + ε)) / (2 * z) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : (D * (1 + ε)) * (1 + ε) ≤ density G Sstar Tstar := (le_div_iff₀ h1ε).mp h1
      calc D * (1 + ε) * (2 * ratio Sstar Tstar)
          ≤ D * (1 + ε) * (2 * (z * (1 + ε))) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hDpos.le h1ε.le)
        _ = (D * (1 + ε) * (1 + ε)) * (2 * z) := by ring
        _ ≤ density G Sstar Tstar * (2 * z) := mul_le_mul_of_nonneg_right h3 (by positivity)
    have hkT_upper : (1 + ε) * kT ≤ density G Sstar Tstar * ratio Sstar Tstar / 2 := by
      have hDle : (1 + ε) * D ≤ density G Sstar Tstar := by
        have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < (1 + ε) ^ 2)).mp hD_high
        have h2 : (1 + ε) ≤ (1 + ε) ^ 2 := by nlinarith
        nlinarith [hDpos]
      simp only [kT]
      have hDnn : 0 ≤ D := hDpos.le
      calc (1 + ε) * (D * z / 2)
          = ((1 + ε) * D) * z / 2 := by ring
        _ ≤ density G Sstar Tstar * z / 2 := by gcongr
        _ ≤ density G Sstar Tstar * ratio Sstar Tstar / 2 := by
            gcongr; exact density_nonneg G Sstar Tstar
    have hSs' : Sstar ⊆ st.left \ A := by
      intro u hu
      rw [mem_sdiff]
      refine ⟨hSs hu, ?_⟩
      intro huA
      obtain ⟨huS, huF, hlt⟩ := mem_mpcPeelLeft.mp huA
      have hu_nf : u ∈ st.left \ F₁ := mem_sdiff.mpr ⟨huS, huF⟩
      have hdeg_ge : (1 + ε) * kS ≤ (degLeft G st.right u : ℝ) :=
        hkS_upper.trans ((hdegSstar u hu).trans (Nat.cast_le.mpr (degLeft_mono hTs u)))
      have hgt : p₁ * kS < (degLeft G₁ st.right u : ℝ) := hgood₁.gt_of_ge u hu_nf hdeg_ge
      linarith
    have hTs' : Tstar ⊆ st.right \ B := by
      intro v hv
      rw [mem_sdiff]
      refine ⟨hTs hv, ?_⟩
      intro hvB
      obtain ⟨hvT, hvF, hlt⟩ := mem_mpcPeelRight.mp hvB
      have hv_nf : v ∈ st.right \ F₂ := mem_sdiff.mpr ⟨hvT, hvF⟩
      have hdeg_ge : (1 + ε) * kT ≤ (degRight G st.left v : ℝ) :=
        hkT_upper.trans ((hdegTstar v hv).trans (Nat.cast_le.mpr (degRight_mono hSs v)))
      have hgt : p₂ * kT < (degRight G₂ st.left v : ℝ) := hgood₂.gt_of_ge v hv_nf hdeg_ge
      linarith
    have hF1' : F₁ ⊆ st.left \ A := by
      intro u hu
      rw [mem_sdiff]
      refine ⟨hF1 hu, fun huA ↦ (mem_mpcPeelLeft.mp huA).2.1 hu⟩
    have hF2' : F₂ ⊆ st.right \ B := by
      intro v hv
      rw [mem_sdiff]
      refine ⟨hF2 hv, fun hvB ↦ (mem_mpcPeelRight.mp hvB).2.1 hv⟩
    have hAsub : A ⊆ st.left := (mpcPeelLeft_subset G₁ st.left st.right F₁ p₁ kS).trans sdiff_subset
    have hBsub : B ⊆ st.right :=
      (mpcPeelRight_subset G₂ st.left st.right F₂ p₂ kT).trans sdiff_subset
    have hSle : ((st.left \ A).card : ℝ) ≤ (st.left.card : ℝ) :=
      Nat.cast_le.mpr (card_le_card sdiff_subset)
    have hTle : ((st.right \ B).card : ℝ) ≤ (st.right.card : ℝ) :=
      Nat.cast_le.mpr (card_le_card sdiff_subset)
    refine ⟨rfl, hSs', hTs', sdiff_subset.trans hS0, sdiff_subset.trans hT0, hF1', hF2', ?_⟩
    rcases le_or_gt (z ^ 2 * (st.right.card : ℝ)) (st.left.card : ℝ) with hge | hlt
    · have hAgt : ε / (1 + ε) * (st.left.card : ℝ) - (F₁.card : ℝ) < (A.card : ℝ) := by
        by_contra hle'
        exact hearly (Or.inl ⟨hge, not_lt.mp hle'⟩)
      have hSshr : ((st.left \ A).card : ℝ) ≤ (st.left.card : ℝ) / (1 + ε) + (F₁.card : ℝ) := by
        rw [card_sdiff_of_subset hAsub, Nat.cast_sub (card_le_card hAsub)]
        have hid : (st.left.card : ℝ) - ε / (1 + ε) * (st.left.card : ℝ) =
            (st.left.card : ℝ) / (1 + ε) := by
          field_simp [h1ε.ne']
          ring
        linarith
      refine ⟨cS + 1, cT, by omega, ?_, hTle.trans hcT, fun hct ↦ hSle.trans (hltT hct), ?_⟩
      · calc ((st.left \ A).card : ℝ)
            ≤ (st.left.card : ℝ) / (1 + ε) + (F₁.card : ℝ) := hSshr
          _ ≤ ((S₀.card : ℝ) / (1 + ε) ^ cS + (1 + ε) / ε * (F₁.card : ℝ)) / (1 + ε) +
              (F₁.card : ℝ) := by gcongr
          _ = (S₀.card : ℝ) / (1 + ε) ^ (cS + 1) + (1 + ε) / ε * (F₁.card : ℝ) := by
              rw [pow_succ]
              field_simp [h1ε.ne', hε0.ne']
              ring
      · intro _
        have hTbound : (st.right.card : ℝ) ≤ (st.left.card : ℝ) / z ^ 2 :=
          (le_div_iff₀ (sq_pos_of_pos hz)).mpr (by linarith)
        have hS0le : (st.left.card : ℝ) ≤ (S₀.card : ℝ) := Nat.cast_le.mpr (card_le_card hS0)
        exact (hTle.trans hTbound).trans (div_le_div_of_nonneg_right hS0le (sq_nonneg z))
    · have hBgt : ε / (1 + ε) * (st.right.card : ℝ) - (F₂.card : ℝ) < (B.card : ℝ) := by
        by_contra hle'
        exact hearly (Or.inr ⟨hlt.le, not_lt.mp hle'⟩)
      have hTshr : ((st.right \ B).card : ℝ) ≤ (st.right.card : ℝ) / (1 + ε) + (F₂.card : ℝ) := by
        rw [card_sdiff_of_subset hBsub, Nat.cast_sub (card_le_card hBsub)]
        have hid : (st.right.card : ℝ) - ε / (1 + ε) * (st.right.card : ℝ) =
            (st.right.card : ℝ) / (1 + ε) := by
          field_simp [h1ε.ne']
          ring
        linarith
      refine ⟨cS, cT + 1, by omega, hSle.trans hcS, ?_, ?_, fun hcs ↦ hTle.trans (hltS hcs)⟩
      · calc ((st.right \ B).card : ℝ)
            ≤ (st.right.card : ℝ) / (1 + ε) + (F₂.card : ℝ) := hTshr
          _ ≤ ((T₀.card : ℝ) / (1 + ε) ^ cT + (1 + ε) / ε * (F₂.card : ℝ)) / (1 + ε) +
              (F₂.card : ℝ) := by gcongr
          _ = (T₀.card : ℝ) / (1 + ε) ^ (cT + 1) + (1 + ε) / ε * (F₂.card : ℝ) := by
              rw [pow_succ]
              field_simp [h1ε.ne', hε0.ne']
              ring
      · intro _
        have hT0le : (st.right.card : ℝ) ≤ (T₀.card : ℝ) := Nat.cast_le.mpr (card_le_card hT0)
        exact (hSle.trans hlt.le).trans (mul_le_mul_of_nonneg_left hT0le (sq_nonneg z))

/-- Failure probability bound for `r` steps of `algMPCIterPMF`: `mpcLoopInv` fails with probability
at most `r / n²`. -/
private theorem algMPCIterPMF_inv_fail_prob_le (G : Digraph V) {Sstar Tstar S₀ T₀ : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hSstar : Sstar ⊆ S₀) (hTstar : Tstar ⊆ T₀)
    {n : ℕ} (hn : 2 ≤ n) (hn_ge : S₀.card + T₀.card ≤ n)
    {ε D z α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hDpos : 0 < D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar) (r : ℕ) :
    let F₁ := frozenLeft G S₀ T₀ (D / (2 * z)) α
    let F₂ := frozenRight G S₀ T₀ (D * z / 2) α
    ((algMPCIterPMF G F₁ F₂ n ε D z r ⟨S₀, T₀, false⟩).toOuterMeasure
      {st | ¬mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z r st}).toReal ≤
      (r : ℝ) / (n : ℝ) ^ 2 := by
  classical
  intro F₁ F₂
  have hzstar : 0 < ratio Sstar Tstar := ratio_pos hstar.left_nonempty hstar.right_nonempty
  have hz : 0 < z := lt_of_lt_of_le (div_pos hzstar (by linarith)) hz_low
  have hkS : 0 < D / (2 * z) := by positivity
  have hkT : 0 < D * z / 2 := by positivity
  induction r with
  | zero =>
    have h0 : mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z 0 ⟨S₀, T₀, false⟩ := by
      refine Or.inr ⟨rfl, hSstar, hTstar, Subset.rfl, Subset.rfl, filter_subset _ _,
        filter_subset _ _, 0, 0, rfl, ?_, ?_, fun h ↦ absurd h (lt_irrefl 0),
        fun h ↦ absurd h (lt_irrefl 0)⟩
      · simp only [pow_zero, div_one]
        linarith [show (0 : ℝ) ≤ (1 + ε) / ε * (F₁.card : ℝ) by positivity]
      · simp only [pow_zero, div_one]
        linarith [show (0 : ℝ) ≤ (1 + ε) / ε * (F₂.card : ℝ) by positivity]
    rw [algMPCIterPMF_zero, PMF.toOuterMeasure_pure_apply]
    have hnot : (⟨S₀, T₀, false⟩ : MPCAlgResult V) ∉
        {st | ¬mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z 0 st} := by
      simp [h0]
    rw [ite_eq_right hnot, ENNReal.toReal_zero]
    positivity
  | succ r ih =>
    unfold algMPCIterPMF
    have hbind := toOuterMeasure_bind_failure_toReal_le
      (algMPCIterPMF G F₁ F₂ n ε D z r ⟨S₀, T₀, false⟩)
      (algMPCStepPMF G F₁ F₂ n ε D z)
      {st | mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z r st}
      {st | ¬mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z (r + 1) st}
      (error := 1 / (n : ℝ) ^ 2) (by positivity)
      (fun st _ hst ↦ by
        simp only [Set.mem_ofPred_eq] at hst
        unfold algMPCStepPMF
        split_ifs with hearly
        · have hok : mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z (r + 1) st := by
            rcases hst with ⟨_, happrox⟩ | ⟨hfalse, _⟩
            · exact Or.inl ⟨hearly, happrox⟩
            · simp [hearly] at hfalse
          rw [PMF.toOuterMeasure_pure_apply]
          have hnot : st ∉ {x | ¬mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z (r + 1) x} := by
            simp [hok]
          rw [ite_eq_right hnot, ENNReal.toReal_zero]
          positivity
        · have hfalse : st.returnedEarly = false := Bool.eq_false_iff.mpr hearly
          have hst_orig := hst
          rcases hst with ⟨htrue, _⟩ | ⟨_, hSs, hTs, hS0, hT0, hF1, hF2, _⟩
          · exact False.elim (hearly htrue)
          set E := nonFrozenEdges G st.left st.right F₁ F₂
          set p₁ := sampleProb n ε (D / (2 * z))
          set p₂ := sampleProb n ε (D * z / 2)
          have hEsub : E ⊆ st.left ×ˢ st.right := nonFrozenEdges_subset_product G _ _ _ _
          have hdeg₁ : ∀ u ∈ st.left \ F₁, edgeDegLeft E u = degLeft G st.right u := fun u hu ↦
            edgeDegLeft_nonFrozenEdges G (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2
          have hdeg₂ : ∀ v ∈ st.right \ F₂, edgeDegRight E v = degRight G st.left v := fun v hv ↦
            edgeDegRight_nonFrozenEdges G (mem_sdiff.mp hv).1 (mem_sdiff.mp hv).2
          have hL := sample_left_bad_prob_le G hEsub hdeg₁ hn hε0 hε1 hkS
          have hR := sample_right_bad_prob_le G hEsub hdeg₂ hn hε0 hε1 hkT
          have hstep := toOuterMeasure_bind_failure_toReal_le
            (sampleSubgraphPMF E p₁)
            (fun G₁ ↦ (sampleSubgraphPMF E p₂).map fun G₂ ↦
              algMPCStepDet st.left st.right F₁ F₂ G₁ G₂ ε D z p₁ p₂)
            {G₁ | LeftSampleGood G G₁ (st.left \ F₁) st.right ε (D / (2 * z)) p₁}
            {x | ¬mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z (r + 1) x}
            (error := ((st.right \ F₂).card : ℝ) / (n : ℝ) ^ 3) (by positivity)
            (fun G₁ _ hG₁ ↦ by
              rw [PMF.toOuterMeasure_map_apply]
              refine (toOuterMeasure_toReal_mono_set _ fun G₂ hG₂ ↦ ?_).trans hR
              simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hG₂ ⊢
              intro hG₂good
              exact hG₂ (mpcLoopInv_step G hstar hε0 hDpos hD_high hz_low hz_high hst_orig hfalse
                hG₁ hG₂good))
          have hcard_sum : ((st.left \ F₁).card : ℝ) + ((st.right \ F₂).card : ℝ) ≤ (n : ℝ) := by
            have h1 : (st.left \ F₁).card ≤ S₀.card :=
              card_le_card (sdiff_subset.trans hS0)
            have h2 : (st.right \ F₂).card ≤ T₀.card :=
              card_le_card (sdiff_subset.trans hT0)
            exact_mod_cast (Nat.add_le_add h1 h2).trans hn_ge
          have hcompl :
              {G₁ : Digraph V | LeftSampleGood G G₁ (st.left \ F₁) st.right ε (D / (2 * z)) p₁}ᶜ =
              {G₁ : Digraph V | ¬LeftSampleGood G G₁ (st.left \ F₁) st.right ε (D / (2 * z)) p₁} :=
            rfl
          rw [hcompl] at hstep
          calc _ ≤ ((sampleSubgraphPMF E p₁).toOuterMeasure
                  {G₁ | ¬LeftSampleGood G G₁ (st.left \ F₁) st.right ε (D / (2 * z)) p₁}).toReal +
                ((st.right \ F₂).card : ℝ) / (n : ℝ) ^ 3 := hstep
            _ ≤ ((st.left \ F₁).card : ℝ) / (n : ℝ) ^ 3 +
                ((st.right \ F₂).card : ℝ) / (n : ℝ) ^ 3 := add_le_add hL le_rfl
            _ = (((st.left \ F₁).card : ℝ) + ((st.right \ F₂).card : ℝ)) / (n : ℝ) ^ 3 := by ring
            _ ≤ (n : ℝ) / (n : ℝ) ^ 3 :=
                div_le_div_of_nonneg_right hcard_sum (by positivity)
            _ = 1 / (n : ℝ) ^ 2 := by
                have hn0 : (n : ℝ) ≠ 0 := by
                  have : 0 < n := by omega
                  exact_mod_cast this.ne'
                field_simp [hn0])
    have hcompl_eq :
        {st : MPCAlgResult V | mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z r st}ᶜ =
        {st : MPCAlgResult V | ¬mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z r st} := rfl
    rw [hcompl_eq] at hbind
    calc _ ≤ ((algMPCIterPMF G F₁ F₂ n ε D z r ⟨S₀, T₀, false⟩).toOuterMeasure
            {st | ¬mpcLoopInv G Sstar Tstar S₀ T₀ F₁ F₂ ε D z r st}).toReal +
          1 / (n : ℝ) ^ 2 := hbind
      _ ≤ (r : ℝ) / (n : ℝ) ^ 2 + 1 / (n : ℝ) ^ 2 := add_le_add ih le_rfl
      _ = ((r + 1 : ℕ) : ℝ) / (n : ℝ) ^ 2 := by push_cast; ring

/-- Algebraic reduction step: for `4 / ε ≤ γ` (`γ = (1+ε)^(x/8)`), `t = ⌊x/2⌋`, `c ≥ t / 2` (as
reals), and `f ≤ M / (1+ε)^(x/2)`, we have `M / (1+ε)^c + ((1+ε)/ε) * f ≤ M / γ`. -/
private theorem size_reduction_arith {ε x M f : ℝ} {c : ℕ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hx0 : 0 ≤ x) (hM0 : 0 ≤ M)
    (hbig : 4 / ε ≤ (1 + ε) ^ (x / 8))
    (hc : x / 4 - 1 / 2 ≤ (c : ℝ))
    (hf : f ≤ M / (1 + ε) ^ (x / 2)) :
    M / (1 + ε) ^ c + (1 + ε) / ε * f ≤ M / (1 + ε) ^ (x / 8) := by
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hγpos : 0 < (1 + ε) ^ (x / 8) := Real.rpow_pos_of_pos h1εpos _
  have hterm1 : M / (1 + ε) ^ c ≤ M / (2 * (1 + ε) ^ (x / 8)) := by
    have hpow : 2 * (1 + ε) ^ (x / 8) ≤ (1 + ε) ^ c := by
      have hsqrt_le : (1 + ε) ^ ((1 : ℝ) / 2) ≤ 2 := by
        rw [← Real.sqrt_eq_rpow]
        calc Real.sqrt (1 + ε) ≤ Real.sqrt (2 ^ 2) := Real.sqrt_le_sqrt (by linarith)
          _ = 2 := Real.sqrt_sq (by norm_num)
      have h4le : 2 * (1 + ε) ^ ((1 : ℝ) / 2) ≤ (1 + ε) ^ (x / 8) := by
        have h4 : (4 : ℝ) ≤ 4 / ε := by
          rw [le_div_iff₀ hε0]
          nlinarith
        linarith [h4.trans hbig]
      have hmul : 2 * (1 + ε) ^ (x / 8) * (1 + ε) ^ ((1 : ℝ) / 2) ≤
          (1 + ε) ^ (x / 8) * (1 + ε) ^ (x / 8) := by
        calc 2 * (1 + ε) ^ (x / 8) * (1 + ε) ^ ((1 : ℝ) / 2)
            = (2 * (1 + ε) ^ ((1 : ℝ) / 2)) * (1 + ε) ^ (x / 8) := by ring
          _ ≤ (1 + ε) ^ (x / 8) * (1 + ε) ^ (x / 8) :=
              mul_le_mul_of_nonneg_right h4le hγpos.le
      have hpow_add : (1 + ε) ^ (x / 8) * (1 + ε) ^ (x / 8) = (1 + ε) ^ (x / 4) := by
        rw [← Real.rpow_add h1εpos]
        congr 1; ring
      rw [hpow_add] at hmul
      have hdiv : 2 * (1 + ε) ^ (x / 8) ≤ (1 + ε) ^ (x / 4 - 1 / 2) := by
        rw [Real.rpow_sub h1εpos, le_div_iff₀ (Real.rpow_pos_of_pos h1εpos _)]
        exact hmul
      exact hdiv.trans (by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le h1ε.le hc)
    exact div_le_div_of_nonneg_left hM0 (by positivity) hpow
  have hterm2 : (1 + ε) / ε * f ≤ M / (2 * (1 + ε) ^ (x / 8)) := by
    have hcoef : 2 * ((1 + ε) / ε) ≤ (1 + ε) ^ (3 * x / 8) := by
      have h1 : 2 * ((1 + ε) / ε) ≤ 4 / ε := by
        rw [show 2 * ((1 + ε) / ε) = (2 * (1 + ε)) / ε by ring]
        exact div_le_div_of_nonneg_right (by linarith) hε0.le
      have h2 : (1 + ε) ^ (x / 8) ≤ (1 + ε) ^ (3 * x / 8) :=
        Real.rpow_le_rpow_of_exponent_le h1ε.le (by linarith)
      exact (h1.trans hbig).trans h2
    have hprod : 2 * ((1 + ε) / ε) * (1 + ε) ^ (x / 8) ≤ (1 + ε) ^ (x / 2) := by
      calc 2 * ((1 + ε) / ε) * (1 + ε) ^ (x / 8)
          ≤ (1 + ε) ^ (3 * x / 8) * (1 + ε) ^ (x / 8) :=
            mul_le_mul_of_nonneg_right hcoef hγpos.le
        _ = (1 + ε) ^ (x / 2) := by
            rw [← Real.rpow_add h1εpos]
            congr 1; ring
    have hstep1 : (1 + ε) / ε * f ≤ (1 + ε) / ε * (M / (1 + ε) ^ (x / 2)) :=
      mul_le_mul_of_nonneg_left hf (by positivity)
    have hstep2 : (1 + ε) / ε * (M / (1 + ε) ^ (x / 2)) ≤ M / (2 * (1 + ε) ^ (x / 8)) := by
      rw [show (1 + ε) / ε * (M / (1 + ε) ^ (x / 2)) =
          ((1 + ε) / ε * M) / (1 + ε) ^ (x / 2) by ring]
      rw [div_le_div_iff₀ (Real.rpow_pos_of_pos h1εpos _) (by positivity)]
      calc (1 + ε) / ε * M * (2 * (1 + ε) ^ (x / 8))
          = M * (2 * ((1 + ε) / ε) * (1 + ε) ^ (x / 8)) := by ring
        _ ≤ M * (1 + ε) ^ (x / 2) := mul_le_mul_of_nonneg_left hprod hM0
    exact hstep1.trans hstep2
  have hsum : M / (2 * (1 + ε) ^ (x / 8)) + M / (2 * (1 + ε) ^ (x / 8)) =
      M / (1 + ε) ^ (x / 8) := by ring
  linarith

/-- Deterministic deduction of Lemma 4.2's disjunction from `mpcLoopInv` after `t = mpcSteps n ε δ`
steps when `mpcFrozenEarlyCond` failed and `4 / ε ≤ mpcGamma n ε δ`. -/
private theorem lemma_mpc_converge_of_inv (G : Digraph V) {Sstar Tstar S₀ T₀ : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    {n : ℕ} {ε δ D z α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα_ge : mpcAlphaRepaired n ε δ ≤ α)
    (hbig : 4 / ε ≤ mpcGamma n ε δ)
    (hz : 0 < z)
    (hnot_frozen : ¬mpcFrozenEarlyCond S₀ T₀ (frozenLeft G S₀ T₀ (D / (2 * z)) α)
      (frozenRight G S₀ T₀ (D * z / 2) α) z α)
    {st : MPCAlgResult V}
    (hinv : mpcLoopInv G Sstar Tstar S₀ T₀
      (frozenLeft G S₀ T₀ (D / (2 * z)) α) (frozenRight G S₀ T₀ (D * z / 2) α)
      ε D z (mpcSteps n ε δ) st) :
    (st.returnedEarly = true ∧ st.left.Nonempty ∧ st.right.Nonempty ∧
      D / (2 * (1 + ε) ^ 2) ≤ density G st.left st.right) ∨
    (st.returnedEarly = false ∧ Sstar ⊆ st.left ∧ Tstar ⊆ st.right ∧
      st.left ⊆ S₀ ∧ st.right ⊆ T₀ ∧
      ((st.left.card : ℝ) ≤ (S₀.card : ℝ) / mpcGamma n ε δ ∨
       (st.right.card : ℝ) ≤ (T₀.card : ℝ) / mpcGamma n ε δ)) := by
  rcases hinv with ⟨htrue, happrox⟩ |
    ⟨hfalse, hSs, hTs, hS0, hT0, _, _, cS, cT, hsum, hcS, hcT, hltT, hltS⟩
  · exact Or.inl ⟨htrue, happrox⟩
  refine Or.inr ⟨hfalse, hSs, hTs, hS0, hT0, ?_⟩
  set x := Real.sqrt (δ * Real.logb (1 + ε) (n : ℝ))
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have h1ε : 1 < 1 + ε := by linarith
  have h1εpos : 0 < 1 + ε := by linarith
  have hαpos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos h1εpos x) hα_ge
  have hS0ne : S₀.Nonempty := hstar.left_nonempty.mono (hSs.trans hS0)
  have hT0ne : T₀.Nonempty := hstar.right_nonempty.mono (hTs.trans hT0)
  have hS0pos : (0 : ℝ) < S₀.card := Nat.cast_pos.mpr hS0ne.card_pos
  have hT0pos : (0 : ℝ) < T₀.card := Nat.cast_pos.mpr hT0ne.card_pos
  set F₁ := frozenLeft G S₀ T₀ (D / (2 * z)) α
  set F₂ := frozenRight G S₀ T₀ (D * z / 2) α
  have hf1 : (F₁.card : ℝ) < z * Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / α :=
    lt_of_not_ge fun h ↦ hnot_frozen (Or.inl h)
  have hf2 : (F₂.card : ℝ) < Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / (z * α) :=
    lt_of_not_ge fun h ↦ hnot_frozen (Or.inr h)
  have ht_ge : x / 2 - 1 ≤ (mpcSteps n ε δ : ℝ) := by
    unfold mpcSteps
    have := Nat.lt_floor_add_one (x / 2)
    linarith
  have hγ_le_α : mpcGamma n ε δ ≤ (1 + ε) ^ x :=
    Real.rpow_le_rpow_of_exponent_le h1ε.le (by linarith)
  have hx_ge2 : 2 ≤ x := by
    have h4 : (1 + ε) ^ (1 : ℝ) < (1 + ε) ^ (x / 8) := by
      rw [Real.rpow_one]
      have : 1 + ε < 4 / ε := by
        rw [lt_div_iff₀ hε0]; nlinarith
      exact this.trans_le hbig
    have := (Real.rpow_lt_rpow_left_iff h1ε).mp h4
    linarith
  rcases le_or_gt (z ^ 2 * (T₀.card : ℝ)) (S₀.card : ℝ) with hST | hTS
  · set c := (S₀.card : ℝ) / (z ^ 2 * (T₀.card : ℝ))
    have hc1 : 1 ≤ c := (one_le_div (by positivity)).mpr hST
    have hf1_bound : (F₁.card : ℝ) ≤ (S₀.card : ℝ) / (1 + ε) ^ (x / 2) := by
      have hsq : z * Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) ≤ (S₀.card : ℝ) := by
        rw [show z * Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) =
            Real.sqrt (z ^ 2 * ((S₀.card : ℝ) * (T₀.card : ℝ))) by
          rw [Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]]
        rw [Real.sqrt_le_left hS0pos.le]
        nlinarith
      have hα_half : (1 + ε) ^ (x / 2) ≤ α :=
        (Real.rpow_le_rpow_of_exponent_le h1ε.le (by linarith)).trans hα_ge
      calc (F₁.card : ℝ) ≤ z * Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / α := hf1.le
        _ ≤ (S₀.card : ℝ) / α := div_le_div_of_nonneg_right hsq hαpos.le
        _ ≤ (S₀.card : ℝ) / (1 + ε) ^ (x / 2) :=
            div_le_div_of_nonneg_left hS0pos.le (Real.rpow_pos_of_pos h1εpos _) hα_half
    by_cases hc_small : c ≤ (1 + ε) ^ x
    · have hf2_bound : (F₂.card : ℝ) ≤ (T₀.card : ℝ) / (1 + ε) ^ (x / 2) := by
        have hsq : Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / z =
            Real.sqrt c * (T₀.card : ℝ) := by
          have hzT0 : 0 ≤ z * (T₀.card : ℝ) := mul_nonneg hz.le hT0pos.le
          have hS0eq : (S₀.card : ℝ) = c * (z ^ 2 * (T₀.card : ℝ)) :=
            (div_eq_iff (by positivity : z ^ 2 * (T₀.card : ℝ) ≠ 0)).mp rfl
          have hprod : (S₀.card : ℝ) * (T₀.card : ℝ) = c * (z * (T₀.card : ℝ)) ^ 2 := by
            rw [hS0eq]; ring
          rw [hprod, Real.sqrt_mul (by linarith), Real.sqrt_sq hzT0,
            show Real.sqrt c * (z * (T₀.card : ℝ)) / z =
              (z * (Real.sqrt c * (T₀.card : ℝ))) / z by ring,
            mul_div_cancel_left₀ _ hz.ne']
        have hsqrtc : Real.sqrt c ≤ (1 + ε) ^ (x / 2) := by
          rw [Real.sqrt_le_left (Real.rpow_pos_of_pos h1εpos _).le, ← Real.rpow_natCast,
            ← Real.rpow_mul h1εpos.le, Nat.cast_ofNat, div_mul_cancel₀ x two_ne_zero]
          exact hc_small
        calc (F₂.card : ℝ) ≤ Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / (z * α) := hf2.le
          _ = (Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / z) / α := by ring
          _ = Real.sqrt c * (T₀.card : ℝ) / α := by rw [hsq]
          _ ≤ (1 + ε) ^ (x / 2) * (T₀.card : ℝ) / (1 + ε) ^ x := by
              calc Real.sqrt c * (T₀.card : ℝ) / α
                  ≤ (1 + ε) ^ (x / 2) * (T₀.card : ℝ) / α :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrtc hT0pos.le)
                      hαpos.le
                _ ≤ (1 + ε) ^ (x / 2) * (T₀.card : ℝ) / (1 + ε) ^ x :=
                    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos h1εpos _) hα_ge
          _ = (T₀.card : ℝ) / (1 + ε) ^ (x / 2) := by
              have hsplit : (1 + ε) ^ x = (1 + ε) ^ (x / 2) * (1 + ε) ^ (x / 2) := by
                rw [← Real.rpow_add h1εpos]; congr 1; ring
              rw [hsplit]
              field_simp [(Real.rpow_pos_of_pos h1εpos (x / 2)).ne']
      rcases le_or_gt cT cS with hle | hlt
      · left
        have hcS_ge : x / 4 - 1 / 2 ≤ (cS : ℝ) := by
          have : (mpcSteps n ε δ : ℝ) ≤ 2 * (cS : ℝ) := by
            exact_mod_cast (show mpcSteps n ε δ ≤ 2 * cS by omega)
          linarith
        exact hcS.trans (size_reduction_arith hε0 hε1 hx0 hS0pos.le hbig hcS_ge hf1_bound)
      · right
        have hcT_ge : x / 4 - 1 / 2 ≤ (cT : ℝ) := by
          have : (mpcSteps n ε δ : ℝ) ≤ 2 * (cT : ℝ) := by
            exact_mod_cast (show mpcSteps n ε δ ≤ 2 * cT by omega)
          linarith
        exact hcT.trans (size_reduction_arith hε0 hε1 hx0 hT0pos.le hbig hcT_ge hf2_bound)
    · left
      rcases Nat.eq_zero_or_pos cT with rfl | hcTpos
      · have hcS_eq : cS = mpcSteps n ε δ := by omega
        have hcS_ge : x / 4 - 1 / 2 ≤ (cS : ℝ) := by
          rw [hcS_eq]
          linarith
        exact hcS.trans (size_reduction_arith hε0 hε1 hx0 hS0pos.le hbig hcS_ge hf1_bound)
      · have hle1 : (st.left.card : ℝ) ≤ z ^ 2 * (T₀.card : ℝ) := hltT hcTpos
        have heq : z ^ 2 * (T₀.card : ℝ) = (S₀.card : ℝ) / c := by
          simp only [c]
          field_simp [hz.ne', hT0pos.ne', hS0pos.ne']
        have hcgt : (1 + ε) ^ x < c := not_le.mp hc_small
        calc (st.left.card : ℝ) ≤ (S₀.card : ℝ) / c := heq ▸ hle1
          _ ≤ (S₀.card : ℝ) / (1 + ε) ^ x :=
              div_le_div_of_nonneg_left hS0pos.le (Real.rpow_pos_of_pos h1εpos _) hcgt.le
          _ ≤ (S₀.card : ℝ) / mpcGamma n ε δ :=
              div_le_div_of_nonneg_left hS0pos.le (Real.rpow_pos_of_pos h1εpos _) hγ_le_α
  · set c := z ^ 2 * (T₀.card : ℝ) / (S₀.card : ℝ)
    have hc1 : 1 ≤ c := (one_le_div hS0pos).mpr hTS.le
    have hf2_bound : (F₂.card : ℝ) ≤ (T₀.card : ℝ) / (1 + ε) ^ (x / 2) := by
      have hsq : Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / z ≤ (T₀.card : ℝ) := by
        rw [div_le_iff₀ hz, Real.sqrt_le_left (by positivity)]
        nlinarith
      have hα_half : (1 + ε) ^ (x / 2) ≤ α :=
        (Real.rpow_le_rpow_of_exponent_le h1ε.le (by linarith)).trans hα_ge
      calc (F₂.card : ℝ) ≤ Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / (z * α) := hf2.le
        _ = (Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / z) / α := by ring
        _ ≤ (T₀.card : ℝ) / α := div_le_div_of_nonneg_right hsq hαpos.le
        _ ≤ (T₀.card : ℝ) / (1 + ε) ^ (x / 2) :=
            div_le_div_of_nonneg_left hT0pos.le (Real.rpow_pos_of_pos h1εpos _) hα_half
    by_cases hc_small : c ≤ (1 + ε) ^ x
    · have hf1_bound : (F₁.card : ℝ) ≤ (S₀.card : ℝ) / (1 + ε) ^ (x / 2) := by
        have hsq : z * Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) =
            Real.sqrt c * (S₀.card : ℝ) := by
          have hT0eq : z ^ 2 * (T₀.card : ℝ) = c * (S₀.card : ℝ) :=
            (div_eq_iff hS0pos.ne').mp rfl
          rw [show z * Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) =
              Real.sqrt ((S₀.card : ℝ) * (z ^ 2 * (T₀.card : ℝ))) by
            rw [show (S₀.card : ℝ) * (z ^ 2 * (T₀.card : ℝ)) =
                z ^ 2 * ((S₀.card : ℝ) * (T₀.card : ℝ)) by ring,
              Real.sqrt_mul (sq_nonneg z), Real.sqrt_sq hz.le]]
          rw [hT0eq, show (S₀.card : ℝ) * (c * (S₀.card : ℝ)) = c * (S₀.card : ℝ) ^ 2 by ring,
            Real.sqrt_mul (by linarith), Real.sqrt_sq hS0pos.le]
        have hsqrtc : Real.sqrt c ≤ (1 + ε) ^ (x / 2) := by
          rw [Real.sqrt_le_left (Real.rpow_pos_of_pos h1εpos _).le, ← Real.rpow_natCast,
            ← Real.rpow_mul h1εpos.le, Nat.cast_ofNat, div_mul_cancel₀ x two_ne_zero]
          exact hc_small
        calc (F₁.card : ℝ) ≤ z * Real.sqrt ((S₀.card : ℝ) * (T₀.card : ℝ)) / α := hf1.le
          _ = Real.sqrt c * (S₀.card : ℝ) / α := by rw [hsq]
          _ ≤ (1 + ε) ^ (x / 2) * (S₀.card : ℝ) / (1 + ε) ^ x := by
              calc Real.sqrt c * (S₀.card : ℝ) / α
                  ≤ (1 + ε) ^ (x / 2) * (S₀.card : ℝ) / α :=
                    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrtc hS0pos.le)
                      hαpos.le
                _ ≤ (1 + ε) ^ (x / 2) * (S₀.card : ℝ) / (1 + ε) ^ x :=
                    div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos h1εpos _) hα_ge
          _ = (S₀.card : ℝ) / (1 + ε) ^ (x / 2) := by
              have hsplit : (1 + ε) ^ x = (1 + ε) ^ (x / 2) * (1 + ε) ^ (x / 2) := by
                rw [← Real.rpow_add h1εpos]; congr 1; ring
              rw [hsplit]
              field_simp [(Real.rpow_pos_of_pos h1εpos (x / 2)).ne']
      rcases le_or_gt cT cS with hle | hlt
      · left
        have hcS_ge : x / 4 - 1 / 2 ≤ (cS : ℝ) := by
          have : (mpcSteps n ε δ : ℝ) ≤ 2 * (cS : ℝ) := by
            exact_mod_cast (show mpcSteps n ε δ ≤ 2 * cS by omega)
          linarith
        exact hcS.trans (size_reduction_arith hε0 hε1 hx0 hS0pos.le hbig hcS_ge hf1_bound)
      · right
        have hcT_ge : x / 4 - 1 / 2 ≤ (cT : ℝ) := by
          have : (mpcSteps n ε δ : ℝ) ≤ 2 * (cT : ℝ) := by
            exact_mod_cast (show mpcSteps n ε δ ≤ 2 * cT by omega)
          linarith
        exact hcT.trans (size_reduction_arith hε0 hε1 hx0 hT0pos.le hbig hcT_ge hf2_bound)
    · right
      rcases Nat.eq_zero_or_pos cS with rfl | hcSpos
      · have hcT_eq : cT = mpcSteps n ε δ := by omega
        have hcT_ge : x / 4 - 1 / 2 ≤ (cT : ℝ) := by
          rw [hcT_eq]
          linarith
        exact hcT.trans (size_reduction_arith hε0 hε1 hx0 hT0pos.le hbig hcT_ge hf2_bound)
      · have hle1 : (st.right.card : ℝ) ≤ (S₀.card : ℝ) / z ^ 2 := hltS hcSpos
        have heq : (S₀.card : ℝ) / z ^ 2 = (T₀.card : ℝ) / c := by
          simp only [c]
          field_simp [hz.ne', hT0pos.ne', hS0pos.ne']
        have hcgt : (1 + ε) ^ x < c := not_le.mp hc_small
        calc (st.right.card : ℝ) ≤ (T₀.card : ℝ) / c := heq ▸ hle1
          _ ≤ (T₀.card : ℝ) / (1 + ε) ^ x :=
              div_le_div_of_nonneg_left hT0pos.le (Real.rpow_pos_of_pos h1εpos _) hcgt.le
          _ ≤ (T₀.card : ℝ) / mpcGamma n ε δ :=
              div_le_div_of_nonneg_left hT0pos.le (Real.rpow_pos_of_pos h1εpos _) hγ_le_α

/-- Lower-bound-free version of Lemma 4.2: for any `0 < D ≤ density G Sstar Tstar / (1 + ε)^2`
and `z` in the parameter window, with probability at least `1 - t / n²` Algorithm 2 either returns
early with `D / (2 * (1 + ε)^2) ≤ density G res.left res.right`, or preserves `(S*, T*)` and shrinks
`|S|` or `|T|` by at least `γ = mpcGamma n ε δ`. -/
theorem lemma_mpc_converge_density_ge (G : Digraph V) {Sstar Tstar S T : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hSstar : Sstar ⊆ S) (hTstar : Tstar ⊆ T)
    {n : ℕ} (hn : 2 ≤ n) (hn_ge : S.card + T.card ≤ n)
    {ε δ D z α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα_ge : mpcAlphaRepaired n ε δ ≤ α)
    (hbig : 4 / ε ≤ mpcGamma n ε δ)
    (hDpos : 0 < D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar) :
    1 - (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 ≤
      ((algMPCWithAlpha G S T n ε δ D z α).toOuterMeasure
        {res |
          (res.returnedEarly = true ∧ res.left.Nonempty ∧ res.right.Nonempty ∧
            D / (2 * (1 + ε) ^ 2) ≤ density G res.left res.right) ∨
          (res.returnedEarly = false ∧ Sstar ⊆ res.left ∧ Tstar ⊆ res.right ∧
            res.left ⊆ S ∧ res.right ⊆ T ∧
            ((res.left.card : ℝ) ≤ (S.card : ℝ) / mpcGamma n ε δ ∨
             (res.right.card : ℝ) ≤ (T.card : ℝ) / mpcGamma n ε δ))}).toReal := by
  have h1εpos : 0 < 1 + ε := by linarith
  have hzstar : 0 < ratio Sstar Tstar := ratio_pos hstar.left_nonempty hstar.right_nonempty
  have hz : 0 < z := lt_of_lt_of_le (div_pos hzstar h1εpos) hz_low
  have hαpos : 0 < α := lt_of_lt_of_le (Real.rpow_pos_of_pos h1εpos _) hα_ge
  unfold algMPCWithAlpha
  dsimp only
  split_ifs with hearly
  · have hok : D / (2 * (1 + ε) ^ 2) ≤ density G S T :=
      density_ge_of_mpcFrozenEarlyCond G hε0 hDpos hz hαpos
        (hstar.left_nonempty.mono hSstar) (hstar.right_nonempty.mono hTstar) hearly
    rw [PMF.toOuterMeasure_pure_apply]
    have hmem : (⟨S, T, true⟩ : MPCAlgResult V) ∈
        {res |
          (res.returnedEarly = true ∧ res.left.Nonempty ∧ res.right.Nonempty ∧
            D / (2 * (1 + ε) ^ 2) ≤ density G res.left res.right) ∨
          (res.returnedEarly = false ∧ Sstar ⊆ res.left ∧ Tstar ⊆ res.right ∧
            res.left ⊆ S ∧ res.right ⊆ T ∧
            ((res.left.card : ℝ) ≤ (S.card : ℝ) / mpcGamma n ε δ ∨
             (res.right.card : ℝ) ≤ (T.card : ℝ) / mpcGamma n ε δ))} :=
      Or.inl ⟨rfl, hstar.left_nonempty.mono hSstar, hstar.right_nonempty.mono hTstar, hok⟩
    rw [ite_eq_left hmem, ENNReal.toReal_one]
    linarith [show (0 : ℝ) ≤ (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 by positivity]
  · set F₁ := frozenLeft G S T (D / (2 * z)) α
    set F₂ := frozenRight G S T (D * z / 2) α
    set goalSet : Set (MPCAlgResult V) :=
      {res |
        (res.returnedEarly = true ∧ res.left.Nonempty ∧ res.right.Nonempty ∧
          D / (2 * (1 + ε) ^ 2) ≤ density G res.left res.right) ∨
        (res.returnedEarly = false ∧ Sstar ⊆ res.left ∧ Tstar ⊆ res.right ∧
          res.left ⊆ S ∧ res.right ⊆ T ∧
          ((res.left.card : ℝ) ≤ (S.card : ℝ) / mpcGamma n ε δ ∨
           (res.right.card : ℝ) ≤ (T.card : ℝ) / mpcGamma n ε δ))}
    have hsub : goalSetᶜ ⊆ {st | ¬mpcLoopInv G Sstar Tstar S T F₁ F₂ ε D z (mpcSteps n ε δ) st} :=
      fun st hst hinv ↦ hst (lemma_mpc_converge_of_inv G hstar hε0 hε1 hα_ge hbig hz hearly hinv)
    have hfail := (toOuterMeasure_toReal_mono_set _ hsub).trans
      (algMPCIterPMF_inv_fail_prob_le G hstar hSstar hTstar hn hn_ge hε0 hε1 hDpos
        hD_high hz_low hz_high (mpcSteps n ε δ))
    have hadd := toOuterMeasure_toReal_add_compl
      (algMPCIterPMF G F₁ F₂ n ε D z (mpcSteps n ε δ) ⟨S, T, false⟩) goalSet
    linarith

/-- **Lemma 4.2 (`lemma:mpc-converge`, general `α ≥ mpcAlphaRepaired`)**: for any `α` at least
`mpcAlphaRepaired n ε δ`, any ambient `n ≥ |S| + |T|` satisfying the large-`n` threshold
`4 / ε ≤ mpcGamma n ε δ` (`main.tex:739`), and guesses `(D, z)` in the parameter window of
Lemma 4.2, with probability at least `1 - t / n²` Algorithm 2 either returns early with a
`2(1+ε)^6`-approximate densest subgraph, or preserves `(S*, T*)` inside `(S, T)` and shrinks `|S|`
or `|T|` by at least `γ = mpcGamma n ε δ`. -/
theorem lemma_mpc_converge_gen (G : Digraph V) {Sstar Tstar S T : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hSstar : Sstar ⊆ S) (hTstar : Tstar ⊆ T)
    {n : ℕ} (hn : 2 ≤ n) (hn_ge : S.card + T.card ≤ n)
    {ε δ D z α : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα_ge : mpcAlphaRepaired n ε δ ≤ α)
    (hbig : 4 / ε ≤ mpcGamma n ε δ)
    (hDpos : 0 < D)
    (hD_low : density G Sstar Tstar / (1 + ε) ^ 3 ≤ D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar) :
    1 - (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 ≤
      ((algMPCWithAlpha G S T n ε δ D z α).toOuterMeasure
        {res |
          (res.returnedEarly = true ∧
            IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) res.left res.right) ∨
          (res.returnedEarly = false ∧ Sstar ⊆ res.left ∧ Tstar ⊆ res.right ∧
            res.left ⊆ S ∧ res.right ⊆ T ∧
            ((res.left.card : ℝ) ≤ (S.card : ℝ) / mpcGamma n ε δ ∨
             (res.right.card : ℝ) ≤ (T.card : ℝ) / mpcGamma n ε δ))}).toReal := by
  refine (lemma_mpc_converge_density_ge G hstar hSstar hTstar hn hn_ge hε0 hε1 hα_ge hbig hDpos
    hD_high hz_low hz_high).trans (toOuterMeasure_toReal_mono_set _ fun res hres ↦ ?_)
  rcases hres with ⟨ht, hS, hT, hden⟩ | hshr
  · exact Or.inl ⟨ht, isApprox_of_density_ge_D G hstar hε0 hD_low hS hT hden⟩
  · exact Or.inr hshr

/-- **Lemma 4.2 (`lemma:mpc-converge`)** for `algMPC` (with repaired `α = mpcAlphaRepaired n ε δ`)
on a bipartite graph `G = (S, T, E)` with `n = |S| + |T|`. -/
theorem lemma_mpc_converge (G : Digraph V) {Sstar Tstar S T : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hSstar : Sstar ⊆ S) (hTstar : Tstar ⊆ T)
    {ε δ D z : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hbig : 4 / ε ≤ mpcGamma (S.card + T.card) ε δ)
    (hDpos : 0 < D)
    (hD_low : density G Sstar Tstar / (1 + ε) ^ 3 ≤ D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar) :
    let n := S.card + T.card
    1 - (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 ≤
      ((algMPC G S T n ε δ D z).toOuterMeasure
        {res |
          IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) res.left res.right ∨
          ((∃ S' T' : Finset V, S' ⊆ res.left ∧ T' ⊆ res.right ∧
              IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) S' T') ∧
            ((res.left.card : ℝ) ≤ (S.card : ℝ) / mpcGamma n ε δ ∨
             (res.right.card : ℝ) ≤ (T.card : ℝ) / mpcGamma n ε δ))}).toReal := by
  intro n
  have hn2 : 2 ≤ n := by
    have h1 := (hstar.left_nonempty.mono hSstar).card_pos
    have h2 := (hstar.right_nonempty.mono hTstar).card_pos
    omega
  have hgen := lemma_mpc_converge_gen G hstar hSstar hTstar hn2 le_rfl hε0 hε1 le_rfl hbig
    hDpos hD_low hD_high hz_low hz_high
  refine hgen.trans (toOuterMeasure_toReal_mono_set _ fun res hres ↦ ?_)
  rcases hres with ⟨_, happrox⟩ | ⟨_, hSs, hTs, _, _, hshr⟩
  · exact Or.inl happrox
  · refine Or.inr ⟨⟨Sstar, Tstar, hSs, hTs, ?_⟩, hshr⟩
    rw [isApproxDensestSubgraph_iff_of_isDensestSubgraph hstar]
    refine ⟨hstar.left_nonempty, hstar.right_nonempty, ?_⟩
    have h1 : (1 : ℝ) ≤ 2 * (1 + ε) ^ 6 := by
      have : (1 : ℝ) ≤ (1 + ε) ^ 6 := one_le_pow₀ (by linarith)
      linarith
    nlinarith [density_nonneg G Sstar Tstar]

/-- **Lemma 4.2 (`lemma:mpc-converge`)** also holds for `algMPCLiteral` (with literal
`main.tex:586` `α = (1+ε)^√(log_{1+ε} n)`) for `δ ∈ (0, 1]` and sufficiently large `n`. -/
theorem lemma_mpc_converge_literal (G : Digraph V) {Sstar Tstar S T : Finset V}
    (hstar : IsDensestSubgraph G Sstar Tstar)
    (hSstar : Sstar ⊆ S) (hTstar : Tstar ⊆ T)
    {ε δ D z : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (hδ1 : δ ≤ 1)
    (hbig : 4 / ε ≤ mpcGamma (S.card + T.card) ε δ)
    (hDpos : 0 < D)
    (hD_low : density G Sstar Tstar / (1 + ε) ^ 3 ≤ D)
    (hD_high : D ≤ density G Sstar Tstar / (1 + ε) ^ 2)
    (hz_low : ratio Sstar Tstar / (1 + ε) ≤ z)
    (hz_high : z ≤ ratio Sstar Tstar) :
    let n := S.card + T.card
    1 - (mpcSteps n ε δ : ℝ) / (n : ℝ) ^ 2 ≤
      ((algMPCLiteral G S T n ε δ D z).toOuterMeasure
        {res |
          IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) res.left res.right ∨
          ((∃ S' T' : Finset V, S' ⊆ res.left ∧ T' ⊆ res.right ∧
              IsApproxDensestSubgraph G (2 * (1 + ε) ^ 6) S' T') ∧
            ((res.left.card : ℝ) ≤ (S.card : ℝ) / mpcGamma n ε δ ∨
             (res.right.card : ℝ) ≤ (T.card : ℝ) / mpcGamma n ε δ))}).toReal := by
  intro n
  have hn2 : 2 ≤ n := by
    have h1 := (hstar.left_nonempty.mono hSstar).card_pos
    have h2 := (hstar.right_nonempty.mono hTstar).card_pos
    omega
  have hlognn : 0 ≤ Real.logb (1 + ε) (n : ℝ) :=
    Real.logb_nonneg (by linarith) (by exact_mod_cast (show 1 ≤ n by omega))
  have hα_ge : mpcAlphaRepaired n ε δ ≤ mpcAlphaLiteral n ε := by
    unfold mpcAlphaRepaired mpcAlphaLiteral
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) (Real.sqrt_le_sqrt ?_)
    nlinarith
  have hgen := lemma_mpc_converge_gen G hstar hSstar hTstar hn2 le_rfl hε0 hε1 hα_ge hbig
    hDpos hD_low hD_high hz_low hz_high
  refine hgen.trans (toOuterMeasure_toReal_mono_set _ fun res hres ↦ ?_)
  rcases hres with ⟨_, happrox⟩ | ⟨_, hSs, hTs, _, _, hshr⟩
  · exact Or.inl happrox
  · refine Or.inr ⟨⟨Sstar, Tstar, hSs, hTs, ?_⟩, hshr⟩
    rw [isApproxDensestSubgraph_iff_of_isDensestSubgraph hstar]
    refine ⟨hstar.left_nonempty, hstar.right_nonempty, ?_⟩
    have h1 : (1 : ℝ) ≤ 2 * (1 + ε) ^ 6 := by
      have : (1 : ℝ) ≤ (1 + ε) ^ 6 := one_le_pow₀ (by linarith)
      linarith
    nlinarith [density_nonneg G Sstar Tstar]

end Lemma42

end Papers.arxiv_2509_21729
