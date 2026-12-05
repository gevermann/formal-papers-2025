module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Samuel Humeau, Mamadou Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny,
"Testing H-freeness on sparse graphs, the case of bounded expansion", arXiv:2511.10230 (v1),
https://arxiv.org/abs/2511.10230. Original paper copyright (c) 2025 Samuel Humeau, Mamadou
Moustapha Kanté, Daniel Mock, Timothé Picavet, and Alexandre Vigny, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Papers.arxiv_2511_10230.Defs
public import Papers.arxiv_2511_10230.FarnessAndCopies
public import Papers.arxiv_2511_10230.BfsModel

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Call `Tester`, Adaptive Random Neighbor Query Trees, and Errata Counterexamples

Formalizes Sections 2.3–2.4 of Humeau, Kanté, Mock, Picavet, and Vigny,
*"Testing $H$-freeness on sparse graphs, the case of bounded expansion"* (`arXiv:2511.10230v1`),
with the adaptive random neighbor query-tree model and genuine-carrier errata counterexamples:

1. **Multi-call `RandomBoundedBFS` and `Tester(n, H, ε, G)`**: `multiBfsOnProb`, `multiBfsProb`,
   `mul_multiBfsOnProb_le_of_isDegreePreservingSubgraph`, `prod_le_multiBfsOnProb_of_mono`,
   `numNonIsolatedComponents`, `testerSingleRoundProb`, `testerRejectProbFromRound`,
   `testerRejectProb`, `testerLiteralRejectProb`, exponential amplification, and active-subgraph
   transfer relating `activeCopyUnionGraph ℋ` to `copyUnionGraph ℋ`.
2. **Adaptive random neighbor oracle model**: `RandomNeighborAlg V` (`ret`, `coin`, `query`),
   `queryCount`, `acceptProb`, `rejectProb`, `seqAnd`, `seqAndList`, `repeatAnd`, and compilation
   of `RandomBoundedBFS` and `Tester` (`queryTupleAlg`, `bfsLayerAlg`, `bfsStateAlg`,
   `multiBfsAlg`, `testerAlg`) with exact probability agreement and query bounds.
3. **Constant-query one-sided testability on graph classes**: universe-polymorphic
   `IsOneSidedConstantQueryTestableOnClass`, `IsSubgraphFreeTestableOnClass`,
   `IsFamilySubgraphFreeTestableOnClass`, and the finite-family reduction.
4. **Errata counterexamples**: `completeGraph (Fin 2)` vs `completeGraph (Fin 3)` under the
   literal small-graph rule, and a 7-in-14 complete binary tree counterexample to exponent
   `d^t + 1` at `d = 2`, `t = 2`, `c = 1/2`.

## Main declarations

* `multiBfsOnProb`, `multiBfsProb`, `mul_multiBfsOnProb_le_of_isDegreePreservingSubgraph`,
  `prod_le_multiBfsOnProb_of_mono`, `numNonIsolatedComponents`, `testerSingleRoundProb`,
  `testerRejectProbFromRound`, `testerRejectProb`, `testerLiteralRejectProb`,
  `testerRejectProb_activeCopyUnionGraph_le`
* `RandomNeighborAlg`, `RandomNeighborAlg.queryCount`, `RandomNeighborAlg.acceptProb`,
  `RandomNeighborAlg.rejectProb`, `RandomNeighborAlg.seqAnd`, `RandomNeighborAlg.seqAndList`,
  `RandomNeighborAlg.repeatAnd`, `queryTupleAlg`, `bfsLayerAlg`, `bfsStateAlg`, `multiBfsAlg`,
  `testerAlg`
* `IsOneSidedConstantQueryTestableOnClass`, `IsSubgraphFreeTestableOnClass`,
  `IsFamilySubgraphFreeTestableOnClass`, `isFamilySubgraphFreeTestableOnClass_of_forall`
* `counterexample_testerLiteralRejectProb_small_graph`, `counterexample_lemma35_literal_exponent`

## Source correspondence

* Random neighbor oracle model and one-sided constant-query testability (`2-prelim.tex:71-83`) ↔
  `RandomNeighborAlg`, `RandomNeighborAlg.queryCount`, `RandomNeighborAlg.acceptProb`,
  `RandomNeighborAlg.rejectProb`, `IsOneSidedConstantQueryTestableOnClass`,
  `IsSubgraphFreeTestableOnClass`.
* Proposition 2.5 (`\label{prop:H-Hh}`, `2-prelim.tex:108-121`) ↔
  `IsFamilySubgraphFreeTestableOnClass`, `isFamilySubgraphFreeTestableOnClass_of_forall`.
* `Tester(n, H, ε, G)` and amplification (`2-prelim.tex:153-158`, `3-graph-version.tex:116-127`,
  `4-td-algorithm.tex:464-476`) ↔ `multiBfsOnProb`, `multiBfsProb`, `numNonIsolatedComponents`,
  `testerSingleRoundProb`, `testerRejectProbFromRound`, `testerRejectProb`, `testerAlg`,
  `two_thirds_lt_one_sub_exp_neg_two`, `two_thirds_lt_testerRejectProbFromRound`,
  `exists_nat_two_thirds_lt_testerRejectProbFromRound`,
  `testerRejectProb_activeCopyUnionGraph_le`.

## Formalization Notes

* **Small-graph branch in `Tester` (`2-prelim.tex:153`)**: The prose states that
  `Tester(n, H, ε, G)` rejects when `|V(H)| > |V(G)|`. Any `G` with `|V(G)| < |V(H)|` is
  vacuously `H`-free, so rejecting breaks one-sided error (`K_3`-freeness on `K_2`,
  `counterexample_testerLiteralRejectProb_small_graph`). Our `testerRejectProb` and `testerAlg`
  accept (`rejectProb = 0`) when `|V(G)| < |V(H)|`.
* **Total query exponent in Lemma 3.5 (`3-graph-version.tex:68-70`,
  `6-conf-appendix.tex:35-38`)**: The literal statement gives exponent `d^t + 1` instead of
  `bfsMaxQueries d t + 1`. At `d = 2`, `t = 2`, `c = 1/2`, the 7-vertex complete binary tree `G'`
  inside a 14-vertex graph `G` is `1/2`-degree preserving yet satisfies
  `randomBoundedBfsProb G 2 2 (· = G') = (1/2)^7 * randomBoundedBfsOnProb G' S 2 2 (· = G') <`
  `(1/2)^(2^2 + 1) * ...` (`counterexample_lemma35_literal_exponent`).
-/

public section

namespace Papers.arxiv_2511_10230

open SimpleGraph
open scoped Finset

private lemma sum_div_card_eq_of_bij {α β : Type*} (s : Finset α) (t : Finset β)
    (f : α → ℝ) (g : β → ℝ) (i : ∀ a ∈ s, β) (hi : ∀ a ha, i a ha ∈ t)
    (i_inj : ∀ a₁ ha₁ a₂ ha₂, i a₁ ha₁ = i a₂ ha₂ → a₁ = a₂)
    (i_surj : ∀ b ∈ t, ∃ a ha, i a ha = b) (hfg : ∀ a ha, f a = g (i a ha)) :
    (∑ a ∈ s, f a) / (s.card : ℝ) = (∑ b ∈ t, g b) / (t.card : ℝ) := by
  rw [Finset.sum_bij i hi i_inj i_surj hfg, Finset.card_bij i hi i_inj i_surj]

/-! ### 1. Multi-Call `RandomBoundedBFS` and `Tester(n, H, ε, G)` -/

section MultiBfsAndTester

variable {W V : Type*} [Fintype V] [DecidableEq V]

/-- Probability that `k` independent calls to `RandomBoundedBFS(G, t, d)`, each starting
uniformly in `S`, produce a union graph `acc ⊔ Out₁ ⊔ ... ⊔ Outₖ` satisfying `P`. -/
noncomputable def multiBfsOnProb (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d : ℕ) : ℕ → SimpleGraph V → (SimpleGraph V → Prop) → ℝ
  | 0, acc, P => by classical exact if P acc then 1 else 0
  | k + 1, acc, P =>
      (∑ v ∈ S, bfsStateExpect G t d (bfsInitState v)
        (fun st ↦ multiBfsOnProb G S t d k (acc ⊔ bfsOutputGraph st) P)) / (S.card : ℝ)

theorem multiBfsOnProb_zero (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t d : ℕ)
    (acc : SimpleGraph V) (P : SimpleGraph V → Prop) [Decidable (P acc)] :
    multiBfsOnProb G S t d 0 acc P = if P acc then 1 else 0 := by
  simp only [multiBfsOnProb]; congr
@[simp] theorem multiBfsOnProb_succ (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d k : ℕ) (acc : SimpleGraph V) (P : SimpleGraph V → Prop) :
    multiBfsOnProb G S t d (k + 1) acc P =
      (∑ v ∈ S, bfsStateExpect G t d (bfsInitState v)
        (fun st ↦ multiBfsOnProb G S t d k (acc ⊔ bfsOutputGraph st) P)) / (S.card : ℝ) := by
  rw [multiBfsOnProb]
theorem multiBfsOnProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t d k : ℕ)
    (acc : SimpleGraph V) (P : SimpleGraph V → Prop) :
    0 ≤ multiBfsOnProb G S t d k acc P := by
  induction k generalizing acc with
  | zero => classical rw [multiBfsOnProb_zero]; split_ifs <;> norm_num
  | succ k ih =>
    rw [multiBfsOnProb_succ]
    exact div_nonneg (Finset.sum_nonneg (fun v _ ↦
      bfsStateExpect_nonneg G t d (bfsInitState v) (fun st ↦ ih _))) (Nat.cast_nonneg _)
theorem multiBfsOnProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t d k : ℕ)
    (acc : SimpleGraph V) (P : SimpleGraph V → Prop) :
    multiBfsOnProb G S t d k acc P ≤ 1 := by
  induction k generalizing acc with
  | zero => classical rw [multiBfsOnProb_zero]; split_ifs <;> norm_num
  | succ k ih =>
    rw [multiBfsOnProb_succ]; rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp
    · rw [div_le_one (Nat.cast_pos.mpr hSne.card_pos)]
      exact (Finset.sum_le_sum (fun v _ ↦
        bfsStateExpect_le_one G t d (bfsInitState v) (fun st ↦ ih _))).trans (by simp)
theorem multiBfsOnProb_mono (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t d k : ℕ)
    (acc : SimpleGraph V) {P₁ P₂ : SimpleGraph V → Prop} (h : ∀ Out, P₁ Out → P₂ Out) :
    multiBfsOnProb G S t d k acc P₁ ≤ multiBfsOnProb G S t d k acc P₂ := by
  induction k generalizing acc with
  | zero =>
    classical rw [multiBfsOnProb_zero, multiBfsOnProb_zero]
    by_cases h1 : P₁ acc
    · simp [h1, h acc h1]
    · simp only [h1, ↓reduceIte]; split_ifs <;> norm_num
  | succ k ih =>
    rw [multiBfsOnProb_succ, multiBfsOnProb_succ]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun v _ ↦
      bfsStateExpect_mono G t d (bfsInitState v) (fun st ↦ ih _))) (Nat.cast_nonneg _)
theorem multiBfsOnProb_congr (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (t d k : ℕ)
    (acc : SimpleGraph V) {P₁ P₂ : SimpleGraph V → Prop} (h : ∀ Out, P₁ Out ↔ P₂ Out) :
    multiBfsOnProb G S t d k acc P₁ = multiBfsOnProb G S t d k acc P₂ :=
  le_antisymm (multiBfsOnProb_mono G S t d k acc (fun Out h1 ↦ (h Out).mp h1))
    (multiBfsOnProb_mono G S t d k acc (fun Out h2 ↦ (h Out).mpr h2))
theorem multiBfsOnProb_eq_zero_of_forall_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (t d k : ℕ) {acc : SimpleGraph V} {P : SimpleGraph V → Prop} (hacc : acc ≤ G)
    (hno : ∀ Out ≤ G, ¬ P Out) : multiBfsOnProb G S t d k acc P = 0 := by
  induction k generalizing acc with
  | zero => classical rw [multiBfsOnProb_zero]; simp [hno acc hacc]
  | succ k ih =>
    rw [multiBfsOnProb_succ, Finset.sum_eq_zero (fun v _ ↦
      bfsStateExpect_eq_zero_of_subset_edgeFinset G t d (by simp) (fun st hst ↦
        ih (sup_le hacc (bfsOutputGraph_le_of_subset_edgeFinset hst)))), zero_div]

/-- Probability that `k` independent calls to `RandomBoundedBFS(G, t, d)` starting uniformly on
`V(G)` yield a union graph satisfying `P`. -/
noncomputable def multiBfsProb (G : SimpleGraph V) [DecidableRel G.Adj] (t d k : ℕ)
    (P : SimpleGraph V → Prop) : ℝ := multiBfsOnProb G Finset.univ t d k ⊥ P
theorem multiBfsProb_def (G : SimpleGraph V) [DecidableRel G.Adj] (t d k : ℕ)
    (P : SimpleGraph V → Prop) :
    multiBfsProb G t d k P = multiBfsOnProb G Finset.univ t d k ⊥ P := by rfl
theorem multiBfsProb_nonneg (G : SimpleGraph V) [DecidableRel G.Adj] (t d k : ℕ)
    (P : SimpleGraph V → Prop) : 0 ≤ multiBfsProb G t d k P :=
  multiBfsOnProb_nonneg G Finset.univ t d k ⊥ P
theorem multiBfsProb_le_one (G : SimpleGraph V) [DecidableRel G.Adj] (t d k : ℕ)
    (P : SimpleGraph V → Prop) : multiBfsProb G t d k P ≤ 1 :=
  multiBfsOnProb_le_one G Finset.univ t d k ⊥ P
theorem multiBfsProb_mono (G : SimpleGraph V) [DecidableRel G.Adj] (t d k : ℕ)
    {P₁ P₂ : SimpleGraph V → Prop} (h : ∀ Out, P₁ Out → P₂ Out) :
    multiBfsProb G t d k P₁ ≤ multiBfsProb G t d k P₂ :=
  multiBfsOnProb_mono G Finset.univ t d k ⊥ h
theorem multiBfsProb_eq_zero_of_forall_le (G : SimpleGraph V) [DecidableRel G.Adj] (t d k : ℕ)
    {P : SimpleGraph V → Prop} (hno : ∀ Out ≤ G, ¬ P Out) : multiBfsProb G t d k P = 0 :=
  multiBfsOnProb_eq_zero_of_forall_le G Finset.univ t d k bot_le hno

/-- Degree-preserving subgraph probability lifting across `k` independent calls to
`RandomBoundedBFS`. -/
theorem mul_multiBfsOnProb_le_of_isDegreePreservingSubgraph
    {G G' : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel G'.Adj]
    {S : Finset V} {c : ℝ} (hdeg : IsDegreePreservingSubgraph G G' S c)
    (hc0 : 0 < c) (hc1 : c ≤ 1) (t d k : ℕ) (acc : SimpleGraph V) (P : SimpleGraph V → Prop) :
    c ^ (k * (bfsMaxQueries d t + 1)) * multiBfsOnProb G' S t d k acc P ≤
      multiBfsOnProb G Finset.univ t d k acc P := by
  induction k generalizing acc with
  | zero => classical simp [multiBfsOnProb_zero]
  | succ k ih =>
    let f' : SimpleGraph V → ℝ := fun Out ↦ multiBfsOnProb G' S t d k (acc ⊔ Out) P
    have hstep := mul_randomBoundedBfsOnExpect_le_of_isDegreePreservingSubgraph hdeg hc0 hc1 t d
      (fun Out ↦ multiBfsOnProb_nonneg G' S t d k (acc ⊔ Out) P) (f := f')
    have hmono := randomBoundedBfsOnExpect_mono G Finset.univ t d (fun Out ↦ ih (acc ⊔ Out))
    rw [randomBoundedBfsOnExpect_const_mul] at hmono
    have hmul := (mul_le_mul_of_nonneg_left hstep (by positivity)).trans hmono
    rw [randomBoundedBfsOnExpect_def, randomBoundedBfsOnExpect_def,
      ← multiBfsOnProb_succ, ← multiBfsOnProb_succ] at hmul
    rw [Nat.add_mul, Nat.one_mul, pow_add, mul_assoc]; exact hmul

/-- If an upward-monotone event `P` is implied by the join of `k` individual events `E i`, then
the product of the single-call success probabilities lower-bounds `multiBfsOnProb`. -/
theorem prod_le_multiBfsOnProb_of_mono (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (t d k : ℕ) (acc : SimpleGraph V) {E : Fin k → SimpleGraph V → Prop}
    {P : SimpleGraph V → Prop} (hmono : ∀ ⦃A B : SimpleGraph V⦄, A ≤ B → P A → P B)
    (hjoin : ∀ Out : Fin k → SimpleGraph V, (∀ i, E i (Out i)) → P (Finset.univ.sup Out)) :
    ∏ i : Fin k, randomBoundedBfsOnProb G S t d (E i) ≤ multiBfsOnProb G S t d k acc P := by
  suffices hgen : ∀ (k : ℕ) (acc : SimpleGraph V) (E : Fin k → SimpleGraph V → Prop),
      (∀ Out : Fin k → SimpleGraph V, (∀ i, E i (Out i)) → P (acc ⊔ Finset.univ.sup Out)) →
        ∏ i : Fin k, randomBoundedBfsOnProb G S t d (E i) ≤ multiBfsOnProb G S t d k acc P from
    hgen k acc E (fun Out hOut ↦ hmono le_sup_right (hjoin Out hOut))
  intro k; induction k with
  | zero =>
    intro acc E hE; classical rw [Finset.univ_eq_empty, Finset.prod_empty, multiBfsOnProb_zero]
    have h0 := hE Fin.elim0 (fun i ↦ Fin.elim0 i)
    simp only [Finset.univ_eq_empty, Finset.sup_empty] at h0
    simp [show P acc by simpa using h0]
  | succ k ih =>
    intro acc E hE; rw [Fin.prod_univ_succ, multiBfsOnProb_succ]
    have hbound : ∀ Out₀, E 0 Out₀ →
        ∏ i : Fin k, randomBoundedBfsOnProb G S t d (E i.succ) ≤
          multiBfsOnProb G S t d k (acc ⊔ Out₀) P := fun Out₀ hOut₀ ↦
      ih (acc ⊔ Out₀) (fun i ↦ E i.succ) (fun Out' hOut' ↦ by
        let Out : Fin (k + 1) → SimpleGraph V := Fin.cons Out₀ Out'
        have hcons : ∀ i : Fin (k + 1), E i (Out i) := fun i ↦
          Fin.cases (motive := fun j ↦ E j (Out j)) (by simpa [Out] using hOut₀)
            (fun j ↦ by simpa [Out] using hOut' j) i
        have hsup : acc ⊔ Out₀ ⊔ Finset.univ.sup Out' = acc ⊔ Finset.univ.sup Out := by
          rw [sup_assoc]; congr 1; rw [Fin.univ_succ, Finset.sup_cons, Finset.sup_map]; rfl
        rw [hsup]; exact hE Out hcons)
    have hrhs := randomBoundedBfsOnProb_mul_le_randomBoundedBfsOnExpect G S t d (P := E 0)
      (f := fun Out₀ ↦ multiBfsOnProb G S t d k (acc ⊔ Out₀) P)
      (fun Out₀ ↦ multiBfsOnProb_nonneg G S t d k (acc ⊔ Out₀) P) hbound
    rwa [randomBoundedBfsOnExpect_def] at hrhs

/-- Number of connected components of the non-isolated induced subgraph of `H`. -/
noncomputable def numNonIsolatedComponents [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] : ℕ := Nat.card (nonIsolatedSubgraph H).ConnectedComponent
theorem numNonIsolatedComponents_def [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    numNonIsolatedComponents H = Nat.card (nonIsolatedSubgraph H).ConnectedComponent := by rfl
theorem numNonIsolatedComponents_pos_of_edgeFinset_nonempty [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (he : H.edgeFinset.Nonempty) : 0 < numNonIsolatedComponents H := by
  rw [numNonIsolatedComponents_def]; obtain ⟨e, _⟩ := edgeFinset_nonempty_nonIsolatedSubgraph he
  induction e using Sym2.ind with
  | _ u _ =>
    have : Nonempty (nonIsolatedSubgraph H).ConnectedComponent :=
      ⟨(nonIsolatedSubgraph H).connectedComponentMk u⟩
    exact Nat.card_pos

/-- Rejection probability of a single iteration of `Tester`. -/
noncomputable def testerSingleRoundProb [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  multiBfsProb G (Fintype.card W) H.maxDegree (numNonIsolatedComponents H)
    (fun Out ↦ Nonempty (SimpleGraph.Copy H Out))
theorem testerSingleRoundProb_def [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    testerSingleRoundProb H G = multiBfsProb G (Fintype.card W) H.maxDegree
      (numNonIsolatedComponents H) (fun Out ↦ Nonempty (SimpleGraph.Copy H Out)) := by rfl
theorem testerSingleRoundProb_nonneg [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ testerSingleRoundProb H G :=
  multiBfsProb_nonneg G _ _ _ _
theorem testerSingleRoundProb_le_one [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] : testerSingleRoundProb H G ≤ 1 :=
  multiBfsProb_le_one G _ _ _ _

/-- Independent amplification `1 - (1 - p)^n` over `n` rounds. -/
def testerRejectProbFromRound (n : ℕ) (p : ℝ) : ℝ := 1 - (1 - p) ^ n
theorem testerRejectProbFromRound_def (n : ℕ) (p : ℝ) :
    testerRejectProbFromRound n p = 1 - (1 - p) ^ n := by rfl
@[simp] theorem testerRejectProbFromRound_zero (n : ℕ) : testerRejectProbFromRound n 0 = 0 := by
  simp [testerRejectProbFromRound]
theorem testerRejectProbFromRound_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ testerRejectProbFromRound n p := by
  rw [testerRejectProbFromRound_def, sub_nonneg]
  exact pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0)
theorem testerRejectProbFromRound_le_one {n : ℕ} {p : ℝ} (hp1 : p ≤ 1) :
    testerRejectProbFromRound n p ≤ 1 := by
  rw [testerRejectProbFromRound_def, sub_le_self_iff]; exact pow_nonneg (sub_nonneg.mpr hp1) n
theorem testerRejectProbFromRound_mono {n : ℕ} {p₁ p₂ : ℝ} (hp₂ : p₂ ≤ 1) (hle : p₁ ≤ p₂) :
    testerRejectProbFromRound n p₁ ≤ testerRejectProbFromRound n p₂ := by
  rw [testerRejectProbFromRound_def, testerRejectProbFromRound_def, sub_le_sub_iff_left]
  exact pow_le_pow_left₀ (sub_nonneg.mpr hp₂) (sub_le_sub_left hle 1) n

theorem pow_mul_testerRejectProbFromRound_le (n : ℕ) {a p q : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq1 : q ≤ 1) (hapq : a * p ≤ q) :
    a ^ n * testerRejectProbFromRound n p ≤ testerRejectProbFromRound n q := by
  have hstep : ∀ m : ℕ, a ^ m * testerRejectProbFromRound m p ≤
      testerRejectProbFromRound m (a * p) := fun m ↦ by
    rw [testerRejectProbFromRound_def, testerRejectProbFromRound_def]
    induction m with
    | zero => simp
    | succ m ih =>
      have hap1 : a * p ≤ 1 := by nlinarith
      rw [show a ^ (m + 1) * (1 - (1 - p) ^ (m + 1)) =
            a ^ (m + 1) * p + a * (1 - p) * (a ^ m * (1 - (1 - p) ^ m)) by
          rw [pow_succ _ m, pow_succ (1 - p) m]; ring,
        show 1 - (1 - a * p) ^ (m + 1) = a * p + (1 - a * p) * (1 - (1 - a * p) ^ m) by
          rw [pow_succ (1 - a * p) m]; ring]
      exact add_le_add (mul_le_mul_of_nonneg_right
        ((pow_le_pow_of_le_one ha0 ha1 (Nat.le_add_left 1 m)).trans_eq (pow_one a)) hp0)
        (mul_le_mul (by nlinarith) ih (mul_nonneg (pow_nonneg ha0 m)
          (sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (sub_le_self 1 hp0))))
          (sub_nonneg.mpr hap1))
  exact (hstep n).trans (testerRejectProbFromRound_mono hq1 hapq)

/-- Exponential threshold `2 / 3 < 1 - e^{-2}` used in amplification. -/
theorem two_thirds_lt_one_sub_exp_neg_two : (2 : ℝ) / 3 < 1 - Real.exp (-2) := by
  have hexp : Real.exp (-2 : ℝ) = Real.exp (-1) * Real.exp (-1) := by
    rw [← Real.exp_add]; norm_num
  have hlt : Real.exp (-2 : ℝ) < 1 / 4 := by
    rw [hexp]; nlinarith [Real.exp_neg_one_lt_half, Real.exp_pos (-1)]
  linarith

theorem two_thirds_lt_testerRejectProbFromRound {n : ℕ} {p : ℝ}
    (hp1 : p ≤ 1) (hnp : 2 ≤ (n : ℝ) * p) :
    (2 : ℝ) / 3 < testerRejectProbFromRound n p := by
  have h1p : 1 - p ≤ Real.exp (-p) := by
    simpa [sub_eq_neg_add] using Real.add_one_le_exp (-p)
  have hpow : (1 - p) ^ n ≤ Real.exp (-((n : ℝ) * p)) := by
    calc (1 - p) ^ n ≤ (Real.exp (-p)) ^ n := pow_le_pow_left₀ (sub_nonneg.mpr hp1) h1p n
      _ = Real.exp (n • (-p)) := (Real.exp_nsmul (-p) n).symm
      _ = Real.exp (-((n : ℝ) * p)) := by rw [nsmul_eq_mul]; ring_nf
  have hexp : Real.exp (-((n : ℝ) * p)) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
  rw [testerRejectProbFromRound_def]; linarith [two_thirds_lt_one_sub_exp_neg_two]

theorem exists_nat_two_thirds_lt_testerRejectProbFromRound {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ n : ℕ, 0 < n ∧ (2 : ℝ) / 3 < testerRejectProbFromRound n p :=
  ⟨⌈(2 : ℝ) / p⌉₊, Nat.ceil_pos.mpr (div_pos two_pos hp0),
    two_thirds_lt_testerRejectProbFromRound hp1 ((div_le_iff₀ hp0).mp (Nat.le_ceil _))⟩

/-- Rejection probability of the repaired one-sided `Tester(n, H, ε, G)`. -/
noncomputable def testerRejectProb [Fintype W] (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if Fintype.card V < Fintype.card W then 0
  else testerRejectProbFromRound n (testerSingleRoundProb H G)

/-- Rejection probability of the literal `Tester(n, H, ε, G)` returning `1` when
`|V(G)| < |V(H)|`. -/
noncomputable def testerLiteralRejectProb [Fintype W] (n : ℕ) (H : SimpleGraph W)
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] : ℝ :=
  if Fintype.card V < Fintype.card W then 1
  else testerRejectProbFromRound n (testerSingleRoundProb H G)

theorem testerRejectProb_def [Fintype W] (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    testerRejectProb n H G = if Fintype.card V < Fintype.card W then 0
      else testerRejectProbFromRound n (testerSingleRoundProb H G) := by rfl
theorem testerLiteralRejectProb_def [Fintype W] (n : ℕ) (H : SimpleGraph W)
    [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] :
    testerLiteralRejectProb n H G = if Fintype.card V < Fintype.card W then 1
      else testerRejectProbFromRound n (testerSingleRoundProb H G) := by rfl
theorem testerRejectProb_nonneg [Fintype W] (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] : 0 ≤ testerRejectProb n H G := by
  rw [testerRejectProb_def]; split_ifs
  · exact le_rfl
  · exact testerRejectProbFromRound_nonneg (testerSingleRoundProb_nonneg H G)
      (testerSingleRoundProb_le_one H G)
theorem testerRejectProb_le_one [Fintype W] (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] : testerRejectProb n H G ≤ 1 := by
  rw [testerRejectProb_def]; split_ifs
  · exact zero_le_one
  · exact testerRejectProbFromRound_le_one (testerSingleRoundProb_le_one H G)
theorem testerRejectProb_eq_zero_of_free [Fintype W] (n : ℕ) {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : H.Free G) :
    testerRejectProb n H G = 0 := by
  rw [testerRejectProb_def]; split_ifs
  · rfl
  · rw [testerSingleRoundProb_def, multiBfsProb_eq_zero_of_forall_le G _ _ _
      (fun Out hle ⟨hcopy⟩ ↦ hfree ⟨copyOfLE hle hcopy⟩), testerRejectProbFromRound_zero]
theorem testerRejectProb_mul [Fintype W] (n m : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    testerRejectProb (n * m) H G = testerRejectProbFromRound m (testerRejectProb n H G) := by
  rw [testerRejectProb_def, testerRejectProb_def]; split_ifs
  · simp
  · simp [testerRejectProbFromRound_def, pow_mul]

section ActiveSubgraphTransfer
private def pushBfsState {S : Finset V} (st : BfsState S) : BfsState V where
  currentVertices := st.currentVertices.map ⟨Subtype.val, Subtype.val_injective⟩
  seenVertices := st.seenVertices.map ⟨Subtype.val, Subtype.val_injective⟩
  finalEdges := st.finalEdges.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
omit [Fintype V] [DecidableEq V] in
private lemma mem_pushBfsState_currentVertices {S : Finset V} (st : BfsState S) (x : V) :
    x ∈ (pushBfsState st).currentVertices ↔ ∃ a ∈ st.currentVertices, a.1 = x := by
  simp [pushBfsState]
omit [Fintype V] [DecidableEq V] in
private lemma mem_pushBfsState_seenVertices {S : Finset V} (st : BfsState S) (x : V) :
    x ∈ (pushBfsState st).seenVertices ↔ ∃ a ∈ st.seenVertices, a.1 = x := by
  simp [pushBfsState]
omit [Fintype V] [DecidableEq V] in
private lemma mem_pushBfsState_finalEdges {S : Finset V} (st : BfsState S) (e : Sym2 V) :
    e ∈ (pushBfsState st).finalEdges ↔ ∃ e₀ ∈ st.finalEdges, Sym2.map Subtype.val e₀ = e := by
  simp [pushBfsState]
omit [Fintype V] [DecidableEq V] in
private def pushSubgraph {S : Finset V} (Out : SimpleGraph S) : SimpleGraph V where
  Adj u w := ∃ hu : u ∈ S, ∃ hw : w ∈ S, Out.Adj ⟨u, hu⟩ ⟨w, hw⟩
  symm := ⟨fun _ _ ⟨hu, hw, hadj⟩ ↦ ⟨hw, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨hu, _, hadj⟩ ↦ Out.loopless.irrefl ⟨_, hu⟩ hadj⟩
omit [Fintype V] [DecidableEq V] in
private lemma pushSubgraph_adj {S : Finset V} (Out : SimpleGraph S) (u w : V) :
    (pushSubgraph Out).Adj u w ↔ ∃ hu : u ∈ S, ∃ hw : w ∈ S, Out.Adj ⟨u, hu⟩ ⟨w, hw⟩ := Iff.rfl
omit [Fintype V] [DecidableEq V] in
private lemma pushSubgraph_bot {S : Finset V} : pushSubgraph (⊥ : SimpleGraph S) = ⊥ := by
  ext u w; rw [pushSubgraph_adj]; simp
omit [Fintype V] [DecidableEq V] in
private lemma pushBfsState_bfsInitState {S : Finset V} (v : S) :
    pushBfsState (bfsInitState v) = bfsInitState v.1 := by
  ext x <;> simp [pushBfsState, bfsInitState_currentVertices, bfsInitState_seenVertices,
    bfsInitState_finalEdges]
omit [Fintype V] [DecidableEq V] in
private lemma bfsOutputGraph_pushBfsState {S : Finset V} (st : BfsState S) :
    bfsOutputGraph (pushBfsState st) = pushSubgraph (bfsOutputGraph st) := by
  ext u w; rw [bfsOutputGraph_adj, pushSubgraph_adj, mem_pushBfsState_finalEdges]
  refine ⟨?_, fun ⟨hu, hw, hadj⟩ ↦ ?_⟩
  · rintro ⟨⟨e, he, heq⟩, hne⟩; induction e using Sym2.ind with
    | _ a b =>
      change s(a.1, b.1) = s(u, w) at heq; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨a.2, b.2,
          (bfsOutputGraph_adj st a b).mpr ⟨he, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
      · exact ⟨b.2, a.2, (bfsOutputGraph_adj st b a).mpr
          ⟨Sym2.eq_swap ▸ he, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  · rcases (bfsOutputGraph_adj st ⟨u, hu⟩ ⟨w, hw⟩).mp hadj with ⟨he, hne⟩
    exact ⟨⟨s(⟨u, hu⟩, ⟨w, hw⟩), he, rfl⟩, fun h ↦ hne (Subtype.ext h)⟩
omit [Fintype V] [DecidableEq V] in
private lemma pushSubgraph_sup {S : Finset V} (A B : SimpleGraph S) :
    pushSubgraph (A ⊔ B) = pushSubgraph A ⊔ pushSubgraph B := by
  ext u w; simp only [pushSubgraph_adj, sup_adj]
  exact ⟨fun ⟨hu, hw, h⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨hu, hw, h1⟩) (fun h2 ↦ Or.inr ⟨hu, hw, h2⟩),
    fun h ↦ h.elim (fun ⟨hu, hw, h1⟩ ↦ ⟨hu, hw, Or.inl h1⟩)
      (fun ⟨hu, hw, h2⟩ ↦ ⟨hu, hw, Or.inr h2⟩)⟩

private lemma validNeighborQueries_activeCopyUnionGraph_bij [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} (ℋ : Finset (SimpleGraph.Copy H G))
    (u : copyUnionVerts ℋ) :
    (∀ r ∈ validNeighborQueries (activeCopyUnionGraph ℋ) u,
        Option.map Subtype.val r ∈ validNeighborQueries (copyUnionGraph ℋ) u.1) ∧
      (∀ r' ∈ validNeighborQueries (copyUnionGraph ℋ) u.1,
        ∃ r ∈ validNeighborQueries (activeCopyUnionGraph ℋ) u,
          Option.map Subtype.val r = r') := by
  have hdeg : (activeCopyUnionGraph ℋ).degree u = (copyUnionGraph ℋ).degree u.1 := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : copyUnionVerts ℋ) _ ↦ w.1)
      (fun w hw ↦ (mem_neighborFinset _ _ _).mpr (activeCopyUnionGraph_adj.mp
        ((mem_neighborFinset _ _ _).mp hw))) (fun _ _ _ _ h ↦ Subtype.ext h) (fun w hw ↦ ?_)
    rw [mem_neighborFinset] at hw
    exact ⟨⟨w, (copyUnionGraph_adj_mem_copyUnionVerts hw).2⟩,
      (mem_neighborFinset _ _ _).mpr (activeCopyUnionGraph_adj.mpr hw), rfl⟩
  refine ⟨fun r hr ↦ ?_, fun r' hr' ↦ ?_⟩
  · cases r with
    | none =>
      exact none_mem_validNeighborQueries_iff.mpr
        (hdeg.symm.trans (none_mem_validNeighborQueries_iff.mp hr))
    | some w =>
      exact some_mem_validNeighborQueries_iff.mpr
        (activeCopyUnionGraph_adj.mp (some_mem_validNeighborQueries_iff.mp hr))
  · cases r' with
    | none =>
      exact ⟨none, none_mem_validNeighborQueries_iff.mpr
        (hdeg.trans (none_mem_validNeighborQueries_iff.mp hr')), rfl⟩
    | some w =>
      have hw := some_mem_validNeighborQueries_iff.mp hr'
      exact ⟨some ⟨w, (copyUnionGraph_adj_mem_copyUnionVerts hw).2⟩,
        some_mem_validNeighborQueries_iff.mpr (activeCopyUnionGraph_adj.mpr hw), rfl⟩
private def equivPushCur {S : Finset V} (st : BfsState S) :
    st.currentVertices ≃ (pushBfsState st).currentVertices where
  toFun u := ⟨u.1.1, (mem_pushBfsState_currentVertices st u.1.1).mpr ⟨u.1, u.2, rfl⟩⟩
  invFun v := ⟨⟨v.1, by
      rcases (mem_pushBfsState_currentVertices st v.1).mp v.2 with ⟨a, _, h⟩; exact h ▸ a.2⟩,
    by rcases (mem_pushBfsState_currentVertices st v.1).mp v.2 with ⟨a, ha, hax⟩
       convert ha using 1; exact Subtype.ext hax.symm⟩
  left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  right_inv := fun ⟨_, _⟩ ↦ rfl
private def pushLayerQuery {S : Finset V} (st : BfsState S) (d : ℕ)
    (q : st.currentVertices → Fin d → Option S) :
    (pushBfsState st).currentVertices → Fin d → Option V :=
  fun v j ↦ Option.map Subtype.val (q ((equivPushCur st).symm v) j)
omit [Fintype V] in
private lemma pushBfsState_bfsNextState {S : Finset V} (st : BfsState S) (d : ℕ)
    (q : st.currentVertices → Fin d → Option S) :
    pushBfsState (bfsNextState d st q) =
      bfsNextState d (pushBfsState st) (pushLayerQuery st d q) := by
  refine BfsState.ext (Finset.ext (fun x ↦ ?_)) (Finset.ext (fun x ↦ ?_))
    (Finset.ext (fun e ↦ ?_))
  · simp only [mem_pushBfsState_currentVertices, mem_pushBfsState_seenVertices,
      bfsNextState_currentVertices, Finset.mem_sdiff, Finset.mem_union,
      mem_bfsQueriedNeighbors_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨w, ⟨⟨u, j, hquj⟩, hnot⟩, rfl⟩
      refine ⟨⟨equivPushCur st u, j, by simp [pushLayerQuery, hquj]⟩, ?_⟩
      rintro (⟨a, ha, hax⟩ | ⟨a, ha, hax⟩) <;> apply hnot <;>
        [left; right] <;> convert ha using 1 <;> exact Subtype.ext hax.symm
    · rintro ⟨⟨v, j, hvj⟩, hnot⟩
      rw [pushLayerQuery, Option.map_eq_some_iff] at hvj; rcases hvj with ⟨w, hwq, rfl⟩
      refine ⟨w, ⟨⟨_, j, hwq⟩, ?_⟩, rfl⟩
      rintro (hw | hw) <;> apply hnot <;> [left; right] <;> exact ⟨w, hw, rfl⟩
  · simp only [mem_pushBfsState_seenVertices, mem_pushBfsState_currentVertices,
      bfsNextState_seenVertices, Finset.mem_union]
    exact ⟨fun ⟨a, h, ha⟩ ↦ h.elim (fun h1 ↦ Or.inl ⟨a, h1, ha⟩) (fun h2 ↦ Or.inr ⟨a, h2, ha⟩),
      fun h ↦ h.elim (fun ⟨a, h1, ha⟩ ↦ ⟨a, Or.inl h1, ha⟩)
        (fun ⟨a, h2, ha⟩ ↦ ⟨a, Or.inr h2, ha⟩)⟩
  · simp only [mem_pushBfsState_finalEdges, bfsNextState_finalEdges, Finset.mem_union,
      mem_bfsQueriedEdges_iff]
    refine ⟨?_, ?_⟩
    · rintro ⟨e₀, he₀ | ⟨u, j, w, hquj, rfl⟩, rfl⟩
      · exact Or.inl ⟨e₀, he₀, rfl⟩
      · exact Or.inr ⟨equivPushCur st u, j, w.1, by simp [pushLayerQuery, hquj], rfl⟩
    · rintro (⟨e₀, he₀, rfl⟩ | ⟨v, j, y, hvj, rfl⟩)
      · exact ⟨e₀, Or.inl he₀, rfl⟩
      · rw [pushLayerQuery, Option.map_eq_some_iff] at hvj; rcases hvj with ⟨w, hwq, rfl⟩
        exact ⟨s(((equivPushCur st).symm v).1, w), Or.inr ⟨_, j, w, hwq, rfl⟩, rfl⟩
private lemma bfsStateExpect_activeCopyUnionGraph [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} (ℋ : Finset (SimpleGraph.Copy H G))
    (t d : ℕ) (st : BfsState (copyUnionVerts ℋ)) (f : BfsState V → ℝ) :
    bfsStateExpect (activeCopyUnionGraph ℋ) t d st (fun s ↦ f (pushBfsState s)) =
      bfsStateExpect (copyUnionGraph ℋ) t d (pushBfsState st) f := by
  induction t generalizing st with
  | zero => simp [bfsStateExpect_zero]
  | succ t ih =>
    rw [bfsStateExpect_succ, bfsStateExpect_succ]
    refine sum_div_card_eq_of_bij _ _ _ _ (fun q _ ↦ pushLayerQuery st d q) ?_ ?_ ?_ ?_
    · intro q hq; rw [mem_validLayerQueries_iff] at hq ⊢
      exact fun v j ↦ (validNeighborQueries_activeCopyUnionGraph_bij ℋ _).1 _ (hq _ j)
    · intro q₁ _ q₂ _ hqeq; funext u j
      have h := congrFun (congrFun hqeq (equivPushCur st u)) j
      simp only [pushLayerQuery, Equiv.symm_apply_apply] at h
      exact Option.map_injective Subtype.val_injective h
    · intro q' hq'; rw [mem_validLayerQueries_iff] at hq'
      choose q hqmem hqeq using fun (u : st.currentVertices) (j : Fin d) ↦
        (validNeighborQueries_activeCopyUnionGraph_bij ℋ u.1).2 _ (hq' (equivPushCur st u) j)
      exact ⟨q, mem_validLayerQueries_iff.mpr hqmem,
        by funext v j; simpa [pushLayerQuery] using hqeq ((equivPushCur st).symm v) j⟩
    · intro q _; rw [ih (bfsNextState d st q), pushBfsState_bfsNextState]
private lemma multiBfsOnProb_activeCopyUnionGraph [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} (ℋ : Finset (SimpleGraph.Copy H G))
    (t d k : ℕ) (acc : SimpleGraph (copyUnionVerts ℋ)) (P : SimpleGraph V → Prop) :
    multiBfsOnProb (activeCopyUnionGraph ℋ) Finset.univ t d k acc
        (fun Out ↦ P (pushSubgraph Out)) =
      multiBfsOnProb (copyUnionGraph ℋ) (copyUnionVerts ℋ) t d k (pushSubgraph acc) P := by
  induction k generalizing acc with
  | zero => classical simp [multiBfsOnProb_zero]
  | succ k ih =>
    rw [multiBfsOnProb_succ, multiBfsOnProb_succ, Finset.card_univ, Fintype.card_coe]
    congr 1; rw [← Finset.sum_coe_sort (copyUnionVerts ℋ)]
    refine Finset.sum_congr rfl (fun v _ ↦ ?_)
    have htrans := bfsStateExpect_activeCopyUnionGraph ℋ t d (bfsInitState v)
      (fun s ↦ multiBfsOnProb (copyUnionGraph ℋ) (copyUnionVerts ℋ) t d k
        (pushSubgraph acc ⊔ bfsOutputGraph s) P)
    rw [pushBfsState_bfsInitState] at htrans; rw [← htrans]; congr 1; funext st
    rw [ih (acc ⊔ bfsOutputGraph st), pushSubgraph_sup, bfsOutputGraph_pushBfsState]
omit [Fintype V] [DecidableEq V] in
private lemma nonempty_copy_pushSubgraph_iff {S : Finset V} {H : SimpleGraph W}
    (hno : HasNoIsolatedVertices H) (Out : SimpleGraph S) :
    Nonempty (SimpleGraph.Copy H (pushSubgraph Out)) ↔ Nonempty (SimpleGraph.Copy H Out) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨h⟩
    have hmem : ∀ a : W, h a ∈ S := fun a ↦ by
      obtain ⟨b, hadj⟩ := hasNoIsolatedVertices_iff.mp hno a
      exact ((pushSubgraph_adj Out (h a) (h b)).mp (h.toHom.map_adj hadj)).1
    exact ⟨⟨⟨fun a ↦ ⟨h a, hmem a⟩, fun {a b} hadj ↦
      ((pushSubgraph_adj Out (h a) (h b)).mp (h.toHom.map_adj hadj)).2.2⟩,
      fun _ _ hab ↦ h.injective (congrArg Subtype.val hab)⟩⟩
  · rintro ⟨h⟩
    exact ⟨⟨⟨fun a ↦ (h a).1, fun {a b} hadj ↦
      (pushSubgraph_adj Out _ _).mpr ⟨(h a).2, (h b).2, h.toHom.map_adj hadj⟩⟩,
      fun _ _ hab ↦ h.injective (Subtype.ext hab)⟩⟩

/-- When `H` has no isolated vertices, `testerSingleRoundProb H (activeCopyUnionGraph ℋ)` equals
the multi-call BFS probability on `copyUnionGraph ℋ` starting from `copyUnionVerts ℋ`. -/
theorem testerSingleRoundProb_activeCopyUnionGraph [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} (ℋ : Finset (SimpleGraph.Copy H G))
    (hno : HasNoIsolatedVertices H) :
    testerSingleRoundProb H (activeCopyUnionGraph ℋ) =
      multiBfsOnProb (copyUnionGraph ℋ) (copyUnionVerts ℋ) (Fintype.card W) H.maxDegree
        (numNonIsolatedComponents H) ⊥ (fun Out ↦ Nonempty (SimpleGraph.Copy H Out)) := by
  rw [testerSingleRoundProb_def, multiBfsProb_def, ← pushSubgraph_bot (S := copyUnionVerts ℋ),
    ← multiBfsOnProb_activeCopyUnionGraph]
  exact multiBfsOnProb_congr _ _ _ _ _ _ (fun Out ↦ (nonempty_copy_pushSubgraph_iff hno Out).symm)

/-- Lifting the rejection probability of `Tester` from `activeCopyUnionGraph ℋ` to `G`. -/
theorem testerRejectProb_activeCopyUnionGraph_le [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {G : SimpleGraph V} [DecidableRel G.Adj]
    {ℋ : Finset (SimpleGraph.Copy H G)} {c : ℝ}
    (hdeg : IsDegreePreservingCopySet G ℋ c) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hno : HasNoIsolatedVertices H) (hcard : Fintype.card W ≤ (copyUnionVerts ℋ).card) (n : ℕ) :
    (c ^ (numNonIsolatedComponents H * (bfsMaxQueries H.maxDegree (Fintype.card W) + 1))) ^ n *
        testerRejectProb n H (activeCopyUnionGraph ℋ) ≤
      testerRejectProb n H G := by
  have hcardS : ¬ Fintype.card (copyUnionVerts ℋ) < Fintype.card W := by
    rw [Fintype.card_coe]; exact not_lt_of_ge hcard
  have hcardG : ¬ Fintype.card V < Fintype.card W :=
    not_lt_of_ge (hcard.trans (Finset.card_le_univ _))
  rw [testerRejectProb_def, testerRejectProb_def,
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hcardS h)),
    ite_eq_right_iff.mpr (fun h ↦ False.elim (hcardG h)),
    testerSingleRoundProb_activeCopyUnionGraph ℋ hno]
  obtain ⟨hdeg', hS⟩ := isDegreePreservingCopySet_iff.mp hdeg
  have hsub := isDegreePreservingSubgraph_iff.mpr
    ⟨copyUnionGraph_le ℋ, hdeg', hS, fun _ _ hadj ↦ copyUnionGraph_adj_mem_copyUnionVerts hadj⟩
  have hmul := mul_multiBfsOnProb_le_of_isDegreePreservingSubgraph hsub hc0 hc1
    (Fintype.card W) H.maxDegree (numNonIsolatedComponents H) ⊥
    (fun Out ↦ Nonempty (SimpleGraph.Copy H Out))
  rw [← multiBfsProb_def, ← testerSingleRoundProb_def] at hmul
  exact pow_mul_testerRejectProbFromRound_le n (by positivity) (pow_le_one₀ hc0.le hc1)
    (multiBfsOnProb_nonneg _ _ _ _ _ _ _) (multiBfsOnProb_le_one _ _ _ _ _ _ _)
    (testerSingleRoundProb_le_one H G) hmul
end ActiveSubgraphTransfer
end MultiBfsAndTester

/-! ### 2. Adaptive Random Neighbor Oracle Model and Compilation of `Tester` -/

section RandomNeighborModel

/-- Adaptive randomized query tree in the random neighbor oracle model. -/
inductive RandomNeighborAlg (V : Type*)
  /-- Return a Boolean verdict (`true` to accept, `false` to reject). -/
  | ret (accept : Bool) : RandomNeighborAlg V
  /-- Sample uniformly from `Fin m` (`0 < m`) and branch on the sampled index. -/
  | coin (m : ℕ) (hm : 0 < m) (branch : Fin m → RandomNeighborAlg V) : RandomNeighborAlg V
  /-- Issue a random neighbor oracle query at `u` and continue with `next`. -/
  | query (u : V) (next : Option V → RandomNeighborAlg V) : RandomNeighborAlg V

namespace RandomNeighborAlg
variable {V : Type*}

/-- Worst-case number of random neighbor queries issued along any execution path of `A`. -/
def queryCount [Fintype V] : RandomNeighborAlg V → ℕ
  | .ret _ => 0
  | .coin _ _ branch => Finset.univ.sup (fun i ↦ (branch i).queryCount)
  | .query _ next => 1 + Finset.univ.sup (fun r ↦ (next r).queryCount)
@[simp] theorem queryCount_ret [Fintype V] (b : Bool) :
    (ret b : RandomNeighborAlg V).queryCount = 0 := by rfl
@[simp] theorem queryCount_coin [Fintype V] (m : ℕ) (hm : 0 < m)
    (branch : Fin m → RandomNeighborAlg V) :
    (coin m hm branch).queryCount = Finset.univ.sup (fun i ↦ (branch i).queryCount) := by rfl
@[simp] theorem queryCount_query [Fintype V] (u : V) (next : Option V → RandomNeighborAlg V) :
    (query u next).queryCount = 1 + Finset.univ.sup (fun r ↦ (next r).queryCount) := by rfl

/-- Acceptance probability of `A` when executed on `G` with random neighbor oracle access. -/
noncomputable def acceptProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : RandomNeighborAlg V → ℝ
  | .ret b => if b then 1 else 0
  | .coin m _ branch => (∑ i : Fin m, (branch i).acceptProb G) / (m : ℝ)
  | .query u next =>
      (∑ r ∈ validNeighborQueries G u, (next r).acceptProb G) /
        ((validNeighborQueries G u).card : ℝ)
@[simp] theorem acceptProb_ret [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : Bool) : (ret b).acceptProb G = if b then 1 else 0 := by rfl
@[simp] theorem acceptProb_coin [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (m : ℕ) (hm : 0 < m) (branch : Fin m → RandomNeighborAlg V) :
    (coin m hm branch).acceptProb G = (∑ i : Fin m, (branch i).acceptProb G) / (m : ℝ) := by rfl
@[simp] theorem acceptProb_query [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) (next : Option V → RandomNeighborAlg V) :
    (query u next).acceptProb G = (∑ r ∈ validNeighborQueries G u, (next r).acceptProb G) /
      ((validNeighborQueries G u).card : ℝ) := by rfl

/-- Rejection probability `1 - acceptProb G A`. -/
noncomputable def rejectProb [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : RandomNeighborAlg V) : ℝ := 1 - A.acceptProb G
theorem rejectProb_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : RandomNeighborAlg V) : A.rejectProb G = 1 - A.acceptProb G := by rfl
theorem acceptProb_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : RandomNeighborAlg V) : 0 ≤ A.acceptProb G := by
  induction A with
  | ret b => cases b <;> norm_num
  | coin m _ _ ih => exact div_nonneg (Finset.sum_nonneg (fun i _ ↦ ih i)) (Nat.cast_nonneg m)
  | query u _ ih => exact div_nonneg (Finset.sum_nonneg (fun r _ ↦ ih r)) (Nat.cast_nonneg _)
theorem acceptProb_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : RandomNeighborAlg V) : A.acceptProb G ≤ 1 := by
  induction A with
  | ret b => cases b <;> norm_num
  | coin m hm _ ih =>
    rw [acceptProb_coin, div_le_one (Nat.cast_pos.mpr hm)]
    exact (Finset.sum_le_sum (fun i _ ↦ ih i)).trans (by simp)
  | query u _ ih =>
    rw [acceptProb_query, div_le_one (Nat.cast_pos.mpr (card_validNeighborQueries_pos G u))]
    exact (Finset.sum_le_sum (fun r _ ↦ ih r)).trans (by simp)
theorem rejectProb_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : RandomNeighborAlg V) : 0 ≤ A.rejectProb G := sub_nonneg.mpr (A.acceptProb_le_one G)
theorem rejectProb_le_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : RandomNeighborAlg V) : A.rejectProb G ≤ 1 := sub_le_self 1 (A.acceptProb_nonneg G)

/-- Sequential conjunction `A₁.seqAnd A₂`: runs `A₁`, accepting only if both accept. -/
def seqAnd : RandomNeighborAlg V → RandomNeighborAlg V → RandomNeighborAlg V
  | .ret true, A₂ => A₂
  | .ret false, _ => .ret false
  | .coin m hm branch, A₂ => .coin m hm (fun i ↦ (branch i).seqAnd A₂)
  | .query u next, A₂ => .query u (fun r ↦ (next r).seqAnd A₂)
theorem queryCount_seqAnd_le [Fintype V] (A₁ A₂ : RandomNeighborAlg V) :
    (A₁.seqAnd A₂).queryCount ≤ A₁.queryCount + A₂.queryCount := by
  induction A₁ with
  | ret b => cases b <;> simp [seqAnd]
  | coin m hm branch ih =>
    simp only [seqAnd, queryCount_coin, Finset.sup_le_iff, Finset.mem_univ, forall_true_left]
    exact fun i ↦ (ih i).trans (Nat.add_le_add_right
      (Finset.le_sup (f := fun j ↦ (branch j).queryCount) (Finset.mem_univ i)) A₂.queryCount)
  | query u next ih =>
    simp only [seqAnd, queryCount_query]
    have hsup : Finset.univ.sup (fun r ↦ ((next r).seqAnd A₂).queryCount) ≤
        Finset.univ.sup (fun r ↦ (next r).queryCount) + A₂.queryCount :=
      Finset.sup_le (fun r hr ↦ (ih r).trans (Nat.add_le_add_right
        (Finset.le_sup (f := fun s ↦ (next s).queryCount) hr) A₂.queryCount))
    exact (Nat.add_le_add_left hsup 1).trans (by omega)
theorem acceptProb_seqAnd [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A₁ A₂ : RandomNeighborAlg V) :
    (A₁.seqAnd A₂).acceptProb G = A₁.acceptProb G * A₂.acceptProb G := by
  induction A₁ with
  | ret b => cases b <;> simp [seqAnd]
  | coin _ _ _ ih => simp only [seqAnd, acceptProb_coin, ih, ← Finset.sum_mul, div_mul_eq_mul_div]
  | query _ _ ih => simp only [seqAnd, acceptProb_query, ih, ← Finset.sum_mul, div_mul_eq_mul_div]

/-- Sequential conjunction over a list of adaptive query-tree algorithms. -/
def seqAndList : List (RandomNeighborAlg V) → RandomNeighborAlg V
  | [] => .ret true | A :: rest => A.seqAnd (seqAndList rest)
theorem queryCount_seqAndList_le [Fintype V] (l : List (RandomNeighborAlg V)) :
    (seqAndList l).queryCount ≤ (l.map queryCount).sum := by
  induction l with
  | nil => simp [seqAndList]
  | cons A rest ih =>
    simp only [seqAndList, List.map_cons, List.sum_cons]
    exact (queryCount_seqAnd_le A (seqAndList rest)).trans (Nat.add_le_add_left ih _)
theorem acceptProb_seqAndList [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (l : List (RandomNeighborAlg V)) :
    (seqAndList l).acceptProb G = (l.map (fun A ↦ A.acceptProb G)).prod := by
  induction l with
  | nil => simp [seqAndList]
  | cons A rest ih => simp only [seqAndList, List.map_cons, List.prod_cons, acceptProb_seqAnd, ih]

/-- Independent `n`-fold repetition of `A`, accepting iff all `n` executions accept. -/
def repeatAnd : ℕ → RandomNeighborAlg V → RandomNeighborAlg V
  | 0, _ => .ret true | n + 1, A => A.seqAnd (repeatAnd n A)
theorem queryCount_repeatAnd_le [Fintype V] (n : ℕ) (A : RandomNeighborAlg V) :
    (repeatAnd n A).queryCount ≤ n * A.queryCount := by
  induction n with
  | zero => simp [repeatAnd]
  | succ n ih =>
    rw [repeatAnd, Nat.succ_mul, add_comm]
    exact (queryCount_seqAnd_le A (repeatAnd n A)).trans (Nat.add_le_add_left ih _)
theorem acceptProb_repeatAnd [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (A : RandomNeighborAlg V) : (repeatAnd n A).acceptProb G = (A.acceptProb G) ^ n := by
  induction n with
  | zero => simp [repeatAnd]
  | succ n ih => simp [repeatAnd, acceptProb_seqAnd, ih, pow_succ']
theorem rejectProb_repeatAnd_eq_testerRejectProbFromRound [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (A : RandomNeighborAlg V) :
    (repeatAnd n A).rejectProb G = testerRejectProbFromRound n (A.rejectProb G) := by
  rw [rejectProb_def, acceptProb_repeatAnd, testerRejectProbFromRound_def, rejectProb_def]
  ring_nf
end RandomNeighborAlg

/-- Sequential execution of `n` random neighbor queries at vertices `v 0, ..., v (n - 1)`,
passing the tuple of answers `Fin n → Option V` to continuation `k`. -/
def queryTupleAlg {V : Type*} :
    (n : ℕ) → (Fin n → V) → ((Fin n → Option V) → RandomNeighborAlg V) → RandomNeighborAlg V
  | 0, _, k => k Fin.elim0
  | n + 1, v, k =>
      .query (v 0) (fun r ↦ queryTupleAlg n (fun i ↦ v i.succ) (fun f ↦ k (Fin.cons r f)))
theorem queryCount_queryTupleAlg_le {V : Type*} [Fintype V] (n : ℕ) (v : Fin n → V)
    (k : (Fin n → Option V) → RandomNeighborAlg V) :
    (queryTupleAlg n v k).queryCount ≤ n + Finset.univ.sup (fun f ↦ (k f).queryCount) := by
  induction n with
  | zero =>
    simp only [queryTupleAlg, Nat.zero_add]
    exact Finset.le_sup (f := fun f ↦ (k f).queryCount) (Finset.mem_univ Fin.elim0)
  | succ n ih =>
    rw [queryTupleAlg, RandomNeighborAlg.queryCount_query]
    have hsup : Finset.univ.sup (fun r ↦ (queryTupleAlg n (fun i ↦ v i.succ)
        (fun f ↦ k (Fin.cons r f))).queryCount) ≤
        n + Finset.univ.sup (fun g ↦ (k g).queryCount) :=
      Finset.sup_le (fun r _ ↦ (ih (fun i ↦ v i.succ) (fun f ↦ k (Fin.cons r f))).trans
        (Nat.add_le_add_left (Finset.sup_le (fun f _ ↦
          let g : Fin (n + 1) → Option V := Fin.cons r f
          Finset.le_sup (f := fun h ↦ (k h).queryCount) (Finset.mem_univ g))) n))
    exact (Nat.add_le_add_left hsup 1).trans (by omega)

theorem acceptProb_queryTupleAlg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (n : ℕ) (v : Fin n → V)
    (k : (Fin n → Option V) → RandomNeighborAlg V) :
    (queryTupleAlg n v k).acceptProb G =
      (∑ f ∈ Fintype.piFinset (fun i ↦ validNeighborQueries G (v i)), (k f).acceptProb G) /
        ((Fintype.piFinset (fun i ↦ validNeighborQueries G (v i))).card : ℝ) := by
  induction n with
  | zero =>
    have hpi : Fintype.piFinset (fun i : Fin 0 ↦ validNeighborQueries G (v i)) = {Fin.elim0} := by
      ext f; simp only [Fintype.mem_piFinset, Finset.mem_singleton]
      exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ i ↦ Fin.elim0 i⟩
    rw [hpi]; simp [queryTupleAlg]
  | succ n ih =>
    rw [queryTupleAlg, RandomNeighborAlg.acceptProb_query]
    let S₀ := validNeighborQueries G (v 0)
    let Q' := Fintype.piFinset (fun i : Fin n ↦ validNeighborQueries G (v i.succ))
    have h1 : (∑ r ∈ S₀,
          (queryTupleAlg n (fun i ↦ v i.succ) (fun f ↦ k (Fin.cons r f))).acceptProb G) =
        (∑ r ∈ S₀, ∑ f ∈ Q', (k (Fin.cons r f)).acceptProb G) / (Q'.card : ℝ) := by
      simp only [ih, div_eq_mul_inv, ← Finset.sum_mul]; rfl
    rw [h1, ← Finset.sum_product', div_div, show (Q'.card : ℝ) * (S₀.card : ℝ) =
        ((S₀ ×ˢ Q').card : ℝ) by rw [Finset.card_product, Nat.cast_mul, mul_comm]]
    refine sum_div_card_eq_of_bij (S₀ ×ˢ Q') _ _ _ (fun p _ ↦ Fin.cons p.1 p.2) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
    · rintro ⟨r, f⟩ hp; rw [Finset.mem_product, Fintype.mem_piFinset] at hp
      exact Fintype.mem_piFinset.mpr (Fin.cases hp.1 hp.2)
    · rintro ⟨r₁, f₁⟩ _ ⟨r₂, f₂⟩ _ h
      exact Prod.ext (by simpa using congrFun h 0) (by funext i; simpa using congrFun h i.succ)
    · intro g hg; rw [Fintype.mem_piFinset] at hg
      exact ⟨(g 0, fun i ↦ g i.succ),
        Finset.mem_product.mpr ⟨hg 0, Fintype.mem_piFinset.mpr (fun i ↦ hg i.succ)⟩,
        Fin.cons_self_tail g⟩
private noncomputable def layerEquiv {V : Type*} (st : BfsState V) (d : ℕ) :
    Fin (st.currentVertices.card * d) ≃ st.currentVertices × Fin d :=
  finProdFinEquiv.symm.trans
    (Equiv.prodCongr st.currentVertices.equivFin.symm (Equiv.refl (Fin d)))

/-- Adaptive query-tree realization of a single breadth-`d` layer of `RandomBoundedBFS`. -/
noncomputable def bfsLayerAlg {V : Type*} [DecidableEq V] (d : ℕ) (st : BfsState V)
    (cont : BfsState V → RandomNeighborAlg V) : RandomNeighborAlg V :=
  let e := layerEquiv st d
  queryTupleAlg (st.currentVertices.card * d) (fun idx ↦ (e idx).1.1)
    (fun f ↦ cont (bfsNextState d st (fun u j ↦ f (e.symm (u, j)))))
theorem queryCount_bfsLayerAlg_le {V : Type*} [Fintype V] [DecidableEq V] (d : ℕ)
    (st : BfsState V) (cont : BfsState V → RandomNeighborAlg V) {B : ℕ}
    (hB : ∀ q : st.currentVertices → Fin d → Option V,
      (cont (bfsNextState d st q)).queryCount ≤ B) :
    (bfsLayerAlg d st cont).queryCount ≤ d * st.currentVertices.card + B := by
  rw [bfsLayerAlg]
  have h1 := queryCount_queryTupleAlg_le (st.currentVertices.card * d)
    (fun idx ↦ ((layerEquiv st d) idx).1.1)
    (fun f ↦ cont (bfsNextState d st (fun u j ↦ f ((layerEquiv st d).symm (u, j)))))
  simpa [Nat.mul_comm] using h1.trans (Nat.add_le_add_left (Finset.sup_le (fun _ _ ↦ hB _)) _)
theorem acceptProb_bfsLayerAlg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) (st : BfsState V) (cont : BfsState V → RandomNeighborAlg V) :
    (bfsLayerAlg d st cont).acceptProb G =
      (∑ q ∈ validLayerQueries G st.currentVertices d,
        (cont (bfsNextState d st q)).acceptProb G) /
        ((validLayerQueries G st.currentVertices d).card : ℝ) := by
  rw [bfsLayerAlg, acceptProb_queryTupleAlg]
  let e := layerEquiv st d
  let toQ : (Fin (st.currentVertices.card * d) → Option V) →
      (st.currentVertices → Fin d → Option V) := fun f u j ↦ f (e.symm (u, j))
  refine sum_div_card_eq_of_bij _ _ _ _ (fun f _ ↦ toQ f) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro f hf; rw [Fintype.mem_piFinset] at hf
    exact mem_validLayerQueries_iff.mpr (fun u j ↦ by simpa [e] using hf (e.symm (u, j)))
  · intro f₁ _ f₂ _ heq; funext idx
    simpa [toQ] using congrFun (congrFun heq (e idx).1) (e idx).2
  · intro q hq; rw [mem_validLayerQueries_iff] at hq
    refine ⟨fun idx ↦ q (e idx).1 (e idx).2, Fintype.mem_piFinset.mpr (fun idx ↦ hq _ _), ?_⟩
    funext u j; simp [toQ]

/-- Adaptive query-tree realization of `t` layers of `RandomBoundedBFS` from `st`. -/
noncomputable def bfsStateAlg {V : Type*} [DecidableEq V] :
    ℕ → ℕ → BfsState V → (BfsState V → RandomNeighborAlg V) → RandomNeighborAlg V
  | 0, _, st, cont => cont st
  | t + 1, d, st, cont => bfsLayerAlg d st (fun st' ↦ bfsStateAlg t d st' cont)
theorem queryCount_bfsStateAlg_le {V : Type*} [Fintype V] [DecidableEq V] (t d : ℕ)
    {m B : ℕ} (st : BfsState V) (hcard : st.currentVertices.card ≤ m)
    (cont : BfsState V → RandomNeighborAlg V) (hB : ∀ s : BfsState V, (cont s).queryCount ≤ B) :
    (bfsStateAlg t d st cont).queryCount ≤ bfsLayerQueryBound d m t + B := by
  induction t generalizing st m with
  | zero => simpa [bfsStateAlg] using hB st
  | succ t ih =>
    rw [bfsStateAlg, bfsLayerQueryBound_succ', add_assoc]
    exact (queryCount_bfsLayerAlg_le d st (fun st' ↦ bfsStateAlg t d st' cont)
      (fun q ↦ ih (bfsNextState d st q) ((card_currentVertices_bfsNextState_le d st q).trans
        (Nat.mul_le_mul_right d hcard)))).trans (Nat.add_le_add_right
          (Nat.mul_le_mul_left d hcard) _)
theorem acceptProb_bfsStateAlg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V)
    (cont : BfsState V → RandomNeighborAlg V) :
    (bfsStateAlg t d st cont).acceptProb G =
      bfsStateExpect G t d st (fun s ↦ (cont s).acceptProb G) := by
  induction t generalizing st with
  | zero => simp [bfsStateAlg]
  | succ t ih => simp only [bfsStateAlg, bfsStateExpect_succ, acceptProb_bfsLayerAlg, ih]

/-- Adaptive query-tree realization of `k` independent calls to `RandomBoundedBFS(G, t, d)`
starting uniformly in `V(G)`, rejecting (`ret false`) iff the union satisfies `P`. -/
noncomputable def multiBfsAlg {V : Type*} [Fintype V] [DecidableEq V] (t d : ℕ) :
    ℕ → SimpleGraph V → (SimpleGraph V → Prop) → RandomNeighborAlg V
  | 0, acc, P => by classical exact .ret (!decide (P acc))
  | k + 1, acc, P =>
      if hV : 0 < Fintype.card V then
        .coin (Fintype.card V) hV (fun i ↦
          bfsStateAlg t d (bfsInitState ((Fintype.equivFin V).symm i)) (fun st ↦
            multiBfsAlg t d k (acc ⊔ bfsOutputGraph st) P))
      else .ret true
theorem queryCount_multiBfsAlg_le {V : Type*} [Fintype V] [DecidableEq V] (t d k : ℕ)
    (acc : SimpleGraph V) (P : SimpleGraph V → Prop) :
    (multiBfsAlg t d k acc P).queryCount ≤ k * bfsMaxQueries d t := by
  induction k generalizing acc with
  | zero => simp [multiBfsAlg]
  | succ k ih =>
    rw [multiBfsAlg]; split_ifs with hV
    · simp only [RandomNeighborAlg.queryCount_coin, Finset.sup_le_iff, Finset.mem_univ,
        forall_true_left]; intro i
      have hbfs := queryCount_bfsStateAlg_le t d (bfsInitState ((Fintype.equivFin V).symm i))
        (m := 1) (by rw [card_currentVertices_bfsInitState])
        (fun st ↦ multiBfsAlg t d k (acc ⊔ bfsOutputGraph st) P)
        (fun st ↦ ih (acc ⊔ bfsOutputGraph st))
      rw [bfsLayerQueryBound_one] at hbfs; exact hbfs.trans_eq (by rw [Nat.succ_mul, add_comm])
    · simp
private lemma bfsStateExpect_one_sub {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (t d : ℕ) (st : BfsState V) (f : BfsState V → ℝ) :
    bfsStateExpect G t d st (fun s ↦ 1 - f s) = 1 - bfsStateExpect G t d st f := by
  induction t generalizing st with
  | zero => simp [bfsStateExpect_zero]
  | succ t ih =>
    simp only [bfsStateExpect_succ, ih]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, sub_div,
      div_self (Nat.cast_ne_zero.mpr (card_validLayerQueries_pos G st.currentVertices d).ne')]
theorem acceptProb_multiBfsAlg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t d k : ℕ) (acc : SimpleGraph V) (P : SimpleGraph V → Prop) :
    (multiBfsAlg t d k acc P).acceptProb G = 1 - multiBfsOnProb G Finset.univ t d k acc P := by
  induction k generalizing acc with
  | zero => classical rw [multiBfsAlg, multiBfsOnProb_zero]; by_cases h : P acc <;> simp [h]
  | succ k ih =>
    rw [multiBfsAlg, multiBfsOnProb_succ]; split_ifs with hV
    · rw [RandomNeighborAlg.acceptProb_coin]
      have hstep : (∑ i : Fin (Fintype.card V),
            (bfsStateAlg t d (bfsInitState ((Fintype.equivFin V).symm i))
              (fun st ↦ multiBfsAlg t d k (acc ⊔ bfsOutputGraph st) P)).acceptProb G) =
          ∑ v : V, (1 - bfsStateExpect G t d (bfsInitState v)
            (fun st ↦ multiBfsOnProb G Finset.univ t d k (acc ⊔ bfsOutputGraph st) P)) := by
        rw [← Equiv.sum_comp (Fintype.equivFin V).symm]
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        rw [acceptProb_bfsStateAlg]; simp only [ih, bfsStateExpect_one_sub]
      rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, sub_div, div_self (Nat.cast_ne_zero.mpr hV.ne')]
    · simp [show (Finset.univ : Finset V) = ∅ by
        rw [← Finset.card_eq_zero, Finset.card_univ]; exact Nat.eq_zero_of_not_pos hV]
theorem rejectProb_multiBfsAlg {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (t d k : ℕ) (acc : SimpleGraph V) (P : SimpleGraph V → Prop) :
    (multiBfsAlg t d k acc P).rejectProb G = multiBfsOnProb G Finset.univ t d k acc P := by
  rw [RandomNeighborAlg.rejectProb_def, acceptProb_multiBfsAlg, sub_sub_cancel]

/-- Explicit adaptive random neighbor query-tree program realizing `Tester(n, H, ε, G)`. -/
noncomputable def testerAlg {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj] : RandomNeighborAlg V :=
  if Fintype.card V < Fintype.card W then .ret true
  else RandomNeighborAlg.repeatAnd n
    (multiBfsAlg (Fintype.card W) H.maxDegree (numNonIsolatedComponents H) ⊥
      (fun Out ↦ Nonempty (SimpleGraph.Copy H Out)))
theorem queryCount_testerAlg_le {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj] :
    (testerAlg (V := V) n H).queryCount ≤
      n * (numNonIsolatedComponents H * bfsMaxQueries H.maxDegree (Fintype.card W)) := by
  rw [testerAlg]; split_ifs
  · simp
  · exact (RandomNeighborAlg.queryCount_repeatAnd_le n _).trans
      (Nat.mul_le_mul_left n (queryCount_multiBfsAlg_le _ _ _ _ _))
theorem rejectProb_testerAlg {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (testerAlg (V := V) n H).rejectProb G = testerRejectProb n H G := by
  rw [testerAlg, testerRejectProb_def]; split_ifs
  · simp [RandomNeighborAlg.rejectProb_def]
  · rw [RandomNeighborAlg.rejectProb_repeatAnd_eq_testerRejectProbFromRound,
      rejectProb_multiBfsAlg, testerSingleRoundProb_def, multiBfsProb_def]
theorem acceptProb_testerAlg {W V : Type*} [Fintype W] [Fintype V] [DecidableEq V]
    (n : ℕ) (H : SimpleGraph W) [DecidableRel H.Adj] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (testerAlg (V := V) n H).acceptProb G = 1 - testerRejectProb n H G := by
  rw [← rejectProb_testerAlg, RandomNeighborAlg.rejectProb_def, sub_sub_cancel]
end RandomNeighborModel

/-! ### 3. Universe-Polymorphic Testability on Graph Classes and Finite-Family Reduction -/

section Testability
universe u

/-- A graph property `P` is one-sided constant-query testable on a graph class `𝒞` in the random
neighbor oracle model. -/
def IsOneSidedConstantQueryTestableOnClass
    (P : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop)
    (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ (Q : ℕ) (tester : ∀ (V : Type u) [Fintype V] [DecidableEq V], RandomNeighborAlg V),
      (∀ (V : Type u) [Fintype V] [DecidableEq V], (tester V).queryCount ≤ Q) ∧
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        𝒞 G →
          (P G → (tester V).acceptProb G = 1) ∧
          (IsEpsFar (@P V) ε G → (2 : ℝ) / 3 ≤ (tester V).rejectProb G)
theorem isOneSidedConstantQueryTestableOnClass_iff
    (P : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop)
    (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) :
    IsOneSidedConstantQueryTestableOnClass P 𝒞 ↔
      ∀ ε : ℝ, 0 < ε →
        ∃ (Q : ℕ) (tester : ∀ (V : Type u) [Fintype V] [DecidableEq V], RandomNeighborAlg V),
          (∀ (V : Type u) [Fintype V] [DecidableEq V], (tester V).queryCount ≤ Q) ∧
          ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
            𝒞 G → (P G → (tester V).acceptProb G = 1) ∧
              (IsEpsFar (@P V) ε G → (2 : ℝ) / 3 ≤ (tester V).rejectProb G) := by exact Iff.rfl

/-- One-sided constant-query testability of `H`-freeness on a graph class `𝒞`. -/
def IsSubgraphFreeTestableOnClass {W : Type*} (H : SimpleGraph W)
    (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  IsOneSidedConstantQueryTestableOnClass (fun ⦃_⦄ G ↦ H.Free G) 𝒞
theorem isSubgraphFreeTestableOnClass_def {W : Type*} (H : SimpleGraph W)
    (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) :
    IsSubgraphFreeTestableOnClass H 𝒞 =
      IsOneSidedConstantQueryTestableOnClass (fun ⦃_⦄ G ↦ H.Free G) 𝒞 := by rfl

/-- Criterion reducing `IsSubgraphFreeTestableOnClass H 𝒞` to a uniform iteration count `n`
giving `testerRejectProb n H G ≥ 2 / 3` on every `ε`-far graph `G` in `𝒞`. -/
theorem isSubgraphFreeTestableOnClass_of_exists_testerRejectProb {W : Type*} [Fintype W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∃ n : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        𝒞 G → IsEpsFarSubgraphFree H ε G → (2 : ℝ) / 3 ≤ testerRejectProb n H G) :
    IsSubgraphFreeTestableOnClass H 𝒞 := by
  intro ε hε; obtain ⟨n, hn⟩ := h ε hε
  refine ⟨n * (numNonIsolatedComponents H * bfsMaxQueries H.maxDegree (Fintype.card W)),
    fun (V : Type u) [Fintype V] [DecidableEq V] ↦ testerAlg (V := V) n H,
    fun V _ _ ↦ queryCount_testerAlg_le n H, fun V _ _ G _ h𝒞 ↦ ⟨fun hfree ↦ ?_, fun hfar ↦ ?_⟩⟩
  · rw [acceptProb_testerAlg, testerRejectProb_eq_zero_of_free n hfree, sub_zero]
  · rw [rejectProb_testerAlg]
    exact hn V G h𝒞 ((isEpsFar_free_iff_isEpsFarSubgraphFree H ε G).mp hfar)

/-- One-sided constant-query testability of finite-family `ℍ`-freeness on a graph class `𝒞`. -/
def IsFamilySubgraphFreeTestableOnClass {ι : Type*} (I : Finset ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  IsOneSidedConstantQueryTestableOnClass (fun ⦃_⦄ G ↦ IsFamilySubgraphFree I H G) 𝒞
theorem isFamilySubgraphFreeTestableOnClass_def {ι : Type*} (I : Finset ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) :
    IsFamilySubgraphFreeTestableOnClass I H 𝒞 =
      IsOneSidedConstantQueryTestableOnClass (fun ⦃_⦄ G ↦ IsFamilySubgraphFree I H G) 𝒞 := by rfl

private lemma list_prod_bounds_and_le_mem {α : Type*} {l : List α} {f : α → ℝ}
    (hf : ∀ x ∈ l, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ (l.map f).prod ∧ (l.map f).prod ≤ 1 ∧ ∀ a ∈ l, (l.map f).prod ≤ f a := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx := hf x List.mem_cons_self
    obtain ⟨h0, h1, hmem⟩ := ih (fun z hz ↦ hf z (List.mem_cons_of_mem x hz))
    refine ⟨mul_nonneg hx.1 h0, (mul_le_of_le_one_left h0 hx.2).trans h1, fun a ha ↦ ?_⟩
    rcases List.mem_cons.mp ha with rfl | has
    · exact mul_le_of_le_one_right hx.1 h1
    · exact (mul_le_of_le_one_left h0 hx.2).trans (hmem a has)

/-- Finite-family reduction for one-sided constant-query testability: if `Hᵢ`-freeness is
one-sided constant-query testable on `𝒞` for every `i ∈ I`, then `ℍ`-freeness is one-sided
constant-query testable on `𝒞`. -/
theorem isFamilySubgraphFreeTestableOnClass_of_forall {ι : Type*} (I : Finset ι) {W : ι → Type*}
    (H : ∀ i, SimpleGraph (W i)) (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop)
    (h : ∀ i ∈ I, IsSubgraphFreeTestableOnClass (H i) 𝒞) :
    IsFamilySubgraphFreeTestableOnClass I H 𝒞 := by
  intro ε hε; rcases I.eq_empty_or_nonempty with rfl | hIne
  · refine ⟨0, fun _ _ _ ↦ .ret true, fun _ _ _ ↦ by simp,
      fun V _ _ G _ _ ↦ ⟨fun _ ↦ by simp, fun hfar ↦ False.elim ?_⟩⟩
    have hlt := (isEpsFar_iff.mp hfar) G
      (isFamilySubgraphFree_iff.mpr (fun i hi ↦ by simp at hi))
    rw [symmDiff_self, Set.bot_eq_empty, Set.ncard_empty, Nat.cast_zero] at hlt
    exact not_lt_of_ge (mul_nonneg hε.le (Nat.cast_nonneg _)) hlt
  · classical
    have hIpos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr hIne.card_pos
    choose Q tester hQ hacc using fun i : I ↦
      (isSubgraphFreeTestableOnClass_def (H i.1) 𝒞).mp (h i.1 i.2)
        (ε / (I.card : ℝ)) (div_pos hε hIpos)
    let elems : List I := (Finset.univ : Finset I).toList
    refine ⟨(elems.map Q).sum,
      fun (V : Type u) [Fintype V] [DecidableEq V] ↦
        RandomNeighborAlg.seqAndList (elems.map (fun i ↦ tester i V)),
      fun V _ _ ↦ (RandomNeighborAlg.queryCount_seqAndList_le _).trans (by
        rw [List.map_map]; exact List.sum_le_sum (fun i _ ↦ hQ i V)),
      fun V _ _ G _ h𝒞 ↦ ⟨fun hfam ↦ ?_, fun hfar ↦ ?_⟩⟩
    · rw [RandomNeighborAlg.acceptProb_seqAndList, List.map_map]
      refine List.prod_eq_one (fun x hx ↦ ?_)
      rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
      exact (hacc i V G h𝒞).1 (isFamilySubgraphFree_iff.mp hfam i.1 i.2)
    · obtain ⟨i₀, hi₀, hfari₀⟩ :=
        exists_isEpsFarSubgraphFree_div_card_of_isEpsFarFamilySubgraphFree hIne
          ((isEpsFar_isFamilySubgraphFree_iff_isEpsFarFamilySubgraphFree I H ε G).mp hfar)
      have hrej := (hacc ⟨i₀, hi₀⟩ V G h𝒞).2
        ((isEpsFar_free_iff_isEpsFarSubgraphFree (H i₀) (ε / (I.card : ℝ)) G).mpr hfari₀)
      rw [RandomNeighborAlg.rejectProb_def] at hrej ⊢
      rw [RandomNeighborAlg.acceptProb_seqAndList, List.map_map]
      have hprod := (list_prod_bounds_and_le_mem (l := elems)
        (f := fun i ↦ (tester i V).acceptProb G) (fun i _ ↦
          ⟨(tester i V).acceptProb_nonneg G, (tester i V).acceptProb_le_one G⟩)).2.2
        ⟨i₀, hi₀⟩ (Finset.mem_toList.mpr (Finset.mem_univ _))
      dsimp only [Function.comp_def]; linarith
end Testability

/-! ### 4. Genuine-Carrier Errata Counterexamples -/

section ErrataCounterexamples

/-- Counterexample to the literal small-graph rejection rule: `completeGraph (Fin 2)` is
`completeGraph (Fin 3)`-free, yet `testerLiteralRejectProb` rejects with probability `1`. -/
theorem counterexample_testerLiteralRejectProb_small_graph (n : ℕ) :
    (completeGraph (Fin 3)).Free (completeGraph (Fin 2)) ∧
      testerLiteralRejectProb n (completeGraph (Fin 3)) (completeGraph (Fin 2)) = 1 := by
  refine ⟨free_of_card_lt (by simp), ?_⟩; rw [testerLiteralRejectProb_def]; simp

private def binTreeAdj (x y : Fin 7) : Bool :=
  (x == 0 && (y == 1 || y == 2)) || (x == 1 && (y == 3 || y == 4)) ||
  (x == 2 && (y == 5 || y == 6)) || (y == 0 && (x == 1 || x == 2)) ||
  (y == 1 && (x == 3 || x == 4)) || (y == 2 && (x == 5 || x == 6))
private def binTreeSubAdjBool : Fin 7 ⊕ Fin 7 → Fin 7 ⊕ Fin 7 → Bool
  | Sum.inl x, Sum.inl y => binTreeAdj x y | _, _ => false
private def binTreeAmbAdjBool : Fin 7 ⊕ Fin 7 → Fin 7 ⊕ Fin 7 → Bool
  | Sum.inl x, Sum.inl y | Sum.inl x, Sum.inr y | Sum.inr x, Sum.inl y => binTreeAdj x y
  | Sum.inr _, Sum.inr _ => false
private def binTreeSubgraph : SimpleGraph (Fin 7 ⊕ Fin 7) where
  Adj u v := binTreeSubAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
private instance instDecidableRelBinTreeSubgraphAdj : DecidableRel binTreeSubgraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (binTreeSubAdjBool u v = true))
private def binTreeAmbientGraph : SimpleGraph (Fin 7 ⊕ Fin 7) where
  Adj u v := binTreeAmbAdjBool u v = true
  symm := ⟨fun u v h ↦ by revert u v h; decide⟩
  loopless := ⟨fun u h ↦ by revert u h; decide⟩
private instance instDecidableRelBinTreeAmbientGraphAdj : DecidableRel binTreeAmbientGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (binTreeAmbAdjBool u v = true))
private def binTreeActiveVerts : Finset (Fin 7 ⊕ Fin 7) := Finset.univ.image Sum.inl

private lemma binTree_isDegreePreserving :
    IsDegreePreservingSubgraph binTreeAmbientGraph binTreeSubgraph
      binTreeActiveVerts (1 / 2) := by
  rw [isDegreePreservingSubgraph_iff]
  refine ⟨fun u v h ↦ by revert u v h; decide, fun v hv ↦ ?_, ?_, fun u w hadj ↦ ?_⟩
  · rw [isDegreePreservedVertex_iff, show binTreeAmbientGraph.degree v =
      2 * binTreeSubgraph.degree v by revert v hv; decide, Nat.cast_mul, Nat.cast_ofNat]; linarith
  · rw [show Fintype.card (Fin 7 ⊕ Fin 7) = 14 by decide,
      show binTreeActiveVerts.card = 7 by decide]; norm_num
  · rcases u with x | x <;> rcases w with y | y <;>
      simp [binTreeSubgraph, binTreeSubAdjBool] at hadj
    exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ x),
      Finset.mem_image_of_mem _ (Finset.mem_univ y)⟩

private lemma bfsInitState_cur_eq {v : Fin 7 ⊕ Fin 7} (u : (bfsInitState v).currentVertices) :
    u.1 = v := by
  have h := u.2; simp only [bfsInitState_currentVertices, Finset.mem_singleton] at h; exact h
private lemma mem_pair_iff_or {α : Type*} [DecidableEq α] {a b x : α} {s : Finset α}
    (hs : s = {a, b}) (hx : x ∈ s) : x = a ∨ x = b := by rw [hs] at hx; simpa using hx
private lemma mem_finalEdges_two_layers_cur {v : Fin 7 ⊕ Fin 7}
    {q₁ : (bfsInitState v).currentVertices → Fin 2 → Option (Fin 7 ⊕ Fin 7)}
    {q₂ : (bfsNextState 2 (bfsInitState v) q₁).currentVertices → Fin 2 → Option (Fin 7 ⊕ Fin 7)}
    {e : Sym2 (Fin 7 ⊕ Fin 7)}
    (he : e ∈ (bfsNextState 2 (bfsNextState 2 (bfsInitState v) q₁) q₂).finalEdges) :
    v ∈ e ∨ ∃ u : (bfsNextState 2 (bfsInitState v) q₁).currentVertices, u.1 ∈ e := by
  rw [bfsNextState_finalEdges, Finset.mem_union] at he; rcases he with he₁ | he₂
  · rw [bfsNextState_finalEdges, bfsInitState_finalEdges, Finset.empty_union,
      mem_bfsQueriedEdges_iff] at he₁
    rcases he₁ with ⟨u, _, w, _, rfl⟩; left; rw [Sym2.mem_iff]
    exact Or.inl (bfsInitState_cur_eq u).symm
  · rw [mem_bfsQueriedEdges_iff] at he₂; rcases he₂ with ⟨u, _, w, _, rfl⟩
    exact Or.inr ⟨u, Sym2.mem_mk_left u.1 w⟩
private lemma bfsStateProb_two_eq_zero_of_ne_root (K : SimpleGraph (Fin 7 ⊕ Fin 7))
    [DecidableRel K.Adj] (v : Fin 7 ⊕ Fin 7)
    (hdist : (∃ a b : Fin 7 ⊕ Fin 7, binTreeSubgraph.Adj a b ∧
        a ≠ v ∧ b ≠ v ∧ ¬ K.Adj v a ∧ ¬ K.Adj v b) ∨
      (0 < K.degree v ∧ ∀ w, K.Adj v w → ¬ binTreeSubgraph.Adj v w)) :
    bfsStateProb K 2 2 (bfsInitState v) (fun st ↦ bfsOutputGraph st = binTreeSubgraph) = 0 := by
  rw [bfsStateProb_succ]
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero (fun q₁ hq₁ ↦ ?_)))
  rw [bfsStateProb_succ]
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero (fun q₂ _ ↦ ?_)))
  classical rw [bfsStateProb_zero]
  suffices hne : bfsOutputGraph (bfsNextState 2 (bfsNextState 2 (bfsInitState v) q₁) q₂) ≠
      binTreeSubgraph by simp [hne]
  intro heq; rcases hdist with ⟨a, b, hab, hav, hbv, hKa, hKb⟩ | ⟨hdeg, hno⟩
  · rcases mem_finalEdges_two_layers_cur (((bfsOutputGraph_adj _ a b).mp (heq ▸ hab)).1) with
      hvab | ⟨u, hu⟩
    · simp only [Sym2.mem_iff] at hvab; rcases hvab with rfl | rfl <;> contradiction
    · let u' : Fin 7 ⊕ Fin 7 := u.1
      have hcur : u' ∈ (bfsNextState 2 (bfsInitState v) q₁).currentVertices := u.2
      rw [bfsNextState_currentVertices, Finset.mem_sdiff, mem_bfsQueriedNeighbors_iff] at hcur
      rcases hcur.1 with ⟨u₀, j, hqu⟩
      have hq := (mem_validLayerQueries_iff.mp hq₁) u₀ j
      rw [hqu, some_mem_validNeighborQueries_iff, bfsInitState_cur_eq u₀] at hq
      rcases Sym2.mem_iff.mp hu with h | h <;> [exact hKa (h ▸ hq); exact hKb (h ▸ hq)]
  · have hq₁_valid := (mem_validLayerQueries_iff.mp hq₁) ⟨v, by simp⟩ 0
    rw [validNeighborQueries_of_degree_pos hdeg, Finset.mem_image] at hq₁_valid
    rcases hq₁_valid with ⟨w, hw, hqw⟩
    have hvw : K.Adj v w := (mem_neighborFinset K v w).mp hw
    have hedg := finalEdges_subset_bfsNextState 2 _ q₂ (by
      rw [bfsNextState_finalEdges, Finset.mem_union, mem_bfsQueriedEdges_iff]
      exact Or.inr ⟨⟨v, by simp⟩, 0, w, hqw.symm, rfl⟩)
    exact hno w hvw (heq ▸ (bfsOutputGraph_adj _ v w).mpr ⟨hedg, K.ne_of_adj hvw⟩)
private def goodRootQuery
    (q₁ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices → Fin 2 →
      Option (Fin 7 ⊕ Fin 7)) : Prop :=
  let u₀ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices := ⟨Sum.inl 0, by simp⟩
  (q₁ u₀ 0 = some (Sum.inl 1) ∧ q₁ u₀ 1 = some (Sum.inl 2)) ∨
    (q₁ u₀ 0 = some (Sum.inl 2) ∧ q₁ u₀ 1 = some (Sum.inl 1))
private lemma binTreeSubgraph_adj_root_iff (w : Fin 7 ⊕ Fin 7) :
    binTreeSubgraph.Adj (Sum.inl 0) w ↔ w = Sum.inl 1 ∨ w = Sum.inl 2 := by revert w; decide
private lemma goodRoot_mem_sub
    {q₁ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices → Fin 2 →
      Option (Fin 7 ⊕ Fin 7)} (hgood : goodRootQuery q₁) :
    q₁ ∈ validLayerQueries binTreeSubgraph (bfsInitState (Sum.inl 0)).currentVertices 2 := by
  rw [mem_validLayerQueries_iff]; intro u j
  have hu : u = ⟨Sum.inl 0, by simp⟩ := Subtype.ext (bfsInitState_cur_eq u)
  rw [hu]; dsimp only [goodRootQuery] at hgood
  have h1 : some (Sum.inl 1) ∈ validNeighborQueries binTreeSubgraph (Sum.inl 0) :=
    some_mem_validNeighborQueries_iff.mpr (by decide)
  have h2 : some (Sum.inl 2) ∈ validNeighborQueries binTreeSubgraph (Sum.inl 0) :=
    some_mem_validNeighborQueries_iff.mpr (by decide)
  rcases hgood with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> fin_cases j <;> simp_all
private lemma bfsStateProb_one_eq_zero_of_not_goodRoot (K : SimpleGraph (Fin 7 ⊕ Fin 7))
    [DecidableRel K.Adj] (hdeg : 0 < K.degree (Sum.inl 0))
    {q₁ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices → Fin 2 →
      Option (Fin 7 ⊕ Fin 7)}
    (hq₁ : q₁ ∈ validLayerQueries K (bfsInitState (Sum.inl 0)).currentVertices 2)
    (hbad : ¬ goodRootQuery q₁) :
    bfsStateProb K 1 2 (bfsNextState 2 (bfsInitState (Sum.inl 0)) q₁)
      (fun st ↦ bfsOutputGraph st = binTreeSubgraph) = 0 := by
  rw [bfsStateProb_succ]
  refine div_eq_zero_iff.mpr (Or.inl (Finset.sum_eq_zero (fun q₂ _ ↦ ?_)))
  classical rw [bfsStateProb_zero]
  suffices hne :
      bfsOutputGraph (bfsNextState 2 (bfsNextState 2 (bfsInitState (Sum.inl 0)) q₁) q₂) ≠
        binTreeSubgraph by simp [hne]
  let st₁ := bfsNextState 2 (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)) q₁
  change bfsOutputGraph (bfsNextState 2 st₁ q₂) ≠ binTreeSubgraph; intro heq
  let u₀ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices := ⟨Sum.inl 0, by simp⟩
  have hget : ∀ j : Fin 2, ∃ w, K.Adj (Sum.inl 0) w ∧ q₁ u₀ j = some w := fun j ↦ by
    have hm := (mem_validLayerQueries_iff.mp hq₁) u₀ j
    rw [validNeighborQueries_of_degree_pos hdeg, Finset.mem_image] at hm
    rcases hm with ⟨w, hw, hqw⟩; exact ⟨w, (mem_neighborFinset K _ _).mp hw, hqw.symm⟩
  rcases hget 0 with ⟨w₀, hadj0, hqw₀⟩; rcases hget 1 with ⟨w₁, hadj1, hqw₁⟩
  have hsub : ∀ {j w}, K.Adj (Sum.inl 0) w → q₁ u₀ j = some w →
      binTreeSubgraph.Adj (Sum.inl 0) w := fun {j w} hadj hqj ↦ by
    have hedg := finalEdges_subset_bfsNextState 2 st₁ q₂ (by
      rw [bfsNextState_finalEdges, Finset.mem_union, mem_bfsQueriedEdges_iff]
      exact Or.inr ⟨u₀, j, w, hqj, rfl⟩)
    exact heq ▸ (bfsOutputGraph_adj _ _ _).mpr ⟨hedg, K.ne_of_adj hadj⟩
  have heq_same : (w₀ = Sum.inl 1 ∧ w₁ = Sum.inl 1) ∨ (w₀ = Sum.inl 2 ∧ w₁ = Sum.inl 2) := by
    rcases (binTreeSubgraph_adj_root_iff w₀).mp (hsub hadj0 hqw₀) with rfl | rfl <;>
      rcases (binTreeSubgraph_adj_root_iff w₁).mp (hsub hadj1 hqw₁) with rfl | rfl
    · exact Or.inl ⟨rfl, rfl⟩
    · exact False.elim (hbad (Or.inl ⟨hqw₀, hqw₁⟩))
    · exact False.elim (hbad (Or.inr ⟨hqw₀, hqw₁⟩))
    · exact Or.inr ⟨rfl, rfl⟩
  have hmiss : ∀ a b c : Fin 7 ⊕ Fin 7, binTreeSubgraph.Adj a b →
      a ≠ Sum.inl 0 → b ≠ Sum.inl 0 → a ≠ c → b ≠ c →
      (∀ j : Fin 2, q₁ u₀ j = some c) → False := fun a b c hab ha0 hb0 hac hbc hqall ↦ by
    have hcur : ∀ x : st₁.currentVertices, x.1 = c := fun x ↦ by
      let x' : Fin 7 ⊕ Fin 7 := x.1
      have hx : x' ∈ st₁.currentVertices := x.2
      rw [bfsNextState_currentVertices, Finset.mem_sdiff, mem_bfsQueriedNeighbors_iff] at hx
      rcases hx.1 with ⟨u, j, hquj⟩
      have hu : u = u₀ := Subtype.ext (bfsInitState_cur_eq u)
      rw [hu, hqall j] at hquj; exact (Option.some.inj hquj).symm
    rcases mem_finalEdges_two_layers_cur (((bfsOutputGraph_adj _ a b).mp (heq ▸ hab)).1) with
      h0 | ⟨x, hx⟩
    · rcases Sym2.mem_iff.mp h0 with h | h <;> [exact ha0 h.symm; exact hb0 h.symm]
    · rw [hcur x] at hx
      rcases Sym2.mem_iff.mp hx with h | h <;> [exact hac h.symm; exact hbc h.symm]
  rcases heq_same with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hmiss (Sum.inl 2) (Sum.inl 5) (Sum.inl 1) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun j ↦ by fin_cases j <;> [exact hqw₀; exact hqw₁])
  · exact hmiss (Sum.inl 1) (Sum.inl 3) (Sum.inl 2) (by decide) (by decide) (by decide)
      (by decide) (by decide) (fun j ↦ by fin_cases j <;> [exact hqw₀; exact hqw₁])
private lemma cur_eq_of_goodRoot
    {q₁ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices → Fin 2 →
      Option (Fin 7 ⊕ Fin 7)} (hgood : goodRootQuery q₁) :
    (bfsNextState 2 (bfsInitState (Sum.inl 0)) q₁).currentVertices = {Sum.inl 1, Sum.inl 2} := by
  have hcur0 : ∀ y : Fin 7 ⊕ Fin 7,
      y ∈ (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices ↔ y = Sum.inl 0 :=
    fun y ↦ by simp [bfsInitState_currentVertices]
  ext x; rw [bfsNextState_currentVertices, Finset.mem_sdiff, Finset.mem_union,
    mem_bfsQueriedNeighbors_iff, bfsInitState_seenVertices, hcur0]
  simp only [Finset.notMem_empty, false_or, Finset.mem_singleton, Finset.mem_insert]
  let u₀ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices := ⟨Sum.inl 0, by simp⟩
  refine ⟨fun ⟨⟨u, j, hqu⟩, _⟩ ↦ ?_, fun hx ↦ ⟨⟨u₀, ?_⟩, by rcases hx with rfl | rfl <;> decide⟩⟩
  · have hu : u = u₀ := Subtype.ext (bfsInitState_cur_eq u); rw [hu] at hqu
    rcases hgood with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> fin_cases j <;> simp_all [u₀]
  · rcases hx with rfl | rfl <;> rcases hgood with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
      [exact ⟨0, h0⟩; exact ⟨1, h1⟩; exact ⟨1, h1⟩; exact ⟨0, h0⟩]

private lemma validLayerQueries_binTree_subset {S : Finset (Fin 7 ⊕ Fin 7)}
    (hS : ∀ u ∈ S, u ∈ binTreeActiveVerts) :
    validLayerQueries binTreeSubgraph S 2 ⊆ validLayerQueries binTreeAmbientGraph S 2 :=
  validLayerQueries_subset_of_isDegreePreserving
    (isDegreePreservingSubgraph_iff.mp binTree_isDegreePreserving).1 (by norm_num)
    (fun u hu ↦ (isDegreePreservingSubgraph_iff.mp binTree_isDegreePreserving).2.1 u (hS u hu))
private lemma bfsStateProb_one_goodRoot_eq
    {q₁ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices → Fin 2 →
      Option (Fin 7 ⊕ Fin 7)} (hgood : goodRootQuery q₁) :
    bfsStateProb binTreeAmbientGraph 1 2 (bfsNextState 2 (bfsInitState (Sum.inl 0)) q₁)
        (fun st ↦ bfsOutputGraph st = binTreeSubgraph) =
      (1 / 16 : ℝ) *
        bfsStateProb binTreeSubgraph 1 2 (bfsNextState 2 (bfsInitState (Sum.inl 0)) q₁)
          (fun st ↦ bfsOutputGraph st = binTreeSubgraph) := by
  let st₁ := bfsNextState 2 (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)) q₁
  have hcur : st₁.currentVertices = {Sum.inl 1, Sum.inl 2} := cur_eq_of_goodRoot hgood
  have hQsub := validLayerQueries_binTree_subset (S := st₁.currentVertices) (fun u hu ↦ by
    rcases mem_pair_iff_or hcur hu with rfl | rfl <;> decide)
  have hsum : (∑ q₂ ∈ validLayerQueries binTreeAmbientGraph st₁.currentVertices 2,
        bfsStateProb binTreeAmbientGraph 0 2 (bfsNextState 2 st₁ q₂)
          (fun st ↦ bfsOutputGraph st = binTreeSubgraph)) =
      ∑ q₂ ∈ validLayerQueries binTreeSubgraph st₁.currentVertices 2,
        bfsStateProb binTreeSubgraph 0 2 (bfsNextState 2 st₁ q₂)
          (fun st ↦ bfsOutputGraph st = binTreeSubgraph) := by
    classical simp only [bfsStateProb_zero]
    refine (Finset.sum_subset hQsub (fun q₂ hq₂ hnot ↦ ?_)).symm
    suffices hne : bfsOutputGraph (bfsNextState 2 st₁ q₂) ≠ binTreeSubgraph by simp [hne]
    intro heq; apply hnot; rw [mem_validLayerQueries_iff]; intro u j
    have hdeg_amb : 0 < binTreeAmbientGraph.degree u.1 := by
      rcases mem_pair_iff_or hcur u.2 with h | h <;> rw [h] <;> decide
    have hmem := (mem_validLayerQueries_iff.mp hq₂) u j
    rw [validNeighborQueries_of_degree_pos hdeg_amb, Finset.mem_image] at hmem
    rcases hmem with ⟨w, hw, hqw⟩
    have hadj_amb : binTreeAmbientGraph.Adj u.1 w := (mem_neighborFinset _ _ _).mp hw
    have hedg : s(u.1, w) ∈ (bfsNextState 2 st₁ q₂).finalEdges := by
      rw [bfsNextState_finalEdges, Finset.mem_union, mem_bfsQueriedEdges_iff]
      exact Or.inr ⟨u, j, w, hqw.symm, rfl⟩
    rw [← hqw, some_mem_validNeighborQueries_iff, ← heq]
    exact (bfsOutputGraph_adj _ u.1 w).mpr ⟨hedg, binTreeAmbientGraph.ne_of_adj hadj_amb⟩
  have hcard : ∀ (K : SimpleGraph (Fin 7 ⊕ Fin 7)) [DecidableRel K.Adj],
      0 < K.degree (Sum.inl 1) → 0 < K.degree (Sum.inl 2) →
      (validLayerQueries K st₁.currentVertices 2).card =
        K.degree (Sum.inl 1) ^ 2 * K.degree (Sum.inl 2) ^ 2 := fun K _ h1 h2 ↦ by
    rw [card_validLayerQueries,
      Finset.prod_coe_sort st₁.currentVertices (fun x ↦ (validNeighborQueries K x).card ^ 2),
      hcur, Finset.prod_pair (by decide), card_validNeighborQueries_of_degree_pos h1,
      card_validNeighborQueries_of_degree_pos h2]
  rw [bfsStateProb_succ, bfsStateProb_succ, hsum,
    show (validLayerQueries binTreeSubgraph st₁.currentVertices 2).card = 81 by
      rw [hcard binTreeSubgraph (by decide) (by decide)]; decide,
    show (validLayerQueries binTreeAmbientGraph st₁.currentVertices 2).card = 1296 by
      rw [hcard binTreeAmbientGraph (by decide) (by decide)]; decide]; push_cast; ring
private lemma bfsStateProb_two_root_eq :
    bfsStateProb binTreeAmbientGraph 2 2 (bfsInitState (Sum.inl 0))
        (fun st ↦ bfsOutputGraph st = binTreeSubgraph) =
      (1 / 64 : ℝ) *
        bfsStateProb binTreeSubgraph 2 2 (bfsInitState (Sum.inl 0))
          (fun st ↦ bfsOutputGraph st = binTreeSubgraph) := by
  have hQsub := validLayerQueries_binTree_subset
    (S := (bfsInitState (Sum.inl 0)).currentVertices) (fun u hu ↦ by
      have : u = Sum.inl 0 := by simpa [bfsInitState_currentVertices] using hu
      subst this; decide)
  have hsum : (∑ q₁ ∈ validLayerQueries binTreeAmbientGraph
          (bfsInitState (Sum.inl 0)).currentVertices 2,
        bfsStateProb binTreeAmbientGraph 1 2 (bfsNextState 2 (bfsInitState (Sum.inl 0)) q₁)
          (fun st ↦ bfsOutputGraph st = binTreeSubgraph)) =
      (1 / 16 : ℝ) * ∑ q₁ ∈ validLayerQueries binTreeSubgraph
          (bfsInitState (Sum.inl 0)).currentVertices 2,
        bfsStateProb binTreeSubgraph 1 2 (bfsNextState 2 (bfsInitState (Sum.inl 0)) q₁)
          (fun st ↦ bfsOutputGraph st = binTreeSubgraph) := by
    rw [Finset.mul_sum, ← Finset.sum_subset hQsub (fun q₁ hq₁ hnot ↦
      bfsStateProb_one_eq_zero_of_not_goodRoot binTreeAmbientGraph (by decide) hq₁
        (fun hgood ↦ hnot (goodRoot_mem_sub hgood)))]
    refine Finset.sum_congr rfl (fun q₁ hq₁ ↦ ?_)
    by_cases hgood : goodRootQuery q₁
    · exact bfsStateProb_one_goodRoot_eq hgood
    · rw [bfsStateProb_one_eq_zero_of_not_goodRoot binTreeAmbientGraph (by decide)
          (hQsub hq₁) hgood,
        bfsStateProb_one_eq_zero_of_not_goodRoot binTreeSubgraph (by decide) hq₁ hgood, mul_zero]
  have hcard : ∀ (K : SimpleGraph (Fin 7 ⊕ Fin 7)) [DecidableRel K.Adj],
      0 < K.degree (Sum.inl 0) →
      (validLayerQueries K (bfsInitState (Sum.inl 0)).currentVertices 2).card =
        K.degree (Sum.inl 0) ^ 2 := fun K _ h0 ↦ by
    rw [card_validLayerQueries,
      Finset.prod_coe_sort _ (fun x ↦ (validNeighborQueries K x).card ^ 2),
      bfsInitState_currentVertices, Finset.prod_singleton,
      card_validNeighborQueries_of_degree_pos h0]
  rw [bfsStateProb_succ, bfsStateProb_succ, hsum,
    show (validLayerQueries binTreeSubgraph
        (bfsInitState (Sum.inl 0)).currentVertices 2).card = 4 by
      rw [hcard binTreeSubgraph (by decide)]; decide,
    show (validLayerQueries binTreeAmbientGraph
        (bfsInitState (Sum.inl 0)).currentVertices 2).card = 16 by
      rw [hcard binTreeAmbientGraph (by decide)]; decide]; push_cast; ring
private lemma binTreeSubgraph_edge_cases (x y : Fin 7 ⊕ Fin 7) (hadj : binTreeSubgraph.Adj x y) :
    (s(x, y) = s(Sum.inl 0, Sum.inl 1) ∨ s(x, y) = s(Sum.inl 0, Sum.inl 2) ∨
      s(x, y) = s(Sum.inl 1, Sum.inl 3) ∨ s(x, y) = s(Sum.inl 1, Sum.inl 4) ∨
      s(x, y) = s(Sum.inl 2, Sum.inl 5) ∨ s(x, y) = s(Sum.inl 2, Sum.inl 6)) ∧ x ≠ y := by
  revert x y hadj; decide

private lemma zero_lt_binTreeSubgraph_two_root :
    0 < bfsStateProb binTreeSubgraph 2 2 (bfsInitState (Sum.inl 0))
      (fun st ↦ bfsOutputGraph st = binTreeSubgraph) := by
  let q₁₀ : (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)).currentVertices → Fin 2 →
      Option (Fin 7 ⊕ Fin 7)
    | _, ⟨0, _⟩ => some (Sum.inl 1) | _, ⟨_ + 1, _⟩ => some (Sum.inl 2)
  have hq₁₀ : q₁₀ ∈ validLayerQueries binTreeSubgraph
      (bfsInitState (Sum.inl 0)).currentVertices 2 := goodRoot_mem_sub (Or.inl ⟨rfl, rfl⟩)
  let st₁ := bfsNextState 2 (bfsInitState (Sum.inl 0 : Fin 7 ⊕ Fin 7)) q₁₀
  have hcur : st₁.currentVertices = {Sum.inl 1, Sum.inl 2} :=
    cur_eq_of_goodRoot (Or.inl ⟨rfl, rfl⟩)
  let q₂₀ : st₁.currentVertices → Fin 2 → Option (Fin 7 ⊕ Fin 7)
    | u, ⟨0, _⟩ => if u.1 = Sum.inl 1 then some (Sum.inl 3) else some (Sum.inl 5)
    | u, ⟨_ + 1, _⟩ => if u.1 = Sum.inl 1 then some (Sum.inl 4) else some (Sum.inl 6)
  have hne12 : (Sum.inl 2 : Fin 7 ⊕ Fin 7) ≠ Sum.inl 1 := by decide
  have hq₂₀ : q₂₀ ∈ validLayerQueries binTreeSubgraph st₁.currentVertices 2 := by
    rw [mem_validLayerQueries_iff]; intro u j
    rcases mem_pair_iff_or hcur u.2 with h1 | h1
    · fin_cases j <;> dsimp only [q₂₀, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h h1)),
          some_mem_validNeighborQueries_iff, h1] <;> decide
    · fin_cases j <;> dsimp only [q₂₀, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim ((h1 ▸ hne12) h)),
          some_mem_validNeighborQueries_iff, h1] <;> decide
  have hout : bfsOutputGraph (bfsNextState 2 st₁ q₂₀) = binTreeSubgraph := by
    refine le_antisymm (bfsOutputGraph_le_of_subset_edgeFinset
      (finalEdges_bfsNextState_subset_edgeFinset
        (finalEdges_bfsNextState_subset_edgeFinset (by simp) hq₁₀) hq₂₀)) (fun x y hadj ↦ ?_)
    have hcases := binTreeSubgraph_edge_cases x y hadj
    have hu0 : (Sum.inl 0 : Fin 7 ⊕ Fin 7) ∈ (bfsInitState (Sum.inl 0)).currentVertices := by
      simp [bfsInitState_currentVertices]
    have hu1 : (Sum.inl 1 : Fin 7 ⊕ Fin 7) ∈ st₁.currentVertices := by rw [hcur]; simp
    have hu2 : (Sum.inl 2 : Fin 7 ⊕ Fin 7) ∈ st₁.currentVertices := by rw [hcur]; simp
    refine (bfsOutputGraph_adj _ x y).mpr ⟨?_, hcases.2⟩
    rcases hcases.1 with h | h | h | h | h | h <;>
      rw [h, bfsNextState_finalEdges, Finset.mem_union]
    · left; rw [bfsNextState_finalEdges, Finset.mem_union, mem_bfsQueriedEdges_iff]
      exact Or.inr ⟨⟨Sum.inl 0, hu0⟩, 0, Sum.inl 1, rfl, rfl⟩
    · left; rw [bfsNextState_finalEdges, Finset.mem_union, mem_bfsQueriedEdges_iff]
      exact Or.inr ⟨⟨Sum.inl 0, hu0⟩, 1, Sum.inl 2, rfl, rfl⟩
    · right; exact mem_bfsQueriedEdges_iff.mpr ⟨⟨Sum.inl 1, hu1⟩, 0, Sum.inl 3, rfl, rfl⟩
    · right; exact mem_bfsQueriedEdges_iff.mpr ⟨⟨Sum.inl 1, hu1⟩, 1, Sum.inl 4, rfl, rfl⟩
    · right; exact mem_bfsQueriedEdges_iff.mpr ⟨⟨Sum.inl 2, hu2⟩, 0, Sum.inl 5, rfl, rfl⟩
    · right; exact mem_bfsQueriedEdges_iff.mpr ⟨⟨Sum.inl 2, hu2⟩, 1, Sum.inl 6, rfl, rfl⟩
  have hout' :
      bfsOutputGraph (bfsNextState 2 (bfsNextState 2 (bfsInitState (Sum.inl 0)) q₁₀) q₂₀) =
        binTreeSubgraph := hout
  rw [bfsStateProb_succ]
  refine div_pos (Finset.sum_pos' (fun q _ ↦ bfsStateProb_nonneg _ _ _ _ _) ⟨q₁₀, hq₁₀, ?_⟩)
    (Nat.cast_pos.mpr (card_validLayerQueries_pos _ _ _))
  rw [bfsStateProb_succ]
  refine div_pos (Finset.sum_pos' (fun q _ ↦ bfsStateProb_nonneg _ _ _ _ _) ⟨q₂₀, hq₂₀, ?_⟩)
    (Nat.cast_pos.mpr (card_validLayerQueries_pos _ _ _))
  classical simp [bfsStateProb_zero, hout']

/-- Counterexample to the literal exponent `d^t + 1` in the degree-preserving BFS probability
lifting lemma at `d = 2`, `t = 2`, `c = 1/2`, constructed from the 7-vertex complete binary tree
inside a 14-vertex graph. -/
theorem counterexample_lemma35_literal_exponent :
    ∃ (G G' : SimpleGraph (Fin 7 ⊕ Fin 7)) (_ : DecidableRel G.Adj) (_ : DecidableRel G'.Adj)
      (S : Finset (Fin 7 ⊕ Fin 7)),
      IsDegreePreservingSubgraph G G' S (1 / 2) ∧
      0 < randomBoundedBfsOnProb G' S 2 2 (fun Out ↦ Out = G') ∧
      randomBoundedBfsProb G 2 2 (fun Out ↦ Out = G') <
        (1 / 2 : ℝ) ^ (2 ^ 2 + 1) * randomBoundedBfsOnProb G' S 2 2 (fun Out ↦ Out = G') := by
  have hsum_sub : (∑ v ∈ binTreeActiveVerts, bfsStateProb binTreeSubgraph 2 2 (bfsInitState v)
        (fun st ↦ bfsOutputGraph st = binTreeSubgraph)) =
      bfsStateProb binTreeSubgraph 2 2 (bfsInitState (Sum.inl 0))
        (fun st ↦ bfsOutputGraph st = binTreeSubgraph) :=
    Finset.sum_eq_single (Sum.inl 0) (fun v hv hne ↦
      bfsStateProb_two_eq_zero_of_ne_root binTreeSubgraph v (Or.inl (by revert v hv hne; decide)))
      (fun hnot ↦ False.elim (hnot (by decide)))
  have hsum_amb : (∑ v : Fin 7 ⊕ Fin 7, bfsStateProb binTreeAmbientGraph 2 2 (bfsInitState v)
        (fun st ↦ bfsOutputGraph st = binTreeSubgraph)) =
      bfsStateProb binTreeAmbientGraph 2 2 (bfsInitState (Sum.inl 0))
        (fun st ↦ bfsOutputGraph st = binTreeSubgraph) :=
    Finset.sum_eq_single (Sum.inl 0) (fun v _ hne ↦
      bfsStateProb_two_eq_zero_of_ne_root binTreeAmbientGraph v (by revert v hne; decide))
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ _)))
  have hc14 : (Finset.univ : Finset (Fin 7 ⊕ Fin 7)).card = 14 := by decide
  have hc7 : binTreeActiveVerts.card = 7 := by decide
  have hpos : 0 < randomBoundedBfsOnProb binTreeSubgraph binTreeActiveVerts 2 2
      (fun Out ↦ Out = binTreeSubgraph) := by
    rw [randomBoundedBfsOnProb_def, hsum_sub, hc7]
    exact div_pos zero_lt_binTreeSubgraph_two_root (by norm_num)
  refine ⟨binTreeAmbientGraph, binTreeSubgraph, inferInstance, inferInstance, binTreeActiveVerts,
    binTree_isDegreePreserving, hpos, ?_⟩
  have hratio : randomBoundedBfsProb binTreeAmbientGraph 2 2 (fun Out ↦ Out = binTreeSubgraph) =
      (1 / 128 : ℝ) *
        randomBoundedBfsOnProb binTreeSubgraph binTreeActiveVerts 2 2
          (fun Out ↦ Out = binTreeSubgraph) := by
    rw [randomBoundedBfsProb_def, randomBoundedBfsOnProb_def, randomBoundedBfsOnProb_def,
      hsum_amb, hsum_sub, hc14, hc7, bfsStateProb_two_root_eq]; push_cast; ring
  rw [hratio]; exact mul_lt_mul_of_pos_right (by norm_num) hpos
end ErrataCounterexamples

end Papers.arxiv_2511_10230
