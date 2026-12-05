module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas Fidalgo, Puyuan Ye, "Simulating
   Evolvability as a Learning Algorithm: Empirical Investigations on Distribution Sensitivity,
   Robustness, and Constraint Tradeoffs", arXiv:2507.18666, https://arxiv.org/abs/2507.18666.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Languages.Probabilistic.QueriesWith
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.MachineLearning.StatisticalQuery.Parity
public import Papers.arxiv_2507_18666.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Statistical-Query Simulation and Non-Evolvability of Parity (`arXiv:2507.18666`, Sections 2–5)

This module formalizes two foundational pillars of Valiant's evolvability framework invoked in
`arXiv:2507.18666` (`main.tex:36, 44, 60-61, 109, 234, 353, 440`):

1. **Zero-gradient orthogonality plateau of parity**: under `uniformDist n`, distinct parity
   functions `parityOn S` and `parityOn T` have exact zero performance (`perf = 0`), causing the
   strictly beneficial (`no-neutral`) mutator to halt immediately at generation `0` whenever the
   target support `S` lies outside the initial neighborhood.
2. **Statistical-query simulation and exponential lower bound (Valiant 2009; Feldman 2008;
   Kearns 1998)**: any `g`-generation evolutionary learner over an arbitrary representation type `R`
   inspecting neighborhoods of size at most `p` compiles to a statistical-query learner making at
   most `g * (p + 1)` queries (and hence a PAC learner via `Learns.isPACLearnerFor`), forcing the
   exponential bound `2^n ≤ (g * (p + 1)) / τ^2 + 1 / (1 - ε)^2` whenever it evolves `parityClass n`
   to performance `≥ 1 - ε` under tolerance `τ > 0`.

## Main definitions

* `Papers.arxiv_2507_18666.selectCandidate`: Valiant beneficial-first, neutral-second candidate
  selector over evaluated neighborhood lists.
* `Papers.arxiv_2507_18666.detEvolve`: deterministic `g`-generation evolutionary trajectory.
* `Papers.arxiv_2507_18666.evolveSQ`: statistical-query simulation of `detEvolve` in
  `Cslib.MachineLearning.StatisticalQuery.Algorithm`.

## Main results

* `Papers.arxiv_2507_18666.perf_uniformDist_parityOn`: `perf (uniformDist n) (parityOn S)
  (parityOn T) = if S = T then 1 else 0`.
* `Papers.arxiv_2507_18666.strictMutator_parityOn_halts`: strictly beneficial evolution on parity
  halts immediately with zero performance unless `S ∈ insert T (N T)` (`main.tex:353`).
* `Papers.arxiv_2507_18666.isQueryBounded_evolveSQ`: `evolveSQ` makes at most `g * (p + 1)`
  statistical queries.
* `Papers.arxiv_2507_18666.evolveSQ_learnsStateless`,
  `Papers.arxiv_2507_18666.evolveSQ_isPACLearnerFor`: bounded-neighborhood evolvability implies
  statistical-query learnability and PAC learnability (`main.tex:44, 61`).
* `Papers.arxiv_2507_18666.parity_evolvability_sq_lower_bound`: universal representation-free
  exponential lower bound `2^n ≤ (g * (p + 1)) / τ^2 + 1 / (1 - ε)^2` for evolving parities.
-/

public section

namespace Papers.arxiv_2507_18666

open Finset
open scoped BigOperators ENNReal NNReal

/-! ### Orthogonality plateau and immediate strictly-beneficial stall on parity -/

/-- Under `uniformDist n`, distinct parities have exact performance `0` and identical parities have
performance `1` (`main.tex:44, 234`). -/
theorem perf_uniformDist_parityOn {n : ℕ} (S T : Finset (Fin n)) :
    perf (uniformDist n) (parityOn S) (parityOn T) = if S = T then 1 else 0 := by
  rw [perf_eq_corr, uniformDist_eq]
  exact Cslib.MachineLearning.StatisticalQuery.corr_uniformOfFintype_parityOn S T

/-- At any parity hypothesis `T ≠ S` whose neighborhood `N` does not already contain the exact
secret support `S`, `beneficialSet` is empty for every positive threshold `t > 0`. -/
theorem beneficialSet_parityOn_eq_empty {n : ℕ} {S T : Finset (Fin n)} (hTS : T ≠ S)
    {N : Finset (Finset (Fin n))} (hSN : S ∉ N) {t : ℝ} (ht : 0 < t) :
    beneficialSet N (fun R' ↦ perf (uniformDist n) (parityOn S) (parityOn R')) t T = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro R' hmem
  obtain ⟨hRN, hgain⟩ := mem_beneficialSet_iff.mp hmem
  have hRS : R' ≠ S := fun h ↦ hSN (h ▸ hRN)
  rw [perf_uniformDist_parityOn, perf_uniformDist_parityOn, ite_eq_right hTS.symm,
    ite_eq_right hRS.symm] at hgain
  linarith

/-- In the strictly beneficial (`no-neutral`) regime (`main.tex:169-170, 353`), starting from any
`T ≠ S` with `S ∉ N T`, the evolutionary Markov chain halts immediately at `T` with performance `0`
for every generation count `g`. -/
theorem strictMutator_parityOn_halts {n : ℕ} {S T : Finset (Fin n)} (hTS : T ≠ S)
    (N : Finset (Fin n) → Finset (Finset (Fin n))) (hSN : S ∉ N T) {t : ℝ} (ht : 0 < t)
    (g : ℕ) :
    evolveMarkov
      (fun R' ↦ strictMutatorStepPMF (N R')
        (fun Q ↦ perf (uniformDist n) (parityOn S) (parityOn Q)) t R') g T = PMF.pure T ∧
      perf (uniformDist n) (parityOn S) (parityOn T) = 0 := by
  refine ⟨?_, by rw [perf_uniformDist_parityOn, ite_eq_right hTS.symm]⟩
  cases g with
  | zero => exact evolveMarkov_zero _ T
  | succ g' =>
    have hempty := beneficialSet_parityOn_eq_empty hTS hSN ht
    rw [evolveMarkov_succ, strictMutatorStepPMF_of_empty hempty, PMF.pure_bind]

/-! ### Statistical-query simulation of bounded-neighborhood evolution -/

/-- Beneficial-first, neutral-second deterministic candidate selection rule over an evaluated
neighborhood list `(r', v(r'))`. -/
noncomputable def selectCandidate {R : Type} (t vCurr : ℝ)
    (candidates : List (R × ℝ)) : Option R := by
  classical
  exact match candidates.find? (fun p ↦ decide (vCurr + t ≤ p.2)) with
  | some (r', _) => some r'
  | none =>
      match candidates.find? (fun p ↦ decide (vCurr - t ≤ p.2)) with
      | some (r', _) => some r'
      | none => none

/-- Deterministic `g`-generation evolutionary trajectory driven by valuation `v : R → ℝ`,
neighborhood list `neigh : R → List R`, and threshold `t`. -/
noncomputable def detEvolve {R : Type} (neigh : R → List R) (v : R → ℝ) (t : ℝ) :
    ℕ → R → R
  | 0, r => r
  | g + 1, r =>
      match selectCandidate t (v r) ((neigh r).map fun r' ↦ (r', v r')) with
      | some r' => detEvolve neigh v t g r'
      | none => r

/-- Queries `perfQuery (eval r')` sequentially across a candidate list `L`. -/
def queryCandidates {n : ℕ} {R : Type} (eval : R → Cslib.BooleanFunction n) :
    List R →
      Cslib.OracleComp
        (Cslib.MachineLearning.StatisticalQuery.spec (Cslib.BitString n)) (List (R × ℝ))
  | [] => pure []
  | r' :: rs =>
      Cslib.OracleComp.query (perfQuery (eval r')) >>= fun val ↦
        (fun rest ↦ (r', val) :: rest) <$> queryCandidates eval rs

/-- `queryCandidates eval L` makes at most `L.length` statistical queries. -/
theorem isQueryBounded_queryCandidates {n : ℕ} {R : Type} (eval : R → Cslib.BooleanFunction n)
    (L : List R) :
    (queryCandidates eval L).IsQueryBounded L.length := by
  induction L with
  | nil =>
    unfold queryCandidates
    exact Cslib.OracleComp.IsCostBounded.pure [] 0
  | cons r' rs ih =>
    unfold queryCandidates
    simpa only [List.length_cons] using
      Cslib.OracleComp.IsCostBounded.liftBind (perfQuery (eval r'))
        (fun val ↦ (fun rest ↦ (r', val) :: rest) <$> queryCandidates eval rs)
        rs.length fun _ ↦ (Cslib.OracleComp.isCostBounded_map_iff _ _ _).mpr ih

private theorem interpret_queryCandidates_bind {n : ℕ} {R α : Type}
    (eval : R → Cslib.BooleanFunction n)
    (answer : Cslib.MachineLearning.StatisticalQuery.Query (Cslib.BitString n) → ℝ)
    (L : List R)
    (k : List (R × ℝ) →
      Cslib.OracleComp (Cslib.MachineLearning.StatisticalQuery.spec (Cslib.BitString n)) α) :
    Cslib.OracleComp.interpret (m := Id) answer (queryCandidates eval L >>= k) =
      Cslib.OracleComp.interpret (m := Id) answer
        (k (L.map fun r' ↦ (r', answer (perfQuery (eval r'))))) := by
  induction L generalizing k with
  | nil => rfl
  | cons r' rs ih =>
    simp only [queryCandidates, ← bind_pure_comp, bind_assoc,
      Cslib.OracleComp.interpret_id_query_bind, List.map_cons]
    exact ih (fun rest ↦ k ((r', answer (perfQuery (eval r'))) :: rest))

/-- Statistical-query learner simulating `g` generations of `detEvolve` via `perfQuery` oracle
calls (`main.tex:44, 61`). -/
noncomputable def evolveSQ {n : ℕ} {R : Type} (eval : R → Cslib.BooleanFunction n)
    (neigh : R → List R) (t : ℝ) :
    ℕ → R →
      Cslib.OracleComp (Cslib.MachineLearning.StatisticalQuery.spec (Cslib.BitString n))
        (Cslib.BitString n → Bool)
  | 0, r => pure (eval r)
  | g + 1, r =>
      Cslib.OracleComp.query (perfQuery (eval r)) >>= fun vCurr ↦
        queryCandidates eval (neigh r) >>= fun candVals ↦
          match selectCandidate t vCurr candVals with
          | some r' => evolveSQ eval neigh t g r'
          | none => pure (eval r)

/-- When every neighborhood list has length at most `p`, `evolveSQ` makes at most `g * (p + 1)`
statistical queries across `g` generations. -/
theorem isQueryBounded_evolveSQ {n : ℕ} {R : Type} (eval : R → Cslib.BooleanFunction n)
    {neigh : R → List R} {p : ℕ} (hneigh : ∀ r, (neigh r).length ≤ p)
    (t : ℝ) (g : ℕ) (r₀ : R) :
    (evolveSQ eval neigh t g r₀).IsQueryBounded (g * (p + 1)) := by
  induction g generalizing r₀ with
  | zero =>
    unfold evolveSQ
    simpa only [Nat.zero_mul] using Cslib.OracleComp.IsCostBounded.pure (eval r₀) 0
  | succ g ih =>
    unfold evolveSQ
    have hcand : (queryCandidates eval (neigh r₀)).IsQueryBounded p :=
      (isQueryBounded_queryCandidates eval (neigh r₀)).mono (hneigh r₀)
    have hstep : ∀ vCurr : ℝ,
        (queryCandidates eval (neigh r₀) >>= fun candVals ↦
          match selectCandidate t vCurr candVals with
          | some r' => evolveSQ eval neigh t g r'
          | none => pure (eval r₀)).IsQueryBounded (p + g * (p + 1)) := fun vCurr ↦
      Cslib.OracleComp.IsCostBounded.bind hcand fun candVals ↦ by
        cases selectCandidate t vCurr candVals with
        | none => exact Cslib.OracleComp.IsCostBounded.pure (eval r₀) (g * (p + 1))
        | some r' => exact ih r'
    have htotal := Cslib.OracleComp.IsCostBounded.liftBind (perfQuery (eval r₀))
      (fun vCurr ↦ queryCandidates eval (neigh r₀) >>= fun candVals ↦
        match selectCandidate t vCurr candVals with
        | some r' => evolveSQ eval neigh t g r'
        | none => pure (eval r₀))
      (p + g * (p + 1)) hstep
    have heq : p + g * (p + 1) + 1 = (g + 1) * (p + 1) := by ring
    simpa only [heq] using htotal

/-- Running `evolveSQ` against a statistical-query oracle `answer` produces the exact hypothesis of
`detEvolve` driven by valuation `r ↦ answer (perfQuery (eval r))`. -/
theorem run_evolveSQ_eq_detEvolve {n : ℕ} {R : Type} (eval : R → Cslib.BooleanFunction n)
    (neigh : R → List R) (t : ℝ)
    (answer : Cslib.MachineLearning.StatisticalQuery.Query (Cslib.BitString n) → ℝ)
    (g : ℕ) (r₀ : R) :
    Cslib.MachineLearning.StatisticalQuery.run (evolveSQ eval neigh t g r₀) answer =
      eval (detEvolve neigh (fun r ↦ answer (perfQuery (eval r))) t g r₀) := by
  induction g generalizing r₀ with
  | zero =>
    unfold Cslib.MachineLearning.StatisticalQuery.run evolveSQ detEvolve
    rfl
  | succ g ih =>
    unfold Cslib.MachineLearning.StatisticalQuery.run evolveSQ detEvolve
    rw [Cslib.OracleComp.interpret_id_query_bind, interpret_queryCandidates_bind]
    cases selectCandidate t (answer (perfQuery (eval r₀)))
      (List.map (fun r' ↦ (r', answer (perfQuery (eval r')))) (neigh r₀)) with
    | none => rfl
    | some r' => exact ih r'

/-- **Evolvability implies statistical-query learnability** (Valiant 2009; Feldman 2008;
`main.tex:44, 61`). If `detEvolve` reaches performance `≥ 1 - ε` against every `τ`-accurate
performance valuation on `C`, then `evolveSQ` learns `C` from statistical queries with tolerance `τ`
and disagreement error `ε / 2`. -/
theorem evolveSQ_learnsStateless {n : ℕ} {R : Type} (eval : R → Cslib.BooleanFunction n)
    (neigh : R → List R) (t : ℝ) (g : ℕ) (r₀ : R)
    (D : PMF (Cslib.BitString n))
    (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool)
    {τ ε : ℝ}
    (hevolve : ∀ f ∈ C, ∀ v : R → ℝ, (∀ r, |v r - perf D f (eval r)| ≤ τ) →
      1 - ε ≤ perf D f (eval (detEvolve neigh v t g r₀))) :
    Cslib.MachineLearning.StatisticalQuery.LearnsStateless
      (evolveSQ eval neigh t g r₀) D C τ (ε / 2) := by
  intro c hc answer hanswer
  rw [run_evolveSQ_eq_detEvolve]
  have hv : ∀ r, |answer (perfQuery (eval r)) - perf D c (eval r)| ≤ τ := fun r ↦ by
    rw [← expect_perfQuery_eq_perf]
    exact hanswer (perfQuery (eval r))
  have hperf := hevolve c hc (fun r ↦ answer (perfQuery (eval r))) hv
  rw [perf_eq_one_sub_two_mul_disagreement] at hperf
  linarith

/-- **Evolvability implies PAC learnability** (`main.tex:44, 59-61`): any adaptive SQ-evolvable
concept class over `g` generations with neighborhood size `≤ p` and tolerance `τ ≥ 0` is PAC
learnable from `(g * (p + 1)) * m` labelled examples once
`(g * (p + 1)) * (2 * exp (-(m * τ^2) / 2)) ≤ δ`. -/
theorem evolveSQ_isPACLearnerFor {n : ℕ} {R : Type} (eval : R → Cslib.BooleanFunction n)
    {neigh : R → List R} {p : ℕ} (hneigh : ∀ r, (neigh r).length ≤ p)
    (t : ℝ) (g : ℕ) (r₀ : R) (D : PMF (Cslib.BitString n))
    (C : Cslib.MachineLearning.PACLearning.ConceptClass (Cslib.BitString n) Bool)
    {τ : ℝ} (hτ : 0 ≤ τ) {ε δ : Set.Ioo (0 : ℝ≥0) 1}
    (hlearns : Cslib.MachineLearning.StatisticalQuery.Learns
      (evolveSQ eval neigh t g r₀) D C τ ε.val)
    {m : ℕ} (hm : (g * (p + 1) : ℕ) * (2 * Real.exp (-(m * τ ^ 2) / 2)) ≤ δ.val) :
    Cslib.MachineLearning.PACLearning.IsPACLearnerFor ((g * (p + 1)) * m) ε δ C
      (Cslib.MachineLearning.StatisticalQuery.realizable D C) :=
  hlearns.isPACLearnerFor (isQueryBounded_evolveSQ eval hneigh t g r₀) hτ hm

/-- **Representation-independent exponential lower bound for evolving parity** (Kearns 1998;
Valiant 2009; `main.tex:36, 44, 60-61, 234, 440`). If `detEvolve` over *any* representation type
`R`, evaluation map `eval`, neighborhood `neigh` of size `≤ p`, initial state `r₀`, threshold `t`,
and `g` generations achieves `perf (uniformDist n) (parityOn S) ≥ 1 - ε` (`0 ≤ ε < 1`) against all
`τ`-accurate performance valuations (`0 < τ`) for every parity target `S ⊆ Fin n`, then
`2^n ≤ (g * (p + 1)) / τ^2 + 1 / (1 - ε)^2`. -/
theorem parity_evolvability_sq_lower_bound {n : ℕ} {R : Type}
    (eval : R → Cslib.BooleanFunction n)
    {neigh : R → List R} {p : ℕ} (hneigh : ∀ r, (neigh r).length ≤ p)
    (t : ℝ) (g : ℕ) (r₀ : R) {τ ε : ℝ} (hτ : 0 < τ) (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hevolve : ∀ S : Finset (Fin n), ∀ v : R → ℝ,
      (∀ r, |v r - perf (uniformDist n) (parityOn S) (eval r)| ≤ τ) →
      1 - ε ≤ perf (uniformDist n) (parityOn S) (eval (detEvolve neigh v t g r₀))) :
    (2 : ℝ) ^ n ≤ (g * (p + 1) : ℕ) / τ ^ 2 + 1 / (1 - ε) ^ 2 := by
  have hstateless : Cslib.MachineLearning.StatisticalQuery.LearnsStateless
      (evolveSQ eval neigh t g r₀) (Cslib.Probability.PMF.uniformOfFintype (Cslib.BitString n))
      (parityClass n) τ (ε / 2) := by
    rw [← uniformDist_eq]
    refine evolveSQ_learnsStateless eval neigh t g r₀ (uniformDist n) (parityClass n) ?_
    intro f hf v hv
    rcases mem_parityClass_iff.mp hf with ⟨S, rfl⟩
    exact hevolve S v hv
  have hbound := hstateless.two_pow_card_le_of_parityOn_mem
    (isQueryBounded_evolveSQ eval hneigh t g r₀)
    (fun S ↦ mem_parityClass_iff.mpr ⟨S, rfl⟩) hτ (by linarith) (by linarith)
  simpa only [Fintype.card_fin, show 1 - 2 * (ε / 2) = 1 - ε by ring] using hbound

/-- Non-vacuity witness at experimental dimension `n = 5` (`main.tex:123`): single-variable-toggle
parity evolution from `∅` halts immediately in the strictly beneficial regime for target
`S = {0, 1}` with performance `0`. -/
theorem nonvacuity_parity_strict_halt_n5 :
    let S : Finset (Fin 5) := {0, 1}
    let N : Finset (Fin 5) → Finset (Finset (Fin 5)) :=
      fun T ↦ univ.image fun i : Fin 5 ↦ symmDiff T {i}
    evolveMarkov
      (fun R' ↦ strictMutatorStepPMF (N R')
        (fun Q ↦ perf (uniformDist 5) (parityOn S) (parityOn Q)) (1 / 100) R') 500 ∅ =
      PMF.pure ∅ ∧
    perf (uniformDist 5) (parityOn S) (parityOn (∅ : Finset (Fin 5))) = 0 := by
  intro S N
  have hTS : (∅ : Finset (Fin 5)) ≠ S := by
    intro h
    have h0 : (0 : Fin 5) ∈ (∅ : Finset (Fin 5)) := by rw [h]; simp [S]
    exact notMem_empty 0 h0
  have hSN : S ∉ N ∅ := by
    intro hmem
    rcases mem_image.mp hmem with ⟨i, _, hi⟩
    have hcard : S.card = 1 := by
      rw [← hi, ← bot_eq_empty, bot_symmDiff, card_singleton]
    have hcard2 : S.card = 2 := by decide
    omega
  exact strictMutator_parityOn_halts hTS N hSN (by norm_num) 500

end Papers.arxiv_2507_18666
