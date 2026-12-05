module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Manas, "Sorting with constraints",
   arXiv:2509.02616, https://arxiv.org/abs/2509.02616. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.Query.FreeM
public import Cslib.Algorithms.Lean.Query.Sort.LEQuery
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2509_02616.CliqueSolve
public import Papers.arxiv_2509_02616.ColorSolve
public import Papers.arxiv_2509_02616.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Sym.Card
import Mathlib.MeasureTheory.Constructions.SimpleGraph
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Basic

/-!
# Section 5: Erdős–Rényi Random Graphs `G(n, p)`

Formalization of the probabilistic results stated in the Abstract (`main.tex:64`), Section 2
(`main.tex:87–88`), and Section 5 (`main.tex:431–432`) of A. Manas, "Sorting with constraints"
(`arXiv:2509.02616`), using Mathlib's canonical binomial random graph measure
`SimpleGraph.binomialRandom (Fin n) p` (`G(Fin n, p)`).

## Main definitions

- `Papers.arxiv_2509_02616.bruteForceSolve`: probes every edge of `G` directly in `|E(G)|`
  probes.
- `Papers.arxiv_2509_02616.erdosRenyiSolve`: deterministic hybrid algorithm dispatching at
  threshold `p < log n / √n` between `bruteForceSolve` and `cliqueSolveByCliqueNum` (using
  `CliqueSolve` per Section 2 and Section 5 `main.tex:87, 431`, repairing the typo `ColorSolve`
  at `main.tex:432`).

## Main results

- `Papers.arxiv_2509_02616.binomialRandom_indepNum_tail`:
  `G(Fin n, p).real {G | ⌊3 log n / p⌋ + 2 ≤ G.indepNum} ≤ 1 / n`.
- `Papers.arxiv_2509_02616.binomialRandom_edgeCount_upper_tail`: for `p ≤ log n / √n`,
  `G(Fin n, p).real {G | n^(3/2) log n ≤ |E(G)|} ≤ 4 / n`.
- `Papers.arxiv_2509_02616.cliqueSolve_binomialRandom_whp` and
  `Papers.arxiv_2509_02616.cliqueSolve_binomialRandom_const_p_whp`: `O(p⁻¹ n log² n)` probes
  w.h.p. for `p > 0`, and `O(n log² n)` w.h.p. for `p = Ω(1)` (`main.tex:87, 431`).
- `Papers.arxiv_2509_02616.erdosRenyiSolve_correct` and
  `Papers.arxiv_2509_02616.erdosRenyiSolve_whp`: deterministic recovery of `D` and
  `O(n^(3/2) log n)` probes with probability at least `1 - 4 / n` uniformly in `p ∈ [0, 1]`
  (`main.tex:64, 87, 432`).
- `Papers.arxiv_2509_02616.colorSolve_binomialRandom_half_lower_bound`: formalization-note
  disproof showing that on `G(Fin n, 1/2)` (where `1/2 ≥ log n / √n` for large `n`), literal
  `ColorSolve` requires `Ω(n² / (log n)²)` probes with probability tending to `1`, strictly
  exceeding `C n^(3/2) log n` for every `C > 0` (confirming `CliqueSolve` at `main.tex:432`).
-/

public section

namespace Papers.arxiv_2509_02616

open Cslib Cslib.FreeM Cslib.Query Filter MeasureTheory ProbabilityTheory unitInterval
open scoped Topology

/-! ### Brute-Force Edge Recovery and Hybrid Erdős–Rényi Algorithm -/

section Algorithms

variable {V : Type}

/-- Oriented single-edge digraph containing only `(u, v)`. -/
def singleEdgeDigraph (u v : V) : Digraph V where
  Adj a b := a = u ∧ b = v

/-- Probe every unordered edge in a list `es : List (Sym2 V)` once and orient it via `oracle`. -/
noncomputable def bruteForceEdgesList : List (Sym2 V) → FreeM (LEQuery V) (Digraph V)
  | [] => pure ⊥
  | e :: es =>
    let uv := Quot.out e
    do
      let c ← LEQuery.ask uv.1 uv.2
      let rest ← bruteForceEdgesList es
      if c then
        pure (singleEdgeDigraph uv.1 uv.2 ⊔ rest)
      else
        pure (singleEdgeDigraph uv.2 uv.1 ⊔ rest)

/-- Brute-force algorithm probing every edge of `G` directly (`main.tex:432`). -/
noncomputable def bruteForceSolve [Fintype V] (G : SimpleGraph V) :
    FreeM (LEQuery V) (Digraph V) := by
  classical
  exact bruteForceEdgesList G.edgeFinset.toList

private theorem bruteForceEdgesList_onlyValidProbes {G : SimpleGraph V}
    (oracle : {ι : Type} → LEQuery V ι → ι) :
    ∀ es : List (Sym2 V), (∀ e ∈ es, e ∈ G.edgeSet) →
      OnlyValidProbes G oracle (bruteForceEdgesList es)
  | [], _ => onlyValidProbes_pure G oracle ⊥
  | e :: es, hes => by
    have he : e ∈ G.edgeSet := hes e List.mem_cons_self
    have hrep : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    have hadj : G.Adj (Quot.out e).1 (Quot.out e).2 := by
      rw [← SimpleGraph.mem_edgeSet, hrep]
      exact he
    simp only [bruteForceEdgesList]
    refine onlyValidProbes_bind (onlyValidProbes_ask oracle hadj) ?_
    refine onlyValidProbes_bind
      (bruteForceEdgesList_onlyValidProbes oracle es (fun e' he' ↦
        hes e' (List.mem_cons_of_mem e he'))) ?_
    split_ifs <;> exact onlyValidProbes_pure G oracle _

private theorem bruteForceEdgesList_queries (oracle : {ι : Type} → LEQuery V ι → ι) :
    ∀ es : List (Sym2 V), (bruteForceEdgesList es).countQueries oracle = es.length
  | [] => FreeM.countQueries_pure oracle ⊥
  | e :: es => by
    simp only [bruteForceEdgesList, FreeM.countQueries_bind, List.length_cons]
    have hq : (LEQuery.ask (Quot.out e).1 (Quot.out e).2).countQueries oracle = 1 :=
      FreeM.countQueries_lift oracle _
    have hfin : ∀ (c : Bool) (rest : Digraph V),
        (if c then pure (singleEdgeDigraph (Quot.out e).1 (Quot.out e).2 ⊔ rest)
          else pure (singleEdgeDigraph (Quot.out e).2 (Quot.out e).1 ⊔ rest) :
            FreeM (LEQuery V) (Digraph V)).countQueries oracle = 0 := fun c _ ↦ by
      cases c <;> exact FreeM.countQueries_pure oracle _
    rw [hq, hfin, bruteForceEdgesList_queries oracle es]
    omega

private theorem bruteForceEdgesList_eval_adj {G : SimpleGraph V} {D : Digraph V}
    (hO : IsOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) :
    ∀ es : List (Sym2 V), (∀ e ∈ es, e ∈ G.edgeSet) →
      ∀ a b : V, ((bruteForceEdgesList es).eval oracle).Adj a b ↔
        s(a, b) ∈ es ∧ D.Adj a b
  | [], _, a, b => by
    simp only [bruteForceEdgesList, FreeM.eval_pure, Digraph.bot_adj, List.not_mem_nil, false_and]
  | e :: es, hes, a, b => by
    have he : e ∈ G.edgeSet := hes e List.mem_cons_self
    have hrep : s((Quot.out e).1, (Quot.out e).2) = e := Quot.out_eq e
    have hadj : G.Adj (Quot.out e).1 (Quot.out e).2 := by
      rw [← SimpleGraph.mem_edgeSet, hrep]
      exact he
    have hih := bruteForceEdgesList_eval_adj hO hP es
      (fun e' he' ↦ hes e' (List.mem_cons_of_mem e he')) a b
    simp only [bruteForceEdgesList, FreeM.eval_bind, LEQuery.eval_ask]
    set u := (Quot.out e).1
    set v := (Quot.out e).2
    by_cases hc : oracle (.le u v) = true
    · have hDuv : D.Adj u v := (hP.eq_true_iff hadj).mp hc
      have hnot_vu : ¬ D.Adj v u := hO.asymm hDuv
      simp only [hc, ↓reduceIte, FreeM.eval_pure, Digraph.sup_adj, singleEdgeDigraph, hih,
        List.mem_cons]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hmem, hD⟩)
        · exact ⟨Or.inl hrep, hDuv⟩
        · exact ⟨Or.inr hmem, hD⟩
      · rintro ⟨heq | hmem, hD⟩
        · rw [← hrep, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl ⟨rfl, rfl⟩
          · exact (hnot_vu hD).elim
        · exact Or.inr ⟨hmem, hD⟩
    · have hcf : oracle (.le u v) = false := Bool.eq_false_iff.mpr hc
      have hDvu : D.Adj v u := (hP.eq_false_iff hO hadj).mp hcf
      have hnot_uv : ¬ D.Adj u v := fun h ↦ hO.asymm h hDvu
      simp only [hcf, Bool.false_eq_true, ↓reduceIte, FreeM.eval_pure, Digraph.sup_adj,
        singleEdgeDigraph, hih, List.mem_cons]
      constructor
      · rintro (⟨rfl, rfl⟩ | ⟨hmem, hD⟩)
        · exact ⟨Or.inl (by rw [Sym2.eq_swap, hrep]), hDvu⟩
        · exact ⟨Or.inr hmem, hD⟩
      · rintro ⟨heq | hmem, hD⟩
        · rw [← hrep, Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact (hnot_uv hD).elim
          · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨hmem, hD⟩

/-- `bruteForceSolve` queries only allowed edges of `G`. -/
theorem bruteForceSolve_onlyValidProbes [Fintype V] (G : SimpleGraph V)
    (oracle : {ι : Type} → LEQuery V ι → ι) :
    OnlyValidProbes G oracle (bruteForceSolve G) := by
  classical
  unfold bruteForceSolve
  exact bruteForceEdgesList_onlyValidProbes oracle _ fun e he ↦
    SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he)

/-- `bruteForceSolve` makes exactly `|E(G)|` probes. -/
theorem bruteForceSolve_queries [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (oracle : {ι : Type} → LEQuery V ι → ι) :
    (bruteForceSolve G).countQueries oracle = G.edgeFinset.card := by
  classical
  unfold bruteForceSolve
  rw [bruteForceEdgesList_queries, Finset.length_toList]
  congr 1
  ext e
  simp only [SimpleGraph.mem_edgeFinset]

/-- `bruteForceSolve` recovers any orientation `D` of `G` deterministically. -/
theorem bruteForceSolve_correct [Fintype V] {G : SimpleGraph V} {D : Digraph V}
    (hO : IsOrientation G D) {oracle : {ι : Type} → LEQuery V ι → ι}
    (hP : IsProbeOracle G D oracle) :
    (bruteForceSolve G).eval oracle = D := by
  classical
  unfold bruteForceSolve
  ext u v
  rw [bruteForceEdgesList_eval_adj hO hP _
    (fun e he ↦ SimpleGraph.mem_edgeFinset.mp (Finset.mem_toList.mp he)) u v]
  simp only [Finset.mem_toList, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
  exact ⟨fun h ↦ h.2, fun huv ↦ ⟨hO.adj_of_dir huv, huv⟩⟩

/-- Deterministic hybrid Erdős–Rényi sorting algorithm (`main.tex:64, 87, 432` repaired to use
`CliqueSolve` above the threshold `log n / √n`): runs `bruteForceSolve` when `p < log n / √n`
and `cliqueSolveByCliqueNum` when `p ≥ log n / √n`. -/
noncomputable def erdosRenyiSolve {n : ℕ} (p : I) (G : SimpleGraph (Fin n)) :
    FreeM (LEQuery (Fin n)) (Digraph (Fin n)) :=
  if (p : ℝ) < Real.log (n : ℝ) / Real.sqrt (n : ℝ) then
    bruteForceSolve G
  else
    cliqueSolveByCliqueNum G

/-- `erdosRenyiSolve` queries only allowed edges of `G`. -/
theorem erdosRenyiSolve_onlyValidProbes {n : ℕ} (p : I) {G : SimpleGraph (Fin n)}
    {D : Digraph (Fin n)} (hOD : IsAcyclicOrientation G D)
    {oracle : {ι : Type} → LEQuery (Fin n) ι → ι} (hP : IsProbeOracle G D oracle) :
    OnlyValidProbes G oracle (erdosRenyiSolve p G) := by
  unfold erdosRenyiSolve
  split_ifs
  · exact bruteForceSolve_onlyValidProbes G oracle
  · exact cliqueSolveByCliqueNum_onlyValidProbes hOD hP

/-- **Deterministic correctness of `erdosRenyiSolve` (`main.tex:64, 88`)**: For every graph `G`,
every threshold parameter `p ∈ [0, 1]`, and every acyclic orientation `D` of `G`,
`erdosRenyiSolve p G` recovers `D` exactly. -/
theorem erdosRenyiSolve_correct {n : ℕ} (p : I) {G : SimpleGraph (Fin n)}
    {D : Digraph (Fin n)} (hOD : IsAcyclicOrientation G D)
    {oracle : {ι : Type} → LEQuery (Fin n) ι → ι} (hP : IsProbeOracle G D oracle) :
    (erdosRenyiSolve p G).eval oracle = D := by
  unfold erdosRenyiSolve
  split_ifs
  · exact bruteForceSolve_correct hOD.toIsOrientation hP
  · exact cliqueSolveByCliqueNum_correct hOD hP

end Algorithms

/-! ### Probabilistic Analysis on `SimpleGraph.binomialRandom` -/

section BinomialRandomGraph

variable {V : Type*}

/-- Pushforward map from edge-indicator predicates on `Sym2 V` to `SimpleGraph V`. -/
private def graphOfPred (f : Sym2 V → Prop) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | f e}

private theorem measurable_graphOfPred :
    Measurable (graphOfPred (V := V)) := by
  rw [SimpleGraph.measurable_iff_adj]
  intro u v
  have h1 : (fun f : Sym2 V → Prop ↦ (graphOfPred f).Adj u v) =
      fun f ↦ f s(u, v) ∧ u ≠ v := by
    funext f
    simp [graphOfPred, SimpleGraph.fromEdgeSet_adj]
  rw [h1]
  exact (measurable_pi_apply s(u, v)).and measurable_const

private theorem binomialRandom_eq_map_infinitePi [Countable V] (p : I) :
    SimpleGraph.binomialRandom V p =
      (Measure.infinitePi (fun e : Sym2 V ↦ Ber(¬ e.IsDiag, False, p))).map graphOfPred := by
  rw [SimpleGraph.binomialRandom_eq_map, ProbabilityTheory.setBernoulli_eq_map,
    Measure.map_map SimpleGraph.measurable_fromEdgeSet]
  · rfl
  · exact measurable_set_iff.mpr fun e ↦ measurable_pi_apply e

private def nonDiagEdges [Fintype V] [DecidableEq V] : Finset (Sym2 V) :=
  Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag

private def subsetEdges [Fintype V] [DecidableEq V] (S : Finset V) : Finset (Sym2 V) :=
  Finset.univ.filter fun e : Sym2 V ↦ ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ S

private theorem card_nonDiagEdges [Fintype V] [DecidableEq V] :
    (nonDiagEdges (V := V)).card = (Fintype.card V).choose 2 := by
  have h1 : (nonDiagEdges (V := V)).card = Fintype.card {e : Sym2 V // ¬ e.IsDiag} := by
    rw [nonDiagEdges, Fintype.card_subtype]
  rw [h1, Sym2.card_subtype_not_diag]

private theorem card_subsetEdges [Fintype V] [DecidableEq V] (S : Finset V) :
    (subsetEdges S).card = S.card.choose 2 := by
  rw [← Fintype.card_coe S, ← Sym2.card_subtype_not_diag (α := S)]
  let emb : {e : Sym2 S // ¬ e.IsDiag} → subsetEdges S := fun e ↦
    ⟨e.1.map Subtype.val, by
      rw [subsetEdges, Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · rcases e with ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v => simpa [Sym2.mk_isDiag_iff, Subtype.val_inj] using he
      · intro v hv
        rcases Sym2.mem_map.mp hv with ⟨w, _, rfl⟩
        exact w.2⟩
  rw [← Fintype.card_coe (subsetEdges S)]
  refine (Fintype.card_of_bijective (f := emb) ⟨?_, ?_⟩).symm
  · rintro ⟨e₁, _⟩ ⟨e₂, _⟩ h
    exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
  · rintro ⟨e, hmem⟩
    rw [subsetEdges, Finset.mem_filter] at hmem
    rcases hmem with ⟨_, hnd, hin⟩
    obtain ⟨⟨u, v⟩, rfl⟩ := Quot.exists_rep e
    have hu : u ∈ S := hin u (Sym2.mem_mk_left u v)
    have hv : v ∈ S := hin v (Sym2.mem_mk_right u v)
    have hne : (⟨u, hu⟩ : S) ≠ ⟨v, hv⟩ := fun h ↦
      Sym2.mk_isDiag_iff.not.mp hnd (congrArg Subtype.val h)
    exact ⟨⟨s(⟨u, hu⟩, ⟨v, hv⟩), Sym2.mk_isDiag_iff.not.mpr hne⟩, Subtype.ext rfl⟩

private theorem measurableSet_singleton_simpleGraph [Countable V] (G₀ : SimpleGraph V) :
    MeasurableSet ({G₀} : Set (SimpleGraph V)) := by
  have heq : ({G₀} : Set (SimpleGraph V)) =
      ⋂ u : V, ⋂ v : V, (fun G : SimpleGraph V ↦ G.Adj u v) ⁻¹' {G₀.Adj u v} := by
    ext G
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro rfl _ _; rfl
    · intro h
      ext u v
      exact eq_iff_iff.mp (h u v)
  rw [heq]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
  exact (SimpleGraph.measurable_iff_adj.mp measurable_id u v) (measurableSet_singleton _)

private theorem measurableSet_simpleGraph_of_finite [Finite V] (s : Set (SimpleGraph V)) :
    MeasurableSet s := by
  have : Countable V := Finite.to_countable
  rw [← Set.biUnion_of_singleton s]
  exact MeasurableSet.biUnion (Set.to_countable s) fun G _ ↦
    measurableSet_singleton_simpleGraph G

/-- Exact probability under `G(V, p)` that a subset `S` forms an independent set. -/
theorem binomialRandom_real_isIndepSet [Finite V] (p : I) (S : Finset V) :
    (SimpleGraph.binomialRandom V p).real {G : SimpleGraph V | G.IsIndepSet (S : Set V)} =
      (1 - (p : ℝ)) ^ S.card.choose 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set μ := Measure.infinitePi (fun e : Sym2 V ↦ Ber(¬ e.IsDiag, False, p))
  have hmA : MeasurableSet {G : SimpleGraph V | G.IsIndepSet (S : Set V)} :=
    measurableSet_simpleGraph_of_finite _
  rw [binomialRandom_eq_map_infinitePi, measureReal_def,
    Measure.map_apply measurable_graphOfPred hmA]
  have hpre : graphOfPred ⁻¹' {G : SimpleGraph V | G.IsIndepSet (S : Set V)} =
      Set.pi (subsetEdges S : Set (Sym2 V)) (fun _ ↦ {False}) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff, subsetEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hind e ⟨hnd, hin⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        have hnot := hind (hin u (Sym2.mem_mk_left u v)) (hin v (Sym2.mem_mk_right u v)) huv
        simp only [graphOfPred, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, not_and] at hnot
        exact eq_false (fun hf ↦ hnot hf huv)
    · intro hf u hu v hv huv hadj
      simp only [graphOfPred, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hadj
      have hfalse := hf s(u, v) ⟨Sym2.mk_isDiag_iff.not.mpr huv, fun w hw ↦ by
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      exact hfalse.mp hadj.1
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton False)]
  have hterm : ∀ e ∈ subsetEdges S,
      (Ber(¬ e.IsDiag, False, p) {False} : ENNReal) = ENNReal.ofReal (1 - (p : ℝ)) := by
    intro e he
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2.1
    have hneq : (¬ e.IsDiag) ≠ False := by simp [hnd]
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_mem p
      (measurableSet_singleton False) hneq rfl]
    rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr (unitInterval.le_one p))]
    rfl
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_subsetEdges,
    ← ENNReal.ofReal_pow (sub_nonneg.mpr (unitInterval.le_one p)),
    ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr (unitInterval.le_one p)) _)]

/-- Exact probability under `G(V, p)` that a subset `S` forms a clique. -/
theorem binomialRandom_real_isClique [Finite V] (p : I) (S : Finset V) :
    (SimpleGraph.binomialRandom V p).real {G : SimpleGraph V | G.IsClique (S : Set V)} =
      (p : ℝ) ^ S.card.choose 2 := by
  classical
  have : Fintype V := Fintype.ofFinite V
  set μ := Measure.infinitePi (fun e : Sym2 V ↦ Ber(¬ e.IsDiag, False, p))
  have hmA : MeasurableSet {G : SimpleGraph V | G.IsClique (S : Set V)} :=
    measurableSet_simpleGraph_of_finite _
  rw [binomialRandom_eq_map_infinitePi, measureReal_def,
    Measure.map_apply measurable_graphOfPred hmA]
  have hpre : graphOfPred ⁻¹' {G : SimpleGraph V | G.IsClique (S : Set V)} =
      Set.pi (subsetEdges S : Set (Sym2 V)) (fun _ ↦ {True}) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff, subsetEdges, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hcl e ⟨hnd, hin⟩
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := Sym2.mk_isDiag_iff.not.mp hnd
        have hadj := hcl (hin u (Sym2.mem_mk_left u v)) (hin v (Sym2.mem_mk_right u v)) huv
        simp only [graphOfPred, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq] at hadj
        exact eq_true hadj.1
    · intro hf u hu v hv huv
      simp only [graphOfPred, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq]
      refine ⟨?_, huv⟩
      have htrue := hf s(u, v) ⟨Sym2.mk_isDiag_iff.not.mpr huv, fun w hw ↦ by
        rcases Sym2.mem_iff.mp hw with rfl | rfl <;> assumption⟩
      exact of_eq_true htrue
  rw [hpre, Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton True)]
  have hterm : ∀ e ∈ subsetEdges S,
      (Ber(¬ e.IsDiag, False, p) {True} : ENNReal) = ENNReal.ofReal (p : ℝ) := by
    intro e he
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2.1
    have htrue : (¬ e.IsDiag) = True := eq_true hnd
    rw [ProbabilityTheory.bernoulliMeasure_apply_of_mem_of_notMem p
      (measurableSet_singleton True) htrue (by simp)]
    rw [ENNReal.ofReal_eq_coe_nnreal (unitInterval.nonneg p)]
    rfl
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, card_subsetEdges,
    ← ENNReal.ofReal_pow (unitInterval.nonneg p),
    ENNReal.toReal_ofReal (pow_nonneg (unitInterval.nonneg p) _)]

/-- Elementary first-moment union bound: `n.choose t * (1 - q)^(t.choose 2) ≤ 1 / n` for
`t = ⌊3 log n / q⌋ + 2`, `n ≥ 3`, and `0 < q ≤ 1`. -/
private theorem union_bound_exp_le {n : ℕ} (hn : 3 ≤ n) {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    let t := Nat.floor (3 * Real.log (n : ℝ) / q) + 2
    (n.choose t : ℝ) * (1 - q) ^ t.choose 2 ≤ 1 / (n : ℝ) := by
  intro t
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have ht2 : 2 ≤ t := Nat.le_add_left 2 _
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (by omega : 0 < t)
  have hchoose_le : (n.choose t : ℝ) ≤ (n : ℝ) ^ t := by
    have hnat : n.choose t ≤ n ^ t := by
      have h1 : t.factorial * n.choose t = n.descFactorial t :=
        (Nat.descFactorial_eq_factorial_mul_choose n t).symm
      have h2 : n.descFactorial t ≤ n ^ t := Nat.descFactorial_le_pow n t
      have hfac : 1 ≤ t.factorial := Nat.factorial_pos t
      calc n.choose t = 1 * n.choose t := (Nat.one_mul _).symm
        _ ≤ t.factorial * n.choose t := Nat.mul_le_mul_right _ hfac
        _ = n.descFactorial t := h1
        _ ≤ n ^ t := h2
    exact_mod_cast hnat
  have h1mq_le : (1 - q) ^ t.choose 2 ≤ Real.exp (-q * (t.choose 2 : ℝ)) := by
    have hbase : 1 - q ≤ Real.exp (-q) := by
      have := Real.add_one_le_exp (-q)
      linarith
    have hpow := pow_le_pow_left₀ (by linarith) hbase (t.choose 2)
    rw [← Real.exp_nat_mul] at hpow
    simpa only [mul_comm (-q)] using hpow
  have hchoose2 : (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
    have hnat : 2 * t.choose 2 = t * (t - 1) := Nat.choose_two_right t ▸ by
      have heven : 2 ∣ t * (t - 1) := Nat.even_mul_pred_self t |>.two_dvd
      exact Nat.mul_div_cancel' heven
    have hcast : 2 * (t.choose 2 : ℝ) = (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hnat
    rw [Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one] at hcast
    linarith
  have ht_sub : 3 * Real.log (n : ℝ) / q < (t : ℝ) - 1 := by
    have hfl : 3 * Real.log (n : ℝ) / q < (Nat.floor (3 * Real.log (n : ℝ) / q) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have ht_eq : (t : ℝ) = (Nat.floor (3 * Real.log (n : ℝ) / q) : ℝ) + 2 := by
      simp only [t, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have hexp_arg : (t : ℝ) * Real.log (n : ℝ) - q * (t.choose 2 : ℝ) ≤ -Real.log (n : ℝ) := by
    rw [hchoose2]
    have hq_mul : 3 * Real.log (n : ℝ) < q * ((t : ℝ) - 1) := by
      have := (div_lt_iff₀ hq0).mp ht_sub
      linarith
    have hmul_t : 3 * (t : ℝ) * Real.log (n : ℝ) ≤ q * (t : ℝ) * ((t : ℝ) - 1) := by
      nlinarith
    have ht_ge2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2
    nlinarith
  calc (n.choose t : ℝ) * (1 - q) ^ t.choose 2
      ≤ (n : ℝ) ^ t * Real.exp (-q * (t.choose 2 : ℝ)) :=
        mul_le_mul hchoose_le h1mq_le (pow_nonneg (by linarith) _) (by positivity)
    _ = Real.exp ((t : ℝ) * Real.log (n : ℝ) - q * (t.choose 2 : ℝ)) := by
        rw [Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, Real.exp_nat_mul,
          Real.exp_log hn_pos]
        ring_nf
    _ ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr hexp_arg
    _ = 1 / (n : ℝ) := by rw [Real.exp_neg, Real.exp_log hn_pos, one_div]

/-- **Independence number upper tail on `G(Fin n, p)` (`main.tex:431`)**: for `n ≥ 3` and `p > 0`,
with `t = ⌊3 log n / p⌋ + 2`, `G(Fin n, p).real {G | t ≤ G.indepNum} ≤ 1 / n`. -/
theorem binomialRandom_indepNum_tail {n : ℕ} (hn : 3 ≤ n) {p : I} (hp : 0 < (p : ℝ)) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) | Nat.floor (3 * Real.log (n : ℝ) / (p : ℝ)) + 2 ≤ G.indepNum} ≤
      1 / (n : ℝ) := by
  classical
  set t := Nat.floor (3 * Real.log (n : ℝ) / (p : ℝ)) + 2
  have hsub : {G : SimpleGraph (Fin n) | t ≤ G.indepNum} ⊆
      ⋃ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) | G.IsIndepSet (S : Set (Fin n))} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG
    obtain ⟨U, hU⟩ := G.exists_isNIndepSet_indepNum
    have hle : t ≤ U.card := hU.card_eq ▸ hG
    obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hle
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) ?_
    exact hU.isIndepSet.mono (Finset.coe_subset.mpr hSU)
  calc (SimpleGraph.binomialRandom (Fin n) p).real {G : SimpleGraph (Fin n) | t ≤ G.indepNum}
      ≤ (SimpleGraph.binomialRandom (Fin n) p).real
          (⋃ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
            {G : SimpleGraph (Fin n) | G.IsIndepSet (S : Set (Fin n))}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          (SimpleGraph.binomialRandom (Fin n) p).real
            {G : SimpleGraph (Fin n) | G.IsIndepSet (S : Set (Fin n))} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          (1 - (p : ℝ)) ^ t.choose 2 := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [binomialRandom_real_isIndepSet, (Finset.mem_powersetCard.mp hS).2]
    _ = (n.choose t : ℝ) * (1 - (p : ℝ)) ^ t.choose 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ 1 / (n : ℝ) := union_bound_exp_le hn hp (unitInterval.le_one p)

/-- **Clique number upper tail on `G(Fin n, 1/2)`** (used for the `ColorSolve` lower bound):
for `n ≥ 3`, `G(Fin n, 1/2).real {G | ⌊6 log n⌋ + 2 ≤ G.cliqueNum} ≤ 1 / n`. -/
theorem binomialRandom_half_cliqueNum_tail {n : ℕ} (hn : 3 ≤ n) :
    let pHalf : I := ⟨1 / 2, by norm_num⟩
    (SimpleGraph.binomialRandom (Fin n) pHalf).real
      {G : SimpleGraph (Fin n) | Nat.floor (6 * Real.log (n : ℝ)) + 2 ≤ G.cliqueNum} ≤
      1 / (n : ℝ) := by
  classical
  intro pHalf
  set t := Nat.floor (6 * Real.log (n : ℝ)) + 2
  have hsub : {G : SimpleGraph (Fin n) | t ≤ G.cliqueNum} ⊆
      ⋃ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG
    obtain ⟨U, hU⟩ := G.exists_isNClique_cliqueNum
    have hle : t ≤ U.card := hU.card_eq ▸ hG
    obtain ⟨S, hSU, hScard⟩ := Finset.exists_subset_card_eq hle
    refine Set.mem_biUnion (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩) ?_
    exact hU.isClique.subset (Finset.coe_subset.mpr hSU)
  calc (SimpleGraph.binomialRandom (Fin n) pHalf).real {G : SimpleGraph (Fin n) | t ≤ G.cliqueNum}
      ≤ (SimpleGraph.binomialRandom (Fin n) pHalf).real
          (⋃ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
            {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          (SimpleGraph.binomialRandom (Fin n) pHalf).real
            {G : SimpleGraph (Fin n) | G.IsClique (S : Set (Fin n))} :=
        measureReal_biUnion_finset_le _ _
    _ = ∑ S ∈ Finset.powersetCard t (Finset.univ : Finset (Fin n)),
          (1 - (1 / 2 : ℝ)) ^ t.choose 2 := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        rw [binomialRandom_real_isClique, (Finset.mem_powersetCard.mp hS).2]
        have : (pHalf : ℝ) = 1 - (1 / 2 : ℝ) := by norm_num [pHalf]
        rw [this]
    _ = (n.choose t : ℝ) * (1 - (1 / 2 : ℝ)) ^ t.choose 2 := by
        rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ ≤ 1 / (n : ℝ) := by
        have h := union_bound_exp_le hn (q := 1 / 2) (by norm_num) (by norm_num)
        have heq : 3 * Real.log (n : ℝ) / (1 / 2 : ℝ) = 6 * Real.log (n : ℝ) := by ring
        simpa only [heq] using h

/-! ### Edge-Count Concentration via Chebyshev's Inequality -/

private theorem binomialRandom_edgeCount_chebyshev {n : ℕ} (p : I) {c : ℝ} (hc : 0 < c) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        c ≤ |((G.edgeSet.ncard : ℕ) : ℝ) - (n.choose 2 : ℝ) * (p : ℝ)|} ≤
      (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / c ^ 2 := by
  classical
  set μ := Measure.infinitePi (fun e : Sym2 (Fin n) ↦ Ber(¬ e.IsDiag, False, p))
  set E := nonDiagEdges (V := Fin n)
  let X : Sym2 (Fin n) → (Sym2 (Fin n) → Prop) → ℝ := fun e f ↦ if f e then 1 else 0
  let S : (Sym2 (Fin n) → Prop) → ℝ := fun f ↦ ∑ e ∈ E, X e f
  have hS_eq : ∀ f : Sym2 (Fin n) → Prop,
      ((graphOfPred f).edgeSet.ncard : ℝ) = S f := by
    intro f
    have hset : (graphOfPred f).edgeSet = (E.filter fun e ↦ f e : Set (Sym2 (Fin n))) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [graphOfPred, SimpleGraph.mem_edgeSet, SimpleGraph.fromEdgeSet_adj,
          Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, E, nonDiagEdges, Finset.mem_univ,
          true_and, Sym2.mk_isDiag_iff]
        tauto
    rw [hset, Set.ncard_coe_finset, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp only [X]
    split_ifs <;> simp
  have hcoord_meas : ∀ e : Sym2 (Fin n), Measurable (fun b : Prop ↦ if b then (1 : ℝ) else 0) :=
    fun _ ↦ measurable_from_top
  have hX_meas : ∀ e : Sym2 (Fin n), Measurable (X e) := fun e ↦
    (hcoord_meas e).comp (measurable_pi_apply e)
  have hX_memLp : ∀ e : Sym2 (Fin n), MemLp (X e) 2 μ := fun e ↦
    MemLp.of_bound (hX_meas e).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun f ↦ by
      simp only [X]; split_ifs <;> norm_num)
  have hS_memLp : MemLp S 2 μ :=
    memLp_finsetSum E fun e _ ↦ hX_memLp e
  have hInd : iIndepFun X μ := ProbabilityTheory.iIndepFun_infinitePi hcoord_meas
  have hX_int : ∀ e ∈ E, ∫ f, X e f ∂μ = (p : ℝ) := by
    intro e he
    have hnd : ¬ e.IsDiag := (Finset.mem_filter.mp he).2
    have hmap : μ.map (Function.eval e) = Ber(¬ e.IsDiag, False, p) :=
      (measurePreserving_eval_infinitePi _ e).map_eq
    have heq : ∫ f, X e f ∂μ = ∫ b, (if b then (1 : ℝ) else 0) ∂Ber(¬ e.IsDiag, False, p) := by
      rw [← hmap, integral_map (measurable_pi_apply e).aemeasurable
        (hcoord_meas e).aestronglyMeasurable]
    rw [heq, ProbabilityTheory.integral_bernoulliMeasure]
    simp [hnd]
  have hS_int : ∫ f, S f ∂μ = (n.choose 2 : ℝ) * (p : ℝ) := by
    have h1 : ∫ f, S f ∂μ = ∑ e ∈ E, ∫ f, X e f ∂μ :=
      integral_finsetSum E fun e _ ↦ (hX_memLp e).integrable one_le_two
    rw [h1, Finset.sum_congr rfl hX_int, Finset.sum_const, nsmul_eq_mul, card_nonDiagEdges,
      Fintype.card_fin]
  have hX_var : ∀ e ∈ E, variance (X e) μ ≤ (p : ℝ) * (1 - (p : ℝ)) := by
    intro e he
    have hbd : ∀ᵐ f ∂μ, X e f ∈ Set.Icc (0 : ℝ) 1 := Filter.Eventually.of_forall fun f ↦ by
      simp only [X, Set.mem_Icc]; split_ifs <;> norm_num
    have hv := ProbabilityTheory.variance_le_sub_mul_sub hbd (hX_meas e).aemeasurable
    rw [hX_int e he] at hv
    linarith
  have hS_var : variance S μ ≤ (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
    have hsum_var : variance S μ = ∑ e ∈ E, variance (X e) μ := by
      have hcov : variance S μ = ∑ e₁ ∈ E, ∑ e₂ ∈ E, cov[X e₁, X e₂; μ] :=
        ProbabilityTheory.variance_fun_sum' fun e _ ↦ hX_memLp e
      rw [hcov]
      refine Finset.sum_congr rfl fun e₁ he₁ ↦ ?_
      rw [Finset.sum_eq_single e₁]
      · exact ProbabilityTheory.covariance_self (hX_meas e₁).aemeasurable
      · intro e₂ _ hne
        exact (hInd.indepFun hne.symm).covariance_eq_zero (hX_memLp e₁) (hX_memLp e₂)
      · intro hnot; exact (hnot he₁).elim
    rw [hsum_var]
    calc ∑ e ∈ E, variance (X e) μ
        ≤ ∑ _e ∈ E, (p : ℝ) * (1 - (p : ℝ)) := Finset.sum_le_sum hX_var
      _ = (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, card_nonDiagEdges, Fintype.card_fin, mul_assoc]
  have hmA : MeasurableSet
      {G : SimpleGraph (Fin n) |
        c ≤ |((G.edgeSet.ncard : ℕ) : ℝ) - (n.choose 2 : ℝ) * (p : ℝ)|} :=
    measurableSet_simpleGraph_of_finite _
  rw [binomialRandom_eq_map_infinitePi, measureReal_def,
    Measure.map_apply measurable_graphOfPred hmA]
  have hpre : graphOfPred ⁻¹'
      {G : SimpleGraph (Fin n) |
        c ≤ |((G.edgeSet.ncard : ℕ) : ℝ) - (n.choose 2 : ℝ) * (p : ℝ)|} =
      {f | c ≤ |S f - μ[S]|} := by
    ext f
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hS_eq, hS_int]
  rw [hpre]
  have hcheb := ProbabilityTheory.meas_ge_le_variance_div_sq hS_memLp hc
  have hreal : (μ {f | c ≤ |S f - μ[S]|}).toReal ≤ variance S μ / c ^ 2 := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb
    rwa [ENNReal.toReal_ofReal (div_nonneg (ProbabilityTheory.variance_nonneg S μ) (sq_nonneg c))]
      at h1
  exact hreal.trans (div_le_div_of_nonneg_right hS_var (sq_nonneg c))

private lemma half_le_log_of_two_le {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := by
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h1 : Real.log (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by norm_num)
    rw [one_div, Real.log_inv] at h1
    linarith
  exact hlog2.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hn))

/-- **Edge-count upper tail for sparse `G(Fin n, p)` (`main.tex:87, 432`)**: for `n ≥ 3` and
`p ≤ log n / √n`, `G(Fin n, p).real {G | n^(3/2) log n ≤ |E(G)|} ≤ 4 / n`. -/
theorem binomialRandom_edgeCount_upper_tail {n : ℕ} (hn : 3 ≤ n) {p : I}
    (hp : (p : ℝ) ≤ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :
    (SimpleGraph.binomialRandom (Fin n) p).real
      {G : SimpleGraph (Fin n) |
        (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ≤ (G.edgeSet.ncard : ℝ)} ≤
      4 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le (by omega)
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  set B : ℝ := (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ)
  have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    linarith
  have hB_ge : (n : ℝ) / 2 ≤ B := by
    have hBeq : B = (n : ℝ) * (Real.sqrt (n : ℝ) * Real.log (n : ℝ)) := by
      dsimp only [B]
      rw [hrpow, mul_assoc]
    have hprod : (1 / 2 : ℝ) ≤ Real.sqrt (n : ℝ) * Real.log (n : ℝ) := by nlinarith
    rw [hBeq]
    nlinarith
  have hB_pos : 0 < B := by linarith
  have hchoose_le : (n.choose 2 : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := Nat.choose_two_right n ▸ by
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hcast : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h2 : 2 * (n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    nlinarith
  have hmean_le : (n.choose 2 : ℝ) * (p : ℝ) ≤ B / 2 := by
    have hsq : (n : ℝ) ^ 2 / Real.sqrt (n : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
      have hne : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
      field_simp [hne]
      rw [Real.sq_sqrt (le_of_lt hn_pos)]
    calc (n.choose 2 : ℝ) * (p : ℝ)
        ≤ ((n : ℝ) ^ 2 / 2) * (Real.log (n : ℝ) / Real.sqrt (n : ℝ)) :=
          mul_le_mul hchoose_le hp (unitInterval.nonneg p) (by positivity)
      _ = ((n : ℝ) ^ 2 / Real.sqrt (n : ℝ)) * Real.log (n : ℝ) / 2 := by ring
      _ = B / 2 := by rw [hsq, ← hrpow]
  have hsub : {G : SimpleGraph (Fin n) | B ≤ (G.edgeSet.ncard : ℝ)} ⊆
      {G : SimpleGraph (Fin n) |
        B / 2 ≤ |((G.edgeSet.ncard : ℕ) : ℝ) - (n.choose 2 : ℝ) * (p : ℝ)|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hcheb := binomialRandom_edgeCount_chebyshev (n := n) p (c := B / 2) (by linarith)
  refine (measureReal_mono hsub).trans (hcheb.trans ?_)
  have h1mp : 1 - (p : ℝ) ≤ 1 := by linarith [unitInterval.nonneg p]
  have hvar_le : (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) ≤ B / 2 := by
    have hnn : 0 ≤ (n.choose 2 : ℝ) * (p : ℝ) :=
      mul_nonneg (Nat.cast_nonneg _) (unitInterval.nonneg p)
    nlinarith
  calc (n.choose 2 : ℝ) * (p : ℝ) * (1 - (p : ℝ)) / (B / 2) ^ 2
      ≤ (B / 2) / (B / 2) ^ 2 := div_le_div_of_nonneg_right hvar_le (sq_nonneg _)
    _ = 2 / B := by field_simp [ne_of_gt hB_pos]
    _ ≤ 2 / ((n : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (by linarith) hB_ge
    _ = 4 / (n : ℝ) := by ring

/-- Edge-count lower tail at `p = 1/2`: `G(Fin n, 1/2).real {G | |E(G)| ≤ n(n-1)/8} ≤ 4 / n`. -/
theorem binomialRandom_half_edgeCount_lower_tail {n : ℕ} (hn : 3 ≤ n) :
    let pHalf : I := ⟨1 / 2, by norm_num⟩
    (SimpleGraph.binomialRandom (Fin n) pHalf).real
      {G : SimpleGraph (Fin n) |
        (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 8} ≤
      4 / (n : ℝ) := by
  intro pHalf
  have hchoose : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have hnat : 2 * n.choose 2 = n * (n - 1) := Nat.choose_two_right n ▸ by
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hcast : 2 * (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
        rw [Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have h2 : 2 * (n.choose 2 : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      linarith
    linarith
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by linarith
  set c : ℝ := (n : ℝ) * ((n : ℝ) - 1) / 8
  have hc_pos : 0 < c := by positivity
  have hpHalf : (pHalf : ℝ) = 1 / 2 := rfl
  have hmean : (n.choose 2 : ℝ) * (pHalf : ℝ) = 2 * c := by
    rw [hpHalf, hchoose]
    dsimp only [c]
    ring
  have hsub : {G : SimpleGraph (Fin n) | (G.edgeSet.ncard : ℝ) ≤ c} ⊆
      {G : SimpleGraph (Fin n) |
        c ≤ |((G.edgeSet.ncard : ℕ) : ℝ) - (n.choose 2 : ℝ) * (pHalf : ℝ)|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    rw [hmean, abs_of_nonpos (by linarith)]
    linarith
  have hcheb := binomialRandom_edgeCount_chebyshev (n := n) pHalf hc_pos
  refine (measureReal_mono hsub).trans (hcheb.trans ?_)
  have hnum : (n.choose 2 : ℝ) * (pHalf : ℝ) * (1 - (pHalf : ℝ)) = c := by
    rw [hpHalf, hchoose]
    dsimp only [c]
    ring
  rw [hnum, div_eq_mul_inv, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt hc_pos), one_mul]
  rw [show c⁻¹ = 8 / ((n : ℝ) * ((n : ℝ) - 1)) by dsimp only [c]; field_simp]
  rw [div_le_div_iff₀ (by positivity) hn_pos]
  nlinarith

/-! ### Main Section 5 Theorems -/

/-- **Section 5 `CliqueSolve` on `G(n, p)` (`main.tex:87, 431`)**: For `n ≥ 3` and `p ∈ (0, 1]`,
with probability at least `1 - 1 / n` under `G(Fin n, p)`, `CliqueSolve` recovers every acyclic
orientation `D` of `G` in at most `260 * p⁻¹ * n * (log n)²` probes (`O(p⁻¹ n log² n)`). -/
theorem cliqueSolve_binomialRandom_whp {n : ℕ} (hn : 3 ≤ n) {p : I} (hp : 0 < (p : ℝ)) :
    1 - 1 / (n : ℝ) ≤
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          ∀ (D : Digraph (Fin n)) (oracle : {ι : Type} → LEQuery (Fin n) ι → ι),
            IsAcyclicOrientation G D → IsProbeOracle G D oracle →
            ((cliqueSolveByCliqueNum G).countQueries oracle : ℝ) ≤
              260 * (p : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ) ^ 2} := by
  set t := Nat.floor (3 * Real.log (n : ℝ) / (p : ℝ)) + 2
  set good := {G : SimpleGraph (Fin n) |
    ∀ (D : Digraph (Fin n)) (oracle : {ι : Type} → LEQuery (Fin n) ι → ι),
      IsAcyclicOrientation G D → IsProbeOracle G D oracle →
      ((cliqueSolveByCliqueNum G).countQueries oracle : ℝ) ≤
        260 * (p : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ) ^ 2}
  set bad := {G : SimpleGraph (Fin n) | t ≤ G.indepNum}
  have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le (by omega)
  have hcomp : badᶜ ⊆ good := by
    intro G hG D oracle hOD hP
    simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
    have hcl_lt : Gᶜ.cliqueNum < t := by rwa [SimpleGraph.cliqueNum_compl]
    have hcl_le_nat : Gᶜ.cliqueNum ≤ Nat.floor (3 * Real.log (n : ℝ) / (p : ℝ)) + 1 := by omega
    have hfl_le : (Nat.floor (3 * Real.log (n : ℝ) / (p : ℝ)) : ℝ) ≤
        3 * Real.log (n : ℝ) / (p : ℝ) :=
      Nat.floor_le (div_nonneg (by linarith) (le_of_lt hp))
    have hcl_r : (Gᶜ.cliqueNum : ℝ) ≤ 5 * (p : ℝ)⁻¹ * Real.log (n : ℝ) := by
      have hcast : (Gᶜ.cliqueNum : ℝ) ≤
          (Nat.floor (3 * Real.log (n : ℝ) / (p : ℝ)) : ℝ) + 1 := by exact_mod_cast hcl_le_nat
      have hp1 : (1 : ℝ) ≤ (p : ℝ)⁻¹ := one_le_inv₀ hp |>.mpr (unitInterval.le_one p)
      have h1_le : (1 : ℝ) ≤ 2 * (p : ℝ)⁻¹ * Real.log (n : ℝ) := by nlinarith
      have hfl_mul : 3 * Real.log (n : ℝ) / (p : ℝ) = 3 * (p : ℝ)⁻¹ * Real.log (n : ℝ) := by ring
      linarith
    have hq := cliqueSolveByCliqueNum_queries_le (V := Fin n) (by simp; omega) hOD hP
    simp only [Fintype.card_fin] at hq
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
    calc ((cliqueSolveByCliqueNum G).countQueries oracle : ℝ)
        ≤ 52 * (n : ℝ) * (Gᶜ.cliqueNum : ℝ) * Real.log (n : ℝ) := hq
      _ ≤ 52 * (n : ℝ) * (5 * (p : ℝ)⁻¹ * Real.log (n : ℝ)) * Real.log (n : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hlog_nn
          exact mul_le_mul_of_nonneg_left hcl_r (by positivity)
      _ = 260 * (p : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by ring
  have hcompl : (SimpleGraph.binomialRandom (Fin n) p).real badᶜ =
      1 - (SimpleGraph.binomialRandom (Fin n) p).real bad := by
    rw [probReal_compl_eq_one_sub (measurableSet_simpleGraph_of_finite _)]
  have htail := binomialRandom_indepNum_tail hn hp
  calc 1 - 1 / (n : ℝ)
      ≤ 1 - (SimpleGraph.binomialRandom (Fin n) p).real bad := by linarith
    _ = (SimpleGraph.binomialRandom (Fin n) p).real badᶜ := hcompl.symm
    _ ≤ (SimpleGraph.binomialRandom (Fin n) p).real good := measureReal_mono hcomp

private lemma measureReal_le_one_of_prob {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) : μ.real s ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ) (s := s))

private lemma tendsto_one_sub_const_div_nat (c : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 - c / (n : ℝ)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ ↦ c / (n : ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using h0.const_mul c
  simpa only [sub_zero] using tendsto_const_nhds.sub h1

/-- **Section 2 & 5 constant-density corollary (`main.tex:87, 431`)**: When `p ≥ c > 0`
(`p = Ω(1)`), `CliqueSolve` determines `D` in `O(n log² n)` probes (`≤ 260 c⁻¹ n (log n)²`) with
probability tending to `1` as `n → ∞`. -/
theorem cliqueSolve_binomialRandom_const_p_whp {c : ℝ} (hc : 0 < c)
    (p : ℕ → I) (hp : ∀ n, c ≤ (p n : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          ∀ (D : Digraph (Fin n)) (oracle : {ι : Type} → LEQuery (Fin n) ι → ι),
            IsAcyclicOrientation G D → IsProbeOracle G D oracle →
            ((cliqueSolveByCliqueNum G).countQueries oracle : ℝ) ≤
              260 * c⁻¹ * (n : ℝ) * Real.log (n : ℝ) ^ 2})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ 1 - 1 / (n : ℝ)) (h := fun _ ↦ (1 : ℝ))
    (tendsto_one_sub_const_div_nat 1) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hpn : 0 < (p n : ℝ) := lt_of_lt_of_le hc (hp n)
    refine (cliqueSolve_binomialRandom_whp hn hpn).trans (measureReal_mono fun G hG D o hOD hP ↦ ?_)
    have hinv_le : (p n : ℝ)⁻¹ ≤ c⁻¹ := inv_anti₀ hc (hp n)
    have h1 := hG D o hOD hP
    have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) ^ 2 := by positivity
    calc ((cliqueSolveByCliqueNum G).countQueries o : ℝ)
        ≤ 260 * (p n : ℝ)⁻¹ * (n : ℝ) * Real.log (n : ℝ) ^ 2 := h1
      _ = 260 * (p n : ℝ)⁻¹ * ((n : ℝ) * Real.log (n : ℝ) ^ 2) := by ring
      _ ≤ 260 * c⁻¹ * ((n : ℝ) * Real.log (n : ℝ) ^ 2) := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hnn
      _ = 260 * c⁻¹ * (n : ℝ) * Real.log (n : ℝ) ^ 2 := by ring
  · exact Eventually.of_forall fun n ↦ measureReal_le_one_of_prob _ _

/-- **Abstract, Section 2 & Section 5 Main Random-Graph Theorem (`main.tex:64, 87, 432`)**:
For every `n ≥ 3` and every edge probability `p ∈ [0, 1]`, with `G(Fin n, p)`-probability at least
`1 - 4 / n` (uniformly in `p`), `erdosRenyiSolve p G` deterministically recovers every acyclic
orientation `D` of `G` using at most `260 * n^(3/2) * log n` probes (`O(n^(3/2) log n)`). -/
theorem erdosRenyiSolve_whp {n : ℕ} (hn : 3 ≤ n) (p : I) :
    1 - 4 / (n : ℝ) ≤
      (SimpleGraph.binomialRandom (Fin n) p).real
        {G : SimpleGraph (Fin n) |
          ∀ (D : Digraph (Fin n)) (oracle : {ι : Type} → LEQuery (Fin n) ι → ι),
            IsAcyclicOrientation G D → IsProbeOracle G D oracle →
            ((erdosRenyiSolve p G).countQueries oracle : ℝ) ≤
              260 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ)} := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlogn_pos : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
    have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
    rw [hsplit, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]
  by_cases hlt : (p : ℝ) < Real.log (n : ℝ) / Real.sqrt (n : ℝ)
  · set bad := {G : SimpleGraph (Fin n) |
      (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ≤ (G.edgeSet.ncard : ℝ)}
    have hcomp : badᶜ ⊆
        {G : SimpleGraph (Fin n) |
          ∀ (D : Digraph (Fin n)) (oracle : {ι : Type} → LEQuery (Fin n) ι → ι),
            IsAcyclicOrientation G D → IsProbeOracle G D oracle →
            ((erdosRenyiSolve p G).countQueries oracle : ℝ) ≤
              260 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ)} := by
      intro G hG D oracle _ _
      simp only [bad, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hG
      simp only [erdosRenyiSolve, hlt, ↓reduceIte]
      have hcard_eq : G.edgeFinset.card = G.edgeSet.ncard := by
        rw [SimpleGraph.edgeFinset, ← Set.ncard_coe_finset, Set.coe_toFinset]
      rw [bruteForceSolve_queries, hcard_eq]
      have hB_nn : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) := by positivity
      linarith
    have hcompl : (SimpleGraph.binomialRandom (Fin n) p).real badᶜ =
        1 - (SimpleGraph.binomialRandom (Fin n) p).real bad := by
      rw [probReal_compl_eq_one_sub (measurableSet_simpleGraph_of_finite _)]
    have htail := binomialRandom_edgeCount_upper_tail hn (le_of_lt hlt)
    calc 1 - 4 / (n : ℝ)
        ≤ 1 - (SimpleGraph.binomialRandom (Fin n) p).real bad := by linarith
      _ = (SimpleGraph.binomialRandom (Fin n) p).real badᶜ := hcompl.symm
      _ ≤ _ := measureReal_mono hcomp
  · push Not at hlt
    have hp_pos : 0 < (p : ℝ) := lt_of_lt_of_le (div_pos hlogn_pos (Real.sqrt_pos.mpr hn_pos)) hlt
    have hinv_le : (p : ℝ)⁻¹ ≤ Real.sqrt (n : ℝ) / Real.log (n : ℝ) := by
      rw [inv_le_comm₀ hp_pos (div_pos (Real.sqrt_pos.mpr hn_pos) hlogn_pos), inv_div]
      exact hlt
    have h1_le_4 : 1 - 4 / (n : ℝ) ≤ 1 - 1 / (n : ℝ) := by
      have : 1 / (n : ℝ) ≤ 4 / (n : ℝ) := div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)
      linarith
    refine h1_le_4.trans ((cliqueSolve_binomialRandom_whp hn hp_pos).trans ?_)
    refine measureReal_mono fun G hG D oracle hOD hP ↦ ?_
    have hnot : ¬ (p : ℝ) < Real.log (n : ℝ) / Real.sqrt (n : ℝ) := not_lt.mpr hlt
    simp only [erdosRenyiSolve, hnot, ↓reduceIte]
    have hq := hG D oracle hOD hP
    have hnn : 0 ≤ (n : ℝ) * Real.log (n : ℝ) ^ 2 := by positivity
    calc ((cliqueSolveByCliqueNum G).countQueries oracle : ℝ)
        ≤ 260 * (p : ℝ)⁻¹ * ((n : ℝ) * Real.log (n : ℝ) ^ 2) := by linarith
      _ ≤ 260 * (Real.sqrt (n : ℝ) / Real.log (n : ℝ)) *
            ((n : ℝ) * Real.log (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le (by norm_num)) hnn
      _ = 260 * ((n : ℝ) * Real.sqrt (n : ℝ)) * Real.log (n : ℝ) := by
          field_simp [ne_of_gt hlogn_pos]
      _ = 260 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) := by rw [hrpow]

/-- Asymptotic w.h.p. statement for `erdosRenyiSolve`: for any sequence `p : ℕ → I`, the
probability that `erdosRenyiSolve (p n) G` uses at most `260 * n^(3/2) * log n` probes tends
to `1` as `n → ∞`. -/
theorem erdosRenyiSolve_tendsto_one (p : ℕ → I) :
    Tendsto (fun n : ℕ ↦
      (SimpleGraph.binomialRandom (Fin n) (p n)).real
        {G : SimpleGraph (Fin n) |
          ∀ (D : Digraph (Fin n)) (oracle : {ι : Type} → LEQuery (Fin n) ι → ι),
            IsAcyclicOrientation G D → IsProbeOracle G D oracle →
            ((erdosRenyiSolve (p n) G).countQueries oracle : ℝ) ≤
              260 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ)})
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ 1 - 4 / (n : ℝ)) (h := fun _ ↦ (1 : ℝ))
    (tendsto_one_sub_const_div_nat 4) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    exact erdosRenyiSolve_whp hn (p n)
  · exact Eventually.of_forall fun n ↦ measureReal_le_one_of_prob _ _

/-! ### Formalization Note Counterexample C (`main.tex:432`: `ColorSolve` vs `CliqueSolve`) -/

/-- Deterministic lower bound on `ColorSolve`'s probe count in terms of `|E(G)|` and `ω(G)`:
`2 * |E(G)| ≤ n * ω(G) + probes * ω(G)²`. -/
theorem colorSolve_queries_lower_bound_of_edgeCount {V : Type} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} (f : Gᶜ.Coloring (Fin k)) (oracle : {ι : Type} → LEQuery V ι → ι) :
    2 * G.edgeSet.ncard ≤
      Fintype.card V * G.cliqueNum + (colorSolve G f).countQueries oracle * G.cliqueNum ^ 2 := by
  classical
  set S : Fin k → Finset V := fun i ↦ Finset.univ.filter fun v : V ↦ f v = i
  have hS_card : ∀ i : Fin k, (S i).card ≤ G.cliqueNum := fun i ↦ by
    have hcl : G.IsClique ((S i : Finset V) : Set V) := by
      intro u hu v hv hne
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact adj_of_same_color f hne (hu.trans hv.symm)
    exact hcl.card_le_cliqueNum
  have hsum_S : ∑ i : Fin k, (S i).card = Fintype.card V := by
    rw [← Finset.card_biUnion]
    · have huniv : Finset.univ.biUnion S = (Finset.univ : Finset V) := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, S, Finset.mem_filter, true_and, iff_true]
        exact ⟨f v, rfl⟩
      rw [huniv, Finset.card_univ]
    · intro i _ j _ hij
      refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hvi hvj
      exact hij (hvi.symm.trans hvj)
  -- Partition ordered adjacent pairs `{(u, v) | G.Adj u v}` into same-color and cross-color pairs.
  set adjPairs := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  set samePairs := adjPairs.filter fun p : V × V ↦ f p.1 = f p.2
  set diffPairs := adjPairs.filter fun p : V × V ↦ f p.1 ≠ f p.2
  have hadj_card : adjPairs.card = 2 * G.edgeSet.ncard := by
    have hdeg : adjPairs.card = ∑ v : V, G.degree v := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [← Finset.card_filter, ← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1
      ext v
      simp [SimpleGraph.mem_neighborFinset]
    have hcard_eq : G.edgeFinset.card = G.edgeSet.ncard := by
      rw [SimpleGraph.edgeFinset, ← Set.ncard_coe_finset, Set.coe_toFinset]
    rw [hdeg, SimpleGraph.sum_degrees_eq_twice_card_edges, hcard_eq]
  have hpart : adjPairs.card = samePairs.card + diffPairs.card := by
    have := Finset.card_filter_add_card_filter_not (s := adjPairs)
      (p := fun p : V × V ↦ f p.1 = f p.2)
    simpa only [samePairs, diffPairs] using this.symm
  have hsame_le : samePairs.card ≤ Fintype.card V * G.cliqueNum := by
    have hsub : samePairs ⊆ Finset.univ.biUnion (fun i : Fin k ↦ S i ×ˢ S i) := by
      intro p hp
      simp only [samePairs, adjPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_biUnion.mpr ⟨f p.1, Finset.mem_univ _, Finset.mem_product.mpr ?_⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp.2.symm
    calc samePairs.card
        ≤ (Finset.univ.biUnion fun i : Fin k ↦ S i ×ˢ S i).card := Finset.card_le_card hsub
      _ ≤ ∑ i : Fin k, (S i ×ˢ S i).card := Finset.card_biUnion_le
      _ = ∑ i : Fin k, (S i).card * (S i).card := by simp_rw [Finset.card_product]
      _ ≤ ∑ i : Fin k, (S i).card * G.cliqueNum :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hS_card i)
      _ = Fintype.card V * G.cliqueNum := by rw [← Finset.sum_mul, hsum_S]
  set crossPairs := Finset.univ.filter fun q : Fin k × Fin k ↦
    q.1 ≠ q.2 ∧ ∃ u v : V, f u = q.2 ∧ f v = q.1 ∧ G.Adj u v
  have hdiff_le : diffPairs.card ≤ crossPairs.card * G.cliqueNum ^ 2 := by
    have hsub : diffPairs ⊆ crossPairs.biUnion (fun q : Fin k × Fin k ↦ S q.2 ×ˢ S q.1) := by
      intro p hp
      simp only [diffPairs, adjPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine Finset.mem_biUnion.mpr ⟨(f p.2, f p.1), ?_, Finset.mem_product.mpr ?_⟩
      · simp only [crossPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Ne.symm hp.2, p.1, p.2, rfl, rfl, hp.1⟩
      · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    calc diffPairs.card
        ≤ (crossPairs.biUnion fun q : Fin k × Fin k ↦ S q.2 ×ˢ S q.1).card :=
          Finset.card_le_card hsub
      _ ≤ ∑ q ∈ crossPairs, (S q.2 ×ˢ S q.1).card := Finset.card_biUnion_le
      _ = ∑ q ∈ crossPairs, (S q.2).card * (S q.1).card := by simp_rw [Finset.card_product]
      _ ≤ ∑ _q ∈ crossPairs, G.cliqueNum * G.cliqueNum :=
          Finset.sum_le_sum fun q _ ↦ Nat.mul_le_mul (hS_card q.2) (hS_card q.1)
      _ = crossPairs.card * G.cliqueNum ^ 2 := by
          rw [Finset.sum_const, smul_eq_mul, sq]
  have hge := colorSolve_queries_ge_crossPairs f oracle
  have hmul : crossPairs.card * G.cliqueNum ^ 2 ≤
      (colorSolve G f).countQueries oracle * G.cliqueNum ^ 2 :=
    Nat.mul_le_mul_right _ hge
  omega

/-- **Formalization Note Counterexample C (`main.tex:432`)**: On `G(Fin n, 1/2)` — which lies
strictly in the dense regime `1/2 ≥ log n / √n` for all sufficiently large `n` — for every constant
`C > 0`, the probability that EVERY execution of `ColorSolve` (for ANY proper coloring `f` of
`Gᶜ` and ANY oracle `oracle`) makes strictly more than `C * n^(3/2) * log n` probes tends to `1`
as `n → ∞`. This confirms that Section 5 line 432 intended `CliqueSolve` (matching Section 2
`main.tex:87` and Section 5 `main.tex:431`). -/
theorem colorSolve_binomialRandom_half_lower_bound (C : ℝ) :
    let pHalf : I := ⟨1 / 2, by norm_num⟩
    (∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ (pHalf : ℝ)) ∧
    Tendsto (fun n : ℕ ↦
      (SimpleGraph.binomialRandom (Fin n) pHalf).real
        {G : SimpleGraph (Fin n) |
          ∀ (k : ℕ) (f : Gᶜ.Coloring (Fin k))
            (oracle : {ι : Type} → LEQuery (Fin n) ι → ι),
            C * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) <
              ((colorSolve G f).countQueries oracle : ℝ)})
      atTop (𝓝 1) := by
  intro pHalf
  have hthresh : ∀ᶠ n : ℕ in atTop,
      Real.log (n : ℝ) / Real.sqrt (n : ℝ) ≤ (pHalf : ℝ) := by
    have ht : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / Real.sqrt (n : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ 4 / (n : ℝ) ^ (1 / 4 : ℝ)) ?_ ?_
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
        rw [Real.norm_of_nonneg (div_nonneg hlog_nn (Real.sqrt_nonneg _))]
        have hlog_le : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) :=
          Real.log_le_rpow_div (le_of_lt hn_pos) (by norm_num)
        have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
          norm_num
        rw [hsqrt, div_le_div_iff₀ (by positivity) (by positivity)]
        have h4 : (n : ℝ) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) = 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by ring
        nlinarith
      · have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) atTop atTop :=
          tendsto_rpow_atTop (by norm_num)
        have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (h1.comp tendsto_natCast_atTop_atTop)
        simpa only [div_eq_mul_inv, mul_zero] using h2.const_mul (4 : ℝ)
    have hlt : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) / Real.sqrt (n : ℝ) < (1 / 2 : ℝ) :=
      ht.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hlt] with n hn
    exact le_of_lt hn
  refine ⟨hthresh, ?_⟩
  -- Asymptotic dominance: `n(n - 1) / 4 > 8 n log n + 64 C n^(3/2) (log n)^3` eventually.
  have hdom : ∀ᶠ n : ℕ in atTop,
      8 * (n : ℝ) * Real.log (n : ℝ) +
        64 * (max C 1) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ^ 3 <
        (n : ℝ) * ((n : ℝ) - 1) / 4 := by
    have hratio : Tendsto
        (fun n : ℕ ↦
          (8 * (n : ℝ) * Real.log (n : ℝ) +
            64 * (max C 1) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ^ 3) / (n : ℝ) ^ 2)
        atTop (𝓝 0) := by
      have hterm1 : Tendsto (fun n : ℕ ↦ 8 * (Real.log (n : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
          have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
          simpa only [id_eq] using this
        have h1 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
          h0.comp tendsto_natCast_atTop_atTop
        simpa only [mul_zero] using h1.const_mul (8 : ℝ)
      have hterm2 : Tendsto
          (fun n : ℕ ↦ 64 * (max C 1) * (Real.log (n : ℝ) ^ 3 / Real.sqrt (n : ℝ)))
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ 3 / Real.sqrt (n : ℝ))
            atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun n : ℕ ↦ 1728 / (n : ℝ) ^ (1 / 4 : ℝ)) ?_ ?_
          · filter_upwards [eventually_ge_atTop 2] with n hn
            have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
            have hlog_nn : 0 ≤ Real.log (n : ℝ) :=
              Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
            rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hlog_nn 3) (Real.sqrt_nonneg _))]
            have hlog_le : Real.log (n : ℝ) ≤ 12 * (n : ℝ) ^ (1 / 12 : ℝ) := by
              have h1 := Real.log_le_rpow_div (le_of_lt hn_pos) (ε := 1 / 12) (by norm_num)
              linarith
            have hcub : Real.log (n : ℝ) ^ 3 ≤ 1728 * (n : ℝ) ^ (1 / 4 : ℝ) := by
              have h1 := pow_le_pow_left₀ hlog_nn hlog_le 3
              have hp3 : ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 = (n : ℝ) ^ (1 / 4 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hn_pos)]
                norm_num
              calc Real.log (n : ℝ) ^ 3
                  ≤ (12 * (n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := h1
                _ = 12 ^ 3 * ((n : ℝ) ^ (1 / 12 : ℝ)) ^ 3 := mul_pow ..
                _ = 1728 * (n : ℝ) ^ (1 / 4 : ℝ) := by rw [hp3]; norm_num
            have hsqrt : Real.sqrt (n : ℝ) = (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_add hn_pos]
              norm_num
            have hq_pos : 0 < (n : ℝ) ^ (1 / 4 : ℝ) := by positivity
            rw [hsqrt, div_le_div_iff₀ (by positivity) hq_pos]
            nlinarith
          · have h1 : Tendsto (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) atTop atTop :=
              tendsto_rpow_atTop (by norm_num)
            have h2 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ (1 / 4 : ℝ))⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp (h1.comp tendsto_natCast_atTop_atTop)
            simpa only [div_eq_mul_inv, mul_zero] using h2.const_mul (1728 : ℝ)
        simpa only [mul_zero] using h0.const_mul (64 * max C 1)
      have hsum : Tendsto
          (fun n : ℕ ↦
            8 * (Real.log (n : ℝ) / (n : ℝ)) +
              64 * (max C 1) * (Real.log (n : ℝ) ^ 3 / Real.sqrt (n : ℝ)))
          atTop (𝓝 0) := by
        simpa only [add_zero] using hterm1.add hterm2
      refine hsum.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hrpow : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt (n : ℝ) := by
        have hsplit : (3 / 2 : ℝ) = 1 + 1 / 2 := by norm_num
        rw [hsplit, Real.rpow_add hn_pos, Real.rpow_one, Real.sqrt_eq_rpow]
      rw [hrpow]
      have hne_s : Real.sqrt (n : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hn_pos)
      have hne_n : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      field_simp [hne_s, hne_n]
      linear_combination Real.log (n : ℝ) ^ 3 * 64 * max C 1 * hsq.symm
    have hlt_eighth : ∀ᶠ n : ℕ in atTop,
        (8 * (n : ℝ) * Real.log (n : ℝ) +
          64 * (max C 1) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ^ 3) / (n : ℝ) ^ 2 <
          (1 / 8 : ℝ) :=
      hratio.eventually (gt_mem_nhds (by norm_num))
    filter_upwards [hlt_eighth, eventually_ge_atTop 4] with n hlt hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hmul := (div_lt_iff₀ (sq_pos_of_pos hn_pos)).mp hlt
    have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    nlinarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun n : ℕ ↦ 1 - 5 / (n : ℝ)) (h := fun _ ↦ (1 : ℝ))
    (tendsto_one_sub_const_div_nat 5) tendsto_const_nhds ?_ ?_
  · filter_upwards [hdom, eventually_ge_atTop 3] with n hdom_n hn3
    set bad1 := {G : SimpleGraph (Fin n) | Nat.floor (6 * Real.log (n : ℝ)) + 2 ≤ G.cliqueNum}
    set bad2 := {G : SimpleGraph (Fin n) | (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) * ((n : ℝ) - 1) / 8}
    set good := {G : SimpleGraph (Fin n) |
      ∀ (k : ℕ) (f : Gᶜ.Coloring (Fin k)) (oracle : {ι : Type} → LEQuery (Fin n) ι → ι),
        C * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) <
          ((colorSolve G f).countQueries oracle : ℝ)}
    have hlogn : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) := half_le_log_of_two_le (by omega)
    have hcomp : (bad1 ∪ bad2)ᶜ ⊆ good := by
      intro G hG k f oracle
      rw [Set.mem_compl_iff, Set.mem_union, not_or] at hG
      rcases hG with ⟨hG1, hG2⟩
      simp only [bad1, bad2, Set.mem_ofPred_eq, not_le] at hG1 hG2
      have hcl_le : (G.cliqueNum : ℝ) ≤ 8 * Real.log (n : ℝ) := by
        have hnat : G.cliqueNum ≤ Nat.floor (6 * Real.log (n : ℝ)) + 1 := by omega
        have hcast : (G.cliqueNum : ℝ) ≤ (Nat.floor (6 * Real.log (n : ℝ)) : ℝ) + 1 := by
          exact_mod_cast hnat
        have hfl : (Nat.floor (6 * Real.log (n : ℝ)) : ℝ) ≤ 6 * Real.log (n : ℝ) :=
          Nat.floor_le (by linarith)
        linarith
      have hlb_nat := colorSolve_queries_lower_bound_of_edgeCount f oracle
      have hlb : 2 * (G.edgeSet.ncard : ℝ) ≤
          (n : ℝ) * (G.cliqueNum : ℝ) +
            ((colorSolve G f).countQueries oracle : ℝ) * (G.cliqueNum : ℝ) ^ 2 := by
        have hcast : (2 * G.edgeSet.ncard : ℝ) ≤
            ((Fintype.card (Fin n) * G.cliqueNum +
              (colorSolve G f).countQueries oracle * G.cliqueNum ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast hlb_nat
        simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          using hcast
      have hcl_sq : (G.cliqueNum : ℝ) ^ 2 ≤ 64 * Real.log (n : ℝ) ^ 2 := by
        have hnn : (0 : ℝ) ≤ (G.cliqueNum : ℝ) := Nat.cast_nonneg _
        nlinarith
      have hq_nn : (0 : ℝ) ≤ ((colorSolve G f).countQueries oracle : ℝ) := Nat.cast_nonneg _
      have hcl_n : (n : ℝ) * (G.cliqueNum : ℝ) ≤ 8 * (n : ℝ) * Real.log (n : ℝ) := by
        have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
        nlinarith
      have h64 : ((colorSolve G f).countQueries oracle : ℝ) * (G.cliqueNum : ℝ) ^ 2 ≤
          ((colorSolve G f).countQueries oracle : ℝ) * (64 * Real.log (n : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcl_sq hq_nn
      have hC_le : C ≤ max C 1 := le_max_left C 1
      have hrhs_gt : 64 * (max C 1) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ^ 3 <
          ((colorSolve G f).countQueries oracle : ℝ) * (64 * Real.log (n : ℝ) ^ 2) := by
        linarith
      have hfac_pos : 0 < 64 * Real.log (n : ℝ) ^ 2 := by positivity
      have hstrict : (max C 1) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) <
          ((colorSolve G f).countQueries oracle : ℝ) := by
        nlinarith
      have hC_step : C * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) ≤
          (max C 1) * (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) := by
        have hnn : 0 ≤ (n : ℝ) ^ (3 / 2 : ℝ) * Real.log (n : ℝ) := by positivity
        nlinarith
      linarith
    have hbad_le : (SimpleGraph.binomialRandom (Fin n) pHalf).real (bad1 ∪ bad2) ≤ 5 / (n : ℝ) := by
      have hu := measureReal_union_le bad1 bad2 (μ := SimpleGraph.binomialRandom (Fin n) pHalf)
      have h1 : (SimpleGraph.binomialRandom (Fin n) pHalf).real bad1 ≤ 1 / (n : ℝ) :=
        binomialRandom_half_cliqueNum_tail hn3
      have h2 : (SimpleGraph.binomialRandom (Fin n) pHalf).real bad2 ≤ 4 / (n : ℝ) :=
        binomialRandom_half_edgeCount_lower_tail hn3
      have h5 : 1 / (n : ℝ) + 4 / (n : ℝ) = 5 / (n : ℝ) := by ring
      linarith
    have hcompl : (SimpleGraph.binomialRandom (Fin n) pHalf).real (bad1 ∪ bad2)ᶜ =
        1 - (SimpleGraph.binomialRandom (Fin n) pHalf).real (bad1 ∪ bad2) := by
      rw [probReal_compl_eq_one_sub (measurableSet_simpleGraph_of_finite _)]
    calc 1 - 5 / (n : ℝ)
        ≤ 1 - (SimpleGraph.binomialRandom (Fin n) pHalf).real (bad1 ∪ bad2) := by linarith
      _ = (SimpleGraph.binomialRandom (Fin n) pHalf).real (bad1 ∪ bad2)ᶜ := hcompl.symm
      _ ≤ (SimpleGraph.binomialRandom (Fin n) pHalf).real good := measureReal_mono hcomp
  · exact Eventually.of_forall fun n ↦ measureReal_le_one_of_prob _ _

end BinomialRandomGraph

end Papers.arxiv_2509_02616
