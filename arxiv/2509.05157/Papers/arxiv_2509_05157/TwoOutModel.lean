module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.ForestDecomp
public import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Quotient

/-!
# Random 2-Out Contraction Model and Cut Survival (`theorem:2outcontraction`, Part 1)

This module defines the finite product probability space for random 2-out contractions of a simple
graph `G` on `Fin n` (Section 2 of `main.tex`, lines 239–246,
citing Ghaffari–Nowicki–Thorup SODA 2020 Theorem 2.3) and proves the constant-probability survival
bound for any fixed non-trivial minimum cut unconditionally under standard Lean axioms.

## Main definitions

* `TwoOutFiber`, `TwoOutChoice`, `twoOutPMF`: uniform product distribution where every vertex
  independently samples two incident neighbors (with replacement).
* `twoOutEdges`, `twoOutCompCount`: sampled edge set `E'` and number of connected components in the
  contracted graph `G / E'`.
* `TwoOutPreservesCut`: event that no sampled edge crosses a vertex cut `S`.

## Main results

* `card_twoOutEdges_le`: every 2-out sample has at most `2 * n` edges.
* `twoOut_preserves_cut_prob_ge`: every fixed non-trivial minimum cut survives a random 2-out
  contraction with probability at least `1 / 256`.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.WeightedCut Cslib.Probability

private theorem adjWeight_eq_ite {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    adjWeight G u v = if G.Adj u v then 1 else 0 := by
  by_cases h : G.Adj u v
  · simp [adjWeight_of_adj h, h]
  · simp [adjWeight_of_not_adj h, h]

private theorem card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬p x).card = s.card := by
  classical
  have hdisj : Disjoint (s.filter p) (s.filter fun x => ¬p x) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  rw [← Finset.card_union_of_disjoint hdisj, Finset.filter_union_filter_not_eq]

/-- Fiber of incident neighbors of slot `s = (v, b)` in a simple graph `G` on `Fin n`. -/
abbrev TwoOutFiber {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n × Bool) : Type :=
  {w : Fin n // G.Adj s.1 w}

/-- A realization of a random 2-out contraction on `G`: each vertex `v` independently selects two
incident neighbors `(ω (v, false), ω (v, true))` (with repetition allowed, Section 2, line 241). -/
abbrev TwoOutChoice {n : ℕ} (G : SimpleGraph (Fin n)) : Type :=
  ∀ s : Fin n × Bool, TwoOutFiber G s

/-- Positive minimum degree implies every slot's neighbor fiber is nonempty. -/
theorem nonempty_twoOutFiber {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v) (s : Fin n × Bool) :
    Nonempty (TwoOutFiber G s) := by
  have hpos : 0 < (G.neighborFinset s.1).card := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by omega) (hmin s.1)
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  exact ⟨⟨w, (SimpleGraph.mem_neighborFinset G s.1 w).mp hw⟩⟩

/-- Uniform `PMF` over all 2-out edge choices (independent uniform choice of two incident edges
per vertex, with replacement). -/
noncomputable def twoOutPMF {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v) : PMF (TwoOutChoice G) :=
  let _ : ∀ s, Nonempty (TwoOutFiber G s) := nonempty_twoOutFiber hδ hmin
  PMF.uniformOfFintype (TwoOutChoice G)

/-- Edge set `E'` sampled by a 2-out realization `ω`. -/
def twoOutEdges {n : ℕ} (G : SimpleGraph (Fin n)) (ω : TwoOutChoice G) : Finset (Sym2 (Fin n)) :=
  Finset.univ.image fun s : Fin n × Bool => s(s.1, (ω s).1)

/-- Semantic membership characterization for `twoOutEdges`. -/
theorem mem_twoOutEdges_iff {n : ℕ} (G : SimpleGraph (Fin n)) (ω : TwoOutChoice G)
    (e : Sym2 (Fin n)) :
    e ∈ twoOutEdges G ω ↔ ∃ s : Fin n × Bool, s(s.1, (ω s).1) = e := by
  unfold twoOutEdges
  simp

/-- Every sampled 2-out edge is an edge of `G`. -/
theorem twoOutEdges_subset {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (ω : TwoOutChoice G) : twoOutEdges G ω ⊆ G.edgeFinset := by
  intro e he
  obtain ⟨s, rfl⟩ := (mem_twoOutEdges_iff G ω e).mp he
  exact SimpleGraph.mem_edgeFinset.mpr (ω s).2

/-- A random 2-out sample contains at most `2 * n` edges (`|E'| ≤ 2 |V(G)|`, Section 2). -/
theorem card_twoOutEdges_le {n : ℕ} (G : SimpleGraph (Fin n)) (ω : TwoOutChoice G) :
    (twoOutEdges G ω).card ≤ 2 * n := by
  unfold twoOutEdges
  calc (Finset.univ.image fun s : Fin n × Bool => s(s.1, (ω s).1)).card
      ≤ (Finset.univ : Finset (Fin n × Bool)).card := Finset.card_image_le
    _ = 2 * n := by simp [mul_comm]

/-- Number of vertices (connected components of `(V, E')`) in the 2-out contraction induced by
`ω`. -/
noncomputable def twoOutCompCount {n : ℕ} (G : SimpleGraph (Fin n)) (ω : TwoOutChoice G) : ℕ :=
  let _ : Fintype (Quotient (joinsSetoid id (twoOutEdges G ω : Set (Sym2 (Fin n))))) :=
    Fintype.ofFinite _
  Fintype.card (Quotient (joinsSetoid id (twoOutEdges G ω : Set (Sym2 (Fin n)))))

/-- Semantic unfolding of `twoOutCompCount` as the cardinality of the contracted vertex quotient. -/
theorem twoOutCompCount_eq_card {n : ℕ} (G : SimpleGraph (Fin n)) (ω : TwoOutChoice G)
    [inst : Fintype (Quotient (joinsSetoid id (twoOutEdges G ω : Set (Sym2 (Fin n)))))] :
    twoOutCompCount G ω =
      Fintype.card (Quotient (joinsSetoid id (twoOutEdges G ω : Set (Sym2 (Fin n))))) := by
  unfold twoOutCompCount
  exact @Fintype.card_congr _ _ (Fintype.ofFinite _) inst (Equiv.refl _)

/-- `twoOutCompCount G ω ≤ n` trivially for every 2-out realization. -/
theorem twoOutCompCount_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (ω : TwoOutChoice G) :
    twoOutCompCount G ω ≤ n := by
  have : Fintype (Quotient (joinsSetoid id (twoOutEdges G ω : Set (Sym2 (Fin n))))) :=
    Fintype.ofFinite _
  rw [twoOutCompCount_eq_card]
  calc Fintype.card (Quotient (joinsSetoid id (twoOutEdges G ω : Set (Sym2 (Fin n)))))
      ≤ Fintype.card (Fin n) :=
        Fintype.card_le_of_surjective _ (contractMap_surjective id _)
    _ = n := Fintype.card_fin n

/-- A 2-out realization `ω` preserves a cut `S` if no sampled edge crosses `S`. -/
def TwoOutPreservesCut {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (ω : TwoOutChoice G) : Prop :=
  ∀ s : Fin n × Bool, s.1 ∈ S ↔ (ω s).1 ∈ S

/-- Semantic unfolding of `TwoOutPreservesCut`. -/
theorem twoOutPreservesCut_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (ω : TwoOutChoice G) :
    TwoOutPreservesCut G S ω ↔ ∀ s : Fin n × Bool, s.1 ∈ S ↔ (ω s).1 ∈ S := by
  unfold TwoOutPreservesCut; rfl

/-- If `TwoOutPreservesCut G S ω`, then no edge of `twoOutEdges G ω` crosses `S`. -/
theorem TwoOutPreservesCut.no_crossing {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    {ω : TwoOutChoice G} (h : TwoOutPreservesCut G S ω) {e : Sym2 (Fin n)}
    (he : e ∈ twoOutEdges G ω) {u v : Fin n} (huv : e = s(u, v)) :
    u ∈ S ↔ v ∈ S := by
  obtain ⟨s, rfl⟩ := (mem_twoOutEdges_iff G ω e).mp he
  rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h s
  · exact (h s).symm

/-- `twoOutPMF` coincides with `PMF.uniformOfFintype (TwoOutChoice G)`. -/
theorem twoOutPMF_toOuterMeasure {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v)
    (E : Set (TwoOutChoice G)) [DecidablePred (· ∈ E)] :
    (twoOutPMF G hδ hmin).toOuterMeasure E =
      ((Finset.univ.filter (· ∈ E)).card : ℝ≥0∞) /
        (Fintype.card (TwoOutChoice G) : ℝ≥0∞) := by
  unfold twoOutPMF
  have : ∀ s, Nonempty (TwoOutFiber G s) := nonempty_twoOutFiber hδ hmin
  rw [PMF.toOuterMeasure_uniformOfFintype, div_eq_mul_inv]

/-- Elementary convexity bound: `4 ^ (-x) ≤ 1 - x` for all `x ∈ [0, 1/2]`. -/
private theorem four_rpow_neg_le_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    (4 : ℝ) ^ (-x) ≤ 1 - x := by
  have hconv := convexOn_exp
  have ha : 0 ≤ 1 - 2 * x := by linarith
  have hb : 0 ≤ 2 * x := by linarith
  have hab : (1 - 2 * x) + 2 * x = 1 := by ring
  have hineq := hconv.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-Real.log 2)) ha hb hab
  have harg : (1 - 2 * x) • (0 : ℝ) + (2 * x) • (-Real.log 2) = -x * Real.log 4 := by
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      have : (4 : ℝ) = 2 ^ (2 : ℕ) := by norm_num
      rw [this, Real.log_pow]; ring
    simp only [smul_eq_mul, mul_zero, zero_add, hlog4]; ring
  rw [harg, Real.exp_zero, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hineq
  have hrpow : (4 : ℝ) ^ (-x) = Real.exp (-x * Real.log 4) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), mul_comm]
  rw [hrpow]
  simp only [smul_eq_mul] at hineq
  linarith

/-- For a non-trivial minimum cut `S` of a simple graph `G`, every vertex `v` sends at most half of
its incident edges across `S`. -/
private theorem degCut_le_half_deg {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {S : Finset (Fin n)} (hS : IsNonTrivialMinCut (adjWeight G) S) (v : Fin n) :
    2 * (G.neighborFinset v |>.filter fun w => ¬(v ∈ S ↔ w ∈ S)).card ≤ G.degree v := by
  have hW : IsMultigraph (adjWeight G) := isMultigraph_adjWeight G
  let dCross := (G.neighborFinset v |>.filter fun w => ¬(v ∈ S ↔ w ∈ S)).card
  let dSame := (G.neighborFinset v |>.filter fun w => v ∈ S ↔ w ∈ S).card
  have hsum_deg : dCross + dSame = G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, add_comm]
    exact card_filter_add_card_filter_not (G.neighborFinset v) (fun w => v ∈ S ↔ w ∈ S)
  suffices hgen : ∀ T : Finset (Fin n), IsNonTrivialMinCut (adjWeight G) T → v ∈ T →
      (G.neighborFinset v |>.filter fun w => w ∉ T).card ≤
        (G.neighborFinset v |>.filter fun w => w ∈ T).card by
    by_cases hv : v ∈ S
    · have h1 := hgen S hS hv
      have hcross : dCross = (G.neighborFinset v |>.filter fun w => w ∉ S).card := by
        dsimp only [dCross]; congr 1; ext w; simp [hv]
      have hsame : dSame = (G.neighborFinset v |>.filter fun w => w ∈ S).card := by
        dsimp only [dSame]; congr 1; ext w; simp [hv]
      omega
    · have hv' : v ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hv⟩
      have hS' : IsNonTrivialMinCut (adjWeight G) (Finset.univ \ S) := by
        rw [isNonTrivialMinCut_iff] at hS ⊢
        exact ⟨hS.1.compl, by rw [cutWeight_compl hW, hS.2]⟩
      have h1 := hgen (Finset.univ \ S) hS' hv'
      have hcross : dCross = (G.neighborFinset v |>.filter fun w => w ∉ Finset.univ \ S).card := by
        dsimp only [dCross]; congr 1; ext w; simp [hv]
      have hsame : dSame = (G.neighborFinset v |>.filter fun w => w ∈ Finset.univ \ S).card := by
        dsimp only [dSame]; congr 1; ext w; simp [hv]
      omega
  intro T hT hvT
  obtain ⟨hTnt, hTmin⟩ := isNonTrivialMinCut_iff.mp hT
  obtain ⟨hT2, _⟩ := isNonTrivialVertexCut_iff.mp hTnt
  let T' := T.erase v
  have hT'prop : IsNonTrivialCut T' := by
    refine ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hvT]; omega), fun huniv => ?_⟩
    have hvmem : v ∈ T' := by rw [huniv]; exact Finset.mem_univ v
    exact Finset.notMem_erase v T hvmem
  have hmin_le : cutWeight (adjWeight G) T ≤ cutWeight (adjWeight G) T' := by
    rw [hTmin]
    exact minCut_le_cutWeight (adjWeight G) hT'prop
  have hrel :
      cutWeight (adjWeight G) T + (G.neighborFinset v |>.filter fun w => w ∈ T).card =
        cutWeight (adjWeight G) T' + (G.neighborFinset v |>.filter fun w => w ∉ T).card := by
    have hsplitT : cutWeight (adjWeight G) T =
        (∑ u ∈ T', ∑ w ∈ Finset.univ \ T, adjWeight G u w) +
          ∑ w ∈ Finset.univ \ T, adjWeight G v w := by
      rw [cutWeight, ← Finset.add_sum_erase _ _ hvT, add_comm]
    have hT'compl : Finset.univ \ T' = Insert.insert v (Finset.univ \ T) := by
      ext w
      simp only [T', Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
        Finset.mem_insert, not_and]
      by_cases hwv : w = v
      · subst hwv; simp [hvT]
      · simp [hwv]
    have hsplitT' : cutWeight (adjWeight G) T' =
        (∑ u ∈ T', ∑ w ∈ Finset.univ \ T, adjWeight G u w) +
          ∑ u ∈ T', adjWeight G u v := by
      rw [cutWeight, hT'compl]
      have hvnot : v ∉ Finset.univ \ T := by simp [hvT]
      simp_rw [Finset.sum_insert hvnot, Finset.sum_add_distrib, add_comm]
    have hdeg_out : ∑ w ∈ Finset.univ \ T, adjWeight G v w =
        (G.neighborFinset v |>.filter fun w => w ∉ T).card := by
      have h : ∀ w ∈ Finset.univ \ T, adjWeight G v w = if G.Adj v w then 1 else 0 :=
        fun w _ => adjWeight_eq_ite G v w
      rw [Finset.sum_congr rfl h, Finset.sum_boole, Nat.cast_id]
      congr 1; ext w
      simp [SimpleGraph.mem_neighborFinset, and_comm]
    have hdeg_in : ∑ u ∈ T', adjWeight G u v =
        (G.neighborFinset v |>.filter fun w => w ∈ T).card := by
      have h : ∀ u ∈ T', adjWeight G u v = if G.Adj v u then 1 else 0 := by
        intro u _; simp [adjWeight_eq_ite, SimpleGraph.adj_comm]
      rw [Finset.sum_congr rfl h, Finset.sum_boole, Nat.cast_id]
      congr 1; ext u
      simp only [Finset.mem_filter, Finset.mem_erase, SimpleGraph.mem_neighborFinset, T']
      constructor
      · rintro ⟨⟨_, huT⟩, hadj⟩; exact ⟨hadj, huT⟩
      · rintro ⟨hadj, huT⟩; exact ⟨⟨(G.ne_of_adj hadj).symm, huT⟩, hadj⟩
    omega
  omega

/-- **Theorem `theorem:2outcontraction` (Cut Survival, Ghaffari–Nowicki–Thorup SODA 2020 Thm 2.3)**:
A random 2-out contraction of a simple graph `G` with positive minimum degree `δ` preserves any
fixed non-trivial minimum cut `S` with probability at least `1 / 256`. -/
theorem twoOut_preserves_cut_prob_ge {n : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]
    {δ : ℕ} (hδ : 1 ≤ δ) (hmin : ∀ v : Fin n, δ ≤ G.degree v)
    {S : Finset (Fin n)} (hS : IsNonTrivialMinCut (adjWeight G) S) :
    (1 : ℝ≥0∞) / 256 ≤
      (twoOutPMF G hδ hmin).toOuterMeasure {ω | TwoOutPreservesCut G S ω} := by
  classical
  have : ∀ s, Nonempty (TwoOutFiber G s) := nonempty_twoOutFiber hδ hmin
  have hW : IsMultigraph (adjWeight G) := isMultigraph_adjWeight G
  have hn2 : 2 ≤ n := by
    have h := (isNonTrivialVertexCut_iff.mp (isNonTrivialMinCut_iff.mp hS).1).1
    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
    omega
  let dCross (v : Fin n) : ℕ :=
    (G.neighborFinset v |>.filter fun w => ¬(v ∈ S ↔ w ∈ S)).card
  let goodFib (s : Fin n × Bool) : Finset (TwoOutFiber G s) :=
    Finset.univ.filter fun w => s.1 ∈ S ↔ w.1 ∈ S
  have hgood_card : ∀ s : Fin n × Bool, (goodFib s).card = G.degree s.1 - dCross s.1 := by
    intro s
    have hcard_all : Fintype.card (TwoOutFiber G s) = G.degree s.1 := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Fintype.card_of_subtype (G.neighborFinset s.1) fun w =>
        SimpleGraph.mem_neighborFinset G s.1 w
    have hcross_eq :
        (Finset.univ.filter fun w : TwoOutFiber G s => ¬(s.1 ∈ S ↔ w.1 ∈ S)).card =
          dCross s.1 := by
      refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        exact Finset.mem_filter.mpr ⟨(SimpleGraph.mem_neighborFinset G s.1 w.1).mpr w.2, hw⟩
      · intro _ _ _ _ heq; exact Subtype.ext heq
      · intro w hw
        obtain ⟨hwN, hwc⟩ := Finset.mem_filter.mp hw
        exact ⟨⟨w, (SimpleGraph.mem_neighborFinset G s.1 w).mp hwN⟩, by simp [hwc], rfl⟩
    have hadd := card_filter_add_card_filter_not
      (Finset.univ : Finset (TwoOutFiber G s)) (fun w => s.1 ∈ S ↔ w.1 ∈ S)
    rw [Finset.card_univ, hcard_all, hcross_eq] at hadd
    dsimp only [goodFib]
    omega
  have htot_card : Fintype.card (TwoOutChoice G) = ∏ s : Fin n × Bool, G.degree s.1 := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Fintype.card_of_subtype (G.neighborFinset s.1) fun w =>
      SimpleGraph.mem_neighborFinset G s.1 w
  have hsurv_card :
      (Finset.univ.filter fun ω : TwoOutChoice G => TwoOutPreservesCut G S ω).card =
        ∏ s : Fin n × Bool, (G.degree s.1 - dCross s.1) := by
    have hfilt :
        (Finset.univ.filter fun ω : TwoOutChoice G => TwoOutPreservesCut G S ω) =
          Fintype.piFinset goodFib := by
      ext ω
      simp [Fintype.mem_piFinset, goodFib, TwoOutPreservesCut]
    rw [hfilt, Fintype.card_piFinset]
    exact Finset.prod_congr rfl fun s _ => hgood_card s
  have hreal : (1 : ℝ) / 256 ≤
      (((∏ s : Fin n × Bool, (G.degree s.1 - dCross s.1)) : ℕ) : ℝ) /
        (((∏ s : Fin n × Bool, G.degree s.1) : ℕ) : ℝ) := by
    have hdeg_pos : ∀ s : Fin n × Bool, (0 : ℝ) < (G.degree s.1 : ℝ) := fun s =>
      Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hmin s.1))
    have hratio :
        (((∏ s : Fin n × Bool, (G.degree s.1 - dCross s.1)) : ℕ) : ℝ) /
          (((∏ s : Fin n × Bool, G.degree s.1) : ℕ) : ℝ) =
          ∏ s : Fin n × Bool, (1 - (dCross s.1 : ℝ) / (G.degree s.1 : ℝ)) := by
      rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun s _ => ?_
      have hle : dCross s.1 ≤ G.degree s.1 := by
        have := degCut_le_half_deg hS s.1; dsimp only [dCross]; omega
      rw [Nat.cast_sub hle, sub_div, div_self (hdeg_pos s).ne']
    rw [hratio]
    have hterm : ∀ s : Fin n × Bool,
        (4 : ℝ) ^ (-((dCross s.1 : ℝ) / (G.degree s.1 : ℝ))) ≤
          1 - (dCross s.1 : ℝ) / (G.degree s.1 : ℝ) := by
      intro s
      have hhalf := degCut_le_half_deg hS s.1
      have hx0 : 0 ≤ (dCross s.1 : ℝ) / (G.degree s.1 : ℝ) := by positivity
      have hx1 : (dCross s.1 : ℝ) / (G.degree s.1 : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (hdeg_pos s) (by norm_num : (0 : ℝ) < 2)]
        have : (2 * dCross s.1 : ℝ) ≤ (G.degree s.1 : ℝ) := by exact_mod_cast hhalf
        linarith
      exact four_rpow_neg_le_one_sub hx0 hx1
    have hprod_ge :
        ∏ s : Fin n × Bool, (4 : ℝ) ^ (-((dCross s.1 : ℝ) / (G.degree s.1 : ℝ))) ≤
          ∏ s : Fin n × Bool, (1 - (dCross s.1 : ℝ) / (G.degree s.1 : ℝ)) := by
      gcongr with s _
      exact hterm s
    have hsum_cross : ∑ v : Fin n, dCross v = 2 * cutWeight (adjWeight G) S := by
      have hsplit : ∑ v : Fin n, dCross v =
          (∑ v ∈ S, dCross v) + ∑ v ∈ Finset.univ \ S, dCross v := by
        have hcomp : Sᶜ = Finset.univ \ S := by ext v; simp
        rw [← hcomp]
        exact (Finset.sum_add_sum_compl S dCross).symm
      have hleft : ∑ v ∈ S, dCross v = cutWeight (adjWeight G) S := by
        rw [cutWeight]
        refine Finset.sum_congr rfl fun v hv => ?_
        have h : dCross v = (Finset.univ \ S |>.filter fun w => G.Adj v w).card := by
          dsimp only [dCross]
          congr 1; ext w
          simp [hv, SimpleGraph.mem_neighborFinset, and_comm]
        rw [h, Finset.card_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [adjWeight_eq_ite]
      have hright : ∑ v ∈ Finset.univ \ S, dCross v = cutWeight (adjWeight G) S := by
        rw [← cutWeight_compl hW, cutWeight]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hv' : v ∉ S := (Finset.mem_sdiff.mp hv).2
        have h : dCross v =
            ((Finset.univ \ (Finset.univ \ S)) |>.filter fun w => G.Adj v w).card := by
          dsimp only [dCross]
          congr 1; ext w
          simp [hv', SimpleGraph.mem_neighborFinset, and_comm]
        rw [h, Finset.card_filter]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [adjWeight_eq_ite]
      omega
    have hne : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
    have hmindeg_pos : (0 : ℝ) < (G.minDegree : ℝ) := by
      have : δ ≤ G.minDegree := hv₀ ▸ hmin v₀
      exact Nat.cast_pos.mpr (by omega)
    have hcut_le_mindeg : cutWeight (adjWeight G) S ≤ G.minDegree := by
      rw [(isNonTrivialMinCut_iff.mp hS).2, hv₀, ← rowDeg_adjWeight G v₀]
      exact minCut_le_rowDeg (by simpa using hn2) hW v₀
    have hsum_le_four :
        ∑ s : Fin n × Bool, (dCross s.1 : ℝ) / (G.degree s.1 : ℝ) ≤ 4 := by
      have hpair :
          ∑ s : Fin n × Bool, (dCross s.1 : ℝ) / (G.degree s.1 : ℝ) =
            2 * ∑ v : Fin n, (dCross v : ℝ) / (G.degree v : ℝ) := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool, ← two_mul, Finset.mul_sum]
      rw [hpair]
      have hbound : ∑ v : Fin n, (dCross v : ℝ) / (G.degree v : ℝ) ≤
          (∑ v : Fin n, (dCross v : ℝ)) / (G.minDegree : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun v _ => ?_
        have hle : (G.minDegree : ℝ) ≤ (G.degree v : ℝ) :=
          Nat.cast_le.mpr (G.minDegree_le_degree v)
        exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hmindeg_pos hle
      have hsum_real : (∑ v : Fin n, (dCross v : ℝ)) =
          2 * ((cutWeight (adjWeight G) S : ℕ) : ℝ) := by
        exact_mod_cast hsum_cross
      have hcut_real : ((cutWeight (adjWeight G) S : ℕ) : ℝ) ≤ (G.minDegree : ℝ) :=
        Nat.cast_le.mpr hcut_le_mindeg
      have hdiv : (2 * ((cutWeight (adjWeight G) S : ℕ) : ℝ)) / (G.minDegree : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hmindeg_pos]; linarith
      rw [hsum_real] at hbound
      linarith
    have hprod_eq :
        ∏ s : Fin n × Bool, (4 : ℝ) ^ (-((dCross s.1 : ℝ) / (G.degree s.1 : ℝ))) =
          (4 : ℝ) ^ (-(∑ s : Fin n × Bool, (dCross s.1 : ℝ) / (G.degree s.1 : ℝ))) := by
      rw [← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 4), Finset.sum_neg_distrib]
    have hfour : (1 : ℝ) / 256 ≤
        (4 : ℝ) ^ (-(∑ s : Fin n × Bool, (dCross s.1 : ℝ) / (G.degree s.1 : ℝ))) := by
      have h256 : (1 : ℝ) / 256 = (4 : ℝ) ^ (-(4 : ℝ)) := by norm_num
      rw [h256]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    exact hfour.trans (hprod_eq ▸ hprod_ge)
  rw [twoOutPMF_toOuterMeasure]
  simp only [Set.mem_ofPred_eq]
  rw [hsurv_card, htot_card]
  have htot_pos : (0 : ℝ) < (((∏ s : Fin n × Bool, G.degree s.1) : ℕ) : ℝ) := by
    rw [Nat.cast_prod]
    exact Finset.prod_pos fun s _ => Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) (hmin s.1))
  have hcross_nat :
      ∏ s : Fin n × Bool, G.degree s.1 ≤
        256 * ∏ s : Fin n × Bool, (G.degree s.1 - dCross s.1) := by
    have hmul : (1 : ℝ) / 256 * (((∏ s : Fin n × Bool, G.degree s.1) : ℕ) : ℝ) ≤
        (((∏ s : Fin n × Bool, (G.degree s.1 - dCross s.1)) : ℕ) : ℝ) :=
      (le_div_iff₀ htot_pos).mp hreal
    have hcast : (((∏ s : Fin n × Bool, G.degree s.1) : ℕ) : ℝ) ≤
        (((256 * ∏ s : Fin n × Bool, (G.degree s.1 - dCross s.1)) : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_ofNat]; linarith
    exact_mod_cast hcast
  have hne0 : ((∏ s : Fin n × Bool, G.degree s.1 : ℕ) : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (show 0 < ∏ s : Fin n × Bool, G.degree s.1 from
      Finset.prod_pos fun s _ => lt_of_lt_of_le (by omega) (hmin s.1)).ne'
  rw [ENNReal.le_div_iff_mul_le (Or.inl hne0) (Or.inl (ENNReal.natCast_ne_top _)),
    one_div, ENNReal.inv_mul_le_iff (by norm_num) (by norm_num)]
  exact_mod_cast hcross_nat

end Papers.arxiv_2509_05157
