module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonggang Jiang, Yaowei Long, Thatchaphol
   Saranurak, Benyu Wang, "Approximating Directed Minimum Cut and Arborescence Packing via
   Directed Expander Hierarchies", arXiv:2512.05300, https://arxiv.org/abs/2512.05300. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Algorithms.Lean.MaxFlow.Basic
public import CslibFrontier.Probability.PMF.Event
public import CslibFrontier.Probability.Product
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Papers.arxiv_2512_05300.ExpanderHierarchy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Approximate Rooted Minimum Cut via Directed Expander Hierarchies (Section 4 & Theorem 1.1)

Formalizes the approximate `s`-rooted minimum cut algorithm and analysis of Section 4 of
`arXiv:2512.05300` (`main.tex:369–441`) and Theorem 1.1 (`thm:cut`), including:

* The candidate-set hierarchy `(C_i, T_i)` (Definition 4.1, initialized at `T_{L+1} = T` so that
  `C_L ∈ [G]` is well-defined even when `G` is not strongly connected).
* Theorem 4.2 (`inCutSize_candidate_le`): `ρ(T_i) ≤ (1 + L / φ) · ρ(T)` whenever every upper
  level `k > i` has `vol_{E_k}(T_k) ≤ vol_{E_k}(C_k) / 2`.
* Contracted `(E^-(C), v)` minimum-cut instances (`componentMinCut`, `contractedNetwork`),
  equated with Ford–Fulkerson max-flow/min-cut via `Network.exists_maxFlow_eq_minCut`, together
  with the exact per-level instance-size identity `∑_{C ∈ [G \ E_{>i}]} (|E[C]| + |E^-(C)|) = |E|`.
* Algorithm 1 (`approxRootedMinCutPMF`) using degree-proportional vertex sampling on each
  component `C` (Claim 4.3 `sampling_hit_prob_ge`), plus a concrete `Fin 5` counterexample
  (`counterexample_internal_edge_sampling`) showing why sampling endpoints of `E_i[C]` fails
  when all weight of `T_i` comes from boundary edges of `E_i`.
* Theorem 1.1 (`approxRootedMinCut_of_hierarchy`, `approxRootedMinCut_weighted`,
  `approxRootedMinCut_unweighted`).

## Main definitions

* `firstIntersectingSCC`, `candidateSet`, `candidateComp`: topological candidate chain `{T_i}`.
* `componentMinCut`, `contractedNetwork`: contracted `(E^-(C), v)` minimum cut and flow network.
* `degSamplePMF`, `approxRootedMinCutPMF`: Algorithm 1 as a discrete `PMF (Finset V)`.

## Main results

* `inCutSize_candidate_le`: Theorem 4.2 (`main.tex:402–405`).
* `sampling_hit_prob_ge`: Claim 4.3 (`main.tex:428–434`).
* `sum_induced_add_inEdges_sccs_eq`: exact per-level contracted instance edge count `= |E(G)|`.
* `approxRootedMinCut_of_hierarchy`, `approxRootedMinCut_weighted`,
  `approxRootedMinCut_unweighted`: Theorem 1.1 (`thm:cut`).
* `counterexample_internal_edge_sampling`: compiling witness for Formalization Note 1.
-/

public section

namespace Papers.arxiv_2512_05300

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF
open scoped ENNReal

/-! ### Candidate Hierarchy `{C_i, T_i}` (Definition 4.1, `main.tex:396–400`) -/

section CandidateChain

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The first SCC in a topological order `ord` that intersects `A` (`∅` if none exists). -/
def firstIntersectingSCC (ord : List (Finset V)) (A : Finset V) : Finset V :=
  (ord.filter fun C ↦ decide (C ∩ A).Nonempty).headD ∅

private theorem exists_mem_filter_nonempty {D : Digraph V} {ord : List (Finset V)}
    (hord : IsTopologicalSCCOrder D ord) {A : Finset V} (hA : A.Nonempty) :
    (ord.filter fun C ↦ decide (C ∩ A).Nonempty) ≠ [] := by
  obtain ⟨v, hv⟩ := hA
  have hmem : sccOf D v ∈ ord := (hord.mem_iff _).mpr (sccOf_mem_sccs D v)
  have hne : (sccOf D v ∩ A).Nonempty := ⟨v, Finset.mem_inter.mpr ⟨self_mem_sccOf D v, hv⟩⟩
  have hf : sccOf D v ∈ ord.filter fun C ↦ decide (C ∩ A).Nonempty :=
    List.mem_filter.mpr ⟨hmem, decide_eq_true hne⟩
  exact List.ne_nil_of_mem hf

/-- `firstIntersectingSCC` returns an SCC of `D` that meets `A`. -/
theorem firstIntersectingSCC_spec {D : Digraph V} {ord : List (Finset V)}
    (hord : IsTopologicalSCCOrder D ord) {A : Finset V} (hA : A.Nonempty) :
    firstIntersectingSCC ord A ∈ sccs D ∧ (firstIntersectingSCC ord A ∩ A).Nonempty := by
  have hne := exists_mem_filter_nonempty hord hA
  have hmem : firstIntersectingSCC ord A ∈ ord.filter fun C ↦ decide (C ∩ A).Nonempty := by
    unfold firstIntersectingSCC
    cases h : ord.filter (fun C ↦ decide (C ∩ A).Nonempty) with
    | nil => exact absurd h hne
    | cons c cs => simp
  obtain ⟨hC_ord, hC_inter⟩ := List.mem_filter.mp hmem
  exact ⟨(hord.mem_iff _).mp hC_ord, of_decide_eq_true hC_inter⟩

/-- Index characterization: `firstIntersectingSCC ord A` appears before every other SCC in `ord`
that intersects `A`. -/
private theorem firstIntersectingSCC_index_le {D : Digraph V} {ord : List (Finset V)}
    (hord : IsTopologicalSCCOrder D ord) {A : Finset V} (hA : A.Nonempty) :
    ∃ q : ℕ, ∃ hq : q < ord.length,
      ord[q] = firstIntersectingSCC ord A ∧
      ∀ (p : ℕ) (hp : p < ord.length), (ord[p] ∩ A).Nonempty → q ≤ p := by
  have hne := exists_mem_filter_nonempty hord hA
  have haux : ∀ (l : List (Finset V)),
      (l.filter fun C ↦ decide (C ∩ A).Nonempty) ≠ [] →
      ∃ q : ℕ, ∃ hq : q < l.length,
        l[q] = (l.filter fun C ↦ decide (C ∩ A).Nonempty).headD ∅ ∧
        ∀ (p : ℕ) (hp : p < l.length), (l[p] ∩ A).Nonempty → q ≤ p := by
    intro l
    induction l with
    | nil => intro h; simp at h
    | cons c cs ih =>
      intro h
      by_cases hc : (c ∩ A).Nonempty
      · refine ⟨0, Nat.succ_pos _, ?_, fun _ _ _ ↦ Nat.zero_le _⟩
        simp [hc]
      · have hfilt : ((c :: cs).filter fun C ↦ decide (C ∩ A).Nonempty) =
            cs.filter fun C ↦ decide (C ∩ A).Nonempty := by
          simp [hc]
        rw [hfilt] at h ⊢
        obtain ⟨q, hq, hqeq, hmin⟩ := ih h
        refine ⟨q + 1, Nat.succ_lt_succ hq, hqeq, fun p hp hpne ↦ ?_⟩
        cases p with
        | zero => exact absurd hpne hc
        | succ p' =>
          exact Nat.succ_le_succ (hmin p' (Nat.lt_of_succ_lt_succ hp) hpne)
  exact haux ord hne

/-- No edge of `D` can enter `firstIntersectingSCC ord A ∩ A` from another vertex of `A`. -/
theorem firstIntersectingSCC_no_inEdge {D : Digraph V} {ord : List (Finset V)}
    (hord : IsTopologicalSCCOrder D ord) {A : Finset V} (hA : A.Nonempty)
    {u v : V} (hu : u ∈ A) (hv : v ∈ firstIntersectingSCC ord A ∩ A) (hadj : D.Adj u v) :
    u ∈ firstIntersectingSCC ord A := by
  obtain ⟨q, hq, hqeq, hmin⟩ := firstIntersectingSCC_index_le hord hA
  have hu_mem : sccOf D u ∈ ord := (hord.mem_iff _).mpr (sccOf_mem_sccs D u)
  obtain ⟨p, hp, hpeq⟩ := List.mem_iff_getElem.mp hu_mem
  have hp_inter : (ord[p] ∩ A).Nonempty :=
    ⟨u, Finset.mem_inter.mpr ⟨hpeq.symm ▸ self_mem_sccOf D u, hu⟩⟩
  have hqp : q ≤ p := hmin p hp hp_inter
  have hvq : v ∈ ord[q] := hqeq.symm ▸ (Finset.mem_inter.mp hv).1
  have hup : u ∈ ord[p] := hpeq.symm ▸ self_mem_sccOf D u
  have hpq : p ≤ q := hord.le_of_adj hp hq hup hvq hadj
  have heq : p = q := le_antisymm hpq hqp
  subst heq
  rw [← hqeq]
  exact hup

/-- Downward helper constructing `T_{L + 1 - d}` from `T_{L + 1} = T` (Definition 4.1,
initialized at `T_{L + 1} = T` so `C_L ∈ [G]` is well-defined). -/
def candidateSetDown (L : ℕ) (ord : ℕ → List (Finset V)) (T : Finset V) : ℕ → Finset V
  | 0 => T
  | d + 1 =>
    let prev := candidateSetDown L ord T d
    prev ∩ firstIntersectingSCC (ord (L - d)) prev

/-- Level-`i` candidate set `T_i` (`0 ≤ i ≤ L + 1`, with `T_{L+1} = T` and
`T_i = T_{i+1} ∩ C_i` for `i ≤ L`). -/
def candidateSet (L : ℕ) (ord : ℕ → List (Finset V)) (T : Finset V) (i : ℕ) : Finset V :=
  candidateSetDown L ord T (L + 1 - i)

/-- Level-`i` candidate SCC `C_i ∈ [G \ E_{>i}]` (`0 ≤ i ≤ L`). -/
def candidateComp (L : ℕ) (ord : ℕ → List (Finset V)) (T : Finset V) (i : ℕ) : Finset V :=
  firstIntersectingSCC (ord i) (candidateSet L ord T (i + 1))

omit [Fintype V] in
/-- Top initialization `T_{L + 1} = T`. -/
theorem candidateSet_top (L : ℕ) (ord : ℕ → List (Finset V)) (T : Finset V) :
    candidateSet L ord T (L + 1) = T := by
  unfold candidateSet
  simp [candidateSetDown]

omit [Fintype V] in
/-- Recursive equation `T_i = T_{i + 1} ∩ C_i` for every `i ≤ L`. -/
theorem candidateSet_step {L : ℕ} (ord : ℕ → List (Finset V)) (T : Finset V) {i : ℕ} (hi : i ≤ L) :
    candidateSet L ord T i = candidateSet L ord T (i + 1) ∩ candidateComp L ord T i := by
  have h1 : L + 1 - i = (L + 1 - (i + 1)) + 1 := by omega
  have h2 : L - (L + 1 - (i + 1)) = i := by omega
  unfold candidateSet candidateComp
  rw [h1]
  simp only [candidateSetDown, h2]
  rfl

/-- Core structural properties of the candidate chain `(C_i, T_i)` (Definition 4.1):
nonemptiness, monotonicity `T_i ⊆ T_j`, SCC membership `C_i ∈ [G \ E_{>i}]`, laminarity
`C_i ⊆ C_j`, and `T_i = T ∩ C_i`. -/
theorem candidateChain_props {G : WeightedDigraph V} {L : ℕ} (H : ExpanderHierarchy G L)
    {ord : ℕ → List (Finset V)}
    (hord : ∀ i ≤ L, IsTopologicalSCCOrder (deleteEdges G.digraph (H.aboveEdges i)) (ord i))
    {T : Finset V} (hT : T.Nonempty) :
    (∀ i ≤ L + 1, (candidateSet L ord T i).Nonempty) ∧
    (∀ i ≤ L, candidateSet L ord T i ⊆ candidateSet L ord T (i + 1)) ∧
    (∀ i ≤ L + 1, candidateSet L ord T i ⊆ T) ∧
    (∀ i ≤ L, candidateComp L ord T i ∈ sccs (deleteEdges G.digraph (H.aboveEdges i))) ∧
    (∀ i ≤ L, candidateSet L ord T i = T ∩ candidateComp L ord T i) ∧
    (∀ i j, i ≤ j → j ≤ L → candidateComp L ord T i ⊆ candidateComp L ord T j) := by
  -- First prove nonemptiness for all d ≤ L + 1
  have hne_down : ∀ d ≤ L + 1, (candidateSetDown L ord T d).Nonempty := by
    intro d
    induction d with
    | zero => intro _; simpa [candidateSetDown] using hT
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      have hspec := firstIntersectingSCC_spec (hord (L - d) (by omega)) hprev
      simpa [candidateSetDown, Finset.inter_comm] using hspec.2
  have hne : ∀ i ≤ L + 1, (candidateSet L ord T i).Nonempty := fun i hi ↦
    hne_down (L + 1 - i) (by omega)
  have hstep_sub : ∀ i ≤ L, candidateSet L ord T i ⊆ candidateSet L ord T (i + 1) := by
    intro i hi
    rw [candidateSet_step ord T hi]
    exact Finset.inter_subset_left
  have hsubT : ∀ i ≤ L + 1, candidateSet L ord T i ⊆ T := by
    have hdown : ∀ d, candidateSetDown L ord T d ⊆ T := by
      intro d
      induction d with
      | zero => exact Finset.Subset.refl _
      | succ d ih => exact Finset.inter_subset_left.trans ih
    intro i _
    exact hdown (L + 1 - i)
  have hcomp_scc : ∀ i ≤ L,
      candidateComp L ord T i ∈ sccs (deleteEdges G.digraph (H.aboveEdges i)) := by
    intro i hi
    exact (firstIntersectingSCC_spec (hord i hi) (hne (i + 1) (by omega))).1
  have hcomp_mono_step : ∀ i < L, candidateComp L ord T i ⊆ candidateComp L ord T (i + 1) := by
    intro i hi
    obtain ⟨v, hv⟩ := hne i (by omega)
    have hvCi : v ∈ candidateComp L ord T i := by
      rw [candidateSet_step ord T (by omega)] at hv
      exact (Finset.mem_inter.mp hv).2
    have hvCi1 : v ∈ candidateComp L ord T (i + 1) := by
      have hv1 : v ∈ candidateSet L ord T (i + 1) := hstep_sub i (by omega) hv
      rw [candidateSet_step ord T (by omega)] at hv1
      exact (Finset.mem_inter.mp hv1).2
    rw [← sccOf_eq_of_mem_sccs (hcomp_scc i (by omega)) hvCi,
      ← sccOf_eq_of_mem_sccs (hcomp_scc (i + 1) (by omega)) hvCi1]
    exact sccOf_deleteEdges_subset_of_subset G.digraph
      (H.aboveEdges_subset_of_le (Nat.le_succ i)) v
  have hcomp_mono : ∀ i j, i ≤ j → j ≤ L →
      candidateComp L ord T i ⊆ candidateComp L ord T j := by
    intro i j hij hjL
    induction hij with
    | refl => exact Finset.Subset.refl _
    | step hle ih =>
      rename_i m
      exact (ih (by omega)).trans (hcomp_mono_step m (by omega))
  have hT_inter : ∀ i ≤ L, candidateSet L ord T i = T ∩ candidateComp L ord T i := by
    have hdown : ∀ d ≤ L,
        candidateSet L ord T (L - d) = T ∩ candidateComp L ord T (L - d) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        rw [candidateSet_step ord T le_rfl, candidateSet_top]
      | succ d ih =>
        intro hd
        have hstep := candidateSet_step (L := L) ord T (i := L - (d + 1)) (Nat.sub_le L (d + 1))
        have hidx : L - (d + 1) + 1 = L - d := by omega
        rw [hidx] at hstep
        rw [hstep, ih (by omega), Finset.inter_assoc]
        have hsub : candidateComp L ord T (L - (d + 1)) ⊆ candidateComp L ord T (L - d) :=
          hcomp_mono (L - (d + 1)) (L - d) (by omega) (by omega)
        rw [Finset.inter_eq_right.mpr hsub]
    intro i hi
    have h := hdown (L - i) (by omega)
    have hidx : L - (L - i) = i := by omega
    rwa [hidx] at h
  exact ⟨hne, hstep_sub, hsubT, hcomp_scc, hT_inter, hcomp_mono⟩

/-- Monotonicity `T_i ⊆ T_j` whenever `i ≤ j ≤ L + 1`. -/
theorem candidateSet_subset_of_le {G : WeightedDigraph V} {L : ℕ} (H : ExpanderHierarchy G L)
    {ord : ℕ → List (Finset V)}
    (hord : ∀ i ≤ L, IsTopologicalSCCOrder (deleteEdges G.digraph (H.aboveEdges i)) (ord i))
    {T : Finset V} (hT : T.Nonempty) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ L + 1) :
    candidateSet L ord T i ⊆ candidateSet L ord T j := by
  have hstep := (candidateChain_props H hord hT).2.1
  induction hij with
  | refl => exact Finset.Subset.refl _
  | step hle ih =>
    rename_i m
    exact (ih (by omega)).trans (hstep m (by omega))

/-- Every edge in `E^-(T_i) \ E^-(T)` belongs to `E_{>i}` (Theorem 4.2 first claim,
`main.tex:408`). -/
theorem inEdges_candidateSet_sdiff_subset_aboveEdges {G : WeightedDigraph V} {L : ℕ}
    (H : ExpanderHierarchy G L) {ord : ℕ → List (Finset V)}
    (hord : ∀ i ≤ L, IsTopologicalSCCOrder (deleteEdges G.digraph (H.aboveEdges i)) (ord i))
    {T : Finset V} (hT : T.Nonempty) {i : ℕ} (hi : i ≤ L) :
    G.inEdges (candidateSet L ord T i) \ G.inEdges T ⊆ H.aboveEdges i := by
  have hprops := candidateChain_props H hord hT
  intro e he
  simp only [Finset.mem_sdiff, WeightedDigraph.mem_inEdges] at he
  obtain ⟨⟨hadj, hu_notTi, hv_Ti⟩, hnot_inT⟩ := he
  have hv_T : e.2 ∈ T := hprops.2.2.1 i (by omega) hv_Ti
  have hu_T : e.1 ∈ T := by
    by_contra hu_notT
    exact hnot_inT ⟨hadj, hu_notT, hv_T⟩
  by_contra hnot_above
  -- By downward induction from j = L + 1 down to i, e.1 ∈ T_j
  have hdown : ∀ d ≤ L + 1 - i, e.1 ∈ candidateSet L ord T (L + 1 - d) := by
    intro d
    induction d with
    | zero =>
      intro _
      rw [Nat.sub_zero, candidateSet_top]
      exact hu_T
    | succ d ih =>
      intro hd
      let j := L - d
      have hj_eq : L + 1 - (d + 1) = j := by omega
      have hj1_eq : L + 1 - d = j + 1 := by omega
      rw [hj_eq, candidateSet_step ord T (by omega)]
      have hu_j1 : e.1 ∈ candidateSet L ord T (j + 1) := by
        rw [← hj1_eq]; exact ih (by omega)
      have hv_j : e.2 ∈ candidateSet L ord T j :=
        candidateSet_subset_of_le H hord hT (by omega) (by omega) hv_Ti
      rw [candidateSet_step ord T (by omega)] at hv_j
      have hv_inter : e.2 ∈ candidateComp L ord T j ∩ candidateSet L ord T (j + 1) := by
        rw [Finset.inter_comm]; exact hv_j
      have hnot_above_j : e ∉ H.aboveEdges j := fun hmem ↦
        hnot_above (H.aboveEdges_subset_of_le (show i ≤ j by omega) hmem)
      have hadj_j : (deleteEdges G.digraph (H.aboveEdges j)).Adj e.1 e.2 :=
        (deleteEdges_adj _ _ _ _).mpr ⟨hadj, hnot_above_j⟩
      have hu_Cj : e.1 ∈ candidateComp L ord T j :=
        firstIntersectingSCC_no_inEdge (hord j (by omega)) (hprops.1 (j + 1) (by omega))
          hu_j1 hv_inter hadj_j
      exact Finset.mem_inter.mpr ⟨hu_j1, hu_Cj⟩
  have hu_Ti : e.1 ∈ candidateSet L ord T i := by
    have h := hdown (L + 1 - i) le_rfl
    have hidx : L + 1 - (L + 1 - i) = i := by omega
    rwa [hidx] at h
  exact hu_notTi hu_Ti

/-- **Theorem 4.2 (`main.tex:402–405`, sharp volume form)**: for any layer `i ≤ L`, if every
upper level `k` (`i < k + 1 ≤ L`) satisfies `vol_{E_k}(T_k) ≤ vol_{E_k}(C_k) / 2`, then
`ρ_G(T_i) ≤ (1 + L / φ) · ρ_G(T)`. -/
theorem inCutSize_candidate_le {G : WeightedDigraph V} {L : ℕ} {H : ExpanderHierarchy G L}
    {φ : ℝ} (hexp : H.IsExpanding φ) {ord : ℕ → List (Finset V)}
    (hord : ∀ i ≤ L, IsTopologicalSCCOrder (deleteEdges G.digraph (H.aboveEdges i)) (ord i))
    {T : Finset V} (hT : T.Nonempty) {i : ℕ} (hi : i ≤ L)
    (hsmall : ∀ k : Fin L, i < k.1 + 1 →
      (G.vol (H.level k) (candidateSet L ord T (k.1 + 1)) : ℝ) ≤
        (G.vol (H.level k) (candidateComp L ord T (k.1 + 1)) : ℝ) / 2) :
    (G.inCutSize (candidateSet L ord T i) : ℝ) ≤ (1 + (L : ℝ) / φ) * (G.inCutSize T : ℝ) := by
  have hphi : 0 < φ := hexp.phi_pos
  have hprops := candidateChain_props H hord hT
  let E_diff : Finset (V × V) := G.inEdges (candidateSet L ord T i) \ G.inEdges T
  have hdiff_sub : E_diff ⊆ H.aboveEdges i :=
    inEdges_candidateSet_sdiff_subset_aboveEdges H hord hT hi
  -- Cover E_diff by E_diff ∩ E_k over levels k with i < k.1 + 1
  have hcov : E_diff ⊆ (Finset.univ.filter fun k : Fin L ↦ i < k.1 + 1).biUnion
      fun k ↦ E_diff ∩ H.level k := by
    intro e he
    obtain ⟨k, hk, hek⟩ := (H.mem_aboveEdges i e).mp (hdiff_sub he)
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩,
      Finset.mem_inter.mpr ⟨he, hek⟩⟩
  have hwt_biUnion : ∀ (S : Finset (Fin L)) (f : Fin L → Finset (V × V)),
      G.edgeWeight (S.biUnion f) ≤ ∑ k ∈ S, G.edgeWeight (f k) := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.biUnion_insert, Finset.sum_insert ha]
      exact (G.edgeWeight_union_le _ _).trans (Nat.add_le_add_left ih _)
  have hdiff_le_sum : (G.edgeWeight E_diff : ℝ) ≤
      ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ i < k.1 + 1),
        (G.edgeWeight (E_diff ∩ H.level k) : ℝ) := by
    rw [← Nat.cast_sum]
    exact Nat.cast_le.mpr ((G.edgeWeight_mono hcov).trans (hwt_biUnion _ _))
  -- For each upper level k, bound edgeWeight (E_diff ∩ E_k) ≤ vol_{E_k}(T_k) ≤ ρ(T) / φ
  have hper_level : ∀ k ∈ Finset.univ.filter (fun k : Fin L ↦ i < k.1 + 1),
      (G.edgeWeight (E_diff ∩ H.level k) : ℝ) ≤ (G.inCutSize T : ℝ) / φ := by
    intro k hk
    have hik : i < k.1 + 1 := (Finset.mem_filter.mp hk).2
    have hsub_in : E_diff ∩ H.level k ⊆
        (H.level k).filter fun e ↦ e.2 ∈ candidateSet L ord T (k.1 + 1) := by
      intro e he
      obtain ⟨he_diff, he_k⟩ := Finset.mem_inter.mp he
      have hv_Ti : e.2 ∈ candidateSet L ord T i :=
        ((G.mem_inEdges _ e).mp (Finset.mem_sdiff.mp he_diff).1).2.2
      exact Finset.mem_filter.mpr
        ⟨he_k, candidateSet_subset_of_le H hord hT (by omega) (by omega) hv_Ti⟩
    have hwt_le_vol : G.edgeWeight (E_diff ∩ H.level k) ≤
        G.vol (H.level k) (candidateSet L ord T (k.1 + 1)) :=
      (G.edgeWeight_mono hsub_in).trans (G.edgeWeight_filter_snd_mem_le_vol _ _)
    have hTk_eq : candidateSet L ord T (k.1 + 1) = candidateComp L ord T (k.1 + 1) ∩ T := by
      rw [hprops.2.2.2.2.1 (k.1 + 1) (by omega), Finset.inter_comm]
    have hvol_le := hsmall k hik
    rw [hTk_eq] at hvol_le
    have hcut := flowExpansion_implies_cutExpansion (hexp.level_expanding k)
      (hprops.2.2.2.1 (k.1 + 1) (by omega)) T hvol_le
    have hcut_in : φ * (G.vol (H.level k) (candidateComp L ord T (k.1 + 1) ∩ T) : ℝ) ≤
        (G.inCutSize T : ℝ) := hcut.trans (min_le_right _ _)
    rw [← hTk_eq] at hcut_in
    have hdiv : (G.vol (H.level k) (candidateSet L ord T (k.1 + 1)) : ℝ) ≤
        (G.inCutSize T : ℝ) / φ := (le_div_iff₀ hphi).mpr (by linarith)
    exact (Nat.cast_le.mpr hwt_le_vol).trans hdiv
  have hcard_le : ((Finset.univ.filter fun k : Fin L ↦ i < k.1 + 1).card : ℝ) ≤ (L : ℝ) := by
    have h1 : (Finset.univ.filter fun k : Fin L ↦ i < k.1 + 1).card ≤
        (Finset.univ : Finset (Fin L)).card :=
      Finset.card_le_card (Finset.filter_subset _ _)
    simpa using Nat.cast_le (α := ℝ).mpr h1
  have hdiff_bound : (G.edgeWeight E_diff : ℝ) ≤ (L : ℝ) / φ * (G.inCutSize T : ℝ) := by
    calc (G.edgeWeight E_diff : ℝ)
        ≤ ∑ k ∈ Finset.univ.filter (fun k : Fin L ↦ i < k.1 + 1),
            (G.edgeWeight (E_diff ∩ H.level k) : ℝ) := hdiff_le_sum
      _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : Fin L ↦ i < k.1 + 1),
            (G.inCutSize T : ℝ) / φ := Finset.sum_le_sum hper_level
      _ = ((Finset.univ.filter fun k : Fin L ↦ i < k.1 + 1).card : ℝ) *
            ((G.inCutSize T : ℝ) / φ) := by simp
      _ ≤ (L : ℝ) * ((G.inCutSize T : ℝ) / φ) :=
          mul_le_mul_of_nonneg_right hcard_le (div_nonneg (Nat.cast_nonneg _) (le_of_lt hphi))
      _ = (L : ℝ) / φ * (G.inCutSize T : ℝ) := by ring
  have hTi_le : G.inCutSize (candidateSet L ord T i) ≤ G.inCutSize T + G.edgeWeight E_diff := by
    rw [G.inCutSize_eq, G.inCutSize_eq]
    have hsub : G.inEdges (candidateSet L ord T i) ⊆ G.inEdges T ∪ E_diff := by
      intro e he
      by_cases hmem : e ∈ G.inEdges T
      · exact Finset.mem_union_left _ hmem
      · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨he, hmem⟩)
    exact (G.edgeWeight_mono hsub).trans (G.edgeWeight_union_le _ _)
  have hTi_real : (G.inCutSize (candidateSet L ord T i) : ℝ) ≤
      (G.inCutSize T : ℝ) + (G.edgeWeight E_diff : ℝ) := by exact_mod_cast hTi_le
  linarith

/-- Corollary (literal Theorem 4.2 hypothesis `vol_{E_k}(T_k) < c(E_k[C_k]) / 2`,
`main.tex:404`): strictly stronger than `vol_{E_k}(T_k) ≤ vol_{E_k}(C_k) / 2` because
`2 · c(E_k[C_k]) ≤ vol_{E_k}(C_k)`. -/
theorem inCutSize_candidate_le_of_lt_induced {G : WeightedDigraph V} {L : ℕ}
    {H : ExpanderHierarchy G L} {φ : ℝ} (hexp : H.IsExpanding φ)
    {ord : ℕ → List (Finset V)}
    (hord : ∀ i ≤ L, IsTopologicalSCCOrder (deleteEdges G.digraph (H.aboveEdges i)) (ord i))
    {T : Finset V} (hT : T.Nonempty) {i : ℕ} (hi : i ≤ L)
    (hsmall : ∀ k : Fin L, i < k.1 + 1 →
      (G.vol (H.level k) (candidateSet L ord T (k.1 + 1)) : ℝ) <
        (G.edgeWeight
          (WeightedDigraph.inducedEdges (H.level k) (candidateComp L ord T (k.1 + 1))) : ℝ) / 2) :
    (G.inCutSize (candidateSet L ord T i) : ℝ) ≤ (1 + (L : ℝ) / φ) * (G.inCutSize T : ℝ) := by
  refine inCutSize_candidate_le hexp hord hT hi fun k hik ↦ ?_
  have h1 := hsmall k hik
  have h2 : (2 * G.edgeWeight
        (WeightedDigraph.inducedEdges (H.level k) (candidateComp L ord T (k.1 + 1))) : ℝ) ≤
      (G.vol (H.level k) (candidateComp L ord T (k.1 + 1)) : ℝ) := by
    exact_mod_cast G.two_mul_edgeWeight_inducedEdges_le_vol (H.level k)
      (candidateComp L ord T (k.1 + 1))
  have h3 : (0 : ℝ) ≤ (G.edgeWeight
      (WeightedDigraph.inducedEdges (H.level k) (candidateComp L ord T (k.1 + 1))) : ℝ) :=
    Nat.cast_nonneg _
  linarith

end CandidateChain

/-! ### Contracted `(E^-(C), v)` Minimum Cut & Per-Level Instance Size -/

section ContractedMinCut

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Contracted flow network for computing the minimum cut from `E^-(C)` (contracted to
super-source `none`) to `v ∈ C` (`some ⟨v, hv⟩`) inside component `C` (`main.tex:376,384`). -/
def contractedNetwork (G : WeightedDigraph V) (C : Finset V) (v : V) (hv : v ∈ C) :
    Network (Option { x : V // x ∈ C }) where
  cap
    | none, some y => ∑ u ∈ Cᶜ, G.cap u y.1
    | some x, some y => G.cap x.1 y.1
    | _, none => 0
  s := none
  t := some ⟨v, hv⟩

/-- The `s`-`t` cut capacity of any cut `A` in `contractedNetwork G C v hv` equals `G.inCutSize S`
for the sink-side vertex subset `S = { x ∈ C | some x ∉ A }`. -/
theorem contractedNetwork_cutCapacity_eq (G : WeightedDigraph V) {C : Finset V} {v : V}
    (hv : v ∈ C) {A : Finset (Option { x : V // x ∈ C })}
    (hcut : (contractedNetwork G C v hv).IsCut A) :
    (contractedNetwork G C v hv).cutCapacity A =
      G.inCutSize (C.filter fun x ↦ ∀ hx : x ∈ C, some ⟨x, hx⟩ ∉ A) := by
  let S : Finset V := C.filter fun x ↦ ∀ hx : x ∈ C, some ⟨x, hx⟩ ∉ A
  have hSC : S ⊆ C := Finset.filter_subset _ _
  have hmemS : ∀ x (hx : x ∈ C), x ∈ S ↔ some ⟨x, hx⟩ ∉ A := fun x hx ↦ by
    simp [S, hx]
  have hA_none : none ∈ A := hcut.1
  unfold Network.cutCapacity
  rw [G.inCutSize_eq, G.edgeWeight_eq_sum]
  -- Split cutCapacity into arcs from `none` and arcs from `some x`
  have hsplit : ∑ u ∈ A, ∑ w ∈ Finset.univ \ A, (contractedNetwork G C v hv).cap u w =
      (∑ w ∈ Finset.univ \ A, (contractedNetwork G C v hv).cap none w) +
      ∑ u ∈ A.erase none, ∑ w ∈ Finset.univ \ A, (contractedNetwork G C v hv).cap u w := by
    rw [← Finset.add_sum_erase _ _ hA_none]
  rw [hsplit]
  -- First term: incoming edges from Cᶜ into S
  have hterm1 : (∑ w ∈ Finset.univ \ A, (contractedNetwork G C v hv).cap none w) =
      ∑ e ∈ G.inEdges S with e.1 ∉ C, G.cap e.1 e.2 := by
    have hnone_not : (none : Option { x : V // x ∈ C }) ∉ Finset.univ \ A := by
      simp [hA_none]
    have h1 : (∑ w ∈ Finset.univ \ A, (contractedNetwork G C v hv).cap none w) =
        ∑ y ∈ S, ∑ u ∈ Cᶜ, G.cap u y := by
      refine Finset.sum_bij (fun w hw ↦ match w with
          | none => v
          | some y => y.1) ?_ ?_ ?_ ?_
      · intro w hw
        cases w with
        | none => exact absurd hw hnone_not
        | some y =>
          exact (hmemS y.1 y.2).mpr (Finset.mem_sdiff.mp hw).2
      · intro w₁ hw₁ w₂ hw₂ h
        cases w₁ with
        | none => exact absurd hw₁ hnone_not
        | some y₁ =>
          cases w₂ with
          | none => exact absurd hw₂ hnone_not
          | some y₂ =>
            dsimp only at h
            exact congrArg some (Subtype.ext h)
      · intro y hy
        have hyC : y ∈ C := hSC hy
        refine ⟨some ⟨y, hyC⟩, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hmemS y hyC).mp hy⟩, rfl⟩
      · intro w hw
        cases w with
        | none => exact absurd hw hnone_not
        | some y => rfl
    rw [h1]
    have h2 : (∑ y ∈ S, ∑ u ∈ Cᶜ, G.cap u y) =
        ∑ p ∈ Cᶜ ×ˢ S, G.cap p.1 p.2 := by
      rw [Finset.sum_product_right]
    rw [h2]
    symm
    refine Finset.sum_subset ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, WeightedDigraph.mem_inEdges] at he
      exact Finset.mem_product.mpr ⟨Finset.mem_compl.mpr he.2, he.1.2.2⟩
    · intro e he hnot
      simp only [Finset.mem_product, Finset.mem_compl] at he
      have hna : ¬ G.digraph.Adj e.1 e.2 := by
        intro hadj
        apply hnot
        refine Finset.mem_filter.mpr ⟨(G.mem_inEdges S e).mpr ⟨hadj, fun hS ↦ he.1 (hSC hS), he.2⟩,
          he.1⟩
      exact G.cap_eq_zero_of_not_adj hna
  -- Second term: incoming edges from C \ S into S
  have hterm2 : (∑ u ∈ A.erase none, ∑ w ∈ Finset.univ \ A,
        (contractedNetwork G C v hv).cap u w) =
      ∑ e ∈ G.inEdges S with e.1 ∈ C, G.cap e.1 e.2 := by
    have hnone_not : (none : Option { x : V // x ∈ C }) ∉ Finset.univ \ A := by
      simp [hA_none]
    have h1 : (∑ u ∈ A.erase none, ∑ w ∈ Finset.univ \ A,
          (contractedNetwork G C v hv).cap u w) =
        ∑ x ∈ C \ S, ∑ y ∈ S, G.cap x y := by
      refine Finset.sum_bij (fun u _ ↦ match u with
          | none => v
          | some x => x.1) ?_ ?_ ?_ ?_
      · intro u hu
        cases u with
        | none => exact absurd rfl (Finset.mem_erase.mp hu).1
        | some x =>
          have hxA : some x ∈ A := (Finset.mem_erase.mp hu).2
          exact Finset.mem_sdiff.mpr ⟨x.2, fun hxS ↦ ((hmemS x.1 x.2).mp hxS) hxA⟩
      · intro u₁ hu₁ u₂ hu₂ h
        cases u₁ with
        | none => exact absurd rfl (Finset.mem_erase.mp hu₁).1
        | some x₁ =>
          cases u₂ with
          | none => exact absurd rfl (Finset.mem_erase.mp hu₂).1
          | some x₂ =>
            dsimp only at h
            exact congrArg some (Subtype.ext h)
      · intro x hx
        obtain ⟨hxC, hxNS⟩ := Finset.mem_sdiff.mp hx
        have hxA : some ⟨x, hxC⟩ ∈ A := by
          by_contra hnot
          exact hxNS ((hmemS x hxC).mpr hnot)
        exact ⟨some ⟨x, hxC⟩, Finset.mem_erase.mpr ⟨Option.some_ne_none _, hxA⟩, rfl⟩
      · intro u hu
        cases u with
        | none => exact absurd rfl (Finset.mem_erase.mp hu).1
        | some x =>
          refine Finset.sum_bij (fun w _ ↦ match w with
              | none => v
              | some y => y.1) ?_ ?_ ?_ ?_
          · intro w hw
            cases w with
            | none => exact absurd hw hnone_not
            | some y => exact (hmemS y.1 y.2).mpr (Finset.mem_sdiff.mp hw).2
          · intro w₁ hw₁ w₂ hw₂ h
            cases w₁ with
            | none => exact absurd hw₁ hnone_not
            | some y₁ =>
              cases w₂ with
              | none => exact absurd hw₂ hnone_not
              | some y₂ => exact congrArg some (Subtype.ext h)
          · intro y hy
            have hyC : y ∈ C := hSC hy
            exact ⟨some ⟨y, hyC⟩,
              Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (hmemS y hyC).mp hy⟩, rfl⟩
          · intro w hw
            cases w with
            | none => exact absurd hw hnone_not
            | some y => rfl
    rw [h1, ← Finset.sum_product']
    symm
    refine Finset.sum_subset ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, WeightedDigraph.mem_inEdges] at he
      exact Finset.mem_product.mpr ⟨Finset.mem_sdiff.mpr ⟨he.2, he.1.2.1⟩, he.1.2.2⟩
    · intro e he hnot
      simp only [Finset.mem_product, Finset.mem_sdiff] at he
      have hna : ¬ G.digraph.Adj e.1 e.2 := by
        intro hadj
        apply hnot
        exact Finset.mem_filter.mpr ⟨(G.mem_inEdges S e).mpr ⟨hadj, he.1.2, he.2⟩, he.1.1⟩
      exact G.cap_eq_zero_of_not_adj hna
  rw [hterm1, hterm2, add_comm, Finset.sum_filter_add_sum_filter_not]

/-- Minimum `(E^-(C), v)` cut `C_v ⊆ C` with `v ∈ C_v` (`main.tex:376,384`). -/
noncomputable def componentMinCut (G : WeightedDigraph V) (C : Finset V) (v : V) (hv : v ∈ C) :
    Finset V :=
  let cands := C.powerset.filter fun S ↦ v ∈ S
  have hne : cands.Nonempty := ⟨{v}, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv), Finset.mem_singleton_self v⟩⟩
  (Finset.exists_mem_eq_inf' hne G.inCutSize).choose

/-- `componentMinCut G C v hv` is a subset of `C` containing `v` that minimizes `G.inCutSize`
over all `v ∈ S ⊆ C`. -/
theorem componentMinCut_spec (G : WeightedDigraph V) {C : Finset V} {v : V} (hv : v ∈ C) :
    componentMinCut G C v hv ⊆ C ∧
    v ∈ componentMinCut G C v hv ∧
    ∀ S ⊆ C, v ∈ S → G.inCutSize (componentMinCut G C v hv) ≤ G.inCutSize S := by
  let cands := C.powerset.filter fun S ↦ v ∈ S
  have hne : cands.Nonempty := ⟨{v}, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hv), Finset.mem_singleton_self v⟩⟩
  have hspec := (Finset.exists_mem_eq_inf' hne G.inCutSize).choose_spec
  obtain ⟨hmem, hmin⟩ := hspec
  have hfilt := Finset.mem_filter.mp hmem
  refine ⟨Finset.mem_powerset.mp hfilt.1, hfilt.2, fun S hSC hvS ↦ ?_⟩
  have hSm : S ∈ cands := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSC, hvS⟩
  have hval : G.inCutSize (componentMinCut G C v hv) = cands.inf' hne G.inCutSize := hmin.symm
  rw [hval]
  exact Finset.inf'_le G.inCutSize hSm

/-- Equivalence between `componentMinCut` and the Ford–Fulkerson max-flow / min-cut value on
`contractedNetwork G C v hv` (via `Network.exists_maxFlow_eq_minCut`). -/
theorem exists_maxFlow_eq_componentMinCut (G : WeightedDigraph V) {C : Finset V} {v : V}
    (hv : v ∈ C) :
    ∃ (f : (contractedNetwork G C v hv).Flow) (A : Finset (Option { x : V // x ∈ C })),
      (contractedNetwork G C v hv).IsMinCut A ∧
      f.value = (G.inCutSize (componentMinCut G C v hv) : ℤ) := by
  classical
  have hst : (contractedNetwork G C v hv).s ≠ (contractedNetwork G C v hv).t := by
    simp [contractedNetwork]
  obtain ⟨f, A, _, hA_min, hval⟩ := (contractedNetwork G C v hv).exists_maxFlow_eq_minCut hst
  refine ⟨f, A, hA_min, ?_⟩
  rw [hval]
  congr 1
  have hA_eq := contractedNetwork_cutCapacity_eq G hv hA_min.1
  let S_A := C.filter fun x ↦ ∀ hx : x ∈ C, some ⟨x, hx⟩ ∉ A
  have hv_SA : v ∈ S_A :=
    Finset.mem_filter.mpr ⟨hv, fun hx hmem ↦ hA_min.1.2 (by simpa [contractedNetwork] using hmem)⟩
  have hle1 : G.inCutSize (componentMinCut G C v hv) ≤
      (contractedNetwork G C v hv).cutCapacity A := by
    rw [hA_eq]
    exact (componentMinCut_spec G hv).2.2 S_A (Finset.filter_subset _ _) hv_SA
  let C_v := componentMinCut G C v hv
  have hCv := componentMinCut_spec G hv
  let A_v : Finset (Option { x : V // x ∈ C }) :=
    Finset.univ.filter fun w ↦ match w with
      | none => True
      | some x => x.1 ∉ C_v
  have hAv_cut : (contractedNetwork G C v hv).IsCut A_v :=
    ⟨by simp [A_v, contractedNetwork], by simpa [A_v, contractedNetwork, C_v] using hCv.2.1⟩
  have hAv_S : (C.filter fun x ↦ ∀ hx : x ∈ C, some ⟨x, hx⟩ ∉ A_v) = C_v := by
    ext x
    simp only [Finset.mem_filter, A_v, Finset.mem_univ, true_and, not_not]
    exact ⟨fun ⟨hxC, hx⟩ ↦ hx hxC, fun hx ↦ ⟨hCv.1 hx, fun _ ↦ hx⟩⟩
  have hle2 : (contractedNetwork G C v hv).cutCapacity A ≤ G.inCutSize C_v := by
    have h1 := hA_min.2 A_v hAv_cut
    rw [contractedNetwork_cutCapacity_eq G hv hAv_cut, hAv_S] at h1
    exact h1
  exact le_antisymm hle2 hle1

/-- Exact per-level contracted instance edge count (`main.tex:440`): across all SCCs `C ∈ [D]`
of any subgraph `D`, the sum of internal edges `|E[C]|` and incoming boundary edges `|E^-(C)|`
equals `|E(G)|`. -/
theorem sum_induced_add_inEdges_sccs_eq (G : WeightedDigraph V) (D : Digraph V) :
    ∑ C ∈ sccs D, ((WeightedDigraph.inducedEdges G.edgeFinset C).card + (G.inEdges C).card) =
      G.edgeFinset.card := by
  have hper : ∀ C ∈ sccs D,
      (WeightedDigraph.inducedEdges G.edgeFinset C).card + (G.inEdges C).card =
        (G.edgeFinset.filter fun e ↦ e.2 ∈ C).card := by
    intro C _
    have hdisj : Disjoint (WeightedDigraph.inducedEdges G.edgeFinset C) (G.inEdges C) := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact ((G.mem_inEdges C e).mp h2).2.1 ((WeightedDigraph.mem_inducedEdges _ _ e).mp h1).2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1; ext e
    simp only [Finset.mem_union, WeightedDigraph.mem_inducedEdges, WeightedDigraph.mem_inEdges,
      Finset.mem_filter, WeightedDigraph.mem_edgeFinset]
    tauto
  rw [Finset.sum_congr rfl hper]
  have hdisj : Set.PairwiseDisjoint (sccs D : Set (Finset V))
      (fun C ↦ G.edgeFinset.filter fun e ↦ e.2 ∈ C) := by
    intro C₁ hC₁ C₂ hC₂ hne
    refine Finset.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
    simp only [Finset.mem_filter] at he₁ he₂
    exact hne ((sccOf_eq_of_mem_sccs (Finset.mem_coe.mp hC₁) he₁.2).symm.trans
      (sccOf_eq_of_mem_sccs (Finset.mem_coe.mp hC₂) he₂.2))
  rw [← Finset.card_biUnion hdisj]
  congr 1; ext e
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  exact ⟨fun ⟨_, _, heG, _⟩ ↦ heG,
    fun heG ↦ ⟨sccOf D e.2, sccOf_mem_sccs D e.2, heG, self_mem_sccOf D e.2⟩⟩

end ContractedMinCut

/-! ### Algorithm 1 (`alg:apxcut`), Claim 4.3, and Theorem 1.1 (`thm:cut`) -/

section Algorithm1

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- Degree-proportional vertex sampling distribution on component `C` with respect to edge set
`E_i` (`main.tex:433`, repaired from Algorithm 1's internal-edge sampling). When `vol_{E_i}(C) = 0`,
returns an arbitrary deterministic vertex of `C`. -/
noncomputable def degSamplePMF (G : WeightedDigraph V) (E_i : Finset (V × V)) (C : Finset V)
    (hne : C.Nonempty) : PMF { v : V // v ∈ C } :=
  if hvol : 0 < G.vol E_i C then
    PMF.ofFintype (fun v : { x : V // x ∈ C } ↦ (G.deg E_i v.1 : ℝ≥0∞) / (G.vol E_i C : ℝ≥0∞))
      (by
        have hvol_ne0 : (G.vol E_i C : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hvol)
        have hvol_top : (G.vol E_i C : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hsum : (∑ v : { x : V // x ∈ C }, (G.deg E_i v.1 : ℝ≥0∞)) = (G.vol E_i C : ℝ≥0∞) := by
          rw [WeightedDigraph.vol_eq_sum, Nat.cast_sum]
          exact Finset.sum_coe_sort C (fun v ↦ (G.deg E_i v : ℝ≥0∞))
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul, hsum, ← div_eq_mul_inv, ENNReal.div_self hvol_ne0 hvol_top])
  else
    PMF.pure ⟨hne.choose, hne.choose_spec⟩

omit [Fintype V] in
/-- Exact single-sample hit probability for any subset `A ⊆ C` when `vol_{E_i}(C) > 0`. -/
theorem degSamplePMF_hit_prob (G : WeightedDigraph V) (E_i : Finset (V × V)) {C A : Finset V}
    (hne : C.Nonempty) (hAC : A ⊆ C) (hvol : 0 < G.vol E_i C) :
    ((degSamplePMF G E_i C hne).toOuterMeasure { v : { x : V // x ∈ C } | v.1 ∈ A }).toReal =
      (G.vol E_i A : ℝ) / (G.vol E_i C : ℝ) := by
  rw [toOuterMeasure_apply_toReal]
  have hper : ∀ v : { x : V // x ∈ C },
      (@ite ℝ (v ∈ { v : { x : V // x ∈ C } | v.1 ∈ A }) (Classical.propDecidable _)
        ((degSamplePMF G E_i C hne) v).toReal 0) =
      if v.1 ∈ A then (G.deg E_i v.1 : ℝ) / (G.vol E_i C : ℝ) else 0 := by
    intro v
    by_cases hv : v.1 ∈ A
    · have hv' : v ∈ { v : { x : V // x ∈ C } | v.1 ∈ A } := hv
      simp only [hv, hv', ↓reduceIte, degSamplePMF, hvol, ↓reduceDIte, PMF.ofFintype_apply,
        ENNReal.toReal_div, ENNReal.toReal_natCast]
    · have hv' : v ∉ { v : { x : V // x ∈ C } | v.1 ∈ A } := hv
      simp only [hv, hv', ↓reduceIte]
  rw [Finset.sum_congr rfl fun v _ ↦ hper v,
    Finset.sum_coe_sort C (fun x ↦ if x ∈ A then (G.deg E_i x : ℝ) / (G.vol E_i C : ℝ) else 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hAC,
    ← Finset.sum_div, ← Nat.cast_sum, ← G.vol_eq_sum]

/-- **Claim 4.3 (`main.tex:428–434`)**: under `r` independent degree-proportional samples from
`C` with `vol_{E_i}(T_i) ≥ vol_{E_i}(C) / 2` and `vol_{E_i}(C) > 0`, the probability that at
least one sampled vertex `v` belongs to `T_i` (yielding `ρ(C_v) ≤ ρ(T_i)`) is at least
`1 - (1 / 2) ^ r`. -/
theorem sampling_hit_prob_ge (G : WeightedDigraph V) (E_i : Finset (V × V)) {C T_i : Finset V}
    (hne : C.Nonempty) (hTC : T_i ⊆ C) (hvol : 0 < G.vol E_i C)
    (hheavy : (G.vol E_i C : ℝ) / 2 ≤ (G.vol E_i T_i : ℝ)) (r : ℕ) :
    1 - (1 / 2 : ℝ) ^ r ≤
      ((Cslib.Probability.PMF.pi fun _ : Fin r ↦ degSamplePMF G E_i C hne).toOuterMeasure
        { ω | ∃ j : Fin r, (ω j).1 ∈ T_i ∧
          G.inCutSize (componentMinCut G C (ω j).1 (ω j).2) ≤ G.inCutSize T_i }).toReal := by
  let p := degSamplePMF G E_i C hne
  let prodP := Cslib.Probability.PMF.pi fun _ : Fin r ↦ p
  let E_hit : Set (Fin r → { v : V // v ∈ C }) := { ω | ∃ j : Fin r, (ω j).1 ∈ T_i }
  have hsub : E_hit ⊆ { ω | ∃ j : Fin r, (ω j).1 ∈ T_i ∧
      G.inCutSize (componentMinCut G C (ω j).1 (ω j).2) ≤ G.inCutSize T_i } := by
    rintro ω ⟨j, hj⟩
    exact ⟨j, hj, (componentMinCut_spec G (ω j).2).2.2 T_i hTC hj⟩
  have hmono : (prodP.toOuterMeasure E_hit).toReal ≤
      (prodP.toOuterMeasure { ω | ∃ j : Fin r, (ω j).1 ∈ T_i ∧
        G.inCutSize (componentMinCut G C (ω j).1 (ω j).2) ≤ G.inCutSize T_i }).toReal :=
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (MeasureTheory.measure_mono hsub)
  -- Compute the miss probability E_hitᶜ directly as a product over Fin r
  have hmiss : (prodP.toOuterMeasure E_hitᶜ).toReal ≤ (1 / 2 : ℝ) ^ r := by
    rw [toOuterMeasure_apply_toReal]
    have hsingle : (∑ x : { v : V // v ∈ C }, if x.1 ∉ T_i then (p x).toReal else 0) ≤ 1 / 2 := by
      have hhit := degSamplePMF_hit_prob G E_i hne hTC hvol
      have hcompl := toOuterMeasure_toReal_add_compl p { x : { v : V // v ∈ C } | x.1 ∈ T_i }
      have heq : (p.toOuterMeasure { x : { v : V // v ∈ C } | x.1 ∈ T_i }ᶜ).toReal =
          ∑ x : { v : V // v ∈ C }, if x.1 ∉ T_i then (p x).toReal else 0 := by
        rw [toOuterMeasure_apply_toReal]
        refine Finset.sum_congr rfl fun x _ ↦ by simp
      have hge : (1 / 2 : ℝ) ≤ (G.vol E_i T_i : ℝ) / (G.vol E_i C : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hvol)]
        linarith
      linarith
    have hnn : 0 ≤ ∑ x : { v : V // v ∈ C }, if x.1 ∉ T_i then (p x).toReal else 0 :=
      Finset.sum_nonneg fun x _ ↦ by by_cases hx : x.1 ∈ T_i <;> simp [hx]
    calc (∑ a : Fin r → { v : V // v ∈ C },
            @ite ℝ (a ∈ E_hitᶜ) (Classical.propDecidable _) (prodP a).toReal 0)
        = ∏ _j : Fin r, ∑ x : { v : V // v ∈ C }, if x.1 ∉ T_i then (p x).toReal else 0 := by
          rw [Fintype.prod_sum]
          refine Finset.sum_congr rfl fun ω _ ↦ ?_
          have hiff : ω ∈ E_hitᶜ ↔ ∀ j : Fin r, (ω j).1 ∉ T_i := by simp [E_hit]
          split_ifs with hmem
          · simp only [prodP, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
            refine Finset.prod_congr rfl fun j _ ↦ ?_
            have hj := hiff.mp hmem j
            simp [hj]
          · have hnot : ¬ ∀ j : Fin r, (ω j).1 ∉ T_i := fun h ↦ hmem (hiff.mpr h)
            push Not at hnot
            obtain ⟨j₀, hj₀⟩ := hnot
            symm
            exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])
      _ = (∑ x : { v : V // v ∈ C }, if x.1 ∉ T_i then (p x).toReal else 0) ^ r := by simp
      _ ≤ (1 / 2 : ℝ) ^ r := pow_le_pow_left₀ hnn hsingle r
  have hadd := toOuterMeasure_toReal_add_compl prodP E_hit
  linarith

/-- Sampling slot `(level k, non-source SCC C ∈ [G \ E_{>k}], repetition j ∈ Fin r)` in
Algorithm 1 (`alg:apxcut`). -/
structure SampleSlot (G : WeightedDigraph V) (s : V) {L : ℕ} (H : ExpanderHierarchy G L)
    (r : ℕ) where
  /-- Hierarchy level index `k : Fin L` (representing level `k + 1`). -/
  lvl : Fin L
  /-- SCC `C ∈ [G \ E_{>k+1}]`. -/
  comp : Finset V
  /-- `C` is an SCC of `G \ E_{>k+1}`. -/
  mem_sccs : comp ∈ sccs (deleteEdges G.digraph (H.aboveEdges (lvl.1 + 1)))
  /-- `C` does not contain the source `s`. -/
  source_notMem : s ∉ comp
  /-- Repetition index `j ∈ Fin r`. -/
  rep : Fin r

namespace SampleSlot

theorem comp_nonempty {G : WeightedDigraph V} {s : V} {L : ℕ} {H : ExpanderHierarchy G L} {r : ℕ}
    (slot : SampleSlot G s H r) : slot.comp.Nonempty := by
  obtain ⟨v, hv⟩ := (mem_sccs_iff _ _).mp slot.mem_sccs
  exact ⟨v, hv ▸ self_mem_sccOf _ v⟩

noncomputable instance instFintype {G : WeightedDigraph V} {s : V} {L : ℕ}
    {H : ExpanderHierarchy G L} {r : ℕ} : Fintype (SampleSlot G s H r) := by
  classical
  let f : SampleSlot G s H r → Fin L × Finset V × Fin r :=
    fun slot ↦ (slot.lvl, slot.comp, slot.rep)
  have hf : Function.Injective f := by
    intro a b hab
    cases a; cases b
    simp only [f, Prod.mk.injEq] at hab
    rcases hab with ⟨rfl, rfl, rfl⟩
    rfl
  exact Fintype.ofInjective f hf

end SampleSlot

/-- Deterministic cut selection from an outcome `ω` of all Algorithm 1 sampling slots: returns
a minimum-`inCutSize` cut among all level-`0` singletons `{v}` (`v ≠ s`) and all sampled
`componentMinCut G slot.comp (ω slot)` cuts (`main.tex:383–388`). -/
noncomputable def selectBestCut (G : WeightedDigraph V) (s : V) (hcard : 2 ≤ Fintype.card V)
    {L : ℕ} (H : ExpanderHierarchy G L) (r : ℕ)
    (ω : ∀ slot : SampleSlot G s H r, { v : V // v ∈ slot.comp }) : Finset V :=
  let lvl0 : Finset (Finset V) := (Finset.univ.filter fun v : V ↦ v ≠ s).image fun v ↦ {v}
  let lvlPos : Finset (Finset V) :=
    Finset.univ.image fun slot : SampleSlot G s H r ↦
      componentMinCut G slot.comp (ω slot).1 (ω slot).2
  let cands : Finset (Finset V) := lvl0 ∪ lvlPos
  have hne : cands.Nonempty := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hex : ∃ v : V, v ≠ s := if h : a = s then ⟨b, fun hb ↦ hab (h.trans hb.symm)⟩ else ⟨a, h⟩
    obtain ⟨v, hvs⟩ := hex
    exact ⟨{v}, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvs⟩))⟩
  (Finset.exists_mem_eq_inf' hne G.inCutSize).choose

/-- Every cut returned by `selectBestCut` is a valid `s`-rooted cut and has `inCutSize` at most
every level-`0` singleton cut and every sampled `componentMinCut`. -/
theorem selectBestCut_spec (G : WeightedDigraph V) (s : V) (hcard : 2 ≤ Fintype.card V)
    {L : ℕ} (H : ExpanderHierarchy G L) (r : ℕ)
    (ω : ∀ slot : SampleSlot G s H r, { v : V // v ∈ slot.comp }) :
    (selectBestCut G s hcard H r ω).Nonempty ∧
    s ∉ selectBestCut G s hcard H r ω ∧
    (∀ v : V, v ≠ s → G.inCutSize (selectBestCut G s hcard H r ω) ≤ G.inCutSize {v}) ∧
    (∀ slot : SampleSlot G s H r,
      G.inCutSize (selectBestCut G s hcard H r ω) ≤
        G.inCutSize (componentMinCut G slot.comp (ω slot).1 (ω slot).2)) := by
  let lvl0 : Finset (Finset V) := (Finset.univ.filter fun v : V ↦ v ≠ s).image fun v ↦ {v}
  let lvlPos : Finset (Finset V) :=
    Finset.univ.image fun slot : SampleSlot G s H r ↦
      componentMinCut G slot.comp (ω slot).1 (ω slot).2
  let cands : Finset (Finset V) := lvl0 ∪ lvlPos
  have hne : cands.Nonempty := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
    have hex : ∃ v : V, v ≠ s := if h : a = s then ⟨b, fun hb ↦ hab (h.trans hb.symm)⟩ else ⟨a, h⟩
    obtain ⟨v, hvs⟩ := hex
    exact ⟨{v}, Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvs⟩))⟩
  have hspec := (Finset.exists_mem_eq_inf' hne G.inCutSize).choose_spec
  have hmem : selectBestCut G s hcard H r ω ∈ cands := hspec.1
  have hmin : G.inCutSize (selectBestCut G s hcard H r ω) = cands.inf' hne G.inCutSize :=
    hspec.2.symm
  have hvalid : (selectBestCut G s hcard H r ω).Nonempty ∧ s ∉ selectBestCut G s hcard H r ω := by
    rcases Finset.mem_union.mp hmem with h0 | hp
    · obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp h0
      have hvs : v ≠ s := (Finset.mem_filter.mp hv).2
      rw [← hEq]
      exact ⟨Finset.singleton_nonempty v, by simp [hvs.symm]⟩
    · obtain ⟨slot, _, hEq⟩ := Finset.mem_image.mp hp
      have hmc := componentMinCut_spec G (ω slot).2
      rw [← hEq]
      exact ⟨⟨(ω slot).1, hmc.2.1⟩, fun hs ↦ slot.source_notMem (hmc.1 hs)⟩
  refine ⟨hvalid.1, hvalid.2, fun v hvs ↦ ?_, fun slot ↦ ?_⟩
  · rw [hmin]
    exact Finset.inf'_le G.inCutSize (Finset.mem_union_left _
      (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvs⟩)))
  · rw [hmin]
    exact Finset.inf'_le G.inCutSize (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_univ slot)))

/-- **Algorithm 1 (`alg:apxcut`, `main.tex:378–390`)**: discrete probability distribution
`PMF (Finset V)` over valid `s`-rooted cuts produced by sampling `r` degree-proportional vertices
per level/SCC and taking the minimum contracted `(E^-(C), v)` cut together with level-`0`
singletons. -/
noncomputable def approxRootedMinCutPMF (G : WeightedDigraph V) (s : V)
    (hcard : 2 ≤ Fintype.card V) {L : ℕ} (H : ExpanderHierarchy G L) (r : ℕ) :
    PMF (Finset V) :=
  (Cslib.Probability.PMF.pi fun slot : SampleSlot G s H r ↦
      degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty).map
    (selectBestCut G s hcard H r)

/-- **Algorithm 1 Correctness & Approximation Guarantee (`main.tex:436–441`)**: given any `L`-level
`φ`-expanding hierarchy `H` of `G` (where `s` has no incoming edges and `2 ≤ |V|`),
`approxRootedMinCutPMF G s hcard H r` always outputs a valid `s`-rooted cut and achieves a
`(1 + L / φ)`-approximation to `G.rootedMinCut s` with probability at least `1 - (1 / 2) ^ r`. -/
theorem approxRootedMinCut_of_hierarchy (G : WeightedDigraph V) {s : V}
    (hs_noIn : ∀ u, ¬ G.digraph.Adj u s) (hcard : 2 ≤ Fintype.card V)
    {L : ℕ} {H : ExpanderHierarchy G L} {φ : ℝ} (hexp : H.IsExpanding φ) (r : ℕ) :
    (∀ S ∈ (approxRootedMinCutPMF G s hcard H r).support,
      S.Nonempty ∧ s ∉ S ∧ G.rootedMinCut s ≤ G.inCutSize S) ∧
    1 - (1 / 2 : ℝ) ^ r ≤
      ((approxRootedMinCutPMF G s hcard H r).toOuterMeasure
        { S | S.Nonempty ∧ s ∉ S ∧
          (G.inCutSize S : ℝ) ≤ (1 + (L : ℝ) / φ) * (G.rootedMinCut s : ℝ) }).toReal := by
  let jointP := Cslib.Probability.PMF.pi fun slot : SampleSlot G s H r ↦
    degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty
  let Good : Set (Finset V) :=
    { S | S.Nonempty ∧ s ∉ S ∧
      (G.inCutSize S : ℝ) ≤ (1 + (L : ℝ) / φ) * (G.rootedMinCut s : ℝ) }
  constructor
  · intro S hS
    obtain ⟨ω, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hS
    have hsp := selectBestCut_spec G s hcard H r ω
    exact ⟨hsp.1, hsp.2.1, G.rootedMinCut_le hsp.1 hsp.2.1⟩
  · -- Pull back Good across PMF.map
    have hpull : ((approxRootedMinCutPMF G s hcard H r).toOuterMeasure Good).toReal =
        (jointP.toOuterMeasure (selectBestCut G s hcard H r ⁻¹' Good)).toReal := by
      have h1 : (approxRootedMinCutPMF G s hcard H r).toOuterMeasure Good =
          jointP.toOuterMeasure (selectBestCut G s hcard H r ⁻¹' Good) := by
        unfold approxRootedMinCutPMF
        rw [PMF.toOuterMeasure_map_apply]
      rw [h1]
    rw [hpull]
    -- Fix a minimizer T of rootedMinCut G s and topological SCC orders for each level 0 ≤ i ≤ L
    classical
    obtain ⟨T, hT_ne, hT_ns, hT_val⟩ := G.exists_rootedMinCut (s := s) hcard
    have hex_ord : ∀ i : ℕ, ∃ ord : List (Finset V),
        IsTopologicalSCCOrder (deleteEdges G.digraph (H.aboveEdges i)) ord :=
      fun i ↦ exists_topologicalSCCOrder _
    choose ord hord_all using hex_ord
    have hord : ∀ i ≤ L, IsTopologicalSCCOrder (deleteEdges G.digraph (H.aboveEdges i)) (ord i) :=
      fun i _ ↦ hord_all i
    have hprops := candidateChain_props H hord hT_ne
    -- Consider heavy levels k : Fin L where vol_{E_k}(T_k) > vol_{E_k}(C_k) / 2
    let heavy : Finset (Fin L) := Finset.univ.filter fun k : Fin L ↦
      (G.vol (H.level k) (candidateComp L ord T (k.1 + 1)) : ℝ) / 2 <
        (G.vol (H.level k) (candidateSet L ord T (k.1 + 1)) : ℝ)
    by_cases hheavy : heavy.Nonempty
    · -- Pick the maximum heavy level k*
      obtain ⟨kstar, hkstar_mem, hkstar_max⟩ :=
        Finset.exists_max_image heavy (fun k : Fin L ↦ k.1) hheavy
      have hkstar_heavy :
          (G.vol (H.level kstar) (candidateComp L ord T (kstar.1 + 1)) : ℝ) / 2 <
            (G.vol (H.level kstar) (candidateSet L ord T (kstar.1 + 1)) : ℝ) :=
        (Finset.mem_filter.mp hkstar_mem).2
      have hupper_small : ∀ k : Fin L, kstar.1 + 1 < k.1 + 1 →
          (G.vol (H.level k) (candidateSet L ord T (k.1 + 1)) : ℝ) ≤
            (G.vol (H.level k) (candidateComp L ord T (k.1 + 1)) : ℝ) / 2 := by
        intro k hik
        by_contra hgt
        push Not at hgt
        have hkm : k ∈ heavy := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩
        have hle := hkstar_max k hkm
        omega
      have hcut_kstar := inCutSize_candidate_le hexp hord hT_ne (by omega : kstar.1 + 1 ≤ L)
        hupper_small
      rw [hT_val] at hcut_kstar
      let Cstar := candidateComp L ord T (kstar.1 + 1)
      let Tstar := candidateSet L ord T (kstar.1 + 1)
      have hCstar_scc : Cstar ∈ sccs (deleteEdges G.digraph (H.aboveEdges (kstar.1 + 1))) :=
        hprops.2.2.2.1 (kstar.1 + 1) (by omega)
      have hTstar_sub : Tstar ⊆ Cstar := by
        dsimp only [Tstar, Cstar]
        rw [hprops.2.2.2.2.1 (kstar.1 + 1) (by omega)]
        exact Finset.inter_subset_right
      have hCstar_ns : s ∉ Cstar := by
        intro hsC
        have hs_sing : sccOf (deleteEdges G.digraph (H.aboveEdges (kstar.1 + 1))) s = {s} := by
          rw [← H.levelSCC_eq]
          exact H.levelSCC_source_eq_singleton hs_noIn (kstar.1 + 1)
        have hEq : Cstar = {s} := (sccOf_eq_of_mem_sccs hCstar_scc hsC).symm.trans hs_sing
        obtain ⟨v, hv⟩ := hprops.1 (kstar.1 + 1) (by omega)
        have hvC : v ∈ {s} := hEq ▸ hTstar_sub hv
        have hvs : v = s := Finset.mem_singleton.mp hvC
        exact hT_ns (hvs ▸ hprops.2.2.1 (kstar.1 + 1) (by omega) hv)
      have hvol_pos : 0 < G.vol (H.level kstar) Cstar := by
        by_contra h0
        have hz : G.vol (H.level kstar) Cstar = 0 := Nat.eq_zero_of_not_pos h0
        have hzT : G.vol (H.level kstar) Tstar = 0 :=
          Nat.eq_zero_of_le_zero (hz ▸ G.vol_mono_subset _ hTstar_sub)
        rw [hz, hzT] at hkstar_heavy
        norm_num at hkstar_heavy
      -- Build the r slots for (kstar, Cstar)
      let slotOf (j : Fin r) : SampleSlot G s H r :=
        ⟨kstar, Cstar, hCstar_scc, hCstar_ns, j⟩
      have hslot_inj : Function.Injective slotOf := fun j₁ j₂ h ↦ by
        cases h; rfl
      -- Any ω that hits Tstar on at least one slotOf j lands in Good
      let E_hit : Set (∀ slot : SampleSlot G s H r, { v : V // v ∈ slot.comp }) :=
        { ω | ∃ j : Fin r, (ω (slotOf j)).1 ∈ Tstar }
      have hE_sub : E_hit ⊆ selectBestCut G s hcard H r ⁻¹' Good := by
        rintro ω ⟨j, hj⟩
        have hsp := selectBestCut_spec G s hcard H r ω
        refine ⟨hsp.1, hsp.2.1, ?_⟩
        have h1 : G.inCutSize (selectBestCut G s hcard H r ω) ≤
            G.inCutSize (componentMinCut G Cstar (ω (slotOf j)).1 (ω (slotOf j)).2) :=
          hsp.2.2.2 (slotOf j)
        have h2 : G.inCutSize (componentMinCut G Cstar (ω (slotOf j)).1 (ω (slotOf j)).2) ≤
            G.inCutSize Tstar :=
          (componentMinCut_spec G (ω (slotOf j)).2).2.2 Tstar hTstar_sub hj
        exact (Nat.cast_le.mpr (h1.trans h2)).trans hcut_kstar
      -- Marginalize E_hitᶜ onto the r slots via Fintype.prod_sum
      have hmiss : (jointP.toOuterMeasure E_hitᶜ).toReal ≤ (1 / 2 : ℝ) ^ r := by
        rw [toOuterMeasure_apply_toReal]
        let J : Finset (SampleSlot G s H r) := Finset.univ.image slotOf
        -- Factors outside J sum to 1; factors inside J are ≤ 1/2
        have hout : ∀ slot ∉ J,
            (∑ x : { v : V // v ∈ slot.comp },
              if slot ∈ J ∧ x.1 ∈ Tstar then 0 else
                (degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty x).toReal) = 1 := by
          intro slot hslot
          have h0 : ∀ x : { v : V // v ∈ slot.comp },
              (if slot ∈ J ∧ x.1 ∈ Tstar then 0 else
                (degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty x).toReal) =
              (degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty x).toReal :=
            fun x ↦ by
              by_cases hc : slot ∈ J ∧ x.1 ∈ Tstar
              · exact absurd hc.1 hslot
              · simp [hc]
          simp_rw [h0]
          have htot := (degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty).tsum_coe
          rw [tsum_fintype] at htot
          have htr := congrArg ENNReal.toReal htot
          rw [ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top _ x), ENNReal.toReal_one] at htr
          exact htr
        have hJ_card : J.card = r := by
          rw [Finset.card_image_of_injective _ hslot_inj, Finset.card_univ, Fintype.card_fin]
        have hperJ : ∀ slot ∈ J,
            (∑ x : { v : V // v ∈ slot.comp },
              if slot ∈ J ∧ x.1 ∈ Tstar then 0 else
                (degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty x).toReal) ≤
            (1 / 2 : ℝ) := by
          intro slot hslot
          obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hslot
          have hrew : (∑ x : { v : V // v ∈ Cstar },
                if slotOf j ∈ J ∧ x.1 ∈ Tstar then 0 else
                  (degSamplePMF G (H.level kstar) Cstar (slotOf j).comp_nonempty x).toReal) =
              ∑ x : { v : V // v ∈ Cstar },
                if x.1 ∉ Tstar then
                  (degSamplePMF G (H.level kstar) Cstar (slotOf j).comp_nonempty x).toReal
                else 0 := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            by_cases hx : x.1 ∈ Tstar <;> simp [hslot, hx]
          rw [hrew]
          let p := degSamplePMF G (H.level kstar) Cstar (slotOf j).comp_nonempty
          have hhit := degSamplePMF_hit_prob G (H.level kstar) (slotOf j).comp_nonempty
            hTstar_sub hvol_pos
          have hcompl := toOuterMeasure_toReal_add_compl p
            { x : { v : V // v ∈ Cstar } | x.1 ∈ Tstar }
          have heq : (p.toOuterMeasure { x : { v : V // v ∈ Cstar } | x.1 ∈ Tstar }ᶜ).toReal =
              ∑ x : { v : V // v ∈ Cstar }, if x.1 ∉ Tstar then (p x).toReal else 0 := by
            rw [toOuterMeasure_apply_toReal]
            refine Finset.sum_congr rfl fun x _ ↦ by simp
          have hge : (1 / 2 : ℝ) ≤ (G.vol (H.level kstar) Tstar : ℝ) /
              (G.vol (H.level kstar) Cstar : ℝ) := by
            rw [le_div_iff₀ (Nat.cast_pos.mpr hvol_pos)]
            linarith
          linarith
        have hnnJ : ∀ slot ∈ J, 0 ≤ ∑ x : { v : V // v ∈ slot.comp },
            if slot ∈ J ∧ x.1 ∈ Tstar then 0 else
              (degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty x).toReal := by
          intro slot _
          exact Finset.sum_nonneg fun x _ ↦ by
            split_ifs <;> [exact le_rfl; exact ENNReal.toReal_nonneg]
        calc (∑ a : ∀ slot : SampleSlot G s H r, { v : V // v ∈ slot.comp },
                @ite ℝ (a ∈ E_hitᶜ) (Classical.propDecidable _) (jointP a).toReal 0)
            = ∏ slot : SampleSlot G s H r,
                ∑ x : { v : V // v ∈ slot.comp },
                  if slot ∈ J ∧ x.1 ∈ Tstar then 0 else
                    (degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty x).toReal := by
              rw [Fintype.prod_sum]
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              have hiff : ω ∈ E_hitᶜ ↔
                  ∀ slot : SampleSlot G s H r, ¬ (slot ∈ J ∧ (ω slot).1 ∈ Tstar) := by
                simp only [E_hit, Set.mem_compl_iff, Set.mem_ofPred_eq, not_exists, J,
                  Finset.mem_image, Finset.mem_univ, true_and]
                constructor
                · rintro h slot ⟨⟨j, rfl⟩, hj⟩; exact h j hj
                · intro h j hj; exact h (slotOf j) ⟨⟨j, rfl⟩, hj⟩
              split_ifs with hmem
              · simp only [jointP, Cslib.Probability.PMF.pi_apply, ENNReal.toReal_prod]
                refine Finset.prod_congr rfl fun slot _ ↦ ?_
                have hns := hiff.mp hmem slot
                simp [hns]
              · have hnot : ¬ ∀ slot, ¬ (slot ∈ J ∧ (ω slot).1 ∈ Tstar) :=
                  fun h ↦ hmem (hiff.mpr h)
                push Not at hnot
                obtain ⟨slot₀, hslot₀⟩ := hnot
                symm
                exact Finset.prod_eq_zero (Finset.mem_univ slot₀) (by simp [hslot₀])
          _ = ∏ slot ∈ J, ∑ x : { v : V // v ∈ slot.comp },
                if slot ∈ J ∧ x.1 ∈ Tstar then 0 else
                  (degSamplePMF G (H.level slot.lvl) slot.comp slot.comp_nonempty x).toReal := by
              symm
              exact Finset.prod_subset (Finset.subset_univ J) fun slot _ hnot ↦ hout slot hnot
          _ ≤ ∏ _slot ∈ J, (1 / 2 : ℝ) := Finset.prod_le_prod₀ hnnJ hperJ
          _ = (1 / 2 : ℝ) ^ r := by rw [Finset.prod_const, hJ_card]
      have hadd := toOuterMeasure_toReal_add_compl jointP E_hit
      have hmono := ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := jointP.toOuterMeasure) hE_sub)
      linarith
    · -- No heavy level exists: level 0 singleton T_0 = {v} already achieves (1 + L / φ) · λ!
      have hall_small : ∀ k : Fin L, 0 < k.1 + 1 →
          (G.vol (H.level k) (candidateSet L ord T (k.1 + 1)) : ℝ) ≤
            (G.vol (H.level k) (candidateComp L ord T (k.1 + 1)) : ℝ) / 2 := by
        intro k _; by_contra hgt; push Not at hgt
        exact hheavy ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hgt⟩⟩
      have hcut0 := inCutSize_candidate_le hexp hord hT_ne (Nat.zero_le L) hall_small
      rw [hT_val] at hcut0
      obtain ⟨v, hv0⟩ := hprops.1 0 (Nat.zero_le _)
      have hvC0 : v ∈ candidateComp L ord T 0 := by
        rw [hprops.2.2.2.2.1 0 (Nat.zero_le L)] at hv0; exact (Finset.mem_inter.mp hv0).2
      have hC0_sing : candidateComp L ord T 0 = {v} := by
        rw [← sccOf_eq_of_mem_sccs (hprops.2.2.2.1 0 (Nat.zero_le L)) hvC0, ← H.levelSCC_eq]
        exact H.levelSCC_zero v
      have hT0_eq : candidateSet L ord T 0 = {v} :=
        Finset.Subset.antisymm
          (by rw [hprops.2.2.2.2.1 0 (Nat.zero_le L), hC0_sing]; exact Finset.inter_subset_right)
          (Finset.singleton_subset_iff.mpr hv0)
      have hvs : v ≠ s := fun h ↦ hT_ns (h ▸ hprops.2.2.1 0 (Nat.zero_le _) hv0)
      have huniv : selectBestCut G s hcard H r ⁻¹' Good = Set.univ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_univ, iff_true]
        have hsp := selectBestCut_spec G s hcard H r ω
        refine ⟨hsp.1, hsp.2.1, (Nat.cast_le.mpr (hT0_eq ▸ hsp.2.2.1 v hvs)).trans hcut0⟩
      rw [huniv]
      have h1 : (jointP.toOuterMeasure Set.univ).toReal = 1 := by
        have hcompl := toOuterMeasure_toReal_add_compl jointP Set.univ
        rw [Set.compl_univ, MeasureTheory.measure_empty, ENNReal.toReal_zero, add_zero] at hcompl
        exact hcompl
      have hpow_nn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ r := by positivity
      linarith

/-- **Theorem 1.1 (`thm:cut`, weighted unconditional form, `main.tex:207–211,439–441`)**: for any
weighted digraph `G` on `n ≥ 2` vertices and root `s`, deleting incoming edges to `s` and running
Algorithm 1 on the expander hierarchy of Theorem 3.4 yields a discrete `PMF (Finset V)` outputting
only valid `s`-rooted cuts whose cut size is at most
`(1 + (⌊log₂(n² W)⌋ + 1) / edPhi n W) · λ_s(G)` with probability at least `1 - (1 / 2) ^ r`. -/
theorem approxRootedMinCut_weighted (G : WeightedDigraph V) (s : V)
    (hcard : 2 ≤ Fintype.card V) (r : ℕ) :
    ∃ alg : PMF (Finset V),
      (∀ S ∈ alg.support, S.Nonempty ∧ s ∉ S ∧ G.rootedMinCut s ≤ G.inCutSize S) ∧
      1 - (1 / 2 : ℝ) ^ r ≤
        (alg.toOuterMeasure { S | S.Nonempty ∧ s ∉ S ∧
          (G.inCutSize S : ℝ) ≤
            (1 + ((Nat.log 2 (Fintype.card V * Fintype.card V * G.maxCap) + 1 : ℕ) : ℝ) /
              edPhi (Fintype.card V) G.maxCap) * (G.rootedMinCut s : ℝ) }).toReal := by
  let G' : WeightedDigraph V :=
    { digraph := ⟨fun u v ↦ G.digraph.Adj u v ∧ v ≠ s⟩
      cap := fun u v ↦ if v = s then 0 else G.cap u v
      maxCap := G.maxCap
      loopless := fun v h ↦ G.loopless v h.1
      cap_pos_iff := fun u v ↦ by
        by_cases hvs : v = s
        · simp [hvs]
        · simp [hvs, G.cap_pos_iff u v]
      cap_le := fun u v ↦ by
        by_cases hvs : v = s
        · simp [hvs]
        · simp [hvs, G.cap_le u v] }
  have hG'_noIn : ∀ u, ¬ G'.digraph.Adj u s := fun _ h ↦ h.2 rfl
  have hG'_inCut : ∀ S : Finset V, s ∉ S → G'.inCutSize S = G.inCutSize S := by
    intro S hsS
    rw [G'.inCutSize_eq, G.inCutSize_eq, G'.edgeWeight_eq_sum, G.edgeWeight_eq_sum]
    have hEq : G'.inEdges S = G.inEdges S := by
      ext e
      simp only [WeightedDigraph.mem_inEdges, G']
      exact ⟨fun ⟨⟨h1, _⟩, h2, h3⟩ ↦ ⟨h1, h2, h3⟩,
        fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, fun hs ↦ hsS (hs ▸ h3)⟩, h2, h3⟩⟩
    rw [hEq]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hne : e.2 ≠ s := fun h ↦ hsS (h ▸ ((G.mem_inEdges S e).mp he).2.2)
    simp [G', hne]
  have hG'_minCut : G'.rootedMinCut s = G.rootedMinCut s := by
    apply le_antisymm
    · obtain ⟨T, hTne, hTns, hTval⟩ := G.exists_rootedMinCut (s := s) hcard
      rw [← hTval, ← hG'_inCut T hTns]
      exact G'.rootedMinCut_le hTne hTns
    · obtain ⟨T, hTne, hTns, hTval⟩ := G'.exists_rootedMinCut (s := s) hcard
      rw [← hTval, hG'_inCut T hTns]
      exact G.rootedMinCut_le hTne hTns
  obtain ⟨L, H, _, hL, hexp⟩ := exists_expanderHierarchy G'
  refine ⟨approxRootedMinCutPMF G' s hcard H r, ?_, ?_⟩
  · intro S hS
    have h1 := (approxRootedMinCut_of_hierarchy G' hG'_noIn hcard hexp r).1 S hS
    rw [hG'_minCut, hG'_inCut S h1.2.1] at h1
    exact h1
  · have hprob := (approxRootedMinCut_of_hierarchy G' hG'_noIn hcard hexp r).2
    refine hprob.trans (ENNReal.toReal_mono (toOuterMeasure_ne_top _ _)
      (MeasureTheory.measure_mono fun S hS ↦ ?_))
    obtain ⟨hS1, hS2, hS3⟩ := hS
    rw [hG'_inCut S hS2, hG'_minCut] at hS3
    refine ⟨hS1, hS2, ?_⟩
    have hL_real :
        (L : ℝ) ≤ ((Nat.log 2 (Fintype.card V * Fintype.card V * G.maxCap) + 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hL
    have hdiv : (L : ℝ) / edPhi (Fintype.card V) G.maxCap ≤
        ((Nat.log 2 (Fintype.card V * Fintype.card V * G.maxCap) + 1 : ℕ) : ℝ) /
          edPhi (Fintype.card V) G.maxCap :=
      div_le_div_of_nonneg_right hL_real (le_of_lt (edPhi_pos (Fintype.card V) G.maxCap))
    exact hS3.trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))

/-- **Theorem 1.1 (`thm:cut`, unweighted specialization)**: for any loopless digraph `G` on
`n ≥ 2` vertices and root `s`, there is a discrete `PMF (Finset V)` outputting valid `s`-rooted
cuts achieving an `O(log³ n)`-approximation (`≤ O(log⁵ n)`) with probability `≥ 1 - (1/2)^r`. -/
theorem approxRootedMinCut_unweighted (G : Digraph V) [DecidableRel G.Adj]
    (hloop : ∀ v, ¬ G.Adj v v) (s : V) (hcard : 2 ≤ Fintype.card V) (r : ℕ) :
    ∃ alg : PMF (Finset V),
      (∀ S ∈ alg.support,
        S.Nonempty ∧ s ∉ S ∧
          (WeightedDigraph.unweighted G hloop).rootedMinCut s ≤
            (WeightedDigraph.unweighted G hloop).inCutSize S) ∧
      1 - (1 / 2 : ℝ) ^ r ≤
        (alg.toOuterMeasure { S | S.Nonempty ∧ s ∉ S ∧
          ((WeightedDigraph.unweighted G hloop).inCutSize S : ℝ) ≤
            (1 + ((Nat.log 2 (Fintype.card V * Fintype.card V) + 1 : ℕ) : ℝ) /
              edPhi (Fintype.card V) 1) *
            ((WeightedDigraph.unweighted G hloop).rootedMinCut s : ℝ) }).toReal := by
  have h := approxRootedMinCut_weighted (WeightedDigraph.unweighted G hloop) s hcard r
  simpa [WeightedDigraph.unweighted_maxCap] using h

end Algorithm1

/-! ### Formalization Note 1: Counterexample to Internal-Edge Sampling in Algorithm 1 -/

section FormalizationNote1

/-- Concrete 5-vertex unweighted digraph witnessing Formalization Note 1 (`main.tex:376,384,433`):
source `0`, auxiliary vertex `4`, and strongly connected component `C = {1, 2, 3}` with arcs
`0 → 3`, `0 → 4`, `4 → 3`, `1 → 2`, `2 → 1`, `2 → 3`, `3 → 2`. -/
private def ceDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ v = 3) ∨ (u = 0 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
    (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)

private instance : DecidableRel ceDigraph.Adj := fun u v ↦ by
  unfold ceDigraph; infer_instance

private theorem ceDigraph_loopless (v : Fin 5) : ¬ ceDigraph.Adj v v := by
  fin_cases v <;> decide

private def ceGraph : WeightedDigraph (Fin 5) where
  digraph := ceDigraph
  cap u v := if ceDigraph.Adj u v then 1 else 0
  maxCap := 1
  loopless := ceDigraph_loopless
  cap_pos_iff u v := by by_cases h : ceDigraph.Adj u v <;> simp [h]
  cap_le u v := by by_cases h : ceDigraph.Adj u v <;> simp [h]

/-- **Formalization Note 1 witness (`main.tex:376,384,433`)**: there exist an unweighted digraph
`G` on `Fin 5` (with source `s = 0` having no incoming edges), a valid `φ`-expanding `2`-level
hierarchy `H` of `G` (`φ > 0`), a level-`2` SCC `C = {1, 2, 3} ∈ [G \ E_{>2}]`, and a valid
`s`-rooted subset `T_2 = {3} ⊆ C` such that:
1. `vol_{E_2}(T_2) = vol_{E_2}(C) / 2` (`2 = 4 / 2`, so Claim 4.3's degree-proportional sampling
   hits `T_2` with probability `1/2`),
2. `E_2[C]` is nonempty (`{(1, 2)}`),
3. yet **no edge in `E_2[C]` has an endpoint in `T_2`** (so sampling an endpoint of a uniform
   edge from `E_2[C]` as stated in Algorithm 1 hits `T_2` with probability `0`). -/
theorem counterexample_internal_edge_sampling :
    ∃ (G : WeightedDigraph (Fin 5)) (H : ExpanderHierarchy G 2) (φ : ℝ)
      (C T₂ : Finset (Fin 5)),
      (∀ u, ¬ G.digraph.Adj u 0) ∧
      H.IsExpanding φ ∧
      C ∈ sccs (deleteEdges G.digraph (H.aboveEdges 2)) ∧
      0 ∉ C ∧ T₂.Nonempty ∧ T₂ ⊆ C ∧
      0 < G.vol (H.level ⟨1, by omega⟩) C ∧
      2 * G.vol (H.level ⟨1, by omega⟩) T₂ = G.vol (H.level ⟨1, by omega⟩) C ∧
      (WeightedDigraph.inducedEdges (H.level ⟨1, by omega⟩) C).Nonempty ∧
      ∀ e ∈ WeightedDigraph.inducedEdges (H.level ⟨1, by omega⟩) C, e.1 ∉ T₂ ∧ e.2 ∉ T₂ := by
  let E₁ : Finset (Fin 5 × Fin 5) := ceGraph.edgeFinset
  let E₂ : Finset (Fin 5 × Fin 5) := {(0, 3), (4, 3), (1, 2)}
  have hE₂_sub : E₂ ⊆ ceGraph.edgeFinset := by
    intro e he
    simp only [E₂, Finset.mem_insert, Finset.mem_singleton] at he
    rw [ceGraph.mem_edgeFinset]
    rcases he with rfl | rfl | rfl <;> decide
  let H : ExpanderHierarchy ceGraph 2 :=
    { level := fun i ↦ if i.1 = 0 then E₁ else E₂
      level_subset := fun i ↦ by
        fin_cases i
        · simp [E₁]
        · simpa using hE₂_sub
      cover := fun e he ↦ ⟨⟨0, by omega⟩, by simpa [E₁] using he⟩ }
  -- Every finite weighted digraph has IsCutExpanding on every SCC of any G \ B for ψ = 1 / 100
  have hcut_any : ∀ (E_star B : Finset (Fin 5 × Fin 5)),
      E_star ⊆ ceGraph.edgeFinset →
      ∀ C ∈ sccs (deleteEdges ceGraph.digraph B),
        IsCutExpanding (ceGraph.induced C) (fun v ↦ (ceGraph.deg E_star v.1 : ℝ)) (1 / 100) := by
    intro E_star B hEs C hC
    refine ⟨by norm_num, fun _ ↦ Nat.cast_nonneg _, fun S hS ↦ ?_⟩
    by_cases hS_empty : S = ∅
    · simp [hS_empty]
    · by_cases hS_univ : S = Finset.univ
      · rw [hS_univ] at hS
        have hnn : 0 ≤ ∑ v : { x : Fin 5 // x ∈ C }, (ceGraph.deg E_star v.1 : ℝ) :=
          Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
        have hz : (∑ v : { x : Fin 5 // x ∈ C }, (ceGraph.deg E_star v.1 : ℝ)) = 0 := by linarith
        rw [hS_univ, hz, mul_zero]
        exact le_min (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      · -- Both S and Sᶜ are nonempty in strongly connected ceGraph.induced C, so cuts ≥ 1
        have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS_empty
        have hScne : Sᶜ.Nonempty := by
          rw [Finset.nonempty_iff_ne_empty, ne_eq, Finset.compl_eq_empty_iff]
          exact hS_univ
        have hsc := induced_stronglyConnected (G := ceGraph) (B := B) hC
        obtain ⟨u, hu⟩ := hSne
        obtain ⟨w, hw⟩ := hScne
        have hout_ge1 : 1 ≤ (ceGraph.induced C).outCutSize S := by
          obtain ⟨p, hhead, hlast, harcs⟩ := exists_list_of_reflTransGen (hsc u w)
          obtain ⟨e, he, h1, h2⟩ := exists_mem_pathArcs_boundary (fun x ↦ x ∈ S) hhead hlast hu
            (Finset.mem_compl.mp hw)
          have heOut : e ∈ (ceGraph.induced C).outEdges S :=
            ((ceGraph.induced C).mem_outEdges S e).mpr ⟨harcs e he, h1, h2⟩
          have hcap : 1 ≤ (ceGraph.induced C).cap e.1 e.2 :=
            ((ceGraph.induced C).cap_pos_iff e.1 e.2).mpr (harcs e he)
          rw [(ceGraph.induced C).outCutSize_eq, WeightedDigraph.edgeWeight_eq_sum]
          exact hcap.trans (Finset.single_le_sum (f := fun x ↦ (ceGraph.induced C).cap x.1 x.2)
            (fun _ _ ↦ Nat.zero_le _) heOut)
        have hin_ge1 : 1 ≤ (ceGraph.induced C).inCutSize S := by
          obtain ⟨p, hhead, hlast, harcs⟩ := exists_list_of_reflTransGen (hsc w u)
          obtain ⟨e, he, h1, h2⟩ := exists_mem_pathArcs_boundary (fun x ↦ x ∉ S) hhead hlast
            (Finset.mem_compl.mp hw) (not_not.mpr hu)
          have heIn : e ∈ (ceGraph.induced C).inEdges S :=
            ((ceGraph.induced C).mem_inEdges S e).mpr ⟨harcs e he, h1, not_not.mp h2⟩
          have hcap : 1 ≤ (ceGraph.induced C).cap e.1 e.2 :=
            ((ceGraph.induced C).cap_pos_iff e.1 e.2).mpr (harcs e he)
          rw [(ceGraph.induced C).inCutSize_eq, WeightedDigraph.edgeWeight_eq_sum]
          exact hcap.trans (Finset.single_le_sum (f := fun x ↦ (ceGraph.induced C).cap x.1 x.2)
            (fun _ _ ↦ Nat.zero_le _) heIn)
        have hsum_le : (∑ v ∈ S, (ceGraph.deg E_star v.1 : ℝ)) ≤ 50 := by
          have h1 : (∑ v ∈ S, ceGraph.deg E_star v.1) ≤ ceGraph.vol E_star Finset.univ := by
            calc ∑ v ∈ S, ceGraph.deg E_star v.1
                ≤ ∑ v : { x : Fin 5 // x ∈ C }, ceGraph.deg E_star v.1 :=
                  Finset.sum_le_sum_of_subset (Finset.subset_univ S)
              _ = ceGraph.vol E_star C := by
                  rw [WeightedDigraph.vol_eq_sum]
                  exact Finset.sum_coe_sort C (ceGraph.deg E_star)
              _ ≤ ceGraph.vol E_star Finset.univ :=
                  ceGraph.vol_mono_subset E_star (Finset.subset_univ C)
          have h2 : ceGraph.vol E_star Finset.univ ≤ 50 := by
            rw [ceGraph.vol_univ E_star]
            have h3 := (ceGraph.edgeWeight_mono hEs).trans ceGraph.edgeWeight_edgeFinset_le
            have h4 : ceGraph.maxCap = 1 := rfl
            simp [h4] at h3
            omega
          have h12 : (∑ v ∈ S, ceGraph.deg E_star v.1) ≤ 50 := h1.trans h2
          rw [← Nat.cast_sum]
          exact_mod_cast h12
        have hmin1 : (1 : ℝ) ≤ min ((ceGraph.induced C).outCutSize S : ℝ)
            ((ceGraph.induced C).inCutSize S : ℝ) :=
          le_min (by exact_mod_cast hout_ge1) (by exact_mod_cast hin_ge1)
        linarith
  let φ : ℝ := (1 / 100 : ℝ) / (36 * Real.log (1 + (Fintype.card (Fin 5) : ℝ)) + 16)
  have hexp : H.IsExpanding φ := by
    rw [ExpanderHierarchy.isExpanding_iff]
    have hlog : 0 ≤ Real.log (1 + (Fintype.card (Fin 5) : ℝ)) :=
      Real.log_nonneg (by simp)
    refine ⟨div_pos (by norm_num) (by linarith), fun i ↦ ?_⟩
    exact flowExpanding_of_scc_cutExpanding
      (hcut_any (H.level i) (H.aboveEdges (i.1 + 1)) (H.level_subset i)) (by norm_num)
  let C : Finset (Fin 5) := {1, 2, 3}
  let T₂ : Finset (Fin 5) := {3}
  have hC_scc : C ∈ sccs (deleteEdges ceGraph.digraph (H.aboveEdges 2)) := by
    rw [H.aboveEdges_top, deleteEdges_empty, mem_sccs_iff]
    refine ⟨1, ?_⟩
    have h12 : Relation.ReflTransGen ceGraph.digraph.Adj 1 2 :=
      Relation.ReflTransGen.single (by decide)
    have h21 : Relation.ReflTransGen ceGraph.digraph.Adj 2 1 :=
      Relation.ReflTransGen.single (by decide)
    have h23 : Relation.ReflTransGen ceGraph.digraph.Adj 2 3 :=
      Relation.ReflTransGen.single (by decide)
    have h32 : Relation.ReflTransGen ceGraph.digraph.Adj 3 2 :=
      Relation.ReflTransGen.single (by decide)
    have hno0 : ∀ u, ¬ ceGraph.digraph.Adj u 0 := fun u ↦ by fin_cases u <;> decide
    ext x
    rw [mem_sccOf_iff, sameSCC_iff]
    fin_cases x
    · constructor
      · intro h
        rcases Relation.ReflTransGen.cases_tail h.1 with hEq | ⟨u, _, hu0⟩
        · exact absurd hEq (by decide)
        · exact absurd hu0 (hno0 u)
      · intro h; exact absurd h (by decide)
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨.refl, .refl⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨h12, h21⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨h12.trans h23, h32.trans h21⟩⟩
    · constructor
      · intro h
        rcases Relation.ReflTransGen.cases_tail h.1 with hEq | ⟨u, h1u, hu4⟩
        · exact absurd hEq (by decide)
        · have hu0 : u = 0 := by fin_cases u <;> first | rfl | exact absurd hu4 (by decide)
          subst hu0
          rcases Relation.ReflTransGen.cases_tail h1u with hEq | ⟨w, _, hw0⟩
          · exact absurd hEq (by decide)
          · exact absurd hw0 (hno0 w)
      · intro h; exact absurd h (by decide)
  have hL2 : H.level ⟨1, by omega⟩ = E₂ := by simp [H]
  have hdeg_eval : ∀ v : Fin 5,
      ceGraph.deg E₂ v =
        (∑ e ∈ E₂.filter (fun e ↦ e.1 = v), ceGraph.cap e.1 e.2) +
        (∑ e ∈ E₂.filter (fun e ↦ e.2 = v), ceGraph.cap e.1 e.2) := by
    intro v
    rw [ceGraph.deg_eq, ceGraph.outDeg_eq, ceGraph.inDeg_eq,
      ceGraph.edgeWeight_eq_sum, ceGraph.edgeWeight_eq_sum]
    congr 1
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp
    · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext e; simp
  have hvol_T2 : ceGraph.vol E₂ T₂ = 2 := by
    rw [ceGraph.vol_eq_sum]
    simp only [T₂, Finset.sum_singleton, hdeg_eval]
    decide
  have hvol_C : ceGraph.vol E₂ C = 4 := by
    rw [ceGraph.vol_eq_sum]
    simp only [C, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      Fin.reduceEq, or_self, not_false_eq_true, hdeg_eval]
    decide
  have hind : WeightedDigraph.inducedEdges E₂ C = {(1, 2)} := by
    ext e
    simp only [WeightedDigraph.mem_inducedEdges, E₂, C, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, h1, h2⟩ <;> first | rfl | exact absurd h1 (by decide)
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), by decide, by decide⟩
  refine ⟨ceGraph, H, φ, C, T₂, fun u ↦ by fin_cases u <;> decide, hexp, hC_scc,
    by decide, ⟨3, by decide⟩, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hL2, hvol_C]; omega
  · rw [hL2, hvol_T2, hvol_C]
  · rw [hL2, hind]; exact Finset.singleton_nonempty _
  · intro e he
    rw [hL2, hind, Finset.mem_singleton] at he
    subst he
    decide

end FormalizationNote1

end Papers.arxiv_2512_05300
