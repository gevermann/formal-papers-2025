module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Flores, Elisenda Molina, Juan
   Tejada, "Measuring leadership and productivity in an organisational structure",
   arXiv:2508.00181, https://arxiv.org/abs/2508.00181v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00181.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
# Computational Algorithms for the Average Forest Measure

This module formalizes Section 6 of Flores–Molina–Tejada (`arXiv:2508.00181`), proving correctness
and unbiasedness of the three algorithms computing and estimating the Average Forest leadership
measure:

1. **Algorithm 1 (`\label{alg:F_sampling}`, L1186–1197)**:
   `MultiParentChoice D` (parent choices on vertices with `1 < D.inDegree j`) and
   `ofMultiParentChoice D c` (retaining all unique-parent arcs with `D.inDegree v = 1` and adding
   the chosen arcs for multi-parent vertices), together with the canonical bijection
   `multiParentChoiceEquivMaximalOutForestFinset` onto `D.maximalSpanningOutForestFinset` and
   exact pushforward of the uniform distribution (`avg_multiParentChoice_eq_avg`).
2. **Algorithm 2 (`\label{alg:mc_calculus}`, L1205–1224)**:
   Iterative sink-peeling (`sinksOn`, `peelStep`, `peelRemaining`, `peelLayer`) and bottom-up
   team-coalition evaluation (`alg2State`, `alg2MarginalContrib`), proving termination within
   `Fintype.card N` rounds (`peelRemaining_card_univ_eq_empty`) and exact equality
   `(alg2State F v t).2.2 i = marginalContribVec F v i` for every finite acyclic digraph `F`.
3. **Algorithm 3 (`\label{alg:AF_estimation}`, L1237–1283)**:
   Monte Carlo sample estimator `algAFEstimate`, exact recovery of `averageForest` when enumerating
   all multi-parent choices (`algAFEstimate_exact_of_equiv`, L1235), and unbiasedness under i.i.d.
   uniform sampling over `MultiParentChoice D` (`algAFEstimate_unbiased`).

## Main declarations

- `Papers.arxiv_2508_00181.MultiParentChoice`,
  `Papers.arxiv_2508_00181.ofMultiParentChoice`,
  `Papers.arxiv_2508_00181.ofMultiParentChoice_le`,
  `Papers.arxiv_2508_00181.ofMultiParentChoice_mem_maximalSpanningOutForestFinset`,
  `Papers.arxiv_2508_00181.multiParentChoiceEquivMaximalOutForestFinset`,
  `Papers.arxiv_2508_00181.card_multiParentChoice_eq`,
  `Papers.arxiv_2508_00181.avg_multiParentChoice_eq_avg`
- `Papers.arxiv_2508_00181.sinksOn`,
  `Papers.arxiv_2508_00181.peelStep`,
  `Papers.arxiv_2508_00181.peelRemaining`,
  `Papers.arxiv_2508_00181.peelLayer`,
  `Papers.arxiv_2508_00181.peelRemaining_card_univ_eq_empty`,
  `Papers.arxiv_2508_00181.alg2State`,
  `Papers.arxiv_2508_00181.alg2MarginalContrib`,
  `Papers.arxiv_2508_00181.alg2MarginalContrib_eq`
- `Papers.arxiv_2508_00181.algAFEstimate`,
  `Papers.arxiv_2508_00181.algAFEstimate_eq_sample_avg`,
  `Papers.arxiv_2508_00181.algAFEstimate_exact_of_equiv`,
  `Papers.arxiv_2508_00181.algAFEstimate_unbiased`

## Source correspondence

Anchored to `Productivity.tex` (`arXiv:2508.00181`, Section 6):

- `\label{alg:F_sampling}` (L1186–1197): `MultiParentChoice`, `ofMultiParentChoice`,
  `multiParentChoiceEquivMaximalOutForestFinset`, `avg_multiParentChoice_eq_avg`.
- `\label{alg:mc_calculus}` (L1205–1224): `sinksOn`, `peelStep`, `peelRemaining`, `peelLayer`,
  `peelRemaining_card_univ_eq_empty`, `alg2State`, `alg2MarginalContrib`,
  `alg2MarginalContrib_eq`.
- `\label{alg:AF_estimation}` / `\label{alg_AFV_estimation}` (L1235–1283): `algAFEstimate`,
  `algAFEstimate_eq_sample_avg`, `algAFEstimate_exact_of_equiv`, `algAFEstimate_unbiased`.

## Formalization Notes

1. **Algorithm 2 while-loop condition (L1211)**: literally written `\WHILE{no nodes remain in N}`
   (meaning `while nodes remain in N`, i.e., `peelRemaining F t ≠ ∅`).
2. **Algorithm 3 sink-decrement update (L1272–1277)**: the inner `for all` loop visits nodes with
   `num_dependent_teams(i) = 0` but omits updating `num_dependent_teams(parent)` upon completion
   and evaluating `i`'s marginal contribution only once when `i` becomes a sink of `F'`
   (`i ∈ peelLayer F t`), as carried out explicitly in `alg2State`.
-/

@[expose] public section

namespace Papers.arxiv_2508_00181

open Digraph Finset Relation GameTheory

section Algorithm1

variable {N : Type*} [Fintype N]

/-- The finite set of vertices in `D` with more than one incoming arc (`1 < D.inDegree j`). -/
noncomputable def multiParentFinset (D : Digraph N) : Finset N :=
  @Finset.filter N (fun j ↦ 1 < D.inDegree j) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `multiParentFinset`. -/
theorem multiParentFinset_def (D : Digraph N) :
    multiParentFinset D =
      @Finset.filter N (fun j ↦ 1 < D.inDegree j) (Classical.decPred _) Finset.univ :=
  rfl

/-- Membership characterization for `multiParentFinset`. -/
@[simp, grind =] theorem mem_multiParentFinset {D : Digraph N} {j : N} :
    j ∈ multiParentFinset D ↔ 1 < D.inDegree j := by
  simp [multiParentFinset_def]

/-- Dependent parent choice assigning an incoming neighbor to each multi-parent vertex
`j ∈ multiParentFinset D` (`1 < D.inDegree j`). -/
abbrev MultiParentChoice (D : Digraph N) :=
  ∀ j : multiParentFinset D, D.inNeighborsFinset j.1

/-- The partial subdigraph determined by a multi-parent choice `c`: all incoming arcs at
unique-parent vertices (`D.inDegree v = 1`) together with the chosen incoming arc `(u, v)` at
each multi-parent vertex (`1 < D.inDegree v`). -/
noncomputable def ofMultiParentChoice (D : Digraph N) (c : MultiParentChoice D) : Digraph N where
  Adj u v :=
    (D.Adj u v ∧ D.inDegree v = 1) ∨
      (∃ hv : v ∈ multiParentFinset D, (c ⟨v, hv⟩).1 = u)

/-- Definitional unfolding of `ofMultiParentChoice`. -/
theorem ofMultiParentChoice_def (D : Digraph N) (c : MultiParentChoice D) :
    ofMultiParentChoice D c =
      ⟨fun u v ↦
        (D.Adj u v ∧ D.inDegree v = 1) ∨
          (∃ hv : v ∈ multiParentFinset D, (c ⟨v, hv⟩).1 = u)⟩ :=
  rfl

/-- Adjacency characterization for `ofMultiParentChoice`. -/
@[simp, grind =] theorem ofMultiParentChoice_adj (D : Digraph N) (c : MultiParentChoice D)
    (u v : N) :
    (ofMultiParentChoice D c).Adj u v ↔
      (D.Adj u v ∧ D.inDegree v = 1) ∨
        (∃ hv : v ∈ multiParentFinset D, (c ⟨v, hv⟩).1 = u) :=
  Iff.rfl

/-- Every subdigraph `ofMultiParentChoice D c` is a partial subdigraph of `D`. -/
theorem ofMultiParentChoice_le (D : Digraph N) (c : MultiParentChoice D) :
    ofMultiParentChoice D c ≤ D := by
  intro u v huv
  rcases huv with ⟨huvD, _⟩ | ⟨hv, rfl⟩
  · exact huvD
  · exact mem_inNeighborsFinset.mp (c ⟨v, hv⟩).2

private lemma exists_mem_inNeighborsFinset_of_mem_nonSourceFinset {D : Digraph N} {v : N}
    (hv : v ∈ D.nonSourceFinset) : (D.inNeighborsFinset v).Nonempty := by
  have hv_ns : ¬ D.IsSource v := mem_nonSourceFinset.mp hv
  by_contra hnone
  rw [Finset.not_nonempty_iff_eq_empty] at hnone
  apply hv_ns
  intro u huv
  have hmem : u ∈ D.inNeighborsFinset v := mem_inNeighborsFinset.mpr huv
  rw [hnone] at hmem
  exact Finset.notMem_empty u hmem

private lemma one_le_inDegree_of_mem_nonSourceFinset {D : Digraph N} {v : N}
    (hv : v ∈ D.nonSourceFinset) : 1 ≤ D.inDegree v := by
  rw [← card_inNeighborsFinset]
  exact Finset.card_pos.mpr (exists_mem_inNeighborsFinset_of_mem_nonSourceFinset hv)

private lemma eq_of_inDegree_eq_one {D : Digraph N} {v u₁ u₂ : N} (h1 : D.inDegree v = 1)
    (hu₁ : u₁ ∈ D.inNeighborsFinset v) (hu₂ : u₂ ∈ D.inNeighborsFinset v) : u₁ = u₂ := by
  have hle : (D.inNeighborsFinset v).card ≤ 1 := by
    rw [card_inNeighborsFinset, h1]
  exact Finset.card_le_one.mp hle u₁ hu₁ u₂ hu₂

/-- Canonical equivalence between multi-parent choices `MultiParentChoice D` and full non-source
parent choices `∀ v : D.nonSourceFinset, D.inNeighborsFinset v.1`. -/
noncomputable def multiParentChoiceEquivPi (D : Digraph N) :
    MultiParentChoice D ≃ ∀ v : D.nonSourceFinset, D.inNeighborsFinset v.1 where
  toFun c v :=
    if hv : 1 < D.inDegree v.1 then c ⟨v.1, mem_multiParentFinset.mpr hv⟩
    else
      let hne : ∃ u : N, u ∈ D.inNeighborsFinset v.1 := by
        by_contra hnone
        push Not at hnone
        exact mem_nonSourceFinset.mp v.2 fun u hu ↦ hnone u (mem_inNeighborsFinset.mpr hu)
      ⟨Classical.choose hne, Classical.choose_spec hne⟩
  invFun f j := f ⟨j.1, by
    rw [mem_nonSourceFinset]
    intro hs
    have h0 : D.inDegree j.1 = 0 := by
      rw [← card_inNeighborsFinset, Finset.card_eq_zero]
      ext u
      simp only [mem_inNeighborsFinset, Finset.notMem_empty, iff_false]
      exact hs u
    have hgt : 1 < D.inDegree j.1 := mem_multiParentFinset.mp j.2
    omega⟩
  left_inv c := by
    ext j
    have hj : 1 < D.inDegree j.1 := mem_multiParentFinset.mp j.2
    simp [hj]
  right_inv f := by
    ext v
    by_cases hv : 1 < D.inDegree v.1
    · simp [hv]
    · have hge : 1 ≤ D.inDegree v.1 := one_le_inDegree_of_mem_nonSourceFinset v.2
      have h1 : D.inDegree v.1 = 1 := by omega
      simp only [hv, ↓reduceDIte]
      have hle : (D.inNeighborsFinset v.1).card ≤ 1 := by
        rw [card_inNeighborsFinset, h1]
      exact Finset.card_le_one.mp hle _ (Classical.choose_spec _) _ (f v).2

private lemma ofParentChoice_multiParentChoiceEquivPi_eq (D : Digraph N) (c : MultiParentChoice D) :
    D.ofParentChoice (D.parentChoiceEquivPi.symm (multiParentChoiceEquivPi D c)) =
      ofMultiParentChoice D c := by
  ext u v
  rw [ofParentChoice_adj, ofMultiParentChoice_adj]
  constructor
  · rintro ⟨hv, hu⟩
    have hv_mem : v ∈ D.nonSourceFinset := mem_nonSourceFinset.mpr hv
    have hge : 1 ≤ D.inDegree v := one_le_inDegree_of_mem_nonSourceFinset hv_mem
    rw [parentChoiceEquivPi_symm_apply] at hu
    by_cases hgt : 1 < D.inDegree v
    · right
      refine ⟨mem_multiParentFinset.mpr hgt, ?_⟩
      simpa [multiParentChoiceEquivPi, hgt] using hu
    · left
      have h1 : D.inDegree v = 1 := by omega
      refine ⟨?_, h1⟩
      have hmem :
          (multiParentChoiceEquivPi D c ⟨v, mem_nonSourceFinset.mpr hv⟩).1 ∈
            D.inNeighborsFinset v :=
        (multiParentChoiceEquivPi D c ⟨v, mem_nonSourceFinset.mpr hv⟩).2
      rw [hu] at hmem
      exact mem_inNeighborsFinset.mp hmem
  · rintro (⟨huv, h1⟩ | ⟨hv_mp, hu⟩)
    · have hv_ns : ¬ D.IsSource v := fun hs ↦ hs u huv
      have hnot : ¬ 1 < D.inDegree v := by omega
      refine ⟨hv_ns, ?_⟩
      rw [parentChoiceEquivPi_symm_apply]
      have hmem :
          (multiParentChoiceEquivPi D c ⟨v, mem_nonSourceFinset.mpr hv_ns⟩).1 ∈
            D.inNeighborsFinset v :=
        (multiParentChoiceEquivPi D c ⟨v, mem_nonSourceFinset.mpr hv_ns⟩).2
      exact eq_of_inDegree_eq_one h1 hmem (mem_inNeighborsFinset.mpr huv)
    · have hgt : 1 < D.inDegree v := mem_multiParentFinset.mp hv_mp
      have hv_ns : ¬ D.IsSource v := by
        intro hs
        have h0 : D.inDegree v = 0 := by
          rw [← card_inNeighborsFinset, Finset.card_eq_zero]
          ext w
          simp only [mem_inNeighborsFinset, Finset.notMem_empty, iff_false]
          exact hs w
        omega
      refine ⟨hv_ns, ?_⟩
      rw [parentChoiceEquivPi_symm_apply]
      simpa [multiParentChoiceEquivPi, hgt] using hu

/-- On any finite acyclic digraph `D`, `ofMultiParentChoice D c` belongs to
`D.maximalSpanningOutForestFinset`. -/
theorem ofMultiParentChoice_mem_maximalSpanningOutForestFinset {D : Digraph N} (hD : D.IsAcyclic)
    (c : MultiParentChoice D) :
    ofMultiParentChoice D c ∈ D.maximalSpanningOutForestFinset := by
  rw [← ofParentChoice_multiParentChoiceEquivPi_eq D c]
  exact (hD.maximalOutForestFinsetEquivPi.symm (multiParentChoiceEquivPi D c)).2

/-- Canonical bijection between multi-parent choices `MultiParentChoice D` and
`D.maximalSpanningOutForestFinset` for any finite acyclic digraph `D`. -/
noncomputable def multiParentChoiceEquivMaximalOutForestFinset {D : Digraph N} (hD : D.IsAcyclic) :
    MultiParentChoice D ≃ D.maximalSpanningOutForestFinset :=
  (multiParentChoiceEquivPi D).trans hD.maximalOutForestFinsetEquivPi.symm

@[simp] theorem multiParentChoiceEquivMaximalOutForestFinset_val {D : Digraph N}
    (hD : D.IsAcyclic) (c : MultiParentChoice D) :
    (multiParentChoiceEquivMaximalOutForestFinset hD c).1 = ofMultiParentChoice D c :=
  ofParentChoice_multiParentChoiceEquivPi_eq D c

/-- `MultiParentChoice D` has the same cardinality as `D.maximalSpanningOutForestFinset` (and is
nonempty) for any acyclic digraph `D`. -/
theorem card_multiParentChoice_eq [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) :
    Fintype.card (MultiParentChoice D) = D.maximalSpanningOutForestFinset.card := by
  rw [← Fintype.card_coe]
  exact Fintype.card_congr (multiParentChoiceEquivMaximalOutForestFinset hD)

/-- Cardinality of `MultiParentChoice D` is strictly positive when `D` is acyclic. -/
theorem card_multiParentChoice_pos [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) :
    0 < Fintype.card (MultiParentChoice D) := by
  rw [card_multiParentChoice_eq hD]
  exact hD.nonempty_maximalSpanningOutForestFinset.card_pos

/-- Any sum over `MultiParentChoice D` equals the corresponding sum over
`D.maximalSpanningOutForestFinset`. -/
theorem sum_multiParentChoice_eq_sum_maximalSpanningOutForestFinset [DecidableEq N]
    {β : Type*} [AddCommMonoid β] {D : Digraph N} (hD : D.IsAcyclic) (f : Digraph N → β) :
    ∑ c : MultiParentChoice D, f (ofMultiParentChoice D c) =
      ∑ F ∈ D.maximalSpanningOutForestFinset, f F := by
  rw [← Finset.sum_coe_sort D.maximalSpanningOutForestFinset f]
  exact Fintype.sum_equiv (multiParentChoiceEquivMaximalOutForestFinset hD)
    (fun c ↦ f (ofMultiParentChoice D c)) (fun F ↦ f F.1) fun c ↦ by
      simp

/-- Uniform averaging over `MultiParentChoice D` equals uniform averaging over
`D.maximalSpanningOutForestFinset`. -/
theorem avg_multiParentChoice_eq_avg [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic)
    (f : Digraph N → ℝ) :
    (Fintype.card (MultiParentChoice D) : ℝ)⁻¹ *
        ∑ c : MultiParentChoice D, f (ofMultiParentChoice D c) =
      (D.maximalSpanningOutForestFinset.card : ℝ)⁻¹ *
        ∑ F ∈ D.maximalSpanningOutForestFinset, f F := by
  rw [card_multiParentChoice_eq hD,
    sum_multiParentChoice_eq_sum_maximalSpanningOutForestFinset hD f]

end Algorithm1

section Algorithm2

variable {N : Type*}

/-- The finset of sink vertices of `F` restricted to a remaining vertex set `R`. -/
noncomputable def sinksOn (F : Digraph N) (R : Finset N) : Finset N :=
  @Finset.filter N (fun i ↦ ∀ j ∈ R, ¬ F.Adj i j) (Classical.decPred _) R

/-- Definitional unfolding of `sinksOn`. -/
theorem sinksOn_def (F : Digraph N) (R : Finset N) :
    sinksOn F R = @Finset.filter N (fun i ↦ ∀ j ∈ R, ¬ F.Adj i j) (Classical.decPred _) R :=
  rfl

/-- Membership characterization for `sinksOn`. -/
@[simp, grind =] theorem mem_sinksOn {F : Digraph N} {R : Finset N} {i : N} :
    i ∈ sinksOn F R ↔ i ∈ R ∧ ∀ j ∈ R, ¬ F.Adj i j := by
  simp [sinksOn_def]

/-- `sinksOn F R ⊆ R`. -/
theorem sinksOn_subset (F : Digraph N) (R : Finset N) : sinksOn F R ⊆ R :=
  fun _ hi ↦ (mem_sinksOn.mp hi).1

/-- One sink-peeling elimination step `R \ sinksOn F R` removing all sinks of `F` restricted to
`R`. -/
noncomputable def peelStep [DecidableEq N] (F : Digraph N) (R : Finset N) : Finset N :=
  R \ sinksOn F R

/-- Definitional unfolding of `peelStep`. -/
theorem peelStep_def [DecidableEq N] (F : Digraph N) (R : Finset N) :
    peelStep F R = R \ sinksOn F R := rfl

/-- In a finite acyclic digraph `F`, every nonempty subset `R` of vertices has at least one sink
in `F|_R`. -/
theorem exists_mem_sinksOn_of_nonempty [Finite N] {F : Digraph N} (hF : F.IsAcyclic) {R : Finset N}
    (hR : R.Nonempty) : (sinksOn F R).Nonempty := by
  have hrev : ∀ ⦃a b : N⦄, TransGen (fun j i ↦ F.Adj i j) a b → TransGen F.Adj b a := by
    intro a b hab
    induction hab with
    | single h => exact .single h
    | tail _ h ih => exact TransGen.head h ih
  have hwf : WellFounded (TransGen (fun j i ↦ F.Adj i j)) :=
    @Finite.wellFounded_of_trans_of_irrefl N _ (TransGen fun j i ↦ F.Adj i j)
      ⟨fun _ _ _ ↦ TransGen.trans⟩ ⟨fun x hx ↦ hF x (hrev hx)⟩
  obtain ⟨m, hmR, hmin⟩ := hwf.has_min (R : Set N) hR
  refine ⟨m, mem_sinksOn.mpr ⟨hmR, fun j hjR hmj ↦ hmin j hjR (.single hmj)⟩⟩

section PeelIteration

variable [Fintype N]

/-- The remaining unprocessed vertices after `t` sink-peeling rounds starting from `Finset.univ`. -/
noncomputable def peelRemaining [DecidableEq N] (F : Digraph N) : ℕ → Finset N
  | 0 => Finset.univ
  | t + 1 => peelStep F (peelRemaining F t)

/-- The vertices peeled at round `t`: `sinksOn F (peelRemaining F t)`. -/
noncomputable def peelLayer [DecidableEq N] (F : Digraph N) (t : ℕ) : Finset N :=
  sinksOn F (peelRemaining F t)

private lemma peelRemaining_card_le [DecidableEq N] {F : Digraph N} (hF : F.IsAcyclic) (t : ℕ) :
    (peelRemaining F t).card ≤ Fintype.card N - t := by
  induction t with
  | zero =>
    simp [peelRemaining, Finset.card_univ]
  | succ t ih =>
    by_cases hne : (peelRemaining F t).Nonempty
    · obtain ⟨s, hs⟩ := exists_mem_sinksOn_of_nonempty hF hne
      have hss : (sinksOn F (peelRemaining F t)).Nonempty := ⟨s, hs⟩
      have hsub : sinksOn F (peelRemaining F t) ⊆ peelRemaining F t :=
        sinksOn_subset F _
      have hcard :
          (peelRemaining F (t + 1)).card =
            (peelRemaining F t).card - (sinksOn F (peelRemaining F t)).card := by
        rw [peelRemaining, peelStep_def, Finset.card_sdiff_of_subset hsub]
      have hpos : 0 < (sinksOn F (peelRemaining F t)).card := hss.card_pos
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      simp [peelRemaining, peelStep_def, hne]

/-- Termination of iterative sink peeling: after at most `Fintype.card N` rounds on a finite
acyclic digraph, no remaining vertices left (`peelRemaining F (Fintype.card N) = ∅`). -/
theorem peelRemaining_card_univ_eq_empty [DecidableEq N] {F : Digraph N} (hF : F.IsAcyclic) :
    peelRemaining F (Fintype.card N) = ∅ := by
  have hle := peelRemaining_card_le hF (Fintype.card N)
  rw [Nat.sub_self, Nat.le_zero, Finset.card_eq_zero] at hle
  exact hle

/-- Bottom-up evaluation state after `t` sink-peeling rounds, tracking each vertex's accumulated
subordinate team, team worth, and marginal contribution. -/
noncomputable def alg2State [DecidableEq N] (F : Digraph N) (v : TuGame N ℝ) :
    ℕ → (N → Finset N) × (N → ℝ) × (N → ℝ)
  | 0 => (fun i ↦ {i}, fun i ↦ v {i}, fun _ ↦ 0)
  | t + 1 =>
    let st := alg2State F v t
    ( fun i ↦ if i ∈ peelLayer F t then insert i ((F.outNeighborsFinset i).biUnion st.1)
        else st.1 i
    , fun i ↦ if i ∈ peelLayer F t then v (insert i ((F.outNeighborsFinset i).biUnion st.1))
        else st.2.1 i
    , fun i ↦ if i ∈ peelLayer F t then
          v (insert i ((F.outNeighborsFinset i).biUnion st.1)) -
            ∑ j ∈ F.outNeighborsFinset i, st.2.1 j
        else st.2.2 i )

/-- Bottom-up sink-peeling marginal contribution output for agent `i` after `Fintype.card N`
rounds. -/
noncomputable def alg2MarginalContrib [DecidableEq N] (F : Digraph N) (v : TuGame N ℝ) (i : N) :
    ℝ :=
  (alg2State F v (Fintype.card N)).2.2 i

private lemma insert_biUnion_outNeighbor_closedSuccessors (F : Digraph N) (i : N) [DecidableEq N] :
    insert i ((F.outNeighborsFinset i).biUnion F.closedSuccessorsFinset) =
      F.closedSuccessorsFinset i := by
  ext x
  simp only [Finset.mem_insert, Finset.mem_biUnion, mem_outNeighborsFinset,
    mem_closedSuccessorsFinset]
  constructor
  · rintro (rfl | ⟨j, hij, hjx⟩)
    · exact .refl
    · exact .head hij hjx
  · intro hix
    rcases reflTransGen_iff_eq_or_transGen.mp hix with rfl | htr
    · exact .inl rfl
    · obtain ⟨j, hij, hjx⟩ := TransGen.head'_iff.mp htr
      exact .inr ⟨j, hij, hjx⟩

private lemma alg2State_spec [DecidableEq N] (F : Digraph N) (v : TuGame N ℝ) (t : ℕ) :
    ∀ i ∉ peelRemaining F t,
      (alg2State F v t).1 i = F.closedSuccessorsFinset i ∧
        (alg2State F v t).2.1 i = v (F.closedSuccessorsFinset i) ∧
        (alg2State F v t).2.2 i = marginalContribVec F v i := by
  induction t with
  | zero =>
    intro i hi
    simp [peelRemaining] at hi
  | succ t ih =>
    intro i hi
    rw [peelRemaining, peelStep_def, Finset.mem_sdiff, not_and_or, not_not] at hi
    rcases hi with hi_not | hi_layer
    · have hi_not_layer : i ∉ peelLayer F t := fun h ↦ hi_not (sinksOn_subset F _ h)
      obtain ⟨h1, h2, h3⟩ := ih i hi_not
      simp only [alg2State, hi_not_layer, ↓reduceIte]
      exact ⟨h1, h2, h3⟩
    · have hlayer : i ∈ peelLayer F t := hi_layer
      have hne_out : ∀ j ∈ F.outNeighborsFinset i, j ∉ peelRemaining F t := by
        intro j hj hjR
        have hs := (mem_sinksOn.mp hi_layer).2 j hjR
        exact hs (mem_outNeighborsFinset.mp hj)
      have hbi : (F.outNeighborsFinset i).biUnion (alg2State F v t).1 =
          (F.outNeighborsFinset i).biUnion F.closedSuccessorsFinset :=
        Finset.biUnion_congr rfl fun j hj ↦ (ih j (hne_out j hj)).1
      have hsum : ∑ j ∈ F.outNeighborsFinset i, (alg2State F v t).2.1 j =
          ∑ j ∈ F.outNeighborsFinset i, v (F.closedSuccessorsFinset j) :=
        Finset.sum_congr rfl fun j hj ↦ (ih j (hne_out j hj)).2.1
      have hteam : insert i ((F.outNeighborsFinset i).biUnion (alg2State F v t).1) =
          F.closedSuccessorsFinset i := by
        rw [hbi, insert_biUnion_outNeighbor_closedSuccessors]
      simp only [alg2State, hlayer, ↓reduceIte]
      exact ⟨hteam, by rw [hteam], by rw [hteam, hsum, marginalContribVec_def]⟩

/-- For every finite acyclic digraph `F`, TU game `v`, and agent `i`, bottom-up sink peeling
computes `marginalContribVec F v i` (`alg2MarginalContrib F v i = marginalContribVec F v i`). -/
theorem alg2MarginalContrib_eq [DecidableEq N] {F : Digraph N} (hF : F.IsAcyclic) (v : TuGame N ℝ)
    (i : N) :
    alg2MarginalContrib F v i = marginalContribVec F v i := by
  have hi : i ∉ peelRemaining F (Fintype.card N) := by
    rw [peelRemaining_card_univ_eq_empty hF]
    exact Finset.notMem_empty i
  exact (alg2State_spec F v (Fintype.card N) i hi).2.2

end PeelIteration

end Algorithm2

section Algorithm3

variable {N : Type*} [Fintype N]

/-- Sample estimator for the Average Forest measure over `k` multi-parent choices `samples`,
evaluating each induced out-forest via `alg2MarginalContrib` and averaging across the `k` draws. -/
noncomputable def algAFEstimate [DecidableEq N] (D : Digraph N) (v : TuGame N ℝ) {k : ℕ}
    (samples : Fin k → MultiParentChoice D) (i : N) : ℝ :=
  (k : ℝ)⁻¹ * ∑ r : Fin k, alg2MarginalContrib (ofMultiParentChoice D (samples r)) v i

/-- Definitional unfolding of `algAFEstimate`. -/
theorem algAFEstimate_def [DecidableEq N] (D : Digraph N) (v : TuGame N ℝ) {k : ℕ}
    (samples : Fin k → MultiParentChoice D) (i : N) :
    algAFEstimate D v samples i =
      (k : ℝ)⁻¹ * ∑ r : Fin k, alg2MarginalContrib (ofMultiParentChoice D (samples r)) v i :=
  rfl

/-- For any finite acyclic digraph `D` and sample `samples : Fin k → MultiParentChoice D`,
`algAFEstimate` equals the sample average of `marginalContribVec`. -/
theorem algAFEstimate_eq_sample_avg [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic)
    (v : TuGame N ℝ) {k : ℕ} (samples : Fin k → MultiParentChoice D) (i : N) :
    algAFEstimate D v samples i =
      (k : ℝ)⁻¹ * ∑ r : Fin k, marginalContribVec (ofMultiParentChoice D (samples r)) v i := by
  rw [algAFEstimate_def]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hF_mem : ofMultiParentChoice D (samples r) ∈ D.maximalSpanningOutForestFinset :=
    ofMultiParentChoice_mem_maximalSpanningOutForestFinset hD (samples r)
  have hF_acyc : (ofMultiParentChoice D (samples r)).IsAcyclic :=
    (mem_maximalSpanningOutForestFinset.mp hF_mem).isOutForest.isAcyclic
  exact alg2MarginalContrib_eq hF_acyc v i

/-- When `samples` enumerates all elements of `MultiParentChoice D` via any bijection `e`,
`algAFEstimate` recovers `averageForest D v i` exactly. -/
theorem algAFEstimate_exact_of_equiv [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic)
    (v : TuGame N ℝ) (e : Fin (Fintype.card (MultiParentChoice D)) ≃ MultiParentChoice D)
    (i : N) :
    algAFEstimate D v e i = averageForest D v i := by
  rw [algAFEstimate_eq_sample_avg hD v e i,
    Fintype.sum_equiv e (fun r ↦ marginalContribVec (ofMultiParentChoice D (e r)) v i)
      (fun c ↦ marginalContribVec (ofMultiParentChoice D c) v i) (fun _ ↦ rfl),
    avg_multiParentChoice_eq_avg hD (fun F ↦ marginalContribVec F v i), averageForest_def]

private lemma avg_pi_sum_eval {α : Type*} [Fintype α] [Nonempty α] {k : ℕ} (hk : 0 < k)
    (g : α → ℝ) :
    (Fintype.card (Fin k → α) : ℝ)⁻¹ *
        ∑ ω : Fin k → α, (k : ℝ)⁻¹ * ∑ r : Fin k, g (ω r) =
      (Fintype.card α : ℝ)⁻¹ * ∑ c : α, g c := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hswap :
      ∑ ω : Fin k → α, (k : ℝ)⁻¹ * ∑ r : Fin k, g (ω r) =
        (k : ℝ)⁻¹ * ∑ r : Fin k, ∑ ω : Fin k → α, g (ω r) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  have hsingle : ∀ r : Fin k,
      (Fintype.card (Fin k → α) : ℝ)⁻¹ * ∑ ω : Fin k → α, g (ω r) =
        (Fintype.card α : ℝ)⁻¹ * ∑ c : α, g c := by
    intro r
    let e : (Fin k → α) ≃ α × ({j : Fin k // j ≠ r} → α) :=
      { toFun := fun ω ↦ (ω r, fun j ↦ ω j.1)
        invFun := fun p j ↦ if h : j = r then p.1 else p.2 ⟨j, h⟩
        left_inv := fun ω ↦ funext fun j ↦ by by_cases h : j = r <;> simp [h]
        right_inv := fun p ↦ Prod.ext (by simp) (funext fun j ↦ by simp [j.2]) }
    have hcard_pi :
        (Fintype.card (Fin k → α) : ℝ) =
          (Fintype.card α : ℝ) * (Fintype.card ({j : Fin k // j ≠ r} → α) : ℝ) := by
      rw [← Nat.cast_mul, ← Fintype.card_prod]
      exact congrArg Nat.cast (Fintype.card_congr e)
    have hcard_rest_ne : (Fintype.card ({j : Fin k // j ≠ r} → α) : ℝ) ≠ 0 := by
      have : Nonempty ({j : Fin k // j ≠ r} → α) := ⟨fun _ ↦ Classical.arbitrary α⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum_split :
        ∑ ω : Fin k → α, g (ω r) =
          (Fintype.card ({j : Fin k // j ≠ r} → α) : ℝ) * ∑ c : α, g c := by
      rw [Fintype.sum_equiv e (fun ω ↦ g (ω r)) (fun p ↦ g p.1) (fun _ ↦ rfl),
        Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hcard_pi, hsum_split, mul_inv]
    calc
      ((Fintype.card α : ℝ)⁻¹ * (Fintype.card ({j : Fin k // j ≠ r} → α) : ℝ)⁻¹) *
          ((Fintype.card ({j : Fin k // j ≠ r} → α) : ℝ) * ∑ c : α, g c)
          = (Fintype.card α : ℝ)⁻¹ *
              (((Fintype.card ({j : Fin k // j ≠ r} → α) : ℝ)⁻¹ *
                (Fintype.card ({j : Fin k // j ≠ r} → α) : ℝ)) * ∑ c : α, g c) := by ring
      _ = (Fintype.card α : ℝ)⁻¹ * ∑ c : α, g c := by rw [inv_mul_cancel₀ hcard_rest_ne, one_mul]
  rw [hswap, ← mul_assoc, mul_comm (Fintype.card (Fin k → α) : ℝ)⁻¹ (k : ℝ)⁻¹, mul_assoc,
    Finset.mul_sum]
  simp_rw [hsingle, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hk_ne, one_mul]

/-- Over i.i.d. uniform draws `ω : Fin k → MultiParentChoice D` (`0 < k`), the expected value of
`algAFEstimate D v ω i` equals `averageForest D v i`. -/
theorem algAFEstimate_unbiased [DecidableEq N] {D : Digraph N} (hD : D.IsAcyclic) (v : TuGame N ℝ)
    {k : ℕ} (hk : 0 < k) (i : N) :
    (Fintype.card (Fin k → MultiParentChoice D) : ℝ)⁻¹ *
        ∑ ω : Fin k → MultiParentChoice D, algAFEstimate D v ω i =
      averageForest D v i := by
  have : Nonempty (MultiParentChoice D) :=
    Fintype.card_pos_iff.mp (card_multiParentChoice_pos hD)
  have heq : ∀ ω : Fin k → MultiParentChoice D,
      algAFEstimate D v ω i =
        (k : ℝ)⁻¹ * ∑ r : Fin k, marginalContribVec (ofMultiParentChoice D (ω r)) v i :=
    fun ω ↦ algAFEstimate_eq_sample_avg hD v ω i
  simp_rw [heq]
  rw [avg_pi_sum_eval hk (fun c ↦ marginalContribVec (ofMultiParentChoice D c) v i),
    avg_multiParentChoice_eq_avg hD (fun F ↦ marginalContribVec F v i), averageForest_def]

end Algorithm3

end Papers.arxiv_2508_00181
