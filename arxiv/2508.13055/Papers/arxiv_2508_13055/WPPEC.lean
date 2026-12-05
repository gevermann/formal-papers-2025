module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajni Dabas, Samir Khuller, Emilie Rivkin,
   "Weighted Partition Vertex and Edge Cover", arXiv:2508.13055,
   https://arxiv.org/abs/2508.13055. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Knapsack
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import Papers.arxiv_2508_13055.Defs

import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Section 5: NP-Completeness of Weighted Prize-Collecting Partition Edge Cover (`thm:npc-wp-pec`)

This module formalizes Section 5 of Dabas, Khuller, and Rivkin (`arXiv:2508.13055`,
`main.tex:187-190, 587-654`):

1. **Abstract `SimpleGraph` + `ℝ` reduction (`main.tex:601-651`)**:
   - `KnapsackRealInstance` and `knapsackToWPPECAbstract` construct the `2N`-vertex, 2-group
     bipartite graph (`N` blue vertices in group `0` with profits `p_i` and threshold `P`, `N` red
     vertices in group `1` with profit `0` and threshold `0`, matching edges `e_i = (b_i, r_i)` of
     weight `c_i`, budget `C`).
   - `lemma_knapsack_to_wppec_forward` (**Lemma 5.1**, `main.tex:619-633`) and
     `lemma_knapsack_to_wppec_backward` (**Lemma 5.2**, `main.tex:635-651`).
2. **Binary-encoded Turing-machine decision problem & `NP`-completeness (`thm:npc-wp-pec`)**:
   - `WPPECProblemInstance` with binary encoding `encWPPEC` (`enc_structure`), simple-graph
     well-formedness check `wellFormedBool`, and 1:1 bridge `mem_WPPEC_iff_abstract` to the
     abstract `WPPECInstance.IsFeasibleWPPEC` definition from `Defs.lean`.
   - `WPPEC.mem_NP` and `WPPECTwoGroup.mem_NP` via `Cslib.Complexity.mem_NP_of_subMultisetWitness`.
   - Polynomial-time reduction `knapsackToWPPEC` from `Cslib.Complexity.Knapsack`
     (`Cslib.Complexity.Knapsack_npComplete`), establishing both
     **Theorem 5 (`theorem_npc_wp_pec_two_group`, `ω = 2`)** and **`theorem_npc_wp_pec`** in
     `Cslib.Complexity.NPComplete`.
3. Concrete non-vacuity witnesses (`wppec_nonvacuity`) for both YES and NO instances.
-/

namespace Papers.arxiv_2508_13055

open Turing.MultiTapeTM
open scoped List

public section

/-! ### 1. Abstract Reduction and Lemmas 5.1 & 5.2 (`main.tex:601-651`) -/

section AbstractReduction

/-- An instance of the decision version of the Knapsack problem over nonnegative real weights and
profits (`main.tex:601-604`): `N` items with profits `p_i ≥ 0`, costs `c_i ≥ 0`, profit target
`P ≥ 0`, and cost budget `C ≥ 0`. -/
@[ext]
structure KnapsackRealInstance (N : ℕ) where
  /-- Item profits `p_i ≥ 0`. -/
  p : Fin N → ℝ
  /-- Proof that item profits are nonnegative. -/
  p_nonneg : ∀ i, 0 ≤ p i
  /-- Item costs `c_i ≥ 0`. -/
  c : Fin N → ℝ
  /-- Proof that item costs are nonnegative. -/
  c_nonneg : ∀ i, 0 ≤ c i
  /-- Profit target `P ≥ 0`. -/
  P : ℝ
  /-- Proof that `P ≥ 0`. -/
  P_nonneg : 0 ≤ P
  /-- Cost budget `C ≥ 0`. -/
  C : ℝ
  /-- Proof that `C ≥ 0`. -/
  C_nonneg : 0 ≤ C

/-- A subset of items `S ⊆ Fin N` is a solution to the Knapsack instance if
`∑ i ∈ S, p i ≥ P` and `∑ i ∈ S, c i ≤ C` (`main.tex:603`). -/
def KnapsackRealInstance.IsSolution {N : ℕ} (inst : KnapsackRealInstance N)
    (S : Finset (Fin N)) : Prop :=
  inst.P ≤ ∑ i ∈ S, inst.p i ∧ ∑ i ∈ S, inst.c i ≤ inst.C

/-- Characterization of `KnapsackRealInstance.IsSolution`. -/
theorem KnapsackRealInstance.isSolution_iff {N : ℕ} (inst : KnapsackRealInstance N)
    (S : Finset (Fin N)) :
    inst.IsSolution S ↔ inst.P ≤ ∑ i ∈ S, inst.p i ∧ ∑ i ∈ S, inst.c i ≤ inst.C := by
  rfl

private def knapsackBipartiteGraph (N : ℕ) : SimpleGraph (Fin N ⊕ Fin N) where
  Adj x y :=
    match x, y with
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr i, Sum.inl j => i = j
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y
    · exact h
    · exact h.symm
    · exact h.symm
    · exact h⟩
  loopless := ⟨fun x h ↦ by cases x <;> exact h⟩

private def knapsackEdgeWeightPair {N : ℕ} (c : Fin N → ℝ) (x y : Fin N ⊕ Fin N) : ℝ :=
  match x, y with
  | Sum.inl i, Sum.inr j => if i = j then c i else 0
  | Sum.inr i, Sum.inl j => if i = j then c i else 0
  | _, _ => 0

private theorem knapsackEdgeWeightPair_symm {N : ℕ} (c : Fin N → ℝ) (x y : Fin N ⊕ Fin N) :
    knapsackEdgeWeightPair c x y = knapsackEdgeWeightPair c y x := by
  classical
  cases x with
  | inl i =>
    cases y with
    | inl _ => rfl
    | inr j =>
      simp only [knapsackEdgeWeightPair]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
  | inr i =>
    cases y with
    | inl j =>
      simp only [knapsackEdgeWeightPair]
      by_cases h : i = j
      · subst h; simp
      · simp [h, Ne.symm h]
    | inr _ => rfl

/-- The bipartite 2-group WP-PEC instance constructed from a Knapsack instance (`main.tex:606-615`):
`N` blue vertices `Sum.inl i` (group `0`, profit `p i`, threshold `P`), `N` red vertices
`Sum.inr i` (group `1`, profit `0`, threshold `0`), edges `s(Sum.inl i, Sum.inr i)` of weight
`c i`, and total edge budget `C`. -/
noncomputable def knapsackToWPPECAbstract {N : ℕ} (inst : KnapsackRealInstance N) :
    WPPECInstance (Fin N ⊕ Fin N) 2 where
  G := knapsackBipartiteGraph N
  p
    | Sum.inl i => inst.p i
    | Sum.inr _ => 0
  p_nonneg x := by
    cases x
    · exact inst.p_nonneg _
    · exact le_rfl
  c := Sym2.lift ⟨knapsackEdgeWeightPair inst.c, knapsackEdgeWeightPair_symm inst.c⟩
  c_nonneg e := by
    classical
    induction e using Sym2.inductionOn with
    | hf x y =>
      cases x <;> cases y <;> simp only [Sym2.lift_mk, knapsackEdgeWeightPair]
      · exact le_rfl
      · split_ifs
        · exact inst.c_nonneg _
        · exact le_rfl
      · split_ifs
        · exact inst.c_nonneg _
        · exact le_rfl
      · exact le_rfl
  group
    | Sum.inl _ => 0
    | Sum.inr _ => 1
  ρ g := if g = 0 then inst.P else 0
  ρ_nonneg g := by
    split_ifs
    · exact inst.P_nonneg
    · exact le_rfl
  budget := inst.C
  budget_nonneg := inst.C_nonneg

private theorem mkMatchEdge_inj {N : ℕ} :
    Function.Injective (fun i : Fin N ↦ s(Sum.inl i, Sum.inr i)) := by
  intro a b h
  rcases Sym2.eq_iff.1 h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Sum.inl_injective h1
  · exact (Sum.inl_ne_inr h1).elim

/-- **Lemma 5.1 (`main.tex:619-633`)**: if the Knapsack instance has a feasible solution `S`, then
`E' = {s(b_i, r_i) | i ∈ S}` is a feasible solution of the constructed 2-group WP-PEC instance. -/
theorem lemma_knapsack_to_wppec_forward {N : ℕ} (inst : KnapsackRealInstance N)
    {S : Finset (Fin N)} (hS : inst.IsSolution S) :
    (knapsackToWPPECAbstract inst).IsFeasibleWPPEC
      (S.image fun i ↦ s(Sum.inl i, Sum.inr i)) := by
  classical
  obtain ⟨hP, hC⟩ := (KnapsackRealInstance.isSolution_iff inst S).1 hS
  let E' : Finset (Sym2 (Fin N ⊕ Fin N)) := S.image fun i ↦ s(Sum.inl i, Sum.inr i)
  rw [WPPECInstance.isFeasibleWPPEC_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 he
    exact (knapsackToWPPECAbstract inst).G.mem_edgeSet.2 rfl
  · rw [WPPECInstance.edgeWeight_eq_sum]
    have hsum : ∑ e ∈ E', (knapsackToWPPECAbstract inst).c e = ∑ i ∈ S, inst.c i := by
      rw [Finset.sum_image (fun a _ b _ h ↦ mkMatchEdge_inj h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [knapsackToWPPECAbstract, knapsackEdgeWeightPair]
    rw [hsum]
    exact hC
  · intro g
    rw [WPPECInstance.groupCoveredProfit_eq_sum]
    fin_cases g
    · change (knapsackToWPPECAbstract inst).ρ 0 ≤
        ∑ v ∈ (knapsackToWPPECAbstract inst).groupVertices 0 ∩ coveredVertices E',
          (knapsackToWPPECAbstract inst).p v
      have hset : (knapsackToWPPECAbstract inst).groupVertices 0 ∩ coveredVertices E' =
          S.image Sum.inl := by
        ext x
        rw [Finset.mem_inter, WPPECInstance.mem_groupVertices, mem_coveredVertices,
          Finset.mem_image]
        cases x with
        | inl i =>
          simp only [knapsackToWPPECAbstract, true_and, Sum.inl.injEq, exists_eq_right]
          constructor
          · rintro ⟨e, heE', hie⟩
            obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 heE'
            rcases Sym2.mem_iff.1 hie with h | h
            · rwa [Sum.inl_injective h]
            · exact (Sum.inl_ne_inr h).elim
          · intro hiS
            exact ⟨s(Sum.inl i, Sum.inr i), Finset.mem_image_of_mem _ hiS, Sym2.mem_mk_left _ _⟩
        | inr j =>
          simp [knapsackToWPPECAbstract]
      rw [hset, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)]
      simpa [knapsackToWPPECAbstract] using hP
    · change (knapsackToWPPECAbstract inst).ρ 1 ≤
        ∑ v ∈ (knapsackToWPPECAbstract inst).groupVertices 1 ∩ coveredVertices E',
          (knapsackToWPPECAbstract inst).p v
      have hzero : (knapsackToWPPECAbstract inst).ρ 1 = 0 := by simp [knapsackToWPPECAbstract]
      rw [hzero]
      exact Finset.sum_nonneg fun v _ ↦ (knapsackToWPPECAbstract inst).p_nonneg v

/-- **Lemma 5.2 (`main.tex:635-651`)**: if the constructed 2-group WP-PEC instance has a feasible
solution `E'`, then `S = {i | s(b_i, r_i) ∈ E'}` is a feasible solution of the Knapsack instance.
-/
theorem lemma_knapsack_to_wppec_backward {N : ℕ} (inst : KnapsackRealInstance N)
    {E' : Finset (Sym2 (Fin N ⊕ Fin N))}
    (hE' : (knapsackToWPPECAbstract inst).IsFeasibleWPPEC E') :
    inst.IsSolution (Finset.univ.filter fun i : Fin N ↦ s(Sum.inl i, Sum.inr i) ∈ E') := by
  classical
  obtain ⟨hE'G, hE'wt, hE'grp⟩ := (WPPECInstance.isFeasibleWPPEC_iff _ _).1 hE'
  let S : Finset (Fin N) := Finset.univ.filter fun i : Fin N ↦ s(Sum.inl i, Sum.inr i) ∈ E'
  have hE'_eq : E' = S.image fun i ↦ s(Sum.inl i, Sum.inr i) := by
    ext e
    constructor
    · intro he
      have heG := hE'G e he
      induction e using Sym2.inductionOn with
      | hf x y =>
        have hadj : (knapsackBipartiteGraph N).Adj x y :=
          (knapsackToWPPECAbstract inst).G.mem_edgeSet.1 heG
        cases x with
        | inl i =>
          cases y with
          | inl _ => exact hadj.elim
          | inr j =>
            have hij : i = j := hadj
            subst hij
            exact Finset.mem_image.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, he⟩, rfl⟩
        | inr i =>
          cases y with
          | inl j =>
            have hij : i = j := hadj
            subst hij
            exact Finset.mem_image.2
              ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, by rwa [Sym2.eq_swap] at he⟩,
                Sym2.eq_swap⟩
          | inr _ => exact hadj.elim
    · intro he
      obtain ⟨i, hiS, rfl⟩ := Finset.mem_image.1 he
      exact (Finset.mem_filter.1 hiS).2
  rw [KnapsackRealInstance.isSolution_iff]
  constructor
  · have hg0 := hE'grp 0
    rw [WPPECInstance.groupCoveredProfit_eq_sum] at hg0
    have hset : (knapsackToWPPECAbstract inst).groupVertices 0 ∩ coveredVertices E' =
        S.image Sum.inl := by
      rw [hE'_eq]
      ext x
      rw [Finset.mem_inter, WPPECInstance.mem_groupVertices, mem_coveredVertices, Finset.mem_image]
      cases x with
      | inl i =>
        simp only [knapsackToWPPECAbstract, true_and, Sum.inl.injEq, exists_eq_right]
        constructor
        · rintro ⟨e, heimg, hie⟩
          obtain ⟨j, hjS, rfl⟩ := Finset.mem_image.1 heimg
          rcases Sym2.mem_iff.1 hie with h | h
          · rwa [Sum.inl_injective h]
          · exact (Sum.inl_ne_inr h).elim
        · intro hiS
          exact ⟨s(Sum.inl i, Sum.inr i), Finset.mem_image_of_mem _ hiS, Sym2.mem_mk_left _ _⟩
      | inr j =>
        simp [knapsackToWPPECAbstract]
    rw [hset, Finset.sum_image (fun _ _ _ _ h ↦ Sum.inl_injective h)] at hg0
    simpa [knapsackToWPPECAbstract] using hg0
  · rw [WPPECInstance.edgeWeight_eq_sum, hE'_eq,
      Finset.sum_image (fun a _ b _ h ↦ mkMatchEdge_inj h)] at hE'wt
    have hsum : ∑ i ∈ S, (knapsackToWPPECAbstract inst).c s(Sum.inl i, Sum.inr i) =
        ∑ i ∈ S, inst.c i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [knapsackToWPPECAbstract, knapsackEdgeWeightPair]
    rw [hsum] at hE'wt
    exact hE'wt

end AbstractReduction

/-! ### 2. Binary-Encoded WP-PEC, Bridge to `WPPECInstance`, and `NP`-Completeness
(`thm:npc-wp-pec`, `main.tex:187-190, 653`) -/

section EncodedNPCompleteness

/-- A vertex in a binary-encoded WP-PEC instance, with nonnegative integer profit and group index.
-/
@[ext]
structure WPPECVertex where
  /-- Nonnegative integer vertex profit `p(v)`. -/
  profit : ℕ
  /-- Vertex group index `g ∈ {0, ..., ω - 1}`. -/
  group : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `WPPECVertex` as `(profit, group)`. -/
enc_structure encWPPECVertex : WPPECVertex where
  profit : encNat,
  group : encNat

/-- An edge in a binary-encoded WP-PEC instance, connecting vertex indices `u` and `v` with
nonnegative integer weight `weight`. -/
@[ext]
structure WPPECEdge where
  /-- First endpoint vertex index. -/
  u : ℕ
  /-- Second endpoint vertex index. -/
  v : ℕ
  /-- Nonnegative integer edge weight `c(e)`. -/
  weight : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `WPPECEdge` as `(u, (v, weight))`. -/
enc_structure encWPPECEdge : WPPECEdge where
  u : encNat,
  v : encNat,
  weight : encNat

/-- A finite binary-encoded instance of the decision version of Weighted Prize-Collecting Partition
Edge Cover (`main.tex:592-597`): vertices are indexed `0, ..., vertices.length - 1`, `edges` lists
the undirected weighted edges, `thresholds` lists group profit thresholds `ρ_0, ..., ρ_{ω-1}`, and
`budget` is the total edge weight budget `C`. -/
@[ext]
structure WPPECProblemInstance where
  /-- Vertex list specifying profits and group memberships. -/
  vertices : List WPPECVertex
  /-- Undirected weighted edge list. -/
  edges : List WPPECEdge
  /-- Per-group profit requirements `ρ_g`. -/
  thresholds : List ℕ
  /-- Maximum allowed total edge weight `C`. -/
  budget : ℕ
  deriving DecidableEq, Repr

/-- Binary encoding of `WPPECProblemInstance` as `(vertices, (edges, (thresholds, budget)))`. -/
enc_structure encWPPEC : WPPECProblemInstance where
  vertices : (encList encWPPECVertex),
  edges : (encList encWPPECEdge),
  thresholds : (encList encNat),
  budget : encNat

/-- Polynomial-time check that `x : WPPECProblemInstance` encodes a genuine simple graph on
`Fin x.vertices.length` with valid group assignments in `Fin x.thresholds.length` and no
self-loops or parallel undirected edges. -/
def WPPECProblemInstance.wellFormedBool (x : WPPECProblemInstance) : Bool :=
  x.vertices.all (fun v ↦ decide (v.group < x.thresholds.length)) &&
  x.edges.all (fun e ↦
    decide (e.u < x.vertices.length) &&
    decide (e.v < x.vertices.length) &&
    decide (e.u ≠ e.v)) &&
  x.edges.zipIdx.all (fun p ↦
    x.edges.zipIdx.all (fun q ↦
      decide (p.2 = q.2) ||
      !((decide (p.1.u = q.1.u) && decide (p.1.v = q.1.v)) ||
        (decide (p.1.u = q.1.v) && decide (p.1.v = q.1.u)))))

private theorem zipIdx_mem_iff_lt_and_getElem {α : Type*} {l : List α} {p : α × ℕ} :
    p ∈ l.zipIdx ↔ ∃ h : p.2 < l.length, l[p.2] = p.1 := by
  rw [List.mem_zipIdx_iff_getElem?]
  constructor
  · intro heq
    have hlt : p.2 < l.length := by
      by_contra h
      rw [List.getElem?_eq_none (Nat.le_of_not_lt h)] at heq
      cases heq
    rw [List.getElem?_eq_getElem hlt] at heq
    exact ⟨hlt, Option.some.inj heq⟩
  · rintro ⟨hlt, heq⟩
    rw [List.getElem?_eq_getElem hlt, heq]

/-- Characterization of `WPPECProblemInstance.wellFormedBool = true`. -/
theorem WPPECProblemInstance.wellFormedBool_eq_true_iff (x : WPPECProblemInstance) :
    x.wellFormedBool = true ↔
      (∀ v ∈ x.vertices, v.group < x.thresholds.length) ∧
      (∀ e ∈ x.edges, e.u < x.vertices.length ∧ e.v < x.vertices.length ∧ e.u ≠ e.v) ∧
      (∀ (i j : Fin x.edges.length), i ≠ j →
        ¬ ((x.edges[i.val].u = x.edges[j.val].u ∧ x.edges[i.val].v = x.edges[j.val].v) ∨
           (x.edges[i.val].u = x.edges[j.val].v ∧ x.edges[i.val].v = x.edges[j.val].u))) := by
  unfold wellFormedBool
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true,
    Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
    and_assoc]
  constructor
  · rintro ⟨hv, he, hpar⟩
    refine ⟨hv, fun e he' ↦ ⟨(he e he').1, (he e he').2.1, (he e he').2.2⟩, fun i j hij ↦ ?_⟩
    have hi : (x.edges[i.val], i.val) ∈ x.edges.zipIdx :=
      zipIdx_mem_iff_lt_and_getElem.2 ⟨i.isLt, rfl⟩
    have hj : (x.edges[j.val], j.val) ∈ x.edges.zipIdx :=
      zipIdx_mem_iff_lt_and_getElem.2 ⟨j.isLt, rfl⟩
    have hp := hpar _ hi _ hj
    rcases hp with hEq | ⟨h1, h2⟩
    · exact (hij (Fin.ext hEq)).elim
    · rintro (⟨hu, hv⟩ | ⟨hu, hv⟩)
      · exact h1.elim (fun h ↦ h hu) (fun h ↦ h hv)
      · exact h2.elim (fun h ↦ h hu) (fun h ↦ h hv)
  · rintro ⟨hv, he, hpar⟩
    refine ⟨hv, fun e he' ↦ ⟨(he e he').1, (he e he').2.1, (he e he').2.2⟩, fun p hp q hq ↦ ?_⟩
    obtain ⟨hp_len, hp1⟩ := zipIdx_mem_iff_lt_and_getElem.1 hp
    obtain ⟨hq_len, hq1⟩ := zipIdx_mem_iff_lt_and_getElem.1 hq
    by_cases hij : p.2 = q.2
    · exact Or.inl hij
    · right
      have hne : (⟨p.2, hp_len⟩ : Fin x.edges.length) ≠ ⟨q.2, hq_len⟩ :=
        fun h ↦ hij (congrArg Fin.val h)
      have hnp := hpar ⟨p.2, hp_len⟩ ⟨q.2, hq_len⟩ hne
      rw [hp1, hq1] at hnp
      constructor
      · by_cases hu : p.1.u = q.1.u
        · exact Or.inr fun hv' ↦ hnp (Or.inl ⟨hu, hv'⟩)
        · exact Or.inl hu
      · by_cases hu : p.1.u = q.1.v
        · exact Or.inr fun hv' ↦ hnp (Or.inr ⟨hu, hv'⟩)
        · exact Or.inl hu

/-- The decision problem **WP-PEC** on binary-encoded instances (`main.tex:592-597`). -/
def WPPEC : Set WPPECProblemInstance := by
  classical
  exact {x | ∃ s ≤ (x.edges : Multiset WPPECEdge),
    x.wellFormedBool = true ∧
    (s.map WPPECEdge.weight).sum ≤ x.budget ∧
    ∀ g : Fin x.thresholds.length,
      x.thresholds[g.val] ≤
        ((x.vertices.zipIdx.filter (fun vi ↦
          decide (vi.1.group = g.val) &&
          decide (∃ e ∈ s, e.u = vi.2 ∨ e.v = vi.2))).map
            (fun vi ↦ vi.1.profit)).sum}

/-- The 2-group restriction of WP-PEC (`ω = 2`, `main.tex:189`). -/
def WPPECTwoGroup : Set WPPECProblemInstance := by
  classical
  exact {x | ∃ s ≤ (x.edges : Multiset WPPECEdge),
    x.wellFormedBool = true ∧
    x.thresholds.length = 2 ∧
    (s.map WPPECEdge.weight).sum ≤ x.budget ∧
    ∀ g : Fin x.thresholds.length,
      x.thresholds[g.val] ≤
        ((x.vertices.zipIdx.filter (fun vi ↦
          decide (vi.1.group = g.val) &&
          decide (∃ e ∈ s, e.u = vi.2 ∨ e.v = vi.2))).map
            (fun vi ↦ vi.1.profit)).sum}

/-- Membership characterization for `WPPECTwoGroup`. -/
theorem mem_WPPECTwoGroup_iff {x : WPPECProblemInstance} :
    x ∈ WPPECTwoGroup ↔ x ∈ WPPEC ∧ x.thresholds.length = 2 := by
  classical
  change (∃ s ≤ (x.edges : Multiset WPPECEdge), _) ↔
    (∃ s ≤ (x.edges : Multiset WPPECEdge), _) ∧ _
  constructor
  · rintro ⟨s, hs, hwf, hlen, hwt, hgrp⟩
    exact ⟨⟨s, hs, hwf, hwt, hgrp⟩, hlen⟩
  · rintro ⟨⟨s, hs, hwf, hwt, hgrp⟩, hlen⟩
    exact ⟨s, hs, hwf, hlen, hwt, hgrp⟩

/-! #### Exact 1:1 Bridge from `WPPECProblemInstance` to Abstract `WPPECInstance` (`Defs.lean`) -/

private def toAbstractGraph (x : WPPECProblemInstance) (hwf : x.wellFormedBool = true) :
    SimpleGraph (Fin x.vertices.length) where
  Adj a b := ∃ e ∈ x.edges, (e.u = a.val ∧ e.v = b.val) ∨ (e.u = b.val ∧ e.v = a.val)
  symm := ⟨fun _ _ ⟨e, he, h⟩ ↦ ⟨e, he, h.symm⟩⟩
  loopless := ⟨fun a ⟨e, he, h⟩ ↦ by
    have hne := ((x.wellFormedBool_eq_true_iff.1 hwf).2.1 e he).2.2
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;> exact hne (hu.trans hv.symm)⟩

private def toAbstractWeightPair (x : WPPECProblemInstance)
    (a b : Fin x.vertices.length) : ℝ :=
  match x.edges.find? (fun e ↦
    (decide (e.u = a.val) && decide (e.v = b.val)) ||
    (decide (e.u = b.val) && decide (e.v = a.val))) with
  | some e => (e.weight : ℝ)
  | none => 0

private theorem toAbstractWeightPair_symm (x : WPPECProblemInstance)
    (a b : Fin x.vertices.length) :
    toAbstractWeightPair x a b = toAbstractWeightPair x b a := by
  unfold toAbstractWeightPair
  have hpred : (fun e : WPPECEdge ↦
      (decide (e.u = a.val) && decide (e.v = b.val)) ||
      (decide (e.u = b.val) && decide (e.v = a.val))) =
      (fun e : WPPECEdge ↦
      (decide (e.u = b.val) && decide (e.v = a.val)) ||
      (decide (e.u = a.val) && decide (e.v = b.val))) := by
    funext e
    exact Bool.or_comm _ _
  rw [hpred]

/-- Interpret any well-formed binary-encoded `WPPECProblemInstance` as an abstract
`WPPECInstance (Fin x.vertices.length) x.thresholds.length` on `SimpleGraph` and `ℝ`. -/
def WPPECProblemInstance.toAbstract (x : WPPECProblemInstance) (hwf : x.wellFormedBool = true) :
    WPPECInstance (Fin x.vertices.length) x.thresholds.length where
  G := toAbstractGraph x hwf
  p a := (x.vertices[a.val].profit : ℝ)
  p_nonneg a := Nat.cast_nonneg _
  c := Sym2.lift ⟨toAbstractWeightPair x, toAbstractWeightPair_symm x⟩
  c_nonneg e := by
    induction e using Sym2.inductionOn with
    | hf a b =>
      simp only [Sym2.lift_mk, toAbstractWeightPair]
      cases x.edges.find? _
      · exact le_rfl
      · exact Nat.cast_nonneg _
  group a := ⟨x.vertices[a.val].group,
    (x.wellFormedBool_eq_true_iff.1 hwf).1 x.vertices[a.val] (List.getElem_mem _)⟩
  ρ g := (x.thresholds[g.val] : ℝ)
  ρ_nonneg g := Nat.cast_nonneg _
  budget := (x.budget : ℝ)
  budget_nonneg := Nat.cast_nonneg _

private theorem list_sum_eq_sum_fin {α : Type*} [AddCommMonoid α] (l : List α) :
    l.sum = ∑ i : Fin l.length, l[i.val] := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h : ∑ i : Fin (a :: l).length, (a :: l)[i.val] = a + ∑ i : Fin l.length, l[i.val] := by
      simpa [List.length_cons] using
        Fin.sum_univ_succ (fun i : Fin (l.length + 1) ↦ (a :: l)[i.val])
    rw [h, ← ih, List.sum_cons]

private theorem edge_unique_of_wellFormed {x : WPPECProblemInstance} (hwf : x.wellFormedBool = true)
    {e1 e2 : WPPECEdge} (he1 : e1 ∈ x.edges) (he2 : e2 ∈ x.edges)
    (hsame : (e1.u = e2.u ∧ e1.v = e2.v) ∨ (e1.u = e2.v ∧ e1.v = e2.u)) :
    e1 = e2 := by
  have hpar := (x.wellFormedBool_eq_true_iff.1 hwf).2.2
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he1
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he2
  by_cases hij : i = j
  · subst hij; rfl
  · exact (hpar ⟨i, hi⟩ ⟨j, hj⟩ (fun h ↦ hij (congrArg Fin.val h)) hsame).elim

private theorem toAbstract_c_edge {x : WPPECProblemInstance} (hwf : x.wellFormedBool = true)
    {e : WPPECEdge} (he : e ∈ x.edges)
    (hu : e.u < x.vertices.length) (hv : e.v < x.vertices.length) :
    (x.toAbstract hwf).c s(⟨e.u, hu⟩, ⟨e.v, hv⟩) = (e.weight : ℝ) := by
  simp only [WPPECProblemInstance.toAbstract, Sym2.lift_mk, toAbstractWeightPair]
  let pred : WPPECEdge → Bool := fun e' ↦
    (decide (e'.u = e.u) && decide (e'.v = e.v)) ||
    (decide (e'.u = e.v) && decide (e'.v = e.u))
  have hex : ∃ e' ∈ x.edges, pred e' = true := ⟨e, he, by simp [pred]⟩
  cases hfind : x.edges.find? pred with
  | none =>
    rw [List.find?_eq_none] at hfind
    obtain ⟨e', he', hp'⟩ := hex
    exact absurd hp' (hfind e' he')
  | some e' =>
    have he'_mem := List.mem_of_find?_eq_some hfind
    have hp' := List.find?_some hfind
    simp only [pred, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp'
    have hEq := edge_unique_of_wellFormed hwf he'_mem he hp'
    rw [hEq]

private theorem list_sum_zipIdx_filter_eq_finset {x : WPPECProblemInstance}
    (hwf : x.wellFormedBool = true) (g : Fin x.thresholds.length)
    (cov : Fin x.vertices.length → Prop) [DecidablePred cov] :
    ((((x.vertices.zipIdx.filter (fun vi ↦
        decide (vi.1.group = g.val) &&
        if h : vi.2 < x.vertices.length then decide (cov ⟨vi.2, h⟩) else false)).map
          (fun vi ↦ vi.1.profit)).sum : ℕ) : ℝ) =
      ∑ a ∈ (x.toAbstract hwf).groupVertices g ∩ Finset.univ.filter cov,
        (x.toAbstract hwf).p a := by
  classical
  let predV : WPPECVertex × ℕ → Bool := fun vi ↦
    decide (vi.1.group = g.val) &&
    if h : vi.2 < x.vertices.length then decide (cov ⟨vi.2, h⟩) else false
  have hlen : x.vertices.zipIdx.length = x.vertices.length := List.length_zipIdx
  have hsum_nat :
      ((x.vertices.zipIdx.filter predV).map (fun vi ↦ vi.1.profit)).sum =
        ∑ i : Fin x.vertices.length,
          if predV (x.vertices[i.val], i.val) then x.vertices[i.val].profit else 0 := by
    have h1 : ((x.vertices.zipIdx.filter predV).map (fun vi ↦ vi.1.profit)).sum =
        (x.vertices.zipIdx.map (fun vi ↦ if predV vi then vi.1.profit else 0)).sum := by
      generalize x.vertices.zipIdx = l
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        by_cases h : predV hd = true
        · simp [h, ih]
        · simp [h, ih]
    rw [h1, list_sum_eq_sum_fin]
    refine Finset.sum_bij (fun i _ ↦ ⟨i.val, by simpa [List.length_map, hlen] using i.isLt⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ ↦ ⟨⟨j.val, by simp [List.length_map, hlen]⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ ?_)
    have hi : i.val < x.vertices.length := by simpa [List.length_map, hlen] using i.isLt
    simp [List.getElem_zipIdx]
  change ((((x.vertices.zipIdx.filter predV).map (fun vi ↦ vi.1.profit)).sum : ℕ) : ℝ) = _
  rw [hsum_nat, Nat.cast_sum]
  have hcast :
      ∑ i : Fin x.vertices.length,
        ((if predV (x.vertices[i.val], i.val) = true then x.vertices[i.val].profit else 0
          : ℕ) : ℝ) =
      ∑ i : Fin x.vertices.length,
        if predV (x.vertices[i.val], i.val) = true then (x.vertices[i.val].profit : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hcast, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun a _ ↦ ?_
  · ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      WPPECInstance.mem_groupVertices, WPPECProblemInstance.toAbstract, predV,
      Bool.and_eq_true, decide_eq_true_eq, a.isLt, ↓reduceDIte, Fin.ext_iff]
  · simp [WPPECProblemInstance.toAbstract]

/-- **Exact 1:1 Bridge**: any well-formed binary-encoded `WPPECProblemInstance` belongs to the
Turing-machine language `WPPEC` if and only if its abstract `SimpleGraph` + `ℝ` interpretation
`x.toAbstract hwf` admits a feasible `WPPECInstance.IsFeasibleWPPEC` edge subset. -/
theorem mem_WPPEC_iff_abstract (x : WPPECProblemInstance) (hwf : x.wellFormedBool = true) :
    x ∈ WPPEC ↔ ∃ E', (x.toAbstract hwf).IsFeasibleWPPEC E' := by
  classical
  have hedge := (x.wellFormedBool_eq_true_iff.1 hwf).2.1
  have hpar := (x.wellFormedBool_eq_true_iff.1 hwf).2.2
  rcases Nat.eq_zero_or_pos x.vertices.length with hzero | hpos
  · have hv_nil : x.vertices = [] := List.eq_nil_of_length_eq_zero hzero
    have he_nil : x.edges = [] := by
      cases hE : x.edges with
      | nil => rfl
      | cons e _ =>
        have hlt := (hedge e (hE ▸ List.mem_cons_self ..)).1
        omega
    constructor
    · rintro ⟨_, _, _, _, hgrp⟩
      refine ⟨∅, (WPPECInstance.isFeasibleWPPEC_iff _ _).2 ⟨by simp, ?_, ?_⟩⟩
      · rw [WPPECInstance.edgeWeight_eq_sum]
        simp [WPPECProblemInstance.toAbstract]
      · intro g
        have hg := hgrp g
        simp only [hv_nil, List.zipIdx_nil, List.filter_nil, List.map_nil, List.sum_nil,
          Nat.le_zero] at hg
        rw [WPPECInstance.groupCoveredProfit_eq_sum]
        simp [WPPECProblemInstance.toAbstract, hg]
    · rintro ⟨E', hE'⟩
      obtain ⟨hE'G, _, hE'grp⟩ := (WPPECInstance.isFeasibleWPPEC_iff _ _).1 hE'
      refine ⟨0, by simp [he_nil], hwf, by simp, fun g ↦ ?_⟩
      have hg := hE'grp g
      rw [WPPECInstance.groupCoveredProfit_eq_sum] at hg
      have hcard0 : ((x.toAbstract hwf).groupVertices g ∩ coveredVertices E') = ∅ := by
        ext a
        exact absurd a.isLt (by omega)
      rw [hcard0, Finset.sum_empty] at hg
      have hle0 : (x.thresholds[g.val] : ℝ) ≤ 0 := hg
      have hzero_t : x.thresholds[g.val] = 0 := by
        exact_mod_cast le_antisymm hle0 (Nat.cast_nonneg _)
      simp [hv_nil, hzero_t]
  have hnodup : x.edges.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j heq
    by_contra hij
    have hsame : (x.edges[i.val].u = x.edges[j.val].u ∧ x.edges[i.val].v = x.edges[j.val].v) ∨
        (x.edges[i.val].u = x.edges[j.val].v ∧ x.edges[i.val].v = x.edges[j.val].u) :=
      Or.inl ⟨congrArg WPPECEdge.u heq, congrArg WPPECEdge.v heq⟩
    exact hpar i j hij hsame
  let toSym2 : WPPECEdge → Sym2 (Fin x.vertices.length) := fun e ↦
    if h : e.u < x.vertices.length ∧ e.v < x.vertices.length then
      s(⟨e.u, h.1⟩, ⟨e.v, h.2⟩)
    else
      s(⟨0, hpos⟩, ⟨0, hpos⟩)
  have htoSym2_eq : ∀ (e : WPPECEdge) (he : e ∈ x.edges),
      toSym2 e = s(⟨e.u, (hedge e he).1⟩, ⟨e.v, (hedge e he).2.1⟩) := by
    intro e he
    simp [toSym2, (hedge e he).1, (hedge e he).2.1]
  have htoSym2_inj : ∀ e1 ∈ x.edges, ∀ e2 ∈ x.edges, toSym2 e1 = toSym2 e2 → e1 = e2 := by
    intro e1 he1 e2 he2 hEq
    rw [htoSym2_eq e1 he1, htoSym2_eq e2 he2] at hEq
    rcases Sym2.eq_iff.1 hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact edge_unique_of_wellFormed hwf he1 he2
        (Or.inl ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
    · exact edge_unique_of_wellFormed hwf he1 he2
        (Or.inr ⟨congrArg Fin.val h1, congrArg Fin.val h2⟩)
  constructor
  · rintro ⟨s, hs, _, hwt, hgrp⟩
    have hs_nodup : s.Nodup := Multiset.nodup_of_le hs (Multiset.coe_nodup.2 hnodup)
    let F_e : Finset WPPECEdge := ⟨s, hs_nodup⟩
    have hFe_sub : ∀ e ∈ F_e, e ∈ x.edges := fun e he ↦
      Multiset.mem_coe.1 (Multiset.mem_of_le hs he)
    let E' : Finset (Sym2 (Fin x.vertices.length)) := F_e.image toSym2
    refine ⟨E', (WPPECInstance.isFeasibleWPPEC_iff _ _).2 ⟨?_, ?_, ?_⟩⟩
    · intro e' he'
      obtain ⟨e, heF, rfl⟩ := Finset.mem_image.1 he'
      have heX := hFe_sub e heF
      rw [htoSym2_eq e heX]
      exact (x.toAbstract hwf).G.mem_edgeSet.2 ⟨e, heX, Or.inl ⟨rfl, rfl⟩⟩
    · rw [WPPECInstance.edgeWeight_eq_sum]
      rw [Finset.sum_image (fun a ha b hb h ↦ htoSym2_inj a (hFe_sub a ha) b (hFe_sub b hb) h)]
      have hterm : ∑ e ∈ F_e, (x.toAbstract hwf).c (toSym2 e) =
          ((s.map WPPECEdge.weight).sum : ℝ) := by
        have hc : ∑ e ∈ F_e, (x.toAbstract hwf).c (toSym2 e) =
            ∑ e ∈ F_e, (e.weight : ℝ) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have heX := hFe_sub e he
          rw [htoSym2_eq e heX]
          exact toAbstract_c_edge hwf heX (hedge e heX).1 (hedge e heX).2.1
        rw [hc, ← Nat.cast_sum]
        rfl
      rw [hterm]
      change ((s.map WPPECEdge.weight).sum : ℝ) ≤ (x.budget : ℝ)
      exact_mod_cast hwt
    · intro g
      rw [WPPECInstance.groupCoveredProfit_eq_sum]
      have hcov : ∀ a : Fin x.vertices.length,
          a ∈ coveredVertices E' ↔ ∃ e ∈ s, e.u = a.val ∨ e.v = a.val := by
        intro a
        rw [mem_coveredVertices]
        constructor
        · rintro ⟨e', he'E', hae'⟩
          obtain ⟨e, heF, rfl⟩ := Finset.mem_image.1 he'E'
          have heX := hFe_sub e heF
          rw [htoSym2_eq e heX] at hae'
          rcases Sym2.mem_iff.1 hae' with h | h
          · exact ⟨e, heF, Or.inl (congrArg Fin.val h).symm⟩
          · exact ⟨e, heF, Or.inr (congrArg Fin.val h).symm⟩
        · rintro ⟨e, heS, hor⟩
          have heX := hFe_sub e heS
          refine ⟨toSym2 e, Finset.mem_image_of_mem _ heS, ?_⟩
          rw [htoSym2_eq e heX]
          rcases hor with hu | hv
          · exact Sym2.mem_iff.2 (Or.inl (Fin.ext hu.symm))
          · exact Sym2.mem_iff.2 (Or.inr (Fin.ext hv.symm))
      have hfilt_eq : Finset.univ.filter (fun a : Fin x.vertices.length ↦
          ∃ e ∈ s, e.u = a.val ∨ e.v = a.val) = coveredVertices E' := by
        ext a
        simp [hcov a]
      have hbridge := list_sum_zipIdx_filter_eq_finset hwf g
        (fun a : Fin x.vertices.length ↦ ∃ e ∈ s, e.u = a.val ∨ e.v = a.val)
      rw [hfilt_eq] at hbridge
      have hpred_eq :
          x.vertices.zipIdx.filter (fun vi ↦
            decide (vi.1.group = g.val) &&
            if h : vi.2 < x.vertices.length then
              decide (∃ e ∈ s, e.u = (⟨vi.2, h⟩ : Fin x.vertices.length).val ∨
                e.v = (⟨vi.2, h⟩ : Fin x.vertices.length).val)
            else false) =
          x.vertices.zipIdx.filter (fun vi ↦
            decide (vi.1.group = g.val) &&
            decide (∃ e ∈ s, e.u = vi.2 ∨ e.v = vi.2)) := by
        refine List.filter_congr fun vi hvi ↦ ?_
        obtain ⟨hlt, _⟩ := zipIdx_mem_iff_lt_and_getElem.1 hvi
        simp [hlt]
      rw [hpred_eq] at hbridge
      rw [← hbridge]
      change (x.thresholds[g.val] : ℝ) ≤ _
      exact_mod_cast hgrp g
  · rintro ⟨E', hE'⟩
    obtain ⟨hE'G, hE'wt, hE'grp⟩ := (WPPECInstance.isFeasibleWPPEC_iff _ _).1 hE'
    let l : List WPPECEdge := x.edges.filter (fun e ↦ decide (toSym2 e ∈ E'))
    have hl_sub : l <+ x.edges := List.filter_sublist
    have hl_nodup : l.Nodup := hl_sub.nodup hnodup
    let F_e : Finset WPPECEdge := ⟨(l : Multiset WPPECEdge), Multiset.coe_nodup.2 hl_nodup⟩
    have hFe_mem : ∀ e, e ∈ F_e ↔ e ∈ x.edges ∧ toSym2 e ∈ E' := by
      intro e
      change e ∈ l ↔ _
      simp [l]
    have hE'_eq : E' = F_e.image toSym2 := by
      ext e'
      constructor
      · intro he'
        have he'G := hE'G e' he'
        induction e' using Sym2.inductionOn with
        | hf a b =>
          obtain ⟨e, heX, hab⟩ := (x.toAbstract hwf).G.mem_edgeSet.1 he'G
          have heSym : toSym2 e = s(a, b) := by
            rw [htoSym2_eq e heX]
            rcases hab with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact Sym2.eq_iff.2 (Or.inl ⟨Fin.ext hu, Fin.ext hv⟩)
            · exact Sym2.eq_iff.2 (Or.inr ⟨Fin.ext hu, Fin.ext hv⟩)
          exact Finset.mem_image.2 ⟨e, (hFe_mem e).2 ⟨heX, heSym ▸ he'⟩, heSym⟩
      · intro he'
        obtain ⟨e, heF, rfl⟩ := Finset.mem_image.1 he'
        exact ((hFe_mem e).1 heF).2
    refine ⟨(l : Multiset WPPECEdge), Multiset.coe_le.2 hl_sub.subperm, hwf, ?_, ?_⟩
    · have hwt_eq : ((Multiset.map WPPECEdge.weight (l : Multiset WPPECEdge)).sum : ℝ) =
          (x.toAbstract hwf).edgeWeight E' := by
        rw [WPPECInstance.edgeWeight_eq_sum, hE'_eq,
          Finset.sum_image (fun a ha b hb h ↦
            htoSym2_inj a ((hFe_mem a).1 ha).1 b ((hFe_mem b).1 hb).1 h)]
        have hc : ∑ e ∈ F_e, (x.toAbstract hwf).c (toSym2 e) = ∑ e ∈ F_e, (e.weight : ℝ) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          have heX := ((hFe_mem e).1 he).1
          rw [htoSym2_eq e heX]
          exact toAbstract_c_edge hwf heX (hedge e heX).1 (hedge e heX).2.1
        rw [hc, ← Nat.cast_sum]
        rfl
      have hle_real :
          ((Multiset.map WPPECEdge.weight (l : Multiset WPPECEdge)).sum : ℝ) ≤ (x.budget : ℝ) := by
        rw [hwt_eq]
        exact hE'wt
      exact_mod_cast hle_real
    · intro g
      have hg := hE'grp g
      rw [WPPECInstance.groupCoveredProfit_eq_sum] at hg
      have hcov : ∀ a : Fin x.vertices.length,
          a ∈ coveredVertices E' ↔
            ∃ e ∈ (l : Multiset WPPECEdge), e.u = a.val ∨ e.v = a.val := by
        intro a
        rw [hE'_eq, mem_coveredVertices]
        constructor
        · rintro ⟨e', he'E', hae'⟩
          obtain ⟨e, heF, rfl⟩ := Finset.mem_image.1 he'E'
          have heX := ((hFe_mem e).1 heF).1
          rw [htoSym2_eq e heX] at hae'
          rcases Sym2.mem_iff.1 hae' with h | h
          · exact ⟨e, heF, Or.inl (congrArg Fin.val h).symm⟩
          · exact ⟨e, heF, Or.inr (congrArg Fin.val h).symm⟩
        · rintro ⟨e, heS, hor⟩
          have heX := ((hFe_mem e).1 heS).1
          refine ⟨toSym2 e, Finset.mem_image_of_mem _ heS, ?_⟩
          rw [htoSym2_eq e heX]
          rcases hor with hu | hv
          · exact Sym2.mem_iff.2 (Or.inl (Fin.ext hu.symm))
          · exact Sym2.mem_iff.2 (Or.inr (Fin.ext hv.symm))
      have hfilt_eq : Finset.univ.filter (fun a : Fin x.vertices.length ↦
          ∃ e ∈ (l : Multiset WPPECEdge), e.u = a.val ∨ e.v = a.val) = coveredVertices E' := by
        ext a
        simp [hcov a]
      have hbridge := list_sum_zipIdx_filter_eq_finset hwf g
        (fun a : Fin x.vertices.length ↦
          ∃ e ∈ (l : Multiset WPPECEdge), e.u = a.val ∨ e.v = a.val)
      rw [hfilt_eq] at hbridge
      have hpred_eq :
          x.vertices.zipIdx.filter (fun vi ↦
            decide (vi.1.group = g.val) &&
            if h : vi.2 < x.vertices.length then
              decide (∃ e ∈ (l : Multiset WPPECEdge),
                e.u = (⟨vi.2, h⟩ : Fin x.vertices.length).val ∨
                e.v = (⟨vi.2, h⟩ : Fin x.vertices.length).val)
            else false) =
          x.vertices.zipIdx.filter (fun vi ↦
            decide (vi.1.group = g.val) &&
            decide (∃ e ∈ (l : Multiset WPPECEdge), e.u = vi.2 ∨ e.v = vi.2)) := by
        refine List.filter_congr fun vi hvi ↦ ?_
        obtain ⟨hlt, _⟩ := zipIdx_mem_iff_lt_and_getElem.1 hvi
        simp [hlt]
      rw [hpred_eq] at hbridge
      rw [← hbridge] at hg
      change (x.thresholds[g.val] : ℝ) ≤ _ at hg
      exact_mod_cast hg

/-! #### `NP` Membership for `WPPEC` and `WPPECTwoGroup` -/

/-- Polynomial-time check for a candidate selected edge sublist `z.2` of `z.1.edges`. -/
def wppecCheck (z : WPPECProblemInstance × List WPPECEdge) : Bool :=
  z.1.wellFormedBool &&
  decide ((z.2.map WPPECEdge.weight).sum ≤ z.1.budget) &&
  z.1.thresholds.zipIdx.all (fun rg ↦
    decide (rg.1 ≤
      ((z.1.vertices.zipIdx.filter (fun vi ↦
        decide (vi.1.group = rg.2) &&
        z.2.any (fun e ↦ decide (e.u = vi.2) || decide (e.v = vi.2)))).map
          (fun vi ↦ vi.1.profit)).sum))

/-- Polynomial-time check for the 2-group restriction `WPPECTwoGroup`. -/
def wppecTwoGroupCheck (z : WPPECProblemInstance × List WPPECEdge) : Bool :=
  decide (z.1.thresholds.length = 2) && wppecCheck z

private theorem computableInPolyTime_wellFormedBool :
    ComputableInPolyTime WPPECProblemInstance.wellFormedBool encWPPEC encBool := by
  open ComputableInPolyTime in
  have h1 : ComputableInPolyTime
      (fun x : WPPECProblemInstance ↦
        x.vertices.all (fun v ↦ decide (v.group < x.thresholds.length))) encWPPEC encBool := by
    have htest : ComputableInPolyTime
        (fun p : WPPECProblemInstance × WPPECVertex ↦
          decide (p.2.group < p.1.thresholds.length))
        (encPair encWPPEC encWPPECVertex) encBool :=
      binary_lt'
        (encWPPECVertex_group_polyTime (snd encWPPEC encWPPECVertex))
        (unary_to_binary.comp
          ((length_list encNat).comp (encWPPEC_thresholds_polyTime (fst encWPPEC encWPPECVertex))))
    exact allWith htest id' (encWPPEC_vertices_polyTime id')
  have h2 : ComputableInPolyTime
      (fun x : WPPECProblemInstance ↦
        x.edges.all (fun e ↦
          decide (e.u < x.vertices.length) &&
          decide (e.v < x.vertices.length) &&
          decide (e.u ≠ e.v))) encWPPEC encBool := by
    have hlen : ComputableInPolyTime
        (fun p : WPPECProblemInstance × WPPECEdge ↦ p.1.vertices.length)
        (encPair encWPPEC encWPPECEdge) encNat :=
      unary_to_binary.comp
        ((length_list encWPPECVertex).comp (encWPPEC_vertices_polyTime (fst encWPPEC encWPPECEdge)))
    have hu := encWPPECEdge_u_polyTime (snd encWPPEC encWPPECEdge)
    have hv := encWPPECEdge_v_polyTime (snd encWPPEC encWPPECEdge)
    have htest : ComputableInPolyTime
        (fun p : WPPECProblemInstance × WPPECEdge ↦
          decide (p.2.u < p.1.vertices.length) &&
          decide (p.2.v < p.1.vertices.length) &&
          decide (p.2.u ≠ p.2.v))
        (encPair encWPPEC encWPPECEdge) encBool :=
      bool_and' (bool_and' (binary_lt' hu hlen) (binary_lt' hv hlen)) (decide_ne hu hv)
    exact allWith htest id' (encWPPEC_edges_polyTime id')
  have h3 : ComputableInPolyTime
      (fun x : WPPECProblemInstance ↦
        x.edges.zipIdx.all (fun p ↦
          x.edges.zipIdx.all (fun q ↦
            decide (p.2 = q.2) ||
            !((decide (p.1.u = q.1.u) && decide (p.1.v = q.1.v)) ||
              (decide (p.1.u = q.1.v) && decide (p.1.v = q.1.u)))))) encWPPEC encBool := by
    let encEP := encPair encWPPECEdge encUnary
    have hzip : ComputableInPolyTime (fun x : WPPECProblemInstance ↦ x.edges.zipIdx)
        encWPPEC (encList encEP) :=
      (zipIdx encWPPECEdge).comp (encWPPEC_edges_polyTime id')
    have hinner : ComputableInPolyTime
        (fun pq : (WPPECProblemInstance × (WPPECEdge × ℕ)) × (WPPECEdge × ℕ) ↦
          decide (pq.1.2.2 = pq.2.2) ||
          !((decide (pq.1.2.1.u = pq.2.1.u) && decide (pq.1.2.1.v = pq.2.1.v)) ||
            (decide (pq.1.2.1.u = pq.2.1.v) && decide (pq.1.2.1.v = pq.2.1.u))))
        (encPair (encPair encWPPEC encEP) encEP) encBool := by
      have hp := (fst (encPair encWPPEC encEP) encEP).snd'
      have hq := snd (encPair encWPPEC encEP) encEP
      have hpu := encWPPECEdge_u_polyTime hp.fst'
      have hpv := encWPPECEdge_v_polyTime hp.fst'
      have hqu := encWPPECEdge_u_polyTime hq.fst'
      have hqv := encWPPECEdge_v_polyTime hq.fst'
      exact bool_or' (decide_eq' hp.snd' hq.snd')
        (bool_not.comp (bool_or'
          (bool_and' (decide_eq' hpu hqu) (decide_eq' hpv hqv))
          (bool_and' (decide_eq' hpu hqv) (decide_eq' hpv hqu))))
    have houter : ComputableInPolyTime
        (fun xp : WPPECProblemInstance × (WPPECEdge × ℕ) ↦
          xp.1.edges.zipIdx.all (fun q ↦
            decide (xp.2.2 = q.2) ||
            !((decide (xp.2.1.u = q.1.u) && decide (xp.2.1.v = q.1.v)) ||
              (decide (xp.2.1.u = q.1.v) && decide (xp.2.1.v = q.1.u)))))
        (encPair encWPPEC encEP) encBool :=
      allWith hinner id' (hzip.comp (fst encWPPEC encEP))
    exact allWith houter id' hzip
  exact bool_and' (bool_and' h1 h2) h3

private theorem computableInPolyTime_wppecCheck :
    ComputableInPolyTime wppecCheck (Cslib.Complexity.encWithEntries encWPPEC encWPPECEdge)
      encBool := by
  open ComputableInPolyTime in
  let encZ := Cslib.Complexity.encWithEntries encWPPEC encWPPECEdge
  have hwf : ComputableInPolyTime (fun z : WPPECProblemInstance × List WPPECEdge ↦
      z.1.wellFormedBool) encZ encBool :=
    computableInPolyTime_wellFormedBool.comp (fst encWPPEC (encList encWPPECEdge))
  have hwt : ComputableInPolyTime (fun z : WPPECProblemInstance × List WPPECEdge ↦
      decide ((z.2.map WPPECEdge.weight).sum ≤ z.1.budget)) encZ encBool := by
    have hsum : ComputableInPolyTime (fun z : WPPECProblemInstance × List WPPECEdge ↦
        (z.2.map WPPECEdge.weight).sum) encZ encNat :=
      binary_sum.comp ((map (encWPPECEdge_weight_polyTime id')).comp
        (snd encWPPEC (encList encWPPECEdge)))
    exact binary_le' hsum (encWPPEC_budget_polyTime (fst encWPPEC (encList encWPPECEdge)))
  have hgrp : ComputableInPolyTime (fun z : WPPECProblemInstance × List WPPECEdge ↦
      z.1.thresholds.zipIdx.all (fun rg ↦
        decide (rg.1 ≤
          ((z.1.vertices.zipIdx.filter (fun vi ↦
            decide (vi.1.group = rg.2) &&
            z.2.any (fun e ↦ decide (e.u = vi.2) || decide (e.v = vi.2)))).map
              (fun vi ↦ vi.1.profit)).sum))) encZ encBool := by
    let encRG := encPair encNat encUnary
    let encVI := encPair encWPPECVertex encUnary
    let encZRG := encPair encZ encRG
    let encZRGVI := encPair encZRG encVI
    have hcov_inner : ComputableInPolyTime
        (fun q : ((WPPECProblemInstance × List WPPECEdge) × (ℕ × ℕ)) × (WPPECVertex × ℕ) ↦
          q.1.1.2.any (fun e ↦ decide (e.u = q.2.2) || decide (e.v = q.2.2)))
        encZRGVI encBool := by
      have htest_e : ComputableInPolyTime
          (fun qe : (((WPPECProblemInstance × List WPPECEdge) × (ℕ × ℕ)) × (WPPECVertex × ℕ)) ×
              WPPECEdge ↦
            decide (qe.2.u = qe.1.2.2) || decide (qe.2.v = qe.1.2.2))
          (encPair encZRGVI encWPPECEdge) encBool := by
        have hidx : ComputableInPolyTime
            (fun qe : (((WPPECProblemInstance × List WPPECEdge) × (ℕ × ℕ)) × (WPPECVertex × ℕ)) ×
                WPPECEdge ↦ qe.1.2.2)
            (encPair encZRGVI encWPPECEdge) encNat :=
          unary_to_binary.comp ((fst encZRGVI encWPPECEdge).snd'.snd')
        exact bool_or'
          (decide_eq' (encWPPECEdge_u_polyTime (snd encZRGVI encWPPECEdge)) hidx)
          (decide_eq' (encWPPECEdge_v_polyTime (snd encZRGVI encWPPECEdge)) hidx)
      exact anyWith htest_e id' ((fst encZRG encVI).fst'.snd')
    have hfilt_pred : ComputableInPolyTime
        (fun q : ((WPPECProblemInstance × List WPPECEdge) × (ℕ × ℕ)) × (WPPECVertex × ℕ) ↦
          decide (q.2.1.group = q.1.2.2) &&
          q.1.1.2.any (fun e ↦ decide (e.u = q.2.2) || decide (e.v = q.2.2)))
        encZRGVI encBool :=
      bool_and'
        (decide_eq' (encWPPECVertex_group_polyTime ((snd encZRG encVI).fst'))
          (unary_to_binary.comp ((fst encZRG encVI).snd'.snd')))
        hcov_inner
    have hvzip : ComputableInPolyTime
        (fun zrg : (WPPECProblemInstance × List WPPECEdge) × (ℕ × ℕ) ↦ zrg.1.1.vertices.zipIdx)
        encZRG (encList encVI) :=
      (zipIdx encWPPECVertex).comp (encWPPEC_vertices_polyTime ((fst encZ encRG).fst'))
    have hfilt : ComputableInPolyTime
        (fun zrg : (WPPECProblemInstance × List WPPECEdge) × (ℕ × ℕ) ↦
          zrg.1.1.vertices.zipIdx.filter (fun vi ↦
            decide (vi.1.group = zrg.2.2) &&
            zrg.1.2.any (fun e ↦ decide (e.u = vi.2) || decide (e.v = vi.2))))
        encZRG (encList encVI) :=
      filterWith hfilt_pred id' hvzip
    have hprof_sum : ComputableInPolyTime
        (fun zrg : (WPPECProblemInstance × List WPPECEdge) × (ℕ × ℕ) ↦
          ((zrg.1.1.vertices.zipIdx.filter (fun vi ↦
            decide (vi.1.group = zrg.2.2) &&
            zrg.1.2.any (fun e ↦ decide (e.u = vi.2) || decide (e.v = vi.2)))).map
              (fun vi ↦ vi.1.profit)).sum)
        encZRG encNat :=
      binary_sum.comp
        ((map (encWPPECVertex_profit_polyTime (fst encWPPECVertex encUnary))).comp hfilt)
    have hrg_test : ComputableInPolyTime
        (fun zrg : (WPPECProblemInstance × List WPPECEdge) × (ℕ × ℕ) ↦
          decide (zrg.2.1 ≤
            ((zrg.1.1.vertices.zipIdx.filter (fun vi ↦
              decide (vi.1.group = zrg.2.2) &&
              zrg.1.2.any (fun e ↦ decide (e.u = vi.2) || decide (e.v = vi.2)))).map
                (fun vi ↦ vi.1.profit)).sum))
        encZRG encBool :=
      binary_le' ((snd encZ encRG).fst') hprof_sum
    have htzip : ComputableInPolyTime
        (fun z : WPPECProblemInstance × List WPPECEdge ↦ z.1.thresholds.zipIdx)
        encZ (encList encRG) :=
      (zipIdx encNat).comp (encWPPEC_thresholds_polyTime (fst encWPPEC (encList encWPPECEdge)))
    exact allWith hrg_test id' htzip
  exact bool_and' (bool_and' hwf hwt) hgrp

private theorem wppecCheck_eq_true_iff (x : WPPECProblemInstance) (l : List WPPECEdge) :
    wppecCheck (x, l) = true ↔
      x.wellFormedBool = true ∧
      ((l : Multiset WPPECEdge).map WPPECEdge.weight).sum ≤ x.budget ∧
      ∀ g : Fin x.thresholds.length,
        x.thresholds[g.val] ≤
          ((x.vertices.zipIdx.filter (fun vi ↦
            decide (vi.1.group = g.val) &&
            @decide (∃ e ∈ (l : Multiset WPPECEdge), e.u = vi.2 ∨ e.v = vi.2)
              (Classical.propDecidable _))).map
                (fun vi ↦ vi.1.profit)).sum := by
  classical
  unfold wppecCheck
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Multiset.map_coe,
    Multiset.sum_coe, and_assoc]
  have hany_eq : ∀ vi : WPPECVertex × ℕ,
      l.any (fun e ↦ decide (e.u = vi.2) || decide (e.v = vi.2)) =
        decide (∃ e ∈ (l : Multiset WPPECEdge), e.u = vi.2 ∨ e.v = vi.2) := by
    intro vi
    apply Bool.eq_iff_iff.2
    simp only [List.any_eq_true, Bool.or_eq_true, decide_eq_true_eq, Multiset.mem_coe]
  simp_rw [hany_eq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro hall g
    exact hall (x.thresholds[g.val], g.val) (zipIdx_mem_iff_lt_and_getElem.2 ⟨g.isLt, rfl⟩)
  · intro hfin rg hrg
    obtain ⟨hlt, h1⟩ := zipIdx_mem_iff_lt_and_getElem.1 hrg
    simpa only [h1] using hfin ⟨rg.2, hlt⟩

/-- `WPPEC` belongs to `Cslib.Complexity.NP encWPPEC` (`main.tex:653`). -/
theorem WPPEC.mem_NP : WPPEC ∈ Cslib.Complexity.NP encWPPEC := by
  exact Cslib.Complexity.mem_NP_of_subMultisetWitness
    (encWPPEC_edges_polyTime ComputableInPolyTime.id')
    computableInPolyTime_wppecCheck
    (fun x l _ ↦ wppecCheck_eq_true_iff x l)

/-- `WPPECTwoGroup` belongs to `Cslib.Complexity.NP encWPPEC` (`main.tex:189, 653`). -/
theorem WPPECTwoGroup.mem_NP : WPPECTwoGroup ∈ Cslib.Complexity.NP encWPPEC := by
  open ComputableInPolyTime in
  have hcheck : ComputableInPolyTime wppecTwoGroupCheck
      (Cslib.Complexity.encWithEntries encWPPEC encWPPECEdge) encBool := by
    let encZ := Cslib.Complexity.encWithEntries encWPPEC encWPPECEdge
    have hlen2 : ComputableInPolyTime (fun z : WPPECProblemInstance × List WPPECEdge ↦
        decide (z.1.thresholds.length = 2)) encZ encBool :=
      decide_eq'
        ((length_list encNat).comp (encWPPEC_thresholds_polyTime (fst encWPPEC _)))
        (const (encOut := encUnary) 2)
    exact bool_and' hlen2 computableInPolyTime_wppecCheck
  exact Cslib.Complexity.mem_NP_of_subMultisetWitness
    (encWPPEC_edges_polyTime ComputableInPolyTime.id')
    hcheck
    (fun x l _ ↦ by
      unfold wppecTwoGroupCheck
      simp only [Bool.and_eq_true, decide_eq_true_eq, wppecCheck_eq_true_iff]
      tauto)

/-! #### Polynomial-Time Reduction from `Cslib.Complexity.Knapsack` to `WPPECTwoGroup` -/

/-- The polynomial-time many-one reduction from `Cslib.Complexity.Knapsack` to 2-group WP-PEC
(`main.tex:606-615`): for `N = x.items.length`, vertices `0, ..., N - 1` are blue (group `0`,
profit `item.value`), vertices `N, ..., 2N - 1` are red (group `1`, profit `0`), edges are
`(i, N + i)` of weight `item.weight`, thresholds are `[x.goal, 0]`, and budget is `x.capacity`. -/
def knapsackToWPPEC (x : Cslib.Complexity.KnapsackInstance) : WPPECProblemInstance where
  vertices :=
    x.items.map (fun it ↦ ⟨it.value, 0⟩) ++
    x.items.map (fun _ ↦ ⟨0, 1⟩)
  edges :=
    x.items.zipIdx.map (fun p ↦ ⟨p.2, x.items.length + p.2, p.1.weight⟩)
  thresholds := [x.goal, 0]
  budget := x.capacity

/-- The constructed WP-PEC instance always has exactly `ω = 2` groups. -/
theorem knapsackToWPPEC_thresholds_length (x : Cslib.Complexity.KnapsackInstance) :
    (knapsackToWPPEC x).thresholds.length = 2 := by
  rfl

/-- The constructed WP-PEC instance is always well-formed (simple bipartite graph, valid groups). -/
theorem knapsackToWPPEC_wellFormed (x : Cslib.Complexity.KnapsackInstance) :
    (knapsackToWPPEC x).wellFormedBool = true := by
  rw [WPPECProblemInstance.wellFormedBool_eq_true_iff]
  have hvlen : (knapsackToWPPEC x).vertices.length = 2 * x.items.length := by
    simp [knapsackToWPPEC, two_mul]
  refine ⟨?_, ?_, ?_⟩
  · intro v hv
    simp only [knapsackToWPPEC, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [knapsackToWPPEC]
  · intro e he
    simp only [knapsackToWPPEC, List.mem_map] at he
    obtain ⟨p, hp, rfl⟩ := he
    obtain ⟨hlt, _⟩ := zipIdx_mem_iff_lt_and_getElem.1 hp
    rw [hvlen]
    dsimp only
    exact ⟨by omega, by omega, by omega⟩
  · intro i j hij
    have hi_lt : i.val < x.items.length := by simpa [knapsackToWPPEC] using i.isLt
    have hj_lt : j.val < x.items.length := by simpa [knapsackToWPPEC] using j.isLt
    have he_i : (knapsackToWPPEC x).edges[i.val] =
        ⟨i.val, x.items.length + i.val, x.items[i.val].weight⟩ := by
      simp [knapsackToWPPEC, List.getElem_zipIdx]
    have he_j : (knapsackToWPPEC x).edges[j.val] =
        ⟨j.val, x.items.length + j.val, x.items[j.val].weight⟩ := by
      simp [knapsackToWPPEC, List.getElem_zipIdx]
    rw [he_i, he_j]
    dsimp only
    have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> omega

/-- **Correctness of the Knapsack → WP-PEC reduction (`main.tex:619-651`)**:
`knapsackToWPPEC x ∈ WPPEC ↔ x ∈ Cslib.Complexity.Knapsack`. -/
theorem knapsackToWPPEC_mem_iff (x : Cslib.Complexity.KnapsackInstance) :
    knapsackToWPPEC x ∈ WPPEC ↔ x ∈ Cslib.Complexity.Knapsack := by
  classical
  have hwf := knapsackToWPPEC_wellFormed x
  let N := x.items.length
  let mkEdge : Cslib.Complexity.Knapsack.Item × ℕ → WPPECEdge :=
    fun p ↦ ⟨p.2, N + p.2, p.1.weight⟩
  have hblue_sum : ∀ (t : List (Cslib.Complexity.Knapsack.Item × ℕ)),
      t <+ x.items.zipIdx →
      (((knapsackToWPPEC x).vertices.zipIdx.filter (fun vi ↦
        decide (vi.1.group = 0) &&
        decide (∃ e ∈ (t.map mkEdge : Multiset WPPECEdge), e.u = vi.2 ∨ e.v = vi.2))).map
          (fun vi ↦ vi.1.profit)).sum =
        (t.map (fun p ↦ p.1.value)).sum := by
    intro t ht
    have ht_mem : ∀ p ∈ t, p.2 < N ∧ x.items[p.2]? = some p.1 := fun p hp ↦ by
      obtain ⟨hlt, hget⟩ := zipIdx_mem_iff_lt_and_getElem.1 (ht.subset hp)
      exact ⟨hlt, by rw [List.getElem?_eq_getElem hlt, hget]⟩
    have hnodup_idx : (t.map Prod.snd).Nodup := by
      have hsub : t.map Prod.snd <+ (x.items.zipIdx).map Prod.snd := ht.map Prod.snd
      have hzip_snd : (x.items.zipIdx).map Prod.snd = List.range N := by
        apply List.ext_getElem (by simp [N])
        intro i hi _
        simp
      rw [hzip_snd] at hsub
      exact hsub.nodup List.nodup_range
    let pred : WPPECVertex × ℕ → Bool := fun vi ↦
      decide (vi.1.group = 0) &&
      decide (∃ e ∈ (t.map mkEdge : Multiset WPPECEdge), e.u = vi.2 ∨ e.v = vi.2)
    have h1 :
        (((knapsackToWPPEC x).vertices.zipIdx.filter pred).map (fun vi ↦ vi.1.profit)).sum =
        ((knapsackToWPPEC x).vertices.zipIdx.map
          (fun vi ↦ if pred vi then vi.1.profit else 0)).sum := by
      generalize (knapsackToWPPEC x).vertices.zipIdx = l
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        by_cases h : pred hd = true <;> simp [h, ih]
    rw [h1, list_sum_eq_sum_fin]
    have hvlen : (knapsackToWPPEC x).vertices.length = N + N := by
      simp [knapsackToWPPEC, N]
    have hsum_all :
        ∑ i : Fin ((knapsackToWPPEC x).vertices.zipIdx.map
            (fun vi ↦ if pred vi then vi.1.profit else 0)).length,
          ((knapsackToWPPEC x).vertices.zipIdx.map
            (fun vi ↦ if pred vi then vi.1.profit else 0))[i.val] =
        ∑ i : Fin N, if (x.items[i.val], i.val) ∈ t then x.items[i.val].value else 0 := by
      have hmlen : ((knapsackToWPPEC x).vertices.zipIdx.map
          (fun vi ↦ if pred vi then vi.1.profit else 0)).length = N + N := by
        simp [hvlen]
      have hsplit :
          ∑ i : Fin ((knapsackToWPPEC x).vertices.zipIdx.map
              (fun vi ↦ if pred vi then vi.1.profit else 0)).length,
            ((knapsackToWPPEC x).vertices.zipIdx.map
              (fun vi ↦ if pred vi then vi.1.profit else 0))[i.val] =
          ∑ i : Fin (N + N),
            if pred ((knapsackToWPPEC x).vertices[i.val]'(by omega), i.val)
            then ((knapsackToWPPEC x).vertices[i.val]'(by omega)).profit else 0 := by
        refine Finset.sum_bij (fun i _ ↦ ⟨i.val, hmlen ▸ i.isLt⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ ↦ ⟨⟨j.val, hmlen.symm ▸ j.isLt⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ ↦ ?_)
        simp [List.getElem_zipIdx]
      rw [hsplit, Fin.sum_univ_add]
      have hright :
          ∑ j : Fin N,
            (if pred ((knapsackToWPPEC x).vertices[(Fin.natAdd N j).val]'(by omega),
              (Fin.natAdd N j).val)
            then ((knapsackToWPPEC x).vertices[(Fin.natAdd N j).val]'(by omega)).profit else 0) =
              0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hprof : ((knapsackToWPPEC x).vertices[N + j.val]'(by omega)).profit = 0 := by
          have hge : (x.items.map (fun it ↦ (⟨it.value, 0⟩ : WPPECVertex))).length ≤ N + j.val := by
            simp [N]
          simp [knapsackToWPPEC, List.getElem_append_right hge]
        simp only [Fin.val_natAdd]
        simp [hprof]
      rw [hright, add_zero]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hv_i : (knapsackToWPPEC x).vertices[i.val]'(by omega) = ⟨x.items[i.val].value, 0⟩ := by
        have hlt : i.val < (x.items.map (fun it ↦ (⟨it.value, 0⟩ : WPPECVertex))).length := by
          simp [N]
        simp [knapsackToWPPEC, List.getElem_append_left hlt]
      have hcond : pred ((knapsackToWPPEC x).vertices[i.val]'(by omega), i.val) = true ↔
          (x.items[i.val], i.val) ∈ t := by
        simp only [pred, hv_i, Bool.and_eq_true, decide_eq_true_eq, true_and, Multiset.mem_coe,
          List.mem_map, mkEdge]
        constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, hEq⟩
          have hp_lt := (ht_mem p hp).1
          have hp_get := (ht_mem p hp).2
          have hi_eq : p.2 = i.val := by
            dsimp only at hEq
            rcases hEq with h | h <;> omega
          rw [hi_eq, List.getElem?_eq_getElem i.isLt] at hp_get
          have hp1 : p.1 = x.items[i.val] := (Option.some.inj hp_get).symm
          have hp_eq : p = (x.items[i.val], i.val) := Prod.ext hp1 hi_eq
          exact hp_eq ▸ hp
        · intro hmem
          exact ⟨mkEdge (x.items[i.val], i.val), ⟨(x.items[i.val], i.val), hmem, rfl⟩,
            Or.inl rfl⟩
      simp only [Fin.val_castAdd]
      by_cases hm : (x.items[i.val], i.val) ∈ t
      · rw [hcond.2 hm]
        simp [hm, hv_i]
      · rw [Bool.eq_false_iff.2 (mt hcond.1 hm)]
        simp [hm]
    rw [hsum_all, ← Finset.sum_filter]
    have ht_sum : (t.map (fun p ↦ p.1.value)).sum =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ (x.items[i.val], i.val) ∈ t),
          x.items[i.val].value := by
      rw [list_sum_eq_sum_fin]
      refine Finset.sum_bij
        (fun k _ ↦ ⟨(t[k.val]'(by simpa using k.isLt)).2,
          (ht_mem _ (List.getElem_mem _)).1⟩)
        (fun k _ ↦ ?_)
        (fun a _ b _ h ↦ ?_)
        (fun i hi ↦ ?_)
        (fun k _ ↦ ?_)
      · have hmem := List.getElem_mem (l := t) (n := k.val) (by simpa using k.isLt)
        have hget := (ht_mem _ hmem).2
        have hlt := (ht_mem _ hmem).1
        rw [List.getElem?_eq_getElem hlt] at hget
        have hEq : (x.items[(t[k.val]'(by simpa using k.isLt)).2],
            (t[k.val]'(by simpa using k.isLt)).2) = t[k.val]'(by simpa using k.isLt) :=
          Prod.ext (Option.some.inj hget) rfl
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hEq.symm ▸ hmem⟩
      · have ha : a.val < (t.map Prod.snd).length := by simpa using a.isLt
        have hb : b.val < (t.map Prod.snd).length := by simpa using b.isLt
        have hval : (t.map Prod.snd)[(⟨a.val, ha⟩ : Fin (t.map Prod.snd).length).val] =
            (t.map Prod.snd)[(⟨b.val, hb⟩ : Fin (t.map Prod.snd).length).val] := by
          simpa using congrArg Fin.val h
        have hinj : (⟨a.val, ha⟩ : Fin (t.map Prod.snd).length) = ⟨b.val, hb⟩ :=
          List.nodup_iff_injective_getElem.1 hnodup_idx hval
        exact Fin.ext (Fin.mk.inj hinj)
      · obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (Finset.mem_filter.1 hi).2
        refine ⟨⟨k, by simpa using hk⟩, Finset.mem_univ _, ?_⟩
        exact Fin.ext (by simp [hget])
      · have hk : k.val < t.length := by simpa using k.isLt
        have hget := (ht_mem _ (List.getElem_mem hk)).2
        have hlt := (ht_mem _ (List.getElem_mem hk)).1
        rw [List.getElem?_eq_getElem hlt] at hget
        simp [Option.some.inj hget]
    exact ht_sum.symm
  rw [Cslib.Complexity.mem_Knapsack_iff_sublist]
  constructor
  · intro hmem
    have hex_sub := (Cslib.Complexity.exists_le_coe_iff_exists_sublist
      (l := (knapsackToWPPEC x).edges)
      (fun s : Multiset WPPECEdge ↦
        (knapsackToWPPEC x).wellFormedBool = true ∧
        (s.map WPPECEdge.weight).sum ≤ (knapsackToWPPEC x).budget ∧
        ∀ g : Fin (knapsackToWPPEC x).thresholds.length,
          (knapsackToWPPEC x).thresholds[g.val] ≤
            (((knapsackToWPPEC x).vertices.zipIdx.filter (fun vi ↦
              decide (vi.1.group = g.val) &&
              decide (∃ e ∈ s, e.u = vi.2 ∨ e.v = vi.2))).map
                (fun vi ↦ vi.1.profit)).sum)).1 hmem
    obtain ⟨l, hl, _, hwt, hgrp⟩ := hex_sub
    obtain ⟨t, ht, rfl⟩ := List.sublist_map_iff.1 hl
    have hmap_fst_zip : (x.items.zipIdx).map Prod.fst = x.items := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    refine ⟨t.map Prod.fst, hmap_fst_zip ▸ ht.map Prod.fst, ?_, ?_⟩
    · simpa [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def, mkEdge,
        knapsackToWPPEC] using hwt
    · have hg0 := hgrp ⟨0, by simp [knapsackToWPPEC]⟩
      rw [hblue_sum t ht] at hg0
      simpa [List.map_map, Function.comp_def, knapsackToWPPEC] using hg0
  · rintro ⟨s, hs, hwt, hval⟩
    have hmap_fst_zip : (x.items.zipIdx).map Prod.fst = x.items := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp
    obtain ⟨t, ht, htfst⟩ := List.sublist_map_iff.1 (hmap_fst_zip.symm ▸ hs)
    rw [htfst] at hwt hval
    refine ⟨(t.map mkEdge : Multiset WPPECEdge),
      Multiset.coe_le.2 (ht.map mkEdge).subperm, hwf, ?_, ?_⟩
    · simpa [Multiset.map_coe, Multiset.sum_coe, List.map_map, Function.comp_def, mkEdge,
        knapsackToWPPEC] using hwt
    · intro g
      fin_cases g
      · change x.goal ≤ _
        rw [hblue_sum t ht]
        simpa [List.map_map, Function.comp_def] using hval
      · change 0 ≤ _
        exact Nat.zero_le _

/-- `knapsackToWPPEC` is computable in polynomial time (`main.tex:653`). -/
theorem computableInPolyTime_knapsackToWPPEC :
    ComputableInPolyTime knapsackToWPPEC Cslib.Complexity.encKnapsack encWPPEC := by
  open ComputableInPolyTime in
  have hblue : ComputableInPolyTime
      (fun x : Cslib.Complexity.KnapsackInstance ↦
        x.items.map (fun it ↦ (⟨it.value, 0⟩ : WPPECVertex)))
      Cslib.Complexity.encKnapsack (encList encWPPECVertex) := by
    have hitem : ComputableInPolyTime
        (fun it : Cslib.Complexity.Knapsack.Item ↦ (⟨it.value, 0⟩ : WPPECVertex))
        Cslib.Complexity.Knapsack.encItem encWPPECVertex :=
      encWPPECVertex_mk_polyTime
        (Cslib.Complexity.Knapsack.encItem_value_polyTime id')
        (const (encOut := encNat) 0)
    exact (map hitem).comp (Cslib.Complexity.encKnapsack_items_polyTime id')
  have hred : ComputableInPolyTime
      (fun x : Cslib.Complexity.KnapsackInstance ↦
        x.items.map (fun _ ↦ (⟨0, 1⟩ : WPPECVertex)))
      Cslib.Complexity.encKnapsack (encList encWPPECVertex) :=
    (map (const (encIn := Cslib.Complexity.Knapsack.encItem) (encOut := encWPPECVertex)
      ⟨0, 1⟩)).comp (Cslib.Complexity.encKnapsack_items_polyTime id')
  have hverts : ComputableInPolyTime (fun x ↦ (knapsackToWPPEC x).vertices)
      Cslib.Complexity.encKnapsack (encList encWPPECVertex) :=
    (listAppend encWPPECVertex).comp (hblue.prod hred)
  have hedges : ComputableInPolyTime (fun x ↦ (knapsackToWPPEC x).edges)
      Cslib.Complexity.encKnapsack (encList encWPPECEdge) := by
    let encIP := encPair Cslib.Complexity.Knapsack.encItem encUnary
    have hzip : ComputableInPolyTime (fun x : Cslib.Complexity.KnapsackInstance ↦ x.items.zipIdx)
        Cslib.Complexity.encKnapsack (encList encIP) :=
      (zipIdx Cslib.Complexity.Knapsack.encItem).comp
        (Cslib.Complexity.encKnapsack_items_polyTime id')
    have hlen : ComputableInPolyTime
        (fun q : Cslib.Complexity.KnapsackInstance × (Cslib.Complexity.Knapsack.Item × ℕ) ↦
          q.1.items.length)
        (encPair Cslib.Complexity.encKnapsack encIP) encUnary :=
      (length_list Cslib.Complexity.Knapsack.encItem).comp
        (Cslib.Complexity.encKnapsack_items_polyTime (fst Cslib.Complexity.encKnapsack encIP))
    have hidx := (snd Cslib.Complexity.encKnapsack encIP).snd'
    have hmk : ComputableInPolyTime
        (fun q : Cslib.Complexity.KnapsackInstance × (Cslib.Complexity.Knapsack.Item × ℕ) ↦
          (⟨q.2.2, q.1.items.length + q.2.2, q.2.1.weight⟩ : WPPECEdge))
        (encPair Cslib.Complexity.encKnapsack encIP) encWPPECEdge :=
      encWPPECEdge_mk_polyTime
        (unary_to_binary.comp hidx)
        (unary_to_binary.comp (unary_add' hlen hidx))
        (Cslib.Complexity.Knapsack.encItem_weight_polyTime
          ((snd Cslib.Complexity.encKnapsack encIP).fst'))
    exact mapWith hmk id' hzip
  have hthresh : ComputableInPolyTime (fun x ↦ (knapsackToWPPEC x).thresholds)
      Cslib.Complexity.encKnapsack (encList encNat) :=
    (cons encNat).comp
      ((Cslib.Complexity.encKnapsack_goal_polyTime id').prod
        (const (encOut := encList encNat) [0]))
  have hbud : ComputableInPolyTime (fun x ↦ (knapsackToWPPEC x).budget)
      Cslib.Complexity.encKnapsack encNat :=
    Cslib.Complexity.encKnapsack_capacity_polyTime id'
  exact encWPPEC_mk_polyTime hverts hedges hthresh hbud

/-- Polynomial-time many-one reduction from `Knapsack` to 2-group WP-PEC (`ω = 2`). -/
theorem polyTimeReducible_knapsack_wppecTwoGroup :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encKnapsack encWPPEC
      Cslib.Complexity.Knapsack WPPECTwoGroup :=
  ⟨knapsackToWPPEC, computableInPolyTime_knapsackToWPPEC, fun x ↦ by
    rw [mem_WPPECTwoGroup_iff, knapsackToWPPEC_mem_iff, knapsackToWPPEC_thresholds_length]
    simp⟩

/-- Polynomial-time many-one reduction from `Knapsack` to general WP-PEC. -/
theorem polyTimeReducible_knapsack_wppec :
    Cslib.Complexity.PolyTimeReducible Cslib.Complexity.encKnapsack encWPPEC
      Cslib.Complexity.Knapsack WPPEC :=
  ⟨knapsackToWPPEC, computableInPolyTime_knapsackToWPPEC, fun x ↦
    (knapsackToWPPEC_mem_iff x).symm⟩

/-- **Theorem 5 (`thm:npc-wp-pec`, `main.tex:187-190, 653`) — 2-group restriction (`ω = 2`)**:
the Weighted Prize-Collecting Partition Edge Cover decision problem is NP-complete even when the
number of vertex groups is restricted to `ω = 2`. -/
theorem theorem_npc_wp_pec_two_group :
    Cslib.Complexity.NPComplete encWPPEC WPPECTwoGroup :=
  ⟨WPPECTwoGroup.mem_NP,
    Cslib.Complexity.Knapsack_npHard.trans polyTimeReducible_knapsack_wppecTwoGroup⟩

/-- **Theorem 5 (`thm:npc-wp-pec`, `main.tex:187-190, 653`) — general form**:
the Weighted Prize-Collecting Partition Edge Cover decision problem is NP-complete. -/
theorem theorem_npc_wp_pec :
    Cslib.Complexity.NPComplete encWPPEC WPPEC :=
  ⟨WPPEC.mem_NP,
    Cslib.Complexity.Knapsack_npHard.trans polyTimeReducible_knapsack_wppec⟩

end EncodedNPCompleteness

/-! ### 3. Non-Degenerate Non-Vacuity Witnesses (YES and NO Instances) -/

section Witness

/-- Concrete 2-item YES Knapsack instance (`items = [(3, 4), (2, 3)], capacity = 3, goal = 4`)
mapped via `knapsackToWPPEC` to a 4-vertex, 2-edge, 2-group WP-PEC instance. -/
def wppecYesWitness : WPPECProblemInstance :=
  knapsackToWPPEC ⟨[⟨3, 4⟩, ⟨2, 3⟩], 3, 4⟩

/-- Concrete 2-item NO Knapsack instance (`items = [(3, 4), (2, 3)], capacity = 3, goal = 10`)
mapped via `knapsackToWPPEC` to a 4-vertex, 2-edge, 2-group WP-PEC instance. -/
def wppecNoWitness : WPPECProblemInstance :=
  knapsackToWPPEC ⟨[⟨3, 4⟩, ⟨2, 3⟩], 3, 10⟩

/-- Non-degenerate non-vacuity witness for Section 5 (`theorem_npc_wp_pec_two_group`,
`theorem_npc_wp_pec`, `mem_WPPEC_iff_abstract`): `wppecYesWitness` is a well-formed 4-vertex,
2-edge, 2-group YES instance (admitting an abstract `WPPECInstance.IsFeasibleWPPEC` solution),
while `wppecNoWitness` is a well-formed 4-vertex, 2-edge, 2-group NO instance. -/
theorem wppec_nonvacuity :
    wppecYesWitness ∈ WPPECTwoGroup ∧
    wppecYesWitness ∈ WPPEC ∧
    (∃ hwf : wppecYesWitness.wellFormedBool = true,
      ∃ E', (wppecYesWitness.toAbstract hwf).IsFeasibleWPPEC E') ∧
    wppecNoWitness ∉ WPPEC := by
  have hyesK : (⟨[⟨3, 4⟩, ⟨2, 3⟩], 3, 4⟩ : Cslib.Complexity.KnapsackInstance) ∈
      Cslib.Complexity.Knapsack := by
    rw [Cslib.Complexity.mem_Knapsack_iff_sublist]
    refine ⟨[⟨3, 4⟩], ?_, by norm_num, by norm_num⟩
    exact List.Sublist.cons_cons _ (List.nil_sublist _)
  have hnoK : (⟨[⟨3, 4⟩, ⟨2, 3⟩], 3, 10⟩ : Cslib.Complexity.KnapsackInstance) ∉
      Cslib.Complexity.Knapsack := by
    rw [Cslib.Complexity.mem_Knapsack_iff_sublist]
    rintro ⟨s, hs, _, hval⟩
    have hsum_le : (s.map Cslib.Complexity.Knapsack.Item.value).sum ≤
        (([⟨3, 4⟩, ⟨2, 3⟩] : List Cslib.Complexity.Knapsack.Item).map
          Cslib.Complexity.Knapsack.Item.value).sum :=
      List.Sublist.sum_le_sum (hs.map _) (fun _ _ ↦ Nat.zero_le _)
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsum_le
    dsimp only at hval
    omega
  have hyesW : wppecYesWitness ∈ WPPEC := (knapsackToWPPEC_mem_iff _).2 hyesK
  have hyes2 : wppecYesWitness ∈ WPPECTwoGroup :=
    mem_WPPECTwoGroup_iff.2 ⟨hyesW, knapsackToWPPEC_thresholds_length _⟩
  have hwf : wppecYesWitness.wellFormedBool = true := knapsackToWPPEC_wellFormed _
  have hnoW : wppecNoWitness ∉ WPPEC := fun h ↦ hnoK ((knapsackToWPPEC_mem_iff _).1 h)
  exact ⟨hyes2, hyesW, ⟨hwf, (mem_WPPEC_iff_abstract _ hwf).1 hyesW⟩, hnoW⟩

end Witness

end

end Papers.arxiv_2508_13055
