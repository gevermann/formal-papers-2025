module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Perrin E. Ruth, Maria K. Cameron, "Theory
   and algorithms for clusters of cycles in graphs for material networks", arXiv:2511.09732,
   https://arxiv.org/abs/2511.09732v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09732.CycleEmbedding
public import Papers.arxiv_2511_09732.ShortLoopInterchangeability

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Concrete Graph Witnesses and Source-Statement Counterexamples

This module provides concrete finite-graph non-vacuity and separation witnesses together with
formal Lean counterexamples documenting the two statement discrepancies in Perrin E. Ruth and
Maria K. Cameron, *Theory and algorithms for clusters of cycles in graphs for material networks*
(`arXiv:2511.09732v1`).

## Main declarations

* `k3Cycle`, `k3CycleVec`, `k3_cyclomaticNumber`, `k3_unique_isMCB`, `k3_relevantCycles`,
  `k3_isFCB`: witnesses on `SimpleGraph.cycleGraph 3` (`K₃`) showing unique MCB, single relevant
  cycle, and nontrivial fundamental cycle basis.
* `k4Tri012`, `k4Tri013`, `k4Tri023`, `k4Tri123`, `k4MCB`, `isMCB_k4MCB`, `k4_relevantCycles`,
  `k4_piClass_eq`, `k4_sliClass_singleton`, `k4_pi_ne_sli`, `k4_tetrahedron_polyhedron`: witnesses
  on `completeGraph (Fin 4)` (`K₄`, tetrahedron polyhedron) with cyclomatic number `3`, four
  relevant 3-cycles forming a single `pi` class of size `4` while having singleton `sli` classes,
  and the tetrahedron polyhedron in `polyhedronSpace`.
* `thetaGraph7`, `thetaD`, `thetaC1`, `thetaC2`, `thetaGraph7_cyclomaticNumber`, `isMCB_thetaMCB1`,
  `isMCB_thetaMCB2`, `thetaGraph7_sli_witness`: 7-vertex theta/bracelet graph (`ν = 2`) with two
  distinct short loop-interchangeable 6-cycles differing by a 4-cycle, demonstrating
  `(sliClass _ C₁).card ≥ 2` while every MCB meets `sliClass` in at most one cycle.
* `erratum_cyc_embed_cycleGraph3`, `erratum_dir_intchg_3_cycleGraph3`, `erratum_dir_intchg_3_K4`:
  formal counterexamples on `cycleGraph 3` and `completeGraph (Fin 4)` disproving the unguarded
  statements of `Lem:cyc_embed` (L3871) and `Lem:dir_intchg_3` (L3441).

## Source correspondence

Corresponds to `Exchangeable_Cycles_ArXiv.tex`:
* Section 3.1 (`sub:Poly`, L1739): tetrahedron `K₄` polyhedron (`k4_piClass_eq`,
  `k4_tetrahedron_polyhedron`).
* Section 3.2 (`Cor:tr_intchg_rank`): nontrivial `sli` class on `thetaGraph7`
  (`thetaGraph7_sli_witness`).
* Appendix A.2 (`Lem:dir_intchg_3`, L3441): `erratum_dir_intchg_3_cycleGraph3`,
  `erratum_dir_intchg_3_K4`.
* Appendix B (`Lem:cyc_embed`, L3871): `erratum_cyc_embed_cycleGraph3`.

## Formalization Notes

* `Lem:cyc_embed` (L3871): `erratum_cyc_embed_cycleGraph3` exhibits `u = v = 0` on
  `SimpleGraph.cycleGraph 3` (`2 * dist 0 0 = 0 < 3`) where `distanceEmbedding` fails injectivity.
* `Lem:dir_intchg_3` (L3441): `erratum_dir_intchg_3_cycleGraph3` (`C₁ = C₂`) and
  `erratum_dir_intchg_3_K4` (`C₁ ≠ C₂`) exhibit valid split triples `(X, Y, M)` where `C₂`
  belongs to `(expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁)` yet `C₂ ∉ X`,
  disproving the literal equality `filter = X` and establishing the repaired form `insert C₂ X`.
-/

public section

namespace Papers.arxiv_2511_09732

open SimpleGraph Finset

section SharedHelpers

private lemma three_le_cycleLength_of_ne_zero {V : Type*} [DecidableEq V] [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {c : G.cycleSpace} (hc : c ≠ 0) :
    3 ≤ cycleLength c := by
  obtain ⟨Γ, _, hsum, hlen⟩ := exists_finset_simpleCycle_sum_eq c
  have hne : Γ.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    subst hemp
    simp at hsum
    exact hc hsum.symm
  obtain ⟨γ, hγ⟩ := hne
  have hle : γ.length ≤ ∑ δ ∈ Γ, δ.length :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hγ
  have h3 : 3 ≤ γ.length := γ.three_le_length
  omega

private lemma cycleSpace_edge_val_eq_one_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (c : G.cycleSpace) (e : G.edgeFinset) :
    c.1 e = 1 ↔ e.1 ∈ cycleEdges c := by
  rw [mem_cycleEdges_iff]
  exact ⟨fun h ↦ ⟨e.2, h⟩, fun ⟨_, h⟩ ↦ h⟩

private lemma cycleSpace_edge_val_eq_zero_iff {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (c : G.cycleSpace) (e : G.edgeFinset) :
    c.1 e = 0 ↔ e.1 ∉ cycleEdges c := by
  rw [← cycleSpace_edge_val_eq_one_iff]
  have hz : c.1 e = 0 ∨ c.1 e = 1 := by
    generalize c.1 e = x
    fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
  rcases hz with h | h <;> simp [h]

private lemma cycleSpace_linearIndependent_of_unique_edge {ι V : Type*} [Finite ι]
    [DecidableEq V] {G : SimpleGraph V} [Fintype G.edgeSet]
    (f : ι → G.cycleSpace) (e : ι → G.edgeFinset)
    (h1 : ∀ i, (f i).1 (e i) = 1) (h0 : ∀ i j, i ≠ j → (f j).1 (e i) = 0) :
    LinearIndependent (ZMod 2) f := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have hev := congrFun (congrArg Subtype.val hg) (e i)
  simp only [Finset.sum_apply, Submodule.coe_sum, SetLike.val_smul, Pi.smul_apply,
    smul_eq_mul, Submodule.coe_zero, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single i] at hev
  · rwa [h1 i, mul_one] at hev
  · intro j _ hji
    rw [h0 i j hji.symm, mul_zero]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma isCycleBasis_of_linearIndependent_card {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {B : Finset G.cycleSpace}
    (hInd : LinearIndependent (ZMod 2) (Subtype.val : B → G.cycleSpace))
    (hcard : B.card = G.cyclomaticNumber) : IsCycleBasis G B := by
  classical
  refine ⟨hInd, ?_⟩
  have hspan : Submodule.span (ZMod 2) (Set.range (Subtype.val : B → G.cycleSpace)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq (K := ZMod 2)
    rw [finrank_span_eq_card hInd, Fintype.card_coe, hcard, finrank_cycleSpace]
  simpa [Subtype.range_coe_subtype] using hspan

private lemma sliClass_eq_singleton_of_cycleLength_eq_three {V : Type*} [DecidableEq V] [Finite V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {C : G.cycleSpace}
    (hC : C ∈ RelevantCycles G) (hlen : cycleLength C = 3) : sliClass G C = {C} := by
  ext C'
  rw [mem_sliClass_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [shortLoopInterchangeable_def] at h
    rcases h with ⟨_, _, _, Y, hYlt, hsum⟩
    have hY0 : ∀ y ∈ Y, y = 0 := by
      intro y hy
      by_contra hne
      have h3 := three_le_cycleLength_of_ne_zero hne
      have hlt := hYlt y hy
      omega
    have hsum0 : (∑ y ∈ Y, y) = 0 := Finset.sum_eq_zero hY0
    rw [hsum0, add_zero] at hsum
    exact hsum.symm
  · subst h
    exact ⟨hC, shortLoopInterchangeable_refl hC⟩

end SharedHelpers

section TriangleGraphWitness

/-- Canonical simple cycle on `SimpleGraph.cycleGraph 3` (`K₃`). -/
def k3Cycle : SimpleCycle (cycleGraph 3) :=
  SimpleCycle.ofWalk (cycleGraph.cycle 0) cycleGraph.isCycle_cycle

/-- Cycle-space vector of the unique simple cycle in `SimpleGraph.cycleGraph 3`. -/
def k3CycleVec : (cycleGraph 3).cycleSpace :=
  k3Cycle.toCycleSpace

lemma k3CycleVec_ne_zero : k3CycleVec ≠ 0 :=
  SimpleCycle.toCycleSpace_ne_zero k3Cycle

lemma cycleLength_k3CycleVec : cycleLength k3CycleVec = 3 := by
  rw [k3CycleVec, cycleLength_simpleCycle, k3Cycle, SimpleCycle.length_ofWalk,
    cycleGraph.length_cycle]

/-- `SimpleGraph.cycleGraph 3` has cyclomatic number `1`. -/
theorem k3_cyclomaticNumber : (cycleGraph 3).cyclomaticNumber = 1 := by
  let e : cycleGraph 3 ≃g completeGraph (Fin 3) :=
    { toEquiv := Equiv.refl (Fin 3)
      map_rel_iff' := by
        intro a b
        change (⊤ : SimpleGraph (Fin 3)).Adj a b ↔ (cycleGraph 3).Adj a b
        rw [cycleGraph_three_eq_top] }
  rw [e.cyclomaticNumber_eq, cyclomaticNumber_completeGraph_fin_three]

/-- The cycle space of `SimpleGraph.cycleGraph 3` has cardinality `2`, consisting solely of `0`
and `k3CycleVec`. -/
theorem k3_cycleSpace_eq_zero_or (c : (cycleGraph 3).cycleSpace) :
    c = 0 ∨ c = k3CycleVec := by
  have hcard_univ : Fintype.card (cycleGraph 3).cycleSpace = 2 := by
    rw [card_cycleSpace, k3_cyclomaticNumber, pow_one]
  have hpair_card : ({0, k3CycleVec} : Finset (cycleGraph 3).cycleSpace).card = 2 :=
    Finset.card_pair k3CycleVec_ne_zero.symm
  have huniv : ({0, k3CycleVec} : Finset (cycleGraph 3).cycleSpace) = Finset.univ :=
    Finset.eq_univ_of_card _ (hpair_card.trans hcard_univ.symm)
  have hmem : c ∈ ({0, k3CycleVec} : Finset (cycleGraph 3).cycleSpace) := by
    rw [huniv]
    exact Finset.mem_univ c
  exact Finset.mem_insert.mp hmem |> Or.imp id Finset.mem_singleton.mp

/-- `{k3CycleVec}` is the unique cycle basis of `SimpleGraph.cycleGraph 3`. -/
theorem k3_isCycleBasis_iff (B : Finset (cycleGraph 3).cycleSpace) :
    IsCycleBasis (cycleGraph 3) B ↔ B = {k3CycleVec} := by
  constructor
  · intro hB
    have hcard : B.card = 1 := by rw [hB.card_eq_cyclomaticNumber, k3_cyclomaticNumber]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    subst hb
    have hbne : b ≠ 0 := hB.1.ne_zero ⟨b, Finset.mem_singleton_self b⟩
    rcases k3_cycleSpace_eq_zero_or b with rfl | rfl
    · exact absurd rfl hbne
    · rfl
  · rintro rfl
    obtain ⟨B₀, hB₀⟩ := exists_isCycleBasis (cycleGraph 3)
    have hcard : B₀.card = 1 := by rw [hB₀.card_eq_cyclomaticNumber, k3_cyclomaticNumber]
    obtain ⟨b, hb⟩ := Finset.card_eq_one.mp hcard
    subst hb
    have hbne : b ≠ 0 := hB₀.1.ne_zero ⟨b, Finset.mem_singleton_self b⟩
    rcases k3_cycleSpace_eq_zero_or b with rfl | rfl
    · exact absurd rfl hbne
    · exact hB₀

/-- `{k3CycleVec}` is the unique minimum cycle basis of `SimpleGraph.cycleGraph 3`. -/
theorem k3_unique_isMCB :
    IsMCB (cycleGraph 3) {k3CycleVec} ∧
      ∀ M : Finset (cycleGraph 3).cycleSpace, IsMCB (cycleGraph 3) M → M = {k3CycleVec} := by
  obtain ⟨M₀, hM₀⟩ := exists_isMCB (cycleGraph 3)
  have hM₀eq : M₀ = {k3CycleVec} := (k3_isCycleBasis_iff M₀).mp hM₀.1
  subst hM₀eq
  exact ⟨hM₀, fun M hM ↦ (k3_isCycleBasis_iff M).mp hM.1⟩

/-- `RelevantCycles (cycleGraph 3)` is the singleton `{k3CycleVec}` of cardinality `1`. -/
theorem k3_relevantCycles :
    RelevantCycles (cycleGraph 3) = {k3CycleVec} ∧
      (RelevantCycles (cycleGraph 3)).card = 1 := by
  have heq : RelevantCycles (cycleGraph 3) = {k3CycleVec} := by
    ext C
    rw [mem_relevantCycles_iff, Finset.mem_singleton]
    refine ⟨fun ⟨M, hM, hCM⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [k3_unique_isMCB.2 M hM] at hCM
      exact Finset.mem_singleton.mp hCM
    · subst h
      exact ⟨{k3CycleVec}, k3_unique_isMCB.1, Finset.mem_singleton_self _⟩
  exact ⟨heq, by rw [heq, Finset.card_singleton]⟩

/-- Nontrivial fundamental cycle basis witness on `SimpleGraph.cycleGraph 3`:
`optSpanningTreeFinThree = {s(0, 1), s(1, 2)}` induces `{k3CycleVec}`. -/
theorem k3_isFCB :
    IsFCB (cycleGraph 3) optSpanningTreeFinThree {k3CycleVec} ∧
      optSpanningTreeFinThree.card = 2 := by
  have hT : (cycleGraph 3).IsSpanningForest (optSpanningTreeFinThree : Set (Sym2 (Fin 3))) := by
    rw [cycleGraph_three_eq_top]
    exact isSpanningForest_optSpanningTreeFinThree
  have hBasis :
      IsCycleBasis (cycleGraph 3) (fcbOfForest (cycleGraph 3) optSpanningTreeFinThree hT) :=
    fcbOfForest_isCycleBasis optSpanningTreeFinThree hT
  have hEq : fcbOfForest (cycleGraph 3) optSpanningTreeFinThree hT = {k3CycleVec} :=
    (k3_isCycleBasis_iff _).mp hBasis
  exact ⟨⟨hT, hEq.symm⟩, by decide⟩

end TriangleGraphWitness

section TetrahedronWitness

private def k4TriangleWalk (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (completeGraph (Fin 4)).Walk a a :=
  Walk.cons hab (Walk.cons hbc (Walk.cons hca Walk.nil))

private lemma k4TriangleWalk_isCycle (a b c : Fin 4)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (k4TriangleWalk a b c hab hbc hca).IsCycle := by
  refine (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' ?_, ?_⟩
  · simp [hab.symm, hbc, hca]
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false]
    rintro (h | h) <;> rw [Sym2.eq_iff] at h
    · rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hab h1
      · exact hca h1.symm
    · rcases h with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hca h1.symm
      · exact hbc h2

private def k4Triangle (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    SimpleCycle (completeGraph (Fin 4)) :=
  SimpleCycle.ofWalk (k4TriangleWalk a b c hab hbc hca)
    (k4TriangleWalk_isCycle a b c hab hbc hca)

private lemma k4Triangle_edges (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    (k4Triangle a b c hab hbc hca).edges = {s(a, b), s(b, c), s(c, a)} := by
  ext e
  simp [k4Triangle, k4TriangleWalk, SimpleCycle.mem_edges_ofWalk_iff]

/-- Triangle `0-1-2-0` in `completeGraph (Fin 4)`. -/
def k4Tri012 : (completeGraph (Fin 4)).cycleSpace :=
  (k4Triangle 0 1 2 (by decide) (by decide) (by decide)).toCycleSpace

/-- Triangle `0-1-3-0` in `completeGraph (Fin 4)`. -/
def k4Tri013 : (completeGraph (Fin 4)).cycleSpace :=
  (k4Triangle 0 1 3 (by decide) (by decide) (by decide)).toCycleSpace

/-- Triangle `0-2-3-0` in `completeGraph (Fin 4)`. -/
def k4Tri023 : (completeGraph (Fin 4)).cycleSpace :=
  (k4Triangle 0 2 3 (by decide) (by decide) (by decide)).toCycleSpace

/-- Triangle `1-2-3-1` in `completeGraph (Fin 4)`. -/
def k4Tri123 : (completeGraph (Fin 4)).cycleSpace :=
  (k4Triangle 1 2 3 (by decide) (by decide) (by decide)).toCycleSpace

private lemma cycleEdges_k4Tri012 :
    cycleEdges k4Tri012 = ({s(0, 1), s(1, 2), s(2, 0)} : Finset (Sym2 (Fin 4))) := by
  rw [k4Tri012, cycleEdges_simpleCycle, k4Triangle_edges]

private lemma cycleEdges_k4Tri013 :
    cycleEdges k4Tri013 = ({s(0, 1), s(1, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
  rw [k4Tri013, cycleEdges_simpleCycle, k4Triangle_edges]

private lemma cycleEdges_k4Tri023 :
    cycleEdges k4Tri023 = ({s(0, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 4))) := by
  rw [k4Tri023, cycleEdges_simpleCycle, k4Triangle_edges]

private lemma cycleEdges_k4Tri123 :
    cycleEdges k4Tri123 = ({s(1, 2), s(2, 3), s(3, 1)} : Finset (Sym2 (Fin 4))) := by
  rw [k4Tri123, cycleEdges_simpleCycle, k4Triangle_edges]

lemma cycleLength_k4Tri012 : cycleLength k4Tri012 = 3 := by
  rw [cycleLength_def, cycleEdges_k4Tri012]; decide

lemma cycleLength_k4Tri013 : cycleLength k4Tri013 = 3 := by
  rw [cycleLength_def, cycleEdges_k4Tri013]; decide

lemma cycleLength_k4Tri023 : cycleLength k4Tri023 = 3 := by
  rw [cycleLength_def, cycleEdges_k4Tri023]; decide

lemma cycleLength_k4Tri123 : cycleLength k4Tri123 = 3 := by
  rw [cycleLength_def, cycleEdges_k4Tri123]; decide

lemma k4Tri_pairwise_ne :
    k4Tri012 ≠ k4Tri013 ∧ k4Tri012 ≠ k4Tri023 ∧ k4Tri012 ≠ k4Tri123 ∧
      k4Tri013 ≠ k4Tri023 ∧ k4Tri013 ≠ k4Tri123 ∧ k4Tri023 ≠ k4Tri123 := by
  simp only [ne_eq, ← cycleEdges_eq_iff, cycleEdges_k4Tri012, cycleEdges_k4Tri013,
    cycleEdges_k4Tri023, cycleEdges_k4Tri123]
  decide

/-- The four 3-cycles of `K₄` sum to `0` in `ZMod 2` (`k4Tri123 = k4Tri012 + k4Tri013 + k4Tri023`).
-/
theorem k4Tri_sum_eq_zero :
    k4Tri012 + k4Tri013 + k4Tri023 + k4Tri123 = 0 ∧
      k4Tri123 = k4Tri012 + k4Tri013 + k4Tri023 := by
  have h1 : k4Tri123 = k4Tri012 + k4Tri013 + k4Tri023 := by
    rw [← cycleEdges_eq_iff, cycleEdges_add, cycleEdges_add,
      cycleEdges_k4Tri012, cycleEdges_k4Tri013, cycleEdges_k4Tri023, cycleEdges_k4Tri123]
    decide
  have h0 : k4Tri012 + k4Tri013 + k4Tri023 + k4Tri123 = 0 := by
    rw [← cycleEdges_eq_iff, cycleEdges_add, cycleEdges_add, cycleEdges_add, cycleEdges_zero,
      cycleEdges_k4Tri012, cycleEdges_k4Tri013, cycleEdges_k4Tri023, cycleEdges_k4Tri123]
    decide
  exact ⟨h0, h1⟩

/-- Explicit minimum cycle basis `M₀ = {k4Tri012, k4Tri013, k4Tri023}` of `completeGraph (Fin 4)`.
-/
def k4MCB : Finset (completeGraph (Fin 4)).cycleSpace :=
  {k4Tri012, k4Tri013, k4Tri023}

lemma k4MCB_card : k4MCB.card = 3 := by
  have hne := k4Tri_pairwise_ne
  rw [k4MCB, Finset.card_insert_of_notMem, Finset.card_pair hne.2.2.2.1]
  simp [hne.1, hne.2.1]

/-- `k4MCB` is a minimum cycle basis of `completeGraph (Fin 4)` with cost `9`. -/
theorem isMCB_k4MCB : IsMCB (completeGraph (Fin 4)) k4MCB := by
  have hne := k4Tri_pairwise_ne
  let f : Fin 3 → (completeGraph (Fin 4)).cycleSpace := ![k4Tri012, k4Tri013, k4Tri023]
  let e : Fin 3 → (completeGraph (Fin 4)).edgeFinset :=
    ![⟨s(1, 2), by decide⟩, ⟨s(1, 3), by decide⟩, ⟨s(2, 3), by decide⟩]
  have hf1 : ∀ i, (f i).1 (e i) = 1 := by
    intro i
    fin_cases i
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_one_iff, cycleEdges_k4Tri012]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_one_iff, cycleEdges_k4Tri013]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_one_iff, cycleEdges_k4Tri023]; decide
  have hf0 : ∀ i j, i ≠ j → (f j).1 (e i) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_k4Tri013]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_k4Tri023]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_k4Tri012]; decide
    · exact absurd rfl hij
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_k4Tri023]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_k4Tri012]; decide
    · dsimp [f, e]; rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_k4Tri013]; decide
    · exact absurd rfl hij
  have hInd_fin := cycleSpace_linearIndependent_of_unique_edge f e hf1 hf0
  have hInd :
      LinearIndependent (ZMod 2)
        (Subtype.val : k4MCB → (completeGraph (Fin 4)).cycleSpace) := by
    let g : k4MCB → Fin 3 := fun x ↦
      if x.1 = k4Tri012 then 0 else if x.1 = k4Tri013 then 1 else 2
    have hcomp : (Subtype.val : k4MCB → (completeGraph (Fin 4)).cycleSpace) = f ∘ g := by
      ext x i
      rcases x with ⟨x, hx⟩
      simp only [k4MCB, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [g, f, hne.1.symm, hne.2.1.symm, hne.2.2.2.1.symm]
    have hg : Function.Injective g := by
      intro x y hxy
      rcases x with ⟨x, hx⟩
      rcases y with ⟨y, hy⟩
      simp only [k4MCB, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        simp [g, hne.1.symm, hne.2.1.symm, hne.2.2.2.1.symm] at hxy ⊢
    rw [hcomp]
    exact hInd_fin.comp g hg
  have hBasis : IsCycleBasis (completeGraph (Fin 4)) k4MCB :=
    isCycleBasis_of_linearIndependent_card hInd
      (by rw [k4MCB_card, cyclomaticNumber_completeGraph_fin_four])
  refine ⟨hBasis, fun B hB ↦ ?_⟩
  have hcost_M0 : cycleSetCost k4MCB = 9 := by
    rw [cycleSetCost_def, k4MCB, Finset.sum_insert (by simp [hne.1, hne.2.1]),
      Finset.sum_pair hne.2.2.2.1,
      cycleLength_k4Tri012, cycleLength_k4Tri013, cycleLength_k4Tri023]
    rfl
  have hBcard : B.card = 3 := by
    rw [hB.card_eq_cyclomaticNumber, cyclomaticNumber_completeGraph_fin_four]
  have hBlen : ∀ b ∈ B, 3 ≤ cycleLength b := fun b hb ↦
    three_le_cycleLength_of_ne_zero (hB.1.ne_zero ⟨b, hb⟩)
  calc cycleSetCost k4MCB = 9 := hcost_M0
    _ = ∑ _b ∈ B, 3 := by simp [Finset.sum_const, hBcard]
    _ ≤ cycleSetCost B := Finset.sum_le_sum hBlen

/-- The relevant cycles of `completeGraph (Fin 4)` are precisely its four 3-cycles. -/
theorem k4_relevantCycles :
    RelevantCycles (completeGraph (Fin 4)) = {k4Tri012, k4Tri013, k4Tri023, k4Tri123} := by
  have hne := k4Tri_pairwise_ne
  have hexp123 : expand k4MCB k4Tri123 = k4MCB :=
    expand_eq_of_subset_sum_eq isMCB_k4MCB.1 Finset.Subset.rfl (by
      rw [k4MCB, Finset.sum_insert, Finset.sum_pair hne.2.2.2.1, k4Tri_sum_eq_zero.2]
      · abel
      · simp [hne.1, hne.2.1])
  have h123rel : k4Tri123 ∈ RelevantCycles (completeGraph (Fin 4)) := by
    refine (mem_relevantCycles_iff_exists_expand_eq_length isMCB_k4MCB k4Tri123).mpr ?_
    refine ⟨k4Tri012, ?_, ?_⟩
    · rw [hexp123, k4MCB]
      exact Finset.mem_insert_self _ _
    · rw [cycleLength_k4Tri012, cycleLength_k4Tri123]
  ext c
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hc
    obtain ⟨B, hBexp, hBlen⟩ := (mem_relevantCycles_iff_exists_expand_eq_length isMCB_k4MCB c).mp hc
    have hBM : B ∈ k4MCB := expand_subset isMCB_k4MCB.1 c hBexp
    have hc_len : cycleLength c = 3 := by
      rw [← hBlen]
      simp only [k4MCB, Finset.mem_insert, Finset.mem_singleton] at hBM
      rcases hBM with rfl | rfl | rfl
      · exact cycleLength_k4Tri012
      · exact cycleLength_k4Tri013
      · exact cycleLength_k4Tri023
    have hsub : expand k4MCB c ⊆ k4MCB := expand_subset isMCB_k4MCB.1 c
    have hsum : (∑ x ∈ expand k4MCB c, x) = c := sum_expand isMCB_k4MCB.1 c
    have h012 : k4Tri012 ∈ expand k4MCB c ∨ k4Tri012 ∉ expand k4MCB c := by tauto
    have h013 : k4Tri013 ∈ expand k4MCB c ∨ k4Tri013 ∉ expand k4MCB c := by tauto
    have h023 : k4Tri023 ∈ expand k4MCB c ∨ k4Tri023 ∉ expand k4MCB c := by tauto
    have hS : expand k4MCB c =
        (if k4Tri012 ∈ expand k4MCB c then {k4Tri012} else ∅) ∪
        (if k4Tri013 ∈ expand k4MCB c then {k4Tri013} else ∅) ∪
        (if k4Tri023 ∈ expand k4MCB c then {k4Tri023} else ∅) := by
      ext y
      constructor
      · intro hy
        have hyM := hsub hy
        simp only [k4MCB, Finset.mem_insert, Finset.mem_singleton] at hyM
        rcases hyM with rfl | rfl | rfl <;> simp [hy]
      · intro hy
        simp only [Finset.mem_union] at hy
        rcases hy with (h | h) | h <;> split_ifs at h with hm <;>
          try exact absurd h (Finset.notMem_empty _)
        all_goals rw [Finset.mem_singleton.mp h]; exact hm
    rcases h012 with h1 | h1 <;> rcases h013 with h2 | h2 <;> rcases h023 with h3 | h3
    · have hexp_all : expand k4MCB c = k4MCB := by
        rw [hS]; simp only [h1, h2, h3, ↓reduceIte]
        ext y; simp [k4MCB]
      rw [hexp_all] at hsum
      have hc_eq : c = k4Tri123 := by
        rw [← hsum, k4MCB, Finset.sum_insert, Finset.sum_pair hne.2.2.2.1, k4Tri_sum_eq_zero.2]
        · abel
        · simp [hne.1, hne.2.1]
      exact Or.inr (Or.inr (Or.inr hc_eq))
    · have hlen4 : cycleLength (k4Tri012 + k4Tri013) = 4 := by
        rw [cycleLength_def, cycleEdges_add, cycleEdges_k4Tri012, cycleEdges_k4Tri013]; decide
      rw [hS] at hsum
      simp only [h1, h2, h3, ↓reduceIte, Finset.union_empty] at hsum
      rw [Finset.sum_union (Finset.disjoint_singleton.mpr hne.1),
        Finset.sum_singleton, Finset.sum_singleton] at hsum
      rw [← hsum, hlen4] at hc_len
      omega
    · have hlen4 : cycleLength (k4Tri012 + k4Tri023) = 4 := by
        rw [cycleLength_def, cycleEdges_add, cycleEdges_k4Tri012, cycleEdges_k4Tri023]; decide
      rw [hS] at hsum
      simp only [h1, h2, h3, ↓reduceIte, Finset.union_empty] at hsum
      rw [Finset.sum_union (Finset.disjoint_singleton.mpr hne.2.1),
        Finset.sum_singleton, Finset.sum_singleton] at hsum
      rw [← hsum, hlen4] at hc_len
      omega
    · rw [hS] at hsum
      simp only [h1, h2, h3, ↓reduceIte, Finset.union_empty, Finset.sum_singleton] at hsum
      exact Or.inl hsum.symm
    · have hlen4 : cycleLength (k4Tri013 + k4Tri023) = 4 := by
        rw [cycleLength_def, cycleEdges_add, cycleEdges_k4Tri013, cycleEdges_k4Tri023]; decide
      rw [hS] at hsum
      simp only [h1, h2, h3, ↓reduceIte, Finset.empty_union] at hsum
      rw [Finset.sum_union (Finset.disjoint_singleton.mpr hne.2.2.2.1),
        Finset.sum_singleton, Finset.sum_singleton] at hsum
      rw [← hsum, hlen4] at hc_len
      omega
    · rw [hS] at hsum
      simp only [h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.union_empty,
        Finset.sum_singleton] at hsum
      exact Or.inr (Or.inl hsum.symm)
    · rw [hS] at hsum
      simp only [h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.sum_singleton] at hsum
      exact Or.inr (Or.inr (Or.inl hsum.symm))
    · rw [hS] at hsum
      simp only [h1, h2, h3, ↓reduceIte, Finset.empty_union, Finset.sum_empty] at hsum
      rw [← hsum, cycleLength_zero] at hc_len
      omega
  · rintro (rfl | rfl | rfl | rfl)
    · exact mem_relevantCycles_iff.mpr ⟨k4MCB, isMCB_k4MCB, by simp [k4MCB]⟩
    · exact mem_relevantCycles_iff.mpr ⟨k4MCB, isMCB_k4MCB, by simp [k4MCB]⟩
    · exact mem_relevantCycles_iff.mpr ⟨k4MCB, isMCB_k4MCB, by simp [k4MCB]⟩
    · exact h123rel

/-- All four 3-cycles of `completeGraph (Fin 4)` lie in the same `pi` class of cardinality `4`. -/
theorem k4_piClass_eq :
    piClass (completeGraph (Fin 4)) k4Tri012 = {k4Tri012, k4Tri013, k4Tri023, k4Tri123} ∧
      (piClass (completeGraph (Fin 4)) k4Tri012).card = 4 := by
  have hne := k4Tri_pairwise_ne
  have hrel := k4_relevantCycles
  have h012rel : k4Tri012 ∈ RelevantCycles (completeGraph (Fin 4)) := by rw [hrel]; simp
  have h013rel : k4Tri013 ∈ RelevantCycles (completeGraph (Fin 4)) := by rw [hrel]; simp
  have h023rel : k4Tri023 ∈ RelevantCycles (completeGraph (Fin 4)) := by rw [hrel]; simp
  have h123rel : k4Tri123 ∈ RelevantCycles (completeGraph (Fin 4)) := by rw [hrel]; simp
  have hexp123 : expand k4MCB k4Tri123 = k4MCB :=
    expand_eq_of_subset_sum_eq isMCB_k4MCB.1 Finset.Subset.rfl (by
      rw [k4MCB, Finset.sum_insert, Finset.sum_pair hne.2.2.2.1, k4Tri_sum_eq_zero.2]
      · abel
      · simp [hne.1, hne.2.1])
  have hpi_to : ∀ b ∈ k4MCB, cycleLength b = 3 →
      PolyhedronInterchangeable (completeGraph (Fin 4)) k4Tri123 b := by
    intro b hb hblen
    have hbrel : b ∈ RelevantCycles (completeGraph (Fin 4)) :=
      mem_relevantCycles_iff.mpr ⟨k4MCB, isMCB_k4MCB, hb⟩
    rw [polyhedronInterchangeable_def]
    refine ⟨h123rel, hbrel, k4MCB, isMCB_k4MCB, hb, ?_⟩
    exact (relevant_mcb_test isMCB_k4MCB k4Tri123).2.2 b (by rwa [hexp123])
      (hblen.trans cycleLength_k4Tri123.symm)
  have h123_012 : PolyhedronInterchangeable (completeGraph (Fin 4)) k4Tri123 k4Tri012 :=
    hpi_to k4Tri012 (by simp [k4MCB]) cycleLength_k4Tri012
  have h123_013 : PolyhedronInterchangeable (completeGraph (Fin 4)) k4Tri123 k4Tri013 :=
    hpi_to k4Tri013 (by simp [k4MCB]) cycleLength_k4Tri013
  have h123_023 : PolyhedronInterchangeable (completeGraph (Fin 4)) k4Tri123 k4Tri023 :=
    hpi_to k4Tri023 (by simp [k4MCB]) cycleLength_k4Tri023
  have h012_123 : PolyhedronInterchangeable (completeGraph (Fin 4)) k4Tri012 k4Tri123 :=
    polyhedronInterchangeable_symm h123_012
  have heq : piClass (completeGraph (Fin 4)) k4Tri012 =
      {k4Tri012, k4Tri013, k4Tri023, k4Tri123} := by
    ext c
    rw [mem_piClass_iff]
    refine ⟨fun ⟨hc, _⟩ ↦ ?_, fun hc ↦ ?_⟩
    · rwa [← hrel]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl
      · exact ⟨h012rel, polyhedronInterchangeable_refl h012rel⟩
      · exact ⟨h013rel, polyhedronInterchangeable_trans h012_123 h123_013⟩
      · exact ⟨h023rel, polyhedronInterchangeable_trans h012_123 h123_023⟩
      · exact ⟨h123rel, h012_123⟩
  have hcard : ({k4Tri012, k4Tri013, k4Tri023, k4Tri123} :
      Finset (completeGraph (Fin 4)).cycleSpace).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_pair hne.2.2.2.2.2]
    · simp [hne.2.2.2.1, hne.2.2.2.2.1]
    · simp [hne.1, hne.2.1, hne.2.2.1]
  exact ⟨heq, heq ▸ hcard⟩

/-- Every relevant cycle of `completeGraph (Fin 4)` has a singleton `sli` class. -/
theorem k4_sliClass_singleton {c : (completeGraph (Fin 4)).cycleSpace}
    (hc : c ∈ RelevantCycles (completeGraph (Fin 4))) :
    sliClass (completeGraph (Fin 4)) c = {c} ∧
      (sliClass (completeGraph (Fin 4)) c).card = 1 := by
  have hlen : cycleLength c = 3 := by
    rw [k4_relevantCycles] at hc
    simp only [Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact cycleLength_k4Tri012
    · exact cycleLength_k4Tri013
    · exact cycleLength_k4Tri023
    · exact cycleLength_k4Tri123
  have heq := sliClass_eq_singleton_of_cycleLength_eq_three hc hlen
  exact ⟨heq, by rw [heq, Finset.card_singleton]⟩

/-- Separation of `pi` and `sli` on `completeGraph (Fin 4)`: `k4Tri012` and `k4Tri013` are
polyhedron-interchangeable yet not short loop-interchangeable. -/
theorem k4_pi_ne_sli :
    PolyhedronInterchangeable (completeGraph (Fin 4)) k4Tri012 k4Tri013 ∧
      ¬ ShortLoopInterchangeable (completeGraph (Fin 4)) k4Tri012 k4Tri013 := by
  have hne := k4Tri_pairwise_ne
  have h012rel : k4Tri012 ∈ RelevantCycles (completeGraph (Fin 4)) := by
    rw [k4_relevantCycles]; simp
  have h013mem : k4Tri013 ∈ piClass (completeGraph (Fin 4)) k4Tri012 := by
    rw [k4_piClass_eq.1]; simp
  refine ⟨(mem_piClass_iff.mp h013mem).2, fun hsli ↦ ?_⟩
  have hmem : k4Tri013 ∈ sliClass (completeGraph (Fin 4)) k4Tri012 :=
    mem_sliClass_iff.mpr ⟨(mem_relevantCycles_iff.mpr ⟨k4MCB, isMCB_k4MCB, by simp [k4MCB]⟩), hsli⟩
  rw [(k4_sliClass_singleton h012rel).1, Finset.mem_singleton] at hmem
  exact hne.1 hmem.symm

/-- The tetrahedron polyhedron `polyhedronOfCycle k4MCB k4Tri123` equals
`RelevantCycles (completeGraph (Fin 4))`, sums to `0`, and defines a nonzero vector in
`polyhedronSpace (completeGraph (Fin 4))`. -/
theorem k4_tetrahedron_polyhedron :
    polyhedronOfCycle k4MCB k4Tri123 = RelevantCycles (completeGraph (Fin 4)) ∧
      relevantIndicator (polyhedronOfCycle k4MCB k4Tri123) ∈
        polyhedronSpace (completeGraph (Fin 4)) ∧
      relevantIndicator (polyhedronOfCycle k4MCB k4Tri123) ≠ 0 := by
  have hne := k4Tri_pairwise_ne
  have hnot : k4Tri123 ∉ k4MCB := by
    simp [k4MCB, hne.2.2.1.symm, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]
  have hexp : expand k4MCB k4Tri123 = k4MCB :=
    expand_eq_of_subset_sum_eq isMCB_k4MCB.1 Finset.Subset.rfl (by
      rw [k4MCB, Finset.sum_insert, Finset.sum_pair hne.2.2.2.1, k4Tri_sum_eq_zero.2]
      · abel
      · simp [hne.1, hne.2.1])
  have hpoly : polyhedronOfCycle k4MCB k4Tri123 = RelevantCycles (completeGraph (Fin 4)) := by
    rw [polyhedronOfCycle_def, hexp, k4MCB, k4_relevantCycles]
    ext c; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hmem : relevantIndicator (polyhedronOfCycle k4MCB k4Tri123) ∈
      polyhedronSpace (completeGraph (Fin 4)) := by
    rw [relevantIndicator_mem_polyhedronSpace_iff hpoly.le]
    exact sum_polyhedronOfCycle_eq_zero isMCB_k4MCB hnot
  have hnz : relevantIndicator (polyhedronOfCycle k4MCB k4Tri123) ≠ 0 := by
    classical
    intro h0
    have h012rel : k4Tri012 ∈ RelevantCycles (completeGraph (Fin 4)) := by
      rw [k4_relevantCycles]; simp
    have hval := congrFun h0 ⟨k4Tri012, h012rel⟩
    have hin : k4Tri012 ∈ polyhedronOfCycle k4MCB k4Tri123 := by rw [hpoly]; exact h012rel
    have h1 : (if k4Tri012 ∈ polyhedronOfCycle k4MCB k4Tri123 then (1 : ZMod 2) else 0) = 0 :=
      hval
    simp only [hin, ↓reduceIte] at h1
    exact one_ne_zero h1
  exact ⟨hpoly, hmem, hnz⟩

end TetrahedronWitness

section ThetaGraph7Witness

/-- The 7-vertex theta/bracelet graph on `Fin 7`: 4-cycle `0-1-2-3-0` plus path `0-4-5-6-2`. -/
@[expose] def thetaGraph7 : SimpleGraph (Fin 7) :=
  fromEdgeSet (({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 4), s(4, 5), s(5, 6), s(6, 2)} :
    Finset (Sym2 (Fin 7))) : Set (Sym2 (Fin 7)))

lemma thetaGraph7_def :
    thetaGraph7 = fromEdgeSet (({s(0, 1), s(1, 2), s(2, 3), s(3, 0),
      s(0, 4), s(4, 5), s(5, 6), s(6, 2)} : Finset (Sym2 (Fin 7))) : Set (Sym2 (Fin 7))) := by
  rfl

@[simp]
lemma thetaGraph7_adj (u v : Fin 7) :
    thetaGraph7.Adj u v ↔
      s(u, v) ∈ ({s(0, 1), s(1, 2), s(2, 3), s(3, 0),
        s(0, 4), s(4, 5), s(5, 6), s(6, 2)} : Finset (Sym2 (Fin 7))) ∧ u ≠ v := by
  simp [thetaGraph7_def, fromEdgeSet_adj]

/-- Decidable adjacency instance for `thetaGraph7`. -/
instance instDecidableRelThetaGraph7Adj : DecidableRel thetaGraph7.Adj :=
  fun u v ↦ decidable_of_iff _ (thetaGraph7_adj u v).symm

lemma thetaGraph7_edgeFinset_eq :
    thetaGraph7.edgeFinset =
      ({s(0, 1), s(1, 2), s(2, 3), s(3, 0), s(0, 4), s(4, 5), s(5, 6), s(6, 2)} :
        Finset (Sym2 (Fin 7))) := by
  decide

/-- `thetaGraph7` is connected. -/
theorem thetaGraph7_connected : thetaGraph7.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  have h0 : ∀ w : Fin 7, thetaGraph7.Reachable 0 w := by
    intro w
    fin_cases w
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : thetaGraph7.Adj 0 1)).trans (Adj.reachable (by decide))
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : thetaGraph7.Adj 0 4)).trans (Adj.reachable (by decide))
    · exact ((Adj.reachable (by decide : thetaGraph7.Adj 0 4)).trans
        (Adj.reachable (by decide : thetaGraph7.Adj 4 5))).trans (Adj.reachable (by decide))
  exact (h0 u).symm.trans (h0 v)

/-- `thetaGraph7` has cyclomatic number `ν = 2`. -/
theorem thetaGraph7_cyclomaticNumber : thetaGraph7.cyclomaticNumber = 2 := by
  rw [thetaGraph7_connected.cyclomaticNumber_eq, thetaGraph7_edgeFinset_eq]
  decide

private def thetaDWalk : thetaGraph7.Walk 0 0 :=
  Walk.cons (by decide : thetaGraph7.Adj 0 1)
    (Walk.cons (by decide : thetaGraph7.Adj 1 2)
      (Walk.cons (by decide : thetaGraph7.Adj 2 3)
        (Walk.cons (by decide : thetaGraph7.Adj 3 0) Walk.nil)))

private lemma thetaDWalk_isCycle : thetaDWalk.IsCycle := by
  dsimp only [thetaDWalk]
  exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def thetaC1Walk : thetaGraph7.Walk 0 0 :=
  Walk.cons (by decide : thetaGraph7.Adj 0 1)
    (Walk.cons (by decide : thetaGraph7.Adj 1 2)
      (Walk.cons (by decide : thetaGraph7.Adj 2 6)
        (Walk.cons (by decide : thetaGraph7.Adj 6 5)
          (Walk.cons (by decide : thetaGraph7.Adj 5 4)
            (Walk.cons (by decide : thetaGraph7.Adj 4 0) Walk.nil)))))

private lemma thetaC1Walk_isCycle : thetaC1Walk.IsCycle := by
  dsimp only [thetaC1Walk]
  exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

private def thetaC2Walk : thetaGraph7.Walk 0 0 :=
  Walk.cons (by decide : thetaGraph7.Adj 0 3)
    (Walk.cons (by decide : thetaGraph7.Adj 3 2)
      (Walk.cons (by decide : thetaGraph7.Adj 2 6)
        (Walk.cons (by decide : thetaGraph7.Adj 6 5)
          (Walk.cons (by decide : thetaGraph7.Adj 5 4)
            (Walk.cons (by decide : thetaGraph7.Adj 4 0) Walk.nil)))))

private lemma thetaC2Walk_isCycle : thetaC2Walk.IsCycle := by
  dsimp only [thetaC2Walk]
  exact (Walk.cons_isCycle_iff _ _).mpr ⟨Walk.IsPath.mk' (by decide), by decide⟩

/-- The 4-cycle `0-1-2-3-0` in `thetaGraph7`. -/
def thetaD : thetaGraph7.cycleSpace :=
  (SimpleCycle.ofWalk thetaDWalk thetaDWalk_isCycle).toCycleSpace

/-- The 6-cycle `0-1-2-6-5-4-0` in `thetaGraph7`. -/
def thetaC1 : thetaGraph7.cycleSpace :=
  (SimpleCycle.ofWalk thetaC1Walk thetaC1Walk_isCycle).toCycleSpace

/-- The 6-cycle `0-3-2-6-5-4-0` in `thetaGraph7`. -/
def thetaC2 : thetaGraph7.cycleSpace :=
  (SimpleCycle.ofWalk thetaC2Walk thetaC2Walk_isCycle).toCycleSpace

private lemma cycleEdges_thetaD :
    cycleEdges thetaD = ({s(0, 1), s(1, 2), s(2, 3), s(3, 0)} : Finset (Sym2 (Fin 7))) := by
  rw [thetaD, cycleEdges_simpleCycle]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff, thetaDWalk, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma cycleEdges_thetaC1 :
    cycleEdges thetaC1 =
      ({s(0, 1), s(1, 2), s(2, 6), s(6, 5), s(5, 4), s(4, 0)} : Finset (Sym2 (Fin 7))) := by
  rw [thetaC1, cycleEdges_simpleCycle]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff, thetaC1Walk, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

private lemma cycleEdges_thetaC2 :
    cycleEdges thetaC2 =
      ({s(0, 3), s(3, 2), s(2, 6), s(6, 5), s(5, 4), s(4, 0)} : Finset (Sym2 (Fin 7))) := by
  rw [thetaC2, cycleEdges_simpleCycle]
  ext e
  simp only [SimpleCycle.mem_edges_ofWalk_iff, thetaC2Walk, Walk.edges_cons, Walk.edges_nil,
    List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert, Finset.mem_singleton]

lemma cycleLength_thetaD : cycleLength thetaD = 4 := by
  rw [cycleLength_def, cycleEdges_thetaD]; decide

lemma cycleLength_thetaC1 : cycleLength thetaC1 = 6 := by
  rw [cycleLength_def, cycleEdges_thetaC1]; decide

lemma cycleLength_thetaC2 : cycleLength thetaC2 = 6 := by
  rw [cycleLength_def, cycleEdges_thetaC2]; decide

/-- `thetaC1` and `thetaC2` are distinct 6-cycles differing by the 4-cycle `thetaD`. -/
theorem thetaC1_eq_thetaC2_add_thetaD :
    thetaC1 ≠ thetaC2 ∧ thetaC1 = thetaC2 + thetaD := by
  have hne : thetaC1 ≠ thetaC2 := by
    rw [ne_eq, ← cycleEdges_eq_iff, cycleEdges_thetaC1, cycleEdges_thetaC2]
    decide
  have heq : thetaC1 = thetaC2 + thetaD := by
    rw [← cycleEdges_eq_iff, cycleEdges_add, cycleEdges_thetaC1, cycleEdges_thetaC2,
      cycleEdges_thetaD]
    decide
  exact ⟨hne, heq⟩

/-- Every element of `thetaGraph7.cycleSpace` is `0`, `thetaD`, `thetaC1`, or `thetaC2`. -/
theorem thetaGraph7_cycleSpace_eq (c : thetaGraph7.cycleSpace) :
    c = 0 ∨ c = thetaD ∨ c = thetaC1 ∨ c = thetaC2 := by
  have hcard_univ : Fintype.card thetaGraph7.cycleSpace = 4 := by
    rw [card_cycleSpace, thetaGraph7_cyclomaticNumber]
    decide
  have hne0D : (0 : thetaGraph7.cycleSpace) ≠ thetaD := by
    intro h; have heq := congrArg cycleLength h; rw [cycleLength_zero, cycleLength_thetaD] at heq
    omega
  have hne01 : (0 : thetaGraph7.cycleSpace) ≠ thetaC1 := by
    intro h; have heq := congrArg cycleLength h; rw [cycleLength_zero, cycleLength_thetaC1] at heq
    omega
  have hne02 : (0 : thetaGraph7.cycleSpace) ≠ thetaC2 := by
    intro h; have heq := congrArg cycleLength h; rw [cycleLength_zero, cycleLength_thetaC2] at heq
    omega
  have hneD1 : thetaD ≠ thetaC1 := by
    intro h; have heq := congrArg cycleLength h; rw [cycleLength_thetaD, cycleLength_thetaC1] at heq
    omega
  have hneD2 : thetaD ≠ thetaC2 := by
    intro h; have heq := congrArg cycleLength h; rw [cycleLength_thetaD, cycleLength_thetaC2] at heq
    omega
  have hne12 : thetaC1 ≠ thetaC2 := thetaC1_eq_thetaC2_add_thetaD.1
  have hcard4 : ({0, thetaD, thetaC1, thetaC2} : Finset thetaGraph7.cycleSpace).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair hne12]
    · simp [hneD1, hneD2]
    · simp [hne0D, hne01, hne02]
  have huniv : ({0, thetaD, thetaC1, thetaC2} : Finset thetaGraph7.cycleSpace) = Finset.univ :=
    Finset.eq_univ_of_card _ (hcard4.trans hcard_univ.symm)
  have hmem : c ∈ ({0, thetaD, thetaC1, thetaC2} : Finset thetaGraph7.cycleSpace) := by
    rw [huniv]; exact Finset.mem_univ c
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem

private lemma isMCB_theta_pair {C : thetaGraph7.cycleSpace}
    (hC : C = thetaC1 ∨ C = thetaC2) (eD eC : thetaGraph7.edgeFinset)
    (heD1 : thetaD.1 eD = 1) (heD0 : C.1 eD = 0)
    (heC1 : C.1 eC = 1) (heC0 : thetaD.1 eC = 0) :
    IsMCB thetaGraph7 {thetaD, C} := by
  have hneDC : thetaD ≠ C := by
    intro h
    have he1 := h ▸ heD0
    rw [heD1] at he1
    exact one_ne_zero he1
  have hCD_len : cycleLength C = 6 := by
    rcases hC with rfl | rfl <;> [exact cycleLength_thetaC1; exact cycleLength_thetaC2]
  let f : Fin 2 → thetaGraph7.cycleSpace := ![thetaD, C]
  let es : Fin 2 → thetaGraph7.edgeFinset := ![eD, eC]
  have hf1 : ∀ i, (f i).1 (es i) = 1 := by
    intro i
    fin_cases i <;> simp [f, es, heD1, heC1]
  have hf0 : ∀ i j, i ≠ j → (f j).1 (es i) = 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [f, es, heD0]
    · simp [f, es, heC0]
    · exact absurd rfl hij
  have hInd_fin := cycleSpace_linearIndependent_of_unique_edge f es hf1 hf0
  have hInd :
      LinearIndependent (ZMod 2)
        (Subtype.val : ↥({thetaD, C} : Finset thetaGraph7.cycleSpace) →
          thetaGraph7.cycleSpace) := by
    let g : ↥({thetaD, C} : Finset thetaGraph7.cycleSpace) → Fin 2 :=
      fun x ↦ if x.1 = thetaD then 0 else 1
    have hcomp :
        (Subtype.val : ↥({thetaD, C} : Finset thetaGraph7.cycleSpace) → thetaGraph7.cycleSpace) =
          f ∘ g := by
      ext x i
      rcases x with ⟨x, hx⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [g, f, hneDC.symm]
    have hg : Function.Injective g := by
      intro x y hxy
      rcases x with ⟨x, hx⟩
      rcases y with ⟨y, hy⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [g, hneDC.symm] at hxy ⊢
    rw [hcomp]
    exact hInd_fin.comp g hg
  have hBasis : IsCycleBasis thetaGraph7 {thetaD, C} :=
    isCycleBasis_of_linearIndependent_card hInd
      (by rw [Finset.card_pair hneDC, thetaGraph7_cyclomaticNumber])
  refine ⟨hBasis, fun B hB ↦ ?_⟩
  have hcost_pair : cycleSetCost ({thetaD, C} : Finset thetaGraph7.cycleSpace) = 10 := by
    rw [cycleSetCost_def, Finset.sum_pair hneDC, cycleLength_thetaD, hCD_len]
  have hBcard : B.card = 2 := by
    rw [hB.card_eq_cyclomaticNumber, thetaGraph7_cyclomaticNumber]
  obtain ⟨b₁, b₂, hbne, rfl⟩ := Finset.card_eq_two.mp hBcard
  have hb₁_nz : b₁ ≠ 0 := hB.1.ne_zero ⟨b₁, Finset.mem_insert_self _ _⟩
  have hb₂_nz : b₂ ≠ 0 := hB.1.ne_zero ⟨b₂, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hcostB : 10 ≤ cycleSetCost ({b₁, b₂} : Finset thetaGraph7.cycleSpace) := by
    rw [cycleSetCost_def, Finset.sum_pair hbne]
    rcases thetaGraph7_cycleSpace_eq b₁ with rfl | rfl | rfl | rfl
    · exact absurd rfl hb₁_nz
    · rcases thetaGraph7_cycleSpace_eq b₂ with rfl | rfl | rfl | rfl
      · exact absurd rfl hb₂_nz
      · exact absurd rfl hbne
      · rw [cycleLength_thetaD, cycleLength_thetaC1]
      · rw [cycleLength_thetaD, cycleLength_thetaC2]
    · rcases thetaGraph7_cycleSpace_eq b₂ with rfl | rfl | rfl | rfl
      · exact absurd rfl hb₂_nz
      · rw [cycleLength_thetaC1, cycleLength_thetaD]
      · exact absurd rfl hbne
      · rw [cycleLength_thetaC1, cycleLength_thetaC2]; omega
    · rcases thetaGraph7_cycleSpace_eq b₂ with rfl | rfl | rfl | rfl
      · exact absurd rfl hb₂_nz
      · rw [cycleLength_thetaC2, cycleLength_thetaD]
      · rw [cycleLength_thetaC2, cycleLength_thetaC1]; omega
      · exact absurd rfl hbne
  omega

/-- `{thetaD, thetaC1}` is a minimum cycle basis of `thetaGraph7`. -/
theorem isMCB_thetaMCB1 : IsMCB thetaGraph7 {thetaD, thetaC1} := by
  refine isMCB_theta_pair (Or.inl rfl) ⟨s(0, 3), by decide⟩ ⟨s(0, 4), by decide⟩ ?_ ?_ ?_ ?_
  · rw [cycleSpace_edge_val_eq_one_iff, cycleEdges_thetaD]; decide
  · rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_thetaC1]; decide
  · rw [cycleSpace_edge_val_eq_one_iff, cycleEdges_thetaC1]; decide
  · rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_thetaD]; decide

/-- `{thetaD, thetaC2}` is a minimum cycle basis of `thetaGraph7`. -/
theorem isMCB_thetaMCB2 : IsMCB thetaGraph7 {thetaD, thetaC2} := by
  refine isMCB_theta_pair (Or.inr rfl) ⟨s(0, 1), by decide⟩ ⟨s(0, 4), by decide⟩ ?_ ?_ ?_ ?_
  · rw [cycleSpace_edge_val_eq_one_iff, cycleEdges_thetaD]; decide
  · rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_thetaC2]; decide
  · rw [cycleSpace_edge_val_eq_one_iff, cycleEdges_thetaC2]; decide
  · rw [cycleSpace_edge_val_eq_zero_iff, cycleEdges_thetaD]; decide

/-- On `thetaGraph7`, `thetaC1` and `thetaC2` are distinct short loop-interchangeable 6-cycles
(`(sliClass thetaGraph7 thetaC1).card ≥ 2`), while every MCB meets `sliClass` in at most one
cycle (`Cor:tr_intchg_rank`). -/
theorem thetaGraph7_sli_witness :
    thetaC1 ≠ thetaC2 ∧
      ShortLoopInterchangeable thetaGraph7 thetaC1 thetaC2 ∧
      2 ≤ (sliClass thetaGraph7 thetaC1).card ∧
      ∀ M : Finset thetaGraph7.cycleSpace, IsMCB thetaGraph7 M →
        (M ∩ sliClass thetaGraph7 thetaC1).card ≤ 1 := by
  have hne : thetaC1 ≠ thetaC2 := thetaC1_eq_thetaC2_add_thetaD.1
  have h1rel : thetaC1 ∈ RelevantCycles thetaGraph7 :=
    mem_relevantCycles_iff.mpr
      ⟨{thetaD, thetaC1}, isMCB_thetaMCB1, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have h2rel : thetaC2 ∈ RelevantCycles thetaGraph7 :=
    mem_relevantCycles_iff.mpr
      ⟨{thetaD, thetaC2}, isMCB_thetaMCB2, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  have hsli : ShortLoopInterchangeable thetaGraph7 thetaC1 thetaC2 := by
    rw [shortLoopInterchangeable_def]
    refine ⟨h1rel, h2rel, cycleLength_thetaC1.trans cycleLength_thetaC2.symm, {thetaD}, ?_, ?_⟩
    · intro c hc
      rw [Finset.mem_singleton.mp hc, cycleLength_thetaD, cycleLength_thetaC1]
      omega
    · rw [Finset.sum_singleton]
      exact thetaC1_eq_thetaC2_add_thetaD.2
  have hsub : {thetaC1, thetaC2} ⊆ sliClass thetaGraph7 thetaC1 := by
    intro c hc
    rw [mem_sliClass_iff]
    rcases Finset.mem_insert.mp hc with rfl | hc2
    · exact ⟨h1rel, shortLoopInterchangeable_refl h1rel⟩
    · rw [Finset.mem_singleton.mp hc2]
      exact ⟨h2rel, hsli⟩
  have hcard : 2 ≤ (sliClass thetaGraph7 thetaC1).card := by
    simpa [Finset.card_pair hne] using Finset.card_le_card hsub
  exact ⟨hne, hsli, hcard, fun M hM ↦ card_inter_sliClass_le_one hM thetaC1⟩

end ThetaGraph7Witness

section SourceErrataCounterexamples

/-- **Counterexample to unguarded `Lem:cyc_embed` (`L3871`)**: on `SimpleGraph.cycleGraph 3`,
taking `u = v = 0` satisfies `2 * dist 0 0 = 0 < 3`, yet `distanceEmbedding (cycleGraph 3) 0 0`
maps both `1` and `2` to `(1, 1)`, disproving injectivity when `u ≠ v` is omitted. -/
theorem erratum_cyc_embed_cycleGraph3 :
    2 * (cycleGraph 3).dist 0 0 < 3 ∧
      (1 : Fin 3) ≠ 2 ∧
      distanceEmbedding (cycleGraph 3) 0 0 1 = distanceEmbedding (cycleGraph 3) 0 0 2 ∧
      ¬ Function.Injective (distanceEmbedding (cycleGraph 3) 0 0) := by
  have hd00 : (cycleGraph 3).dist 0 0 = 0 := SimpleGraph.dist_self
  have h1 : distanceEmbedding (cycleGraph 3) 0 0 1 = (1, 1) := by
    rw [distanceEmbedding_def, cycleGraph_dist_eq (n := 0)]
    decide
  have h2 : distanceEmbedding (cycleGraph 3) 0 0 2 = (1, 1) := by
    rw [distanceEmbedding_def, cycleGraph_dist_eq (n := 0)]
    decide
  have heq : distanceEmbedding (cycleGraph 3) 0 0 1 = distanceEmbedding (cycleGraph 3) 0 0 2 :=
    h1.trans h2.symm
  refine ⟨by omega, by decide, heq, fun hinj ↦ ?_⟩
  exact absurd (hinj heq) (by decide)

/-- **Counterexample 1 to literal equality in `Lem:dir_intchg_3` (`L3441`)**: on
`SimpleGraph.cycleGraph 3` with `C₁ = C₂ = k3CycleVec`, `X = ∅`, `Y = ∅`, and
`M = {k3CycleVec}`, all split hypotheses of `Lem:dir_intchg_3` hold, yet `k3CycleVec` lies in
`(expand M k3CycleVec).filter (fun C ↦ cycleLength C = cycleLength k3CycleVec)` while
`k3CycleVec ∉ X`, refuting `filter = X` and confirming `filter = insert k3CycleVec X`. -/
theorem erratum_dir_intchg_3_cycleGraph3 :
    let C₁ := k3CycleVec
    let C₂ := k3CycleVec
    let X : Finset (cycleGraph 3).cycleSpace := ∅
    let Y : Finset (cycleGraph 3).cycleSpace := ∅
    let M : Finset (cycleGraph 3).cycleSpace := {k3CycleVec}
    C₁ ∈ RelevantCycles (cycleGraph 3) ∧
      C₂ ∈ RelevantCycles (cycleGraph 3) ∧
      cycleLength C₁ = cycleLength C₂ ∧
      PolyhedronInterchangeable (cycleGraph 3) C₁ C₂ ∧
      (∀ C ∈ X, cycleLength C = cycleLength C₁) ∧
      C₁ ∉ X ∧ C₂ ∉ X ∧
      (∀ C ∈ Y, cycleLength C < cycleLength C₁) ∧
      IsMCB (cycleGraph 3) M ∧
      insert C₂ X ⊆ M ∧
      C₁ = C₂ + (∑ C' ∈ X, C') + ∑ C'' ∈ Y, C'' ∧
      C₂ ∈ (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) ∧
      (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) ≠ X ∧
      (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) = insert C₂ X := by
  have hrel : k3CycleVec ∈ RelevantCycles (cycleGraph 3) := by
    rw [k3_relevantCycles.1]; exact Finset.mem_singleton_self _
  have hmcb : IsMCB (cycleGraph 3) {k3CycleVec} := k3_unique_isMCB.1
  have hexp : expand ({k3CycleVec} : Finset (cycleGraph 3).cycleSpace) k3CycleVec = {k3CycleVec} :=
    expand_mem hmcb.1 (Finset.mem_singleton_self _)
  have hfilt :
      (expand ({k3CycleVec} : Finset (cycleGraph 3).cycleSpace) k3CycleVec).filter
        (fun C ↦ cycleLength C = cycleLength k3CycleVec) = {k3CycleVec} := by
    rw [hexp]
    ext C
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    rfl
  refine ⟨hrel, hrel, rfl, polyhedronInterchangeable_refl hrel,
    fun _ h ↦ (Finset.notMem_empty _ h).elim,
    Finset.notMem_empty _, Finset.notMem_empty _,
    fun _ h ↦ (Finset.notMem_empty _ h).elim, hmcb, Finset.Subset.rfl, by simp, ?_, ?_, ?_⟩
  · rw [hfilt]; exact Finset.mem_singleton_self _
  · rw [hfilt]; exact Finset.singleton_ne_empty _
  · rw [hfilt]; rfl

/-- **Counterexample 2 to literal equality in `Lem:dir_intchg_3` (`L3441`)**: on
`completeGraph (Fin 4)` with distinct cycles `C₁ = k4Tri123 ≠ k4Tri012 = C₂`, `X = {k4Tri013,
k4Tri023}`, `Y = ∅`, and `M = k4MCB`, all split hypotheses of `Lem:dir_intchg_3` hold, yet
`k4Tri012 ∈ (expand k4MCB k4Tri123).filter (fun C ↦ cycleLength C = cycleLength k4Tri123)` while
`k4Tri012 ∉ X`, refuting `filter = X` and confirming `filter = insert k4Tri012 X`. -/
theorem erratum_dir_intchg_3_K4 :
    let C₁ := k4Tri123
    let C₂ := k4Tri012
    let X : Finset (completeGraph (Fin 4)).cycleSpace := {k4Tri013, k4Tri023}
    let Y : Finset (completeGraph (Fin 4)).cycleSpace := ∅
    let M : Finset (completeGraph (Fin 4)).cycleSpace := k4MCB
    C₁ ≠ C₂ ∧
      C₁ ∈ RelevantCycles (completeGraph (Fin 4)) ∧
      C₂ ∈ RelevantCycles (completeGraph (Fin 4)) ∧
      cycleLength C₁ = cycleLength C₂ ∧
      PolyhedronInterchangeable (completeGraph (Fin 4)) C₁ C₂ ∧
      (∀ C ∈ X, cycleLength C = cycleLength C₁) ∧
      C₁ ∉ X ∧ C₂ ∉ X ∧
      (∀ C ∈ Y, cycleLength C < cycleLength C₁) ∧
      IsMCB (completeGraph (Fin 4)) M ∧
      insert C₂ X ⊆ M ∧
      C₁ = C₂ + (∑ C' ∈ X, C') + ∑ C'' ∈ Y, C'' ∧
      C₂ ∈ (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) ∧
      (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) ≠ X ∧
      (expand M C₁).filter (fun C ↦ cycleLength C = cycleLength C₁) = insert C₂ X := by
  have hne := k4Tri_pairwise_ne
  have h1rel : k4Tri123 ∈ RelevantCycles (completeGraph (Fin 4)) := by
    rw [k4_relevantCycles]; simp
  have h2rel : k4Tri012 ∈ RelevantCycles (completeGraph (Fin 4)) := by
    rw [k4_relevantCycles]; simp
  have hlen : cycleLength k4Tri123 = cycleLength k4Tri012 :=
    cycleLength_k4Tri123.trans cycleLength_k4Tri012.symm
  have hpi : PolyhedronInterchangeable (completeGraph (Fin 4)) k4Tri123 k4Tri012 := by
    have hmem : k4Tri123 ∈ piClass (completeGraph (Fin 4)) k4Tri012 := by
      rw [k4_piClass_eq.1]; simp
    exact polyhedronInterchangeable_symm (mem_piClass_iff.mp hmem).2
  have hexp : expand k4MCB k4Tri123 = k4MCB :=
    expand_eq_of_subset_sum_eq isMCB_k4MCB.1 Finset.Subset.rfl (by
      rw [k4MCB, Finset.sum_insert, Finset.sum_pair hne.2.2.2.1, k4Tri_sum_eq_zero.2]
      · abel
      · simp [hne.1, hne.2.1])
  have hfilt :
      (expand k4MCB k4Tri123).filter (fun C ↦ cycleLength C = cycleLength k4Tri123) = k4MCB := by
    rw [hexp]
    ext C
    simp only [Finset.mem_filter, k4MCB, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hC, _⟩; exact hC
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, cycleLength_k4Tri012.trans cycleLength_k4Tri123.symm⟩
      · exact ⟨Or.inr (Or.inl rfl), cycleLength_k4Tri013.trans cycleLength_k4Tri123.symm⟩
      · exact ⟨Or.inr (Or.inr rfl), cycleLength_k4Tri023.trans cycleLength_k4Tri123.symm⟩
  have hsum :
      k4Tri123 = k4Tri012 + (∑ C' ∈ ({k4Tri013, k4Tri023} :
        Finset (completeGraph (Fin 4)).cycleSpace), C') +
        ∑ C'' ∈ (∅ : Finset (completeGraph (Fin 4)).cycleSpace), C'' := by
    rw [Finset.sum_pair hne.2.2.2.1, Finset.sum_empty, add_zero, k4Tri_sum_eq_zero.2, add_assoc]
  have h012_not : k4Tri012 ∉ ({k4Tri013, k4Tri023} :
      Finset (completeGraph (Fin 4)).cycleSpace) := by
    simp [hne.1, hne.2.1]
  have h123_not : k4Tri123 ∉ ({k4Tri013, k4Tri023} :
      Finset (completeGraph (Fin 4)).cycleSpace) := by
    simp [hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]
  have hXlen : ∀ C ∈ ({k4Tri013, k4Tri023} : Finset (completeGraph (Fin 4)).cycleSpace),
      cycleLength C = cycleLength k4Tri123 := by
    intro C hC
    rcases Finset.mem_insert.mp hC with rfl | hC2
    · exact cycleLength_k4Tri013.trans cycleLength_k4Tri123.symm
    · rw [Finset.mem_singleton.mp hC2]
      exact cycleLength_k4Tri023.trans cycleLength_k4Tri123.symm
  refine ⟨hne.2.2.1.symm, h1rel, h2rel, hlen, hpi, hXlen, h123_not, h012_not,
    fun _ h ↦ (Finset.notMem_empty _ h).elim, isMCB_k4MCB, ?_, hsum, ?_, ?_, ?_⟩
  · simp [k4MCB]
  · rw [hfilt, k4MCB]; exact Finset.mem_insert_self _ _
  · intro heq
    have hmem : k4Tri012 ∈ ({k4Tri013, k4Tri023} :
        Finset (completeGraph (Fin 4)).cycleSpace) := by
      rw [← heq, hfilt, k4MCB]
      exact Finset.mem_insert_self _ _
    exact h012_not hmem
  · rw [hfilt, k4MCB]

end SourceErrataCounterexamples

end Papers.arxiv_2511_09732
