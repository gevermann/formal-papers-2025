module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Itzhaki, "Combinatorics of
   Palindromes", arXiv:2507.13671, https://arxiv.org/abs/2507.13671. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.ChromaticNumber
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.Finset.Card
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.List.GetD

/-!
# Positive and Negative String Dependencies and NP-Hardness

This module formalizes Appendix A (`Omitted details`, `main.tex:1058-1093`) of Michael Itzhaki,
*Combinatorics of Palindromes* (`arXiv:2507.13671`):

* Positive and negative string dependencies of length `ℓ` (`main.tex:1060-1074`).
* Exact combinatorial equivalence between proper vertex `k`-colorings of a finite simple graph `G`
  and length-`|V|` strings over `≤ k` symbols satisfying length-1 negative dependencies
  (`main.tex:1080-1088`).
* Claim `c:colnp` (`main.tex:1076-1090`): genuine Turing-machine NP-hardness
  (`Cslib.Complexity.NPHard`) of string reconstruction with minimal alphabet from length-1 negative
  dependencies, proved by polynomial-time reduction from `Cslib.Complexity.ChromaticNumber_npHard`.
* Immediate corollary (`main.tex:1092`): NP-hardness of minimal-alphabet string reconstruction from
  arbitrary (mixed positive and negative) dependency sets.

## Main definitions

* `Papers.arxiv_2507_13671.DependencyKind`, `Papers.arxiv_2507_13671.StringDependency`,
  `Papers.arxiv_2507_13671.SatisfiesDependency`,
  `Papers.arxiv_2507_13671.SatisfiesDependencies`: positive and negative string dependencies.
* `Papers.arxiv_2507_13671.NegDepInstance`, `Papers.arxiv_2507_13671.encNegDepInstance`,
  `Papers.arxiv_2507_13671.NegDepStringRecon`: decision problem for length-1 negative dependency
  reconstruction with alphabet size at most `k`.
* `Papers.arxiv_2507_13671.MixedDepInstance`, `Papers.arxiv_2507_13671.encMixedDepInstance`,
  `Papers.arxiv_2507_13671.MixedDepStringRecon`: decision problem for arbitrary mixed dependency
  reconstruction with alphabet size at most `k`.

## Main results

* `Papers.arxiv_2507_13671.simpleGraph_colorable_iff_negDep` and
  `Papers.arxiv_2507_13671.simpleGraph_chromaticNumber_le_iff_negDep`: exact equivalence between
  graph coloring / chromatic number and length-1 negative dependencies.
* `Papers.arxiv_2507_13671.polyTimeReducible_chromaticNumber_negDep` and
  `Papers.arxiv_2507_13671.negDepStringRecon_npHard`: Claim `c:colnp`.
* `Papers.arxiv_2507_13671.mixedDepStringRecon_npHard`: NP-hardness for mixed dependencies
  (`main.tex:1092`).
-/

public section

namespace Papers.arxiv_2507_13671

open Cslib.Complexity
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Definition: Positive and Negative String Dependencies (`main.tex:1060-1074`) -/

/-- Polarity of a string dependency (`main.tex:1060-1074`):
`positive` requires `S[i..i+ℓ-1] = S[j..j+ℓ-1]`, while `negative` requires
`S[i..i+ℓ-1] ≠ S[j..j+ℓ-1]`. -/
inductive DependencyKind where
  /-- Positive dependency `S[i..i+ℓ-1] = S[j..j+ℓ-1]`. -/
  | positive
  /-- Negative dependency `S[i..i+ℓ-1] ≠ S[j..j+ℓ-1]`. -/
  | negative
  deriving DecidableEq, Repr, Inhabited

/-- A positive or negative string dependency of length `len` between 0-indexed positions `left`
and `right` (`main.tex:1060-1074`). -/
@[ext]
structure StringDependency where
  /-- Polarity (`positive` for equality, `negative` for disequality). -/
  kind : DependencyKind
  /-- Starting index `i` of the first factor. -/
  left : ℕ
  /-- Starting index `j` of the second factor. -/
  right : ℕ
  /-- Length `ℓ` of the compared factors. -/
  len : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- A string `S : List α` satisfies a dependency `d` if both factors of length `d.len` lie inside
`S` and agree (for `positive`) or differ (for `negative`) (`main.tex:1063-1074`). -/
def SatisfiesDependency {α : Type*} (S : List α) (d : StringDependency) : Prop :=
  d.left + d.len ≤ S.length ∧ d.right + d.len ≤ S.length ∧
    match d.kind with
    | .positive => S.extract d.left (d.left + d.len) = S.extract d.right (d.right + d.len)
    | .negative => S.extract d.left (d.left + d.len) ≠ S.extract d.right (d.right + d.len)

/-- A string `S` satisfies a collection `ds` of dependencies if it satisfies every `d ∈ ds`. -/
def SatisfiesDependencies {α : Type*} (S : List α) (ds : List StringDependency) : Prop :=
  ∀ d ∈ ds, SatisfiesDependency S d

/-- Specialization of `SatisfiesDependency` to a length-1 negative dependency (`S[i] ≠ S[j]`). -/
theorem satisfiesDependency_neg_one_iff {α : Type*} {S : List α} {i j : ℕ} :
    SatisfiesDependency S ⟨.negative, i, j, 1⟩ ↔
      ∃ (hi : i < S.length) (hj : j < S.length), S[i]'hi ≠ S[j]'hj := by
  unfold SatisfiesDependency
  dsimp only
  constructor
  · rintro ⟨hi, hj, hne⟩
    refine ⟨by omega, by omega, fun heq => hne ?_⟩
    apply List.ext_getElem
    · simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
    · intro k hk1 hk2
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop] at hk1
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop, Nat.add_zero]
      exact heq
  · rintro ⟨hi, hj, hne⟩
    refine ⟨by omega, by omega, fun heq => hne ?_⟩
    have h0 := congrArg (fun l : List α => l[0]?) heq
    have hlen1 : (S.extract i (i + 1)).length = 1 := by
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
    have hlen2 : (S.extract j (j + 1)).length = 1 := by
      simp only [List.extract_eq_take_drop, List.length_take, List.length_drop]; omega
    rw [List.getElem?_eq_getElem (by omega : 0 < (S.extract i (i + 1)).length),
      List.getElem?_eq_getElem (by omega : 0 < (S.extract j (j + 1)).length)] at h0
    have hval := Option.some.inj h0
    simp only [List.extract_eq_take_drop, List.getElem_take, List.getElem_drop,
      Nat.add_zero] at hval
    exact hval

/-! ### Combinatorial Equivalence with Graph Coloring (`main.tex:1080-1088`) -/

/-- The list of length-1 negative dependencies `S[i] ≠ S[j]` induced by all edges `(i, j)` of a
simple graph `G` on `Fin n` (`main.tex:1080-1081`). -/
def graphNegDeps {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    List StringDependency :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (G.Adj i j)).map fun j =>
      ⟨.negative, i.1, j.1, 1⟩

/-- Auxiliary alphabet compression: any string `S : List ℕ` with `S.toFinset.card ≤ k` can be
relabeled by an injection into `{0, …, k - 1}` preserving all symbol equalities and disequalities.
-/
private theorem exists_relabel_lt_card {S : List ℕ} {k : ℕ} (hcard : S.toFinset.card ≤ k) :
    ∃ S' : List ℕ, ∃ hlen : S'.length = S.length,
      (∀ i (hi : i < S.length), S'[i]'(by omega) < k) ∧
      (∀ i j (hi : i < S.length) (hj : j < S.length),
        S'[i]'(by omega) = S'[j]'(by omega) ↔ S[i]'hi = S[j]'hj) := by
  let e : S.toFinset ≃ Fin S.toFinset.card := S.toFinset.equivFin
  let S' : List ℕ := List.ofFn (n := S.length) fun i =>
    (e ⟨S[i.1]'i.2, List.mem_toFinset.mpr (List.getElem_mem i.2)⟩).1
  refine ⟨S', List.length_ofFn, fun i hi => ?_, fun i j hi hj => ?_⟩
  · simp only [S', List.getElem_ofFn]
    exact lt_of_lt_of_le (e _).2 hcard
  · simp only [S', List.getElem_ofFn]
    constructor
    · intro h
      have hsub := e.injective (Fin.ext h)
      exact congrArg Subtype.val hsub
    · intro h
      congr 1
      apply congrArg e
      exact Subtype.ext h

/-- **Graph coloring equivalence** (`main.tex:1080-1088`):
A simple graph `G` on `Fin n` is `k`-colorable iff there exists a length-`n` string over at most
`k` distinct symbols satisfying all length-1 negative dependencies `graphNegDeps G`. -/
theorem simpleGraph_colorable_iff_negDep {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (k : ℕ) :
    G.Colorable k ↔
      ∃ S : List ℕ, S.length = n ∧ S.toFinset.card ≤ k ∧
        SatisfiesDependencies S (graphNegDeps G) := by
  constructor
  · rintro ⟨ψ⟩
    let S : List ℕ := List.ofFn fun i : Fin n => (ψ i).1
    refine ⟨S, List.length_ofFn, ?_, fun d hd => ?_⟩
    · have hsub : S.toFinset ⊆ Finset.range k := by
        intro c hc
        rw [List.mem_toFinset, List.mem_iff_getElem] at hc
        obtain ⟨i, hi, rfl⟩ := hc
        simp only [S, List.length_ofFn] at hi
        simp only [S, List.getElem_ofFn, Finset.mem_range]
        exact (ψ ⟨i, hi⟩).2
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
    · simp only [graphNegDeps, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq] at hd
      obtain ⟨i, j, hadj, rfl⟩ := hd
      rw [satisfiesDependency_neg_one_iff]
      refine ⟨by simp only [S, List.length_ofFn]; exact i.2,
        by simp only [S, List.length_ofFn]; exact j.2, fun heq => ?_⟩
      simp only [S, List.getElem_ofFn] at heq
      exact ψ.valid hadj (Fin.ext heq)
  · rintro ⟨S, hlen, hcard, hsat⟩
    obtain ⟨S', hlen', hlt', heq_iff⟩ := exists_relabel_lt_card hcard
    refine ⟨SimpleGraph.Coloring.mk
      (fun i : Fin n => ⟨S'[i.1]'(by omega), hlt' i.1 (by omega)⟩)
      (fun {i j} hadj => ?_)⟩
    have hmem : (⟨.negative, i.1, j.1, 1⟩ : StringDependency) ∈ graphNegDeps G := by
      simp only [graphNegDeps, List.mem_flatMap, List.mem_map, List.mem_filter,
        List.mem_finRange, true_and, decide_eq_true_eq]
      exact ⟨i, j, hadj, rfl⟩
    have hne := (satisfiesDependency_neg_one_iff.mp (hsat _ hmem)).2.2
    intro hcol
    have hval : S'[i.1]'(by omega) = S'[j.1]'(by omega) := congrArg Fin.val hcol
    exact hne ((heq_iff i.1 j.1 (by omega) (by omega)).mp hval)

/-- Equivalently, `G.chromaticNumber ≤ k` iff a length-`n` string over at most `k` symbols
satisfies `graphNegDeps G` (`main.tex:1087-1089`). -/
theorem simpleGraph_chromaticNumber_le_iff_negDep {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (k : ℕ) :
    G.chromaticNumber ≤ k ↔
      ∃ S : List ℕ, S.length = n ∧ S.toFinset.card ≤ k ∧
        SatisfiesDependencies S (graphNegDeps G) := by
  rw [SimpleGraph.chromaticNumber_le_iff_colorable]
  exact simpleGraph_colorable_iff_negDep G k

/-! ### Claim `c:colnp`: NP-Hardness of Length-1 Negative Dependency Reconstruction -/

/-- Instance `(strLen, negPairs, maxAlphabet)` of minimal-alphabet string reconstruction from
length-1 negative dependencies (`c:colnp`, `main.tex:1076-1090`). -/
@[ext]
structure NegDepInstance where
  /-- Length `n` of the string `S`. -/
  strLen : ℕ
  /-- Length-1 negative dependency pairs `(i, j)` requiring `S[i] ≠ S[j]`. -/
  negPairs : List (ℕ × ℕ)
  /-- Upper bound `k` on the alphabet size of `S`. -/
  maxAlphabet : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Tuple encoding of `NegDepInstance` as `(strLen, (negPairs, maxAlphabet))` in binary framing. -/
private abbrev encNegDepTuple : (ℕ × (List (ℕ × ℕ) × ℕ)) ↪ List Bool :=
  encPair encNat (encPair (encList (encPair encNat encNat)) encNat)

/-- Standard binary framing encoding of `NegDepInstance`. -/
def encNegDepInstance : NegDepInstance ↪ List Bool :=
  ⟨fun x => encNegDepTuple (x.strLen, (x.negPairs, x.maxAlphabet)),
    fun a b h => by
      have hp := encNegDepTuple.injective h
      exact NegDepInstance.ext (congrArg Prod.fst hp)
        (congrArg (fun p => p.2.1) hp) (congrArg (fun p => p.2.2) hp)⟩

/-- Decision problem for **Claim `c:colnp`** (`main.tex:1076-1090`): given `(n, A, k)` where `A`
consists of length-1 negative dependencies `S[i] ≠ S[j]`, decide whether there exists a string `S`
of length `n` over at most `k` distinct symbols satisfying all dependencies in `A`. -/
def NegDepStringRecon : Set NegDepInstance :=
  { x | ∃ S : List ℕ, S.length = x.strLen ∧ S.toFinset.card ≤ x.maxAlphabet ∧
      SatisfiesDependencies S (x.negPairs.map fun p => ⟨.negative, p.1, p.2, 1⟩) }

/-- Polynomial-time reduction from `ChromaticNumber` to `NegDepStringRecon` (`main.tex:1080-1089`):
enumerates the distinct declared vertices `V = x.graph.distinctVertices` and maps each valid edge
`(u, v)` between distinct declared vertices to the length-1 negative dependency
`(V.idxOf u, V.idxOf v)`. -/
def chromaticNumberToNegDep (x : ChromaticNumberInstance) : NegDepInstance :=
  let V := x.graph.distinctVertices
  let validEdges := x.graph.edges.filter fun e =>
    decide (e.1 ≠ e.2) && (decide (e.1 ∈ V) && decide (e.2 ∈ V))
  let pairs := validEdges.map fun e => (V.idxOf e.1, V.idxOf e.2)
  ⟨V.length, pairs, x.colors⟩

private theorem computableInPolyTime_chromaticNumberToNegDep :
    ComputableInPolyTime chromaticNumberToNegDep encChromaticNumber encNegDepInstance := by
  let toTuple : ChromaticNumberInstance → ℕ × (List (ℕ × ℕ) × ℕ) := fun x =>
    let V := x.graph.distinctVertices
    let validEdges := x.graph.edges.filter fun e =>
      decide (e.1 ≠ e.2) && (decide (e.1 ∈ V) && decide (e.2 ∈ V))
    let pairs := validEdges.map fun e => (V.idxOf e.1, V.idxOf e.2)
    (V.length, (pairs, x.colors))
  let fromTuple : ℕ × (List (ℕ × ℕ) × ℕ) → NegDepInstance := fun t => ⟨t.1, t.2.1, t.2.2⟩
  have hfrom : ComputableInPolyTime fromTuple encNegDepTuple encNegDepInstance :=
    of_eq fun _ => rfl
  have hgraph : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.graph)
      encChromaticNumber encGraph := encChromaticNumber_graph_polyTime id'
  have hV : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.graph.distinctVertices)
      encChromaticNumber (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp hgraph
  have hlen : ComputableInPolyTime
      (fun x : ChromaticNumberInstance => x.graph.distinctVertices.length)
      encChromaticNumber encNat :=
    unary_to_binary.comp ((ComputableInPolyTime.length (enc := encNat)).comp hV)
  have hedges : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.graph.edges)
      encChromaticNumber (encList (encPair encNat encNat)) :=
    encGraph_edges_polyTime hgraph
  let encP := encPair encChromaticNumber (encPair encNat encNat)
  have hVp : ComputableInPolyTime
      (fun p : ChromaticNumberInstance × (ℕ × ℕ) => p.1.graph.distinctVertices)
      encP (encList encNat) :=
    hV.comp (fst encChromaticNumber (encPair encNat encNat))
  have he1 : ComputableInPolyTime
      (fun p : ChromaticNumberInstance × (ℕ × ℕ) => p.2.1) encP encNat :=
    (fst encNat encNat).comp (snd encChromaticNumber (encPair encNat encNat))
  have he2 : ComputableInPolyTime
      (fun p : ChromaticNumberInstance × (ℕ × ℕ) => p.2.2) encP encNat :=
    (snd encNat encNat).comp (snd encChromaticNumber (encPair encNat encNat))
  have hpred : ComputableInPolyTime
      (fun p : ChromaticNumberInstance × (ℕ × ℕ) =>
        decide (p.2.1 ≠ p.2.2) &&
          (decide (p.2.1 ∈ p.1.graph.distinctVertices) &&
            decide (p.2.2 ∈ p.1.graph.distinctVertices)))
      encP encBool :=
    bool_and.comp ((decide_ne he1 he2).prod
      (bool_and.comp ((decide_mem hVp he1).prod (decide_mem hVp he2))))
  have hfilt : ComputableInPolyTime
      (fun x : ChromaticNumberInstance =>
        x.graph.edges.filter fun e =>
          decide (e.1 ≠ e.2) &&
            (decide (e.1 ∈ x.graph.distinctVertices) &&
              decide (e.2 ∈ x.graph.distinctVertices)))
      encChromaticNumber (encList (encPair encNat encNat)) :=
    filterWithInput hedges hpred
  have hidx1 : ComputableInPolyTime
      (fun p : ChromaticNumberInstance × (ℕ × ℕ) => p.1.graph.distinctVertices.idxOf p.2.1)
      encP encNat :=
    unary_to_binary.comp (idxOfWithInput hVp he1)
  have hidx2 : ComputableInPolyTime
      (fun p : ChromaticNumberInstance × (ℕ × ℕ) => p.1.graph.distinctVertices.idxOf p.2.2)
      encP encNat :=
    unary_to_binary.comp (idxOfWithInput hVp he2)
  have hpairs : ComputableInPolyTime
      (fun x : ChromaticNumberInstance =>
        (x.graph.edges.filter fun e =>
          decide (e.1 ≠ e.2) &&
            (decide (e.1 ∈ x.graph.distinctVertices) &&
              decide (e.2 ∈ x.graph.distinctVertices))).map
          fun e => (x.graph.distinctVertices.idxOf e.1, x.graph.distinctVertices.idxOf e.2))
      encChromaticNumber (encList (encPair encNat encNat)) :=
    mapWithInput hfilt (hidx1.prod hidx2)
  have hcol : ComputableInPolyTime (fun x : ChromaticNumberInstance => x.colors)
      encChromaticNumber encNat := encChromaticNumber_colors_polyTime id'
  have htuple : ComputableInPolyTime toTuple encChromaticNumber encNegDepTuple :=
    hlen.prod (hpairs.prod hcol)
  exact (hfrom.comp htuple).of_enc_eq fun _ => rfl

private theorem chromaticNumberToNegDep_mem_iff (x : ChromaticNumberInstance) :
    x ∈ ChromaticNumber ↔ chromaticNumberToNegDep x ∈ NegDepStringRecon := by
  rcases x with ⟨G, k⟩
  rw [mem_ChromaticNumber_iff, mem_KColoring_iff]
  set V := G.distinctVertices
  have hnodup : V.Nodup := G.nodup_distinctVertices
  constructor
  · rintro ⟨c, hc, hadj⟩
    refine ⟨V.map c, List.length_map _, ?_, fun d hd => ?_⟩
    · have hsub : (V.map c).toFinset ⊆ Finset.range k := by
        intro y hy
        rw [List.mem_toFinset, List.mem_map] at hy
        obtain ⟨v, hv, rfl⟩ := hy
        exact Finset.mem_range.mpr (hc v (Graph.mem_distinctVertices.mp hv))
      exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range]; exact le_rfl)
    · simp only [chromaticNumberToNegDep, List.mem_map, List.mem_filter, Bool.and_eq_true,
        decide_eq_true_eq] at hd
      obtain ⟨p, ⟨e, ⟨he_mem, hne, huV, hvV⟩, rfl⟩, rfl⟩ := hd
      rw [satisfiesDependency_neg_one_iff]
      have hi : V.idxOf e.1 < V.length := List.idxOf_lt_length_iff.mpr huV
      have hj : V.idxOf e.2 < V.length := List.idxOf_lt_length_iff.mpr hvV
      refine ⟨by rw [List.length_map]; exact hi, by rw [List.length_map]; exact hj, ?_⟩
      rw [List.getElem_map, List.getElem_map, List.getElem_idxOf hi, List.getElem_idxOf hj]
      have hadj_e : G.toSimpleGraph.Adj e.1 e.2 :=
        Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl he_mem⟩
      exact hadj e.1 (Graph.mem_distinctVertices.mp huV) e.2
        (Graph.mem_distinctVertices.mp hvV) hadj_e
  · rintro ⟨S, hlen, hcard, hsat⟩
    change S.length = V.length at hlen
    change S.toFinset.card ≤ k at hcard
    obtain ⟨S', hlen', hlt', heq_iff⟩ := exists_relabel_lt_card hcard
    refine ⟨fun v => S'.getD (V.idxOf v) 0, fun v hv => ?_, fun u hu v hv hadj => ?_⟩
    · dsimp only
      have hvV : v ∈ V := Graph.mem_distinctVertices.mpr hv
      have hi : V.idxOf v < V.length := List.idxOf_lt_length_iff.mpr hvV
      rw [List.getD_eq_getElem S' 0 (by omega)]
      exact hlt' (V.idxOf v) (by omega)
    · dsimp only
      have huV : u ∈ V := Graph.mem_distinctVertices.mpr hu
      have hvV : v ∈ V := Graph.mem_distinctVertices.mpr hv
      have hiu : V.idxOf u < V.length := List.idxOf_lt_length_iff.mpr huV
      have hiv : V.idxOf v < V.length := List.idxOf_lt_length_iff.mpr hvV
      rw [List.getD_eq_getElem S' 0 (by omega), List.getD_eq_getElem S' 0 (by omega)]
      obtain ⟨hne, hedge | hedge⟩ := Graph.toSimpleGraph_adj.mp hadj
      · have hmem : (⟨.negative, V.idxOf u, V.idxOf v, 1⟩ : StringDependency) ∈
            (chromaticNumberToNegDep ⟨G, k⟩).negPairs.map fun p => ⟨.negative, p.1, p.2, 1⟩ := by
          simp only [chromaticNumberToNegDep, List.mem_map, List.mem_filter, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨(V.idxOf u, V.idxOf v), ⟨(u, v), ⟨hedge, hne, huV, hvV⟩, rfl⟩, rfl⟩
        have hS_ne := (satisfiesDependency_neg_one_iff.mp (hsat _ hmem)).2.2
        intro heq'
        exact hS_ne ((heq_iff (V.idxOf u) (V.idxOf v) (by omega) (by omega)).mp heq')
      · have hmem : (⟨.negative, V.idxOf v, V.idxOf u, 1⟩ : StringDependency) ∈
            (chromaticNumberToNegDep ⟨G, k⟩).negPairs.map fun p => ⟨.negative, p.1, p.2, 1⟩ := by
          simp only [chromaticNumberToNegDep, List.mem_map, List.mem_filter, Bool.and_eq_true,
            decide_eq_true_eq]
          exact ⟨(V.idxOf v, V.idxOf u), ⟨(v, u), ⟨hedge, hne.symm, hvV, huV⟩, rfl⟩, rfl⟩
        have hS_ne := (satisfiesDependency_neg_one_iff.mp (hsat _ hmem)).2.2
        intro heq'
        exact hS_ne ((heq_iff (V.idxOf v) (V.idxOf u) (by omega) (by omega)).mp heq'.symm)

/-- Polynomial-time many-one reduction from `ChromaticNumber` to `NegDepStringRecon`. -/
theorem polyTimeReducible_chromaticNumber_negDep :
    PolyTimeReducible encChromaticNumber encNegDepInstance ChromaticNumber NegDepStringRecon :=
  ⟨chromaticNumberToNegDep, computableInPolyTime_chromaticNumberToNegDep,
    chromaticNumberToNegDep_mem_iff⟩

/-- **Claim `c:colnp`** (`main.tex:1076-1090`):
Reconstructing a string with minimal alphabet from a set of dependencies containing only length-1
negative dependencies is NP-hard (with respect to multi-tape Turing-machine polynomial-time
reductions from `Cslib.Complexity.ChromaticNumber_npHard`). -/
theorem negDepStringRecon_npHard : NPHard encNegDepInstance NegDepStringRecon :=
  ChromaticNumber_npHard.trans polyTimeReducible_chromaticNumber_negDep

/-! ### Immediate Corollary: Mixed Positive and Negative Dependencies (`main.tex:1092`) -/

/-- Binary encoding of `DependencyKind` (`positive ↦ false`, `negative ↦ true`). -/
def encDependencyKind : DependencyKind ↪ List Bool :=
  ⟨fun k => encBool (match k with | .positive => false | .negative => true),
    fun a b h => by
      have hb := encBool.injective h
      cases a <;> cases b <;> simp_all⟩

private abbrev encStringDepTuple : (DependencyKind × (ℕ × (ℕ × ℕ))) ↪ List Bool :=
  encPair encDependencyKind (encPair encNat (encPair encNat encNat))

/-- Binary framing encoding of `StringDependency`. -/
def encStringDependency : StringDependency ↪ List Bool :=
  ⟨fun d => encStringDepTuple (d.kind, (d.left, (d.right, d.len))),
    fun a b h => by
      have hp := encStringDepTuple.injective h
      exact StringDependency.ext (congrArg Prod.fst hp)
        (congrArg (fun p => p.2.1) hp)
        (congrArg (fun p => p.2.2.1) hp)
        (congrArg (fun p => p.2.2.2) hp)⟩

/-- Instance `(strLen, deps, maxAlphabet)` of minimal-alphabet string reconstruction from an
arbitrary set of mixed positive and negative dependencies (`main.tex:1092`). -/
@[ext]
structure MixedDepInstance where
  /-- Length `n` of the string `S`. -/
  strLen : ℕ
  /-- Arbitrary list of positive and negative string dependencies. -/
  deps : List StringDependency
  /-- Upper bound `k` on the alphabet size of `S`. -/
  maxAlphabet : ℕ
  deriving DecidableEq, Repr, Inhabited

private abbrev encMixedDepTuple : (ℕ × (List StringDependency × ℕ)) ↪ List Bool :=
  encPair encNat (encPair (encList encStringDependency) encNat)

/-- Standard binary framing encoding of `MixedDepInstance`. -/
def encMixedDepInstance : MixedDepInstance ↪ List Bool :=
  ⟨fun x => encMixedDepTuple (x.strLen, (x.deps, x.maxAlphabet)),
    fun a b h => by
      have hp := encMixedDepTuple.injective h
      exact MixedDepInstance.ext (congrArg Prod.fst hp)
        (congrArg (fun p => p.2.1) hp) (congrArg (fun p => p.2.2) hp)⟩

/-- Decision problem for arbitrary mixed positive/negative string dependencies (`main.tex:1092`). -/
def MixedDepStringRecon : Set MixedDepInstance :=
  { x | ∃ S : List ℕ, S.length = x.strLen ∧ S.toFinset.card ≤ x.maxAlphabet ∧
      SatisfiesDependencies S x.deps }

/-- Embed a length-1 negative dependency instance into a general mixed dependency instance. -/
def negDepToMixedDep (x : NegDepInstance) : MixedDepInstance :=
  ⟨x.strLen, x.negPairs.map fun p => ⟨.negative, p.1, p.2, 1⟩, x.maxAlphabet⟩

private theorem computableInPolyTime_negDepToMixedDep :
    ComputableInPolyTime negDepToMixedDep encNegDepInstance encMixedDepInstance := by
  let unpack : NegDepInstance → ℕ × (List (ℕ × ℕ) × ℕ) :=
    fun x => (x.strLen, (x.negPairs, x.maxAlphabet))
  have hunpack : ComputableInPolyTime unpack encNegDepInstance encNegDepTuple :=
    of_eq fun _ => rfl
  let mkDepTuple : ℕ × ℕ → DependencyKind × (ℕ × (ℕ × ℕ)) :=
    fun p => (.negative, (p.1, (p.2, 1)))
  let depFromTuple : DependencyKind × (ℕ × (ℕ × ℕ)) → StringDependency :=
    fun t => ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  have hdepFrom : ComputableInPolyTime depFromTuple encStringDepTuple encStringDependency :=
    of_eq fun _ => rfl
  have hmkDep :
      ComputableInPolyTime (fun p : ℕ × ℕ => (⟨.negative, p.1, p.2, 1⟩ : StringDependency))
      (encPair encNat encNat) encStringDependency := by
    have ht : ComputableInPolyTime mkDepTuple (encPair encNat encNat) encStringDepTuple := by
      exact (const DependencyKind.negative).prod
        ((fst encNat encNat).prod ((snd encNat encNat).prod (const (1 : ℕ))))
    exact hdepFrom.comp ht
  have hstrLen : ComputableInPolyTime (fun x : NegDepInstance => x.strLen)
      encNegDepInstance encNat := (fst _ _).comp hunpack
  have hpairs : ComputableInPolyTime (fun x : NegDepInstance => x.negPairs)
      encNegDepInstance (encList (encPair encNat encNat)) :=
    (fst _ _).comp ((snd _ _).comp hunpack)
  have hmax : ComputableInPolyTime (fun x : NegDepInstance => x.maxAlphabet)
      encNegDepInstance encNat :=
    (snd _ _).comp ((snd _ _).comp hunpack)
  have hmap : ComputableInPolyTime
      (fun x : NegDepInstance =>
        x.negPairs.map fun p => (⟨.negative, p.1, p.2, 1⟩ : StringDependency))
      encNegDepInstance (encList encStringDependency) :=
    (ComputableInPolyTime.map hmkDep).comp hpairs
  let pack : ℕ × (List StringDependency × ℕ) → MixedDepInstance := fun t => ⟨t.1, t.2.1, t.2.2⟩
  have hpack : ComputableInPolyTime pack encMixedDepTuple encMixedDepInstance :=
    of_eq fun _ => rfl
  exact hpack.comp (hstrLen.prod (hmap.prod hmax))

/-- Polynomial-time many-one reduction from `NegDepStringRecon` to `MixedDepStringRecon`. -/
theorem polyTimeReducible_negDep_mixedDep :
    PolyTimeReducible encNegDepInstance encMixedDepInstance
      NegDepStringRecon MixedDepStringRecon :=
  ⟨negDepToMixedDep, computableInPolyTime_negDepToMixedDep, fun _ => Iff.rfl⟩

/-- **Corollary (Appendix A)** (`main.tex:1092`):
Reconstructing a string with minimal alphabet from an arbitrary (mixed positive and negative)
dependency set is NP-hard. -/
theorem mixedDepStringRecon_npHard : NPHard encMixedDepInstance MixedDepStringRecon :=
  negDepStringRecon_npHard.trans polyTimeReducible_negDep_mixedDep

end Papers.arxiv_2507_13671
