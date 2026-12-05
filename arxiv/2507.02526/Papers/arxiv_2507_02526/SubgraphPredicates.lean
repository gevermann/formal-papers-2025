module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris J Mitchell, Peter R Wild, "New
   orientable sequences", arXiv:2507.02526, https://arxiv.org/abs/2507.02526, DOI:
   https://doi.org/10.1007/s00236-026-00528-z. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_02526.DeBruijnSubgraphs
import Mathlib.Tactic.Ring

/-!
# Eulerian, Antisymmetric, and Antinegasymmetric Subgraph Predicates

Spanning-subgraph predicates on order-$d$ $k$-ary de Bruijn digraphs and concrete `ZMod 3`
non-vacuity witnesses (`arXiv:2507.02526v1`, Chris J. Mitchell and Peter R. Wild,
*New orientable sequences*, Lean with standard axioms):

1. **Connectivity and Eulerianity predicates (`IsActiveConnected`, `IsEulerianDigraph`)**:
   active-vertex connectedness and balanced finite digraphs, including Euler's closed-trail
   equivalence `isEulerianDigraph_iff_exists_closed_isEulerianTrail`.
2. **Antisymmetry and antinegasymmetry predicates**:
   `IsAntisymmetricSubgraph` and `IsAntinegasymmetricSubgraph`, inclusion in $B_k^*(d)$, and
   word-predicate characterizations `isAntisymmetricSubgraph_wordSubdigraph_iff` and
   `isAntinegasymmetricSubgraph_wordSubdigraph_iff`.
3. **Concrete non-vacuity subgraph witnesses over `ZMod 3`**:
   `isAntisymmetric_and_isEulerian_edgeSubgraph_ternaryModSeq` and
   `exists_antinegasymmetric_and_word_predicate_witnesses`.

## Main declarations

- `IsActiveConnected`, `isActiveConnected_iff`, `isActiveConnected_of_isStronglyConnected`,
  `isActiveConnected_of_reflTransGen_active`, `isActive_iff_inDegree_pos_of_isBalanced`
- `IsEulerianDigraph`, `isEulerianDigraph_iff_exists_closed_isEulerianTrail`
- `IsAntisymmetricSubgraph`, `IsAntisymmetricSubgraph.le_asymDeBruijnDigraph`,
  `isAntisymmetricSubgraph_wordSubdigraph_iff`
- `IsAntinegasymmetricSubgraph`, `isAntinegasymmetricSubgraph_wordSubdigraph_iff`
- `isAntisymmetric_and_isEulerian_edgeSubgraph_ternaryModSeq`,
  `exists_antinegasymmetric_and_word_predicate_witnesses`

## Source correspondence

Formalizes the subgraph predicates of `arXiv:2507.02526`
(`Orientable_tuple_construction_250703_w_bbl.tex`, `arXiv:2507.02526v1`):
- Section 3.2 (`\label{definition;Eulerian}`,
  lines 836–856): `IsActiveConnected`, `IsEulerianDigraph`, and `IsAntisymmetricSubgraph`.
- Section 5.2 (lines 1150–1157): `IsAntinegasymmetricSubgraph` (Definition 5.3).

## Formalization notes

Formalization note on Section 3.2 Definition 3.2 (`\label{definition:antisymmetric}`, line 849 of
`arXiv:2507.02526v1`):
- Antisymmetry of a subgraph of $B_k(d)$ is stated with $d \ge 2$, whereas Lemma 3.4, Theorem 3.5,
  Lemma 4.3, and Theorem 4.4 apply antisymmetry in $B_k(n - 1)$ for all $n \ge 2$ (including
  $n = 2$, where $d = n - 1 = 1$). `IsAntisymmetricSubgraph k d` accordingly requires $1 \le d$,
  matching Definition 5.3 (`IsAntinegasymmetricSubgraph`).
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2507_02526

/-! ### 1. Eulerian, Antisymmetric, and Antinegasymmetric Subgraph Predicates -/

section SubgraphPredicates

/-- A digraph `D` is active-connected if the induced subdigraph on its active (non-isolated)
vertices has a connected underlying simple graph. -/
def IsActiveConnected {V : Type*} (D : Digraph V) : Prop :=
  (D.induce {v : V | D.IsActive v}).toSimpleGraphInclusive.Connected
lemma isActiveConnected_def {V : Type*} (D : Digraph V) :
    IsActiveConnected D = (D.induce {v : V | D.IsActive v}).toSimpleGraphInclusive.Connected := rfl

/-- Characterization of `IsActiveConnected D`: `D` has at least one active vertex, and any two
active vertices are connected by a walk in `D.toSimpleGraphInclusive`. -/
theorem isActiveConnected_iff {V : Type*} {D : Digraph V} :
    IsActiveConnected D ↔
      (∃ v : V, D.IsActive v) ∧
        ∀ u v : V, D.IsActive u → D.IsActive v → D.toSimpleGraphInclusive.Reachable u v := by
  let S : Set V := {v : V | D.IsActive v}
  let G := (D.induce S).toSimpleGraphInclusive
  constructor
  · intro hconn
    obtain ⟨⟨v₀, hv₀⟩⟩ := hconn.nonempty
    refine ⟨⟨v₀, hv₀⟩, fun u v hu hv ↦ ?_⟩
    obtain ⟨walk⟩ := hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    have hmap : ∀ {a b : S}, G.Walk a b → D.toSimpleGraphInclusive.Reachable a.1 b.1 := by
      intro a b w; induction w with
      | nil => exact .refl _
      | @cons x y z hadj _ ih =>
        have hxy : D.toSimpleGraphInclusive.Adj x.1 y.1 :=
          ⟨fun heq ↦ hadj.1 (Subtype.ext heq),
            hadj.2.imp Digraph.induce_adj.mp Digraph.induce_adj.mp⟩
        exact (SimpleGraph.Adj.reachable hxy).trans ih
    exact hmap walk
  · rintro ⟨⟨v₀, hv₀⟩, hreach⟩
    have : Nonempty S := ⟨⟨v₀, hv₀⟩⟩
    refine SimpleGraph.Connected.mk fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_
    obtain ⟨walk⟩ := hreach u v hu hv
    have hlift : ∀ {a b : V}, D.toSimpleGraphInclusive.Walk a b →
        ∀ (ha : D.IsActive a) (hb : D.IsActive b), G.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
      intro a b w; induction w with
      | @nil x => intro hx _; exact SimpleGraph.Reachable.refl (G := G) ⟨x, hx⟩
      | @cons x y z hadj _ ih =>
        intro hx hz
        have hy : D.IsActive y :=
          hadj.2.elim Digraph.IsActive.of_adj_right Digraph.IsActive.of_adj_left
        have hxy : G.Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
          ⟨fun heq ↦ hadj.1 (congrArg Subtype.val heq),
            hadj.2.imp Digraph.induce_adj.mpr Digraph.induce_adj.mpr⟩
        exact (SimpleGraph.Adj.reachable hxy).trans (ih hy hz)
    exact hlift walk hu hv

/-- A strongly connected digraph on a nonempty vertex type in which every vertex is active is
active-connected. -/
theorem isActiveConnected_of_isStronglyConnected {V : Type*} [Nonempty V] {D : Digraph V}
    (hsc : D.IsStronglyConnected) (hact : ∀ v : V, D.IsActive v) : IsActiveConnected D := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  exact isActiveConnected_iff.mpr ⟨⟨v₀, hact v₀⟩, fun u v _ _ ↦ hsc.preconnected u v⟩

/-- If `D` has an active vertex and every pair of active vertices is joined by a directed walk in
`D`, then `D` is active-connected. -/
theorem isActiveConnected_of_reflTransGen_active {V : Type*} {D : Digraph V}
    (hne : ∃ v : V, D.IsActive v)
    (hpath : ∀ u v : V, D.IsActive u → D.IsActive v → ReflTransGen D.Adj u v) :
    IsActiveConnected D :=
  isActiveConnected_iff.mpr
    ⟨hne, fun u v hu hv ↦ Digraph.reflTransGen_imp_reachable (hpath u v hu hv)⟩

/-- On a balanced finite digraph, a vertex is active if and only if its in-degree is positive. -/
theorem isActive_iff_inDegree_pos_of_isBalanced {V : Type*} [Fintype V] {D : Digraph V}
    (hbal : D.IsBalanced) {v : V} : D.IsActive v ↔ 0 < D.inDegree v := by
  rw [Digraph.isActive_iff_outDegree_add_inDegree_pos, hbal.outDegree_eq_inDegree v]; omega

/-- A finite digraph `D` is Eulerian if its active vertices form a nonempty connected component and
every vertex has in-degree equal to out-degree. -/
def IsEulerianDigraph {V : Type*} [Fintype V] (D : Digraph V) : Prop :=
  IsActiveConnected D ∧ D.IsBalanced
lemma isEulerianDigraph_def {V : Type*} [Fintype V] (D : Digraph V) :
    IsEulerianDigraph D = (IsActiveConnected D ∧ D.IsBalanced) := rfl
@[grind =] theorem isEulerianDigraph_iff {V : Type*} [Fintype V] {D : Digraph V} :
    IsEulerianDigraph D ↔ IsActiveConnected D ∧ D.IsBalanced := .rfl
/-- An Eulerian digraph is active-connected. -/
theorem IsEulerianDigraph.isActiveConnected {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsEulerianDigraph D) : IsActiveConnected D := h.1
/-- Every vertex in an Eulerian digraph has equal in-degree and out-degree. -/
theorem IsEulerianDigraph.isBalanced {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsEulerianDigraph D) : D.IsBalanced := h.2

/-- Every Eulerian digraph contains at least one directed arc. -/
theorem IsEulerianDigraph.arcCount_pos {V : Type*} [Fintype V] {D : Digraph V}
    (h : IsEulerianDigraph D) : 0 < D.arcCount := by
  obtain ⟨⟨v, hv⟩, _⟩ := isActiveConnected_iff.mp h.1
  obtain ⟨w, hvw | hwv⟩ := Digraph.isActive_iff.mp hv
  exacts [Digraph.arcCount_pos_iff.mpr ⟨v, w, hvw⟩, Digraph.arcCount_pos_iff.mpr ⟨w, v, hwv⟩]

/-- Euler's circuit characterization for `IsEulerianDigraph`: a finite digraph `D` is Eulerian if
and only if `0 < D.arcCount` and `D` admits a closed directed Eulerian trail. -/
theorem isEulerianDigraph_iff_exists_closed_isEulerianTrail {V : Type*} [Fintype V]
    {D : Digraph V} :
    IsEulerianDigraph D ↔
      0 < D.arcCount ∧ ∃ (v : V) (p : TauCeti.ArrowWalk D.AdjHom v v), D.IsEulerianTrail p := by
  constructor
  · intro h
    obtain ⟨⟨v, hv⟩, hreach⟩ := isActiveConnected_iff.mp h.1
    exact ⟨h.arcCount_pos, v,
      (D.exists_closed_isEulerianTrail_iff v).mpr ⟨h.2, fun u hu ↦ hreach v u hv hu⟩⟩
  · rintro ⟨hpos, v, p, hp⟩
    obtain ⟨hbal, hreach⟩ := (D.exists_closed_isEulerianTrail_iff v).mp ⟨p, hp⟩
    obtain ⟨x, y, hxy⟩ := Digraph.arcCount_pos_iff.mp hpos
    exact ⟨isActiveConnected_iff.mpr
      ⟨⟨x, Digraph.IsActive.of_adj_left hxy⟩,
        fun u w hu hw ↦ (hreach u hu).symm.trans (hreach w hw)⟩, hbal⟩

/-- A spanning subdigraph `T` of `B_k(d)` (`2 ≤ k`, `1 ≤ d`) is antisymmetric if whenever `(x, y)`
is an arc of `T`, `(y^R, x^R)` is not an arc of `T`. -/
def IsAntisymmetricSubgraph (k d : ℕ) (T : Digraph (Fin d → ZMod k)) : Prop :=
  2 ≤ k ∧ 1 ≤ d ∧ T ≤ zmodDeBruijnDigraph k d ∧
    ∀ x y : Fin d → ZMod k, T.Adj x y → ¬ T.Adj (reverseWord y) (reverseWord x)
lemma isAntisymmetricSubgraph_def (k d : ℕ) (T : Digraph (Fin d → ZMod k)) :
    IsAntisymmetricSubgraph k d T =
      (2 ≤ k ∧ 1 ≤ d ∧ T ≤ zmodDeBruijnDigraph k d ∧
        ∀ x y : Fin d → ZMod k, T.Adj x y → ¬ T.Adj (reverseWord y) (reverseWord x)) := rfl
@[grind =] theorem isAntisymmetricSubgraph_iff {k d : ℕ} {T : Digraph (Fin d → ZMod k)} :
    IsAntisymmetricSubgraph k d T ↔
      2 ≤ k ∧ 1 ≤ d ∧ T ≤ zmodDeBruijnDigraph k d ∧
        ∀ x y : Fin d → ZMod k, T.Adj x y → ¬ T.Adj (reverseWord y) (reverseWord x) := .rfl

/-- Every antisymmetric subgraph of `B_k(d)` is contained in `asymDeBruijnDigraph k d`. -/
theorem IsAntisymmetricSubgraph.le_asymDeBruijnDigraph {k d : ℕ} {T : Digraph (Fin d → ZMod k)}
    (hT : IsAntisymmetricSubgraph k d T) : T ≤ asymDeBruijnDigraph k d := by
  intro x y hxy
  obtain ⟨u, rfl, rfl⟩ := zmodDeBruijnDigraph_adj_iff_exists_word.mp (hT.2.2.1 hxy)
  refine ⟨u, isAsymmetricWord_iff_reverseWord_ne.mpr fun hsym ↦ ?_, rfl, rfl⟩
  have hrev_x : reverseWord (Fin.tail u) = Fin.init u := by rw [← init_reverseWord, hsym]
  have hrev_y : reverseWord (Fin.init u) = Fin.tail u := by rw [← tail_reverseWord, hsym]
  exact hT.2.2.2 _ _ hxy (by rwa [hrev_x, hrev_y])

/-- For `2 ≤ k` and `2 ≤ n`, `wordSubdigraph k n P` is antisymmetric in `B_k(n - 1)` if and only
if `P` never contains both a word `u` and its reversal `reverseWord u`. -/
theorem isAntisymmetricSubgraph_wordSubdigraph_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {P : (Fin n → ZMod k) → Prop} :
    IsAntisymmetricSubgraph k (n - 1) (wordSubdigraph k n P) ↔
      ∀ u : Fin n → ZMod k, P u → ¬ P (reverseWord u) := by
  rw [isAntisymmetricSubgraph_iff]
  simp only [hk, show 1 ≤ n - 1 by omega, wordSubdigraph_le_zmodDeBruijnDigraph, true_and]
  constructor
  · intro h u hPu hPrev
    exact h (wordPrefix u) (wordSuffix u) ⟨u, hPu, rfl, rfl⟩
      ⟨reverseWord u, hPrev, wordPrefix_reverseWord u, wordSuffix_reverseWord u⟩
  · rintro h x y ⟨u, hPu, rfl, rfl⟩ hadj_rev
    rw [← wordPrefix_reverseWord, ← wordSuffix_reverseWord,
      wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn] at hadj_rev
    exact h u hPu hadj_rev

/-- A spanning subdigraph `T` of `B_k(d)` (`2 ≤ k`, `1 ≤ d`) is antinegasymmetric if whenever
`(x, y)` is an arc of `T`, `(-y^R, -x^R)` is not an arc of `T`. -/
def IsAntinegasymmetricSubgraph (k d : ℕ) (T : Digraph (Fin d → ZMod k)) : Prop :=
  2 ≤ k ∧ 1 ≤ d ∧ T ≤ zmodDeBruijnDigraph k d ∧
    ∀ x y : Fin d → ZMod k, T.Adj x y → ¬ T.Adj (-reverseWord y) (-reverseWord x)
lemma isAntinegasymmetricSubgraph_def (k d : ℕ) (T : Digraph (Fin d → ZMod k)) :
    IsAntinegasymmetricSubgraph k d T =
      (2 ≤ k ∧ 1 ≤ d ∧ T ≤ zmodDeBruijnDigraph k d ∧
        ∀ x y : Fin d → ZMod k, T.Adj x y → ¬ T.Adj (-reverseWord y) (-reverseWord x)) := rfl
@[grind =] theorem isAntinegasymmetricSubgraph_iff {k d : ℕ} {T : Digraph (Fin d → ZMod k)} :
    IsAntinegasymmetricSubgraph k d T ↔
      2 ≤ k ∧ 1 ≤ d ∧ T ≤ zmodDeBruijnDigraph k d ∧
        ∀ x y : Fin d → ZMod k, T.Adj x y → ¬ T.Adj (-reverseWord y) (-reverseWord x) := .rfl

/-- For `2 ≤ k` and `2 ≤ n`, `wordSubdigraph k n P` is antinegasymmetric in `B_k(n - 1)` if and
only if `P` never contains both a word `u` and `-reverseWord u`. -/
theorem isAntinegasymmetricSubgraph_wordSubdigraph_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 2 ≤ n)
    {P : (Fin n → ZMod k) → Prop} :
    IsAntinegasymmetricSubgraph k (n - 1) (wordSubdigraph k n P) ↔
      ∀ u : Fin n → ZMod k, P u → ¬ P (-reverseWord u) := by
  rw [isAntinegasymmetricSubgraph_iff]
  simp only [hk, show 1 ≤ n - 1 by omega, wordSubdigraph_le_zmodDeBruijnDigraph, true_and]
  constructor
  · intro h u hPu hPneg
    refine h (wordPrefix u) (wordSuffix u) ⟨u, hPu, rfl, rfl⟩ ⟨-reverseWord u, hPneg, ?_, ?_⟩
    · rw [wordPrefix_neg, wordPrefix_reverseWord]
    · rw [wordSuffix_neg, wordSuffix_reverseWord]
  · rintro h x y ⟨u, hPu, rfl, rfl⟩ hadj_neg
    have hpre : -reverseWord (wordSuffix u) = wordPrefix (-reverseWord u) := by
      rw [wordPrefix_neg, wordPrefix_reverseWord]
    have hsuf : -reverseWord (wordPrefix u) = wordSuffix (-reverseWord u) := by
      rw [wordSuffix_neg, wordSuffix_reverseWord]
    rw [hpre, hsuf, wordSubdigraph_adj_wordPrefix_wordSuffix_iff hn] at hadj_neg
    exact h u hPu hadj_neg

end SubgraphPredicates

/-! ### 2. Concrete Non-Vacuity Subgraph Witnesses over `ZMod 3` -/

section SubgraphWitnesses

/-- Positive witness: the edge-subgraph `E_2(ternaryModSeq)` is both an antisymmetric subgraph of
`B_3(1)` and an Eulerian digraph with `3` arcs, while `B_3^*(1)` is not antisymmetric. -/
theorem isAntisymmetric_and_isEulerian_edgeSubgraph_ternaryModSeq :
    IsAntisymmetricSubgraph 3 1 (edgeSubgraph 2 ternaryModSeq) ∧
      IsEulerianDigraph (edgeSubgraph 2 ternaryModSeq) ∧
      (edgeSubgraph 2 ternaryModSeq).arcCount = 3 ∧
      ¬ IsAntisymmetricSubgraph 3 1 (asymDeBruijnDigraph 3 1) := by
  have hor := isOrientableSequence_ternaryModSeq
  refine ⟨?_, ?_, hor.1.arcCount_edgeSubgraph, ?_⟩
  · rw [edgeSubgraph_def]
    refine (isAntisymmetricSubgraph_wordSubdigraph_iff (k := 3) (n := 2)
      (by decide) (by decide)).mpr ?_
    rintro _ ⟨i, rfl⟩ ⟨j, hj⟩; exact hor.2 j i hj
  · refine ⟨isActiveConnected_of_reflTransGen_active ?_ ?_, ?_⟩
    · refine ⟨fun _ ↦ 0, Digraph.IsActive.of_adj_left (w := fun _ ↦ 1) ?_⟩
      rw [edgeSubgraph_adj_iff_exists_index]
      exact ⟨0, by ext j; fin_cases j; simp [ternaryModSeq_apply],
        by ext j; fin_cases j; simp [ternaryModSeq_apply]⟩
    · intro u v _ _
      have step : ∀ a : ZMod 3,
          (edgeSubgraph 2 ternaryModSeq).Adj (fun _ ↦ a) (fun _ ↦ a + 1) := fun a ↦ by
        rw [edgeSubgraph_adj_iff_exists_index]
        refine ⟨a.val, ?_, ?_⟩ <;> (ext j; fin_cases j; simp [ternaryModSeq_apply])
      have hconst : ∀ x : Fin 1 → ZMod 3, x = fun _ ↦ x 0 :=
        fun x ↦ funext fun j ↦ by fin_cases j; rfl
      rw [hconst u, hconst v]
      obtain ⟨r, hr⟩ : ∃ r : Fin 3, v 0 = u 0 + (r.1 : ZMod 3) :=
        ⟨⟨(v 0 - u 0).val, (v 0 - u 0).val_lt⟩, by simp⟩
      rw [hr]; fin_cases r
      · simp only [Nat.cast_zero, add_zero]; exact .refl
      · simp only [Nat.cast_one]; exact .single (step (u 0))
      · exact (ReflTransGen.single (step (u 0))).tail
          (by simpa [add_assoc, one_add_one_eq_two] using step (u 0 + 1))
    · intro v; classical
      rw [edgeSubgraph_def, inDegree_wordSubdigraph (by decide),
        outDegree_wordSubdigraph (by decide)]
      have hin : #{s : ZMod 3 | ∃ i : ℤ, seqWindow 2 ternaryModSeq i = consWord s v} = 1 := by
        refine Finset.card_eq_one.mpr ⟨v 0 - 1, ?_⟩
        ext s; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun hs ↦ ?_⟩
        · have h0 : (i : ZMod 3) = s := by
            simpa [ternaryModSeq_apply, consWord_apply] using congrFun hi 0
          have h1 : (i : ZMod 3) + 1 = v 0 := by
            simpa [ternaryModSeq_apply, consWord_apply] using congrFun hi 1
          rw [← h0, ← h1]; ring
        · subst hs; refine ⟨(v 0 - 1).val, ?_⟩
          ext j; fin_cases j <;> simp [ternaryModSeq_apply, consWord_apply]
      have hout : #{t : ZMod 3 | ∃ i : ℤ, seqWindow 2 ternaryModSeq i = snocWord v t} = 1 := by
        refine Finset.card_eq_one.mpr ⟨v 0 + 1, ?_⟩
        ext t; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ht ↦ ?_⟩
        · have h0 : (i : ZMod 3) = v 0 := by
            simpa [ternaryModSeq_apply, snocWord_apply] using congrFun hi 0
          have h1 : (i : ZMod 3) + 1 = t := by
            simpa [ternaryModSeq_apply, snocWord_apply] using congrFun hi 1
          rw [← h1, h0]
        · subst ht; refine ⟨(v 0).val, ?_⟩
          ext j; fin_cases j <;> simp [ternaryModSeq_apply, snocWord_apply]
      rw [hin, hout]
  · rw [asymDeBruijnDigraph_succ_eq_wordSubdigraph,
      isAntisymmetricSubgraph_wordSubdigraph_iff (k := 3) (n := 2) (by decide) (by decide)]
    intro h
    let u : Fin 2 → ZMod 3 := ![0, 1]
    have hu : IsAsymmetricWord u := by decide
    exact h u hu (isAsymmetricWord_reverseWord_iff.mpr hu)

/-- Positive and negative witnesses for `IsAntinegasymmetricSubgraph` and word symmetry predicates
over `ZMod 3`. -/
theorem exists_antinegasymmetric_and_word_predicate_witnesses :
    IsAntinegasymmetricSubgraph 3 1 (wordSubdigraph 3 2 (fun u ↦ u 0 + u 1 = 1)) ∧
      ¬ IsAntinegasymmetricSubgraph 3 1 (zmodDeBruijnDigraph 3 1) ∧
      IsAlternatingWord (![0, 1, 0] : Fin 3 → ZMod 3) ∧
      IsLeftSemiSymmetric (![0, 0, 1] : Fin 3 → ZMod 3) ∧
      ¬ IsRightSemiSymmetric (![0, 0, 1] : Fin 3 → ZMod 3) := by
  refine ⟨?_, ?_, by decide, by decide, by decide⟩
  · rw [isAntinegasymmetricSubgraph_wordSubdigraph_iff (k := 3) (n := 2) (by decide) (by decide)]
    intro u hu hneg
    have hsum : -u 1 + -u 0 = (1 : ZMod 3) := by simpa [reverseWord_apply] using hneg
    have hneg1 : -(1 : ZMod 3) = 1 := by
      calc -(1 : ZMod 3) = -(u 0 + u 1) := by rw [hu]
        _ = -u 1 + -u 0 := by ring
        _ = 1 := hsum
    exact absurd hneg1 (by decide)
  · rw [← wordSubdigraph_true_eq (k := 3) (n := 2) (by decide),
      isAntinegasymmetricSubgraph_wordSubdigraph_iff (k := 3) (n := 2) (by decide) (by decide)]
    intro h; exact h 0 trivial trivial

end SubgraphWitnesses

end Papers.arxiv_2507_02526
