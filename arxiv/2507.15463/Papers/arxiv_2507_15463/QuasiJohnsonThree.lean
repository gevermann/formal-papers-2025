module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinhao Liu, Huazhong Lü, "Paired
   many-to-many 2-disjoint path cover of Johnson graphs", arXiv:2507.15463v1,
   https://arxiv.org/abs/2507.15463v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_15463.Johnson

/-!
# Two-Level Pivot Isomorphism, Boundary Counterexamples, and Small-Order Quasi-Johnson Graphs

This module analyzes two-level consecutive quasi-Johnson graphs, small ground-set cardinalities, and
the complete classification of paired 2-coverability for quasi-Johnson graphs on three-element
ground sets for `arXiv:2507.15463v1` under standard Lean axioms:

1. **Two-level consecutive quasi-Johnson isomorphism with a pivot Johnson graph**: for any pivot
   element `x₀ : V` and `2 ≤ k`, `quasiJohnsonGraphPairIsoJohnson` identifies
   `quasiJohnsonGraph {v : V // v ≠ x₀} {k - 1, k}` with `SimpleGraph.johnsonGraph V k` by uniting
   `johnsonAvoidEmb` and `johnsonContainEmb`. Specializing to `Option V` and `k = 2` immediately
   yields paired 2-coverability of `quasiJohnsonGraph V {1, 2}` whenever `Fintype.card V = 3`.
2. **Small-order non-coverability and Lemma 8 boundary counterexample**: when `Fintype.card V ≤ 2`
   and `A ⊆ [1, card V]`, `QuasiJohnsonVertex V A` has at most `3` vertices, so
   `quasiJohnsonGraph V A` is never paired 2-coverable. On `Fin 3` with `A = {1}` (and `A = {2}`),
   `quasiJohnsonGraph (Fin 3) {1}` satisfies all standing and local hypotheses of Lemma 8 of
   `arXiv:2507.15463v1` (`1 ≤ a ≤ n - 1` for `a ∈ A`, `A` nonempty) yet has only `3` vertices and
   is therefore not paired 2-coverable (`exists_counterexample_lemma_eight`).
3. **Complete `Fintype.card V = 3` classification**: on any 3-element ground set `V`,
   `quasiJohnsonGraph V {1, 3} = ⊤` (`4` vertices), `quasiJohnsonGraph V {2, 3} = ⊤` (`4` vertices),
   and the 7-vertex graph `quasiJohnsonGraph V {1, 2, 3}` is paired 2-coverable via coordinate-free
   path decompositions across its three cardinality levels. Combining all seven nonempty subsets of
   `{1, 2, 3}` yields `isPairedTwoCoverable_quasiJohnsonGraph_of_card_eq_three_iff` together with
   the `n = 3` top-element extension
   `isPairedTwoCoverable_quasiJohnsonGraph_insert_three_of_card_eq_three`.

## Main declarations

- `Papers.arxiv_2507_15463.quasiJohnsonGraphPairIsoJohnson`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphPairIsoJohnson_apply_of_card_eq`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphPairIsoJohnson_apply_of_card_pred`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraphPairIsoJohnson_symm_apply_val`
- `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_one_two_of_card_eq_three`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin_three_one_two`
- `Papers.arxiv_2507_15463.card_quasiJohnsonVertex_le_three_of_card_le_two`,
  `Papers.arxiv_2507_15463.not_isPairedTwoCoverable_quasiJohnsonGraph_of_card_le_two`,
  `Papers.arxiv_2507_15463.card_quasiJohnsonVertex_fin_three_singleton_one`,
  `Papers.arxiv_2507_15463.not_isPairedTwoCoverable_quasiJohnsonGraph_fin_three_singleton_one`,
  `Papers.arxiv_2507_15463.exists_counterexample_lemma_eight`
- `Papers.arxiv_2507_15463.quasiJohnsonGraph_one_three_eq_top`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_one_three_of_card_eq_three`,
  `Papers.arxiv_2507_15463.quasiJohnsonGraph_two_three_eq_top`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_two_three_of_card_eq_three`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_one_two_three_of_card_eq_three`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_of_card_eq_three_iff`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_fin_three_iff`,
  `Papers.arxiv_2507_15463.isPairedTwoCoverable_quasiJohnsonGraph_insert_three_of_card_eq_three`

## Source correspondence

- Section 2, Lemma 7 (`arXiv:2507.15463v1`): small-order `n ≤ 3` cases (`Fintype.card V ≤ 2` and
  `Fintype.card V = 3`) making the top-level extension unconditional on `n`.
- Section 2, Lemma 8 (`arXiv:2507.15463v1`, line 173): boundary analysis at `n ≤ 3`.

## Formalization Notes

- Lemma 8 (`arXiv:2507.15463v1`, line 173) states without an order lower bound that for
  $A = \{a_1, \dots, a_m\}$ with $1 \le a_1 < \dots < a_m \le n - 1$, $QJ(n, A)$ is paired
  2-coverable (whereas Lemmas 5–6 and Theorem 9 explicitly require $n \ge 4$, and Theorem 9 also
  requires $|V(QJ(n, A))| \ge 4$). For $n = 3$ and $A = \{1\}$ (or $A = \{2\}$), $QJ(3, \{1\})$ has
  $\binom{3}{1} = 3 < 4$ vertices and therefore admits no disjoint terminal quadruple; see
  `not_isPairedTwoCoverable_quasiJohnsonGraph_fin_three_singleton_one` and
  `exists_counterexample_lemma_eight`, while
  `isPairedTwoCoverable_quasiJohnsonGraph_of_card_eq_three_iff` characterizes all $n = 3$ instances
  (`A ∈ {{1, 2}, {1, 3}, {2, 3}, {1, 2, 3}}`).
-/

@[expose] public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2507_15463

/-! ### 1. Two-Level Consecutive Quasi-Johnson Isomorphism with Pivot Johnson Graph -/

section PairIsoJohnson

private def quasiJohnsonGraphEquivIso {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (A : Finset ℕ) :
    quasiJohnsonGraph V A ≃g quasiJohnsonGraph W A where
  toFun u := ⟨u.1.map e.toEmbedding, by simpa using u.2⟩
  invFun w := ⟨w.1.map e.symm.toEmbedding, by simpa using w.2⟩
  left_inv u := Subtype.ext <| by
    ext x
    simp
  right_inv w := Subtype.ext <| by
    ext y
    simp
  map_rel_iff' {u v} := by
    change (quasiJohnsonGraph W A).Adj ⟨u.1.map e.toEmbedding, _⟩ ⟨v.1.map e.toEmbedding, _⟩ ↔
      (quasiJohnsonGraph V A).Adj u v
    simp only [quasiJohnsonGraph_adj, Finset.card_map, ← Finset.map_inter, Finset.map_subset_map]

private lemma consecutiveIn_pred_self {k : ℕ} (hk : 2 ≤ k) :
    ConsecutiveIn {k - 1, k} (k - 1) k := by
  rw [consecutiveIn_iff]
  refine ⟨by simp, by simp, by omega, fun c hc ↦ ?_⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  omega

private lemma map_subtype_ne_eq_erase {V : Type*} [DecidableEq V] (x₀ : V) (s : Finset V) :
    (s.subtype (· ≠ x₀)).map (Function.Embedding.subtype (· ≠ x₀)) = s.erase x₀ := by
  ext z
  simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype, Finset.mem_erase]
  refine ⟨?_, fun ⟨hne, hz⟩ ↦ ⟨⟨z, hne⟩, hz, rfl⟩⟩
  rintro ⟨⟨y, hy⟩, hy_mem, rfl⟩
  exact ⟨hy, hy_mem⟩

private lemma card_pred_of_mem_pair_of_ne {k c : ℕ} (hmem : c ∈ ({k - 1, k} : Finset ℕ))
    (hne : c ≠ k) : c = k - 1 := by
  rcases Finset.mem_insert.mp hmem with hc | hc
  · exact hc
  · exact (hne (Finset.mem_singleton.mp hc)).elim

/-- Canonical graph isomorphism identifying the two-level consecutive quasi-Johnson graph
`quasiJohnsonGraph {v : V // v ≠ x₀} {k - 1, k}` (`2 ≤ k`) with `SimpleGraph.johnsonGraph V k` via
the vertex-pivot decomposition at `x₀ : V`: subsets of cardinality `k` map to `x₀`-avoiding
`k`-subsets (`johnsonAvoidEmb`), while subsets of cardinality `k - 1` map to `x₀`-containing
`k`-subsets (`johnsonContainEmb`). -/
def quasiJohnsonGraphPairIsoJohnson {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ}
    (hk : 2 ≤ k) :
    quasiJohnsonGraph {v : V // v ≠ x₀} {k - 1, k} ≃g SimpleGraph.johnsonGraph V k where
  toFun u :=
    if h : u.1.card = k then
      johnsonAvoidEmb x₀ k ⟨u.1, h⟩
    else
      johnsonContainEmb x₀ (Nat.one_le_of_lt hk) ⟨u.1, by
        rcases Finset.mem_insert.mp u.2 with hc | hc
        · exact hc
        · exact (h (Finset.mem_singleton.mp hc)).elim⟩
  invFun s :=
    ⟨s.1.subtype (· ≠ x₀), by
      have hcard : (s.1.subtype (· ≠ x₀)).card = (s.1.erase x₀).card := by
        rw [← Finset.card_map (Function.Embedding.subtype (· ≠ x₀)), map_subtype_ne_eq_erase]
      rw [hcard]
      by_cases hx : x₀ ∈ s.1
      · rw [Finset.card_erase_of_mem hx, s.2]
        exact Finset.mem_insert_self (k - 1) {k}
      · rw [Finset.erase_eq_of_notMem hx, s.2]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩
  left_inv u := Subtype.ext <| by
    ext v
    dsimp only
    split_ifs with h
    · simp only [Finset.mem_subtype, johnsonAvoidEmb_apply_val, Finset.mem_map,
        Function.Embedding.coe_subtype, Subtype.coe_inj, exists_eq_right]
    · simp only [Finset.mem_subtype, johnsonContainEmb_apply_val, Finset.mem_insert,
        Finset.mem_map, Function.Embedding.coe_subtype, v.2, false_or, Subtype.coe_inj,
        exists_eq_right]
  right_inv s := Subtype.ext <| by
    dsimp only
    have hmap := map_subtype_ne_eq_erase x₀ s.1
    have hcard : (s.1.subtype (· ≠ x₀)).card = (s.1.erase x₀).card := by
      rw [← Finset.card_map (Function.Embedding.subtype (· ≠ x₀)), hmap]
    split_ifs with h
    · rw [johnsonAvoidEmb_apply_val, hmap]
      by_cases hx : x₀ ∈ s.1
      · exfalso
        have hlt := Finset.card_erase_lt_of_mem hx
        rw [← hcard, h, s.2] at hlt
        exact Nat.lt_irrefl k hlt
      · exact Finset.erase_eq_of_notMem hx
    · rw [johnsonContainEmb_apply_val, hmap]
      by_cases hx : x₀ ∈ s.1
      · exact Finset.insert_erase hx
      · exfalso
        rw [Finset.erase_eq_of_notMem hx, s.2] at hcard
        exact h hcard
  map_rel_iff' {u v} := by
    have hk₁ : 1 ≤ k := Nat.one_le_of_lt hk
    have hcons : ConsecutiveIn {k - 1, k} (k - 1) k := consecutiveIn_pred_self hk
    simp only [Equiv.coe_fn_mk]
    split_ifs with hu hv hv
    · rw [(johnsonAvoidEmb x₀ k).map_rel_iff, SimpleGraph.johnsonGraph_adj,
        quasiJohnsonGraph_adj_of_card_eq (hu.trans hv.symm), hu]
    · have hv' : v.1.card = k - 1 := card_pred_of_mem_pair_of_ne v.2 hv
      rw [johnsonGraph_adj_avoidEmb_containEmb, SimpleGraph.adj_comm,
        quasiJohnsonGraph_adj_of_consecutiveIn (hv'.symm ▸ hu.symm ▸ hcons)]
    · have hu' : u.1.card = k - 1 := card_pred_of_mem_pair_of_ne u.2 hu
      rw [johnsonGraph_adj_containEmb_avoidEmb,
        quasiJohnsonGraph_adj_of_consecutiveIn (hu'.symm ▸ hv.symm ▸ hcons)]
    · have hu' : u.1.card = k - 1 := card_pred_of_mem_pair_of_ne u.2 hu
      have hv' : v.1.card = k - 1 := card_pred_of_mem_pair_of_ne v.2 hv
      rw [(johnsonContainEmb x₀ hk₁).map_rel_iff, SimpleGraph.johnsonGraph_adj,
        quasiJohnsonGraph_adj_of_card_eq (hu'.trans hv'.symm), hu']

/-- Definitional unfolding of `quasiJohnsonGraphPairIsoJohnson` on vertices. -/
theorem quasiJohnsonGraphPairIsoJohnson_def {V : Type*} [DecidableEq V] (x₀ : V) {k : ℕ}
    (hk : 2 ≤ k) (u : QuasiJohnsonVertex {v : V // v ≠ x₀} {k - 1, k}) :
    quasiJohnsonGraphPairIsoJohnson x₀ hk u =
      if h : u.1.card = k then
        johnsonAvoidEmb x₀ k ⟨u.1, h⟩
      else
        johnsonContainEmb x₀ (Nat.one_le_of_lt hk) ⟨u.1, by
          rcases Finset.mem_insert.mp u.2 with hc | hc
          · exact hc
          · exact (h (Finset.mem_singleton.mp hc)).elim⟩ :=
  rfl

/-- Evaluation of `quasiJohnsonGraphPairIsoJohnson` on a vertex of cardinality `k`. -/
theorem quasiJohnsonGraphPairIsoJohnson_apply_of_card_eq {V : Type*} [DecidableEq V] (x₀ : V)
    {k : ℕ} (hk : 2 ≤ k) {u : QuasiJohnsonVertex {v : V // v ≠ x₀} {k - 1, k}}
    (hu : u.1.card = k) :
    quasiJohnsonGraphPairIsoJohnson x₀ hk u = johnsonAvoidEmb x₀ k ⟨u.1, hu⟩ := by
  rw [quasiJohnsonGraphPairIsoJohnson_def]
  split_ifs
  rfl

/-- Evaluation of `quasiJohnsonGraphPairIsoJohnson` on a vertex of cardinality `k - 1`. -/
theorem quasiJohnsonGraphPairIsoJohnson_apply_of_card_pred {V : Type*} [DecidableEq V] (x₀ : V)
    {k : ℕ} (hk : 2 ≤ k) {u : QuasiJohnsonVertex {v : V // v ≠ x₀} {k - 1, k}}
    (hu : u.1.card = k - 1) :
    quasiJohnsonGraphPairIsoJohnson x₀ hk u =
      johnsonContainEmb x₀ (Nat.one_le_of_lt hk) ⟨u.1, hu⟩ := by
  have hne : u.1.card ≠ k := by omega
  rw [quasiJohnsonGraphPairIsoJohnson_def]
  split_ifs with h
  · exact (hne h).elim
  · rfl

/-- Underlying `Finset` of `(quasiJohnsonGraphPairIsoJohnson x₀ hk).symm s`. -/
@[simp, grind =]
theorem quasiJohnsonGraphPairIsoJohnson_symm_apply_val {V : Type*} [DecidableEq V] (x₀ : V)
    {k : ℕ} (hk : 2 ≤ k) (s : {s : Finset V // s.card = k}) :
    ((quasiJohnsonGraphPairIsoJohnson x₀ hk).symm s).1 = s.1.subtype (· ≠ x₀) :=
  rfl

private def optionSubtypeNeNoneEquiv (V : Type*) :
    {v : Option V // v ≠ none} ≃ V where
  toFun
    | ⟨some x, _⟩ => x
    | ⟨none, h⟩ => (h rfl).elim
  invFun x := ⟨some x, Option.some_ne_none x⟩
  left_inv
    | ⟨some _, _⟩ => rfl
    | ⟨none, h⟩ => (h rfl).elim
  right_inv _ := rfl

/-- On any 3-element ground set `V`, `quasiJohnsonGraph V {1, 2}` is isomorphic to the octahedral
Johnson graph `SimpleGraph.johnsonGraph (Option V) 2` and is therefore paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_one_two_of_card_eq_three
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 3) :
    IsPairedTwoCoverable (quasiJohnsonGraph V {1, 2}) := by
  have hOpt : Fintype.card (Option V) = 4 := by
    rw [Fintype.card_option, hV]
  let iso : quasiJohnsonGraph V {1, 2} ≃g SimpleGraph.johnsonGraph (Option V) 2 :=
    (quasiJohnsonGraphEquivIso (optionSubtypeNeNoneEquiv V).symm {1, 2}).trans
      (quasiJohnsonGraphPairIsoJohnson (none : Option V) (by decide : 2 ≤ 2))
  exact (isPairedTwoCoverable_iff_of_iso iso).mpr
    (isPairedTwoCoverable_johnsonGraph (by omega) (by decide) (by omega))

/-- Specialization to `Fin 3`: `quasiJohnsonGraph (Fin 3) {1, 2}` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_three_one_two :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 3) {1, 2}) :=
  isPairedTwoCoverable_quasiJohnsonGraph_one_two_of_card_eq_three (by simp)

end PairIsoJohnson

/-! ### 2. Small-Order Non-Coverability and Boundary Counterexample -/

section SmallOrderCounterexamples

/-- When `Fintype.card V ≤ 2` and every `a ∈ A` satisfies `1 ≤ a ≤ Fintype.card V`,
`QuasiJohnsonVertex V A` has at most `3` vertices. -/
theorem card_quasiJohnsonVertex_le_three_of_card_le_two {V : Type*} [Fintype V]
    (hV : Fintype.card V ≤ 2) {A : Finset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V) :
    Fintype.card (QuasiJohnsonVertex V A) ≤ 3 := by
  have hsub : A ⊆ Finset.Icc 1 (Fintype.card V) := fun a ha ↦ Finset.mem_Icc.mpr (hA a ha)
  rw [card_quasiJohnsonVertex]
  calc
    ∑ a ∈ A, (Fintype.card V).choose a
      ≤ ∑ a ∈ Finset.Icc 1 (Fintype.card V), (Fintype.card V).choose a :=
        Finset.sum_le_sum_of_subset hsub
    _ ≤ 3 := by
        rcases (by omega : Fintype.card V = 0 ∨ Fintype.card V = 1 ∨ Fintype.card V = 2) with
          hm | hm | hm <;> rw [hm] <;> decide

/-- When `Fintype.card V ≤ 2` and every `a ∈ A` satisfies `1 ≤ a ≤ Fintype.card V`,
`quasiJohnsonGraph V A` has fewer than `4` vertices and is therefore not paired 2-coverable. -/
theorem not_isPairedTwoCoverable_quasiJohnsonGraph_of_card_le_two {V : Type*} [Fintype V]
    [DecidableEq V] (hV : Fintype.card V ≤ 2) {A : Finset ℕ}
    (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ Fintype.card V) :
    ¬ IsPairedTwoCoverable (quasiJohnsonGraph V A) := by
  intro h
  have hge : 4 ≤ Fintype.card (QuasiJohnsonVertex V A) := (isPairedTwoCoverable_iff_card.mp h).1
  have hle : Fintype.card (QuasiJohnsonVertex V A) ≤ 3 :=
    card_quasiJohnsonVertex_le_three_of_card_le_two hV hA
  omega

/-- On a 3-element ground set `V`, any single-level vertex set `QuasiJohnsonVertex V {a}` has at
most `3` vertices. -/
theorem card_quasiJohnsonVertex_singleton_le_three_of_card_eq_three {V : Type*} [Fintype V]
    (hV : Fintype.card V = 3) (a : ℕ) :
    Fintype.card (QuasiJohnsonVertex V {a}) ≤ 3 := by
  rw [card_quasiJohnsonVertex, Finset.sum_singleton, hV]
  rcases lt_or_ge 3 a with hgt | hle
  · rw [Nat.choose_eq_zero_of_lt hgt]
    omega
  · rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3) with rfl | rfl | rfl | rfl <;> decide

/-- On a 3-element ground set `V`, no single-level quasi-Johnson graph `quasiJohnsonGraph V {a}` is
paired 2-coverable. -/
theorem not_isPairedTwoCoverable_quasiJohnsonGraph_singleton_of_card_eq_three
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 3) (a : ℕ) :
    ¬ IsPairedTwoCoverable (quasiJohnsonGraph V {a}) := by
  intro h
  have hge : 4 ≤ Fintype.card (QuasiJohnsonVertex V {a}) := (isPairedTwoCoverable_iff_card.mp h).1
  have hle : Fintype.card (QuasiJohnsonVertex V {a}) ≤ 3 :=
    card_quasiJohnsonVertex_singleton_le_three_of_card_eq_three hV a
  omega

/-- `QuasiJohnsonVertex (Fin 3) {1}` has `3` vertices. -/
theorem card_quasiJohnsonVertex_fin_three_singleton_one :
    Fintype.card (QuasiJohnsonVertex (Fin 3) {1}) = 3 := by
  rw [card_quasiJohnsonVertex]
  decide

/-- `quasiJohnsonGraph (Fin 3) {1}` ($QJ(3, \{1\}) \cong K_3$) has only `3` vertices and is not
paired 2-coverable. -/
theorem not_isPairedTwoCoverable_quasiJohnsonGraph_fin_three_singleton_one :
    ¬ IsPairedTwoCoverable (quasiJohnsonGraph (Fin 3) {1}) := by
  intro h
  have hge : 4 ≤ Fintype.card (QuasiJohnsonVertex (Fin 3) {1}) :=
    (isPairedTwoCoverable_iff_card.mp h).1
  rw [card_quasiJohnsonVertex_fin_three_singleton_one] at hge
  omega

/-- `QuasiJohnsonVertex (Fin 3) {2}` has `3` vertices. -/
theorem card_quasiJohnsonVertex_fin_three_singleton_two :
    Fintype.card (QuasiJohnsonVertex (Fin 3) {2}) = 3 := by
  rw [card_quasiJohnsonVertex]
  decide

/-- `quasiJohnsonGraph (Fin 3) {2}` ($QJ(3, \{2\}) \cong K_3$) has only `3` vertices and is not
paired 2-coverable. -/
theorem not_isPairedTwoCoverable_quasiJohnsonGraph_fin_three_singleton_two :
    ¬ IsPairedTwoCoverable (quasiJohnsonGraph (Fin 3) {2}) := by
  intro h
  have hge : 4 ≤ Fintype.card (QuasiJohnsonVertex (Fin 3) {2}) :=
    (isPairedTwoCoverable_iff_card.mp h).1
  rw [card_quasiJohnsonVertex_fin_three_singleton_two] at hge
  omega

/-- Standing-assumption-compliant boundary counterexample showing that a nonempty subset
`A ⊆ [1, n - 1]` need not yield a paired 2-coverable `quasiJohnsonGraph (Fin n) A` without
requiring `4 ≤ n` (or `4 ≤ |V(QJ(n, A))|`), witnessed by `n = 3` and `A = {1}`. -/
theorem exists_counterexample_lemma_eight :
    ∃ (n : ℕ) (A : Finset ℕ),
      1 ≤ n ∧ A.Nonempty ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ n - 1) ∧
      ¬ IsPairedTwoCoverable (quasiJohnsonGraph (Fin n) A) :=
  ⟨3, {1}, by decide, Finset.singleton_nonempty 1, by decide,
    not_isPairedTwoCoverable_quasiJohnsonGraph_fin_three_singleton_one⟩

end SmallOrderCounterexamples

/-! ### 3. Complete Classification of `quasiJohnsonGraph V A` for `Fintype.card V = 3` -/

section CardEqThreeClassification

/-- On a 3-element ground set `V`, `quasiJohnsonGraph V {1, 3}` is the complete graph `⊤` on `4`
vertices: distinct 1-subsets are disjoint (hence adjacent in level `1`) and every 1-subset is
contained in the unique 3-subset `Finset.univ`. -/
theorem quasiJohnsonGraph_one_three_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) :
    quasiJohnsonGraph V {1, 3} = ⊤ := by
  ext u v
  rw [SimpleGraph.top_adj]
  refine ⟨SimpleGraph.Adj.ne, fun huv ↦ ?_⟩
  have hu : u.1.card = 1 ∨ u.1.card = 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using u.2
  have hv : v.1.card = 1 ∨ v.1.card = 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using v.2
  have hcons : ConsecutiveIn ({1, 3} : Finset ℕ) 1 3 := by decide
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [quasiJohnsonGraph_adj_of_card_eq (hu.trans hv.symm), hu]
    have hempty : u.1 ∩ v.1 = ∅ := by
      by_contra hne
      obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hzu : ({z} : Finset V) = u.1 :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hz).1)
          (by simp [hu])
      have hzv : ({z} : Finset V) = v.1 :=
        Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp hz).2)
          (by simp [hv])
      exact huv (Subtype.ext (hzu.symm.trans hzv))
    simp [hempty]
  · rw [quasiJohnsonGraph_adj_of_consecutiveIn (hu.symm ▸ hv.symm ▸ hcons),
      Finset.eq_univ_of_card v.1 (hv.trans hV.symm)]
    exact Finset.subset_univ u.1
  · rw [SimpleGraph.adj_comm, quasiJohnsonGraph_adj_of_consecutiveIn (hv.symm ▸ hu.symm ▸ hcons),
      Finset.eq_univ_of_card u.1 (hu.trans hV.symm)]
    exact Finset.subset_univ v.1
  · exfalso
    exact huv (Subtype.ext ((Finset.eq_univ_of_card u.1 (hu.trans hV.symm)).trans
      (Finset.eq_univ_of_card v.1 (hv.trans hV.symm)).symm))

/-- On any 3-element ground set `V`, `quasiJohnsonGraph V {1, 3}` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_one_three_of_card_eq_three
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 3) :
    IsPairedTwoCoverable (quasiJohnsonGraph V {1, 3}) := by
  rw [quasiJohnsonGraph_one_three_eq_top hV]
  refine isPairedTwoCoverable_top_of_card ?_
  rw [card_quasiJohnsonVertex, hV]
  decide

/-- Specialization to `Fin 3`: `quasiJohnsonGraph (Fin 3) {1, 3}` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_three_one_three :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 3) {1, 3}) :=
  isPairedTwoCoverable_quasiJohnsonGraph_one_three_of_card_eq_three (by simp)

/-- On a 3-element ground set `V`, `quasiJohnsonGraph V {2, 3}` is the complete graph `⊤` on `4`
vertices: distinct 2-subsets share `1` element and every 2-subset is contained in `Finset.univ`. -/
theorem quasiJohnsonGraph_two_three_eq_top {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) :
    quasiJohnsonGraph V {2, 3} = ⊤ := by
  ext u v
  rw [SimpleGraph.top_adj]
  refine ⟨SimpleGraph.Adj.ne, fun huv ↦ ?_⟩
  have hu : u.1.card = 2 ∨ u.1.card = 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using u.2
  have hv : v.1.card = 2 ∨ v.1.card = 3 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using v.2
  have hcons : ConsecutiveIn ({2, 3} : Finset ℕ) 2 3 := by decide
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [quasiJohnsonGraph_adj_of_card_eq (hu.trans hv.symm), hu]
    have hnot_sub : ¬ v.1 ⊆ u.1 := fun hsub ↦
      huv (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
    have hss : u.1 ⊂ u.1 ∪ v.1 :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
        fun heq ↦ hnot_sub (heq ▸ Finset.subset_union_right)⟩
    have hlt := Finset.card_lt_card hss
    have hle : (u.1 ∪ v.1).card ≤ 3 := (Finset.card_le_univ (u.1 ∪ v.1)).trans_eq hV
    have hui := Finset.card_union_add_card_inter u.1 v.1
    omega
  · rw [quasiJohnsonGraph_adj_of_consecutiveIn (hu.symm ▸ hv.symm ▸ hcons),
      Finset.eq_univ_of_card v.1 (hv.trans hV.symm)]
    exact Finset.subset_univ u.1
  · rw [SimpleGraph.adj_comm, quasiJohnsonGraph_adj_of_consecutiveIn (hv.symm ▸ hu.symm ▸ hcons),
      Finset.eq_univ_of_card u.1 (hu.trans hV.symm)]
    exact Finset.subset_univ v.1
  · exfalso
    exact huv (Subtype.ext ((Finset.eq_univ_of_card u.1 (hu.trans hV.symm)).trans
      (Finset.eq_univ_of_card v.1 (hv.trans hV.symm)).symm))

/-- On any 3-element ground set `V`, `quasiJohnsonGraph V {2, 3}` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_two_three_of_card_eq_three
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 3) :
    IsPairedTwoCoverable (quasiJohnsonGraph V {2, 3}) := by
  rw [quasiJohnsonGraph_two_three_eq_top hV]
  refine isPairedTwoCoverable_top_of_card ?_
  rw [card_quasiJohnsonVertex, hV]
  decide

/-- Specialization to `Fin 3`: `quasiJohnsonGraph (Fin 3) {2, 3}` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_three_two_three :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 3) {2, 3}) :=
  isPairedTwoCoverable_quasiJohnsonGraph_two_three_of_card_eq_three (by simp)

/-! #### Coordinate-Free Analysis of the 7-Vertex Graph `quasiJohnsonGraph V {1, 2, 3}` -/

private def walk1_qj3 {α : Type*} {H : SimpleGraph α} {a b : α} (h1 : H.Adj a b) : H.Walk a b :=
  SimpleGraph.Walk.cons h1 .nil

private def walk2_qj3 {α : Type*} {H : SimpleGraph α} {a b c : α} (h1 : H.Adj a b)
    (h2 : H.Adj b c) : H.Walk a c :=
  SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil)

private def walk3_qj3 {α : Type*} {H : SimpleGraph α} {a b c d : α} (h1 : H.Adj a b)
    (h2 : H.Adj b c) (h3 : H.Adj c d) : H.Walk a d :=
  SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 .nil))

private def walk4_qj3 {α : Type*} {H : SimpleGraph α} {a b c d e : α} (h1 : H.Adj a b)
    (h2 : H.Adj b c) (h3 : H.Adj c d) (h4 : H.Adj d e) : H.Walk a e :=
  SimpleGraph.Walk.cons h1
    (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h4 .nil)))

private lemma nodup_of_card_toFinset_eq_length {α : Type*} [DecidableEq α] :
    ∀ {l : List α}, l.toFinset.card = l.length → l.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    rw [List.toFinset_cons, List.length_cons] at h
    by_cases ha : a ∈ t
    · rw [Finset.insert_eq_of_mem (List.mem_toFinset.mpr ha)] at h
      have hle : t.toFinset.card ≤ t.length := List.toFinset_card_le t
      omega
    · rw [Finset.card_insert_of_notMem (mt List.mem_toFinset.mp ha)] at h
      exact List.nodup_cons.mpr ⟨ha, nodup_of_card_toFinset_eq_length (by omega)⟩

private lemma nodup_seven_levels {V : Type*}
    {c w₁ w₂ w₃ z₁ z₂ z₃ : QuasiJohnsonVertex V {1, 2, 3}}
    (hc : c.1.card = 3)
    (hw₁ : w₁.1.card = 2) (hw₂ : w₂.1.card = 2) (hw₃ : w₃.1.card = 2)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (hz₁ : z₁.1.card = 1) (hz₂ : z₂.1.card = 1) (hz₃ : z₃.1.card = 1)
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃) :
    [c, w₁, w₂, w₃, z₁, z₂, z₃].Nodup := by
  have ne_card {a b : QuasiJohnsonVertex V {1, 2, 3}} (hab : a.1.card ≠ b.1.card) : a ≠ b :=
    fun h ↦ hab (congrArg (fun x ↦ x.1.card) h)
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨ne_card (by omega), ne_card (by omega), ne_card (by omega), ne_card (by omega),
      ne_card (by omega), ne_card (by omega)⟩,
    ⟨hw₁₂, hw₁₃, ne_card (by omega), ne_card (by omega), ne_card (by omega)⟩,
    ⟨hw₂₃, ne_card (by omega), ne_card (by omega), ne_card (by omega)⟩,
    ⟨ne_card (by omega), ne_card (by omega), ne_card (by omega)⟩,
    ⟨hz₁₂, hz₁₃⟩, hz₂₃⟩

private lemma hasP2C_seven_of_subset {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3)
    {c w₁ w₂ w₃ z₁ z₂ z₃ u v x y : QuasiJohnsonVertex V {1, 2, 3}}
    (hc : c.1.card = 3)
    (hw₁ : w₁.1.card = 2) (hw₂ : w₂.1.card = 2) (hw₃ : w₃.1.card = 2)
    (hw₁₂ : w₁ ≠ w₂) (hw₁₃ : w₁ ≠ w₃) (hw₂₃ : w₂ ≠ w₃)
    (hz₁ : z₁.1.card = 1) (hz₂ : z₂.1.card = 1) (hz₃ : z₃.1.card = 1)
    (hz₁₂ : z₁ ≠ z₂) (hz₁₃ : z₁ ≠ z₃) (hz₂₃ : z₂ ≠ z₃)
    (p : (quasiJohnsonGraph V {1, 2, 3}).Walk u v)
    (q : (quasiJohnsonGraph V {1, 2, 3}).Walk x y)
    (hlen : (p.support ++ q.support).length = 7)
    (hmem : ∀ m, m ∈ [c, w₁, w₂, w₃, z₁, z₂, z₃] → m ∈ p.support ++ q.support) :
    HasP2C (quasiJohnsonGraph V {1, 2, 3}) u v x y := by
  let ref := [c, w₁, w₂, w₃, z₁, z₂, z₃]
  let l := p.support ++ q.support
  have href_nd : ref.Nodup :=
    nodup_seven_levels hc hw₁ hw₂ hw₃ hw₁₂ hw₁₃ hw₂₃ hz₁ hz₂ hz₃ hz₁₂ hz₁₃ hz₂₃
  have href_card : ref.toFinset.card = 7 := by
    rw [List.toFinset_card_of_nodup href_nd]
    rfl
  have hsub : ref.toFinset ⊆ l.toFinset := fun m hm ↦
    List.mem_toFinset.mpr (hmem m (List.mem_toFinset.mp hm))
  have hle₁ : 7 ≤ l.toFinset.card := href_card ▸ Finset.card_le_card hsub
  have hle₂ : l.toFinset.card ≤ 7 := hlen ▸ List.toFinset_card_le l
  have hl_card : l.toFinset.card = 7 := by omega
  have hl_nd : l.Nodup := nodup_of_card_toFinset_eq_length (hl_card.trans hlen.symm)
  obtain ⟨hp, hq, hdisj⟩ := List.nodup_append'.mp hl_nd
  have hcard_univ : Fintype.card (QuasiJohnsonVertex V {1, 2, 3}) = 7 := by
    rw [card_quasiJohnsonVertex, hV]
    decide
  have huniv : l.toFinset = Finset.univ := Finset.eq_univ_of_card _ (hl_card.trans hcard_univ.symm)
  refine ⟨p, q, by rwa [SimpleGraph.Walk.isPath_def], by rwa [SimpleGraph.Walk.isPath_def], hdisj,
    fun w ↦ ?_⟩
  exact List.mem_append.mp (List.mem_toFinset.mp (huniv ▸ Finset.mem_univ w))

private lemma adj_of_card_one_ne {V : Type*} [DecidableEq V]
    {z₁ z₂ : QuasiJohnsonVertex V {1, 2, 3}} (hz₁ : z₁.1.card = 1) (hz₂ : z₂.1.card = 1)
    (hne : z₁ ≠ z₂) :
    (quasiJohnsonGraph V {1, 2, 3}).Adj z₁ z₂ := by
  rw [quasiJohnsonGraph_adj_of_card_eq (hz₁.trans hz₂.symm), hz₁]
  have hempty : z₁.1 ∩ z₂.1 = ∅ := by
    by_contra h
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have ha₁ : ({a} : Finset V) = z₁.1 :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp ha).1)
        (by simp [hz₁])
    have ha₂ : ({a} : Finset V) = z₂.1 :=
      Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp ha).2)
        (by simp [hz₂])
    exact hne (Subtype.ext (ha₁.symm.trans ha₂))
  simp [hempty]

private lemma adj_of_card_two_ne {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {w₁ w₂ : QuasiJohnsonVertex V {1, 2, 3}}
    (hw₁ : w₁.1.card = 2) (hw₂ : w₂.1.card = 2) (hne : w₁ ≠ w₂) :
    (quasiJohnsonGraph V {1, 2, 3}).Adj w₁ w₂ := by
  rw [quasiJohnsonGraph_adj_of_card_eq (hw₁.trans hw₂.symm), hw₁]
  have hnot_sub : ¬ w₂.1 ⊆ w₁.1 := fun hsub ↦
    hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by omega)).symm)
  have hss : w₁.1 ⊂ w₁.1 ∪ w₂.1 :=
    Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_left,
      fun heq ↦ hnot_sub (heq ▸ Finset.subset_union_right)⟩
  have hlt := Finset.card_lt_card hss
  have hle : (w₁.1 ∪ w₂.1).card ≤ 3 := (Finset.card_le_univ (w₁.1 ∪ w₂.1)).trans_eq hV
  have hui := Finset.card_union_add_card_inter w₁.1 w₂.1
  omega

private lemma adj_of_card_two_three {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {w c : QuasiJohnsonVertex V {1, 2, 3}}
    (hw : w.1.card = 2) (hc : c.1.card = 3) :
    (quasiJohnsonGraph V {1, 2, 3}).Adj w c := by
  have hcons : ConsecutiveIn ({1, 2, 3} : Finset ℕ) 2 3 := by decide
  rw [quasiJohnsonGraph_adj_of_consecutiveIn (hw.symm ▸ hc.symm ▸ hcons),
    Finset.eq_univ_of_card c.1 (hc.trans hV.symm)]
  exact Finset.subset_univ w.1

private lemma adj_of_card_one_two_subset {V : Type*} [DecidableEq V]
    {z w : QuasiJohnsonVertex V {1, 2, 3}} (hz : z.1.card = 1) (hw : w.1.card = 2)
    (hsub : z.1 ⊆ w.1) :
    (quasiJohnsonGraph V {1, 2, 3}).Adj z w := by
  have hcons : ConsecutiveIn ({1, 2, 3} : Finset ℕ) 1 2 := by decide
  exact (quasiJohnsonGraph_adj_of_consecutiveIn (hz.symm ▸ hw.symm ▸ hcons)).mpr hsub

private lemma not_subset_iff_eq_compl {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {z w : QuasiJohnsonVertex V {1, 2, 3}}
    (hz : z.1.card = 1) (hw : w.1.card = 2) :
    ¬ z.1 ⊆ w.1 ↔ z.1 = w.1ᶜ := by
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hz
  have hcompl_card : (w.1ᶜ).card = 1 := by
    rw [Finset.card_compl, hV, hw]
  constructor
  · intro hnot
    have ha_not : a ∉ w.1 := fun hm ↦ hnot (ha ▸ Finset.singleton_subset_iff.mpr hm)
    have hsub : z.1 ⊆ w.1ᶜ := ha ▸ Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr ha_not)
    exact Finset.eq_of_subset_of_card_le hsub (by rw [hz, hcompl_card])
  · intro heq hsub
    have ha_mem : a ∈ w.1 := hsub (ha ▸ Finset.mem_singleton_self a)
    have ha_compl : a ∈ w.1ᶜ := heq ▸ ha ▸ Finset.mem_singleton_self a
    exact (Finset.mem_compl.mp ha_compl) ha_mem

private lemma subset_or_subset_of_card_one_ne {V : Type*} [Fintype V]
    (hV : Fintype.card V = 3) {z₁ z₂ w : QuasiJohnsonVertex V {1, 2, 3}}
    (hz₁ : z₁.1.card = 1) (hz₂ : z₂.1.card = 1) (hw : w.1.card = 2) (hne : z₁ ≠ z₂) :
    z₁.1 ⊆ w.1 ∨ z₂.1 ⊆ w.1 := by
  classical
  by_contra h
  push Not at h
  have h₁ := (not_subset_iff_eq_compl hV hz₁ hw).mp h.1
  have h₂ := (not_subset_iff_eq_compl hV hz₂ hw).mp h.2
  exact hne (Subtype.ext (h₁.trans h₂.symm))

private lemma subset_or_subset_of_card_two_ne {V : Type*} [Fintype V]
    (hV : Fintype.card V = 3) {z w₁ w₂ : QuasiJohnsonVertex V {1, 2, 3}}
    (hz : z.1.card = 1) (hw₁ : w₁.1.card = 2) (hw₂ : w₂.1.card = 2) (hne : w₁ ≠ w₂) :
    z.1 ⊆ w₁.1 ∨ z.1 ⊆ w₂.1 := by
  classical
  by_contra h
  push Not at h
  have h₁ := (not_subset_iff_eq_compl hV hz hw₁).mp h.1
  have h₂ := (not_subset_iff_eq_compl hV hz hw₂).mp h.2
  have hc_eq : w₁.1ᶜ = w₂.1ᶜ := h₁.symm.trans h₂
  exact hne (Subtype.ext (by rw [← compl_compl w₁.1, hc_eq, compl_compl]))

private lemma card_level_eq_three {V : Type*} [Fintype V] (hV : Fintype.card V = 3) {k : ℕ}
    (hk : k = 1 ∨ k = 2) :
    Fintype.card {s : Finset V // s.card = k} = 3 := by
  rw [SimpleGraph.card_finset_card_eq, hV]
  rcases hk with rfl | rfl <;> decide

private lemma exists_third_in_level {V : Type*} [Fintype V]
    (hV : Fintype.card V = 3) {k : ℕ} (hkA : k ∈ ({1, 2, 3} : Finset ℕ))
    (hk : k = 1 ∨ k = 2) {u v : QuasiJohnsonVertex V {1, 2, 3}}
    (hu : u.1.card = k) (hv : v.1.card = k) (huv : u ≠ v) :
    ∃ d : QuasiJohnsonVertex V {1, 2, 3}, d.1.card = k ∧ d ≠ u ∧ d ≠ v := by
  classical
  let u' : {s : Finset V // s.card = k} := ⟨u.1, hu⟩
  let v' : {s : Finset V // s.card = k} := ⟨v.1, hv⟩
  have huv' : u' ≠ v' := fun h ↦
    huv (Subtype.ext (congrArg (fun t : {s : Finset V // s.card = k} ↦ t.1) h))
  let rem := ((Finset.univ : Finset {s : Finset V // s.card = k}).erase u').erase v'
  have hpos : 0 < rem.card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv'.symm, Finset.mem_univ v'⟩),
      Finset.card_erase_of_mem (Finset.mem_univ u'), Finset.card_univ, card_level_eq_three hV hk]
    omega
  obtain ⟨d', hd'⟩ := Finset.card_pos.mp hpos
  simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true] at hd'
  exact ⟨⟨d'.1, by rw [d'.2]; exact hkA⟩, d'.2,
    fun h ↦ hd'.2 (Subtype.ext (congrArg (fun t : QuasiJohnsonVertex V {1, 2, 3} ↦ t.1) h)),
    fun h ↦ hd'.1 (Subtype.ext (congrArg (fun t : QuasiJohnsonVertex V {1, 2, 3} ↦ t.1) h))⟩

private lemma exists_other_two_in_level {V : Type*} [Fintype V]
    (hV : Fintype.card V = 3) {k : ℕ} (hkA : k ∈ ({1, 2, 3} : Finset ℕ))
    (hk : k = 1 ∨ k = 2) {u : QuasiJohnsonVertex V {1, 2, 3}} (hu : u.1.card = k) :
    ∃ b d : QuasiJohnsonVertex V {1, 2, 3},
      b.1.card = k ∧ d.1.card = k ∧ b ≠ u ∧ d ≠ u ∧ b ≠ d := by
  classical
  let u' : {s : Finset V // s.card = k} := ⟨u.1, hu⟩
  let rem := (Finset.univ : Finset {s : Finset V // s.card = k}).erase u'
  have hcard : rem.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ u'), Finset.card_univ, card_level_eq_three hV hk]
  obtain ⟨b', d', hbd', hrem⟩ := Finset.card_eq_two.mp hcard
  have hb' : b' ∈ rem := hrem ▸ Finset.mem_insert_self b' {d'}
  have hd' : d' ∈ rem := hrem ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self d')
  simp only [rem, Finset.mem_erase, Finset.mem_univ, and_true] at hb' hd'
  exact ⟨⟨b'.1, by rw [b'.2]; exact hkA⟩, ⟨d'.1, by rw [d'.2]; exact hkA⟩, b'.2, d'.2,
    fun h ↦ hb' (Subtype.ext (congrArg (fun t : QuasiJohnsonVertex V {1, 2, 3} ↦ t.1) h)),
    fun h ↦ hd' (Subtype.ext (congrArg (fun t : QuasiJohnsonVertex V {1, 2, 3} ↦ t.1) h)),
    fun h ↦ hbd' (Subtype.ext (congrArg (fun t : QuasiJohnsonVertex V {1, 2, 3} ↦ t.1) h))⟩

private lemma not_four_in_level {V : Type*} [Fintype V]
    (hV : Fintype.card V = 3) {k : ℕ} (hk : k = 1 ∨ k = 2)
    {u v x y : QuasiJohnsonVertex V {1, 2, 3}} (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : u.1.card = k) (hv : v.1.card = k) (hx : x.1.card = k) (hy : y.1.card = k) :
    False := by
  have lift_ne {a b : QuasiJohnsonVertex V {1, 2, 3}} {ha : a.1.card = k} {hb : b.1.card = k}
      (hab : a ≠ b) : (⟨a.1, ha⟩ : {s : Finset V // s.card = k}) ≠ ⟨b.1, hb⟩ :=
    fun h ↦ hab (Subtype.ext (congrArg (fun t : {s : Finset V // s.card = k} ↦ t.1) h))
  rcases hq with ⟨huv, hux, huy, hvx, hvy, hxy⟩
  have hq' : IsDisjointTerminalQuadruple
      (⟨u.1, hu⟩ : {s : Finset V // s.card = k}) ⟨v.1, hv⟩ ⟨x.1, hx⟩ ⟨y.1, hy⟩ :=
    ⟨lift_ne huv, lift_ne hux, lift_ne huy, lift_ne hvx, lift_ne hvy, lift_ne hxy⟩
  have hge : 4 ≤ Fintype.card {s : Finset V // s.card = k} :=
    exists_isDisjointTerminalQuadruple_iff_card.mp ⟨_, _, _, _, hq'⟩
  rw [card_level_eq_three hV hk] at hge
  omega

/-- Subcase `u` at level `3`: either some level-`2` vertex avoids `{v, x, y}` (bridged via
`hasP2C_bridge_one` onto `quasiJohnsonGraph V {1, 2}`), or `{v, x, y}` are all three 2-subsets of
`V` and explicit paths `u ~ v` and `x ~ yᶜ ~ vᶜ ~ xᶜ ~ y` cover all `7` vertices. -/
private lemma hasP2C_one_two_three_top_left {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {u v x y : QuasiJohnsonVertex V {1, 2, 3}}
    (hq : IsDisjointTerminalQuadruple u v x y) (hu : u.1.card = 3) :
    HasP2C (quasiJohnsonGraph V {1, 2, 3}) u v x y := by
  let f₁ := quasiJohnsonGraphConvexEmb V (B := {1, 2}) (A := {1, 2, 3}) (by decide) (by decide)
  let f₂ := quasiJohnsonLevelEmb V (A := {1, 2, 3}) (a := 3) (by decide)
  have hu_univ : u.1 = Finset.univ := Finset.eq_univ_of_card u.1 (hu.trans hV.symm)
  let c₃ : {s : Finset V // s.card = 3} := ⟨Finset.univ, Finset.card_univ.trans hV⟩
  have huf₂ : f₂ c₃ = u := Subtype.ext hu_univ.symm
  have hcov : ∀ w : QuasiJohnsonVertex V {1, 2, 3},
      w ∈ Set.range f₁ ∨ w ∈ Set.range f₂ := by
    intro w
    rw [range_quasiJohnsonGraphConvexEmb, range_quasiJohnsonLevelEmb]
    have hw := w.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw
    · exact Or.inl (by simp [hw])
    · exact Or.inl (by simp [hw])
    · exact Or.inr hw
  have hdisj : Disjoint (Set.range f₁) (Set.range f₂) := by
    rw [range_quasiJohnsonGraphConvexEmb, range_quasiJohnsonLevelEmb, Set.disjoint_left]
    intro w hw₁ hw₂
    change w.1.card ∈ ({1, 2} : Finset ℕ) at hw₁
    change w.1.card = 3 at hw₂
    rw [hw₂] at hw₁
    exact absurd hw₁ (by decide)
  have hmem₁ {w : QuasiJohnsonVertex V {1, 2, 3}} (hne : u ≠ w) : w ∈ Set.range f₁ := by
    rcases hcov w with hw₁ | hw₂
    · exact hw₁
    · rw [range_quasiJohnsonLevelEmb] at hw₂
      exact (hne (Subtype.ext (hu_univ.trans
        (Finset.eq_univ_of_card w.1 (hw₂.trans hV.symm)).symm))).elim
  obtain ⟨v', rfl⟩ := hmem₁ hq.1
  obtain ⟨x', rfl⟩ := hmem₁ hq.2.1
  obtain ⟨y', rfl⟩ := hmem₁ hq.2.2.1
  by_cases hex : ∃ a : QuasiJohnsonVertex V {1, 2}, a.1.card = 2 ∧ a ≠ v' ∧ a ≠ x' ∧ a ≠ y'
  · obtain ⟨a, ha_card, hav, hax, hay⟩ := hex
    have hvx' : v' ≠ x' := f₁.injective.ne_iff.mp hq.2.2.2.1
    have hvy' : v' ≠ y' := f₁.injective.ne_iff.mp hq.2.2.2.2.1
    have hxy' : x' ≠ y' := f₁.injective.ne_iff.mp hq.2.2.2.2.2
    have hqa : IsDisjointTerminalQuadruple a v' x' y' := ⟨hav, hax, hay, hvx', hvy', hxy'⟩
    have hp2c₁₂ := (isPairedTwoCoverable_quasiJohnsonGraph_one_two_of_card_eq_three hV).2 hqa
    have hr : (SimpleGraph.Walk.nil : (SimpleGraph.johnsonGraph V 3).Walk c₃ c₃).IsHamiltonian := by
      rw [SimpleGraph.Walk.isHamiltonian_iff_isPath_and_forall_mem_support]
      refine ⟨SimpleGraph.Walk.IsPath.nil, fun s ↦ ?_⟩
      have hs : s = c₃ := Subtype.ext (Finset.eq_univ_of_card s.1 (s.2.trans hV.symm))
      simp [hs]
    have hadj : (quasiJohnsonGraph V {1, 2, 3}).Adj (f₂ c₃) (f₁ a) :=
      (adj_of_card_two_three hV ha_card (by simp [f₂, c₃, hV])).symm
    rw [← huf₂]
    exact hasP2C_bridge_one f₁.toHom f₂.toHom f₁.injective f₂.injective hdisj hcov hp2c₁₂ hr hadj
  · push Not at hex
    let emb₂ : {s : Finset V // s.card = 2} ↪ QuasiJohnsonVertex V {1, 2, 3} :=
      (quasiJohnsonLevelEmb V (A := {1, 2, 3}) (a := 2) (by decide)).toEmbedding
    let S₂ : Finset (QuasiJohnsonVertex V {1, 2, 3}) := Finset.univ.map emb₂
    have hS₂_card : S₂.card = 3 := by
      rw [Finset.card_map, Finset.card_univ, card_level_eq_three hV (Or.inr rfl)]
    have hS₂_sub : S₂ ⊆ {f₁ v', f₁ x', f₁ y'} := by
      intro w hw
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hw
      let a : QuasiJohnsonVertex V {1, 2} := ⟨s.1, by rw [s.2]; decide⟩
      have hcases : a = v' ∨ a = x' ∨ a = y' := by
        by_contra hnot
        push Not at hnot
        exact hnot.2.2 (hex a s.2 hnot.1 hnot.2.1)
      have hfa : f₁ a = emb₂ s := rfl
      rcases hcases with rfl | rfl | rfl <;> simp [← hfa]
    have htri_le : ({f₁ v', f₁ x', f₁ y'} : Finset _).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (by simp)))
    have hS₂_eq : S₂ = {f₁ v', f₁ x', f₁ y'} :=
      Finset.eq_of_subset_of_card_le hS₂_sub (by omega)
    have hcard_of_mem_S₂ {w : QuasiJohnsonVertex V {1, 2, 3}} (hw : w ∈ S₂) : w.1.card = 2 := by
      obtain ⟨s, -, rfl⟩ := Finset.mem_map.mp hw
      exact s.2
    have hv_card : (f₁ v').1.card = 2 := hcard_of_mem_S₂ (hS₂_eq ▸ by simp)
    have hx_card : (f₁ x').1.card = 2 := hcard_of_mem_S₂ (hS₂_eq ▸ by simp)
    have hy_card : (f₁ y').1.card = 2 := hcard_of_mem_S₂ (hS₂_eq ▸ by simp)
    let zv : QuasiJohnsonVertex V {1, 2, 3} :=
      ⟨(f₁ v').1ᶜ, by rw [Finset.card_compl, hV, hv_card]; decide⟩
    let zx : QuasiJohnsonVertex V {1, 2, 3} :=
      ⟨(f₁ x').1ᶜ, by rw [Finset.card_compl, hV, hx_card]; decide⟩
    let zy : QuasiJohnsonVertex V {1, 2, 3} :=
      ⟨(f₁ y').1ᶜ, by rw [Finset.card_compl, hV, hy_card]; decide⟩
    have hzv : zv.1.card = 1 := by rw [Finset.card_compl, hV, hv_card]
    have hzx : zx.1.card = 1 := by rw [Finset.card_compl, hV, hx_card]
    have hzy : zy.1.card = 1 := by rw [Finset.card_compl, hV, hy_card]
    have hvx : f₁ v' ≠ f₁ x' := hq.2.2.2.1
    have hvy : f₁ v' ≠ f₁ y' := hq.2.2.2.2.1
    have hxy : f₁ x' ≠ f₁ y' := hq.2.2.2.2.2
    have hzy_zv : zy ≠ zv := fun h ↦ hvy.symm (Subtype.ext <| by
      simpa [zy, zv] using congrArg (fun t : QuasiJohnsonVertex V {1, 2, 3} ↦ t.1ᶜ) h)
    have hzy_zx : zy ≠ zx := fun h ↦ hxy.symm (Subtype.ext <| by
      simpa [zy, zx] using congrArg (fun t : QuasiJohnsonVertex V {1, 2, 3} ↦ t.1ᶜ) h)
    have hzv_zx : zv ≠ zx := fun h ↦ hvx (Subtype.ext <| by
      simpa [zv, zx] using congrArg (fun t : QuasiJohnsonVertex V {1, 2, 3} ↦ t.1ᶜ) h)
    have hzy_sub_x : zy.1 ⊆ (f₁ x').1 := by
      by_contra hnot
      have heq := (not_subset_iff_eq_compl hV hzy hx_card).mp hnot
      exact hzy_zx (Subtype.ext heq)
    have hzx_sub_y : zx.1 ⊆ (f₁ y').1 := by
      by_contra hnot
      have heq := (not_subset_iff_eq_compl hV hzx hy_card).mp hnot
      exact hzy_zx.symm (Subtype.ext heq)
    let p := walk1_qj3 (adj_of_card_two_three hV hv_card hu).symm
    let q := walk4_qj3
      (adj_of_card_one_two_subset hzy hx_card hzy_sub_x).symm
      (adj_of_card_one_ne hzy hzv hzy_zv)
      (adj_of_card_one_ne hzv hzx hzv_zx)
      (adj_of_card_one_two_subset hzx hy_card hzx_sub_y)
    refine hasP2C_seven_of_subset hV hu hv_card hx_card hy_card hvx hvy hxy
      hzy hzv hzx hzy_zv hzy_zx hzv_zx p q rfl ?_
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [p, q, walk1_qj3, walk4_qj3]

/-- Subcase `3` terminals in level `2` (`u, v, x`) and `1` terminal in level `1` (`y`). -/
private lemma hasP2C_one_two_three_three_two_one_one {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {u v x y : QuasiJohnsonVertex V {1, 2, 3}}
    (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : u.1.card = 2) (hv : v.1.card = 2) (hx : x.1.card = 2) (hy : y.1.card = 1) :
    HasP2C (quasiJohnsonGraph V {1, 2, 3}) u v x y := by
  let c : QuasiJohnsonVertex V {1, 2, 3} := ⟨Finset.univ, by rw [Finset.card_univ, hV]; decide⟩
  have hc : c.1.card = 3 := by simp [c, hV]
  obtain ⟨z₁, z₂, hz₁, hz₂, hz₁y, hz₂y, hz₁₂⟩ :=
    exists_other_two_in_level hV (by decide) (Or.inl rfl) hy
  rcases subset_or_subset_of_card_one_ne hV hz₁ hz₂ hx hz₁₂ with hsub | hsub
  · let p := walk2_qj3 (adj_of_card_two_three hV hu hc) (adj_of_card_two_three hV hv hc).symm
    let q := walk3_qj3 (adj_of_card_one_two_subset hz₁ hx hsub).symm
      (adj_of_card_one_ne hz₁ hz₂ hz₁₂) (adj_of_card_one_ne hz₂ hy hz₂y)
    refine hasP2C_seven_of_subset hV hc hu hv hx hq.1 hq.2.1 hq.2.2.2.1
      hz₁ hz₂ hy hz₁₂ hz₁y hz₂y p q rfl ?_
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [p, q, walk2_qj3, walk3_qj3]
  · let p := walk2_qj3 (adj_of_card_two_three hV hu hc) (adj_of_card_two_three hV hv hc).symm
    let q := walk3_qj3 (adj_of_card_one_two_subset hz₂ hx hsub).symm
      (adj_of_card_one_ne hz₂ hz₁ hz₁₂.symm) (adj_of_card_one_ne hz₁ hy hz₁y)
    refine hasP2C_seven_of_subset hV hc hu hv hx hq.1 hq.2.1 hq.2.2.2.1
      hz₂ hz₁ hy hz₁₂.symm hz₂y hz₁y p q rfl ?_
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [p, q, walk2_qj3, walk3_qj3]

/-- Subcase `3` terminals in level `1` (`u, v, x`) and `1` terminal in level `2` (`y`). -/
private lemma hasP2C_one_two_three_three_one_one_two {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {u v x y : QuasiJohnsonVertex V {1, 2, 3}}
    (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : u.1.card = 1) (hv : v.1.card = 1) (hx : x.1.card = 1) (hy : y.1.card = 2) :
    HasP2C (quasiJohnsonGraph V {1, 2, 3}) u v x y := by
  let c : QuasiJohnsonVertex V {1, 2, 3} := ⟨Finset.univ, by rw [Finset.card_univ, hV]; decide⟩
  have hc : c.1.card = 3 := by simp [c, hV]
  obtain ⟨w₁, w₂, hw₁, hw₂, hw₁y, hw₂y, hw₁₂⟩ :=
    exists_other_two_in_level hV (by decide) (Or.inr rfl) hy
  rcases subset_or_subset_of_card_two_ne hV hx hw₁ hw₂ hw₁₂ with hsub | hsub
  · let p := walk1_qj3 (adj_of_card_one_ne hu hv hq.1)
    let q := walk4_qj3 (adj_of_card_one_two_subset hx hw₁ hsub)
      (adj_of_card_two_ne hV hw₁ hw₂ hw₁₂) (adj_of_card_two_three hV hw₂ hc)
      (adj_of_card_two_three hV hy hc).symm
    refine hasP2C_seven_of_subset hV hc hw₁ hw₂ hy hw₁₂ hw₁y hw₂y
      hu hv hx hq.1 hq.2.1 hq.2.2.2.1 p q rfl ?_
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [p, q, walk1_qj3, walk4_qj3]
  · let p := walk1_qj3 (adj_of_card_one_ne hu hv hq.1)
    let q := walk4_qj3 (adj_of_card_one_two_subset hx hw₂ hsub)
      (adj_of_card_two_ne hV hw₂ hw₁ hw₁₂.symm) (adj_of_card_two_three hV hw₁ hc)
      (adj_of_card_two_three hV hy hc).symm
    refine hasP2C_seven_of_subset hV hc hw₂ hw₁ hy hw₁₂.symm hw₂y hw₁y
      hu hv hx hq.1 hq.2.1 hq.2.2.2.1 p q rfl ?_
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [p, q, walk1_qj3, walk4_qj3]

/-- Subcase `u, v` in level `2` and `x, y` in level `1`. -/
private lemma hasP2C_one_two_three_two_two_same {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {u v x y : QuasiJohnsonVertex V {1, 2, 3}}
    (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : u.1.card = 2) (hv : v.1.card = 2) (hx : x.1.card = 1) (hy : y.1.card = 1) :
    HasP2C (quasiJohnsonGraph V {1, 2, 3}) u v x y := by
  let c : QuasiJohnsonVertex V {1, 2, 3} := ⟨Finset.univ, by rw [Finset.card_univ, hV]; decide⟩
  have hc : c.1.card = 3 := by simp [c, hV]
  obtain ⟨w, hw, hwu, hwv⟩ := exists_third_in_level hV (by decide) (Or.inr rfl) hu hv hq.1
  obtain ⟨z, hz, hzx, hzy⟩ := exists_third_in_level hV (by decide) (Or.inl rfl) hx hy hq.2.2.2.2.2
  let p := walk3_qj3 (adj_of_card_two_three hV hu hc) (adj_of_card_two_three hV hw hc).symm
    (adj_of_card_two_ne hV hw hv hwv)
  let q := walk2_qj3 (adj_of_card_one_ne hx hz hzx.symm) (adj_of_card_one_ne hz hy hzy)
  refine hasP2C_seven_of_subset hV hc hu hw hv hwu.symm hq.1 hwv
    hx hz hy hzx.symm hq.2.2.2.2.2 hzy p q rfl ?_
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [p, q, walk2_qj3, walk3_qj3]

/-- Auxiliary for cross `2 + 2` split (`u, x` in level `2` and `v, y` in level `1`) when the
remaining level-`2` vertex `w` contains `y.1`. -/
private lemma hasP2C_one_two_three_two_two_cross_aux {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {u v x y w z : QuasiJohnsonVertex V {1, 2, 3}}
    (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : u.1.card = 2) (hv : v.1.card = 1) (hx : x.1.card = 2) (hy : y.1.card = 1)
    (hw : w.1.card = 2) (hwu : w ≠ u) (hwx : w ≠ x)
    (hz : z.1.card = 1) (hzv : z ≠ v) (hzy : z ≠ y)
    (hyw : y.1 ⊆ w.1) :
    HasP2C (quasiJohnsonGraph V {1, 2, 3}) u v x y := by
  let c : QuasiJohnsonVertex V {1, 2, 3} := ⟨Finset.univ, by rw [Finset.card_univ, hV]; decide⟩
  have hc : c.1.card = 3 := by simp [c, hV]
  by_cases hzu : z.1 ⊆ u.1
  · let p := walk2_qj3 (adj_of_card_one_two_subset hz hu hzu).symm (adj_of_card_one_ne hz hv hzv)
    let q := walk3_qj3 (adj_of_card_two_three hV hx hc) (adj_of_card_two_three hV hw hc).symm
      (adj_of_card_one_two_subset hy hw hyw).symm
    refine hasP2C_seven_of_subset hV hc hu hx hw hq.2.1 hwu.symm hwx.symm
      hz hv hy hzv hzy hq.2.2.2.2.1 p q rfl ?_
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [p, q, walk2_qj3, walk3_qj3]
  · have hvu : v.1 ⊆ u.1 :=
      (subset_or_subset_of_card_one_ne hV hv hz hu hzv.symm).resolve_right hzu
    have hzw : z.1 ⊆ w.1 :=
      (subset_or_subset_of_card_two_ne hV hz hu hw hwu.symm).resolve_left hzu
    let p := walk1_qj3 (adj_of_card_one_two_subset hv hu hvu).symm
    let q := walk4_qj3 (adj_of_card_two_three hV hx hc) (adj_of_card_two_three hV hw hc).symm
      (adj_of_card_one_two_subset hz hw hzw).symm (adj_of_card_one_ne hz hy hzy)
    refine hasP2C_seven_of_subset hV hc hu hx hw hq.2.1 hwu.symm hwx.symm
      hv hz hy hzv.symm hq.2.2.2.2.1 hzy p q rfl ?_
    intro m hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [p, q, walk1_qj3, walk4_qj3]

/-- Subcase `u, x` in level `2` and `v, y` in level `1`. -/
private lemma hasP2C_one_two_three_two_two_cross {V : Type*} [Fintype V] [DecidableEq V]
    (hV : Fintype.card V = 3) {u v x y : QuasiJohnsonVertex V {1, 2, 3}}
    (hq : IsDisjointTerminalQuadruple u v x y)
    (hu : u.1.card = 2) (hv : v.1.card = 1) (hx : x.1.card = 2) (hy : y.1.card = 1) :
    HasP2C (quasiJohnsonGraph V {1, 2, 3}) u v x y := by
  obtain ⟨w, hw, hwu, hwx⟩ := exists_third_in_level hV (by decide) (Or.inr rfl) hu hx hq.2.1
  obtain ⟨z, hz, hzv, hzy⟩ := exists_third_in_level hV (by decide) (Or.inl rfl) hv hy hq.2.2.2.2.1
  rcases subset_or_subset_of_card_one_ne hV hv hy hw hq.2.2.2.2.1 with hvw | hyw
  · exact (hasP2C_one_two_three_two_two_cross_aux hV hq.swap hx hy hu hv hw hwx hwu
      hz hzy hzv hvw).swap
  · exact hasP2C_one_two_three_two_two_cross_aux hV hq hu hv hx hy hw hwu hwx hz hzv hzy hyw

/-- On any 3-element ground set `V`, the 7-vertex quasi-Johnson graph
`quasiJohnsonGraph V {1, 2, 3}` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_one_two_three_of_card_eq_three
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 3) :
    IsPairedTwoCoverable (quasiJohnsonGraph V {1, 2, 3}) := by
  have hcard : 4 ≤ Fintype.card (QuasiJohnsonVertex V {1, 2, 3}) := by
    rw [card_quasiJohnsonVertex, hV]
    decide
  refine isPairedTwoCoverable_iff_card.mpr ⟨hcard, fun u v x y hq ↦ ?_⟩
  by_cases hu3 : u.1.card = 3
  · exact hasP2C_one_two_three_top_left hV hq hu3
  · by_cases hv3 : v.1.card = 3
    · exact (hasP2C_one_two_three_top_left hV hq.symm_left hv3).symm_left
    · by_cases hx3 : x.1.card = 3
      · exact (hasP2C_one_two_three_top_left hV hq.swap hx3).swap
      · by_cases hy3 : y.1.card = 3
        · exact (hasP2C_one_two_three_top_left hV hq.swap.symm_left hy3).symm_left.swap
        · have card12 {w : QuasiJohnsonVertex V {1, 2, 3}} (hw3 : w.1.card ≠ 3) :
              w.1.card = 1 ∨ w.1.card = 2 := by
            have hw := w.2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            omega
          rcases card12 hu3 with hu | hu <;> rcases card12 hv3 with hv | hv <;>
            rcases card12 hx3 with hx | hx <;> rcases card12 hy3 with hy | hy
          · exact (not_four_in_level hV (Or.inl rfl) hq hu hv hx hy).elim
          · exact hasP2C_one_two_three_three_one_one_two hV hq hu hv hx hy
          · exact (hasP2C_one_two_three_three_one_one_two hV hq.symm_right hu hv hy hx).symm_right
          · exact (hasP2C_one_two_three_two_two_same hV hq.swap hx hy hu hv).swap
          · exact (hasP2C_one_two_three_three_one_one_two hV hq.swap hx hy hu hv).swap
          · exact (hasP2C_one_two_three_two_two_cross hV hq.symm_left.symm_right
              hv hu hy hx).symm_right.symm_left
          · exact (hasP2C_one_two_three_two_two_cross hV hq.symm_left hv hu hx hy).symm_left
          · exact (hasP2C_one_two_three_three_two_one_one hV hq.symm_left.swap
              hx hy hv hu).swap.symm_left
          · exact (hasP2C_one_two_three_three_one_one_two hV hq.symm_left.swap
              hx hy hv hu).swap.symm_left
          · exact (hasP2C_one_two_three_two_two_cross hV hq.symm_right hu hv hy hx).symm_right
          · exact hasP2C_one_two_three_two_two_cross hV hq hu hv hx hy
          · exact (hasP2C_one_two_three_three_two_one_one hV hq.swap hx hy hu hv).swap
          · exact hasP2C_one_two_three_two_two_same hV hq hu hv hx hy
          · exact (hasP2C_one_two_three_three_two_one_one hV hq.symm_right hu hv hy hx).symm_right
          · exact hasP2C_one_two_three_three_two_one_one hV hq hu hv hx hy
          · exact (not_four_in_level hV (Or.inr rfl) hq hu hv hx hy).elim

/-- Specialization to `Fin 3`: `quasiJohnsonGraph (Fin 3) {1, 2, 3}` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_three_one_two_three :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 3) {1, 2, 3}) :=
  isPairedTwoCoverable_quasiJohnsonGraph_one_two_three_of_card_eq_three (by simp)

/-- Complete characterization of paired 2-coverability for `quasiJohnsonGraph V A` on a 3-element
ground set `V` for nonempty `A ⊆ {1, 2, 3}`: `quasiJohnsonGraph V A` is paired 2-coverable if and
only if `A` has at least two levels (`A ∈ {{1, 2}, {1, 3}, {2, 3}, {1, 2, 3}}`, equivalently
`4 ≤ Fintype.card (QuasiJohnsonVertex V A)`). -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_of_card_eq_three_iff
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 3)
    {A : Finset ℕ} (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 3) :
    IsPairedTwoCoverable (quasiJohnsonGraph V A) ↔
      A = {1, 2} ∨ A = {1, 3} ∨ A = {2, 3} ∨ A = {1, 2, 3} := by
  have hsub : A ⊆ ({1, 2, 3} : Finset ℕ) := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := hA a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hmem : A ∈ (({1, 2, 3} : Finset ℕ).powerset).erase ∅ :=
    Finset.mem_erase.mpr ⟨hA_ne.ne_empty, Finset.mem_powerset.mpr hsub⟩
  have henum : ∀ B ∈ (({1, 2, 3} : Finset ℕ).powerset).erase ∅,
      B = {1} ∨ B = {2} ∨ B = {3} ∨ B = {1, 2} ∨ B = {1, 3} ∨ B = {2, 3} ∨ B = {1, 2, 3} := by
    decide
  rcases henum A hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iff_of_false (not_isPairedTwoCoverable_quasiJohnsonGraph_singleton_of_card_eq_three hV 1)
      (by decide)
  · exact iff_of_false (not_isPairedTwoCoverable_quasiJohnsonGraph_singleton_of_card_eq_three hV 2)
      (by decide)
  · exact iff_of_false (not_isPairedTwoCoverable_quasiJohnsonGraph_singleton_of_card_eq_three hV 3)
      (by decide)
  · exact iff_of_true (isPairedTwoCoverable_quasiJohnsonGraph_one_two_of_card_eq_three hV)
      (Or.inl rfl)
  · exact iff_of_true (isPairedTwoCoverable_quasiJohnsonGraph_one_three_of_card_eq_three hV)
      (Or.inr (Or.inl rfl))
  · exact iff_of_true (isPairedTwoCoverable_quasiJohnsonGraph_two_three_of_card_eq_three hV)
      (Or.inr (Or.inr (Or.inl rfl)))
  · exact iff_of_true (isPairedTwoCoverable_quasiJohnsonGraph_one_two_three_of_card_eq_three hV)
      (Or.inr (Or.inr (Or.inr rfl)))

/-- Specialization to `Fin 3`: complete characterization of paired 2-coverability for
`quasiJohnsonGraph (Fin 3) A` when `A` is a nonempty subset of `{1, 2, 3}`. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_fin_three_iff {A : Finset ℕ}
    (hA_ne : A.Nonempty) (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 3) :
    IsPairedTwoCoverable (quasiJohnsonGraph (Fin 3) A) ↔
      A = {1, 2} ∨ A = {1, 3} ∨ A = {2, 3} ∨ A = {1, 2, 3} :=
  isPairedTwoCoverable_quasiJohnsonGraph_of_card_eq_three_iff (by simp) hA_ne hA

/-- Top-level `3` extension on a 3-element ground set `V`: if `A ⊆ {1, 2}` and
`quasiJohnsonGraph V A` is paired 2-coverable, then `A = {1, 2}` and
`quasiJohnsonGraph V (insert 3 A)` is paired 2-coverable. -/
theorem isPairedTwoCoverable_quasiJohnsonGraph_insert_three_of_card_eq_three
    {V : Type*} [Fintype V] [DecidableEq V] (hV : Fintype.card V = 3)
    {A : Finset ℕ} (hA : ∀ a ∈ A, 1 ≤ a ∧ a ≤ 2)
    (hcov : IsPairedTwoCoverable (quasiJohnsonGraph V A)) :
    IsPairedTwoCoverable (quasiJohnsonGraph V (insert 3 A)) := by
  have hsub : A ⊆ ({1, 2} : Finset ℕ) := by
    intro a ha
    obtain ⟨h₁, h₂⟩ := hA a ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have hmem : A ∈ ({1, 2} : Finset ℕ).powerset := Finset.mem_powerset.mpr hsub
  have henum : ∀ B ∈ ({1, 2} : Finset ℕ).powerset,
      B = ∅ ∨ B = {1} ∨ B = {2} ∨ B = {1, 2} := by
    decide
  rcases henum A hmem with rfl | rfl | rfl | rfl
  · exfalso
    have hge : 4 ≤ Fintype.card (QuasiJohnsonVertex V ∅) :=
      (isPairedTwoCoverable_iff_card.mp hcov).1
    rw [card_quasiJohnsonVertex] at hge
    simp at hge
  · exact (not_isPairedTwoCoverable_quasiJohnsonGraph_singleton_of_card_eq_three hV 1 hcov).elim
  · exact (not_isPairedTwoCoverable_quasiJohnsonGraph_singleton_of_card_eq_three hV 2 hcov).elim
  · have hins : insert 3 ({1, 2} : Finset ℕ) = {1, 2, 3} := by decide
    rw [hins]
    exact isPairedTwoCoverable_quasiJohnsonGraph_one_two_three_of_card_eq_three hV

end CardEqThreeClassification

end Papers.arxiv_2507_15463
