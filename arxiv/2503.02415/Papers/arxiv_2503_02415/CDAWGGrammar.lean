module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroto Fujimaru, Shunsuke Inenaga, "On the
   sensitivity of CDAWG-grammars", arXiv:2503.02415, https://arxiv.org/abs/2503.02415. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02415.CDAWG
public import Mathlib.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# The CDAWG-Grammar `G(T)`, Fact 2, Equation (1), and Example 1

This module constructs the Belazzougui–Cunial CDAWG-grammar `cdawgGrammar T` as a genuine Mathlib
`ContextFreeGrammar α` (Section 1.3–1.4 of Fujimaru and Inenaga, `arXiv:2503.02415`).

## Main definitions
* `grammarSize`: total right-hand side length of a `ContextFreeGrammar`.
* `cdawgGrammar`: the CDAWG-grammar `G(T)` built from `CDAWG(T)` with in-degree-1 nonterminals
  collapsed.

## Main results
* `fact_Gsize` (Fact 2): `grammarSize (cdawgGrammar T) = cdawgSize T - inDegOneCount T`.
* `cdawgGrammar_language`: `(cdawgGrammar T).language = {T}` for strings with a unique end-marker.
* `grammarSize_sub_eq` (Equation (1)): integer difference identity
  `g(T') - g(T) = (e(T') - e(T)) + (v₁(T) - v₁(T'))`.
* `example_size_diff` (Example 1): explicit verification on `T = abcabab$` and `T' = babcabab$`.
-/

namespace Papers.arxiv_2503_02415

public section

universe u
variable {α : Type u}

/-! ## Interval-Partition Concatenation and Sorted Incoming Edges -/

private theorem flatten_of_sorted_interval_partition {S : List α} :
    ∀ (L : List (ℕ × List α)) (base : ℕ),
      base ≤ S.length →
      L.Pairwise (fun x y => x.1 ≤ y.1) →
      (∀ x ∈ L, 0 < x.2.length ∧ x.1 + x.2.length ≤ S.length ∧
        (S.drop x.1).take x.2.length = x.2) →
      (∀ i, base ≤ i ∧ i < S.length ↔
        ∃ p ∈ L, p.1 ≤ i ∧ i < p.1 + p.2.length) →
      (∀ (idx₁ idx₂ : Fin L.length), idx₁ ≠ idx₂ →
        ∀ i, ¬ (L[idx₁].1 ≤ i ∧ i < L[idx₁].1 + L[idx₁].2.length ∧
                L[idx₂].1 ≤ i ∧ i < L[idx₂].1 + L[idx₂].2.length)) →
      (L.map Prod.snd).flatten = S.drop base := by
  intro L
  induction L with
  | nil =>
    intro base hle _ _ hcov _
    have hge : S.length ≤ base := by
      by_contra hlt
      have ⟨p, hp, _⟩ := (hcov base).mp ⟨le_refl _, by omega⟩
      simp at hp
    have heq : base = S.length := le_antisymm hle hge
    simp [heq]
  | cons x rest ih =>
    intro base hle hpair hocc hcov hdisj
    rcases x with ⟨o, w⟩
    have hx_occ := hocc (o, w) List.mem_cons_self
    dsimp only at hx_occ
    have hpair_tail : rest.Pairwise (fun a b => a.1 ≤ b.1) := (List.pairwise_cons.mp hpair).2
    have hpair_head : ∀ y ∈ rest, o ≤ y.1 := (List.pairwise_cons.mp hpair).1
    have ho_ge_base : base ≤ o := by
      have hmem : base ≤ o ∧ o < S.length :=
        (hcov o).mpr ⟨(o, w), List.mem_cons_self, le_refl _, by dsimp only; omega⟩
      exact hmem.1
    have ho_eq_base : o = base := by
      have hbase_lt : base < S.length := by omega
      obtain ⟨p, hp, hp1, hp2⟩ := (hcov base).mp ⟨le_refl _, hbase_lt⟩
      rcases List.mem_cons.mp hp with rfl | hp_rest
      · omega
      · have := hpair_head p hp_rest
        omega
    subst ho_eq_base
    have hrest_ge : ∀ y ∈ rest, o + w.length ≤ y.1 := by
      intro y hy
      rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
      have hge_o : o ≤ rest[k].1 := hpair_head _ (List.getElem_mem hk)
      by_contra hlt
      have h1 : o ≤ rest[k].1 ∧ rest[k].1 < o + w.length := ⟨hge_o, by omega⟩
      have hy_pos : 0 < rest[k].2.length :=
        (hocc _ (List.mem_cons_of_mem _ (List.getElem_mem hk))).1
      have h2 : rest[k].1 ≤ rest[k].1 ∧ rest[k].1 < rest[k].1 + rest[k].2.length :=
        ⟨le_refl _, by omega⟩
      have hne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (rest.length + 1)) ≠
          ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
        intro h; exact Nat.zero_ne_add_one k (Fin.mk.inj h)
      exact hdisj ⟨0, Nat.zero_lt_succ _⟩ ⟨k + 1, Nat.succ_lt_succ hk⟩ hne rest[k].1
        ⟨h1.1, h1.2, h2.1, h2.2⟩
    have hrest_cov : ∀ i, o + w.length ≤ i ∧ i < S.length ↔
        ∃ p ∈ rest, p.1 ≤ i ∧ i < p.1 + p.2.length := by
      intro i
      constructor
      · rintro ⟨h1, h2⟩
        obtain ⟨p, hp, hp1, hp2⟩ := (hcov i).mp ⟨by omega, h2⟩
        rcases List.mem_cons.mp hp with rfl | hp_rest
        · dsimp only at hp1 hp2; omega
        · exact ⟨p, hp_rest, hp1, hp2⟩
      · rintro ⟨p, hp, hp1, hp2⟩
        have hge := hrest_ge p hp
        have hlt := ((hcov i).mpr ⟨p, List.mem_cons_of_mem _ hp, hp1, hp2⟩).2
        exact ⟨by omega, hlt⟩
    have hrest_disj : ∀ (idx₁ idx₂ : Fin rest.length), idx₁ ≠ idx₂ →
        ∀ i, ¬ (rest[idx₁].1 ≤ i ∧ i < rest[idx₁].1 + rest[idx₁].2.length ∧
                rest[idx₂].1 ≤ i ∧ i < rest[idx₂].1 + rest[idx₂].2.length) := by
      intro idx₁ idx₂ hne i
      have hne' : (⟨idx₁.1 + 1, Nat.succ_lt_succ idx₁.2⟩ : Fin (rest.length + 1)) ≠
          ⟨idx₂.1 + 1, Nat.succ_lt_succ idx₂.2⟩ := by
        intro h; exact hne (Fin.ext (Nat.succ.inj (Fin.mk.inj h)))
      exact hdisj _ _ hne' i
    have hih := ih (o + w.length) hx_occ.2.1 hpair_tail
      (fun y hy => hocc y (List.mem_cons_of_mem _ hy)) hrest_cov hrest_disj
    simp only [List.map_cons, List.flatten_cons, hih]
    calc
      w ++ S.drop (o + w.length) = (S.drop o).take w.length ++ (S.drop o).drop w.length := by
        rw [hx_occ.2.2, List.drop_drop]
      _ = S.drop o := List.take_append_drop _ _

/-- Sorted list of incoming edges of `v` in `CDAWG(T)`, ordered by nondecreasing `edgeOffset`. -/
noncomputable def sortedInEdges [DecidableEq α] (T v : List α) : List (List α × α) :=
  (inEdges T v).toList.mergeSort fun e₁ e₂ => decide (edgeOffset T v e₁ ≤ edgeOffset T v e₂)

private theorem sortedInEdges_spec [DecidableEq α] {T v : List α}
    (hv : Maximal T v) (hvne : v ≠ []) :
    (sortedInEdges T v).length = inDeg T v ∧
      (∀ e, e ∈ sortedInEdges T v ↔ e ∈ inEdges T v) ∧
      ((sortedInEdges T v).map (edgeChunk T)).flatten = nodeVal T v := by
  have hperm : (sortedInEdges T v).Perm (inEdges T v).toList :=
    List.mergeSort_perm _ _
  have hmem : ∀ e, e ∈ sortedInEdges T v ↔ e ∈ inEdges T v := fun e => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hnodup : (sortedInEdges T v).Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : (sortedInEdges T v).length = inDeg T v := by
    rw [hperm.length_eq, Finset.length_toList, inDeg_eq_card]
  have hsorted : (sortedInEdges T v).Pairwise
      (fun e₁ e₂ => edgeOffset T v e₁ ≤ edgeOffset T v e₂) := by
    have hp := List.pairwise_mergeSort
      (le := fun e₁ e₂ => decide (edgeOffset T v e₁ ≤ edgeOffset T v e₂))
      (fun a b c h1 h2 => decide_eq_true (le_trans (of_decide_eq_true h1) (of_decide_eq_true h2)))
      (fun a b => by
        rcases le_total (edgeOffset T v a) (edgeOffset T v b) with h | h
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (decide_eq_true h))
        · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (decide_eq_true h)))
      (inEdges T v).toList
    exact hp.imp fun h => of_decide_eq_true h
  refine ⟨hlen, hmem, ?_⟩
  let L : List (ℕ × List α) :=
    (sortedInEdges T v).map fun e => (edgeOffset T v e, edgeChunk T e)
  have hmap_eq : L.map Prod.snd = (sortedInEdges T v).map (edgeChunk T) := by
    simp [L, List.map_map, Function.comp_def]
  rw [← hmap_eq]
  have ⟨hfwd, huniq⟩ := exists_unique_inEdge_covering hv hvne
  have hflat := flatten_of_sorted_interval_partition (S := nodeVal T v) L 0 (Nat.zero_le _)
    (by
      rw [List.pairwise_map]
      exact hsorted)
    (by
      intro x hx
      simp only [L, List.mem_map] at hx
      rcases hx with ⟨e, he, rfl⟩
      have he' := (hmem e).mp he
      rw [edgeChunk_length]
      exact ⟨edgeSpan_pos T e, (hfwd e he').1, (hfwd e he').2⟩)
    (by
      intro i
      simp only [Nat.zero_le, true_and]
      constructor
      · intro hi
        obtain ⟨⟨e, t⟩, ⟨he, ht, hit⟩, _⟩ := huniq i hi
        dsimp only at he ht hit
        refine ⟨(edgeOffset T v e, edgeChunk T e),
          List.mem_map.mpr ⟨e, (hmem e).mpr he, rfl⟩, ?_, ?_⟩
        · omega
        · rw [edgeChunk_length]; omega
      · rintro ⟨x, hx, h1, h2⟩
        simp only [L, List.mem_map] at hx
        rcases hx with ⟨e, he, rfl⟩
        have he' := (hmem e).mp he
        rw [edgeChunk_length] at h2
        have hle := (hfwd e he').1
        omega)
    (by
      intro idx₁ idx₂ hne i ⟨h1a, h1b, h2a, h2b⟩
      have hlenL : L.length = (sortedInEdges T v).length := List.length_map _
      have hi1 : idx₁.1 < (sortedInEdges T v).length := hlenL ▸ idx₁.2
      have hi2 : idx₂.1 < (sortedInEdges T v).length := hlenL ▸ idx₂.2
      let e₁ := (sortedInEdges T v)[idx₁.1]'hi1
      let e₂ := (sortedInEdges T v)[idx₂.1]'hi2
      have he1_mem : e₁ ∈ inEdges T v := (hmem e₁).mp (List.getElem_mem hi1)
      have he2_mem : e₂ ∈ inEdges T v := (hmem e₂).mp (List.getElem_mem hi2)
      have hL1 : L[idx₁] = (edgeOffset T v e₁, edgeChunk T e₁) := by simp [L, e₁]
      have hL2 : L[idx₂] = (edgeOffset T v e₂, edgeChunk T e₂) := by simp [L, e₂]
      rw [hL1] at h1a h1b
      rw [hL2] at h2a h2b
      dsimp only at h1a h1b h2a h2b
      rw [edgeChunk_length] at h1b h2b
      have hi_lt : i < (nodeVal T v).length := by have := (hfwd e₁ he1_mem).1; omega
      obtain ⟨p, _, hp_uniq⟩ := huniq i hi_lt
      have hp1 : (e₁, i - edgeOffset T v e₁) = p :=
        hp_uniq _ ⟨he1_mem, by dsimp only; omega, by dsimp only; omega⟩
      have hp2 : (e₂, i - edgeOffset T v e₂) = p :=
        hp_uniq _ ⟨he2_mem, by dsimp only; omega, by dsimp only; omega⟩
      have he_eq : e₁ = e₂ := (Prod.mk.inj (hp1.trans hp2.symm)).1
      have hidx_eq : idx₁.1 = idx₂.1 := (List.Nodup.getElem_inj_iff hnodup).mp he_eq
      exact hne (Fin.ext hidx_eq))
  simpa using hflat

/-! ## The CDAWG-Grammar `G(T)` as a Mathlib `ContextFreeGrammar` -/

/-- Total size of a context-free grammar: the sum of lengths of the right-hand sides of all
production rules. -/
@[expose] def grammarSize (g : ContextFreeGrammar α) : ℕ :=
  ∑ r ∈ g.rules, r.output.length

/-- Canonical `ℕ × ℕ` nonterminal identifier `(min BegPos(v, T), |v|)` for a substring `v` of `T`,
keeping `cdawgGrammar T : ContextFreeGrammar α` universe-polymorphic in `α : Type u`. -/
def nodeCode [DecidableEq α] (T v : List α) : ℕ × ℕ :=
  (if h : (begPos T v).Nonempty then (begPos T v).min' h else 0, v.length)

theorem nodeCode_injOn_substrings [DecidableEq α] (T : List α) :
    Set.InjOn (nodeCode T) (substrings T) := by
  intro v₁ hv₁ v₂ hv₂ heq
  have h1 : v₁ <:+: T := mem_substrings.mp hv₁
  have h2 : v₂ <:+: T := mem_substrings.mp hv₂
  have hne1 : (begPos T v₁).Nonempty := begPos_nonempty_iff.mpr h1
  have hne2 : (begPos T v₂).Nonempty := begPos_nonempty_iff.mpr h2
  have hfst : (begPos T v₁).min' hne1 = (begPos T v₂).min' hne2 := by
    have := (Prod.mk.inj heq).1
    simpa [nodeCode, hne1, hne2] using this
  have hsnd : v₁.length = v₂.length := (Prod.mk.inj heq).2
  have ho1 := mem_begPos.mp (Finset.min'_mem (begPos T v₁) hne1)
  have ho2 := mem_begPos.mp (Finset.min'_mem (begPos T v₂) hne2)
  rw [← ho1.2, ← ho2.2, hfst, hsnd]

/-- Resolve an incoming edge `(u, a)` of `CDAWG(T)` into a symbol of `cdawgGrammar T`, collapsing
chains of in-degree-1 nonterminals (redundant rules `F_i → F_j`). -/
noncomputable def resolveEdge [DecidableEq α] (T u : List α) (a : α) : Symbol α (ℕ × ℕ) :=
  if u = [] then
    Symbol.terminal a
  else if (inEdges T u).card = 1 then
    match (inEdges T u).toList with
    | [] => Symbol.terminal a
    | e :: _ =>
      if e.1.length < u.length then
        resolveEdge T e.1 e.2
      else
        Symbol.nonterminal (nodeCode T u)
  else
    Symbol.nonterminal (nodeCode T u)
termination_by u.length

/-- Right-hand side of the production rule for a kept nonterminal `v ∈ M(T)` (`inDeg T v ≥ 2`). -/
noncomputable def nodeRhs [DecidableEq α] (T v : List α) : List (Symbol α (ℕ × ℕ)) :=
  (sortedInEdges T v).map fun e => resolveEdge T e.1 e.2

/-- The Belazzougui–Cunial **CDAWG-grammar** `G(T)` of `T`, realized as a Mathlib
`ContextFreeGrammar α` whose nonterminals are `nodeCode T v` for nodes `v ∈ M(T)` with
`inDeg T v ≥ 2`, initial nonterminal `nodeCode T T`, and one rule per kept node. -/
noncomputable def cdawgGrammar [DecidableEq α] (T : List α) : ContextFreeGrammar α where
  NT := ℕ × ℕ
  initial := nodeCode T T
  rules := ((maximalSet T).filter fun v => 2 ≤ inDeg T v).image fun v =>
    ⟨nodeCode T v, nodeRhs T v⟩

/-- **Fact 2** (`fact:Gsize`): For a string `T` terminated by a unique end-marker `$`, the size of
the CDAWG-grammar equals `e(T) - v^(1)(T)`. -/
theorem fact_Gsize [DecidableEq α] {T : List α} {d : α} (hT : HasUniqueEndMarker T d) :
    grammarSize (cdawgGrammar T) = cdawgSize T - inDegOneCount T := by
  let kept := (maximalSet T).filter fun v => 2 ≤ inDeg T v
  have hcode_inj : Set.InjOn (fun v => (⟨nodeCode T v, nodeRhs T v⟩ : ContextFreeRule α (ℕ × ℕ)))
      kept := by
    intro v₁ hv₁ v₂ hv₂ heq
    have h1 : v₁ ∈ substrings T :=
      mem_substrings.mpr (mem_maximalSet.mp (Finset.mem_filter.mp hv₁).1).1.1
    have h2 : v₂ ∈ substrings T :=
      mem_substrings.mpr (mem_maximalSet.mp (Finset.mem_filter.mp hv₂).1).1.1
    exact nodeCode_injOn_substrings T h1 h2 (congrArg ContextFreeRule.input heq)
  have hgsize : grammarSize (cdawgGrammar T) = ∑ v ∈ kept, inDeg T v := by
    rw [grammarSize, cdawgGrammar, Finset.sum_image hcode_inj]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hv_m : Maximal T v := mem_maximalSet.mp (Finset.mem_filter.mp hv).1
    have hv_deg : 2 ≤ inDeg T v := (Finset.mem_filter.mp hv).2
    have hv_ne : v ≠ [] := by
      intro h0
      rw [h0, inDeg_nil_eq_zero] at hv_deg
      omega
    rw [nodeRhs, List.length_map, (sortedInEdges_spec hv_m hv_ne).1]
  have hsum_all : cdawgSize T =
      (∑ v ∈ kept, inDeg T v) + (∑ v ∈ inDegOneSet T, inDeg T v) := by
    rw [cdawgSize_eq_sum_inDeg]
    have hpart := (Finset.sum_filter_add_sum_filter_not (maximalSet T)
      (fun v => 2 ≤ inDeg T v) (inDeg T)).symm
    rw [hpart]
    congr 1
    have hrest : (maximalSet T).filter (fun v => ¬ 2 ≤ inDeg T v) =
        insert [] (inDegOneSet T) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_insert, inDegOneSet_eq_filter]
      constructor
      · rintro ⟨hv, hlt⟩
        by_cases hv0 : v = []
        · exact Or.inl hv0
        · right
          have hv_m := mem_maximalSet.mp hv
          have hpos : 0 < inDeg T v := by
            have h0lt : 0 < (nodeVal T v).length := List.length_pos_of_ne_nil (nodeVal_ne_nil hv0)
            obtain ⟨⟨e, _⟩, ⟨he, _, _⟩, _⟩ := (exists_unique_inEdge_covering hv_m hv0).2 0 h0lt
            exact Finset.card_pos.mpr ⟨e, he⟩
          exact ⟨hv, by omega⟩
      · rintro (rfl | ⟨hv, h1⟩)
        · exact ⟨mem_maximalSet.mpr (maximal_nil T), by rw [inDeg_nil_eq_zero]; omega⟩
        · exact ⟨hv, by omega⟩
    rw [hrest, Finset.sum_insert]
    · simp [inDeg_nil_eq_zero]
    · simp [inDegOneSet_eq_filter, inDeg_nil_eq_zero]
  have hone : ∑ v ∈ inDegOneSet T, inDeg T v = inDegOneCount T := by
    calc
      ∑ v ∈ inDegOneSet T, inDeg T v = ∑ _v ∈ inDegOneSet T, 1 :=
        Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
      _ = inDegOneCount T := by simp [inDegOneCount_eq_card]
  have _ := hT
  omega

/-- Semantic evaluation of a grammar symbol to its unique terminal string. -/
private def evalSym [DecidableEq α] (T : List α) (s : Symbol α (ℕ × ℕ)) : List α :=
  match s with
  | Symbol.terminal a => [a]
  | Symbol.nonterminal c => nodeVal T ((T.drop c.1).take c.2)

private theorem nodeCode_decode [DecidableEq α] {T v : List α} (hv : v <:+: T) :
    (T.drop (nodeCode T v).1).take (nodeCode T v).2 = v := by
  have hne : (begPos T v).Nonempty := begPos_nonempty_iff.mpr hv
  have ho := mem_begPos.mp (Finset.min'_mem (begPos T v) hne)
  simpa [nodeCode, hne] using ho.2

private theorem evalSym_resolveEdge [DecidableEq α] {T : List α} :
    ∀ (n : ℕ) (u : List α) (a : α),
      u.length ≤ n → (u = [] ∨ u ∈ maximalRepeatSet T) →
      evalSym T (resolveEdge T u a) = edgeChunk T (u, a) := by
  intro n
  induction n with
  | zero =>
    intro u a hlen _
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hu0
    rw [resolveEdge]
    simp [evalSym, edgeChunk_nil]
  | succ n ih =>
    intro u a hlen hu
    rw [resolveEdge]
    by_cases hu0 : u = []
    · subst hu0
      simp [evalSym, edgeChunk_nil]
    · have hu_mr : u ∈ maximalRepeatSet T := hu.resolve_left hu0
      have hu_m : Maximal T u := (mem_maximalRepeatSet.mp hu_mr).1
      simp only [hu0, ↓reduceIte]
      by_cases h1 : (inEdges T u).card = 1
      · simp only [h1, ↓reduceIte]
        have hlen_list : (inEdges T u).toList.length = 1 := by
          rw [Finset.length_toList, h1]
        rcases hlist : (inEdges T u).toList with _ | ⟨e, rest⟩
        · rw [hlist] at hlen_list; simp at hlen_list
        · have he_mem : e ∈ inEdges T u := by
            rw [← Finset.mem_toList, hlist]
            exact List.mem_cons_self
          have he_spec := mem_inEdges.mp he_mem
          have hlt : e.1.length < u.length := by
            have := length_lt_edgeTarget (mem_rightExts.mp he_spec.2.1)
            rwa [he_spec.2.2] at this
          simp only [hlt, ↓reduceIte]
          have hih := ih e.1 e.2 (by omega) (Or.inr he_spec.1)
          rw [hih]
          have hsorted := sortedInEdges_spec hu_m hu0
          have hs_len : (sortedInEdges T u).length = 1 := by rw [hsorted.1, inDeg_eq_card, h1]
          rcases hs_eq : sortedInEdges T u with _ | ⟨e', r'⟩
          · rw [hs_eq] at hs_len; simp at hs_len
          · have hr0 : r' = [] := by
              rw [hs_eq] at hs_len
              exact List.eq_nil_of_length_eq_zero (by simpa using hs_len)
            have he'_mem : e' ∈ inEdges T u := (hsorted.2.1 e').mp (by rw [hs_eq]; simp)
            have he'_eq : e' = e := by
              rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
              exact (Finset.mem_singleton.mp (hx ▸ he'_mem)).trans
                (Finset.mem_singleton.mp (hx ▸ he_mem)).symm
            have hflat := hsorted.2.2
            rw [hs_eq, hr0, he'_eq] at hflat
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil] at hflat
            rw [edgeChunk_of_ne_nil T hu0 a]
            exact hflat
      · simp only [h1, ↓reduceIte, evalSym, edgeChunk_of_ne_nil T hu0 a]
        rw [nodeCode_decode hu_m.1.1]

private theorem derives_resolveEdge [DecidableEq α] {T : List α} :
    ∀ (n : ℕ) (u : List α) (a : α),
      u.length ≤ n → (u = [] ∨ u ∈ maximalRepeatSet T) →
      (cdawgGrammar T).Derives [resolveEdge T u a]
        ((edgeChunk T (u, a)).map Symbol.terminal) := by
  intro n
  induction n with
  | zero =>
    intro u a hlen _
    have hu0 : u = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hu0
    rw [resolveEdge, edgeChunk_nil]
    simp only [↓reduceIte, List.map_cons, List.map_nil]
    exact ContextFreeGrammar.Derives.refl _
  | succ n ih =>
    intro u a hlen hu
    rw [resolveEdge]
    by_cases hu0 : u = []
    · subst hu0
      rw [edgeChunk_nil]
      simp only [↓reduceIte, List.map_cons, List.map_nil]
      exact ContextFreeGrammar.Derives.refl _
    · have hu_mr : u ∈ maximalRepeatSet T := hu.resolve_left hu0
      have hu_m : Maximal T u := (mem_maximalRepeatSet.mp hu_mr).1
      simp only [hu0, ↓reduceIte]
      by_cases h1 : (inEdges T u).card = 1
      · simp only [h1, ↓reduceIte]
        have hlen_list : (inEdges T u).toList.length = 1 := by
          rw [Finset.length_toList, h1]
        rcases hlist : (inEdges T u).toList with _ | ⟨e, rest⟩
        · rw [hlist] at hlen_list; simp at hlen_list
        · have he_mem : e ∈ inEdges T u := by
            rw [← Finset.mem_toList, hlist]; exact List.mem_cons_self
          have he_spec := mem_inEdges.mp he_mem
          have hlt : e.1.length < u.length := by
            have := length_lt_edgeTarget (mem_rightExts.mp he_spec.2.1)
            rwa [he_spec.2.2] at this
          simp only [hlt, ↓reduceIte]
          have hsorted := sortedInEdges_spec hu_m hu0
          have hs_len : (sortedInEdges T u).length = 1 := by rw [hsorted.1, inDeg_eq_card, h1]
          rcases hs_eq : sortedInEdges T u with _ | ⟨e', r'⟩
          · rw [hs_eq] at hs_len; simp at hs_len
          · have hr0 : r' = [] := by
              rw [hs_eq] at hs_len
              exact List.eq_nil_of_length_eq_zero (by simpa using hs_len)
            have he'_mem : e' ∈ inEdges T u := (hsorted.2.1 e').mp (by rw [hs_eq]; simp)
            have he'_eq : e' = e := by
              rcases Finset.card_eq_one.mp h1 with ⟨x, hx⟩
              exact (Finset.mem_singleton.mp (hx ▸ he'_mem)).trans
                (Finset.mem_singleton.mp (hx ▸ he_mem)).symm
            have hflat := hsorted.2.2
            rw [hs_eq, hr0, he'_eq] at hflat
            simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil,
              List.append_nil] at hflat
            rw [edgeChunk_of_ne_nil T hu0 a, ← hflat]
            exact ih e.1 e.2 (by omega) (Or.inr he_spec.1)
      · simp only [h1, ↓reduceIte, edgeChunk_of_ne_nil T hu0 a]
        have hpos : 0 < inDeg T u := by
          have h0lt : 0 < (nodeVal T u).length := List.length_pos_of_ne_nil (nodeVal_ne_nil hu0)
          obtain ⟨⟨e, _⟩, ⟨he, _, _⟩, _⟩ := (exists_unique_inEdge_covering hu_m hu0).2 0 h0lt
          exact Finset.card_pos.mpr ⟨e, he⟩
        have hge2 : 2 ≤ inDeg T u := by rw [inDeg_eq_card] at hpos ⊢; omega
        have hrule : (⟨nodeCode T u, nodeRhs T u⟩ : ContextFreeRule α (ℕ × ℕ)) ∈
            (cdawgGrammar T).rules := by
          dsimp only [cdawgGrammar]
          exact Finset.mem_image.mpr
            ⟨u, Finset.mem_filter.mpr ⟨mem_maximalSet.mpr hu_m, hge2⟩, rfl⟩
        have hstep : (cdawgGrammar T).Produces
            [Symbol.nonterminal (nodeCode T u)] (nodeRhs T u) :=
          ⟨⟨nodeCode T u, nodeRhs T u⟩, hrule, ContextFreeRule.Rewrites.input_output⟩
        have hsorted := sortedInEdges_spec hu_m hu0
        have hder_list : ∀ es : List (List α × α),
            (∀ e ∈ es, e ∈ inEdges T u) →
            (cdawgGrammar T).Derives (es.map fun e => resolveEdge T e.1 e.2)
              ((es.map (edgeChunk T)).flatten.map Symbol.terminal) := by
          intro es hes
          induction es with
          | nil => exact ContextFreeGrammar.Derives.refl _
          | cons e rest ih_es =>
            have he_in := mem_inEdges.mp (hes e List.mem_cons_self)
            have hlt : e.1.length < u.length := by
              have := length_lt_edgeTarget (mem_rightExts.mp he_in.2.1)
              rwa [he_in.2.2] at this
            have h1_der := ih e.1 e.2 (by omega) (Or.inr he_in.1)
            have h2_der := ih_es fun e' he' => hes e' (List.mem_cons_of_mem _ he')
            simp only [List.map_cons, List.flatten_cons, List.map_append]
            exact (h1_der.append_right _).trans (h2_der.append_left _)
        have hder := hder_list (sortedInEdges T u) fun e he => (hsorted.2.1 e).mp he
        rw [hsorted.2.2] at hder
        exact hstep.trans_derives hder

private theorem evalSym_map_terminal [DecidableEq α] (T w : List α) :
    ((w.map (Symbol.terminal : α → Symbol α (ℕ × ℕ))).map (evalSym T)).flatten = w := by
  induction w with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.flatten_cons, evalSym, List.singleton_append, ih]

/-- The CDAWG-grammar `cdawgGrammar T` is a grammar compression for `T`: its generated language
is the singleton `{T}`. -/
theorem cdawgGrammar_language [DecidableEq α] {T : List α} {d : α}
    (hT : HasUniqueEndMarker T d) :
    (cdawgGrammar T).language = {T} := by
  ext w
  rw [ContextFreeGrammar.mem_language_iff]
  change _ ↔ w = T
  constructor
  · intro hder
    have hinv : ∀ s₁ s₂ : List (Symbol α (ℕ × ℕ)), (cdawgGrammar T).Produces s₁ s₂ →
        (s₁.map (evalSym T)).flatten = (s₂.map (evalSym T)).flatten := by
      rintro s₁ s₂ ⟨r, hr_mem, hrew⟩
      let r' : ContextFreeRule α (ℕ × ℕ) := r
      have hr_mem' : r' ∈ ((maximalSet T).filter fun v => 2 ≤ inDeg T v).image
        (fun v => (⟨nodeCode T v, nodeRhs T v⟩ : ContextFreeRule α (ℕ × ℕ))) := hr_mem
      rcases Finset.mem_image.mp hr_mem' with ⟨v, hv_mem, hr_eq⟩
      have hv_m : Maximal T v := mem_maximalSet.mp (Finset.mem_filter.mp hv_mem).1
      have hv_deg : 2 ≤ inDeg T v := (Finset.mem_filter.mp hv_mem).2
      have hv_ne : v ≠ [] := by
        intro h0; rw [h0, inDeg_nil_eq_zero] at hv_deg; omega
      have hsorted := sortedInEdges_spec hv_m hv_ne
      have hrhs_eval : ((nodeRhs T v).map (evalSym T)).flatten = nodeVal T v := by
        rw [nodeRhs, List.map_map]
        have hmap : (sortedInEdges T v).map (evalSym T ∘ fun e => resolveEdge T e.1 e.2) =
            (sortedInEdges T v).map (edgeChunk T) := by
          refine List.map_congr_left fun e he => ?_
          have he_in := mem_inEdges.mp ((hsorted.2.1 e).mp he)
          exact evalSym_resolveEdge e.1.length e.1 e.2 le_rfl (Or.inr he_in.1)
        rw [hmap, hsorted.2.2]
      have hrew' : (⟨nodeCode T v, nodeRhs T v⟩ : ContextFreeRule α (ℕ × ℕ)).Rewrites s₁ s₂ := by
        rw [hr_eq]
        exact hrew
      rcases hrew'.exists_parts with ⟨p, q, rfl, rfl⟩
      simp only [List.map_append, List.map_cons, List.map_nil, List.flatten_append,
        List.flatten_cons, List.flatten_nil, List.append_nil, evalSym, nodeCode_decode hv_m.1.1,
        hrhs_eval]
    have hinv_der : ∀ s₁ s₂ : List (Symbol α (ℕ × ℕ)), (cdawgGrammar T).Derives s₁ s₂ →
        (s₁.map (evalSym T)).flatten = (s₂.map (evalSym T)).flatten := by
      intro s₁ s₂ h
      induction h with
      | refl => rfl
      | tail _ hstep ih => exact ih.trans (hinv _ _ hstep)
    have heq := hinv_der _ _ hder
    have hleft : ([Symbol.nonterminal (nodeCode T T)].map (evalSym T)).flatten = T := by
      simp [evalSym, nodeCode_decode (List.infix_refl T), nodeVal_self hT]
    have hright := evalSym_map_terminal T w
    exact (hright.symm.trans (heq.symm.trans hleft))
  · intro hw
    rw [hw]
    have hge2 : 2 ≤ inDeg T T := two_le_inDeg_self hT
    have hrule : (⟨nodeCode T T, nodeRhs T T⟩ : ContextFreeRule α (ℕ × ℕ)) ∈
        (cdawgGrammar T).rules := by
      dsimp only [cdawgGrammar]
      exact Finset.mem_image.mpr
        ⟨T, Finset.mem_filter.mpr ⟨mem_maximalSet.mpr (maximal_self T), hge2⟩, rfl⟩
    have hstep : (cdawgGrammar T).Produces
        [Symbol.nonterminal (cdawgGrammar T).initial] (nodeRhs T T) :=
      ⟨⟨nodeCode T T, nodeRhs T T⟩, hrule, ContextFreeRule.Rewrites.input_output⟩
    have hsorted := sortedInEdges_spec (maximal_self T) hT.ne_nil
    have hder_list : ∀ es : List (List α × α),
        (∀ e ∈ es, e ∈ inEdges T T) →
        (cdawgGrammar T).Derives (es.map fun e => resolveEdge T e.1 e.2)
          ((es.map (edgeChunk T)).flatten.map Symbol.terminal) := by
      intro es hes
      induction es with
      | nil => exact ContextFreeGrammar.Derives.refl _
      | cons e rest ih_es =>
        have he_in := mem_inEdges.mp (hes e List.mem_cons_self)
        have h1_der := derives_resolveEdge e.1.length e.1 e.2 le_rfl (Or.inr he_in.1)
        have h2_der := ih_es fun e' he' => hes e' (List.mem_cons_of_mem _ he')
        simp only [List.map_cons, List.flatten_cons, List.map_append]
        exact (h1_der.append_right _).trans (h2_der.append_left _)
    have hder := hder_list (sortedInEdges T T) fun e he => (hsorted.2.1 e).mp he
    rw [hsorted.2.2, nodeVal_self hT] at hder
    exact hstep.trans_derives hder

private theorem inDegOneCount_le_cdawgSize [DecidableEq α] (T : List α) :
    inDegOneCount T ≤ cdawgSize T := by
  rw [cdawgSize_eq_sum_inDeg]
  calc
    inDegOneCount T = ∑ v ∈ inDegOneSet T, inDeg T v := by
      rw [inDegOneCount_eq_card]
      symm
      calc
        ∑ v ∈ inDegOneSet T, inDeg T v = ∑ _v ∈ inDegOneSet T, 1 :=
          Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
        _ = (inDegOneSet T).card := by simp
    _ ≤ ∑ v ∈ maximalSet T, inDeg T v :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _

/-- **Equation (1)** (`eqn:grammar_size`): integer size-difference decomposition of the
CDAWG-grammar into the CDAWG edge difference and the in-degree-1 node-count difference. -/
theorem grammarSize_sub_eq [DecidableEq α] {T T' : List α} {d : α}
    (hT : HasUniqueEndMarker T d) (hT' : HasUniqueEndMarker T' d) :
    (grammarSize (cdawgGrammar T') : ℤ) - (grammarSize (cdawgGrammar T) : ℤ) =
      ((cdawgSize T' : ℤ) - (cdawgSize T : ℤ)) +
        ((inDegOneCount T : ℤ) - (inDegOneCount T' : ℤ)) := by
  have h1 := fact_Gsize hT
  have h2 := fact_Gsize hT'
  have hle1 := inDegOneCount_le_cdawgSize T
  have hle2 := inDegOneCount_le_cdawgSize T'
  omega

/-! ## Example 1 (`ex:size_diff`) -/

private theorem maximalRepeatSet_eq_of_fin_check [DecidableEq α] (T : List α)
    (S : Finset (List α))
    (hS_sub : ∀ x ∈ S, MaximalRepeat T x)
    (hfin : ∀ (j : Fin (T.length + 1)) (l : Fin (T.length + 1)),
      MaximalRepeat T ((T.drop j.1).take l.1) → (T.drop j.1).take l.1 ∈ S) :
    maximalRepeatSet T = S := by
  ext x
  rw [mem_maximalRepeatSet]
  constructor
  · intro hx
    rcases infix_iff_exists_occursAt.mp hx.1.1.1 with ⟨j, hle, htake⟩
    have hj : j < T.length + 1 := by omega
    have hl : x.length < T.length + 1 := by omega
    have := hfin ⟨j, hj⟩ ⟨x.length, hl⟩ (htake.symm ▸ hx)
    rwa [htake] at this
  · exact hS_sub x

private theorem maximalSet_eq_insert_maximalRepeatSet [DecidableEq α] (T : List α) :
    maximalSet T = insert T (maximalRepeatSet T) := by
  ext x
  simp only [mem_maximalSet, Finset.mem_insert, mem_maximalRepeatSet, maximalRepeat_iff]
  constructor
  · intro hx
    by_cases h : x = T
    · exact Or.inl h
    · exact Or.inr ⟨hx, h⟩
  · rintro (rfl | ⟨hx, _⟩)
    · exact maximal_self _
    · exact hx

/-- **Example 1** (`ex:size_diff`): For `T = abcabab$` and `T' = babcabab$` (encoded over `Fin 4`
with `a = 0, b = 1, c = 2, $ = 3`), `e(T) = 7`, `e(T') = 12`, `g(T) = 7`, `g(T') = 9`, so
`e(T') - e(T) = 5` whereas `g(T') - g(T) = 2`. -/
theorem example_size_diff :
    let T : List (Fin 4) := [0, 1, 2, 0, 1, 0, 1, 3]
    let T' : List (Fin 4) := [1, 0, 1, 2, 0, 1, 0, 1, 3]
    HasUniqueEndMarker T 3 ∧ HasUniqueEndMarker T' 3 ∧
      cdawgSize T = 7 ∧ cdawgSize T' = 12 ∧
      inDegOneCount T = 0 ∧ inDegOneCount T' = 3 ∧
      grammarSize (cdawgGrammar T) = 7 ∧ grammarSize (cdawgGrammar T') = 9 ∧
      cdawgSize T' - cdawgSize T = 5 ∧
      grammarSize (cdawgGrammar T') - grammarSize (cdawgGrammar T) = 2 := by
  intro T T'
  have hT : HasUniqueEndMarker T 3 := ⟨[0, 1, 2, 0, 1, 0, 1], by decide, by decide, rfl⟩
  have hT' : HasUniqueEndMarker T' 3 := ⟨[1, 0, 1, 2, 0, 1, 0, 1], by decide, by decide, rfl⟩
  have hMR : maximalRepeatSet T = {[], [0, 1]} := by
    apply maximalRepeatSet_eq_of_fin_check
    · decide
    · decide
  have hMR' : maximalRepeatSet T' = {[], [1], [0, 1], [1, 0, 1]} := by
    apply maximalRepeatSet_eq_of_fin_check
    · decide
    · decide
  have heT : cdawgSize T = 7 := by
    rw [cdawgSize_eq_sum_outDeg, hMR]
    decide
  have heT' : cdawgSize T' = 12 := by
    rw [cdawgSize_eq_sum_outDeg, hMR']
    decide
  have hE : cdawgEdges T =
      {([], 0), ([], 1), ([], 2), ([], 3), ([0, 1], 0), ([0, 1], 2), ([0, 1], 3)} := by
    rw [cdawgEdges_eq_filter, hMR]
    decide
  have hE' : cdawgEdges T' =
      {([], 0), ([], 1), ([], 2), ([], 3),
       ([1], 0), ([1], 2), ([1], 3),
       ([0, 1], 0), ([0, 1], 2), ([0, 1], 3),
       ([1, 0, 1], 2), ([1, 0, 1], 3)} := by
    rw [cdawgEdges_eq_filter, hMR']
    decide
  have hvT : inDegOneCount T = 0 := by
    rw [inDegOneCount_eq_card, inDegOneSet_eq_filter, maximalSet_eq_insert_maximalRepeatSet, hMR]
    simp only [inDeg_eq_card, inEdges_eq_filter, hE]
    decide
  have hvT' : inDegOneCount T' = 3 := by
    rw [inDegOneCount_eq_card, inDegOneSet_eq_filter, maximalSet_eq_insert_maximalRepeatSet, hMR']
    simp only [inDeg_eq_card, inEdges_eq_filter, hE']
    decide
  have hgT : grammarSize (cdawgGrammar T) = 7 := by rw [fact_Gsize hT, heT, hvT]
  have hgT' : grammarSize (cdawgGrammar T') = 9 := by rw [fact_Gsize hT', heT', hvT']
  exact ⟨hT, hT', heT, heT', hvT, hvT', hgT, hgT', by omega, by omega⟩

end

end Papers.arxiv_2503_02415
