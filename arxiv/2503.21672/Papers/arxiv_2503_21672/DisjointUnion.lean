module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Galliot, Valentin Gledel, Aline
   Parreau, "The Avoider-Enforcer game on hypergraphs of rank 3", arXiv:2503.21672,
   https://arxiv.org/abs/2503.21672. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_21672.GameOutcome

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Last-Move Reductions, 1-Edges, Disjoint Unions, and Isolated Vertices

Last-move sufficient conditions, `1`-edge reductions, multi-move start lemmas, the disjoint-union
outcome theorem, simultaneous two-component enforcement, and isolated-vertex invariance for
`arXiv:2503.21672v1`.

## Main declarations

- `Papers.arxiv_2503_21672.prop_lastmove_avoider`, `prop_lastmove_enforcer`
- `Papers.arxiv_2503_21672.prop_one_edge_not_avoiderWinsLast`,
  `prop_one_edge_enforcerWinsSecondLast`, `prop_one_edge_avoiderWinsSecondLast_iff`
- `Papers.arxiv_2503_21672.lem_many_moves_enforcer_even`, `lem_many_moves_avoider_even`,
  `lem_many_moves_enforcer_odd`, `lem_many_moves_avoider_odd`
- `Papers.arxiv_2503_21672.unionOutcome`, `theo_union`, `theo_union_sum`
- `Papers.arxiv_2503_21672.bothEdgesHypergraph`, `remark_union_enforcer_both_edges`
- `Papers.arxiv_2503_21672.outcome_trivialOn`, `coro_isolated_add`, `coro_isolated_remove`

## Source correspondence

- `main.tex` (`arXiv:2503.21672v1`, lines 260–423): Propositions
  `\ref{prop:lastmove}` and `\ref{prop:1-edge}`, Lemma `\ref{lem:many_moves}`, Theorem
  `\ref{theo:union}`, Remark (lines 412–414), and Corollary `\ref{coro:isolated}`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Hypergraph

namespace Papers.arxiv_2503_21672

variable {V W : Type*}

private lemma mem_del_iff {H : Hypergraph V} {x y : V} :
    x ∈ V(deleteVertex H y) ↔ x ∈ V(H) ∧ x ≠ y := by simp
private lemma mem_con_iff {H : Hypergraph V} {x y : V} :
    x ∈ V(contractVertex H y) ↔ x ∈ V(H) ∧ x ≠ y := by simp
private lemma mem_conSet_iff {H : Hypergraph V} {X : Set V} {x : V} :
    x ∈ V(contractSet H X) ↔ x ∈ V(H) ∧ x ∉ X := by simp
private lemma mem_union_v {H₁ H₂ : Hypergraph V} {x : V} :
    x ∈ V(hypergraphUnion H₁ H₂) ↔ x ∈ V(H₁) ∨ x ∈ V(H₂) := by simp
private lemma mem_union_l {H₁ : Hypergraph V} (H₂ : Hypergraph V) {x : V} (hx : x ∈ V(H₁)) :
    x ∈ V(hypergraphUnion H₁ H₂) := by simp [hx]
private lemma mem_union_r (H₁ : Hypergraph V) {H₂ : Hypergraph V} {x : V} (hx : x ∈ V(H₂)) :
    x ∈ V(hypergraphUnion H₁ H₂) := by simp [hx]
private lemma mem_union_e {H₁ H₂ : Hypergraph V} {e : Set V} :
    e ∈ E(hypergraphUnion H₁ H₂) ↔ e ∈ E(H₁) ∨ e ∈ E(H₂) := by simp
private lemma enf_false_step {H : Hypergraph V} (hf : EnforcerWins false H) {x : V}
    (hx : x ∈ V(H)) : EnforcerWins true (contractVertex H x) :=
  ((enforcerWins_false_iff H).mp hf).elim (fun ⟨h0, _⟩ ↦ (Set.notMem_empty x (h0 ▸ hx)).elim)
    fun ⟨_, hnext⟩ ↦ hnext x hx
private lemma avo_false_step {H : Hypergraph V} (hf : AvoiderWins false H) {y : V}
    (hy : y ∈ V(H)) : AvoiderWins true (deleteVertex H y) :=
  ((avoiderWins_false_iff H).mp hf).elim (fun ⟨h0, _⟩ ↦ (Set.notMem_empty y (h0 ▸ hy)).elim)
    fun ⟨_, hnext⟩ ↦ hnext y hy
private lemma no_odd {H : Hypergraph V} (he : IsEven H) : ¬ IsOdd H :=
  fun h ↦ not_isEven_and_isOdd ⟨he, h⟩
private lemma no_even {H : Hypergraph V} (ho : IsOdd H) : ¬ IsEven H :=
  fun h ↦ not_isEven_and_isOdd ⟨h, ho⟩
private lemma el_even_iff {H : Hypergraph V} (h : IsEven H) :
    EnforcerWinsLast H ↔ EnforcerWins false H := by simp [enforcerWinsLast_def, h, no_odd h]
private lemma el_odd_iff {H : Hypergraph V} (h : IsOdd H) :
    EnforcerWinsLast H ↔ EnforcerWins true H := by simp [enforcerWinsLast_def, h, no_even h]
private lemma es_even_iff {H : Hypergraph V} (h : IsEven H) :
    EnforcerWinsSecondLast H ↔ EnforcerWins true H := by
  simp [enforcerWinsSecondLast_def, h, no_odd h]
private lemma es_odd_iff {H : Hypergraph V} (h : IsOdd H) :
    EnforcerWinsSecondLast H ↔ EnforcerWins false H := by
  simp [enforcerWinsSecondLast_def, h, no_even h]
private lemma al_even_iff {H : Hypergraph V} (h : IsEven H) :
    AvoiderWinsLast H ↔ AvoiderWins false H := by simp [avoiderWinsLast_def, h, no_odd h]
private lemma al_odd_iff {H : Hypergraph V} (h : IsOdd H) :
    AvoiderWinsLast H ↔ AvoiderWins true H := by simp [avoiderWinsLast_def, h, no_even h]
private lemma as_even_iff {H : Hypergraph V} (h : IsEven H) :
    AvoiderWinsSecondLast H ↔ AvoiderWins true H := by
  simp [avoiderWinsSecondLast_def, h, no_odd h]
private lemma as_odd_iff {H : Hypergraph V} (h : IsOdd H) :
    AvoiderWinsSecondLast H ↔ AvoiderWins false H := by
  simp [avoiderWinsSecondLast_def, h, no_even h]
private lemma ord_con_lt {H : Hypergraph V} (h : V(H).Finite) {x : V} (hx : x ∈ V(H)) {n : ℕ}
    (hn : H.order ≤ n) : (contractVertex H x).order < n := by
  have := order_contractVertex_of_mem h hx; omega
private lemma ord_del_lt {H : Hypergraph V} (h : V(H).Finite) {y : V} (hy : y ∈ V(H)) {n : ℕ}
    (hn : H.order ≤ n) : (deleteVertex H y).order < n := by
  have := order_deleteVertex_of_mem h hy; omega
private lemma finite_of_sdiff_singleton {S : Set V} {v : V} (hf : (S \ {v}).Finite) : S.Finite :=
  (hf.insert v).subset (by rw [Set.insert_sdiff_singleton]; exact Set.subset_insert v S)

private theorem enforcerWinsLast_imp_deleteVertex : ∀ n : ℕ, ∀ {H : Hypergraph V},
    H.order ≤ n →
    (IsEven H → EnforcerWins false H → ∀ y ∈ V(H), EnforcerWins false (deleteVertex H y)) ∧
    (IsOdd H → EnforcerWins true H → ∀ y ∈ V(H), EnforcerWins true (deleteVertex H y)) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H hord; refine ⟨fun he hf y hy ↦ ?_, fun ho ht y hy ↦ ?_⟩
    · have hp : 0 < H.order := by rw [Hypergraph.order_def]; exact (ncard_pos he.finite).mpr ⟨y, hy⟩
      have hord_y := order_deleteVertex_of_mem he.finite hy
      rcases he.even with ⟨k, hk⟩
      have hVy : V(deleteVertex H y).Nonempty := (ncard_pos
        (finite_vertexSet_deleteVertex he.finite y)).mp (by rw [← Hypergraph.order_def]; omega)
      refine .avoStep hVy fun x hx ↦ ?_
      obtain ⟨hxV, hxy⟩ := mem_del_iff.mp hx
      have hwin := (ih _ (ord_con_lt he.finite hxV hord) (Nat.le_refl _) |>.2)
        ((isOdd_contractVertex_iff he.finite hxV).mpr he) (enf_false_step hf hxV) y
        (mem_con_iff.mpr ⟨hy, Ne.symm hxy⟩)
      rwa [contractVertex_deleteVertex_comm H hxy] at hwin
    · rcases (enforcerWins_true_iff H).mp ht with ⟨h0, _⟩ | ⟨z, hz, hfz⟩
      · exact (ho.nonempty_vertexSet.ne_empty h0).elim
      · have hKeven := (isEven_deleteVertex_iff ho.finite hz).mpr ho
        by_cases hzy : z = y
        · subst hzy
          exact (es_even_iff hKeven).mp (theo_last_enforcer ((el_even_iff hKeven).mpr hfz))
        · have hwin := (ih _ (ord_del_lt ho.finite hz hord) (Nat.le_refl _) |>.1) hKeven hfz y
            (mem_del_iff.mpr ⟨hy, Ne.symm hzy⟩)
          rw [deleteVertex_comm H z y] at hwin
          exact .enfStep z (mem_del_iff.mpr ⟨hz, hzy⟩) hwin

/-- If there exists a vertex `y ∈ V(H)` such that Avoider wins on $H^{-y}$ as last player, then
Avoider wins on `H` as second-to-last player. -/
theorem prop_lastmove_avoider {H : Hypergraph V}
    (h : ∃ y ∈ V(H), AvoiderWinsLast (deleteVertex H y)) : AvoiderWinsSecondLast H := by
  obtain ⟨y, hy, hAy⟩ := h
  have hV : V(H).Finite := finite_of_sdiff_singleton (by simpa using hAy.finite)
  by_contra hns
  have hEy : EnforcerWinsSecondLast (deleteVertex H y) := by
    rcases (enforcerWinsLast_def H).mp
        ((enforcerWinsLast_iff_not_avoiderWinsSecondLast hV).mpr hns) with ⟨he, hf⟩ | ⟨ho, ht⟩
    · exact (es_odd_iff ((isOdd_deleteVertex_iff hV hy).mpr he)).mpr
        ((enforcerWinsLast_imp_deleteVertex H.order (Nat.le_refl _) |>.1) he hf y hy)
    · exact (es_even_iff ((isEven_deleteVertex_iff hV hy).mpr ho)).mpr
        ((enforcerWinsLast_imp_deleteVertex H.order (Nat.le_refl _) |>.2) ho ht y hy)
  exact (avoiderWinsLast_iff_not_enforcerWinsSecondLast hAy.finite).mp hAy hEy

/-- If there exists a vertex `x ∈ V(H)` such that Enforcer wins on $H^{+x}$ as last player, then
Enforcer wins on `H` as second-to-last player. -/
theorem prop_lastmove_enforcer {H : Hypergraph V}
    (h : ∃ x ∈ V(H), EnforcerWinsLast (contractVertex H x)) : EnforcerWinsSecondLast H := by
  obtain ⟨x, hx, hEx⟩ := h
  have hV : V(H).Finite := finite_of_sdiff_singleton (by simpa using hEx.finite)
  have hAx : AvoiderWinsLast (deleteVertex (hypergraphDual H) x) := by
    rwa [deleteVertex_hypergraphDual, ← outcome_eq_avoider_iff, outcome_dual_eq_avoider_iff,
      outcome_eq_enforcer_iff]
  have hAs := prop_lastmove_avoider ⟨x, by rwa [hypergraphDual_vertexSet], hAx⟩
  have hVd : V(hypergraphDual H).Finite := by simpa [hypergraphDual_vertexSet] using hV
  exact Classical.byContradiction fun hns ↦
    (enforcerWinsLast_iff_not_avoiderWinsSecondLast hVd).mp
      ((obs_dual_avoiderWinsLast_iff H).mp
        ((avoiderWinsLast_iff_not_enforcerWinsSecondLast hV).mpr hns)) hAs

/-- On any finite hypergraph `H` containing a singleton hyperedge `{y}`, Enforcer wins as
second-to-last player. -/
theorem prop_one_edge_enforcerWinsSecondLast {H : Hypergraph V} (hV : V(H).Finite) {y : V}
    (hy : {y} ∈ E(H)) : EnforcerWinsSecondLast H := by
  have hyV := H.mem_vertexSet_of_mem_edgeSet hy (Set.mem_singleton y)
  have hemp : ∅ ∈ E(contractVertex H y) :=
    mem_contractVertex_edgeSet_iff.mpr ⟨{y}, hy, Set.sdiff_self⟩
  have hVy := finite_vertexSet_contractVertex hV y
  exact prop_lastmove_enforcer ⟨y, hyV, outcome_eq_enforcer_iff.mp
    ((outcome_eq_enforcer_iff_first_and_second hVy).mpr
      ⟨enforcerWins_of_empty_mem hVy hemp true, enforcerWins_of_empty_mem hVy hemp false⟩)⟩

/-- On any hypergraph `H` containing a singleton hyperedge `{y}`, Avoider loses as last player. -/
theorem prop_one_edge_not_avoiderWinsLast {H : Hypergraph V} {y : V} (hy : {y} ∈ E(H)) :
    ¬ AvoiderWinsLast H := fun hA ↦
  (avoiderWinsLast_iff_not_enforcerWinsSecondLast hA.finite).mp hA
    (prop_one_edge_enforcerWinsSecondLast hA.finite hy)

private theorem avoiderWinsSecondLast_one_edge_aux : ∀ n : ℕ, ∀ {H : Hypergraph V} {y : V},
    H.order ≤ n → {y} ∈ E(H) →
    (IsEven H → AvoiderWins true H → AvoiderWins true (deleteVertex H y)) ∧
    (IsOdd H → AvoiderWins false H → AvoiderWins false (deleteVertex H y)) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H y hord hy
    have hyV := H.mem_vertexSet_of_mem_edgeSet hy (Set.mem_singleton y)
    refine ⟨fun he ht ↦ ?_, fun ho hf ↦ ?_⟩
    · rcases (avoiderWins_true_iff H).mp ht with ⟨h0, _⟩ | ⟨x, hx, hfx⟩
      · exact (Set.notMem_empty y (h0 ▸ hyV)).elim
      · have hxy : x ≠ y := by
          rintro rfl; have hVx := finite_vertexSet_contractVertex he.finite x
          exact (avoiderWins_iff_not_enforcerWins hVx false).mp hfx (enforcerWins_of_empty_mem hVx
            (mem_contractVertex_edgeSet_iff.mpr ⟨{x}, hy, Set.sdiff_self⟩) true)
        have hyK : {y} ∈ E(contractVertex H x) := mem_contractVertex_edgeSet_iff.mpr ⟨{y}, hy, by
          ext z; simp only [Set.mem_sdiff, Set.mem_singleton_iff, and_iff_left_iff_imp]
          rintro rfl; exact hxy.symm⟩
        have hwin := (ih _ (ord_con_lt he.finite hx hord) (Nat.le_refl _) hyK |>.2)
          ((isOdd_contractVertex_iff he.finite hx).mpr he) hfx
        rw [contractVertex_deleteVertex_comm H hxy] at hwin
        exact .avoStep x (mem_del_iff.mpr ⟨hx, hxy⟩) hwin
    · rcases Set.eq_empty_or_nonempty V(deleteVertex H y) with h0 | hne
      · exact .base false h0 fun hemp ↦ (avoiderWins_iff_not_enforcerWins ho.finite false).mp hf
          (enforcerWins_of_empty_mem ho.finite (mem_deleteVertex_edgeSet_iff.mp hemp).1 true)
      · refine .enfStep hne fun z hz ↦ ?_
        obtain ⟨hzV, hzy⟩ := mem_del_iff.mp hz
        have hyK : {y} ∈ E(deleteVertex H z) :=
          mem_deleteVertex_edgeSet_iff.mpr ⟨hy, fun h ↦ hzy (Set.mem_singleton_iff.mp h)⟩
        have hwin := (ih _ (ord_del_lt ho.finite hzV hord) (Nat.le_refl _) hyK |>.1)
          ((isEven_deleteVertex_iff ho.finite hzV).mpr ho) (avo_false_step hf hzV)
        rwa [deleteVertex_comm H z y] at hwin

/-- If `{y}` is a singleton hyperedge of `H`, then Avoider wins on `H` as second-to-last player
if and only if Avoider wins on $H^{-y}$ as last player. -/
theorem prop_one_edge_avoiderWinsSecondLast_iff {H : Hypergraph V} {y : V} (hy : {y} ∈ E(H)) :
    AvoiderWinsSecondLast H ↔ AvoiderWinsLast (deleteVertex H y) := by
  have hyV := H.mem_vertexSet_of_mem_edgeSet hy (Set.mem_singleton y)
  refine ⟨fun hAs ↦ ?_, fun hA ↦ prop_lastmove_avoider ⟨y, hyV, hA⟩⟩
  rcases (avoiderWinsSecondLast_def H).mp hAs with ⟨he, ht⟩ | ⟨ho, hf⟩
  · exact (al_odd_iff ((isOdd_deleteVertex_iff he.finite hyV).mpr he)).mpr
      ((avoiderWinsSecondLast_one_edge_aux H.order (Nat.le_refl _) hy |>.1) he ht)
  · exact (al_even_iff ((isEven_deleteVertex_iff ho.finite hyV).mpr ho)).mpr
      ((avoiderWinsSecondLast_one_edge_aux H.order (Nat.le_refl _) hy |>.2) ho hf)

private lemma ncard_sdiff_singleton_add_one {X : Set V} (hX : X.Finite) {y : V} (hy : y ∈ X) :
    (X \ {y}).ncard + 1 = X.ncard := by
  have hnc := Set.ncard_insert_of_notMem (fun h : y ∈ X \ {y} ↦ h.2 rfl) hX.sdiff
  rwa [Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hy), eq_comm] at hnc
private lemma empty_mem_contractSet_of_empty_vertexSet {G : Hypergraph V} {X : Set V}
    (hne : E(G).Nonempty) (h0 : V(contractSet G X) = ∅) : ∅ ∈ E(contractSet G X) := by
  obtain ⟨e, he⟩ := hne; rw [contractSet_vertexSet] at h0
  exact mem_contractSet_edgeSet_iff.mpr ⟨e, he, Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
    Set.notMem_empty z (h0 ▸ ⟨G.subset_vertexSet_of_mem_edgeSet he hz.1, hz.2⟩)⟩

private theorem lem_many_moves_enforcer_even_aux : ∀ n : ℕ, ∀ {H : Hypergraph V} {X : Set V},
    V(H).Finite → H.order ≤ n → EnforcerWins true H → X ⊆ V(H) → Even X.ncard →
    EnforcerWins true (contractSet H X) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro H X hV hord hwin hX hev
    rcases (enforcerWins_true_iff H).mp hwin with ⟨hV0, _⟩ | ⟨y, hy, hfy⟩
    · rwa [Set.eq_empty_of_subset hX hV0, contractSet_empty]
    · by_cases hyX : y ∈ X
      · have hXfin : X.Finite := hV.subset hX
        have hc1 := ncard_sdiff_singleton_add_one hXfin hyX
        have hpos : 0 < (X \ {y}).ncard := by rcases hev with ⟨k, hk⟩; omega
        obtain ⟨v, hvX, hvy⟩ := (Set.ncard_pos hXfin.sdiff).mp hpos
        have hv_del : v ∈ V(deleteVertex H y) := mem_del_iff.mpr ⟨hX hvX, hvy⟩
        let K := contractVertex (deleteVertex H y) v
        let X' := (X \ {y}) \ {v}
        have hKV := finite_vertexSet_contractVertex (finite_vertexSet_deleteVertex hV y) v
        have hKlt : K.order < n := ord_con_lt (finite_vertexSet_deleteVertex hV y) hv_del
          (Nat.le_of_lt (ord_del_lt hV hy hord))
        have hX'sub : X' ⊆ V(K) := fun z hz ↦
          mem_con_iff.mpr ⟨mem_del_iff.mpr ⟨hX hz.1.1, hz.1.2⟩, hz.2⟩
        have hc2 := ncard_sdiff_singleton_add_one hXfin.sdiff ⟨hvX, hvy⟩
        have hev' : Even X'.ncard := by
          rcases hev with ⟨k, hk⟩; refine ⟨k - 1, ?_⟩; dsimp only [X']; omega
        refine (ih _ hKlt hKV (Nat.le_refl _) (enf_false_step hfy hv_del) hX'sub hev').mono_edges
          (by ext z; simp [X']; grind) fun f hf ↦ ?_
        obtain ⟨e₁, he₁, rfl⟩ := mem_contractSet_edgeSet_iff.mp hf
        obtain ⟨e₀, he₀, rfl⟩ := mem_contractVertex_edgeSet_iff.mp he₁
        obtain ⟨he₀H, hnye₀⟩ := mem_deleteVertex_edgeSet_iff.mp he₀
        exact mem_contractSet_edgeSet_iff.mpr ⟨e₀, he₀H, by ext z; simp [X']; grind⟩
      · refine .enfStep y (mem_conSet_iff.mpr ⟨hy, hyX⟩) ?_
        rw [contractSet_deleteVertex_comm hyX]
        let G := deleteVertex H y
        have hGV := finite_vertexSet_deleteVertex hV y
        have hXG : X ⊆ V(G) := fun z hz ↦ mem_del_iff.mpr ⟨hX hz, fun hzy ↦ hyX (hzy ▸ hz)⟩
        rcases Set.eq_empty_or_nonempty V(contractSet G X) with h0 | hne
        · exact .base false h0 (empty_mem_contractSet_of_empty_vertexSet hfy.nonempty_edgeSet h0)
        · refine .avoStep hne fun x hx ↦ ?_
          obtain ⟨hxG, hxX⟩ := mem_conSet_iff.mp hx
          rw [← contractSet_insert_comm G x X, contractSet_insert G x X]
          exact ih _ (ord_con_lt hGV hxG (Nat.le_of_lt (ord_del_lt hV hy hord)))
            (finite_vertexSet_contractVertex hGV x) (Nat.le_refl _) (enf_false_step hfy hxG)
            (fun z hz ↦ mem_con_iff.mpr ⟨hXG hz, fun hzx ↦ hxX (hzx ▸ hz)⟩) hev

/-- If Enforcer wins on a finite hypergraph `H` as first player, then Enforcer still wins as
first player on $H^{+X}$ after Avoider makes any even number of opening moves `X ⊆ V(H)`. -/
theorem lem_many_moves_enforcer_even {H : Hypergraph V} (hV : V(H).Finite)
    (hwin : EnforcerWins true H) {X : Set V} (hX : X ⊆ V(H)) (hev : Even X.ncard) :
    EnforcerWins true (contractSet H X) :=
  lem_many_moves_enforcer_even_aux H.order hV (Nat.le_refl _) hwin hX hev

/-- If Avoider wins on a finite hypergraph `H` as first player, then Avoider still wins as first
player on $H^{-X}$ after Enforcer makes any even number of opening moves `X ⊆ V(H)`. -/
theorem lem_many_moves_avoider_even {H : Hypergraph V} (hV : V(H).Finite)
    (hwin : AvoiderWins true H) {X : Set V} (hX : X ⊆ V(H)) (hev : Even X.ncard) :
    AvoiderWins true (deleteSet H X) := by
  rw [obs_dual_avoiderWins_iff, ← contractSet_hypergraphDual]
  exact lem_many_moves_enforcer_even (by simpa [hypergraphDual_vertexSet] using hV)
    ((obs_dual_avoiderWins_iff H true).mp hwin) (by simpa [hypergraphDual_vertexSet] using hX) hev

/-- If Enforcer wins on a finite hypergraph `H` as second player, then Enforcer wins as first
player on $H^{+X}$ after Avoider makes any odd number of opening moves `X ⊆ V(H)`. -/
theorem lem_many_moves_enforcer_odd {H : Hypergraph V} (hV : V(H).Finite)
    (hwin : EnforcerWins false H) {X : Set V} (hX : X ⊆ V(H)) (hodd : Odd X.ncard) :
    EnforcerWins true (contractSet H X) := by
  have hXfin : X.Finite := hV.subset hX
  obtain ⟨x, hxX⟩ := (Set.ncard_pos hXfin).mp (by rcases hodd with ⟨k, hk⟩; omega)
  rw [← Set.insert_sdiff_singleton.trans (Set.insert_eq_of_mem hxX), contractSet_insert]
  have hc := ncard_sdiff_singleton_add_one hXfin hxX
  exact lem_many_moves_enforcer_even (finite_vertexSet_contractVertex hV x)
    (enf_false_step hwin (hX hxX))
    (by rw [contractVertex_vertexSet]; exact Set.sdiff_subset_sdiff_left hX)
    (by rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩)

/-- If Avoider wins on a finite hypergraph `H` as second player, then Avoider wins as first
player on $H^{-X}$ after Enforcer makes any odd number of opening moves `X ⊆ V(H)`. -/
theorem lem_many_moves_avoider_odd {H : Hypergraph V} (hV : V(H).Finite)
    (hwin : AvoiderWins false H) {X : Set V} (hX : X ⊆ V(H)) (hodd : Odd X.ncard) :
    AvoiderWins true (deleteSet H X) := by
  rw [obs_dual_avoiderWins_iff, ← contractSet_hypergraphDual]
  exact lem_many_moves_enforcer_odd (by simpa [hypergraphDual_vertexSet] using hV)
    ((obs_dual_avoiderWins_iff H false).mp hwin) (by simpa [hypergraphDual_vertexSet] using hX) hodd

/-- Binary operation on `Outcome` giving the outcome of a disjoint union of hypergraphs from the
outcomes of its components. -/
def unionOutcome : Outcome → Outcome → Outcome
  | .avoider, .avoider => .avoider
  | .avoider, .secondLast => .secondLast
  | .secondLast, .avoider => .secondLast
  | _, _ => .enforcer

/-- Definitional unfolding of `unionOutcome`. -/
lemma unionOutcome_def (o₁ o₂ : Outcome) :
    unionOutcome o₁ o₂ =
      match o₁, o₂ with
      | .avoider, .avoider => .avoider
      | .avoider, .secondLast => .secondLast
      | .secondLast, .avoider => .secondLast
      | _, _ => .enforcer := by rfl

@[simp] theorem unionOutcome_avoider_left (o : Outcome) : unionOutcome .avoider o = o := by
  cases o <;> rfl
@[simp] theorem unionOutcome_avoider_right (o : Outcome) : unionOutcome o .avoider = o := by
  cases o <;> rfl
@[simp] theorem unionOutcome_enforcer_left (o : Outcome) :
    unionOutcome .enforcer o = .enforcer := by cases o <;> rfl
@[simp] theorem unionOutcome_enforcer_right (o : Outcome) :
    unionOutcome o .enforcer = .enforcer := by cases o <;> rfl
@[simp] theorem unionOutcome_secondLast_self :
    unionOutcome .secondLast .secondLast = .enforcer := by rfl

/-- Commutativity of `unionOutcome`. -/
theorem unionOutcome_comm (o₁ o₂ : Outcome) : unionOutcome o₁ o₂ = unionOutcome o₂ o₁ := by
  cases o₁ <;> cases o₂ <;> rfl

/-- Associativity of `unionOutcome`. -/
theorem unionOutcome_assoc (o₁ o₂ o₃ : Outcome) :
    unionOutcome (unionOutcome o₁ o₂) o₃ = unionOutcome o₁ (unionOutcome o₂ o₃) := by
  cases o₁ <;> cases o₂ <;> cases o₃ <;> rfl

private lemma outcome_ne_avoider_iff {H : Hypergraph V} (hV : V(H).Finite) :
    outcome H ≠ .avoider ↔ EnforcerWinsSecondLast H := by
  rw [Ne, outcome_eq_avoider_iff, avoiderWinsLast_iff_not_enforcerWinsSecondLast hV,
    Classical.not_not]
private lemma outcome_ne_enforcer_iff {H : Hypergraph V} (hV : V(H).Finite) :
    outcome H ≠ .enforcer ↔ AvoiderWinsSecondLast H := by
  rw [Ne, outcome_eq_enforcer_iff, enforcerWinsLast_iff_not_avoiderWinsSecondLast hV,
    Classical.not_not]
private lemma enf_con_even {U : Hypergraph V} (he : IsEven U) {x : V} (hx : x ∈ V(U))
    (ho : outcome (contractVertex U x) = .enforcer) : EnforcerWins true (contractVertex U x) :=
  (el_odd_iff ((isOdd_contractVertex_iff he.finite hx).mpr he)).mp (outcome_eq_enforcer_iff.mp ho)
private lemma enf_con_odd {U : Hypergraph V} (hoU : IsOdd U) {x : V} (hx : x ∈ V(U))
    (hne : outcome (contractVertex U x) ≠ .avoider) : EnforcerWins true (contractVertex U x) :=
  (es_even_iff ((isEven_contractVertex_iff hoU.finite hx).mpr hoU)).mp
    ((outcome_ne_avoider_iff (finite_vertexSet_contractVertex hoU.finite x)).mp hne)
private lemma avo_con_even {U : Hypergraph V} (he : IsEven U) {x : V} (hx : x ∈ V(U))
    (hne : outcome (contractVertex U x) ≠ .enforcer) : AvoiderWins false (contractVertex U x) :=
  (as_odd_iff ((isOdd_contractVertex_iff he.finite hx).mpr he)).mp
    ((outcome_ne_enforcer_iff (finite_vertexSet_contractVertex he.finite x)).mp hne)
private lemma avo_con_odd {U : Hypergraph V} (hoU : IsOdd U) {x : V} (hx : x ∈ V(U))
    (ho : outcome (contractVertex U x) = .avoider) : AvoiderWins false (contractVertex U x) :=
  (al_even_iff ((isEven_contractVertex_iff hoU.finite hx).mpr hoU)).mp
    (outcome_eq_avoider_iff.mp ho)
private lemma enf_del_even {U : Hypergraph V} (he : IsEven U) {y : V} (hy : y ∈ V(U))
    (hne : outcome (deleteVertex U y) ≠ .avoider) : EnforcerWins false (deleteVertex U y) :=
  (es_odd_iff ((isOdd_deleteVertex_iff he.finite hy).mpr he)).mp
    ((outcome_ne_avoider_iff (finite_vertexSet_deleteVertex he.finite y)).mp hne)
private lemma enf_del_odd {U : Hypergraph V} (hoU : IsOdd U) {y : V} (hy : y ∈ V(U))
    (ho : outcome (deleteVertex U y) = .enforcer) : EnforcerWins false (deleteVertex U y) :=
  (el_even_iff ((isEven_deleteVertex_iff hoU.finite hy).mpr hoU)).mp (outcome_eq_enforcer_iff.mp ho)
private lemma avo_del_even {U : Hypergraph V} (he : IsEven U) {y : V} (hy : y ∈ V(U))
    (ho : outcome (deleteVertex U y) = .avoider) : AvoiderWins true (deleteVertex U y) :=
  (al_odd_iff ((isOdd_deleteVertex_iff he.finite hy).mpr he)).mp (outcome_eq_avoider_iff.mp ho)
private lemma avo_del_odd {U : Hypergraph V} (hoU : IsOdd U) {y : V} (hy : y ∈ V(U))
    (hne : outcome (deleteVertex U y) ≠ .enforcer) : AvoiderWins true (deleteVertex U y) :=
  (as_even_iff ((isEven_deleteVertex_iff hoU.finite hy).mpr hoU)).mp
    ((outcome_ne_enforcer_iff (finite_vertexSet_deleteVertex hoU.finite y)).mp hne)

private theorem outcome_contractSet_eq_enforcer {H : Hypergraph V} (hV : V(H).Finite)
    (ho : outcome H = .enforcer) {X : Set V} (hX : X ⊆ V(H)) :
    outcome (contractSet H X) = .enforcer := by
  obtain ⟨ht, hf⟩ := (outcome_eq_enforcer_iff_first_and_second hV).mp ho
  have hall : ∀ Y ⊆ V(H), EnforcerWins true (contractSet H Y) := fun Y hY ↦
    (Nat.even_or_odd Y.ncard).elim (lem_many_moves_enforcer_even hV ht hY)
      (lem_many_moves_enforcer_odd hV hf hY)
  have hVX : V(contractSet H X).Finite := by rw [contractSet_vertexSet]; exact hV.sdiff
  refine (outcome_eq_enforcer_iff_first_and_second hVX).mpr ⟨hall X hX, ?_⟩
  rcases Set.eq_empty_or_nonempty V(contractSet H X) with h0 | hne
  · exact .base false h0 (empty_mem_contractSet_of_empty_vertexSet ht.nonempty_edgeSet h0)
  · refine .avoStep hne fun x hx ↦ ?_
    rw [← contractSet_insert_comm H x X]
    exact hall (insert x X) (Set.insert_subset (mem_conSet_iff.mp hx).1 hX)
private lemma outcome_deleteVertex_eq_avoider {H : Hypergraph V} (hV : V(H).Finite)
    (ho : outcome H = .avoider) {y : V} (hy : y ∈ V(H)) :
    outcome (deleteVertex H y) = .avoider := by
  rw [← deleteSet_singleton, ← outcome_dual_eq_enforcer_iff, ← contractSet_hypergraphDual]
  exact outcome_contractSet_eq_enforcer (by simpa [hypergraphDual_vertexSet] using hV)
    (outcome_dual_eq_enforcer_iff.mpr ho)
    (by simpa [hypergraphDual_vertexSet] using Set.singleton_subset_iff.mpr hy)
private theorem enforcerWinsSecondLast_contractVertex {H : Hypergraph V}
    (hs : EnforcerWinsSecondLast H) {x : V} (hx : x ∈ V(H)) :
    EnforcerWinsSecondLast (contractVertex H x) := by
  rcases (enforcerWinsSecondLast_def H).mp hs with ⟨he, ht⟩ | ⟨ho, hf⟩
  · have hKodd := (isOdd_contractVertex_iff hs.finite hx).mpr he
    refine (es_odd_iff hKodd).mpr (.avoStep hKodd.nonempty_vertexSet fun x' hx' ↦ ?_)
    obtain ⟨hx'V, hxx'⟩ := mem_con_iff.mp hx'
    have hwin := lem_many_moves_enforcer_even hs.finite ht
      (Set.insert_subset hx (Set.singleton_subset_iff.mpr hx'V))
      (by rw [Set.ncard_pair (Ne.symm hxx')]; exact ⟨1, rfl⟩)
    rwa [contractSet_insert, ← contractVertex_def] at hwin
  · exact (es_even_iff ((isEven_contractVertex_iff hs.finite hx).mpr ho)).mpr
      (enf_false_step hf hx)
private theorem avoiderWinsSecondLast_deleteVertex {H : Hypergraph V}
    (hs : AvoiderWinsSecondLast H) {y : V} (hy : y ∈ V(H)) :
    AvoiderWinsSecondLast (deleteVertex H y) := by
  rw [obs_dual_avoiderWinsSecondLast_iff] at hs ⊢; rw [← contractVertex_hypergraphDual]
  exact enforcerWinsSecondLast_contractVertex hs (by simpa [hypergraphDual_vertexSet] using hy)
private lemma isEven_union_iff {H₁ H₂ : Hypergraph V} (h₁ : V(H₁).Finite) (h₂ : V(H₂).Finite)
    (hdisj : Disjoint V(H₁) V(H₂)) :
    IsEven (hypergraphUnion H₁ H₂) ↔ (IsEven H₁ ∧ IsEven H₂) ∨ (IsOdd H₁ ∧ IsOdd H₂) := by
  simp only [isEven_def, isOdd_def, finite_vertexSet_hypergraphUnion h₁ h₂, h₁, h₂, true_and,
    order_hypergraphUnion_of_disjoint h₁ h₂ hdisj, Nat.even_add, ← Nat.not_even_iff_odd]; tauto
private lemma isOdd_union_iff {H₁ H₂ : Hypergraph V} (h₁ : V(H₁).Finite) (h₂ : V(H₂).Finite)
    (hdisj : Disjoint V(H₁) V(H₂)) :
    IsOdd (hypergraphUnion H₁ H₂) ↔ (IsEven H₁ ∧ IsOdd H₂) ∨ (IsOdd H₁ ∧ IsEven H₂) := by
  rw [isOdd_iff_not_isEven (finite_vertexSet_hypergraphUnion h₁ h₂), isEven_union_iff h₁ h₂ hdisj]
  have := @not_isEven_and_isOdd V H₁; have := @not_isEven_and_isOdd V H₂
  have := isEven_or_isOdd h₁; have := isEven_or_isOdd h₂; tauto
private lemma union_con_sl {A : Hypergraph V} (hs : EnforcerWinsSecondLast A) {x : V}
    (hx : x ∈ V(A)) : unionOutcome (outcome (contractVertex A x)) .secondLast = .enforcer := by
  have := (outcome_ne_avoider_iff (finite_vertexSet_contractVertex hs.finite x)).mpr
    (enforcerWinsSecondLast_contractVertex hs hx)
  cases h : outcome (contractVertex A x) <;> simp_all
private lemma union_del_sl {A : Hypergraph V} (he : IsEven A) {y : V} (hy : y ∈ V(A))
    (hf : EnforcerWins false (deleteVertex A y)) :
    unionOutcome (outcome (deleteVertex A y)) .secondLast = .enforcer := by
  have := (outcome_ne_avoider_iff (finite_vertexSet_deleteVertex he.finite y)).mpr
    ((es_odd_iff ((isOdd_deleteVertex_iff he.finite hy).mpr he)).mpr hf)
  cases h : outcome (deleteVertex A y) <;> simp_all
private lemma outcome_union_empty_right {H₁ H₂ : Hypergraph V} (h₁ : V(H₁).Finite)
    (h₂ : V(H₂).Finite) (hV₂0 : V(H₂) = ∅) :
    outcome (hypergraphUnion H₁ H₂) = unionOutcome (outcome H₁) (outcome H₂) := by
  have hUV := finite_vertexSet_hypergraphUnion h₁ h₂
  by_cases hemp₂ : ∅ ∈ E(H₂)
  · have ho₂ : outcome H₂ = .enforcer := (outcome_eq_enforcer_iff_first_and_second h₂).mpr
      ⟨enforcerWins_of_empty_mem h₂ hemp₂ true, enforcerWins_of_empty_mem h₂ hemp₂ false⟩
    have hempU : ∅ ∈ E(hypergraphUnion H₁ H₂) := mem_union_e.mpr (Or.inr hemp₂)
    rw [ho₂, unionOutcome_enforcer_right, outcome_eq_enforcer_iff_first_and_second hUV]
    exact ⟨enforcerWins_of_empty_mem hUV hempU true, enforcerWins_of_empty_mem hUV hempU false⟩
  · have hE₂0 : E(H₂) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun e he ↦
      hemp₂ (Set.eq_empty_of_subset (hV₂0 ▸ H₂.subset_vertexSet_of_mem_edgeSet he) rfl ▸ he)
    have ho₂ : outcome H₂ = .avoider := (outcome_eq_avoider_iff_first_and_second h₂).mpr
      ⟨avoiderWins_of_edgeSet_empty h₂ hE₂0 true, avoiderWins_of_edgeSet_empty h₂ hE₂0 false⟩
    have hUeq : hypergraphUnion H₁ H₂ = H₁ := by ext <;> simp [hV₂0, hE₂0]
    rw [hUeq, ho₂, unionOutcome_avoider_right]

private theorem theo_union_aux : ∀ n : ℕ, ∀ {H₁ H₂ : Hypergraph V},
    V(H₁).Finite → V(H₂).Finite → H₁.order + H₂.order ≤ n → Disjoint V(H₁) V(H₂) →
    outcome (hypergraphUnion H₁ H₂) = unionOutcome (outcome H₁) (outcome H₂) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    have ih_cl {A B : Hypergraph V} {x : V} (hA : V(A).Finite) (hB : V(B).Finite)
        (hAB : A.order + B.order ≤ n) (hd : Disjoint V(A) V(B)) (hx : x ∈ V(A)) :=
      (congrArg outcome (contractVertex_hypergraphUnion_left hd hx)).trans <|
        ih _ (by have := order_contractVertex_of_mem hA hx; omega)
          (finite_vertexSet_contractVertex hA _) hB (Nat.le_refl _)
          (by rw [contractVertex_vertexSet]; exact hd.mono_left Set.sdiff_subset)
    have ih_cr {A B : Hypergraph V} {x : V} (hA : V(A).Finite) (hB : V(B).Finite)
        (hAB : A.order + B.order ≤ n) (hd : Disjoint V(A) V(B)) (hx : x ∈ V(B)) :=
      (congrArg (outcome <| contractVertex · x) (hypergraphUnion_comm A B)).trans <|
        (ih_cl hB hA (by omega) hd.symm hx).trans (unionOutcome_comm _ _)
    have ih_dl {A B : Hypergraph V} {y : V} (hA : V(A).Finite) (hB : V(B).Finite)
        (hAB : A.order + B.order ≤ n) (hd : Disjoint V(A) V(B)) (hy : y ∈ V(A)) :=
      (congrArg outcome (deleteVertex_hypergraphUnion_left hd hy)).trans <|
        ih _ (by have := order_deleteVertex_of_mem hA hy; omega)
          (finite_vertexSet_deleteVertex hA _) hB (Nat.le_refl _)
          (by rw [deleteVertex_vertexSet]; exact hd.mono_left Set.sdiff_subset)
    have ih_dr {A B : Hypergraph V} {y : V} (hA : V(A).Finite) (hB : V(B).Finite)
        (hAB : A.order + B.order ≤ n) (hd : Disjoint V(A) V(B)) (hy : y ∈ V(B)) :=
      (congrArg (outcome <| deleteVertex · y) (hypergraphUnion_comm A B)).trans <|
        (ih_dl hB hA (by omega) hd.symm hy).trans (unionOutcome_comm _ _)
    intro H₁ H₂ h₁ h₂ hord hdisj
    rcases Set.eq_empty_or_nonempty V(H₂) with hV₂0 | ⟨v₂, hv₂⟩
    · exact outcome_union_empty_right h₁ h₂ hV₂0
    rcases Set.eq_empty_or_nonempty V(H₁) with hV₁0 | ⟨v₁, hv₁⟩
    · rw [hypergraphUnion_comm, unionOutcome_comm]; exact outcome_union_empty_right h₂ h₁ hV₁0
    have hUV := finite_vertexSet_hypergraphUnion h₁ h₂
    have hEnfL {A B : Hypergraph V} (hA : V(A).Finite) (hB : V(B).Finite)
        (hAB : A.order + B.order ≤ n) (hd : Disjoint V(A) V(B)) (hb : V(B).Nonempty)
        (hoA : outcome A = .enforcer) : outcome (hypergraphUnion A B) = .enforcer := by
      obtain ⟨b₀, hb₀⟩ := hb; rw [outcome_eq_enforcer_iff]
      rcases isEven_or_isOdd (finite_vertexSet_hypergraphUnion hA hB) with heU | hoU
      · refine (el_even_iff heU).mpr (.avoStep ⟨b₀, mem_union_r A hb₀⟩ fun x hx ↦
          enf_con_even heU hx ?_)
        rcases mem_union_v.mp hx with hxA | hxB
        · have hoA' : outcome (contractVertex A x) = .enforcer := by
            rw [contractVertex_def]
            exact outcome_contractSet_eq_enforcer hA hoA (Set.singleton_subset_iff.mpr hxA)
          rw [ih_cl hA hB hAB hd hxA, hoA', unionOutcome_enforcer_left]
        · rw [ih_cr hA hB hAB hd hxB, hoA, unionOutcome_enforcer_left]
      · refine (el_odd_iff hoU).mpr (.enfStep b₀ (mem_union_r A hb₀)
          (enf_del_odd hoU (mem_union_r A hb₀) ?_))
        rw [ih_dr hA hB hAB hd hb₀, hoA, unionOutcome_enforcer_left]
    by_cases hE₁ : outcome H₁ = .enforcer
    · rw [hE₁, unionOutcome_enforcer_left]; exact hEnfL h₁ h₂ hord hdisj ⟨v₂, hv₂⟩ hE₁
    by_cases hE₂ : outcome H₂ = .enforcer
    · rw [hE₂, unionOutcome_enforcer_right, hypergraphUnion_comm]
      exact hEnfL h₂ h₁ (by omega) hdisj.symm ⟨v₁, hv₁⟩ hE₂
    have hSL_A {A B : Hypergraph V} (hA : V(A).Finite) (hB : V(B).Finite)
        (hAB : A.order + B.order ≤ n) (hd : Disjoint V(A) V(B)) (ha : V(A).Nonempty)
        (hb : V(B).Nonempty) (hoA : outcome A = .secondLast) (hoB : outcome B = .avoider) :
        outcome (hypergraphUnion A B) = .secondLast := by
      obtain ⟨a₀, ha₀⟩ := ha; obtain ⟨b₀, hb₀⟩ := hb
      have hABV := finite_vertexSet_hypergraphUnion hA hB
      obtain ⟨hAsA, hEsA⟩ := (outcome_eq_secondLast_iff hA).mp hoA
      rw [outcome_eq_secondLast_iff hABV]; refine ⟨?_, ?_⟩
      · rcases isEven_or_isOdd hABV with heU | hoU
        · refine (as_even_iff heU).mpr ?_
          rcases (isEven_union_iff hA hB hd).mp heU with ⟨heA, _⟩ | ⟨_, hoB'⟩
          · rcases (avoiderWins_true_iff A).mp ((as_even_iff heA).mp hAsA) with
              ⟨h0, _⟩ | ⟨x, hx, hfx⟩
            · exact (Set.notMem_empty a₀ (h0 ▸ ha₀)).elim
            · refine .avoStep x (mem_union_l B hx) (avo_con_even heU (mem_union_l B hx) ?_)
              rw [ih_cl hA hB hAB hd hx, hoB, unionOutcome_avoider_right]
              exact (outcome_ne_enforcer_iff (finite_vertexSet_contractVertex hA x)).mpr
                ((as_odd_iff ((isOdd_contractVertex_iff hA hx).mpr heA)).mpr hfx)
          · rcases (avoiderWins_true_iff B).mp ((al_odd_iff hoB').mp (outcome_eq_avoider_iff.mp
              hoB)) with ⟨h0, _⟩ | ⟨x, hx, hfx⟩
            · exact (Set.notMem_empty b₀ (h0 ▸ hb₀)).elim
            · refine .avoStep x (mem_union_r A hx) (avo_con_even heU (mem_union_r A hx) ?_)
              rw [ih_cr hA hB hAB hd hx, hoA, outcome_eq_avoider_iff.mpr
                ((al_even_iff ((isEven_contractVertex_iff hB hx).mpr hoB')).mpr hfx)]; decide
        · refine (as_odd_iff hoU).mpr (.enfStep hoU.nonempty_vertexSet fun y hy ↦
            avo_del_odd hoU hy ?_)
          rcases mem_union_v.mp hy with hyA | hyB
          · rw [ih_dl hA hB hAB hd hyA, hoB, unionOutcome_avoider_right]
            exact (outcome_ne_enforcer_iff (finite_vertexSet_deleteVertex hA y)).mpr
              (avoiderWinsSecondLast_deleteVertex hAsA hyA)
          · rw [ih_dr hA hB hAB hd hyB, hoA, outcome_deleteVertex_eq_avoider hB hoB hyB]; decide
      · rcases isEven_or_isOdd hABV with heU | hoU
        · refine (es_even_iff heU).mpr (.enfStep b₀ (mem_union_r A hb₀)
            (enf_del_even heU (mem_union_r A hb₀) ?_))
          rw [ih_dr hA hB hAB hd hb₀, hoA, outcome_deleteVertex_eq_avoider hB hoB hb₀]; decide
        · refine (es_odd_iff hoU).mpr (.avoStep ⟨b₀, mem_union_r A hb₀⟩ fun x hx ↦
            enf_con_odd hoU hx ?_)
          rcases mem_union_v.mp hx with hxA | hxB
          · rw [ih_cl hA hB hAB hd hxA, hoB, unionOutcome_avoider_right]
            exact (outcome_ne_avoider_iff (finite_vertexSet_contractVertex hA x)).mpr
              (enforcerWinsSecondLast_contractVertex hEsA hxA)
          · rw [ih_cr hA hB hAB hd hxB, hoA]; cases outcome (contractVertex B x) <;> decide
    rcases ho₁ : outcome H₁ with _ | _ | _ <;> rcases ho₂ : outcome H₂ with _ | _ | _
    · rw [unionOutcome_avoider_left, outcome_eq_avoider_iff]
      rcases isEven_or_isOdd hUV with heU | hoU
      · refine (al_even_iff heU).mpr (.enfStep ⟨v₁, mem_union_l H₂ hv₁⟩ fun y hy ↦
          avo_del_even heU hy ?_)
        rcases mem_union_v.mp hy with hy₁ | hy₂
        · rw [ih_dl h₁ h₂ hord hdisj hy₁, outcome_deleteVertex_eq_avoider h₁ ho₁ hy₁, ho₂]; rfl
        · rw [ih_dr h₁ h₂ hord hdisj hy₂, ho₁, outcome_deleteVertex_eq_avoider h₂ ho₂ hy₂]; rfl
      · refine (al_odd_iff hoU).mpr ?_
        rcases (isOdd_union_iff h₁ h₂ hdisj).mp hoU with ⟨_, ho₂'⟩ | ⟨ho₁', _⟩
        · rcases (avoiderWins_true_iff H₂).mp ((al_odd_iff ho₂').mp (outcome_eq_avoider_iff.mp
            ho₂)) with ⟨h0, _⟩ | ⟨x, hx, hf⟩
          · exact (Set.notMem_empty v₂ (h0 ▸ hv₂)).elim
          · refine .avoStep x (mem_union_r H₁ hx) (avo_con_odd hoU (mem_union_r H₁ hx) ?_)
            rw [ih_cr h₁ h₂ hord hdisj hx, ho₁, outcome_eq_avoider_iff.mpr
              ((al_even_iff ((isEven_contractVertex_iff h₂ hx).mpr ho₂')).mpr hf)]; rfl
        · rcases (avoiderWins_true_iff H₁).mp ((al_odd_iff ho₁').mp (outcome_eq_avoider_iff.mp
            ho₁)) with ⟨h0, _⟩ | ⟨x, hx, hf⟩
          · exact (Set.notMem_empty v₁ (h0 ▸ hv₁)).elim
          · refine .avoStep x (mem_union_l H₂ hx) (avo_con_odd hoU (mem_union_l H₂ hx) ?_)
            rw [ih_cl h₁ h₂ hord hdisj hx, outcome_eq_avoider_iff.mpr
              ((al_even_iff ((isEven_contractVertex_iff h₁ hx).mpr ho₁')).mpr hf), ho₂]; rfl
    · rw [unionOutcome_avoider_left, hypergraphUnion_comm]
      exact hSL_A h₂ h₁ (by omega) hdisj.symm ⟨v₂, hv₂⟩ ⟨v₁, hv₁⟩ ho₂ ho₁
    · exact (hE₂ ho₂).elim
    · rw [unionOutcome_avoider_right]
      exact hSL_A h₁ h₂ hord hdisj ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ho₁ ho₂
    · rw [unionOutcome_secondLast_self, outcome_eq_enforcer_iff]
      have hs₁ := ((outcome_eq_secondLast_iff h₁).mp ho₁).2
      have hs₂ := ((outcome_eq_secondLast_iff h₂).mp ho₂).2
      rcases isEven_or_isOdd hUV with heU | hoU
      · refine (el_even_iff heU).mpr (.avoStep ⟨v₁, mem_union_l H₂ hv₁⟩ fun x hx ↦
          enf_con_even heU hx ?_)
        rcases mem_union_v.mp hx with hx₁ | hx₂
        · rw [ih_cl h₁ h₂ hord hdisj hx₁, ho₂, union_con_sl hs₁ hx₁]
        · rw [ih_cr h₁ h₂ hord hdisj hx₂, ho₁, unionOutcome_comm, union_con_sl hs₂ hx₂]
      · refine (el_odd_iff hoU).mpr ?_
        rcases (isOdd_union_iff h₁ h₂ hdisj).mp hoU with ⟨he₁, _⟩ | ⟨_, he₂⟩
        · rcases (enforcerWins_true_iff H₁).mp ((es_even_iff he₁).mp hs₁) with
            ⟨h0, _⟩ | ⟨y, hy, hf⟩
          · exact (Set.notMem_empty v₁ (h0 ▸ hv₁)).elim
          · refine .enfStep y (mem_union_l H₂ hy) (enf_del_odd hoU (mem_union_l H₂ hy) ?_)
            rw [ih_dl h₁ h₂ hord hdisj hy, ho₂, union_del_sl he₁ hy hf]
        · rcases (enforcerWins_true_iff H₂).mp ((es_even_iff he₂).mp hs₂) with
            ⟨h0, _⟩ | ⟨y, hy, hf⟩
          · exact (Set.notMem_empty v₂ (h0 ▸ hv₂)).elim
          · refine .enfStep y (mem_union_r H₁ hy) (enf_del_odd hoU (mem_union_r H₁ hy) ?_)
            rw [ih_dr h₁ h₂ hord hdisj hy, ho₁, unionOutcome_comm, union_del_sl he₂ hy hf]
    · exact (hE₂ ho₂).elim
    · exact (hE₁ ho₁).elim
    · exact (hE₁ ho₁).elim
    · exact (hE₁ ho₁).elim

/-- The game outcome of a disjoint union $H_1 \cup H_2$ of two finite hypergraphs is uniquely
determined by `unionOutcome (outcome H₁) (outcome H₂)`. -/
theorem theo_union {H₁ H₂ : Hypergraph V} (h₁ : V(H₁).Finite) (h₂ : V(H₂).Finite)
    (hdisj : Disjoint V(H₁) V(H₂)) :
    outcome (hypergraphUnion H₁ H₂) = unionOutcome (outcome H₁) (outcome H₂) :=
  theo_union_aux (H₁.order + H₂.order) h₁ h₂ (Nat.le_refl _) hdisj

private noncomputable def imageIso {H : Hypergraph V} {f : V → W} (hf : Function.Injective f) :
    H.Iso (H.image f) :=
  let eqv : V(H) ≃ V(H.image f) := Equiv.Set.image f V(H) hf
  Hypergraph.Iso.ofBijectiveEdges eqv
    (fun e he ↦ by
      have heV := H.subset_vertexSet_of_mem_edgeSet he
      have heq : Hypergraph.mapSet eqv e = f '' e := by
        ext w; rw [Hypergraph.mem_mapSet_iff]
        exact ⟨fun ⟨v, hve, hw⟩ ↦ ⟨v.1, hve, hw⟩, fun ⟨x, hxe, hw⟩ ↦ ⟨⟨x, heV hxe⟩, hxe, hw⟩⟩
      exact heq ▸ ⟨e, he, rfl⟩)
    (fun t ⟨e, he, ht⟩ ↦ by
      subst ht; have heV := H.subset_vertexSet_of_mem_edgeSet he
      suffices h : Hypergraph.mapSet eqv.symm (f '' e) = e by rwa [h]
      ext x; rw [Hypergraph.mem_mapSet_iff]
      refine ⟨fun ⟨w, ⟨z, hze, hfz⟩, hwx⟩ ↦ ?_, fun hxe ↦ ⟨⟨f x, ⟨x, heV hxe, rfl⟩⟩, ⟨x, hxe, rfl⟩,
        congrArg Subtype.val (eqv.symm_apply_apply ⟨x, heV hxe⟩)⟩⟩
      have hwz : eqv.symm w = ⟨z, heV hze⟩ := eqv.symm_apply_eq.mpr (Subtype.ext hfz.symm)
      exact (by simpa [hwz] using hwx : z = x) ▸ hze)

/-- Outcome formula for the external disjoint union `hypergraphSum H₁ H₂` on `V ⊕ W`. -/
theorem theo_union_sum {H₁ : Hypergraph V} {H₂ : Hypergraph W} (h₁ : V(H₁).Finite)
    (h₂ : V(H₂).Finite) :
    outcome (hypergraphSum H₁ H₂) = unionOutcome (outcome H₁) (outcome H₂) := by
  rw [hypergraphSum_def, theo_union (h₁.image Sum.inl) (h₂.image Sum.inr)
    (disjoint_image_inl_inr H₁ H₂), ← iso_outcome_eq (imageIso Sum.inl_injective),
    ← iso_outcome_eq (imageIso Sum.inr_injective)]

/-- Hypergraph on `V(H₁) ∪ V(H₂)` whose hyperedges are pairwise unions `e₁ ∪ e₂` with
`e₁ ∈ E(H₁)` and `e₂ ∈ E(H₂)`, modeling the game in which Enforcer forces Avoider to fill a
hyperedge in `H₁` and a hyperedge in `H₂` simultaneously. -/
def bothEdgesHypergraph (H₁ H₂ : Hypergraph V) : Hypergraph V where
  vertexSet := V(H₁) ∪ V(H₂)
  edgeSet := {e : Set V | ∃ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂), e = e₁ ∪ e₂}
  subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he₁, _, he₂, h⟩ ↦
    h ▸ Set.union_subset_union (H₁.subset_vertexSet_of_mem_edgeSet he₁)
      (H₂.subset_vertexSet_of_mem_edgeSet he₂)

/-- Definitional unfolding of `bothEdgesHypergraph`. -/
lemma bothEdgesHypergraph_def (H₁ H₂ : Hypergraph V) :
    bothEdgesHypergraph H₁ H₂ =
      { vertexSet := V(H₁) ∪ V(H₂)
        edgeSet := {e : Set V | ∃ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂), e = e₁ ∪ e₂}
        subset_vertexSet_of_mem_edgeSet' := fun _ ⟨_, he₁, _, he₂, h⟩ ↦
          h ▸ Set.union_subset_union (H₁.subset_vertexSet_of_mem_edgeSet he₁)
            (H₂.subset_vertexSet_of_mem_edgeSet he₂) } := by rfl

@[simp] theorem bothEdgesHypergraph_vertexSet (H₁ H₂ : Hypergraph V) :
    V(bothEdgesHypergraph H₁ H₂) = V(H₁) ∪ V(H₂) := by rfl
@[simp] theorem bothEdgesHypergraph_edgeSet (H₁ H₂ : Hypergraph V) :
    E(bothEdgesHypergraph H₁ H₂) = {e : Set V | ∃ e₁ ∈ E(H₁), ∃ e₂ ∈ E(H₂), e = e₁ ∪ e₂} := by
  rfl

private theorem enforcerWins_of_forall_exists_subset {b : Bool} {G₁ G₂ : Hypergraph V}
    (hV : V(G₁) = V(G₂)) (hsub : ∀ e₂ ∈ E(G₂), ∃ e₁ ∈ E(G₁), e₁ ⊆ e₂)
    (hwin : EnforcerWins b G₂) : EnforcerWins b G₁ := by
  induction hwin generalizing G₁ with
  | base b' hV0 hemp =>
    obtain ⟨e₁, he₁, he₁0⟩ := hsub ∅ hemp
    exact .base b' (hV.trans hV0) (Set.eq_empty_of_subset he₁0 rfl ▸ he₁)
  | enfStep y hy _ ih =>
    refine .enfStep y (hV.symm ▸ hy) (ih (by simp [hV]) fun e₂ he₂ ↦ ?_)
    obtain ⟨he₂G, hy₂⟩ := mem_deleteVertex_edgeSet_iff.mp he₂
    obtain ⟨e₁, he₁, h₁₂⟩ := hsub e₂ he₂G
    exact ⟨e₁, mem_deleteVertex_edgeSet_iff.mpr ⟨he₁, fun hy₁ ↦ hy₂ (h₁₂ hy₁)⟩, h₁₂⟩
  | avoStep hne _ ih =>
    refine .avoStep (hV.symm ▸ hne) fun x hx ↦ ih x (hV ▸ hx) (by simp [hV]) fun f₂ hf₂ ↦ ?_
    obtain ⟨e₂, he₂, rfl⟩ := mem_contractVertex_edgeSet_iff.mp hf₂
    obtain ⟨e₁, he₁, h₁₂⟩ := hsub e₂ he₂
    exact ⟨e₁ \ {x}, mem_contractVertex_edgeSet_iff.mpr ⟨e₁, he₁, rfl⟩,
      Set.sdiff_subset_sdiff_left h₁₂⟩

/-- When $o(H_1) = o(H_2) = \mathcal{E}$ on vertex-disjoint finite hypergraphs, Enforcer wins as
last player on `bothEdgesHypergraph H₁ H₂`, forcing Avoider to fill an edge in `H₁` and an edge
in `H₂` simultaneously. -/
theorem remark_union_enforcer_both_edges {H₁ H₂ : Hypergraph V} (h₁ : V(H₁).Finite)
    (h₂ : V(H₂).Finite) (hdisj : Disjoint V(H₁) V(H₂)) (ho₁ : outcome H₁ = .enforcer)
    (ho₂ : outcome H₂ = .enforcer) : outcome (bothEdgesHypergraph H₁ H₂) = .enforcer := by
  rw [← outcome_dual_eq_avoider_iff, outcome_eq_avoider_iff]
  let G₁ := hypergraphUnion (hypergraphDual H₁) (hypergraphDual H₂)
  let G₂ := hypergraphDual (bothEdgesHypergraph H₁ H₂)
  have hd₁ : V(hypergraphDual H₁).Finite := by simpa [hypergraphDual_vertexSet] using h₁
  have hd₂ : V(hypergraphDual H₂).Finite := by simpa [hypergraphDual_vertexSet] using h₂
  have hG₁A : AvoiderWinsLast G₁ := by
    rw [← outcome_eq_avoider_iff]; dsimp only [G₁]
    rw [theo_union hd₁ hd₂ (by simpa [hypergraphDual_vertexSet] using hdisj),
      outcome_dual_eq_avoider_iff.mpr ho₁, outcome_dual_eq_avoider_iff.mpr ho₂,
      unionOutcome_avoider_left]
  have hV : V(G₁) = V(G₂) := by simp [G₁, G₂]
  rw [avoiderWinsLast_iff_not_enforcerWinsSecondLast (hV ▸ hG₁A.finite)]; intro hE₂
  have hsub : ∀ T ∈ E(G₂), ∃ T' ∈ E(G₁), T' ⊆ T := fun T hT ↦ by
    obtain ⟨_, hTcov⟩ := mem_hypergraphDual_edgeSet_iff.mp hT
    have hor : H₁.IsVertexCover T ∨ H₂.IsVertexCover T := by
      by_contra hnor; push Not at hnor
      rw [Hypergraph.isVertexCover_iff, Hypergraph.isVertexCover_iff] at hnor; push Not at hnor
      obtain ⟨⟨e₁, he₁, hd₁'⟩, ⟨e₂, he₂, hd₂'⟩⟩ := hnor
      obtain ⟨w, hwu, hwT⟩ := hTcov (e₁ ∪ e₂) ⟨e₁, he₁, e₂, he₂, rfl⟩
      exact hwu.elim (fun hw₁ ↦ Set.notMem_empty w (hd₁' ▸ ⟨hw₁, hwT⟩))
        fun hw₂ ↦ Set.notMem_empty w (hd₂' ▸ ⟨hw₂, hwT⟩)
    exact hor.elim
      (fun hc ↦ ⟨T ∩ V(H₁), mem_union_e.mpr (Or.inl (mem_hypergraphDual_edgeSet_iff.mpr
        ⟨Set.inter_subset_right, hc.inter_vertexSet⟩)), Set.inter_subset_left⟩)
      fun hc ↦ ⟨T ∩ V(H₂), mem_union_e.mpr (Or.inr (mem_hypergraphDual_edgeSet_iff.mpr
        ⟨Set.inter_subset_right, hc.inter_vertexSet⟩)), Set.inter_subset_left⟩
  have hev : IsEven G₂ ↔ IsEven G₁ := by simp [isEven_def, Hypergraph.order_def, hV]
  have hodd : IsOdd G₂ ↔ IsOdd G₁ := by simp [isOdd_def, Hypergraph.order_def, hV]
  exact (avoiderWinsLast_iff_not_enforcerWinsSecondLast hG₁A.finite).mp hG₁A
    (((enforcerWinsSecondLast_def G₂).mp hE₂).elim
      (fun ⟨he, ht⟩ ↦ (es_even_iff (hev.mp he)).mpr
        (enforcerWins_of_forall_exists_subset hV hsub ht))
      fun ⟨ho, hf⟩ ↦ (es_odd_iff (hodd.mp ho)).mpr
        (enforcerWins_of_forall_exists_subset hV hsub hf))

/-- Any finite edgeless hypergraph `Hypergraph.trivialOn S` has outcome `.avoider`. -/
theorem outcome_trivialOn {S : Set V} (hS : S.Finite) :
    outcome (Hypergraph.trivialOn S) = .avoider :=
  (outcome_eq_avoider_iff_first_and_second hS).mpr
    ⟨avoiderWins_of_edgeSet_empty hS rfl true, avoiderWins_of_edgeSet_empty hS rfl false⟩

/-- Adding a disjoint finite set `S` of isolated vertices to `H` preserves the game outcome. -/
theorem coro_isolated_add {H : Hypergraph V} (hV : V(H).Finite) {S : Set V} (hS : S.Finite)
    (hdisj : Disjoint V(H) S) :
    outcome (hypergraphUnion H (Hypergraph.trivialOn S)) = outcome H := by
  rw [theo_union hV hS hdisj, outcome_trivialOn hS, unionOutcome_avoider_right]

/-- Removing any subset `S ⊆ V(H)` of isolated vertices from a finite hypergraph `H` preserves
the game outcome. -/
theorem coro_isolated_remove {H : Hypergraph V} (hV : V(H).Finite) {S : Set V} (hS : S ⊆ V(H))
    (hiso : ∀ v ∈ S, H.IsIsolated v) : outcome (deleteSet H S) = outcome H := by
  have hHeq : hypergraphUnion (deleteSet H S) (Hypergraph.trivialOn S) = H := by
    ext x
    · simp only [hypergraphUnion_vertexSet, deleteSet_vertexSet, Hypergraph.trivialOn_vertexSet,
        Set.sdiff_union_of_subset hS]
    · simp only [hypergraphUnion_edgeSet, mem_deleteSet_edgeSet_iff, Hypergraph.trivialOn_edgeSet,
        Set.union_empty]
      exact and_iff_left_iff_imp.mpr fun hx ↦
        Set.disjoint_left.mpr fun v hvx hvS ↦ hiso v hvS x hx hvx
  have hdisj : Disjoint V(deleteSet H S) S := by rw [deleteSet_vertexSet]; exact disjoint_sdiff_left
  have hadd := coro_isolated_add (finite_vertexSet_deleteSet hV S) (hV.subset hS) hdisj
  rwa [hHeq, eq_comm] at hadd

end Papers.arxiv_2503_21672
