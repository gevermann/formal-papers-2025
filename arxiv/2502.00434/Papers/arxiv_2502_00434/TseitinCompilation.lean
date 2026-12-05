module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexis de Colnet, Stefan Szeider, Tianwei
   Zhang, "Compilation and Fast Model Counting beyond CNF", arXiv:2502.00434,
   https://arxiv.org/abs/2502.00434, DOI: https://doi.org/10.24963/ijcai.2024/367. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00434.VtreeExtraction

import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Tseitin Incidence Treewidth Control and Combined CNF Encoding

Formalization of Lemma `\label{lemma:stepThree}` and the combined Step (1) CNF-encoding treewidth
bound from Section 4.2 of
Alexis de Colnet, Stefan Szeider, and Tianwei Zhang,
*Compilation and Fast Model Counting beyond CNF*
(`arXiv:2502.00434`, `main.tex`):

1. **Tseitin incidence treewidth from a vtree tree decomposition (`\label{lemma:stepThree}`)**:
   `tseitinCNF_td_of_vtree_td`. Given a circuit `D : NNFCircuit V` completely structured by
   `(τ, lam)` (`D.IsCompleteStructuredBy τ lam`) with valid vtree `τ` and SDNNF width
   `D.sdnnfWidth τ lam ≤ h`, and a tree decomposition `(T, b)` of `τ.toGraph` of width `≤ w` (bag
   size `≤ w + 1`), lifting `(T, b)` to `(tseitinCNF D).incidenceGraph` yields a tree decomposition
   `(T, b')` on the active vertex set of `τ.varSet`, gate variables, and Tseitin clauses with bag
   size at most `(w + 1) * (6 * h + 1) + 1`, empty whenever `b t = ∅`, and whose input-variable
   trace equals the leaf variables of `b t`.
2. **Combined CNF-encoding treewidth bound (`§4.2`, Step 1)**:
   `exists_tseitinCNF_encoding_treewidth`. Given a finite constraint system
   `F : ConstraintSystem V I` whose constraints have nonempty scopes, an incidence tree
   decomposition of width `≤ k`, and `h`-slimness for complete SDNNFs
   (`∀ c τ, τ.IsOver (F.scope c : Set V) → HasCompleteSDNNFWidthLe (F.eval c) τ h`), there exist
   circuits `D : I → NNFCircuit V` such that `familyTseitinCNF D` encodes `F` with functionally
   determined auxiliary variables and admits a tree decomposition of its incidence graph of width
   at most `(k + 1) * (12 * h + 4)` (i.e., `O(k · h)`).
3. **Concrete nontrivial witnesses**: Tseitin incidence treewidth witness for `xorSDNNF2` over
   `xorVtree2`.

## Main declarations

- `Papers.«arxiv-2502.00434».tseitinCNF_td_of_vtree_td`
- `Papers.«arxiv-2502.00434».exists_tseitinCNF_encoding_treewidth`
- `Papers.«arxiv-2502.00434».tseitinCNF_xorSDNNF2_treewidth_witness`

## Source correspondence

Corresponds to `main.tex` §4.2 (`\label{lemma:stepThree}` and the
width-`O(k · h)` CNF encoding construction in Step (1) of Theorem 1).
-/

public section

namespace Papers.arxiv_2502_00434

/-! ### 1. Lemma `\label{lemma:stepThree}`: Tseitin Incidence Treewidth from Vtree TD -/

section StepThree

private lemma vtree_leaf_pos_unique_of_valid {V : Type*} {τ : Vtree V} (hval : τ.IsValid) {v : V}
    {p₁ p₂ : List Bool} (h₁ : τ.subtreeAt p₁ = some (.leaf v))
    (h₂ : τ.subtreeAt p₂ = some (.leaf v)) : p₁ = p₂ := by
  induction τ generalizing p₁ p₂ with
  | leaf x => cases p₁ <;> cases p₂ <;> simp_all
  | node l r ihl ihr =>
    rw [Vtree.isValid_iff, Vtree.vars_node, List.nodup_append] at hval
    cases p₁ with
    | nil => simp at h₁
    | cons b₁ r₁ =>
      cases p₂ with
      | nil => simp at h₂
      | cons b₂ r₂ =>
        cases b₁ <;> cases b₂
        · exact congrArg (false :: ·) (ihl hval.1 h₁ h₂)
        · exfalso
          have h₁' : l.subtreeAt r₁ = some (.leaf v) := h₁
          have h₂' : r.subtreeAt r₂ = some (.leaf v) := h₂
          have hl : v ∈ l.vars := by
            have := Vtree.posVars_subset_of_prefix (τ := l) (List.nil_prefix (l := r₁))
            rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt h₁'] at this; exact this (by simp)
          have hr : v ∈ r.vars := by
            have := Vtree.posVars_subset_of_prefix (τ := r) (List.nil_prefix (l := r₂))
            rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt h₂'] at this; exact this (by simp)
          exact hval.2.2 v hl v hr rfl
        · exfalso
          have h₁' : r.subtreeAt r₁ = some (.leaf v) := h₁
          have h₂' : l.subtreeAt r₂ = some (.leaf v) := h₂
          have hl : v ∈ l.vars := by
            have := Vtree.posVars_subset_of_prefix (τ := l) (List.nil_prefix (l := r₂))
            rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt h₂'] at this; exact this (by simp)
          have hr : v ∈ r.vars := by
            have := Vtree.posVars_subset_of_prefix (τ := r) (List.nil_prefix (l := r₁))
            rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt h₁'] at this; exact this (by simp)
          exact hval.2.2 v hl v hr rfl
        · exact congrArg (true :: ·) (ihr hval.2.1 h₁ h₂)

/-- Parent position of a valid position in `τ` (sending `[]` to `[]`). -/
private def vtreeParentPos {V : Type*} {τ : Vtree V} (q : {p : List Bool // p ∈ τ.ValidPos}) :
    {p : List Bool // p ∈ τ.ValidPos} :=
  ⟨q.1.dropLast, Vtree.mem_validPos_of_prefix (List.dropLast_prefix q.1) q.2⟩

/-- Active vertex set of `(tseitinCNF D).incidenceGraph` restricted to the variables of a vtree
`τ` together with all Tseitin gate variables and all Tseitin clauses of `D`. -/
def tseitinActiveVerts {V : Type*} [DecidableEq V] (D : NNFCircuit V) (τ : Vtree V) :
    Set ((V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D) :=
  {x | match x with
    | .inl (.inl v) => v ∈ τ.varSet
    | .inl (.inr _) => True
    | .inr _ => True}

/-- **Lemma `\label{lemma:stepThree}`**: Let `D : NNFCircuit V` be completely structured by
`(τ, lam)` with valid vtree `τ` and SDNNF width `D.sdnnfWidth τ lam ≤ h`, and let `(T, b)` be a
tree decomposition of `τ.toGraph` with finite bags of size at most `w + 1` (width `≤ w`).
Then `(tseitinCNF D).incidenceGraph` admits a tree decomposition `(T, b')` on
`tseitinActiveVerts D τ` such that:
1. every bag `b' t` is finite with `(b' t).ncard ≤ (w + 1) * (6 * h + 1) + 1`;
2. `b t = ∅ → b' t = ∅`;
3. `.inl (.inl v) ∈ b' t ↔ ∃ q ∈ b t, τ.subtreeAt q.1 = some (.leaf v)`. -/
theorem tseitinCNF_td_of_vtree_td {V I₀ : Type*} [DecidableEq V] {D : NNFCircuit V} {τ : Vtree V}
    {lam : Fin D.numGates → {p : List Bool // p ∈ τ.ValidPos}}
    (hτ : τ.IsValid) (hcomp : D.IsCompleteStructuredBy τ lam)
    {h : ℕ} (hwidth : D.sdnnfWidth τ lam ≤ h)
    {T : SimpleGraph I₀} {b : I₀ → Set {p : List Bool // p ∈ τ.ValidPos}}
    {w : ℕ} (hTD : τ.toGraph.IsTreeDecompositionOfWidthLe T b w) :
    ∃ b' : I₀ → Set ((V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D),
      IsTreeDecompositionOn (tseitinCNF D).incidenceGraph (tseitinActiveVerts D τ) T b' ∧
      (∀ t : I₀, (b' t).Finite ∧ (b' t).ncard ≤ (w + 1) * (6 * h + 1) + 1) ∧
      (∀ t : I₀, b t = ∅ → b' t = ∅) ∧
      (∀ (t : I₀) (v : V), Sum.inl (.inl v) ∈ b' t ↔
        ∃ q ∈ b t, τ.subtreeAt q.1 = some (.leaf v)) := by
  classical
  let b' : I₀ → Set ((V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D) := fun t ↦
    {x | match x with
      | .inl (.inl v) => ∃ q ∈ b t, τ.subtreeAt q.1 = some (.leaf v)
      | .inl (.inr g) => lam g ∈ b t ∨ ((lam g).1 ≠ [] ∧ vtreeParentPos (lam g) ∈ b t)
      | .inr none => lam D.output ∈ b t
      | .inr (some idx) => lam idx.1 ∈ b t}
  have hex_leaf_pos : ∀ v ∈ τ.varSet,
      ∃ q : {p : List Bool // p ∈ τ.ValidPos}, τ.subtreeAt q.1 = some (.leaf v) := by
    intro v hv
    rw [Vtree.mem_varSet_iff] at hv
    have hrec : ∀ (σ : Vtree V), v ∈ σ.vars →
        ∃ p : List Bool, σ.subtreeAt p = some (.leaf v) := by
      intro σ
      induction σ with
      | leaf x =>
        intro hx; rw [Vtree.vars_leaf, List.mem_singleton] at hx; subst hx; exact ⟨[], rfl⟩
      | node l r ihl ihr =>
        intro hx; rw [Vtree.vars_node, List.mem_append] at hx
        rcases hx with hl | hr
        · obtain ⟨p, hp⟩ := ihl hl; exact ⟨false :: p, hp⟩
        · obtain ⟨p, hp⟩ := ihr hr; exact ⟨true :: p, hp⟩
    obtain ⟨p, hp⟩ := hrec τ hv
    exact ⟨⟨p, by rw [Vtree.mem_validPos_iff]; exact Option.isSome_iff_exists.mpr ⟨_, hp⟩⟩, hp⟩
  have hadj_parent : ∀ (q : {p : List Bool // p ∈ τ.ValidPos}), q.1 ≠ [] →
      τ.toGraph.Adj (vtreeParentPos q) q := by
    intro q hne
    rw [Vtree.toGraph_adj]
    have hdrop : (vtreeParentPos q).1 ++ [q.1.getLast hne] = q.1 :=
      List.dropLast_append_getLast hne
    cases hb : q.1.getLast hne
    · exact .inl (hb ▸ hdrop).symm
    · exact .inr (.inl (hb ▸ hdrop).symm)
  have union_preconn : ∀ {A B : Set I₀},
      (T.induce A).Preconnected → (T.induce B).Preconnected → (A ∩ B).Nonempty →
      (T.induce (A ∪ B)).Preconnected := by
    intro A B hA hB ⟨t₀, htA, htB⟩
    let φA : T.induce A →g T.induce (A ∪ B) :=
      { toFun := fun z ↦ ⟨z.1, .inl z.2⟩, map_rel' := id }
    let φB : T.induce B →g T.induce (A ∪ B) :=
      { toFun := fun z ↦ ⟨z.1, .inr z.2⟩, map_rel' := id }
    have to_t₀ : ∀ z : (A ∪ B : Set I₀), (T.induce (A ∪ B)).Reachable ⟨t₀, .inl htA⟩ z := by
      rintro ⟨s, hs | hs⟩
      · obtain ⟨p⟩ := hA ⟨t₀, htA⟩ ⟨s, hs⟩; exact ⟨p.map φA⟩
      · obtain ⟨p⟩ := hB ⟨t₀, htB⟩ ⟨s, hs⟩; exact ⟨p.map φB⟩
    exact fun x y ↦ (to_t₀ x).symm.trans (to_t₀ y)
  have hcov_edge : ∀ ⦃x y : (V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D⦄,
      (tseitinCNF D).incidenceGraph.Adj x y → ∃ t : I₀, x ∈ b' t ∧ y ∈ b' t := by
    have hdir : ∀ (u : V ⊕ Fin D.numGates) (idx : TseitinClauseIdx D),
        u ∈ ((tseitinCNF D).clauses idx).clauseVars →
        ∃ t : I₀, Sum.inl u ∈ b' t ∧ Sum.inr idx ∈ b' t := by
      intro u idx hu
      cases idx with
      | none =>
        rw [tseitinCNF_clauses_none, BoolClause.mem_clauseVars_iff] at hu
        rcases hu with ⟨ℓ, hℓ, rfl⟩
        rw [Finset.mem_singleton] at hℓ; subst hℓ
        obtain ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex (lam D.output)
        exact ⟨t, .inl ht, ht⟩
      | some idx' =>
        rcases idx' with ⟨g, j⟩
        have hC_mem : (tseitinCNF D).clauses (some ⟨g, j⟩) ∈ tseitinGateClauses D g := by
          rw [tseitinCNF_clauses_some]; exact List.getElem_mem j.isLt
        obtain ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex (lam g)
        rcases mem_clauseVars_tseitinGateClauses D g hC_mem hu with
          rfl | ⟨v, pos, hlit, rfl⟩ | ⟨g₁, g₂, hand, rfl | rfl⟩ | ⟨g₁, g₂, hor, rfl | rfl⟩
        · exact ⟨t, .inl ht, ht⟩
        · exact ⟨t, ⟨lam g, ht, hcomp.1 g v pos hlit⟩, ht⟩
        · rcases (hcomp.2.2 g g₁ g₂ hand).2 with ⟨heq₁, _⟩ | ⟨heq₁, _⟩
          · have hne : (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 ≠ [] := by rw [heq₁]; simp
            have hpar : vtreeParentPos (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩) = lam g :=
              Subtype.ext (by dsimp [vtreeParentPos]; rw [heq₁]; simp)
            exact ⟨t, .inr ⟨hne, hpar ▸ ht⟩, ht⟩
          · have hne : (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩).1 ≠ [] := by rw [heq₁]; simp
            have hpar : vtreeParentPos (lam ⟨g₁.1, Nat.lt_trans g₁.2 g.2⟩) = lam g :=
              Subtype.ext (by dsimp [vtreeParentPos]; rw [heq₁]; simp)
            exact ⟨t, .inr ⟨hne, hpar ▸ ht⟩, ht⟩
        · rcases (hcomp.2.2 g g₁ g₂ hand).2 with ⟨_, heq₂⟩ | ⟨_, heq₂⟩
          · have hne : (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1 ≠ [] := by rw [heq₂]; simp
            have hpar : vtreeParentPos (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) = lam g :=
              Subtype.ext (by dsimp [vtreeParentPos]; rw [heq₂]; simp)
            exact ⟨t, .inr ⟨hne, hpar ▸ ht⟩, ht⟩
          · have hne : (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩).1 ≠ [] := by rw [heq₂]; simp
            have hpar : vtreeParentPos (lam ⟨g₂.1, Nat.lt_trans g₂.2 g.2⟩) = lam g :=
              Subtype.ext (by dsimp [vtreeParentPos]; rw [heq₂]; simp)
            exact ⟨t, .inr ⟨hne, hpar ▸ ht⟩, ht⟩
        · have heq := (hcomp.2.1 g g₁ g₂ hor).1
          exact ⟨t, .inl (heq ▸ ht), ht⟩
        · have heq := (hcomp.2.1 g g₁ g₂ hor).2
          exact ⟨t, .inl (heq ▸ ht), ht⟩
    intro x y hadj
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact (CNFFormula.incidenceGraph_adj_inl_inl (tseitinCNF D) _ _ hadj).elim
      | inr idx =>
        rw [CNFFormula.incidenceGraph_adj_inl_inr, ← BoolClause.mem_clauseVars_iff] at hadj
        exact hdir u idx hadj
    | inr idx =>
      cases y with
      | inl u =>
        rw [CNFFormula.incidenceGraph_adj_inr_inl, ← BoolClause.mem_clauseVars_iff] at hadj
        obtain ⟨t, hu, hi⟩ := hdir u idx hadj; exact ⟨t, hi, hu⟩
      | inr _ => exact (CNFFormula.incidenceGraph_adj_inr_inr (tseitinCNF D) _ _ hadj).elim
  refine ⟨b', ⟨hTD.1.isTree, ?_, hcov_edge, ?_⟩, ?_, ?_, fun _ _ ↦ Iff.rfl⟩
  · ext x; simp only [Set.mem_iUnion, tseitinActiveVerts, Set.mem_ofPred_eq]
    cases x with
    | inl u =>
      cases u with
      | inl v =>
        dsimp only
        constructor
        · rintro ⟨t, q, _, hsub⟩
          rw [Vtree.mem_varSet_iff]
          have := Vtree.posVars_subset_of_prefix (τ := τ) (List.nil_prefix (l := q.1))
          rw [Vtree.posVars_nil, Vtree.posVars_of_subtreeAt hsub] at this; exact this (by simp)
        · intro hv
          obtain ⟨q, hq⟩ := hex_leaf_pos v hv
          obtain ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex q
          exact ⟨t, q, ht, hq⟩
      | inr g =>
        simp only [iff_true]
        obtain ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex (lam g)
        exact ⟨t, .inl ht⟩
    | inr idx =>
      simp only [iff_true]
      cases idx with
      | none =>
        obtain ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex (lam D.output); exact ⟨t, ht⟩
      | some idx' =>
        obtain ⟨t, ht⟩ := hTD.1.exists_mem_of_vertex (lam idx'.1); exact ⟨t, ht⟩
  · intro x hx
    cases x with
    | inl u =>
      cases u with
      | inl v =>
        obtain ⟨q, hq⟩ := hex_leaf_pos v hx
        have hset : {t : I₀ | Sum.inl (.inl v) ∈ b' t} = {t : I₀ | q ∈ b t} := by
          ext t
          simp only [Set.mem_ofPred_eq, b']
          exact ⟨fun ⟨q', hq't, hq'sub⟩ ↦
              (Subtype.ext (vtree_leaf_pos_unique_of_valid hτ hq'sub hq) ▸ hq't),
            fun hqt ↦ ⟨q, hqt, hq⟩⟩
        rw [hset]; exact hTD.1.preconnected_fiber q
      | inr g =>
        by_cases hnil : (lam g).1 = []
        · have hset : {t : I₀ | Sum.inl (.inr g) ∈ b' t} = {t : I₀ | lam g ∈ b t} := by
            ext t; simp [b', hnil]
          rw [hset]; exact hTD.1.preconnected_fiber (lam g)
        · have hset : {t : I₀ | Sum.inl (.inr g) ∈ b' t} =
              {t : I₀ | lam g ∈ b t} ∪ {t : I₀ | vtreeParentPos (lam g) ∈ b t} := by
            ext t; simp [b', hnil]
          rw [hset]
          obtain ⟨t₀, hpar, hself⟩ := hTD.1.exists_bag_of_adj (hadj_parent (lam g) hnil)
          exact union_preconn (hTD.1.preconnected_fiber (lam g))
            (hTD.1.preconnected_fiber (vtreeParentPos (lam g))) ⟨t₀, hself, hpar⟩
    | inr idx =>
      cases idx with
      | none => exact hTD.1.preconnected_fiber (lam D.output)
      | some idx' => exact hTD.1.preconnected_fiber (lam idx'.1)
  · intro t
    have hbt_fin : (b t).Finite := (hTD.2 t).1
    let bt : Finset {p : List Bool // p ∈ τ.ValidPos} := hbt_fin.toFinset
    have hbt_card : bt.card ≤ w + 1 := by
      have := (hTD.2 t).2; rwa [← Set.ncard_coe_finset, hbt_fin.coe_toFinset]
    let leafPart : {p : List Bool // p ∈ τ.ValidPos} →
        Finset ((V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D) := fun q ↦
      match τ.subtreeAt q.1 with
      | some (.leaf v) => {.inl (.inl v)}
      | _ => ∅
    let gatesAt : {p : List Bool // p ∈ τ.ValidPos} → Finset (Fin D.numGates) := fun q ↦
      Finset.univ.filter fun g ↦ lam g = q
    have hgatesAt_le : ∀ q, (gatesAt q).card ≤ h := fun q ↦
      (D.card_fiber_le_sdnnfWidth τ lam q).trans hwidth
    let gatesAtPos : List Bool → Finset (Fin D.numGates) := fun p ↦
      if hp : p ∈ τ.ValidPos then gatesAt ⟨p, hp⟩ else ∅
    have hgatesAtPos_le : ∀ p, (gatesAtPos p).card ≤ h := by
      intro p; dsimp only [gatesAtPos]; split_ifs with hp
      · exact hgatesAt_le ⟨p, hp⟩
      · simp
    let gatePart : {p : List Bool // p ∈ τ.ValidPos} →
        Finset ((V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D) := fun q ↦
      ((gatesAt q ∪ gatesAtPos (q.1 ++ [false]) ∪ gatesAtPos (q.1 ++ [true])).image
        (fun g ↦ Sum.inl (.inr g)))
    let clausePart : {p : List Bool // p ∈ τ.ValidPos} →
        Finset ((V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D) := fun q ↦
      (gatesAt q).biUnion fun g ↦
        (Finset.univ : Finset (Fin (tseitinGateClauses D g).length)).image
          fun j ↦ Sum.inr (some ⟨g, j⟩)
    let contrib : {p : List Bool // p ∈ τ.ValidPos} →
        Finset ((V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D) := fun q ↦
      leafPart q ∪ gatePart q ∪ clausePart q
    have hcontrib_card : ∀ q, (contrib q).card ≤ 6 * h + 1 := by
      intro q
      have h1 : (leafPart q).card ≤ 1 := by
        dsimp only [leafPart]; cases τ.subtreeAt q.1 with
        | none => simp
        | some σ => cases σ <;> simp
      have h2 : (gatePart q).card ≤ 3 * h := by
        refine Finset.card_image_le.trans ?_
        have := Finset.card_union_le (gatesAt q ∪ gatesAtPos (q.1 ++ [false]))
          (gatesAtPos (q.1 ++ [true]))
        have := Finset.card_union_le (gatesAt q) (gatesAtPos (q.1 ++ [false]))
        have := hgatesAt_le q; have := hgatesAtPos_le (q.1 ++ [false])
        have := hgatesAtPos_le (q.1 ++ [true]); omega
      have h3 : (clausePart q).card ≤ 3 * h := by
        refine Finset.card_biUnion_le.trans ?_
        have hsum : ∑ g ∈ gatesAt q,
            ((Finset.univ : Finset (Fin (tseitinGateClauses D g).length)).image
              fun j ↦ (Sum.inr (some ⟨g, j⟩) :
                (V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D)).card ≤
            ∑ _g ∈ gatesAt q, 3 :=
          Finset.sum_le_sum fun g _ ↦
            Finset.card_image_le.trans (by simpa using length_tseitinGateClauses_le D g)
        refine hsum.trans ?_
        rw [Finset.sum_const, smul_eq_mul]
        have := hgatesAt_le q; omega
      have hu1 := Finset.card_union_le (leafPart q ∪ gatePart q) (clausePart q)
      have hu2 := Finset.card_union_le (leafPart q) (gatePart q)
      dsimp only [contrib]; omega
    let S : Finset ((V ⊕ Fin D.numGates) ⊕ TseitinClauseIdx D) :=
      insert (.inr none) (bt.biUnion contrib)
    have hS_sub : b' t ⊆ (S : Set _) := by
      intro x hx
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_biUnion]
      cases x with
      | inl u =>
        cases u with
        | inl v =>
          rcases hx with ⟨q, hqt, hsub⟩
          refine .inr ⟨q, hbt_fin.mem_toFinset.mpr hqt, ?_⟩
          rw [Finset.mem_union, Finset.mem_union]
          exact .inl (.inl (by simp [leafPart, hsub]))
        | inr g =>
          rcases hx with hgt | ⟨hne, hpar⟩
          · refine .inr ⟨lam g, hbt_fin.mem_toFinset.mpr hgt, ?_⟩
            rw [Finset.mem_union, Finset.mem_union]
            exact .inl (.inr (Finset.mem_image.mpr
              ⟨g, Finset.mem_union_left _ (Finset.mem_union_left _ (by simp [gatesAt])), rfl⟩))
          · refine .inr ⟨vtreeParentPos (lam g), hbt_fin.mem_toFinset.mpr hpar, ?_⟩
            rw [Finset.mem_union, Finset.mem_union]
            refine .inl (.inr (Finset.mem_image.mpr ⟨g, ?_, rfl⟩))
            have hdrop : (vtreeParentPos (lam g)).1 ++ [(lam g).1.getLast hne] = (lam g).1 :=
              List.dropLast_append_getLast hne
            cases hb : (lam g).1.getLast hne
            · have heq : (vtreeParentPos (lam g)).1 ++ [false] = (lam g).1 := hb ▸ hdrop
              have hval' : (vtreeParentPos (lam g)).1 ++ [false] ∈ τ.ValidPos := heq ▸ (lam g).2
              refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
              dsimp only [gatesAtPos]; simp only [hval', ↓reduceDIte, gatesAt, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Subtype.ext heq.symm
            · have heq : (vtreeParentPos (lam g)).1 ++ [true] = (lam g).1 := hb ▸ hdrop
              have hval' : (vtreeParentPos (lam g)).1 ++ [true] ∈ τ.ValidPos := heq ▸ (lam g).2
              refine Finset.mem_union_right _ ?_
              dsimp only [gatesAtPos]; simp only [hval', ↓reduceDIte, gatesAt, Finset.mem_filter,
                Finset.mem_univ, true_and]
              exact Subtype.ext heq.symm
      | inr idx =>
        cases idx with
        | none => exact .inl rfl
        | some idx' =>
          rcases idx' with ⟨g, j⟩
          refine .inr ⟨lam g, hbt_fin.mem_toFinset.mpr hx, ?_⟩
          rw [Finset.mem_union]
          refine .inr (Finset.mem_biUnion.mpr ⟨g, by simp [gatesAt], ?_⟩)
          exact Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
    have hS_card : S.card ≤ (w + 1) * (6 * h + 1) + 1 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have hbi : (bt.biUnion contrib).card ≤ (w + 1) * (6 * h + 1) := by
        refine Finset.card_biUnion_le.trans ?_
        refine (Finset.sum_le_sum fun q _ ↦ hcontrib_card q).trans ?_
        rw [Finset.sum_const, smul_eq_mul]
        exact Nat.mul_le_mul_right _ hbt_card
      omega
    exact ⟨S.finite_toSet.subset hS_sub,
      (Set.ncard_le_ncard hS_sub S.finite_toSet).trans (by rwa [Set.ncard_coe_finset])⟩
  · intro t hbt
    ext x; simp only [Set.mem_empty_iff_false, iff_false]
    cases x with
    | inl u =>
      cases u with
      | inl v => rintro ⟨q, hq, _⟩; rw [hbt] at hq; exact hq
      | inr g => rintro (hq | ⟨_, hq⟩) <;> rw [hbt] at hq <;> exact hq
    | inr idx =>
      cases idx with
      | none => intro hq; change lam D.output ∈ b t at hq; rw [hbt] at hq; exact hq
      | some idx' => intro hq; change lam idx'.1 ∈ b t at hq; rw [hbt] at hq; exact hq

end StepThree

/-! ### 2. Combined Step (1): `O(k · h)`-Treewidth Tseitin CNF Encoding (`§4.2`) -/

section CombinedEncoding

/-- **Combined Step (1) of Theorem 1 (`§4.2`)**:
Let `F : ConstraintSystem V I` be a finite constraint system whose constraints all have nonempty
scopes, admitting a width-`≤ k` tree decomposition of `F.incidenceGraph`. Suppose every constraint
`c : I` is `h`-slim for complete SDNNFs (`∀ c τ, τ.IsOver (F.scope c : Set V) →
HasCompleteSDNNFWidthLe (F.eval c) τ h`).

Then there exist circuits `D : I → NNFCircuit V` such that:
1. `familyTseitinCNF D` faithfully encodes `F` with functionally determined auxiliary variables:
   for all `α : V → Bool`, `(∃ β, (familyTseitinCNF D).satisfies (Sum.elim α β)) ↔ F.satisfies α`,
   and `β` is unique whenever it exists;
2. `(familyTseitinCNF D).incidenceGraph` admits a finite tree decomposition `(T, B)` on `Fin N`
   of width at most `(k + 1) * (12 * h + 4)` (bag size `≤ (k + 1) * (12 * h + 4) + 1`, i.e.,
   `O(k · h)`). -/
theorem exists_tseitinCNF_encoding_treewidth {V I I₀ : Type*} [Finite V] [Finite I] [Finite I₀]
    [DecidableEq V] [DecidableEq I] (F : ConstraintSystem V I)
    (hne : ∀ c : I, (F.scope c).Nonempty)
    {T₀ : SimpleGraph I₀} {b₀ : I₀ → Set (V ⊕ I)} {k h : ℕ}
    (hTD₀ : F.incidenceGraph.IsTreeDecompositionOfWidthLe T₀ b₀ k)
    (hslim : ∀ (c : I) (τ : Vtree V), τ.IsOver (F.scope c : Set V) →
      HasCompleteSDNNFWidthLe (F.eval c) τ h) :
    ∃ (D : I → NNFCircuit V) (N : ℕ) (T : SimpleGraph (Fin N))
      (B : Fin N → Set ((V ⊕ Σ c : I, Fin (D c).numGates) ⊕ Σ c : I, TseitinClauseIdx (D c))),
      (∀ (α : V → Bool) (β : (Σ c : I, Fin (D c).numGates) → Bool),
        (familyTseitinCNF D).satisfies (Sum.elim α β) ↔
          (F.satisfies α ∧ ∀ c g, β ⟨c, g⟩ = (D c).evalGate α g)) ∧
      (∀ α : V → Bool,
        (∃ β, (familyTseitinCNF D).satisfies (Sum.elim α β)) ↔ F.satisfies α) ∧
      (familyTseitinCNF D).incidenceGraph.IsTreeDecompositionOfWidthLe
        T B ((k + 1) * (12 * h + 4)) ∧
      (∀ c : I, ∃ (τc : Vtree V)
        (lamc : Fin (D c).numGates → {p : List Bool // p ∈ τc.ValidPos}),
        τc.IsValid ∧ (D c).sdnnfWidth τc lamc ≤ h) := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype I := Fintype.ofFinite I
  obtain ⟨N, T, b, τ, bc, hTD_F, hτ_over, hbc_TD, hbc_empty, hbc_leaf⟩ :=
    exists_vtrees_and_td_of_td F hne hTD₀
  let D : I → NNFCircuit V := fun c ↦ Classical.choose (hslim c (τ c) (hτ_over c))
  let lam : ∀ c : I, Fin (D c).numGates → {p : List Bool // p ∈ (τ c).ValidPos} :=
    fun c ↦ Classical.choose (Classical.choose_spec (hslim c (τ c) (hτ_over c)))
  have hD_spec : ∀ c : I, (D c).IsCompleteStructuredBy (τ c) (lam c) ∧
      (D c).sdnnfWidth (τ c) (lam c) ≤ h ∧
      ∀ α : V → Bool, (D c).eval α = F.eval c α :=
    fun c ↦ Classical.choose_spec (Classical.choose_spec (hslim c (τ c) (hτ_over c)))
  let W := (V ⊕ Σ c : I, Fin (D c).numGates) ⊕ Σ c : I, TseitinClauseIdx (D c)
  let embC : ∀ c : I, ((V ⊕ Fin (D c).numGates) ⊕ TseitinClauseIdx (D c)) → W := fun c x ↦
    match x with
    | .inl (.inl v) => .inl (.inl v)
    | .inl (.inr g) => .inl (.inr ⟨c, g⟩)
    | .inr idx => .inr ⟨c, idx⟩
  have hembC_inj : ∀ c : I, Function.Injective (embC c) := by
    intro c x y hxy
    rcases x with (vx | gx) | ix <;> rcases y with (vy | gy) | iy <;>
      dsimp only [embC] at hxy <;> cases hxy <;> rfl
  have hstep3 : ∀ c : I,
      ∃ b' : Fin N → Set ((V ⊕ Fin (D c).numGates) ⊕ TseitinClauseIdx (D c)),
        IsTreeDecompositionOn (tseitinCNF (D c)).incidenceGraph
          (tseitinActiveVerts (D c) (τ c)) T b' ∧
        (∀ t, (b' t).Finite ∧ (b' t).ncard ≤ (1 + 1) * (6 * h + 1) + 1) ∧
        (∀ t, bc c t = ∅ → b' t = ∅) ∧
        (∀ t v, Sum.inl (.inl v) ∈ b' t ↔ ∃ q ∈ bc c t, (τ c).subtreeAt q.1 = some (.leaf v)) :=
    fun c ↦ tseitinCNF_td_of_vtree_td (hτ_over c).1 (hD_spec c).1 (hD_spec c).2.1 (hbc_TD c)
  let bC : ∀ c : I, Fin N → Set ((V ⊕ Fin (D c).numGates) ⊕ TseitinClauseIdx (D c)) :=
    fun c ↦ Classical.choose (hstep3 c)
  have hbC_spec : ∀ c : I,
      IsTreeDecompositionOn (tseitinCNF (D c)).incidenceGraph
        (tseitinActiveVerts (D c) (τ c)) T (bC c) ∧
      (∀ t, (bC c t).Finite ∧ (bC c t).ncard ≤ (1 + 1) * (6 * h + 1) + 1) ∧
      (∀ t, bc c t = ∅ → bC c t = ∅) ∧
      (∀ t v, Sum.inl (.inl v) ∈ bC c t ↔ ∃ q ∈ bc c t, (τ c).subtreeAt q.1 = some (.leaf v)) :=
    fun c ↦ Classical.choose_spec (hstep3 c)
  let bBase : Fin N → Set W := fun t ↦ {x | ∃ v : V, x = .inl (.inl v) ∧ Sum.inl v ∈ b t}
  let VBase : Set W := {x | ∃ v : V, x = .inl (.inl v)}
  have hBase_TD : IsTreeDecompositionOn (⊥ : SimpleGraph W) VBase T bBase := by
    refine ⟨hTD_F.1.isTree, ?_, fun _ _ h ↦ h.elim, ?_⟩
    · ext x; simp only [Set.mem_iUnion, bBase, VBase, Set.mem_ofPred_eq]
      exact ⟨fun ⟨_, v, hx, _⟩ ↦ ⟨v, hx⟩,
        fun ⟨v, hx⟩ ↦ let ⟨t, ht⟩ := hTD_F.1.exists_mem_of_vertex (.inl v); ⟨t, v, hx, ht⟩⟩
    · rintro _ ⟨v, rfl⟩
      have hset : {t : Fin N | Sum.inl (.inl v) ∈ bBase t} = {t : Fin N | Sum.inl v ∈ b t} := by
        ext t; simp only [Set.mem_ofPred_eq, bBase]
        exact ⟨fun ⟨v', hv', hbt⟩ ↦ by injection hv' with h1; injection h1 with h2; exact h2 ▸ hbt,
          fun hbt ↦ ⟨v, rfl, hbt⟩⟩
      rw [hset]; exact hTD_F.1.preconnected_fiber (.inl v)
  let Gc : I → SimpleGraph W := fun c ↦
    (tseitinCNF (D c)).incidenceGraph.map (Function.Embedding.mk (embC c) (hembC_inj c))
  let Vc : I → Set W := fun c ↦ embC c '' tseitinActiveVerts (D c) (τ c)
  let Bc : I → Fin N → Set W := fun c t ↦ embC c '' bC c t
  have hGc_TD : ∀ c : I, IsTreeDecompositionOn (Gc c) (Vc c) T (Bc c) := by
    intro c
    have h := (hbC_spec c).1
    refine ⟨h.1, ?_, ?_, ?_⟩
    · rw [← Set.image_iUnion, h.2.1]
    · rintro x y ⟨_, u, v, hadj, rfl, rfl⟩
      obtain ⟨t, hu, hv⟩ := h.2.2.1 hadj
      exact ⟨t, ⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
    · rintro _ ⟨u, hu, rfl⟩
      have hset : {t : Fin N | embC c u ∈ Bc c t} = {t : Fin N | u ∈ bC c t} := by
        ext t; simp [Bc, (hembC_inj c).eq_iff]
      rw [hset]; exact h.2.2.2 u hu
  have hsub_base : ∀ (c : I) (t : Fin N) (x : W),
      x ∈ Bc c t → x ∈ VBase → x ∈ bBase t := by
    rintro c t _ ⟨u, hu, rfl⟩ ⟨v, hveq⟩
    rcases u with (v' | _) | _ <;> dsimp only [embC] at hveq <;> cases hveq
    obtain ⟨q, hq, hsub⟩ := ((hbC_spec c).2.2.2 t v).mp hu
    exact ⟨v, rfl, hbc_leaf c t q v hq hsub⟩
  have hfold : ∀ S : Finset I,
      IsTreeDecompositionOn (S.sup Gc) (VBase ∪ ⋃ c ∈ S, Vc c) T
        (fun t ↦ bBase t ∪ ⋃ c ∈ S, Bc c t) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sup_empty, Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty,
        Set.union_empty]
      exact hBase_TD
    | @insert c S hnot ih =>
      rw [Finset.sup_insert]
      have hV_eq : VBase ∪ ⋃ c' ∈ insert c S, Vc c' = Vc c ∪ (VBase ∪ ⋃ c' ∈ S, Vc c') := by
        rw [Finset.set_biUnion_insert, Set.union_left_comm]
      have hB_eq : (fun t ↦ bBase t ∪ ⋃ c' ∈ insert c S, Bc c' t) =
          (fun t ↦ Bc c t ∪ (bBase t ∪ ⋃ c' ∈ S, Bc c' t)) := by
        funext t; rw [Finset.set_biUnion_insert, Set.union_left_comm]
      rw [hV_eq, hB_eq]
      refine mergeTD (hGc_TD c) ih fun t x ⟨hxBc, hxVc, hxPrev⟩ ↦ ?_
      have hxVBase : x ∈ VBase := by
        rcases hxVc with ⟨u, _, rfl⟩
        rcases u with (v | g) | idx
        · exact ⟨v, rfl⟩
        · exfalso
          rcases hxPrev with ⟨v, hv⟩ | hxS
          · dsimp only [embC] at hv; cases hv
          · simp only [Set.mem_iUnion] at hxS
            rcases hxS with ⟨c', hc'S, u', _, hu'⟩
            rcases u' with (_ | g') | _ <;> dsimp only [embC] at hu' <;> cases hu'
            exact hnot hc'S
        · exfalso
          rcases hxPrev with ⟨v, hv⟩ | hxS
          · dsimp only [embC] at hv; cases hv
          · simp only [Set.mem_iUnion] at hxS
            rcases hxS with ⟨c', hc'S, u', _, hu'⟩
            rcases u' with (_ | _) | idx' <;> dsimp only [embC] at hu' <;> cases hu'
            exact hnot hc'S
      exact ⟨.inl (hsub_base c t x hxBc hxVBase), hxVc, hxPrev⟩
  let B : Fin N → Set W := fun t ↦ bBase t ∪ ⋃ c : I, Bc c t
  have hfull_merge := hfold Finset.univ
  have hU_univ : VBase ∪ ⋃ c ∈ (Finset.univ : Finset I), Vc c = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and, Set.mem_univ,
      iff_true]
    rcases x with (v | ⟨c, g⟩) | ⟨c, idx⟩
    · exact Or.inl ⟨v, rfl⟩
    · exact Or.inr ⟨c, .inl (.inr g), trivial, rfl⟩
    · exact Or.inr ⟨c, .inr idx, trivial, rfl⟩
  have hB_eq : (fun t ↦ bBase t ∪ ⋃ c ∈ (Finset.univ : Finset I), Bc c t) = B := by
    funext t; ext x; simp [B]
  rw [hU_univ, hB_eq, isTreeDecompositionOn_univ_iff] at hfull_merge
  have hle_graph : (familyTseitinCNF D).incidenceGraph ≤ Finset.univ.sup Gc := by
    intro x y hadj
    have hdir : ∀ (u : V ⊕ Σ c : I, Fin (D c).numGates) (c : I) (idx : TseitinClauseIdx (D c)),
        u ∈ ((familyTseitinCNF D).clauses ⟨c, idx⟩).clauseVars →
        (Finset.univ.sup Gc).Adj (.inl u) (.inr ⟨c, idx⟩) := by
      intro u c idx hu
      rw [familyTseitinCNF_def, BoolClause.mem_clauseVars_iff] at hu
      rcases hu with ⟨ℓ', hℓ', rfl⟩
      rw [Finset.mem_image] at hℓ'
      rcases hℓ' with ⟨ℓ, hℓ, rfl⟩
      have hadj_c : (tseitinCNF (D c)).incidenceGraph.Adj (.inl ℓ.var) (.inr idx) :=
        (CNFFormula.incidenceGraph_adj_inl_inr _ _ _).mpr ⟨ℓ, hℓ, rfl⟩
      have hGc_adj : (Gc c).Adj (.inl (BoolLit.mapVar (Sum.map id (fun g ↦ ⟨c, g⟩)) ℓ).var)
          (.inr ⟨c, idx⟩) := by
        refine ⟨by simp, .inl ℓ.var, .inr idx, hadj_c, ?_, rfl⟩
        rw [BoolLit.var_mapVar]
        cases ℓ.var <;> rfl
      exact (Finset.le_sup (f := Gc) (Finset.mem_univ c)) hGc_adj
    cases x with
    | inl u =>
      cases y with
      | inl _ => exact (CNFFormula.incidenceGraph_adj_inl_inl (familyTseitinCNF D) _ _ hadj).elim
      | inr p =>
        rcases p with ⟨c, idx⟩
        rw [CNFFormula.incidenceGraph_adj_inl_inr, ← BoolClause.mem_clauseVars_iff] at hadj
        exact hdir u c idx hadj
    | inr p =>
      rcases p with ⟨c, idx⟩
      cases y with
      | inl u =>
        rw [CNFFormula.incidenceGraph_adj_inr_inl, ← BoolClause.mem_clauseVars_iff] at hadj
        exact (hdir u c idx hadj).symm
      | inr _ => exact (CNFFormula.incidenceGraph_adj_inr_inr (familyTseitinCNF D) _ _ hadj).elim
  have hB_TD : (familyTseitinCNF D).incidenceGraph.IsTreeDecomposition T B :=
    ⟨hfull_merge.isTree, hfull_merge.2.1,
      fun _ _ hadj ↦ hfull_merge.exists_bag_of_adj (hle_graph hadj),
      hfull_merge.preconnected_fiber⟩
  have hB_width : ∀ t : Fin N, (B t).Finite ∧ (B t).ncard ≤ (k + 1) * (12 * h + 4) + 1 := by
    intro t
    have hbt_fin : (b t).Finite := (hTD_F.2 t).1
    have hbt_card : (b t).ncard ≤ k + 1 := (hTD_F.2 t).2
    let activeC : Finset I := Finset.univ.filter fun c ↦ Sum.inr c ∈ b t
    have hactive_card : activeC.card ≤ k + 1 := by
      have hinj : (Sum.inr '' (activeC : Set I)) ⊆ b t := by
        rintro _ ⟨c, hc, rfl⟩
        exact (Finset.mem_filter.mp (Finset.mem_coe.mp hc)).2
      have h1 : activeC.card = ((Sum.inr (α := V)) '' (activeC : Set I)).ncard := by
        rw [Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset]
      rw [h1]
      exact (Set.ncard_le_ncard hinj hbt_fin).trans hbt_card
    have hbBase_fin : (bBase t).Finite := by
      have hsub : bBase t ⊆ (fun x : V ⊕ I ↦ match x with
          | .inl v => (Sum.inl (.inl v) : W)
          | .inr c => Sum.inr ⟨c, none⟩) '' b t := by
        rintro _ ⟨v, rfl, hv⟩; exact ⟨.inl v, hv, rfl⟩
      exact (hbt_fin.image _).subset hsub
    have hbBase_card : (bBase t).ncard ≤ k + 1 := by
      have hsub : bBase t ⊆ (fun x : V ⊕ I ↦ match x with
          | .inl v => (Sum.inl (.inl v) : W)
          | .inr c => Sum.inr ⟨c, none⟩) '' b t := by
        rintro _ ⟨v, rfl, hv⟩; exact ⟨.inl v, hv, rfl⟩
      exact ((Set.ncard_le_ncard hsub (hbt_fin.image _)).trans (Set.ncard_image_le hbt_fin)).trans
        hbt_card
    have hU_eq : (⋃ c : I, Bc c t) = ⋃ c ∈ activeC, Bc c t := by
      ext x; simp only [Set.mem_iUnion, activeC, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun ⟨c, hxc⟩ ↦ ⟨c, ?_, hxc⟩, fun ⟨c, _, hxc⟩ ↦ ⟨c, hxc⟩⟩
      by_contra hnc
      have hemp : bC c t = ∅ := (hbC_spec c).2.2.1 t (hbc_empty c t hnc)
      simp [Bc, hemp] at hxc
    have hBc_fin : ∀ c : I, (Bc c t).Finite := fun c ↦ ((hbC_spec c).2.1 t).1.image (embC c)
    have hBc_card : ∀ c : I, (Bc c t).ncard ≤ 12 * h + 3 := fun c ↦
      (Set.ncard_image_le ((hbC_spec c).2.1 t).1).trans
        (((hbC_spec c).2.1 t).2.trans (by omega))
    have hU_fin : (⋃ c : I, Bc c t).Finite := by
      rw [hU_eq]; exact activeC.finite_toSet.biUnion fun c _ ↦ hBc_fin c
    have hU_card : (⋃ c : I, Bc c t).ncard ≤ (k + 1) * (12 * h + 3) := by
      rw [hU_eq]
      have hbi : ∀ S : Finset I,
          (⋃ c ∈ S, Bc c t).Finite ∧ (⋃ c ∈ S, Bc c t).ncard ≤ S.card * (12 * h + 3) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | @insert c S hnot ih =>
          rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hnot, Nat.succ_mul]
          refine ⟨(hBc_fin c).union ih.1, (Set.ncard_union_le _ _).trans ?_⟩
          have := hBc_card c; have := ih.2; omega
      exact (hbi activeC).2.trans (Nat.mul_le_mul_right _ hactive_card)
    refine ⟨hbBase_fin.union hU_fin, (Set.ncard_union_le _ _).trans ?_⟩
    have hmul : (k + 1) + (k + 1) * (12 * h + 3) = (k + 1) * (12 * h + 4) := by ring
    omega
  refine ⟨D, N, T, B, ?_, ?_, ⟨hB_TD, hB_width⟩,
    fun c ↦ ⟨τ c, lam c, (hτ_over c).1, (hD_spec c).2.1⟩⟩
  · intro α β
    rw [familyTseitinCNF_satisfies_iff, ConstraintSystem.satisfies_iff]
    simp_rw [(hD_spec _).2.2]
    exact ⟨fun h ↦ ⟨fun c ↦ (h c).1, fun c g ↦ (h c).2 g⟩, fun ⟨h1, h2⟩ c ↦ ⟨h1 c, h2 c⟩⟩
  · intro α
    rw [exists_satisfies_familyTseitinCNF_iff, ConstraintSystem.satisfies_iff]
    simp_rw [(hD_spec _).2.2]

end CombinedEncoding

/-! ### 3. Concrete Nontrivial Witness -/

section Witnesses

/-- Concrete witness for `tseitinCNF_td_of_vtree_td` on `xorSDNNF2` over `xorVtree2`:
`xorVtree2.toGraph` is a 3-vertex tree (width `≤ 1`), and `xorSDNNF2` has complete SDNNF width `3`,
so `(tseitinCNF xorSDNNF2).incidenceGraph` admits a tree decomposition on `Fin 2` with bag size at
most `2 * (6 * 3 + 1) + 1 = 39`. -/
theorem tseitinCNF_xorSDNNF2_treewidth_witness :
    let T : SimpleGraph (Fin 2) := SimpleGraph.fromEdgeSet {s(0, 1)}
    ∃ b' : Fin 2 → Set ((Fin 2 ⊕ Fin xorSDNNF2.numGates) ⊕ TseitinClauseIdx xorSDNNF2),
      (tseitinCNF xorSDNNF2).incidenceGraph.IsTreeDecomposition T b' ∧
      (∀ t : Fin 2, (b' t).Finite ∧ (b' t).ncard ≤ 39) := by
  intro T
  have hT_tree : T.IsTree := by
    have hadj01 : T.Adj 0 1 := by simp [T]
    refine ⟨(SimpleGraph.connected_iff T).mpr ⟨fun a b ↦ ?_, ⟨0⟩⟩, ?_⟩
    · fin_cases a <;> fin_cases b
      · exact .refl _
      · exact hadj01.reachable
      · exact hadj01.symm.reachable
      · exact .refl _
    · refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun i : Fin 2 ↦ i.val) ?_
      intro v u w hvu hvw hu hv
      fin_cases v <;> fin_cases u <;> fin_cases w <;> simp_all [T]
  let pRoot : {p : List Bool // p ∈ xorVtree2.ValidPos} := ⟨[], by simp⟩
  let pL : {p : List Bool // p ∈ xorVtree2.ValidPos} := ⟨[false], xorVtree2_mem_validPos_false⟩
  let pR : {p : List Bool // p ∈ xorVtree2.ValidPos} := ⟨[true], xorVtree2_mem_validPos_true⟩
  let bV : Fin 2 → Set {p : List Bool // p ∈ xorVtree2.ValidPos} := fun i ↦
    if i = 0 then {pRoot, pL} else {pRoot, pR}
  have hall_pos : ∀ q : {p : List Bool // p ∈ xorVtree2.ValidPos},
      q = pRoot ∨ q = pL ∨ q = pR := by
    rintro ⟨p, hp⟩
    cases p with
    | nil => exact .inl rfl
    | cons a rest =>
      cases a <;> cases rest
      · exact .inr (.inl rfl)
      · exact (xorVtree2_not_mem_validPos_false_cons _ _ hp).elim
      · exact .inr (.inr rfl)
      · exact (xorVtree2_not_mem_validPos_true_cons _ _ hp).elim
  have hbV_TD : xorVtree2.toGraph.IsTreeDecompositionOfWidthLe T bV 1 := by
    refine ⟨⟨hT_tree, ?_, ?_, ?_⟩, fun t ↦ ?_⟩
    · ext q; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases hall_pos q with rfl | rfl | rfl
      · exact ⟨0, by simp [bV]⟩
      · exact ⟨0, by simp [bV]⟩
      · exact ⟨1, by simp [bV]⟩
    · intro q₁ q₂ hadj
      rcases hall_pos q₁ with rfl | rfl | rfl <;> rcases hall_pos q₂ with rfl | rfl | rfl <;>
        rw [Vtree.toGraph_adj] at hadj
      · simp [pRoot] at hadj
      · exact ⟨0, by simp [bV], by simp [bV]⟩
      · exact ⟨1, by simp [bV], by simp [bV]⟩
      · exact ⟨0, by simp [bV], by simp [bV]⟩
      · simp [pL] at hadj
      · simp [pL, pR] at hadj
      · exact ⟨1, by simp [bV], by simp [bV]⟩
      · simp [pL, pR] at hadj
      · simp [pR] at hadj
    · intro q
      rcases hall_pos q with rfl | rfl | rfl
      · have hset : {t : Fin 2 | pRoot ∈ bV t} = Set.univ := by
          ext t; fin_cases t <;> simp [bV]
        rw [hset]; intro ⟨a, _⟩ ⟨b, _⟩
        have hadj01 : (T.induce Set.univ).Adj ⟨0, trivial⟩ ⟨1, trivial⟩ := by simp [T]
        fin_cases a <;> fin_cases b
        · exact .refl _
        · exact hadj01.reachable
        · exact hadj01.symm.reachable
        · exact .refl _
      · have hset : {t : Fin 2 | pL ∈ bV t} = {0} := by
          ext t; fin_cases t
          · simp [bV]
          · simp [bV, pRoot, pL, pR, Subtype.ext_iff]
        rw [hset]; rintro ⟨_, h1⟩ ⟨_, h2⟩
        simp only [Set.mem_singleton_iff] at h1 h2; subst h1; subst h2; exact .refl _
      · have hset : {t : Fin 2 | pR ∈ bV t} = {1} := by
          ext t; fin_cases t
          · simp [bV, pRoot, pL, pR, Subtype.ext_iff]
          · simp [bV]
        rw [hset]; rintro ⟨_, h1⟩ ⟨_, h2⟩
        simp only [Set.mem_singleton_iff] at h1 h2; subst h1; subst h2; exact .refl _
    · fin_cases t
      · have hfin : (bV 0).Finite := (Set.finite_singleton _).insert _
        exact ⟨hfin, (Set.ncard_insert_le _ _).trans (by simp)⟩
      · have hfin : (bV 1).Finite := (Set.finite_singleton _).insert _
        exact ⟨hfin, (Set.ncard_insert_le _ _).trans (by simp)⟩
  obtain ⟨hcomp, _, _, hwidth, _⟩ := xorSDNNF2_witness
  have hval : xorVtree2.IsValid := by rw [Vtree.isValid_iff]; decide
  obtain ⟨b', hTD', hcard', _, _⟩ :=
    tseitinCNF_td_of_vtree_td hval hcomp (le_of_eq hwidth) hbV_TD
  have hU_univ : tseitinActiveVerts xorSDNNF2 xorVtree2 = Set.univ := by
    ext x; simp only [tseitinActiveVerts, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rcases x with (v | _) | _
    · exact xorVtree2_mem_varSet v
    · trivial
    · trivial
  rw [hU_univ, isTreeDecompositionOn_univ_iff] at hTD'
  exact ⟨b', hTD', hcard'⟩

end Witnesses

end Papers.arxiv_2502_00434
