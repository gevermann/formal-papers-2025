module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frédéric Fauvet, Frédéric Menous, David
   Sauzin, "Explicit linearization of multi-dimensional germs and vector fields through Ecalle's
   tree expansions", arXiv:2507.13216, https://arxiv.org/abs/2507.13216v2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13216.PosetAutomorphisms
public import Papers.arxiv_2507_13216.CoarmouldPolys
import all Papers.arxiv_2507_13216.Defs
import all Papers.arxiv_2507_13216.TreeDefs

/-!
# Closed Formula for the Coarmould `D_F(a)` in Dimension `ν`

This module proves the closed-form vertex expansion `propClosedFormDF` (`eqDFGaj`) for the
coarmould `NForest.coarmould a F` as a sum over vertex labelings `j : NForest.Vertex F → Fin ν`
of `closedFormTermCoeff a F j • zShiftDeltaOp F.weight (fun r : F.roots ↦ j r.1)` normalized by
`(F.sym : ℂ)⁻¹`, proves the non-truncation soundness guard `closedFormTerm_nonneg_of_ne_zero`, and
connects the combinatorial symmetry factor `F.sym` to the poset automorphism group
`NForest.PosetAut F` via `sym_eq_card_posetAut`.

## Main declarations

- `closedFormTermCoeff`: vertex product of `gammaCoeff` and `a.aCoeff` for a labeling `j`.
- `closedFormTerm_nonneg_of_ne_zero`: non-negativity of `F.weight + pderivCount (j|_{R_F})` for
  every non-zero closed-form term.
- `sym_eq_card_posetAut`: equality `F.sym = Fintype.card (NForest.PosetAut F)`.
- `propClosedFormDF`: closed-form formula for `NForest.coarmould a F`.

## Source correspondence

Compiled source: `FMS_ArbolinMulti_2025_07_17.tex`.

- Appendix A (`L4897–5014`):
  `closedFormTermCoeff`, `closedFormTerm_nonneg_of_ne_zero`, `propClosedFormDF`,
  `sym_eq_card_posetAut`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2507_13216

public section

/-- Vertex product coefficient associated with a vertex labeling `j : NForest.Vertex F → Fin ν`
in the closed-form expansion of `NForest.coarmould a F`. Outside the non-negative shift locus of
`NForest.vertexLabel σ`, the factor vanishes (`a.aCoeff (j σ) (NForest.vertexLabel σ) = 0`). -/
noncomputable def closedFormTermCoeff {ν : ℕ} (a : NonlinPart ν) (F : NForest ν)
    (j : NForest.Vertex F → Fin ν) : ℂ :=
  ∏ σ : NForest.Vertex F,
    if _ : (NForest.vertexLabel σ).isShiftNonneg (j σ) then
      (gammaCoeff (fun τ : NForest.directSuccs σ ↦ j τ.1)
        ((NForest.vertexLabel σ).shiftNat (j σ)) : ℂ) *
        a.aCoeff (j σ) (NForest.vertexLabel σ)
    else 0

/-- Definitional equation for `closedFormTermCoeff`. -/
theorem closedFormTermCoeff_def {ν : ℕ} (a : NonlinPart ν) (F : NForest ν)
    (j : NForest.Vertex F → Fin ν) :
    closedFormTermCoeff a F j =
      ∏ σ : NForest.Vertex F,
        if _ : (NForest.vertexLabel σ).isShiftNonneg (j σ) then
          (gammaCoeff (fun τ : NForest.directSuccs σ ↦ j τ.1)
            ((NForest.vertexLabel σ).shiftNat (j σ)) : ℂ) *
            a.aCoeff (j σ) (NForest.vertexLabel σ)
        else 0 := by
  unfold closedFormTermCoeff
  rfl

/-- On the empty forest `1`, `closedFormTermCoeff` equals `1`. -/
@[simp]
theorem closedFormTermCoeff_one {ν : ℕ} (a : NonlinPart ν)
    (j : NForest.Vertex (1 : NForest ν) → Fin ν) :
    closedFormTermCoeff a 1 j = 1 := by
  have hcard : Fintype.card (NForest.Vertex (1 : NForest ν)) = 0 := by
    rw [NForest.card_vertex, NForest.size_one]
  have : IsEmpty (NForest.Vertex (1 : NForest ν)) := Fintype.card_eq_zero_iff.mp hcard
  rw [closedFormTermCoeff_def, Finset.prod_eq_one]
  intro σ
  exact IsEmpty.elim inferInstance σ

/-- Combinatorial symmetry factor `F.sym` equals the cardinality of the poset automorphism
group `NForest.PosetAut F`. -/
theorem sym_eq_card_posetAut {ν : ℕ} (F : NForest ν) :
    F.sym = Fintype.card (NForest.PosetAut F) := by
  suffices h : ∀ (n : ℕ) (G : NForest ν), G.size ≤ n →
      G.sym = Fintype.card (NForest.PosetAut G) from
    h F.size F le_rfl
  intro n
  induction n with
  | zero =>
    intro G hG
    have hG1 : G = 1 := NForest.size_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hG)
    subst hG1
    rw [NForest.card_posetAut_one]
  | succ n ih =>
    intro G hG
    rw [NForest.sym.eq_1, NForest.card_posetAut_eq_prod]
    rw [Finset.prod_attach (s := G.trees.toFinset)
      (f := fun T ↦ (Multiset.count T G.trees).factorial *
        NForest.symTree T ^ Multiset.count T G.trees)]
    refine Finset.prod_congr rfl fun T hT ↦ ?_
    have hmem : T ∈ G.trees := Multiset.mem_toFinset.mp hT
    have hlt : T.children.size < G.size :=
      lt_of_lt_of_le (NForest.size_children_lt T) (NForest.size_mem_le hmem)
    have hih : T.children.sym = Fintype.card (NForest.PosetAut T.children) :=
      ih T.children (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hG))
    rw [NForest.symTree.eq_1, hih, ← NTree.card_posetAut_eq_children]

private theorem pderivCount_comp_equiv {ν : ℕ} {R₁ R₂ : Type*} [Fintype R₁] [Fintype R₂]
    (e : R₁ ≃ R₂) (f : R₂ → Fin ν) (k : Fin ν) :
    pderivCount (fun r : R₁ ↦ f (e r)) k = pderivCount f k := by
  rw [pderivCount_eq, pderivCount_eq]
  refine Finset.card_bij (fun r _ ↦ e r) ?_ ?_ ?_
  · intro r hr; simpa using hr
  · intro r₁ _ r₂ _ h; exact e.injective h
  · intro r₂ hr₂; exact ⟨e.symm r₂, by simpa using hr₂, by simp⟩

private theorem gammaCoeff_comp_equiv {ν : ℕ} {R₁ R₂ : Type*} [Fintype R₁] [Fintype R₂]
    (e : R₁ ≃ R₂) (f : R₂ → Fin ν) (m : Fin ν →₀ ℕ) :
    gammaCoeff (fun r : R₁ ↦ f (e r)) m = gammaCoeff f m := by
  rw [gammaCoeff_def, gammaCoeff_def]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [pderivCount_comp_equiv]

private theorem pderivCount_finset_coe {ν : ℕ} {α : Type*} (s : Finset α)
    (j : α → Fin ν) (k : Fin ν) :
    (pderivCount (fun r : s ↦ j r.1) k : ℤ) = ∑ r ∈ s, if j r = k then (1 : ℤ) else 0 := by
  classical
  rw [pderivCount_eq]
  have hcard : (Finset.univ.filter fun r : s ↦ j r.1 = k).card =
      (s.filter fun r ↦ j r = k).card := by
    refine Finset.card_bij (fun r _ ↦ r.1) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact ⟨r.2, hr⟩
    · intro r₁ _ r₂ _ h; exact Subtype.ext h
    · intro r hr
      simp only [Finset.mem_filter] at hr
      exact ⟨⟨r, hr.1⟩, by simp [hr.2], rfl⟩
  rw [hcard, Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  split_ifs <;> simp

private theorem mem_roots_or_exists_directSuccs {ν : ℕ} {F : NForest ν}
    (τ : NForest.Vertex F) :
    τ ∈ F.roots ∨ ∃ σ : NForest.Vertex F, τ ∈ NForest.directSuccs σ := by
  have hne : τ.path ≠ [] := NForest.vertex_path_ne_nil τ
  by_cases hlen : τ.path.length = 1
  · left
    exact NForest.mem_roots_iff_isMin.mpr (NForest.isMin_iff_path_length_eq_one.mpr hlen)
  · right
    have h2 : 2 ≤ τ.path.length := by
      have hpos : 0 < τ.path.length := List.length_pos_of_ne_nil hne
      omega
    let p : List ℕ := τ.path.dropLast
    let m : ℕ := τ.path.getLast hne
    have hsplit : p ++ [m] = τ.path := List.dropLast_append_getLast hne
    have hp_ne : p ≠ [] := by
      intro hp
      have hlen1 : τ.path.length = 1 := by rw [← hsplit, hp]; simp
      exact hlen hlen1
    have hvalid : ((F.subtreeAt? p).bind fun T ↦ T.subtreeAt? [m]).isSome = true := by
      rw [← NForest.subtreeAt?_append F hp_ne [m], hsplit]
      exact τ.valid
    have hp_valid : (F.subtreeAt? p).isSome = true := by
      cases hopt : F.subtreeAt? p with
      | none => rw [hopt] at hvalid; simp at hvalid
      | some T => rfl
    let σ : NForest.Vertex F := ⟨p, hp_valid⟩
    refine ⟨σ, ?_⟩
    rw [NForest.mem_directSuccs_iff_exists]
    have hsome : F.subtreeAt? p = some (NForest.vertexSubtree σ) := by
      rw [NForest.vertexSubtree_def]
      exact (Option.some_get hp_valid).symm
    have hTvalid : ((NForest.vertexSubtree σ).subtreeAt? [m]).isSome = true := by
      rw [hsome] at hvalid
      simpa using hvalid
    rw [NTree.subtreeAt?_cons] at hTvalid
    have hm : m < (NForest.vertexSubtree σ).children.sortedTrees.length := by
      cases hgetElem : (NForest.vertexSubtree σ).children.sortedTrees[m]? with
      | none => rw [hgetElem] at hTvalid; simp at hTvalid
      | some U => exact (List.getElem?_eq_some_iff.mp hgetElem).1
    exact ⟨⟨m, hm⟩, hsplit.symm⟩

private theorem disjoint_roots_directSuccs {ν : ℕ} {F : NForest ν} (σ : NForest.Vertex F) :
    Disjoint F.roots (NForest.directSuccs σ) := by
  rw [Finset.disjoint_left]
  intro r hr hsucc
  have h1 : r.path.length = 1 :=
    NForest.isMin_iff_path_length_eq_one.mp (NForest.mem_roots_iff_isMin.mp hr)
  rcases NForest.mem_directSuccs_iff_exists.mp hsucc with ⟨k, hk⟩
  have hne : σ.path ≠ [] := NForest.vertex_path_ne_nil σ
  have hpos : 0 < σ.path.length := List.length_pos_of_ne_nil hne
  have h2 : 2 ≤ r.path.length := by
    rw [hk]
    simp only [List.length_append, List.length_singleton]
    omega
  omega

private theorem pairwiseDisjoint_directSuccs {ν : ℕ} (F : NForest ν) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (NForest.Vertex F)) : Set (NForest.Vertex F))
      NForest.directSuccs := by
  intro σ₁ _ σ₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro τ h₁ h₂
  rcases NForest.mem_directSuccs_iff_exists.mp h₁ with ⟨k₁, hk₁⟩
  rcases NForest.mem_directSuccs_iff_exists.mp h₂ with ⟨k₂, hk₂⟩
  have heq : σ₁.path ++ [k₁.1] = σ₂.path ++ [k₂.1] := hk₁.symm.trans hk₂
  have hdrop : σ₁.path = σ₂.path := by
    have := congrArg List.dropLast heq
    simpa using this
  exact hne (by cases σ₁; cases σ₂; simp only at hdrop; subst hdrop; rfl)

private theorem sum_indicator_vertex_eq {ν : ℕ} (F : NForest ν)
    (j : NForest.Vertex F → Fin ν) (k : Fin ν) :
    (∑ σ : NForest.Vertex F, if j σ = k then (1 : ℤ) else 0) =
      (pderivCount (fun r : F.roots ↦ j r.1) k : ℤ) +
        ∑ σ : NForest.Vertex F,
          (pderivCount (fun τ : NForest.directSuccs σ ↦ j τ.1) k : ℤ) := by
  let S : Finset (NForest.Vertex F) :=
    (Finset.univ : Finset (NForest.Vertex F)).biUnion NForest.directSuccs
  have huniv : (Finset.univ : Finset (NForest.Vertex F)) = F.roots ∪ S := by
    ext τ
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_biUnion, true_and, true_iff, S]
    exact mem_roots_or_exists_directSuccs τ
  have hdisj : Disjoint F.roots S := by
    rw [Finset.disjoint_biUnion_right]
    intro σ _
    exact disjoint_roots_directSuccs σ
  calc
    (∑ σ : NForest.Vertex F, if j σ = k then (1 : ℤ) else 0)
        = ∑ σ ∈ F.roots ∪ S, if j σ = k then (1 : ℤ) else 0 := by rw [← huniv]
    _ = (∑ r ∈ F.roots, if j r = k then (1 : ℤ) else 0) +
          ∑ τ ∈ S, if j τ = k then (1 : ℤ) else 0 := Finset.sum_union hdisj
    _ = (pderivCount (fun r : F.roots ↦ j r.1) k : ℤ) +
          ∑ σ : NForest.Vertex F, ∑ τ ∈ NForest.directSuccs σ,
            if j τ = k then (1 : ℤ) else 0 := by
        rw [pderivCount_finset_coe, Finset.sum_biUnion (pairwiseDisjoint_directSuccs F)]
    _ = (pderivCount (fun r : F.roots ↦ j r.1) k : ℤ) +
          ∑ σ : NForest.Vertex F,
            (pderivCount (fun τ : NForest.directSuccs σ ↦ j τ.1) k : ℤ) := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [pderivCount_finset_coe]

/-- Whenever a closed-form term coefficient `closedFormTermCoeff a F j` is non-zero, the
exponent `F.weight + pderivCount (j|_{R_F})` is componentwise non-negative, ensuring that
`zShiftDeltaOp F.weight (fun r : F.roots ↦ j r.1)` is non-truncated on formal power series. -/
theorem closedFormTerm_nonneg_of_ne_zero {ν : ℕ} {a : NonlinPart ν} {F : NForest ν}
    {j : NForest.Vertex F → Fin ν} (hj : closedFormTermCoeff a F j ≠ 0) :
    ∀ k : Fin ν, 0 ≤ F.weight k + (pderivCount (fun r : F.roots ↦ j r.1) k : ℤ) := by
  rw [closedFormTermCoeff_def] at hj
  have hfac := Finset.prod_ne_zero_iff.mp hj
  intro k
  have hσ_nonneg : ∀ σ : NForest.Vertex F,
      0 ≤ (NForest.vertexLabel σ) k + (if j σ = k then (1 : ℤ) else 0) -
        (pderivCount (fun τ : NForest.directSuccs σ ↦ j τ.1) k : ℤ) := by
    intro σ
    have hσ := hfac σ (Finset.mem_univ σ)
    have hshift : (NForest.vertexLabel σ).isShiftNonneg (j σ) := by
      by_contra hnot
      rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h))] at hσ
      exact hσ rfl
    rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hshift))] at hσ
    have hgamma : gammaCoeff (fun τ : NForest.directSuccs σ ↦ j τ.1)
        ((NForest.vertexLabel σ).shiftNat (j σ)) ≠ 0 := by
      intro h0
      rw [h0] at hσ
      simp at hσ
    have hle : pderivCount (fun τ : NForest.directSuccs σ ↦ j τ.1) k ≤
        (NForest.vertexLabel σ).shiftNat (j σ) k := by
      by_contra hlt
      exact hgamma (gammaCoeff_eq_zero_of_lt (Nat.lt_of_not_le hlt))
    have hleZ : (pderivCount (fun τ : NForest.directSuccs σ ↦ j τ.1) k : ℤ) ≤
        ((NForest.vertexLabel σ).shiftNat (j σ) k : ℤ) := Int.ofNat_le.mpr hle
    rw [NIndex.shiftNat_apply_of_nonneg hshift, basisVec_apply] at hleZ
    have hbasis : (if k = j σ then (1 : ℤ) else 0) = if j σ = k then 1 else 0 := by
      split_ifs with h1 h2 h2
      · rfl
      · exact False.elim (h2 h1.symm)
      · exact False.elim (h1 h2.symm)
      · rfl
    rw [hbasis] at hleZ
    omega
  have hsum : 0 ≤ ∑ σ : NForest.Vertex F,
      ((NForest.vertexLabel σ) k + (if j σ = k then (1 : ℤ) else 0) -
        (pderivCount (fun τ : NForest.directSuccs σ ↦ j τ.1) k : ℤ)) :=
    Finset.sum_nonneg fun σ _ ↦ hσ_nonneg σ
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  have hw : (∑ σ : NForest.Vertex F, (NForest.vertexLabel σ) k) = F.weight k := by
    have := congrFun (NForest.weight_eq_sum_vertexLabel F).symm k
    simpa using this
  rw [hw, sum_indicator_vertex_eq F j k] at hsum
  omega

private theorem list_map_prod_eq_fin_prod {α M : Type*} [CommMonoid M]
    (l : List α) (f : α → M) :
    (l.map f).prod = ∏ r : Fin l.length, f l[r] := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih]
    symm
    simpa using Fin.prod_univ_succ (fun r : Fin (t.length + 1) ↦ f (a :: t)[r])

private theorem sym_eq_multFactor_mul_prod {ν : ℕ} (F : NForest ν) :
    F.sym = F.multFactor *
      ∏ r : Fin F.sortedTrees.length, (NForest.singleton F.sortedTrees[r]).sym := by
  rw [NForest.sym.eq_1]
  rw [Finset.prod_attach (s := F.trees.toFinset)
    (f := fun T ↦ (Multiset.count T F.trees).factorial *
      NForest.symTree T ^ Multiset.count T F.trees)]
  rw [Finset.prod_mul_distrib]
  have hmult : (∏ T ∈ F.trees.toFinset, (Multiset.count T F.trees).factorial) =
      F.multFactor := rfl
  rw [hmult]
  congr 1
  rw [← Finset.prod_multiset_map_count F.trees NForest.symTree]
  rw [← F.multiset_sortedTrees, Multiset.map_coe, Multiset.prod_coe, list_map_prod_eq_fin_prod]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [NForest.sym_singleton]

private theorem forestVertex_ext {ν : ℕ} {F : NForest ν} {u v : NForest.Vertex F}
    (h : u.path = v.path) : u = v := by
  cases u; cases v; simp only at h; subst h; rfl

private theorem treeVertex_ext {ν : ℕ} {T : NTree ν} {u v : NTree.Vertex T}
    (h : u.path = v.path) : u = v := by
  cases u; cases v; simp only at h; subst h; rfl

private theorem option_get_eq_of_eq {α : Type*} {o₁ o₂ : Option α} (h : o₁ = o₂)
    (h₁ : o₁.isSome = true) (h₂ : o₂.isSome = true) :
    o₁.get h₁ = o₂.get h₂ := by
  subst h; rfl

private theorem head_eq_zero_of_singleton {ν : ℕ} {T : NTree ν}
    {v : NForest.Vertex (NForest.singleton T)} {k : ℕ} {q : List ℕ}
    (hv : v.path = k :: q) : k = 0 := by
  have hvalid := v.valid
  rw [hv, NForest.valid_cons_iff, NForest.sortedTrees_singleton] at hvalid
  rcases hvalid with ⟨hk, _⟩
  simp only [List.length_singleton] at hk
  omega

private theorem vertexSubtree_singletonRoot {ν : ℕ} (T : NTree ν) :
    NForest.vertexSubtree (NForest.singletonRoot T) = T := by
  rw [NForest.vertexSubtree_def]
  have hopt : (NForest.singleton T).subtreeAt? (NForest.singletonRoot T).path = some T := by
    rw [NForest.path_singletonRoot, NForest.subtreeAt?_singleton_zero, NTree.subtreeAt?_nil]
  exact option_get_eq_of_eq hopt (NForest.singletonRoot T).valid rfl

private theorem vertexLabel_singletonRoot {ν : ℕ} (T : NTree ν) :
    NForest.vertexLabel (NForest.singletonRoot T) = T.rootLabel := by
  rw [NForest.vertexLabel_def, vertexSubtree_singletonRoot]

private theorem attach_subtreeAt?_cons_of_ne_nil {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    {p : List ℕ} (hp : p ≠ []) :
    (NTree.attach n G).subtreeAt? p = G.subtreeAt? p := by
  cases p with
  | nil => exact absurd rfl hp
  | cons i q => exact NForest.subtreeAt?_attach_cons n G i q

private noncomputable def attachEmbed {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ : NForest.Vertex G) :
    NForest.Vertex (NForest.singleton (NTree.attach n G)) :=
  ⟨0 :: σ.path, by
    rw [NForest.subtreeAt?_singleton_zero,
      attach_subtreeAt?_cons_of_ne_nil n G (NForest.vertex_path_ne_nil σ)]
    exact σ.valid⟩

private theorem attachEmbed_path {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ : NForest.Vertex G) :
    (attachEmbed n G σ).path = 0 :: σ.path := rfl

private theorem attachEmbed_injective {ν : ℕ} (n : NIndex ν) (G : NForest ν) :
    Function.Injective (attachEmbed n G) := by
  intro σ₁ σ₂ h
  apply forestVertex_ext
  have hp := congrArg NForest.Vertex.path h
  rw [attachEmbed_path, attachEmbed_path] at hp
  exact (List.cons.inj hp).2

private theorem vertexSubtree_attachEmbed {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ : NForest.Vertex G) :
    NForest.vertexSubtree (attachEmbed n G σ) = NForest.vertexSubtree σ := by
  rw [NForest.vertexSubtree_def, NForest.vertexSubtree_def]
  refine option_get_eq_of_eq ?_ _ _
  rw [attachEmbed_path, NForest.subtreeAt?_singleton_zero,
    attach_subtreeAt?_cons_of_ne_nil n G (NForest.vertex_path_ne_nil σ)]

private theorem vertexLabel_attachEmbed {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ : NForest.Vertex G) :
    NForest.vertexLabel (attachEmbed n G σ) = NForest.vertexLabel σ := by
  rw [NForest.vertexLabel_def, NForest.vertexLabel_def, vertexSubtree_attachEmbed]

private noncomputable def attachVertexEquiv {ν : ℕ} (n : NIndex ν) (G : NForest ν) :
    NForest.Vertex (NForest.singleton (NTree.attach n G)) ≃ Unit ⊕ NForest.Vertex G where
  toFun v :=
    if h1 : v.path.length = 1 then Sum.inl ()
    else Sum.inr ⟨v.path.tail, by
      have hne : v.path ≠ [] := NForest.vertex_path_ne_nil v
      have hk0 : v.path.head hne = 0 := head_eq_zero_of_singleton (List.cons_head_tail hne).symm
      have hv := v.valid
      rw [← List.cons_head_tail hne, hk0, NForest.subtreeAt?_singleton_zero] at hv
      have htail : v.path.tail ≠ [] := by
        intro ht
        have hlen := congrArg List.length (List.cons_head_tail hne)
        rw [ht] at hlen
        exact h1 hlen.symm
      rwa [attach_subtreeAt?_cons_of_ne_nil n G htail] at hv⟩
  invFun x :=
    match x with
    | Sum.inl () => NForest.singletonRoot (NTree.attach n G)
    | Sum.inr σ => attachEmbed n G σ
  left_inv v := by
    dsimp only
    split_ifs with h1
    · apply forestVertex_ext
      have hne : v.path ≠ [] := NForest.vertex_path_ne_nil v
      have hcons := List.cons_head_tail hne
      have hk0 : v.path.head hne = 0 := head_eq_zero_of_singleton hcons.symm
      have hnil : v.path.tail = [] := by
        have := congrArg List.length hcons
        simp only [List.length_cons] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [NForest.path_singletonRoot, ← hcons, hk0, hnil]
    · apply forestVertex_ext
      have hne : v.path ≠ [] := NForest.vertex_path_ne_nil v
      have hcons := List.cons_head_tail hne
      have hk0 : v.path.head hne = 0 := head_eq_zero_of_singleton hcons.symm
      change 0 :: v.path.tail = v.path
      rw [← hk0, hcons]
  right_inv x := by
    rcases x with ⟨⟩ | σ
    · dsimp only
      split_ifs with h1
      · rfl
      · exfalso; apply h1; rw [NForest.path_singletonRoot]; rfl
    · dsimp only
      split_ifs with h1
      · exfalso
        have hne : σ.path ≠ [] := NForest.vertex_path_ne_nil σ
        have hpos : 0 < σ.path.length := List.length_pos_of_ne_nil hne
        rw [attachEmbed_path, List.length_cons] at h1
        omega
      · congr 1

private theorem attachVertexEquiv_symm_inl {ν : ℕ} (n : NIndex ν) (G : NForest ν) :
    (attachVertexEquiv n G).symm (Sum.inl ()) = NForest.singletonRoot (NTree.attach n G) := rfl

private theorem attachVertexEquiv_symm_inr {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ : NForest.Vertex G) :
    (attachVertexEquiv n G).symm (Sum.inr σ) = attachEmbed n G σ := rfl

private theorem attachEmbed_mem_directSuccs_root_iff {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ : NForest.Vertex G) :
    attachEmbed n G σ ∈ NForest.directSuccs (NForest.singletonRoot (NTree.attach n G)) ↔
      σ ∈ G.roots := by
  rw [NForest.mem_directSuccs_iff_exists, NForest.mem_roots_iff_exists_rootVertex]
  rw [vertexSubtree_singletonRoot, NTree.children_attach, NForest.path_singletonRoot]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, forestVertex_ext ?_⟩
    rw [NForest.path_rootVertex]
    have hk' : 0 :: σ.path = 0 :: [k.1] := by simpa [attachEmbed_path] using hk
    exact (List.cons.inj hk').2
  · rintro ⟨k, rfl⟩
    exact ⟨k, by simp [attachEmbed_path, NForest.path_rootVertex]⟩

private theorem attachEmbed_mem_directSuccs_iff {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ τ : NForest.Vertex G) :
    attachEmbed n G τ ∈ NForest.directSuccs (attachEmbed n G σ) ↔ τ ∈ NForest.directSuccs σ := by
  rw [NForest.mem_directSuccs_iff_exists, NForest.mem_directSuccs_iff_exists,
    vertexSubtree_attachEmbed]
  constructor
  · rintro ⟨k, hk⟩
    have hk' : 0 :: τ.path = 0 :: (σ.path ++ [k.1]) := by simpa [attachEmbed_path] using hk
    exact ⟨k, (List.cons.inj hk').2⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp [attachEmbed_path, hk]⟩

private noncomputable def attachRootSuccEquiv {ν : ℕ} (n : NIndex ν) (G : NForest ν) :
    G.roots ≃ NForest.directSuccs (NForest.singletonRoot (NTree.attach n G)) :=
  Equiv.ofBijective
    (fun r ↦ ⟨attachEmbed n G r.1, (attachEmbed_mem_directSuccs_root_iff n G r.1).mpr r.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (attachEmbed_injective n G (congrArg Subtype.val h)),
     fun τ ↦ by
      have hmem := τ.2
      rw [NForest.mem_directSuccs_iff_exists, vertexSubtree_singletonRoot, NTree.children_attach,
        NForest.path_singletonRoot] at hmem
      rcases hmem with ⟨k, hk⟩
      refine ⟨⟨G.rootVertex k, NForest.mem_roots_iff_exists_rootVertex.mpr ⟨k, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      apply forestVertex_ext
      rw [attachEmbed_path, NForest.path_rootVertex, hk]
      rfl⟩

private noncomputable def attachSuccEquiv {ν : ℕ} (n : NIndex ν) (G : NForest ν)
    (σ : NForest.Vertex G) :
    NForest.directSuccs σ ≃ NForest.directSuccs (attachEmbed n G σ) :=
  Equiv.ofBijective
    (fun τ ↦ ⟨attachEmbed n G τ.1, (attachEmbed_mem_directSuccs_iff n G σ τ.1).mpr τ.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (attachEmbed_injective n G (congrArg Subtype.val h)),
     fun μ ↦ by
      have hmem := μ.2
      rw [NForest.mem_directSuccs_iff_exists, vertexSubtree_attachEmbed, attachEmbed_path] at hmem
      rcases hmem with ⟨k, hk⟩
      have hvalid : (G.subtreeAt? (σ.path ++ [k.1])).isSome = true := by
        have hμ := μ.1.valid
        rw [hk, List.cons_append, NForest.subtreeAt?_singleton_zero] at hμ
        have hne : σ.path ++ [k.1] ≠ [] := by simp
        rwa [attach_subtreeAt?_cons_of_ne_nil n G hne] at hμ
      let τ : NForest.Vertex G := ⟨σ.path ++ [k.1], hvalid⟩
      have hτ : τ ∈ NForest.directSuccs σ := NForest.mem_directSuccs_iff_exists.mpr ⟨k, rfl⟩
      refine ⟨⟨τ, hτ⟩, Subtype.ext (forestVertex_ext ?_)⟩
      rw [attachEmbed_path, hk]
      rfl⟩

private noncomputable def attachCombine {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (i : Fin ν) (jG : NForest.Vertex G → Fin ν) :
    NForest.Vertex (NForest.singleton (NTree.attach n G)) → Fin ν :=
  fun v ↦
    match attachVertexEquiv n G v with
    | Sum.inl () => i
    | Sum.inr σ => jG σ

private theorem attachCombine_root {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (i : Fin ν) (jG : NForest.Vertex G → Fin ν) :
    attachCombine i jG (NForest.singletonRoot (NTree.attach n G)) = i := by
  simp [attachCombine, ← attachVertexEquiv_symm_inl]

private theorem attachCombine_embed {ν : ℕ} {n : NIndex ν} {G : NForest ν}
    (i : Fin ν) (jG : NForest.Vertex G → Fin ν) (σ : NForest.Vertex G) :
    attachCombine i jG (attachEmbed n G σ) = jG σ := by
  simp [attachCombine, ← attachVertexEquiv_symm_inr]

private noncomputable def attachLabelEquiv {ν : ℕ} (n : NIndex ν) (G : NForest ν) :
    (NForest.Vertex (NForest.singleton (NTree.attach n G)) → Fin ν) ≃
      Fin ν × (NForest.Vertex G → Fin ν) where
  toFun j := (j (NForest.singletonRoot (NTree.attach n G)), fun σ ↦ j (attachEmbed n G σ))
  invFun p := attachCombine p.1 p.2
  left_inv j := by
    funext v
    dsimp only
    cases hx : attachVertexEquiv n G v with
    | inl u =>
      have hv : (attachVertexEquiv n G).symm (Sum.inl u) = v := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [attachVertexEquiv_symm_inl] at hv
      rw [← hv, attachCombine_root]
    | inr σ =>
      have hv : (attachVertexEquiv n G).symm (Sum.inr σ) = v := by
        rw [← hx, Equiv.symm_apply_apply]
      rw [attachVertexEquiv_symm_inr] at hv
      rw [← hv, attachCombine_embed]
  right_inv p := by
    ext
    · dsimp only; exact congrArg Fin.val (attachCombine_root p.1 p.2)
    · dsimp only; exact congrArg Fin.val (attachCombine_embed p.1 p.2 _)

private theorem closedFormTermCoeff_attach {ν : ℕ} (a : NonlinPart ν) (n : NIndex ν)
    (G : NForest ν) (i : Fin ν) (jG : NForest.Vertex G → Fin ν) :
    closedFormTermCoeff a (NForest.singleton (NTree.attach n G)) (attachCombine i jG) =
      (if _ : n.isShiftNonneg i then
        (gammaCoeff (fun r : G.roots ↦ jG r.1) (n.shiftNat i) : ℂ) * a.aCoeff i n
      else 0) * closedFormTermCoeff a G jG := by
  rw [closedFormTermCoeff_def, closedFormTermCoeff_def]
  have hprod :
      (∏ x : Unit ⊕ NForest.Vertex G,
        let v := (attachVertexEquiv n G).symm x
        if _ : (NForest.vertexLabel v).isShiftNonneg (attachCombine i jG v) then
          (gammaCoeff (fun τ : NForest.directSuccs v ↦ attachCombine i jG τ.1)
            ((NForest.vertexLabel v).shiftNat (attachCombine i jG v)) : ℂ) *
            a.aCoeff (attachCombine i jG v) (NForest.vertexLabel v)
        else 0) =
      ∏ v : NForest.Vertex (NForest.singleton (NTree.attach n G)),
        if _ : (NForest.vertexLabel v).isShiftNonneg (attachCombine i jG v) then
          (gammaCoeff (fun τ : NForest.directSuccs v ↦ attachCombine i jG τ.1)
            ((NForest.vertexLabel v).shiftNat (attachCombine i jG v)) : ℂ) *
            a.aCoeff (attachCombine i jG v) (NForest.vertexLabel v)
        else 0 :=
    Fintype.prod_equiv (attachVertexEquiv n G).symm _ _ (fun _ ↦ rfl)
  rw [← hprod, Fintype.prod_sum_type, Fintype.prod_unique]
  have h1 :
      (let v := (attachVertexEquiv n G).symm (Sum.inl ());
      if _ : (NForest.vertexLabel v).isShiftNonneg (attachCombine i jG v) then
        (gammaCoeff (fun τ : NForest.directSuccs v ↦ attachCombine i jG τ.1)
          ((NForest.vertexLabel v).shiftNat (attachCombine i jG v)) : ℂ) *
          a.aCoeff (attachCombine i jG v) (NForest.vertexLabel v)
      else 0) =
      if _ : n.isShiftNonneg i then
        (gammaCoeff (fun r : G.roots ↦ jG r.1) (n.shiftNat i) : ℂ) * a.aCoeff i n
      else 0 := by
    dsimp only
    rw [attachVertexEquiv_symm_inl, attachCombine_root, vertexLabel_singletonRoot,
      NTree.rootLabel_attach]
    by_cases hn : n.isShiftNonneg i
    · rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hn)),
        dite_eq_left_iff.mpr (fun h ↦ False.elim (h hn))]
      have hgam : gammaCoeff
          (fun τ : NForest.directSuccs (NForest.singletonRoot (NTree.attach n G)) ↦
            attachCombine i jG τ.1) (n.shiftNat i) =
          gammaCoeff (fun r : G.roots ↦ jG r.1) (n.shiftNat i) := by
        rw [← gammaCoeff_comp_equiv (attachRootSuccEquiv n G)]
        refine congrFun (congrArg gammaCoeff ?_) _
        funext r
        exact attachCombine_embed i jG r.1
      rw [hgam]
    · rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)),
        dite_eq_right_iff.mpr (fun h ↦ False.elim (hn h))]
  have h2 :
      (∏ σ : NForest.Vertex G,
        let v := (attachVertexEquiv n G).symm (Sum.inr σ);
        if _ : (NForest.vertexLabel v).isShiftNonneg (attachCombine i jG v) then
          (gammaCoeff (fun τ : NForest.directSuccs v ↦ attachCombine i jG τ.1)
            ((NForest.vertexLabel v).shiftNat (attachCombine i jG v)) : ℂ) *
            a.aCoeff (attachCombine i jG v) (NForest.vertexLabel v)
        else 0) =
      ∏ σ : NForest.Vertex G,
        if _ : (NForest.vertexLabel σ).isShiftNonneg (jG σ) then
          (gammaCoeff (fun τ : NForest.directSuccs σ ↦ jG τ.1)
            ((NForest.vertexLabel σ).shiftNat (jG σ)) : ℂ) *
            a.aCoeff (jG σ) (NForest.vertexLabel σ)
        else 0 := by
    refine Finset.prod_congr rfl fun σ _ ↦ ?_
    dsimp only
    rw [attachVertexEquiv_symm_inr, attachCombine_embed, vertexLabel_attachEmbed]
    by_cases hσ : (NForest.vertexLabel σ).isShiftNonneg (jG σ)
    · rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hσ)),
        dite_eq_left_iff.mpr (fun h ↦ False.elim (h hσ))]
      have hgam : gammaCoeff
          (fun τ : NForest.directSuccs (attachEmbed n G σ) ↦ attachCombine i jG τ.1)
          ((NForest.vertexLabel σ).shiftNat (jG σ)) =
          gammaCoeff (fun τ : NForest.directSuccs σ ↦ jG τ.1)
            ((NForest.vertexLabel σ).shiftNat (jG σ)) := by
        rw [← gammaCoeff_comp_equiv (attachSuccEquiv n G σ)]
        refine congrFun (congrArg gammaCoeff ?_) _
        funext τ
        exact attachCombine_embed i jG τ.1
      rw [hgam]
    · rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hσ h)),
        dite_eq_right_iff.mpr (fun h ↦ False.elim (hσ h))]
  rw [h1, h2]

private theorem pderivCount_singletonRoot_const {ν : ℕ} (T : NTree ν)
    (j : NForest.Vertex (NForest.singleton T) → Fin ν) (k : Fin ν) :
    pderivCount (fun r : (NForest.singleton T).roots ↦ j r.1) k =
      if j (NForest.singletonRoot T) = k then 1 else 0 := by
  rw [pderivCount_eq, NForest.roots_singleton]
  split_ifs with hk
  · rw [Finset.card_eq_one]
    refine ⟨⟨NForest.singletonRoot T, Finset.mem_singleton_self _⟩, ?_⟩
    ext ⟨r, hr⟩
    have hr0 : r = NForest.singletonRoot T := Finset.mem_singleton.mp hr
    subst hr0
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and, hk]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro ⟨r, hr⟩ _
    have hr0 : r = NForest.singletonRoot T := Finset.mem_singleton.mp hr
    simpa [hr0] using hk

private theorem propClosedFormDF_one {ν : ℕ} (a : NonlinPart ν) :
    NForest.coarmould a (1 : NForest ν) =
      (((1 : NForest ν).sym : ℂ)⁻¹) •
        ∑ j : NForest.Vertex (1 : NForest ν) → Fin ν,
          closedFormTermCoeff a 1 j •
            zShiftDeltaOp (1 : NForest ν).weight
              (fun r : (1 : NForest ν).roots ↦ j r.1) := by
  rw [NForest.coarmould_one, NForest.sym_one]
  simp only [Nat.cast_one, inv_one, one_smul]
  have hcard : Fintype.card (NForest.Vertex (1 : NForest ν)) = 0 := by
    rw [NForest.card_vertex, NForest.size_one]
  have : IsEmpty (NForest.Vertex (1 : NForest ν)) := Fintype.card_eq_zero_iff.mp hcard
  have : Unique (NForest.Vertex (1 : NForest ν) → Fin ν) := inferInstance
  let j₀ : NForest.Vertex (1 : NForest ν) → Fin ν := default
  rw [Fintype.sum_unique, closedFormTermCoeff_one, one_smul]
  have hw0 : ∀ k : Fin ν, 0 ≤ (1 : NForest ν).weight k +
      (pderivCount (fun r : (1 : NForest ν).roots ↦ j₀ r.1) k : ℤ) := by
    intro k
    rw [NForest.weight_one]
    simp
  rw [zShiftDeltaOp_eq_of_nonneg hw0]
  have hp0 : pderivCount (fun r : (1 : NForest ν).roots ↦ j₀ r.1) = fun _ ↦ 0 := by
    ext k
    rw [pderivCount_eq, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    exact IsEmpty.elim inferInstance r.1
  rw [hp0, NForest.weight_one, iterPderiv_zero]
  have hexp : (Finsupp.equivFunOnFinite.symm fun k : Fin ν ↦
      ((0 : Fin ν → ℤ) k + ((0 : ℕ) : ℤ)).toNat) = (0 : Fin ν →₀ ℕ) := by
    ext k; simp
  rw [hexp, MvPowerSeries.monomial_zero_eq_C_apply, map_one]
  ext φ; simp

private theorem propClosedFormDF_attach {ν : ℕ} (a : NonlinPart ν) (n : NIndex ν) (G : NForest ν)
    (hG : NForest.coarmould a G = ((G.sym : ℂ)⁻¹) •
      ∑ jG : NForest.Vertex G → Fin ν, closedFormTermCoeff a G jG •
        zShiftDeltaOp G.weight (fun r : G.roots ↦ jG r.1)) :
    NForest.coarmould a (NForest.singleton (NTree.attach n G)) =
      (((NForest.singleton (NTree.attach n G)).sym : ℂ)⁻¹) •
        ∑ j : NForest.Vertex (NForest.singleton (NTree.attach n G)) → Fin ν,
          closedFormTermCoeff a (NForest.singleton (NTree.attach n G)) j •
            zShiftDeltaOp (NForest.singleton (NTree.attach n G)).weight
              (fun r : (NForest.singleton (NTree.attach n G)).roots ↦ j r.1) := by
  rw [NForest.coarmould_attach, NForest.sym_singleton, NForest.symTree_attach]
  have hsum_rhs :
      (∑ j : NForest.Vertex (NForest.singleton (NTree.attach n G)) → Fin ν,
        closedFormTermCoeff a (NForest.singleton (NTree.attach n G)) j •
          zShiftDeltaOp (NForest.singleton (NTree.attach n G)).weight
            (fun r : (NForest.singleton (NTree.attach n G)).roots ↦ j r.1)) =
      ∑ i : Fin ν, ∑ jG : NForest.Vertex G → Fin ν,
        closedFormTermCoeff a (NForest.singleton (NTree.attach n G)) (attachCombine i jG) •
          zShiftDeltaOp (NForest.singleton (NTree.attach n G)).weight
            (fun r : (NForest.singleton (NTree.attach n G)).roots ↦
              attachCombine i jG r.1) := by
    have heq :
        (∑ p : Fin ν × (NForest.Vertex G → Fin ν),
          closedFormTermCoeff a (NForest.singleton (NTree.attach n G))
              ((attachLabelEquiv n G).symm p) •
            zShiftDeltaOp (NForest.singleton (NTree.attach n G)).weight
              (fun r : (NForest.singleton (NTree.attach n G)).roots ↦
                (attachLabelEquiv n G).symm p r.1)) =
        ∑ j : NForest.Vertex (NForest.singleton (NTree.attach n G)) → Fin ν,
          closedFormTermCoeff a (NForest.singleton (NTree.attach n G)) j •
            zShiftDeltaOp (NForest.singleton (NTree.attach n G)).weight
              (fun r : (NForest.singleton (NTree.attach n G)).roots ↦ j r.1) :=
      Fintype.sum_equiv (attachLabelEquiv n G).symm _ _ (fun _ ↦ rfl)
    rw [← heq, Fintype.sum_prod_type]
    rfl
  rw [hsum_rhs, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoarm : NForest.coarmould a G (a.aCoeff i n • MvPowerSeries.monomial (n.shiftNat i) 1) =
      (G.sym : ℂ)⁻¹ • ∑ jG : NForest.Vertex G → Fin ν,
        (a.aCoeff i n * closedFormTermCoeff a G jG) •
          zShiftDeltaOp G.weight (fun r : G.roots ↦ jG r.1)
            (MvPowerSeries.monomial (n.shiftNat i) 1) := by
    rw [map_smul, hG]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun jG _ ↦ ?_
    congr 1
    ring
  rw [hcoarm, map_smul, map_sum]
  have hcomp_sum :
      ((G.sym : ℂ)⁻¹ • ∑ jG : NForest.Vertex G → Fin ν,
        Algebra.lsmul ℂ ℂ (FormalSeries ν)
          ((a.aCoeff i n * closedFormTermCoeff a G jG) •
            zShiftDeltaOp G.weight (fun r : G.roots ↦ jG r.1)
              (MvPowerSeries.monomial (n.shiftNat i) 1))) ∘ₗ
        (MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) i).toLinearMap =
      ((G.sym : ℂ)⁻¹) • ∑ jG : NForest.Vertex G → Fin ν,
        ((a.aCoeff i n * closedFormTermCoeff a G jG) •
          (Algebra.lsmul ℂ ℂ (FormalSeries ν)
            (zShiftDeltaOp G.weight (fun r : G.roots ↦ jG r.1)
              (MvPowerSeries.monomial (n.shiftNat i) 1)) ∘ₗ
            (MvPowerSeries.pderiv (R := ℂ) (σ := Fin ν) i).toLinearMap)) := by
    ext φ
    simp [Finset.sum_apply, Finset.smul_sum]
  rw [hcomp_sum, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun jG _ ↦ ?_
  rw [closedFormTermCoeff_attach]
  by_cases hc : closedFormTermCoeff a G jG = 0
  · simp [hc]
  by_cases hn : n.isShiftNonneg i
  · have hwG := closedFormTerm_nonneg_of_ne_zero hc
    rw [zShiftDeltaOp_monomial hwG (n.shiftNat i)]
    rw [dite_eq_left_iff.mpr (fun h ↦ False.elim (h hn))]
    by_cases hgam : gammaCoeff (fun r : G.roots ↦ jG r.1) (n.shiftNat i) = 0
    · simp [hgam]
    · have hle : ∀ k : Fin ν,
          (pderivCount (fun r : G.roots ↦ jG r.1) k : ℤ) ≤
            n.toFun k + basisVec ν i k := by
        intro k
        have hnat : pderivCount (fun r : G.roots ↦ jG r.1) k ≤ n.shiftNat i k := by
          by_contra hlt
          exact hgam (gammaCoeff_eq_zero_of_lt (Nat.lt_of_not_le hlt))
        have hZ : (pderivCount (fun r : G.roots ↦ jG r.1) k : ℤ) ≤ (n.shiftNat i k : ℤ) :=
          Int.ofNat_le.mpr hnat
        rwa [NIndex.shiftNat_apply_of_nonneg hn] at hZ
      have hwT : ∀ k : Fin ν,
          0 ≤ (NForest.singleton (NTree.attach n G)).weight k +
            (pderivCount (fun r : (NForest.singleton (NTree.attach n G)).roots ↦
              attachCombine i jG r.1) k : ℤ) := by
        intro k
        rw [NForest.weight_singleton, NForest.weight_attach, pderivCount_singletonRoot_const,
          attachCombine_root]
        have hle_k := hle k
        have hwG_k := hwG k
        rw [basisVec_apply] at hle_k
        simp only [Pi.add_apply]
        by_cases hik : i = k
        · subst hik; simp only [↓reduceIte, Nat.cast_one] at hle_k ⊢; omega
        · have hik' : k ≠ i := Ne.symm hik
          simp only [hik, hik', ↓reduceIte, add_zero, Nat.cast_zero] at hle_k ⊢; omega
      rw [zShiftDeltaOp_eq_of_nonneg hwT]
      have hp_eq : pderivCount (fun r : (NForest.singleton (NTree.attach n G)).roots ↦
          attachCombine i jG r.1) = fun k ↦ 0 + if i = k then 1 else 0 := by
        ext k
        rw [pderivCount_singletonRoot_const, attachCombine_root, zero_add]
      rw [hp_eq, ← iterPderiv_comp_pderiv (fun _ ↦ 0) i, iterPderiv_zero, LinearMap.id_comp]
      have hexp_eq : shiftExponent (n.shiftNat i) G.weight =
          Finsupp.equivFunOnFinite.symm fun k ↦
            ((NForest.singleton (NTree.attach n G)).weight k +
              ((0 + if i = k then 1 else 0 : ℕ) : ℤ)).toNat := by
        ext k
        have hnn_shift : isShiftExponentNonneg (n.shiftNat i) G.weight := by
          intro r
          have h1 : (pderivCount (fun ρ : G.roots ↦ jG ρ.1) r : ℤ) ≤
              (n.shiftNat i r : ℤ) := by
            have := hle r
            rwa [← NIndex.shiftNat_apply_of_nonneg hn] at this
          have h2 := hwG r
          omega
        have hRHS_nonneg : 0 ≤ (NForest.singleton (NTree.attach n G)).weight k +
            ((0 + if i = k then 1 else 0 : ℕ) : ℤ) := by
          simpa [hp_eq] using hwT k
        have hRHS_cast : ((Finsupp.equivFunOnFinite.symm fun r ↦
            ((NForest.singleton (NTree.attach n G)).weight r +
              ((0 + if i = r then 1 else 0 : ℕ) : ℤ)).toNat) k : ℤ) =
            (NForest.singleton (NTree.attach n G)).weight k +
              ((0 + if i = k then 1 else 0 : ℕ) : ℤ) :=
          Int.toNat_of_nonneg hRHS_nonneg
        apply Nat.cast_injective (R := ℤ)
        rw [shiftExponent_apply_of_nonneg hnn_shift, NIndex.shiftNat_apply_of_nonneg hn,
          basisVec_apply, hRHS_cast]
        rw [NForest.weight_singleton, NForest.weight_attach]
        simp only [Pi.add_apply]
        by_cases hik : i = k
        · subst hik; simp; omega
        · simp [hik, Ne.symm hik]
      rw [hexp_eq]
      ext φ
      simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul,
        Algebra.lsmul_apply, smul_smul]
      congr 1
      ring
  · have ha0 : a.aCoeff i n = 0 := NonlinPart.aCoeff_eq_zero_of_not_nonneg a i n hn
    rw [dite_eq_right_iff.mpr (fun h ↦ False.elim (hn h)), ha0]
    simp

private noncomputable def singletonTreeEquiv {ν : ℕ} (T : NTree ν) :
    NForest.Vertex (NForest.singleton T) ≃ T.Vertex where
  toFun v := ⟨v.path.tail, by
    have hne : v.path ≠ [] := NForest.vertex_path_ne_nil v
    have hk0 : v.path.head hne = 0 := head_eq_zero_of_singleton (List.cons_head_tail hne).symm
    have hv := v.valid
    rw [← List.cons_head_tail hne, hk0, NForest.subtreeAt?_singleton_zero] at hv
    exact hv⟩
  invFun u := ⟨0 :: u.path, by rw [NForest.subtreeAt?_singleton_zero]; exact u.valid⟩
  left_inv v := by
    apply forestVertex_ext
    have hne : v.path ≠ [] := NForest.vertex_path_ne_nil v
    have hk0 : v.path.head hne = 0 := head_eq_zero_of_singleton (List.cons_head_tail hne).symm
    change 0 :: v.path.tail = v.path
    rw [← hk0, List.cons_head_tail hne]
  right_inv _ := treeVertex_ext rfl

private theorem singletonTreeEquiv_symm_path {ν : ℕ} (T : NTree ν) (u : T.Vertex) :
    ((singletonTreeEquiv T).symm u).path = 0 :: u.path := by
  unfold singletonTreeEquiv; rfl

private theorem singletonTreeEquiv_root {ν : ℕ} (T : NTree ν) :
    singletonTreeEquiv T (NForest.singletonRoot T) = T.rootVertex := by
  apply treeVertex_ext
  change (NForest.singletonRoot T).path.tail = T.rootVertex.path
  rw [NForest.path_singletonRoot, NTree.path_rootVertex]
  rfl

private theorem vertexSubtree_singletonTreeEquiv {ν : ℕ} (T : NTree ν)
    (v : NForest.Vertex (NForest.singleton T)) :
    NForest.vertexSubtree v = NTree.vertexSubtree (singletonTreeEquiv T v) := by
  rw [NForest.vertexSubtree_def, NTree.vertexSubtree_def]
  refine option_get_eq_of_eq ?_ _ _
  have hv : v = (singletonTreeEquiv T).symm (singletonTreeEquiv T v) :=
    ((singletonTreeEquiv T).symm_apply_apply v).symm
  conv_lhs => rw [hv]
  rw [singletonTreeEquiv_symm_path, NForest.subtreeAt?_singleton_zero]

private theorem vertexLabel_singletonTreeEquiv {ν : ℕ} (T : NTree ν)
    (v : NForest.Vertex (NForest.singleton T)) :
    NForest.vertexLabel v = NTree.vertexLabel (singletonTreeEquiv T v) := by
  rw [NForest.vertexLabel_def, NTree.vertexLabel_def, vertexSubtree_singletonTreeEquiv]

private noncomputable def forestEmbed {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length)
    (v : NForest.Vertex (NForest.singleton F.sortedTrees[r])) : NForest.Vertex F :=
  F.compVertex r (singletonTreeEquiv F.sortedTrees[r] v)

private theorem forestEmbed_injective {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length) :
    Function.Injective (forestEmbed F r) := by
  intro v₁ v₂ h
  have h1 := congrArg F.vertexEquiv h
  dsimp [forestEmbed] at h1
  rw [NForest.vertexEquiv_compVertex, NForest.vertexEquiv_compVertex] at h1
  have h2 := eq_of_heq (Sigma.mk.inj h1).2
  exact (singletonTreeEquiv F.sortedTrees[r]).injective h2

private noncomputable def forestVertexEquiv {ν : ℕ} (F : NForest ν) :
    NForest.Vertex F ≃
      (r : Fin F.sortedTrees.length) × NForest.Vertex (NForest.singleton F.sortedTrees[r]) where
  toFun σ := ⟨(F.vertexEquiv σ).1, (singletonTreeEquiv _).symm (F.vertexEquiv σ).2⟩
  invFun p := forestEmbed F p.1 p.2
  left_inv σ := by
    simp only [forestEmbed, Equiv.apply_symm_apply, NForest.compVertex_def,
      Sigma.eta, Equiv.symm_apply_apply]
  right_inv p := by
    rcases p with ⟨r, v⟩
    dsimp only [forestEmbed]
    rw [NForest.vertexEquiv_compVertex]
    simp

private theorem forestVertexEquiv_symm_apply {ν : ℕ} (F : NForest ν)
    (r : Fin F.sortedTrees.length)
    (v : NForest.Vertex (NForest.singleton F.sortedTrees[r])) :
    (forestVertexEquiv F).symm ⟨r, v⟩ = forestEmbed F r v := rfl

private theorem forestEmbed_path {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length)
    (v : NForest.Vertex (NForest.singleton F.sortedTrees[r])) :
    (forestEmbed F r v).path = r.1 :: (singletonTreeEquiv F.sortedTrees[r] v).path :=
  NForest.compVertex_path F r _

private theorem vertexSubtree_forestEmbed {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length)
    (v : NForest.Vertex (NForest.singleton F.sortedTrees[r])) :
    NForest.vertexSubtree (forestEmbed F r v) = NForest.vertexSubtree v := by
  rw [forestEmbed, NForest.compVertex_def, NForest.vertexSubtree_vertexEquiv_symm,
    vertexSubtree_singletonTreeEquiv]

private theorem vertexLabel_forestEmbed {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length)
    (v : NForest.Vertex (NForest.singleton F.sortedTrees[r])) :
    NForest.vertexLabel (forestEmbed F r v) = NForest.vertexLabel v := by
  rw [forestEmbed, NForest.vertexLabel_compVertex, vertexLabel_singletonTreeEquiv]

private theorem forestEmbed_singletonRoot {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length) :
    forestEmbed F r (NForest.singletonRoot F.sortedTrees[r]) = F.rootVertex r := by
  rw [forestEmbed, singletonTreeEquiv_root, NForest.compVertex_rootVertex]

private theorem forestEmbed_mem_directSuccs_iff {ν : ℕ} (F : NForest ν)
    (r : Fin F.sortedTrees.length)
    (v₁ v₂ : NForest.Vertex (NForest.singleton F.sortedTrees[r])) :
    forestEmbed F r v₂ ∈ NForest.directSuccs (forestEmbed F r v₁) ↔
      v₂ ∈ NForest.directSuccs v₁ := by
  rw [NForest.mem_directSuccs_iff_exists, NForest.mem_directSuccs_iff_exists,
    vertexSubtree_forestEmbed]
  have hv₁ : v₁.path = 0 :: (singletonTreeEquiv F.sortedTrees[r] v₁).path := by
    have := congrArg NForest.Vertex.path
      ((singletonTreeEquiv F.sortedTrees[r]).symm_apply_apply v₁)
    rw [singletonTreeEquiv_symm_path] at this
    exact this.symm
  have hv₂ : v₂.path = 0 :: (singletonTreeEquiv F.sortedTrees[r] v₂).path := by
    have := congrArg NForest.Vertex.path
      ((singletonTreeEquiv F.sortedTrees[r]).symm_apply_apply v₂)
    rw [singletonTreeEquiv_symm_path] at this
    exact this.symm
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [forestEmbed_path, forestEmbed_path] at hk
    have hk' := (List.cons.inj hk).2
    rw [hv₂, hv₁]
    exact congrArg (0 :: ·) hk'
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hv₂, hv₁] at hk
    simp only [List.cons_append] at hk
    have hk' := (List.cons.inj hk).2
    rw [forestEmbed_path, forestEmbed_path, hk']
    rfl

private noncomputable def forestSuccEquiv {ν : ℕ} (F : NForest ν) (r : Fin F.sortedTrees.length)
    (v : NForest.Vertex (NForest.singleton F.sortedTrees[r])) :
    NForest.directSuccs v ≃ NForest.directSuccs (forestEmbed F r v) :=
  Equiv.ofBijective
    (fun v' ↦ ⟨forestEmbed F r v'.1, (forestEmbed_mem_directSuccs_iff F r v v'.1).mpr v'.2⟩)
    ⟨fun _ _ h ↦ Subtype.ext (forestEmbed_injective F r (congrArg Subtype.val h)),
     fun μ ↦ by
      have hmem := μ.2
      rw [NForest.mem_directSuccs_iff_exists] at hmem
      rcases hmem with ⟨k, hk⟩
      have hμ : μ.1 = forestEmbed F (forestVertexEquiv F μ.1).1 (forestVertexEquiv F μ.1).2 :=
        ((forestVertexEquiv F).symm_apply_apply μ.1).symm
      have hr : (forestVertexEquiv F μ.1).1 = r := by
        have hp := congrArg NForest.Vertex.path hμ
        rw [hk, forestEmbed_path, forestEmbed_path] at hp
        exact Fin.ext (List.cons.inj hp).1.symm
      generalize hq : forestVertexEquiv F μ.1 = q at hr hμ
      rcases q with ⟨r', w⟩
      dsimp only at hr hμ
      subst hr
      have hv' : w ∈ NForest.directSuccs v :=
        (forestEmbed_mem_directSuccs_iff F r' v w).mp (by rw [← hμ]; exact μ.2)
      refine ⟨⟨w, hv'⟩, Subtype.ext hμ.symm⟩⟩

private noncomputable def forestLabelEquiv {ν : ℕ} (F : NForest ν) :
    (NForest.Vertex F → Fin ν) ≃
      (∀ r : Fin F.sortedTrees.length,
        NForest.Vertex (NForest.singleton F.sortedTrees[r]) → Fin ν) where
  toFun j r v := j (forestEmbed F r v)
  invFun J σ := J (forestVertexEquiv F σ).1 (forestVertexEquiv F σ).2
  left_inv j := by
    funext σ
    dsimp only
    rw [← forestVertexEquiv_symm_apply, Equiv.symm_apply_apply]
  right_inv J := by
    funext r v
    dsimp only
    have h : forestVertexEquiv F (forestEmbed F r v) = ⟨r, v⟩ :=
      (forestVertexEquiv F).apply_symm_apply ⟨r, v⟩
    rw [h]

private theorem closedFormTermCoeff_forest {ν : ℕ} (a : NonlinPart ν) (F : NForest ν)
    (j : NForest.Vertex F → Fin ν) :
    closedFormTermCoeff a F j =
      ∏ r : Fin F.sortedTrees.length,
        closedFormTermCoeff a (NForest.singleton F.sortedTrees[r])
          (fun v ↦ j (forestEmbed F r v)) := by
  rw [closedFormTermCoeff_def]
  have hprod :
      (∏ p : (r : Fin F.sortedTrees.length) ×
          NForest.Vertex (NForest.singleton F.sortedTrees[r]),
        let σ := forestEmbed F p.1 p.2
        if _ : (NForest.vertexLabel σ).isShiftNonneg (j σ) then
          (gammaCoeff (fun τ : NForest.directSuccs σ ↦ j τ.1)
            ((NForest.vertexLabel σ).shiftNat (j σ)) : ℂ) *
            a.aCoeff (j σ) (NForest.vertexLabel σ)
        else 0) =
      ∏ σ : NForest.Vertex F,
        if _ : (NForest.vertexLabel σ).isShiftNonneg (j σ) then
          (gammaCoeff (fun τ : NForest.directSuccs σ ↦ j τ.1)
            ((NForest.vertexLabel σ).shiftNat (j σ)) : ℂ) *
            a.aCoeff (j σ) (NForest.vertexLabel σ)
        else 0 :=
    Fintype.prod_equiv (forestVertexEquiv F).symm _ _ (fun _ ↦ rfl)
  rw [← hprod, Fintype.prod_sigma]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  rw [closedFormTermCoeff_def]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  dsimp only
  rw [vertexLabel_forestEmbed]
  by_cases h : (NForest.vertexLabel v).isShiftNonneg (j (forestEmbed F r v))
  · rw [dite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h)),
      dite_eq_left_iff.mpr (fun hn ↦ False.elim (hn h))]
    have hgam : gammaCoeff (fun τ : NForest.directSuccs (forestEmbed F r v) ↦ j τ.1)
        ((NForest.vertexLabel v).shiftNat (j (forestEmbed F r v))) =
        gammaCoeff (fun τ : NForest.directSuccs v ↦ j (forestEmbed F r τ.1))
          ((NForest.vertexLabel v).shiftNat (j (forestEmbed F r v))) := by
      rw [← gammaCoeff_comp_equiv (forestSuccEquiv F r v)]
      rfl
    rw [hgam]
  · rw [dite_eq_right_iff.mpr (fun hn ↦ False.elim (h hn)),
      dite_eq_right_iff.mpr (fun hn ↦ False.elim (h hn))]

private noncomputable def forestRootEquiv {ν : ℕ} (F : NForest ν) :
    Fin F.sortedTrees.length ≃ F.roots where
  toFun r := ⟨F.rootVertex r, NForest.mem_roots_iff_exists_rootVertex.mpr ⟨r, rfl⟩⟩
  invFun ρ := (F.vertexEquiv ρ.1).1
  left_inv r := by
    dsimp only
    rw [← NForest.compVertex_rootVertex, NForest.vertexEquiv_compVertex]
  right_inv ρ := by
    apply Subtype.ext
    have hlen : ρ.1.path.length = 1 :=
      NForest.isMin_iff_path_length_eq_one.mp (NForest.mem_roots_iff_isMin.mp ρ.2)
    have hρ : ρ.1 = F.compVertex (F.vertexEquiv ρ.1).1 (F.vertexEquiv ρ.1).2 := by
      rw [NForest.compVertex_def, Sigma.eta, Equiv.symm_apply_apply]
    have hp : ρ.1.path = (F.vertexEquiv ρ.1).1.1 :: (F.vertexEquiv ρ.1).2.path := by
      conv_lhs => rw [hρ]
      exact NForest.compVertex_path F _ _
    have hnil : (F.vertexEquiv ρ.1).2.path = [] := by
      rw [hp, List.length_cons] at hlen
      exact List.eq_nil_of_length_eq_zero (by omega)
    have hroot : (F.vertexEquiv ρ.1).2 = (F.sortedTrees[(F.vertexEquiv ρ.1).1]).rootVertex := by
      apply treeVertex_ext
      rw [hnil, NTree.path_rootVertex]
    change F.rootVertex (F.vertexEquiv ρ.1).1 = ρ.1
    rw [← NForest.compVertex_rootVertex, ← hroot, ← hρ]

private theorem pderivCount_forest_roots {ν : ℕ} (F : NForest ν)
    (j : NForest.Vertex F → Fin ν) :
    pderivCount (fun ρ : F.roots ↦ j ρ.1) =
      pderivCount (fun r : Fin F.sortedTrees.length ↦ j (F.rootVertex r)) := by
  ext k
  rw [← pderivCount_comp_equiv (forestRootEquiv F) (fun ρ : F.roots ↦ j ρ.1) k]
  rfl

private theorem zShiftDeltaOp_singleton_X {ν : ℕ} (T : NTree ν)
    (j : NForest.Vertex (NForest.singleton T) → Fin ν)
    (hj : ∀ k : Fin ν, 0 ≤ (NForest.singleton T).weight k +
      (pderivCount (fun r : (NForest.singleton T).roots ↦ j r.1) k : ℤ))
    (i : Fin ν) :
    zShiftDeltaOp (NForest.singleton T).weight
      (fun r : (NForest.singleton T).roots ↦ j r.1) (MvPowerSeries.X i) =
      if j (NForest.singletonRoot T) = i then
        MvPowerSeries.monomial (shiftExponent (Finsupp.single i 1) T.weight) (1 : ℂ)
      else 0 := by
  rw [MvPowerSeries.X_def, zShiftDeltaOp_monomial hj, NForest.weight_singleton]
  by_cases hroot : j (NForest.singletonRoot T) = i
  · have hgam : gammaCoeff (fun r : (NForest.singleton T).roots ↦ j r.1)
        (Finsupp.single i 1) = 1 := by
      rw [gammaCoeff_def]
      refine Finset.prod_eq_one fun k _ ↦ ?_
      rw [pderivCount_singletonRoot_const, hroot]
      by_cases hk : i = k
      · subst hk; simp
      · simp [hk, Ne.symm hk]
    rw [hgam, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hroot))]
    simp
  · have hlt : (Finsupp.single i 1) (j (NForest.singletonRoot T)) <
        pderivCount (fun r : (NForest.singleton T).roots ↦ j r.1)
          (j (NForest.singletonRoot T)) := by
      rw [pderivCount_singletonRoot_const]
      simp [Ne.symm hroot]
    have hgam := gammaCoeff_eq_zero_of_lt hlt
    rw [hgam, ite_eq_right_iff.mpr (fun h ↦ False.elim (hroot h))]
    simp

private theorem propClosedFormDF_of_trees {ν : ℕ} (a : NonlinPart ν) (F : NForest ν)
    (hTrees : ∀ r : Fin F.sortedTrees.length,
      NForest.coarmould a (NForest.singleton F.sortedTrees[r]) =
        (((NForest.singleton F.sortedTrees[r]).sym : ℂ)⁻¹) •
          ∑ jr : NForest.Vertex (NForest.singleton F.sortedTrees[r]) → Fin ν,
            closedFormTermCoeff a (NForest.singleton F.sortedTrees[r]) jr •
              zShiftDeltaOp (NForest.singleton F.sortedTrees[r]).weight
                (fun ρ : (NForest.singleton F.sortedTrees[r]).roots ↦ jr ρ.1)) :
    NForest.coarmould a F =
      ((F.sym : ℂ)⁻¹) •
        ∑ j : NForest.Vertex F → Fin ν,
          closedFormTermCoeff a F j •
            zShiftDeltaOp F.weight (fun ρ : F.roots ↦ j ρ.1) := by
  rw [NForest.coarmould_def]
  have hop : NForest.orderedForestOp (fun T φ ↦ NForest.coarmouldTree a T φ) F.sortedTrees =
      ∑ i : Fin F.sortedTrees.length → Fin ν,
        (Algebra.lsmul ℂ ℂ (FormalSeries ν)
          (∏ r : Fin F.sortedTrees.length,
            NForest.coarmould a (NForest.singleton F.sortedTrees[r]) (MvPowerSeries.X (i r)))) ∘ₗ
          iterPderiv (pderivCount i) := by
    rw [orderedForestOp_eq_sum_iterPderiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 2
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [← NForest.coarmould_singleton]
  rw [hop]
  have hprod_eval : ∀ i : Fin F.sortedTrees.length → Fin ν,
      (∏ r : Fin F.sortedTrees.length,
        NForest.coarmould a (NForest.singleton F.sortedTrees[r]) (MvPowerSeries.X (i r))) =
      ((∏ r : Fin F.sortedTrees.length,
        ((NForest.singleton F.sortedTrees[r]).sym : ℂ)⁻¹)) •
        ∑ j : NForest.Vertex F → Fin ν,
          (if ∀ r : Fin F.sortedTrees.length, j (F.rootVertex r) = i r then
            closedFormTermCoeff a F j •
              ∏ r : Fin F.sortedTrees.length,
                MvPowerSeries.monomial
                  (shiftExponent (Finsupp.single (i r) 1) F.sortedTrees[r].weight) (1 : ℂ)
          else 0) := by
    intro i
    have hfac : ∀ r : Fin F.sortedTrees.length,
        NForest.coarmould a (NForest.singleton F.sortedTrees[r]) (MvPowerSeries.X (i r)) =
          ((NForest.singleton F.sortedTrees[r]).sym : ℂ)⁻¹ •
            ∑ jr : NForest.Vertex (NForest.singleton F.sortedTrees[r]) → Fin ν,
              (if jr (NForest.singletonRoot F.sortedTrees[r]) = i r then
                closedFormTermCoeff a (NForest.singleton F.sortedTrees[r]) jr •
                  MvPowerSeries.monomial
                    (shiftExponent (Finsupp.single (i r) 1) F.sortedTrees[r].weight) (1 : ℂ)
              else 0) := by
      intro r
      rw [hTrees r, LinearMap.smul_apply, LinearMap.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun jr _ ↦ ?_
      rw [LinearMap.smul_apply]
      by_cases hcr : closedFormTermCoeff a (NForest.singleton F.sortedTrees[r]) jr = 0
      · simp only [hcr, zero_smul, ite_self]
      · have hnn := closedFormTerm_nonneg_of_ne_zero hcr
        rw [zShiftDeltaOp_singleton_X _ _ hnn]
        split_ifs <;> simp
    simp_rw [hfac, Finset.prod_smul, Fintype.prod_sum]
    congr 1
    refine (Fintype.sum_equiv (forestLabelEquiv F)
      (fun j ↦ if ∀ r : Fin F.sortedTrees.length, j (F.rootVertex r) = i r then
        closedFormTermCoeff a F j •
          ∏ r : Fin F.sortedTrees.length,
            MvPowerSeries.monomial
              (shiftExponent (Finsupp.single (i r) 1) F.sortedTrees[r].weight) (1 : ℂ)
      else 0)
      (fun J ↦ ∏ r : Fin F.sortedTrees.length,
        if J r (NForest.singletonRoot F.sortedTrees[r]) = i r then
          closedFormTermCoeff a (NForest.singleton F.sortedTrees[r]) (J r) •
            MvPowerSeries.monomial
              (shiftExponent (Finsupp.single (i r) 1) F.sortedTrees[r].weight) (1 : ℂ)
        else 0)
      fun j ↦ ?_).symm
    have hfl : ∀ r : Fin F.sortedTrees.length,
        forestLabelEquiv F j r (NForest.singletonRoot F.sortedTrees[r]) = j (F.rootVertex r) :=
      fun r ↦ by rw [← forestEmbed_singletonRoot]; rfl
    have hfl' : ∀ r : Fin F.sortedTrees.length,
        forestLabelEquiv F j r = fun v ↦ j (forestEmbed F r v) :=
      fun _ ↦ rfl
    simp_rw [hfl, hfl']
    symm
    by_cases hmatch : ∀ r : Fin F.sortedTrees.length, j (F.rootVertex r) = i r
    · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h hmatch))]
      have hprod_if : (∏ r : Fin F.sortedTrees.length,
          if j (F.rootVertex r) = i r then
            closedFormTermCoeff a (NForest.singleton F.sortedTrees[r])
              (fun v ↦ j (forestEmbed F r v)) •
              MvPowerSeries.monomial
                (shiftExponent (Finsupp.single (i r) 1) F.sortedTrees[r].weight) (1 : ℂ)
          else 0) =
          ∏ r : Fin F.sortedTrees.length,
            closedFormTermCoeff a (NForest.singleton F.sortedTrees[r])
              (fun v ↦ j (forestEmbed F r v)) •
              MvPowerSeries.monomial
                (shiftExponent (Finsupp.single (i r) 1) F.sortedTrees[r].weight) (1 : ℂ) :=
        Finset.prod_congr rfl fun r _ ↦ ite_eq_left_iff.mpr (fun h ↦ False.elim (h (hmatch r)))
      rw [hprod_if, Finset.prod_smul, closedFormTermCoeff_forest]
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hmatch h))]
      rcases not_forall.mp hmatch with ⟨r₀, hr₀⟩
      exact Finset.prod_eq_zero (Finset.mem_univ r₀)
        (ite_eq_right_iff.mpr (fun h ↦ False.elim (hr₀ h)))
  simp_rw [hprod_eval, map_smul, map_sum]
  have hsym_inv : (F.multFactor : ℂ)⁻¹ *
      (∏ r : Fin F.sortedTrees.length, ((NForest.singleton F.sortedTrees[r]).sym : ℂ)⁻¹) =
      (F.sym : ℂ)⁻¹ := by
    rw [sym_eq_multFactor_mul_prod F, Nat.cast_mul, Nat.cast_prod, mul_inv,
      Finset.prod_inv_distrib]
  have hstep1 :
      ((F.multFactor : ℂ)⁻¹) •
        ∑ i : Fin F.sortedTrees.length → Fin ν,
          ((∏ r : Fin F.sortedTrees.length, ((NForest.singleton F.sortedTrees[r]).sym : ℂ)⁻¹) •
            ∑ j : NForest.Vertex F → Fin ν,
              Algebra.lsmul ℂ ℂ (FormalSeries ν)
                (if ∀ r : Fin F.sortedTrees.length, j (F.rootVertex r) = i r then
                  closedFormTermCoeff a F j •
                    ∏ r : Fin F.sortedTrees.length,
                      MvPowerSeries.monomial
                        (shiftExponent (Finsupp.single (i r) 1) F.sortedTrees[r].weight) (1 : ℂ)
                else 0)) ∘ₗ
            iterPderiv (pderivCount i) =
      ((F.sym : ℂ)⁻¹) •
        ∑ j : NForest.Vertex F → Fin ν,
          ∑ i : Fin F.sortedTrees.length → Fin ν,
            (if ∀ r : Fin F.sortedTrees.length, j (F.rootVertex r) = i r then
              closedFormTermCoeff a F j •
                ((Algebra.lsmul ℂ ℂ (FormalSeries ν)
                  (∏ r : Fin F.sortedTrees.length,
                    MvPowerSeries.monomial
                      (shiftExponent (Finsupp.single (i r) 1) F.sortedTrees[r].weight) (1 : ℂ))) ∘ₗ
                  iterPderiv (pderivCount i))
            else 0) := by
    refine LinearMap.ext fun φ ↦ ?_
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      Algebra.lsmul_apply]
    rw [Finset.smul_sum]
    simp_rw [smul_smul, hsym_inv]
    rw [← Finset.smul_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  rw [hstep1]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let i₀ : Fin F.sortedTrees.length → Fin ν := fun r ↦ j (F.rootVertex r)
  rw [Finset.sum_eq_single i₀]
  · rw [ite_eq_left_iff.mpr (fun h ↦ False.elim (h fun _ ↦ rfl))]
    by_cases hcj : closedFormTermCoeff a F j = 0
    · simp [hcj]
    · congr 1
      have hnnF := closedFormTerm_nonneg_of_ne_zero hcj
      rw [zShiftDeltaOp_eq_of_nonneg hnnF, pderivCount_forest_roots]
      congr 1
      have hprod_mono :
          (∏ r : Fin F.sortedTrees.length,
            MvPowerSeries.monomial
              (shiftExponent (Finsupp.single (i₀ r) 1) F.sortedTrees[r].weight) (1 : ℂ)) =
          MvPowerSeries.monomial
            (∑ r : Fin F.sortedTrees.length,
              shiftExponent (Finsupp.single (i₀ r) 1) F.sortedTrees[r].weight) (1 : ℂ) := by
        induction (Finset.univ : Finset (Fin F.sortedTrees.length)) using Finset.induction_on with
        | empty =>
          simp only [Finset.prod_empty, Finset.sum_empty, MvPowerSeries.monomial_zero_eq_C_apply,
            map_one]
        | insert r s hrs ih =>
          rw [Finset.prod_insert hrs, Finset.sum_insert hrs, ih,
            MvPowerSeries.monomial_mul_monomial, one_mul]
      rw [hprod_mono]
      congr 1
      refine congrArg (fun e ↦ MvPowerSeries.monomial e (1 : ℂ)) ?_
      ext k
      have hsum_k : (∑ r : Fin F.sortedTrees.length,
          shiftExponent (Finsupp.single (i₀ r) 1) F.sortedTrees[r].weight) k =
          ∑ r : Fin F.sortedTrees.length,
            shiftExponent (Finsupp.single (i₀ r) 1) F.sortedTrees[r].weight k := by
        simp
      rw [hsum_k]
      have hcj_r : ∀ r : Fin F.sortedTrees.length,
          closedFormTermCoeff a (NForest.singleton F.sortedTrees[r])
            (fun v ↦ j (forestEmbed F r v)) ≠ 0 := by
        rw [closedFormTermCoeff_forest] at hcj
        intro r
        exact Finset.prod_ne_zero_iff.mp hcj r (Finset.mem_univ r)
      have hterm : ∀ r : Fin F.sortedTrees.length,
          ((shiftExponent (Finsupp.single (i₀ r) 1) F.sortedTrees[r].weight) k : ℤ) =
            F.sortedTrees[r].weight k + (if i₀ r = k then (1 : ℤ) else 0) := by
        intro r
        have hshift_r : isShiftExponentNonneg (Finsupp.single (i₀ r) 1)
            F.sortedTrees[r].weight := by
          intro l
          have hnn_rl := closedFormTerm_nonneg_of_ne_zero (hcj_r r) l
          rw [NForest.weight_singleton,
            pderivCount_singletonRoot_const F.sortedTrees[r] (fun v ↦ j (forestEmbed F r v)) l,
            forestEmbed_singletonRoot] at hnn_rl
          by_cases hli : i₀ r = l
          · simp only [hli, Finsupp.single_eq_same, Nat.cast_one]
            have hnn_rl' : 0 ≤ F.sortedTrees[r].weight l + 1 := by
              have : (if j (F.rootVertex r) = l then (1 : ℕ) else 0) = 1 :=
                ite_eq_left_iff.mpr fun hne ↦ False.elim (hne hli)
              rw [this, Nat.cast_one] at hnn_rl
              exact hnn_rl
            linarith
          · simp only [Finsupp.single_eq_of_ne (Ne.symm hli), Nat.cast_zero]
            have hnn_rl' : 0 ≤ F.sortedTrees[r].weight l := by
              have : (if j (F.rootVertex r) = l then (1 : ℕ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun heq ↦ False.elim (hli heq)
              rw [this, Nat.cast_zero, add_zero] at hnn_rl
              exact hnn_rl
            linarith
        rw [shiftExponent_apply_of_nonneg hshift_r]
        by_cases hki : i₀ r = k
        · subst hki; simp [add_comm]
        · simp [hki, Ne.symm hki]
      have hsumZ : ((∑ r : Fin F.sortedTrees.length,
          shiftExponent (Finsupp.single (i₀ r) 1) F.sortedTrees[r].weight k : ℕ) : ℤ) =
          F.weight k + (pderivCount i₀ k : ℤ) := by
        rw [Nat.cast_sum]
        simp_rw [hterm, Finset.sum_add_distrib]
        have hw : (∑ r : Fin F.sortedTrees.length, F.sortedTrees[r].weight k) = F.weight k := by
          have := congrFun (NForest.weight_eq_sum_sortedTrees F).symm k
          simpa using this
        have hp : (∑ r : Fin F.sortedTrees.length, if i₀ r = k then (1 : ℤ) else 0) =
            (pderivCount i₀ k : ℤ) := by
          rw [pderivCount_eq, Finset.card_filter, Nat.cast_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          split_ifs <;> simp
        rw [hw, hp]
      have hnn_F : 0 ≤ F.weight k + (pderivCount i₀ k : ℤ) := by
        rw [← pderivCount_forest_roots F j]
        exact hnnF k
      apply Nat.cast_injective (R := ℤ)
      rw [hsumZ, Finsupp.coe_equivFunOnFinite_symm]
      exact (Int.toNat_of_nonneg hnn_F).symm
  · intro i _ hi
    split_ifs with h
    · exact False.elim (hi (funext fun r ↦ (h r).symm))
    · rfl
  · intro hi
    exact absurd (Finset.mem_univ i₀) hi

/-- Closed formula for the coarmould `NForest.coarmould a F` (`propClosedFormDF`, `eqDFGaj`). -/
theorem propClosedFormDF {ν : ℕ} (a : NonlinPart ν) (F : NForest ν) :
    NForest.coarmould a F =
      ((F.sym : ℂ)⁻¹) •
        ∑ j : NForest.Vertex F → Fin ν,
          closedFormTermCoeff a F j •
            zShiftDeltaOp F.weight (fun r : F.roots ↦ j r.1) := by
  suffices h : ∀ (n : ℕ) (G : NForest ν), G.size ≤ n →
      NForest.coarmould a G =
        ((G.sym : ℂ)⁻¹) •
          ∑ j : NForest.Vertex G → Fin ν,
            closedFormTermCoeff a G j •
              zShiftDeltaOp G.weight (fun r : G.roots ↦ j r.1) from
    h F.size F le_rfl
  intro n
  induction n with
  | zero =>
    intro G hG
    have hG1 : G = 1 := NForest.size_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hG)
    subst hG1
    exact propClosedFormDF_one a
  | succ n ih =>
    intro G hG
    cases hlist : G.sortedTrees with
    | nil =>
      have hG1 : G = 1 := by
        have := G.prod_singleton_sortedTrees
        rw [← this]
        simp [hlist]
      subst hG1
      exact propClosedFormDF_one a
    | cons T rest =>
      cases rest with
      | nil =>
        have hGs : G = NForest.singleton T := by
          have := G.prod_singleton_sortedTrees
          rw [← this]
          simp [hlist]
        subst hGs
        have hT := NTree.attach_rootLabel_children T
        have hlt : T.children.size < (NForest.singleton T).size := by
          rw [NForest.size_singleton]
          exact NForest.size_children_lt T
        have hih := ih T.children (Nat.le_of_lt_succ (lt_of_lt_of_le hlt hG))
        have hstep := propClosedFormDF_attach a T.rootLabel T.children hih
        rwa [hT] at hstep
      | cons T₂ rest₂ =>
        refine propClosedFormDF_of_trees a G fun r ↦ ?_
        have hlen : 2 ≤ G.sortedTrees.length := by rw [hlist]; simp
        have hlt : G.sortedTrees[r].size < G.size := by
          have hsum := NForest.size_eq_sum_sortedTrees G
          let r' : Fin G.sortedTrees.length :=
            if r.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
          have hr' : r' ≠ r := by
            intro heq
            have hval := congrArg Fin.val heq
            dsimp [r'] at hval
            split_ifs at hval with h0
            · simp only at hval; omega
            · exact h0 hval.symm
          have h2 : G.sortedTrees[r].size +
              ∑ s ∈ Finset.univ.erase r, G.sortedTrees[s].size = G.size := by
            rw [hsum]
            exact Finset.add_sum_erase (Finset.univ : Finset (Fin G.sortedTrees.length))
              (fun s ↦ G.sortedTrees[s].size) (Finset.mem_univ r)
          have hle1 : G.sortedTrees[r'].size ≤
              ∑ s ∈ Finset.univ.erase r, G.sortedTrees[s].size :=
            Finset.single_le_sum (f := fun s ↦ G.sortedTrees[s].size)
              (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hr', Finset.mem_univ r'⟩)
          have hpos := NTree.size_pos G.sortedTrees[r']
          omega
        have hle_sz : (NForest.singleton G.sortedTrees[r]).size ≤ n := by
          rw [NForest.size_singleton]
          exact Nat.le_of_lt_succ (lt_of_lt_of_le hlt hG)
        exact ih (NForest.singleton G.sortedTrees[r]) hle_sz

end

end Papers.arxiv_2507_13216
