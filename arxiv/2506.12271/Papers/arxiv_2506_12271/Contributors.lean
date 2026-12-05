module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Dvarishkis, Josephine Reynes, Lucas
   J. Rusnak, "Oriented hypergraphs and generalizing the Harary-Sachs theorem to integer
   matrices", arXiv:2506.12271, https://arxiv.org/abs/2506.12271. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hypergraph.Oriented.SignedIncidence
public import Mathlib.GroupTheory.Perm.Cycle.Factors

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Contributors, Minor Specifications, Reduced Contributors, and Zero-Loading

This module formalizes the foundational contributor and zero-loading definitions for finite
oriented hypergraphs from `arXiv:2506.12271` (`OHMonic.tex`, Section 1.2) under standard Lean
axioms:

1. **Contributors (`Contributor`)**: $P_1$-map assignments permuting `V` (`Contributor.perm`).
2. **Minor specifications & restricted/reduced contributors**: partial bijections `MinorSpec V`,
   `RestrictedContributor G S`, `ReducedContributor G S`, `unreducedPerm`, `equivReducedBot`.
3. **Zero-loading (`zeroLoading`)**: weight-`0` extension on `V × V`, `ZeroLoadedReduced G S`,
   `IsNonzeroReduced`, and the bijection `nonzeroReducedEquiv G S`.

## Main declarations

- `Contributor`, `Contributor.perm`, `Contributor.equivReducedBot`, `Contributor.TailEquiv`,
  `Contributor.HeadEquiv`, `Contributor.IsEdgeMonic`.
- `MinorSpec`, `MinorSpec.toEquiv`, `MinorSpec.swap`, `MinorSpec.diag`, `MinorSpec.ofList`.
- `RestrictedContributor`, `RestrictedContributor.toReduced`, `RestrictedContributor.IsEdgeMonic`,
  `ReducedContributor`, `ReducedContributor.headEquiv`, `ReducedContributor.unreducedPerm`,
  `ReducedContributor.TailEquiv`, `ReducedContributor.HeadEquiv`, `ReducedContributor.IsEdgeMonic`.
- `zeroLoading`, `zeroLoadingWeight`, `zeroLoadingStepWeight`, `ZeroLoadedReduced`,
  `ZeroLoadedReduced.IsNonzero`, `ZeroLoadedReduced.TailEquiv`, `ZeroLoadedReduced.HeadEquiv`,
  `ZeroLoadedReduced.IsEdgeMonic`, `IsNonzeroReduced`, `nonzeroReducedEquiv`.

## Source correspondence

Corresponds to `OHMonic.tex` (`arXiv:2506.12271`), Sections 1.2 & 2:
- `OHMonic.tex` lines 203–228: `Contributor`, `MinorSpec`, `RestrictedContributor`,
  `ReducedContributor`, `zeroLoading`, `ZeroLoadedReduced`, `nonzeroReducedEquiv`.
- `OHMonic.tex` lines 270, 331: `TailEquiv`, `HeadEquiv`, `IsEdgeMonic`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_12271

open scoped Finset Matrix

variable {V E I : Type*}

/-! ### Contributors -/

/-- A *contributor* of `G` assigns a $P_1$-map `step v` at each `v : V` whose heads permute `V`. -/
@[ext] structure Contributor (G : SignedIncidenceHypergraph V E I) where
  /-- $P_1$-step chosen at each vertex `v : V`. -/ step : V → G.P1Map
  /-- Every chosen $P_1$-step begins at `v`. -/ tail_port : ∀ v, (step v).tailVertex = v
  /-- The head vertices of all chosen $P_1$-steps form a bijection on `V`. -/
  bijective_head : Function.Bijective (fun v ↦ (step v).headVertex)

namespace Contributor

/-- Permutation of `V` induced by a contributor `c`, mapping `v` to `(c.step v).headVertex`. -/
noncomputable def perm {G : SignedIncidenceHypergraph V E I} (c : Contributor G) : Equiv.Perm V :=
  Equiv.ofBijective _ c.bijective_head

/-- Unfolding lemma for `Contributor.perm`. -/
theorem perm_def {G : SignedIncidenceHypergraph V E I} (c : Contributor G) :
    c.perm = Equiv.ofBijective _ c.bijective_head := rfl

/-- Evaluation of `c.perm` at `v` yields `(c.step v).headVertex`. -/
@[simp, grind =] theorem perm_apply {G : SignedIncidenceHypergraph V E I} (c : Contributor G)
  (v : V) :
    c.perm v = (c.step v).headVertex := rfl

/-- Applying `c.perm.symm` to `(c.step v).headVertex` recovers `v`. -/
@[simp, grind =] theorem perm_symm_apply_headVertex {G : SignedIncidenceHypergraph V E I}
    (c : Contributor G) (v : V) :
    c.perm.symm (c.step v).headVertex = v := c.perm.symm_apply_apply v

/-- Decidable equality on `Contributor G` inherited from `V` and `I`. -/
instance instDecidableEq [Fintype V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} : DecidableEq (Contributor G) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.step = c₂.step) (by rw [Contributor.ext_iff])

/-- Fintype instance on `Contributor G` for finite vertex and incidence types. -/
noncomputable instance instFintype [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) : Fintype (Contributor G) := by
  classical
  exact Fintype.ofEquiv
    {f : V → G.P1Map // (∀ v, (f v).tailVertex = v) ∧ Function.Bijective (fun v ↦ (f v).headVertex)}
    ⟨fun f ↦ ⟨f.1, f.2.1, f.2.2⟩, fun c ↦ ⟨c.step, c.tail_port, c.bijective_head⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩

end Contributor

/-! ### Monomial Specifications, Restricted Contributors, and Reduced Contributors -/

/-- A *minor specification* `S : MinorSpec V` is a finite set of ordered vertex pairs `(u, w)`
forming the graph of a partial bijection from `S.rowSet` onto `S.colSet`. -/
@[ext] structure MinorSpec (V : Type*) where
  /-- Set of paired source and target vertices `(u, w)` defining the minor monomial. -/
  pairs : Finset (V × V)
  /-- Source vertices occur at most once in `pairs`. -/
  inj_fst : ∀ p ∈ pairs, ∀ q ∈ pairs, p.1 = q.1 → p = q
  /-- Target vertices occur at most once in `pairs`. -/
  inj_snd : ∀ p ∈ pairs, ∀ q ∈ pairs, p.2 = q.2 → p = q

namespace MinorSpec

/-- Set of source (row) vertices appearing as first coordinates in `S.pairs`. -/
def rowSet [DecidableEq V] (S : MinorSpec V) : Finset V := S.pairs.image Prod.fst

/-- Unfolding lemma for `MinorSpec.rowSet`. -/
theorem rowSet_def [DecidableEq V] (S : MinorSpec V) : S.rowSet = S.pairs.image Prod.fst := rfl

/-- Membership characterization for `MinorSpec.rowSet`. -/
@[simp, grind =] theorem mem_rowSet [DecidableEq V] (S : MinorSpec V) (u : V) :
    u ∈ S.rowSet ↔ ∃ w : V, (u, w) ∈ S.pairs := by simp [rowSet_def]

/-- Set of target (column) vertices appearing as second coordinates in `S.pairs`. -/
def colSet [DecidableEq V] (S : MinorSpec V) : Finset V := S.pairs.image Prod.snd

/-- Unfolding lemma for `MinorSpec.colSet`. -/
theorem colSet_def [DecidableEq V] (S : MinorSpec V) : S.colSet = S.pairs.image Prod.snd := rfl

/-- Membership characterization for `MinorSpec.colSet`. -/
@[simp, grind =] theorem mem_colSet [DecidableEq V] (S : MinorSpec V) (w : V) :
    w ∈ S.colSet ↔ ∃ u : V, (u, w) ∈ S.pairs := by simp [colSet_def]

theorem existsUnique_of_mem_rowSet [DecidableEq V] (S : MinorSpec V) {u : V}
    (hu : u ∈ S.rowSet) : ∃! p : V × V, p ∈ S.pairs ∧ p.1 = u :=
  let ⟨w, hw⟩ := (S.mem_rowSet u).mp hu
  ⟨(u, w), ⟨hw, rfl⟩, fun q ⟨hq, hq1⟩ ↦ S.inj_fst q hq (u, w) hw hq1⟩

theorem existsUnique_of_mem_colSet [DecidableEq V] (S : MinorSpec V) {w : V}
    (hw : w ∈ S.colSet) : ∃! p : V × V, p ∈ S.pairs ∧ p.2 = w :=
  let ⟨u, hu⟩ := (S.mem_colSet w).mp hw
  ⟨(u, w), ⟨hu, rfl⟩, fun q ⟨hq, hq2⟩ ↦ S.inj_snd q hq (u, w) hu hq2⟩

/-- Bijection `S.rowSet ≃ S.colSet` determined by the pairs of `S`. -/
def toEquiv [DecidableEq V] (S : MinorSpec V) : S.rowSet ≃ S.colSet where
  toFun u :=
    let p := S.pairs.choose (fun q : V × V ↦ q.1 = u.1) (S.existsUnique_of_mem_rowSet u.2)
    ⟨p.2, Finset.mem_image_of_mem _ (Finset.choose_mem _ _ _)⟩
  invFun w :=
    let p := S.pairs.choose (fun q : V × V ↦ q.2 = w.1) (S.existsUnique_of_mem_colSet w.2)
    ⟨p.1, Finset.mem_image_of_mem _ (Finset.choose_mem _ _ _)⟩
  left_inv u := by
    ext
    let p := S.pairs.choose (fun q : V × V ↦ q.1 = u.1) (S.existsUnique_of_mem_rowSet u.2)
    have hp : p ∈ S.pairs := Finset.choose_mem _ _ _
    let q := S.pairs.choose (fun q : V × V ↦ q.2 = p.2)
      (S.existsUnique_of_mem_colSet (Finset.mem_image_of_mem _ hp))
    exact (congrArg Prod.fst (S.inj_snd q (Finset.choose_mem _ _ _) p hp
      (Finset.choose_property (fun q : V × V ↦ q.2 = p.2) _ _))).trans
      (Finset.choose_property (fun q : V × V ↦ q.1 = u.1) _ _)
  right_inv w := by
    ext
    let p := S.pairs.choose (fun q : V × V ↦ q.2 = w.1) (S.existsUnique_of_mem_colSet w.2)
    have hp : p ∈ S.pairs := Finset.choose_mem _ _ _
    let q := S.pairs.choose (fun q : V × V ↦ q.1 = p.1)
      (S.existsUnique_of_mem_rowSet (Finset.mem_image_of_mem _ hp))
    exact (congrArg Prod.snd (S.inj_fst q (Finset.choose_mem _ _ _) p hp
      (Finset.choose_property (fun q : V × V ↦ q.1 = p.1) _ _))).trans
      (Finset.choose_property (fun q : V × V ↦ q.2 = w.1) _ _)

/-- For every `u : S.rowSet`, `(u.1, (S.toEquiv u).1) ∈ S.pairs`. -/
@[simp] theorem toEquiv_mem_pairs [DecidableEq V] (S : MinorSpec V) (u : S.rowSet) :
    (u.1, (S.toEquiv u).1) ∈ S.pairs := by
  dsimp only [toEquiv, Equiv.coe_fn_mk]
  let p := S.pairs.choose (fun q : V × V ↦ q.1 = u.1) (S.existsUnique_of_mem_rowSet u.2)
  exact (Prod.ext (Finset.choose_property (fun q : V × V ↦ q.1 = u.1) S.pairs
    (S.existsUnique_of_mem_rowSet u.2)).symm rfl : (u.1, p.2) = p) ▸ Finset.choose_mem _ _ _

/-- For every `w : S.colSet`, `((S.toEquiv.symm w).1, w.1) ∈ S.pairs`. -/
@[simp] theorem toEquiv_symm_mem_pairs [DecidableEq V] (S : MinorSpec V) (w : S.colSet) :
    ((S.toEquiv.symm w).1, w.1) ∈ S.pairs := by
  dsimp only [toEquiv, Equiv.coe_fn_symm_mk]
  let p := S.pairs.choose (fun q : V × V ↦ q.2 = w.1) (S.existsUnique_of_mem_colSet w.2)
  exact (Prod.ext rfl (Finset.choose_property (fun q : V × V ↦ q.2 = w.1) S.pairs
    (S.existsUnique_of_mem_colSet w.2)).symm : (p.1, w.1) = p) ▸ Finset.choose_mem _ _ _

/-- Characterization of `(S.toEquiv u).1 = w` in terms of membership in `S.pairs`. -/
theorem toEquiv_apply_eq_iff [DecidableEq V] (S : MinorSpec V) (u : S.rowSet) (w : V) :
    (S.toEquiv u).1 = w ↔ (u.1, w) ∈ S.pairs :=
  ⟨fun h ↦ h ▸ S.toEquiv_mem_pairs u,
   fun h ↦ congrArg Prod.snd (S.inj_fst _ (S.toEquiv_mem_pairs u) _ h rfl)⟩

/-- Characterization of `(S.toEquiv.symm w).1 = u` in terms of membership in `S.pairs`. -/
theorem toEquiv_symm_apply_eq_iff [DecidableEq V] (S : MinorSpec V) (w : S.colSet) (u : V) :
    (S.toEquiv.symm w).1 = u ↔ (u, w.1) ∈ S.pairs :=
  ⟨fun h ↦ h ▸ S.toEquiv_symm_mem_pairs w,
   fun h ↦ congrArg Prod.fst (S.inj_snd _ (S.toEquiv_symm_mem_pairs w) _ h rfl)⟩

/-- Cardinality of `S.rowSet` equals `S.pairs.card`. -/
theorem rowSet_card [DecidableEq V] (S : MinorSpec V) : S.rowSet.card = S.pairs.card :=
  Finset.card_image_of_injOn fun p hp q hq h ↦ S.inj_fst p hp q hq h

/-- Cardinality of `S.colSet` equals `S.pairs.card`. -/
theorem colSet_card [DecidableEq V] (S : MinorSpec V) : S.colSet.card = S.pairs.card :=
  Finset.card_image_of_injOn fun p hp q hq h ↦ S.inj_snd p hp q hq h

/-- Swapping coordinates `(u, w) ↦ (w, u)` of every pair in `S : MinorSpec V`. -/
def swap (S : MinorSpec V) : MinorSpec V where
  pairs := S.pairs.map (Equiv.prodComm V V).toEmbedding
  inj_fst _ hp _ hq h1 := by
    rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
    exact congrArg (Equiv.prodComm V V).toEmbedding (S.inj_snd p' hp' q' hq' (by simpa using h1))
  inj_snd _ hp _ hq h2 := by
    rcases Finset.mem_map.mp hp with ⟨p', hp', rfl⟩
    rcases Finset.mem_map.mp hq with ⟨q', hq', rfl⟩
    exact congrArg (Equiv.prodComm V V).toEmbedding (S.inj_fst p' hp' q' hq' (by simpa using h2))

/-- Membership characterization for `(S.swap).pairs`. -/
@[simp, grind =] theorem mem_swap_pairs (S : MinorSpec V) (p : V × V) :
    p ∈ S.swap.pairs ↔ (p.2, p.1) ∈ S.pairs := by
  simp only [swap, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.prodComm_apply]
  exact ⟨fun ⟨_, hq, h⟩ ↦ h ▸ hq, fun h ↦ ⟨(p.2, p.1), h, Prod.ext rfl rfl⟩⟩

/-- Swapping twice recovers the original minor specification. -/
@[simp, grind =] theorem swap_swap (S : MinorSpec V) : S.swap.swap = S := by ext; simp

/-- The row set of `S.swap` is `S.colSet`. -/
@[simp, grind =] theorem swap_rowSet [DecidableEq V] (S : MinorSpec V) :
    S.swap.rowSet = S.colSet := by ext; simp

/-- The column set of `S.swap` is `S.rowSet`. -/
@[simp, grind =] theorem swap_colSet [DecidableEq V] (S : MinorSpec V) :
    S.swap.colSet = S.rowSet := by ext; simp

/-- Diagonal minor specification `{(u, u) | u ∈ U}` associated to a vertex subset `U`. -/
def diag (U : Finset V) : MinorSpec V where
  pairs := U.map ⟨fun v ↦ (v, v), fun _ _ h ↦ (Prod.mk.inj h).1⟩
  inj_fst _ hp _ hq h := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hq
    cases h; rfl
  inj_snd _ hp _ hq h := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hp; obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hq
    cases h; rfl

/-- Membership characterization for `(MinorSpec.diag U).pairs`. -/
@[simp, grind =] theorem mem_diag_pairs (U : Finset V) (p : V × V) :
    p ∈ (diag U).pairs ↔ p.1 ∈ U ∧ p.1 = p.2 := by
  simp only [diag, Finset.mem_map]
  exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ ⟨hu, rfl⟩, fun ⟨hu, h12⟩ ↦ ⟨p.1, hu, Prod.ext rfl h12⟩⟩

/-- The row set of `MinorSpec.diag U` is `U`. -/
@[simp, grind =] theorem diag_rowSet [DecidableEq V] (U : Finset V) :
    (diag U).rowSet = U := by ext; simp

/-- The column set of `MinorSpec.diag U` is `U`. -/
@[simp, grind =] theorem diag_colSet [DecidableEq V] (U : Finset V) :
    (diag U).colSet = U := by ext; simp [eq_comm]

/-- Minor specification `[\mathbf{u}, \mathbf{w}]` from duplicate-free vertex lists. -/
def ofList (u w : List V) (hu : u.Nodup) (hw : w.Nodup) (hlen : u.length = w.length) :
    MinorSpec V where
  pairs := ⟨Multiset.ofList (u.zip w),
    List.Nodup.of_map Prod.fst ((List.map_fst_zip (le_of_eq hlen)).symm ▸ hu)⟩
  inj_fst _ hp _ hq hpq := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hij := hu.getElem_inj_iff.mp (by simpa only [List.getElem_zip] using hpq :
      u[i]'(hi.trans_le (List.length_zip.trans_le (min_le_left _ _))) =
        u[j]'(hj.trans_le (List.length_zip.trans_le (min_le_left _ _)))); subst hij; rfl
  inj_snd _ hp _ hq hpq := by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
    have hij := hw.getElem_inj_iff.mp (by simpa only [List.getElem_zip] using hpq :
      w[i]'(hi.trans_le (List.length_zip.trans_le (min_le_right _ _))) =
        w[j]'(hj.trans_le (List.length_zip.trans_le (min_le_right _ _)))); subst hij; rfl

/-- Membership characterization for `(MinorSpec.ofList u w hu hw hlen).pairs`. -/
@[simp, grind =] theorem mem_ofList_pairs (u w : List V) (hu : u.Nodup) (hw : w.Nodup)
    (hlen : u.length = w.length) (p : V × V) :
    p ∈ (ofList u w hu hw hlen).pairs ↔ p ∈ u.zip w := Iff.rfl

/-- Empty minor specification `⊥ : MinorSpec V` corresponding to the full determinant. -/
instance instBot : Bot (MinorSpec V) := ⟨⟨∅, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩⟩

/-- The pairs finset of `⊥ : MinorSpec V` is empty. -/
@[simp, grind =] theorem bot_pairs : (⊥ : MinorSpec V).pairs = ∅ := rfl

/-- The row set of `⊥ : MinorSpec V` is empty. -/
@[simp, grind =] theorem bot_rowSet [DecidableEq V] : (⊥ : MinorSpec V).rowSet = ∅ := rfl

/-- The column set of `⊥ : MinorSpec V` is empty. -/
@[simp, grind =] theorem bot_colSet [DecidableEq V] : (⊥ : MinorSpec V).colSet = ∅ := rfl

/-- Decidable equality on `MinorSpec V`. -/
instance instDecidableEq [DecidableEq V] : DecidableEq (MinorSpec V) :=
  fun S₁ S₂ ↦ decidable_of_iff (S₁.pairs = S₂.pairs) (by rw [MinorSpec.ext_iff])

/-- Fintype instance on `MinorSpec V`. -/
noncomputable instance instFintype [Fintype V] : Fintype (MinorSpec V) := by
  classical
  exact Fintype.ofEquiv {s : Finset (V × V) //
      (∀ p ∈ s, ∀ q ∈ s, p.1 = q.1 → p = q) ∧ (∀ p ∈ s, ∀ q ∈ s, p.2 = q.2 → p = q)}
    ⟨fun s ↦ ⟨s.1, s.2.1, s.2.2⟩, fun S ↦ ⟨S.pairs, S.inj_fst, S.inj_snd⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end MinorSpec

/-- A *restricted contributor* `r : RestrictedContributor G S` is a contributor of `G` satisfying
`r.toContributor.perm u = w` for every pair `(u, w) ∈ S.pairs`. -/
@[ext] structure RestrictedContributor (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) where
  /-- Underlying contributor of `G`. -/ toContributor : Contributor G
  /-- Restriction condition matching the pairings in `S`. -/
  maps_spec : ∀ p ∈ S.pairs, toContributor.perm p.1 = p.2

namespace RestrictedContributor

/-- Restricted contributors at `⊥` are canonically equivalent to all contributors of `G`. -/
def equivBot (G : SignedIncidenceHypergraph V E I) : RestrictedContributor G ⊥ ≃ Contributor G :=
  ⟨fun r ↦ r.toContributor, fun c ↦ ⟨c, fun _ hp ↦ False.elim (Finset.notMem_empty _ hp)⟩,
    fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Decidable equality on `RestrictedContributor G S`. -/
instance instDecidableEq [Fintype V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
      : DecidableEq (RestrictedContributor G S) :=
  fun r₁ r₂ ↦ decidable_of_iff (r₁.toContributor = r₂.toContributor)
    (by rw [RestrictedContributor.ext_iff])

/-- Fintype instance on `RestrictedContributor G S`. -/
noncomputable instance instFintype [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) : Fintype (RestrictedContributor G S)
      := by
  classical
  exact Fintype.ofEquiv {c : Contributor G // ∀ p ∈ S.pairs, c.perm p.1 = p.2}
    ⟨fun c ↦ ⟨c.1, c.2⟩, fun r ↦ ⟨r.toContributor, r.maps_spec⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end RestrictedContributor

/-- A *reduced contributor* `c : ReducedContributor G S` assigns one $P_1$-map of `G` at each
`v ∉ S.rowSet` whose head vertices avoid `S.colSet` and induce a bijection `S.rowSetᶜ ≃ S.colSetᶜ`.
-/
@[ext] structure ReducedContributor (G : SignedIncidenceHypergraph V E I) [DecidableEq V]
    (S : MinorSpec V) where
  /-- $P_1$-step assigned to each vertex outside `S.rowSet`. -/
  step : {v : V // v ∉ S.rowSet} → G.P1Map
  /-- Every assigned $P_1$-step begins at `v.1`. -/ tail_port : ∀ v, (step v).tailVertex = v.1
  /-- Head vertices of all assigned steps avoid `S.colSet`. -/
  head_notMem : ∀ v, (step v).headVertex ∉ S.colSet
  /-- The head map induces a bijection from `S.rowSetᶜ` onto `S.colSetᶜ`. -/
  bijective_head : Function.Bijective
    (fun v ↦ (⟨(step v).headVertex, head_notMem v⟩ : {w : V // w ∉ S.colSet}))

namespace ReducedContributor

/-- Bijection `{v : V // v ∉ S.rowSet} ≃ {w : V // w ∉ S.colSet}` induced by `c`. -/
noncomputable def headEquiv [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c : ReducedContributor G S) : {v : V // v ∉ S.rowSet} ≃ {w : V // w ∉ S.colSet} :=
  Equiv.ofBijective _ c.bijective_head

/-- Evaluation of `c.headEquiv` at `v`. -/
@[simp, grind =] theorem headEquiv_apply [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) (v : {v : V // v ∉ S.rowSet}) :
    (c.headEquiv v).1 = (c.step v).headVertex := rfl

/-- Canonical unreduced permutation extending `S.toEquiv` on `S.rowSet` and `c.headEquiv` off it. -/
noncomputable def unreducedPerm [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V}
    (c : ReducedContributor G S) : Equiv.Perm V where
  toFun v := if hv : v ∈ S.rowSet then (S.toEquiv ⟨v, hv⟩).1 else (c.step ⟨v, hv⟩).headVertex
  invFun w := if hw : w ∈ S.colSet then (S.toEquiv.symm ⟨w, hw⟩).1 else (c.headEquiv.symm ⟨w, hw⟩).1
  left_inv v := by
    dsimp only; by_cases hv : v ∈ S.rowSet
    · rw [dite_eq_left hv, dite_eq_left (S.toEquiv ⟨v, hv⟩).2]
      exact congrArg Subtype.val (S.toEquiv.symm_apply_apply ⟨v, hv⟩)
    · rw [dite_eq_right hv, dite_eq_right (c.head_notMem ⟨v, hv⟩)]
      exact congrArg Subtype.val (c.headEquiv.symm_apply_apply ⟨v, hv⟩)
  right_inv w := by
    dsimp only; by_cases hw : w ∈ S.colSet
    · rw [dite_eq_left hw, dite_eq_left (S.toEquiv.symm ⟨w, hw⟩).2]
      exact congrArg Subtype.val (S.toEquiv.apply_symm_apply ⟨w, hw⟩)
    · rw [dite_eq_right hw, dite_eq_right (c.headEquiv.symm ⟨w, hw⟩).2]
      exact congrArg Subtype.val (c.headEquiv.apply_symm_apply ⟨w, hw⟩)

/-- Evaluation of `c.unreducedPerm` at `v ∈ S.rowSet`. -/
@[simp, grind =] theorem unreducedPerm_apply_of_mem [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    {v : V} (hv : v ∈ S.rowSet) : c.unreducedPerm v = (S.toEquiv ⟨v, hv⟩).1 := dite_eq_left hv

/-- Evaluation of `c.unreducedPerm` on any pair `(u, w) ∈ S.pairs`. -/
theorem unreducedPerm_apply_of_mem_pairs [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) {p : V × V} (hp : p ∈ S.pairs) :
    c.unreducedPerm p.1 = p.2 := by
  rw [c.unreducedPerm_apply_of_mem ((S.mem_rowSet p.1).mpr ⟨p.2, hp⟩), S.toEquiv_apply_eq_iff]
  exact hp

/-- Evaluation of `c.unreducedPerm` at `v ∉ S.rowSet`. -/
@[simp, grind =] theorem unreducedPerm_apply_of_notMem [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    {v : V} (hv : v ∉ S.rowSet) :
    c.unreducedPerm v = (c.step ⟨v, hv⟩).headVertex := dite_eq_right hv

/-- Evaluation of `c.unreducedPerm.symm` at `w ∈ S.colSet`. -/
@[simp, grind =] theorem unreducedPerm_symm_apply_of_mem [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    {w : V} (hw : w ∈ S.colSet) :
    c.unreducedPerm.symm w = (S.toEquiv.symm ⟨w, hw⟩).1 := dite_eq_left hw

/-- Evaluation of `c.unreducedPerm.symm` at `w ∉ S.colSet`. -/
@[simp, grind =] theorem unreducedPerm_symm_apply_of_notMem [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    {w : V} (hw : w ∉ S.colSet) :
    c.unreducedPerm.symm w = (c.headEquiv.symm ⟨w, hw⟩).1 := dite_eq_right hw

/-- Membership in `S.rowSet` is equivalent to mapping into `S.colSet` under `c.unreducedPerm`. -/
theorem unreducedPerm_mem_colSet_iff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) (v : V) :
    c.unreducedPerm v ∈ S.colSet ↔ v ∈ S.rowSet := by
  by_cases hv : v ∈ S.rowSet
  · rw [c.unreducedPerm_apply_of_mem hv]; exact iff_of_true (S.toEquiv ⟨v, hv⟩).2 hv
  · rw [c.unreducedPerm_apply_of_notMem hv]; exact iff_of_false (c.head_notMem ⟨v, hv⟩) hv

/-- Decidable equality on `ReducedContributor G S`. -/
instance instDecidableEq [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} : DecidableEq (ReducedContributor G S)
      :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.step = c₂.step) (by rw [ReducedContributor.ext_iff])

/-- Fintype instance on `ReducedContributor G S`. -/
noncomputable instance instFintype [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) : Fintype (ReducedContributor G S) := by
  classical
  exact Fintype.ofEquiv {f : {v : V // v ∉ S.rowSet} → G.P1Map //
      (∀ v, (f v).tailVertex = v.1) ∧ ∃ hnot : ∀ v, (f v).headVertex ∉ S.colSet,
        Function.Bijective (fun v ↦ (⟨(f v).headVertex, hnot v⟩ : {w : V // w ∉ S.colSet}))}
    ⟨fun f ↦ ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩,
      fun c ↦ ⟨c.step, c.tail_port, c.head_notMem, c.bijective_head⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

end ReducedContributor

namespace RestrictedContributor

/-- Restrict a `RestrictedContributor G S` to `{v : V // v ∉ S.rowSet}`. -/
def toReduced [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (r : RestrictedContributor G S) : ReducedContributor G S where
  step v := r.toContributor.step v.1
  tail_port v := r.toContributor.tail_port v.1
  head_notMem v hmem := by
    obtain ⟨u, hu⟩ := (S.mem_colSet _).mp hmem
    exact v.2 ((r.toContributor.perm.injective (r.maps_spec _ hu)) ▸ (S.mem_rowSet u).mpr ⟨_, hu⟩)
  bijective_head :=
    ⟨fun _ _ h ↦ Subtype.ext (r.toContributor.perm.injective (congrArg Subtype.val h)),
     fun ⟨w, hw⟩ ↦ ⟨⟨r.toContributor.perm.symm w, fun hrow ↦ by
         obtain ⟨u, hu⟩ := (S.mem_rowSet _).mp hrow
         have heq := r.maps_spec _ hu; dsimp only at heq
         rw [r.toContributor.perm.apply_symm_apply] at heq; rw [← heq] at hu
         exact hw ((S.mem_colSet w).mpr ⟨_, hu⟩)⟩,
       Subtype.ext (r.toContributor.perm.apply_symm_apply w)⟩⟩

/-- The unreduced permutation of `r.toReduced` coincides with `r.toContributor.perm`. -/
@[simp, grind =] theorem toReduced_unreducedPerm [DecidableEq V]
  {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (r : RestrictedContributor G S) :
    r.toReduced.unreducedPerm = r.toContributor.perm := by
  ext v; by_cases hv : v ∈ S.rowSet
  · rw [ReducedContributor.unreducedPerm_apply_of_mem _ hv]
    exact (r.maps_spec _ (S.toEquiv_mem_pairs ⟨v, hv⟩)).symm
  · rw [ReducedContributor.unreducedPerm_apply_of_notMem _ hv]; rfl

end RestrictedContributor

namespace Contributor

/-- Canonical equivalence between all contributors of `G` and reduced contributors at `⊥`. -/
def equivReducedBot [DecidableEq V] (G : SignedIncidenceHypergraph V E I) :
    Contributor G ≃ ReducedContributor G ⊥ where
  toFun c :=
    { step := fun v ↦ c.step v.1
      tail_port := fun v ↦ c.tail_port v.1
      head_notMem := fun _ h ↦ Finset.notMem_empty _ h
      bijective_head := ⟨fun _ _ h ↦ Subtype.ext (c.perm.injective (congrArg Subtype.val h)),
        fun ⟨w, _⟩ ↦ ⟨⟨c.perm.symm w, Finset.notMem_empty _⟩,
          Subtype.ext (c.perm.apply_symm_apply w)⟩⟩ }
  invFun r :=
    { step := fun v ↦ r.step ⟨v, Finset.notMem_empty v⟩
      tail_port := fun v ↦ r.tail_port ⟨v, Finset.notMem_empty v⟩
      bijective_head := ⟨fun _ _ h ↦ congrArg Subtype.val (r.bijective_head.1 (Subtype.ext h)),
        fun w ↦ let ⟨⟨v, _⟩, hv⟩ := r.bijective_head.2 ⟨w, Finset.notMem_empty w⟩
          ⟨v, congrArg Subtype.val hv⟩⟩ }
  left_inv _ := rfl; right_inv _ := rfl

/-- Step evaluation of `equivReducedBot G c`. -/
@[simp, grind =] theorem equivReducedBot_apply_step [DecidableEq V]
    (G : SignedIncidenceHypergraph V E I) (c : Contributor G)
    (v : {v : V // v ∉ (⊥ : MinorSpec V).rowSet}) :
    (equivReducedBot G c).step v = c.step v.1 := rfl

/-- The unreduced permutation of `equivReducedBot G c` equals `c.perm`. -/
@[simp, grind =] theorem equivReducedBot_unreducedPerm [DecidableEq V]
    (G : SignedIncidenceHypergraph V E I) (c : Contributor G) :
    (equivReducedBot G c).unreducedPerm = c.perm := by
  ext v; rw [ReducedContributor.unreducedPerm_apply_of_notMem _ (Finset.notMem_empty v)]; rfl

end Contributor

/-! ### Zero-Loading $G^0$ -/

/-- The *zero-loading* `zeroLoading G` extends `G` with an edge `Sum.inr (u, w)` and boundary
incidences `(u, w, false)` at `u` and `(u, w, true)` at `w` for every `(u, w) : V × V`. -/
def zeroLoading (G : SignedIncidenceHypergraph V E I) :
    SignedIncidenceHypergraph V (E ⊕ (V × V)) (I ⊕ (V × V × Bool)) where
  port x := match x with
    | Sum.inl i => G.port i | Sum.inr (u, _, false) => u | Sum.inr (_, w, true) => w
  attach x := match x with
    | Sum.inl i => Sum.inl (G.attach i) | Sum.inr (u, w, _) => Sum.inr (u, w)
  sign x := match x with | Sum.inl i => G.sign i | Sum.inr _ => 1

/-- Port of `zeroLoading G` on original incidences. -/
@[simp, grind =] theorem zeroLoading_port_inl (G : SignedIncidenceHypergraph V E I) (i : I) :
    (zeroLoading G).port (Sum.inl i) = G.port i := rfl

/-- Port of `zeroLoading G` on added source incidences. -/
@[simp, grind =] theorem zeroLoading_port_inr_false (G : SignedIncidenceHypergraph V E I) (u w : V)
  :
    (zeroLoading G).port (Sum.inr (u, w, false)) = u := rfl

/-- Port of `zeroLoading G` on added target incidences. -/
@[simp, grind =] theorem zeroLoading_port_inr_true (G : SignedIncidenceHypergraph V E I) (u w : V) :
    (zeroLoading G).port (Sum.inr (u, w, true)) = w := rfl

/-- Attachment of `zeroLoading G` on original incidences. -/
@[simp, grind =] theorem zeroLoading_attach_inl (G : SignedIncidenceHypergraph V E I) (i : I) :
    (zeroLoading G).attach (Sum.inl i) = Sum.inl (G.attach i) := rfl

/-- Attachment of `zeroLoading G` on added incidences. -/
@[simp, grind =] theorem zeroLoading_attach_inr (G : SignedIncidenceHypergraph V E I) (u w : V)
    (b : Bool) : (zeroLoading G).attach (Sum.inr (u, w, b)) = Sum.inr (u, w) := rfl

/-- Sign of `zeroLoading G` on original incidences. -/
@[simp, grind =] theorem zeroLoading_sign_inl (G : SignedIncidenceHypergraph V E I) (i : I) :
    (zeroLoading G).sign (Sum.inl i) = G.sign i := rfl

/-- Incidence weights in `zeroLoading G`, equal to `(G.sign i : ℤ)` on `G` and `0` elsewhere. -/
def zeroLoadingWeight (G : SignedIncidenceHypergraph V E I) : I ⊕ (V × V × Bool) → ℤ
  | Sum.inl i => (G.sign i : ℤ) | Sum.inr _ => 0

/-- Weight of an original incidence in `zeroLoading G`. -/
@[simp, grind =] theorem zeroLoadingWeight_inl (G : SignedIncidenceHypergraph V E I) (i : I) :
    zeroLoadingWeight G (Sum.inl i) = (G.sign i : ℤ) := rfl

/-- Weight of an added incidence in `zeroLoading G`. -/
@[simp, grind =] theorem zeroLoadingWeight_inr (G : SignedIncidenceHypergraph V E I)
  (x : V × V × Bool) :
    zeroLoadingWeight G (Sum.inr x) = 0 := rfl

/-- Step weight `-(w(tailInc) * w(headInc))` of a $P_1$-map in `zeroLoading G`. -/
def zeroLoadingStepWeight (G : SignedIncidenceHypergraph V E I) (m : (zeroLoading G).P1Map) : ℤ :=
  -(zeroLoadingWeight G m.tailInc * zeroLoadingWeight G m.headInc)

/-- Unfolding lemma for `zeroLoadingStepWeight`. -/
theorem zeroLoadingStepWeight_def (G : SignedIncidenceHypergraph V E I) (m : (zeroLoading G).P1Map)
    :
    zeroLoadingStepWeight G m =
      -(zeroLoadingWeight G m.tailInc * zeroLoadingWeight G m.headInc) := rfl

theorem zeroLoadingStepWeight_ne_zero_iff (G : SignedIncidenceHypergraph V E I)
    (m : (zeroLoading G).P1Map) : zeroLoadingStepWeight G m ≠ 0 ↔
      ∃ i j : I, m.tailInc = Sum.inl i ∧ m.headInc = Sum.inl j := by
  rcases m with ⟨t, h, hatt⟩; cases t with
  | inl i => cases h with
    | inl j =>
      simp only [zeroLoadingStepWeight_def, zeroLoadingWeight_inl, ne_eq, neg_eq_zero,
        Sum.inl.injEq]
      exact iff_of_true (Int.mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)) ⟨i, j, rfl, rfl⟩
    | inr x => rcases x with ⟨u, w, b⟩; simp at hatt
  | inr x => simp [zeroLoadingStepWeight_def]

/-- Reduced contributor assignments in `zeroLoading G`. -/
@[ext] structure ZeroLoadedReduced (G : SignedIncidenceHypergraph V E I) [DecidableEq V]
    (S : MinorSpec V) where
  /-- Underlying reduced contributor in `zeroLoading G`. -/
  toReduced : ReducedContributor (zeroLoading G) S

namespace ZeroLoadedReduced

/-- Unreduced permutation associated to a reduced contributor in `zeroLoading G`. -/
noncomputable def unreducedPerm [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V}
    (c : ZeroLoadedReduced G S) : Equiv.Perm V := c.toReduced.unreducedPerm

/-- Every `c : ZeroLoadedReduced G S` arises from a restricted contributor in `zeroLoading G`. -/
theorem exists_restricted [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c : ZeroLoadedReduced G S) :
    ∃ r : RestrictedContributor (zeroLoading G) S, r.toReduced = c.toReduced := by
  let f : V → (zeroLoading G).P1Map := fun v ↦
    if hv : v ∈ S.rowSet then
      ⟨Sum.inr (v, (S.toEquiv ⟨v, hv⟩).1, false), Sum.inr (v, (S.toEquiv ⟨v, hv⟩).1, true), rfl⟩
    else c.toReduced.step ⟨v, hv⟩
  have htail : ∀ v, (f v).tailVertex = v := fun v ↦ by
    by_cases hv : v ∈ S.rowSet
    · simp [f, hv, SignedIncidenceHypergraph.P1Map.tailVertex_def]
    · dsimp only [f]; rw [dite_eq_right hv]; exact c.toReduced.tail_port ⟨v, hv⟩
  have hhead : ∀ v, (f v).headVertex = c.toReduced.unreducedPerm v := fun v ↦ by
    by_cases hv : v ∈ S.rowSet <;> simp [f, hv, SignedIncidenceHypergraph.P1Map.headVertex_def]
  refine ⟨⟨⟨f, htail, by simpa only [hhead] using c.toReduced.unreducedPerm.bijective⟩,
    fun p hp ↦ by simp [Contributor.perm_apply, hhead,
      c.toReduced.unreducedPerm_apply_of_mem_pairs hp]⟩, ?_⟩
  apply ReducedContributor.ext; funext v
  dsimp only [RestrictedContributor.toReduced, f]; rw [dite_eq_right v.2]

/-- A reduced contributor in `zeroLoading G` is *nonzero* when every step weight is nonzero. -/
def IsNonzero [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c : ZeroLoadedReduced G S) : Prop := ∀ v, zeroLoadingStepWeight G (c.toReduced.step v) ≠ 0

/-- Characterization of `c.IsNonzero` by nonvanishing of the product of step weights. -/
theorem isNonzero_iff_prod_ne_zero [Fintype V] [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ZeroLoadedReduced G S) : c.IsNonzero ↔
      (∏ v : {v : V // v ∉ S.rowSet}, zeroLoadingStepWeight G (c.toReduced.step v)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]; simp [IsNonzero]

/-- Characterization of `c.IsNonzero` as all incidences coming from `Sum.inl`. -/
theorem isNonzero_iff_exists_inl [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V}
    (c : ZeroLoadedReduced G S) : c.IsNonzero ↔ ∀ v, ∃ i j : I,
      (c.toReduced.step v).tailInc = Sum.inl i ∧ (c.toReduced.step v).headInc = Sum.inl j := by
  simp only [IsNonzero, zeroLoadingStepWeight_ne_zero_iff]

/-- Decidability of `ZeroLoadedReduced.IsNonzero`. -/
instance instDecidablePredIsNonzero [Fintype V] [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} : DecidablePred (IsNonzero (G := G) (S := S)) :=
  fun _ ↦ Fintype.decidableForallFintype

/-- Decidable equality on `ZeroLoadedReduced G S`. -/
instance instDecidableEq [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} : DecidableEq (ZeroLoadedReduced G S) :=
  fun c₁ c₂ ↦ decidable_of_iff (c₁.toReduced = c₂.toReduced) (by rw [ZeroLoadedReduced.ext_iff])

/-- Fintype instance on `ZeroLoadedReduced G S`. -/
noncomputable instance instFintype [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype I] (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) :
    Fintype (ZeroLoadedReduced G S) := Fintype.ofEquiv (ReducedContributor (zeroLoading G) S)
  ⟨ZeroLoadedReduced.mk, ZeroLoadedReduced.toReduced, fun _ ↦ rfl, fun _ ↦ rfl⟩

end ZeroLoadedReduced

/-- Alias for `ZeroLoadedReduced.IsNonzero`. -/
abbrev IsNonzeroReduced [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ZeroLoadedReduced G S) : Prop :=
  c.IsNonzero

/-- Lift a $P_1$-map of `G` to `zeroLoading G`. -/
def liftP1MapToZeroLoading {G : SignedIncidenceHypergraph V E I} (m : G.P1Map)
    : (zeroLoading G).P1Map :=
  ⟨Sum.inl m.tailInc, Sum.inl m.headInc, congrArg Sum.inl m.attach_eq⟩

@[simp, grind =] theorem liftP1MapToZeroLoading_tailInc {G : SignedIncidenceHypergraph V E I}
    (m : G.P1Map) : (liftP1MapToZeroLoading m).tailInc = Sum.inl m.tailInc := rfl

@[simp, grind =] theorem liftP1MapToZeroLoading_headInc {G : SignedIncidenceHypergraph V E I}
    (m : G.P1Map) : (liftP1MapToZeroLoading m).headInc = Sum.inl m.headInc := rfl

@[simp, grind =] theorem liftP1MapToZeroLoading_tailVertex {G : SignedIncidenceHypergraph V E I}
    (m : G.P1Map) : (liftP1MapToZeroLoading m).tailVertex = m.tailVertex := rfl

@[simp, grind =] theorem liftP1MapToZeroLoading_headVertex {G : SignedIncidenceHypergraph V E I}
    (m : G.P1Map) : (liftP1MapToZeroLoading m).headVertex = m.headVertex := rfl

@[simp, grind =] theorem liftP1MapToZeroLoading_edge {G : SignedIncidenceHypergraph V E I}
    (m : G.P1Map) : (liftP1MapToZeroLoading m).edge = Sum.inl m.edge := rfl

@[simp, grind =] theorem liftP1MapToZeroLoading_stepSign {G : SignedIncidenceHypergraph V E I}
    (m : G.P1Map) : (liftP1MapToZeroLoading m).stepSign = m.stepSign := rfl

theorem liftP1MapToZeroLoading_inj {G : SignedIncidenceHypergraph V E I} :
    Function.Injective (liftP1MapToZeroLoading (G := G)) := fun _ _ h ↦ by
  ext
  · exact Sum.inl.inj (congrArg SignedIncidenceHypergraph.P1Map.tailInc h)
  · exact Sum.inl.inj (congrArg SignedIncidenceHypergraph.P1Map.headInc h)

/-- Extract the underlying $P_1$-map in `G` from a nonzero step in `zeroLoading G`. -/
def nonzeroStepExtract [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ZeroLoadedReduced G S) (hc : c.IsNonzero)
    (v : {v : V // v ∉ S.rowSet}) :
    {m : G.P1Map // liftP1MapToZeroLoading m = c.toReduced.step v} := by
  let step := c.toReduced.step v
  cases ht : step.tailInc with
  | inl i => cases hh : step.headInc with
    | inl j =>
      have hatt : G.attach i = G.attach j := by
        have h := step.attach_eq; rw [ht, hh] at h; exact Sum.inl.inj h
      refine ⟨⟨i, j, hatt⟩, ?_⟩; ext <;> [exact ht.symm; exact hh.symm]
    | inr x => exfalso; exact hc v (by simp [zeroLoadingStepWeight_def, step, hh])
  | inr x => exfalso; exact hc v (by simp [zeroLoadingStepWeight_def, step, ht])

/-- Explicit bijection between nonzero reduced contributors in `zeroLoading G` and reduced
contributors in `G`. -/
def nonzeroReducedEquiv [DecidableEq V] (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) :
    {c : ZeroLoadedReduced G S // c.IsNonzero} ≃ ReducedContributor G S where
  toFun c :=
    have hhead : ∀ v, (nonzeroStepExtract c.1 c.2 v).1.headVertex =
        (c.1.toReduced.step v).headVertex := fun v ↦ by
      rw [← liftP1MapToZeroLoading_headVertex, (nonzeroStepExtract c.1 c.2 v).2]
    { step := fun v ↦ (nonzeroStepExtract c.1 c.2 v).1
      tail_port := fun v ↦ by
        rw [← liftP1MapToZeroLoading_tailVertex, (nonzeroStepExtract c.1 c.2 v).2]
        exact c.1.toReduced.tail_port v
      head_notMem := fun v ↦ (hhead v).symm ▸ c.1.toReduced.head_notMem v
      bijective_head := by simpa only [hhead] using c.1.toReduced.bijective_head }
  invFun c :=
    ⟨⟨{ step := fun v ↦ liftP1MapToZeroLoading (c.step v), tail_port := c.tail_port
        head_notMem := c.head_notMem, bijective_head := c.bijective_head }⟩,
      fun v ↦ by simp [zeroLoadingStepWeight_def]⟩
  left_inv c := Subtype.ext (ZeroLoadedReduced.ext (ReducedContributor.ext
    (funext fun v ↦ (nonzeroStepExtract c.1 c.2 v).2)))
  right_inv c := ReducedContributor.ext
    (funext fun v ↦ liftP1MapToZeroLoading_inj (nonzeroStepExtract _ _ v).2)

/-- Step evaluation of `nonzeroReducedEquiv G S`. -/
@[simp, grind =] theorem nonzeroReducedEquiv_apply_step [DecidableEq V]
    (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V)
    (c : {c : ZeroLoadedReduced G S // c.IsNonzero}) (v : {v : V // v ∉ S.rowSet}) :
    (nonzeroReducedEquiv G S c).step v = (nonzeroStepExtract c.1 c.2 v).1 := rfl

/-- Step evaluation of `(nonzeroReducedEquiv G S).symm`. -/
@[simp, grind =] theorem nonzeroReducedEquiv_symm_step [DecidableEq V]
    (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V) (c : ReducedContributor G S)
    (v : {v : V // v ∉ S.rowSet}) : ((nonzeroReducedEquiv G S).symm c).1.toReduced.step v =
      liftP1MapToZeroLoading (c.step v) := rfl

/-! ### Tail-Equivalence, Head-Equivalence, and Edge-Monic Predicates -/

namespace Contributor

/-- Two contributors are *tail-equivalent* when they share the same tail incidence at every vertex
(equivalently, the same set of tail-incidences). -/
def TailEquiv {G : SignedIncidenceHypergraph V E I} (c₁ c₂ : Contributor G) : Prop :=
  ∀ v, (c₁.step v).tailInc = (c₂.step v).tailInc

@[grind =] theorem tailEquiv_iff {G : SignedIncidenceHypergraph V E I} (c₁ c₂ : Contributor G) :
    c₁.TailEquiv c₂ ↔ ∀ v, (c₁.step v).tailInc = (c₂.step v).tailInc := Iff.rfl

/-- Two contributors are *head-equivalent* when they share the same head incidence landing at every
vertex `w : V` (equivalently, the same set of head-incidences). -/
def HeadEquiv {G : SignedIncidenceHypergraph V E I} (c₁ c₂ : Contributor G) : Prop :=
  ∀ w, (c₁.step (c₁.perm.symm w)).headInc = (c₂.step (c₂.perm.symm w)).headInc

@[grind =] theorem headEquiv_iff {G : SignedIncidenceHypergraph V E I} (c₁ c₂ : Contributor G) :
    c₁.HeadEquiv c₂ ↔
      ∀ w, (c₁.step (c₁.perm.symm w)).headInc = (c₂.step (c₂.perm.symm w)).headInc := Iff.rfl

/-- A contributor `c` is *edge-monic* (`c ∈ mathfrak{M}(G)`) if distinct vertices traverse distinct
hyperedges. -/
def IsEdgeMonic {G : SignedIncidenceHypergraph V E I} (c : Contributor G) : Prop :=
  Function.Injective fun v ↦ (c.step v).edge

@[grind =] theorem isEdgeMonic_iff {G : SignedIncidenceHypergraph V E I} (c : Contributor G) :
    c.IsEdgeMonic ↔ Function.Injective (fun v ↦ (c.step v).edge) := Iff.rfl

/-- Decidability of `Contributor.TailEquiv`. -/
noncomputable instance instDecidableTailEquiv [Fintype V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} : DecidableRel (TailEquiv (G := G)) :=
  fun _ _ ↦ Fintype.decidableForallFintype

/-- Decidability of `Contributor.HeadEquiv`. -/
noncomputable instance instDecidableHeadEquiv [Fintype V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} : DecidableRel (HeadEquiv (G := G)) :=
  fun _ _ ↦ Fintype.decidableForallFintype

/-- Decidability of `Contributor.IsEdgeMonic`. -/
noncomputable instance instDecidablePredIsEdgeMonic [Fintype V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} : DecidablePred (IsEdgeMonic (G := G)) := by
  classical exact fun c ↦ Fintype.decidableInjectiveFintype (fun v ↦ (c.step v).edge)

end Contributor

/-- A restricted contributor is *edge-monic* when its underlying contributor is edge-monic. -/
def RestrictedContributor.IsEdgeMonic {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (r : RestrictedContributor G S) : Prop := r.toContributor.IsEdgeMonic

@[simp, grind =] theorem RestrictedContributor.isEdgeMonic_iff {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (r : RestrictedContributor G S) :
    r.IsEdgeMonic ↔ r.toContributor.IsEdgeMonic := Iff.rfl

namespace ReducedContributor

/-- Two reduced contributors are *tail-equivalent* when they share the same tail incidence at every
unremoved vertex `v ∉ S.rowSet`. -/
def TailEquiv [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c₁ c₂ : ReducedContributor G S) : Prop := ∀ v, (c₁.step v).tailInc = (c₂.step v).tailInc

@[grind =] theorem tailEquiv_iff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c₁ c₂ : ReducedContributor G S) :
    c₁.TailEquiv c₂ ↔ ∀ v, (c₁.step v).tailInc = (c₂.step v).tailInc := Iff.rfl

/-- Two reduced contributors are *head-equivalent* when they share the same head incidence landing
at every unremoved target vertex `w ∉ S.colSet`. -/
def HeadEquiv [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c₁ c₂ : ReducedContributor G S) : Prop :=
  ∀ w, (c₁.step (c₁.headEquiv.symm w)).headInc = (c₂.step (c₂.headEquiv.symm w)).headInc

@[grind =] theorem headEquiv_iff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c₁ c₂ : ReducedContributor G S) : c₁.HeadEquiv c₂ ↔
      ∀ w, (c₁.step (c₁.headEquiv.symm w)).headInc = (c₂.step (c₂.headEquiv.symm w)).headInc :=
  Iff.rfl

/-- A reduced contributor `c` is *edge-monic* if distinct unremoved vertices traverse distinct
hyperedges. -/
def IsEdgeMonic [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c : ReducedContributor G S) : Prop := Function.Injective fun v ↦ (c.step v).edge

@[grind =] theorem isEdgeMonic_iff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) :
    c.IsEdgeMonic ↔ Function.Injective (fun v ↦ (c.step v).edge) := Iff.rfl

/-- Decidability of `ReducedContributor.TailEquiv`. -/
noncomputable instance instDecidableTailEquiv [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} :
    DecidableRel (TailEquiv (G := G) (S := S)) := fun _ _ ↦ Fintype.decidableForallFintype

/-- Decidability of `ReducedContributor.HeadEquiv`. -/
noncomputable instance instDecidableHeadEquiv [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} :
    DecidableRel (HeadEquiv (G := G) (S := S)) := fun _ _ ↦ Fintype.decidableForallFintype

/-- Decidability of `ReducedContributor.IsEdgeMonic`. -/
noncomputable instance instDecidablePredIsEdgeMonic [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} :
    DecidablePred (IsEdgeMonic (G := G) (S := S)) :=
  fun c ↦ Fintype.decidableInjectiveFintype (fun v ↦ (c.step v).edge)

end ReducedContributor

namespace ZeroLoadedReduced

/-- Tail-equivalence on reduced contributors in `zeroLoading G`. -/
def TailEquiv [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c₁ c₂ : ZeroLoadedReduced G S) : Prop := c₁.toReduced.TailEquiv c₂.toReduced

@[simp, grind =] theorem tailEquiv_iff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c₁ c₂ : ZeroLoadedReduced G S) :
    c₁.TailEquiv c₂ ↔ c₁.toReduced.TailEquiv c₂.toReduced := Iff.rfl

/-- Head-equivalence on reduced contributors in `zeroLoading G`. -/
def HeadEquiv [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c₁ c₂ : ZeroLoadedReduced G S) : Prop := c₁.toReduced.HeadEquiv c₂.toReduced

@[simp, grind =] theorem headEquiv_iff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c₁ c₂ : ZeroLoadedReduced G S) :
    c₁.HeadEquiv c₂ ↔ c₁.toReduced.HeadEquiv c₂.toReduced := Iff.rfl

/-- Edge-monicness of a reduced contributor in `zeroLoading G`. -/
def IsEdgeMonic [DecidableEq V] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c : ZeroLoadedReduced G S) : Prop := c.toReduced.IsEdgeMonic

@[simp, grind =] theorem isEdgeMonic_iff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ZeroLoadedReduced G S) :
    c.IsEdgeMonic ↔ c.toReduced.IsEdgeMonic := Iff.rfl

/-- Decidability of `ZeroLoadedReduced.TailEquiv`. -/
noncomputable instance instDecidableTailEquiv [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} :
    DecidableRel (TailEquiv (G := G) (S := S)) :=
  fun c₁ c₂ ↦ ReducedContributor.instDecidableTailEquiv c₁.toReduced c₂.toReduced

/-- Decidability of `ZeroLoadedReduced.HeadEquiv`. -/
noncomputable instance instDecidableHeadEquiv [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} :
    DecidableRel (HeadEquiv (G := G) (S := S)) :=
  fun c₁ c₂ ↦ ReducedContributor.instDecidableHeadEquiv c₁.toReduced c₂.toReduced

/-- Decidability of `ZeroLoadedReduced.IsEdgeMonic`. -/
noncomputable instance instDecidablePredIsEdgeMonic [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} :
    DecidablePred (IsEdgeMonic (G := G) (S := S)) :=
  fun c ↦ ReducedContributor.instDecidablePredIsEdgeMonic c.toReduced

end ZeroLoadedReduced

/-- `nonzeroReducedEquiv G S` preserves edge-monicness. -/
@[simp, grind =] theorem nonzeroReducedEquiv_isEdgeMonic [DecidableEq V]
    (G : SignedIncidenceHypergraph V E I) (S : MinorSpec V)
    (c : {c : ZeroLoadedReduced G S // c.IsNonzero}) :
    (nonzeroReducedEquiv G S c).IsEdgeMonic ↔ c.1.IsEdgeMonic := by
  simp only [ReducedContributor.isEdgeMonic_iff, ZeroLoadedReduced.isEdgeMonic_iff,
    Function.Injective]
  refine ⟨fun h v₁ v₂ heq ↦ h ?_, fun h v₁ v₂ heq ↦ h ?_⟩
  · apply Sum.inl.inj
    rw [← liftP1MapToZeroLoading_edge, ← liftP1MapToZeroLoading_edge,
      nonzeroReducedEquiv_apply_step, nonzeroReducedEquiv_apply_step,
      (nonzeroStepExtract c.1 c.2 v₁).2, (nonzeroStepExtract c.1 c.2 v₂).2, heq]
  · rw [← Sum.inl.injEq, ← liftP1MapToZeroLoading_edge, ← liftP1MapToZeroLoading_edge,
      nonzeroReducedEquiv_apply_step, nonzeroReducedEquiv_apply_step,
      (nonzeroStepExtract c.1 c.2 v₁).2, (nonzeroStepExtract c.1 c.2 v₂).2] at heq
    exact heq

end Papers.arxiv_2506_12271
