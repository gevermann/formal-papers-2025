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

public import Papers.arxiv_2506_12271.TotalMinorPoly

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases

/-!
# Contributor Duality, Circle-Monic Contributors, and Diagonally Reduced Duality

This module formalizes contributor duality, circle-edge-monic reduced contributors
$\hat{\mathfrak{M}}_G^{\circ}$, diagonally reduced contributors $\hat{\mathfrak{D}}_G$, and the
contributor-sign duality law from `arXiv:2506.12271` (`OHMonic.tex`, Section 3.1) under standard
Lean axioms:

1. **Contributor duality, unused edges, and contributor monomials**:
   incidence-preserving co-step duality `IsContributorDual` (and `Contributor.IsContributorDual`),
   symmetry, uniqueness of duals at a fixed minor specification, `ReducedContributor.edgeCompl`,
   and `ReducedContributor.monomial`.
2. **Edge-monicness and circle structure of dualizable contributors**:
   every reduced contributor possessing a contributor dual is edge-monic
   (`IsContributorDual.isEdgeMonic`), satisfies `S.colSet = S.rowSet`
   (`IsContributorDual.colSet_eq_rowSet`), and places every adjacency in a `DirectedCircle` of
   its own steps (`IsContributorDual.every_adjacency_in_circle`).
3. **Circle-edge-monic contributors $\hat{\mathfrak{M}}_G^{\circ}$ and existence of duals**:
   `ReducedContributor.IsCircleEdgeMonic`, equivalence with `c.IsEdgeMonic ∧ S.colSet = S.rowSet`,
   and explicit construction `circleEdgeMonicDual` proving every element of
   $\hat{\mathfrak{M}}_G^{\circ}$ admits a contributor dual.
4. **Diagonally reduced contributors $\hat{\mathfrak{D}}_G$ and contributor-sign duality**:
   `DiagReducedContributor`, `vertexCompl` (`mem_vertexCompl_iff`), `edgeCompl`, the involutive
   bijection `DiagReducedContributor.dualEquiv`, the exact general sign-transformation formula for
   arbitrary contributor-dual pairs, equality `c.csgn = cDual.csgn` for diagonal minor
   specifications (`DiagReducedContributor.csgn_dual`), and a concrete counterexample on $K_2$ for
   off-diagonal reductions (`counterexample_samesign_offDiag`).

## Main declarations

- `IsContributorDual`, `IsContributorDual.symm`, `IsContributorDual.unique_right`,
  `Contributor.IsContributorDual`, `ReducedContributor.edgeCompl`, `ReducedContributor.monomial`.
- `IsContributorDual.isEdgeMonic`, `IsContributorDual.colSet_eq_rowSet`,
  `exists_directedCircle_of_isEdgeMonic_of_colSet_eq_rowSet`,
  `IsContributorDual.every_adjacency_in_circle`.
- `ReducedContributor.IsCircleEdgeMonic`,
  `ReducedContributor.isCircleEdgeMonic_iff_colSet_eq_rowSet`,
  `circleEdgeMonicDual`, `isContributorDual_circleEdgeMonicDual`,
  `ReducedContributor.IsCircleEdgeMonic.exists_contributorDual`,
  `hasContributorDual_iff_isCircleEdgeMonic`.
- `DiagReducedContributor`, `DiagReducedContributor.vertexCompl`,
  `DiagReducedContributor.mem_vertexCompl_iff`, `DiagReducedContributor.edgeCompl`,
  `DiagReducedContributor.csgn`, `DiagReducedContributor.dual`,
  `DiagReducedContributor.dualEquiv`, `DiagReducedContributor.dual_dual`,
  `DiagReducedContributor.dual_vertexCompl`, `DiagReducedContributor.dual_edgeCompl`,
  `DiagReducedContributor.isContributorDual_dual`, `DiagReducedContributor.card_active_dual`.
- `IsContributorDual.prod_stepSign_eq`, `IsContributorDual.sign_intactPerm_eq`,
  `IsContributorDual.csgn_dual_eq`, `IsContributorDual.csgn_eq_of_diag`,
  `DiagReducedContributor.csgn_dual`, `k2Graph`, `counterexample_samesign_offDiag`.

## Source correspondence

Corresponds to `OHMonic.tex` (`arXiv:2506.12271`), Section 3.1:
- `OHMonic.tex` lines 447–455, 500–504: `IsContributorDual`, `Contributor.IsContributorDual`,
  `ReducedContributor.edgeCompl`, `ReducedContributor.monomial`.
- `\label{l:InCircle}` (`OHMonic.tex` lines 465–467): `IsContributorDual.colSet_eq_rowSet`,
  `exists_directedCircle_of_isEdgeMonic_of_colSet_eq_rowSet`,
  `IsContributorDual.every_adjacency_in_circle`.
- `\label{l:CDualsAreMonic}` (`OHMonic.tex` lines 471–476): `IsContributorDual.isEdgeMonic`.
- `OHMonic.tex` line 478 & `\label{l:DiagHasDual}` (lines 480–485):
  `ReducedContributor.IsCircleEdgeMonic`, `circleEdgeMonicDual`,
  `ReducedContributor.IsCircleEdgeMonic.exists_contributorDual`.
- `\label{l:samesign}` (`OHMonic.tex` lines 489–498, 545): `DiagReducedContributor`,
  `DiagReducedContributor.dualEquiv`, `IsContributorDual.csgn_dual_eq`,
  `IsContributorDual.csgn_eq_of_diag`, `DiagReducedContributor.csgn_dual`.

## Formalization Notes

- Lemma `\ref{l:samesign}` (`OHMonic.tex` lines 489–495) states $\mathrm{csgn}(c) =
  \mathrm{csgn}(c^*)$ for arbitrary reduced contributor dual pairs $(c, c^*)$. Because
  $\mathrm{csgn}(c) = (-1)^{\mathrm{ec}(\check{c}) + \mathrm{nc}(c) + \mathrm{bs}(c)}$ depends on
  the parity of even cycles in the unreduced extension $\check{c}$, off-diagonal minor reductions
  whose removed pairs introduce an odd number of even cycles flip the sign
  (`IsContributorDual.csgn_dual_eq`), as witnessed on $K_2$ (`counterexample_samesign_offDiag`).
  The equality holds unconditionally for all diagonal minor specifications
  (`IsContributorDual.csgn_eq_of_diag` and `DiagReducedContributor.csgn_dual`), which suffices for
  all subsequent results in Section 3.2.
-/

public section

namespace Papers.arxiv_2506_12271

open scoped Finset Matrix

variable {V E I : Type*}

/-! ### Contributor Duality, Unused Edges, and Contributor Monomials -/

/-- Two reduced contributors `c : ReducedContributor G S` and `cDual : ReducedContributor G.dual T`
form a *contributor-dual pair* when both their tail incidences and their head incidences correspond
under bijections between the active vertices `S.rowSetᶜ` of `G` and the active hyperedges
`T.rowSetᶜ` of `G.dual`. -/
@[expose] def IsContributorDual [DecidableEq V] [DecidableEq E]
  {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} {T : MinorSpec E} (c : ReducedContributor G S)
    (cDual : ReducedContributor G.dual T) : Prop :=
  (∃ β : {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ T.rowSet},
    ∀ v, (cDual.step (β v)).tailInc = (c.step v).tailInc) ∧
  (∃ γ : {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ T.rowSet},
    ∀ v, (cDual.step (γ v)).headInc = (c.step v).headInc)

/-- Unfolding lemma for `IsContributorDual`. -/
theorem isContributorDual_def [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} {T : MinorSpec E} (c : ReducedContributor G S)
    (cDual : ReducedContributor G.dual T) :
    IsContributorDual c cDual =
      ((∃ β : {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ T.rowSet},
          ∀ v, (cDual.step (β v)).tailInc = (c.step v).tailInc) ∧
       (∃ γ : {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ T.rowSet},
          ∀ v, (cDual.step (γ v)).headInc = (c.step v).headInc)) := rfl

/-- Equivalence characterization of `IsContributorDual`. -/
@[grind =] theorem isContributorDual_iff [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    (c : ReducedContributor G S) (cDual : ReducedContributor G.dual T) :
    IsContributorDual c cDual ↔
      (∃ β : {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ T.rowSet},
        ∀ v, (cDual.step (β v)).tailInc = (c.step v).tailInc) ∧
      (∃ γ : {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ T.rowSet},
        ∀ v, (cDual.step (γ v)).headInc = (c.step v).headInc) := Iff.rfl

/-- Contributor duality is symmetric between `G` and `G.dual`. -/
theorem IsContributorDual.symm [DecidableEq V] [DecidableEq E] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} {T : MinorSpec E} {c : ReducedContributor G S}
    {cDual : ReducedContributor G.dual T} (h : IsContributorDual c cDual) :
    IsContributorDual cDual c := by
  rcases h with ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
  exact ⟨⟨β.symm, fun e ↦ by rw [← hβ (β.symm e), β.apply_symm_apply]⟩,
    ⟨γ.symm, fun e ↦ by rw [← hγ (γ.symm e), γ.apply_symm_apply]⟩⟩

/-- Active step counts coincide across any contributor-dual pair. -/
theorem IsContributorDual.card_active_eq [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) :
    Fintype.card {v : V // v ∉ S.rowSet} = Fintype.card {e : E // e ∉ T.rowSet} := by
  obtain ⟨⟨β, _⟩, _⟩ := h
  exact Fintype.card_congr β

private theorem tailBij_val_eq_edge [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} {T : MinorSpec E} {c : ReducedContributor G S}
    {cDual : ReducedContributor G.dual T}
    (β : {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ T.rowSet})
    (hβ : ∀ v, (cDual.step (β v)).tailInc = (c.step v).tailInc)
    (v : {v : V // v ∉ S.rowSet}) : (β v).1 = (c.step v).edge := by
  rw [← cDual.tail_port (β v), SignedIncidenceHypergraph.P1Map.tailVertex_def, G.dual_port, hβ v,
    ← SignedIncidenceHypergraph.P1Map.edge_def]

private theorem tailVertex_eq_headVertex_of_dual [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (β γ : {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ T.rowSet})
    (hβ : ∀ v, (cDual.step (β v)).tailInc = (c.step v).tailInc)
    (hγ : ∀ v, (cDual.step (γ v)).headInc = (c.step v).headInc)
    (v : {v : V // v ∉ S.rowSet}) :
    v.1 = (c.step (γ.symm (β v))).headVertex := by
  have hatt := (cDual.step (β v)).attach_eq
  rw [G.dual_attach, hβ v, ← SignedIncidenceHypergraph.P1Map.tailVertex_def, c.tail_port v] at hatt
  have hinc : (cDual.step (β v)).headInc = (c.step (γ.symm (β v))).headInc := by
    simpa [γ.apply_symm_apply] using hγ (γ.symm (β v))
  rw [hatt, hinc, ← SignedIncidenceHypergraph.P1Map.headVertex_def]

/-- For a fixed target minor specification `T`, a contributor dual of `c` in `G.dual` is unique. -/
theorem IsContributorDual.unique_right [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {c₁ c₂ : ReducedContributor G.dual T}
    (h₁ : IsContributorDual c c₁) (h₂ : IsContributorDual c c₂) : c₁ = c₂ := by
  rcases h₁ with ⟨⟨β₁, hβ₁⟩, ⟨γ₁, hγ₁⟩⟩
  rcases h₂ with ⟨⟨β₂, hβ₂⟩, ⟨γ₂, hγ₂⟩⟩
  have hβ_eq : β₁ = β₂ := Equiv.ext fun v ↦ Subtype.ext
    ((tailBij_val_eq_edge β₁ hβ₁ v).trans (tailBij_val_eq_edge β₂ hβ₂ v).symm)
  subst hβ_eq
  have hγ_eq : γ₁ = γ₂ := by
    ext v : 1
    have hu₁ := tailVertex_eq_headVertex_of_dual β₁ γ₁ hβ₁ hγ₁
    have hu₂ := tailVertex_eq_headVertex_of_dual β₁ γ₂ hβ₂ hγ₂
    have hinj : ∀ u₁ u₂ : {v : V // v ∉ S.rowSet},
        (c.step u₁).headVertex = (c.step u₂).headVertex → u₁ = u₂ := fun u₁ u₂ h ↦
      c.bijective_head.1 (Subtype.ext h)
    have hsymm : ∀ e : {e : E // e ∉ T.rowSet}, γ₁.symm e = γ₂.symm e := fun e ↦ by
      obtain ⟨w, rfl⟩ := β₁.surjective e
      exact hinj _ _ ((hu₁ w).symm.trans (hu₂ w))
    have hv : v = γ₂.symm (γ₁ v) := (γ₁.symm_apply_apply v).symm.trans (hsymm (γ₁ v))
    have hval := congrArg (fun x ↦ (γ₂ x).1) hv
    exact Subtype.ext (hval.trans (congrArg Subtype.val (γ₂.apply_symm_apply (γ₁ v)))).symm
  subst hγ_eq
  ext e
  · rw [← β₁.apply_symm_apply e, hβ₁, hβ₂]
  · rw [← γ₁.apply_symm_apply e, hγ₁, hγ₂]

/-- Contributor duality on unreduced contributors via `Contributor.equivReducedBot`. -/
@[expose] def Contributor.IsContributorDual [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : Contributor G) (cDual : Contributor G.dual) : Prop :=
  Papers.arxiv_2506_12271.IsContributorDual
    (Contributor.equivReducedBot G c) (Contributor.equivReducedBot G.dual cDual)

/-- Equivalence characterization of `Contributor.IsContributorDual`. -/
@[simp, grind =] theorem Contributor.isContributorDual_iff [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : Contributor G) (cDual : Contributor G.dual) :
    c.IsContributorDual cDual ↔
      Papers.arxiv_2506_12271.IsContributorDual
        (Contributor.equivReducedBot G c) (Contributor.equivReducedBot G.dual cDual) := Iff.rfl

/-- Symmetry of unreduced contributor duality. -/
theorem Contributor.IsContributorDual.symm [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {c : Contributor G} {cDual : Contributor G.dual}
    (h : c.IsContributorDual cDual) : cDual.IsContributorDual c :=
  Papers.arxiv_2506_12271.IsContributorDual.symm h

namespace ReducedContributor

/-- The *edge complement* $\overline{E}(c)$ of a reduced contributor `c`: the finset of hyperedges
not traversed by any active step of `c`. -/
@[expose] def edgeCompl [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
      : Finset E :=
  Finset.univ.filter fun e ↦ ∀ v, (c.step v).edge ≠ e

/-- Unfolding lemma for `ReducedContributor.edgeCompl`. -/
theorem edgeCompl_def [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S) :
    c.edgeCompl = Finset.univ.filter fun e ↦ ∀ v, (c.step v).edge ≠ e := rfl

/-- Membership characterization for `ReducedContributor.edgeCompl`. -/
@[simp, grind =] theorem mem_edgeCompl [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S) (e : E) :
    e ∈ c.edgeCompl ↔ ∀ v, (c.step v).edge ≠ e := by
  simp [edgeCompl_def]

/-- The signed minor *monomial* $m_c = \mathrm{csgn}(c) \prod_{(u, w) \in S} x_{u, w}$ associated
to a reduced contributor `c : ReducedContributor G S`. -/
@[expose] noncomputable def monomial [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c : ReducedContributor G S) : MvPolynomial (V × V) ℤ :=
  MvPolynomial.C c.csgn * ∏ p ∈ S.pairs, MvPolynomial.X p

/-- Unfolding lemma for `ReducedContributor.monomial`. -/
theorem monomial_def [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S) :
    c.monomial = MvPolynomial.C c.csgn * ∏ p ∈ S.pairs, MvPolynomial.X p := rfl

end ReducedContributor

/-- Expansion of `totalMinorPoly G.laplacian` as the sum of contributor monomials `c.monomial`. -/
theorem totalMinorPoly_eq_sum_monomial [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    totalMinorPoly G.laplacian =
      ∑ S : MinorSpec V, ∑ c : ReducedContributor G S, c.monomial := by
  rw [totalMinorPoly_eq_sum_reducedContributors]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ ↦ (c.monomial_def).symm

/-! ### Edge-Monicness and Circle Structure of Dualizable Contributors -/

/-- Any reduced contributor `c` that admits a contributor dual `cDual` is edge-monic. -/
theorem IsContributorDual.isEdgeMonic [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) : c.IsEdgeMonic := by
  obtain ⟨⟨β, hβ⟩, _⟩ := h
  rw [ReducedContributor.isEdgeMonic_iff]
  intro v₁ v₂ heq
  exact β.injective (Subtype.ext
    ((tailBij_val_eq_edge β hβ v₁).trans (heq.trans (tailBij_val_eq_edge β hβ v₂).symm)))

/-- Any unreduced contributor `c` that admits a contributor dual is edge-monic. -/
theorem Contributor.IsContributorDual.isEdgeMonic [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {c : Contributor G} {cDual : Contributor G.dual}
    (h : c.IsContributorDual cDual) : c.IsEdgeMonic := by
  have hm := Papers.arxiv_2506_12271.IsContributorDual.isEdgeMonic h
  rw [ReducedContributor.isEdgeMonic_iff] at hm
  rw [Contributor.isEdgeMonic_iff]
  intro v₁ v₂ heq
  exact congrArg Subtype.val
    (hm (a₁ := ⟨v₁, Finset.notMem_empty v₁⟩) (a₂ := ⟨v₂, Finset.notMem_empty v₂⟩) heq)

/-- If `IsContributorDual c cDual`, the reduced hyperedge row set `T.rowSet` equals `c.edgeCompl`.
-/
theorem IsContributorDual.dual_rowSet_eq_edgeCompl [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) : T.rowSet = c.edgeCompl := by
  obtain ⟨⟨β, hβ⟩, _⟩ := h
  ext e
  rw [c.mem_edgeCompl]
  constructor
  · intro he v heq
    rw [← heq, ← tailBij_val_eq_edge β hβ v] at he
    exact (β v).2 he
  · intro hall
    by_contra he
    exact hall (β.symm ⟨e, he⟩)
      ((tailBij_val_eq_edge β hβ (β.symm ⟨e, he⟩)).symm.trans
        (congrArg Subtype.val (β.apply_symm_apply ⟨e, he⟩)))

/-- If `c` has a contributor dual, then `S.colSet = S.rowSet` (no open path components exist). -/
theorem IsContributorDual.colSet_eq_rowSet [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) : S.colSet = S.rowSet := by
  rcases h with ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
  have hsub : S.colSet ⊆ S.rowSet := fun x hx ↦ by
    by_contra hx_not
    have heq := tailVertex_eq_headVertex_of_dual β γ hβ hγ ⟨x, hx_not⟩
    exact c.head_notMem (γ.symm (β ⟨x, hx_not⟩)) (heq ▸ hx)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [S.rowSet_card, S.colSet_card])

/-- A reduced contributor with a contributor dual has no open path components (`c.pathKeys = ∅`). -/
theorem IsContributorDual.pathKeys_eq_empty [Fintype V] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) : c.pathKeys = ∅ := by
  change (S.colSet \ S.rowSet).image ComponentKey.path = ∅
  rw [h.colSet_eq_rowSet, Finset.sdiff_self, Finset.image_empty]

/-- For an edge-monic reduced contributor `c` satisfying `S.colSet = S.rowSet`, every adjacency
step `c.step v` belongs to a `DirectedCircle` whose steps all arise from `c`. -/
theorem exists_directedCircle_of_isEdgeMonic_of_colSet_eq_rowSet [Finite V] [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    (hmonic : c.IsEdgeMonic) (hcol : S.colSet = S.rowSet) (v : {v : V // v ∉ S.rowSet})
    (hadj : (c.step v).IsAdjacency) :
    ∃ C : G.DirectedCircle, c.step v ∈ C.steps ∧ ∀ m ∈ C.steps, ∃ u, c.step u = m := by
  let _ : Fintype V := Fintype.ofFinite V
  by_cases hfix : c.unreducedPerm v.1 = v.1
  · have hloop : (c.step v).IsLoop := by
      rw [SignedIncidenceHypergraph.P1Map.isLoop_iff,
        ← SignedIncidenceHypergraph.P1Map.isAdjacency_iff]
      refine ⟨hadj, ?_⟩
      rw [c.tail_port v, ← c.unreducedPerm_apply_of_notMem v.2, hfix]
    refine ⟨SignedIncidenceHypergraph.DirectedCircle.ofLoop (c.step v) hloop, ?_, ?_⟩
    · change c.step v ∈ [c.step v]
      exact List.mem_singleton_self _
    · intro m hm
      change m ∈ [c.step v] at hm
      exact ⟨v, (List.mem_singleton.mp hm).symm⟩
  · let π := c.unreducedPerm
    let γ := π.cycleOf v.1
    let k := γ.support.card
    have hcyc : γ.IsCycle := Equiv.Perm.isCycle_cycleOf π hfix
    have hk_pos : 0 < k := lt_of_lt_of_le (by decide : 0 < 2) hcyc.two_le_card_support
    have hnotMem : ∀ n : ℕ, (π ^ n) v.1 ∉ S.rowSet := by
      intro n
      induction n with
      | zero => simpa using v.2
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply]
        dsimp only [π] at ih ⊢
        exact fun hmem ↦ ih ((c.unreducedPerm_mem_colSet_iff _).mp
          ((Finset.ext_iff.mp hcol _).mpr hmem))
    let vert : Fin k → {u : V // u ∉ S.rowSet} := fun j ↦ ⟨(π ^ j.1) v.1, hnotMem j.1⟩
    let steps : List G.P1Map := List.ofFn fun j : Fin k ↦ c.step (vert j)
    have hlen : steps.length = k := List.length_ofFn
    have hne_nil : steps ≠ [] := List.ne_nil_of_length_pos (hlen ▸ hk_pos)
    have hpow_k : (π ^ k) v.1 = v.1 := by
      dsimp only [k, γ]
      rw [← Equiv.Perm.cycleOf_pow_apply_self, ← hcyc.orderOf, pow_orderOf_eq_one,
        Equiv.Perm.coe_one, id]
    have hchain : steps.IsChain fun m₁ m₂ ↦ m₁.headVertex = m₂.tailVertex := by
      rw [List.isChain_iff_getElem]
      intro i hi
      rw [hlen] at hi
      simp only [steps, List.getElem_ofFn, c.tail_port]
      rw [← c.unreducedPerm_apply_of_notMem (vert ⟨i, by omega⟩).2]
      dsimp only [vert, π]
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
    have hclosed : ∀ m₁ ∈ steps.head?, ∀ m₂ ∈ steps.getLast?, m₂.headVertex = m₁.tailVertex := by
      intro m₁ hm₁ m₂ hm₂
      rw [List.head?_eq_some_head hne_nil, Option.mem_some_iff] at hm₁
      rw [List.getLast?_eq_some_getLast hne_nil, Option.mem_some_iff] at hm₂
      subst hm₁ hm₂
      have hhead : steps.head hne_nil = c.step (vert ⟨0, hk_pos⟩) := by
        rw [← List.getElem_zero (hlen ▸ hk_pos)]; simp [steps]
      have hlast :
          steps.getLast hne_nil = c.step (vert ⟨k - 1, Nat.sub_lt hk_pos zero_lt_one⟩) := by
        rw [List.getLast_eq_getElem hne_nil]; simp [steps, hlen]
      rw [hhead, hlast, c.tail_port, ← c.unreducedPerm_apply_of_notMem]
      dsimp only [vert, π]
      rw [pow_zero, Equiv.Perm.coe_one, id, ← Equiv.Perm.mul_apply, ← pow_succ',
        show k - 1 + 1 = k from Nat.sub_add_cancel hk_pos, hpow_k]
    have hadj_all : ∀ m ∈ steps, m.IsAdjacency := by
      intro m hm
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
      rw [← SignedIncidenceHypergraph.P1Map.not_isBackstep_iff_isAdjacency]
      intro hbs
      have hfix_j : π (vert j).1 = (vert j).1 := by
        dsimp only [π]
        rw [c.unreducedPerm_apply_of_notMem (vert j).2,
          SignedIncidenceHypergraph.P1Map.headVertex_def,
          ← SignedIncidenceHypergraph.P1Map.isBackstep_iff.mp hbs,
          ← SignedIncidenceHypergraph.P1Map.tailVertex_def, c.tail_port]
      exact hfix ((Equiv.Perm.SameCycle.apply_eq_self_iff
        (⟨(j.1 : ℤ), by simp [vert]⟩ : π.SameCycle v.1 (vert j).1)).mpr hfix_j)
    have hinj_vert : Function.Injective vert := by
      intro a b hab
      wlog hle : a.1 ≤ b.1 generalizing a b
      · exact (this hab.symm (le_of_not_ge hle)).symm
      have hval : (π ^ a.1) v.1 = (π ^ b.1) v.1 := congrArg Subtype.val hab
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact Fin.ext heq
      exfalso
      have hsub_pow : (π ^ (b.1 - a.1)) v.1 = v.1 := by
        apply (π ^ a.1).injective
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hlt.le, hval.symm]
      have hγ_pow : (γ ^ (b.1 - a.1)) v.1 = v.1 := by
        dsimp only [γ]; rw [Equiv.Perm.cycleOf_pow_apply_self, hsub_pow]
      have hv_supp : γ v.1 ≠ v.1 := Equiv.Perm.mem_support.mp
        ((Equiv.Perm.mem_support_cycleOf_iff' hfix).mpr Equiv.Perm.SameCycle.rfl)
      have hdvd : orderOf γ ∣ (b.1 - a.1) :=
        orderOf_dvd_iff_pow_eq_one.mpr ((hcyc.pow_eq_one_iff' hv_supp).mpr hγ_pow)
      rw [hcyc.orderOf] at hdvd
      have hle_k : k ≤ b.1 - a.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdvd
      omega
    have hnodup_v : (steps.map SignedIncidenceHypergraph.P1Map.tailVertex).Nodup := by
      have hmap : steps.map SignedIncidenceHypergraph.P1Map.tailVertex =
          List.ofFn (fun j : Fin k ↦ (vert j).1) := by
        simp [steps, Function.comp_def, c.tail_port]
      rw [hmap, List.nodup_ofFn]
      exact fun a b h ↦ hinj_vert (Subtype.ext h)
    have hnodup_e : (steps.map SignedIncidenceHypergraph.P1Map.edge).Nodup := by
      have hmap : steps.map SignedIncidenceHypergraph.P1Map.edge =
          List.ofFn (fun j : Fin k ↦ (c.step (vert j)).edge) := by
        simp [steps, Function.comp_def]
      rw [hmap, List.nodup_ofFn]
      exact ((ReducedContributor.isEdgeMonic_iff c).mp hmonic).comp hinj_vert
    refine ⟨⟨steps, hne_nil, hchain, hclosed, hadj_all, hnodup_v, hnodup_e⟩, ?_, ?_⟩
    · refine List.mem_ofFn.mpr ⟨⟨0, hk_pos⟩, ?_⟩
      exact congrArg (fun x ↦ c.step x) (Subtype.ext (by simp [vert]))
    · intro m hm
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hm
      exact ⟨vert j, rfl⟩

/-- If a reduced contributor `c` has a contributor dual, then every adjacency of `c` lies in a
directed circle of `c`. -/
theorem IsContributorDual.every_adjacency_in_circle [Finite V] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {c : ReducedContributor G S}
    (hex : ∃ (T : MinorSpec E) (cDual : ReducedContributor G.dual T), IsContributorDual c cDual)
    (v : {v : V // v ∉ S.rowSet}) (hadj : (c.step v).IsAdjacency) :
    ∃ C : G.DirectedCircle, c.step v ∈ C.steps ∧ ∀ m ∈ C.steps, ∃ u, c.step u = m := by
  obtain ⟨_, _, hdual⟩ := hex
  exact exists_directedCircle_of_isEdgeMonic_of_colSet_eq_rowSet c
    hdual.isEdgeMonic hdual.colSet_eq_rowSet v hadj

/-! ### Circle-Edge-Monic Contributors $\hat{\mathfrak{M}}_G^{\circ}$ and Existence of Duals -/

namespace ReducedContributor

/-- A reduced contributor `c` belongs to $\hat{\mathfrak{M}}_G^{\circ}$ (`IsCircleEdgeMonic`) when
it is edge-monic and every adjacency step of `c` belongs to a directed circle formed by steps of
`c`. -/
@[expose] def IsCircleEdgeMonic [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
  {S : MinorSpec V}
    (c : ReducedContributor G S) : Prop :=
  c.IsEdgeMonic ∧ ∀ v, (c.step v).IsAdjacency →
    ∃ C : G.DirectedCircle, c.step v ∈ C.steps ∧ ∀ m ∈ C.steps, ∃ u, c.step u = m

/-- Unfolding lemma for `ReducedContributor.IsCircleEdgeMonic`. -/
theorem isCircleEdgeMonic_def [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V}
    (c : ReducedContributor G S) :
    c.IsCircleEdgeMonic = (c.IsEdgeMonic ∧ ∀ v, (c.step v).IsAdjacency →
      ∃ C : G.DirectedCircle, c.step v ∈ C.steps ∧ ∀ m ∈ C.steps, ∃ u, c.step u = m) := rfl

/-- Equivalence characterization of `ReducedContributor.IsCircleEdgeMonic`. -/
@[grind =] theorem isCircleEdgeMonic_iff [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) :
    c.IsCircleEdgeMonic ↔ c.IsEdgeMonic ∧ ∀ v, (c.step v).IsAdjacency →
      ∃ C : G.DirectedCircle, c.step v ∈ C.steps ∧ ∀ m ∈ C.steps, ∃ u, c.step u = m := Iff.rfl

/-- Characterization of $\hat{\mathfrak{M}}_G^{\circ}$: `c.IsCircleEdgeMonic` holds if and only if
`c` is edge-monic and `S.colSet = S.rowSet` (equivalently, `c` has no open path components). -/
theorem isCircleEdgeMonic_iff_colSet_eq_rowSet [Finite V] [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S) :
    c.IsCircleEdgeMonic ↔ c.IsEdgeMonic ∧ S.colSet = S.rowSet := by
  rw [isCircleEdgeMonic_iff]
  refine ⟨fun ⟨hmonic, hcirc⟩ ↦ ⟨hmonic, ?_⟩, fun ⟨hmonic, hcol⟩ ↦
    ⟨hmonic, exists_directedCircle_of_isEdgeMonic_of_colSet_eq_rowSet c hmonic hcol⟩⟩
  have hsub : S.colSet ⊆ S.rowSet := fun w hw ↦ by
    by_contra hw_not
    let v : {u : V // u ∉ S.rowSet} := ⟨w, hw_not⟩
    have hadj : (c.step v).IsAdjacency := by
      rw [← SignedIncidenceHypergraph.P1Map.not_isBackstep_iff_isAdjacency]
      intro hbs
      have heq : (c.step v).headVertex = w := by
        rw [SignedIncidenceHypergraph.P1Map.headVertex_def,
          ← SignedIncidenceHypergraph.P1Map.isBackstep_iff.mp hbs,
          ← SignedIncidenceHypergraph.P1Map.tailVertex_def, c.tail_port v]
      exact c.head_notMem v (heq ▸ hw)
    obtain ⟨C, hmem, hall⟩ := hcirc v hadj
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hmem
    have hpred : ∃ m ∈ C.steps, m.headVertex = w := by
      rcases idx with _ | j
      · refine ⟨C.steps.getLast C.nonempty_steps, List.getLast_mem C.nonempty_steps, ?_⟩
        have hh : C.steps[0] ∈ C.steps.head? := by
          rw [List.head?_eq_some_head C.nonempty_steps, Option.mem_some_iff, List.head_eq_getElem]
        have hl : C.steps.getLast C.nonempty_steps ∈ C.steps.getLast? := by
          rw [List.getLast?_eq_some_getLast C.nonempty_steps, Option.mem_some_iff]
        rw [C.closed _ hh _ hl, hget, c.tail_port v]
      · refine ⟨C.steps[j]'(Nat.lt_of_succ_lt hidx), List.getElem_mem _, ?_⟩
        have hch := List.isChain_iff_getElem.mp C.chain_vertex j (by omega)
        rw [hch, hget, c.tail_port v]
    obtain ⟨m, hm_mem, hm_head⟩ := hpred
    obtain ⟨u, rfl⟩ := hall m hm_mem
    exact c.head_notMem u (hm_head ▸ hw)
  exact Finset.eq_of_subset_of_card_le hsub (by rw [S.rowSet_card, S.colSet_card])

/-- Decidability of `ReducedContributor.IsCircleEdgeMonic`. -/
noncomputable instance instDecidablePredIsCircleEdgeMonic [Fintype V] [DecidableEq V]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} :
    DecidablePred (IsCircleEdgeMonic (G := G) (S := S)) :=
  fun c ↦ decidable_of_iff (c.IsEdgeMonic ∧ S.colSet = S.rowSet)
    c.isCircleEdgeMonic_iff_colSet_eq_rowSet.symm

end ReducedContributor

/-- Every contributor possessing a contributor dual belongs to $\hat{\mathfrak{M}}_G^{\circ}$. -/
theorem IsContributorDual.isCircleEdgeMonic [Finite V] [DecidableEq V] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) : c.IsCircleEdgeMonic :=
  c.isCircleEdgeMonic_iff_colSet_eq_rowSet.mpr ⟨h.isEdgeMonic, h.colSet_eq_rowSet⟩

private noncomputable def edgeActiveEquiv [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    (hmonic : c.IsEdgeMonic) :
    {v : V // v ∉ S.rowSet} ≃ {e : E // e ∉ (MinorSpec.diag c.edgeCompl).rowSet} :=
  Equiv.ofBijective
    (fun v ↦ ⟨(c.step v).edge, fun hmem ↦ by
      rw [MinorSpec.diag_rowSet, c.mem_edgeCompl] at hmem
      exact hmem v rfl⟩)
    ⟨fun _ _ h ↦ (ReducedContributor.isEdgeMonic_iff c).mp hmonic (congrArg Subtype.val h),
     fun ⟨e, he⟩ ↦ by
       rw [MinorSpec.diag_rowSet, c.mem_edgeCompl] at he
       push Not at he
       obtain ⟨v, hv⟩ := he
       exact ⟨v, Subtype.ext hv⟩⟩

/-- Canonical contributor dual in `G.dual` at `MinorSpec.diag c.edgeCompl` associated to any
circle-edge-monic reduced contributor `c ∈ \hat{\mathfrak{M}}_G^{\circ}`. -/
noncomputable def circleEdgeMonicDual [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    (hc : c.IsCircleEdgeMonic) : ReducedContributor G.dual (MinorSpec.diag c.edgeCompl) :=
  let h := c.isCircleEdgeMonic_iff_colSet_eq_rowSet.mp hc
  let β := edgeActiveEquiv c h.1
  let σ : Equiv.Perm {v : V // v ∉ S.rowSet} :=
    c.headEquiv.trans (Equiv.subtypeEquivRight fun w ↦ by rw [h.2])
  let γ := σ.trans β
  { step := fun e ↦
      { tailInc := (c.step (β.symm e)).tailInc
        headInc := (c.step (γ.symm e)).headInc
        attach_eq := by
          rw [G.dual_attach, ← SignedIncidenceHypergraph.P1Map.tailVertex_def,
            c.tail_port (β.symm e),
            ← SignedIncidenceHypergraph.P1Map.headVertex_def]
          have hσ : (c.step (γ.symm e)).headVertex = (σ (γ.symm e)).1 := rfl
          rw [hσ]
          exact congrArg Subtype.val (β.injective (by
            change β (σ (γ.symm e)) = β (β.symm e)
            rw [β.apply_symm_apply]; exact γ.apply_symm_apply e)).symm }
    tail_port := fun e ↦ by
      rw [SignedIncidenceHypergraph.P1Map.tailVertex_def, G.dual_port,
        ← SignedIncidenceHypergraph.P1Map.edge_def]
      exact congrArg Subtype.val (β.apply_symm_apply e)
    head_notMem := fun e ↦ by
      rw [SignedIncidenceHypergraph.P1Map.headVertex_def, G.dual_port,
        ← SignedIncidenceHypergraph.P1Map.edge_eq_attach_headInc, MinorSpec.diag_colSet]
      exact fun hmem ↦ (β (γ.symm e)).2
        ((Finset.ext_iff.mp (MinorSpec.diag_rowSet c.edgeCompl) _).mpr hmem)
    bijective_head := by
      let ψ : {e : E // e ∉ (MinorSpec.diag c.edgeCompl).rowSet} ≃
          {e : E // e ∉ (MinorSpec.diag c.edgeCompl).colSet} :=
        (γ.symm.trans β).trans (Equiv.subtypeEquivRight fun e ↦ by simp)
      refine ⟨fun e₁ e₂ heq ↦ ψ.injective (Subtype.ext ?_), fun e ↦ ⟨ψ.symm e, Subtype.ext ?_⟩⟩
      · have hval := congrArg Subtype.val heq
        dsimp only at hval
        rw [SignedIncidenceHypergraph.P1Map.headVertex_def, G.dual_port,
          ← SignedIncidenceHypergraph.P1Map.edge_eq_attach_headInc,
          SignedIncidenceHypergraph.P1Map.headVertex_def, G.dual_port,
          ← SignedIncidenceHypergraph.P1Map.edge_eq_attach_headInc] at hval
        exact hval
      · dsimp only
        rw [SignedIncidenceHypergraph.P1Map.headVertex_def, G.dual_port,
          ← SignedIncidenceHypergraph.P1Map.edge_eq_attach_headInc]
        exact congrArg Subtype.val (ψ.apply_symm_apply e) }

/-- `circleEdgeMonicDual c hc` is a contributor dual of `c`. -/
theorem isContributorDual_circleEdgeMonicDual [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c : ReducedContributor G S) (hc : c.IsCircleEdgeMonic) :
    IsContributorDual c (circleEdgeMonicDual c hc) := by
  dsimp only [circleEdgeMonicDual]
  set h := c.isCircleEdgeMonic_iff_colSet_eq_rowSet.mp hc
  set β := edgeActiveEquiv c h.1
  set σ : Equiv.Perm {v : V // v ∉ S.rowSet} :=
    c.headEquiv.trans (Equiv.subtypeEquivRight fun w ↦ by rw [h.2])
  set γ := σ.trans β
  exact ⟨⟨β, fun v ↦ congrArg (fun u ↦ (c.step u).tailInc) (β.symm_apply_apply v)⟩,
    ⟨γ, fun v ↦ congrArg (fun u ↦ (c.step u).headInc) (γ.symm_apply_apply v)⟩⟩

/-- Every contributor in $\hat{\mathfrak{M}}_G^{\circ}$ admits a contributor dual in
`G.dual`. -/
theorem ReducedContributor.IsCircleEdgeMonic.exists_contributorDual [Finite V] [DecidableEq V]
    [Finite E] [DecidableEq E] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    {c : ReducedContributor G S} (hc : c.IsCircleEdgeMonic) :
    ∃ (T : MinorSpec E) (cDual : ReducedContributor G.dual T), IsContributorDual c cDual := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype E := Fintype.ofFinite E
  exact ⟨MinorSpec.diag c.edgeCompl, circleEdgeMonicDual c hc,
    isContributorDual_circleEdgeMonicDual c hc⟩

/-- Characterization of contributor dualizability: `c` admits a contributor dual if and only if
`c ∈ \hat{\mathfrak{M}}_G^{\circ}`. -/
theorem hasContributorDual_iff_isCircleEdgeMonic [Finite V] [DecidableEq V] [Finite E]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    (c : ReducedContributor G S) :
    (∃ (T : MinorSpec E) (cDual : ReducedContributor G.dual T), IsContributorDual c cDual) ↔
      c.IsCircleEdgeMonic :=
  ⟨fun ⟨_, _, h⟩ ↦ h.isCircleEdgeMonic, fun hc ↦ hc.exists_contributorDual⟩

/-! ### Diagonally Reduced Contributors $\hat{\mathfrak{D}}_G$ -/

/-- A *diagonally reduced contributor* `c : DiagReducedContributor G` ($\hat{\mathfrak{D}}_G$)
consists of a reduced vertex set `vertexCompl` and an edge-monic reduced contributor at
`MinorSpec.diag vertexCompl`. -/
structure DiagReducedContributor [Fintype V] [DecidableEq V]
  (G : SignedIncidenceHypergraph V E I) where
  /-- Set of diagonally reduced vertices $\overline{V}(c)$ absent from active steps. -/
  vertexCompl : Finset V
  /-- Underlying reduced contributor on the complement of `vertexCompl`. -/
  toReduced : ReducedContributor G (MinorSpec.diag vertexCompl)
  /-- Edge-monicness of `toReduced`. -/
  isEdgeMonic : toReduced.IsEdgeMonic

namespace DiagReducedContributor

private theorem ext_of_step [Fintype V] [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {U₁ U₂ : Finset V} (hU : U₁ = U₂)
    {r₁ : ReducedContributor G (MinorSpec.diag U₁)} {h₁ : r₁.IsEdgeMonic}
    {r₂ : ReducedContributor G (MinorSpec.diag U₂)} {h₂ : r₂.IsEdgeMonic}
    (hstep : ∀ v (hv₁ : v ∉ (MinorSpec.diag U₁).rowSet) (hv₂ : v ∉ (MinorSpec.diag U₂).rowSet),
      r₁.step ⟨v, hv₁⟩ = r₂.step ⟨v, hv₂⟩) :
    (⟨U₁, r₁, h₁⟩ : DiagReducedContributor G) = ⟨U₂, r₂, h₂⟩ := by
  subst hU
  congr 1
  apply ReducedContributor.ext
  funext v
  exact hstep v.1 v.2 v.2

/-- Extensionality principle for diagonally reduced contributors. -/
@[ext] theorem ext [Fintype V] [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    {c₁ c₂ : DiagReducedContributor G} (hV : c₁.vertexCompl = c₂.vertexCompl)
    (hR : ∀ v (hv₁ : v ∉ (MinorSpec.diag c₁.vertexCompl).rowSet)
      (hv₂ : v ∉ (MinorSpec.diag c₂.vertexCompl).rowSet),
      c₁.toReduced.step ⟨v, hv₁⟩ = c₂.toReduced.step ⟨v, hv₂⟩) : c₁ = c₂ :=
  ext_of_step hV hR

/-- Decidable equality on `DiagReducedContributor G`. -/
noncomputable instance instDecidableEq [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} : DecidableEq (DiagReducedContributor G) :=
  Equiv.decidableEq
    { toFun := fun (c : DiagReducedContributor G) ↦
        (⟨c.vertexCompl, ⟨c.toReduced, c.isEdgeMonic⟩⟩ :
          Σ U : Finset V, {r : ReducedContributor G (MinorSpec.diag U) // r.IsEdgeMonic})
      invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Fintype instance on `DiagReducedContributor G`. -/
noncomputable instance instFintype [Fintype V] [DecidableEq V] [DecidableEq E]
    [Fintype I] (G : SignedIncidenceHypergraph V E I) : Fintype (DiagReducedContributor G) :=
  Fintype.ofEquiv
    (Σ U : Finset V, {r : ReducedContributor G (MinorSpec.diag U) // r.IsEdgeMonic})
    { toFun := fun p ↦ ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun (c : DiagReducedContributor G) ↦ ⟨c.vertexCompl, ⟨c.toReduced, c.isEdgeMonic⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Every diagonally reduced contributor lies in $\hat{\mathfrak{M}}_G^{\circ}$. -/
theorem isCircleEdgeMonic [Fintype V] [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) : c.toReduced.IsCircleEdgeMonic :=
  c.toReduced.isCircleEdgeMonic_iff_colSet_eq_rowSet.mpr
    ⟨c.isEdgeMonic, by simp⟩

/-- Membership in `c.vertexCompl` characterizes vertices absent from both tails and heads of
active steps of `c.toReduced`. -/
theorem mem_vertexCompl_iff [Fintype V] [DecidableEq V] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) (v : V) :
    v ∈ c.vertexCompl ↔ ∀ u : {u : V // u ∉ (MinorSpec.diag c.vertexCompl).rowSet},
      (c.toReduced.step u).tailVertex ≠ v ∧ (c.toReduced.step u).headVertex ≠ v := by
  constructor
  · intro hv u
    refine ⟨fun htail ↦ ?_, fun hhead ↦ ?_⟩
    · have hu : u.1 ∉ c.vertexCompl := by simpa using u.2
      rw [c.toReduced.tail_port u] at htail
      exact hu (htail ▸ hv)
    · have hc : (c.toReduced.step u).headVertex ∉ c.vertexCompl := by
        simpa using c.toReduced.head_notMem u
      exact hc (hhead ▸ hv)
  · intro h
    by_contra hv
    have hu : v ∉ (MinorSpec.diag c.vertexCompl).rowSet := by simpa
    exact (h ⟨v, hu⟩).1 (c.toReduced.tail_port ⟨v, hu⟩)

/-- Unused hyperedges $\overline{E}(c)$ of a diagonally reduced contributor `c`. -/
@[expose] def edgeCompl [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) : Finset E :=
  c.toReduced.edgeCompl

/-- Unfolding lemma for `DiagReducedContributor.edgeCompl`. -/
theorem edgeCompl_def [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    c.edgeCompl = c.toReduced.edgeCompl := rfl

/-- Membership characterization for `DiagReducedContributor.edgeCompl`. -/
@[simp, grind =] theorem mem_edgeCompl [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) (e : E) :
    e ∈ c.edgeCompl ↔ ∀ v, (c.toReduced.step v).edge ≠ e :=
  c.toReduced.mem_edgeCompl e

/-- Contributor sign of a diagonally reduced contributor `c`. -/
@[expose] noncomputable def csgn [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) : ℤ :=
  c.toReduced.csgn

/-- Unfolding lemma for `DiagReducedContributor.csgn`. -/
theorem csgn_def [Fintype V] [DecidableEq V] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) : c.csgn = c.toReduced.csgn := rfl

/-- Canonical dual `c.dual : DiagReducedContributor G.dual` of `c : DiagReducedContributor G`. -/
@[expose] noncomputable def dual [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    DiagReducedContributor G.dual :=
  let cDual := circleEdgeMonicDual c.toReduced c.isCircleEdgeMonic
  have hdual : IsContributorDual c.toReduced cDual :=
    isContributorDual_circleEdgeMonicDual c.toReduced c.isCircleEdgeMonic
  ⟨c.edgeCompl, cDual, hdual.symm.isEdgeMonic⟩

/-- `c.dual.toReduced` is a contributor dual of `c.toReduced`. -/
theorem isContributorDual_dual [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    IsContributorDual c.toReduced c.dual.toReduced :=
  isContributorDual_circleEdgeMonicDual c.toReduced c.isCircleEdgeMonic

/-- The vertex complement of `c.dual` equals the edge complement of `c`. -/
@[simp, grind =] theorem dual_vertexCompl [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    c.dual.vertexCompl = c.edgeCompl := rfl

/-- The edge complement of `c.dual` equals the vertex complement of `c`. -/
@[simp, grind =] theorem dual_edgeCompl [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    c.dual.edgeCompl = c.vertexCompl := by
  have hrow := c.isContributorDual_dual.symm.dual_rowSet_eq_edgeCompl
  simpa [edgeCompl_def] using hrow.symm

/-- Taking the dual of a diagonally reduced contributor twice recovers `c`. -/
@[simp, grind =] theorem dual_dual [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) : c.dual.dual = c := by
  have hV : c.dual.dual.vertexCompl = c.vertexCompl := by simp
  have h₁ : IsContributorDual c.dual.toReduced c.dual.dual.toReduced :=
    c.dual.isContributorDual_dual
  have h₂ : IsContributorDual c.dual.toReduced c.toReduced := c.isContributorDual_dual.symm
  let e₁ : {v : V // v ∉ (MinorSpec.diag c.vertexCompl).rowSet} ≃
      {v : V // v ∉ (MinorSpec.diag c.dual.dual.vertexCompl).rowSet} :=
    Equiv.subtypeEquivRight fun v ↦ by rw [MinorSpec.diag_rowSet, MinorSpec.diag_rowSet, hV]
  let e₂ : {w : V // w ∉ (MinorSpec.diag c.dual.dual.vertexCompl).colSet} ≃
      {w : V // w ∉ (MinorSpec.diag c.vertexCompl).colSet} :=
    Equiv.subtypeEquivRight fun w ↦ by rw [MinorSpec.diag_colSet, MinorSpec.diag_colSet, hV]
  let castR : ReducedContributor G (MinorSpec.diag c.vertexCompl) :=
    { step := fun v ↦ c.dual.dual.toReduced.step (e₁ v)
      tail_port := fun v ↦ c.dual.dual.toReduced.tail_port (e₁ v)
      head_notMem := fun v ↦ (e₂ ⟨(c.dual.dual.toReduced.step (e₁ v)).headVertex,
        c.dual.dual.toReduced.head_notMem (e₁ v)⟩).2
      bijective_head :=
        e₂.bijective.comp (c.dual.dual.toReduced.bijective_head.comp e₁.bijective) }
  have h₁' : IsContributorDual c.dual.toReduced castR := by
    rcases h₁ with ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
    exact ⟨⟨β.trans e₁.symm, fun e ↦ hβ e⟩, ⟨γ.trans e₁.symm, fun e ↦ hγ e⟩⟩
  have hcast_eq : castR = c.toReduced := h₁'.unique_right h₂
  refine ext hV fun v hv₁ hv₂ ↦ ?_
  have hstep := congrArg (fun r ↦ r.step ⟨v, hv₂⟩) hcast_eq
  exact hstep

/-- Canonical involutive equivalence between diagonally reduced contributors of `G` and `G.dual`.
-/
@[expose] noncomputable def dualEquiv [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I)
      : DiagReducedContributor G ≃ DiagReducedContributor G.dual where
  toFun := dual
  invFun := dual
  left_inv := dual_dual
  right_inv := dual_dual

/-- Evaluation of `DiagReducedContributor.dualEquiv`. -/
@[simp, grind =] theorem dualEquiv_apply [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : SignedIncidenceHypergraph V E I) (c : DiagReducedContributor G) :
    dualEquiv G c = c.dual := rfl

/-- Evaluation of `(DiagReducedContributor.dualEquiv G).symm`. -/
@[simp, grind =] theorem dualEquiv_symm_apply [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (G : SignedIncidenceHypergraph V E I) (c : DiagReducedContributor G.dual) :
    (dualEquiv G).symm c = c.dual := rfl

/-- Equal counts of active steps for `c` and `c.dual`. -/
theorem card_active_dual [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    Fintype.card {v : V // v ∉ c.vertexCompl} =
      Fintype.card {e : E // e ∉ c.dual.vertexCompl} := by
  have hcard := c.isContributorDual_dual.card_active_eq
  simpa using hcard

end DiagReducedContributor

/-! ### Contributor-Sign Duality and Off-Diagonal Counterexample -/

/-- Permutation on `S.rowSet` induced by a minor specification with `S.colSet = S.rowSet`. -/
def MinorSpec.rowPerm [DecidableEq V] (S : MinorSpec V) (hcol : S.colSet = S.rowSet) :
    Equiv.Perm S.rowSet :=
  S.toEquiv.trans (Equiv.subtypeEquivRight fun w ↦ by rw [hcol])

/-- When `S = MinorSpec.diag U`, `S.rowPerm` is the identity permutation. -/
@[simp] theorem MinorSpec.rowPerm_diag [DecidableEq V] (U : Finset V)
    (hcol : (MinorSpec.diag U).colSet = (MinorSpec.diag U).rowSet) :
    (MinorSpec.diag U).rowPerm hcol = 1 := by
  ext u
  have hpair := (MinorSpec.diag U).toEquiv_mem_pairs u
  rw [MinorSpec.mem_diag_pairs] at hpair
  exact hpair.2.symm

/-- Active permutation on `{v : V // v ∉ S.rowSet}` induced by `c` when `S.colSet = S.rowSet`. -/
noncomputable def ReducedContributor.activePerm [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I}
    {S : MinorSpec V} (c : ReducedContributor G S) (hcol : S.colSet = S.rowSet) :
    Equiv.Perm {v : V // v ∉ S.rowSet} :=
  c.headEquiv.trans (Equiv.subtypeEquivRight fun w ↦ by rw [hcol])

/-- Decomposition of `c.unreducedPerm` as `subtypeCongr` of `S.rowPerm` and `c.activePerm`. -/
theorem ReducedContributor.unreducedPerm_eq_subtypeCongr [DecidableEq V]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (c : ReducedContributor G S)
    (hcol : S.colSet = S.rowSet) :
    c.unreducedPerm = (S.rowPerm hcol).subtypeCongr (c.activePerm hcol) := by
  ext v
  by_cases hv : v ∈ S.rowSet
  · simp [hv, MinorSpec.rowPerm, Equiv.Perm.subtypeCongr]
  · simp [hv, ReducedContributor.activePerm, Equiv.Perm.subtypeCongr]

/-- Contributor dual pairs have identical products of step signs over their active elements. -/
theorem IsContributorDual.prod_stepSign_eq [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) :
    (∏ e : {e : E // e ∉ T.rowSet}, ((cDual.step e).stepSign : ℤ)) =
      ∏ v : {v : V // v ∉ S.rowSet}, ((c.step v).stepSign : ℤ) := by
  rcases h with ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
  have hneg : ∀ (m : G.P1Map), ((m.stepSign : ℤ)) =
      (-1 : ℤ) * ((G.sign m.tailInc : ℤ) * (G.sign m.headInc : ℤ)) := fun m ↦ by
    rw [SignedIncidenceHypergraph.P1Map.coe_stepSign]; ring
  have hnegD : ∀ (m : G.dual.P1Map), ((m.stepSign : ℤ)) =
      (-1 : ℤ) * ((G.sign m.tailInc : ℤ) * (G.sign m.headInc : ℤ)) := fun m ↦ by
    rw [SignedIncidenceHypergraph.P1Map.coe_stepSign, G.dual_sign]; ring
  simp_rw [hnegD, hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_congr β]
  have htail : (∏ e : {e : E // e ∉ T.rowSet}, (G.sign (cDual.step e).tailInc : ℤ)) =
      ∏ v : {v : V // v ∉ S.rowSet}, (G.sign (c.step v).tailInc : ℤ) :=
    Fintype.prod_equiv β.symm _ _ fun e ↦ by
      rw [← hβ (β.symm e), β.apply_symm_apply]
  have hhead : (∏ e : {e : E // e ∉ T.rowSet}, (G.sign (cDual.step e).headInc : ℤ)) =
      ∏ v : {v : V // v ∉ S.rowSet}, (G.sign (c.step v).headInc : ℤ) :=
    Fintype.prod_equiv γ.symm _ _ fun e ↦ by
      rw [← hγ (γ.symm e), γ.apply_symm_apply]
  rw [htail, hhead]

/-- Contributor dual pairs induce active permutations with identical signs. -/
theorem IsContributorDual.sign_intactPerm_eq [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) :
    (c.activePerm h.colSet_eq_rowSet).sign =
      (cDual.activePerm h.symm.colSet_eq_rowSet).sign := by
  have hcol : S.colSet = S.rowSet := h.colSet_eq_rowSet
  have hcolD : T.colSet = T.rowSet := h.symm.colSet_eq_rowSet
  rcases h with ⟨⟨β, hβ⟩, ⟨γ, hγ⟩⟩
  let σ := c.activePerm hcol
  let τ := cDual.activePerm hcolD
  have hconj : ∀ v : {v : V // v ∉ S.rowSet}, β (σ.symm v) = τ (β v) := fun v ↦ by
    have htv := tailVertex_eq_headVertex_of_dual β γ hβ hγ v
    have hσ_eq : σ (γ.symm (β v)) = v := Subtype.ext htv.symm
    have hγβ : γ.symm (β v) = σ.symm v := (Equiv.eq_symm_apply σ).mpr hσ_eq
    have hhd : (cDual.step (β v)).headInc = (c.step (σ.symm v)).headInc := by
      have h1 := hγ (γ.symm (β v))
      rw [γ.apply_symm_apply, hγβ] at h1
      exact h1
    apply Subtype.ext
    change (β (σ.symm v)).1 = (cDual.step (β v)).headVertex
    rw [tailBij_val_eq_edge β hβ (σ.symm v), SignedIncidenceHypergraph.P1Map.headVertex_def,
      G.dual_port,
      hhd, ← SignedIncidenceHypergraph.P1Map.edge_eq_attach_headInc]
  rw [← Equiv.Perm.sign_symm σ]
  exact Equiv.Perm.sign_eq_sign_of_equiv σ.symm τ β hconj

/-- Exact sign-transformation identity for any contributor dual pair `(c, cDual)`:
`cDual.csgn` differs from `c.csgn` by the product of the signs of the two reduced-part
permutations `S.rowPerm` and `T.rowPerm`. -/
theorem IsContributorDual.csgn_dual_eq [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq I] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} {T : MinorSpec E}
    {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) :
    cDual.csgn = ((S.rowPerm h.colSet_eq_rowSet).sign : ℤ) *
      ((T.rowPerm h.symm.colSet_eq_rowSet).sign : ℤ) * c.csgn := by
  rw [cDual.csgn_eq_perm_sign_mul_prod, c.csgn_eq_perm_sign_mul_prod,
    cDual.unreducedPerm_eq_subtypeCongr h.symm.colSet_eq_rowSet,
    c.unreducedPerm_eq_subtypeCongr h.colSet_eq_rowSet,
    Equiv.Perm.sign_subtypeCongr, Equiv.Perm.sign_subtypeCongr,
    Units.val_mul, Units.val_mul, h.prod_stepSign_eq, h.sign_intactPerm_eq]
  have hsq : ((S.rowPerm h.colSet_eq_rowSet).sign : ℤ) *
      ((S.rowPerm h.colSet_eq_rowSet).sign : ℤ) = 1 := by
    rcases Int.units_eq_one_or (S.rowPerm h.colSet_eq_rowSet).sign with hs | hs <;> simp [hs]
  have hbal : ∀ (a b c d : ℤ), a * a = 1 → b * c * d = a * b * (a * c * d) := fun a b c d ha ↦ by
    calc b * c * d = (a * a) * (b * c * d) := by rw [ha, one_mul]
      _ = a * b * (a * c * d) := by ring
  convert hbal ((S.rowPerm h.colSet_eq_rowSet).sign : ℤ)
    ((T.rowPerm h.symm.colSet_eq_rowSet).sign : ℤ)
    ((cDual.activePerm h.symm.colSet_eq_rowSet).sign : ℤ)
    (∏ v : {v : V // v ∉ S.rowSet}, ((c.step v).stepSign : ℤ)) hsq

/-- When both minor specifications `S` and `T` are diagonal, any contributor dual pair
`(c, cDual)` satisfies `cDual.csgn = c.csgn`. -/
theorem IsContributorDual.csgn_eq_of_diag [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [DecidableEq I] {G : SignedIncidenceHypergraph V E I} {U : Finset V} {W : Finset E}
    {c : ReducedContributor G (MinorSpec.diag U)}
    {cDual : ReducedContributor G.dual (MinorSpec.diag W)}
    (h : IsContributorDual c cDual) : cDual.csgn = c.csgn := by
  rw [h.csgn_dual_eq, MinorSpec.rowPerm_diag, MinorSpec.rowPerm_diag]
  simp

/-- Every diagonally reduced contributor `c ∈ \hat{\mathfrak{D}}_G` has the same contributor sign
as its dual `c.dual ∈ \hat{\mathfrak{D}}_{G^*}`. -/
@[simp, grind =] theorem DiagReducedContributor.csgn_dual [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) : c.dual.csgn = c.csgn :=
  c.isContributorDual_dual.csgn_eq_of_diag

/-! ### Off-Diagonal Counterexample to Lemma `\ref{l:samesign}` ($K_2$) -/

/-- The single-edge graph $K_2$ on `Fin 2` vertices with `Fin 1` edge and `Fin 2` incidences. -/
@[expose] def k2Graph : SignedIncidenceHypergraph (Fin 2) (Fin 1) (Fin 2) where
  port := id
  attach := fun _ ↦ 0
  sign := fun _ ↦ 1

/-- Port map of `k2Graph`. -/
@[simp] theorem k2Graph_port (i : Fin 2) : k2Graph.port i = i := rfl

/-- Attachment map of `k2Graph`. -/
@[simp] theorem k2Graph_attach (i : Fin 2) : k2Graph.attach i = 0 := rfl

/-- Sign map of `k2Graph`. -/
@[simp] theorem k2Graph_sign (i : Fin 2) : k2Graph.sign i = 1 := rfl

/-- Off-diagonal counterexample showing `csgn(c) = csgn(c*)` fails for arbitrary off-diagonal
reduced contributor dual pairs: on `k2Graph` with off-diagonal `S = [(0, 1), (1, 0)]` and diagonal
`T = [(0, 0)]`, the empty active contributors `c` and `cDual` satisfy `IsContributorDual c cDual`,
yet `c.csgn = -1` while `cDual.csgn = 1`. -/
theorem counterexample_samesign_offDiag :
    ∃ (S : MinorSpec (Fin 2)) (T : MinorSpec (Fin 1))
      (c : ReducedContributor k2Graph S) (cDual : ReducedContributor k2Graph.dual T),
      IsContributorDual c cDual ∧ c.csgn = -1 ∧ cDual.csgn = 1 ∧ c.csgn ≠ cDual.csgn := by
  let S : MinorSpec (Fin 2) :=
    MinorSpec.ofList [0, 1] [1, 0] (by decide) (by decide) rfl
  let T : MinorSpec (Fin 1) := MinorSpec.diag {0}
  have hSrow : ∀ v : Fin 2, v ∈ S.rowSet := fun v ↦ by
    fin_cases v
    · exact (S.mem_rowSet 0).mpr ⟨1, by decide⟩
    · exact (S.mem_rowSet 1).mpr ⟨0, by decide⟩
  have hScol : ∀ w : Fin 2, w ∈ S.colSet := fun w ↦ by
    fin_cases w
    · exact (S.mem_colSet 0).mpr ⟨1, by decide⟩
    · exact (S.mem_colSet 1).mpr ⟨0, by decide⟩
  have hTrow : ∀ e : Fin 1, e ∈ T.rowSet := fun e ↦ by
    fin_cases e; simp [T]
  have hTcol : ∀ e : Fin 1, e ∈ T.colSet := fun e ↦ by
    fin_cases e; simp [T]
  let c : ReducedContributor k2Graph S :=
    { step := fun v ↦ absurd (hSrow v.1) v.2
      tail_port := fun v ↦ absurd (hSrow v.1) v.2
      head_notMem := fun v ↦ absurd (hSrow v.1) v.2
      bijective_head :=
        ⟨fun v _ _ ↦ absurd (hSrow v.1) v.2, fun w ↦ absurd (hScol w.1) w.2⟩ }
  let cDual : ReducedContributor k2Graph.dual T :=
    { step := fun e ↦ absurd (hTrow e.1) e.2
      tail_port := fun e ↦ absurd (hTrow e.1) e.2
      head_notMem := fun e ↦ absurd (hTrow e.1) e.2
      bijective_head :=
        ⟨fun e _ _ ↦ absurd (hTrow e.1) e.2, fun e ↦ absurd (hTcol e.1) e.2⟩ }
  let _ : IsEmpty {v : Fin 2 // v ∉ S.rowSet} := ⟨fun v ↦ v.2 (hSrow v.1)⟩
  let _ : IsEmpty {e : Fin 1 // e ∉ T.rowSet} := ⟨fun e ↦ e.2 (hTrow e.1)⟩
  have hdual : IsContributorDual c cDual :=
    ⟨⟨Equiv.equivOfIsEmpty _ _, fun v ↦ isEmptyElim v⟩,
      ⟨Equiv.equivOfIsEmpty _ _, fun v ↦ isEmptyElim v⟩⟩
  have hperm_c : c.unreducedPerm = Equiv.swap 0 1 := by
    apply Equiv.Perm.ext
    intro v; fin_cases v
    · exact c.unreducedPerm_apply_of_mem_pairs (p := (0, 1)) (by decide)
    · exact c.unreducedPerm_apply_of_mem_pairs (p := (1, 0)) (by decide)
  have hc_csgn : c.csgn = -1 := by
    rw [c.csgn_eq_perm_sign_mul_prod, hperm_c, Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
    simp
  have hperm_d : cDual.unreducedPerm = 1 := by
    apply Equiv.Perm.ext
    intro e; fin_cases e
    exact cDual.unreducedPerm_apply_of_mem_pairs (p := (0, 0)) (by simp [T])
  have hcDual_csgn : cDual.csgn = 1 := by
    rw [cDual.csgn_eq_perm_sign_mul_prod, hperm_d, Equiv.Perm.sign_one]
    simp
  refine ⟨S, T, c, cDual, hdual, hc_csgn, hcDual_csgn, ?_⟩
  omega

end Papers.arxiv_2506_12271

