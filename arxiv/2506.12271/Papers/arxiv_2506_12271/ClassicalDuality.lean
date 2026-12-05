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

public import Papers.arxiv_2506_12271.ContributorDuality
public import Papers.arxiv_2506_12271.EdgeMonic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Rename

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases

/-!
# Location-Distinguished Characteristic Polynomials, Extended Polynomials, and Spectral Duality

This module formalizes Section 3.2 (`OHMonic.tex`, lines 518–594) of `arXiv:2506.12271` under
standard Lean axioms:

1. **Diagonal location-distinguished characteristic polynomial $\chi(\mathbf{L}_G, \mathbf{x}_V)$**:
   `diagCharPoly`, its derivation `diagCharPoly_laplacian_eq_sum_diagReduced` by specializing
   Theorem `\ref{t:Main2}` to diagonal minor specifications (`DiagReducedContributor G`), and
   specialization to `L.charpoly` (`diagCharPoly_eval_const`).
2. **Signed extended monomials and Lemma `\ref{l:samemonomial}`**:
   `DiagReducedContributor.extendedMonomial`, invariance under duality
   (`DiagReducedContributor.rename_extendedMonomial_dual` and
   `IsContributorDual.rename_extendedMonomial`), and a counterexample on $K_2$
   (`counterexample_literal_extendedPoly`) showing why the literal product $m_c m_{c^*}$ from line
   531 of `OHMonic.tex` requires the single-factor sign $\mathrm{csgn}(c)$.
3. **Extended characteristic polynomial (`\ref{p:equalextpoly}`, `\ref{t:extpolysum}`)**:
   `extendedCharPoly`, `extendedCharPoly_rename_dual`, `extendedCharPoly_eval_edge_one`, and
   `extendedCharPoly_eval_vertex_one`.
4. **Degree identities and combinatorial proof of spectral duality (`\ref{l:samenumofxs}`,
   `\ref{l:diffisconstant}`, `\ref{t:equal}`)**:
   degree calculations for `diagMonomial` and `ReducedContributor.monomial`, the complementary-count
   and degree-difference lemmas, the extended-extended polynomial `extExtCharPoly`, subscript
   specialization lemmas `dropEdgeSubscripts_extExtCharPoly` and
   `dropVertexSubscripts_extExtCharPoly`, and the combinatorial proof
   `charpoly_laplacian_dual_combinatorial` of
   `X ^ |E| * G.laplacian.charpoly = X ^ |V| * G.dual.laplacian.charpoly`.

## Main declarations

- `diagCharPoly`, `diagCharPoly_def`, `diagCharPoly_eq_eval_totalMinorPoly`,
  `diagCharPoly_eval_const`, `DiagReducedContributor.diagMonomial`,
  `diagCharPoly_laplacian_eq_sum_diagReduced`.
- `DiagReducedContributor.extendedMonomial`, `DiagReducedContributor.rename_extendedMonomial_dual`,
  `IsContributorDual.rename_extendedMonomial`, `DiagReducedContributor.literalExtendedMonomial`,
  `literalExtendedCharPoly`, `counterexample_literal_extendedPoly`.
- `extendedCharPoly`, `extendedCharPoly_rename_dual`, `extendedCharPoly_eq_sum_dual`,
  `extendedCharPoly_eval_edge_one`, `extendedCharPoly_eval_vertex_one`.
- `DiagReducedContributor.totalDegree_diagMonomial`,
  `DiagReducedContributor.card_compl_sub_totalDegree_diagMonomial`,
  `IsContributorDual.card_compl_sub_totalDegree_monomial`,
  `DiagReducedContributor.abs_totalDegree_sub_dual`,
  `IsContributorDual.abs_totalDegree_sub_dual`.
- `DiagReducedContributor.extExtMonomial`, `extExtCharPoly`, `extExtCharPoly_rename_dual`,
  `dropEdgeSubscripts_extExtCharPoly`, `dropVertexSubscripts_extExtCharPoly`,
  `charpoly_laplacian_dual_combinatorial`.

## Source correspondence

Corresponds to `OHMonic.tex` (`arXiv:2506.12271`), Section 3.2:
- `OHMonic.tex` lines 520–528: `diagCharPoly`, `diagCharPoly_laplacian_eq_sum_diagReduced`.
- `\label{l:samemonomial}` (`OHMonic.tex` lines 531–535):
  `DiagReducedContributor.extendedMonomial`, `DiagReducedContributor.rename_extendedMonomial_dual`,
  `IsContributorDual.rename_extendedMonomial`.
- `\label{p:equalextpoly}` (`OHMonic.tex` lines 538–543): `extendedCharPoly`,
  `extendedCharPoly_rename_dual`.
- `\label{t:extpolysum}` (`OHMonic.tex` lines 547–557): `extendedCharPoly_eq_sum_dual`,
  `extendedCharPoly_eval_edge_one`, `extendedCharPoly_eval_vertex_one`.
- `\label{l:diffisconstant}` (`OHMonic.tex` lines 561–567):
  `DiagReducedContributor.abs_totalDegree_sub_dual`, `IsContributorDual.abs_totalDegree_sub_dual`.
- `\label{l:samenumofxs}` (`OHMonic.tex` lines 569–575):
  `DiagReducedContributor.card_compl_sub_totalDegree_diagMonomial`,
  `IsContributorDual.card_compl_sub_totalDegree_monomial`.
- `\label{t:equal}` (`OHMonic.tex` lines 583–593): `extExtCharPoly`,
  `dropEdgeSubscripts_extExtCharPoly`, `dropVertexSubscripts_extExtCharPoly`,
  `charpoly_laplacian_dual_combinatorial`.

## Formalization Notes

- `OHMonic.tex` line 531 defines the extended monomial of a diagonally reduced contributor `c` as
  the literal product $m_c m_{c^*}$ (`DiagReducedContributor.literalExtendedMonomial`), which
  squares $\mathrm{csgn}(c) = \mathrm{csgn}(c^*) \in \{\pm 1\}$ to $+1$ and therefore does not
  satisfy Theorem `\ref{t:extpolysum}` or specialize to $\chi(\mathbf{L}_G, \mathbf{x}_V)$, as
  witnessed on `k2Graph` (`counterexample_literal_extendedPoly`). Theorem `\ref{t:extpolysum}`
  (line 551, where `sgn(c)` also appears for `\csgn(c)`) and Theorem `\ref{t:equal}` hold verbatim
  with the signed extended monomial `DiagReducedContributor.extendedMonomial`.
-/

public section

namespace Papers.arxiv_2506_12271

open scoped Finset Matrix

variable {V E I : Type*}

/-! ### Diagonal Location-Distinguished Characteristic Polynomial -/

/-- The diagonal location-distinguished characteristic polynomial
$\chi(\mathbf{L}, \mathbf{x}_V) = \det(I \mathbf{x}_V - \mathbf{L}) \in
\mathbb{Z}[x_v : v \in V]$. -/
@[expose] noncomputable def diagCharPoly [Fintype V] [DecidableEq V] (L : Matrix V V ℤ) :
    MvPolynomial V ℤ :=
  (Matrix.diagonal MvPolynomial.X - L.map MvPolynomial.C).det

/-- Unfolding lemma for `diagCharPoly`. -/
theorem diagCharPoly_def [Fintype V] [DecidableEq V] (L : Matrix V V ℤ) :
    diagCharPoly L = (Matrix.diagonal MvPolynomial.X - L.map MvPolynomial.C).det := rfl

private noncomputable def diagSpecEval [DecidableEq V] :
    MvPolynomial (V × V) ℤ →+* MvPolynomial V ℤ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun p : V × V ↦
    if p.1 = p.2 then MvPolynomial.X p.1 else 0

private theorem diagSpecEval_C [DecidableEq V] (a : ℤ) :
    (diagSpecEval (V := V)) (MvPolynomial.C a) = MvPolynomial.C a :=
  MvPolynomial.eval₂Hom_C _ _ _

@[simp] private theorem diagSpecEval_X [DecidableEq V] (p : V × V) :
    (diagSpecEval (V := V)) (MvPolynomial.X p) =
      if p.1 = p.2 then MvPolynomial.X p.1 else 0 :=
  MvPolynomial.eval₂Hom_X' _ _ _

/-- `diagCharPoly L` is obtained from `totalMinorPoly L` by killing off-diagonal variables
`x_{u,v}` (`u ≠ v`) and identifying diagonal variables `x_{v,v}` with `x_v`. -/
theorem diagCharPoly_eq_eval_totalMinorPoly [Fintype V] [DecidableEq V] (L : Matrix V V ℤ) :
    diagCharPoly L =
      (totalMinorPoly L).eval₂Hom MvPolynomial.C
        (fun p : V × V ↦ if p.1 = p.2 then MvPolynomial.X p.1 else 0) := by
  change diagCharPoly L = diagSpecEval (totalMinorPoly L)
  rw [diagCharPoly_def, totalMinorPoly_def, RingHom.map_det]
  congr 1
  ext u v : 2
  by_cases huv : u = v <;> simp [huv, Matrix.diagonal]

/-- Setting every diagonal variable `x_v` (`v : V`) in `diagCharPoly L` to the univariate
indeterminate `Polynomial.X` recovers the classical characteristic polynomial `L.charpoly`. -/
theorem diagCharPoly_eval_const [Fintype V] [DecidableEq V] (L : Matrix V V ℤ) :
    (diagCharPoly L).eval₂Hom Polynomial.C (fun _ : V ↦ (Polynomial.X : Polynomial ℤ)) =
      L.charpoly := by
  rw [diagCharPoly_def, RingHom.map_det, Matrix.charpoly]
  congr 1
  ext u v : 1
  by_cases huv : u = v
  · subst huv
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_eq, map_sub, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C,
      Matrix.charmatrix_apply_eq]
  · simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ huv, map_sub, map_zero, MvPolynomial.eval₂Hom_C, zero_sub,
      Matrix.charmatrix_apply_ne _ _ _ huv]

/-- Diagonal contributor monomial $m_c = \mathrm{csgn}(c) \prod_{v \in \overline{V}(c)} x_v$. -/
@[expose] noncomputable def DiagReducedContributor.diagMonomial [Fintype V] [DecidableEq V]
    [DecidableEq I] {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    MvPolynomial V ℤ :=
  MvPolynomial.C c.csgn * ∏ v ∈ c.vertexCompl, MvPolynomial.X v

/-- Unfolding lemma for `DiagReducedContributor.diagMonomial`. -/
theorem DiagReducedContributor.diagMonomial_def [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    c.diagMonomial = MvPolynomial.C c.csgn * ∏ v ∈ c.vertexCompl, MvPolynomial.X v := rfl

private theorem prod_minorSpec_diagSpecEval [DecidableEq V] (S : MinorSpec V) :
    (∏ p ∈ S.pairs, diagSpecEval (MvPolynomial.X p)) =
      if ∀ p ∈ S.pairs, p.1 = p.2 then ∏ v ∈ S.rowSet, MvPolynomial.X v else 0 := by
  split_ifs with hdiag
  · rw [MinorSpec.rowSet_def, Finset.prod_image (fun p hp q hq h ↦ S.inj_fst p hp q hq h)]
    exact Finset.prod_congr rfl fun p hp ↦ by simp [hdiag p hp]
  · push Not at hdiag
    obtain ⟨p, hp, hne⟩ := hdiag
    exact Finset.prod_eq_zero hp (by simp [hne])

private theorem minorSpec_eq_diag_of_forall_eq [DecidableEq V] {S : MinorSpec V}
    (hdiag : ∀ p ∈ S.pairs, p.1 = p.2) : S = MinorSpec.diag S.rowSet := by
  ext p
  rcases p with ⟨u, w⟩
  rw [MinorSpec.mem_diag_pairs, S.mem_rowSet]
  refine ⟨fun h ↦ ⟨⟨w, h⟩, hdiag _ h⟩, ?_⟩
  rintro ⟨⟨w', hw'⟩, heq⟩
  dsimp only at heq
  have huw : u = w' := hdiag (u, w') hw'
  rw [← heq]
  exact huw ▸ hw'

/-- **Diagonal Total-Minor Polynomial Theorem**: specializing the edge-monic total-minor
polynomial expansion to diagonal minor specifications expresses `diagCharPoly G.laplacian`
as the sum of `c.diagMonomial` over all diagonally reduced contributors. -/
theorem diagCharPoly_laplacian_eq_sum_diagReduced [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    diagCharPoly G.laplacian = ∑ c : DiagReducedContributor G, c.diagMonomial := by
  rw [diagCharPoly_eq_eval_totalMinorPoly]
  change diagSpecEval (totalMinorPoly G.laplacian) = _
  rw [totalMinorPoly_eq_sum_edgeMonic G, map_sum]
  have hterm : ∀ S : MinorSpec V,
      diagSpecEval (MvPolynomial.C (∑ c : ReducedContributor G S with c.IsEdgeMonic, c.csgn) *
        ∏ p ∈ S.pairs, MvPolynomial.X p) =
      if ∀ p ∈ S.pairs, p.1 = p.2 then
        MvPolynomial.C (∑ c : ReducedContributor G S with c.IsEdgeMonic, c.csgn) *
          ∏ v ∈ S.rowSet, MvPolynomial.X v
      else 0 := fun S ↦ by
    rw [map_mul, diagSpecEval_C, map_prod, prod_minorSpec_diagSpecEval]
    split_ifs <;> simp
  simp_rw [hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have hdiag_bij :
      (∑ S ∈ Finset.univ.filter (fun S : MinorSpec V ↦ ∀ p ∈ S.pairs, p.1 = p.2),
        MvPolynomial.C (∑ c : ReducedContributor G S with c.IsEdgeMonic, c.csgn) *
          ∏ v ∈ S.rowSet, MvPolynomial.X v) =
      ∑ U : Finset V,
        MvPolynomial.C (∑ c : ReducedContributor G (MinorSpec.diag U) with c.IsEdgeMonic,
          c.csgn) * ∏ v ∈ U, MvPolynomial.X v := by
    refine Finset.sum_bij (fun S _ ↦ S.rowSet) (fun _ _ ↦ Finset.mem_univ _)
      (fun S₁ h₁ S₂ h₂ hrow ↦ ?_) (fun U _ ↦ ?_) (fun S hS ↦ ?_)
    · rw [minorSpec_eq_diag_of_forall_eq (Finset.mem_filter.mp h₁).2,
        minorSpec_eq_diag_of_forall_eq (Finset.mem_filter.mp h₂).2, hrow]
    · refine ⟨MinorSpec.diag U, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun p hp ↦ ?_⟩,
        MinorSpec.diag_rowSet U⟩
      exact ((MinorSpec.mem_diag_pairs U p).mp hp).2
    · rw [← minorSpec_eq_diag_of_forall_eq (Finset.mem_filter.mp hS).2]
  rw [hdiag_bij]
  have hinner : ∀ U : Finset V,
      MvPolynomial.C (∑ c : ReducedContributor G (MinorSpec.diag U) with c.IsEdgeMonic,
        c.csgn) * ∏ v ∈ U, MvPolynomial.X v =
      ∑ r : {r : ReducedContributor G (MinorSpec.diag U) // r.IsEdgeMonic},
        MvPolynomial.C r.1.csgn * ∏ v ∈ U, MvPolynomial.X v := fun U ↦ by
    rw [map_sum, Finset.sum_mul, ← Finset.sum_coe_sort]
    exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ ↦ by simp) _ _ fun _ ↦ rfl
  simp_rw [hinner]
  rw [← Fintype.sum_sigma (f := fun p : Σ U : Finset V,
    {r : ReducedContributor G (MinorSpec.diag U) // r.IsEdgeMonic} ↦
      MvPolynomial.C p.2.1.csgn * ∏ v ∈ p.1, MvPolynomial.X v)]
  refine (Fintype.sum_equiv
    { toFun := fun p : Σ U : Finset V,
          {r : ReducedContributor G (MinorSpec.diag U) // r.IsEdgeMonic} ↦
        ⟨p.1, p.2.1, p.2.2⟩
      invFun := fun c : DiagReducedContributor G ↦ ⟨c.vertexCompl, ⟨c.toReduced, c.isEdgeMonic⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
    (fun p ↦ MvPolynomial.C p.2.1.csgn * ∏ v ∈ p.1, MvPolynomial.X v)
    (fun c ↦ c.diagMonomial)
    (fun _ ↦ rfl))

/-! ### Signed Extended Monomials and Lemma `\ref{l:samemonomial}` -/

/-- The signed extended monomial
$\mathrm{csgn}(c) \prod_{v \in \overline{V}(c)} x_{vv} \prod_{e \in \overline{E}(c)} x_{ee}$
in `MvPolynomial (V ⊕ E) ℤ` associated to a diagonally reduced contributor `c`. -/
@[expose] noncomputable def DiagReducedContributor.extendedMonomial [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) : MvPolynomial (V ⊕ E) ℤ :=
  MvPolynomial.C c.csgn * (∏ v ∈ c.vertexCompl, MvPolynomial.X (Sum.inl v)) *
    ∏ e ∈ c.edgeCompl, MvPolynomial.X (Sum.inr e)

/-- Unfolding lemma for `DiagReducedContributor.extendedMonomial`. -/
theorem DiagReducedContributor.extendedMonomial_def [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) :
    c.extendedMonomial = MvPolynomial.C c.csgn *
      (∏ v ∈ c.vertexCompl, MvPolynomial.X (Sum.inl v)) *
      ∏ e ∈ c.edgeCompl, MvPolynomial.X (Sum.inr e) := rfl

private theorem rename_sumComm_C_mul_prods {V E : Type*} (a : ℤ) (U : Finset V) (W : Finset E) :
    MvPolynomial.rename (Equiv.sumComm V E)
      (MvPolynomial.C a * (∏ v ∈ U, MvPolynomial.X (Sum.inl v)) *
        ∏ e ∈ W, MvPolynomial.X (Sum.inr e)) =
      MvPolynomial.C a * (∏ e ∈ W, MvPolynomial.X (Sum.inl e)) *
        ∏ v ∈ U, MvPolynomial.X (Sum.inr v) := by
  simp only [map_mul, MvPolynomial.rename_C, map_prod, MvPolynomial.rename_X,
    Equiv.sumComm_apply, Sum.swap_inl, Sum.swap_inr]
  ring

/-- For a diagonally reduced contributor `c`, `c` and `c.dual` have the same signed extended
monomial up to swapping `V` and `E`. -/
theorem DiagReducedContributor.rename_extendedMonomial_dual [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) :
    MvPolynomial.rename (Equiv.sumComm V E) c.extendedMonomial = c.dual.extendedMonomial := by
  rw [extendedMonomial_def, extendedMonomial_def, rename_sumComm_C_mul_prods,
    c.csgn_dual, c.dual_vertexCompl, c.dual_edgeCompl]

/-- For an arbitrary diagonal contributor-dual pair `(c, cDual)`, the signed extended monomials
match under `Equiv.sumComm V E`. -/
theorem IsContributorDual.rename_extendedMonomial [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I} {U : Finset V}
      {W : Finset E}
    {c : ReducedContributor G (MinorSpec.diag U)}
    {cDual : ReducedContributor G.dual (MinorSpec.diag W)} (h : IsContributorDual c cDual) :
    MvPolynomial.rename (Equiv.sumComm V E)
      (MvPolynomial.C c.csgn * (∏ v ∈ U, MvPolynomial.X (Sum.inl v)) *
        ∏ e ∈ c.edgeCompl, MvPolynomial.X (Sum.inr e)) =
      MvPolynomial.C cDual.csgn * (∏ e ∈ W, MvPolynomial.X (Sum.inl e)) *
        ∏ v ∈ cDual.edgeCompl, MvPolynomial.X (Sum.inr v) := by
  have hW : W = c.edgeCompl := by simpa using h.dual_rowSet_eq_edgeCompl
  have hU : U = cDual.edgeCompl := by simpa using h.symm.dual_rowSet_eq_edgeCompl
  rw [rename_sumComm_C_mul_prods, h.csgn_eq_of_diag, ← hW, ← hU]

/-! ### Extended Characteristic Polynomial (`\ref{p:equalextpoly}`, `\ref{t:extpolysum}`) -/

/-- The *extended characteristic polynomial* $\chi^e(\mathbf{L}_G, \mathbf{x}_{V \cup E})$ in
`MvPolynomial (V ⊕ E) ℤ`. -/
@[expose] noncomputable def extendedCharPoly [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) : MvPolynomial (V ⊕ E) ℤ :=
  ∑ c : DiagReducedContributor G, c.extendedMonomial

/-- Unfolding lemma for `extendedCharPoly`. -/
theorem extendedCharPoly_def [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    extendedCharPoly G = ∑ c : DiagReducedContributor G, c.extendedMonomial := rfl

/-- Renaming `V ⊕ E` via `Equiv.sumComm V E` sends `extendedCharPoly G` to
`extendedCharPoly G.dual`. -/
theorem extendedCharPoly_rename_dual [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    MvPolynomial.rename (Equiv.sumComm V E) (extendedCharPoly G) = extendedCharPoly G.dual := by
  rw [extendedCharPoly_def, map_sum]
  simp_rw [DiagReducedContributor.rename_extendedMonomial_dual]
  exact Fintype.sum_equiv (DiagReducedContributor.dualEquiv G) _ _ fun _ ↦ rfl

/-- Single-set dual sum identity: `extendedCharPoly G` equals the dual sum indexed by
`DiagReducedContributor G.dual` after swapping `V` and `E`. -/
theorem extendedCharPoly_eq_sum_dual [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    extendedCharPoly G = ∑ cDual : DiagReducedContributor G.dual,
      MvPolynomial.C cDual.csgn * (∏ v ∈ cDual.edgeCompl, MvPolynomial.X (Sum.inl v)) *
        ∏ e ∈ cDual.vertexCompl, MvPolynomial.X (Sum.inr e) := by
  have h := congrArg (MvPolynomial.rename (Equiv.sumComm E V)) (extendedCharPoly_rename_dual G)
  rw [MvPolynomial.rename_rename] at h
  have hid : (Equiv.sumComm E V ∘ Equiv.sumComm V E : V ⊕ E → V ⊕ E) = id := by
    ext x; cases x <;> rfl
  rw [hid, MvPolynomial.rename_id_apply] at h
  rw [h, extendedCharPoly_def, map_sum]
  refine Finset.sum_congr rfl fun cDual _ ↦ ?_
  rw [DiagReducedContributor.extendedMonomial_def, rename_sumComm_C_mul_prods]

/-- Specializing every hyperedge variable `x_{ee}` (`e : E`) to `1` in `extendedCharPoly G`
recovers `diagCharPoly G.laplacian`. -/
theorem extendedCharPoly_eval_edge_one [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    (extendedCharPoly G).eval₂Hom MvPolynomial.C (Sum.elim MvPolynomial.X (fun _ : E ↦ 1)) =
      diagCharPoly G.laplacian := by
  rw [extendedCharPoly_def, diagCharPoly_laplacian_eq_sum_diagReduced, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [DiagReducedContributor.extendedMonomial_def, DiagReducedContributor.diagMonomial_def,
    map_mul, map_mul, MvPolynomial.eval₂Hom_C, map_prod, map_prod]
  simp only [MvPolynomial.eval₂Hom_X', Sum.elim_inl, Sum.elim_inr, Finset.prod_const_one, mul_one]

/-- Specializing every vertex variable `x_{vv}` (`v : V`) to `1` in `extendedCharPoly G`
recovers `diagCharPoly G.dual.laplacian`. -/
theorem extendedCharPoly_eval_vertex_one [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    (extendedCharPoly G).eval₂Hom MvPolynomial.C (Sum.elim (fun _ : V ↦ 1) MvPolynomial.X) =
      diagCharPoly G.dual.laplacian := by
  rw [← extendedCharPoly_eval_edge_one G.dual, ← extendedCharPoly_rename_dual G,
    MvPolynomial.eval₂Hom_rename]
  exact MvPolynomial.eval₂Hom_congr rfl (funext fun x ↦ by cases x <;> rfl) rfl

/-! ### Extended monomial sign discrepancy: Literal Product $m_c m_{c^*}$ Counterexample on $K_2$ -/

/-- Literal unsigned product `m_c * m_{c^*}`, obtained by multiplying `c.diagMonomial` and
`c.dual.diagMonomial` in `MvPolynomial (V ⊕ E) ℤ`. -/
@[expose] noncomputable def DiagReducedContributor.literalExtendedMonomial [Fintype V]
    [DecidableEq V] [Fintype E] [DecidableEq E] [DecidableEq I]
      {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) : MvPolynomial (V ⊕ E) ℤ :=
  c.diagMonomial.rename Sum.inl * c.dual.diagMonomial.rename Sum.inr

/-- Because `c.dual.csgn = c.csgn ∈ {±1}`, `c.literalExtendedMonomial` squares the sign to `+1`. -/
theorem DiagReducedContributor.literalExtendedMonomial_eq_unsigned [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) :
    c.literalExtendedMonomial =
      (∏ v ∈ c.vertexCompl, MvPolynomial.X (Sum.inl v)) *
        ∏ e ∈ c.edgeCompl, MvPolynomial.X (Sum.inr e) := by
  rw [literalExtendedMonomial, diagMonomial_def, diagMonomial_def, map_mul, map_mul,
    MvPolynomial.rename_C, MvPolynomial.rename_C, map_prod, map_prod]
  simp only [MvPolynomial.rename_X, c.dual_vertexCompl]
  have hsq : c.csgn * c.dual.csgn = 1 := by
    rw [c.csgn_dual, c.csgn_def, ReducedContributor.csgn_def, ← pow_add, ← two_mul, pow_mul]
    simp
  calc (MvPolynomial.C c.csgn * ∏ v ∈ c.vertexCompl, MvPolynomial.X (Sum.inl v)) *
        (MvPolynomial.C c.dual.csgn * ∏ e ∈ c.edgeCompl, MvPolynomial.X (Sum.inr e))
      = MvPolynomial.C (c.csgn * c.dual.csgn) *
          ((∏ v ∈ c.vertexCompl, MvPolynomial.X (Sum.inl v)) *
            ∏ e ∈ c.edgeCompl, MvPolynomial.X (Sum.inr e)) := by rw [map_mul]; ring
    _ = (∏ v ∈ c.vertexCompl, MvPolynomial.X (Sum.inl v)) *
          ∏ e ∈ c.edgeCompl, MvPolynomial.X (Sum.inr e) := by rw [hsq, map_one, one_mul]

/-- Extended polynomial built from the literal unsigned product `literalExtendedMonomial`. -/
@[expose] noncomputable def literalExtendedCharPoly [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    MvPolynomial (V ⊕ E) ℤ :=
  ∑ c : DiagReducedContributor G, c.literalExtendedMonomial

/-- Counterexample on `k2Graph` ($K_2$) refuting the literal unsigned product $m_c m_{c^*}$ in
the extended characteristic polynomial sum: specializing $x_{ee} \mapsto 1$ does not recover
`diagCharPoly k2Graph.laplacian`, and evaluating at `1` gives a nonnegative contributor count
whereas `k2Graph.laplacian.charpoly.eval 1 = -1`. -/
theorem counterexample_literal_extendedPoly :
    (literalExtendedCharPoly k2Graph).eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun _ : Fin 1 ↦ 1)) ≠
      diagCharPoly k2Graph.laplacian ∧
    ((literalExtendedCharPoly k2Graph).eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun _ : Fin 1 ↦ 1))).eval (fun _ ↦ 1) ≠
      k2Graph.laplacian.charpoly.eval 1 := by
  have heval_lit :
      ((literalExtendedCharPoly k2Graph).eval₂Hom MvPolynomial.C
        (Sum.elim MvPolynomial.X (fun _ : Fin 1 ↦ 1))).eval (fun _ ↦ 1) =
        (Fintype.card (DiagReducedContributor k2Graph) : ℤ) := by
    rw [literalExtendedCharPoly, map_sum, MvPolynomial.eval_sum]
    simp_rw [DiagReducedContributor.literalExtendedMonomial_eq_unsigned]
    simp [Finset.card_univ]
  have hk2L : k2Graph.laplacian = Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℤ)) := by
    ext u v
    rw [SignedIncidenceHypergraph.laplacian_apply, Finset.univ_unique, Finset.sum_singleton]
    simp only [SignedIncidenceHypergraph.incMatrix_apply, Matrix.of_apply]
    fin_cases u <;> fin_cases v <;> decide
  have heval_char : k2Graph.laplacian.charpoly.eval (1 : ℤ) = -1 := by
    rw [Matrix.eval_charpoly, hk2L]
    have hmat :
        Matrix.scalar (Fin 2) (1 : ℤ) - Matrix.of (fun _ _ : Fin 2 ↦ (1 : ℤ)) =
          Matrix.of fun u v : Fin 2 ↦ if u = v then (0 : ℤ) else -1 := by
      ext u v; fin_cases u <;> fin_cases v <;> simp
    rw [hmat]
    decide
  have hdiag_eval :
      (diagCharPoly k2Graph.laplacian).eval (fun _ : Fin 2 ↦ (1 : ℤ)) = -1 := by
    rw [diagCharPoly_def, RingHom.map_det]
    have hmat :
        ((MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))).mapMatrix
          (Matrix.diagonal MvPolynomial.X - k2Graph.laplacian.map MvPolynomial.C)) =
          Matrix.of fun u v : Fin 2 ↦ if u = v then (0 : ℤ) else -1 := by
      ext u v
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.sub_apply, hk2L]
      fin_cases u <;> fin_cases v <;> simp [Matrix.diagonal]
    rw [hmat]
    decide
  have hne : (Fintype.card (DiagReducedContributor k2Graph) : ℤ) ≠ -1 := by omega
  refine ⟨fun h ↦ hne ?_, by rw [heval_lit, heval_char]; exact hne⟩
  have h1 := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (1 : ℤ))) h
  rwa [heval_lit, hdiag_eval] at h1

/-! ### Monomial Degrees (`\ref{l:samenumofxs}`, `\ref{l:diffisconstant}`) -/

private theorem prod_X_eq_monomial {σ : Type*} (s : Finset σ) :
    (∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ)) =
      MvPolynomial.monomial (∑ i ∈ s, Finsupp.single i 1) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

private theorem sum_single_one_sum {σ : Type*} (s : Finset σ) :
    ((∑ i ∈ s, (Finsupp.single i 1 : σ →₀ ℕ)).sum fun _ e ↦ e) = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl),
      Finsupp.sum_single_index rfl, ih, Finset.card_insert_of_notMem has, add_comm]

private theorem totalDegree_C_mul_prod_X {σ : Type*} {a : ℤ} (ha : a ≠ 0) (s : Finset σ) :
    (MvPolynomial.C a * ∏ i ∈ s, (MvPolynomial.X i : MvPolynomial σ ℤ)).totalDegree = s.card := by
  rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one,
    MvPolynomial.totalDegree_monomial _ ha, sum_single_one_sum]

/-- The total degree of `c.diagMonomial` equals `c.vertexCompl.card`. -/
@[simp] theorem DiagReducedContributor.totalDegree_diagMonomial [Fintype V] [DecidableEq V]
    [DecidableEq I] {G : SignedIncidenceHypergraph V E I} (c : DiagReducedContributor G) :
    c.diagMonomial.totalDegree = c.vertexCompl.card := by
  rw [diagMonomial_def]
  exact totalDegree_C_mul_prod_X (by simp [csgn_def, ReducedContributor.csgn_def]) c.vertexCompl

/-- The total degree of `r.monomial` equals `S.pairs.card` (and `S.rowSet.card`). -/
@[simp] theorem ReducedContributor.totalDegree_monomial [Fintype V] [DecidableEq V] [DecidableEq I]
    {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V} (r : ReducedContributor G S) :
    r.monomial.totalDegree = S.pairs.card := by
  rw [monomial_def]
  exact totalDegree_C_mul_prod_X (by simp [ReducedContributor.csgn_def]) S.pairs

/-- Missing diagonal variable counts agree across duality:
`|V| - deg(m_c) = |E| - deg(m_{c*})` for every diagonally reduced contributor `c`. -/
theorem DiagReducedContributor.card_compl_sub_totalDegree_diagMonomial [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) :
    Fintype.card V - c.diagMonomial.totalDegree =
      Fintype.card E - c.dual.diagMonomial.totalDegree := by
  rw [totalDegree_diagMonomial, totalDegree_diagMonomial,
    ← Fintype.card_coe c.vertexCompl, ← Fintype.card_coe c.dual.vertexCompl,
    ← Fintype.card_subtype_compl (p := fun v ↦ v ∈ c.vertexCompl),
    ← Fintype.card_subtype_compl (p := fun e ↦ e ∈ c.dual.vertexCompl)]
  exact c.card_active_dual

/-- Missing variable counts agree across arbitrary contributor-dual pairs `(c, cDual)`:
`|V| - deg(m_c) = |E| - deg(m_{cDual})`. -/
theorem IsContributorDual.card_compl_sub_totalDegree_monomial [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
      {S : MinorSpec V}
    {T : MinorSpec E} {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) :
    Fintype.card V - c.monomial.totalDegree = Fintype.card E - cDual.monomial.totalDegree := by
  rw [c.totalDegree_monomial, cDual.totalDegree_monomial, ← S.rowSet_card, ← T.rowSet_card,
    ← Fintype.card_coe S.rowSet, ← Fintype.card_coe T.rowSet,
    ← Fintype.card_subtype_compl (p := fun v ↦ v ∈ S.rowSet),
    ← Fintype.card_subtype_compl (p := fun e ↦ e ∈ T.rowSet)]
  exact h.card_active_eq

/-- Constant monomial degree difference for diagonally reduced contributors:
`|deg(m_c) - deg(m_{c*})| = ||E| - |V||`. -/
theorem DiagReducedContributor.abs_totalDegree_sub_dual [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) :
    |(c.diagMonomial.totalDegree : ℤ) - (c.dual.diagMonomial.totalDegree : ℤ)| =
      |(Fintype.card E : ℤ) - (Fintype.card V : ℤ)| := by
  have h1 : c.diagMonomial.totalDegree ≤ Fintype.card V := by
    rw [totalDegree_diagMonomial]; exact Finset.card_le_univ _
  have h2 : c.dual.diagMonomial.totalDegree ≤ Fintype.card E := by
    rw [totalDegree_diagMonomial]; exact Finset.card_le_univ _
  have hsub := c.card_compl_sub_totalDegree_diagMonomial
  zify [h1, h2] at hsub
  have heq : (c.diagMonomial.totalDegree : ℤ) - (c.dual.diagMonomial.totalDegree : ℤ) =
      -((Fintype.card E : ℤ) - (Fintype.card V : ℤ)) := by omega
  rw [heq, abs_neg]

/-- Constant monomial degree difference for arbitrary contributor-dual pairs `(c, cDual)`:
`|deg(m_c) - deg(m_{cDual})| = ||E| - |V||`. -/
theorem IsContributorDual.abs_totalDegree_sub_dual [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I} {S : MinorSpec V}
    {T : MinorSpec E} {c : ReducedContributor G S} {cDual : ReducedContributor G.dual T}
    (h : IsContributorDual c cDual) :
    |(c.monomial.totalDegree : ℤ) - (cDual.monomial.totalDegree : ℤ)| =
      |(Fintype.card E : ℤ) - (Fintype.card V : ℤ)| := by
  have h1 : c.monomial.totalDegree ≤ Fintype.card V := by
    rw [c.totalDegree_monomial, ← S.rowSet_card]; exact Finset.card_le_univ _
  have h2 : cDual.monomial.totalDegree ≤ Fintype.card E := by
    rw [cDual.totalDegree_monomial, ← T.rowSet_card]; exact Finset.card_le_univ _
  have hsub := h.card_compl_sub_totalDegree_monomial
  zify [h1, h2] at hsub
  have heq : (c.monomial.totalDegree : ℤ) - (cDual.monomial.totalDegree : ℤ) =
      -((Fintype.card E : ℤ) - (Fintype.card V : ℤ)) := by omega
  rw [heq, abs_neg]

/-! ### Combinatorial Proof of Theorem `\ref{t:equal}` -/

/-- Extended-extended monomial of `c : DiagReducedContributor G` in
`MvPolynomial (Option (V ⊕ E)) ℤ` (with `none` representing the un-indexed indeterminate `x`),
obtained by multiplying `c.extendedMonomial` by `x ^ (|V| - deg(m_c))`. -/
@[expose] noncomputable def DiagReducedContributor.extExtMonomial [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) : MvPolynomial (Option (V ⊕ E)) ℤ :=
  MvPolynomial.X none ^ (Fintype.card V - c.diagMonomial.totalDegree) *
    c.extendedMonomial.rename Option.some

/-- Unfolding lemma for `DiagReducedContributor.extExtMonomial`. -/
theorem DiagReducedContributor.extExtMonomial_def [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [DecidableEq I] {G : SignedIncidenceHypergraph V E I}
    (c : DiagReducedContributor G) :
    c.extExtMonomial = MvPolynomial.X none ^ (Fintype.card V - c.diagMonomial.totalDegree) *
      c.extendedMonomial.rename Option.some := rfl

/-- The extended-extended characteristic polynomial obtained by summing `c.extExtMonomial` over
all diagonally reduced contributors `c : DiagReducedContributor G`. -/
@[expose] noncomputable def extExtCharPoly [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    MvPolynomial (Option (V ⊕ E)) ℤ :=
  ∑ c : DiagReducedContributor G, c.extExtMonomial

/-- Unfolding lemma for `extExtCharPoly`. -/
theorem extExtCharPoly_def [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype I]
    [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    extExtCharPoly G = ∑ c : DiagReducedContributor G, c.extExtMonomial := rfl

/-- Duality invariance of `extExtCharPoly` under swapping `V` and `E` while fixing `none` (`x`).
-/
theorem extExtCharPoly_rename_dual [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    MvPolynomial.rename (Equiv.optionCongr (Equiv.sumComm V E)) (extExtCharPoly G) =
      extExtCharPoly G.dual := by
  rw [extExtCharPoly_def, extExtCharPoly_def, map_sum]
  refine Fintype.sum_equiv (DiagReducedContributor.dualEquiv G) _ _ fun c ↦ ?_
  rw [DiagReducedContributor.extExtMonomial_def, DiagReducedContributor.extExtMonomial_def,
    map_mul, map_pow, MvPolynomial.rename_X, Equiv.optionCongr_apply, Option.map_none,
    MvPolynomial.rename_rename,
    show (Equiv.optionCongr (Equiv.sumComm V E) ∘ Option.some : V ⊕ E → Option (E ⊕ V)) =
      Option.some ∘ Equiv.sumComm V E from rfl,
    ← MvPolynomial.rename_rename, c.rename_extendedMonomial_dual,
    c.card_compl_sub_totalDegree_diagMonomial, DiagReducedContributor.dualEquiv_apply]

/-- Dropping `E`-subscripts (`some (Sum.inr e) ↦ none`) in `extExtCharPoly G` produces
`X none ^ |E| * (diagCharPoly G.laplacian).rename Option.some`. -/
theorem dropEdgeSubscripts_extExtCharPoly [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    (extExtCharPoly G).eval₂Hom MvPolynomial.C
        (fun o : Option (V ⊕ E) ↦ match o with
          | none => MvPolynomial.X none
          | some (Sum.inl v) => MvPolynomial.X (some v)
          | some (Sum.inr _) => MvPolynomial.X none) =
      MvPolynomial.X none ^ Fintype.card E * (diagCharPoly G.laplacian).rename Option.some := by
  let φ := MvPolynomial.eval₂Hom MvPolynomial.C
    (fun o : Option (V ⊕ E) ↦ match o with
      | none => (MvPolynomial.X none : MvPolynomial (Option V) ℤ)
      | some (Sum.inl v) => MvPolynomial.X (some v)
      | some (Sum.inr _) => MvPolynomial.X none)
  change φ (extExtCharPoly G) = _
  rw [extExtCharPoly_def, map_sum, diagCharPoly_laplacian_eq_sum_diagReduced, map_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hpow :
      (Fintype.card V - c.diagMonomial.totalDegree) + c.edgeCompl.card = Fintype.card E := by
    rw [c.card_compl_sub_totalDegree_diagMonomial, DiagReducedContributor.totalDegree_diagMonomial,
      c.dual_vertexCompl]
    exact Nat.sub_add_cancel (Finset.card_le_univ _)
  rw [DiagReducedContributor.extExtMonomial_def, DiagReducedContributor.extendedMonomial_def,
    DiagReducedContributor.diagMonomial_def, map_mul, map_pow, MvPolynomial.eval₂Hom_X',
    MvPolynomial.eval₂Hom_rename, map_mul, map_mul, MvPolynomial.eval₂Hom_C, map_prod, map_prod,
    map_mul, MvPolynomial.rename_C, map_prod]
  simp only [Function.comp_def, MvPolynomial.eval₂Hom_X', Finset.prod_const, MvPolynomial.rename_X]
  calc MvPolynomial.X none ^ (Fintype.card V - c.diagMonomial.totalDegree) *
        (MvPolynomial.C c.csgn * (∏ v ∈ c.vertexCompl, MvPolynomial.X (some v)) *
          MvPolynomial.X none ^ c.edgeCompl.card)
      = MvPolynomial.X none ^ ((Fintype.card V - c.diagMonomial.totalDegree) + c.edgeCompl.card) *
          (MvPolynomial.C c.csgn * ∏ v ∈ c.vertexCompl, MvPolynomial.X (some v)) := by
        rw [pow_add]; ring
    _ = MvPolynomial.X none ^ Fintype.card E *
          (MvPolynomial.C c.csgn * ∏ v ∈ c.vertexCompl, MvPolynomial.X (some v)) := by rw [hpow]

/-- Dropping `V`-subscripts (`some (Sum.inl v) ↦ none`) in `extExtCharPoly G` produces
`X none ^ |V| * (diagCharPoly G.dual.laplacian).rename Option.some`. -/
theorem dropVertexSubscripts_extExtCharPoly [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    [Fintype I] [DecidableEq I] (G : SignedIncidenceHypergraph V E I) :
    (extExtCharPoly G).eval₂Hom MvPolynomial.C
        (fun o : Option (V ⊕ E) ↦ match o with
          | none => MvPolynomial.X none
          | some (Sum.inl _) => MvPolynomial.X none
          | some (Sum.inr e) => MvPolynomial.X (some e)) =
      MvPolynomial.X none ^ Fintype.card V *
        (diagCharPoly G.dual.laplacian).rename Option.some := by
  have h := dropEdgeSubscripts_extExtCharPoly G.dual
  rw [← extExtCharPoly_rename_dual G, MvPolynomial.eval₂Hom_rename] at h
  rw [← h]
  refine MvPolynomial.eval₂Hom_congr rfl (funext fun o ↦ ?_) rfl
  rcases o with _ | (v | e) <;> rfl

/-- **Combinatorial Nonzero-Isospectrality Theorem**: for any finite oriented hypergraph `G`,
$x^{|E|} \chi(\mathbf{L}_G, x) = x^{|V|} \chi(\mathbf{L}_{G^*}, x)$ in $\mathbb{Z}[x]$, proved
combinatorially by dropping all indices in the extended-extended polynomial `extExtCharPoly G`. -/
theorem charpoly_laplacian_dual_combinatorial [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] [Fintype I] (G : SignedIncidenceHypergraph V E I) :
    Polynomial.X ^ Fintype.card E * G.laplacian.charpoly =
      Polynomial.X ^ Fintype.card V * G.dual.laplacian.charpoly := by
  classical
  let φE : MvPolynomial (Option (V ⊕ E)) ℤ →+* MvPolynomial (Option V) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun o ↦ match o with
      | none => MvPolynomial.X none
      | some (Sum.inl v) => MvPolynomial.X (some v)
      | some (Sum.inr _) => MvPolynomial.X none
  let φV : MvPolynomial (Option (V ⊕ E)) ℤ →+* MvPolynomial (Option E) ℤ :=
    MvPolynomial.eval₂Hom MvPolynomial.C fun o ↦ match o with
      | none => MvPolynomial.X none
      | some (Sum.inl _) => MvPolynomial.X none
      | some (Sum.inr e) => MvPolynomial.X (some e)
  let evalV : MvPolynomial (Option V) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C fun _ ↦ Polynomial.X
  let evalE : MvPolynomial (Option E) ℤ →+* Polynomial ℤ :=
    MvPolynomial.eval₂Hom Polynomial.C fun _ ↦ Polynomial.X
  have hL : evalV (φE (extExtCharPoly G)) =
      Polynomial.X ^ Fintype.card E * G.laplacian.charpoly := by
    rw [dropEdgeSubscripts_extExtCharPoly, map_mul, map_pow]
    simp only [evalV, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_rename]
    rw [show (fun _ ↦ (Polynomial.X : Polynomial ℤ)) ∘ Option.some = fun _ ↦ Polynomial.X from rfl,
      diagCharPoly_eval_const]
  have hR : evalE (φV (extExtCharPoly G)) =
      Polynomial.X ^ Fintype.card V * G.dual.laplacian.charpoly := by
    rw [dropVertexSubscripts_extExtCharPoly, map_mul, map_pow]
    simp only [evalE, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_rename]
    rw [show (fun _ ↦ (Polynomial.X : Polynomial ℤ)) ∘ Option.some = fun _ ↦ Polynomial.X from rfl,
      diagCharPoly_eval_const]
  have heq : evalV (φE (extExtCharPoly G)) = evalE (φV (extExtCharPoly G)) := by
    dsimp only [evalV, evalE, φE, φV]
    rw [MvPolynomial.map_eval₂Hom, MvPolynomial.map_eval₂Hom]
    exact MvPolynomial.eval₂Hom_congr (RingHom.ext fun _ ↦ by simp)
      (funext fun o ↦ by rcases o with _ | (v | e) <;> simp) rfl
  exact hL.symm.trans (heq.trans hR)

end Papers.arxiv_2506_12271
