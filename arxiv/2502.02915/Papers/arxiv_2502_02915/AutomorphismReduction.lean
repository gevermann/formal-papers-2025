module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ye Luo, "On a trace formula for counting
   Eulerian cycles", arXiv:2502.02915, https://arxiv.org/abs/2502.02915. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Combinatorics.Graph.Simple
public import Papers.arxiv_2502_02915.TraceFormula
public import TauCeti.Combinatorics.Graph.Serre.Aut

import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases

/-!
# Graph Automorphism Reductions for Circuit and Eulerian Cycle Trace Formulas

Induced actions of Serre graph automorphisms `Γ.Aut` on undirected edges, orientations, and
1-chains (`R:auto`), similarity and trace invariance of twisted vertex and edge adjacency matrices
(`L:auto`), restricted orbit partitions `S / P`, reduced circuit and closed-walk trace formulas
(`T:red_counting`), and reduced Eulerian cycle trace formulas (`T:red_counting_eulerian`) under
standard Lean axioms.

Source: `CountingEuerian.tex` (`arXiv:2502.02915`), Section 6.2
(lines 753–894: `\label{R:auto}`). Erratum: in `\label{T:red_counting_eulerian}` (lines 886–892),
invariance of `ε_t^{-σ(γ)}` for `t ≥ 3` requires `∀ τ ∈ H, PreservesOrientation Γ O τ`;
`counterexample_red_counting_eulerian_directed` demonstrates failure on `K₃` at `t = 3`.
-/

public section

namespace Papers.arxiv_2502_02915

open Complex Finset Matrix TauCeti TauCeti.SerreGraph

/-! ### Automorphism Actions on Edges, Orientations, and 1-Chains -/

section AutActions
variable (Γ : SerreGraph)

private noncomputable def autEdgeFun (τ : Γ.Aut) (q : Γ.Edge) : Γ.Edge := Γ.edge (τ • edgeRep Γ q)

private theorem autEdgeFun_edge (τ : Γ.Aut) (e : Γ.E) :
    autEdgeFun Γ τ (Γ.edge e) = Γ.edge (τ • e) := by
  rcases (Γ.edge_eq_iff (edgeRep Γ (Γ.edge e)) e).mp (edge_edgeRep Γ (Γ.edge e)) with h | h
  · rw [autEdgeFun, h]
  · rw [autEdgeFun, h, ← Aut.rev_smul, Γ.edge_rev]

/-- Permutation of undirected edges `Γ.Edge` induced by `τ : Γ.Aut`. -/
noncomputable def autEdgeEquiv (τ : Γ.Aut) : Γ.Edge ≃ Γ.Edge where
  toFun := autEdgeFun Γ τ
  invFun := autEdgeFun Γ τ⁻¹
  left_inv q := by
    obtain ⟨e, rfl⟩ := Γ.edge_surjective q; rw [autEdgeFun_edge, autEdgeFun_edge, inv_smul_smul]
  right_inv q := by
    obtain ⟨e, rfl⟩ := Γ.edge_surjective q; rw [autEdgeFun_edge, autEdgeFun_edge, smul_inv_smul]

@[simp] theorem autEdgeEquiv_edge (τ : Γ.Aut) (e : Γ.E) :
    autEdgeEquiv Γ τ (Γ.edge e) = Γ.edge (τ • e) := autEdgeFun_edge Γ τ e

@[simp] theorem autEdgeEquiv_symm (τ : Γ.Aut) :
    (autEdgeEquiv Γ τ).symm = autEdgeEquiv Γ τ⁻¹ := (rfl)

@[simp] theorem autEdgeEquiv_one : autEdgeEquiv Γ 1 = Equiv.refl Γ.Edge := by
  ext q; obtain ⟨e, rfl⟩ := Γ.edge_surjective q; simp

@[simp] theorem autEdgeEquiv_mul (τ₁ τ₂ : Γ.Aut) (q : Γ.Edge) :
    autEdgeEquiv Γ (τ₁ * τ₂) q = autEdgeEquiv Γ τ₁ (autEdgeEquiv Γ τ₂ q) := by
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q; simp [mul_smul]

@[simp] theorem edgeEnds_autEdgeEquiv (τ : Γ.Aut) (q : Γ.Edge) :
    Γ.edgeEnds (autEdgeEquiv Γ τ q) = (Γ.edgeEnds q).map τ.equivV := by
  obtain ⟨e, rfl⟩ := Γ.edge_surjective q; simp [Aut.smul_vertex_def]

theorem mem_edgeEnds_autEdgeEquiv_iff (τ : Γ.Aut) (v : Γ.V) (q : Γ.Edge) :
    τ • v ∈ Γ.edgeEnds (autEdgeEquiv Γ τ q) ↔ v ∈ Γ.edgeEnds q := by
  rw [edgeEnds_autEdgeEquiv, Aut.smul_vertex_def, Sym2.mem_map]
  exact ⟨fun ⟨w, hw, heq⟩ ↦ τ.equivV.injective heq ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩

theorem edgeEnds_map_iff_mem_edgeEnds (hloop : ∀ d : Γ.E, Γ.src d ≠ Γ.tgt d)
    (eV : Γ.V ≃ Γ.V) (eE : Γ.Edge ≃ Γ.Edge) :
    (∀ q : Γ.Edge, Γ.edgeEnds (eE q) = (Γ.edgeEnds q).map eV) ↔
      ∀ (v : Γ.V) (q : Γ.Edge), v ∈ Γ.edgeEnds q ↔ eV v ∈ Γ.edgeEnds (eE q) := by
  refine ⟨fun h v q ↦ ?_, fun h q ↦ ?_⟩
  · rw [h q, Sym2.mem_map]
    exact ⟨fun hv ↦ ⟨v, hv, rfl⟩, fun ⟨w, hw, heq⟩ ↦ eV.injective heq ▸ hw⟩
  · obtain ⟨d, rfl⟩ := Γ.edge_surjective q
    obtain ⟨d', hd'⟩ := Γ.edge_surjective (eE (Γ.edge d))
    rw [← hd', Γ.edgeEnds_edge, Γ.edgeEnds_edge]
    change s(Γ.src d', Γ.tgt d') = s(eV (Γ.src d), eV (Γ.tgt d))
    have h1 : eV (Γ.src d) ∈ s(Γ.src d', Γ.tgt d') := by
      rw [← Γ.edgeEnds_edge, hd', ← h]; simp [Γ.edgeEnds_edge]
    have h2 : eV (Γ.tgt d) ∈ s(Γ.src d', Γ.tgt d') := by
      rw [← Γ.edgeEnds_edge, hd', ← h]; simp [Γ.edgeEnds_edge]
    have hne : eV (Γ.src d) ≠ eV (Γ.tgt d) := fun heq ↦ hloop d (eV.injective heq)
    rw [Sym2.mem_iff] at h1 h2; rw [Sym2.eq_iff]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact False.elim (hne (h1.trans h2.symm))
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h2.symm, h1.symm⟩
    · exact False.elim (hne (h1.trans h2.symm))

section LiftDart
variable (hloop : ∀ d : Γ.E, Γ.src d ≠ Γ.tgt d) (eV : Γ.V ≃ Γ.V) (eE : Γ.Edge ≃ Γ.Edge)
  (hends : ∀ q : Γ.Edge, Γ.edgeEnds (eE q) = (Γ.edgeEnds q).map eV)

private noncomputable def liftDart (e : Γ.E) : Γ.E := by
  classical
  let d' := edgeRep Γ (eE (Γ.edge e))
  exact if Γ.src d' = eV (Γ.src e) then d' else Γ.rev d'

include hloop hends
private theorem liftDart_spec (e : Γ.E) :
    Γ.edge (liftDart Γ eV eE e) = eE (Γ.edge e) ∧ Γ.src (liftDart Γ eV eE e) = eV (Γ.src e) ∧
      Γ.tgt (liftDart Γ eV eE e) = eV (Γ.tgt e) := by
  classical
  let d' := edgeRep Γ (eE (Γ.edge e))
  have hed : Γ.edge d' = eE (Γ.edge e) := edge_edgeRep Γ _
  have hsym : s(Γ.src d', Γ.tgt d') = s(eV (Γ.src e), eV (Γ.tgt e)) := by
    rw [← Γ.edgeEnds_edge, hed, hends, Γ.edgeEnds_edge]; rfl
  change Γ.edge (if Γ.src d' = eV (Γ.src e) then d' else Γ.rev d') = _ ∧
    Γ.src (if Γ.src d' = eV (Γ.src e) then d' else Γ.rev d') = _ ∧
    Γ.tgt (if Γ.src d' = eV (Γ.src e) then d' else Γ.rev d') = _
  rcases Sym2.eq_iff.mp hsym with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hs h]; exact ⟨hed, hs, ht⟩
  · have hns : Γ.src d' ≠ eV (Γ.src e) := fun h ↦ hloop e (eV.injective (h.symm.trans hs))
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hns]
    exact ⟨(Γ.edge_rev d').trans hed, (Γ.src_rev d').trans ht, (Γ.tgt_rev d').trans hs⟩

private theorem liftDart_unique {e f : Γ.E} (hfe : Γ.edge f = eE (Γ.edge e))
    (hfs : Γ.src f = eV (Γ.src e)) : f = liftDart Γ eV eE e := by
  obtain ⟨he, _, ht⟩ := liftDart_spec Γ hloop eV eE hends e
  rcases (Γ.edge_eq_iff f _).mp (hfe.trans he.symm) with h | h
  · exact h
  · exact False.elim (hloop e (eV.injective (by rw [← hfs, h, Γ.src_rev, ht])))

/-- Constructs `Γ.Aut` on a loopless graph from vertex and edge permutations preserving
`edgeEnds`. -/
noncomputable def autOfVertexEdgeEquiv : Γ.Aut :=
  have hends' : ∀ q : Γ.Edge, Γ.edgeEnds (eE.symm q) = (Γ.edgeEnds q).map eV.symm := fun q ↦ by
    simpa [Sym2.map_map] using (congrArg (Sym2.map eV.symm) (hends (eE.symm q))).symm
  { equivV := eV
    equivE :=
      { toFun := liftDart Γ eV eE, invFun := liftDart Γ eV.symm eE.symm
        left_inv := fun e ↦ by
          obtain ⟨he, hs, _⟩ := liftDart_spec Γ hloop eV eE hends e
          exact (liftDart_unique Γ hloop eV.symm eE.symm hends'
            (by rw [he, Equiv.symm_apply_apply]) (by rw [hs, Equiv.symm_apply_apply])).symm
        right_inv := fun e ↦ by
          obtain ⟨he, hs, _⟩ := liftDart_spec Γ hloop eV.symm eE.symm hends' e
          exact (liftDart_unique Γ hloop eV eE hends
            (by rw [he, Equiv.apply_symm_apply]) (by rw [hs, Equiv.apply_symm_apply])).symm }
    map_src := fun e ↦ (liftDart_spec Γ hloop eV eE hends e).2.1
    map_rev := fun e ↦ by
      dsimp only [Equiv.coe_fn_mk]
      obtain ⟨he, _, ht⟩ := liftDart_spec Γ hloop eV eE hends e
      exact (liftDart_unique Γ hloop eV eE hends
        (by rw [Γ.edge_rev, Γ.edge_rev, he]) (by rw [Γ.src_rev, Γ.src_rev, ht])).symm }

@[simp] theorem autOfVertexEdgeEquiv_smul_vertex (v : Γ.V) :
    autOfVertexEdgeEquiv Γ hloop eV eE hends • v = eV v := (rfl)

@[simp] theorem autEdgeEquiv_autOfVertexEdgeEquiv :
    autEdgeEquiv Γ (autOfVertexEdgeEquiv Γ hloop eV eE hends) = eE := by
  ext q; obtain ⟨e, rfl⟩ := Γ.edge_surjective q
  exact (autEdgeEquiv_edge Γ _ e).trans (liftDart_spec Γ hloop eV eE hends e).1

theorem autOfVertexEdgeEquiv_smul_dart_iff (e f : Γ.E) :
    autOfVertexEdgeEquiv Γ hloop eV eE hends • e = f ↔
      Γ.edge f = eE (Γ.edge e) ∧ Γ.src f = eV (Γ.src e) :=
  ⟨by rintro rfl; exact ⟨(liftDart_spec Γ hloop eV eE hends e).1,
        (liftDart_spec Γ hloop eV eE hends e).2.1⟩,
   fun ⟨he, hs⟩ ↦ (liftDart_unique Γ hloop eV eE hends he hs).symm⟩

end LiftDart

/-- An automorphism `τ : Γ.Aut` preserves an orientation `O` if `τ • e ∈ O` for all `e ∈ O`. -/
def PreservesOrientation (O : Set Γ.E) (τ : Γ.Aut) : Prop := ∀ e ∈ O, τ • e ∈ O

theorem preservesOrientation_def (O : Set Γ.E) (τ : Γ.Aut) :
    PreservesOrientation Γ O τ ↔ ∀ e ∈ O, τ • e ∈ O := Iff.rfl

theorem mem_or_rev_mem_orientation_smul {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (τ : Γ.Aut) (e : Γ.E) : τ • e ∈ O ∨ (τ • e ∉ O ∧ Γ.rev (τ • e) ∈ O) := by
  by_cases h : τ • e ∈ O
  · exact Or.inl h
  · exact Or.inr ⟨h, (IsOrientation.mem_rev_iff Γ hO (τ • e)).mpr h⟩

end AutActions

theorem PreservesOrientation.smul_mem_iff {Γ : SerreGraph} {O : Set Γ.E} (hO : Γ.IsOrientation O)
    {τ : Γ.Aut} (hτ : PreservesOrientation Γ O τ) (d : Γ.E) : τ • d ∈ O ↔ d ∈ O := by
  refine ⟨fun hd ↦ ?_, fun hd ↦ hτ d hd⟩
  by_contra hnd
  have hτrev : Γ.rev (τ • d) ∈ O := by
    rw [Aut.rev_smul]; exact hτ (Γ.rev d) ((IsOrientation.mem_rev_iff Γ hO d).mpr hnd)
  exact IsOrientation.rev_notMem_of_mem Γ hO (τ • d) hd hτrev

theorem PreservesOrientation.inv {Γ : SerreGraph} {O : Set Γ.E} (hO : Γ.IsOrientation O)
    {τ : Γ.Aut} (hτ : PreservesOrientation Γ O τ) : PreservesOrientation Γ O τ⁻¹ :=
  fun e he ↦ by rw [← hτ.smul_mem_iff hO, smul_inv_smul]; exact he

section ChainActions
variable (Γ : SerreGraph)

private def autRawLM (R : Type*) [Ring R] (τ : Γ.Aut) : (Γ.E → R) →ₗ[R] (Γ.E → R) :=
  { toFun := fun c d ↦ c (τ⁻¹ • d), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private theorem autRawLM_single (R : Type*) [DecidableEq Γ.E] [Ring R] (τ : Γ.Aut) (e : Γ.E)
    (r : R) : autRawLM Γ R τ (Pi.single e r) = Pi.single (τ • e) r := by
  ext d; simp only [autRawLM, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply, inv_smul_eq_iff]

private def autChainLM (R : Type*) [DecidableEq Γ.E] [Ring R] (τ : Γ.Aut) :
    Chain₁ Γ R →ₗ[R] Chain₁ Γ R :=
  (freeEdgeRelation Γ R).liftQ ((chainMk Γ R).comp (autRawLM Γ R τ)) <| by
    rw [freeEdgeRelation_def, Submodule.span_le]; rintro x ⟨e, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_add,
      autRawLM_single, autRawLM_single, ← Aut.rev_smul]
    exact (Submodule.Quotient.mk_eq_zero (freeEdgeRelation Γ R)).mpr
      (Submodule.subset_span ⟨τ • e, rfl⟩)

/-- Linear automorphism of `Chain₁ Γ R` induced by `τ : Γ.Aut`. -/
def autChainEquiv (R : Type*) [DecidableEq Γ.E] [Ring R] (τ : Γ.Aut) :
    Chain₁ Γ R ≃ₗ[R] Chain₁ Γ R :=
  LinearEquiv.ofLinearMap (autChainLM Γ R τ) (autChainLM Γ R τ⁻¹)
    ((freeEdgeRelation Γ R).quot_hom_ext _ LinearMap.id fun c ↦ by
      change chainMk Γ R (fun d ↦ c ((τ⁻¹)⁻¹ • (τ⁻¹ • d))) = chainMk Γ R c; simp)
    ((freeEdgeRelation Γ R).quot_hom_ext _ LinearMap.id fun c ↦ by
      change chainMk Γ R (fun d ↦ c (τ⁻¹ • ((τ⁻¹)⁻¹ • d))) = chainMk Γ R c; simp)

@[simp] theorem autChainEquiv_chainMk (R : Type*) [DecidableEq Γ.E] [Ring R] (τ : Γ.Aut)
    (c : Γ.E → R) : autChainEquiv Γ R τ (chainMk Γ R c) = chainMk Γ R (fun d ↦ c (τ⁻¹ • d)) :=
  (rfl)

@[simp] theorem autChainEquiv_dartChain (R : Type*) [DecidableEq Γ.E] [Ring R] (τ : Γ.Aut)
    (e : Γ.E) : autChainEquiv Γ R τ (dartChain Γ R e) = dartChain Γ R (τ • e) := by
  rw [dartChain_def, autChainEquiv_chainMk]
  exact congrArg (chainMk Γ R) (autRawLM_single Γ R τ e 1)

@[simp] theorem autChainEquiv_one (R : Type*) [DecidableEq Γ.E] [Ring R] :
    autChainEquiv Γ R 1 = LinearEquiv.refl R (Chain₁ Γ R) := by
  ext γ; induction γ using chain₁_induction_on with | h c => simp

@[simp] theorem autChainEquiv_symm (R : Type*) [DecidableEq Γ.E] [Ring R] (τ : Γ.Aut) :
    (autChainEquiv Γ R τ).symm = autChainEquiv Γ R τ⁻¹ := (rfl)

@[simp] theorem autChainEquiv_mul (R : Type*) [DecidableEq Γ.E] [Ring R] (τ₁ τ₂ : Γ.Aut)
    (γ : Chain₁ Γ R) :
    autChainEquiv Γ R (τ₁ * τ₂) γ = autChainEquiv Γ R τ₁ (autChainEquiv Γ R τ₂ γ) := by
  induction γ using chain₁_induction_on with | h c => simp [_root_.mul_inv_rev, mul_smul]

theorem autChainEquiv_eq_sum_dartChain {O : Set Γ.E} (hO : Γ.IsOrientation O) (R : Type*)
    [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] [Fintype O] (τ : Γ.Aut) (γ : Chain₁ Γ R) :
    autChainEquiv Γ R τ γ = ∑ e : O, chainEquivFun Γ hO R γ e • dartChain Γ R (τ • e.1) := by
  conv_lhs => rw [chain₁_eq_sum_dartChain Γ hO R γ]
  simp [map_sum]

theorem chainEquivFun_autChainEquiv {O : Set Γ.E} (hO : Γ.IsOrientation O) (R : Type*)
    [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] (τ : Γ.Aut) (γ : Chain₁ Γ R) (e' : O)
    [Decidable (τ⁻¹ • e'.1 ∈ O)] :
    chainEquivFun Γ hO R (autChainEquiv Γ R τ γ) e' =
      if h : τ⁻¹ • e'.1 ∈ O then chainEquivFun Γ hO R γ ⟨τ⁻¹ • e'.1, h⟩
      else -chainEquivFun Γ hO R γ
        ⟨Γ.rev (τ⁻¹ • e'.1), (IsOrientation.mem_rev_iff Γ hO (τ⁻¹ • e'.1)).mpr h⟩ := by
  induction γ using chain₁_induction_on with | h c =>
  rw [autChainEquiv_chainMk, chainEquivFun_chainMk, ← Aut.rev_smul]
  split_ifs with h <;> rw [chainEquivFun_chainMk]
  rw [Γ.rev_rev, neg_sub]

@[simp] theorem chain₁ZModTwoEquivEdge_autChainEquiv [Fintype Γ.E] [DecidableEq Γ.E]
    [Fintype Γ.Edge] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod 2)) (q : Γ.Edge) :
    chain₁ZModTwoEquivEdge Γ (autChainEquiv Γ (ZMod 2) τ γ) (autEdgeEquiv Γ τ q) =
      chain₁ZModTwoEquivEdge Γ γ q := by
  classical
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  let _ : Fintype O := Fintype.ofFinite O
  conv_lhs => rw [chain₁_eq_sum_dartChain Γ hO (ZMod 2) γ]
  conv_rhs => rw [chain₁_eq_sum_dartChain Γ hO (ZMod 2) γ]
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    autChainEquiv_dartChain, chain₁ZModTwoEquivEdge_dartChain, Pi.single_apply,
    ← autEdgeEquiv_edge, (autEdgeEquiv Γ τ).apply_eq_iff_eq]

@[simp] theorem sigmaZModTwo_autChainEquiv [Fintype Γ.E] [DecidableEq Γ.E] [Fintype Γ.Edge]
    (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod 2)) :
    sigmaZModTwo Γ (autChainEquiv Γ (ZMod 2) τ γ) = sigmaZModTwo Γ γ := by
  rw [sigmaZModTwo_def, sigmaZModTwo_def, ← Equiv.sum_comp (autEdgeEquiv Γ τ)]
  simp only [chain₁ZModTwoEquivEdge_autChainEquiv]

@[simp] theorem chainPair_autChainEquiv {O : Set Γ.E} (hO : Γ.IsOrientation O) (R : Type*)
    [Fintype Γ.E] [DecidableEq Γ.E] [CommRing R] (τ : Γ.Aut) (γ α : Chain₁ Γ R) :
    chainPair Γ hO R (autChainEquiv Γ R τ γ) (autChainEquiv Γ R τ α) = chainPair Γ hO R γ α := by
  classical
  let _ : Fintype O := Fintype.ofFinite O
  rw [chainPair_apply, chainPair_apply]
  let ψ : O ≃ O :=
    (orientationEdgeEquiv Γ hO).trans ((autEdgeEquiv Γ τ⁻¹).trans (orientationEdgeEquiv Γ hO).symm)
  refine Fintype.sum_equiv ψ _ _ fun e' ↦ ?_
  have hedge : Γ.edge (ψ e').1 = Γ.edge (τ⁻¹ • e'.1) := by simp [ψ]
  rw [chainEquivFun_autChainEquiv Γ hO R τ γ e', chainEquivFun_autChainEquiv Γ hO R τ α e']
  split_ifs with h
  · rcases (Γ.edge_eq_iff (ψ e').1 (τ⁻¹ • e'.1)).mp hedge with heq | heq
    · rw [show (⟨τ⁻¹ • e'.1, h⟩ : O) = ψ e' from Subtype.ext heq.symm]
    · exact False.elim (IsOrientation.rev_notMem_of_mem Γ hO _ h (heq ▸ (ψ e').2))
  · rw [neg_mul_neg]
    rcases (Γ.edge_eq_iff (ψ e').1 (τ⁻¹ • e'.1)).mp hedge with heq | heq
    · exact False.elim (h (heq ▸ (ψ e').2))
    · rw [show (⟨Γ.rev (τ⁻¹ • e'.1), (IsOrientation.mem_rev_iff Γ hO _).mpr h⟩ : O) = ψ e' from
        Subtype.ext heq.symm]

theorem autChainEquiv_allOnesO_of_preservesOrientation {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (R : Type*) [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] {τ : Γ.Aut}
    (hτ : PreservesOrientation Γ O τ) :
    autChainEquiv Γ R τ (allOnesO Γ hO R) = allOnesO Γ hO R := by
  classical
  apply (chainEquivFun Γ hO R).injective; ext e'
  rw [chainEquivFun_autChainEquiv Γ hO R τ (allOnesO Γ hO R) e']
  split_ifs with h
  · simp
  · exact absurd (hτ.inv hO e'.1 e'.2) h

theorem sigmaO_autChainEquiv_of_preservesOrientation {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.E] {τ : Γ.Aut} (hτ : PreservesOrientation Γ O τ)
    (γ : Chain₁ Γ (ZMod t)) : sigmaO Γ hO t (autChainEquiv Γ (ZMod t) τ γ) = sigmaO Γ hO t γ := by
  rw [sigmaO_eq_chainPair_allOnesO, sigmaO_eq_chainPair_allOnesO]
  conv_lhs => rw [← autChainEquiv_allOnesO_of_preservesOrientation Γ hO (ZMod t) hτ]
  exact chainPair_autChainEquiv Γ hO (ZMod t) τ γ (allOnesO Γ hO (ZMod t))

theorem twistChar_autChainEquiv_both {O : Set Γ.E} (hO : Γ.IsOrientation O) (t : ℕ)
    [Fintype Γ.E] [DecidableEq Γ.E] (τ : Γ.Aut) (γ α : Chain₁ Γ (ZMod t)) :
    twistChar Γ hO t (autChainEquiv Γ (ZMod t) τ γ) (autChainEquiv Γ (ZMod t) τ α) =
      twistChar Γ hO t γ α := by
  rw [twistChar_def, twistChar_def, chainPair_autChainEquiv]

@[simp] theorem twistChar_autChainEquiv {O : Set Γ.E} (hO : Γ.IsOrientation O) (t : ℕ)
    [Fintype Γ.E] [DecidableEq Γ.E] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod t)) (d : Γ.E) :
    twistChar Γ hO t (autChainEquiv Γ (ZMod t) τ γ) (dartChain Γ (ZMod t) (τ • d)) =
      twistChar Γ hO t γ (dartChain Γ (ZMod t) d) := by
  rw [← autChainEquiv_dartChain, twistChar_autChainEquiv_both]

/-- Group homomorphism `Γ.Aut →* Equiv.Perm (Chain₁ Γ R)` sending `τ` to `(autChainEquiv Γ R τ)`. -/
def autChainPermHom (R : Type*) [DecidableEq Γ.E] [Ring R] : Γ.Aut →* Equiv.Perm (Chain₁ Γ R) :=
  { toFun := fun τ ↦ (autChainEquiv Γ R τ).toEquiv
    map_one' := by ext γ; simp
    map_mul' := fun _ _ ↦ by ext γ; simp }

@[simp] theorem autChainPermHom_apply (R : Type*) [DecidableEq Γ.E] [Ring R] (τ : Γ.Aut)
    (γ : Chain₁ Γ R) : autChainPermHom Γ R τ γ = autChainEquiv Γ R τ γ := (rfl)

/-! ### Similarity and Trace Invariance of Twisted Adjacency Matrices -/

@[simp] theorem feedsInto_smul_iff (τ : Γ.Aut) (d₁ d₂ : Γ.E) :
    FeedsInto Γ (τ • d₁) (τ • d₂) ↔ FeedsInto Γ d₁ d₂ := by
  rw [feedsInto_def, feedsInto_def, Aut.rev_smul, Aut.tgt_smul, Aut.src_smul,
    (MulAction.injective τ).ne_iff, (MulAction.injective τ).eq_iff]

@[simp] theorem twistedVertexAdjMatrix_autChainEquiv_apply {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (τ : Γ.Aut)
    (γ : Chain₁ Γ (ZMod t)) (u v : Γ.V) :
    twistedVertexAdjMatrix Γ hO t (autChainEquiv Γ (ZMod t) τ γ) (τ • u) (τ • v) =
      twistedVertexAdjMatrix Γ hO t γ u v := by
  rw [twistedVertexAdjMatrix_apply, twistedVertexAdjMatrix_apply]
  refine (Finset.sum_bij (fun d _ ↦ τ • d)
    (fun d hd ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Aut.src_smul, Aut.tgt_smul,
        (MulAction.injective τ).eq_iff] at hd ⊢; exact hd)
    (fun _ _ _ _ h ↦ MulAction.injective τ h)
    (fun d' hd' ↦ ⟨τ⁻¹ • d', by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Aut.src_smul, Aut.tgt_smul] at hd' ⊢
      exact ⟨by rw [hd'.1, inv_smul_smul], by rw [hd'.2, inv_smul_smul]⟩, smul_inv_smul τ d'⟩)
    (fun d _ ↦ (twistChar_autChainEquiv Γ hO t τ γ d).symm)).symm

@[simp] theorem twistedEdgeAdjMatrix_autChainEquiv_apply {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (τ : Γ.Aut)
    (γ : Chain₁ Γ (ZMod t)) (d₁ d₂ : Γ.E) :
    twistedEdgeAdjMatrix Γ hO t (autChainEquiv Γ (ZMod t) τ γ) (τ • d₁) (τ • d₂) =
      twistedEdgeAdjMatrix Γ hO t γ d₁ d₂ := by
  rw [twistedEdgeAdjMatrix_apply, twistedEdgeAdjMatrix_apply]
  by_cases hf : FeedsInto Γ d₁ d₂
  · have hf' := (feedsInto_smul_iff Γ τ d₁ d₂).mpr hf
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hf' h, ite_eq_left_iff.mpr fun h ↦ absurd hf h,
      twistChar_autChainEquiv]
  · have hf' : ¬ FeedsInto Γ (τ • d₁) (τ • d₂) := fun h ↦ hf ((feedsInto_smul_iff Γ τ d₁ d₂).mp h)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hf', ite_eq_right_iff.mpr fun h ↦ absurd h hf]

theorem isSimilar_twistedVertexAdjMatrix_aut [Fintype Γ.V] {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod t)) :
    (twistedVertexAdjMatrix Γ hO t γ).IsSimilar
      (twistedVertexAdjMatrix Γ hO t (autChainEquiv Γ (ZMod t) τ γ)) := by
  have hre : (twistedVertexAdjMatrix Γ hO t γ).reindex τ.equivV τ.equivV =
      twistedVertexAdjMatrix Γ hO t (autChainEquiv Γ (ZMod t) τ γ) := by
    ext u v; change twistedVertexAdjMatrix Γ hO t γ (τ⁻¹ • u) (τ⁻¹ • v) = _
    rw [← twistedVertexAdjMatrix_autChainEquiv_apply Γ hO t τ γ (τ⁻¹ • u) (τ⁻¹ • v),
      smul_inv_smul, smul_inv_smul]
  exact hre ▸ Matrix.IsSimilar.reindex τ.equivV (twistedVertexAdjMatrix Γ hO t γ)

theorem isSimilar_twistedEdgeAdjMatrix_aut {O : Set Γ.E} (hO : Γ.IsOrientation O) (t : ℕ)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod t)) :
    (twistedEdgeAdjMatrix Γ hO t γ).IsSimilar
      (twistedEdgeAdjMatrix Γ hO t (autChainEquiv Γ (ZMod t) τ γ)) := by
  have hre : (twistedEdgeAdjMatrix Γ hO t γ).reindex τ.equivE τ.equivE =
      twistedEdgeAdjMatrix Γ hO t (autChainEquiv Γ (ZMod t) τ γ) := by
    ext d₁ d₂; change twistedEdgeAdjMatrix Γ hO t γ (τ⁻¹ • d₁) (τ⁻¹ • d₂) = _
    rw [← twistedEdgeAdjMatrix_autChainEquiv_apply Γ hO t τ γ (τ⁻¹ • d₁) (τ⁻¹ • d₂),
      smul_inv_smul, smul_inv_smul]
  exact hre ▸ Matrix.IsSimilar.reindex τ.equivE (twistedEdgeAdjMatrix Γ hO t γ)

theorem trace_twistedVertexAdjMatrix_aut_pow [Fintype Γ.V] {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (t : ℕ) [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod t))
    (l : ℕ) : ((twistedVertexAdjMatrix Γ hO t (autChainEquiv Γ (ZMod t) τ γ)) ^ l).trace =
      ((twistedVertexAdjMatrix Γ hO t γ) ^ l).trace :=
  ((isSimilar_twistedVertexAdjMatrix_aut Γ hO t τ γ).pow l).trace_eq.symm

theorem trace_twistedEdgeAdjMatrix_aut_pow {O : Set Γ.E} (hO : Γ.IsOrientation O) (t : ℕ)
    [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod t)) (l : ℕ) :
    ((twistedEdgeAdjMatrix Γ hO t (autChainEquiv Γ (ZMod t) τ γ)) ^ l).trace =
      ((twistedEdgeAdjMatrix Γ hO t γ) ^ l).trace :=
  ((isSimilar_twistedEdgeAdjMatrix_aut Γ hO t τ γ).pow l).trace_eq.symm

theorem trace_twistedVertexAdjZModTwo_aut_pow [Fintype Γ.V] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod 2)) (l : ℕ) :
    ((twistedVertexAdjZModTwo Γ (autChainEquiv Γ (ZMod 2) τ γ)) ^ l).trace =
      ((twistedVertexAdjZModTwo Γ γ) ^ l).trace := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  simp only [← twistedVertexAdjMatrix_two_eq Γ hO, trace_twistedVertexAdjMatrix_aut_pow]

theorem trace_twistedEdgeAdjZModTwo_aut_pow [Fintype Γ.E] [DecidableEq Γ.V] [DecidableEq Γ.E]
    (τ : Γ.Aut) (γ : Chain₁ Γ (ZMod 2)) (l : ℕ) :
    ((twistedEdgeAdjZModTwo Γ (autChainEquiv Γ (ZMod 2) τ γ)) ^ l).trace =
      ((twistedEdgeAdjZModTwo Γ γ) ^ l).trace := by
  obtain ⟨O, hO⟩ := exists_isOrientation Γ
  simp only [← twistedEdgeAdjMatrix_two_eq Γ hO, trace_twistedEdgeAdjMatrix_aut_pow]

end ChainActions

/-! ### Restricted Orbit Partitions `S / P` and Sum Grouping -/

section OrbitPartition
variable {α : Type*} (P : Subgroup (Equiv.Perm α))

/-- Equivalence relation on `S : Set α` induced by restricted orbits under `P ≤ Equiv.Perm α`. -/
def restrictedOrbitSetoid (S : Set α) : Setoid S where
  r x y := ∃ π ∈ P, π x.1 = y.1
  iseqv :=
    ⟨fun _ ↦ ⟨1, P.one_mem, rfl⟩,
     fun ⟨π, hπ, h⟩ ↦ ⟨π⁻¹, P.inv_mem hπ, by simp [← h]⟩,
     fun ⟨π₁, hπ₁, h₁⟩ ⟨π₂, hπ₂, h₂⟩ ↦
       ⟨π₂ * π₁, P.mul_mem hπ₂ hπ₁, by simp [Equiv.Perm.mul_apply, h₁, h₂]⟩⟩

@[simp] theorem restrictedOrbitSetoid_rel_iff (S : Set α) (x y : S) :
    (restrictedOrbitSetoid P S).r x y ↔ ∃ π ∈ P, π x.1 = y.1 := Iff.rfl

/-- Scoped classical decidability of the restricted orbit relation on `S`. -/
noncomputable scoped instance instDecidableRelRestrictedOrbitSetoid (S : Set α) :
    DecidableRel (restrictedOrbitSetoid P S).r := Classical.decRel _

/-- Quotient `S / P` of a subset `S : Set α` by restricted orbits under `P ≤ Equiv.Perm α`. -/
abbrev RestrictedOrbitQuotient (S : Set α) : Type _ := Quotient (restrictedOrbitSetoid P S)

/-- Finite restricted orbit class `[x] ⊆ S` corresponding to `q : RestrictedOrbitQuotient P S`. -/
noncomputable def orbitClassFinset (S : Set α) [Fintype S] (q : RestrictedOrbitQuotient P S) :
    Finset S := by
  classical exact Finset.univ.filter fun x : S ↦ Quotient.mk (restrictedOrbitSetoid P S) x = q

@[simp] theorem mem_orbitClassFinset_iff (S : Set α) [Fintype S]
    (q : RestrictedOrbitQuotient P S) (x : S) :
    x ∈ orbitClassFinset P S q ↔ Quotient.mk (restrictedOrbitSetoid P S) x = q := by
  classical simp [orbitClassFinset]

theorem mem_orbitClassFinset_mk_iff (S : Set α) [Fintype S] (x y : S) :
    y ∈ orbitClassFinset P S (Quotient.mk (restrictedOrbitSetoid P S) x) ↔
      ∃ π ∈ P, π x.1 = y.1 := by
  rw [mem_orbitClassFinset_iff, eq_comm, Quotient.eq]; exact Iff.rfl

theorem orbitClassFinset_nonempty (S : Set α) [Fintype S] (q : RestrictedOrbitQuotient P S) :
    (orbitClassFinset P S q).Nonempty := by
  induction q using Quotient.ind with | _ x => exact ⟨x, by simp⟩

theorem pairwiseDisjoint_orbitClassFinset (S : Set α) [Fintype S] :
    (Set.univ : Set (RestrictedOrbitQuotient P S)).PairwiseDisjoint (orbitClassFinset P S) := by
  intro q₁ _ q₂ _ hne; change Disjoint (orbitClassFinset P S q₁) (orbitClassFinset P S q₂)
  rw [Finset.disjoint_left]; intro x hx₁ hx₂
  rw [mem_orbitClassFinset_iff] at hx₁ hx₂; exact hne (hx₁.symm.trans hx₂)

theorem biUnion_orbitClassFinset (S : Set α) [Fintype S] [DecidableEq S] :
    Finset.univ.biUnion (orbitClassFinset P S) = (Finset.univ : Finset S) := by ext x; simp

/-- Explicit finset family `S / P` of restricted orbits inside `S : Finset α`. -/
noncomputable def orbitPartitionFinset [Fintype α] [DecidableEq α] (S : Finset α) :
    Finset (Finset α) := by classical exact S.image fun x ↦ S.filter fun y ↦ ∃ π ∈ P, π x = y

theorem mem_orbitPartitionFinset_iff [Fintype α] [DecidableEq α] (S : Finset α) (C : Finset α) :
    C ∈ orbitPartitionFinset P S ↔
      ∃ x ∈ S, (by classical exact S.filter fun y ↦ ∃ π ∈ P, π x = y) = C := by
  classical simp [orbitPartitionFinset]

theorem card_orbitPartitionFinset_eq [Fintype α] [DecidableEq α] (S : Finset α) :
    (orbitPartitionFinset P S).card = Fintype.card (RestrictedOrbitQuotient P (S : Set α)) := by
  classical
  let φ : RestrictedOrbitQuotient P (S : Set α) → Finset α :=
    Quotient.lift (fun x : (S : Set α) ↦ S.filter fun y ↦ ∃ π ∈ P, π x.1 = y)
      (fun x₁ x₂ ⟨π₀, hπ₀, hx⟩ ↦ by
        ext y; simp only [Finset.mem_filter]; refine and_congr_right fun _ ↦
          ⟨fun ⟨π, hπ, hy⟩ ↦ ⟨π * π₀⁻¹, P.mul_mem hπ (P.inv_mem hπ₀), by simp [← hx, hy]⟩,
           fun ⟨π, hπ, hy⟩ ↦ ⟨π * π₀, P.mul_mem hπ hπ₀, by simp [hx, hy]⟩⟩)
  symm; rw [← Finset.card_univ]
  refine Finset.card_bij (fun q _ ↦ φ q)
    (fun q _ ↦ by
      induction q using Quotient.ind with | _ x =>
      exact (mem_orbitPartitionFinset_iff P S _).mpr ⟨x.1, x.2, rfl⟩)
    (fun q₁ _ q₂ _ h ↦ by
      induction q₁ using Quotient.ind with | _ x₁ =>
      induction q₂ using Quotient.ind with | _ x₂ =>
      have hx₂ : x₂.1 ∈ φ (Quotient.mk (restrictedOrbitSetoid P (S : Set α)) x₂) :=
        Finset.mem_filter.mpr ⟨x₂.2, 1, P.one_mem, rfl⟩
      rw [← h] at hx₂; exact Quotient.sound (Finset.mem_filter.mp hx₂).2)
    (fun C hC ↦ by
      obtain ⟨x, hx, rfl⟩ := (mem_orbitPartitionFinset_iff P S C).mp hC
      exact ⟨Quotient.mk (restrictedOrbitSetoid P (S : Set α)) ⟨x, hx⟩, Finset.mem_univ _, rfl⟩)

theorem sum_restrictedOrbitQuotient_mul {R : Type*} [Semiring R] (S : Set α) [Fintype S]
    (w f : S → R) (hf : ∀ x y : S, (restrictedOrbitSetoid P S).r x y → f x = f y) :
    (∑ x : S, w x * f x) =
      ∑ q : RestrictedOrbitQuotient P S,
        (∑ x ∈ orbitClassFinset P S q, w x) * Quotient.lift f hf q := by
  classical
  rw [← biUnion_orbitClassFinset P S, Finset.sum_biUnion (fun q₁ _ q₂ _ hne ↦
    pairwiseDisjoint_orbitClassFinset P S (Set.mem_univ q₁) (Set.mem_univ q₂) hne)]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun x hx ↦ by rw [← (mem_orbitClassFinset_iff P S q x).mp hx]; rfl

theorem sum_restrictedOrbitQuotient_const (S : Set α) [Fintype S] (g : S → ℂ)
    (hg : ∀ x y : S, (restrictedOrbitSetoid P S).r x y → g x = g y) :
    (∑ x : S, g x) =
      ∑ q : RestrictedOrbitQuotient P S,
        ((orbitClassFinset P S q).card : ℂ) * Quotient.lift g hg q := by
  simpa using sum_restrictedOrbitQuotient_mul P S (fun _ ↦ (1 : ℂ)) g hg

end OrbitPartition

/-- Scoped finiteness of `(submodChain Γ R F : Set (Chain₁ Γ R))` when `Γ.E` and `R` are finite. -/
noncomputable scoped instance instFintypeElemSubmodChain (Γ : SerreGraph) (R : Type*)
    [Fintype Γ.E] [DecidableEq Γ.E] [Ring R] [Fintype R] (F : Set Γ.E) :
    Fintype ↥(submodChain Γ R F : Set (Chain₁ Γ R)) := instFintypeSubmodChain Γ R F

/-- Scoped finiteness of `(edgeSubmodChain Γ S : Set (Chain₁ Γ (ZMod 2)))` when `Γ.E` is finite. -/
noncomputable scoped instance instFintypeElemEdgeSubmodChain (Γ : SerreGraph) [Fintype Γ.E]
    [DecidableEq Γ.E] (S : Set Γ.Edge) :
    Fintype ↥(edgeSubmodChain Γ S : Set (Chain₁ Γ (ZMod 2))) := instFintypeEdgeSubmodChain Γ S

/-- Subgroup of `Equiv.Perm (Chain₁ Γ R)` induced by a subgroup `H ≤ Γ.Aut`. -/
def autPermSubgroup (Γ : SerreGraph) (R : Type*) [DecidableEq Γ.E] [Ring R]
    (H : Subgroup Γ.Aut) : Subgroup (Equiv.Perm (Chain₁ Γ R)) := H.map (autChainPermHom Γ R)

theorem autPermSubgroup_def (Γ : SerreGraph) (R : Type*) [DecidableEq Γ.E] [Ring R]
    (H : Subgroup Γ.Aut) : autPermSubgroup Γ R H = H.map (autChainPermHom Γ R) := (rfl)

@[simp] theorem mem_autPermSubgroup_iff (Γ : SerreGraph) (R : Type*) [DecidableEq Γ.E] [Ring R]
    (H : Subgroup Γ.Aut) (π : Equiv.Perm (Chain₁ Γ R)) :
    π ∈ autPermSubgroup Γ R H ↔ ∃ τ ∈ H, (autChainEquiv Γ R τ).toEquiv = π := Subgroup.mem_map

theorem restrictedOrbitSetoid_autPermSubgroup_iff (Γ : SerreGraph) (R : Type*) [DecidableEq Γ.E]
    [Ring R] (H : Subgroup Γ.Aut) (S : Set (Chain₁ Γ R)) (x y : S) :
    (restrictedOrbitSetoid (autPermSubgroup Γ R H) S).r x y ↔
      ∃ τ ∈ H, autChainEquiv Γ R τ x.1 = y.1 := by
  simp only [restrictedOrbitSetoid_rel_iff, mem_autPermSubgroup_iff]
  exact ⟨fun ⟨_, ⟨τ, hτ, rfl⟩, hy⟩ ↦ ⟨τ, hτ, hy⟩,
    fun ⟨τ, hτ, hy⟩ ↦ ⟨(autChainEquiv Γ R τ).toEquiv, ⟨τ, hτ, rfl⟩, hy⟩⟩

/-! ### Reduced Counting Formulas and Sharpness Counterexample on `K₃` -/

/-- Lifts an `H`-invariant function on `Chain₁ Γ R` to `RestrictedOrbitQuotient`. -/
noncomputable def liftOrbitChain {Γ : SerreGraph} {R : Type*} [DecidableEq Γ.E] [Ring R]
    (H : Subgroup Γ.Aut) (S : Set (Chain₁ Γ R)) (f : Chain₁ Γ R → ℂ)
    (hf : ∀ τ ∈ H, ∀ γ : Chain₁ Γ R, f (autChainEquiv Γ R τ γ) = f γ) :
    RestrictedOrbitQuotient (autPermSubgroup Γ R H) S → ℂ :=
  Quotient.lift (fun γ : S ↦ f γ.1) fun x y hxy ↦ by
    obtain ⟨τ, hτ, hy⟩ := (restrictedOrbitSetoid_autPermSubgroup_iff Γ R H S x y).mp hxy
    rw [← hy, hf τ hτ x.1]

@[simp] theorem liftOrbitChain_mk {Γ : SerreGraph} {R : Type*} [DecidableEq Γ.E] [Ring R]
    (H : Subgroup Γ.Aut) (S : Set (Chain₁ Γ R)) (f : Chain₁ Γ R → ℂ)
    (hf : ∀ τ ∈ H, ∀ γ : Chain₁ Γ R, f (autChainEquiv Γ R τ γ) = f γ) (γ : S) :
    liftOrbitChain H S f hf (Quotient.mk _ γ) = f γ.1 := (rfl)

theorem circuitCount_eq_orbit_trace_sum (Γ : SerreGraph) [Fintype Γ.V] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (H : Subgroup Γ.Aut) {F : Set Γ.E} (hFO : F ⊆ O) [Fintype F]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ submodChain Γ (ZMod t) F) {l : ℕ} (hl : 1 ≤ l) :
    let P := autPermSubgroup Γ (ZMod t) H; let S : Set _ := submodChain Γ (ZMod t) F
    (circuitCount Γ t hO F α l : ℂ) = 1 / (t : ℂ) ^ Fintype.card F *
      ∑ q : RestrictedOrbitQuotient P S,
        (∑ γ' ∈ orbitClassFinset P S q, rootPow t (-chainPair Γ hO (ZMod t) γ'.1 α)) *
        liftOrbitChain H S (fun γ ↦ ((twistedEdgeAdjMatrix Γ hO t γ) ^ l).trace)
          (fun τ _ γ ↦ trace_twistedEdgeAdjMatrix_aut_pow Γ hO t τ γ l) q :=
  (circuitCount_eq_trace_sum Γ hO t hFO hα hl).trans
    (congrArg _ (sum_restrictedOrbitQuotient_mul _ _ _ _ _))

theorem closedWalkCount_eq_orbit_trace_sum (Γ : SerreGraph) [Fintype Γ.V] {O : Set Γ.E}
    (hO : Γ.IsOrientation O) (t : ℕ) [NeZero t] [Fintype Γ.E] [DecidableEq Γ.V]
    [DecidableEq Γ.E] (H : Subgroup Γ.Aut) {F : Set Γ.E} (hFO : F ⊆ O) [Fintype F]
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ submodChain Γ (ZMod t) F) {l : ℕ} (hl : 1 ≤ l) :
    let P := autPermSubgroup Γ (ZMod t) H; let S : Set _ := submodChain Γ (ZMod t) F
    (closedWalkCount Γ t hO F α l : ℂ) = 1 / (t : ℂ) ^ Fintype.card F *
      ∑ q : RestrictedOrbitQuotient P S,
        (∑ γ' ∈ orbitClassFinset P S q, rootPow t (-chainPair Γ hO (ZMod t) γ'.1 α)) *
        liftOrbitChain H S (fun γ ↦ ((twistedVertexAdjMatrix Γ hO t γ) ^ l).trace)
          (fun τ _ γ ↦ trace_twistedVertexAdjMatrix_aut_pow Γ hO t τ γ l) q :=
  (closedWalkCount_eq_trace_sum Γ hO t hFO hα hl).trans
    (congrArg _ (sum_restrictedOrbitQuotient_mul _ _ _ _ _))

theorem circuitCountFull_eq_orbit_trace_sum (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (t : ℕ) [NeZero t] (H : Subgroup Γ.Aut)
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ Homology₁ Γ (ZMod t)) {l : ℕ} (hl : 1 ≤ l) :
    let P := autPermSubgroup Γ (ZMod t) H; let S : Set _ := submodChain Γ (ZMod t) (O \ T.darts)
    (circuitCountFull Γ t α l : ℂ) = 1 / (t : ℂ) ^ genus Γ *
      ∑ q : RestrictedOrbitQuotient P S,
        (∑ γ' ∈ orbitClassFinset P S q, rootPow t (-chainPair Γ hO (ZMod t) γ'.1 α)) *
        liftOrbitChain H S (fun γ ↦ ((twistedEdgeAdjMatrix Γ hO t γ) ^ l).trace)
          (fun τ _ γ ↦ trace_twistedEdgeAdjMatrix_aut_pow Γ hO t τ γ l) q :=
  (circuitCountFull_eq_trace_sum Γ hO T t hα hl).trans
    (congrArg _ (sum_restrictedOrbitQuotient_mul _ _ _ _ _))

theorem closedWalkCountFull_eq_orbit_trace_sum (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] {O : Set Γ.E} (hO : Γ.IsOrientation O)
    (T : Γ.SpanningTree) (t : ℕ) [NeZero t] (H : Subgroup Γ.Aut)
    {α : Chain₁ Γ (ZMod t)} (hα : α ∈ Homology₁ Γ (ZMod t)) {l : ℕ} (hl : 1 ≤ l) :
    let P := autPermSubgroup Γ (ZMod t) H; let S : Set _ := submodChain Γ (ZMod t) (O \ T.darts)
    (closedWalkCountFull Γ t α l : ℂ) = 1 / (t : ℂ) ^ genus Γ *
      ∑ q : RestrictedOrbitQuotient P S,
        (∑ γ' ∈ orbitClassFinset P S q, rootPow t (-chainPair Γ hO (ZMod t) γ'.1 α)) *
        liftOrbitChain H S (fun γ ↦ ((twistedVertexAdjMatrix Γ hO t γ) ^ l).trace)
          (fun τ _ γ ↦ trace_twistedVertexAdjMatrix_aut_pow Γ hO t τ γ l) q :=
  (closedWalkCountFull_eq_trace_sum Γ hO T t hα hl).trans
    (congrArg _ (sum_restrictedOrbitQuotient_mul _ _ _ _ _))

theorem ec_eq_orbit_trace_twistedEdgeAdjZModTwo (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (heul : Nonempty (EulerianCircuit Γ))
    (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree) (H : Subgroup Γ.Aut) :
    let P := autPermSubgroup Γ (ZMod 2) H; let S : Set _ := edgeSubmodChain Γ (coTreeEdges Γ T)
    (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
      ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
        liftOrbitChain H S (fun γ ↦ (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
            ((twistedEdgeAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace)
          (fun τ _ γ ↦ by
            rw [sigmaZModTwo_autChainEquiv, trace_twistedEdgeAdjZModTwo_aut_pow]) q :=
  (ec_eq_trace_twistedEdgeAdjZModTwo Γ heul hm T).trans
    (congrArg _ (sum_restrictedOrbitQuotient_const _ _ _ _))

theorem ec_eq_orbit_trace_twistedVertexAdjZModTwo (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (heul : Nonempty (EulerianCircuit Γ))
    (hm : 1 ≤ Fintype.card Γ.Edge) (T : Γ.SpanningTree) (H : Subgroup Γ.Aut) :
    let P := autPermSubgroup Γ (ZMod 2) H; let S : Set _ := edgeSubmodChain Γ (coTreeEdges Γ T)
    (ec Γ : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (2 : ℂ) ^ genus Γ) *
      ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
        liftOrbitChain H S (fun γ ↦ (-1 : ℂ) ^ (sigmaZModTwo Γ γ).val *
            ((twistedVertexAdjZModTwo Γ γ) ^ Fintype.card Γ.Edge).trace)
          (fun τ _ γ ↦ by
            rw [sigmaZModTwo_autChainEquiv, trace_twistedVertexAdjZModTwo_aut_pow]) q :=
  (ec_eq_trace_twistedVertexAdjZModTwo Γ heul hm T).trans
    (congrArg _ (sum_restrictedOrbitQuotient_const _ _ _ _))

theorem ecDir_eq_orbit_trace_twistedEdgeAdjMatrix (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge)
    (T : Γ.SpanningTree) {O : Set Γ.E} (hO : IsEulerianOrientation Γ O) (H : Subgroup Γ.Aut)
    (hH : ∀ τ ∈ H, PreservesOrientation Γ O τ) {t : ℕ} (ht : 3 ≤ t) :
    let _ : NeZero t := ⟨by omega⟩
    let P := autPermSubgroup Γ (ZMod t) H; let S : Set _ := submodChain Γ (ZMod t) (O \ T.darts)
    (ecDir Γ O : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (t : ℂ) ^ genus Γ) *
      ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
        liftOrbitChain H S (fun γ ↦ rootPow t (-sigmaO Γ hO.1 t γ) *
            ((twistedEdgeAdjMatrix Γ hO.1 t γ) ^ Fintype.card Γ.Edge).trace)
          (fun τ hτ γ ↦ by
            have hOr : Γ.IsOrientation O := hO.1
            change rootPow t (-sigmaO Γ hOr t _) * ((twistedEdgeAdjMatrix Γ hOr t _) ^ _).trace =
              rootPow t (-sigmaO Γ hOr t γ) * ((twistedEdgeAdjMatrix Γ hOr t γ) ^ _).trace
            rw [sigmaO_autChainEquiv_of_preservesOrientation Γ hOr t (hH τ hτ),
              trace_twistedEdgeAdjMatrix_aut_pow]) q :=
  let _ : NeZero t := ⟨by omega⟩
  (ecDir_eq_trace_twistedEdgeAdjMatrix Γ hm T hO ht).trans
    (congrArg _ (sum_restrictedOrbitQuotient_const _ _ _ _))

theorem ecDir_eq_orbit_trace_twistedVertexAdjMatrix (Γ : SerreGraph) [Fintype Γ.V] [Fintype Γ.E]
    [Fintype Γ.Edge] [DecidableEq Γ.V] [DecidableEq Γ.E] (hm : 1 ≤ Fintype.card Γ.Edge)
    (T : Γ.SpanningTree) {O : Set Γ.E} (hO : IsEulerianOrientation Γ O) (H : Subgroup Γ.Aut)
    (hH : ∀ τ ∈ H, PreservesOrientation Γ O τ) {t : ℕ} (ht : 3 ≤ t) :
    let _ : NeZero t := ⟨by omega⟩
    let P := autPermSubgroup Γ (ZMod t) H; let S : Set _ := submodChain Γ (ZMod t) (O \ T.darts)
    (ecDir Γ O : ℂ) = 1 / ((Fintype.card Γ.Edge : ℂ) * (t : ℂ) ^ genus Γ) *
      ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
        liftOrbitChain H S (fun γ ↦ rootPow t (-sigmaO Γ hO.1 t γ) *
            ((twistedVertexAdjMatrix Γ hO.1 t γ) ^ Fintype.card Γ.Edge).trace)
          (fun τ hτ γ ↦ by
            have hOr : Γ.IsOrientation O := hO.1
            change rootPow t (-sigmaO Γ hOr t _) * ((twistedVertexAdjMatrix Γ hOr t _) ^ _).trace =
              rootPow t (-sigmaO Γ hOr t γ) * ((twistedVertexAdjMatrix Γ hOr t γ) ^ _).trace
            rw [sigmaO_autChainEquiv_of_preservesOrientation Γ hOr t (hH τ hτ),
              trace_twistedVertexAdjMatrix_aut_pow]) q :=
  let _ : NeZero t := ⟨by omega⟩
  (ecDir_eq_trace_twistedVertexAdjMatrix Γ hm T hO ht).trans
    (congrArg _ (sum_restrictedOrbitQuotient_const _ _ _ _))

private theorem path_disp_eq (Γ : SerreGraph) (val : Γ.V → ℤ) {S : Set Γ.E}
    (hstep : ∀ e ∈ S, ∀ f ∈ S, Γ.tgt e = Γ.src f → f ≠ Γ.rev e →
      val (Γ.tgt f) - val (Γ.src f) = val (Γ.tgt e) - val (Γ.src e)) :
    ∀ {a b c : Γ.V} (q : Γ.Path a b) (d : Quiver.Hom b c),
      Path.IsReduced Γ (q.cons d) → (∀ e ∈ Path.darts Γ (q.cons d), e ∈ S) →
      val c - val a = ((q.length + 1 : ℕ) : ℤ) * (val (Γ.tgt d.1) - val (Γ.src d.1))
  | _, _, _, .nil, d, _, _ => by rw [Quiver.Path.length_nil, d.2.1, d.2.2]; ring
  | _, b, c, .cons r e, d, hred, hmem => by
    obtain ⟨hr, hne⟩ := (Path.isReduced_cons_cons Γ r e d).mp hred
    have hmr : ∀ x ∈ Path.darts Γ (r.cons e), x ∈ S :=
      fun x hx ↦ hmem x (by rw [Path.darts_cons]; exact List.mem_append_left _ hx)
    have hst := hstep e.1 (hmr e.1 (by rw [Path.darts_cons]; simp))
      d.1 (hmem d.1 (by rw [Path.darts_cons]; simp)) (e.2.2.trans d.2.1.symm) hne
    have ih := path_disp_eq Γ val hstep r e hr hmr
    rw [Quiver.Path.length_cons]; rw [← hst] at ih
    have hbc : val c - val b = val (Γ.tgt d.1) - val (Γ.src d.1) := by rw [d.2.1, d.2.2]
    push_cast at ih ⊢; linarith

private def mkSpanningTreeOfDisp (Γ : SerreGraph) (v₀ : Γ.V) (val : Γ.V → ℤ) (S : Set Γ.E)
    (hrev : ∀ e ∈ S, Γ.rev e ∈ S)
    (hp₀ : ∀ v : Γ.V, ∃ p : Γ.Path v₀ v, ∀ e ∈ Path.darts Γ p, e ∈ S)
    (hstep : ∀ e ∈ S, ∀ f ∈ S, Γ.tgt e = Γ.src f → f ≠ Γ.rev e →
      val (Γ.tgt f) - val (Γ.src f) = val (Γ.tgt e) - val (Γ.src e))
    (hne : ∀ e ∈ S, val (Γ.tgt e) - val (Γ.src e) ≠ 0) : Γ.SpanningTree where
  darts := S
  rev_mem := hrev
  isTree := by
    rw [isTree_iff, connected_iff, preconnected_restrict_iff, isAcyclic_restrict_iff]
    refine ⟨⟨⟨v₀⟩, fun a b ↦ ?_⟩, fun u p hp hmem ↦ ?_⟩
    · obtain ⟨pa, hpa⟩ := hp₀ a; obtain ⟨pb, hpb⟩ := hp₀ b
      refine ⟨pa.reverse.comp pb, fun e he ↦ ?_⟩
      rw [Path.darts_comp, Path.darts_reverse, List.mem_append] at he
      rcases he with ha | hb
      · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ha
        exact hrev d (hpa d (List.mem_reverse.mp hd))
      · exact hpb e hb
    · cases p with
      | nil => rfl
      | cons q d =>
        have hdisp := path_disp_eq Γ val hstep q d hp hmem
        rw [sub_self] at hdisp
        exact False.elim (mul_ne_zero (by positivity)
          (hne d.1 (hmem d.1 (by rw [Path.darts_cons]; simp))) hdisp.symm)

/-- Triangle Serre graph `K₃` on `Fin 3` with darts `0: 0→1`, `1: 1→2`, `2: 2→0` and reverses. -/
abbrev k3Graph : SerreGraph where
  V := Fin 3
  E := Fin 6
  src := ![0, 1, 2, 1, 2, 0]
  rev := ![3, 4, 5, 0, 1, 2]
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide

/-- Scoped finiteness of undirected edges of `k3Graph`. -/
noncomputable scoped instance instFintypeK3GraphEdge : Fintype k3Graph.Edge :=
  instFintypeEdge k3Graph

/-- Scoped decidable equality on undirected edges of `k3Graph`. -/
noncomputable scoped instance instDecidableEqK3GraphEdge : DecidableEq k3Graph.Edge :=
  instDecidableEqEdge k3Graph

/-- Cyclic Eulerian orientation `O = {0→1, 1→2, 2→0}` of `k3Graph`. -/
abbrev k3Orientation : Set k3Graph.E := (({0, 1, 2} : Finset (Fin 6)) : Set (Fin 6))

theorem isEulerianOrientation_k3Orientation : IsEulerianOrientation k3Graph k3Orientation := by
  let _ : Fintype {e : k3Graph.E // e ∈ k3Orientation} :=
    Subtype.fintype fun e : Fin 6 ↦ e ∈ ({0, 1, 2} : Finset (Fin 6))
  rw [isEulerianOrientation_iff_balanced]
  refine ⟨(k3Graph.isOrientation_iff _).mpr fun e ↦ by fin_cases e <;> decide, fun v ↦ ?_⟩
  simp only [SerreGraph.tgt_def]; fin_cases v <;> decide

private theorem exists_nil_path (Γ : SerreGraph) (v : Γ.V) (S : Set Γ.E) :
    ∃ p : Γ.Path v v, ∀ e ∈ Path.darts Γ p, e ∈ S := ⟨.nil, by simp [Path.darts_nil]⟩

private theorem exists_one_path (Γ : SerreGraph) (d : Γ.E) {u v : Γ.V} (hu : Γ.src d = u)
    (hv : Γ.tgt d = v) (S : Set Γ.E) (hd : d ∈ S) :
    ∃ p : Γ.Path u v, ∀ e ∈ Path.darts Γ p, e ∈ S := by
  subst hu hv; exact ⟨(Γ.dart d).toPath, by simp [Path.darts_toPath, SerreGraph.dart_val, hd]⟩

private theorem exists_two_path (Γ : SerreGraph) (d₁ d₂ : Γ.E) {u w : Γ.V} (hu : Γ.src d₁ = u)
    (hm : Γ.tgt d₁ = Γ.src d₂) (hw : Γ.tgt d₂ = w) (S : Set Γ.E) (h1 : d₁ ∈ S) (h2 : d₂ ∈ S) :
    ∃ p : Γ.Path u w, ∀ e ∈ Path.darts Γ p, e ∈ S := by
  subst hu hw; exact ⟨((Γ.dart d₁).toPath.cast rfl hm).comp (Γ.dart d₂).toPath,
    by simp [Path.darts_cast, Path.darts_toPath, SerreGraph.dart_val, h1, h2]⟩

/-- Spanning tree `T = {0—1, 1—2}` of `k3Graph` with co-tree dart `2 : 2→0` in `k3Orientation`. -/
def k3SpanningTree : k3Graph.SpanningTree :=
  let S : Set k3Graph.E := (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6))
  mkSpanningTreeOfDisp k3Graph 0 (fun v ↦ v.1) S
    (fun e he ↦ by revert he; fin_cases e <;> decide)
    (fun v ↦ by
      fin_cases v
      · exact exists_nil_path k3Graph 0 S
      · exact exists_one_path k3Graph 0 rfl (by simp [SerreGraph.tgt_def]) S (by simp [S])
      · exact exists_two_path k3Graph 0 1 rfl (by simp [SerreGraph.tgt_def])
          (by simp [SerreGraph.tgt_def]) S (by simp [S]) (by simp [S]))
    (fun e he f hf ht hne ↦ by
      simp only [SerreGraph.tgt_def] at ht ⊢; revert he hf ht hne
      fin_cases e <;> fin_cases f <;> decide)
    (fun e he ↦ by simp only [SerreGraph.tgt_def]; revert he; fin_cases e <;> decide)

theorem k3SpanningTree_darts :
    k3SpanningTree.darts = (({0, 1, 3, 4} : Finset (Fin 6)) : Set (Fin 6)) := (rfl)

/-- Reflection automorphism `τ` of `k3Graph` swapping vertices `0 ↔ 2` and reversing `2 : 2→0`. -/
def k3SwapAut : k3Graph.Aut where
  equivV :=
    { toFun := ![2, 1, 0], invFun := ![2, 1, 0]
      left_inv := fun v ↦ by fin_cases v <;> decide
      right_inv := fun v ↦ by fin_cases v <;> decide }
  equivE :=
    { toFun := ![4, 3, 5, 1, 0, 2], invFun := ![4, 3, 5, 1, 0, 2]
      left_inv := fun e ↦ by fin_cases e <;> decide
      right_inv := fun e ↦ by fin_cases e <;> decide }
  map_src e := by fin_cases e <;> decide
  map_rev e := by fin_cases e <;> decide

/-- Two-element automorphism subgroup `H = ⟨k3SwapAut⟩ ≤ k3Graph.Aut`. -/
noncomputable def k3AutSubgroup : Subgroup k3Graph.Aut := Subgroup.closure {k3SwapAut}

private def k3VertexModel (z w : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i = 2 ∧ j = 0 then z else if i = 0 ∧ j = 2 then w
    else 1

private theorem trace_k3VertexModel_cube (z w : ℂ) :
    ((k3VertexModel z w) ^ 3).trace = 3 * (z + w) := by
  rw [pow_succ, pow_two, Matrix.trace_fin_three]
  simp [k3VertexModel, Matrix.mul_apply, Fin.sum_univ_three]; ring

private theorem trace_edgeAdjMatrix_k3_cube : ((edgeAdjMatrix k3Graph) ^ 3).trace = 6 := by
  have hm : edgeAdjMatrix k3Graph = Matrix.of fun i j : Fin 6 ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 3 ∧ j = 5) ∨
        (i = 5 ∧ j = 4) ∨ (i = 4 ∧ j = 3) then (1 : ℂ) else 0 := by
    ext i j; rw [edgeAdjMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [feedsInto_def, SerreGraph.tgt_def]
  rw [hm, pow_succ, pow_two]
  simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_six]; norm_num

/-- Counterexample showing orientation preservation is indispensable in the directed `t ≥ 3`
case of the automorphism-reduced Eulerian trace formula (`k3Graph`, `t = 3`, `k3AutSubgroup`). -/
theorem counterexample_red_counting_eulerian_directed :
    let S := (submodChain k3Graph (ZMod 3) (k3Orientation \ k3SpanningTree.darts) :
      Set (Chain₁ k3Graph (ZMod 3)))
    let P := autPermSubgroup k3Graph (ZMod 3) k3AutSubgroup
    let hO := isEulerianOrientation_k3Orientation
    let γ₀ : S := ⟨0, (submodChain k3Graph (ZMod 3) _).zero_mem⟩
    k3Graph.Connected ∧ k3Graph.toGraph.Simple ∧ Nonempty (EulerianCircuit k3Graph) ∧
      IsEulerianOrientation k3Graph k3Orientation ∧ ecDir k3Graph k3Orientation = 1 ∧
      Fintype.card (RestrictedOrbitQuotient P S) = 2 ∧
      orbitClassFinset P S (Quotient.mk (restrictedOrbitSetoid P S) γ₀) = {γ₀} ∧
      (orbitClassFinset P S (Quotient.mk (restrictedOrbitSetoid P S) γ₀)).card = 1 ∧
      (∃ (γ₁ γ₂ : S) (hne : γ₁ ≠ γ₂),
        γ₁.1 = (1 : ZMod 3) • dartChain k3Graph (ZMod 3) 2 ∧
        γ₂.1 = (2 : ZMod 3) • dartChain k3Graph (ZMod 3) 2 ∧
        orbitClassFinset P S (Quotient.mk (restrictedOrbitSetoid P S) γ₁) =
          Finset.cons γ₁ {γ₂} (Finset.notMem_singleton.mpr hne) ∧
        (orbitClassFinset P S (Quotient.mk (restrictedOrbitSetoid P S) γ₁)).card = 2) ∧
      ∀ rep : RestrictedOrbitQuotient P S → S, (∀ q, rep q ∈ orbitClassFinset P S q) →
        let rhsEdge : ℂ := 1 / ((Fintype.card k3Graph.Edge : ℂ) * (3 : ℂ) ^ genus k3Graph) *
          ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
            (rootPow 3 (-sigmaO k3Graph hO.1 3 (rep q).1) *
              ((twistedEdgeAdjMatrix k3Graph hO.1 3 (rep q).1) ^ Fintype.card k3Graph.Edge).trace)
        let rhsVertex : ℂ := 1 / ((Fintype.card k3Graph.Edge : ℂ) * (3 : ℂ) ^ genus k3Graph) *
          ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
            (rootPow 3 (-sigmaO k3Graph hO.1 3 (rep q).1) *
              ((twistedVertexAdjMatrix k3Graph hO.1 3 (rep q).1) ^ Fintype.card k3Graph.Edge).trace)
        rhsEdge.im ≠ 0 ∧ rhsEdge ≠ (ecDir k3Graph k3Orientation : ℂ) ∧
          rhsVertex.im ≠ 0 ∧ rhsVertex ≠ (ecDir k3Graph k3Orientation : ℂ) := by
  intro S P hO γ₀; classical
  have hOr : k3Graph.IsOrientation k3Orientation := hO.1
  let _ : Fintype {e : k3Graph.E // e ∈ k3Orientation} :=
    Subtype.fintype fun e : Fin 6 ↦ e ∈ ({0, 1, 2} : Finset (Fin 6))
  have hconn : k3Graph.Connected := k3Graph.nonempty_spanningTree_iff.mp ⟨k3SpanningTree⟩
  have hsimple : k3Graph.toGraph.Simple :=
    { not_isLoopAt := fun q x hlink ↦ by
        obtain ⟨d, rfl⟩ := k3Graph.edge_surjective q
        change k3Graph.toGraph.IsLink (k3Graph.edge d) x x at hlink
        rw [toGraph_isLink, edgeEnds_edge, Sym2.eq_iff] at hlink
        have heq : k3Graph.src d = k3Graph.tgt d := by
          rcases hlink with ⟨hs, ht⟩ | ⟨hs, ht⟩ <;> exact hs.trans ht.symm
        simp only [SerreGraph.tgt_def] at heq; revert heq; fin_cases d <;> decide
      eq_of_isLink := fun q₁ q₂ x y h₁ h₂ ↦ by
        obtain ⟨d₁, rfl⟩ := k3Graph.edge_surjective q₁
        obtain ⟨d₂, rfl⟩ := k3Graph.edge_surjective q₂
        rw [toGraph_isLink, edgeEnds_edge] at h₁ h₂
        have hsym := Sym2.eq_iff.mp (h₁.trans h₂.symm)
        rw [k3Graph.edge_eq_iff]; simp only [SerreGraph.tgt_def] at hsym
        revert hsym; fin_cases d₁ <;> fin_cases d₂ <;> decide }
  have hbal := ((isEulerianOrientation_iff_balanced k3Graph k3Orientation).mp hO).2
  have heul : Nonempty (EulerianCircuit k3Graph) := by
    have hallO := allOnesO_mem_homology₁_of_balanced k3Graph hOr (ZMod 2) hbal
    rw [allOnesO_zmodTwo_eq_allOnes] at hallO
    exact ((tfae_eulerian k3Graph hconn hOr).out 3 1).mp hallO
  have hm_eq : Fintype.card k3Graph.Edge = 3 := by
    have h2 := card_darts_eq_two_mul_card_edge k3Graph
    have hE : Fintype.card k3Graph.E = 6 := Fintype.card_fin 6; omega
  have hg_eq : genus k3Graph = 1 := by
    rw [genus_def, hm_eq]; change 3 + 1 - Fintype.card (Fin 3) = 1; simp
  have he2O : (2 : Fin 6) ∈ k3Orientation := by decide
  have hsdiff_eq : k3Orientation \ k3SpanningTree.darts = {(2 : Fin 6)} := by
    ext d; rw [Set.mem_sdiff, k3SpanningTree_darts, Set.mem_singleton_iff]; fin_cases d <;> decide
  have he2_mem : (2 : Fin 6) ∈ k3Orientation \ k3SpanningTree.darts := by rw [hsdiff_eq]; rfl
  let mkSub (c : ZMod 3) : S := ⟨c • dartChain k3Graph (ZMod 3) 2, by
    change _ ∈ submodChain k3Graph (ZMod 3) (k3Orientation \ k3SpanningTree.darts)
    rw [submodChain_def]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_image_of_mem _ he2_mem))⟩
  let γ₁ : S := mkSub 1; let γ₂ : S := mkSub 2
  have hγ₀ : mkSub 0 = γ₀ := Subtype.ext (by simp [mkSub, γ₀])
  have hS_Three : ∀ x : S, x = γ₀ ∨ x = γ₁ ∨ x = γ₂ := fun x ↦ by
    have ⟨c, hc⟩ : ∃ c : ZMod 3, chainEquivFun k3Graph hOr (ZMod 3) x.1 ⟨2, he2O⟩ = c := ⟨_, rfl⟩
    have hx : x = mkSub c := by
      apply Subtype.ext; apply (chainEquivFun k3Graph hOr (ZMod 3)).injective; ext ⟨e1, he1⟩
      by_cases he2 : e1 = 2
      · subst he2; rw [map_smul, chainEquivFun_dartChain_of_mem k3Graph hOr (ZMod 3) he2O]
        simp [hc]
      · have hnot : e1 ∉ k3Orientation \ k3SpanningTree.darts := by rw [hsdiff_eq]; exact he2
        rw [(mem_submodChain_iff k3Graph hOr (ZMod 3) Set.sdiff_subset x.1).mp x.2 ⟨e1, he1⟩ hnot,
          map_smul, chainEquivFun_dartChain_of_mem k3Graph hOr (ZMod 3) he2O]
        simp [Subtype.ext_iff, Ne.symm he2]
    rw [hx]; fin_cases c
    · exact Or.inl hγ₀
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hp_pos : ∀ (c : ZMod 3) (e : Fin 6) (he : e ∈ k3Orientation),
      chainPair k3Graph hOr (ZMod 3) (mkSub c).1 (dartChain k3Graph (ZMod 3) e) =
        if e = 2 then c else 0 := fun c e he ↦ by
    rw [chainPair_apply]
    simp only [mkSub, map_smul, Pi.smul_apply, smul_eq_mul,
      chainEquivFun_dartChain_of_mem k3Graph hOr (ZMod 3) he2O,
      chainEquivFun_dartChain_of_mem k3Graph hOr (ZMod 3) he, Pi.single_apply, Subtype.ext_iff]
    rw [Finset.sum_eq_single ⟨2, he2O⟩] <;> simp +contextual [eq_comm]
  have hpair_d : ∀ (c : ZMod 3) (d : k3Graph.E),
      chainPair k3Graph hOr (ZMod 3) (mkSub c).1 (dartChain k3Graph (ZMod 3) d) =
        if d = 2 then c else if d = 5 then -c else 0 := fun c d ↦ by
    fin_cases d
    · exact hp_pos c 0 (by decide)
    · exact hp_pos c 1 (by decide)
    · exact hp_pos c 2 he2O
    · change chainPair k3Graph hOr (ZMod 3) (mkSub c).1
        (dartChain k3Graph (ZMod 3) (k3Graph.rev 0)) = 0
      rw [dartChain_rev, map_neg, hp_pos c 0 (by decide)]; simp
    · change chainPair k3Graph hOr (ZMod 3) (mkSub c).1
        (dartChain k3Graph (ZMod 3) (k3Graph.rev 1)) = 0
      rw [dartChain_rev, map_neg, hp_pos c 1 (by decide)]; simp
    · change chainPair k3Graph hOr (ZMod 3) (mkSub c).1
        (dartChain k3Graph (ZMod 3) (k3Graph.rev 2)) = -c
      rw [dartChain_rev, map_neg, hp_pos c 2 he2O]; simp
  have hσ : ∀ c : ZMod 3, sigmaO k3Graph hOr 3 (mkSub c).1 = c := fun c ↦ by
    rw [sigmaO_eq_chainPair_allOnesO, chainPair_apply]
    simp only [mkSub, map_smul, Pi.smul_apply, smul_eq_mul,
      chainEquivFun_dartChain_of_mem k3Graph hOr (ZMod 3) he2O,
      chainEquivFun_allOnesO k3Graph hOr (ZMod 3), mul_one, Pi.single_apply]
    rw [Finset.sum_eq_single ⟨2, he2O⟩] <;> simp +contextual
  have hne_mk : ∀ {a b : ZMod 3}, a ≠ b → mkSub a ≠ mkSub b := fun hab h ↦
    hab ((hσ _).symm.trans ((congrArg (sigmaO k3Graph hOr 3 ∘ Subtype.val) h).trans (hσ _)))
  have hne01 : γ₀ ≠ γ₁ := hγ₀ ▸ hne_mk (by decide)
  have hne02 : γ₀ ≠ γ₂ := hγ₀ ▸ hne_mk (by decide)
  have hne12 : γ₁ ≠ γ₂ := hne_mk (by decide)
  have hswap_γ₁ : autChainEquiv k3Graph (ZMod 3) k3SwapAut γ₁.1 = γ₂.1 := by
    change autChainEquiv k3Graph (ZMod 3) k3SwapAut
      ((1 : ZMod 3) • dartChain k3Graph (ZMod 3) 2) =
      (2 : ZMod 3) • dartChain k3Graph (ZMod 3) 2
    rw [one_smul, autChainEquiv_dartChain k3Graph (ZMod 3) k3SwapAut 2,
      Aut.smul_dart_def k3SwapAut 2, show k3SwapAut.equivE 2 = k3Graph.rev 2 from rfl,
      dartChain_rev, ← neg_one_smul (ZMod 3), show (-1 : ZMod 3) = 2 by decide]
  let q₀ : RestrictedOrbitQuotient P S := Quotient.mk (restrictedOrbitSetoid P S) γ₀
  let q₁ : RestrictedOrbitQuotient P S := Quotient.mk (restrictedOrbitSetoid P S) γ₁
  have hq₁₂ : Quotient.mk (restrictedOrbitSetoid P S) γ₂ = q₁ :=
    (Quotient.eq.mpr ((restrictedOrbitSetoid_autPermSubgroup_iff _ _ _ _ _ _).mpr
      ⟨k3SwapAut, Subgroup.subset_closure (Set.mem_singleton _), hswap_γ₁⟩)).symm
  have hq_ne : q₀ ≠ q₁ := fun h ↦ by
    obtain ⟨τ, -, h0⟩ :=
      (restrictedOrbitSetoid_autPermSubgroup_iff _ _ _ _ _ _).mp (Quotient.eq.mp h)
    rw [map_zero] at h0; exact hne01 (Subtype.ext h0)
  have hq_all : ∀ q : RestrictedOrbitQuotient P S, q = q₀ ∨ q = q₁ := fun q ↦ by
    induction q using Quotient.ind with | _ x =>
    rcases hS_Three x with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr hq₁₂
  have hclass₀ : orbitClassFinset P S q₀ = {γ₀} := by
    ext x; rw [mem_orbitClassFinset_iff, Finset.mem_singleton]
    rcases hS_Three x with rfl | rfl | rfl
    · simp [q₀]
    · exact ⟨fun h ↦ absurd h.symm hq_ne, fun h ↦ absurd h.symm hne01⟩
    · rw [hq₁₂]; exact ⟨fun h ↦ absurd h.symm hq_ne, fun h ↦ absurd h.symm hne02⟩
  have hclass₁ : orbitClassFinset P S q₁ =
      Finset.cons γ₁ {γ₂} (Finset.notMem_singleton.mpr hne12) := by
    ext x; rw [mem_orbitClassFinset_iff, Finset.mem_cons, Finset.mem_singleton]
    rcases hS_Three x with rfl | rfl | rfl
    · exact ⟨fun h ↦ absurd h hq_ne, fun h ↦ h.elim (fun e ↦ absurd e hne01)
        (fun e ↦ absurd e hne02)⟩
    · simp [q₁]
    · simp [hq₁₂]
  have huniv_Q : (Finset.univ : Finset (RestrictedOrbitQuotient P S)) = {q₀, q₁} := by
    ext q; simp [hq_all q]
  have hcard_Q : Fintype.card (RestrictedOrbitQuotient P S) = 2 := by
    rw [← Finset.card_univ, huniv_Q, Finset.card_pair hq_ne]
  have hcard₀ : (orbitClassFinset P S q₀).card = 1 := by rw [hclass₀, Finset.card_singleton]
  have hcard₁ : (orbitClassFinset P S q₁).card = 2 := by
    rw [hclass₁, Finset.card_cons, Finset.card_singleton]
  have huniv_S : (Finset.univ : Finset S) = {γ₀, γ₁, γ₂} := by ext x; simp [hS_Three x]
  have hζ_sum : rootPow 3 (-1) + rootPow 3 (-2) = -1 := by
    have hgeom := (isPrimitiveRoot_rootOfUnity (by decide : 3 ≠ 0)).geom_sum_eq_zero (by decide)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
      at hgeom
    rw [show (-1 : ZMod 3) = 2 by decide, show (-2 : ZMod 3) = 1 by decide, rootPow_def,
      rootPow_def]
    change rootOfUnity 3 ^ 2 + rootOfUnity 3 ^ 1 = -1
    rw [pow_one]; linear_combination hgeom
  have hmatV : ∀ c : ZMod 3, twistedVertexAdjMatrix k3Graph hOr 3 (mkSub c).1 =
      k3VertexModel (rootPow 3 c) (rootPow 3 (-c)) := fun c ↦ by
    ext u v; rw [twistedVertexAdjMatrix_apply]
    have huniv6 : (Finset.univ : Finset k3Graph.E) = {0, 1, 2, 3, 4, 5} := by
      ext d; fin_cases d <;> decide
    rw [huniv6]; simp only [twistChar_def, hpair_d c, Finset.sum_filter]
    fin_cases u <;> fin_cases v <;> simp [SerreGraph.tgt_def, k3VertexModel]
  have htrV₀ : ((twistedVertexAdjMatrix k3Graph hOr 3 γ₀.1) ^ 3).trace = 6 := by
    rw [← hγ₀, hmatV 0, neg_zero, rootPow_zero, trace_k3VertexModel_cube]; norm_num
  have htrV₁ : ((twistedVertexAdjMatrix k3Graph hOr 3 γ₁.1) ^ 3).trace = -3 := by
    have hr1 : rootPow 3 1 = rootPow 3 (-2) := rfl
    rw [show γ₁ = mkSub 1 from rfl, hmatV 1, trace_k3VertexModel_cube, hr1, add_comm, hζ_sum]
    norm_num
  have htrV₁₂ : ((twistedVertexAdjMatrix k3Graph hOr 3 γ₂.1) ^ 3).trace =
      ((twistedVertexAdjMatrix k3Graph hOr 3 γ₁.1) ^ 3).trace := by
    rw [← hswap_γ₁]
    exact trace_twistedVertexAdjMatrix_aut_pow k3Graph hOr 3 k3SwapAut γ₁.1 3
  have hsum_S : ∀ M : S → ℂ, M γ₀ = 6 → M γ₂ = M γ₁ →
      1 / ((Fintype.card k3Graph.Edge : ℂ) * (3 : ℂ) ^ genus k3Graph) *
        (∑ γ : S, rootPow 3 (-sigmaO k3Graph hOr 3 γ.1) * M γ) = (6 - M γ₁) / 9 :=
      fun M h0 h12 ↦ by
    rw [hm_eq, hg_eq, huniv_S, Finset.sum_insert (by simp [hne01, hne02]),
      Finset.sum_insert (by simp [hne12]), Finset.sum_singleton, ← hγ₀, hσ 0,
      show mkSub 0 = γ₀ from hγ₀, h0, hσ 1, hσ 2, h12]
    simp only [neg_zero, rootPow_zero, one_mul, pow_one]
    linear_combination (1 / 9 : ℂ) * M γ₁ * hζ_sum
  have hecDir_C : (ecDir k3Graph k3Orientation : ℂ) = 1 := by
    have hun := ecDir_eq_trace_twistedVertexAdjMatrix k3Graph (by rw [hm_eq]; decide)
      k3SpanningTree hO (by decide : 3 ≤ 3)
    dsimp only at hun
    change (ecDir k3Graph k3Orientation : ℂ) = 1 / ((Fintype.card k3Graph.Edge : ℂ) *
      (3 : ℂ) ^ genus k3Graph) * ∑ γ : S, rootPow 3 (-sigmaO k3Graph hOr 3 γ.1) *
        ((twistedVertexAdjMatrix k3Graph hOr 3 γ.1) ^ Fintype.card k3Graph.Edge).trace at hun
    rw [hun, hsum_S (fun γ ↦ ((twistedVertexAdjMatrix k3Graph hOr 3 γ.1) ^
      Fintype.card k3Graph.Edge).trace) (by rw [hm_eq]; exact htrV₀)
      (by rw [hm_eq]; exact htrV₁₂), hm_eq, htrV₁]; norm_num
  have hecDir : ecDir k3Graph k3Orientation = 1 :=
    Nat.cast_injective (hecDir_C.trans Nat.cast_one.symm)
  have htrE₀ : ((twistedEdgeAdjMatrix k3Graph hOr 3 γ₀.1) ^ 3).trace = 6 := by
    change ((twistedEdgeAdjMatrix k3Graph hOr 3 0) ^ 3).trace = 6
    rw [twistedEdgeAdjMatrix_zero, trace_edgeAdjMatrix_k3_cube]
  have htrE₁₂ : ((twistedEdgeAdjMatrix k3Graph hOr 3 γ₂.1) ^ 3).trace =
      ((twistedEdgeAdjMatrix k3Graph hOr 3 γ₁.1) ^ 3).trace := by
    rw [← hswap_γ₁]
    exact trace_twistedEdgeAdjMatrix_aut_pow k3Graph hOr 3 k3SwapAut γ₁.1 3
  have htrE₁ : ((twistedEdgeAdjMatrix k3Graph hOr 3 γ₁.1) ^ 3).trace = -3 := by
    have hun := ecDir_eq_trace_twistedEdgeAdjMatrix k3Graph (by rw [hm_eq]; decide)
      k3SpanningTree hO (by decide : 3 ≤ 3)
    dsimp only at hun
    change (ecDir k3Graph k3Orientation : ℂ) = 1 / ((Fintype.card k3Graph.Edge : ℂ) *
      (3 : ℂ) ^ genus k3Graph) * ∑ γ : S, rootPow 3 (-sigmaO k3Graph hOr 3 γ.1) *
        ((twistedEdgeAdjMatrix k3Graph hOr 3 γ.1) ^ Fintype.card k3Graph.Edge).trace at hun
    rw [hecDir_C, hsum_S (fun γ ↦ ((twistedEdgeAdjMatrix k3Graph hOr 3 γ.1) ^
      Fintype.card k3Graph.Edge).trace) (by rw [hm_eq]; exact htrE₀)
      (by rw [hm_eq]; exact htrE₁₂), hm_eq] at hun
    linear_combination 9 * hun
  have him_ζ : (rootOfUnity 3).im ≠ 0 := by
    rw [rootOfUnity_def, show (2 * Real.pi * Complex.I / ((3 : ℕ) : ℂ)) =
      ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      Complex.add_im, Complex.cos_ofReal_im, Complex.mul_I_im, Complex.sin_ofReal_re, zero_add]
    exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have him_rootPow : ∀ c : ZMod 3, c = -1 ∨ c = -2 → (rootPow 3 c).im ≠ 0 := by
    rintro c (rfl | rfl)
    · rw [show (-1 : ZMod 3) = -(1 : ZMod 3) by rfl, rootPow_neg, Complex.star_def,
        Complex.conj_im, neg_ne_zero, rootPow_def, ZMod.val_one, pow_one]; exact him_ζ
    · rw [show (-2 : ZMod 3) = 1 by decide, rootPow_def, ZMod.val_one, pow_one]; exact him_ζ
  refine ⟨hconn, hsimple, heul, hO, hecDir, hcard_Q, hclass₀, hcard₀,
    ⟨γ₁, γ₂, hne12, rfl, rfl, hclass₁, hcard₁⟩, fun rep hrep ↦ ?_⟩
  have hrep₀ : rep q₀ = γ₀ := Finset.mem_singleton.mp (hclass₀ ▸ hrep q₀)
  have hrep₁ : rep q₁ = γ₁ ∨ rep q₁ = γ₂ := by simpa [hclass₁, Finset.mem_cons] using hrep q₁
  have hcalc : ∀ M : S → ℂ, M γ₀ = 6 → M γ₁ = -3 → M γ₂ = -3 →
      (1 / ((Fintype.card k3Graph.Edge : ℂ) * (3 : ℂ) ^ genus k3Graph) *
        ∑ q : RestrictedOrbitQuotient P S, ((orbitClassFinset P S q).card : ℂ) *
          (rootPow 3 (-sigmaO k3Graph hOr 3 (rep q).1) * M (rep q))).im ≠ 0 := by
    intro M hM₀ hM₁ hM₂
    have ⟨c, hc, hσc, hMc⟩ : ∃ c : ZMod 3, (c = -1 ∨ c = -2) ∧
        -sigmaO k3Graph hOr 3 (rep q₁).1 = c ∧ M (rep q₁) = -3 := by
      rcases hrep₁ with h1 | h2
      · exact ⟨-1, Or.inl rfl, by rw [h1, hσ 1], h1 ▸ hM₁⟩
      · exact ⟨-2, Or.inr rfl, by rw [h2, hσ 2], h2 ▸ hM₂⟩
    rw [hm_eq, hg_eq, huniv_Q, Finset.sum_pair hq_ne, hcard₀, hcard₁, hrep₀, hM₀, ← hγ₀, hσ 0,
      hσc, hMc]
    simp only [neg_zero, rootPow_zero, one_mul, Nat.cast_one, Nat.cast_ofNat, pow_one]
    rw [show (1 / (3 * (3 : ℂ)) * (6 + 2 * (rootPow 3 c * (-3)))) =
      ((2 / 3 : ℝ) : ℂ) - ((2 / 3 : ℝ) : ℂ) * rootPow 3 c by push_cast; ring,
      Complex.sub_im, Complex.ofReal_im, zero_sub, neg_ne_zero]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    exact mul_ne_zero (by norm_num) (him_rootPow c hc)
  have himE := hcalc
    (fun x ↦ ((twistedEdgeAdjMatrix k3Graph hOr 3 x.1) ^ Fintype.card k3Graph.Edge).trace)
    (by rw [hm_eq]; exact htrE₀) (by rw [hm_eq]; exact htrE₁)
    (by rw [hm_eq, htrE₁₂]; exact htrE₁)
  have himV := hcalc
    (fun x ↦ ((twistedVertexAdjMatrix k3Graph hOr 3 x.1) ^ Fintype.card k3Graph.Edge).trace)
    (by rw [hm_eq]; exact htrV₀) (by rw [hm_eq]; exact htrV₁)
    (by rw [hm_eq, htrV₁₂]; exact htrV₁)
  exact ⟨himE, fun heq ↦ himE (by rw [heq, Complex.natCast_im]),
    himV, fun heq ↦ himV (by rw [heq, Complex.natCast_im])⟩

end Papers.arxiv_2502_02915
