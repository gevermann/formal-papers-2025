module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idweep J. Gogoi, J. Buragohain, A. Bharali,
   E. Devi, "On Randić energy of a vertex", arXiv:2509.22539, https://arxiv.org/abs/2509.22539v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.SachsExpansion
public import Papers.arxiv_2509_22539.BipartiteCharpoly

import Mathlib.GroupTheory.Perm.Cycle.Factors
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Sachs Expansion for the Randić Characteristic Polynomial (Theorem 5.1)

This module formalizes Theorem 5.1 of Idweep J. Gogoi, J. Buragohain, A. Bharali, and E. Devi,
*"On Randić energy of a vertex"* (`arXiv:2509.22539v1`), establishing the Sachs coefficient
expansion for `randicCharpoly` using the canonical `SimpleGraph.ElemSubgraph` /
`SimpleGraph.elemSubgraphs` API from
`PaperLib.Combinatorics.SimpleGraph.SpanningExpansions.SachsExpansion` with the corrected sign
exponent $(-1)^{k - c(G')}$, together with the counterexample `k3_counterexample_thm51` on $K_3$
at $n = 3, k = 2$ showing that the source's $(-1)^{n - c(G')}$ fails.

## Main declarations

- `elemSubgraphVerts`, `elemSubgraphVerts_def`
- `elemSubgraphComponents`, `elemSubgraphComponents_def`
- `sachs_coeff_randicCharpoly`, `k3_counterexample_thm51`

## Source correspondence

Corresponds to `Randic_energy_of_a_vertex.tex`
(`arXiv:2509.22539v1`), Section 5, Theorem 5.1 (lines 574–585).

## Formalization Notes

See `README.md#formalization-notes` regarding Theorem 5.1: the sign exponent in the Sachs
coefficient formula is $(-1)^{k - c(G')}$ rather than $(-1)^{n - c(G')}$, as witnessed on $K_3$
at $n = 3, k = 2$ (`k3_counterexample_thm51`).
-/

public section

open scoped Matrix Polynomial BigOperators Finset

namespace Papers.arxiv_2509_22539

/-! ### 1. Sachs Expansion of the Randić Characteristic Polynomial -/

section SachsExpansion

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The covered vertex finset $V(U)$ of an elementary subgraph `U : SimpleGraph.ElemSubgraph V`. -/
noncomputable def elemSubgraphVerts (U : SimpleGraph.ElemSubgraph V) : Finset V :=
  U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion SimpleGraph.ElemSubgraph.cycleSupport

/-- Definitional expansion of `elemSubgraphVerts`. -/
theorem elemSubgraphVerts_def (U : SimpleGraph.ElemSubgraph V) :
    elemSubgraphVerts U =
      U.edges.biUnion Sym2.toFinset ∪ U.cycles.biUnion SimpleGraph.ElemSubgraph.cycleSupport := by
  rfl

/-- The number of connected components $c(U) = |U.\mathrm{edges}| + |U.\mathrm{cycles}|$ of an
elementary subgraph `U : SimpleGraph.ElemSubgraph V`. -/
def elemSubgraphComponents {W : Type*} (U : SimpleGraph.ElemSubgraph W) : ℕ :=
  #U.edges + #U.cycles

/-- Definitional expansion of `elemSubgraphComponents`. -/
theorem elemSubgraphComponents_def {W : Type*} (U : SimpleGraph.ElemSubgraph W) :
    elemSubgraphComponents U = #U.edges + #U.cycles := by rfl

private noncomputable def validPerms (G : SimpleGraph V) (k : ℕ) : Finset (Equiv.Perm V) :=
  @Finset.filter _ (fun σ : Equiv.Perm V ↦ #σ.support = k ∧ ∀ u ∈ σ.support, G.Adj u (σ u))
    (Classical.decPred _) Finset.univ

private lemma mem_validPerms_iff {G : SimpleGraph V} {k : ℕ} {σ : Equiv.Perm V} :
    σ ∈ validPerms G k ↔ #σ.support = k ∧ ∀ u ∈ σ.support, G.Adj u (σ u) := by
  simp [validPerms]

private def swapOfEdge (e : Sym2 V) : Equiv.Perm V := e.lift ⟨Equiv.swap, Equiv.swap_comm⟩

omit [Fintype V] in
private lemma sym2_eq_of_toFinset_eq {e₁ e₂ : Sym2 V} (h : e₁.toFinset = e₂.toFinset) :
    e₁ = e₂ := Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, h]

omit [Fintype V] [DecidableEq V] in
private lemma not_disjoint_self_of_pos {s : Finset V} (h : 0 < #s) : ¬ Disjoint s s := fun hd ↦
  let ⟨_, hu⟩ := Finset.card_pos.mp h; Finset.disjoint_left.mp hd hu hu

omit [Fintype V] in
private lemma isCycle_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) : (swapOfEdge e).IsCycle :=
  Sym2.ind (fun _ _ h ↦ Equiv.Perm.isCycle_swap (Sym2.mk_isDiag_iff.not.mp h)) e he

private lemma support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    (swapOfEdge e).support = e.toFinset :=
  Sym2.ind (fun _ _ h ↦
    (Equiv.Perm.support_swap (Sym2.mk_isDiag_iff.not.mp h)).trans Sym2.toFinset_mk_eq.symm) e he

private lemma card_support_swapOfEdge {e : Sym2 V} (he : ¬ e.IsDiag) :
    #(swapOfEdge e).support = 2 := by
  rw [support_swapOfEdge he, Sym2.card_toFinset_of_not_isDiag e he]

private lemma adj_swapOfEdge {G : SimpleGraph V} {e : Sym2 V} (he : e ∈ G.edgeSet)
    {u : V} (hu : u ∈ (swapOfEdge e).support) : G.Adj u (swapOfEdge e u) :=
  Sym2.ind (fun _ _ (hab : G.Adj _ _) hu ↦ by
    rw [swapOfEdge, Sym2.lift_mk, Equiv.Perm.support_swap (G.ne_of_adj hab)] at hu
    rcases Finset.mem_insert.mp hu with rfl | h
    · simpa [swapOfEdge] using hab
    · rw [Finset.mem_singleton.mp h]; simpa [swapOfEdge] using hab.symm) e he hu

private lemma isCycle_eq_swap_of_card_two {c : Equiv.Perm V} (hc : c.IsCycle)
    (h2 : #c.support = 2) {u : V} (hu : u ∈ c.support) : c = Equiv.swap u (c u) :=
  hc.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_support.mp hu) (by
    have hsq : c ^ 2 = 1 := by rw [← h2, ← hc.orderOf, pow_orderOf_eq_one]
    simpa [sq] using DFunLike.congr_fun hsq u)

private lemma mem_toElemSubgraph_edges_iff {σ : Equiv.Perm V} {e : Sym2 V} :
    e ∈ (SimpleGraph.toElemSubgraph σ).edges ↔
      ¬ e.IsDiag ∧ swapOfEdge e ∈ σ.cycleFactorsFinset := by
  simp only [SimpleGraph.toElemSubgraph_def, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_image]
  refine ⟨fun ⟨c, ⟨hm, h2⟩, u, hu, hEq⟩ ↦ ?_,
    fun ⟨hnd, hm⟩ ↦ Sym2.ind (fun u v hnd hm ↦ by
      rw [Sym2.mk_isDiag_iff] at hnd
      exact ⟨Equiv.swap u v, ⟨hm, by rw [Equiv.Perm.support_swap hnd, Finset.card_pair hnd]⟩,
        u, by simp [hnd], by simp⟩) e hnd hm⟩
  subst hEq
  refine ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, ?_⟩
  change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
  rwa [← isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 h2 hu]

private lemma mem_toElemSubgraph_cycles_iff {σ : Equiv.Perm V} {C : Sym2 (Equiv.Perm V)} :
    C ∈ (SimpleGraph.toElemSubgraph σ).cycles ↔
      ∃ c ∈ σ.cycleFactorsFinset, 3 ≤ #c.support ∧ C = s(c, c⁻¹) := by
  simp only [SimpleGraph.toElemSubgraph_def, Finset.mem_image, Finset.mem_filter]
  exact ⟨fun ⟨c, ⟨hm, h3⟩, hEq⟩ ↦ ⟨c, hm, h3, hEq.symm⟩,
    fun ⟨c, hm, h3, hEq⟩ ↦ ⟨c, ⟨hm, h3⟩, hEq.symm⟩⟩

private lemma elemSubgraphVerts_toElemSubgraph (σ : Equiv.Perm V) :
    elemSubgraphVerts (SimpleGraph.toElemSubgraph σ) = σ.support := by
  ext u
  rw [elemSubgraphVerts_def, Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]
  simp only [Finset.mem_union, Finset.mem_biUnion]
  refine ⟨fun h ↦ h.elim
    (fun ⟨e, he, hu⟩ ↦ let ⟨hnd, hme⟩ := mem_toElemSubgraph_edges_iff.mp he
      ⟨swapOfEdge e, hme, by rw [support_swapOfEdge hnd]; exact hu⟩)
    (fun ⟨C, hC, hu⟩ ↦ let ⟨c, hmc, _, hEq⟩ := mem_toElemSubgraph_cycles_iff.mp hC
      ⟨c, hmc, by simpa [hEq] using hu⟩),
    fun ⟨c, hmc, hu⟩ ↦ ?_⟩
  have h2le := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1.two_le_card_support
  by_cases h2 : #c.support = 2
  · refine Or.inl ⟨s(u, c u), mem_toElemSubgraph_edges_iff.mpr
      ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm, ?_⟩, by simp⟩
    change Equiv.swap u (c u) ∈ σ.cycleFactorsFinset
    rwa [← isCycle_eq_swap_of_card_two
      (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hmc).1 h2 hu]
  · exact Or.inr ⟨s(c, c⁻¹), mem_toElemSubgraph_cycles_iff.mpr ⟨c, hmc, by omega, rfl⟩,
      by simpa using hu⟩

private lemma sum_minors_randicMatrix_eq_sum_validPerms (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    ∑ s ∈ Finset.univ.powersetCard k,
        ((randicMatrix G).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
      ∑ σ ∈ validPerms G k,
        (Equiv.Perm.sign σ : ℝ) * ∏ x ∈ σ.support, randicMatrix G x (σ x) := by
  classical
  have hsingle : ∀ s ∈ Finset.univ.powersetCard k,
      ((randicMatrix G).submatrix (Subtype.val : s → V) (Subtype.val : s → V)).det =
        ∑ σ ∈ (validPerms G k).filter (fun σ ↦ σ.support = s),
          (Equiv.Perm.sign σ : ℝ) * ∏ x ∈ σ.support, randicMatrix G x (σ x) := by
    intro s hs
    have hscard : #s = k := (Finset.mem_powersetCard.mp hs).2
    rw [← Matrix.det_transpose, Matrix.det_apply]
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    let T : Finset (Equiv.Perm s) := Finset.univ.filter fun τ ↦ ∀ x : s, G.Adj x.1 (τ x).1
    have hsupp_of : ∀ τ ∈ T, τ.ofSubtype.support = s := fun τ hτ ↦ Finset.ext fun u ↦ by
      rw [Equiv.Perm.mem_support]
      by_cases hu : u ∈ s
      · rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
        simp [hu, (G.ne_of_adj ((Finset.mem_filter.mp hτ).2 ⟨u, hu⟩)).symm]
      · simp [Equiv.Perm.ofSubtype_apply_of_not_mem τ hu, hu]
    rw [← Finset.sum_subset (Finset.subset_univ T) fun τ _ hnot ↦ by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, not_forall] at hnot
        obtain ⟨x, hx⟩ := hnot
        rw [Finset.prod_eq_zero (Finset.mem_univ x) (by simp [randicMatrix_apply, hx]), smul_zero],
      Finset.sum_congr rfl fun τ _ ↦ by rw [Units.smul_def, zsmul_eq_mul]]
    refine Finset.sum_nbij (fun τ : Equiv.Perm s ↦ τ.ofSubtype)
      (fun τ hτ ↦ Finset.mem_filter.mpr ⟨mem_validPerms_iff.mpr ⟨by rw [hsupp_of τ hτ, hscard],
        fun u hu ↦ by
          rw [hsupp_of τ hτ] at hu
          rw [Equiv.Perm.ofSubtype_apply_of_mem τ hu]
          exact (Finset.mem_filter.mp hτ).2 ⟨u, hu⟩⟩, hsupp_of τ hτ⟩)
      (fun τ₁ _ τ₂ _ hEq ↦ Equiv.ext fun x ↦ Subtype.ext <| by
        simpa only [Equiv.Perm.ofSubtype_apply_of_mem _ x.2] using DFunLike.congr_fun hEq x.1)
      (fun σ hσ ↦ by
        obtain ⟨hval, hsuppσ⟩ := Finset.mem_filter.mp hσ
        refine ⟨σ.subtypePerm fun x ↦ by rw [← hsuppσ, Equiv.Perm.apply_mem_support],
          Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun x ↦ (mem_validPerms_iff.mp hval).2 x.1 (hsuppσ ▸ x.2)⟩), Equiv.ext fun x ↦ ?_⟩
        by_cases hx : x ∈ s
        · simp [Equiv.Perm.ofSubtype_apply_of_mem _ hx]
        · rw [Equiv.Perm.ofSubtype_apply_of_not_mem _ hx]
          exact (Equiv.Perm.notMem_support.mp (hsuppσ ▸ hx)).symm)
      (fun τ hτ ↦ by
        rw [Equiv.Perm.sign_ofSubtype, hsupp_of τ hτ]
        congr 1
        rw [Finset.prod_subtype s (fun _ ↦ Iff.rfl) fun u ↦ randicMatrix G u (τ.ofSubtype u)]
        exact Fintype.prod_congr _ _ fun x ↦ by rw [Equiv.Perm.ofSubtype_apply_of_mem τ x.2])
  rw [Finset.sum_congr rfl hsingle]
  exact Finset.sum_fiberwise_of_maps_to
    (fun σ hσ ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (mem_validPerms_iff.mp hσ).1⟩) _

private lemma prod_randicMatrix_perm {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {σ : Equiv.Perm V} (hσ : σ ∈ validPerms G k) :
    ∏ x ∈ σ.support, randicMatrix G x (σ x) =
      ∏ v ∈ elemSubgraphVerts (SimpleGraph.toElemSubgraph σ), (1 / (G.degree v : ℝ)) := by
  have hadj := (mem_validPerms_iff.mp hσ).2
  let f : V → ℝ := fun x ↦ 1 / Real.sqrt (G.degree x : ℝ)
  have hprod_split :
      (∏ x ∈ σ.support, randicMatrix G x (σ x)) =
        (∏ x ∈ σ.support, f x) * (∏ x ∈ σ.support, f (σ x)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x hx ↦ ?_
    have hxy : G.Adj x (σ x) := hadj x hx
    rw [randicMatrix_apply_of_adj G hxy, Real.sqrt_mul (Nat.cast_nonneg _), one_div_mul_one_div]
  have hprod_bij : (∏ x ∈ σ.support, f (σ x)) = ∏ x ∈ σ.support, f x :=
    Finset.prod_bij (fun x _ ↦ σ x)
      (fun x hx ↦ Equiv.Perm.apply_mem_support.mpr hx)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun y hy ↦ ⟨σ⁻¹ y,
        Equiv.Perm.mem_support.mpr fun h0 ↦
          Equiv.Perm.mem_support.mp hy (by simpa using congrArg σ h0),
        σ.apply_symm_apply y⟩)
      (fun _ _ ↦ rfl)
  rw [hprod_split, hprod_bij, ← Finset.prod_mul_distrib, elemSubgraphVerts_toElemSubgraph]
  refine Finset.prod_congr rfl fun x hx ↦ ?_
  have hdx : (0 : ℝ) < G.degree x := Nat.cast_pos.mpr (degree_pos_of_adj G (hadj x hx))
  dsimp [f]
  rw [one_div_mul_one_div, Real.mul_self_sqrt hdx.le]

private lemma card_cycleFactors_eq_components (σ : Equiv.Perm V) :
    #σ.cycleFactorsFinset = elemSubgraphComponents (SimpleGraph.toElemSubgraph σ) := by
  rw [elemSubgraphComponents_def]
  let F₂ := σ.cycleFactorsFinset.filter (fun c ↦ #c.support = 2)
  let F₃ := σ.cycleFactorsFinset.filter (fun c ↦ 3 ≤ #c.support)
  have hpart : σ.cycleFactorsFinset = F₂ ∪ F₃ := Finset.ext fun c ↦ by
    simp only [F₂, F₃, Finset.mem_union, Finset.mem_filter]
    refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
    by_cases h2 : #c.support = 2 <;> [exact Or.inl ⟨hc, h2⟩; exact Or.inr ⟨hc, by omega⟩]
  have hdisj : Disjoint F₂ F₃ := Finset.disjoint_left.mpr fun c h₂ h₃ ↦ by
    have := (Finset.mem_filter.mp h₂).2; have := (Finset.mem_filter.mp h₃).2; omega
  have hcard₂ : #F₂ = #(SimpleGraph.toElemSubgraph σ).edges := by
    symm
    refine Finset.card_nbij swapOfEdge
      (fun e he ↦ let ⟨hnd, hm⟩ := mem_toElemSubgraph_edges_iff.mp he
        Finset.mem_filter.mpr ⟨hm, card_support_swapOfEdge hnd⟩)
      (fun e₁ he₁ e₂ he₂ hEq ↦ sym2_eq_of_toFinset_eq <|
        (support_swapOfEdge (mem_toElemSubgraph_edges_iff.mp he₁).1).symm.trans
          (hEq ▸ support_swapOfEdge (mem_toElemSubgraph_edges_iff.mp he₂).1))
      (fun c hc ↦ by
        obtain ⟨hm, hc2⟩ := Finset.mem_filter.mp hc
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.support)
        have hswap : swapOfEdge s(u, c u) = c :=
          (isCycle_eq_swap_of_card_two (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hm).1 hc2 hu).symm
        exact ⟨s(u, c u), Finset.mem_coe.mpr (mem_toElemSubgraph_edges_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm,
            hswap.symm ▸ hm⟩), hswap⟩)
  have hcard₃ : #F₃ = #(SimpleGraph.toElemSubgraph σ).cycles :=
    Finset.card_nbij (fun c ↦ s(c, c⁻¹))
      (fun c hc ↦ mem_toElemSubgraph_cycles_iff.mpr
        ⟨c, (Finset.mem_filter.mp hc).1, (Finset.mem_filter.mp hc).2, rfl⟩)
      (fun c₁ hc₁ c₂ hc₂ hEq ↦ by
        by_contra hne
        have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
          (Finset.mem_filter.mp hc₁).1 (Finset.mem_filter.mp hc₂).1 hne).disjoint_support
        have hsup : c₁.support = c₂.support := by
          simpa using congrArg SimpleGraph.ElemSubgraph.cycleSupport hEq
        exact not_disjoint_self_of_pos (by linarith [(Finset.mem_filter.mp hc₂).2]) (hsup ▸ hd))
      (fun C hC ↦ let ⟨c, hm, h3, hEq⟩ := mem_toElemSubgraph_cycles_iff.mp hC
        ⟨c, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hm, h3⟩), hEq.symm⟩)
  rw [hpart, Finset.card_union_of_disjoint hdisj, hcard₂, hcard₃]

private lemma sign_perm_eq_neg_one_pow_sub_components {k : ℕ} {σ : Equiv.Perm V}
    (hk : #σ.support = k) :
    (Equiv.Perm.sign σ : ℝ) =
      (-1 : ℝ) ^ (k - elemSubgraphComponents (SimpleGraph.toElemSubgraph σ)) := by
  have hsupp_sum : ∑ c ∈ σ.cycleFactorsFinset, #c.support = k := by
    rw [← hk]
    symm
    rw [show σ.support = σ.cycleFactorsFinset.biUnion Equiv.Perm.support from Finset.ext fun _ ↦
      by rw [Finset.mem_biUnion, Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset]]
    exact Finset.card_biUnion fun _ h₁ _ h₂ hne ↦
      (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ h₁ h₂ hne).disjoint_support
  have hle : elemSubgraphComponents (SimpleGraph.toElemSubgraph σ) ≤ k := by
    rw [← card_cycleFactors_eq_components σ, ← hsupp_sum, Finset.card_eq_sum_ones]
    exact Finset.sum_le_sum fun c hc ↦ by
      have h2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support
      omega
  have hsign : (Equiv.Perm.sign σ : ℝ) = ∏ c ∈ σ.cycleFactorsFinset, (Equiv.Perm.sign c : ℝ) := by
    have h1 := congrArg ((Units.coeHom ℤ).comp Equiv.Perm.sign)
      (Equiv.Perm.cycleFactorsFinset_noncommProd σ)
    rw [Finset.map_noncommProd, Finset.noncommProd_eq_prod] at h1
    exact_mod_cast (by simpa using h1.symm : (Equiv.Perm.sign σ : ℤ) =
      ∏ c ∈ σ.cycleFactorsFinset, (Equiv.Perm.sign c : ℤ))
  have hmul :
      (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ elemSubgraphComponents (SimpleGraph.toElemSubgraph σ) =
        (-1 : ℝ) ^ k := by
    rw [hsign, ← card_cycleFactors_eq_components σ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    calc
      ∏ x ∈ σ.cycleFactorsFinset, (Equiv.Perm.sign x : ℝ) * (-1 : ℝ)
          = ∏ c ∈ σ.cycleFactorsFinset, (-1 : ℝ) ^ #c.support := by
            refine Finset.prod_congr rfl fun c hc ↦ ?_
            have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
            rw [hcyc.sign]
            push_cast
            ring
      _ = (-1 : ℝ) ^ ∑ c ∈ σ.cycleFactorsFinset, #c.support := by rw [Finset.prod_pow_eq_pow_sum]
      _ = (-1 : ℝ) ^ k := by rw [hsupp_sum]
  calc
    (Equiv.Perm.sign σ : ℝ)
        = (Equiv.Perm.sign σ : ℝ) *
            ((-1 : ℝ) ^ elemSubgraphComponents (SimpleGraph.toElemSubgraph σ) *
              (-1 : ℝ) ^ elemSubgraphComponents (SimpleGraph.toElemSubgraph σ)) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
    _ = ((Equiv.Perm.sign σ : ℝ) *
            (-1 : ℝ) ^ elemSubgraphComponents (SimpleGraph.toElemSubgraph σ)) *
          (-1 : ℝ) ^ elemSubgraphComponents (SimpleGraph.toElemSubgraph σ) := by ring
    _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ elemSubgraphComponents (SimpleGraph.toElemSubgraph σ) := by
          rw [hmul]
    _ = (-1 : ℝ) ^ (k - elemSubgraphComponents (SimpleGraph.toElemSubgraph σ)) *
          ((-1 : ℝ) ^ elemSubgraphComponents (SimpleGraph.toElemSubgraph σ) *
            (-1 : ℝ) ^ elemSubgraphComponents (SimpleGraph.toElemSubgraph σ)) := by
          rw [← mul_assoc]
          congr 1
          rw [← pow_add, Nat.sub_add_cancel hle]
    _ = (-1 : ℝ) ^ (k - elemSubgraphComponents (SimpleGraph.toElemSubgraph σ)) := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num

private lemma exists_validPerm_of_subset {G : SimpleGraph V} {k : ℕ}
    {U : SimpleGraph.ElemSubgraph V}
    (hU : G.IsElemSubgraph k U) (orient : Sym2 (Equiv.Perm V) → Equiv.Perm V)
    (horient : ∀ C ∈ U.cycles, G.IsDicycle (orient C) ∧ C = s(orient C, (orient C)⁻¹)) :
    ∃ σ ∈ validPerms G k,
      σ.cycleFactorsFinset = U.edges.image swapOfEdge ∪ U.cycles.image orient ∧
        SimpleGraph.toElemSubgraph σ = U := by
  classical
  obtain ⟨hU_edges, hU_cycles, hU_edisj, hU_cdisj, hU_ecdisj, hU_card⟩ :=
    SimpleGraph.isElemSubgraph_iff.mp hU
  let s : Finset (Equiv.Perm V) := U.edges.image swapOfEdge ∪ U.cycles.image orient
  have hnd : ∀ e ∈ U.edges, ¬ e.IsDiag := fun e he ↦ G.not_isDiag_of_mem_edgeSet (hU_edges e he)
  have hsw : ∀ e ∈ U.edges, (swapOfEdge e).support = e.toFinset :=
    fun e he ↦ support_swapOfEdge (hnd e he)
  have hcs : ∀ C ∈ U.cycles, (orient C).support = SimpleGraph.ElemSubgraph.cycleSupport C :=
    fun C hC ↦ by conv_rhs => rw [(horient C hC).2, SimpleGraph.ElemSubgraph.cycleSupport_pair_inv]
  have hcyc : ∀ c ∈ s, c.IsCycle := fun c hc ↦ by
    rcases Finset.mem_union.mp hc with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h; exact isCycle_swapOfEdge (hnd e he)
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h; exact (horient C hC).1.isCycle
  have hdisj : (s : Set (Equiv.Perm V)).Pairwise Equiv.Perm.Disjoint := fun c₁ hc₁ c₂ hc₂ hne ↦ by
    rw [Equiv.Perm.disjoint_iff_disjoint_support]
    simp only [Finset.mem_coe, s, Finset.mem_union, Finset.mem_image] at hc₁ hc₂
    rcases hc₁ with ⟨e₁, he₁, rfl⟩ | ⟨C₁, hC₁, rfl⟩ <;>
      rcases hc₂ with ⟨e₂, he₂, rfl⟩ | ⟨C₂, hC₂, rfl⟩
    · rw [hsw e₁ he₁, hsw e₂ he₂]; exact hU_edisj he₁ he₂ fun h ↦ hne (by rw [h])
    · rw [hsw e₁ he₁, hcs C₂ hC₂]; exact hU_ecdisj he₁ hC₂
    · rw [hcs C₁ hC₁, hsw e₂ he₂]; exact (hU_ecdisj he₂ hC₁).symm
    · rw [hcs C₁ hC₁, hcs C₂ hC₂]; exact hU_cdisj hC₁ hC₂ fun h ↦ hne (by rw [h])
  let σ : Equiv.Perm V := s.noncommProd id (hdisj.mono' fun _ _ h ↦ h.commute)
  have hcf : σ.cycleFactorsFinset = s :=
    Equiv.Perm.cycleFactorsFinset_eq_finset.mpr ⟨hcyc, hdisj, rfl⟩
  have hsupp : σ.support = elemSubgraphVerts U := by
    ext u; rw [Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset, hcf,
      elemSubgraphVerts_def]
    simp only [s, Finset.mem_union, Finset.mem_image, Finset.mem_biUnion]
    exact ⟨fun ⟨_, h, hu⟩ ↦ h.elim (fun ⟨e, he, hEq⟩ ↦ Or.inl ⟨e, he, hsw e he ▸ hEq ▸ hu⟩)
        (fun ⟨C, hC, hEq⟩ ↦ Or.inr ⟨C, hC, hcs C hC ▸ hEq ▸ hu⟩),
      fun h ↦ h.elim (fun ⟨e, he, hu⟩ ↦ ⟨swapOfEdge e, Or.inl ⟨e, he, rfl⟩, (hsw e he).symm ▸ hu⟩)
        (fun ⟨C, hC, hu⟩ ↦ ⟨orient C, Or.inr ⟨C, hC, rfl⟩, (hcs C hC).symm ▸ hu⟩)⟩
  refine ⟨σ, mem_validPerms_iff.mpr ⟨by rw [hsupp, elemSubgraphVerts_def, hU_card], fun u hu ↦ ?_⟩,
    hcf, ?_⟩
  · obtain ⟨c, hc, huc⟩ := Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hu
    rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).2 u huc]; rw [hcf] at hc
    rcases Finset.mem_union.mp hc with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h; exact adj_swapOfEdge (hU_edges e he) huc
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp h; exact (horient C hC).1.adj_apply huc
  · ext e
    · rw [mem_toElemSubgraph_edges_iff, hcf]; simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun he ↦ ⟨hnd e he, Or.inl ⟨e, he, rfl⟩⟩⟩
      rintro ⟨he_nd, h⟩; rcases h with ⟨e', he', hEq⟩ | ⟨C, hC, hEq⟩
      · have he_eq : e = e' :=
          sym2_eq_of_toFinset_eq ((support_swapOfEdge he_nd).symm.trans (hEq ▸ hsw e' he'))
        exact he_eq ▸ he'
      · have h2 := card_support_swapOfEdge he_nd; rw [← hEq] at h2
        linarith [(horient C hC).1.three_le_card_support]
    · rw [mem_toElemSubgraph_cycles_iff, hcf]; simp only [s, Finset.mem_union, Finset.mem_image]
      refine ⟨?_, fun hC ↦ ⟨orient e, Or.inr ⟨e, hC, rfl⟩,
        (horient e hC).1.three_le_card_support, (horient e hC).2⟩⟩
      rintro ⟨c, h, h3, rfl⟩; rcases h with ⟨e', he', hEq'⟩ | ⟨C', hC', rfl⟩
      · have := card_support_swapOfEdge (hnd e' he'); rw [hEq'] at this; omega
      · exact (horient C' hC').2 ▸ hC'

private lemma card_fiber_toElemSubgraph {G : SimpleGraph V} {k : ℕ}
    {U : SimpleGraph.ElemSubgraph V} (hU : G.IsElemSubgraph k U) :
    #((validPerms G k).filter (fun σ ↦ SimpleGraph.toElemSubgraph σ = U)) = 2 ^ #U.cycles := by
  classical
  obtain ⟨hU_edges, hU_cycles, _, hU_cdisj, _, _⟩ := SimpleGraph.isElemSubgraph_iff.mp hU
  let base (C : Sym2 (Equiv.Perm V)) : Equiv.Perm V :=
    if hC : C ∈ U.cycles then (hU_cycles C hC).choose else 1
  have hbase : ∀ C ∈ U.cycles, G.IsDicycle (base C) ∧ C = s(base C, (base C)⁻¹) :=
    fun C hC ↦ by simp only [base, hC, ↓reduceDIte]; exact (hU_cycles C hC).choose_spec
  let orientA (A : Finset (Sym2 (Equiv.Perm V))) (C : Sym2 (Equiv.Perm V)) : Equiv.Perm V :=
    if C ∈ A then (base C)⁻¹ else base C
  have horientA : ∀ A, ∀ C ∈ U.cycles,
      G.IsDicycle (orientA A C) ∧ C = s(orientA A C, (orientA A C)⁻¹) := fun A C hC ↦ by
    by_cases hCA : C ∈ A
    · simp only [orientA, hCA, ↓reduceIte]
      exact ⟨(hbase C hC).1.inv, by rw [inv_inv, Sym2.eq_swap]; exact (hbase C hC).2⟩
    · simp only [orientA, hCA, ↓reduceIte]; exact hbase C hC
  let build (A : Finset (Sym2 (Equiv.Perm V))) : Equiv.Perm V :=
    (exists_validPerm_of_subset hU (orientA A) (horientA A)).choose
  have hbuild : ∀ A, build A ∈ validPerms G k ∧
      (build A).cycleFactorsFinset = U.edges.image swapOfEdge ∪ U.cycles.image (orientA A) ∧
      SimpleGraph.toElemSubgraph (build A) = U :=
    fun A ↦ (exists_validPerm_of_subset hU (orientA A) (horientA A)).choose_spec
  rw [← Finset.card_powerset U.cycles]; symm
  refine Finset.card_nbij build (fun A _ ↦ Finset.mem_filter.mpr ⟨(hbuild A).1, (hbuild A).2.2⟩)
    (fun A₁ hA₁ A₂ hA₂ hEq ↦ ?_) (fun σ hσ ↦ ?_)
  · have hmem_iff : ∀ A, ∀ C ∈ U.cycles, (base C)⁻¹ ∈ (build A).cycleFactorsFinset ↔ C ∈ A :=
      fun A C hC ↦ by
        rw [(hbuild A).2.1]; simp only [Finset.mem_union, Finset.mem_image]
        refine ⟨fun h ↦ h.elim (fun ⟨e, he, hE⟩ ↦ by
            have := card_support_swapOfEdge (G.not_isDiag_of_mem_edgeSet (hU_edges e he))
            rw [hE, Equiv.Perm.support_inv] at this
            linarith [(hbase C hC).1.three_le_card_support])
          (fun ⟨C', hC', hE⟩ ↦ by
            have hCeq : C' = C := by
              by_contra hne
              have h1 : SimpleGraph.ElemSubgraph.cycleSupport C' = (orientA A C').support := by
                conv_lhs => rw [(horientA A C' hC').2,
                  SimpleGraph.ElemSubgraph.cycleSupport_pair_inv]
              have h2 : SimpleGraph.ElemSubgraph.cycleSupport C = (base C)⁻¹.support := by
                conv_lhs => rw [(hbase C hC).2, SimpleGraph.ElemSubgraph.cycleSupport_pair_inv]
                rw [Equiv.Perm.support_inv]
              have hd := hU_cdisj hC' hC hne; rw [h1, h2, hE] at hd
              exact not_disjoint_self_of_pos
                (by rw [Equiv.Perm.support_inv]; linarith [(hbase C hC).1.three_le_card_support]) hd
            rcases hCeq with rfl; by_contra hnot; simp only [orientA, hnot, ↓reduceIte] at hE
            exact (hbase C' hC').1.inv_ne_self hE.symm),
          fun hCA ↦ Or.inr ⟨C, hC, by simp [orientA, hCA]⟩⟩
    ext C; by_cases hC : C ∈ U.cycles
    · rw [← hmem_iff A₁ C hC, ← hmem_iff A₂ C hC, hEq]
    · exact iff_of_false (fun h ↦ hC (Finset.mem_powerset.mp hA₁ h))
        (fun h ↦ hC (Finset.mem_powerset.mp hA₂ h))
  · obtain ⟨_, hto⟩ := Finset.mem_filter.mp hσ
    let A := U.cycles.filter (fun C ↦ (base C)⁻¹ ∈ σ.cycleFactorsFinset)
    refine ⟨A, Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    have hcf_eq : (build A).cycleFactorsFinset = σ.cycleFactorsFinset := by
      rw [(hbuild A).2.1]; ext c; simp only [Finset.mem_union, Finset.mem_image]
      refine ⟨fun h ↦ h.elim
        (fun ⟨e, he, hEq⟩ ↦ hEq ▸ (mem_toElemSubgraph_edges_iff.mp (hto ▸ he)).2)
        (fun ⟨C, hC, hEq⟩ ↦ by
          subst hEq
          by_cases hCA : C ∈ A
          · simp only [orientA, hCA, ↓reduceIte]; exact (Finset.mem_filter.mp hCA).2
          · simp only [orientA, hCA, ↓reduceIte]
            obtain ⟨c', hc', _, hCeq⟩ := mem_toElemSubgraph_cycles_iff.mp (hto.symm ▸ hC)
            rw [(hbase C hC).2] at hCeq; rcases Sym2.eq_iff.mp hCeq with ⟨h1, _⟩ | ⟨h1, _⟩
            · rwa [h1]
            · exact (hCA (Finset.mem_filter.mpr ⟨hC, h1 ▸ hc'⟩)).elim), fun hc ↦ ?_⟩
      have hcyc := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1
      have h2le := hcyc.two_le_card_support
      by_cases h2 : #c.support = 2
      · obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #c.support)
        have hswap : swapOfEdge s(u, c u) = c := (isCycle_eq_swap_of_card_two hcyc h2 hu).symm
        exact Or.inl ⟨s(u, c u), hto ▸ mem_toElemSubgraph_edges_iff.mpr
          ⟨by simpa [Sym2.mk_isDiag_iff] using (Equiv.Perm.mem_support.mp hu).symm,
            hswap.symm ▸ hc⟩, hswap⟩
      · have hC : s(c, c⁻¹) ∈ U.cycles :=
          hto ▸ mem_toElemSubgraph_cycles_iff.mpr ⟨c, hc, by omega, rfl⟩
        refine Or.inr ⟨s(c, c⁻¹), hC, ?_⟩
        have hb := hbase _ hC
        rcases Sym2.eq_iff.mp hb.2 with ⟨h1, _⟩ | ⟨h1, _⟩
        · have hnot : s(c, c⁻¹) ∉ A := fun hm' ↦ by
            have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
              (Finset.mem_filter.mp hm').2 hc
              (fun hEq ↦ hb.1.inv_ne_self (hEq.trans h1))).disjoint_support
            rw [Equiv.Perm.support_inv, ← h1] at hd
            exact not_disjoint_self_of_pos (by omega) hd
          simp only [orientA, hnot, ↓reduceIte]; exact h1.symm
        · have hmemA : s(c, c⁻¹) ∈ A := Finset.mem_filter.mpr ⟨hC, h1 ▸ hc⟩
          simp only [orientA, hmemA, ↓reduceIte]; exact h1.symm
    rw [← Equiv.Perm.cycleFactorsFinset_noncommProd (build A),
      ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]; congr 1

/-- **Sachs expansion for the Randić characteristic polynomial**:
If $\psi_R(G; x) = \det(xI - R(G)) = x^n + a_1 x^{n-1} + \dots + a_n$, then for every
$k \le |V|$,
$$(-1)^k a_k = \sum_{G' \in G.\mathrm{elemSubgraphs}\, k}
  (-1)^{k - c(G')} 2^{s(G')} \prod_{v \in V(G')} \frac{1}{d_v}.$$
The sign exponent is $k - c(G')$ (rather than $n - c(G')$). -/
theorem sachs_coeff_randicCharpoly (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : k ≤ Fintype.card V) :
    (-1 : ℝ) ^ k * (randicCharpoly G).coeff (Fintype.card V - k) =
      ∑ U ∈ G.elemSubgraphs k,
        (-1 : ℝ) ^ (k - elemSubgraphComponents U) * (2 : ℝ) ^ #U.cycles *
          ∏ v ∈ elemSubgraphVerts U, (1 / (G.degree v : ℝ)) := by
  classical
  rw [randicCharpoly_def, Matrix.charpoly_coeff_eq_sum_minors (randicMatrix G) k hk,
    ← mul_assoc, ← pow_add, ← two_mul, pow_mul, show (-1 : ℝ) ^ 2 = 1 by norm_num, one_pow,
    one_mul, sum_minors_randicMatrix_eq_sum_validPerms]
  have helem_eq : G.elemSubgraphs k = (validPerms G k).image SimpleGraph.toElemSubgraph := by
    rw [SimpleGraph.elemSubgraphs_def]; rfl
  have hwt : ∀ σ ∈ validPerms G k,
      (Equiv.Perm.sign σ : ℝ) * ∏ x ∈ σ.support, randicMatrix G x (σ x) =
        (-1 : ℝ) ^ (k - elemSubgraphComponents (SimpleGraph.toElemSubgraph σ)) *
          ∏ v ∈ elemSubgraphVerts (SimpleGraph.toElemSubgraph σ), (1 / (G.degree v : ℝ)) := by
    intro σ hσ
    rw [sign_perm_eq_neg_one_pow_sub_components (mem_validPerms_iff.mp hσ).1,
      prod_randicMatrix_perm hσ]
  rw [Finset.sum_congr rfl hwt, helem_eq,
    ← Finset.sum_fiberwise_of_maps_to (g := SimpleGraph.toElemSubgraph)
      (t := (validPerms G k).image SimpleGraph.toElemSubgraph)
      (fun σ hσ ↦ Finset.mem_image_of_mem _ hσ)]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  have hU' : G.IsElemSubgraph k U := SimpleGraph.mem_elemSubgraphs_iff.mp (helem_eq.symm ▸ hU)
  rw [Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2],
    Finset.sum_const, nsmul_eq_mul, card_fiber_toElemSubgraph hU', Nat.cast_pow, Nat.cast_ofNat]
  ring

/-- **Counterexample to the sign exponent $n - c(G')$ in the Sachs expansion**: on $K_3$
(`⊤ : SimpleGraph (Fin 3)`, $n = 3$) at $k = 2$, the actual signed coefficient is
$(-1)^2 a_2 = -3 / 4$, whereas the formula with $(-1)^{n - c(G')}$ evaluates to $+3 / 4$. -/
theorem k3_counterexample_thm51 :
    let K₃ : SimpleGraph (Fin 3) := ⊤
    K₃.Connected ∧
      2 ≤ Fintype.card (Fin 3) ∧
      (-1 : ℝ) ^ 2 * (randicCharpoly K₃).coeff (3 - 2) = -3 / 4 ∧
      (∑ U ∈ K₃.elemSubgraphs 2,
        (-1 : ℝ) ^ (3 - elemSubgraphComponents U) * (2 : ℝ) ^ #U.cycles *
          ∏ v ∈ elemSubgraphVerts U, (1 / (K₃.degree v : ℝ))) = 3 / 4 ∧
      (-1 : ℝ) ^ 2 * (randicCharpoly K₃).coeff (3 - 2) ≠
        ∑ U ∈ K₃.elemSubgraphs 2,
          (-1 : ℝ) ^ (3 - elemSubgraphComponents U) * (2 : ℝ) ^ #U.cycles *
            ∏ v ∈ elemSubgraphVerts U, (1 / (K₃.degree v : ℝ)) := by
  classical
  dsimp only
  let K₃ : SimpleGraph (Fin 3) := ⊤
  have hdeg : ∀ v : Fin 3, K₃.degree v = 2 := fun v ↦ by
    fin_cases v <;> decide
  have ha2 : (randicCharpoly K₃).coeff (3 - 2) = -3 / 4 := by
    rw [randicCharpoly_def, show (3 - 2 : ℕ) = Fintype.card (Fin 3) - 2 from rfl,
      Matrix.charpoly_coeff_eq_sum_minors (randicMatrix K₃) 2 (by decide)]
    have hp2 :
        (Finset.univ : Finset (Fin 3)).powersetCard 2 =
          {{(0 : Fin 3), 1}, {(0 : Fin 3), 2}, {(1 : Fin 3), 2}} := by decide
    have hdet : ∀ a b : Fin 3, a ≠ b →
        ((randicMatrix K₃).submatrix (Subtype.val : ({a, b} : Finset (Fin 3)) → Fin 3)
          (Subtype.val : ({a, b} : Finset (Fin 3)) → Fin 3)).det = -1 / 4 := by
      intro a b hab
      let e : Fin 2 ≃ ({a, b} : Finset (Fin 3)) :=
        { toFun := fun i ↦ if i = 0 then ⟨a, by simp⟩ else ⟨b, by simp⟩
          invFun := fun x ↦ if x.1 = a then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> simp [hab.symm]
          right_inv := fun ⟨x, hx⟩ ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · simp
            · simp [hab.symm] }
      rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
      have h00 : randicMatrix K₃ (e 0).1 (e 0).1 = 0 := randicMatrix_apply_self K₃ _
      have h11 : randicMatrix K₃ (e 1).1 (e 1).1 = 0 := randicMatrix_apply_self K₃ _
      have hadj01 : K₃.Adj a b := hab
      have hadj10 : K₃.Adj b a := hab.symm
      have h01 : randicMatrix K₃ (e 0).1 (e 1).1 = 1 / 2 := by
        change randicMatrix K₃ a b = 1 / 2
        rw [randicMatrix_apply_of_adj K₃ hadj01, hdeg a, hdeg b]
        rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have h10 : randicMatrix K₃ (e 1).1 (e 0).1 = 1 / 2 := by
        change randicMatrix K₃ b a = 1 / 2
        rw [randicMatrix_apply_of_adj K₃ hadj10, hdeg b, hdeg a]
        rw [show ((2 : ℕ) : ℝ) * ((2 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      simp only [Matrix.submatrix_apply, Fin.isValue, h00, h11, h01, h10]
      norm_num
    rw [hp2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      hdet 0 1 (by decide), hdet 0 2 (by decide), hdet 1 2 (by decide)]
    norm_num
  have hterm : ∀ U ∈ K₃.elemSubgraphs 2,
      (-1 : ℝ) ^ (3 - elemSubgraphComponents U) * (2 : ℝ) ^ #U.cycles *
        ∏ v ∈ elemSubgraphVerts U, (1 / (K₃.degree v : ℝ)) = 1 / 4 := by
    intro U hU
    obtain ⟨hU_edges, hU_cycles, hU_edisj, _, _, hU_card⟩ :=
      SimpleGraph.isElemSubgraph_iff.mp (SimpleGraph.mem_elemSubgraphs_iff.mp hU)
    have hcyc0 : U.cycles = ∅ := by
      by_contra hne
      obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      obtain ⟨c, hc, hCeq⟩ := hU_cycles C hC
      have h3 : 3 ≤ #(SimpleGraph.ElemSubgraph.cycleSupport C) := by
        rw [hCeq, SimpleGraph.ElemSubgraph.cycleSupport_pair_inv]; exact hc.three_le_card_support
      have hle : #(SimpleGraph.ElemSubgraph.cycleSupport C) ≤
          #(U.edges.biUnion Sym2.toFinset ∪
            U.cycles.biUnion SimpleGraph.ElemSubgraph.cycleSupport) :=
        Finset.card_le_card
          ((Finset.subset_biUnion_of_mem SimpleGraph.ElemSubgraph.cycleSupport hC).trans
            Finset.subset_union_right)
      rw [hU_card] at hle; omega
    have hcard_verts : #(elemSubgraphVerts U) = 2 := by
      rw [elemSubgraphVerts_def, hU_card]
    have hedg_disj : (U.edges : Set (Sym2 (Fin 3))).PairwiseDisjoint Sym2.toFinset :=
      fun e₁ he₁ e₂ he₂ hne ↦ hU_edisj he₁ he₂ hne
    have hedg_two : ∀ e ∈ U.edges, #e.toFinset = 2 := fun e he ↦
      Sym2.card_toFinset_of_not_isDiag e (K₃.not_isDiag_of_mem_edgeSet (hU_edges e he))
    have hedg_card : #U.edges = 1 := by
      have hsum : #(U.edges.biUnion Sym2.toFinset) = 2 * #U.edges := by
        rw [Finset.card_biUnion hedg_disj, Finset.sum_congr rfl hedg_two, Finset.sum_const,
          smul_eq_mul, mul_comm]
      have hv2 : #(U.edges.biUnion Sym2.toFinset) = 2 := by
        simpa [hcyc0] using hU_card
      omega
    have hcomp1 : elemSubgraphComponents U = 1 := by
      rw [elemSubgraphComponents_def, hedg_card, hcyc0, Finset.card_empty, add_zero]
    have hprod : (∏ v ∈ elemSubgraphVerts U, (1 / (K₃.degree v : ℝ))) = 1 / 4 := by
      rw [Finset.prod_congr rfl fun v _ ↦ by rw [hdeg v], Finset.prod_const, hcard_verts]
      norm_num
    rw [hcomp1, hcyc0, Finset.card_empty, pow_zero, mul_one, hprod]
    norm_num
  have hcard_elem : #(K₃.elemSubgraphs 2) = 3 := by
    have hset : K₃.elemSubgraphs 2 =
        ({⟨{s((0 : Fin 3), 1)}, ∅⟩, ⟨{s((0 : Fin 3), 2)}, ∅⟩,
          ⟨{s((1 : Fin 3), 2)}, ∅⟩} : Finset (SimpleGraph.ElemSubgraph (Fin 3))) := by
      ext U
      rw [SimpleGraph.mem_elemSubgraphs_iff]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hU'
        obtain ⟨hU_edges, hU_cycles, hU_edisj, _, _, hU_card⟩ :=
          SimpleGraph.isElemSubgraph_iff.mp hU'
        have hcyc0 : U.cycles = ∅ := by
          by_contra hne
          obtain ⟨C, hC⟩ := Finset.nonempty_iff_ne_empty.mpr hne
          obtain ⟨c, hc, hCeq⟩ := hU_cycles C hC
          have h3 : 3 ≤ #(SimpleGraph.ElemSubgraph.cycleSupport C) := by
            rw [hCeq, SimpleGraph.ElemSubgraph.cycleSupport_pair_inv]
            exact hc.three_le_card_support
          have hle : #(SimpleGraph.ElemSubgraph.cycleSupport C) ≤
              #(U.edges.biUnion Sym2.toFinset ∪
                U.cycles.biUnion SimpleGraph.ElemSubgraph.cycleSupport) :=
            Finset.card_le_card
              ((Finset.subset_biUnion_of_mem SimpleGraph.ElemSubgraph.cycleSupport hC).trans
                Finset.subset_union_right)
          rw [hU_card] at hle; omega
        have hedg_two : ∀ e ∈ U.edges, #e.toFinset = 2 := fun e he ↦
          Sym2.card_toFinset_of_not_isDiag e (K₃.not_isDiag_of_mem_edgeSet (hU_edges e he))
        have hedg_card : #U.edges = 1 := by
          have hsum : #(U.edges.biUnion Sym2.toFinset) = 2 * #U.edges := by
            rw [Finset.card_biUnion hU_edisj, Finset.sum_congr rfl hedg_two, Finset.sum_const,
              smul_eq_mul, mul_comm]
          have hv2 : #(U.edges.biUnion Sym2.toFinset) = 2 := by simpa [hcyc0] using hU_card
          omega
        obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hedg_card
        have he_mem : e ∈ K₃.edgeSet := hU_edges e (he_eq ▸ Finset.mem_singleton_self e)
        have hmem_fin : e ∈ K₃.edgeFinset := K₃.mem_edgeFinset.mpr he_mem
        have htop : K₃.edgeFinset = {s((0 : Fin 3), 1), s((0 : Fin 3), 2), s((1 : Fin 3), 2)} := by
          decide
        rw [htop] at hmem_fin
        rcases Finset.mem_insert.mp hmem_fin with rfl | hrest
        · left; exact SimpleGraph.ElemSubgraph.ext he_eq hcyc0
        · rcases Finset.mem_insert.mp hrest with rfl | hlast
          · right; left; exact SimpleGraph.ElemSubgraph.ext he_eq hcyc0
          · have he_s := Finset.mem_singleton.mp hlast
            subst he_s
            right; right; exact SimpleGraph.ElemSubgraph.ext he_eq hcyc0
      · rintro (rfl | rfl | rfl) <;>
          exact SimpleGraph.isElemSubgraph_iff.mpr
            ⟨fun e he ↦ by rw [Finset.mem_singleton.mp he]; decide,
            fun C hC ↦ (Finset.notMem_empty C hC).elim,
            fun e₁ he₁ e₂ he₂ hne ↦
              (hne ((Finset.mem_singleton.mp he₁).trans (Finset.mem_singleton.mp he₂).symm)).elim,
            fun C hC ↦ (Finset.notMem_empty C hC).elim,
            fun _ _ C hC ↦ (Finset.notMem_empty C hC).elim,
            by decide⟩
    rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] <;>
      simp [SimpleGraph.ElemSubgraph.ext_iff]
  have hrhs :
      (∑ U ∈ K₃.elemSubgraphs 2,
        (-1 : ℝ) ^ (3 - elemSubgraphComponents U) * (2 : ℝ) ^ #U.cycles *
          ∏ v ∈ elemSubgraphVerts U, (1 / (K₃.degree v : ℝ))) = 3 / 4 := by
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard_elem, nsmul_eq_mul]; norm_num
  have hlhs : (-1 : ℝ) ^ 2 * (randicCharpoly K₃).coeff (3 - 2) = -3 / 4 := by
    rw [ha2]; norm_num
  refine ⟨SimpleGraph.connected_top, by decide, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]; norm_num

end SachsExpansion

end Papers.arxiv_2509_22539
