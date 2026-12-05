module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emily Barranca, Michael D. Barrus, "A
   characterization of all graphs cospectral to the double star $P_2(1,n)$", arXiv:2506.06934,
   https://arxiv.org/abs/2506.06934v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2506_06934.SachsSubgraphFibers

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Sachs' Coefficient Theorem and Low-Degree / Bipartite Specializations

This module formalizes Sachs' coefficient theorem for the adjacency characteristic polynomial of a
finite simple graph over any commutative ring $R$, together with its leading-term, edge-count, and
bipartite odd-coefficient corollaries, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_06934.charpoly_adjMatrix_sachs`
- `Papers.arxiv_2506_06934.coeff_charpoly_adjMatrix_sachs`
- `Papers.arxiv_2506_06934.coeff_charpoly_adjMatrix_card`
- `Papers.arxiv_2506_06934.coeff_charpoly_adjMatrix_card_sub_two`
- `Papers.arxiv_2506_06934.coeff_charpoly_adjMatrix_odd_of_isBipartite`

## Source correspondence

- `double_star_DS.tex` (`arXiv:2506.06934v1`):
  - `\label{sachs}` (Theorem 3.1): `charpoly_adjMatrix_sachs`, `coeff_charpoly_adjMatrix_sachs`,
    `coeff_charpoly_adjMatrix_card`, `coeff_charpoly_adjMatrix_card_sub_two`,
    `coeff_charpoly_adjMatrix_odd_of_isBipartite`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Matrix Polynomial Finset

/-! ### 1. Orientation Fiber Cardinality for Sachs Elementary Subgraphs -/

private lemma card_fiber_spansSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {H : G.Subgraph} (hH : IsSachsSubgraph G n H) :
    #(@Finset.filter _ (fun σ ↦ SpansSubgraph G σ H) (Classical.decPred _) (adjPerms G)) =
      2 ^ cycleCount H.coe := by
  classical
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  let ftCC : Fintype H.coe.ConnectedComponent := Fintype.ofFinite H.coe.ConnectedComponent
  let base : H.coe.ConnectedComponent → Equiv.Perm V :=
    fun C ↦ (exists_baseCycle_of_sachsComponent hH C).choose
  have hbase : ∀ C : H.coe.ConnectedComponent, (base C).IsCycle ∧
      ((base C).support : Set V) = Subtype.val '' (C.supp : Set H.verts) ∧
      (∀ x ∈ (base C).support, ∀ y : V, (y = base C x ∨ x = base C y) ↔ H.Adj x y) :=
    fun C ↦ (exists_baseCycle_of_sachsComponent hH C).choose_spec
  let cycComps : Finset H.coe.ConnectedComponent :=
    (@Finset.univ _ ftCC).filter fun C ↦ 3 ≤ #(base C).support
  have hcyc_cnt : #cycComps = cycleCount H.coe := by
    rw [cycleCount_eq_sum_connectedComponent H.coe]
    have hterm : ∀ C : H.coe.ConnectedComponent,
        cycleCount (H.coe.induce C.supp) = if 3 ≤ #(base C).support then 1 else 0 := fun C ↦ by
      have hcard_eq : Fintype.card C.supp = #(base C).support := by
        rw [← Set.ncard_coe_finset (base C).support, (hbase C).2.1,
          Set.ncard_image_of_injective _ Subtype.val_injective, ← Nat.card_coe_set_eq,
          Nat.card_eq_fintype_card]
      cases hH.2 C with
      | inl hcyc =>
        obtain ⟨m, hm, ⟨φ⟩⟩ := hcyc
        have hm_eq : #(base C).support = m := by
          rw [← hcard_eq, Fintype.card_congr φ.toEquiv, Fintype.card_fin]
        rw [iso_cycleCount_eq φ, cycleCount_cycleGraph_of_three_le hm]
        simp [hm_eq, hm]
      | inr htop =>
        obtain ⟨φ⟩ := htop
        have h2_eq : #(base C).support = 2 := by
          rw [← hcard_eq, Fintype.card_congr φ.toEquiv, Fintype.card_fin]
        rw [cycleCount_of_card_le_two _ (by omega)]
        simp [h2_eq]
    simp_rw [hterm]
    simp [cycComps, ftCC]
  rw [← hcyc_cnt, ← Finset.card_powerset cycComps]
  let orient : Finset H.coe.ConnectedComponent → H.coe.ConnectedComponent → Equiv.Perm V :=
    fun A C ↦ if C ∈ A then (base C)⁻¹ else base C
  have horient : ∀ A C, (orient A C).IsCycle ∧
      ((orient A C).support : Set V) = Subtype.val '' (C.supp : Set H.verts) ∧
      (∀ x ∈ (orient A C).support, ∀ y : V, (y = orient A C x ∨ x = orient A C y) ↔ H.Adj x y) := by
    intro A C
    by_cases hCA : C ∈ A
    · simp only [orient, hCA, ↓reduceIte]
      refine ⟨(hbase C).1.inv, by simpa using (hbase C).2.1, fun x hx y ↦ ?_⟩
      rw [Equiv.Perm.support_inv] at hx
      have hiff : (y = (base C)⁻¹ x ∨ x = (base C)⁻¹ y) ↔ (x = base C y ∨ y = base C x) :=
        or_congr
          ⟨fun h ↦ by rw [h]; exact ((base C).apply_symm_apply x).symm,
            fun h ↦ by rw [h]; exact ((base C).symm_apply_apply y).symm⟩
          ⟨fun h ↦ by rw [h]; exact ((base C).apply_symm_apply y).symm,
            fun h ↦ by rw [h]; exact ((base C).symm_apply_apply x).symm⟩
      rw [hiff, or_comm, (hbase C).2.2 x hx y]
    · simp only [orient, hCA, ↓reduceIte]; exact hbase C
  have hdisj_orient : ∀ A,
      (Set.univ : Set H.coe.ConnectedComponent).Pairwise
        (fun C₁ C₂ ↦ Equiv.Perm.Disjoint (orient A C₁) (orient A C₂)) := by
    intro A C₁ _ C₂ _ hne
    rw [Equiv.Perm.disjoint_iff_disjoint_support, ← Finset.disjoint_coe,
      (horient A C₁).2.1, (horient A C₂).2.1, Set.disjoint_left]
    rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
    have hx_eq : x₁ = x₂ := Subtype.ext heq.symm
    subst hx_eq
    exact hne (hx₁.symm.trans hx₂)
  let build : Finset H.coe.ConnectedComponent → Equiv.Perm V := fun A ↦
    (@Finset.univ _ ftCC).noncommProd (orient A) (by
      intro C₁ _ C₂ _ hne
      exact (hdisj_orient A (Set.mem_univ C₁) (Set.mem_univ C₂) hne).commute)
  have hcf_build : ∀ A,
      (build A).cycleFactorsFinset = (@Finset.univ _ ftCC).image (orient A) := fun A ↦ by
    apply Equiv.Perm.cycleFactorsFinset_eq_finset.mpr
    refine ⟨fun c hc ↦ ?_, fun c₁ hc₁ c₂ hc₂ hne ↦ ?_, ?_⟩
    · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hc
      exact (horient A C).1
    · obtain ⟨C₁, _, rfl⟩ := Finset.mem_image.mp hc₁
      obtain ⟨C₂, _, rfl⟩ := Finset.mem_image.mp hc₂
      exact hdisj_orient A (Set.mem_univ C₁) (Set.mem_univ C₂) (fun h ↦ hne (by rw [h]))
    · exact noncommProd_image_of_injOn (@Finset.univ _ ftCC) (orient A)
        (fun C₁ _ C₂ _ hEq ↦ by
          by_contra hne
          have hd := (hdisj_orient A (Set.mem_univ C₁) (Set.mem_univ C₂) hne).disjoint_support
          rw [hEq] at hd
          have hpos : 0 < #(orient A C₂).support :=
            by have := (horient A C₂).1.two_le_card_support; omega
          obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
          exact Finset.disjoint_left.mp hd hu hu) _ _
  have hspans_build : ∀ A, SpansSubgraph G (build A) H := fun A ↦ by
    have hsup_eq : ((build A).support : Set V) = H.verts := by
      ext v
      rw [Finset.mem_coe, Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset,
        hcf_build A]
      refine ⟨?_, fun hv ↦ ?_⟩
      · rintro ⟨c, hc_im, hv⟩
        obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hc_im
        have hv' : v ∈ ((orient A C).support : Set V) := hv
        rw [(horient A C).2.1] at hv'
        obtain ⟨x, _, rfl⟩ := hv'
        exact x.2
      · let C := H.coe.connectedComponentMk ⟨v, hv⟩
        refine ⟨orient A C, Finset.mem_image_of_mem _ (@Finset.mem_univ _ ftCC C), ?_⟩
        change v ∈ ((orient A C).support : Set V)
        rw [(horient A C).2.1]
        exact ⟨⟨v, hv⟩, rfl, rfl⟩
    refine ⟨hsup_eq, fun a b ↦ ?_⟩
    by_cases ha : a ∈ (build A).support
    · obtain ⟨c, hc_cf, hac⟩ :=
        Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp ha
      have hc_eq := hcf_build A ▸ hc_cf
      obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hc_eq
      have happ_a : build A a = orient A C a :=
        ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_cf).2 a hac).symm
      rw [and_iff_right ha, happ_a]
      refine ⟨fun hadj ↦ ?_, fun hor ↦ ?_⟩
      · rcases ((horient A C).2.2 a hac b).mpr hadj with h1 | h2
        · exact Or.inl h1
        · right
          have hb_c : b ∈ (orient A C).support :=
            Equiv.Perm.mem_support.mpr fun hfix ↦
              Equiv.Perm.mem_support.mp hac (by rw [h2, hfix, hfix])
          have happ_b : build A b = orient A C b :=
            ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_cf).2 b hb_c).symm
          rw [happ_b, h2]
      · rcases hor with h1 | h2
        · exact ((horient A C).2.2 a hac b).mp (Or.inl h1)
        · have hb_sup : b ∈ (build A).support :=
            Equiv.Perm.mem_support.mpr fun hfix ↦
              Equiv.Perm.mem_support.mp ha (by rw [h2, hfix, hfix])
          obtain ⟨c', hc'_cf, hbc'⟩ :=
            Equiv.Perm.mem_support_iff_mem_support_of_mem_cycleFactorsFinset.mp hb_sup
          have happ_b' : build A b = c' b :=
            ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc'_cf).2 b hbc').symm
          have hac' : a ∈ c'.support := by
            rw [h2, happ_b']; exact Equiv.Perm.apply_mem_support.mpr hbc'
          have hcc' : c' = orient A C := by
            by_contra hne
            exact Finset.disjoint_left.mp
              (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint (build A) hc'_cf hc_cf
                hne).disjoint_support hac' hac
          subst hcc'
          rw [happ_b'] at h2
          exact ((horient A C).2.2 a hac b).mp (Or.inr h2)
    · refine ⟨fun hadj ↦ (ha (Finset.mem_coe.mp (hsup_eq.symm ▸ hadj.fst_mem))).elim,
        fun h ↦ (ha h.1).elim⟩
  have hfilt_eq : @Finset.filter _ (fun σ ↦ SpansSubgraph G σ H) (Classical.decPred _)
      (adjPerms G) = (adjPerms G).filter (fun σ ↦ SpansSubgraph G σ H) := by
    congr
  rw [hfilt_eq]
  refine (Finset.card_nbij build
    (fun A _ ↦ Finset.mem_coe.mpr ((Finset.mem_filter (p := fun σ ↦ SpansSubgraph G σ H)).mpr
      ⟨mem_adjPerms_of_spansSubgraph (hspans_build A), hspans_build A⟩)) ?_ ?_).symm
  · intro A₁ hA₁ A₂ hA₂ hEq
    have hmem_iff : ∀ A, ∀ C ∈ cycComps, (base C)⁻¹ ∈ (build A).cycleFactorsFinset ↔ C ∈ A := by
      intro A C hC
      have h3 : 3 ≤ #(base C).support := (Finset.mem_filter.mp hC).2
      rw [hcf_build A, Finset.mem_image]
      refine ⟨?_, fun hCA ↦ ⟨C, @Finset.mem_univ _ ftCC C, by simp [orient, hCA]⟩⟩
      rintro ⟨C', _, hE⟩
      have hCeq : C' = C := by
        by_contra hne
        have hd0 : Disjoint ((orient A C').support : Set V) ((base C).support : Set V) := by
          rw [(horient A C').2.1, (hbase C).2.1, Set.disjoint_left]
          rintro _ ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, heq⟩
          exact hne ((Subtype.ext heq.symm : x₁ = x₂) ▸ hx₁ |>.symm.trans hx₂)
        obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < #(base C).support)
        have hu_or : u ∈ (orient A C').support := by
          rw [hE, Equiv.Perm.support_inv]; exact hu
        exact Set.disjoint_left.mp hd0 hu_or hu
      subst hCeq
      by_contra hnot
      simp only [orient, hnot, ↓reduceIte] at hE
      exact inv_ne_self_of_three_le (hbase C').1 h3 hE.symm
    ext C
    by_cases hC : C ∈ cycComps
    · rw [← hmem_iff A₁ C hC, ← hmem_iff A₂ C hC, hEq]
    · simp [show C ∉ A₁ from fun h ↦ hC (Finset.mem_powerset.mp hA₁ h),
        show C ∉ A₂ from fun h ↦ hC (Finset.mem_powerset.mp hA₂ h)]
  · intro σ hσ
    obtain ⟨_, hsp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hσ)
    have memHσ : ∀ {v : V}, v ∈ σ.support → v ∈ H.verts := fun hv ↦ hsp.1 ▸ (Finset.mem_coe.mpr hv)
    have memSσ : ∀ {v : V}, v ∈ H.verts → v ∈ σ.support :=
      fun hv ↦ Finset.mem_coe.mp (hsp.1.symm ▸ hv)
    let A := cycComps.filter fun C ↦ (base C)⁻¹ ∈ σ.cycleFactorsFinset
    refine ⟨A, Finset.mem_coe.mpr (Finset.mem_powerset.mpr (Finset.filter_subset _ _)), ?_⟩
    have hcf_eq : (build A).cycleFactorsFinset = σ.cycleFactorsFinset := by
      rw [hcf_build A]
      ext c
      simp only [Finset.mem_image, @Finset.mem_univ _ ftCC, true_and]
      have hfactor_of_C : ∀ C : H.coe.ConnectedComponent,
          ∃ c_C ∈ σ.cycleFactorsFinset, c_C = base C ∨ (C ∈ cycComps ∧ c_C = (base C)⁻¹) := by
        intro C
        obtain ⟨x, hxC⟩ := C.nonempty_supp
        have hx_sup : x.1 ∈ σ.support := memSσ x.2
        let c_C := σ.cycleOf x.1
        have hc_cf : c_C ∈ σ.cycleFactorsFinset :=
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx_sup
        have hc_cyc : c_C.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_cf).1
        have hc_sup : (c_C.support : Set V) = ((base C).support : Set V) := by
          rw [(hbase C).2.1]
          ext v
          simp only [Finset.mem_coe, Set.mem_image]
          refine ⟨fun hv ↦ ?_, ?_⟩
          · have hvH : v ∈ H.verts :=
              memHσ (Equiv.Perm.mem_cycleFactorsFinset_support_le hc_cf hv)
            have hsc : σ.SameCycle x.1 v := (Equiv.Perm.mem_support_cycleOf_iff.mp hv).1
            have hr := (spansSubgraph_sameCycle_iff_reachable hsp x ⟨v, hvH⟩).mpr hsc
            exact ⟨⟨v, hvH⟩,
              ConnectedComponent.mem_supp_iff _ _ |>.mpr
                ((ConnectedComponent.eq.mpr hr.symm).trans hxC), rfl⟩
          · rintro ⟨y, hyC, rfl⟩
            have hr : H.coe.Reachable x y := C.reachable_of_mem_supp hxC hyC
            exact Equiv.Perm.mem_support_cycleOf_iff.mpr
              ⟨(spansSubgraph_sameCycle_iff_reachable hsp x y).mp hr, hx_sup⟩
        have hc_sup_fin : c_C.support = (base C).support := Finset.coe_inj.mp hc_sup
        have h2le := (hbase C).1.two_le_card_support
        by_cases h2 : #(base C).support = 2
        · have hx_b : x.1 ∈ (base C).support := by
            rw [← Finset.mem_coe, (hbase C).2.1]; exact ⟨x, hxC, rfl⟩
          have hx_c : x.1 ∈ c_C.support := hc_sup_fin.symm ▸ hx_b
          refine ⟨c_C, hc_cf, Or.inl ?_⟩
          have hsq_c : c_C ^ 2 = 1 := by
            rw [← h2, ← hc_sup_fin, ← hc_cyc.orderOf, pow_orderOf_eq_one]
          have hsq_b : (base C) ^ 2 = 1 := by
            rw [← h2, ← (hbase C).1.orderOf, pow_orderOf_eq_one]
          have hsw_c := hc_cyc.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_support.mp hx_c)
            (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq_c) x.1)
          have hsw_b := (hbase C).1.eq_swap_of_apply_apply_eq_self (Equiv.Perm.mem_support.mp hx_b)
            (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq_b) x.1)
          have heq_sup : ({x.1, c_C x.1} : Finset V) = {x.1, base C x.1} := by
            have hs1 : c_C.support = {x.1, c_C x.1} := by
              conv_lhs => rw [hsw_c]
              exact Equiv.Perm.support_swap (Equiv.Perm.mem_support.mp hx_c).symm
            have hs2 : (base C).support = {x.1, base C x.1} := by
              conv_lhs => rw [hsw_b]
              exact Equiv.Perm.support_swap (Equiv.Perm.mem_support.mp hx_b).symm
            exact hs1.symm.trans (hc_sup_fin.trans hs2)
          have hval_eq : c_C x.1 = base C x.1 := by
            have hm : c_C x.1 ∈ ({x.1, base C x.1} : Finset V) :=
              heq_sup ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rcases Finset.mem_insert.mp hm with h1 | h2'
            · exact (Equiv.Perm.mem_support.mp hx_c h1).elim
            · exact Finset.mem_singleton.mp h2'
          exact hsw_c.trans (by rw [hval_eq]; exact hsw_b.symm)
        · have h3 : 3 ≤ #(base C).support := by omega
          have hC_mem : C ∈ cycComps := Finset.mem_filter.mpr ⟨@Finset.mem_univ _ ftCC C, h3⟩
          have hd_eq : dicycleEdges (base C) = dicycleEdges c_C := by
            ext e
            simp only [dicycleEdges_def, Finset.mem_image]
            refine ⟨?_, ?_⟩
            · rintro ⟨u, hu, rfl⟩
              have hadj : H.Adj u (base C u) := ((hbase C).2.2 u hu (base C u)).mp (Or.inl rfl)
              rcases ((hsp.2 u (base C u)).mp hadj).2 with h1 | h2'
              · rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_cf).2 u (hc_sup_fin.symm ▸ hu)]
                  at h1
                exact ⟨u, hc_sup_fin.symm ▸ hu, by rw [h1]⟩
              · have hbu : base C u ∈ c_C.support :=
                  hc_sup_fin.symm ▸ Equiv.Perm.apply_mem_support.mpr hu
                rw [← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_cf).2 (base C u) hbu] at h2'
                exact ⟨base C u, hbu, by rw [← h2', Sym2.eq_swap]⟩
            · rintro ⟨u, hu, rfl⟩
              have hu_σ : u ∈ σ.support := Equiv.Perm.mem_cycleFactorsFinset_support_le hc_cf hu
              have hadj : H.Adj u (c_C u) := (hsp.2 u (c_C u)).mpr
                ⟨hu_σ, Or.inl ((Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc_cf).2 u hu)⟩
              rcases ((hbase C).2.2 u (hc_sup_fin ▸ hu) (c_C u)).mpr hadj with h1 | h2'
              · exact ⟨u, hc_sup_fin ▸ hu, by rw [h1]⟩
              · exact ⟨c_C u, hc_sup_fin ▸ Equiv.Perm.apply_mem_support.mpr hu,
                  by rw [← h2', Sym2.eq_swap]⟩
          rcases eq_or_eq_inv_of_dicycleEdges_eq (hbase C).1 hc_cyc h3 hd_eq with h1 | h2'
          · exact ⟨c_C, hc_cf, Or.inl h1⟩
          · exact ⟨c_C, hc_cf, Or.inr ⟨hC_mem, h2'⟩⟩
      refine ⟨?_, fun hc ↦ ?_⟩
      · rintro ⟨C, rfl⟩
        by_cases hCA : C ∈ A
        · simp only [orient, hCA, ↓reduceIte]
          exact (Finset.mem_filter.mp hCA).2
        · simp only [orient, hCA, ↓reduceIte]
          obtain ⟨c_C, hc_cf, h1 | ⟨hC_mem, h2⟩⟩ := hfactor_of_C C
          · exact h1 ▸ hc_cf
          · exact (hCA (Finset.mem_filter.mpr ⟨hC_mem, h2 ▸ hc_cf⟩)).elim
      · have hpos : 0 < #c.support :=
          by have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc).1.two_le_card_support; omega
        obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
        have huH : u ∈ H.verts := memHσ (Equiv.Perm.mem_cycleFactorsFinset_support_le hc hu)
        let C := H.coe.connectedComponentMk ⟨u, huH⟩
        obtain ⟨c_C, hc_cf, hcases⟩ := hfactor_of_C C
        have hcc : c = c_C := by
          by_contra hne
          have hd :=
            (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc hc_cf hne).disjoint_support
          have hu_b : u ∈ (base C).support := by
            rw [← Finset.mem_coe, (hbase C).2.1]; exact ⟨⟨u, huH⟩, rfl, rfl⟩
          have hu_cC : u ∈ c_C.support := by
            rcases hcases with rfl | ⟨_, rfl⟩
            · exact hu_b
            · simpa using hu_b
          exact Finset.disjoint_left.mp hd hu hu_cC
        subst hcc
        refine ⟨C, ?_⟩
        rcases hcases with rfl | ⟨hC_mem, rfl⟩
        · have hnotA : C ∉ A := fun hm ↦ by
            have hinv : (base C)⁻¹ ∈ σ.cycleFactorsFinset := (Finset.mem_filter.mp hm).2
            have h3 : 3 ≤ #(base C).support :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).2
            have hd := (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ hc_cf hinv
              (inv_ne_self_of_three_le (hbase C).1 h3).symm).disjoint_support
            obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < #(base C).support)
            exact Finset.disjoint_left.mp hd hz (by simpa using hz)
          simp [orient, hnotA]
        · have hmA : C ∈ A := Finset.mem_filter.mpr ⟨hC_mem, hc_cf⟩
          simp [orient, hmA]
    rw [← Equiv.Perm.cycleFactorsFinset_noncommProd (build A),
      ← Equiv.Perm.cycleFactorsFinset_noncommProd σ]
    congr 1

/-! ### 2. Sachs' Coefficient Theorem and Specializations -/

/-- **Sachs' coefficient theorem**: over any commutative ring $R$, the characteristic polynomial of
the adjacency matrix of a finite simple graph $G$ expands over the $n$-vertex Sachs elementary
subgraphs $H \in \mathcal{G}_n$ with signed cycle weights $(-1)^{k(H)} 2^{c(H)}$. -/
theorem charpoly_adjMatrix_sachs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly =
      ∑ n ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (∑ H ∈ sachsSubgraphs G n,
          (-1 : R) ^ componentCount H.coe * (2 : R) ^ cycleCount H.coe) *
        Polynomial.X ^ (Fintype.card V - n) := by
  suffices hint : (G.adjMatrix ℤ).charpoly =
      ∑ n ∈ Finset.range (Fintype.card V + 1),
        Polynomial.C (∑ H ∈ sachsSubgraphs G n,
          (-1 : ℤ) ^ componentCount H.coe * (2 : ℤ) ^ cycleCount H.coe) *
        Polynomial.X ^ (Fintype.card V - n) by
    have hmap := congrArg (Polynomial.map (Int.castRingHom R)) hint
    rw [← charpoly_adjMatrix_eq_map_intCast, Polynomial.map_sum] at hmap
    refine hmap.trans (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    simp only [map_sum, map_mul, map_pow, map_neg, map_one, map_ofNat]
  classical
  rw [charpoly_adjMatrix_int_eq_sum_adjPerms]
  have hmaps_n : ∀ σ ∈ adjPerms G, #σ.support ∈ Finset.range (Fintype.card V + 1) :=
    fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps_n]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  let Pn := (adjPerms G).filter (fun σ ↦ #σ.support = n)
  have hsum_Pn : ∑ σ ∈ Pn,
      Polynomial.C (permSignWeight σ) * Polynomial.X ^ (Fintype.card V - #σ.support) =
      Polynomial.C (∑ σ ∈ Pn, permSignWeight σ) * Polynomial.X ^ (Fintype.card V - n) := by
    rw [map_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
  rw [hsum_Pn]
  congr 1; congr 1
  by_cases hne : (sachsSubgraphs G n).Nonempty
  · obtain ⟨H₀, _⟩ := hne
    let toSub : Equiv.Perm V → G.Subgraph := fun σ ↦
      if hσ : σ ∈ adjPerms G then subgraphOfAdjPerm σ hσ else H₀
    have hmaps_H : ∀ σ ∈ Pn, toSub σ ∈ sachsSubgraphs G n := fun σ hσ ↦ by
      obtain ⟨hadj, hcard⟩ := Finset.mem_filter.mp hσ
      simp only [toSub, hadj, ↓reduceDIte, mem_sachsSubgraphs_iff, ← hcard]
      exact (isSachsSubgraph_and_componentCount_of_spansSubgraph
        (spansSubgraph_subgraphOfAdjPerm hadj)).1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps_H]
    refine Finset.sum_congr rfl fun H hH ↦ ?_
    have hH_sachs : IsSachsSubgraph G n H := mem_sachsSubgraphs_iff.mp hH
    have hfib_eq : Pn.filter (fun σ ↦ toSub σ = H) =
        @Finset.filter _ (fun σ ↦ SpansSubgraph G σ H) (Classical.decPred _) (adjPerms G) := by
      ext σ
      simp only [Pn, Finset.mem_filter]
      refine ⟨fun ⟨⟨hadj, _⟩, heq⟩ ↦ ⟨hadj, ?_⟩, fun ⟨hadj, hsp⟩ ↦ ⟨⟨hadj, ?_⟩, ?_⟩⟩
      · simp only [toSub, hadj, ↓reduceDIte] at heq
        exact heq ▸ spansSubgraph_subgraphOfAdjPerm hadj
      · rw [← Set.ncard_coe_finset σ.support, hsp.1, hH_sachs.1]
      · simp only [toSub, hadj, ↓reduceDIte]
        exact eq_of_spansSubgraph (spansSubgraph_subgraphOfAdjPerm hadj) hsp
    rw [hfib_eq]
    have hwt_H : ∀ σ ∈ @Finset.filter _ (fun σ ↦ SpansSubgraph G σ H) (Classical.decPred _)
        (adjPerms G),
        permSignWeight σ = (-1 : ℤ) ^ componentCount H.coe := fun σ hσ ↦ by
      rw [permSignWeight_eq_neg_one_pow_cycleFactorsFinset,
        (isSachsSubgraph_and_componentCount_of_spansSubgraph (Finset.mem_filter.mp hσ).2).2]
    rw [Finset.sum_congr rfl hwt_H, Finset.sum_const, card_fiber_spansSubgraph hH_sachs,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hPn_empty : Pn = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro σ hσ
      obtain ⟨hadj, hcard⟩ := Finset.mem_filter.mp hσ
      have hm : subgraphOfAdjPerm σ hadj ∈ sachsSubgraphs G n := by
        rw [mem_sachsSubgraphs_iff, ← hcard]
        exact (isSachsSubgraph_and_componentCount_of_spansSubgraph
          (spansSubgraph_subgraphOfAdjPerm hadj)).1
      rw [hne] at hm
      exact Finset.notMem_empty _ hm
    change ∑ σ ∈ Pn, permSignWeight σ = ∑ H ∈ sachsSubgraphs G n, _
    rw [hPn_empty, hne]
    simp

/-- Coefficient-extraction form of **Sachs' theorem**: for $n \le |V(G)|$, the coefficient of
$X^{|V(G)| - n}$ in the characteristic polynomial of $A(G)$ equals
$\sum_{H \in \mathcal{G}_n} (-1)^{k(H)} 2^{c(H)}$. -/
theorem coeff_charpoly_adjMatrix_sachs {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] {n : ℕ}
    (hn : n ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - n) =
      ∑ H ∈ sachsSubgraphs G n,
        (-1 : R) ^ componentCount H.coe * (2 : R) ^ cycleCount H.coe := by
  rw [charpoly_adjMatrix_sachs G R, Polynomial.finsetSum_coeff]
  refine (Finset.sum_eq_single n (fun m hm hne ↦ ?_)
    (fun hnot ↦ (hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim)).trans ?_
  · have hm_le : m ≤ Fintype.card V := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr fun h ↦ (by omega : False).elim]
  · rw [Polynomial.coeff_C_mul_X_pow, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Leading Sachs coefficient ($n = 0$): the coefficient of $X^{|V(G)|}$ in $\phi(G)$ is $1$. -/
theorem coeff_charpoly_adjMatrix_card {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V) = 1 := by
  nontriviality R
  rw [← (G.adjMatrix R).charpoly_natDegree_eq_dim, ← Polynomial.leadingCoeff]
  exact (G.adjMatrix R).charpoly_monic.leadingCoeff

/-- Second Sachs coefficient ($n = 2$): for $|V(G)| \ge 2$, the coefficient of $X^{|V(G)| - 2}$ in
$\phi(G)$ equals $-|E(G)|$. -/
theorem coeff_charpoly_adjMatrix_card_sub_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R]
    (hcard : 2 ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - 2) = -(G.edgeFinset.card : R) := by
  classical
  rw [coeff_charpoly_adjMatrix_sachs G R hcard]
  let subOfEdge : Sym2 V → G.Subgraph := fun e ↦
    if he : e ∈ G.edgeSet then
      { verts := {x | x ∈ e}
        Adj := fun a b ↦ s(a, b) = e
        adj_sub := fun {a b} h ↦ by rw [← G.mem_edgeSet, h]; exact he
        edge_vert := fun {a b} h ↦ h ▸ Sym2.mem_mk_left a b
        symm := ⟨fun a b h ↦ by rwa [Sym2.eq_swap]⟩ }
    else ⊥
  have hwt : ∀ H ∈ sachsSubgraphs G 2,
      componentCount H.coe = 1 ∧ cycleCount H.coe = 0 ∧
        ∃ e ∈ G.edgeFinset, subOfEdge e = H := by
    intro H hH
    have hHs := mem_sachsSubgraphs_iff.mp hH
    let _ : Fintype H.verts := Fintype.ofFinite H.verts
    let _ : Fintype H.coe.ConnectedComponent := Fintype.ofFinite H.coe.ConnectedComponent
    have hcardH : Fintype.card H.verts = 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hHs.1]
    have hcyc0 : cycleCount H.coe = 0 := cycleCount_of_card_le_two H.coe (by omega)
    have hneH : Nonempty H.verts := Fintype.card_pos_iff.mp (by omega)
    let x₀ : H.verts := Classical.arbitrary H.verts
    let C₀ := H.coe.connectedComponentMk x₀
    have hC₀_iso : Nonempty (H.coe.induce C₀.supp ≃g (⊤ : SimpleGraph (Fin 2))) := by
      cases hHs.2 C₀ with
      | inl hcyc =>
        obtain ⟨m, hm, ⟨φ⟩⟩ := hcyc
        have hle : Fintype.card C₀.supp ≤ Fintype.card H.verts := Fintype.card_subtype_le _
        rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin, hcardH] at hle
        omega
      | inr htop => exact htop
    obtain ⟨φ⟩ := hC₀_iso
    have hsupp_univ : (C₀.supp : Set H.verts) = Set.univ := by
      have hf : C₀.supp.toFinset = Finset.univ := Finset.eq_univ_of_card _ <| by
        rw [Set.toFinset_card, Fintype.card_congr φ.toEquiv, Fintype.card_fin, hcardH]
      ext z; simpa using Finset.ext_iff.mp hf z
    have hsub_cc : Subsingleton H.coe.ConnectedComponent := ⟨fun C₁ C₂ ↦ by
      obtain ⟨z₁, hz₁⟩ := C₁.nonempty_supp
      obtain ⟨z₂, hz₂⟩ := C₂.nonempty_supp
      have hz₁' : z₁ ∈ C₀.supp := hsupp_univ ▸ Set.mem_univ z₁
      have hz₂' : z₂ ∈ C₀.supp := hsupp_univ ▸ Set.mem_univ z₂
      exact hz₁.symm.trans (hz₁'.trans (hz₂'.symm.trans hz₂))⟩
    have hcc1 : componentCount H.coe = 1 := by
      rw [componentCount_eq_fintypeCard]
      exact Fintype.card_eq_one_iff.mpr ⟨C₀, fun C ↦ Subsingleton.elim C C₀⟩
    let u₀ := (φ.symm 0).1
    let u₁ := (φ.symm 1).1
    have hadj01 : H.Adj u₀.1 u₁.1 := φ.symm.map_adj_iff.mpr (by decide)
    have he_mem : s(u₀.1, u₁.1) ∈ G.edgeFinset := mem_edgeFinset.mpr (H.adj_sub hadj01)
    have hverts_eq : H.verts = {x | x ∈ s(u₀.1, u₁.1)} := by
      ext v
      simp only [Set.mem_ofPred_eq, Sym2.mem_iff]
      refine ⟨fun hv ↦ ?_, ?_⟩
      · have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
        rcases hfin2 (φ ⟨⟨v, hv⟩, hsupp_univ ▸ Set.mem_univ _⟩) with h0 | h1
        · left
          have := congrArg (fun t : C₀.supp ↦ t.1.1) (congrArg φ.symm h0)
          simpa [u₀] using this
        · right
          have := congrArg (fun t : C₀.supp ↦ t.1.1) (congrArg φ.symm h1)
          simpa [u₁] using this
      · rintro (rfl | rfl)
        · exact u₀.2
        · exact u₁.2
    refine ⟨hcc1, hcyc0, s(u₀.1, u₁.1), he_mem, ?_⟩
    have he_set : s(u₀.1, u₁.1) ∈ G.edgeSet := mem_edgeFinset.mp he_mem
    simp only [subOfEdge, he_set, ↓reduceDIte]
    refine Subgraph.ext hverts_eq.symm (funext fun a ↦ funext fun b ↦ propext ⟨?_, ?_⟩)
    · intro hsym
      rcases Sym2.eq_iff.mp hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj01
      · exact hadj01.symm
    · intro hab
      have ha : a = u₀.1 ∨ a = u₁.1 := by simpa [hverts_eq] using hab.fst_mem
      have hb : b = u₀.1 ∨ b = u₁.1 := by simpa [hverts_eq] using hab.snd_mem
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact (hab.ne rfl).elim
      · rfl
      · exact Sym2.eq_swap
      · exact (hab.ne rfl).elim
  have hcard_eq : Finset.card (sachsSubgraphs G 2) = G.edgeFinset.card := by
    refine (Finset.card_nbij subOfEdge (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_)
      (fun H hH ↦ ?_)).symm
    · have he_set : e ∈ G.edgeSet := mem_edgeFinset.mp he
      refine Finset.mem_coe.mpr (mem_sachsSubgraphs_iff.mpr (isSachsSubgraph_iff.mpr ?_))
      induction e using Sym2.ind with
      | _ a b =>
        have hab : G.Adj a b := he_set
        have hne : a ≠ b := hab.ne
        refine ⟨?_, fun C ↦ Or.inr ?_⟩
        · have hset : (subOfEdge s(a, b)).verts = ({a, b} : Finset V) := by
            ext x; simp [subOfEdge, he_set]
          rw [hset, Set.ncard_coe_finset, Finset.card_pair hne]
        · let v₀ : (subOfEdge s(a, b)).verts := ⟨a, by simp [subOfEdge, he_set]⟩
          let v₁ : (subOfEdge s(a, b)).verts := ⟨b, by simp [subOfEdge, he_set]⟩
          have hadj_v : (subOfEdge s(a, b)).coe.Adj v₀ v₁ := by
            change (subOfEdge s(a, b)).Adj a b
            simp [subOfEdge, he_set]
          have hpair : ∀ z : (subOfEdge s(a, b)).verts, z = v₀ ∨ z = v₁ := fun z ↦ by
            have hz : z.1 ∈ s(a, b) := by simpa [subOfEdge, he_set] using z.2
            rcases Sym2.mem_iff.mp hz with h0 | h1
            · exact Or.inl (Subtype.ext h0)
            · exact Or.inr (Subtype.ext h1)
          have hpre : (subOfEdge s(a, b)).coe.Preconnected := fun z₁ z₂ ↦ by
            rcases hpair z₁ with rfl | rfl <;> rcases hpair z₂ with rfl | rfl
            · exact Reachable.refl _
            · exact hadj_v.reachable
            · exact hadj_v.symm.reachable
            · exact Reachable.refl _
          have hallC : ∀ z : (subOfEdge s(a, b)).verts, z ∈ C.supp := fun z ↦ by
            obtain ⟨w, hw⟩ := C.nonempty_supp
            exact ConnectedComponent.mem_supp_iff _ _ |>.mpr
              ((ConnectedComponent.eq.mpr (hpre z w)).trans hw)
          exact ⟨twoVertGraphIsoTop (y₀ := ⟨v₀, hallC v₀⟩) (y₁ := ⟨v₁, hallC v₁⟩) hadj_v
            fun z ↦ (hpair z.1).imp Subtype.ext Subtype.ext⟩
    · have he1 : e₁ ∈ G.edgeSet := mem_edgeFinset.mp he₁
      have he2 : e₂ ∈ G.edgeSet := mem_edgeFinset.mp he₂
      have hv := congrArg Subgraph.verts hEq
      simp only [subOfEdge, he1, he2, ↓reduceDIte] at hv
      exact Sym2.ext fun x ↦ Set.ext_iff.mp hv x
    · obtain ⟨_, _, e, he, hsub⟩ := hwt H hH
      exact ⟨e, Finset.mem_coe.mpr he, hsub⟩
  have hval : ∀ H ∈ sachsSubgraphs G 2,
      (-1 : R) ^ componentCount H.coe * (2 : R) ^ cycleCount H.coe = -1 := fun H hH ↦ by
    obtain ⟨h1, h0, _⟩ := hwt H hH
    rw [h1, h0]; norm_num
  rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard_eq, nsmul_eq_mul, mul_neg_one]

/-- Odd-indexed Sachs coefficients vanish on bipartite graphs: if $G$ is bipartite, $n$ is odd, and
$n \le |V(G)|$, then the coefficient of $X^{|V(G)| - n}$ in $\phi(G)$ is $0$. -/
theorem coeff_charpoly_adjMatrix_odd_of_isBipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (R : Type*) [CommRing R]
    (hG : G.IsBipartite) {n : ℕ} (hodd : Odd n) (hn : n ≤ Fintype.card V) :
    (G.adjMatrix R).charpoly.coeff (Fintype.card V - n) = 0 := by
  classical
  rw [coeff_charpoly_adjMatrix_sachs G R hn]
  have hempty : sachsSubgraphs G n = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro H hH
    have hHs := mem_sachsSubgraphs_iff.mp hH
    let _ : Fintype H.verts := Fintype.ofFinite H.verts
    let _ : Fintype H.coe.ConnectedComponent := Fintype.ofFinite H.coe.ConnectedComponent
    obtain ⟨cG⟩ := hG
    let cBool : G.Coloring Bool := G.recolorOfEquiv finTwoEquiv cG
    have heven_comp : ∀ C : H.coe.ConnectedComponent, Even (Fintype.card C.supp) := fun C ↦ by
      cases hHs.2 C with
      | inl hcyc =>
        obtain ⟨m, hm, ⟨φ⟩⟩ := hcyc
        rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        let hom : cycleGraph (k + 3) →g G :=
          H.hom.comp ((Embedding.induce C.supp).toHom.comp φ.symm.toHom)
        let cCyc : (cycleGraph (k + 3)).Coloring Bool := cBool.comp hom
        have hev := (cCyc.even_length_iff_congr (cycleGraph.cycle k)).mpr Iff.rfl
        simpa using hev
      | inr htop =>
        obtain ⟨φ⟩ := htop
        rw [Fintype.card_congr φ.toEquiv, Fintype.card_fin]
        exact ⟨1, rfl⟩
    have hn_eq : n = ∑ C : H.coe.ConnectedComponent, Fintype.card C.supp := by
      rw [← hHs.1, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card,
        Fintype.card_congr H.coe.verticesEquivSigmaConnectedComponent, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun C _ ↦ Fintype.card_congr (Equiv.refl _)
    have heven_sum : ∀ s : Finset H.coe.ConnectedComponent,
        Even (∑ C ∈ s, Fintype.card C.supp) := by
      intro s
      induction s using Finset.cons_induction_on with
      | empty => exact Even.zero
      | cons a t ha ih => rw [Finset.sum_cons]; exact (heven_comp a).add ih
    have heven_n : Even n := hn_eq ▸ heven_sum Finset.univ
    exact Nat.not_even_iff_odd.mpr hodd heven_n
  simp [hempty]

end Papers.arxiv_2506_06934
