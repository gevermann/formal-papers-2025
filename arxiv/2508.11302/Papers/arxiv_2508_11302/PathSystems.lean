module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshimi Egawa, Mikio Kano, Kenta Ozeki,
   "Spanning path-cycle systems with given end-vertices in regular graphs (full version)",
   arXiv:2508.11302 (v1), https://arxiv.org/abs/2508.11302v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Papers.arxiv_2508_11302.Defs

import PaperLib.Combinatorics.EdgeConnectivity.SpanningTreePacking
import PaperLib.Combinatorics.GraphFactor.AmahashiBlowup

/-!
# Path Systems in Edge-Connected Regular Graphs and Claw-Free Graphs

This module formalizes the three foundational path-system theorems from Section 1 of Yoshimi Egawa,
Mikio Kano, and Kenta Ozeki, *Spanning path-cycle systems with given end-vertices in regular graphs
(full version)* (`arXiv:2508.11302v1`), proved unconditionally in Lean with standard Lean axioms:

1. **Component-cut characterization of path systems** (Lu and Kano, 2020;
   `forall_hasPathSystem_iff_forall_componentsCard_le`,
   `forall_hasPathSystem_iff_forall_set_componentsCard_le`): a finite connected graph $G$ admits a
   path system with respect to every even-sized vertex subset $W \subseteq V(G)$ if and only if
   $\omega(G - S) \le |S| + 1$ for every proper subset $S \subsetneq V(G)$ (equivalently, for every
   subset $S \subseteq V(G)$). Sufficiency reduces via `hasPathSystem_iff_hasZeroHParityFactor` to
   the Tutte-type $(0, h)$-parity factor criterion on the variable-capacity Amahashi blow-up graph,
   while necessity constructs an explicit even endpoint set $W$ from $S$ together with $|S| + 2$
   representatives of distinct components of $G - S$.
2. **Path systems in $r$-edge-connected $r$-regular graphs** (Kaiser, 2008;
   `hasPathSystem_of_isEdgeConnected_of_isRegularOfDegree`): for $r \ge 2$, every finite
   $r$-edge-connected $r$-regular graph admits a path system with respect to every even-sized vertex
   subset $W$, proved by double-counting boundary edges between components of $G - S$ and $S$.
3. **Path systems in connected claw-free graphs** (Furuya and Kano, 2023;
   `hasPathSystem_of_connected_of_isClawFree`,
   `hasPathSystem_of_connected_of_isStarFree_three`): every finite connected claw-free graph admits
   a path system with respect to every even-sized vertex subset $W$, proved by showing that deleting
   a single vertex from a claw-free graph increases the component count by at most $1$.

## Main declarations

- `Papers.arxiv_2508_11302.forall_hasPathSystem_iff_forall_componentsCard_le`
- `Papers.arxiv_2508_11302.forall_hasPathSystem_iff_forall_set_componentsCard_le`
- `Papers.arxiv_2508_11302.hasPathSystem_of_isEdgeConnected_of_isRegularOfDegree`
- `Papers.arxiv_2508_11302.hasPathSystem_of_connected_of_isClawFree`
- `Papers.arxiv_2508_11302.hasPathSystem_of_connected_of_isStarFree_three`

## Source correspondence

- Section 1, Theorem 1 (`\label{thm-10}`, Kaiser 2008):
  `hasPathSystem_of_isEdgeConnected_of_isRegularOfDegree`.
- Section 1, Theorem 2 (`\label{thm-11}`, Furuya and Kano 2023):
  `hasPathSystem_of_connected_of_isClawFree`, `hasPathSystem_of_connected_of_isStarFree_three`.
- Section 1, Theorem 3 (`\label{thm-12}`, Lu and Kano 2020):
  `forall_hasPathSystem_iff_forall_componentsCard_le`,
  `forall_hasPathSystem_iff_forall_set_componentsCard_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2508_11302

/-! ### 1. Component-Cut Characterization of Path Systems (Lu and Kano, 2020) -/

private lemma sum_mod_two_eq {α : Type*} (s : Finset α) (f : α → ℕ) :
    (∑ x ∈ s, f x) % 2 = (∑ x ∈ s, f x % 2) % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod, ih]
    omega

private lemma sum_univ_pathCycleDegree_mod_two {V : Type*} [Fintype V] {W : Set V}
    (hW : Even W.ncard) :
    (∑ v : V, pathCycleDegree W v) % 2 = 0 := by
  classical
  let Wfin : Finset V := W.toFinset
  have hsplit : (∑ v : V, pathCycleDegree W v) =
      (∑ v ∈ Wfin, pathCycleDegree W v) + (∑ v ∈ Wfinᶜ, pathCycleDegree W v) :=
    (Finset.sum_add_sum_compl Wfin (pathCycleDegree W)).symm
  have h1 : ∑ v ∈ Wfin, pathCycleDegree W v = W.ncard := by
    have hmem : ∀ v ∈ Wfin, pathCycleDegree W v = 1 := fun v hv ↦
      pathCycleDegree_of_mem (Set.mem_toFinset.mp hv)
    rw [Finset.sum_congr rfl hmem, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Set.ncard_eq_toFinset_card' W).symm
  have h2 : ∑ v ∈ Wfinᶜ, pathCycleDegree W v = 2 * Wfinᶜ.card := by
    have hnot : ∀ v ∈ Wfinᶜ, pathCycleDegree W v = 2 := fun v hv ↦
      pathCycleDegree_of_notMem (by simpa [Wfin] using hv)
    rw [Finset.sum_congr rfl hnot, Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨k, hk⟩ := hW
  rw [hsplit, h1, h2, hk]
  omega

private lemma sum_compHSum_eq_sum_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (h : V → ℕ) (S : Finset V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent] :
    (∑ C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent, G.compHSum h C) =
      ∑ v ∈ Sᶜ, h v := by
  classical
  let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe
  let U := ((⊤ : G.Subgraph).deleteVerts (S : Set V)).verts
  have hcomp_sum : ∀ C : GS.ConnectedComponent,
      G.compHSum h C = ∑ u ∈ C.supp.toFinset, h u.1 := fun C ↦ G.compHSum_eq_sum h C
  simp_rw [hcomp_sum]
  have hpdisj :
      ((Finset.univ : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent).PairwiseDisjoint
        (fun C : GS.ConnectedComponent ↦ C.supp.toFinset) := by
    intro C₁ _ C₂ _ hne
    exact Set.disjoint_toFinset.mpr (GS.pairwise_disjoint_supp_connectedComponent hne)
  rw [← Finset.sum_biUnion hpdisj]
  have hbiU : Finset.univ.biUnion (fun C : GS.ConnectedComponent ↦ C.supp.toFinset) =
      (Finset.univ : Finset U) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset, iff_true]
    exact ⟨GS.connectedComponentMk u, rfl⟩
  rw [hbiU]
  let e : U ≃ {v : V // v ∈ Sᶜ} :=
    { toFun := fun u ↦ ⟨u.1, Finset.mem_compl.mpr u.2.2⟩
      invFun := fun v ↦ ⟨v.1, Set.mem_univ v.1, Finset.mem_compl.mp v.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← Finset.sum_coe_sort Sᶜ h]
  exact Fintype.sum_equiv e (fun u : U ↦ h u.1) (fun v : {v : V // v ∈ Sᶜ} ↦ h v.1) fun _ ↦ rfl

private lemma oddHComponentsCard_mod_two_eq_sum_compHSum {V : Type*} [Fintype V]
    (G : SimpleGraph V) (h : V → ℕ) (S : Set V)
    [Fintype ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent] :
    G.oddHComponentsCard h S % 2 =
      (∑ C : ((⊤ : G.Subgraph).deleteVerts S).coe.ConnectedComponent, G.compHSum h C) % 2 := by
  classical
  let GS := ((⊤ : G.Subgraph).deleteVerts S).coe
  let O : Finset GS.ConnectedComponent := (G.oddHComponents h S).toFinset
  have hcard : G.oddHComponentsCard h S = O.card := by
    rw [SimpleGraph.oddHComponentsCard_def]
    exact Set.ncard_eq_toFinset_card' _
  have hsplit : (∑ C : GS.ConnectedComponent, G.compHSum h C) =
      (∑ C ∈ O, G.compHSum h C) + (∑ C ∈ Oᶜ, G.compHSum h C) :=
    (Finset.sum_add_sum_compl O (G.compHSum h)).symm
  have hO : (∑ C ∈ O, G.compHSum h C) % 2 = O.card % 2 := by
    rw [sum_mod_two_eq]
    have h1 : ∀ C ∈ O, G.compHSum h C % 2 = 1 := fun C hC ↦ by
      have hodd : Odd (G.compHSum h C) := (G.mem_oddHComponents_iff h S C).mp
        (Set.mem_toFinset.mp hC)
      exact Nat.odd_iff.mp hodd
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
  have hOc : (∑ C ∈ Oᶜ, G.compHSum h C) % 2 = 0 := by
    rw [sum_mod_two_eq]
    have h0 : ∀ C ∈ Oᶜ, G.compHSum h C % 2 = 0 := fun C hC ↦ by
      have hnot : ¬ Odd (G.compHSum h C) := fun hodd ↦
        (Finset.mem_compl.mp hC) (Set.mem_toFinset.mpr ((G.mem_oddHComponents_iff h S C).mpr hodd))
      exact Nat.not_odd_iff.mp hnot
    rw [Finset.sum_congr rfl h0, Finset.sum_const, smul_eq_mul, mul_zero, Nat.zero_mod]
  rw [hcard, hsplit, Nat.add_mod, hO, hOc]
  omega

private lemma reachable_deleteVerts_of_support_disjoint {V : Type*} {G : SimpleGraph V}
    {S : Set V} {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∉ S) :
    ((⊤ : G.Subgraph).deleteVerts S).coe.Reachable
      ⟨a, Set.mem_univ a, hq a q.start_mem_support⟩
      ⟨b, Set.mem_univ b, hq b q.end_mem_support⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a m b hadj rest ih =>
    have ha : a ∉ S := hq a (by simp)
    have hm : m ∉ S := hq m (by simp)
    have hadj' : ((⊤ : G.Subgraph).deleteVerts S).coe.Adj
        ⟨a, Set.mem_univ a, ha⟩ ⟨m, Set.mem_univ m, hm⟩ := by
      change ((⊤ : G.Subgraph).deleteVerts S).Adj a m
      rw [SimpleGraph.Subgraph.deleteVerts_adj]
      exact ⟨Set.mem_univ a, ha, Set.mem_univ m, hm, hadj⟩
    exact hadj'.reachable.trans (ih fun z hz ↦ hq z (by simp [hz]))

private lemma componentsCard_le_of_forall_hasPathSystem {V : Type*} [Finite V] {G : SimpleGraph V}
    (hlhs : ∀ W : Set V, Even W.ncard → HasPathSystem G W) (S : Set V) :
    G.componentsCard S ≤ S.ncard + 1 := by
  by_contra! hgt
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let GS := ((⊤ : G.Subgraph).deleteVerts S).coe
  let _ : Fintype GS.ConnectedComponent := Fintype.ofFinite GS.ConnectedComponent
  let k : ℕ := S.ncard
  have hge : k + 2 ≤ Fintype.card GS.ConnectedComponent := by
    have hcard : G.componentsCard S = Fintype.card GS.ConnectedComponent := by
      rw [G.componentsCard_eq_natCard_deleteVerts S, Nat.card_eq_fintype_card]
    omega
  let eComp := (Fintype.equivFin GS.ConnectedComponent).symm
  let c : Fin (k + 2) → GS.ConnectedComponent := fun r ↦ eComp ⟨r.1, by omega⟩
  have hc_inj : Function.Injective c := by
    intro r₁ r₂ hr
    have hmk := eComp.injective hr
    exact Fin.ext (Fin.mk.inj hmk)
  choose w hw using fun r : Fin (k + 2) ↦ (c r).nonempty_supp
  let x : Fin (k + 2) → V := fun r ↦ (w r).1
  have hx_notS : ∀ r, x r ∉ S := fun r ↦ (w r).2.2
  have hx_inj : Function.Injective x := by
    intro r₁ r₂ hEq
    have hw_eq : w r₁ = w r₂ := Subtype.ext hEq
    have hc_eq : c r₁ = c r₂ :=
      SimpleGraph.ConnectedComponent.eq_of_common_vertex (hw r₁) (hw_eq ▸ hw r₂)
    exact hc_inj hc_eq
  let Tfin : Finset V := Finset.univ.image x
  have hTcoe : (Tfin : Set V) = Set.range x := by simp [Tfin]
  have hTcard : (Set.range x).ncard = k + 2 := by
    rw [← hTcoe, Set.ncard_coe_finset, Finset.card_image_of_injective _ hx_inj, Finset.card_univ,
      Fintype.card_fin]
  have hdisjST : Disjoint S (Set.range x) :=
    Set.disjoint_left.mpr fun z hzS ⟨r, hzr⟩ ↦ hx_notS r (hzr ▸ hzS)
  let W : Set V := S ∪ Set.range x
  have hWcard : W.ncard = 2 * (k + 1) := by
    have hunion := Set.ncard_union_eq hdisjST (Set.toFinite S) (Set.toFinite (Set.range x))
    change W.ncard = k + (Set.range x).ncard at hunion
    omega
  obtain ⟨m, u, v, P, hne, hW, hdisjP⟩ := hlhs W ⟨k + 1, by omega⟩
  have hxW : ∀ r, x r ∈ ⋃ i, ({u i, v i} : Set V) := fun r ↦ by
    rw [hW]
    exact Or.inr ⟨r, rfl⟩
  choose idx hidx using fun r ↦ Set.mem_iUnion.mp (hxW r)
  have hidx_or : ∀ r, x r = u (idx r) ∨ x r = v (idx r) := fun r ↦ by
    simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hidx r
  let other : Fin (k + 2) → V := fun r ↦ if x r = u (idx r) then v (idx r) else u (idx r)
  have hpair : ∀ r, ({x r, other r} : Set V) = {u (idx r), v (idx r)} := fun r ↦ by
    rcases hidx_or r with hxu | hxv
    · simp [other, hxu]
    · have hne_uv : x r ≠ u (idx r) := by
        rw [hxv]
        exact (hne (idx r)).symm
      have hoth : other r = u (idx r) := by simp [other, hne_uv]
      rw [hoth, hxv, Set.pair_comm]
  have hother_ne : ∀ r, other r ≠ x r := fun r ↦ by
    rcases hidx_or r with hxu | hxv
    · simp only [other, hxu, ↓reduceIte]
      exact (hne (idx r)).symm
    · have hne_uv : x r ≠ u (idx r) := hxv ▸ (hne (idx r)).symm
      simp only [other, hne_uv, ↓reduceIte]
      exact hxv ▸ hne (idx r)
  have hother_mem_S : ∀ r, other r ∈ S := by
    intro r
    by_contra hnotS
    have hother_W : other r ∈ W := by
      rw [← hW, Set.mem_iUnion]
      refine ⟨idx r, ?_⟩
      rw [← hpair r]
      exact Or.inr rfl
    rcases hother_W with hS | ⟨r', hr'⟩
    · exact hnotS hS
    · have hrr' : r' ≠ r := fun heq ↦ hother_ne r (hr'.symm.trans (congrArg x heq))
      let p := (P (idx r)).1
      have hp_notS : ∀ z ∈ p.support, z ∉ S := by
        intro z hz
        by_cases hzu : z = u (idx r)
        · have hz_pair : z = x r ∨ z = other r := by
            have hmem : z ∈ ({x r, other r} : Set V) := by rw [hpair r]; exact Or.inl hzu
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
          rcases hz_pair with rfl | rfl
          · exact hx_notS r
          · exact hnotS
        · by_cases hzv : z = v (idx r)
          · have hz_pair : z = x r ∨ z = other r := by
              have hmem : z ∈ ({x r, other r} : Set V) := by rw [hpair r]; exact Or.inr hzv
              simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hmem
            rcases hz_pair with rfl | rfl
            · exact hx_notS r
            · exact hnotS
          · have hz_notW := notMem_of_mem_support_of_ne_endpoints hW hdisjP hz hzu hzv
            exact fun hzS ↦ hz_notW (Or.inl hzS)
      have hreach_uv := reachable_deleteVerts_of_support_disjoint p hp_notS
      have hreach_w : GS.Reachable (w r) (w r') := by
        rcases hidx_or r with hxu | hxv
        · have hxr' : x r' = v (idx r) := by
            simpa [other, hxu] using hr'
          have hw_u : w r = ⟨u (idx r), Set.mem_univ _, hp_notS _ p.start_mem_support⟩ :=
            Subtype.ext hxu
          have hw_v : w r' = ⟨v (idx r), Set.mem_univ _, hp_notS _ p.end_mem_support⟩ :=
            Subtype.ext hxr'
          rw [hw_u, hw_v]
          exact hreach_uv
        · have hne_uv : x r ≠ u (idx r) := hxv ▸ (hne (idx r)).symm
          have hxr' : x r' = u (idx r) := by
            simpa [other, hne_uv] using hr'
          have hw_v : w r = ⟨v (idx r), Set.mem_univ _, hp_notS _ p.end_mem_support⟩ :=
            Subtype.ext hxv
          have hw_u : w r' = ⟨u (idx r), Set.mem_univ _, hp_notS _ p.start_mem_support⟩ :=
            Subtype.ext hxr'
          rw [hw_v, hw_u]
          exact hreach_uv.symm
      have hc_r : GS.connectedComponentMk (w r) = c r :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff (c r) (w r)).mp (hw r)
      have hc_r' : GS.connectedComponentMk (w r') = c r' :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff (c r') (w r')).mp (hw r')
      have hc_eq : c r = c r' :=
        hc_r.symm.trans ((SimpleGraph.ConnectedComponent.sound hreach_w).trans hc_r')
      exact hrr' (hc_inj hc_eq).symm
  have hother_supp : ∀ r, other r ∈ (P (idx r)).1.support := fun r ↦ by
    have hmem : other r = u (idx r) ∨ other r = v (idx r) := by
      have hm : other r ∈ ({u (idx r), v (idx r)} : Set V) := by rw [← hpair r]; exact Or.inr rfl
      simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
    rcases hmem with hu | hv
    · rw [hu]; exact (P (idx r)).1.start_mem_support
    · rw [hv]; exact (P (idx r)).1.end_mem_support
  have hother_inj : Function.Injective other := by
    intro r₁ r₂ hEq
    have hidx_eq : idx r₁ = idx r₂ := by
      by_contra hne_idx
      have hsupp₂ : other r₁ ∈ (P (idx r₂)).1.support := by
        rw [hEq]; exact hother_supp r₂
      exact Set.disjoint_left.mp (hdisjP hne_idx) (hother_supp r₁) hsupp₂
    have hp₁ := hpair r₁
    have hp₂ := hpair r₂
    rw [← hidx_eq, ← hEq] at hp₂
    have hx_eq : x r₁ = x r₂ := by
      have hmem₁ : x r₁ = x r₂ ∨ x r₁ = other r₁ := by
        have hm : x r₁ ∈ ({x r₂, other r₁} : Set V) := by rw [hp₂, ← hp₁]; exact Or.inl rfl
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hm
      rcases hmem₁ with h1 | h2
      · exact h1
      · exact False.elim (hother_ne r₁ h2.symm)
    exact hx_inj hx_eq
  let f : Fin (k + 2) → S := fun r ↦ ⟨other r, hother_mem_S r⟩
  have hf_inj : Function.Injective f := fun r₁ r₂ hf ↦ hother_inj (congrArg Subtype.val hf)
  have hcard_le : Nat.card (Fin (k + 2)) ≤ Nat.card S := Nat.card_le_card_of_injective f hf_inj
  rw [Nat.card_fin, Nat.card_coe_set_eq] at hcard_le
  change k + 2 ≤ k at hcard_le
  omega

/-- Lu and Kano (2020): a finite connected graph `G` admits a path system with respect to every
even-cardinality vertex subset `W` if and only if deleting any proper vertex subset `S ⊂ Set.univ`
leaves at most `S.ncard + 1` connected components. -/
theorem forall_hasPathSystem_iff_forall_componentsCard_le
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    (∀ W : Set V, Even W.ncard → HasPathSystem G W) ↔
      ∀ S : Set V, S ⊂ Set.univ → G.componentsCard S ≤ S.ncard + 1 := by
  constructor
  · exact fun hlhs S _ ↦ componentsCard_le_of_forall_hasPathSystem hlhs S
  · intro hrhs W hW
    rw [hasPathSystem_iff_hasZeroHParityFactor]
    classical
    let _ : Fintype V := Fintype.ofFinite V
    refine SimpleGraph.hasZeroHParityFactor_of_forall_finset_oddHComponentsCard_le fun S ↦ ?_
    let _ : Fintype ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent :=
      Fintype.ofFinite _
    have htot_even : (∑ v : V, pathCycleDegree W v) % 2 = 0 := sum_univ_pathCycleDegree_mod_two hW
    have htot_split : (∑ v : V, pathCycleDegree W v) = (∑ v ∈ S, pathCycleDegree W v) +
        ∑ C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
          G.compHSum (pathCycleDegree W) C := by
      rw [sum_compHSum_eq_sum_compl G (pathCycleDegree W) S]
      exact (Finset.sum_add_sum_compl S (pathCycleDegree W)).symm
    have hmod_eq : G.oddHComponentsCard (pathCycleDegree W) (S : Set V) % 2 =
        (∑ v ∈ S, pathCycleDegree W v) % 2 := by
      rw [oddHComponentsCard_mod_two_eq_sum_compHSum G (pathCycleDegree W) (S : Set V)]
      have h1 : ((∑ v ∈ S, pathCycleDegree W v) +
          ∑ C : ((⊤ : G.Subgraph).deleteVerts (S : Set V)).coe.ConnectedComponent,
            G.compHSum (pathCycleDegree W) C) % 2 = 0 := by
        rw [← htot_split]; exact htot_even
      omega
    by_cases hS_empty : S = ∅
    · subst hS_empty
      have hle1 : G.oddHComponentsCard (pathCycleDegree W) ((∅ : Finset V) : Set V) ≤ 1 := by
        calc
          G.oddHComponentsCard (pathCycleDegree W) ((∅ : Finset V) : Set V)
            ≤ G.componentsCard ((∅ : Finset V) : Set V) :=
              G.oddHComponentsCard_le_componentsCard _ _
          _ = 1 := by
              rw [Finset.coe_empty]
              exact G.componentsCard_empty_of_connected hconn
      simp only [Finset.sum_empty, Nat.zero_mod] at hmod_eq ⊢
      omega
    · by_cases hS_univ : S = Finset.univ
      · subst hS_univ
        simp
      · have hssub : (S : Set V) ⊂ Set.univ := by
          rw [Set.ssubset_univ_iff]
          exact fun hcoe ↦ hS_univ (Finset.coe_eq_univ.mp hcoe)
        have hcomp_le :
            G.oddHComponentsCard (pathCycleDegree W) (S : Set V) ≤ S.card + 1 := by
          calc
            G.oddHComponentsCard (pathCycleDegree W) (S : Set V)
              ≤ G.componentsCard (S : Set V) :=
                G.oddHComponentsCard_le_componentsCard _ (S : Set V)
            _ ≤ (S : Set V).ncard + 1 := hrhs (S : Set V) hssub
            _ = S.card + 1 := by rw [Set.ncard_coe_finset]
        have hcard_le_sum : S.card ≤ ∑ v ∈ S, pathCycleDegree W v := by
          calc
            S.card = ∑ _v ∈ S, 1 := by simp
            _ ≤ ∑ v ∈ S, pathCycleDegree W v :=
                Finset.sum_le_sum fun v _ ↦ one_le_pathCycleDegree W v
        omega

/-- Unrestricted-subset form of Lu and Kano's path-system characterization (2020): a finite
connected graph `G` admits a path system with respect to every even-cardinality vertex subset `W` if
and only if `G.componentsCard S ≤ S.ncard + 1` for every vertex subset `S : Set V`. -/
theorem forall_hasPathSystem_iff_forall_set_componentsCard_le
    {V : Type*} [Finite V] {G : SimpleGraph V} (hconn : G.Connected) :
    (∀ W : Set V, Even W.ncard → HasPathSystem G W) ↔
      ∀ S : Set V, G.componentsCard S ≤ S.ncard + 1 := by
  rw [forall_hasPathSystem_iff_forall_componentsCard_le hconn]
  refine ⟨fun h S ↦ ?_, fun h S _ ↦ h S⟩
  by_cases hS : S = Set.univ
  · subst hS
    simp
  · exact h S (Set.ssubset_univ_iff.mpr hS)

/-! ### 2. Path Systems in Edge-Connected Regular Graphs (Kaiser, 2008) -/

private lemma hasPathSystem_of_isEdgeConnected_of_ncard_neighborSet_eq
    {V : Type*} [Finite V] {G : SimpleGraph V} {r : ℕ} (hr : 2 ≤ r)
    (hconn : G.IsEdgeConnected r) (hreg : ∀ v : V, (G.neighborSet v).ncard = r)
    {W : Set V} (hW : Even W.ncard) :
    HasPathSystem G W := by
  rcases isEmpty_or_nonempty V with hE | hNE
  · rw [Set.eq_empty_of_isEmpty W]
    exact hasPathSystem_empty G
  · have hGconn : G.Connected := hconn.connected (Nat.cast_ne_zero.mpr (by omega))
    refine (forall_hasPathSystem_iff_forall_componentsCard_le hGconn).mpr (fun S _ ↦ ?_) W hW
    by_cases hS_empty : S = ∅
    · subst hS_empty
      rw [G.componentsCard_empty_of_connected hGconn]
      omega
    · classical
      let _ : Fintype V := Fintype.ofFinite V
      have hdeg : ∀ v : V, G.degree v = r := fun v ↦ by
        rw [← G.ncard_neighborSet, hreg v]
      let Sfin : Finset V := S.toFinset
      have hSfin_ne : Sfin.Nonempty := by
        obtain ⟨s₀, hs₀⟩ := Set.nonempty_iff_ne_empty.mpr hS_empty
        exact ⟨s₀, Set.mem_toFinset.mpr hs₀⟩
      let GS := ((⊤ : G.Subgraph).deleteVerts S).coe
      let _ : Fintype GS.ConnectedComponent := Fintype.ofFinite GS.ConnectedComponent
      let K : GS.ConnectedComponent → Finset V :=
        fun C ↦ C.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩
      have hmemK : ∀ (C : GS.ConnectedComponent) (v : V),
          v ∈ K C ↔ ∃ u ∈ C.supp, u.1 = v := by
        intro C v
        simp only [K, Finset.mem_map, Set.mem_toFinset, Function.Embedding.coeFn_mk]
      have hK_notS : ∀ C v, v ∈ K C → v ∉ S := by
        intro C v hv
        obtain ⟨u, _, rfl⟩ := (hmemK C v).mp hv
        exact u.2.2
      have hK_ne : ∀ C : GS.ConnectedComponent, (K C).Nonempty := fun C ↦ by
        obtain ⟨u, hu⟩ := C.nonempty_supp
        exact ⟨u.1, (hmemK C u.1).mpr ⟨u, hu, rfl⟩⟩
      have hKc_ne : ∀ C : GS.ConnectedComponent, (K C)ᶜ.Nonempty := fun C ↦ by
        obtain ⟨s₀, hs₀⟩ := hSfin_ne
        exact ⟨s₀, Finset.mem_compl.mpr fun hsK ↦ hK_notS C s₀ hsK (Set.mem_toFinset.mp hs₀)⟩
      have hbd_ext_mem_S : ∀ (C : GS.ConnectedComponent) {x y : V},
          G.Adj x y → x ∈ K C → y ∉ K C → y ∈ S := by
        intro C x y hxy hxK hyK
        by_contra hyS
        obtain ⟨u, huC, rfl⟩ := (hmemK C x).mp hxK
        let yv : ((⊤ : G.Subgraph).deleteVerts S).verts := ⟨y, Set.mem_univ y, hyS⟩
        have hadj_GS : GS.Adj u yv := by
          change ((⊤ : G.Subgraph).deleteVerts S).Adj u.1 y
          rw [SimpleGraph.Subgraph.deleteVerts_adj]
          exact ⟨Set.mem_univ u.1, u.2.2, Set.mem_univ y, hyS, hxy⟩
        have hyvC : yv ∈ C.supp := by
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huC ⊢
          exact (SimpleGraph.ConnectedComponent.sound hadj_GS.reachable).symm.trans huC
        exact hyK ((hmemK C y).mpr ⟨yv, hyvC, rfl⟩)
      have hpdisj :
          ((Finset.univ : Finset GS.ConnectedComponent) :
            Set GS.ConnectedComponent).PairwiseDisjoint
              (fun C ↦ G.edgeBoundaryFinset (K C)) := by
        intro C₁ _ C₂ _ hne
        change Disjoint (G.edgeBoundaryFinset (K C₁)) (G.edgeBoundaryFinset (K C₂))
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        induction e using Sym2.inductionOn with
        | _ x y =>
          obtain ⟨hxy, (⟨hx₁, hy₁⟩ | ⟨hy₁, hx₁⟩)⟩ :=
            SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he₁
          · have hyS : y ∈ S := hbd_ext_mem_S C₁ hxy hx₁ hy₁
            obtain ⟨_, (⟨hx₂, _⟩ | ⟨hy₂, _⟩)⟩ :=
              SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he₂
            · obtain ⟨u₁, hu₁, heq₁⟩ := (hmemK C₁ x).mp hx₁
              obtain ⟨u₂, hu₂, heq₂⟩ := (hmemK C₂ x).mp hx₂
              have hu_eq : u₁ = u₂ := Subtype.ext (heq₁.trans heq₂.symm)
              exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hu₁ (hu_eq ▸ hu₂))
            · exact hK_notS C₂ y hy₂ hyS
          · have hxS : x ∈ S := hbd_ext_mem_S C₁ hxy.symm hy₁ hx₁
            obtain ⟨_, (⟨hx₂, _⟩ | ⟨hy₂, _⟩)⟩ :=
              SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp he₂
            · exact hK_notS C₂ x hx₂ hxS
            · obtain ⟨u₁, hu₁, heq₁⟩ := (hmemK C₁ y).mp hy₁
              obtain ⟨u₂, hu₂, heq₂⟩ := (hmemK C₂ y).mp hy₂
              have hu_eq : u₁ = u₂ := Subtype.ext (heq₁.trans heq₂.symm)
              exact hne (SimpleGraph.ConnectedComponent.eq_of_common_vertex hu₁ (hu_eq ▸ hu₂))
      have hsub_inc : Finset.univ.biUnion (fun C ↦ G.edgeBoundaryFinset (K C)) ⊆
          Sfin.biUnion (fun s ↦ G.incidenceFinset s) := by
        intro e he
        obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
        induction e using Sym2.inductionOn with
        | _ x y =>
          obtain ⟨hxy, (⟨hx, hy⟩ | ⟨hy, hx⟩)⟩ :=
            SimpleGraph.sym2_mem_edgeBoundaryFinset_iff.mp heC
          · have hyS : y ∈ Sfin := Set.mem_toFinset.mpr (hbd_ext_mem_S C hxy hx hy)
            refine Finset.mem_biUnion.mpr ⟨y, hyS, ?_⟩
            rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
            exact ⟨hxy, Or.inr rfl⟩
          · have hxS : x ∈ Sfin := Set.mem_toFinset.mpr (hbd_ext_mem_S C hxy.symm hy hx)
            refine Finset.mem_biUnion.mpr ⟨x, hxS, ?_⟩
            rw [SimpleGraph.mem_incidenceFinset, SimpleGraph.mk'_mem_incidenceSet_iff]
            exact ⟨hxy, Or.inl rfl⟩
      have hmul_le : r * Fintype.card GS.ConnectedComponent ≤ r * Sfin.card := by
        calc
          r * Fintype.card GS.ConnectedComponent
            = ∑ _C : GS.ConnectedComponent, r := by simp [mul_comm]
          _ ≤ ∑ C : GS.ConnectedComponent, (G.edgeBoundaryFinset (K C)).card :=
              Finset.sum_le_sum fun C _ ↦ hconn.le_card_edgeBoundaryFinset (hK_ne C) (hKc_ne C)
          _ = (Finset.univ.biUnion (fun C ↦ G.edgeBoundaryFinset (K C))).card :=
              (Finset.card_biUnion hpdisj).symm
          _ ≤ (Sfin.biUnion (fun s ↦ G.incidenceFinset s)).card := Finset.card_le_card hsub_inc
          _ ≤ ∑ s ∈ Sfin, (G.incidenceFinset s).card := Finset.card_biUnion_le
          _ = ∑ s ∈ Sfin, G.degree s := by simp
          _ = r * Sfin.card := by simp [hdeg, mul_comm]
      have hcomp_le : Fintype.card GS.ConnectedComponent ≤ Sfin.card :=
        Nat.le_of_mul_le_mul_left hmul_le (by omega)
      have hcomp_eq : G.componentsCard S = Fintype.card GS.ConnectedComponent := by
        rw [G.componentsCard_eq_natCard_deleteVerts S, Nat.card_eq_fintype_card]
      have hScard_eq : S.ncard = Sfin.card := Set.ncard_eq_toFinset_card' S
      omega

/-- Kaiser (2008): for every integer `r ≥ 2`, every finite `r`-edge-connected `r`-regular graph `G`
admits a path system with respect to every even-cardinality vertex subset `W`. -/
theorem hasPathSystem_of_isEdgeConnected_of_isRegularOfDegree
    {V : Type*} [Finite V] {G : SimpleGraph V} [G.LocallyFinite] {r : ℕ} (hr : 2 ≤ r)
    (hconn : G.IsEdgeConnected r) (hreg : G.IsRegularOfDegree r)
    {W : Set V} (hW : Even W.ncard) :
    HasPathSystem G W :=
  hasPathSystem_of_isEdgeConnected_of_ncard_neighborSet_eq hr hconn
    (fun v ↦ (G.ncard_neighborSet v).trans (hreg v)) hW

/-! ### 3. Path Systems in Connected Claw-Free Graphs (Furuya and Kano, 2023) -/

private lemma reachable_induce_insert_compl_of_walk {V : Type*} {G : SimpleGraph V}
    {S : Set V} {x : V} {a b : (Sᶜ : Set V)}
    (q : (G.induce Sᶜ).Walk a b) (hq : ∀ u ∈ q.support, u.1 ≠ x) :
    (G.induce (insert x S)ᶜ).Reachable
      ⟨a.1, fun ha ↦ (Set.mem_insert_iff.mp ha).elim (hq a q.start_mem_support) a.2⟩
      ⟨b.1, fun hb ↦ (Set.mem_insert_iff.mp hb).elim (hq b q.end_mem_support) b.2⟩ := by
  induction q with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons a m b hadj rest ih =>
    have ha_not : a.1 ∉ insert x S :=
      fun ha ↦ (Set.mem_insert_iff.mp ha).elim (hq a (by simp)) a.2
    have hm_not : m.1 ∉ insert x S :=
      fun hm ↦ (Set.mem_insert_iff.mp hm).elim (hq m (by simp)) m.2
    have hadj' : (G.induce (insert x S)ᶜ).Adj ⟨a.1, ha_not⟩ ⟨m.1, hm_not⟩ := hadj
    exact hadj'.reachable.trans (ih fun u hu ↦ hq u (by simp [hu]))

private lemma exists_adj_neighbor_of_path_from_x {V : Type*} {G : SimpleGraph V}
    {S : Set V} {x : V} {a z : (Sᶜ : Set V)}
    (p : (G.induce Sᶜ).Walk a z) (hp : p.IsPath) (ha : a.1 = x) (hz : z.1 ≠ x) :
    ∃ y : ((insert x S)ᶜ : Set V), G.Adj x y.1 ∧
      (G.induce (insert x S)ᶜ).Reachable y
        ⟨z.1, fun h ↦ (Set.mem_insert_iff.mp h).elim hz z.2⟩ := by
  cases p with
  | nil => exact False.elim (hz ha)
  | @cons a w z hadj rest =>
    have hadjG : G.Adj x w.1 := ha ▸ (hadj : G.Adj a.1 w.1)
    have hwx : w.1 ≠ x := hadjG.ne.symm
    have hw_not_ins : w.1 ∉ insert x S :=
      fun hw ↦ (Set.mem_insert_iff.mp hw).elim hwx w.2
    let y : ((insert x S)ᶜ : Set V) := ⟨w.1, hw_not_ins⟩
    have ha_not_rest : a ∉ rest.support := (List.nodup_cons.mp hp.support_nodup).1
    have hrest_ne_x : ∀ u ∈ rest.support, u.1 ≠ x := by
      intro u hu hux
      exact ha_not_rest (Subtype.ext (hux.trans ha.symm) ▸ hu)
    exact ⟨y, hadjG, reachable_induce_insert_compl_of_walk rest hrest_ne_x⟩

private lemma componentsCard_insert_le_of_isClawFree {V : Type*} [Finite V] {G : SimpleGraph V}
    (hclaw : G.IsClawFree) (S : Set V) (x : V) (hx : x ∉ S) :
    G.componentsCard (insert x S) ≤ G.componentsCard S + 1 := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (G.induce (insert x S)ᶜ).ConnectedComponent := Fintype.ofFinite _
  let _ : Fintype (G.induce Sᶜ).ConnectedComponent := Fintype.ofFinite _
  let ι : G.induce (insert x S)ᶜ →g G.induce Sᶜ :=
    { toFun := fun u ↦ ⟨u.1, fun huS ↦ u.2 (Set.mem_insert_of_mem x huS)⟩
      map_rel' := fun hadj ↦ hadj }
  let π : (G.induce (insert x S)ᶜ).ConnectedComponent → (G.induce Sᶜ).ConnectedComponent :=
    SimpleGraph.ConnectedComponent.map ι
  let x₀ : (Sᶜ : Set V) := ⟨x, hx⟩
  let K₀ : (G.induce Sᶜ).ConnectedComponent := (G.induce Sᶜ).connectedComponentMk x₀
  let F₀ : Finset (G.induce (insert x S)ᶜ).ConnectedComponent :=
    Finset.univ.filter fun D ↦ π D = K₀
  let F₁ : Finset (G.induce (insert x S)ᶜ).ConnectedComponent :=
    Finset.univ.filter fun D ↦ π D ≠ K₀
  have hsum_F : F₀.card + F₁.card = Fintype.card (G.induce (insert x S)ᶜ).ConnectedComponent := by
    have hdisj : Disjoint F₀ F₁ := Finset.disjoint_filter.mpr fun _ _ h₁ h₂ ↦ h₂ h₁
    have hunion : F₀ ∪ F₁ = Finset.univ := by
      ext D
      simp only [F₀, F₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact em (π D = K₀)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ]
  have hinj_F₁ :
      Set.InjOn π (F₁ : Set (G.induce (insert x S)ᶜ).ConnectedComponent) := by
    have hstep : ∀ (D₁ D₂ : (G.induce (insert x S)ᶜ).ConnectedComponent),
        π D₁ ≠ K₀ → π D₁ = π D₂ → D₁ = D₂ := by
      refine SimpleGraph.ConnectedComponent.ind fun a₁ ↦
        SimpleGraph.ConnectedComponent.ind fun a₂ hne_K₀ hπ_eq ↦ ?_
      simp only [π, SimpleGraph.ConnectedComponent.map_mk] at hne_K₀ hπ_eq
      obtain ⟨q⟩ := SimpleGraph.ConnectedComponent.exact hπ_eq
      have hq_ne_x : ∀ u ∈ q.support, u.1 ≠ x := by
        intro u hu hux
        have hu_eq : u = x₀ := Subtype.ext hux
        have hreach_x : (G.induce Sᶜ).Reachable (ι a₁) x₀ :=
          q.reachable_of_mem_support q.start_mem_support (hu_eq ▸ hu)
        exact hne_K₀ (SimpleGraph.ConnectedComponent.sound hreach_x)
      exact SimpleGraph.ConnectedComponent.sound (reachable_induce_insert_compl_of_walk q hq_ne_x)
    exact fun D₁ hD₁ D₂ _ hπ_eq ↦ hstep D₁ D₂ (Finset.mem_filter.mp hD₁).2 hπ_eq
  have hmaps_F₁ : Set.MapsTo π (F₁ : Set (G.induce (insert x S)ᶜ).ConnectedComponent)
      (Finset.univ.erase K₀ : Finset (G.induce Sᶜ).ConnectedComponent) := by
    intro D hD
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hD).2, Finset.mem_univ _⟩
  have hF₁_le : F₁.card ≤ (Finset.univ.erase K₀).card :=
    Finset.card_le_card_of_injOn π hmaps_F₁ hinj_F₁
  have herase_K₀ : (Finset.univ.erase K₀).card + 1 =
      Fintype.card (G.induce Sᶜ).ConnectedComponent :=
    Finset.card_erase_add_one (Finset.mem_univ K₀)
  have hF₀_le : F₀.card ≤ 2 := by
    by_contra! hlt
    obtain ⟨T, hTF₀, hT3⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
    let eT : Fin 3 ≃ T := (T.equivFinOfCardEq hT3).symm
    let D : Fin 3 → (G.induce (insert x S)ᶜ).ConnectedComponent := fun j ↦ (eT j).1
    have hD_inj : Function.Injective D :=
      fun j₁ j₂ hEq ↦ eT.injective (Subtype.ext hEq)
    have hD_K₀ : ∀ j : Fin 3, π (D j) = K₀ :=
      fun j ↦ (Finset.mem_filter.mp (hTF₀ (eT j).2)).2
    have hex_nbr :
        ∀ j : Fin 3, ∃ y : ((insert x S)ᶜ : Set V), G.Adj x y.1 ∧ y ∈ (D j).supp := by
      intro j
      obtain ⟨z, hz⟩ := (D j).nonempty_supp
      have hDj_eq : (G.induce (insert x S)ᶜ).connectedComponentMk z = D j :=
        (SimpleGraph.ConnectedComponent.mem_supp_iff (D j) z).mp hz
      have hπz : (G.induce Sᶜ).connectedComponentMk (ι z) = K₀ := by
        have hmap : π ((G.induce (insert x S)ᶜ).connectedComponentMk z) = K₀ := by
          rw [hDj_eq]; exact hD_K₀ j
        simpa only [π, SimpleGraph.ConnectedComponent.map_mk] using hmap
      obtain ⟨p, hp⟩ := (SimpleGraph.ConnectedComponent.exact hπz.symm).exists_isPath
      have hzx : (ι z).1 ≠ x := fun hEq ↦ z.2 (Set.mem_insert_iff.mpr (Or.inl hEq))
      obtain ⟨y, hadjG, hreach⟩ := exists_adj_neighbor_of_path_from_x p hp rfl hzx
      have hy_supp : y ∈ (D j).supp := by
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff, ← hDj_eq]
        exact SimpleGraph.ConnectedComponent.sound hreach
      exact ⟨y, hadjG, hy_supp⟩
    choose y hy_adj hy_supp using hex_nbr
    have hy_inj : Function.Injective (fun j : Fin 3 ↦ (y j).1) := by
      intro j₁ j₂ hEq
      have hy_eq : y j₁ = y j₂ := Subtype.ext hEq
      exact hD_inj (SimpleGraph.ConnectedComponent.eq_of_common_vertex
        (hy_supp j₁) (hy_eq ▸ hy_supp j₂))
    let t : Finset V := Finset.univ.map ⟨fun j : Fin 3 ↦ (y j).1, hy_inj⟩
    have ht_sub : (t : Set V) ⊆ G.neighborSet x := by
      intro v hv
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hv
      exact hy_adj j
    have ht_ind : G.IsIndepSet (t : Set V) := by
      intro v₁ hv₁ v₂ hv₂ _ hadj
      obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.mp hv₁
      obtain ⟨j₂, -, rfl⟩ := Finset.mem_map.mp hv₂
      have hadj_H' : (G.induce (insert x S)ᶜ).Adj (y j₁) (y j₂) := hadj
      have hD_eq : D j₁ = D j₂ := by
        have hc₁ := (SimpleGraph.ConnectedComponent.mem_supp_iff (D j₁) (y j₁)).mp (hy_supp j₁)
        have hc₂ := (SimpleGraph.ConnectedComponent.mem_supp_iff (D j₂) (y j₂)).mp (hy_supp j₂)
        exact hc₁.symm.trans ((SimpleGraph.ConnectedComponent.sound hadj_H'.reachable).trans hc₂)
      have hj_eq : j₁ = j₂ := hD_inj hD_eq
      subst hj_eq
      exact hadj.ne rfl
    have ht_nind : G.IsNIndepSet 3 t :=
      (G.isNIndepSet_iff 3 t).mpr ⟨ht_ind, by simp [t]⟩
    exact hclaw x ht_sub ht_nind
  rw [G.componentsCard_eq_fintypeCard (insert x S), G.componentsCard_eq_fintypeCard S]
  omega

/-- Furuya and Kano (2023): every finite connected claw-free graph `G` admits a path system with
respect to every even-cardinality vertex subset `W`. -/
theorem hasPathSystem_of_connected_of_isClawFree
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hclaw : G.IsClawFree)
    {W : Set V} (hW : Even W.ncard) :
    HasPathSystem G W := by
  refine (forall_hasPathSystem_iff_forall_componentsCard_le hconn).mpr (fun S _ ↦ ?_) W hW
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfin : ∀ T : Finset V, G.componentsCard (T : Set V) ≤ T.card + 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, G.componentsCard_empty_of_connected hconn, Finset.card_empty]
    | insert x T hx ih =>
      rw [Finset.coe_insert, Finset.card_insert_of_notMem hx]
      have hxS : x ∉ (T : Set V) := by simpa using hx
      exact (componentsCard_insert_le_of_isClawFree hclaw (T : Set V) x hxS).trans (by omega)
  have hS := hfin S.toFinset
  rwa [Set.coe_toFinset, ← Set.ncard_eq_toFinset_card' S] at hS

/-- $K_{1, 3}$-free form of Furuya and Kano's path-system theorem (2023): every finite connected
$K_{1, 3}$-free graph `G` admits a path system with respect to every even-cardinality vertex subset
`W`. -/
theorem hasPathSystem_of_connected_of_isStarFree_three
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) (hstar : IsStarFree G 3)
    {W : Set V} (hW : Even W.ncard) :
    HasPathSystem G W :=
  hasPathSystem_of_connected_of_isClawFree hconn
    ((isStarFree_three_iff_isClawFree G).mp hstar) hW

end Papers.arxiv_2508_11302
