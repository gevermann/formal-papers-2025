module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, Anael Vaknin, "Approximation
   and parameterized algorithms for covering disjointness-compliable set families",
   arXiv:2512.20180, https://arxiv.org/abs/2512.20180. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_20180.Properties
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Quotient
import Mathlib.Tactic.Linarith

/-!
# Klein–Ravi Spider Decomposition and Core-Reduction Bounds

Formalization of Lemma `l:KR` (`main.tex:512-534`), Lemma `l:de` (`main.tex:540-560`), and the
Klein–Ravi minimum-density spider construction (`main.tex:608-609`) for `arXiv:2512.20180`.

## Main results

* `klein_ravi_spider_decomposition`: Lemma `l:KR` (`main.tex:512-515`) — any finite tree `H`
  with at least two terminals decomposes into vertex-disjoint `T`-spiders covering all terminals.
* `coreReduction_ge_one_of_covers_halo`, `coreReduction_ge_of_connected_terminals`,
  `half_le_coreReduction_of_connected_terminals`: Lemma `l:de` (`main.tex:540-560`).
* `walkRealCost`, `exists_shortest_path`, `exists_kr_spider_candidate`: Klein–Ravi
  minimum-density spider candidate bounding every `T`-spider's density (`main.tex:608-609`).
-/

public section

namespace Papers.arxiv_2512_20180

open SimpleGraph

section CoreReductionLemma

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Lemma `l:de` (part 1)** (`main.tex:544`): if `S` covers the halo-family `ℱ(C)` of an
`ℱ`-core `C = {t}`, then `Δ(S) ≥ 1`. -/
theorem coreReduction_ge_one_of_covers_halo {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {t : V} (ht : t ∈ terminals ℱ) {S : Finset (Sym2 V)}
    (hcov : CoversFamily (haloFamily ℱ {t}) S) :
    1 ≤ coreReduction ℱ S := by
  classical
  rw [coreReduction_eq, numCores_empty_eq_card_terminals hℱ hempty,
    numCores_eq_ncard_comp_mem hℱ hempty S]
  let Cset : Set (edgeGraph S).ConnectedComponent := {c | compVerts S c ∈ ℱ}
  let _ : Fintype (edgeGraph S).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph S))
  have hpick : ∀ c ∈ Cset, ∃ u ∈ (terminals ℱ).erase t, u ∈ compVerts S c := by
    intro c hc
    by_cases htc : t ∈ compVerts S c
    · by_contra hno
      push Not at hno
      have hhalo : compVerts S c ∈ haloFamily ℱ {t} := by
        rw [mem_haloFamily_iff]
        refine ⟨hc, fun C' hC' hne hsub => ?_⟩
        obtain ⟨u, rfl, huT⟩ := core_eq_singleton hℱ hempty hC'
        have hut : u ≠ t := fun h => hne (h ▸ rfl)
        exact hno u (Finset.mem_erase.mpr ⟨hut, huT⟩) (hsub (Finset.mem_singleton_self u))
      have hcov_c := coversFamily_iff.mp hcov (compVerts S c) hhalo
      rw [compVerts_eq_uncontract] at hcov_c
      exact not_edgeSetCoversSet_uncontract S {c} hcov_c
    · obtain ⟨u, huT, huc⟩ := exists_terminal_mem hℱ hempty hc
      have hut : u ≠ t := fun h => htc (h ▸ huc)
      exact ⟨u, Finset.mem_erase.mpr ⟨hut, huT⟩, huc⟩
  let f : Cset → ((terminals ℱ).erase t : Set V) := fun x =>
    ⟨(hpick x.1 x.2).choose, (hpick x.1 x.2).choose_spec.1⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hEq : (hpick x.1 x.2).choose = (hpick y.1 y.2).choose := congrArg Subtype.val hxy
    have hx := mem_compVerts_iff.mp (hpick x.1 x.2).choose_spec.2
    have hy := mem_compVerts_iff.mp (hEq ▸ (hpick y.1 y.2).choose_spec.2)
    exact Subtype.ext (hx.symm.trans hy)
  have hle : {c : (edgeGraph S).ConnectedComponent | compVerts S c ∈ ℱ}.ncard ≤
      ((terminals ℱ).erase t).card := by
    have hcard := Fintype.card_le_of_injective f hfinj
    have h1 : Cset.ncard = Fintype.card Cset := by rw [Set.ncard_eq_toFinset_card']; simp
    have h2 : Fintype.card ((terminals ℱ).erase t : Set V) = ((terminals ℱ).erase t).card :=
      Fintype.card_coe ((terminals ℱ).erase t)
    exact h1.trans_le (hcard.trans_eq h2)
  have hcard_erase : ((terminals ℱ).erase t).card + 1 = (terminals ℱ).card :=
    Finset.card_erase_add_one ht
  omega

/-- **Lemma `l:de` (part 2)** (`main.tex:546`): if `S` connects a set `K ⊆ T` of `p ≥ 2` cores
(terminals), then `Δ(S) ≥ p - 1`. -/
theorem coreReduction_ge_of_connected_terminals {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {K : Finset V} (hKT : K ⊆ terminals ℱ) (hK2 : 2 ≤ K.card)
    {S : Finset (Sym2 V)} (hconn : ∀ x ∈ K, ∀ y ∈ K, (edgeGraph S).Reachable x y) :
    K.card - 1 ≤ coreReduction ℱ S := by
  classical
  rw [coreReduction_eq, numCores_empty_eq_card_terminals hℱ hempty,
    numCores_eq_ncard_comp_mem hℱ hempty S]
  obtain ⟨t₀, ht₀K⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  let c₀ : (edgeGraph S).ConnectedComponent := (edgeGraph S).connectedComponentMk t₀
  have hK_in_c₀ : ∀ u ∈ K, u ∈ compVerts S c₀ := fun u hu =>
    mem_compVerts_iff.mpr (SimpleGraph.ConnectedComponent.eq.mpr (hconn u hu t₀ ht₀K))
  let Cset : Set (edgeGraph S).ConnectedComponent := {c | compVerts S c ∈ ℱ}
  let _ : Fintype (edgeGraph S).ConnectedComponent :=
    Quotient.fintype (SimpleGraph.reachableSetoid (edgeGraph S))
  let target : Finset V := insert t₀ (terminals ℱ \ K)
  have hpick : ∀ c ∈ Cset, ∃ u ∈ target, u ∈ compVerts S c := by
    intro c hc
    by_cases hEq : c = c₀
    · exact ⟨t₀, Finset.mem_insert_self _ _, hEq ▸ hK_in_c₀ t₀ ht₀K⟩
    · obtain ⟨u, huT, huc⟩ := exists_terminal_mem hℱ hempty hc
      have huK : u ∉ K := fun hu => by
        have h1 := mem_compVerts_iff.mp huc
        have h2 := mem_compVerts_iff.mp (hK_in_c₀ u hu)
        exact hEq (h1.symm.trans h2)
      exact ⟨u, Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨huT, huK⟩), huc⟩
  let f : Cset → (target : Set V) := fun x =>
    ⟨(hpick x.1 x.2).choose, (hpick x.1 x.2).choose_spec.1⟩
  have hfinj : Function.Injective f := by
    intro x y hxy
    have hEq : (hpick x.1 x.2).choose = (hpick y.1 y.2).choose := congrArg Subtype.val hxy
    have hx := mem_compVerts_iff.mp (hpick x.1 x.2).choose_spec.2
    have hy := mem_compVerts_iff.mp (hEq ▸ (hpick y.1 y.2).choose_spec.2)
    exact Subtype.ext (hx.symm.trans hy)
  have hle : {c : (edgeGraph S).ConnectedComponent | compVerts S c ∈ ℱ}.ncard ≤ target.card := by
    have hcard := Fintype.card_le_of_injective f hfinj
    have h1 : Cset.ncard = Fintype.card Cset := by rw [Set.ncard_eq_toFinset_card']; simp
    have h2 : Fintype.card (target : Set V) = target.card := Fintype.card_coe target
    exact h1.trans_le (hcard.trans_eq h2)
  have ht₀_notMem : t₀ ∉ terminals ℱ \ K := fun h => (Finset.mem_sdiff.mp h).2 ht₀K
  have htarget_card : target.card = (terminals ℱ).card - K.card + 1 := by
    rw [Finset.card_insert_of_notMem ht₀_notMem, Finset.card_sdiff_of_subset hKT]
  have hK_le_T : K.card ≤ (terminals ℱ).card := Finset.card_le_card hKT
  omega

/-- Real-valued corollary of Lemma `l:de` (part 2) (`main.tex:546`): `p / 2 ≤ Δ(S)` for
`p ≥ 2`. -/
theorem half_le_coreReduction_of_connected_terminals {ℱ : Set (Finset V)}
    (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {K : Finset V} (hKT : K ⊆ terminals ℱ) (hK2 : 2 ≤ K.card)
    {S : Finset (Sym2 V)} (hconn : ∀ x ∈ K, ∀ y ∈ K, (edgeGraph S).Reachable x y) :
    (K.card : ℝ) / 2 ≤ (coreReduction ℱ S : ℝ) := by
  have hnat := coreReduction_ge_of_connected_terminals hℱ hempty hKT hK2 hconn
  have hcast : ((K.card - 1 : ℕ) : ℝ) ≤ (coreReduction ℱ S : ℝ) := Nat.cast_le.mpr hnat
  have hK1 : 1 ≤ K.card := by omega
  rw [Nat.cast_sub hK1, Nat.cast_one] at hcast
  have hK2r : (2 : ℝ) ≤ (K.card : ℝ) := Nat.ofNat_le_cast.mpr hK2
  linarith

end CoreReductionLemma

section RootedTreeHelpers

variable {ι : Type*}

private theorem pathTo_eq_cons_parent {T : SimpleGraph ι} (hT : T.IsTree) (r : ι)
    {x : ι} (hx : x ≠ r) :
    hT.pathTo r x = SimpleGraph.Walk.cons (hT.adj_parent r hx) (hT.pathTo r (hT.parent r x)) := by
  classical
  have hx_not_in : x ∉ (hT.pathTo r (hT.parent r x)).support := by
    intro hx_in
    have hdrop : ((hT.pathTo r (hT.parent r x)).dropUntil x hx_in).IsPath :=
      (hT.isPath_pathTo r (hT.parent r x)).dropUntil hx_in
    have hEq := hT.eq_pathTo r hdrop
    have hle : (hT.pathTo r x).length ≤ (hT.pathTo r (hT.parent r x)).length := by
      rw [← hEq]
      have hspec := SimpleGraph.Walk.take_spec (hT.pathTo r (hT.parent r x)) hx_in
      have hlen := congrArg SimpleGraph.Walk.length hspec
      rw [SimpleGraph.Walk.length_append] at hlen
      omega
    have hlt := hT.length_pathTo_parent r hx
    omega
  have hp : (SimpleGraph.Walk.cons (hT.adj_parent r hx) (hT.pathTo r (hT.parent r x))).IsPath :=
    (hT.isPath_pathTo r (hT.parent r x)).cons hx_not_in
  exact (hT.eq_pathTo r hp).symm

variable [Fintype ι] [DecidableEq ι]

private noncomputable def treeSubtree {T : SimpleGraph ι} (hT : T.IsTree) (r u : ι) : Finset ι := by
  classical
  exact Finset.univ.filter (fun x => u ∈ (hT.pathTo r x).support)

private theorem mem_treeSubtree_iff {T : SimpleGraph ι} (hT : T.IsTree) (r u x : ι) :
    x ∈ treeSubtree hT r u ↔ u ∈ (hT.pathTo r x).support := by
  classical
  simp [treeSubtree]

private theorem self_mem_treeSubtree {T : SimpleGraph ι} (hT : T.IsTree) (r u : ι) :
    u ∈ treeSubtree hT r u := by
  rw [mem_treeSubtree_iff]
  exact SimpleGraph.Walk.start_mem_support _

private theorem mem_treeSubtree_root {T : SimpleGraph ι} (hT : T.IsTree) (r x : ι) :
    x ∈ treeSubtree hT r r := by
  rw [mem_treeSubtree_iff]
  exact SimpleGraph.Walk.end_mem_support _

private theorem parent_mem_treeSubtree {T : SimpleGraph ι} (hT : T.IsTree) (r u x : ι)
    (hx : x ∈ treeSubtree hT r u) (hxu : x ≠ u) :
    x ≠ r ∧ hT.parent r x ∈ treeSubtree hT r u := by
  rw [mem_treeSubtree_iff] at hx ⊢
  have hxr : x ≠ r := by
    rintro rfl
    rw [hT.pathTo_self] at hx
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
    exact hxu hx.symm
  refine ⟨hxr, ?_⟩
  rw [pathTo_eq_cons_parent hT r hxr, SimpleGraph.Walk.support_cons, List.mem_cons] at hx
  exact hx.resolve_left (Ne.symm hxu)

private theorem mem_treeSubtree_of_parent {T : SimpleGraph ι} (hT : T.IsTree) (r u x : ι)
    (hxr : x ≠ r) (hp : hT.parent r x ∈ treeSubtree hT r u) :
    x ∈ treeSubtree hT r u := by
  rw [mem_treeSubtree_iff] at hp ⊢
  rw [pathTo_eq_cons_parent hT r hxr, SimpleGraph.Walk.support_cons]
  exact List.mem_cons_of_mem _ hp

private theorem depth_le_of_mem_treeSubtree {T : SimpleGraph ι} (hT : T.IsTree) (r u x : ι)
    (hx : x ∈ treeSubtree hT r u) :
    (hT.pathTo r u).length ≤ (hT.pathTo r x).length := by
  induction hn : (hT.pathTo r x).length generalizing x with
  | zero =>
    have hxr : x = r := by
      by_contra h; have := hT.length_pathTo_parent r h; omega
    subst hxr
    rw [mem_treeSubtree_iff, hT.pathTo_self, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hx
    subst hx
    simp
  | succ k ih =>
    by_cases hxu : x = u
    · subst hxu; omega
    · obtain ⟨hxr, hp⟩ := parent_mem_treeSubtree hT r u x hx hxu
      have hlen := hT.length_pathTo_parent r hxr
      have ih' := ih (hT.parent r x) hp (by omega)
      omega

private theorem treeSubtree_subset_of_mem {T : SimpleGraph ι} (hT : T.IsTree) (r u v : ι)
    (hv : v ∈ treeSubtree hT r u) :
    treeSubtree hT r v ⊆ treeSubtree hT r u := by
  intro x hx
  induction hn : (hT.pathTo r x).length generalizing x with
  | zero =>
    have hxr : x = r := by
      by_contra h; have := hT.length_pathTo_parent r h; omega
    subst hxr
    rw [mem_treeSubtree_iff, hT.pathTo_self, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hx
    exact hx ▸ hv
  | succ k ih =>
    by_cases hxv : x = v
    · exact hxv ▸ hv
    · obtain ⟨hxr, hp⟩ := parent_mem_treeSubtree hT r v x hx hxv
      have hlen := hT.length_pathTo_parent r hxr
      exact mem_treeSubtree_of_parent hT r u x hxr (ih (x := hT.parent r x) hp (by omega))

private theorem treeSubtree_disjoint_of_children {T : SimpleGraph ι} (hT : T.IsTree) (r u c₁ c₂ : ι)
    (hc₁ : c₁ ≠ r) (hp₁ : hT.parent r c₁ = u)
    (hc₂ : c₂ ≠ r) (hp₂ : hT.parent r c₂ = u) (hne : c₁ ≠ c₂) :
    Disjoint (treeSubtree hT r c₁) (treeSubtree hT r c₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  induction hn : (hT.pathTo r x).length generalizing x with
  | zero =>
    have hxr : x = r := by
      by_contra h; have := hT.length_pathTo_parent r h; omega
    subst hxr
    rw [mem_treeSubtree_iff, hT.pathTo_self, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hx₁
    exact hc₁ hx₁
  | succ k ih =>
    by_cases hxc₁ : x = c₁
    · rw [hxc₁] at hx₂
      obtain ⟨_, hp_mem⟩ := parent_mem_treeSubtree hT r c₂ c₁ hx₂ hne
      rw [hp₁] at hp_mem
      have hle := depth_le_of_mem_treeSubtree hT r c₂ u hp_mem
      have hlen := hT.length_pathTo_parent r hc₂
      rw [hp₂] at hlen
      omega
    · by_cases hxc₂ : x = c₂
      · rw [hxc₂] at hx₁
        obtain ⟨_, hp_mem⟩ := parent_mem_treeSubtree hT r c₁ c₂ hx₁ (Ne.symm hne)
        rw [hp₂] at hp_mem
        have hle := depth_le_of_mem_treeSubtree hT r c₁ u hp_mem
        have hlen := hT.length_pathTo_parent r hc₁
        rw [hp₁] at hlen
        omega
      · obtain ⟨hxr, hp₁'⟩ := parent_mem_treeSubtree hT r c₁ x hx₁ hxc₁
        obtain ⟨_, hp₂'⟩ := parent_mem_treeSubtree hT r c₂ x hx₂ hxc₂
        have hlen := hT.length_pathTo_parent r hxr
        exact ih (x := hT.parent r x) hp₁' hp₂' (by omega)

private theorem exists_leaf_in_treeSubtree {T : SimpleGraph ι} [DecidableRel T.Adj]
    (hT : T.IsTree) (r u : ι) (hur : u ≠ r) :
    ∃ x ∈ treeSubtree hT r u, T.degree x = 1 := by
  have hne : (treeSubtree hT r u).Nonempty := ⟨u, self_mem_treeSubtree hT r u⟩
  obtain ⟨x, hx_mem, hx_max⟩ :=
    Finset.exists_max_image (treeSubtree hT r u) (fun w => (hT.pathTo r w).length) hne
  have hxr : x ≠ r := by
    rintro rfl
    rw [mem_treeSubtree_iff, hT.pathTo_self, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hx_mem
    exact hur hx_mem
  refine ⟨x, hx_mem, ?_⟩
  rw [SimpleGraph.degree]
  have hneigh : T.neighborFinset x = {hT.parent r x} := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, hT.adj_iff_parent r]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hyr, rfl⟩)
      · rfl
      · have hy_mem : y ∈ treeSubtree hT r u :=
          mem_treeSubtree_of_parent hT r u y hyr (by simpa using hx_mem)
        have hle := hx_max y hy_mem
        have hlen := hT.length_pathTo_parent r hyr
        omega
    · rintro rfl
      exact Or.inl ⟨hxr, rfl⟩
  rw [hneigh, Finset.card_singleton]

private theorem treeSubtree_induce_isTree {T : SimpleGraph ι} (hT : T.IsTree) (r u : ι) :
    (T.induce (treeSubtree hT r u : Set ι)).IsTree := by
  have hconn : (T.induce (treeSubtree hT r u : Set ι)).Connected := by
    have hne : Nonempty (treeSubtree hT r u : Set ι) := ⟨⟨u, self_mem_treeSubtree hT r u⟩⟩
    have hreach_u : ∀ x : (treeSubtree hT r u : Set ι),
        (T.induce (treeSubtree hT r u : Set ι)).Reachable x ⟨u, self_mem_treeSubtree hT r u⟩ := by
      intro ⟨x, hx⟩
      induction hn : (hT.pathTo r x).length generalizing x with
      | zero =>
        have hxr : x = r := by
          by_contra h; have := hT.length_pathTo_parent r h; omega
        have hxr_mem : r ∈ treeSubtree hT r u := hxr ▸ hx
        have hur : u = r := by
          rw [mem_treeSubtree_iff, hT.pathTo_self,
            SimpleGraph.Walk.support_nil, List.mem_singleton] at hxr_mem
          exact hxr_mem
        have hEq : (⟨x, hx⟩ : (treeSubtree hT r u : Set ι)) = ⟨u, self_mem_treeSubtree hT r u⟩ :=
          Subtype.ext (hxr.trans hur.symm)
        rw [hEq]
      | succ k ih =>
        by_cases hxu : x = u
        · have hEq : (⟨x, hx⟩ : (treeSubtree hT r u : Set ι)) = ⟨u, self_mem_treeSubtree hT r u⟩ :=
            Subtype.ext hxu
          rw [hEq]
        · obtain ⟨hxr, hp⟩ := parent_mem_treeSubtree hT r u x hx hxu
          have hadj : (T.induce (treeSubtree hT r u : Set ι)).Adj ⟨x, hx⟩ ⟨hT.parent r x, hp⟩ :=
            hT.adj_parent r hxr
          have hlen := hT.length_pathTo_parent r hxr
          exact hadj.reachable.trans (ih (hT.parent r x) hp (by omega))
    exact ⟨fun a b => (hreach_u a).trans (hreach_u b).symm⟩
  refine ⟨hconn, fun {v} p hp => ?_⟩
  let emb := SimpleGraph.Embedding.induce (G := T) (treeSubtree hT r u : Set ι)
  exact hT.isAcyclic (p.map emb.toHom) (hp.map emb.injective)

private theorem compl_treeSubtree_induce_isTree {T : SimpleGraph ι} (hT : T.IsTree) (r u : ι)
    (hur : u ≠ r) :
    (T.induce ((Finset.univ \ treeSubtree hT r u : Finset ι) : Set ι)).IsTree := by
  let S : Finset ι := Finset.univ \ treeSubtree hT r u
  have hrS : r ∈ S := by
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [mem_treeSubtree_iff, hT.pathTo_self, SimpleGraph.Walk.support_nil, List.mem_singleton]
    exact hur
  have hconn : (T.induce (S : Set ι)).Connected := by
    have hne : Nonempty (S : Set ι) := ⟨⟨r, hrS⟩⟩
    have hreach_r : ∀ x : (S : Set ι), (T.induce (S : Set ι)).Reachable x ⟨r, hrS⟩ := by
      intro ⟨x, hx⟩
      induction hn : (hT.pathTo r x).length generalizing x with
      | zero =>
        have hxr : x = r := by
          by_contra h; have := hT.length_pathTo_parent r h; omega
        have hEq : (⟨x, hx⟩ : (S : Set ι)) = ⟨r, hrS⟩ := Subtype.ext hxr
        rw [hEq]
      | succ k ih =>
        by_cases hxr : x = r
        · have hEq : (⟨x, hx⟩ : (S : Set ι)) = ⟨r, hrS⟩ := Subtype.ext hxr
          rw [hEq]
        · have hxS : x ∈ S := hx
          have hpS : hT.parent r x ∈ S := by
            rw [Finset.mem_sdiff] at hxS ⊢
            refine ⟨Finset.mem_univ _, fun hmem =>
              hxS.2 (mem_treeSubtree_of_parent hT r u x hxr hmem)⟩
          have hadj : (T.induce (S : Set ι)).Adj ⟨x, hx⟩ ⟨hT.parent r x, hpS⟩ :=
            hT.adj_parent r hxr
          have hlen := hT.length_pathTo_parent r hxr
          exact hadj.reachable.trans (ih (hT.parent r x) hpS (by omega))
    exact ⟨fun a b => (hreach_r a).trans (hreach_r b).symm⟩
  refine ⟨hconn, fun {v} p hp => ?_⟩
  let emb := SimpleGraph.Embedding.induce (G := T) (S : Set ι)
  exact hT.isAcyclic (p.map emb.toHom) (hp.map emb.injective)

private theorem child_branch_props {T : SimpleGraph ι} [DecidableRel T.Adj]
    (hT : T.IsTree) (r c : ι) (hcr : c ≠ r) {Tset : Finset ι}
    (hleaves : ∀ v, T.degree v = 1 → v ∈ Tset)
    (hcard : (treeSubtree hT r c ∩ Tset).card ≤ 1) :
    ∀ x ∈ treeSubtree hT r c,
      T.degree x ≤ 2 ∧ (x ∈ Tset → T.degree x = 1) := by
  intro x hx
  have hxr : x ≠ r := by
    rintro rfl
    rw [mem_treeSubtree_iff, hT.pathTo_self, SimpleGraph.Walk.support_nil,
      List.mem_singleton] at hx
    exact hcr hx
  let children : Finset ι := Finset.univ.filter (fun y => y ≠ r ∧ hT.parent r y = x)
  have hch_card : children.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro y₁ hy₁ y₂ hy₂
    by_contra hne
    rw [Finset.mem_filter] at hy₁ hy₂
    have hdisj := treeSubtree_disjoint_of_children hT r x y₁ y₂ hy₁.2.1 hy₁.2.2 hy₂.2.1 hy₂.2.2 hne
    obtain ⟨ℓ₁, hℓ₁_sub, hℓ₁_deg⟩ := exists_leaf_in_treeSubtree hT r y₁ hy₁.2.1
    obtain ⟨ℓ₂, hℓ₂_sub, hℓ₂_deg⟩ := exists_leaf_in_treeSubtree hT r y₂ hy₂.2.1
    have hsub₁ : treeSubtree hT r y₁ ⊆ treeSubtree hT r c :=
      (treeSubtree_subset_of_mem hT r x y₁
        (mem_treeSubtree_of_parent hT r x y₁ hy₁.2.1 (hy₁.2.2 ▸ self_mem_treeSubtree hT r x))).trans
        (treeSubtree_subset_of_mem hT r c x hx)
    have hsub₂ : treeSubtree hT r y₂ ⊆ treeSubtree hT r c :=
      (treeSubtree_subset_of_mem hT r x y₂
        (mem_treeSubtree_of_parent hT r x y₂ hy₂.2.1 (hy₂.2.2 ▸ self_mem_treeSubtree hT r x))).trans
        (treeSubtree_subset_of_mem hT r c x hx)
    have hℓ_ne : ℓ₁ ≠ ℓ₂ := fun h =>
      Finset.disjoint_left.mp hdisj hℓ₁_sub (h ▸ hℓ₂_sub)
    have hpair : ({ℓ₁, ℓ₂} : Finset ι) ⊆ treeSubtree hT r c ∩ Tset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2
      · rw [h1]; exact Finset.mem_inter.mpr ⟨hsub₁ hℓ₁_sub, hleaves ℓ₁ hℓ₁_deg⟩
      · rw [h2]; exact Finset.mem_inter.mpr ⟨hsub₂ hℓ₂_sub, hleaves ℓ₂ hℓ₂_deg⟩
    have h2 : 2 ≤ (treeSubtree hT r c ∩ Tset).card := by
      simpa [Finset.card_pair hℓ_ne] using Finset.card_le_card hpair
    omega
  have hneigh : T.neighborFinset x = insert (hT.parent r x) children := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_filter,
      hT.adj_iff_parent r]
    constructor
    · rintro (⟨_, rfl⟩ | ⟨hyr, hp⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨Finset.mem_univ _, hyr, hp⟩
    · rintro (rfl | ⟨_, hyr, hp⟩)
      · exact Or.inl ⟨hxr, rfl⟩
      · exact Or.inr ⟨hyr, hp⟩
  have hdeg_le : T.degree x ≤ 2 := by
    rw [SimpleGraph.degree, hneigh]
    calc (insert (hT.parent r x) children).card
        ≤ children.card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 := by omega
  refine ⟨hdeg_le, fun hxT => ?_⟩
  have hch_empty : children = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨ℓ, hℓ_sub, hℓ_deg⟩ := exists_leaf_in_treeSubtree hT r y hy.2.1
    have hlen_y := hT.length_pathTo_parent r hy.2.1
    rw [hy.2.2] at hlen_y
    have hlen_ℓ := depth_le_of_mem_treeSubtree hT r y ℓ hℓ_sub
    have hℓ_ne_x : ℓ ≠ x := by
      intro h; rw [h] at hlen_ℓ; omega
    have hℓ_in_c : ℓ ∈ treeSubtree hT r c :=
      (treeSubtree_subset_of_mem hT r c x hx)
        (treeSubtree_subset_of_mem hT r x y
          (mem_treeSubtree_of_parent hT r x y hy.2.1 (hy.2.2 ▸ self_mem_treeSubtree hT r x)) hℓ_sub)
    have hpair : ({x, ℓ} : Finset ι) ⊆ treeSubtree hT r c ∩ Tset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h1 | h2
      · rw [h1]; exact Finset.mem_inter.mpr ⟨hx, hxT⟩
      · rw [h2]; exact Finset.mem_inter.mpr ⟨hℓ_in_c, hleaves ℓ hℓ_deg⟩
    have h2 : 2 ≤ (treeSubtree hT r c ∩ Tset).card := by
      simpa [Finset.card_pair (Ne.symm hℓ_ne_x)] using Finset.card_le_card hpair
    omega
  rw [SimpleGraph.degree, hneigh, hch_empty]
  simp

private theorem compl_treeSubtree_eq_rerooted {T : SimpleGraph ι} (hT : T.IsTree) (r u : ι)
    (hur : u ≠ r) :
    Finset.univ \ treeSubtree hT r u = treeSubtree hT u (hT.parent r u) := by
  let p := hT.parent r u
  have hup : T.Adj u p := hT.adj_parent r hur
  ext x
  rw [Finset.mem_sdiff, mem_treeSubtree_iff, mem_treeSubtree_iff]
  simp only [Finset.mem_univ, true_and]
  constructor
  · intro hnot
    by_contra hnp
    have hp_not_in_tail : ∀ w ∈ (hT.pathTo u x).support, w ∈ (hT.pathTo r u).support → w = u := by
      intro w hwx hwu
      by_contra hne
      have hwu' : w ∈ (hT.pathTo r p).support := by
        rw [pathTo_eq_cons_parent hT r hur, SimpleGraph.Walk.support_cons, List.mem_cons] at hwu
        exact hwu.resolve_left hne
      have hdrop : ((hT.pathTo u x).dropUntil w hwx).IsPath :=
        (hT.isPath_pathTo u x).dropUntil hwx
      have htail_wu : ((hT.pathTo r u).takeUntil w hwu).IsPath :=
        (hT.isPath_pathTo r u).takeUntil hwu
      have hEq : (hT.pathTo u x).dropUntil w hwx = ((hT.pathTo r u).takeUntil w hwu).reverse :=
        (hT.existsUnique_path w u).unique hdrop htail_wu.reverse
      have hp_in_take : p ∈ ((hT.pathTo r u).takeUntil w hwu).support := by
        let q : T.Walk u w := SimpleGraph.Walk.cons hup ((hT.pathTo r p).takeUntil w hwu')
        have hq_path : q.IsPath := by
          have htail : ((hT.pathTo r p).takeUntil w hwu').IsPath :=
            (hT.isPath_pathTo r p).takeUntil hwu'
          refine htail.cons (fun hu_in => ?_)
          have hu_p : u ∈ (hT.pathTo r p).support :=
            SimpleGraph.Walk.support_takeUntil_subset_support _ hwu' hu_in
          have hnodup := (hT.isPath_pathTo r u).support_nodup
          rw [pathTo_eq_cons_parent hT r hur, SimpleGraph.Walk.support_cons,
            List.nodup_cons] at hnodup
          exact hnodup.1 hu_p
        have h2 : (hT.pathTo r u).takeUntil w hwu = q :=
          (hT.existsUnique_path u w).unique htail_wu hq_path
        rw [h2, SimpleGraph.Walk.support_cons]
        exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
      have hp_in_drop : p ∈ ((hT.pathTo u x).dropUntil w hwx).support := by
        rw [hEq, SimpleGraph.Walk.support_reverse, List.mem_reverse]
        exact hp_in_take
      exact hnp (SimpleGraph.Walk.support_dropUntil_subset_support _ hwx hp_in_drop)
    let hwalk : T.Walk x r := (hT.pathTo u x).append (hT.pathTo r u)
    have hisPath : hwalk.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      have h1 := (hT.isPath_pathTo u x).support_nodup
      have h2 := (hT.isPath_pathTo r u).support_nodup
      have hsupp : hwalk.support = (hT.pathTo u x).support ++ (hT.pathTo r u).support.tail :=
        SimpleGraph.Walk.support_append (hT.pathTo u x) (hT.pathTo r u)
      rw [hsupp, List.nodup_append]
      refine ⟨h1, h2.tail, fun a ha b hb hab => ?_⟩
      have hb2 : b ∈ (hT.pathTo r u).support := List.mem_of_mem_tail hb
      have hau : a = u := hp_not_in_tail a ha (hab ▸ hb2)
      have hbu : b = u := hab.symm.trans hau
      rw [hbu] at hb
      have hhead : (hT.pathTo r u).support = u :: (hT.pathTo r u).support.tail := by
        cases h : hT.pathTo r u <;> simp
      rw [hhead, List.nodup_cons] at h2
      exact h2.1 hb
    have hEq := hT.eq_pathTo r hisPath
    rw [← hEq] at hnot
    have hsupp : hwalk.support = (hT.pathTo u x).support ++ (hT.pathTo r u).support.tail :=
      SimpleGraph.Walk.support_append (hT.pathTo u x) (hT.pathTo r u)
    rw [hsupp, List.mem_append] at hnot
    exact hnot (Or.inl (SimpleGraph.Walk.end_mem_support _))
  · intro hp_in hu_in
    have htake : ((hT.pathTo r x).takeUntil u hu_in).IsPath :=
      (hT.isPath_pathTo r x).takeUntil hu_in
    have hEq : (hT.pathTo r x).takeUntil u hu_in = hT.pathTo u x := hT.eq_pathTo u htake
    rw [← hEq] at hp_in
    have hdrop : ((hT.pathTo r x).dropUntil u hu_in).IsPath :=
      (hT.isPath_pathTo r x).dropUntil hu_in
    have hdrop_eq : (hT.pathTo r x).dropUntil u hu_in = hT.pathTo r u := hT.eq_pathTo r hdrop
    have hp_in_drop : p ∈ ((hT.pathTo r x).dropUntil u hu_in).support := by
      rw [hdrop_eq, pathTo_eq_cons_parent hT r hur, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _)
    have hspec := SimpleGraph.Walk.take_spec (hT.pathTo r x) hu_in
    have hnodup := (hT.isPath_pathTo r x).support_nodup
    rw [← hspec, SimpleGraph.Walk.support_append, List.nodup_append] at hnodup
    have hpu : p ≠ u := hup.ne.symm
    have hp_in_tail : p ∈ ((hT.pathTo r x).dropUntil u hu_in).support.tail := by
      have hhead : ((hT.pathTo r x).dropUntil u hu_in).support =
          u :: ((hT.pathTo r x).dropUntil u hu_in).support.tail := by
        cases h : (hT.pathTo r x).dropUntil u hu_in <;> simp
      rw [hhead, List.mem_cons] at hp_in_drop
      exact hp_in_drop.resolve_left hpu
    exact hnodup.2.2 p hp_in p hp_in_tail rfl

end RootedTreeHelpers

section KleinRaviDecomposition

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem edgeVerts_filter_eq {H : Finset (Sym2 V)} {S : Finset V}
    (hS2 : 2 ≤ S.card)
    (hconn : ((edgeGraph H).induce (S : Set V)).Connected) :
    edgeVerts (H.filter (fun e => ∀ w ∈ e, w ∈ S)) = S := by
  ext v
  rw [mem_edgeVerts_iff]
  constructor
  · rintro ⟨e, he, hve⟩
    exact (Finset.mem_filter.mp he).2 v hve
  · intro hvS
    obtain ⟨u, huS, huv⟩ : ∃ u ∈ S, u ≠ v := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
      by_cases hav : a = v
      · exact ⟨b, hb, fun h => hab (hav.trans h.symm)⟩
      · exact ⟨a, ha, hav⟩
    have hreach : ((edgeGraph H).induce (S : Set V)).Reachable ⟨v, hvS⟩ ⟨u, huS⟩ :=
      hconn ⟨v, hvS⟩ ⟨u, huS⟩
    obtain ⟨w, hadj⟩ :=
      hreach.nonempty_neighborSet_left (fun h => huv (congrArg Subtype.val h).symm)
    have hadj' : (edgeGraph H).Adj v w.1 := hadj
    rw [edgeGraph_adj_iff] at hadj'
    refine ⟨s(v, w.1), Finset.mem_filter.mpr ⟨hadj'.1, ?_⟩, Sym2.mem_mk_left v w.1⟩
    intro z hz
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hvS
    · exact w.2

private theorem induce_edgeGraph_filter_eq {H : Finset (Sym2 V)} {S : Finset V} :
    (edgeGraph (H.filter (fun e => ∀ w ∈ e, w ∈ S))).induce (S : Set V) =
      (edgeGraph H).induce (S : Set V) := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, edgeGraph_adj_iff, Finset.mem_filter]
  constructor
  · rintro ⟨⟨he, _⟩, hne⟩; exact ⟨he, hne⟩
  · rintro ⟨he, hne⟩
    refine ⟨⟨he, fun w hw => ?_⟩, hne⟩
    rw [Sym2.mem_iff] at hw
    rcases hw with rfl | rfl <;> assumption

private theorem edgeDeg_filter_eq_induce_degree {G : SimpleGraph V} {H : Finset (Sym2 V)}
    (hHG : ∀ e ∈ H, e ∈ G.edgeSet) {S : Finset V} {v : V} (hv : v ∈ S) :
    let K := (edgeGraph H).induce (S : Set V)
    let _ : DecidableRel K.Adj := Classical.decRel _
    edgeDeg (H.filter (fun e => ∀ w ∈ e, w ∈ S)) v = K.degree ⟨v, hv⟩ := by
  classical
  intro K _
  rw [edgeDeg_eq_card, SimpleGraph.degree]
  symm
  refine Finset.card_bij (fun w _ => s(v, w.1)) ?_ ?_ ?_
  · intro w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hadj : (edgeGraph H).Adj v w.1 := hw
    rw [edgeGraph_adj_iff] at hadj
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hadj.1, fun z hz => ?_⟩,
      Sym2.mem_mk_left v w.1⟩
    rw [Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hv
    · exact w.2
  · intro w₁ hw₁ w₂ hw₂ hEq
    rw [Sym2.eq_iff] at hEq
    rcases hEq with ⟨_, h⟩ | ⟨h₁, _⟩
    · exact Subtype.ext h
    · rw [SimpleGraph.mem_neighborFinset] at hw₂
      exact (hw₂.ne (Subtype.ext h₁)).elim
  · intro e he
    obtain ⟨hef, hve⟩ := Finset.mem_filter.mp he
    obtain ⟨heH, hsubS⟩ := Finset.mem_filter.mp hef
    have hnd : ¬ e.IsDiag := G.not_isDiag_of_mem_edgeSet (hHG e heH)
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp hve
    have hvu : v ≠ u := by
      rintro rfl; exact hnd (Sym2.mk_isDiag_iff.mpr rfl)
    have huS : u ∈ S := hsubS u (Sym2.mem_mk_right v u)
    refine ⟨⟨u, huS⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset]
    exact edgeGraph_adj_iff.mpr ⟨heH, hvu⟩

/-- **Lemma `l:KR` (Klein & Ravi)** (`main.tex:512-534`): any finite tree `H` on vertex set `V_H`
with a set `T ⊆ V_H` of at least two terminals decomposes into vertex-disjoint `T`-spiders in
`H` covering all terminals of `T`. -/
theorem klein_ravi_spider_decomposition {G : SimpleGraph V} {H : Finset (Sym2 V)}
    (hHG : ∀ e ∈ H, e ∈ G.edgeSet) {V_H : Finset V}
    (hTree : ((edgeGraph H).induce (V_H : Set V)).IsTree)
    {T : Finset V} (hTV : T ⊆ V_H) (hT2 : 2 ≤ T.card) :
    ∃ 𝒮 : Finset (Finset (Sym2 V) × V),
      (∀ p ∈ 𝒮, IsTSpider G T p.1 p.2 ∧ p.1 ⊆ H ∧ edgeVerts p.1 ⊆ V_H) ∧
      (𝒮 : Set (Finset (Sym2 V) × V)).Pairwise
        (fun p₁ p₂ => Disjoint (edgeVerts p₁.1) (edgeVerts p₂.1)) ∧
      ∀ t ∈ T, ∃ p ∈ 𝒮, t ∈ edgeVerts p.1 := by
  classical
  induction hn : V_H.card using Nat.strong_induction_on generalizing V_H H T with
  | ind n ih =>
    let K := (edgeGraph H).induce (V_H : Set V)
    -- Case 1: there is a non-terminal leaf `v` of `K`
    by_cases hleaf : ∃ v : (V_H : Set V), K.degree v = 1 ∧ v.1 ∉ T
    · obtain ⟨v, hv_deg, hvT⟩ := hleaf
      let V' : Finset V := V_H.erase v.1
      have hTV' : T ⊆ V' := fun t ht =>
        Finset.mem_erase.mpr ⟨fun h => hvT (h ▸ ht), hTV ht⟩
      have hV'_card : V'.card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem v.2
      have hTree' : ((edgeGraph H).induce (V' : Set V)).IsTree := by
        have hconn' : ((edgeGraph H).induce (V' : Set V)).Connected := by
          obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
          have hne : Nonempty (V' : Set V) := ⟨⟨t₀, hTV' ht₀⟩⟩
          refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => ?_⟩
          have haV : a ∈ V_H := (Finset.mem_erase.mp ha).2
          have hbV : b ∈ V_H := (Finset.mem_erase.mp hb).2
          obtain ⟨p, hp⟩ := (hTree.connected ⟨a, haV⟩ ⟨b, hbV⟩).exists_isPath
          have hv_not_supp : ∀ w ∈ p.support, w.1 ∈ V' := by
            intro w hw
            refine Finset.mem_erase.mpr ⟨fun hEq => ?_, w.2⟩
            have hwv : w = v := Subtype.ext hEq
            have hw_deg : K.degree w = 1 := hwv ▸ hv_deg
            have hwa : w ≠ ⟨a, haV⟩ := fun h =>
              (Finset.mem_erase.mp ha).1 ((congrArg Subtype.val h).symm.trans hEq)
            have hwb : w ≠ ⟨b, hbV⟩ := fun h =>
              (Finset.mem_erase.mp hb).1 ((congrArg Subtype.val h).symm.trans hEq)
            have htake_nn := SimpleGraph.Walk.not_nil_of_ne (p := p.takeUntil w hw) hwa.symm
            have hdrop_nn := SimpleGraph.Walk.not_nil_of_ne (p := p.dropUntil w hw) hwb
            let p1 := (p.takeUntil w hw).reverse
            have hp1_nn : ¬ p1.Nil := by simpa [p1] using htake_nn
            let n₁ := p1.snd
            let n₂ := (p.dropUntil w hw).snd
            have hadj₁ : K.Adj w n₁ := SimpleGraph.Walk.adj_snd hp1_nn
            have hadj₂ : K.Adj w n₂ := SimpleGraph.Walk.adj_snd hdrop_nn
            have hn₁_in : n₁ ∈ (p.takeUntil w hw).support := by
              have hmem : n₁ ∈ p1.support := by
                cases hp1 : p1 with
                | nil => exact (hp1_nn (hp1 ▸ SimpleGraph.Walk.Nil.nil)).elim
                | cons _ _ => simp [n₁, hp1]
              simpa [p1, SimpleGraph.Walk.support_reverse] using hmem
            have hn₂_in : n₂ ∈ (p.dropUntil w hw).support.tail := by
              have hmem : n₂ ∈ (p.dropUntil w hw).support := by
                cases hdp : p.dropUntil w hw with
                | nil => exact (hdrop_nn (hdp ▸ SimpleGraph.Walk.Nil.nil)).elim
                | cons _ _ => simp [n₂, hdp]
              have hhead : (p.dropUntil w hw).support = w :: (p.dropUntil w hw).support.tail := by
                cases h : p.dropUntil w hw <;> simp
              rw [hhead, List.mem_cons] at hmem
              exact hmem.resolve_left hadj₂.ne.symm
            have hn_ne : n₁ ≠ n₂ := by
              intro hEq'
              have hspec := SimpleGraph.Walk.take_spec p hw
              have hnodup := hp.support_nodup
              rw [← hspec, SimpleGraph.Walk.support_append, List.nodup_append] at hnodup
              exact hnodup.2.2 n₁ hn₁_in n₂ hn₂_in hEq'
            have hpair : ({n₁, n₂} : Finset (V_H : Set V)) ⊆ K.neighborFinset w := by
              intro z hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with h1 | h2
              · rw [h1, SimpleGraph.mem_neighborFinset]; exact hadj₁
              · rw [h2, SimpleGraph.mem_neighborFinset]; exact hadj₂
            have h2 : 2 ≤ K.degree w := by
              rw [SimpleGraph.degree]
              simpa [Finset.card_pair hn_ne] using Finset.card_le_card hpair
            omega
          let q : ((edgeGraph H).induce (V' : Set V)).Walk ⟨a, ha⟩ ⟨b, hb⟩ :=
            (p.map (SimpleGraph.Embedding.induce (G := edgeGraph H) (V_H : Set V)).toHom).induce
              (V' : Set V) (by
                intro w hw
                rw [SimpleGraph.Walk.support_map, List.mem_map] at hw
                obtain ⟨z, hz, rfl⟩ := hw
                exact hv_not_supp z hz)
          exact ⟨q⟩
        refine ⟨hconn', fun {w} p hp => ?_⟩
        let emb : ((edgeGraph H).induce (V' : Set V)) ↪g K :=
          { toEmbedding := ⟨fun x => ⟨x.1, (Finset.mem_erase.mp x.2).2⟩, by
              intro a b h
              exact Subtype.ext (by simpa using congrArg Subtype.val h)⟩
            map_rel_iff' := Iff.rfl }
        exact hTree.isAcyclic (p.map emb.toHom) (hp.map emb.injective)
      obtain ⟨𝒮, h𝒮_sp, h𝒮_disj, h𝒮_cov⟩ :=
        ih V'.card hV'_card hHG hTree' hTV' hT2 rfl
      refine ⟨𝒮, fun p hp => ?_, h𝒮_disj, h𝒮_cov⟩
      obtain ⟨hsp, hsubH, hsubV'⟩ := h𝒮_sp p hp
      exact ⟨hsp, hsubH, hsubV'.trans (Finset.erase_subset _ _)⟩
    · -- Case 2: every leaf of `K` is a terminal
      push Not at hleaf
      let Tsub : Finset (V_H : Set V) := Finset.univ.filter (fun x => x.1 ∈ T)
      have hleaves_sub : ∀ x : (V_H : Set V), K.degree x = 1 → x ∈ Tsub := fun x hx =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hleaf x hx⟩
      have hTsub_card : Tsub.card = T.card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx; exact (Finset.mem_filter.mp hx).2
        · intro x _ y _ hEq; exact Subtype.ext hEq
        · intro t ht; exact ⟨⟨t, hTV ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩, rfl⟩
      obtain ⟨r₀_val, hr₀T⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      let r₀ : (V_H : Set V) := ⟨r₀_val, hTV hr₀T⟩
      let deepCand : Finset (V_H : Set V) :=
        Finset.univ.filter (fun u => 2 ≤ (treeSubtree hTree r₀ u ∩ Tsub).card)
      have hdeep_ne : deepCand.Nonempty := by
        refine ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        have hEq : treeSubtree hTree r₀ r₀ ∩ Tsub = Tsub := by
          ext x; simp [mem_treeSubtree_root]
        rw [hEq, hTsub_card]; exact hT2
      obtain ⟨u, hu_mem, hu_max⟩ :=
        Finset.exists_max_image deepCand (fun w => (hTree.pathTo r₀ w).length) hdeep_ne
      have hu_ge2 : 2 ≤ (treeSubtree hTree r₀ u ∩ Tsub).card := (Finset.mem_filter.mp hu_mem).2
      let Ssub : Finset (V_H : Set V) := treeSubtree hTree r₀ u
      let Sverts : Finset V := Ssub.image Subtype.val
      let Sedges : Finset (Sym2 V) := H.filter (fun e => ∀ w ∈ e, w ∈ Sverts)
      have hSverts_sub : Sverts ⊆ V_H := fun w hw => by
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hw; exact x.2
      have hSverts_inter : (Sverts ∩ T).card = (Ssub ∩ Tsub).card := by
        symm
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_inter] at hx ⊢
          exact ⟨Finset.mem_image_of_mem _ hx.1, (Finset.mem_filter.mp hx.2).2⟩
        · intro x _ y _ hEq; exact Subtype.ext hEq
        · intro w hw
          rw [Finset.mem_inter] at hw
          obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hw.1
          exact ⟨x, Finset.mem_inter.mpr
            ⟨hxS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩⟩, rfl⟩
      have hSsub_tree : (K.induce (Ssub : Set (V_H : Set V))).IsTree :=
        treeSubtree_induce_isTree hTree r₀ u
      have hSverts_iso : ((edgeGraph H).induce (Sverts : Set V)) ≃g
          K.induce (Ssub : Set (V_H : Set V)) :=
        { toEquiv :=
            { toFun := fun x => ⟨⟨x.1, hSverts_sub x.2⟩, by
                obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp x.2
                have hEq' : y = ⟨x.1, hSverts_sub x.2⟩ := Subtype.ext hEq
                exact hEq' ▸ hy⟩
              invFun := fun y => ⟨y.1.1, Finset.mem_image_of_mem _ y.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
          map_rel_iff' := Iff.rfl }
      have hSverts_tree : ((edgeGraph H).induce (Sverts : Set V)).IsTree := by
        refine ⟨hSverts_iso.connected_iff.mpr hSsub_tree.connected, fun {v} p hp => ?_⟩
        exact hSsub_tree.isAcyclic (p.map hSverts_iso.toHom) (hp.map hSverts_iso.injective)
      have hSverts_card2 : 2 ≤ Sverts.card := by
        have h1 : (Sverts ∩ T).card ≤ Sverts.card := Finset.card_le_card Finset.inter_subset_left
        have h2 : 2 ≤ (Sverts ∩ T).card := by rw [hSverts_inter]; exact hu_ge2
        omega
      have hedgeVerts_S : edgeVerts Sedges = Sverts :=
        edgeVerts_filter_eq hSverts_card2 hSverts_tree.connected
      have hchild_lt : ∀ c : (V_H : Set V), c ≠ r₀ → hTree.parent r₀ c = u →
          (treeSubtree hTree r₀ c ∩ Tsub).card ≤ 1 := by
        intro c hcr hpc
        by_contra hge2; push Not at hge2
        have hle := hu_max c (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge2⟩)
        have hlen := hTree.length_pathTo_parent r₀ hcr
        rw [hpc] at hlen; omega
      have hnonroot : ∀ x ∈ Ssub, x ≠ u →
          K.degree x ≤ 2 ∧ (x ∈ Tsub → K.degree x = 1) := by
        intro x hx hxu
        suffices h : ∃ c : (V_H : Set V), c ≠ r₀ ∧ hTree.parent r₀ c = u ∧
            x ∈ treeSubtree hTree r₀ c by
          obtain ⟨c, hcr, hpc, hxc⟩ := h
          exact child_branch_props hTree r₀ c hcr hleaves_sub (hchild_lt c hcr hpc) x hxc
        induction hlen : (hTree.pathTo r₀ x).length generalizing x with
        | zero =>
          have hxr : x = r₀ := by
            by_contra h; have := hTree.length_pathTo_parent r₀ h; omega
          rw [hxr] at hx
          rw [mem_treeSubtree_iff, hTree.pathTo_self, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at hx
          exact (hxu (hxr.trans hx.symm)).elim
        | succ k ihx =>
          obtain ⟨hxr, hp⟩ := parent_mem_treeSubtree hTree r₀ u x hx hxu
          by_cases hpu : hTree.parent r₀ x = u
          · exact ⟨x, hxr, hpu, self_mem_treeSubtree hTree r₀ x⟩
          · have hlp := hTree.length_pathTo_parent r₀ hxr
            obtain ⟨c, hcr, hpc, hpc'⟩ := ihx (hTree.parent r₀ x) hp hpu (by omega)
            exact ⟨c, hcr, hpc, mem_treeSubtree_of_parent hTree r₀ c x hxr hpc'⟩
      have hS_isTSpider : IsTSpider G T Sedges u.1 := by
        have hdeg_eq : ∀ x : (V_H : Set V), (hx : x ∈ Ssub) → x ≠ u →
            edgeDeg Sedges x.1 = K.degree x := by
          intro x hx hxu
          have hxS : x.1 ∈ Sverts := Finset.mem_image_of_mem _ hx
          rw [edgeDeg_filter_eq_induce_degree hHG hxS, SimpleGraph.degree, SimpleGraph.degree]
          refine Finset.card_bij (fun y _ => (⟨y.1, hSverts_sub y.2⟩ : (V_H : Set V))) ?_ ?_ ?_
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy ⊢
            exact hy
          · intro y₁ _ y₂ _ hEq
            exact Subtype.ext (by simpa using congrArg Subtype.val hEq)
          · intro y hy
            rw [SimpleGraph.mem_neighborFinset] at hy
            have hyS : y ∈ Ssub := by
              rw [hTree.adj_iff_parent r₀] at hy
              rcases hy with ⟨_, rfl⟩ | ⟨hyr, rfl⟩
              · exact (parent_mem_treeSubtree hTree r₀ u x hx hxu).2
              · exact mem_treeSubtree_of_parent hTree r₀ u y hyr (by simpa using hx)
            have hySv : y.1 ∈ Sverts := Finset.mem_image_of_mem _ hyS
            exact ⟨⟨y.1, hySv⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hy, Subtype.ext rfl⟩
        rw [isTSpider_iff, isSpider_iff, hedgeVerts_S]
        refine ⟨⟨fun e he => hHG e (Finset.mem_filter.mp he).1,
            Finset.mem_image_of_mem _ (self_mem_treeSubtree hTree r₀ u), hSverts_card2, ?_, ?_⟩,
            ?_, ?_, ?_⟩
        · rw [induce_edgeGraph_filter_eq]; exact hSverts_tree
        · intro v hv hvne
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          have hxu : x ≠ u := fun h => hvne (congrArg Subtype.val h)
          rw [hdeg_eq x hx hxu]; exact (hnonroot x hx hxu).1
        · intro v hv hvT
          by_cases hvne : v = u.1
          · exact Or.inl hvne
          · right
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
            have hxu : x ≠ u := fun h => hvne (congrArg Subtype.val h)
            rw [hdeg_eq x hx hxu]
            exact (hnonroot x hx hxu).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩)
        · intro v hv hvne hdeg1
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          have hxu : x ≠ u := fun h => hvne (congrArg Subtype.val h)
          rw [hdeg_eq x hx hxu] at hdeg1; exact hleaf x hdeg1
        · rw [hSverts_inter]; exact hu_ge2
      let Rsub : Finset (V_H : Set V) := Finset.univ \ Ssub
      let Rverts : Finset V := V_H \ Sverts
      have hR_inter_eq : (Rverts ∩ T).card = (Rsub ∩ Tsub).card := by
        symm
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_inter, Finset.mem_sdiff] at hx
          refine Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨x.2, ?_⟩,
            (Finset.mem_filter.mp hx.2).2⟩
          intro hmem
          obtain ⟨y, hy, hEq⟩ := Finset.mem_image.mp hmem
          exact hx.1.2 ((Subtype.ext hEq) ▸ hy)
        · intro x _ y _ hEq; exact Subtype.ext hEq
        · intro w hw
          rw [Finset.mem_inter, Finset.mem_sdiff] at hw
          refine ⟨⟨w, hw.1.1⟩, Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ _, fun hmem => hw.1.2 (Finset.mem_image_of_mem _ hmem)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw.2⟩⟩, rfl⟩
      by_cases hR0 : (Rverts ∩ T).card = 0
      · refine ⟨{(Sedges, u.1)}, ?_, by rw [Finset.coe_singleton]; exact Set.pairwise_singleton _ _,
          ?_⟩
        · intro p hp
          rw [Finset.mem_singleton] at hp; subst hp
          exact ⟨hS_isTSpider, Finset.filter_subset _ _, hedgeVerts_S ▸ hSverts_sub⟩
        · intro t ht
          refine ⟨(Sedges, u.1), Finset.mem_singleton_self _, ?_⟩
          have htS : t ∈ Sverts := by
            by_contra hnt
            have : t ∈ Rverts ∩ T :=
              Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hTV ht, hnt⟩, ht⟩
            have hpos := Finset.card_pos.mpr ⟨t, this⟩
            omega
          rw [hedgeVerts_S]; exact htS
      · by_cases hR1 : (Rverts ∩ T).card = 1
        · have hur : u ≠ r₀ := by
            rintro rfl
            have hEq : Rsub = ∅ := by
              ext x; simp [Rsub, Ssub, mem_treeSubtree_root]
            rw [hEq, Finset.empty_inter, Finset.card_empty] at hR_inter_eq
            omega
          let Hclean : Finset (Sym2 V) := H.filter (fun e => ∀ w ∈ e, w ∈ V_H)
          have hV_card2 : 2 ≤ V_H.card := le_trans hT2 (Finset.card_le_card hTV)
          have hedgeVerts_H : edgeVerts Hclean = V_H :=
            edgeVerts_filter_eq hV_card2 hTree.connected
          have hAll_isTSpider : IsTSpider G T Hclean u.1 := by
            rw [isTSpider_iff, isSpider_iff, hedgeVerts_H]
            have hprop_all : ∀ x : (V_H : Set V), x ≠ u →
                K.degree x ≤ 2 ∧ (x ∈ Tsub → K.degree x = 1) := by
              intro x hxu
              by_cases hxS : x ∈ Ssub
              · exact hnonroot x hxS hxu
              · have hxR : x ∈ treeSubtree hTree u (hTree.parent r₀ u) := by
                  rw [← compl_treeSubtree_eq_rerooted hTree r₀ u hur]
                  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hxS⟩
                have hp_ne_u : hTree.parent r₀ u ≠ u := (hTree.adj_parent r₀ hur).ne.symm
                have hcardR : (treeSubtree hTree u (hTree.parent r₀ u) ∩ Tsub).card ≤ 1 := by
                  rw [← compl_treeSubtree_eq_rerooted hTree r₀ u hur]
                  change (Rsub ∩ Tsub).card ≤ 1
                  omega
                exact child_branch_props hTree u (hTree.parent r₀ u) hp_ne_u
                  hleaves_sub hcardR x hxR
            refine ⟨⟨fun e he => hHG e (Finset.mem_filter.mp he).1, u.2, hV_card2, ?_, ?_⟩,
                ?_, ?_, ?_⟩
            · rw [induce_edgeGraph_filter_eq]; exact hTree
            · intro v hv hvne
              rw [edgeDeg_filter_eq_induce_degree hHG hv]
              exact (hprop_all ⟨v, hv⟩ (fun h => hvne (congrArg Subtype.val h))).1
            · intro v hv hvT
              by_cases hvne : v = u.1
              · exact Or.inl hvne
              · right
                rw [edgeDeg_filter_eq_induce_degree hHG hv]
                exact (hprop_all ⟨v, hv⟩ (fun h => hvne (congrArg Subtype.val h))).2
                  (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvT⟩)
            · intro v hv hvne hdeg1
              rw [edgeDeg_filter_eq_induce_degree hHG hv] at hdeg1
              exact hleaf ⟨v, hv⟩ hdeg1
            · rw [Finset.inter_eq_right.mpr hTV]; exact hT2
          refine ⟨{(Hclean, u.1)}, ?_,
            by rw [Finset.coe_singleton]; exact Set.pairwise_singleton _ _, ?_⟩
          · intro p hp
            rw [Finset.mem_singleton] at hp; subst hp
            exact ⟨hAll_isTSpider, Finset.filter_subset _ _, by rw [hedgeVerts_H]⟩
          · intro t ht
            exact ⟨(Hclean, u.1), Finset.mem_singleton_self _, by rw [hedgeVerts_H]; exact hTV ht⟩
        · have hR2 : 2 ≤ (Rverts ∩ T).card := by omega
          have hur : u ≠ r₀ := by
            rintro rfl
            have hEq : Rsub = ∅ := by
              ext x; simp [Rsub, Ssub, mem_treeSubtree_root]
            rw [hEq, Finset.empty_inter, Finset.card_empty] at hR_inter_eq
            omega
          have hR_lt : Rverts.card < n := by
            rw [← hn]
            refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.sdiff_subset, fun hEq => ?_⟩)
            have hu_in_R : u.1 ∈ Rverts := by rw [hEq]; exact u.2
            exact (Finset.mem_sdiff.mp hu_in_R).2
              (Finset.mem_image_of_mem _ (self_mem_treeSubtree hTree r₀ u))
          have hRsub_tree : (K.induce (Rsub : Set (V_H : Set V))).IsTree :=
            compl_treeSubtree_induce_isTree hTree r₀ u hur
          have hRverts_iso : ((edgeGraph H).induce (Rverts : Set V)) ≃g
              K.induce (Rsub : Set (V_H : Set V)) :=
            { toEquiv :=
                { toFun := fun x => ⟨⟨x.1, (Finset.mem_sdiff.mp x.2).1⟩,
                    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hmem =>
                      (Finset.mem_sdiff.mp x.2).2 (Finset.mem_image_of_mem _ hmem)⟩⟩
                  invFun := fun y => ⟨y.1.1, Finset.mem_sdiff.mpr ⟨y.1.2, fun hmem => by
                    obtain ⟨z, hz, hEq⟩ := Finset.mem_image.mp hmem
                    exact (Finset.mem_sdiff.mp y.2).2 ((Subtype.ext hEq) ▸ hz)⟩⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
              map_rel_iff' := Iff.rfl }
          have hRverts_tree : ((edgeGraph H).induce (Rverts : Set V)).IsTree := by
            refine ⟨hRverts_iso.connected_iff.mpr hRsub_tree.connected, fun {v} p hp => ?_⟩
            exact hRsub_tree.isAcyclic (p.map hRverts_iso.toHom) (hp.map hRverts_iso.injective)
          obtain ⟨𝒮', h𝒮'_sp, h𝒮'_disj, h𝒮'_cov⟩ :=
            ih Rverts.card hR_lt hHG hRverts_tree Finset.inter_subset_left hR2 rfl
          have hDisjSR : Disjoint Sverts Rverts := Finset.disjoint_sdiff
          refine ⟨insert (Sedges, u.1) 𝒮', ?_, ?_, ?_⟩
          · intro p hp
            rw [Finset.mem_insert] at hp
            rcases hp with rfl | hp'
            · exact ⟨hS_isTSpider, Finset.filter_subset _ _, hedgeVerts_S ▸ hSverts_sub⟩
            · obtain ⟨hsp', hsubH', hsubR'⟩ := h𝒮'_sp p hp'
              have hsp : IsTSpider G T p.1 p.2 := by
                rw [isTSpider_iff] at hsp' ⊢
                refine ⟨hsp'.1, fun v hv hvT =>
                    hsp'.2.1 v hv (Finset.mem_inter.mpr ⟨hsubR' hv, hvT⟩),
                  fun v hv hvr hd => (Finset.mem_inter.mp (hsp'.2.2.1 v hv hvr hd)).2, ?_⟩
                have hEqInt : edgeVerts p.1 ∩ (Rverts ∩ T) = edgeVerts p.1 ∩ T := by
                  ext w
                  simp only [Finset.mem_inter]
                  exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨h1, hsubR' h1, h3⟩⟩
                rw [← hEqInt]; exact hsp'.2.2.2
              exact ⟨hsp, hsubH', hsubR'.trans Finset.sdiff_subset⟩
          · rw [Finset.coe_insert, Set.pairwise_insert]
            refine ⟨h𝒮'_disj, fun p hp _ => ?_⟩
            have hsubR := (h𝒮'_sp p hp).2.2
            have hd : Disjoint (edgeVerts Sedges) (edgeVerts p.1) := by
              rw [hedgeVerts_S]
              exact Disjoint.mono_right hsubR hDisjSR
            exact ⟨hd, hd.symm⟩
          · intro t ht
            by_cases htS : t ∈ Sverts
            · exact ⟨(Sedges, u.1), Finset.mem_insert_self _ _, hedgeVerts_S ▸ htS⟩
            · obtain ⟨p, hp, htp⟩ :=
                h𝒮'_cov t (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hTV ht, htS⟩, ht⟩)
              exact ⟨p, Finset.mem_insert_of_mem hp, htp⟩

end KleinRaviDecomposition

section SpiderShortestPaths

variable {V : Type*}

/-- The real cost of a walk `p`, summing edge costs along `p.edges`. -/
def walkRealCost (c : Sym2 V → ℝ) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : ℝ :=
  (p.edges.map c).sum

theorem walkRealCost_eq_sum_toFinset_of_isPath [DecidableEq V] {G : SimpleGraph V}
    (c : Sym2 V → ℝ) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    walkRealCost c p = edgeSetCost c p.edges.toFinset := by
  rw [walkRealCost, edgeSetCost_eq_sum, List.sum_toFinset _ hp.edges_nodup]

theorem edgeSetCost_toFinset_le_walkRealCost [DecidableEq V] {G : SimpleGraph V}
    {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e) {u v : V} (p : G.Walk u v) :
    edgeSetCost c p.edges.toFinset ≤ walkRealCost c p := by
  rw [walkRealCost, edgeSetCost_eq_sum]
  generalize p.edges = l
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
    by_cases ha : a ∈ t.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      linarith [hc a]
    · rw [Finset.sum_insert ha]
      linarith

private theorem sum_biUnion_le_sum_of_nonneg {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have h2 : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

/-- For every finite graph `(G, c)` with `c ≥ 0` and reachable pair `(u, v)`, there exists a
minimum-cost path from `u` to `v`. -/
theorem exists_shortest_path [Finite V] {G : SimpleGraph V} {c : Sym2 V → ℝ}
    (hc : ∀ e, 0 ≤ c e) {u v : V} (hreach : G.Reachable u v) :
    ∃ p : G.Walk u v, p.IsPath ∧ ∀ q : G.Walk u v, walkRealCost c p ≤ walkRealCost c q := by
  let _ : Fintype V := Fintype.ofFinite V
  classical
  have hbypass : ∀ q : G.Walk u v, walkRealCost c q.toPath.1 ≤ walkRealCost c q := by
    intro q
    rw [walkRealCost_eq_sum_toFinset_of_isPath c q.toPath.2]
    have hsub : q.toPath.1.edges.toFinset ⊆ q.edges.toFinset := by
      intro e he
      rw [List.mem_toFinset] at he ⊢
      exact SimpleGraph.Walk.edges_bypass_subset_edges q he
    exact (edgeSetCost_mono hc hsub).trans (edgeSetCost_toFinset_le_walkRealCost hc q)
  -- Paths in a finite graph are finite via injection into length-bounded lists
  have hfin : Finite {p : G.Walk u v // p.IsPath} := by
    let toVec : {p : G.Walk u v // p.IsPath} → (Fin (Fintype.card V + 1) → Option V) :=
      fun p i => p.1.support[i.1]?
    have hinj : Function.Injective toVec := by
      intro p₁ p₂ hEq
      apply Subtype.ext
      apply SimpleGraph.Walk.ext_support
      have hlen₁ : p₁.1.support.length ≤ Fintype.card V :=
        p₁.2.support_nodup.length_le_card
      have hlen₂ : p₂.1.support.length ≤ Fintype.card V :=
        p₂.2.support_nodup.length_le_card
      apply List.ext_getElem?
      intro i
      by_cases hi : i < Fintype.card V + 1
      · exact congrFun hEq ⟨i, hi⟩
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    exact Finite.of_injective toVec hinj
  let _ : Fintype {p : G.Walk u v // p.IsPath} := Fintype.ofFinite _
  have hne : (Finset.univ : Finset {p : G.Walk u v // p.IsPath}).Nonempty := by
    obtain ⟨p, hp⟩ := hreach.exists_isPath
    exact ⟨⟨p, hp⟩, Finset.mem_univ _⟩
  obtain ⟨p₀, _, hp₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset {p : G.Walk u v // p.IsPath})
      (fun x => walkRealCost c x.1) hne
  exact ⟨p₀.1, p₀.2, fun q =>
    (hp₀_min ⟨q.toPath.1, q.toPath.2⟩ (Finset.mem_univ _)).trans (hbypass q)⟩

variable [Fintype V] [DecidableEq V]

/-- In a `T`-spider `(S, r)` with nonnegative edge costs, the paths from the root `r` to distinct
non-root terminals in `L = (edgeVerts S ∩ T).erase r` are edge-disjoint, so the sum of their
walk costs is at most `c(S)`. -/
theorem sum_spider_leg_costs_le {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {T : Finset V} {S : Finset (Sym2 V)} {r : V} (hsp : IsTSpider G T S r) :
    ∃ leg : ∀ t ∈ (edgeVerts S ∩ T).erase r, G.Walk r t,
      ∑ t : ((edgeVerts S ∩ T).erase r : Set V), walkRealCost c (leg t.1 t.2) ≤
        edgeSetCost c S := by
  classical
  obtain ⟨hSpider, hT_rl, _, _⟩ := isTSpider_iff.mp hsp
  obtain ⟨hSG, hr_mem, _, hTree, hdeg_le⟩ := isSpider_iff.mp hSpider
  let K := (edgeGraph S).induce (edgeVerts S : Set V)
  let rK : (edgeVerts S : Set V) := ⟨r, hr_mem⟩
  let L : Finset V := (edgeVerts S ∩ T).erase r
  have hL_sub : ∀ t ∈ L, t ∈ edgeVerts S := fun t ht =>
    (Finset.mem_inter.mp (Finset.mem_erase.mp ht).2).1
  let hincK : K →g edgeGraph S :=
    (SimpleGraph.Embedding.induce (G := edgeGraph S) (edgeVerts S : Set V)).toHom
  let hinc : K →g G := (SimpleGraph.Hom.ofLE (edgeGraph_le_of_subset hSG)).comp hincK
  have hinc_apply : ∀ x : (edgeVerts S : Set V), hinc x = x.1 := fun _ => rfl
  have hinc_inj : Function.Injective hinc := fun a b h => Subtype.ext h
  let legK (t : V) (ht : t ∈ L) : K.Walk rK ⟨t, hL_sub t ht⟩ :=
    (hTree.pathTo rK ⟨t, hL_sub t ht⟩).reverse
  let leg (t : V) (ht : t ∈ L) : G.Walk r t :=
    ((legK t ht).map hinc).copy (hinc_apply rK) (hinc_apply ⟨t, hL_sub t ht⟩)
  refine ⟨leg, ?_⟩
  have hleg_edges : ∀ (t : V) (ht : t ∈ L),
      (leg t ht).edges = ((legK t ht).map hincK).edges := by
    intro t ht
    simp only [leg, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map]
    rfl
  have hleg_edges_sub : ∀ (t : V) (ht : t ∈ L), (leg t ht).edges.toFinset ⊆ S := by
    intro t ht e he
    rw [List.mem_toFinset, hleg_edges t ht] at he
    exact mem_of_mem_walk_edges he
  have hleg_disj : ∀ (t₁ : V) (ht₁ : t₁ ∈ L) (t₂ : V) (ht₂ : t₂ ∈ L), t₁ ≠ t₂ →
      Disjoint (leg t₁ ht₁).edges.toFinset (leg t₂ ht₂).edges.toFinset := by
    intro t₁ ht₁ t₂ ht₂ hne
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [List.mem_toFinset] at he₁ he₂
    have hmap₁ : e ∈ (legK t₁ ht₁).edges.map (Sym2.map hinc) := by
      simpa [leg, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map] using he₁
    have hmap₂ : e ∈ (legK t₂ ht₂).edges.map (Sym2.map hinc) := by
      simpa [leg, SimpleGraph.Walk.edges_copy, SimpleGraph.Walk.edges_map] using he₂
    rw [List.mem_map] at hmap₁ hmap₂
    obtain ⟨e₁, he₁K, rfl⟩ := hmap₁
    obtain ⟨e₂, he₂K, hEqe⟩ := hmap₂
    have heEq : e₁ = e₂ := Sym2.map.injective hinc_inj hEqe.symm
    subst heEq
    have he₁_p1 : e₁ ∈ (hTree.pathTo rK ⟨t₁, hL_sub t₁ ht₁⟩).edges := by
      simpa [legK, SimpleGraph.Walk.edges_reverse] using he₁K
    have he₁_p2 : e₁ ∈ (hTree.pathTo rK ⟨t₂, hL_sub t₂ ht₂⟩).edges := by
      simpa [legK, SimpleGraph.Walk.edges_reverse] using he₂K
    induction e₁ using Sym2.ind with
    | _ x y =>
      have hxy_adj : K.Adj x y := SimpleGraph.Walk.edges_subset_edgeSet _ he₁_p1
      have hx_in1 : x ∈ (hTree.pathTo rK ⟨t₁, hL_sub t₁ ht₁⟩).support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he₁_p1
      have hy_in1 : y ∈ (hTree.pathTo rK ⟨t₁, hL_sub t₁ ht₁⟩).support :=
        SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he₁_p1
      have hx_in2 : x ∈ (hTree.pathTo rK ⟨t₂, hL_sub t₂ ht₂⟩).support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he₁_p2
      have hy_in2 : y ∈ (hTree.pathTo rK ⟨t₂, hL_sub t₂ ht₂⟩).support :=
        SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he₁_p2
      have hex_w : ∃ w : (edgeVerts S : Set V), w ≠ rK ∧
          (⟨t₁, hL_sub t₁ ht₁⟩ : (edgeVerts S : Set V)) ∈ treeSubtree hTree rK w ∧
          (⟨t₂, hL_sub t₂ ht₂⟩ : (edgeVerts S : Set V)) ∈ treeSubtree hTree rK w := by
        by_cases hxr : x = rK
        · exact ⟨y, hxr ▸ hxy_adj.ne.symm, (mem_treeSubtree_iff _ _ _ _).mpr hy_in1,
            (mem_treeSubtree_iff _ _ _ _).mpr hy_in2⟩
        · exact ⟨x, hxr, (mem_treeSubtree_iff _ _ _ _).mpr hx_in1,
            (mem_treeSubtree_iff _ _ _ _).mpr hx_in2⟩
      obtain ⟨w, hwr, hw1, hw2⟩ := hex_w
      let cand : Finset (edgeVerts S : Set V) :=
        (treeSubtree hTree rK w).filter (fun z =>
          (⟨t₁, hL_sub t₁ ht₁⟩ : (edgeVerts S : Set V)) ∈ treeSubtree hTree rK z ∧
          (⟨t₂, hL_sub t₂ ht₂⟩ : (edgeVerts S : Set V)) ∈ treeSubtree hTree rK z)
      have hcand_ne : cand.Nonempty :=
        ⟨w, Finset.mem_filter.mpr ⟨self_mem_treeSubtree _ _ _, hw1, hw2⟩⟩
      obtain ⟨v, hv_mem, hv_max⟩ :=
        Finset.exists_max_image cand (fun z => (hTree.pathTo rK z).length) hcand_ne
      obtain ⟨hv_sub, hv1, hv2⟩ := Finset.mem_filter.mp hv_mem
      have hvr : v ≠ rK := by
        rintro rfl
        rw [mem_treeSubtree_iff, hTree.pathTo_self, SimpleGraph.Walk.support_nil,
          List.mem_singleton] at hv_sub
        exact hwr hv_sub
      have hdeg_K : ∀ z : (edgeVerts S : Set V), K.degree z = edgeDeg S z.1 := by
        intro z
        have hEqS : S.filter (fun f => ∀ a ∈ f, a ∈ edgeVerts S) = S := by
          ext f
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hf a ha
          exact mem_edgeVerts_iff.mpr ⟨f, hf, ha⟩
        have h := edgeDeg_filter_eq_induce_degree hSG z.2
        rw [hEqS] at h
        exact h.symm
      have hvt_ne : ∀ (t : V) (ht : t ∈ L), v ≠ ⟨t, hL_sub t ht⟩ := by
        intro t ht hEq
        have ht_ne_r : t ≠ r := (Finset.mem_erase.mp ht).1
        have htT : t ∈ T := (Finset.mem_inter.mp (Finset.mem_erase.mp ht).2).2
        have ht_deg1 : edgeDeg S t = 1 := (hT_rl t (hL_sub t ht) htT).resolve_left ht_ne_r
        have hv_deg1 : K.degree v = 1 := by rw [hdeg_K, hEq]; exact ht_deg1
        have hsing : ∀ z ∈ treeSubtree hTree rK v, z = v := by
          intro z hz
          by_contra hzv
          have hch : ∃ c : (edgeVerts S : Set V), c ≠ rK ∧ hTree.parent rK c = v := by
            induction hlz : (hTree.pathTo rK z).length generalizing z with
            | zero =>
              have hzr : z = rK := by
                by_contra h; have := hTree.length_pathTo_parent rK h; omega
              rw [hzr] at hz
              rw [mem_treeSubtree_iff, hTree.pathTo_self, SimpleGraph.Walk.support_nil,
                List.mem_singleton] at hz
              exact (hvr hz).elim
            | succ k ihz =>
              obtain ⟨hzr, hp⟩ := parent_mem_treeSubtree hTree rK v z hz hzv
              by_cases hpv : hTree.parent rK z = v
              · exact ⟨z, hzr, hpv⟩
              · have hlp := hTree.length_pathTo_parent rK hzr
                exact ihz (hTree.parent rK z) hp hpv (by omega)
          obtain ⟨c, hcr, hpc⟩ := hch
          have hadj_c : K.Adj v c := (hTree.adj_iff_parent rK).mpr (Or.inr ⟨hcr, hpc⟩)
          have hadj_p : K.Adj v (hTree.parent rK v) := hTree.adj_parent rK hvr
          have hc_ne_p : c ≠ hTree.parent rK v := by
            intro hEq'
            have h1 := hTree.length_pathTo_parent rK hcr
            have h2 := hTree.length_pathTo_parent rK hvr
            rw [hpc] at h1; rw [hEq'] at h1; omega
          have hpair : ({c, hTree.parent rK v} : Finset (edgeVerts S : Set V)) ⊆
              K.neighborFinset v := by
            intro a ha
            simp only [Finset.mem_insert, Finset.mem_singleton] at ha
            rcases ha with h1 | h2
            · rw [h1, SimpleGraph.mem_neighborFinset]; exact hadj_c
            · rw [h2, SimpleGraph.mem_neighborFinset]; exact hadj_p
          have h2 : 2 ≤ K.degree v := by
            rw [SimpleGraph.degree]
            simpa [Finset.card_pair hc_ne_p] using Finset.card_le_card hpair
          omega
        have h1 := hsing _ hv1
        have h2 := hsing _ hv2
        exact hne (congrArg Subtype.val (h1.trans h2.symm))
      have hclimb : ∀ (z : (edgeVerts S : Set V)), z ∈ treeSubtree hTree rK v → z ≠ v →
          ∃ c : (edgeVerts S : Set V), c ≠ rK ∧ hTree.parent rK c = v ∧
            z ∈ treeSubtree hTree rK c := by
        intro z hz hzv
        induction hlz : (hTree.pathTo rK z).length generalizing z with
        | zero =>
          have hzr : z = rK := by
            by_contra h; have := hTree.length_pathTo_parent rK h; omega
          rw [hzr] at hz
          rw [mem_treeSubtree_iff, hTree.pathTo_self, SimpleGraph.Walk.support_nil,
            List.mem_singleton] at hz
          exact (hvr hz).elim
        | succ k ihz =>
          obtain ⟨hzr, hp⟩ := parent_mem_treeSubtree hTree rK v z hz hzv
          by_cases hpv : hTree.parent rK z = v
          · exact ⟨z, hzr, hpv, self_mem_treeSubtree hTree rK z⟩
          · have hlp := hTree.length_pathTo_parent rK hzr
            obtain ⟨c, hcr, hpc, hpc'⟩ := ihz (hTree.parent rK z) hp hpv (by omega)
            exact ⟨c, hcr, hpc, mem_treeSubtree_of_parent hTree rK c z hzr hpc'⟩
      obtain ⟨c₁, hc₁r, hpc₁, h1c₁⟩ := hclimb _ hv1 (Ne.symm (hvt_ne t₁ ht₁))
      obtain ⟨c₂, hc₂r, hpc₂, h2c₂⟩ := hclimb _ hv2 (Ne.symm (hvt_ne t₂ ht₂))
      have hc_ne : c₁ ≠ c₂ := by
        intro hEq
        subst hEq
        have hc₁_cand : c₁ ∈ cand := Finset.mem_filter.mpr
          ⟨mem_treeSubtree_of_parent hTree rK w c₁ hc₁r (hpc₁ ▸ hv_sub), h1c₁, h2c₂⟩
        have hle := hv_max c₁ hc₁_cand
        have hlen := hTree.length_pathTo_parent rK hc₁r
        rw [hpc₁] at hlen
        omega
      have hc₁_ne_p : c₁ ≠ hTree.parent rK v := by
        intro h; have h1 := hTree.length_pathTo_parent rK hc₁r
        have h2 := hTree.length_pathTo_parent rK hvr; rw [hpc₁, h] at h1; omega
      have hc₂_ne_p : c₂ ≠ hTree.parent rK v := by
        intro h; have h1 := hTree.length_pathTo_parent rK hc₂r
        have h2 := hTree.length_pathTo_parent rK hvr; rw [hpc₂, h] at h1; omega
      have htriple : ({hTree.parent rK v, c₁, c₂} : Finset (edgeVerts S : Set V)) ⊆
          K.neighborFinset v := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with h1 | h2 | h3
        · rw [h1, SimpleGraph.mem_neighborFinset]; exact hTree.adj_parent rK hvr
        · rw [h2, SimpleGraph.mem_neighborFinset]
          exact (hTree.adj_iff_parent rK).mpr (Or.inr ⟨hc₁r, hpc₁⟩)
        · rw [h3, SimpleGraph.mem_neighborFinset]
          exact (hTree.adj_iff_parent rK).mpr (Or.inr ⟨hc₂r, hpc₂⟩)
      have hcard3 : ({hTree.parent rK v, c₁, c₂} : Finset (edgeVerts S : Set V)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hc_ne]
        simp [hc₁_ne_p.symm, hc₂_ne_p.symm]
      have hdeg3 : 3 ≤ K.degree v := by
        rw [SimpleGraph.degree, ← hcard3]; exact Finset.card_le_card htriple
      have hdeg2 : edgeDeg S v.1 ≤ 2 := hdeg_le v.1 v.2 (fun h => hvr (Subtype.ext h))
      rw [hdeg_K] at hdeg3
      omega
  have hwalk_eq : ∀ (x : (L : Set V)),
      walkRealCost c (leg x.1 x.2) = edgeSetCost c (leg x.1 x.2).edges.toFinset := by
    intro x
    have hp : (leg x.1 x.2).IsPath := by
      have hp0 : ((legK x.1 x.2).map hinc).IsPath :=
        ((hTree.isPath_pathTo rK ⟨x.1, hL_sub x.1 x.2⟩).reverse).map hinc_inj
      rw [SimpleGraph.Walk.isPath_def]
      simpa [leg, SimpleGraph.Walk.support_copy] using hp0.support_nodup
    exact walkRealCost_eq_sum_toFinset_of_isPath c hp
  calc ∑ x : (L : Set V), walkRealCost c (leg x.1 x.2)
      = ∑ x : (L : Set V), ∑ e ∈ (leg x.1 x.2).edges.toFinset, c e := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [hwalk_eq x, edgeSetCost_eq_sum]
    _ = ∑ e ∈ Finset.univ.biUnion (fun x : (L : Set V) => (leg x.1 x.2).edges.toFinset), c e := by
        symm
        refine Finset.sum_biUnion fun x _ y _ hxy => hleg_disj x.1 x.2 y.1 y.2
          (fun h => hxy (Subtype.ext h))
    _ ≤ ∑ e ∈ S, c e := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hc e)
        intro e he
        rw [Finset.mem_biUnion] at he
        obtain ⟨x, _, hex⟩ := he
        exact hleg_edges_sub x.1 x.2 hex
    _ = edgeSetCost c S := (edgeSetCost_eq_sum c S).symm

/-- **Klein–Ravi minimum-density spider candidate** (`main.tex:608-609`): given `G`, `c ≥ 0`,
and a `T`-spider `(S_star, r)` (for `T = terminals ℱ` of a disjointness-compliable family `ℱ`
with `∅ ∉ ℱ`), taking the union of shortest paths from `r` to each non-root terminal of `S_star`
yields an edge set `S_cand ⊆ E(G)` with `c(S_cand) ≤ c(S_star)` and
`Δ(S_cand) ≥ |S_star ∩ T| - 1 ≥ 1`. -/
theorem exists_kr_spider_candidate {G : SimpleGraph V} {c : Sym2 V → ℝ} (hc : ∀ e, 0 ≤ c e)
    {ℱ : Set (Finset V)} (hℱ : IsDisjointnessCompliable ℱ) (hempty : (∅ : Finset V) ∉ ℱ)
    {S_star : Finset (Sym2 V)} {r : V} (hsp : IsTSpider G (terminals ℱ) S_star r) :
    ∃ S_cand : Finset (Sym2 V),
      (∀ e ∈ S_cand, e ∈ G.edgeSet) ∧
      1 ≤ coreReduction ℱ S_cand ∧
      edgeSetCost c S_cand ≤ edgeSetCost c S_star ∧
      (edgeVerts S_star ∩ terminals ℱ).card - 1 ≤ coreReduction ℱ S_cand := by
  classical
  obtain ⟨leg, hleg_sum⟩ := sum_spider_leg_costs_le hc hsp
  let L : Finset V := (edgeVerts S_star ∩ terminals ℱ).erase r
  let K : Finset V := edgeVerts S_star ∩ terminals ℱ
  have hK2 : 2 ≤ K.card := (isTSpider_iff.mp hsp).2.2.2
  have hreachL : ∀ t ∈ L, G.Reachable r t := fun t ht => ⟨leg t ht⟩
  let spath (t : V) (ht : t ∈ L) : G.Walk r t :=
    (exists_shortest_path hc (hreachL t ht)).choose
  have hspath_le : ∀ t (ht : t ∈ L), walkRealCost c (spath t ht) ≤ walkRealCost c (leg t ht) :=
    fun t ht => (exists_shortest_path hc (hreachL t ht)).choose_spec.2 (leg t ht)
  let S_cand : Finset (Sym2 V) := L.attach.biUnion (fun t => (spath t.1 t.2).edges.toFinset)
  have hconnK : ∀ x ∈ K, ∀ y ∈ K, (edgeGraph S_cand).Reachable x y := by
    have hreach_r : ∀ x ∈ K, (edgeGraph S_cand).Reachable r x := by
      intro x hx
      by_cases hxr : x = r
      · subst hxr; exact SimpleGraph.Reachable.refl x
      · have hxL : x ∈ L := Finset.mem_erase.mpr ⟨hxr, hx⟩
        have hwalk_sub : ∀ e ∈ (spath x hxL).edges, e ∈ (edgeGraph S_cand).edgeSet := by
          intro e he
          have heG := SimpleGraph.Walk.edges_subset_edgeSet _ he
          induction e using Sym2.ind with
          | _ a b =>
            rw [SimpleGraph.mem_edgeSet, edgeGraph_adj_iff]
            refine ⟨Finset.mem_biUnion.mpr ⟨⟨x, hxL⟩, Finset.mem_attach _ _,
              List.mem_toFinset.mpr he⟩, G.ne_of_adj (G.mem_edgeSet.mp heG)⟩
        exact ⟨(spath x hxL).transfer (edgeGraph S_cand) hwalk_sub⟩
    intro x hx y hy
    exact (hreach_r x hx).symm.trans (hreach_r y hy)
  have hred : K.card - 1 ≤ coreReduction ℱ S_cand :=
    coreReduction_ge_of_connected_terminals hℱ hempty Finset.inter_subset_right hK2 hconnK
  refine ⟨S_cand, ?_, ?_, ?_, hred⟩
  · intro e he
    rw [Finset.mem_biUnion] at he
    obtain ⟨t, _, het⟩ := he
    rw [List.mem_toFinset] at het
    exact SimpleGraph.Walk.edges_subset_edgeSet _ het
  · exact le_trans (Nat.le_sub_one_of_lt (by omega : 1 < K.card)) hred
  · calc edgeSetCost c S_cand
        = ∑ e ∈ L.attach.biUnion (fun t => (spath t.1 t.2).edges.toFinset), c e :=
          edgeSetCost_eq_sum c S_cand
      _ ≤ ∑ t ∈ L.attach, ∑ e ∈ (spath t.1 t.2).edges.toFinset, c e :=
          sum_biUnion_le_sum_of_nonneg hc
      _ ≤ ∑ t ∈ L.attach, walkRealCost c (spath t.1 t.2) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [← edgeSetCost_eq_sum]
          exact edgeSetCost_toFinset_le_walkRealCost hc (spath t.1 t.2)
      _ ≤ ∑ t ∈ L.attach, walkRealCost c (leg t.1 t.2) :=
          Finset.sum_le_sum fun t _ => hspath_le t.1 t.2
      _ = ∑ t : (L : Set V), walkRealCost c (leg t.1 t.2) := by
          refine Finset.sum_bij (fun x _ => ⟨x.1, x.2⟩) (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Subtype.ext (congrArg Subtype.val h))
            (fun y _ => ⟨⟨y.1, y.2⟩, Finset.mem_attach _ _, rfl⟩) (fun _ _ => rfl)
      _ ≤ edgeSetCost c S_star := hleg_sum

end SpiderShortestPaths

end Papers.arxiv_2512_20180

end
