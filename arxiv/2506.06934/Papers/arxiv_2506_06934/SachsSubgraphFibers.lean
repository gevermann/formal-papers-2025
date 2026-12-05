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

public import Papers.arxiv_2506_06934.AdjPermCycles

import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Cycle-Count Decomposition and Sachs Subgraph Permutation Fibers

This module develops the cycle-count additivity lemmas and the permutation-to-subgraph spanning
correspondence underlying Sachs' coefficient theorem in `arXiv:2506.06934v1` under standard Lean
axioms:

1. **Cycle counts on components and standard graphs**: `cycleCount_of_card_le_two`,
   `cycleCount_cycleGraph_of_three_le`, `iso_cycleCount_eq`, and
   `cycleCount_eq_sum_connectedComponent`.
2. **Permutation-to-Sachs-subgraph spanning relation**: `noncommProd_image_of_injOn`,
   `SpansSubgraph`, `subgraphOfAdjPerm`, `spansSubgraph_subgraphOfAdjPerm`,
   `eq_of_spansSubgraph`, `mem_adjPerms_of_spansSubgraph`,
   `spansSubgraph_sameCycle_iff_reachable`, `twoVertGraphIsoTop`,
   `isSachsSubgraph_and_componentCount_of_spansSubgraph`, and
   `exists_baseCycle_of_sachsComponent`.

## Main declarations

- `Papers.arxiv_2506_06934.cycleCount_of_card_le_two`,
  `Papers.arxiv_2506_06934.cycleCount_cycleGraph_of_three_le`,
  `Papers.arxiv_2506_06934.iso_cycleCount_eq`,
  `Papers.arxiv_2506_06934.cycleCount_eq_sum_connectedComponent`
- `Papers.arxiv_2506_06934.SpansSubgraph`,
  `Papers.arxiv_2506_06934.subgraphOfAdjPerm`,
  `Papers.arxiv_2506_06934.twoVertGraphIsoTop`,
  `Papers.arxiv_2506_06934.isSachsSubgraph_and_componentCount_of_spansSubgraph`,
  `Papers.arxiv_2506_06934.exists_baseCycle_of_sachsComponent`

## Source correspondence

- `double_star_DS.tex`:
  - Structural permutation-to-subgraph fiber infrastructure for `\label{sachs}` (Theorem 3.1).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_06934

open SimpleGraph
open scoped Finset

/-! ### 1. Cycle Counts on Graphs and Connected Components -/

/-- Any simple graph on at most `2` vertices has zero simple cycles. -/
lemma cycleCount_of_card_le_two {W : Type*} [Fintype W] (M : SimpleGraph W)
    (h : Fintype.card W ≤ 2) : cycleCount M = 0 := by
  rw [cycleCount_eq_card_allSimpleCycles, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro γ _
  have h1 := γ.three_le_length
  have h2 := γ.length_le_card
  omega

/-- Every cycle graph `cycleGraph m` with `m ≥ 3` has exactly `1` unoriented simple cycle. -/
lemma cycleCount_cycleGraph_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    cycleCount (cycleGraph m) = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  let Gc := cycleGraph (k + 3)
  let γ₀ : SimpleCycle Gc := SimpleCycle.ofWalk (cycleGraph.cycle k) cycleGraph.isCycle_cycle
  have hedges_eq : ∀ γ : SimpleCycle Gc, γ.edges = Gc.edgeFinset := by
    intro γ
    have h3 : 3 ≤ #γ.edges := by rw [← SimpleCycle.length_def]; exact γ.three_le_length
    obtain ⟨e₀, he₀⟩ := Finset.card_pos.mp (by omega : 0 < #γ.edges)
    have hneS : (cycleVerts γ).Nonempty := by
      induction e₀ using Sym2.ind with
      | _ a b => exact ⟨a, mem_cycleVerts_iff.mpr ⟨s(a, b), he₀, Sym2.mem_mk_left a b⟩⟩
    obtain ⟨u₀, hu₀⟩ := hneS
    have hinc_eq : ∀ x ∈ cycleVerts γ,
        (γ.edges.filter fun e ↦ x ∈ e) = Gc.incidenceFinset x := by
      intro x hx
      refine Finset.eq_of_subset_of_card_le (fun e he ↦ ?_) ?_
      · obtain ⟨heγ, hxe⟩ := Finset.mem_filter.mp he
        exact mem_incidenceFinset.mpr ⟨γ.edges_subset_edgeSet heγ, hxe⟩
      · rw [γ.card_edges_incident_of_mem (mem_cycleVerts_iff.mp hx),
          card_incidenceFinset_eq_degree, cycleGraph_degree_three_le]
    have hstep_closed : ∀ {x y : Fin (k + 3)},
        x ∈ cycleVerts γ → Gc.Adj x y → y ∈ cycleVerts γ := by
      intro x y hx hxy
      have he_mem : s(x, y) ∈ γ.edges.filter fun e ↦ x ∈ e := by
        rw [hinc_eq x hx, mem_incidenceFinset]
        exact (Gc.mem_incidenceSet x y).mpr hxy
      exact mem_cycleVerts_iff.mpr ⟨s(x, y), (Finset.mem_filter.mp he_mem).1,
        Sym2.mem_mk_right x y⟩
    have hall : ∀ y : Fin (k + 3), y ∈ cycleVerts γ := by
      intro y
      obtain ⟨p⟩ := preconnected_cycleGraph u₀ y
      induction p with
      | nil => exact hu₀
      | cons hadj _ ih => exact ih (hstep_closed hu₀ hadj)
    ext e
    refine ⟨fun he ↦ mem_edgeFinset.mpr (γ.edges_subset_edgeSet he), fun he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : Gc.Adj a b := mem_edgeFinset.mp he
      have hmem : s(a, b) ∈ γ.edges.filter fun e' ↦ a ∈ e' := by
        rw [hinc_eq a (hall a), mem_incidenceFinset]
        exact (Gc.mem_incidenceSet a b).mpr hadj
      exact (Finset.mem_filter.mp hmem).1
  have hall_cyc : Gc.allSimpleCycles = {γ₀} := by
    ext γ
    simp only [mem_allSimpleCycles, Finset.mem_singleton, true_iff]
    exact SimpleCycle.ext ((hedges_eq γ).trans (hedges_eq γ₀).symm)
  rw [cycleCount_eq_card_allSimpleCycles, hall_cyc, Finset.card_singleton]

private noncomputable def mapSimpleCycle {W₁ W₂ : Type*} {M₁ : SimpleGraph W₁}
    {M₂ : SimpleGraph W₂} (ψ : M₁ ≃g M₂) (γ : SimpleCycle M₁) : SimpleCycle M₂ :=
  let h := γ.exists_ofWalk_eq
  SimpleCycle.ofWalk (h.choose_spec.choose.map ψ.toHom)
    (h.choose_spec.choose_spec.1.map ψ.injective)

private lemma mem_edges_mapSimpleCycle {W₁ W₂ : Type*} {M₁ : SimpleGraph W₁}
    {M₂ : SimpleGraph W₂} (ψ : M₁ ≃g M₂) (γ : SimpleCycle M₁) (e' : Sym2 W₂) :
    e' ∈ (mapSimpleCycle ψ γ).edges ↔ ∃ e ∈ γ.edges, Sym2.map ψ e = e' := by
  let h := γ.exists_ofWalk_eq
  have hγ : SimpleCycle.ofWalk h.choose_spec.choose h.choose_spec.choose_spec.1 = γ :=
    h.choose_spec.choose_spec.2
  dsimp [mapSimpleCycle]
  rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map]
  exact ⟨fun ⟨e, he, hmap⟩ ↦ ⟨e, hγ ▸ (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr he, hmap⟩,
    fun ⟨e, he, hmap⟩ ↦ ⟨e, (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mp (hγ.symm ▸ he), hmap⟩⟩

/-- Isomorphic simple graphs have the same simple-cycle count `cycleCount`. -/
lemma iso_cycleCount_eq {W₁ W₂ : Type*} {M₁ : SimpleGraph W₁} {M₂ : SimpleGraph W₂}
    (φ : M₁ ≃g M₂) : cycleCount M₁ = cycleCount M₂ := by
  rw [cycleCount_def, cycleCount_def]
  refine Nat.card_congr ⟨mapSimpleCycle φ, mapSimpleCycle φ.symm, fun γ ↦ ?_, fun γ' ↦ ?_⟩
  · apply SimpleCycle.ext; ext e
    rw [mem_edges_mapSimpleCycle]
    refine ⟨?_, fun he ↦ ⟨Sym2.map φ e,
      (mem_edges_mapSimpleCycle φ γ _).mpr ⟨e, he, rfl⟩, by simp [Sym2.map_map]⟩⟩
    rintro ⟨e', he', rfl⟩
    obtain ⟨e₀, he₀, rfl⟩ := (mem_edges_mapSimpleCycle φ γ e').mp he'
    simpa [Sym2.map_map] using he₀
  · apply SimpleCycle.ext; ext e'
    rw [mem_edges_mapSimpleCycle]
    refine ⟨?_, fun he' ↦ ⟨Sym2.map φ.symm e',
      (mem_edges_mapSimpleCycle φ.symm γ' _).mpr ⟨e', he', rfl⟩, by simp [Sym2.map_map]⟩⟩
    rintro ⟨e, he, rfl⟩
    obtain ⟨e₀', he₀', rfl⟩ := (mem_edges_mapSimpleCycle φ.symm γ' e).mp he
    simpa [Sym2.map_map] using he₀'

private def walkInduce {W : Type*} {M : SimpleGraph W} (s : Set W) :
    ∀ {u v : W} (p : M.Walk u v) (hp : ∀ x ∈ p.support, x ∈ s),
      (M.induce s).Walk ⟨u, hp u p.start_mem_support⟩ ⟨v, hp v p.end_mem_support⟩
  | _, _, Walk.nil, _ => Walk.nil
  | _, _, @Walk.cons _ _ u x v hadj q, hp =>
    have hx : x ∈ s := hp x (List.mem_cons_of_mem _ q.start_mem_support)
    have hadj' : (M.induce s).Adj ⟨u, hp u (Walk.start_mem_support _)⟩ ⟨x, hx⟩ := hadj
    Walk.cons hadj' (walkInduce s q fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))

private lemma map_walkInduce {W : Type*} {M : SimpleGraph W} (s : Set W)
    {u v : W} (p : M.Walk u v) (hp : ∀ x ∈ p.support, x ∈ s) :
    (walkInduce s p hp).map (Embedding.induce s).toHom = p := by
  induction p with
  | nil => rfl
  | cons hadj q ih =>
    simp only [walkInduce]
    exact congrArg (Walk.cons _) (ih _)

private lemma isCycle_of_map {W₁ W₂ : Type*} {M₁ : SimpleGraph W₁} {M₂ : SimpleGraph W₂}
    {f : M₁ →g M₂} {u : W₁} {c : M₁.Walk u u} (hc : (c.map f).IsCycle) : c.IsCycle := by
  rw [Walk.isCycle_def] at hc ⊢
  refine ⟨⟨?_⟩, fun hnil ↦ hc.2.1 (by cases hnil; rfl), ?_⟩
  · exact List.Nodup.of_map _ (by simpa [Walk.edges_map] using hc.1.edges_nodup)
  · have htl : (c.map f).support.tail = c.support.tail.map f := by
      cases c <;> simp
    exact List.Nodup.of_map _ (htl ▸ hc.2.2)

/-- Additivity of `cycleCount` across connected components of a finite simple graph. -/
lemma cycleCount_eq_sum_connectedComponent {W : Type*} [Finite W] (M : SimpleGraph W) :
    cycleCount M =
      @Finset.sum M.ConnectedComponent ℕ _ (@Finset.univ _ (Fintype.ofFinite _))
        (fun C ↦ cycleCount (M.induce C.supp)) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let _ : Fintype M.ConnectedComponent := Fintype.ofFinite M.ConnectedComponent
  rw [cycleCount_eq_card_allSimpleCycles]
  simp_rw [cycleCount_eq_card_allSimpleCycles]
  rw [← Finset.card_sigma]
  let liftCyc : (Σ C : M.ConnectedComponent, SimpleCycle (M.induce C.supp)) → SimpleCycle M :=
    fun ⟨C, γ⟩ ↦
      let h := γ.exists_ofWalk_eq
      SimpleCycle.ofWalk
        (h.choose_spec.choose.map (Embedding.induce C.supp).toHom)
        (h.choose_spec.choose_spec.1.map Subtype.val_injective)
  have hlift_edges : ∀ (C : M.ConnectedComponent) (γ : SimpleCycle (M.induce C.supp)),
      (liftCyc ⟨C, γ⟩).edges = γ.edges.image (Sym2.map Subtype.val) := by
    intro C γ
    let h := γ.exists_ofWalk_eq
    have hγ : SimpleCycle.ofWalk h.choose_spec.choose h.choose_spec.choose_spec.1 = γ :=
      h.choose_spec.choose_spec.2
    ext e
    change e ∈ (SimpleCycle.ofWalk
        (h.choose_spec.choose.map (Embedding.induce C.supp).toHom)
        (h.choose_spec.choose_spec.1.map Subtype.val_injective)).edges ↔ _
    rw [SimpleCycle.mem_edges_ofWalk_iff, Walk.edges_map, List.mem_map, Finset.mem_image]
    refine ⟨fun ⟨e₀, he₀, hmap⟩ ↦
        ⟨e₀, hγ ▸ (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr he₀, hmap⟩,
      fun ⟨e₀, he₀, hmap⟩ ↦
        ⟨e₀, (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mp (hγ.symm ▸ he₀), hmap⟩⟩
  refine (Finset.card_nbij liftCyc
    (fun _ _ ↦ mem_allSimpleCycles _ _) ?_ ?_).symm
  · rintro ⟨C₁, γ₁⟩ _ ⟨C₂, γ₂⟩ _ hEq
    have hedg : γ₁.edges.image (Sym2.map Subtype.val) = γ₂.edges.image (Sym2.map Subtype.val) := by
      rw [← hlift_edges, ← hlift_edges, hEq]
    have h3 : 3 ≤ #γ₁.edges := by rw [← SimpleCycle.length_def]; exact γ₁.three_le_length
    obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp (by omega : 0 < #γ₁.edges)
    have hm₂ : Sym2.map Subtype.val e₁ ∈ γ₂.edges.image (Sym2.map Subtype.val) :=
      hedg ▸ Finset.mem_image_of_mem _ he₁
    obtain ⟨e₂, _, heq_sym⟩ := Finset.mem_image.mp hm₂
    have hC : C₁ = C₂ := by
      induction e₁ using Sym2.ind with
      | _ a₁ b₁ =>
        induction e₂ using Sym2.ind with
        | _ a₂ b₂ =>
          rcases Sym2.eq_iff.mp heq_sym with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact a₁.2.symm.trans (by rw [← h1]; exact a₂.2)
          · exact a₁.2.symm.trans (by rw [← h2]; exact b₂.2)
    subst hC
    refine Sigma.ext rfl (heq_of_eq (SimpleCycle.ext ?_))
    ext e₀
    have hinj : Function.Injective (Sym2.map (Subtype.val : C₁.supp → W)) :=
      Sym2.map.injective Subtype.val_injective
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp (hedg ▸ Finset.mem_image_of_mem _ h1)
      exact hinj heq' ▸ he'
    · obtain ⟨e', he', heq'⟩ := Finset.mem_image.mp (hedg.symm ▸ Finset.mem_image_of_mem _ h2)
      exact hinj heq' ▸ he'
  · intro Z _
    obtain ⟨u, c, hc, rfl⟩ := Z.exists_ofWalk_eq
    let C := M.connectedComponentMk u
    have hsupp : ∀ x ∈ c.support, x ∈ C.supp := fun x hx ↦
      ConnectedComponent.eq.mpr (c.reachable_of_mem_support hx c.start_mem_support)
    let c₀ := walkInduce C.supp c hsupp
    have hmap : c₀.map (Embedding.induce C.supp).toHom = c := map_walkInduce C.supp c hsupp
    have hc₀ : c₀.IsCycle := isCycle_of_map (hmap.symm ▸ hc)
    let γ₀ := SimpleCycle.ofWalk c₀ hc₀
    refine ⟨⟨C, γ₀⟩, Finset.mem_coe.mpr (Finset.mem_sigma.mpr
      ⟨Finset.mem_univ C, mem_allSimpleCycles _ _⟩), SimpleCycle.ext ?_⟩
    rw [hlift_edges]
    ext e
    have hedg_map : c.edges = (c₀.map (Embedding.induce C.supp).toHom).edges :=
      congrArg Walk.edges hmap.symm
    rw [Finset.mem_image, SimpleCycle.mem_edges_ofWalk_iff, hedg_map, Walk.edges_map, List.mem_map]
    exact ⟨fun ⟨e₀, he₀, hme⟩ ↦ ⟨e₀, (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mp he₀, hme⟩,
      fun ⟨e₀, he₀, hme⟩ ↦ ⟨e₀, (SimpleCycle.mem_edges_ofWalk_iff _ _ _).mpr he₀, hme⟩⟩

/-! ### 2. Permutation-to-Subgraph Spanning Relation and Base Cycles -/

private def rotCycle (k : ℕ) : Equiv.Perm (Fin (k + 3)) := Equiv.addRight 1

private lemma rotCycle_apply (k : ℕ) (i : Fin (k + 3)) : rotCycle k i = i + 1 := rfl

private lemma rotCycle_pow_zero (k : ℕ) (r : ℕ) :
    ((rotCycle k) ^ r) 0 = Fin.ofNat (k + 3) r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, ih, rotCycle_apply]
    ext
    simp [Fin.ofNat_eq_cast, Fin.val_add, Nat.add_mod]

private lemma isCycle_rotCycle (k : ℕ) : (rotCycle k).IsCycle :=
  ⟨0, by simp [rotCycle],
    fun y _ ↦ ⟨y.val, by
      rw [zpow_natCast, rotCycle_pow_zero]
      exact Fin.ext (Nat.mod_eq_of_lt y.2)⟩⟩

private lemma support_rotCycle (k : ℕ) : (rotCycle k).support = Finset.univ := by
  ext y; simp [rotCycle]

private lemma rotCycle_adj_iff (k : ℕ) (i j : Fin (k + 3)) :
    (j = rotCycle k i ∨ i = rotCycle k j) ↔ (cycleGraph (k + 3)).Adj i j := by
  rw [cycleGraph_adj, rotCycle_apply, rotCycle_apply]
  simp only [sub_eq_iff_eq_add, add_comm (1 : Fin (k + 3))]
  exact or_comm

private lemma isCycle_ofSubtype {V : Type*} {p : V → Prop} [DecidablePred p]
    {τ : Equiv.Perm (Subtype p)} (hτ : τ.IsCycle) :
    (Equiv.Perm.ofSubtype τ).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := hτ
  refine ⟨x.1, ?_, fun y hy ↦ ?_⟩
  · rw [Equiv.Perm.ofSubtype_apply_of_mem τ x.2]
    exact fun h ↦ hx (Subtype.ext h)
  · by_cases hy_mem : p y
    · have hy' : τ ⟨y, hy_mem⟩ ≠ ⟨y, hy_mem⟩ := by
        intro h; apply hy
        rw [Equiv.Perm.ofSubtype_apply_of_mem τ hy_mem, h]
      obtain ⟨r, hr⟩ := hsame hy'
      refine ⟨r, ?_⟩
      rw [← map_zpow Equiv.Perm.ofSubtype τ r,
        Equiv.Perm.ofSubtype_apply_of_mem (τ ^ r) x.2, hr]
    · exact (hy (Equiv.Perm.ofSubtype_apply_of_not_mem τ hy_mem)).elim

private lemma isCycle_permCongr {α β : Type*} (e : α ≃ β) {σ : Equiv.Perm α} (hσ : σ.IsCycle) :
    (e.permCongr σ).IsCycle := by
  obtain ⟨x, hx, hsame⟩ := hσ
  have hpow_nat : ∀ (n : ℕ) (a : α), ((e.permCongr σ) ^ n) (e a) = e ((σ ^ n) a) := by
    intro n
    induction n with
    | zero => intro a; simp
    | succ n ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, ih, Equiv.permCongr_apply, e.symm_apply_apply,
        ← Equiv.Perm.mul_apply, ← pow_succ']
  have hpow : ∀ (r : ℤ) (a : α), ((e.permCongr σ) ^ r) (e a) = e ((σ ^ r) a) := by
    intro r a
    cases r with
    | ofNat n => exact hpow_nat n a
    | negSucc n =>
      rw [zpow_negSucc, zpow_negSucc]
      apply ((e.permCongr σ) ^ (n + 1)).injective
      change ((e.permCongr σ ^ (n + 1)) * (e.permCongr σ ^ (n + 1))⁻¹) (e a) = _
      rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq, hpow_nat (n + 1)]
      change e a = e (((σ ^ (n + 1)) * (σ ^ (n + 1))⁻¹) a)
      rw [mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
  refine ⟨e x, fun h ↦ hx (e.injective (by simpa [Equiv.permCongr_apply] using h)), fun y hy ↦ ?_⟩
  have hy' : σ (e.symm y) ≠ e.symm y := fun h ↦ hy (by
    have := congrArg e h
    simpa [Equiv.permCongr_apply] using this)
  obtain ⟨r, hr⟩ := hsame hy'
  exact ⟨r, by rw [hpow r x, hr, e.apply_symm_apply]⟩

/-- Change-of-variables lemma for `Finset.noncommProd` along an injective map on a finset. -/
lemma noncommProd_image_of_injOn {α β : Type*} [DecidableEq β]
    [Monoid β] (s : Finset α) (g : α → β) (hg : ∀ x ∈ s, ∀ y ∈ s, g x = g y → x = y)
    (comm_s : (s : Set α).Pairwise (fun x y ↦ Commute (g x) (g y)))
    (comm_im : ((s.image g) : Set β).Pairwise (Function.onFun Commute fun x ↦ x)) :
    (s.image g).noncommProd (fun x ↦ x) comm_im = s.noncommProd g comm_s := by
  classical
  induction s using Finset.cons_induction_on with
  | empty => simp
  | cons a t ha ih =>
    have hga_not : g a ∉ t.image g := by
      rw [Finset.mem_image]
      rintro ⟨x, hx, hgx⟩
      exact ha (hg x (Finset.mem_cons_of_mem hx) a (Finset.mem_cons_self a t) hgx ▸ hx)
    have him : (Finset.cons a t ha).image g = insert (g a) (t.image g) := by simp
    have hcongr := Finset.noncommProd_congr him (fun _ _ ↦ rfl) comm_im
    exact hcongr.trans <| (Finset.noncommProd_insert_of_notMem _ _ _ _ hga_not).trans <| by
      rw [Finset.noncommProd_cons, ih (fun x hx y hy hEq ↦
        hg x (Finset.mem_cons_of_mem hx) y (Finset.mem_cons_of_mem hy) hEq)]

/-- Relation asserting that an adjacency permutation `σ` spans the subgraph `H` of `G`: `H.verts`
equals `σ.support` and `H.Adj` consists precisely of the undirected orbit steps of `σ`. -/
def SpansSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : Equiv.Perm V) (H : G.Subgraph) : Prop :=
  (σ.support : Set V) = H.verts ∧
    ∀ a b : V, H.Adj a b ↔ a ∈ σ.support ∧ (b = σ a ∨ a = σ b)

/-- Definitional expansion of `SpansSubgraph`. -/
lemma spansSubgraph_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (σ : Equiv.Perm V) (H : G.Subgraph) :
    SpansSubgraph G σ H =
      ((σ.support : Set V) = H.verts ∧
        ∀ a b : V, H.Adj a b ↔ a ∈ σ.support ∧ (b = σ a ∨ a = σ b)) := by rfl

/-- Logical characterization of `SpansSubgraph`. -/
lemma spansSubgraph_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Equiv.Perm V} {H : G.Subgraph} :
    SpansSubgraph G σ H ↔
      (σ.support : Set V) = H.verts ∧
        ∀ a b : V, H.Adj a b ↔ a ∈ σ.support ∧ (b = σ a ∨ a = σ b) := by rfl

/-- The subgraph of `G` spanned by an adjacency permutation `σ ∈ adjPerms G`. -/
def subgraphOfAdjPerm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (σ : Equiv.Perm V) (hσ : σ ∈ adjPerms G) : G.Subgraph where
  verts := (σ.support : Set V)
  Adj a b := a ∈ σ.support ∧ (b = σ a ∨ a = σ b)
  adj_sub {a b} h := by
    rcases h with ⟨ha, rfl | rfl⟩
    · exact (mem_adjPerms_iff.mp hσ) a ha
    · have hb : b ∈ σ.support :=
        Equiv.Perm.mem_support.mpr fun hfix ↦
          Equiv.Perm.mem_support.mp ha (congrArg σ hfix)
      exact ((mem_adjPerms_iff.mp hσ) b hb).symm
  edge_vert h := h.1
  symm := ⟨fun a b ⟨ha, h⟩ ↦ by
    rcases h with rfl | rfl
    · exact ⟨Equiv.Perm.apply_mem_support.mpr ha, Or.inr rfl⟩
    · have hb : b ∈ σ.support :=
        Equiv.Perm.mem_support.mpr fun hfix ↦
          Equiv.Perm.mem_support.mp ha (congrArg σ hfix)
      exact ⟨hb, Or.inl rfl⟩⟩

/-- Every adjacency permutation spans its associated subgraph `subgraphOfAdjPerm`. -/
lemma spansSubgraph_subgraphOfAdjPerm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Equiv.Perm V} (hσ : σ ∈ adjPerms G) :
    SpansSubgraph G σ (subgraphOfAdjPerm σ hσ) :=
  ⟨rfl, fun _ _ ↦ Iff.rfl⟩

/-- The subgraph spanned by a permutation `σ` is unique. -/
lemma eq_of_spansSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Equiv.Perm V} {H₁ H₂ : G.Subgraph}
    (h₁ : SpansSubgraph G σ H₁) (h₂ : SpansSubgraph G σ H₂) : H₁ = H₂ :=
  Subgraph.ext (h₁.1.symm.trans h₂.1) (funext fun a ↦ funext fun b ↦
    propext ((h₁.2 a b).trans (h₂.2 a b).symm))

/-- Any permutation spanning a subgraph of `G` belongs to `adjPerms G`. -/
lemma mem_adjPerms_of_spansSubgraph {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Equiv.Perm V} {H : G.Subgraph} (h : SpansSubgraph G σ H) :
    σ ∈ adjPerms G :=
  mem_adjPerms_iff.mpr fun w hw ↦ H.adj_sub ((h.2 w (σ w)).mpr ⟨hw, Or.inl rfl⟩)

/-- Reachability in a subgraph spanned by `σ` coincides with belonging to the same cycle of `σ`. -/
lemma spansSubgraph_sameCycle_iff_reachable {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Equiv.Perm V} {H : G.Subgraph} (h : SpansSubgraph G σ H)
    (x y : H.verts) : H.coe.Reachable x y ↔ σ.SameCycle x.1 y.1 := by
  have memH : ∀ {v : V}, v ∈ σ.support → v ∈ H.verts := fun hv ↦ h.1 ▸ (Finset.mem_coe.mpr hv)
  have memS : ∀ {v : V}, v ∈ H.verts → v ∈ σ.support :=
    fun hv ↦ Finset.mem_coe.mp (h.1.symm ▸ hv)
  refine ⟨fun hr ↦ ?_, fun hsc ↦ ?_⟩
  · obtain ⟨p⟩ := hr
    induction p with
    | nil => exact Equiv.Perm.SameCycle.rfl
    | @cons u v w hadj _ ih =>
      have hsc1 : σ.SameCycle u.1 v.1 := by
        rcases ((h.2 u.1 v.1).mp hadj).2 with h1 | h2
        · exact ⟨1, by simpa using h1.symm⟩
        · exact ⟨-1, by simp [h2]⟩
      exact hsc1.trans ih
  · obtain ⟨r, _, hr⟩ := hsc.exists_pow_eq'
    suffices ∀ k : ℕ, ∀ z : H.verts,
        H.coe.Reachable z ⟨(σ ^ k) z.1, memH (Equiv.Perm.pow_apply_mem_support.mpr (memS z.2))⟩ by
      have hy : (⟨(σ ^ r) x.1, memH (Equiv.Perm.pow_apply_mem_support.mpr (memS x.2))⟩ :
          H.verts) = y := Subtype.ext hr
      exact hy ▸ this r x
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      let z' : H.verts := ⟨(σ ^ k) z.1, memH (Equiv.Perm.pow_apply_mem_support.mpr (memS z.2))⟩
      let z'' : H.verts := ⟨σ z'.1, memH (Equiv.Perm.apply_mem_support.mpr (memS z'.2))⟩
      have hadj : H.coe.Adj z' z'' := (h.2 z'.1 z''.1).mpr ⟨memS z'.2, Or.inl rfl⟩
      have heq : (⟨(σ ^ (k + 1)) z.1,
          memH (Equiv.Perm.pow_apply_mem_support.mpr (memS z.2))⟩ : H.verts) = z'' :=
        Subtype.ext (by simp [z'', z', pow_succ', Equiv.Perm.mul_apply])
      rw [heq]
      exact (ih z).trans hadj.reachable

/-- Explicit isomorphism from a 2-vertex graph with a single edge to the complete graph `K₂`. -/
def twoVertGraphIsoTop {α : Type*} [DecidableEq α] {M : SimpleGraph α} {y₀ y₁ : α}
    (hadj : M.Adj y₀ y₁) (hpair : ∀ z : α, z = y₀ ∨ z = y₁) :
    M ≃g (⊤ : SimpleGraph (Fin 2)) :=
  let e : α ≃ Fin 2 :=
    { toFun := fun z ↦ if z = y₀ then 0 else 1
      invFun := fun i ↦ if i = 0 then y₀ else y₁
      left_inv := fun z ↦ by
        have hne : y₁ ≠ y₀ := hadj.ne.symm
        rcases hpair z with rfl | rfl <;> simp [hne]
      right_inv := fun i ↦ by
        have hne : y₁ ≠ y₀ := hadj.ne.symm
        fin_cases i <;> simp [hne] }
  { toEquiv := e
    map_rel_iff' := fun {z₁ z₂} ↦ by
      have hne : y₁ ≠ y₀ := hadj.ne.symm
      change (⊤ : SimpleGraph (Fin 2)).Adj (e z₁) (e z₂) ↔ M.Adj z₁ z₂
      rcases hpair z₁ with rfl | rfl <;> rcases hpair z₂ with rfl | rfl
      · simp
      · simp [e, hne, hadj]
      · simp [e, hne, hadj.symm]
      · simp }

/-- Any subgraph spanned by an adjacency permutation `σ` is a Sachs elementary subgraph on
`#σ.support` vertices whose component count equals `#σ.cycleFactorsFinset`. -/
lemma isSachsSubgraph_and_componentCount_of_spansSubgraph {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {σ : Equiv.Perm V} {H : G.Subgraph}
    (h : SpansSubgraph G σ H) :
    IsSachsSubgraph G #σ.support H ∧ componentCount H.coe = #σ.cycleFactorsFinset := by
  classical
  let _ : Fintype H.verts := Fintype.ofFinite H.verts
  have memH : ∀ {v : V}, v ∈ σ.support → v ∈ H.verts := fun hv ↦ h.1 ▸ (Finset.mem_coe.mpr hv)
  have memS : ∀ {v : V}, v ∈ H.verts → v ∈ σ.support :=
    fun hv ↦ Finset.mem_coe.mp (h.1.symm ▸ hv)
  have hncard : H.verts.ncard = #σ.support := by
    rw [← h.1, Set.ncard_coe_finset]
  have hcomp_bij : Nonempty (H.coe.ConnectedComponent ≃ σ.cycleFactorsFinset) := by
    refine ⟨{
      toFun := ConnectedComponent.lift
        (fun x : H.verts ↦ ⟨σ.cycleOf x.1,
          Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (memS x.2)⟩)
        (fun x y p _ ↦ Subtype.ext <|
          ((spansSubgraph_sameCycle_iff_reachable h x y).mp p.reachable).cycleOf_eq)
      invFun := fun c ↦
        have hpos : 0 < #c.1.support :=
          by have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.two_le_card_support; omega
        let u := (Finset.card_pos.mp hpos).choose
        have hu : u ∈ c.1.support := (Finset.card_pos.mp hpos).choose_spec
        H.coe.connectedComponentMk
          ⟨u, memH (Equiv.Perm.mem_cycleFactorsFinset_support_le c.2 hu)⟩
      left_inv := ConnectedComponent.ind fun x ↦ by
        simp only [ConnectedComponent.lift_mk, ConnectedComponent.eq]
        rw [spansSubgraph_sameCycle_iff_reachable h]
        have hx_sup : x.1 ∈ σ.support := memS x.2
        have hcf := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx_sup
        have hpos : 0 < #(σ.cycleOf x.1).support :=
          by have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).1.two_le_card_support; omega
        have hu : (Finset.card_pos.mp hpos).choose ∈ (σ.cycleOf x.1).support :=
          (Finset.card_pos.mp hpos).choose_spec
        exact (Equiv.Perm.mem_support_cycleOf_iff.mp hu).1.symm
      right_inv := fun c ↦ Subtype.ext <| by
        simp only [ConnectedComponent.lift_mk]
        have hpos : 0 < #c.1.support :=
          by have := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.2).1.two_le_card_support; omega
        have hu : (Finset.card_pos.mp hpos).choose ∈ c.1.support :=
          (Finset.card_pos.mp hpos).choose_spec
        have hvσ : (Finset.card_pos.mp hpos).choose ∈ σ.support :=
          Equiv.Perm.mem_cycleFactorsFinset_support_le c.2 hu
        by_contra hne
        exact Finset.disjoint_left.mp
          (Equiv.Perm.cycleFactorsFinset_pairwise_disjoint σ
            (Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hvσ) c.2 hne).disjoint_support
          (Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hvσ⟩) hu }⟩
  have hcomp_cnt : componentCount H.coe = #σ.cycleFactorsFinset := by
    rw [componentCount_def, Nat.card_congr hcomp_bij.some, Nat.card_eq_fintype_card,
      Fintype.card_coe]
  refine ⟨⟨hncard, ConnectedComponent.ind fun x ↦ ?_⟩, hcomp_cnt⟩
  let C := H.coe.connectedComponentMk x
  have hx_sup : x.1 ∈ σ.support := memS x.2
  let c := σ.cycleOf x.1
  have hcf : c ∈ σ.cycleFactorsFinset :=
    Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx_sup
  have hc_cyc : c.IsCycle := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).1
  have hx_c : x.1 ∈ c.support :=
    Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨Equiv.Perm.SameCycle.rfl, hx_sup⟩
  have hsupp_C : ∀ y : H.verts, y ∈ C.supp ↔ y.1 ∈ c.support := fun y ↦ by
    change H.coe.connectedComponentMk y = H.coe.connectedComponentMk x ↔ _
    rw [eq_comm, ConnectedComponent.eq, spansSubgraph_sameCycle_iff_reachable h x y]
    exact ⟨fun hsc ↦ Equiv.Perm.mem_support_cycleOf_iff.mpr ⟨hsc, hx_sup⟩,
      fun hyc ↦ (Equiv.Perm.mem_support_cycleOf_iff.mp hyc).1⟩
  have h2le := hc_cyc.two_le_card_support
  by_cases h2 : #c.support = 2
  · right
    have hsq : c ^ 2 = 1 := by rw [← h2, ← hc_cyc.orderOf, pow_orderOf_eq_one]
    have hswap : c = Equiv.swap x.1 (c x.1) := hc_cyc.eq_swap_of_apply_apply_eq_self
      (Equiv.Perm.mem_support.mp hx_c)
      (by simpa [sq] using congrFun (congrArg DFunLike.coe hsq) x.1)
    have hcx_ne : x.1 ≠ c x.1 := (Equiv.Perm.mem_support.mp hx_c).symm
    let y₀ : C.supp := ⟨x, (hsupp_C x).mpr hx_c⟩
    have hcx_H : c x.1 ∈ H.verts :=
      memH (Equiv.Perm.mem_cycleFactorsFinset_support_le hcf
        (Equiv.Perm.apply_mem_support.mpr hx_c))
    let y₁ : C.supp := ⟨⟨c x.1, hcx_H⟩, (hsupp_C _).mpr (Equiv.Perm.apply_mem_support.mpr hx_c)⟩
    have hpair : ∀ z : C.supp, z = y₀ ∨ z = y₁ := fun z ↦ by
      have hz_c : z.1.1 ∈ c.support := (hsupp_C z.1).mp z.2
      rw [hswap, Equiv.Perm.support_swap hcx_ne] at hz_c
      rcases Finset.mem_insert.mp hz_c with hz0 | hz1
      · exact Or.inl (Subtype.ext (Subtype.ext hz0))
      · exact Or.inr (Subtype.ext (Subtype.ext (Finset.mem_singleton.mp hz1)))
    have hadj01 : (H.coe.induce C.supp).Adj y₀ y₁ := by
      change H.Adj x.1 (c x.1)
      rw [h.2, ← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).2 x.1 hx_c]
      exact ⟨hx_sup, Or.inl rfl⟩
    exact ⟨twoVertGraphIsoTop hadj01 hpair⟩
  · left
    obtain ⟨k, hk⟩ : ∃ k, #c.support = k + 3 := ⟨#c.support - 3, by omega⟩
    refine ⟨k + 3, by omega, ⟨?_⟩⟩
    have hord : orderOf c = k + 3 := hc_cyc.orderOf.trans hk
    have hpow_mem_C : ∀ r : ℕ, ∃ z : C.supp, z.1.1 = (c ^ r) x.1 := fun r ↦ by
      have hrc : (c ^ r) x.1 ∈ c.support := Equiv.Perm.pow_apply_mem_support.mpr hx_c
      have hrH : (c ^ r) x.1 ∈ H.verts :=
        memH (Equiv.Perm.mem_cycleFactorsFinset_support_le hcf hrc)
      exact ⟨⟨⟨(c ^ r) x.1, hrH⟩, (hsupp_C _).mpr hrc⟩, rfl⟩
    let g : Fin (k + 3) → C.supp := fun i ↦ (hpow_mem_C i.val).choose
    have hg_val : ∀ i : Fin (k + 3), (g i).1.1 = (c ^ i.val) x.1 :=
      fun i ↦ (hpow_mem_C i.val).choose_spec
    have hg_inj : Function.Injective g := fun i j hij ↦ by
      have hv : (c ^ i.val) x.1 = (c ^ j.val) x.1 := by rw [← hg_val i, ← hg_val j, hij]
      have hsub : ∀ a b, a ≤ b → b < k + 3 → (c ^ a) x.1 = (c ^ b) x.1 → a = b := by
        intro a b hab hb hEq
        have hba : (c ^ (b - a)) x.1 = x.1 := (c ^ a).injective <| by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.add_sub_of_le hab, hEq]
        have hdvd : k + 3 ∣ (b - a) := hord ▸ orderOf_dvd_of_pow_eq_one
          ((hc_cyc.pow_eq_one_iff' (Equiv.Perm.mem_support.mp hx_c)).mpr hba)
        have : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
        omega
      exact Fin.ext ((le_total i.val j.val).elim (fun hle ↦ hsub i.val j.val hle j.2 hv)
        (fun hle ↦ (hsub j.val i.val hle i.2 hv.symm).symm))
    have hg_surj : Function.Surjective g := fun z ↦ by
      have hz_c : z.1.1 ∈ c.support := (hsupp_C z.1).mp z.2
      obtain ⟨r, hr, hrx⟩ :=
        (hc_cyc.sameCycle (Equiv.Perm.mem_support.mp hx_c)
          (Equiv.Perm.mem_support.mp hz_c)).exists_pow_eq'
      refine ⟨⟨r, hord ▸ hr⟩, Subtype.ext (Subtype.ext ?_)⟩
      rw [hg_val]; exact hrx
    have hg_step : ∀ i : Fin (k + 3), c (g i).1.1 = (g (rotCycle k i)).1.1 := fun i ↦ by
      rw [hg_val i, hg_val (rotCycle k i), ← Equiv.Perm.mul_apply, ← pow_succ']
      change (c ^ (i.val + 1)) x.1 = (c ^ ((i + 1 : Fin (k + 3)).val)) x.1
      by_cases hlt : i.val + 1 < k + 3
      · have hlt' : i < Fin.last (k + 2) := Fin.lt_def.mpr (by simp; omega)
        rw [Fin.val_add_one_of_lt hlt']
      · have hi_last : i.val + 1 = k + 3 := by omega
        have hval0 : ((i + 1 : Fin (k + 3)).val) = 0 := by
          have : i = Fin.last (k + 2) := Fin.ext (by simp; omega)
          subst this; simp
        rw [hi_last, hval0, pow_zero, Equiv.Perm.coe_one, id_eq, ← hord,
          pow_orderOf_eq_one, Equiv.Perm.coe_one, id_eq]
    refine (SimpleGraph.Iso.symm {
      toEquiv := Equiv.ofBijective g ⟨hg_inj, hg_surj⟩
      map_rel_iff' := fun {i j} ↦ by
        change H.Adj (g i).1.1 (g j).1.1 ↔ (cycleGraph (k + 3)).Adj i j
        have hgi_c : (g i).1.1 ∈ c.support := (hsupp_C (g i).1).mp (g i).2
        have hgj_c : (g j).1.1 ∈ c.support := (hsupp_C (g j).1).mp (g j).2
        have hgi_s : (g i).1.1 ∈ σ.support :=
          Equiv.Perm.mem_cycleFactorsFinset_support_le hcf hgi_c
        rw [h.2, and_iff_right hgi_s,
          ← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).2 _ hgi_c,
          ← (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hcf).2 _ hgj_c,
          hg_step i, hg_step j, ← rotCycle_adj_iff k i j]
        exact or_congr
          ⟨fun h1 ↦ hg_inj (Subtype.ext (Subtype.ext h1)),
            fun h1 ↦ congrArg (fun t : C.supp ↦ t.1.1) (congrArg g h1)⟩
          ⟨fun h1 ↦ hg_inj (Subtype.ext (Subtype.ext h1)),
            fun h1 ↦ congrArg (fun t : C.supp ↦ t.1.1) (congrArg g h1)⟩ })

/-- Every connected component of a Sachs elementary subgraph `H` admits a base cycle permutation
supported on that component whose undirected orbit steps coincide with adjacency in `H`. -/
lemma exists_baseCycle_of_sachsComponent {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n : ℕ} {H : G.Subgraph} (hH : IsSachsSubgraph G n H)
    (C : H.coe.ConnectedComponent) :
    ∃ b : Equiv.Perm V, b.IsCycle ∧
      (b.support : Set V) = Subtype.val '' (C.supp : Set H.verts) ∧
      (∀ x ∈ b.support, ∀ y : V, (y = b x ∨ x = b y) ↔ H.Adj x y) := by
  classical
  have hclosed : ∀ x : H.verts, x ∈ C.supp → ∀ y : V, H.Adj x.1 y →
      ∃ hy : y ∈ H.verts, (⟨y, hy⟩ : H.verts) ∈ C.supp := fun x hxC y hxy ↦ by
    have hy : y ∈ H.verts := hxy.symm.fst_mem
    have hadj_coe : H.coe.Adj x ⟨y, hy⟩ := hxy
    exact ⟨hy, (C.mem_supp_congr_adj hadj_coe).mp hxC⟩
  let S : Set V := Subtype.val '' (C.supp : Set H.verts)
  let eCS : C.supp ≃ S :=
    { toFun := fun z ↦ ⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩
      invFun := fun z ↦ ⟨z.2.choose, z.2.choose_spec.1⟩
      left_inv := fun z ↦ Subtype.ext (Subtype.ext
        ((⟨z.1.1, ⟨z.1, z.2, rfl⟩⟩ : S).2.choose_spec.2))
      right_inv := fun z ↦ Subtype.ext z.2.choose_spec.2 }
  cases hH.2 C with
  | inl hcyc =>
    obtain ⟨m, hm, ⟨φ⟩⟩ := hcyc
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
    let eS : S ≃ Fin (k + 3) := eCS.symm.trans φ.toEquiv
    let τ : Equiv.Perm S := eS.symm.permCongr (rotCycle k)
    let b : Equiv.Perm V := Equiv.Perm.ofSubtype τ
    have hτ_cyc : τ.IsCycle := isCycle_permCongr eS.symm (isCycle_rotCycle k)
    have hb_cyc : b.IsCycle := isCycle_ofSubtype hτ_cyc
    have hb_sup : (b.support : Set V) = S := by
      ext v
      simp only [Finset.mem_coe, Equiv.Perm.mem_support]
      by_cases hv : v ∈ S
      · simp only [b, Equiv.Perm.ofSubtype_apply_of_mem τ hv, ne_eq, hv, iff_true]
        intro heq
        have h1 : τ ⟨v, hv⟩ = ⟨v, hv⟩ := Subtype.ext heq
        have h2 : rotCycle k (eS ⟨v, hv⟩) = eS ⟨v, hv⟩ := by
          simpa [τ, Equiv.permCongr_apply] using congrArg eS h1
        exact Equiv.Perm.mem_support.mp (by rw [support_rotCycle]; exact Finset.mem_univ _) h2
      · simp [b, Equiv.Perm.ofSubtype_apply_of_not_mem τ hv, hv]
    refine ⟨b, hb_cyc, hb_sup, fun x hx y ↦ ?_⟩
    have hxS : x ∈ S := hb_sup ▸ (Finset.mem_coe.mpr hx)
    obtain ⟨xH, hxC, rfl⟩ := hxS
    have hx_eS : eS (eCS ⟨xH, hxC⟩) = φ ⟨xH, hxC⟩ := by simp [eS]
    refine ⟨fun hor ↦ ?_, fun hxy ↦ ?_⟩
    · have hyS : y ∈ S := by
        rcases hor with hy | hy
        · rw [hy]; exact hb_sup ▸ (Finset.mem_coe.mpr (Equiv.Perm.apply_mem_support.mpr hx))
        · have hy_sup : y ∈ b.support :=
            Equiv.Perm.mem_support.mpr fun hfix ↦
              Equiv.Perm.mem_support.mp hx (by rw [hy, hfix, hfix])
          exact hb_sup ▸ (Finset.mem_coe.mpr hy_sup)
      obtain ⟨yH, hyC, rfl⟩ := hyS
      have horS : eCS ⟨yH, hyC⟩ = τ (eCS ⟨xH, hxC⟩) ∨
          eCS ⟨xH, hxC⟩ = τ (eCS ⟨yH, hyC⟩) := by
        rcases hor with h1 | h2
        · left; apply Subtype.ext
          simpa [eCS, b, Equiv.Perm.ofSubtype_apply_of_mem τ ⟨xH, hxC, rfl⟩] using h1
        · right; apply Subtype.ext
          simpa [eCS, b, Equiv.Perm.ofSubtype_apply_of_mem τ ⟨yH, hyC, rfl⟩] using h2
      have horFin : φ ⟨yH, hyC⟩ = rotCycle k (φ ⟨xH, hxC⟩) ∨
          φ ⟨xH, hxC⟩ = rotCycle k (φ ⟨yH, hyC⟩) := by
        rcases horS with h1 | h2
        · left
          have := congrArg eS h1
          simpa [τ, eS, Equiv.permCongr_apply] using this
        · right
          have := congrArg eS h2
          simpa [τ, eS, Equiv.permCongr_apply] using this
      exact φ.map_adj_iff.mp ((rotCycle_adj_iff k _ _).mp horFin)
    · obtain ⟨hyH, hyC⟩ := hclosed xH hxC y hxy
      have hadjC : (H.coe.induce C.supp).Adj ⟨xH, hxC⟩ ⟨⟨y, hyH⟩, hyC⟩ := hxy
      have hadjFin : (cycleGraph (k + 3)).Adj (φ ⟨xH, hxC⟩) (φ ⟨⟨y, hyH⟩, hyC⟩) :=
        φ.map_adj_iff.mpr hadjC
      rcases (rotCycle_adj_iff k _ _).mpr hadjFin with h1 | h2
      · left
        have hτ_eq : τ (eCS ⟨xH, hxC⟩) = eCS ⟨⟨y, hyH⟩, hyC⟩ :=
          eS.injective (by simpa [τ, eS, Equiv.permCongr_apply] using h1.symm)
        simpa [eCS, b, Equiv.Perm.ofSubtype_apply_of_mem τ ⟨xH, hxC, rfl⟩] using
          congrArg Subtype.val hτ_eq.symm
      · right
        have hτ_eq : τ (eCS ⟨⟨y, hyH⟩, hyC⟩) = eCS ⟨xH, hxC⟩ :=
          eS.injective (by simpa [τ, eS, Equiv.permCongr_apply] using h2.symm)
        simpa [eCS, b, Equiv.Perm.ofSubtype_apply_of_mem τ ⟨⟨y, hyH⟩, hyC, rfl⟩] using
          congrArg Subtype.val hτ_eq.symm
  | inr htop =>
    obtain ⟨φ⟩ := htop
    let u₀ := (φ.symm 0).1.1
    let u₁ := (φ.symm 1).1.1
    have hadj01 : H.Adj u₀ u₁ := φ.symm.map_adj_iff.mpr (by decide)
    have hne01 : u₀ ≠ u₁ := hadj01.ne
    let b := Equiv.swap u₀ u₁
    have hsupp_eq : (b.support : Set V) = S := by
      rw [Equiv.Perm.support_swap hne01]
      ext v
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_image]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl)
        · exact ⟨(φ.symm 0).1, (φ.symm 0).2, rfl⟩
        · exact ⟨(φ.symm 1).1, (φ.symm 1).2, rfl⟩
      · rintro ⟨vH, hvC, rfl⟩
        have hfin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i <;> simp
        rcases hfin2 (φ ⟨vH, hvC⟩) with h0 | h1
        · left
          have := congrArg (fun t : C.supp ↦ t.1.1) (congrArg φ.symm h0)
          simpa [u₀] using this
        · right
          have := congrArg (fun t : C.supp ↦ t.1.1) (congrArg φ.symm h1)
          simpa [u₁] using this
    refine ⟨b, Equiv.Perm.isCycle_swap hne01, hsupp_eq, fun x hx y ↦ ?_⟩
    rw [Equiv.Perm.support_swap hne01] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx1
    · refine ⟨fun hor ↦ ?_, fun hxy ↦ ?_⟩
      · rcases hor with rfl | hby
        · simpa [b] using hadj01
        · by_cases hy1 : y = u₁
          · subst hy1; exact hadj01
          · by_cases hy0 : y = u₀
            · subst hy0; simp [b, hne01] at hby
            · have hfix : b y = y := Equiv.swap_apply_of_ne_of_ne hy0 hy1
              exact (hy0 (hfix ▸ hby.symm)).elim
      · obtain ⟨hyH, hyC⟩ := hclosed (φ.symm 0).1 (φ.symm 0).2 y hxy
        have hy_mem : y ∈ (b.support : Set V) := hsupp_eq.symm ▸ ⟨⟨y, hyH⟩, hyC, rfl⟩
        rw [Equiv.Perm.support_swap hne01] at hy_mem
        rcases Finset.mem_insert.mp hy_mem with rfl | hy1
        · exact (hxy.ne rfl).elim
        · rw [Finset.mem_singleton.mp hy1]; simp [b]
    · rw [Finset.mem_singleton.mp hx1]
      refine ⟨fun hor ↦ ?_, fun hxy ↦ ?_⟩
      · rcases hor with rfl | hby
        · simpa [b] using hadj01.symm
        · by_cases hy0 : y = u₀
          · subst hy0; exact hadj01.symm
          · by_cases hy1 : y = u₁
            · subst hy1; simp [b, hne01.symm] at hby
            · have hfix : b y = y := Equiv.swap_apply_of_ne_of_ne hy0 hy1
              exact (hy1 (hfix ▸ hby.symm)).elim
      · obtain ⟨hyH, hyC⟩ := hclosed (φ.symm 1).1 (φ.symm 1).2 y hxy
        have hy_mem : y ∈ (b.support : Set V) := hsupp_eq.symm ▸ ⟨⟨y, hyH⟩, hyC, rfl⟩
        rw [Equiv.Perm.support_swap hne01] at hy_mem
        rcases Finset.mem_insert.mp hy_mem with rfl | hy1
        · simp [b]
        · rw [Finset.mem_singleton.mp hy1] at hxy; exact (hxy.ne rfl).elim

end Papers.arxiv_2506_06934
