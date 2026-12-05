module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Partha Rana, Sriparna Bandopadhyay,
   "Irreducible Combinatorially Symmetric Sign Patterns Requiring a Unique Inertia",
   arXiv:2508.21509, https://arxiv.org/abs/2508.21509. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21509.GraphCombinatorics

/-!
# Spanning Composite Cycles with Odd Path-Adjacent Distances

Formalization of Lemma `nl111` and its spanning-permutation / maximum-composite-cycle-length
corollaries for irreducible combinatorially symmetric sign patterns whose underlying undirected
graph has no leaves and odd distance between every pair of path-adjacent cycles.

## Main declarations

* `exists_spanning_compositeCycle_containing_cycle`: Lemma `nl111` (complement `V(G) \ V(c)`
  admits a composite cycle in `D(P)`).
* `exists_spanning_perm_containing_cycle`: full spanning composite cycle permutation containing a
  given cycle `c`.
* `maxCompositeCycleLen_eq_card_of_odd_pathAdjacent`: `maxCompositeCycleLen P = Fintype.card ι`.

## Source correspondence

Lemma `\label{nl111}` (L1810–1854) of `arXiv:2508.21509`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_21509

open Matrix SimpleGraph Finset

section OddPathAdjacentCycles

variable {ι : Type*}

private lemma isCycle_concat_of_isPath {G : SimpleGraph ι} {u v : ι} {p : G.Walk u v}
    (hp : p.IsPath) (h : G.Adj v u) (hlen : 2 ≤ p.length) : (p.concat h).IsCycle := by
  refine Walk.isCycle_iff_isPath_dropLast_and_le_length.2 ⟨?_, by rw [Walk.length_concat]; omega⟩
  have hnp : ¬ (p.concat h).Nil := by rw [Walk.not_nil_iff_lt_length, Walk.length_concat]; omega
  rw [Walk.isPath_def, Walk.support_dropLast hnp, Walk.support_concat, List.dropLast_concat]
  exact hp.support_nodup

private lemma cut_vertex_no_bypass {G : SimpleGraph ι} {v x₁ x₂ : ι} (hnc : ¬ OnCycle G v)
    (h1 : G.Adj v x₁) (h2 : G.Adj v x₂) (hne : x₁ ≠ x₂) (p : G.Walk x₁ x₂) : v ∈ p.support := by
  classical
  by_contra hv; let q := p.toPath
  have hq_pos : 1 ≤ q.1.length := by
    cases hq : q.1 with | nil => exact absurd rfl hne | cons _ _ => simp
  exact hnc (onCycle_iff.2 ⟨v, _, isCycle_concat_of_isPath
    (Walk.IsPath.cons (h := h1) q.2 fun h ↦ hv (Walk.support_toPath_subset_support p h))
    h2.symm (by rw [Walk.length_cons]; omega), Walk.start_mem_support _⟩)

private def cutComp (G : SimpleGraph ι) (v x : ι) : Set ι :=
  {y | y ≠ v ∧ ∃ p : G.Walk x y, v ∉ p.support}

private lemma cutComp_disjoint {G : SimpleGraph ι} {v x₁ x₂ : ι} (hnc : ¬ OnCycle G v)
    (h1 : G.Adj v x₁) (h2 : G.Adj v x₂) (hne : x₁ ≠ x₂) :
    Disjoint (cutComp G v x₁) (cutComp G v x₂) :=
  Set.disjoint_left.2 fun _ ⟨_, p₁, hp₁⟩ ⟨_, p₂, hp₂⟩ ↦
    ((Walk.mem_support_append_iff p₁ p₂.reverse).1
      (cut_vertex_no_bypass hnc h1 h2 hne (p₁.append p₂.reverse))).elim
      hp₁ fun h ↦ hp₂ (List.mem_reverse.1 (Walk.support_reverse p₂ ▸ h))

private lemma mem_support_of_cutComp_not_mem {G : SimpleGraph ι} {v x y z : ι}
    (hy : y ∈ cutComp G v x) (hz : z ∉ cutComp G v x) (q : G.Walk y z) : v ∈ q.support :=
  by_contra fun hv ↦ hz ⟨fun h ↦ hv (h ▸ q.end_mem_support), hy.2.choose.append q,
    fun hm ↦ ((Walk.mem_support_append_iff _ q).1 hm).elim hy.2.choose_spec hv⟩

private lemma cutComp_dist_eq_add {G : SimpleGraph ι} (hconn : G.Connected) {v x₁ x₂ y₁ y₂ : ι}
    (hnc : ¬ OnCycle G v) (h1 : G.Adj v x₁) (h2 : G.Adj v x₂) (hne : x₁ ≠ x₂)
    (hy₁ : y₁ ∈ cutComp G v x₁) (hy₂ : y₂ ∈ cutComp G v x₂) :
    G.dist y₁ y₂ = G.dist v y₁ + G.dist v y₂ := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨p₁, -, hp₁⟩ := hconn.exists_path_of_dist v y₁
    obtain ⟨p₂, -, hp₂⟩ := hconn.exists_path_of_dist v y₂
    exact (dist_le (p₁.reverse.append p₂)).trans (by simp [hp₁, hp₂])
  · obtain ⟨q, -, hq_len⟩ := hconn.exists_path_of_dist y₁ y₂
    have hv : v ∈ q.support := mem_support_of_cutComp_not_mem hy₁
      (Set.disjoint_right.1 (cutComp_disjoint hnc h1 h2 hne) hy₂) q
    have : G.dist v y₁ ≤ (q.takeUntil v hv).length := by rw [SimpleGraph.dist_comm]; exact dist_le _
    have : G.dist v y₂ ≤ (q.dropUntil v hv).length := dist_le _
    have : (q.takeUntil v hv).length + (q.dropUntil v hv).length = q.length := by
      rw [← Walk.length_append, Walk.take_spec]
    omega

private lemma cycle_subset_cutComp {G : SimpleGraph ι} {v x u w : ι} {c : G.Walk u u}
    (hc : c.IsCycle) (hnc : ¬ OnCycle G v) (hw : w ∈ c.support) (hwc : w ∈ cutComp G v x) :
    ∀ z ∈ c.support, z ∈ cutComp G v x := by
  classical
  intro z hz; have hvc : v ∉ c.support := fun hv ↦ hnc (onCycle_iff.2 ⟨u, c, hc, hv⟩)
  have hzm : z ∈ (c.rotate w hw).support := (Walk.mem_support_rotate_iff c w hw).2 hz
  exact ⟨fun hEq ↦ hvc (hEq ▸ hz), hwc.2.choose.append ((c.rotate w hw).takeUntil z hzm), fun hm ↦
    ((Walk.mem_support_append_iff _ _).1 hm).elim hwc.2.choose_spec fun h ↦
      hvc ((Walk.mem_support_rotate_iff c w hw).1 (Walk.support_takeUntil_subset_support _ hzm h))⟩

private lemma exists_onCycle_in_cutComp [Fintype ι] {G : SimpleGraph ι}
    (hnoleaf : ∀ v, ¬ IsLeaf G v) {v x : ι} (hnc : ¬ OnCycle G v) (hvx : G.Adj v x) :
    ∃ w ∈ cutComp G v x, OnCycle G w := by
  classical
  by_contra hno; push Not at hno; let C := cutComp G v x; let H := G.induce C
  have hx : x ∈ C := ⟨hvx.ne', Walk.nil, by simp [hvx.ne]⟩
  have hreach : ∀ {a b : ι} (p : G.Walk a b) (ha : a ∈ C), v ∉ p.support →
      ∃ hb : b ∈ C, H.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro a b p; induction p with
    | nil => intro ha _; exact ⟨ha, Reachable.refl _⟩
    | @cons a b c h q ih =>
      intro ha hp; have hq : v ∉ q.support := fun hm ↦ hp (List.mem_cons_of_mem a hm)
      have hbv : b ≠ v := fun he ↦ hq (he ▸ q.start_mem_support)
      have hb : b ∈ C := ⟨hbv, ha.2.choose.concat h, fun hm ↦ by
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
        exact hm.elim ha.2.choose_spec (Ne.symm hbv)⟩
      obtain ⟨hc, hr⟩ := ih hb hq
      exact ⟨hc, (show H.Adj ⟨a, ha⟩ ⟨b, hb⟩ from h).reachable.trans hr⟩
  have : Nonempty C := ⟨⟨x, hx⟩⟩
  have hH_tree : H.IsTree := ⟨⟨fun a b ↦
    (hreach a.2.2.choose hx a.2.2.choose_spec).2.symm.trans
      (hreach b.2.2.choose hx b.2.2.choose_spec).2⟩, fun a c' hc' ↦
    hno a.1 a.2 (onCycle_iff.2 ⟨a.1, c'.map (Embedding.induce C).toHom,
      hc'.map Subtype.val_injective, Walk.start_mem_support _⟩)⟩
  by_cases hnt : Nontrivial C
  · obtain ⟨b₁, b₂, hne12, hd1, hd2⟩ := hH_tree.exists_ne_and_degree_eq_one
    obtain ⟨b, hbx, hdeg⟩ : ∃ b : C, b ≠ ⟨x, hx⟩ ∧ H.degree b = 1 :=
      if h : b₁ = ⟨x, hx⟩ then ⟨b₂, h ▸ hne12.symm, hd2⟩ else ⟨b₁, h, hd1⟩
    obtain ⟨p, hbp, hp_uniq⟩ := degree_eq_one_iff_existsUnique_adj.1 hdeg
    refine hnoleaf b.1 ((isLeaf_iff G b.1).2 (degree_eq_one_iff_existsUnique_adj.2
      ⟨p.1, hbp, fun z hbz ↦ ?_⟩))
    have hzv : z ≠ v := fun h ↦ b.2.2.choose_spec (cut_vertex_no_bypass hnc hvx (h ▸ hbz.symm)
      (fun he ↦ hbx (Subtype.ext he.symm)) b.2.2.choose)
    exact congrArg Subtype.val (hp_uniq ⟨z, hzv, b.2.2.choose.concat hbz, fun hm ↦ by
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
      exact hm.elim b.2.2.choose_spec (Ne.symm hzv)⟩ hbz)
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact hnoleaf x ((isLeaf_iff G x).2 (degree_eq_one_iff_existsUnique_adj.2
      ⟨v, hvx.symm, fun z hxz ↦ by_contra fun hzv ↦ hxz.ne' (congrArg Subtype.val (Subsingleton.elim
        (α := C) ⟨z, hzv, Walk.cons hxz Walk.nil, by simp [hvx.ne, Ne.symm hzv]⟩ ⟨x, hx⟩))⟩))

private lemma degree_eq_two_of_not_onCycle [Fintype ι] {G : SimpleGraph ι} [DecidableRel G.Adj]
    (hconn : G.Connected) (hnoleaf : ∀ v, ¬ IsLeaf G v)
    (hodd : ∀ (u₁ u₂ : ι) (c₁ : G.Walk u₁ u₁) (c₂ : G.Walk u₂ u₂),
      ArePathAdjacent G c₁ c₂ → Odd (distBetweenCycles G c₁ c₂))
    {u₀ : ι} {c₀ : G.Walk u₀ u₀} (hc₀ : c₀.IsCycle) {v : ι} (hnc : ¬ OnCycle G v) :
    G.degree v = 2 := by
  classical
  have hdeg_ge2 : 2 ≤ G.degree v := by
    obtain ⟨p, -, -⟩ := hconn.exists_path_of_dist v u₀
    have hp_pos : 0 < p.length := by
      cases p with
      | nil => exact absurd (onCycle_iff.2 ⟨u₀, c₀, hc₀, c₀.start_mem_support⟩) hnc
      | cons _ _ => simp
    have : 0 < G.degree v := card_pos.2 ⟨p.getVert 1, (mem_neighborFinset G v _).2
      (by simpa [Walk.getVert_zero] using p.adj_getVert_succ hp_pos)⟩
    have : G.degree v ≠ 1 := fun h ↦ hnoleaf v ((isLeaf_iff G v).2 h); omega
  have hbranch : ∀ x, G.Adj v x → ∃ (w uC : ι) (C : G.Walk uC uC) (p : G.Walk v w),
      w ∈ cutComp G v x ∧ C.IsCycle ∧ w ∈ C.support ∧ p.IsPath ∧
      (∀ z ∈ cutComp G v x, OnCycle G z → G.dist v w ≤ G.dist v z) ∧
      (∀ z ∈ p.support.tail, z ∈ cutComp G v x) ∧ (∀ z ∈ p.support, z ≠ w → ¬ OnCycle G z) := by
    intro x hvx; obtain ⟨w₀, hw₀1, hw₀2⟩ := exists_onCycle_in_cutComp hnoleaf hnc hvx
    obtain ⟨w, hwA, hw_min⟩ := exists_min_image
      (univ.filter fun w ↦ w ∈ cutComp G v x ∧ OnCycle G w) (G.dist v)
      ⟨w₀, mem_filter.2 ⟨mem_univ w₀, hw₀1, hw₀2⟩⟩
    obtain ⟨hwC, hwO⟩ := (mem_filter.1 hwA).2; obtain ⟨uC, C, hC, hwC_supp⟩ := onCycle_iff.1 hwO
    obtain ⟨p, hp_path, hp_len⟩ := hconn.exists_path_of_dist v w
    cases p with
    | nil => exact absurd rfl hwC.1
    | @cons _ x' _ hvx' q =>
      have hvq := not_mem_support_tail_of_isPath hp_path
      have hxx' : x' = x := by_contra fun hne' ↦
        Set.disjoint_left.1 (cutComp_disjoint hnc hvx' hvx hne') ⟨hwC.1, q, hvq⟩ hwC
      subst hxx'
      have htail_in : ∀ z ∈ (Walk.cons hvx' q).support.tail, z ∈ cutComp G v x' := fun z hz ↦
        ⟨fun h ↦ hvq (h ▸ hz), q.takeUntil z hz, fun hm ↦
          hvq (Walk.support_takeUntil_subset_support q hz hm)⟩
      refine ⟨w, uC, C, Walk.cons hvx' q, hwC, hC, hwC_supp, hp_path,
        fun z hz1 hz2 ↦ hw_min z (mem_filter.2 ⟨mem_univ z, hz1, hz2⟩), htail_in,
        fun z hz hzw hzc ↦ (List.mem_cons.1 hz).elim (fun h ↦ hnc (h ▸ hzc)) fun hzq ↦ ?_⟩
      have := hw_min z (mem_filter.2 ⟨mem_univ z, htail_in z hzq, hzc⟩)
      have hsum := congrArg Walk.length (Walk.take_spec (Walk.cons hvx' q) hz)
      rw [Walk.length_append] at hsum
      have : 0 < ((Walk.cons hvx' q).dropUntil z hz).length := by_contra fun h0 ↦
        hzw (Walk.length_eq_zero_iff.1 (Nat.eq_zero_of_not_pos h0)).eq
      have : G.dist v z ≤ ((Walk.cons hvx' q).takeUntil z hz).length := dist_le _; omega
  choose w uC C p hw hC hm hp hmin htail hdrop using hbranch
  have hpair_odd : ∀ x₁ x₂ (hx₁ : G.Adj v x₁) (hx₂ : G.Adj v x₂), x₁ ≠ x₂ →
      Odd (G.dist v (w x₁ hx₁) + G.dist v (w x₂ hx₂)) := by
    intro x₁ x₂ hx₁ hx₂ hne
    have hC₁_sub := cycle_subset_cutComp (hC x₁ hx₁) hnc (hm x₁ hx₁) (hw x₁ hx₁)
    have hC₂_sub := cycle_subset_cutComp (hC x₂ hx₂) hnc (hm x₂ hx₂) (hw x₂ hx₂)
    have hdisj := cutComp_disjoint hnc hx₁ hx₂ hne
    let q := (p x₁ hx₁).reverse.append (p x₂ hx₂)
    have hq_path : q.IsPath := by
      rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append]
      refine ⟨(hp x₁ hx₁).reverse.support_nodup.sublist (List.dropLast_sublist _),
        (hp x₂ hx₂).support_nodup, fun a ha b hb hEq ↦ ?_⟩; subst hEq
      have ha_c1 : a ∈ cutComp G v x₁ := htail x₁ hx₁ a (by
        rw [Walk.support_reverse, ← List.mem_reverse, ← List.tail_reverse,
          List.reverse_reverse] at ha; exact ha)
      have ha_t2 : a ∈ (p x₂ hx₂).support.tail := by
        cases hps : (p x₂ hx₂).support with
        | nil => exact absurd (p x₂ hx₂).start_mem_support (by simp [hps])
        | cons s l =>
          have hs : s = v := by
            have h := Walk.head_support (p x₂ hx₂); simp only [hps, List.head_cons] at h; exact h
          rw [hps] at hb; exact (List.mem_cons.1 hb).resolve_left fun h ↦ ha_c1.1 (h.trans hs)
      exact Set.disjoint_left.1 hdisj ha_c1 (htail x₂ hx₂ a ha_t2)
    have hdist_eq : distBetweenCycles G (C x₁ hx₁) (C x₂ hx₂) =
        G.dist v (w x₁ hx₁) + G.dist v (w x₂ hx₂) := by
      refine le_antisymm ((distBetweenCycles_le_dist (hm x₁ hx₁) (hm x₂ hx₂)).trans
        (by rw [cutComp_dist_eq_add hconn hnc hx₁ hx₂ hne (hw x₁ hx₁) (hw x₂ hx₂)])) ?_
      obtain ⟨a, ha, b, hb, hab⟩ := exists_dist_eq_distBetweenCycles G (C x₁ hx₁) (C x₂ hx₂)
      rw [← hab, cutComp_dist_eq_add hconn hnc hx₁ hx₂ hne (hC₁_sub a ha) (hC₂_sub b hb)]
      exact Nat.add_le_add
        (hmin x₁ hx₁ a (hC₁_sub a ha) (onCycle_iff.2 ⟨_, C x₁ hx₁, hC x₁ hx₁, ha⟩))
        (hmin x₂ hx₂ b (hC₂_sub b hb) (onCycle_iff.2 ⟨_, C x₂ hx₂, hC x₂ hx₂, hb⟩))
    refine hdist_eq ▸ hodd _ _ (C x₁ hx₁) (C x₂ hx₂) (arePathAdjacent_iff.2
      ⟨hC x₁ hx₁, hC x₂ hx₂, fun hEq ↦ Set.disjoint_left.1 hdisj (hw x₁ hx₁) (hC₂_sub _
        (List.mem_toFinset.1 ((support_and_length_eq_of_edgeSet_eq (hC x₁ hx₁) (hC x₂ hx₂) hEq).1 ▸
          List.mem_toFinset.2 (hm x₁ hx₁)))),
       w x₁ hx₁, w x₂ hx₂, hm x₁ hx₁, hm x₂ hx₂, q, hq_path, fun z hz ↦ ?_⟩)
    have hz_t := List.dropLast_subset _ hz
    have hz_d : z ∈ q.support.dropLast := by
      cases hqs : q.support with
      | nil => simp [hqs] at hz
      | cons a t =>
        cases t with
        | nil => simp [hqs] at hz
        | cons b s => rw [hqs] at hz; exact List.mem_cons_of_mem a hz
    exact ((Walk.mem_support_append_iff _ _).1 (List.tail_subset _ hz_t)).elim
      (fun h1 ↦ hdrop x₁ hx₁ z (List.mem_reverse.1 (Walk.support_reverse _ ▸ h1))
        (fun h ↦ not_mem_support_tail_of_isPath hq_path (h ▸ hz_t)))
      (fun h2 ↦ hdrop x₂ hx₂ z h2 fun h ↦ not_mem_support_tail_of_isPath hq_path.reverse
        (by rw [Walk.support_reverse, List.tail_reverse, List.mem_reverse]; exact h ▸ hz_d))
  by_contra hne2
  obtain ⟨x₁, hx₁, x₂, hx₂, x₃, hx₃, h12, h13, h23⟩ := two_lt_card.1
    (show 2 < (G.neighborFinset v).card by rw [card_neighborFinset_eq_degree]; omega)
  rw [mem_neighborFinset] at hx₁ hx₂ hx₃
  obtain ⟨a, ha⟩ := hpair_odd x₁ x₂ hx₁ hx₂ h12; obtain ⟨b, hb⟩ := hpair_odd x₂ x₃ hx₂ hx₃ h23
  obtain ⟨d, hd⟩ := hpair_odd x₁ x₃ hx₁ hx₃ h13; omega

private noncomputable def ncComp [Fintype ι] (G : SimpleGraph ι) (v₀ : ι) : Finset ι := by
  classical exact univ.filter fun y ↦ ∃ p : G.Walk v₀ y, ∀ z ∈ p.support, ¬ OnCycle G z

/-- **Paper Lemma `nl111`**: Let `P` be an irreducible combinatorially symmetric sign pattern
whose underlying undirected graph `G` has no leaf and satisfies that every pair of path-adjacent
cycles in `G` has odd distance. Then for any cycle `c` in `G`, the complement `V(G) \ V(c)`
admits a composite cycle in `D(P)`. -/
theorem exists_spanning_compositeCycle_containing_cycle [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι SignType} (hirr : IsIrreduciblePattern P)
    (hcs : IsCombinatoriallySymmetric P)
    (hnoleaf : ∀ v : ι, ¬ IsLeaf (underlyingGraph P) v)
    (hodd : ∀ (u₁ u₂ : ι) (c₁ : (underlyingGraph P).Walk u₁ u₁)
      (c₂ : (underlyingGraph P).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph P) c₁ c₂ →
      Odd (distBetweenCycles (underlyingGraph P) c₁ c₂))
    {u : ι} (c : (underlyingGraph P).Walk u u) (hc : c.IsCycle) :
    ∃ (U : Finset ι) (τ : Equiv.Perm U),
      Disjoint U c.support.toFinset ∧ U ∪ c.support.toFinset = univ ∧ IsCompositeCycle P U τ := by
  classical
  let G := underlyingGraph P; have hconn := hirr.connected_underlyingGraph hcs
  have hcyc_disj : ∀ {a b : ι} {c₁ : G.Walk a a} {c₂ : G.Walk b b},
      c₁.IsCycle → c₂.IsCycle → c₁.edgeSet ≠ c₂.edgeSet →
      Disjoint c₁.support.toFinset c₂.support.toFinset := fun {a b c₁ c₂} hc₁ hc₂ hne ↦
    disjoint_left.2 fun v hv₁ hv₂ ↦ by
      have h0 : distBetweenCycles G c₁ c₂ = 0 := Nat.eq_zero_of_le_zero (by
        simpa using distBetweenCycles_le_dist (List.mem_toFinset.1 hv₁) (List.mem_toFinset.1 hv₂))
      exact Nat.not_odd_zero (h0 ▸ hodd _ _ _ _ (arePathAdjacent_iff.2
        ⟨hc₁, hc₂, hne, v, v, List.mem_toFinset.1 hv₁, List.mem_toFinset.1 hv₂,
          Walk.nil, Walk.IsPath.nil, by simp⟩))
  have hdeg2 : ∀ {v : ι}, ¬ OnCycle G v → G.degree v = 2 :=
    degree_eq_two_of_not_onCycle hconn hnoleaf hodd hc
  have hnc_mem : ∀ v₀ y, y ∈ ncComp G v₀ ↔ ∃ p : G.Walk v₀ y, ∀ z ∈ p.support, ¬ OnCycle G z := by
    intro v₀ y; unfold ncComp; simp
  have hnc_eq : ∀ v₀ y, y ∈ ncComp G v₀ → ncComp G y = ncComp G v₀ := fun v₀ y hy ↦ by
    obtain ⟨p, hp⟩ := (hnc_mem v₀ y).1 hy; ext z; rw [hnc_mem, hnc_mem]
    exact ⟨fun ⟨q, hq⟩ ↦ ⟨p.append q, fun w hw ↦ ((Walk.mem_support_append_iff p q).1 hw).elim
        (hp w) (hq w)⟩, fun ⟨q, hq⟩ ↦ ⟨p.reverse.append q, fun w hw ↦
        ((Walk.mem_support_append_iff p.reverse q).1 hw).elim
          (fun h ↦ hp w (List.mem_reverse.1 (Walk.support_reverse p ▸ h))) (hq w)⟩⟩
  have hnc_perm : ∀ v₀, ¬ OnCycle G v₀ →
      ∃ τ : Equiv.Perm (ncComp G v₀), IsCompositeCycle P (ncComp G v₀) τ := by
    intro v₀ hv₀; set K := ncComp G v₀
    have hv₀K : v₀ ∈ K := (hnc_mem v₀ v₀).2 ⟨Walk.nil, by simpa using hv₀⟩
    have hK_nc : ∀ x ∈ K, ¬ OnCycle G x := fun x hx ↦
      let ⟨p, hp⟩ := (hnc_mem v₀ x).1 hx; hp x p.end_mem_support
    let lens := (range (Fintype.card ι)).filter fun ℓ ↦
      ∃ (a b : ι) (p : G.Walk a b), a ∈ K ∧ p.IsPath ∧ (∀ z ∈ p.support, z ∈ K) ∧ p.length = ℓ
    obtain ⟨ℓmax, hℓm, hℓ_max⟩ := exists_max_image lens id ⟨0, mem_filter.2
      ⟨mem_range.2 (Fintype.card_pos_iff.2 ⟨v₀⟩), v₀, v₀, Walk.nil, hv₀K,
        Walk.IsPath.nil, by simpa using hv₀K, rfl⟩⟩
    obtain ⟨a, b, p, haK, hp_path, hp_inK, hp_len⟩ := (mem_filter.1 hℓm).2
    have hmax_len : ∀ {a' b' : ι} (p' : G.Walk a' b'), a' ∈ K → p'.IsPath →
        (∀ z ∈ p'.support, z ∈ K) → p'.length ≤ p.length := fun p' ha' hp' hK' ↦
      hp_len ▸ hℓ_max p'.length
        (mem_filter.2 ⟨mem_range.2 hp'.length_lt, _, _, p', ha', hp', hK', rfl⟩)
    have hKa := hnc_eq v₀ a haK
    have hp_inj : ∀ {s t}, s ≤ p.length → t ≤ p.length → p.getVert s = p.getVert t → s = t :=
      fun hs ht h ↦ hp_path.getVert_injOn (Set.mem_Iic.2 hs) (Set.mem_Iic.2 ht) h
    have hp_cover : p.support.toFinset = K := by
      refine Subset.antisymm (fun z hz ↦ hp_inK z (List.mem_toFinset.1 hz)) fun y hyK ↦ ?_
      by_contra hy_not; obtain ⟨q, hq_nc⟩ := (hnc_mem a y).1 (hKa.symm ▸ hyK)
      have hex_j : ∃ j, j ≤ q.length ∧ q.getVert j ∉ p.support :=
        ⟨q.length, le_rfl, by simpa [List.mem_toFinset] using hy_not⟩
      set j := Nat.find hex_j; obtain ⟨hj_le, hj_not⟩ := Nat.find_spec hex_j
      have hj_pos : 0 < j := by_contra fun h0 ↦
        hj_not (by simp [j, Nat.eq_zero_of_not_pos h0])
      have hprev_in : q.getVert (j - 1) ∈ p.support := by_contra fun hnot ↦
        Nat.find_min hex_j (by omega : j - 1 < j) ⟨by omega, hnot⟩
      set z := q.getVert (j - 1); set w := q.getVert j
      have hzw : G.Adj z w := by
        have hlt : j - 1 < q.length := by omega
        simpa [z, w, j, show j - 1 + 1 = j by omega] using q.adj_getVert_succ hlt
      have hwK : w ∈ K := by
        change w ∈ ncComp G v₀; rw [← hKa]; exact (hnc_mem a w).2
          ⟨q.takeUntil w (q.getVert_mem_support j),
           fun x hx ↦ hq_nc x (Walk.support_takeUntil_subset_support q _ hx)⟩
      obtain ⟨i, hzi, hi_le⟩ := Walk.mem_support_iff_exists_getVert.1 hprev_in
      by_cases hi0 : i = 0
      · have := hmax_len (Walk.cons ((by simpa [hi0] using hzi.symm : z = a) ▸ hzw.symm) p)
          hwK (Walk.IsPath.cons hp_path hj_not)
          (fun x hx ↦ (List.mem_cons.1 hx).elim (· ▸ hwK) (hp_inK x)); simp at this
      · by_cases hil : i = p.length
        · have hlen := hmax_len (p.concat ((by simpa [hil] using hzi.symm : z = b) ▸ hzw)) haK
            ((Walk.isPath_concat _).2 ⟨hp_path, hj_not⟩) (fun x hx ↦ by
              simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
              exact hx.elim (hp_inK x) (· ▸ hwK)); rw [Walk.length_concat] at hlen; omega
        · have h3 : 2 < (G.neighborFinset z).card := two_lt_card.2
            ⟨p.getVert (i - 1), (mem_neighborFinset G z _).2 (by
              simpa [hzi, show i - 1 + 1 = i by omega] using
                (p.adj_getVert_succ (by omega : i - 1 < p.length)).symm),
             p.getVert (i + 1), (mem_neighborFinset G z _).2 (by
              simpa [hzi] using p.adj_getVert_succ (by omega : i < p.length)),
             w, (mem_neighborFinset G z _).2 hzw,
             fun h ↦ by have := hp_inj (by omega) (by omega) h; omega,
             fun h ↦ hj_not (h ▸ p.getVert_mem_support _),
             fun h ↦ hj_not (h ▸ p.getVert_mem_support _)⟩
          rw [card_neighborFinset_eq_degree, hdeg2 (hK_nc z (hp_inK z hprev_in))] at h3; omega
    have hex_out : ∀ {a' b' : ι} (p' : G.Walk a' b'), p'.IsPath → p'.support.toFinset = K →
        0 < p'.length → ∃ u', u' ∉ K ∧ G.Adj a' u' ∧ u' ≠ p'.getVert 1 := by
      intro a' b' p' hp' hcov hpos
      have ha_n1 : G.Adj a' (p'.getVert 1) := by
        have := p'.adj_getVert_succ hpos; rwa [Walk.getVert_zero] at this
      have haK' : a' ∈ K := hcov ▸ List.mem_toFinset.2 p'.start_mem_support
      obtain ⟨u', hu'⟩ := card_pos.1
        (show 0 < ((G.neighborFinset a').erase (p'.getVert 1)).card by
          have := card_erase_add_one ((mem_neighborFinset G a' _).2 ha_n1)
          rw [card_neighborFinset_eq_degree, hdeg2 (hK_nc a' haK')] at this; omega)
      have hne1 := (mem_erase.1 hu').1
      have hadj := (mem_neighborFinset G a' u').1 (mem_of_mem_erase hu')
      refine ⟨u', fun huK ↦ ?_, hadj, hne1⟩
      obtain ⟨j, hxj, hj_le⟩ := Walk.mem_support_iff_exists_getVert.1
        (List.mem_toFinset.1 (hcov.symm ▸ huK))
      have : j ≠ 0 := fun h ↦ hadj.ne (by simpa [h, Walk.getVert_zero] using hxj)
      have : j ≠ 1 := fun h ↦ hne1 (by simpa [h] using hxj.symm)
      exact hK_nc a' haK' (onCycle_iff.2 ⟨a', _, isCycle_concat_of_isPath (hp'.take j)
        (hxj ▸ hadj.symm) (by rw [Walk.take_length, Nat.min_eq_left hj_le]; omega),
        Walk.start_mem_support _⟩)
    have hends : ∃ (u₁ u₂ r : ι), u₁ ∉ K ∧ u₂ ∉ K ∧ G.Adj u₁ a ∧ G.Adj b u₂ ∧
        G.Adj a r ∧ u₁ ≠ r ∧ u₂ ∈ cutComp G a r := by
      by_cases h0 : p.length = 0
      · obtain ⟨u₁, u₂, h12, hEq⟩ := card_eq_two.1
          (by rw [card_neighborFinset_eq_degree (G := G) (v := a), hdeg2 (hK_nc a haK)])
        have ha1 : G.Adj a u₁ := (mem_neighborFinset G a u₁).1 (hEq ▸ mem_insert_self _ _)
        have ha2 : G.Adj a u₂ := (mem_neighborFinset G a u₂).1
          (hEq ▸ mem_insert_of_mem (mem_singleton_self _))
        have hnotK : ∀ w, G.Adj a w → w ∉ K := fun w haw hwK ↦ by
          obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1
            (List.mem_toFinset.1 (hp_cover.symm ▸ hwK))
          exact haw.ne (by simp [Nat.eq_zero_of_le_zero (h0 ▸ hj), Walk.getVert_zero])
        exact ⟨u₁, u₂, u₂, hnotK u₁ ha1, hnotK u₂ ha2, ha1.symm,
          (Walk.length_eq_zero_iff.1 h0).eq ▸ ha2, ha2, h12, ⟨ha2.ne', Walk.nil, by simp [ha2.ne]⟩⟩
      · have hpos := Nat.pos_of_ne_zero h0
        obtain ⟨u₁, hu₁K, hu₁a, hu₁ne⟩ := hex_out p hp_path hp_cover hpos
        obtain ⟨u₂, hu₂K, hbu₂, -⟩ := hex_out p.reverse hp_path.reverse
          (by rw [Walk.support_reverse, List.toFinset_reverse, hp_cover]) (by simpa using hpos)
        refine ⟨u₁, u₂, p.getVert 1, hu₁K, hu₂K, hu₁a.symm, hbu₂, by
            have := p.adj_getVert_succ hpos; rwa [Walk.getVert_zero] at this, hu₁ne,
          ⟨fun h ↦ hu₂K (h ▸ haK), (p.drop 1).concat hbu₂, fun hm ↦ ?_⟩⟩
        simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
        exact hm.elim (fun h1 ↦ by
          obtain ⟨t, ht, htle⟩ := Walk.mem_support_iff_exists_getVert.1 h1
          rw [Walk.drop_length] at htle; rw [Walk.drop_getVert] at ht
          have := hp_inj (by omega) (by omega) (ht.trans p.getVert_zero.symm); omega)
          fun h2 ↦ hu₂K (h2 ▸ haK)
    obtain ⟨u₁, u₂, r, hu₁K, hu₂K, hu₁a, hbu₂, har, hu₁r, hu₂_in⟩ := hends
    have hKb := hnc_eq v₀ b (hp_inK b p.end_mem_support)
    have hu₁O : OnCycle G u₁ := by_contra fun hnc ↦ hu₁K (by
      change u₁ ∈ ncComp G v₀; rw [← hKa]; exact (hnc_mem a u₁).2
        ⟨Walk.cons hu₁a.symm Walk.nil, by simp [hK_nc a haK, hnc]⟩)
    have hu₂O : OnCycle G u₂ := by_contra fun hnc ↦ hu₂K (by
      change u₂ ∈ ncComp G v₀; rw [← hKb]; exact (hnc_mem b u₂).2
        ⟨Walk.cons hbu₂ Walk.nil, by simp [hK_nc b (hp_inK b p.end_mem_support), hnc]⟩)
    obtain ⟨o₁, C₁, hC₁, hu₁C₁⟩ := onCycle_iff.1 hu₁O
    obtain ⟨o₂, C₂, hC₂, hu₂C₂⟩ := onCycle_iff.1 hu₂O
    have hC₁_in := cycle_subset_cutComp hC₁ (hK_nc a haK) hu₁C₁
      ⟨hu₁a.ne, Walk.nil, by simp [hu₁a.ne']⟩
    have hC₂_in := cycle_subset_cutComp hC₂ (hK_nc a haK) hu₂C₂ hu₂_in
    have hC_disj : ∀ x, x ∈ C₁.support → x ∉ C₂.support := fun x h1 h2 ↦
      Set.disjoint_left.1 (cutComp_disjoint (hK_nc a haK) hu₁a.symm har hu₁r)
        (hC₁_in x h1) (hC₂_in x h2)
    have hne_C : C₁.edgeSet ≠ C₂.edgeSet := fun hEq ↦ hC_disj u₁ hu₁C₁ (List.mem_toFinset.1
      ((support_and_length_eq_of_edgeSet_eq hC₁ hC₂ hEq).1 ▸ List.mem_toFinset.2 hu₁C₁))
    let q : G.Walk u₁ u₂ := (Walk.cons hu₁a p).concat hbu₂
    have hq_len : q.length = p.length + 2 := by simp [q, Walk.length_concat]
    have hq_path : q.IsPath := (Walk.isPath_concat hbu₂).2
      ⟨Walk.IsPath.cons hp_path (fun h ↦ hu₁K (hp_inK u₁ h)), fun h ↦
        (List.mem_cons.1 h).elim (fun h1 ↦ hC_disj u₁ hu₁C₁ (h1 ▸ hu₂C₂))
          (fun h2 ↦ hu₂K (hp_inK u₂ h2))⟩
    have hq_inj : ∀ {s t}, s ≤ q.length → t ≤ q.length → q.getVert s = q.getVert t → s = t :=
      fun hs ht h ↦ hq_path.getVert_injOn (Set.mem_Iic.2 hs) (Set.mem_Iic.2 ht) h
    have hdist_eq : distBetweenCycles G C₁ C₂ = p.length + 2 := by
      refine le_antisymm ((distBetweenCycles_le_dist hu₁C₁ hu₂C₂).trans (hq_len ▸ dist_le q)) ?_
      obtain ⟨z₁, hz₁, z₂, hz₂, hdz⟩ := exists_dist_eq_distBetweenCycles G C₁ C₂
      obtain ⟨w, -, hw_len⟩ := hconn.exists_path_of_dist z₁ z₂
      have hK_in_w : K ⊆ w.support.toFinset := fun x hxK ↦ by
        obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1
          (List.mem_toFinset.1 (hp_cover.symm ▸ hxK))
        have hxj : q.getVert (j + 1) = p.getVert j := by
          change ((Walk.cons hu₁a p).append (Walk.cons hbu₂ Walk.nil)).getVert (j + 1) = _
          rw [Walk.getVert_append', ite_eq_left (by simp; omega)]; rfl
        have hx_nc : ¬ OnCycle G (p.getVert j) := hK_nc _ (hp_inK _ (p.getVert_mem_support j))
        have hz1_in : z₁ ∈ cutComp G (p.getVert j) (q.getVert j) :=
          cycle_subset_cutComp hC₁ hx_nc hu₁C₁ ⟨fun h ↦ hx_nc (h ▸ hu₁O), (q.take j).reverse,
            fun hm ↦ by
              obtain ⟨t, ht, htle⟩ := Walk.mem_support_iff_exists_getVert.1
                (List.mem_reverse.1 (Walk.support_reverse _ ▸ hm))
              rw [Walk.take_length, Nat.min_eq_left (by omega)] at htle
              rw [Walk.take_getVert, Nat.min_eq_right htle] at ht
              have := hq_inj (by omega) (by omega) (ht.trans hxj.symm); omega⟩ z₁ hz₁
        have hz2_in : z₂ ∈ cutComp G (p.getVert j) (q.getVert (j + 2)) :=
          cycle_subset_cutComp hC₂ hx_nc hu₂C₂ ⟨fun h ↦ hx_nc (h ▸ hu₂O), q.drop (j + 2),
            fun hm ↦ by
              obtain ⟨t, ht, htle⟩ := Walk.mem_support_iff_exists_getVert.1 hm
              rw [Walk.drop_length] at htle; rw [Walk.drop_getVert] at ht
              have := hq_inj (by omega) (by omega) (ht.trans hxj.symm); omega⟩ z₂ hz₂
        exact List.mem_toFinset.2 (mem_support_of_cutComp_not_mem hz1_in (Set.disjoint_right.1
          (cutComp_disjoint hx_nc (hxj ▸ q.adj_getVert_succ (by omega : j < q.length)).symm
            (hxj ▸ q.adj_getVert_succ (by omega : j + 1 < q.length))
            fun h ↦ by have := hq_inj (by omega) (by omega) h; omega) hz2_in) w)
      have hcard_le := (card_le_card (insert_subset_iff.2 ⟨List.mem_toFinset.2 w.start_mem_support,
        insert_subset_iff.2 ⟨List.mem_toFinset.2 w.end_mem_support, hK_in_w⟩⟩)).trans
        (List.toFinset_card_le w.support)
      have hK_card : K.card = p.length + 1 := by
        rw [← hp_cover, List.toFinset_card_of_nodup hp_path.support_nodup, Walk.length_support]
      rw [card_insert_of_notMem (by
          simp [show z₁ ≠ z₂ from fun h ↦ hC_disj z₁ hz₁ (h ▸ hz₂),
            show z₁ ∉ K from fun h ↦ hK_nc z₁ h (onCycle_iff.2 ⟨o₁, C₁, hC₁, hz₁⟩)]),
        card_insert_of_notMem (fun h ↦ hK_nc z₂ h (onCycle_iff.2 ⟨o₂, C₂, hC₂, hz₂⟩)),
        hK_card, Walk.length_support] at hcard_le
      have hle_d : p.length + 2 ≤ distBetweenCycles G C₁ C₂ := by
        rw [← hdz, ← hw_len]; omega
      exact hle_d
    obtain ⟨m, hm⟩ := hdist_eq ▸ hodd o₁ o₂ C₁ C₂ (arePathAdjacent_iff.2
      ⟨hC₁, hC₂, hne_C, u₁, u₂, hu₁C₁, hu₂C₂, q, hq_path, fun z hz ↦
        hK_nc z (hp_inK z ((show q.support.tail.dropLast = p.support by
          simp [q, Walk.support_concat]) ▸ hz))⟩)
    obtain ⟨σK, htcK, -, -⟩ := exists_matching_of_disjoint_edges (P := P)
      (univ : Finset (Fin m)) (fun j ↦ p.getVert (2 * j.1))
      (fun j ↦ p.getVert (2 * j.1 + 1)) (fun j _ ↦ p.adj_getVert_succ (by omega))
      (fun j₁ _ j₂ _ hne ↦ disjoint_left.2 fun x hx₁ hx₂ ↦ by
        simp only [mem_insert, mem_singleton] at hx₁ hx₂
        exact hne (Fin.ext (by
          rcases hx₁ with rfl | rfl <;> rcases hx₂ with h | h <;>
            have := hp_inj (by omega) (by omega) h <;> omega)))
    have hbi_eq : (univ.biUnion fun j : Fin m ↦
        ({p.getVert (2 * j.1), p.getVert (2 * j.1 + 1)} : Finset ι)) = K := by
      rw [← hp_cover]; ext x
      simp only [mem_biUnion, mem_univ, true_and, mem_insert, mem_singleton, List.mem_toFinset]
      refine ⟨fun ⟨_, hj⟩ ↦ hj.elim (· ▸ p.getVert_mem_support _) (· ▸ p.getVert_mem_support _),
        fun hx ↦ ?_⟩
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hx
      exact ⟨⟨i / 2, by omega⟩, if he : i % 2 = 0 then Or.inl (congrArg p.getVert (by dsimp; omega))
        else Or.inr (congrArg p.getVert (by dsimp; omega))⟩
    have hres : ∃ τ : Equiv.Perm (univ.biUnion fun j : Fin m ↦
        ({p.getVert (2 * j.1), p.getVert (2 * j.1 + 1)} : Finset ι)),
        IsCompositeCycle P _ τ := ⟨σK, (isTwoCycleComposite_iff.1 htcK).1⟩
    rwa [hbi_eq] at hres
  let cycOf (v : ι) (h : OnCycle G v) := (onCycle_iff.1 h).choose_spec.choose
  have cycOf_spec : ∀ v (h : OnCycle G v), (cycOf v h).IsCycle ∧ v ∈ (cycOf v h).support :=
    fun v h ↦ (onCycle_iff.1 h).choose_spec.choose_spec
  let partOf : ι → Finset ι := fun v ↦
    if h : OnCycle G v then (cycOf v h).support.toFinset else ncComp G v
  have hpart_all : ∀ v, (OnCycle G v → ∀ x ∈ partOf v, OnCycle G x) ∧
      (¬ OnCycle G v → ∀ x ∈ partOf v, ¬ OnCycle G x) := fun v ↦
    ⟨fun h x hx ↦ by
      simp only [partOf, dite_eq_left h] at hx
      exact onCycle_iff.2 ⟨_, _, (cycOf_spec v h).1, List.mem_toFinset.1 hx⟩,
    fun h x hx ↦ by
      simp only [partOf, h, ↓reduceDIte] at hx
      exact let ⟨p, hp⟩ := (hnc_mem v x).1 hx; hp x p.end_mem_support⟩
  let parts : Finset (Finset ι) := (univ.filter (· ∉ c.support)).image partOf
  have hpart_disj_c : ∀ A ∈ parts, Disjoint A c.support.toFinset := fun A hA ↦ by
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hA; have hvc := (mem_filter.1 hv).2
    by_cases h : OnCycle G v
    · simp only [partOf, dite_eq_left h]
      exact hcyc_disj (cycOf_spec v h).1 hc fun he ↦ hvc (List.mem_toFinset.1
        ((support_and_length_eq_of_edgeSet_eq (cycOf_spec v h).1 hc he).1 ▸
          List.mem_toFinset.2 (cycOf_spec v h).2))
    · exact disjoint_left.2 fun x hx1 hx2 ↦
        (hpart_all v).2 h x hx1 (onCycle_iff.2 ⟨u, c, hc, List.mem_toFinset.1 hx2⟩)
  have hpart_pw : Set.PairwiseDisjoint (parts : Set (Finset ι)) id := fun A hA B hB hne ↦ by
    obtain ⟨v₁, _, rfl⟩ := mem_image.1 hA; obtain ⟨v₂, _, rfl⟩ := mem_image.1 hB
    by_cases h1 : OnCycle G v₁ <;> by_cases h2 : OnCycle G v₂
    · simp only [partOf, dite_eq_left h1, dite_eq_left h2] at hne ⊢
      by_cases he : (cycOf v₁ h1).edgeSet = (cycOf v₂ h2).edgeSet
      · exact absurd (support_and_length_eq_of_edgeSet_eq
          (cycOf_spec v₁ h1).1 (cycOf_spec v₂ h2).1 he).1 hne
      · exact hcyc_disj (cycOf_spec v₁ h1).1 (cycOf_spec v₂ h2).1 he
    · exact disjoint_left.2 fun x h1' h2' ↦ (hpart_all v₂).2 h2 x h2' ((hpart_all v₁).1 h1 x h1')
    · exact disjoint_left.2 fun x h1' h2' ↦ (hpart_all v₁).2 h1 x h1' ((hpart_all v₂).1 h2 x h2')
    · simp only [partOf, h1, h2, ↓reduceDIte] at hne ⊢
      exact disjoint_left.2 fun x h1' h2' ↦ hne ((hnc_eq v₁ x h1').symm.trans (hnc_eq v₂ x h2'))
  have hpart_perm : ∀ A ∈ parts, ∃ σ : Equiv.Perm A, IsCompositeCycle P A σ := fun A hA ↦ by
    obtain ⟨v, _, rfl⟩ := mem_image.1 hA
    by_cases h : OnCycle G v
    · rw [show partOf v = (cycOf v h).support.toFinset by simp [partOf, h]]
      obtain ⟨σ, hσ, -, -⟩ := exists_compositeCycle_of_isCycle (cycOf_spec v h).1; exact ⟨σ, hσ⟩
    · rw [show partOf v = ncComp G v by simp [partOf, h]]; exact hnc_perm v h
  choose σp hσp using hpart_perm; obtain ⟨τ, hτ⟩ := exists_perm_biUnion parts id hpart_pw σp
  refine ⟨parts.biUnion id, τ, (disjoint_biUnion_left _ _ _).2 hpart_disj_c, ?_,
    isCompositeCycle_iff.2 fun x ↦ ?_⟩
  · ext v; simp only [mem_union, mem_biUnion, id_eq, mem_univ, iff_true]
    exact if hvc : v ∈ c.support then Or.inr (List.mem_toFinset.2 hvc) else Or.inl ⟨partOf v,
      mem_image.2 ⟨v, mem_filter.2 ⟨mem_univ v, hvc⟩, rfl⟩, by
        dsimp only [partOf]; split_ifs with h
        · exact List.mem_toFinset.2 (cycOf_spec v h).2
        · exact (hnc_mem v v).2 ⟨Walk.nil, by simpa using h⟩⟩
  · obtain ⟨A, hA, hxA⟩ := mem_biUnion.1 x.2
    change P x.1 (τ ⟨x.1, mem_biUnion.2 ⟨A, hA, hxA⟩⟩).1 ≠ 0
    rw [hτ A hA ⟨x.1, hxA⟩]; exact isCompositeCycle_iff.1 (hσp A hA) ⟨x.1, hxA⟩

/-- Direct corollary of `exists_spanning_compositeCycle_containing_cycle`: `D(P)` has a spanning
composite cycle permutation `σ : Equiv.Perm Finset.univ` advancing every vertex along `c`. -/
theorem exists_spanning_perm_containing_cycle [Fintype ι] {P : Matrix ι ι SignType}
    (hirr : IsIrreduciblePattern P) (hcs : IsCombinatoriallySymmetric P)
    (hnoleaf : ∀ v : ι, ¬ IsLeaf (underlyingGraph P) v)
    (hodd : ∀ (u₁ u₂ : ι) (c₁ : (underlyingGraph P).Walk u₁ u₁)
      (c₂ : (underlyingGraph P).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph P) c₁ c₂ →
      Odd (distBetweenCycles (underlyingGraph P) c₁ c₂))
    {u : ι} (c : (underlyingGraph P).Walk u u) (hc : c.IsCycle) :
    ∃ σ : Equiv.Perm (univ : Finset ι),
      IsCompositeCycle P univ σ ∧
      ∀ (i : ℕ), i < c.length →
        (σ ⟨c.getVert i, mem_univ _⟩).1 = c.getVert (i + 1) := by
  classical
  obtain ⟨U, τ, hdisj, hunion, hτ⟩ :=
    exists_spanning_compositeCycle_containing_cycle hirr hcs hnoleaf hodd c hc
  obtain ⟨σc, hσc, -, hstep⟩ := exists_compositeCycle_of_isCycle hc
  obtain ⟨σ', hσL, hσR⟩ := exists_perm_union hdisj τ σc
  let e : (U ∪ c.support.toFinset : Finset ι) ≃ (univ : Finset ι) :=
    Equiv.subtypeEquivRight fun x ↦ by simp [hunion]
  refine ⟨Equiv.permCongr e σ', isCompositeCycle_iff.2 fun x ↦ ?_, fun i hi ↦
    (hσR ⟨c.getVert i, List.mem_toFinset.2 (c.getVert_mem_support i)⟩).trans (hstep i hi)⟩
  change P x.1 (σ' (e.symm x)).1 ≠ 0
  by_cases hxU : x.1 ∈ U
  · change P x.1 (σ' ⟨x.1, mem_union_left _ hxU⟩).1 ≠ 0
    rw [hσL ⟨x.1, hxU⟩]; exact isCompositeCycle_iff.1 hτ ⟨x.1, hxU⟩
  · have hxc : x.1 ∈ c.support.toFinset := (mem_union.1 (hunion.symm ▸ x.2)).resolve_left hxU
    change P x.1 (σ' ⟨x.1, mem_union_right _ hxc⟩).1 ≠ 0
    rw [hσR ⟨x.1, hxc⟩]; exact isCompositeCycle_iff.1 hσc ⟨x.1, hxc⟩

/-- Under the hypotheses of Lemma `nl111` (with at least one cycle), the maximum composite cycle
length of `D(P)` equals `Fintype.card ι`. -/
theorem maxCompositeCycleLen_eq_card_of_odd_pathAdjacent [Fintype ι] {P : Matrix ι ι SignType}
    (hirr : IsIrreduciblePattern P) (hcs : IsCombinatoriallySymmetric P)
    (hnoleaf : ∀ v : ι, ¬ IsLeaf (underlyingGraph P) v)
    (hodd : ∀ (u₁ u₂ : ι) (c₁ : (underlyingGraph P).Walk u₁ u₁)
      (c₂ : (underlyingGraph P).Walk u₂ u₂),
      ArePathAdjacent (underlyingGraph P) c₁ c₂ →
      Odd (distBetweenCycles (underlyingGraph P) c₁ c₂))
    (hcyc : ∃ (u : ι) (c : (underlyingGraph P).Walk u u), c.IsCycle) :
    maxCompositeCycleLen P = Fintype.card ι := by
  obtain ⟨u, c, hc⟩ := hcyc
  obtain ⟨σ, hσ, -⟩ := exists_spanning_perm_containing_cycle hirr hcs hnoleaf hodd c hc
  exact le_antisymm (maxCompositeCycleLen_le_iff.2 fun S _ _ ↦ card_le_univ S)
    (by simpa [card_univ] using card_le_maxCompositeCycleLen hσ)

end OddPathAdjacentCycles

end Papers.arxiv_2508_21509
