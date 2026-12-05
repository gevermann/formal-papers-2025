module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Weller, Norbert Zeh, "When Many
   Trees Go to War: On Sets of Phylogenetic Trees With Almost No Common Structure",
   arXiv:2508.21749, https://arxiv.org/abs/2508.21749, DOI:
   https://doi.org/10.46298/dmtcs.16446. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21749.UnrootedDefs
public import Papers.arxiv_2508_21749.UnrootedTreeEquiv
import PaperLib.Combinatorics.SimpleGraph.RootedTree
import PaperLib.Combinatorics.SimpleGraph.BurningBound

/-!
# Bounding Displayed Trees per Unrooted Network (`prop:u-num-trees-per-net`)

Formalizes Proposition `prop:u-num-trees-per-net` (`main.tex:1091-1112`, `arXiv:2508.21749`):
every unrooted binary phylogenetic network `N : UnrootedNetwork n r` displays at most
`Nat.choose (n + 3 * r - 3) r ≤ 2 ^ (n + 3 * r - 3)` unrooted binary trees on `n` leaves, by
injecting displayed trees into spanning trees of `N` (all containing the `n` leaf-incident edges).
-/

public section

open Finset Function SimpleGraph

namespace Papers.arxiv_2508_21749

/-! ### 1. Spanning-Tree Counting with Fixed Leaf-Incident Edges (`3 ≤ n`) -/

section SpanningTreeCount

private lemma mem_of_two_degree_one_conn {V : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) {r ℓ : V} (_ : G.Adj r ℓ)
    (hr : ∀ w, G.Adj r w → w = ℓ) (hℓ : ∀ w, G.Adj ℓ w → w = r) (x : V) : x = r ∨ x = ℓ := by
  by_cases hxr : x = r; · exact .inl hxr
  · obtain ⟨p, hp⟩ := (hconn r x).exists_isPath
    obtain ⟨w, hrw, q, hp_eq⟩ := Walk.exists_eq_cons_of_ne (Ne.symm hxr) p
    obtain rfl : w = ℓ := hr w hrw; cases q with
    | nil => exact .inr rfl
    | @cons _ z _ hℓz _ =>
      obtain rfl : z = r := hℓ z hℓz
      rw [hp_eq, Walk.cons_isPath_iff] at hp; exact absurd (by simp [Walk.support_cons]) hp.2

private lemma card_spanningTrees_le {n r : ℕ} (hn : 3 ≤ n) (N : UnrootedNetwork n r) : by
    classical
    exact Fintype.card {T : SimpleGraph (Fin (2 * n + 2 * r - 2)) //
      T ≤ N.rep.1.adj ∧ T.IsTree} ≤ (n + 3 * r - 3).choose r := by
  classical
  let G := N.rep.1
  let V := Fin (2 * n + 2 * r - 2)
  let leafEdges : Finset (Sym2 V) :=
    Finset.univ.filter fun e ↦ e ∈ G.adj.edgeSet ∧ ∃ v : V, G.leafLab v ≠ 0 ∧ v ∈ e
  have hleafEdges_sub : leafEdges ⊆ G.adj.edgeFinset := fun e he ↦ by
    rw [Finset.mem_filter] at he; rw [SimpleGraph.mem_edgeFinset]; exact he.2.1
  have hcard_V : 3 ≤ Fintype.card V := by simp [V]; omega
  have hno_adj_leaves : ∀ {u v : V}, G.leafLab u ≠ 0 → G.leafLab v ≠ 0 → ¬ G.adj.Adj u v := by
    intro u v hu hv huv
    have hu1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
      ((G.leafLab_ne_zero_iff_degree_eq_one u).mp hu)
    have hv1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
      ((G.leafLab_ne_zero_iff_degree_eq_one v).mp hv)
    have hsub := mem_of_two_degree_one_conn G.connected huv
      (fun w hw ↦ hu1.unique hw huv) (fun w hw ↦ hv1.unique hw huv.symm)
    have hle2 : Fintype.card V ≤ 2 := (Finset.card_le_card (s := Finset.univ)
      (t := ({u, v} : Finset V)) fun x _ ↦ by rcases hsub x with rfl | rfl <;> simp).trans
      Finset.card_le_two
    omega
  have hleafEdges_card : leafEdges.card = n := by
    rw [← G.card_leaves_eq]
    have huniq_n : ∀ v : V, G.leafLab v ≠ 0 → ∃! w : V, G.adj.Adj v w := fun v hv ↦
      SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
        ((G.leafLab_ne_zero_iff_degree_eq_one v).mp hv)
    refine (Finset.card_bij (fun v hv ↦ s(v, (huniq_n v (Finset.mem_filter.mp hv).2).choose))
      (fun v hv ↦ ?_) (fun v₁ hv₁ v₂ hv₂ heq ↦ ?_) (fun e he ↦ ?_)).symm
    · have hv_lab : G.leafLab v ≠ 0 := (Finset.mem_filter.mp hv).2
      have hadj := (huniq_n v hv_lab).choose_spec.1
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, v, hv_lab, Sym2.mem_mk_left _ _⟩
    · have hv1 : G.leafLab v₁ ≠ 0 := (Finset.mem_filter.mp hv₁).2
      have hv2 : G.leafLab v₂ ≠ 0 := (Finset.mem_filter.mp hv₂).2
      have hadj2 := (huniq_n v₂ hv2).choose_spec.1
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨rfl, _⟩ | ⟨h1, h2⟩
      · rfl
      · exfalso; exact hno_adj_leaves hv2 hv1 (h1 ▸ hadj2)
    · obtain ⟨_, he_edge, v, hv_lab, hve⟩ := Finset.mem_filter.mp he
      refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv_lab⟩, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        have hadj_ab : G.adj.Adj a b := he_edge
        have hspec := (huniq_n v hv_lab).choose_spec
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · rw [hspec.2 b hadj_ab]
        · rw [hspec.2 a hadj_ab.symm, Sym2.eq_swap]
  have hleaf_in_tree : ∀ T : {T : SimpleGraph V // T ≤ G.adj ∧ T.IsTree},
      leafEdges ⊆ T.1.edgeFinset := fun T e he ↦ by
    obtain ⟨_, he_edge, v, hv_lab, hve⟩ := Finset.mem_filter.mp he
    have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨x, hx⟩ := exists_ne v
    obtain ⟨p⟩ := T.2.2.connected v x
    obtain ⟨w, hvw, _, _⟩ := Walk.exists_eq_cons_of_ne hx.symm p
    have hadj_vw : G.adj.Adj v w := T.2.1 hvw
    have hv1 := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp
      ((G.leafLab_ne_zero_iff_degree_eq_one v).mp hv_lab)
    have he_eq : e = s(v, w) := by
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · rw [hv1.unique hadj_vw he_edge]
        · rw [hv1.unique hadj_vw (he_edge : G.adj.Adj a v).symm, Sym2.eq_swap]
    rw [he_eq, SimpleGraph.mem_edgeFinset]; exact hvw
  let S := {T : SimpleGraph V // T ≤ G.adj ∧ T.IsTree}
  let f : S → Finset.powersetCard r (G.adj.edgeFinset \ leafEdges) := fun T ↦
    ⟨G.adj.edgeFinset \ T.1.edgeFinset, Finset.mem_powersetCard.mpr ⟨fun e he ↦ by
      rw [Finset.mem_sdiff] at he ⊢; exact ⟨he.1, fun hle ↦ he.2 (hleaf_in_tree T hle)⟩, by
      have hsub : T.1.edgeFinset ⊆ G.adj.edgeFinset := fun e he ↦ by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono T.2.1 he
      have hT_card : #T.1.edgeFinset + 1 = Fintype.card V := T.2.2.card_edgeFinset
      have hG_edges := G.card_edges_eq; have hG_ret : G.reticCount = r := N.rep.2
      have hV_fin : Fintype.card V = 2 * n + 2 * r - 2 := Fintype.card_fin _
      have hle_edges : #T.1.edgeFinset ≤ #G.adj.edgeFinset := Finset.card_le_card hsub
      rw [hG_ret] at hG_edges
      rw [Finset.card_sdiff_of_subset hsub]; omega⟩⟩
  have hf_inj : Function.Injective f := fun T₁ T₂ heq ↦ by
    have hset : G.adj.edgeFinset \ T₁.1.edgeFinset = G.adj.edgeFinset \ T₂.1.edgeFinset :=
      congrArg Subtype.val heq
    have hsub₁ : T₁.1.edgeFinset ⊆ G.adj.edgeFinset := fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono T₁.2.1 he
    have hsub₂ : T₂.1.edgeFinset ⊆ G.adj.edgeFinset := fun e he ↦ by
      rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono T₂.2.1 he
    have hedge : T₁.1.edgeFinset = T₂.1.edgeFinset := by
      ext e; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hg := hsub₁ h
        by_contra hn2
        have hm := Finset.mem_sdiff.mpr ⟨hg, hn2⟩
        rw [← hset, Finset.mem_sdiff] at hm; exact hm.2 h
      · have hg := hsub₂ h
        by_contra hn1
        have hm := Finset.mem_sdiff.mpr ⟨hg, hn1⟩
        rw [hset, Finset.mem_sdiff] at hm; exact hm.2 h
    refine Subtype.ext (SimpleGraph.ext (funext fun u ↦ funext fun v ↦ propext ?_))
    simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using
      Finset.ext_iff.mp hedge s(u, v)
  calc Fintype.card S ≤ Fintype.card (Finset.powersetCard r (G.adj.edgeFinset \ leafEdges)) :=
        Fintype.card_le_of_injective f hf_inj
    _ = (G.adj.edgeFinset \ leafEdges).card.choose r := by
        rw [Fintype.card_coe, Finset.card_powersetCard]
    _ = (n + 3 * r - 3).choose r := by
        rw [Finset.card_sdiff_of_subset hleafEdges_sub, hleafEdges_card, G.card_edges_eq, N.rep.2]
        congr 1; omega

end SpanningTreeCount

/-! ### 2. Displayed Trees Determine Unique Spanning Subgraphs (`prop:u-num-trees-per-net`) -/

section DisplayedSpanning

private def walkOfChain {α : Type*} {G : SimpleGraph α} :
    ∀ (u : α) (l : List α) (v : α), (u :: l ++ [v]).IsChain G.Adj → G.Walk u v
  | u, [], v, h => Walk.cons (List.isChain_cons_cons.mp h).1 .nil
  | u, z :: r, v, h =>
    have h' := List.isChain_cons_cons.mp (by simpa only [List.cons_append] using h)
    Walk.cons h'.1 (walkOfChain z r v (by simpa only [List.cons_append] using h'.2))

private lemma support_walkOfChain {α : Type*} {G : SimpleGraph α} (u : α) (l : List α) (v : α)
    (h : (u :: l ++ [v]).IsChain G.Adj) : (walkOfChain u l v h).support = u :: l ++ [v] := by
  induction l generalizing u with
  | nil => simp [walkOfChain]
  | cons _ _ ih => simp only [walkOfChain, Walk.support_cons, ih, List.cons_append]

private lemma length_walkOfChain {α : Type*} {G : SimpleGraph α} (u : α) (l : List α) (v : α)
    (h : (u :: l ++ [v]).IsChain G.Adj) : (walkOfChain u l v h).length = l.length + 1 := by
  induction l generalizing u with
  | nil => simp [walkOfChain]
  | cons _ _ ih => simp only [walkOfChain, Walk.length_cons, ih, List.length_cons]

private lemma edges_walkOfChain_symm {α : Type*} {G : SimpleGraph α} {u v : α}
    {l₁ l₂ : List α} (h₁ : (u :: l₁ ++ [v]).IsChain G.Adj) (h₂ : (v :: l₂ ++ [u]).IsChain G.Adj)
    (hl : l₂ = l₁.reverse) :
    (walkOfChain v l₂ u h₂).edges = (walkOfChain u l₁ v h₁).edges.reverse := by
  subst hl; rw [← Walk.edges_reverse]
  exact congrArg Walk.edges (Walk.ext_support (by simp [support_walkOfChain, List.reverse_cons]))

private def liftWalk {α : Type*} {G H : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (hp : ∀ ⦃x y⦄, G.Adj x y → s(x, y) ∈ p.edges → H.Adj x y) : H.Walk u v :=
  match p with
  | .nil => .nil
  | .cons h q => .cons (hp h (.head _)) (liftWalk q fun _ _ hxy he ↦ hp hxy (.tail _ he))

private lemma support_liftWalk {α : Type*} {G H : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (hp : ∀ ⦃x y⦄, G.Adj x y → s(x, y) ∈ p.edges → H.Adj x y) :
    (liftWalk p hp).support = p.support := by
  induction p with | nil => rfl | cons _ _ ih => simp only [liftWalk, Walk.support_cons, ih]

private lemma isPath_tail {α : Type*} {G : SimpleGraph α} {u v : α} {p : G.Walk u v}
    (hp : p.IsPath) : p.tail.IsPath := by
  cases p with | nil => exact .nil | cons _ _ => simpa [Walk.tail_cons] using hp.of_cons

private lemma ne_start_of_mem_support_tail {α : Type*} {G : SimpleGraph α} {u v : α}
    {p : G.Walk u v} (hp : p.IsPath) {z : α} (hz : z ∈ p.support.tail) : z ≠ u := by
  cases p with
  | nil => simp at hz | cons _ _ => exact fun h ↦ (List.nodup_cons.mp hp.support_nodup).1 (h ▸ hz)

private lemma lift_path_of_displays {n : ℕ} {W U : Type*} [Fintype U]
    (G : SimpleGraph W) (T : RawUnrootedNetwork n U) (ι : U → W)
    (mid : ∀ ⦃u v : U⦄, T.adj.Adj u v → List W) (hinj : Function.Injective ι)
    (hch : ∀ ⦃u v : U⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).IsChain G.Adj)
    (hnd : ∀ ⦃u v : U⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).Nodup)
    (hsymm : ∀ ⦃u v : U⦄ (h : T.adj.Adj u v), mid h.symm = (mid h).reverse)
    (hmid : ∀ ⦃u v : U⦄ (h : T.adj.Adj u v) (z : W), z ∈ mid h → z ∉ Set.range ι)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : U⦄ (h₁ : T.adj.Adj u₁ v₁) (h₂ : T.adj.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → (mid h₁).Disjoint (mid h₂))
    {lx ly : U} (q : T.adj.Walk lx ly) (hq : q.IsPath) :
    ∃ p : G.Walk (ι lx) (ι ly), p.IsPath ∧
      (∀ w ∈ q.support, ι w ∈ p.support) ∧
      (∀ z ∈ p.support, (∃ w ∈ q.support, z = ι w) ∨
        ∃ (a b : U) (hab : T.adj.Adj a b), s(a, b) ∈ q.edges ∧ z ∈ mid hab) ∧
      (∀ a b (hab : T.adj.Adj a b), s(a, b) ∈ q.edges → ∀ z ∈ mid hab, z ∈ p.support) := by
  induction q with
  | nil => exact ⟨.nil, .nil, fun _ hw ↦ by
        simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hw
        subst hw; simp,
      fun z hz ↦ .inl ⟨_, Walk.start_mem_support _, by simpa using hz⟩,
      fun _ _ _ he _ _ ↦ by simp at he⟩
  | @cons a b c hab q' ih =>
    obtain ⟨p', hp', hq_mem', hsupp', hmid_supp'⟩ := ih hq.of_cons
    let p₀ := walkOfChain (ι a) (mid hab) (ι b) (hch hab)
    have hp₀ : p₀.IsPath := by rw [Walk.isPath_def, support_walkOfChain]; exact hnd hab
    have hdisj_walk : p₀.support.Disjoint p'.support.tail := by
      rw [List.disjoint_left, support_walkOfChain]; intro z hz1 hz2
      have hz_ne_b := ne_start_of_mem_support_tail hp' hz2
      have hab_not : s(a, b) ∉ q'.edges := (List.nodup_cons.mp hq.isTrail.edges_nodup).1
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz1
      rcases hsupp' z (List.mem_of_mem_tail hz2) with ⟨w, hw, rfl⟩ | ⟨a', b', hab', he', hm'⟩
      · rcases hz1 with (h1 | hzm) | h2; exacts [(List.nodup_cons.mp hq.support_nodup).1
          (hinj h1 ▸ hw), hmid hab (ι w) hzm ⟨w, rfl⟩, hz_ne_b h2]
      · rcases hz1 with (rfl | hzm) | rfl; exacts [hmid hab' (ι a) hm' ⟨a, rfl⟩,
          List.disjoint_left.mp (hdisj hab hab' (fun h ↦ hab_not (h ▸ he'))) hzm hm', hz_ne_b rfl]
    refine ⟨p₀.append p', (Walk.isPath_append p₀ p').mpr ⟨hp₀, isPath_tail hp', hdisj_walk⟩,
      ?_, ?_, ?_⟩
    · intro w hw; rw [Walk.mem_support_append_iff]
      rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact .inl (by rw [support_walkOfChain]; simp)
      · exact .inr (hq_mem' w hw')
    · intro z hz; rcases (Walk.mem_support_append_iff p₀ p').mp hz with hz₀ | hz'
      · rw [support_walkOfChain] at hz₀
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz₀
        rcases hz₀ with (rfl | hzm) | rfl; exacts [.inl ⟨a, Walk.start_mem_support _, rfl⟩,
          .inr ⟨a, b, hab, .head _, hzm⟩, .inl ⟨b, by simp, rfl⟩]
      · rcases hsupp' z hz' with ⟨w, hw, rfl⟩ | ⟨a', b', hab', he', hm'⟩
        exacts [.inl ⟨w, .tail a hw, rfl⟩, .inr ⟨a', b', hab', .tail _ he', hm'⟩]
    · intro a' b' hab' he' z hz; rw [Walk.mem_support_append_iff]
      rw [Walk.edges_cons, List.mem_cons] at he'
      rcases he' with hs | hs
      · refine .inl ?_; rw [support_walkOfChain, List.mem_append, List.mem_cons]
        rw [Sym2.eq_iff] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact .inl (.inr hz)
        · rw [hsymm hab] at hz; exact .inl (.inr (List.mem_reverse.mp hz))
      · exact .inr (hmid_supp' a' b' hab' hs z hz)

private lemma three_le_degree_of_displays {n : ℕ} {W U : Type*} [Fintype W] [Fintype U]
    (G : SimpleGraph W) [DecidableRel G.Adj] (T : RawUnrootedNetwork n U)
    (ι : U → W) (mid : ∀ ⦃u v : U⦄, T.adj.Adj u v → List W) (hinj : Function.Injective ι)
    (hch : ∀ ⦃u v : U⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).IsChain G.Adj)
    (hmid : ∀ ⦃u v : U⦄ (h : T.adj.Adj u v) (z : W), z ∈ mid h → z ∉ Set.range ι)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : U⦄ (h₁ : T.adj.Adj u₁ v₁) (h₂ : T.adj.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → (mid h₁).Disjoint (mid h₂))
    {w : U} (hw : T.leafLab w = 0) : 3 ≤ G.degree (ι w) := by
  classical
  have hdegT : (T.adj.neighborFinset w).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact T.degree_eq_three_of_leafLab_eq_zero hw
  rw [← hdegT, ← SimpleGraph.card_neighborFinset_eq_degree]
  let f : U → W := fun y ↦
    if hy : T.adj.Adj w y then match mid hy with | [] => ι y | z :: _ => z else ι w
  refine Finset.card_le_card_of_injOn f (fun y hy ↦ ?_) (fun y₁ hy₁ y₂ hy₂ heq ↦ ?_)
  · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy ⊢; have hc := hch hy
    dsimp only [f]; rw [dite_eq_left hy]; cases hm : mid hy with
    | nil => simp only [hm, List.singleton_append, List.isChain_cons_cons] at hc; exact hc.1
    | cons _ _ => simp only [hm, List.cons_append, List.isChain_cons_cons] at hc; exact hc.1
  · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hy₁ hy₂
    dsimp only [f] at heq; rw [dite_eq_left hy₁, dite_eq_left hy₂] at heq
    cases hm₁ : mid hy₁ with
    | nil => cases hm₂ : mid hy₂ with
      | nil => rw [hm₁, hm₂] at heq; exact hinj heq
      | cons z₂ _ => rw [hm₁, hm₂] at heq; exact (hmid hy₂ z₂ (by simp [hm₂]) ⟨y₁, heq⟩).elim
    | cons z₁ _ => cases hm₂ : mid hy₂ with
      | nil => rw [hm₁, hm₂] at heq; exact (hmid hy₁ z₁ (by simp [hm₁]) ⟨y₂, heq.symm⟩).elim
      | cons z₂ _ =>
        rw [hm₁, hm₂] at heq; obtain rfl : z₁ = z₂ := heq; by_contra hne
        have hne_e : s(w, y₁) ≠ s(w, y₂) := fun h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩; exacts [hne h', hy₂.ne h']
        exact List.disjoint_left.mp (hdisj hy₁ hy₂ hne_e)
          (hm₁.symm ▸ List.Mem.head _) (hm₂.symm ▸ List.Mem.head _)

private def adjInChain {V : Type*} (e : Sym2 V) : List V → Prop
  | x :: y :: rest => s(x, y) = e ∨ adjInChain e (y :: rest)
  | _ => False

private lemma adjInChain_iff_mem_edges {V : Type*} {G : SimpleGraph V}
    {x y : V} (p : G.Walk x y) (e : Sym2 V) : adjInChain e p.support ↔ e ∈ p.edges := by
  induction p with
  | nil => simp [adjInChain]
  | @cons u v w h q ih =>
    cases q with
    | nil => simp [adjInChain, eq_comm]
    | cons h₂ q₂ =>
      rw [Walk.support_cons, Walk.support_cons, adjInChain, ← Walk.support_cons h₂ q₂, ih]
      conv_rhs => rw [Walk.edges_cons, List.mem_cons]
      rw [or_congr_left eq_comm]

private lemma mem_of_adjInChain {V : Type*} {x y : V} : ∀ {L : List V},
    adjInChain s(x, y) L → x ∈ L ∧ y ∈ L
  | [], h => False.elim h | [_], h => False.elim h
  | _ :: _ :: _, h => h.elim (fun he ↦ by
      rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp)
    (fun ht ↦ let ⟨hx, hy⟩ := mem_of_adjInChain ht; ⟨.tail _ hx, .tail _ hy⟩)

private lemma card_adjInChain_le_two {V : Type*} [Fintype V] [DecidableEq V] :
    ∀ {L : List V}, L.Nodup → ∀ z : V, by
      classical exact #{y : V | y ∈ L ∧ adjInChain s(z, y) L} ≤ 2 := by
  classical
  intro L; induction L with
  | nil => simp [adjInChain]
  | cons a t ih =>
    intro hnd z; rw [List.nodup_cons] at hnd
    cases t with
    | nil => simp [adjInChain]
    | cons b t' =>
      by_cases hza : z = a
      · subst hza
        have hsub : Finset.univ.filter (fun y ↦ y ∈ z :: b :: t' ∧
            adjInChain s(z, y) (z :: b :: t')) ⊆ {b} := fun y hy ↦ by
          rw [Finset.mem_singleton]; obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp hy).2
          rcases hadj with he | ht
          · rw [Sym2.eq_iff] at he
            rcases he with ⟨_, rfl⟩ | ⟨_, h2⟩
            · rfl
            · exact (hnd.1 (h2 ▸ .head _)).elim
          · exact absurd (mem_of_adjInChain ht).1 hnd.1
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le |>.trans (by omega)
      · by_cases hzb : z = b
        · subst hzb
          have hsub : (Finset.univ.filter (fun y ↦ y ∈ a :: z :: t' ∧
              adjInChain s(z, y) (a :: z :: t'))) ⊆ insert a (Finset.univ.filter fun y ↦
                y ∈ z :: t' ∧ adjInChain s(z, y) (z :: t')) := fun y hy ↦ by
            obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp hy).2
            rw [Finset.mem_insert, Finset.mem_filter]
            rcases hadj with he | ht
            · rw [Sym2.eq_iff] at he
              rcases he with ⟨h1, _⟩ | ⟨rfl, _⟩
              · exact (hza h1.symm).elim
              · exact .inl rfl
            · exact .inr ⟨Finset.mem_univ _, (mem_of_adjInChain ht).2, ht⟩
          have hcard_tail : #{y : V | y ∈ z :: t' ∧ adjInChain s(z, y) (z :: t')} ≤ 1 := by
            have hnd2 := List.nodup_cons.mp hnd.2
            cases t' with
            | nil => simp [adjInChain]
            | cons c t'' =>
              have hsub2 : (Finset.univ.filter fun y ↦ y ∈ z :: c :: t'' ∧
                  adjInChain s(z, y) (z :: c :: t'')) ⊆ {c} := fun y hy ↦ by
                rw [Finset.mem_singleton]; obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp hy).2
                rcases hadj with he | ht
                · rw [Sym2.eq_iff] at he; rcases he with ⟨_, rfl⟩ | ⟨_, h2⟩
                  · rfl
                  · exact (hnd2.1 (h2 ▸ .head _)).elim
                · exact absurd (mem_of_adjInChain ht).1 hnd2.1
              exact (Finset.card_le_card hsub2).trans (Finset.card_singleton _).le
          exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by omega))
        · have hsub : (Finset.univ.filter fun y ↦ y ∈ a :: b :: t' ∧
              adjInChain s(z, y) (a :: b :: t')) ⊆
              Finset.univ.filter (fun y ↦ y ∈ b :: t' ∧ adjInChain s(z, y) (b :: t')) :=
            fun y hy ↦ by
              obtain ⟨_, hadj⟩ := (Finset.mem_filter.mp hy).2
              rw [Finset.mem_filter]
              rcases hadj with he | ht
              · rw [Sym2.eq_iff] at he; rcases he with ⟨h1, _⟩ | ⟨_, h2⟩
                exacts [(hza h1.symm).elim, (hzb h2.symm).elim]
              · exact ⟨Finset.mem_univ _, (mem_of_adjInChain ht).2, ht⟩
          exact (Finset.card_le_card hsub).trans (ih hnd.2 z)

private lemma not_adjInChain_append_singleton {W U : Type*} {ι : U → W} {x y : W}
    (hx : x ∈ Set.range ι) (hy : y ∈ Set.range ι) (v : U) :
    ∀ {l : List W}, (∀ z ∈ l, z ∉ Set.range ι) → ¬ adjInChain s(x, y) (l ++ [ι v])
  | [], _, ha => by simp [adjInChain] at ha
  | [a], hl, ha => by
    simp only [List.singleton_append, adjInChain, or_false] at ha
    rw [Sym2.eq_iff] at ha; rcases ha with ⟨hax, _⟩ | ⟨hay, _⟩
    · exact hl a (.head _) (hax ▸ hx)
    · exact hl a (.head _) (hay ▸ hy)
  | a :: b :: r, hl, ha => by
    simp only [List.cons_append, adjInChain] at ha
    rcases ha with he | ht
    · rw [Sym2.eq_iff] at he; rcases he with ⟨hax, _⟩ | ⟨hay, _⟩
      · exact hl a (.head _) (hax ▸ hx)
      · exact hl a (.head _) (hay ▸ hy)
    · exact not_adjInChain_append_singleton hx hy v (fun w hw ↦ hl w (.tail _ hw)) ht

private lemma walkOfChain_both_range_empty {W U : Type*} {G : SimpleGraph W}
    {ι : U → W} (u v : U) {l : List W} (hc : (ι u :: l ++ [ι v]).IsChain G.Adj)
    (hmid : ∀ z ∈ l, z ∉ Set.range ι) {x y : W}
    (he : s(x, y) ∈ (walkOfChain (ι u) l (ι v) hc).edges)
    (hx : x ∈ Set.range ι) (hy : y ∈ Set.range ι) : l = [] := by
  cases l with
  | nil => rfl
  | cons z t =>
    exfalso
    have hadj := (adjInChain_iff_mem_edges (walkOfChain (ι u) (z :: t) (ι v) hc) s(x, y)).mpr he
    rw [support_walkOfChain] at hadj
    rcases hadj with hs | ht
    · rw [Sym2.eq_iff] at hs; rcases hs with ⟨_, hzy⟩ | ⟨_, hzx⟩
      · exact hmid z (.head _) (hzy ▸ hy)
      · exact hmid z (.head _) (hzx ▸ hx)
    · exact not_adjInChain_append_singleton hx hy v hmid ht

private lemma isChain_of_walk_edges {α : Type*} {G H : SimpleGraph α} :
    ∀ {a b : α} (p : G.Walk a b),
      (∀ x y, s(x, y) ∈ p.edges → H.Adj x y) → p.support.IsChain H.Adj
  | _, _, .nil, _ => List.isChain_singleton _
  | _, _, .cons _ q, hp => by
    cases q with
    | nil => simpa [Walk.support_cons] using hp _ _ (by simp)
    | cons h₂ q₂ =>
      rw [Walk.support_cons, Walk.support_cons, List.isChain_cons_cons, ← Walk.support_cons h₂ q₂]
      exact ⟨hp _ _ (by simp), isChain_of_walk_edges (.cons h₂ q₂) fun x y he ↦ hp x y (.tail _ he)⟩

private def walkToInduce {V : Type*} {H : SimpleGraph V} (S : Set V) :
    ∀ {a b : V} (p : H.Walk a b) (ha : a ∈ S) (hb : b ∈ S),
      (∀ z ∈ p.support, z ∈ S) → (H.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := c) h q, ha, hb, hsupp =>
    have hc : c ∈ S := hsupp c (.tail _ q.start_mem_support)
    let h' : (H.induce S).Adj ⟨_, ha⟩ ⟨c, hc⟩ := h
    Walk.cons h' (walkToInduce S q hc hb fun z hz ↦ hsupp z (.tail _ hz))

private lemma lift_walkOfChain_edges {α : Type*} {G H : SimpleGraph α}
    (u : α) (l : List α) (v : α) (hc : (u :: l ++ [v]).IsChain G.Adj)
    (hp : ∀ x y, s(x, y) ∈ (walkOfChain u l v hc).edges → H.Adj x y) :
    ∃ p : H.Walk u v, p.support = u :: l ++ [v] :=
  ⟨liftWalk (walkOfChain u l v hc) fun _ _ _ he ↦ hp _ _ he,
    (support_liftWalk _ _).trans (support_walkOfChain u l v hc)⟩

private lemma nodup_mid_of_cons_append {α : Type*} {a b : α} {l : List α}
    (h : (a :: l ++ [b]).Nodup) : l.Nodup :=
  (List.nodup_append.mp (List.nodup_cons.mp h).2).1

private lemma adj_of_mem_edges_walk {α : Type*} {G : SimpleGraph α} :
    ∀ {a b : α} (p : G.Walk a b) {x y : α}, s(x, y) ∈ p.edges → G.Adj x y
  | _, _, .nil, _, _, h => by simp at h
  | _, _, .cons hadj q, _, _, h => by
    rw [Walk.edges_cons, List.mem_cons] at h
    rcases h with he | ht
    · rw [Sym2.eq_iff] at he; rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exacts [hadj, hadj.symm]
    · exact adj_of_mem_edges_walk q ht

private lemma exists_edge_endpoints {U : Type*} {G : SimpleGraph U} {e : Sym2 U}
    (he : e ∈ G.edgeSet) : ∃ p : U × U, G.Adj p.1 p.2 ∧ s(p.1, p.2) = e := by
  induction e using Sym2.ind with | _ u v => exact ⟨(u, v), he, rfl⟩

private lemma walkOfChain_edges_mem_congr {α : Type*} {G : SimpleGraph α}
    {u₁ v₁ u₂ v₂ : α} {l₁ l₂ : List α} (hu : u₁ = u₂) (hv : v₁ = v₂) (hl : l₁ = l₂)
    (h₁ : (u₁ :: l₁ ++ [v₁]).IsChain G.Adj) (h₂ : (u₂ :: l₂ ++ [v₂]).IsChain G.Adj) :
    (walkOfChain u₁ l₁ v₁ h₁).edges = (walkOfChain u₂ l₂ v₂ h₂).edges := by
  subst hu hv hl; rfl

private lemma walkOfChain_edges_mem_rev {α : Type*} {G : SimpleGraph α}
    {u₁ v₁ u₂ v₂ : α} {l₁ l₂ : List α} (hu : u₁ = v₂) (hv : v₁ = u₂) (hl : l₁ = l₂.reverse)
    (h₁ : (u₁ :: l₁ ++ [v₁]).IsChain G.Adj) (h₂ : (u₂ :: l₂ ++ [v₂]).IsChain G.Adj)
    {e : Sym2 α} (he : e ∈ (walkOfChain u₁ l₁ v₁ h₁).edges) :
    e ∈ (walkOfChain u₂ l₂ v₂ h₂).edges := by
  subst hu hv hl
  rwa [edges_walkOfChain_symm h₂ h₁ rfl, List.mem_reverse] at he

private lemma walkOfChain_edges_of_nil {α : Type*} {G : SimpleGraph α}
    {u v : α} {l : List α} (hl : l = []) (hc : (u :: l ++ [v]).IsChain G.Adj) :
    (walkOfChain u l v hc).edges = [s(u, v)] := by
  subst hl; rfl

private lemma mem_mid_of_sym2_eq {V U : Type*} {T : SimpleGraph U}
    (mid : ∀ ⦃u v : U⦄, T.Adj u v → List V)
    (hsymm : ∀ ⦃u v : U⦄ (h : T.Adj u v), mid h.symm = (mid h).reverse)
    {a b c d : U} (hab : T.Adj a b) (hcd : T.Adj c d) (hseq : s(c, d) = s(a, b))
    {z : V} (hz : z ∈ mid hab) : z ∈ mid hcd := by
  rw [Sym2.eq_iff] at hseq
  rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hz
  · simpa [hsymm hcd] using hz

private lemma mem_edges_walkOfChain_sym2 {V U : Type*} {G : SimpleGraph V} {T : SimpleGraph U}
    (ι : U → V) (mid : ∀ ⦃u v : U⦄, T.Adj u v → List V)
    (hch : ∀ ⦃u v : U⦄ (h : T.Adj u v), (ι u :: mid h ++ [ι v]).IsChain G.Adj)
    (hsymm : ∀ ⦃u v : U⦄ (h : T.Adj u v), mid h.symm = (mid h).reverse)
    {a b c d : U} (hab : T.Adj a b) (hcd : T.Adj c d) (hseq : s(c, d) = s(a, b))
    {e : Sym2 V} (he : e ∈ (walkOfChain (ι a) (mid hab) (ι b) (hch hab)).edges) :
    e ∈ (walkOfChain (ι c) (mid hcd) (ι d) (hch hcd)).edges := by
  rw [Sym2.eq_iff] at hseq
  rcases hseq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact he
  · exact walkOfChain_edges_mem_rev rfl rfl (hsymm hcd) (hch hab) (hch hcd) he

private lemma exists_spanningTree_of_subdiv {V U : Type*} [Finite V] [Finite U]
    (G : SimpleGraph V) (hG_conn : G.Connected)
    (T : SimpleGraph U) (hT : T.IsTree) (hU_ne : Nonempty U)
    (ι : U → V) (mid : ∀ ⦃u v : U⦄, T.Adj u v → List V) (hinj : Function.Injective ι)
    (hch : ∀ ⦃u v : U⦄ (h : T.Adj u v), (ι u :: mid h ++ [ι v]).IsChain G.Adj)
    (hnd : ∀ ⦃u v : U⦄ (h : T.Adj u v), (ι u :: mid h ++ [ι v]).Nodup)
    (hsymm : ∀ ⦃u v : U⦄ (h : T.Adj u v), mid h.symm = (mid h).reverse)
    (hmid_rng : ∀ ⦃u v : U⦄ (h : T.Adj u v) (z : V), z ∈ mid h → z ∉ Set.range ι)
    (hdisj : ∀ ⦃u₁ v₁ u₂ v₂ : U⦄ (h₁ : T.Adj u₁ v₁) (h₂ : T.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → (mid h₁).Disjoint (mid h₂)) :
    ∃ (H T_s : SimpleGraph V) (V_H : Finset V),
      H ≤ G ∧ H ≤ T_s ∧ T_s ≤ G ∧ T_s.IsTree ∧
      (∀ {x y : V}, x ∈ V_H → y ∈ V_H → (T_s.Adj x y ↔ H.Adj x y)) ∧
      (∀ {x y : V}, H.Adj x y → x ∈ V_H ∧ y ∈ V_H) ∧
      (∀ w : U, ι w ∈ V_H) ∧
      (∀ ⦃a b : U⦄ (hab : T.Adj a b) {z : V}, z ∈ mid hab → z ∈ V_H) ∧
      (∀ v ∈ V_H, v ∉ Set.range ι →
        ∃ (a b : U) (hab : T.Adj a b), v ∈ mid hab ∧
          ∀ w : V, H.Adj v w → adjInChain s(v, w) (ι a :: mid hab ++ [ι b])) ∧
      (∀ ⦃a b : U⦄ (hab : T.Adj a b), (ι a :: mid hab ++ [ι b]).IsChain H.Adj) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let : Fintype U := Fintype.ofFinite U
  let ep : T.edgeSet → U × U := fun e ↦ (exists_edge_endpoints e.2).choose
  have ep_adj : ∀ e : T.edgeSet, T.Adj (ep e).1 (ep e).2 :=
    fun e ↦ (exists_edge_endpoints e.2).choose_spec.1
  have ep_eq : ∀ e : T.edgeSet, s((ep e).1, (ep e).2) = e.1 :=
    fun e ↦ (exists_edge_endpoints e.2).choose_spec.2
  let edgeWalk (e : T.edgeSet) :=
    walkOfChain (ι (ep e).1) (mid (ep_adj e)) (ι (ep e).2) (hch (ep_adj e))
  let H : SimpleGraph V :=
    { Adj := fun x y ↦ ∃ e : T.edgeSet, s(x, y) ∈ (edgeWalk e).edges
      symm := ⟨fun _ _ ⟨e, he⟩ ↦ ⟨e, by rwa [Sym2.eq_swap]⟩⟩
      loopless := ⟨fun _ ⟨e, he⟩ ↦ G.ne_of_adj (adj_of_mem_edges_walk (edgeWalk e) he) rfl⟩ }
  have hHG : H ≤ G := fun _ _ ⟨e, he⟩ ↦ adj_of_mem_edges_walk (edgeWalk e) he
  have hedge_H : ∀ ⦃a b : U⦄ (hab : T.Adj a b) {x y : V},
      s(x, y) ∈ (walkOfChain (ι a) (mid hab) (ι b) (hch hab)).edges → H.Adj x y :=
    fun {a b} hab {x y} he ↦ let e : T.edgeSet := ⟨s(a, b), hab⟩; ⟨e, mem_edges_walkOfChain_sym2
      ι mid hch hsymm hab (ep_adj e) (ep_eq e) he⟩
  have hch_H : ∀ ⦃a b : U⦄ (hab : T.Adj a b), (ι a :: mid hab ++ [ι b]).IsChain H.Adj :=
    fun a b hab ↦ by
      rw [← support_walkOfChain (ι a) (mid hab) (ι b) (hch hab)]
      exact isChain_of_walk_edges (walkOfChain _ _ _ (hch hab)) fun _ _ he ↦ hedge_H hab he
  let V_leaf : Finset V := Finset.univ.image ι
  let V_mid : T.edgeSet → Finset V := fun e ↦ (mid (ep_adj e)).toFinset
  let V_H : Finset V := V_leaf ∪ Finset.univ.biUnion V_mid
  have hmem_leaf : ∀ w : U, ι w ∈ V_H := fun w ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  have mem_VH_mid : ∀ ⦃a b : U⦄ (hab : T.Adj a b) {z : V}, z ∈ mid hab → z ∈ V_H :=
    fun a b hab z hz ↦ let e : T.edgeSet := ⟨s(a, b), hab⟩
      Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ _,
        List.mem_toFinset.mpr (mem_mid_of_sym2_eq mid hsymm hab (ep_adj e) (ep_eq e) hz)⟩)
  have edgeWalk_supp : ∀ e : T.edgeSet, ∀ z ∈ (edgeWalk e).support, z ∈ V_H := by
    intro e z hz; rw [support_walkOfChain] at hz
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with (rfl | hzm) | rfl
    · exact hmem_leaf _
    · exact mem_VH_mid (ep_adj e) hzm
    · exact hmem_leaf _
  have H_adj_VH : ∀ {x y : V}, H.Adj x y → x ∈ V_H ∧ y ∈ V_H := by
    rintro x y ⟨e, he⟩
    obtain ⟨hx, hy⟩ := mem_of_adjInChain ((adjInChain_iff_mem_edges (edgeWalk e) s(x, y)).mpr he)
    exact ⟨edgeWalk_supp e x hx, edgeWalk_supp e y hy⟩
  have hdisj_leaf : Disjoint V_leaf (Finset.univ.biUnion V_mid) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz1
    obtain ⟨e, _, hzm⟩ := Finset.mem_biUnion.mp hz2
    exact hmid_rng (ep_adj e) (ι u) (List.mem_toFinset.mp hzm) ⟨u, rfl⟩
  have hdisj_mid : ∀ e₁ ∈ (Finset.univ : Finset T.edgeSet),
      ∀ e₂ ∈ (Finset.univ : Finset T.edgeSet), e₁ ≠ e₂ → Disjoint (V_mid e₁) (V_mid e₂) := by
    intro e₁ _ e₂ _ hne; rw [Finset.disjoint_left]; intro z hz1 hz2
    have hne_s : s((ep e₁).1, (ep e₁).2) ≠ s((ep e₂).1, (ep e₂).2) := by
      rw [ep_eq e₁, ep_eq e₂]; exact Subtype.coe_ne_coe.mpr hne
    exact List.disjoint_left.mp (hdisj (ep_adj e₁) (ep_adj e₂) hne_s)
      (List.mem_toFinset.mp hz1) (List.mem_toFinset.mp hz2)
  have hVH_card : V_H.card = Fintype.card U + ∑ e : T.edgeSet, (mid (ep_adj e)).length := by
    rw [Finset.card_union_of_disjoint hdisj_leaf, Finset.card_image_of_injective _ hinj,
      Finset.card_univ, Finset.card_biUnion hdisj_mid]
    congr 1; refine Finset.sum_congr rfl fun e _ ↦ ?_
    exact List.toFinset_card_of_nodup (nodup_mid_of_cons_append (hnd (ep_adj e)))
  have hedge_H_eq : H.edgeFinset = Finset.univ.biUnion fun e ↦ (edgeWalk e).edges.toFinset := by
    ext e; induction e using Sym2.ind with | _ x y => simp [H, SimpleGraph.mem_edgeFinset]
  have hdisj_edges : ∀ e₁ ∈ (Finset.univ : Finset T.edgeSet),
      ∀ e₂ ∈ (Finset.univ : Finset T.edgeSet), e₁ ≠ e₂ →
      Disjoint (edgeWalk e₁).edges.toFinset (edgeWalk e₂).edges.toFinset := by
    intro e₁ _ e₂ _ hne; rw [Finset.disjoint_left]; intro s hs1 hs2
    induction s using Sym2.ind with
    | _ x y =>
      rw [List.mem_toFinset] at hs1 hs2
      have hne_s : s((ep e₁).1, (ep e₁).2) ≠ s((ep e₂).1, (ep e₂).2) := by
        rw [ep_eq e₁, ep_eq e₂]; exact Subtype.coe_ne_coe.mpr hne
      have hx_rng : x ∈ Set.range ι := by
        by_contra hxn
        have h1 := (mem_of_adjInChain ((adjInChain_iff_mem_edges _ _).mpr hs1)).1
        have h2 := (mem_of_adjInChain ((adjInChain_iff_mem_edges _ _).mpr hs2)).1
        rw [support_walkOfChain] at h1 h2
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with (rfl | hm1) | rfl
        · exact hxn ⟨_, rfl⟩
        · rcases h2 with (rfl | hm2) | rfl
          · exact hxn ⟨_, rfl⟩
          · exact List.disjoint_left.mp (hdisj (ep_adj e₁) (ep_adj e₂) hne_s) hm1 hm2
          · exact hxn ⟨_, rfl⟩
        · exact hxn ⟨_, rfl⟩
      have hy_rng : y ∈ Set.range ι := by
        by_contra hyn
        have h1 := (mem_of_adjInChain ((adjInChain_iff_mem_edges _ _).mpr hs1)).2
        have h2 := (mem_of_adjInChain ((adjInChain_iff_mem_edges _ _).mpr hs2)).2
        rw [support_walkOfChain] at h1 h2
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at h1 h2
        rcases h1 with (rfl | hm1) | rfl
        · exact hyn ⟨_, rfl⟩
        · rcases h2 with (rfl | hm2) | rfl
          · exact hyn ⟨_, rfl⟩
          · exact List.disjoint_left.mp (hdisj (ep_adj e₁) (ep_adj e₂) hne_s) hm1 hm2
          · exact hyn ⟨_, rfl⟩
        · exact hyn ⟨_, rfl⟩
      have hl1 := walkOfChain_both_range_empty _ _ (hch (ep_adj e₁)) (hmid_rng (ep_adj e₁))
        hs1 hx_rng hy_rng
      have hl2 := walkOfChain_both_range_empty _ _ (hch (ep_adj e₂)) (hmid_rng (ep_adj e₂))
        hs2 hx_rng hy_rng
      have hw1 := walkOfChain_edges_of_nil hl1 (hch (ep_adj e₁))
      have hw2 := walkOfChain_edges_of_nil hl2 (hch (ep_adj e₂))
      change (edgeWalk e₁).edges = _ at hw1; change (edgeWalk e₂).edges = _ at hw2
      rw [hw1, List.mem_singleton] at hs1; rw [hw2, List.mem_singleton] at hs2
      have hsym : Sym2.map ι s((ep e₁).1, (ep e₁).2) = Sym2.map ι s((ep e₂).1, (ep e₂).2) := by
        simpa [Sym2.map_mk] using hs1.symm.trans hs2
      exact hne_s (Sym2.map.injective hinj hsym)
  have hH_edges_card : #H.edgeFinset =
      (∑ e : T.edgeSet, (mid (ep_adj e)).length) + Fintype.card T.edgeSet := by
    rw [hedge_H_eq, Finset.card_biUnion hdisj_edges]
    have hsum : ∑ e : T.edgeSet, (edgeWalk e).edges.toFinset.card =
        ∑ e : T.edgeSet, ((mid (ep_adj e)).length + 1) := by
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hp : (edgeWalk e).IsPath := by
        rw [Walk.isPath_def, support_walkOfChain]; exact hnd (ep_adj e)
      rw [List.toFinset_card_of_nodup hp.isTrail.edges_nodup, Walk.length_edges,
        length_walkOfChain]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  have hTU_card : Fintype.card T.edgeSet + 1 = Fintype.card U := by
    simpa only [SimpleGraph.edgeFinset_card, Fintype.card_coe] using hT.card_edgeFinset
  let H_ind : SimpleGraph (V_H : Set V) := H.induce (V_H : Set V)
  have hHind_card : #H_ind.edgeFinset + 1 = Fintype.card (V_H : Set V) := by
    have hbij : #H_ind.edgeFinset = #H.edgeFinset := by
      refine Finset.card_bij (fun e _ ↦ Sym2.map Subtype.val e) (fun e he ↦ ?_)
        (fun _ _ _ _ h ↦ Sym2.map.injective Subtype.val_injective h) (fun e he ↦ ?_)
      · induction e using Sym2.ind with
        | _ x y => rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact he
      · induction e using Sym2.ind with
        | _ x y =>
          rw [SimpleGraph.mem_edgeFinset] at he
          obtain ⟨hx, hy⟩ := H_adj_VH he
          exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), SimpleGraph.mem_edgeFinset.mpr he, rfl⟩
    have hVH_set : Fintype.card (V_H : Set V) = V_H.card :=
      (Fintype.card_congr (Equiv.refl _)).trans (Fintype.card_coe V_H)
    rw [hbij, hVH_set]; omega
  have hHind_conn : H_ind.Connected := by
    obtain ⟨u₀⟩ := hU_ne
    have hstep : ∀ {a b : U}, T.Adj a b → H_ind.Reachable
        ⟨ι a, hmem_leaf a⟩ ⟨ι b, hmem_leaf b⟩ := fun {a b} hab ↦ by
      obtain ⟨p, hps⟩ := lift_walkOfChain_edges (ι a) (mid hab) (ι b) (hch hab)
        fun _ _ he ↦ hedge_H hab he
      refine ⟨walkToInduce (V_H : Set V) p _ _ fun z hz ↦ ?_⟩
      rw [hps] at hz; simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with (rfl | hzm) | rfl
      · exact hmem_leaf _
      · exact mem_VH_mid hab hzm
      · exact hmem_leaf _
    have hwalk_U : ∀ {a b : U}, T.Walk a b →
        H_ind.Reachable ⟨ι a, hmem_leaf a⟩ ⟨ι b, hmem_leaf b⟩ := fun q ↦ by
      induction q with
      | nil => exact .rfl
      | cons hab _ ih => exact (hstep hab).trans ih
    have hreach_U : ∀ u : U, H_ind.Reachable ⟨ι u₀, hmem_leaf u₀⟩ ⟨ι u, hmem_leaf u⟩ :=
      fun u ↦ let ⟨q⟩ := hT.connected u₀ u; hwalk_U q
    have hreach_all : ∀ x : (V_H : Set V), H_ind.Reachable ⟨ι u₀, hmem_leaf u₀⟩ x := by
      rintro ⟨x, hx⟩; rcases Finset.mem_union.mp hx with hleaf | hmid_u
      · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hleaf; exact hreach_U u
      · obtain ⟨e, _, hzm⟩ := Finset.mem_biUnion.mp hmid_u
        obtain ⟨p, hps⟩ := lift_walkOfChain_edges (ι (ep e).1) (mid (ep_adj e)) (ι (ep e).2)
          (hch (ep_adj e)) fun _ _ he ↦ hedge_H (ep_adj e) he
        have hx_p : x ∈ p.support := by
          rw [hps, List.mem_append, List.mem_cons]; exact .inl (.inr (List.mem_toFinset.mp hzm))
        have hwalk : H_ind.Reachable ⟨ι (ep e).1, hmem_leaf (ep e).1⟩ ⟨x, hx⟩ :=
          ⟨walkToInduce (V_H : Set V) (p.takeUntil x hx_p) _ hx fun z hz ↦ by
            have hz' := Walk.support_takeUntil_subset_support p hx_p hz
            rw [hps] at hz'
            exact edgeWalk_supp e z (by simpa [edgeWalk, support_walkOfChain] using hz')⟩
        exact (hreach_U (ep e).1).trans hwalk
    exact SimpleGraph.Connected.mk (nonempty := ⟨⟨ι u₀, hmem_leaf u₀⟩⟩) fun x y ↦
      (hreach_all x).symm.trans (hreach_all y)
  have hHind_tree : H_ind.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hHind_conn, by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet]
    convert hHind_card⟩
  have hHind_le : H_ind ≤ G.induce (V_H : Set V) := fun _ _ h ↦ hHG h
  obtain ⟨T_s, hTs_le, hTs, hTs_ind⟩ :=
    hG_conn.exists_isTree_le_induce_eq (V_H : Set V) hHind_le hHind_tree
  have hHT : H ≤ T_s := fun x y hxy ↦ by
    obtain ⟨hx, hy⟩ := H_adj_VH hxy
    have h1 : H_ind.Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    rw [← hTs_ind] at h1; exact h1
  have hT_adj_H : ∀ {x y : V}, x ∈ V_H → y ∈ V_H → (T_s.Adj x y ↔ H.Adj x y) := by
    intro x y hx hy
    have h1 : (T_s.induce (V_H : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ H_ind.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
      rw [hTs_ind]
    exact h1
  have hmid_edge : ∀ v ∈ V_H, v ∉ Set.range ι →
      ∃ (a b : U) (hab : T.Adj a b), v ∈ mid hab ∧
        ∀ w : V, H.Adj v w → adjInChain s(v, w) (ι a :: mid hab ++ [ι b]) := by
    intro v hv hvr
    have hnv : v ∉ V_leaf := fun h ↦ by
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp h; exact hvr ⟨w, rfl⟩
    obtain ⟨e, _, hzm⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hv).resolve_left hnv)
    have hv_mid : v ∈ mid (ep_adj e) := List.mem_toFinset.mp hzm
    refine ⟨(ep e).1, (ep e).2, ep_adj e, hv_mid, fun w ⟨e', he'⟩ ↦ ?_⟩
    have hadj_c := (adjInChain_iff_mem_edges (edgeWalk e') s(v, w)).mpr he'
    have hv_supp : v ∈ (edgeWalk e').support := (mem_of_adjInChain hadj_c).1
    rw [support_walkOfChain] at hv_supp
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv_supp
    have hv_mid' : v ∈ mid (ep_adj e') := by
      rcases hv_supp with (rfl | hm) | rfl
      exacts [(hvr ⟨_, rfl⟩).elim, hm, (hvr ⟨_, rfl⟩).elim]
    have hee : e' = e := by_contra fun hne ↦ by
      have hne_s : s((ep e').1, (ep e').2) ≠ s((ep e).1, (ep e).2) := by
        rw [ep_eq e', ep_eq e]; exact Subtype.coe_ne_coe.mpr hne
      exact List.disjoint_left.mp (hdisj (ep_adj e') (ep_adj e) hne_s) hv_mid' hv_mid
    subst hee; rwa [support_walkOfChain] at hadj_c
  exact ⟨H, T_s, V_H, hHG, hHT, hTs_le, hTs, hT_adj_H, H_adj_VH, hmem_leaf, mem_VH_mid,
    hmid_edge, hch_H⟩

private def InCore {n : ℕ} {V : Type*} [Fintype V] (G : RawUnrootedNetwork n V)
    {T_s : SimpleGraph V} (hTs : T_s.IsTree) (v : V) : Prop :=
  ∃ x y : V, G.leafLab x ≠ 0 ∧ G.leafLab y ≠ 0 ∧ v ∈ (hTs.uniquePath x y).support

private def IsCoreBranch {n : ℕ} {V : Type*} [Fintype V] (G : RawUnrootedNetwork n V)
    {T_s : SimpleGraph V} (hTs : T_s.IsTree) (v : V) : Prop := by
  classical
  exact InCore G hTs v ∧ (G.leafLab v ≠ 0 ∨ #{w : V | InCore G hTs w ∧ T_s.Adj v w} = 3)

private def CollapsedAdj {n : ℕ} {V : Type*} [Fintype V] (G : RawUnrootedNetwork n V)
    {T_s : SimpleGraph V} (hTs : T_s.IsTree) (u v : V) : Prop :=
  u ≠ v ∧ ∀ w ∈ (hTs.uniquePath u v).support, w = u ∨ w = v ∨ ¬ IsCoreBranch G hTs w

private lemma exists_spanningTree_of_displays {n r : ℕ} (hn : 3 ≤ n) (N : UnrootedNetwork n r)
    (T : UnrootedTree n) (hdisp : N.Displays T) :
    ∃ (T_s : SimpleGraph (Fin (2 * n + 2 * r - 2))) (_ : T_s ≤ N.rep.1.adj)
      (hTs : T_s.IsTree) (ι : Fin (2 * n + 2 * 0 - 2) → Fin (2 * n + 2 * r - 2)),
      Function.Injective ι ∧
      (∀ w, N.rep.1.leafLab (ι w) = T.rep.1.leafLab w) ∧
      (∀ v, IsCoreBranch N.rep.1 hTs v ↔ v ∈ Set.range ι) ∧
      (∀ a b, T.rep.1.adj.Adj a b ↔ CollapsedAdj N.rep.1 hTs (ι a) (ι b)) := by
  classical
  let G := N.rep.1; let V := Fin (2 * n + 2 * r - 2); let U := Fin (2 * n + 2 * 0 - 2)
  rcases (RawUnrootedNetwork.displays_def _ _).mp
      ((UnrootedNetwork.displays_rep_iff N T).mp hdisp) with
    ⟨ι, mid, hinj, hlab, hch, hnd, hsymm, hmid, hdisj⟩
  have hmid_rng : ∀ ⦃u v : U⦄ (h : T.rep.1.adj.Adj u v) (z : V), z ∈ mid h → z ∉ Set.range ι :=
    fun _ _ h z hz ↦ (hmid h z hz).2
  have hTU : T.rep.1.adj.IsTree := T.rep.1.reticCount_eq_zero_iff_isTree.mp T.rep.2
  obtain ⟨H, T_s, V_H, hHG, hHT, hTs_le, hTs, hT_adj_H, H_adj_VH, hmem_leaf, mem_VH_mid,
      hmid_edge, hch_H⟩ :=
    exists_spanningTree_of_subdiv G.adj G.connected T.rep.1.adj hTU T.rep.1.nonempty
      ι mid hinj hch hnd hsymm hmid_rng hdisj
  have hlhs_leaf : ∀ x : V, G.leafLab x ≠ 0 → ∃ u : U, x = ι u ∧ T.rep.1.leafLab u ≠ 0 := by
    intro x hx
    obtain ⟨u, hu, -⟩ := T.rep.1.existsUnique_leafLab (G.leafLab x) (Nat.pos_of_ne_zero hx)
      (G.leafLab_le x)
    have hxe : x = ι u := G.leaf_eq_of_leafLab_eq hx (by rw [hlab u, hu])
    exact ⟨u, hxe, by omega⟩
  have hinCore_iff : ∀ v : V, InCore G hTs v ↔ v ∈ V_H := by
    intro v; refine ⟨?_, ?_⟩
    · rintro ⟨x, y, hx, hy, hv⟩
      obtain ⟨lx, rfl, -⟩ := hlhs_leaf x hx; obtain ⟨ly, rfl, -⟩ := hlhs_leaf y hy
      obtain ⟨p, hp, -, hsupp, -⟩ := lift_path_of_displays H T.rep.1 ι mid hinj hch_H hnd hsymm
        hmid_rng hdisj (hTU.uniquePath lx ly) (hTU.uniquePath_isPath lx ly)
      have heq : hTs.uniquePath (ι lx) (ι ly) = p.mapLe hHT :=
        (hTs.uniquePath_eq_of_isPath (hp.mapLe hHT)).symm
      rw [heq, Walk.support_map] at hv; simp only [Hom.coe_ofLE, List.map_id] at hv
      rcases hsupp v hv with ⟨w, _, rfl⟩ | ⟨_, _, hab, _, hzm⟩
      · exact hmem_leaf w
      · exact mem_VH_mid hab hzm
    · intro hv
      have hleaf_pair_of_walk : ∀ (lx ly : U) (hxl : T.rep.1.leafLab lx ≠ 0)
          (hyl : T.rep.1.leafLab ly ≠ 0) (p : H.Walk (ι lx) (ι ly)), p.IsPath → v ∈ p.support →
          InCore G hTs v := fun lx ly hxl hyl p hp hvp ↦ by
        refine ⟨ι lx, ι ly, by rw [hlab]; exact hxl, by rw [hlab]; exact hyl, ?_⟩
        rw [← hTs.uniquePath_eq_of_isPath (hp.mapLe hHT), Walk.support_map]
        simpa [Hom.coe_ofLE] using hvp
      by_cases hvr : v ∈ Set.range ι
      · obtain ⟨w, rfl⟩ := hvr
        by_cases hwl : T.rep.1.leafLab w ≠ 0
        · let target := if T.rep.1.leafLab w = 1 then 2 else 1
          have ht1 : 1 ≤ target := by dsimp [target]; split_ifs <;> omega
          have htn : target ≤ n := by dsimp [target]; split_ifs <;> omega
          obtain ⟨ly, hly, -⟩ := T.rep.1.existsUnique_leafLab target ht1 htn
          obtain ⟨p, hp, hq_m, -, -⟩ := lift_path_of_displays H T.rep.1 ι mid hinj hch_H hnd
            hsymm hmid_rng hdisj (hTU.uniquePath w ly) (hTU.uniquePath_isPath w ly)
          exact hleaf_pair_of_walk w ly hwl (by omega) p hp (hq_m w (Walk.start_mem_support _))
        · have hdeg3 := T.rep.1.degree_eq_three_of_leafLab_eq_zero (not_not.mp hwl)
          obtain ⟨u, hwu⟩ := (T.rep.1.adj.degree_pos_iff_exists_adj w).mp (by omega)
          obtain ⟨lx, ly, hxl, hyl, q, hq, hed⟩ := ((RawUnrootedNetwork.isLeafConnecting_def _).mp
            (RawUnrootedNetwork.IsLeafConnecting.of_isTree T.rep.1 hTU)) s(w, u) hwu
          obtain ⟨p, hp, hq_m, -, -⟩ :=
            lift_path_of_displays H T.rep.1 ι mid hinj hch_H hnd hsymm hmid_rng hdisj q hq
          exact hleaf_pair_of_walk lx ly hxl hyl p hp (hq_m w (q.fst_mem_support_of_mem_edges hed))
      · obtain ⟨a, b, hab, hv_mid, _⟩ := hmid_edge v hv hvr
        obtain ⟨lx, ly, hxl, hyl, q, hq, hed⟩ := ((RawUnrootedNetwork.isLeafConnecting_def _).mp
          (RawUnrootedNetwork.IsLeafConnecting.of_isTree T.rep.1 hTU)) s(a, b) hab
        obtain ⟨p, hp, -, -, hms⟩ :=
          lift_path_of_displays H T.rep.1 ι mid hinj hch_H hnd hsymm hmid_rng hdisj q hq
        exact hleaf_pair_of_walk lx ly hxl hyl p hp (hms a b hab hed v hv_mid)
  have hisCoreBranch : ∀ v : V, IsCoreBranch G hTs v ↔ v ∈ Set.range ι := by
    intro v; constructor
    · rintro ⟨hcore, hcond⟩; by_contra hvr
      have hv_VH : v ∈ V_H := (hinCore_iff v).mp hcore
      obtain ⟨a, b, hab, hv_mid, hH_adj⟩ := hmid_edge v hv_VH hvr
      rcases hcond with hgl | hdeg3
      · exact hgl (hmid hab v hv_mid).1
      · have hsub : Finset.univ.filter (fun w : V ↦ InCore G hTs w ∧ T_s.Adj v w) ⊆
            Finset.univ.filter (fun w : V ↦ w ∈ (ι a :: mid hab ++ [ι b]) ∧
              adjInChain s(v, w) (ι a :: mid hab ++ [ι b])) := by
          intro w hw; rw [Finset.mem_filter] at hw ⊢
          have hadj_H : H.Adj v w :=
            (hT_adj_H hv_VH ((hinCore_iff w).mp hw.2.1)).mp hw.2.2
          have hadj_c := hH_adj w hadj_H
          exact ⟨Finset.mem_univ _, (mem_of_adjInChain hadj_c).2, hadj_c⟩
        have hle2 := (Finset.card_le_card hsub).trans (card_adjInChain_le_two (hnd hab) v)
        have hdeg3' : #{w : V | InCore G hTs w ∧ T_s.Adj v w} = 3 := by convert hdeg3
        omega
    · rintro ⟨w, rfl⟩
      refine ⟨(hinCore_iff (ι w)).mpr (hmem_leaf w), ?_⟩
      by_cases hwl : T.rep.1.leafLab w = 0
      · right
        have hflt : Finset.univ.filter (fun z : V ↦ InCore G hTs z ∧ T_s.Adj (ι w) z) =
            H.neighborFinset (ι w) := by
          ext z; rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨_, hz, hadj⟩ ↦ (hT_adj_H (hmem_leaf w) ((hinCore_iff z).mp hz)).mp hadj,
            fun hadj ↦ ⟨Finset.mem_univ _, (hinCore_iff z).mpr (H_adj_VH hadj).2, hHT hadj⟩⟩
        rw [hflt, SimpleGraph.card_neighborFinset_eq_degree]
        have h3 := three_le_degree_of_displays H T.rep.1 ι mid hinj hch_H hmid_rng hdisj hwl
        have hle3 : H.degree (ι w) ≤ G.adj.degree (ι w) := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree,
            ← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun z hz ↦ by
            rw [SimpleGraph.mem_neighborFinset] at hz ⊢; exact hHG hz
        have hG3 := G.degree_eq_three_of_leafLab_eq_zero (by rw [hlab w, hwl])
        omega
      · left; rw [hlab w]; exact hwl
  have hcoll : ∀ a b : U, T.rep.1.adj.Adj a b ↔ CollapsedAdj G hTs (ι a) (ι b) := by
    intro a b; refine ⟨fun hab ↦ ⟨fun heq ↦ hab.ne (hinj heq), fun w hw ↦ ?_⟩,
      fun ⟨hne, hsupp⟩ ↦ ?_⟩
    · obtain ⟨p, hp, -, hsupp_p, -⟩ := lift_path_of_displays H T.rep.1 ι mid hinj hch_H hnd
        hsymm hmid_rng hdisj (Walk.cons hab .nil) (hab.isPath_toWalk)
      have heq : hTs.uniquePath (ι a) (ι b) = p.mapLe hHT :=
        (hTs.uniquePath_eq_of_isPath (hp.mapLe hHT)).symm
      rw [heq, Walk.support_map] at hw; simp only [Hom.coe_ofLE, List.map_id] at hw
      rcases hsupp_p w hw with ⟨z, hz, rfl⟩ | ⟨a', b', hab', _, hzm⟩
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl; exacts [.inl rfl, .inr (.inl rfl)]
      · exact .inr (.inr fun hcb ↦ hmid_rng hab' w hzm ((hisCoreBranch w).mp hcb))
    · by_contra hnab; let q := hTU.uniquePath a b
      have hne_ab : a ≠ b := fun h ↦ hne (congrArg ι h)
      have hlen_gt1 : 1 < q.length := by
        have h0 : q.length ≠ 0 := fun h ↦ hne_ab (Walk.eq_of_length_eq_zero h)
        have h1 : q.length ≠ 1 := fun h ↦ hnab (Walk.adj_of_length_eq_one h)
        omega
      obtain ⟨c, hac, q', hq_eq⟩ := Walk.exists_eq_cons_of_ne hne_ab q
      have hc_ne_b : c ≠ b := by
        intro hcb; subst hcb
        cases q' with
        | nil => simp [hq_eq] at hlen_gt1
        | cons _ q'' =>
          have hnd_q : q.support.Nodup := (hTU.uniquePath_isPath a c).support_nodup
          rw [hq_eq, Walk.support_cons, Walk.support_cons] at hnd_q
          exact (List.nodup_cons.mp (List.nodup_cons.mp hnd_q).2).1 (Walk.end_mem_support q'')
      obtain ⟨p, hp, hq_m, -, -⟩ := lift_path_of_displays H T.rep.1 ι mid hinj hch_H hnd hsymm
        hmid_rng hdisj q (hTU.uniquePath_isPath a b)
      have heq : hTs.uniquePath (ι a) (ι b) = p.mapLe hHT :=
        (hTs.uniquePath_eq_of_isPath (hp.mapLe hHT)).symm
      have hc_mem : ι c ∈ (hTs.uniquePath (ι a) (ι b)).support := by
        rw [heq, Walk.support_map]; simp only [Hom.coe_ofLE, List.map_id]
        exact hq_m c (by rw [hq_eq, Walk.support_cons]; exact .tail _ q'.start_mem_support)
      rcases hsupp (ι c) hc_mem with hca | hcb | hncb
      · exact hac.ne.symm (hinj hca)
      · exact hc_ne_b (hinj hcb)
      · exact hncb ((hisCoreBranch (ι c)).mpr ⟨c, rfl⟩)
  exact ⟨T_s, hTs_le, hTs, ι, hinj, hlab, hisCoreBranch, hcoll⟩

end DisplayedSpanning

section MainProposition

private lemma nat_choose_le_two_pow (m r : ℕ) : m.choose r ≤ 2 ^ m := by
  by_cases hrm : r ≤ m
  · calc m.choose r ≤ ∑ i ∈ Finset.range (m + 1), m.choose i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ m := Nat.sum_range_choose m
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

/-- Proposition `prop:u-num-trees-per-net` (`main.tex:1091-1112`, sharp repair guarding
`3 ≤ n + 3 * r`): every unrooted binary phylogenetic network `N : UnrootedNetwork n r` with
`3 ≤ n + 3 * r` displays at most `(n + 3 * r - 3).choose r` trees, and
`(n + 3 * r - 3).choose r ≤ 2 ^ (n + 3 * r - 3)`. -/
theorem prop_u_num_trees_per_net {n r : ℕ} (h3 : 3 ≤ n + 3 * r) (N : UnrootedNetwork n r) : by
    classical
    exact #{T : UnrootedTree n | N.Displays T} ≤ (n + 3 * r - 3).choose r ∧
      (n + 3 * r - 3).choose r ≤ 2 ^ (n + 3 * r - 3) := by
  classical
  refine ⟨?_, nat_choose_le_two_pow (n + 3 * r - 3) r⟩
  rcases (by omega : n ≤ 1 ∨ n = 2 ∨ 3 ≤ n) with hn1 | rfl | hn3
  · have : IsEmpty (UnrootedTree n) :=
      ⟨fun T ↦ by have := T.rep.1.two_le_n_add_reticCount; rw [T.rep.2] at this; omega⟩
    rw [Finset.filter_eq_empty_iff.mpr fun T _ ↦ (IsEmpty.false T).elim, Finset.card_empty]
    exact Nat.zero_le _
  · have hle1 : #{T : UnrootedTree 2 | N.Displays T} ≤ 1 := by
      have hcard : Fintype.card (UnrootedTree 2) = 1 := by
        rw [card_unrootedTree (by omega)]; decide
      exact (Finset.card_filter_le _ _).trans (by rw [Finset.card_univ, hcard])
    exact hle1.trans (Nat.choose_pos (by omega))
  · let D := {T : UnrootedTree n // N.Displays T}
    let S := {T_s : SimpleGraph (Fin (2 * n + 2 * r - 2)) // T_s ≤ N.rep.1.adj ∧ T_s.IsTree}
    let φ : D → S := fun ⟨T, hdisp⟩ ↦
      let h := exists_spanningTree_of_displays hn3 N T hdisp
      ⟨h.choose, h.choose_spec.1, h.choose_spec.2.1⟩
    have hφ_inj : Function.Injective φ := fun ⟨T₁, h₁⟩ ⟨T₂, h₂⟩ heq ↦ by
      have hex₁ := exists_spanningTree_of_displays hn3 N T₁ h₁
      have hex₂ := exists_spanningTree_of_displays hn3 N T₂ h₂
      have hTs_eq : hex₁.choose = hex₂.choose := congrArg Subtype.val heq
      obtain ⟨_, hTs₁, ι₁, hinj₁, hlab₁, hcb₁, hcol₁⟩ := hex₁.choose_spec
      obtain ⟨_, hTs₂, ι₂, hinj₂, hlab₂, hcb₂, hcol₂⟩ := hex₂.choose_spec
      revert hTs₁ hcb₁ hcol₁; rw [hTs_eq]; intro hTs₁ hcb₁ hcol₁
      have hex : ∀ u : Fin (2 * n + 2 * 0 - 2), ∃ w, ι₂ w = ι₁ u := fun u ↦
        (hcb₂ (ι₁ u)).mp ((hcb₁ (ι₁ u)).mpr ⟨u, rfl⟩)
      let f : Fin (2 * n + 2 * 0 - 2) → Fin (2 * n + 2 * 0 - 2) := fun u ↦ (hex u).choose
      have hf_inj : Function.Injective f := fun u₁ u₂ h ↦ hinj₁ <| by
        rw [← (hex u₁).choose_spec, ← (hex u₂).choose_spec]; exact congrArg ι₂ h
      let e : Fin (2 * n + 2 * 0 - 2) ≃ Fin (2 * n + 2 * 0 - 2) :=
        Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      have he_ι : ∀ u, ι₂ (e u) = ι₁ u := fun u ↦ (hex u).choose_spec
      have hiso : RawUnrootedNetwork.Iso T₁.rep.1 T₂.rep.1 :=
        { toSimpleGraphIso :=
            { toEquiv := e
              map_rel_iff' := fun {a b} ↦ by rw [hcol₂, he_ι a, he_ι b, ← hcol₁] }
          leafLab_map := fun v ↦
            (hlab₂ (e v)).symm.trans ((congrArg N.rep.1.leafLab (he_ι v)).trans (hlab₁ v)) }
      have hTeq : T₁ = T₂ := by
        rw [← UnrootedNetwork.mk_rep T₁, ← UnrootedNetwork.mk_rep T₂, UnrootedNetwork.mk_eq_mk_iff]
        exact ⟨hiso⟩
      exact Subtype.ext hTeq
    calc #{T : UnrootedTree n | N.Displays T} = Fintype.card D :=
          (Fintype.card_subtype _).symm
      _ ≤ Fintype.card S := Fintype.card_le_of_injective φ hφ_inj
      _ ≤ (n + 3 * r - 3).choose r := card_spanningTrees_le hn3 N

end MainProposition

end Papers.arxiv_2508_21749
