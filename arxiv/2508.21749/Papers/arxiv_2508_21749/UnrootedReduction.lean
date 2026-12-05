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
public import Papers.arxiv_2508_21749.RootedAugment
public import Papers.arxiv_2508_21749.UnrootedTreeEquiv

/-!
# Leaf-Connecting Reduction for Unrooted Phylogenetic Networks

Formalizes Section 4 (`main.tex:959-967`, `arXiv:2508.21749`): every finite set `S` of
unrooted binary phylogenetic trees on `n ≥ 3` leaves displayed by an `r`-reticulation unrooted
network is also displayed by a leaf-connecting unrooted network with `r` reticulations
(`exists_leafConnecting_displays_of_unrootedNetwork`).
-/

public section

open Finset Function Relation SimpleGraph

namespace Papers.arxiv_2508_21749

section LeafConnectingReduction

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

private lemma isChain_of_map {α β : Type*} {r : β → β → Prop} {f : α → β} :
    ∀ {l : List α}, (l.map f).IsChain r → l.IsChain (fun a b ↦ r (f a) (f b))
  | [], _ | [_], _ => by simp
  | _ :: _ :: _, h => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at h
    exact List.isChain_cons_cons.mpr ⟨h.1, isChain_of_map h.2⟩

private lemma exists_adj_mem_edges_of_mem_support {α : Type*} {G : SimpleGraph α} {a b : α}
    (p : G.Walk a b) (hnil : ¬ p.Nil) {z : α} (hz : z ∈ p.support) :
    ∃ w : α, s(z, w) ∈ p.edges := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hnil
  | @cons u v _ _ q ih => cases q with
    | nil =>
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hz
      rcases hz with rfl | rfl; exacts [⟨v, .head _⟩, ⟨u, by simp [Sym2.eq_swap]⟩]
    | cons _ _ =>
      rcases List.mem_cons.mp hz with rfl | hz'
      exacts [⟨v, .head _⟩, let ⟨w, hw⟩ := ih (by simp) hz'; ⟨w, .tail _ hw⟩]

private lemma two_le_degree_of_mem_isPath {α : Type*} [Fintype α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {a b v : α} (p : G.Walk a b) (hp : p.IsPath)
    (hv : v ∈ p.support) (hva : v ≠ a) (hvb : v ≠ b) : 2 ≤ G.degree v := by
  classical
  obtain ⟨q, r, _, _, rfl⟩ := (Walk.IsPath.mem_support_iff_exists_append hp).mp hv
  obtain ⟨p₁, hp₁, _, hq_eq⟩ := Walk.exists_eq_cons_of_ne hva q.reverse
  obtain ⟨p₂, hp₂, _, hr_eq⟩ := Walk.exists_eq_cons_of_ne hvb r
  have hne : p₁ ≠ p₂ := fun heq ↦ by
    have hm1 : p₁ ∈ q.support := by
      rw [← List.mem_reverse, ← Walk.support_reverse, hq_eq, Walk.support_cons]; simp
    have hm2 : p₂ ∈ r.support.tail := by
      rw [hr_eq, Walk.support_cons, List.tail_cons]; exact Walk.start_mem_support _
    exact List.disjoint_left.mp ((Walk.isPath_append q r).mp hp).2.2 hm1 (heq ▸ hm2)
  rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_pair hne]
  exact Finset.card_le_card fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hw with rfl | hw
    exacts [hp₁, (Finset.mem_singleton.mp hw) ▸ hp₂]

private structure SemiUnrooted (n : ℕ) (W : Type*) [Fintype W] where
  adj : SimpleGraph W
  leafLab : W → ℕ
  connected : adj.Connected
  leaf_iff_degree_one : ∀ (v : W) [Fintype (adj.neighborSet v)], leafLab v ≠ 0 ↔ adj.degree v = 1
  internal_deg : ∀ (v : W) [Fintype (adj.neighborSet v)],
    leafLab v = 0 → adj.degree v = 2 ∨ adj.degree v = 3
  leafLab_le : ∀ v : W, leafLab v ≤ n
  existsUnique_leafLab : ∀ k : ℕ, 1 ≤ k → k ≤ n → ∃! v : W, leafLab v = k
  leafConnecting : ∀ e ∈ adj.edgeSet, ∃ x y : W,
    leafLab x ≠ 0 ∧ leafLab y ≠ 0 ∧ ∃ p : adj.Walk x y, p.IsPath ∧ e ∈ p.edges

private def SemiUnrooted.DisplaysRaw {n : ℕ} {W U : Type*} [Fintype W] [Fintype U]
    (G : SemiUnrooted n W) (T : RawUnrootedNetwork n U) : Prop :=
  ∃ (ι : U → W) (mid : ∀ ⦃u v : U⦄, T.adj.Adj u v → List W),
    Function.Injective ι ∧ (∀ w : U, G.leafLab (ι w) = T.leafLab w) ∧
    (∀ ⦃u v : U⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).IsChain G.adj.Adj) ∧
    (∀ ⦃u v : U⦄ (h : T.adj.Adj u v), (ι u :: mid h ++ [ι v]).Nodup) ∧
    (∀ ⦃u v : U⦄ (h : T.adj.Adj u v), mid h.symm = (mid h).reverse) ∧
    (∀ ⦃u v : U⦄ (h : T.adj.Adj u v) (z : W), z ∈ mid h → G.leafLab z = 0 ∧ z ∉ Set.range ι) ∧
    (∀ ⦃u₁ v₁ u₂ v₂ : U⦄ (h₁ : T.adj.Adj u₁ v₁) (h₂ : T.adj.Adj u₂ v₂),
      s(u₁, v₁) ≠ s(u₂, v₂) → (mid h₁).Disjoint (mid h₂))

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
      (∀ z ∈ p.support, (∃ w ∈ q.support, z = ι w) ∨
        ∃ (a b : U) (hab : T.adj.Adj a b), s(a, b) ∈ q.edges ∧ z ∈ mid hab) ∧
      (∀ a b (hab : T.adj.Adj a b), s(a, b) ∈ q.edges →
        ∀ e ∈ (walkOfChain (ι a) (mid hab) (ι b) (hch hab)).edges, e ∈ p.edges) := by
  induction q with
  | nil => exact ⟨.nil, .nil, fun z hz ↦ .inl ⟨_, Walk.start_mem_support _, by simpa using hz⟩,
      fun _ _ _ he _ _ ↦ by simp at he⟩
  | @cons a b c hab q' ih =>
    obtain ⟨p', hp', hsupp', hedges'⟩ := ih hq.of_cons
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
    refine ⟨p₀.append p', (Walk.isPath_append p₀ p').mpr ⟨hp₀, isPath_tail hp', hdisj_walk⟩, ?_, ?_⟩
    · intro z hz; rcases (Walk.mem_support_append_iff p₀ p').mp hz with hz₀ | hz'
      · rw [support_walkOfChain] at hz₀
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz₀
        rcases hz₀ with (rfl | hzm) | rfl; exacts [.inl ⟨a, Walk.start_mem_support _, rfl⟩,
          .inr ⟨a, b, hab, .head _, hzm⟩, .inl ⟨b, by simp, rfl⟩]
      · rcases hsupp' z hz' with ⟨w, hw, rfl⟩ | ⟨a', b', hab', he', hm'⟩
        exacts [.inl ⟨w, .tail a hw, rfl⟩, .inr ⟨a', b', hab', .tail _ he', hm'⟩]
    · intro a' b' hab' he' e he_edge
      rw [Walk.edges_append, List.mem_append]; rw [Walk.edges_cons, List.mem_cons] at he'
      rcases he' with hs | hs
      · refine Or.inl ?_; rw [Sym2.eq_iff] at hs; rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        exacts [he_edge, by rwa [edges_walkOfChain_symm (hch hab) (hch hab') (hsymm hab),
          List.mem_reverse] at he_edge]
      · exact Or.inr (hedges' a' b' hab' hs e he_edge)

private def semiUnrooted_to_raw {n : ℕ} {W : Type*} [Fintype W] (G : SemiUnrooted n W)
    (hno2 : ∀ (v : W) [Fintype (G.adj.neighborSet v)], G.leafLab v = 0 → G.adj.degree v ≠ 2) :
    RawUnrootedNetwork n W where
  adj := G.adj; leafLab := G.leafLab; connected := G.connected
  leaf_iff_degree_one v := by
    classical
    convert G.leaf_iff_degree_one v
  internal_three_le_degree v hv := by
    classical
    rcases G.internal_deg v hv with h2 | h3
    exacts [absurd h2 (hno2 v hv), by convert le_of_eq h3.symm]
  binary_degree v := by
    classical
    by_cases hv : G.leafLab v = 0
    · rcases G.internal_deg v hv with h2 | h3 <;> omega
    · have h1 := (G.leaf_iff_degree_one v).mp hv; convert (by omega : G.adj.degree v ≤ 3)
  leafLab_le := G.leafLab_le; existsUnique_leafLab := G.existsUnique_leafLab

private lemma no_deg2_adjacent_neighbors {n : ℕ} {W : Type*} [Fintype W]
    (G : SemiUnrooted n W) {v a b : W} (hv0 : G.leafLab v = 0)
    (hvn : ∀ w, G.adj.Adj v w ↔ w = a ∨ w = b) (hab : a ≠ b) (hadj : G.adj.Adj a b)
    [Fintype (G.adj.neighborSet a)] : G.adj.degree a = 3 := by
  classical
  have hav := (hvn a).mpr (.inl rfl); have hvb_ne : v ≠ b := ((hvn b).mpr (.inr rfl)).ne
  have hsub : {v, b} ⊆ G.adj.neighborFinset a := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset]; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl; exacts [hav.symm, hadj]
  have ha0 : G.leafLab a = 0 := by_contra fun hne ↦ by
    have := (G.leaf_iff_degree_one a).mp hne
    have := (Finset.card_pair hvb_ne).symm ▸ (Finset.card_le_card hsub).trans_eq
      (SimpleGraph.card_neighborFinset_eq_degree G.adj a)
    omega
  suffices hne2 : G.adj.degree a ≠ 2 from (G.internal_deg a ha0).resolve_left hne2
  intro h2
  have hdeg2 : (G.adj.neighborFinset a).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; convert h2
  have han : ∀ z, G.adj.Adj a z ↔ z = v ∨ z = b := fun z ↦ by
    have heq := (Finset.eq_of_subset_of_card_le hsub (by rw [hdeg2, Finset.card_pair hvb_ne])).symm
    rw [← SimpleGraph.mem_neighborFinset, heq, Finset.mem_insert, Finset.mem_singleton]
  obtain ⟨x, y, hx, hy, p, hp, hep⟩ := G.leafConnecting s(a, v) hav.symm
  have step : ∀ {y' x₁ x₂ : W} (hx₁ : ∀ w, G.adj.Adj x₁ w ↔ w = x₂ ∨ w = b)
      (hx₂ : ∀ w, G.adj.Adj x₂ w ↔ w = x₁ ∨ w = b) {x₀ : W} (hx₀ : G.adj.Adj x₀ x₁)
      (hxne : x₀ ≠ x₁ ∧ x₀ ≠ x₂) (hyne : y' ≠ x₁ ∧ y' ≠ x₂) {q' : G.adj.Walk x₁ y'},
      (Walk.cons hx₀ q').IsPath → s(a, v) ∈ q'.edges → False := by
    intro y' x₁ x₂ hx₁ hx₂ x₀ hx₀ hxne hyne q' hpath heq'
    have hx₀b : x₀ = b := ((hx₁ x₀).mp hx₀.symm).resolve_left hxne.2
    cases q' with
    | nil => simp at heq'
    | @cons _ w _ hx₁w q'' =>
      have hnd := hpath.support_nodup; rw [Walk.support_cons, List.nodup_cons] at hnd
      have hne_wx₀ : w ≠ x₀ := fun h ↦ hnd.1 (by rw [Walk.support_cons, ← h]; simp)
      have hwx₂ : w = x₂ := ((hx₁ w).mp hx₁w).resolve_right fun h ↦ hne_wx₀ (h.trans hx₀b.symm)
      subst w; cases q'' with
      | nil => exact hyne.2 rfl
      | @cons _ u _ hx₂u q''' =>
        have hnd2 := hnd.2; rw [Walk.support_cons, List.nodup_cons] at hnd2
        have hu1 : u ≠ x₁ := fun h ↦ hnd2.1 (by rw [Walk.support_cons, ← h]; simp)
        have hub : u = b := ((hx₂ u).mp hx₂u).resolve_left hu1
        exact hnd.1 (by
          rw [Walk.support_cons, Walk.support_cons, hx₀b, ← hub]
          exact .tail _ (.tail _ (Walk.start_mem_support q''')))
  have walk_bad : ∀ {x₀ y' : W} (q : G.adj.Walk x₀ y'), y' ≠ a ∧ y' ≠ v → q.IsPath →
      x₀ ≠ a → x₀ ≠ v → s(a, v) ∈ q.edges → False := by
    intro x₀ y' q hy_ne hq hxa hxv heq; induction q with
    | nil => simp at heq
    | @cons _ z _ hxz q' ih =>
      rw [Walk.edges_cons, List.mem_cons] at heq
      have heq' := heq.resolve_left fun hs ↦ by
        rw [Sym2.eq_iff] at hs; rcases hs with ⟨h1, _⟩ | ⟨_, h2⟩; exacts [hxa h1.symm, hxv h2.symm]
      by_cases hza : z = a
      · subst hza; exact step han hvn hxz ⟨hxa, hxv⟩ hy_ne hq heq'
      · by_cases hzv : z = v
        · subst hzv; exact step hvn han hxz ⟨hxv, hxa⟩ ⟨hy_ne.2, hy_ne.1⟩ hq heq'
        · exact ih hy_ne hq.of_cons hza hzv heq'
  exact walk_bad p ⟨fun h ↦ hy (h ▸ ha0), fun h ↦ hy (h ▸ hv0)⟩ hp
    (fun h ↦ hx (h ▸ ha0)) (fun h ↦ hx (h ▸ hv0)) hep

private lemma suppress_step {n : ℕ} {W : Type*} [Fintype W] [DecidableEq W]
    (G : SemiUnrooted n W) {v : W} (hv0 : G.leafLab v = 0)
    [Fintype (G.adj.neighborSet v)] (hvdeg : G.adj.degree v = 2) :
    ∃ (G' : SemiUnrooted n {w : W // w ≠ v}),
      (∀ [Fintype G.adj.edgeSet] [Fintype G'.adj.edgeSet],
        #G'.adj.edgeFinset + 1 - Fintype.card {w : W // w ≠ v} ≤
          #G.adj.edgeFinset + 1 - Fintype.card W) ∧
      (∀ {U : Type*} [Fintype U] (T : RawUnrootedNetwork n U),
        G.DisplaysRaw T → G'.DisplaysRaw T) := by
  classical
  obtain ⟨a, b, hab, hnab⟩ := Finset.card_eq_two.mp (by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    convert hvdeg : (G.adj.neighborFinset v).card = 2)
  have hvn : ∀ w : W, G.adj.Adj v w ↔ w = a ∨ w = b := fun w ↦ by
    rw [← SimpleGraph.mem_neighborFinset, hnab, Finset.mem_insert, Finset.mem_singleton]
  have ha_ne : a ≠ v := (G.adj.ne_of_adj ((hvn a).mpr (.inl rfl))).symm
  have hb_ne : b ≠ v := (G.adj.ne_of_adj ((hvn b).mpr (.inr rfl))).symm
  let W' := {w : W // w ≠ v}
  let adj' : SimpleGraph W' :=
    { Adj := fun u w ↦ G.adj.Adj u.1 w.1 ∨ (s(u.1, w.1) : Sym2 W) = s(a, b)
      symm := ⟨fun _ _ h ↦ h.elim (fun h1 ↦ .inl h1.symm)
        (fun h2 ↦ .inr (by simpa [Sym2.eq_swap] using h2))⟩
      loopless := ⟨fun _ h ↦ h.elim (G.adj.loopless.irrefl _) fun h2 ↦ hab (by
        rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)⟩ }
  let dropV : W → Option W' := fun w ↦ if h : w = v then none else some ⟨w, h⟩
  have hnv : ∀ (u₁ u₂ : W') {c d : W}, (c = v ∨ d = v) → s(u₁.1, u₂.1) ≠ s(c, d) := by
    intro u₁ u₂ c d hcv h; rw [Sym2.eq_iff] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hcv with rfl | rfl
    exacts [u₁.2 h1, u₂.2 h2, u₂.2 h2, u₁.2 h1]
  have suppressWalk : ∀ (m : ℕ) {x y : W} (p : G.adj.Walk x y), p.length = m → p.IsPath →
      ∀ (hx : x ≠ v) (hy : y ≠ v), ∃ p' : adj'.Walk ⟨x, hx⟩ ⟨y, hy⟩,
        p'.support = p.support.filterMap dropV ∧
        (∀ u₁ u₂ : W', s(u₁.1, u₂.1) ∈ p.edges → s(u₁, u₂) ∈ p'.edges) ∧
        (s(a, v) ∈ p.edges → s(⟨a, ha_ne⟩, ⟨b, hb_ne⟩) ∈ p'.edges) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro x y p hm hp hx hy; cases p with
      | nil => exact ⟨.nil, by simp [dropV, hx], fun _ _ h ↦ by simp at h, fun h ↦ by simp at h⟩
      | @cons _ z _ hxz q =>
        by_cases hzv : z = v
        · subst z; cases q with
          | nil => exact absurd rfl hy
          | @cons _ w _ hvw q' =>
            have hwv := hvw.ne.symm
            have hxw : x ≠ w := fun h ↦ ((Walk.cons_isPath_iff hxz _).mp hp).2 (by simp [h])
            have heq_ab : (s(⟨x, hx⟩, ⟨w, hwv⟩) : Sym2 W') = s(⟨a, ha_ne⟩, ⟨b, hb_ne⟩) := by
              rw [Sym2.eq_iff]
              rcases (hvn x).mp hxz.symm with rfl | rfl <;> rcases (hvn w).mp hvw with rfl | rfl <;>
                first | exact absurd rfl hxw | exact .inl ⟨rfl, rfl⟩ | exact .inr ⟨rfl, rfl⟩
            have hadj_xw : adj'.Adj ⟨x, hx⟩ ⟨w, hwv⟩ :=
              .inr (by simpa only [Sym2.map_mk] using congrArg (Sym2.map Subtype.val) heq_ab)
            obtain ⟨p', hsupp, hold, _⟩ :=
              ih q'.length (by subst hm; simp) q' rfl hp.of_cons.of_cons hwv hy
            refine ⟨.cons hadj_xw p', by simp [dropV, hx, hsupp], fun u₁ u₂ hu ↦ ?_,
              fun _ ↦ by rw [Walk.edges_cons, List.mem_cons]; exact .inl heq_ab.symm⟩
            rw [Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at hu
            rcases hu with h1 | h2 | h3
            exacts [(hnv _ _ (.inr rfl) h1).elim, (hnv _ _ (.inl rfl) h2).elim,
              .tail _ (hold u₁ u₂ h3)]
        · obtain ⟨p', hsupp, hold, hnew⟩ := ih q.length (by subst hm; simp) q rfl hp.of_cons hzv hy
          refine ⟨.cons (.inl hxz) p', by simp [dropV, hx, hsupp], fun u₁ u₂ hu ↦ ?_, fun hav ↦ ?_⟩
          · rw [Walk.edges_cons, List.mem_cons] at hu ⊢; rcases hu with h1 | h2
            exacts [.inl (Sym2.map.injective Subtype.coe_injective (by simpa using h1)),
              .inr (hold u₁ u₂ h2)]
          · rw [Walk.edges_cons, List.mem_cons] at hav ⊢; rcases hav with h1 | h2
            exacts [(hnv ⟨x, hx⟩ ⟨z, hzv⟩ (.inr rfl) h1.symm).elim, .inr (hnew h2)]
  have hnodup_drop : ∀ {l : List W}, l.Nodup → (l.filterMap dropV).Nodup := fun hl ↦
    hl.filterMap fun _ _ _ h1 h2 ↦ by
      dsimp only [dropV] at h1 h2; split_ifs at h1 h2 <;> simp at h1 h2
      exact congrArg Subtype.val (h1.trans h2.symm)
  have hdeg_nonadj : ¬ G.adj.Adj a b →
      ∀ (u : W') [Fintype (adj'.neighborSet u)] [Fintype (G.adj.neighborSet u.1)],
        adj'.degree u = G.adj.degree u.1 := fun hnab_adj u _ _ ↦ by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    let f : W' → W := fun w ↦ if (u.1 = a ∧ w.1 = b) ∨ (u.1 = b ∧ w.1 = a) then v else w.1
    refine Finset.card_bij (fun w _ ↦ f w) (fun w hw ↦ ?_) (fun w₁ _ w₂ _ heq ↦ ?_) (fun z hz ↦ ?_)
    · rw [SimpleGraph.mem_neighborFinset] at hw ⊢; dsimp only [f]; split_ifs with h1
      · rcases h1 with ⟨hu, _⟩ | ⟨hu, _⟩
        exacts [hu ▸ ((hvn a).mpr (.inl rfl)).symm, hu ▸ ((hvn b).mpr (.inr rfl)).symm]
      · exact hw.elim id fun h ↦ absurd (by
          rw [Sym2.eq_iff] at h; rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp [hx, hy]) h1
    · dsimp only [f] at heq; split_ifs at heq with h1 h2
      · rcases h1 with ⟨hua, hw1⟩ | ⟨hub, hw1⟩ <;> rcases h2 with ⟨ha', hw2⟩ | ⟨hb', hw2⟩
        exacts [Subtype.ext (hw1.trans hw2.symm), absurd (hua.symm.trans hb') hab,
          absurd (ha'.symm.trans hub) hab, Subtype.ext (hw1.trans hw2.symm)]
      exacts [absurd heq.symm w₂.2, absurd heq w₁.2, Subtype.ext heq]
    · rw [SimpleGraph.mem_neighborFinset] at hz; by_cases hzv : z = v
      · subst hzv; rcases (hvn u.1).mp hz.symm with hua | hub
        exacts [⟨⟨b, hb_ne⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (.inr (by simp [hua])),
            by simp [f, hua]⟩,
          ⟨⟨a, ha_ne⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr
            (.inr (by simp [hub, Sym2.eq_swap])), by simp [f, hub, hab.symm]⟩]
      · refine ⟨⟨z, hzv⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (.inl hz), ?_⟩
        dsimp only [f]; rw [ite_eq_right]; rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        exacts [hnab_adj hz, hnab_adj hz.symm]
  have hdeg_adj : G.adj.Adj a b →
      ∀ (u : W') [Fintype (adj'.neighborSet u)] [Fintype (G.adj.neighborSet u.1)],
        adj'.degree u + (if u.1 = a ∨ u.1 = b then 1 else 0) = G.adj.degree u.1 :=
      fun hadj_ab u _ _ ↦ by
    have hmem_v : v ∈ G.adj.neighborFinset u.1 ↔ u.1 = a ∨ u.1 = b := by
      rw [SimpleGraph.mem_neighborFinset, adj_comm]; exact hvn u.1
    have hbij : adj'.degree u = ((G.adj.neighborFinset u.1).erase v).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
        fun z hz ↦ ?_
      · rw [SimpleGraph.mem_neighborFinset] at hw
        refine Finset.mem_erase.mpr ⟨w.2, (SimpleGraph.mem_neighborFinset _ _ _).mpr ?_⟩
        exact hw.elim id fun h2 ↦ by
          rw [Sym2.eq_iff] at h2; rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [hadj_ab, hadj_ab.symm]
      · obtain ⟨hzv, hza⟩ := Finset.mem_erase.mp hz; rw [SimpleGraph.mem_neighborFinset] at hza
        exact ⟨⟨z, hzv⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr (.inl hza), rfl⟩
    rw [hbij, ← SimpleGraph.card_neighborFinset_eq_degree]
    by_cases hu : u.1 = a ∨ u.1 = b
    exacts [by rw [ite_eq_left hu, Finset.card_erase_add_one (hmem_v.mpr hu)],
      by rw [ite_eq_right hu, add_zero, Finset.erase_eq_of_notMem (mt hmem_v.mp hu)]]
  have hdeg' : ∀ (u : W') [Fintype (adj'.neighborSet u)] [Fintype (G.adj.neighborSet u.1)],
      (G.adj.Adj a b ∧ (u.1 = a ∨ u.1 = b) ∧ adj'.degree u = 2 ∧ G.leafLab u.1 = 0) ∨
        adj'.degree u = G.adj.degree u.1 := fun u _ _ ↦ by
    by_cases hnab : G.adj.Adj a b
    · by_cases huab : u.1 = a ∨ u.1 = b
      · have heq := hdeg_adj hnab u; rw [ite_eq_left huab] at heq
        have hd3 : G.adj.degree u.1 = 3 := by
          rcases huab with hua | hub
          · convert no_deg2_adjacent_neighbors G hv0 hvn hab hnab
          · convert no_deg2_adjacent_neighbors G hv0 (fun w ↦ by rw [hvn w, or_comm])
              hab.symm hnab.symm
        have hlab0 : G.leafLab u.1 = 0 := by_contra fun hne ↦ by
          have := (G.leaf_iff_degree_one u.1).mp hne; omega
        exact .inl ⟨hnab, huab, by omega, hlab0⟩
      · have heq := hdeg_adj hnab u; rw [ite_eq_right huab, add_zero] at heq; exact .inr heq
    · exact .inr (hdeg_nonadj hnab u)
  have hconn' : adj'.Connected := by
    have : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp <| by
      have : 2 < Fintype.card W := by rw [← hvdeg]; convert G.adj.degree_lt_card_verts v
      omega
    obtain ⟨x₀, hx₀⟩ := exists_ne v
    refine SimpleGraph.Connected.mk (nonempty := ⟨⟨x₀, hx₀⟩⟩) fun u w ↦ ?_
    obtain ⟨p, hp⟩ := (G.connected u.1 w.1).exists_isPath
    exact (suppressWalk p.length p rfl hp u.2 w.2).choose.reachable
  let G' : SemiUnrooted n W' :=
    { adj := adj', leafLab := fun u ↦ G.leafLab u.1, connected := hconn'
      leaf_iff_degree_one := fun u _ ↦ by
        rcases hdeg' u with ⟨_, _, hd2, hlab0⟩ | heq
        exacts [by rw [hd2]; simp [hlab0], by rw [heq]; exact G.leaf_iff_degree_one u.1]
      internal_deg := fun u _ hu ↦ by
        rcases hdeg' u with ⟨_, _, hd2, _⟩ | heq
        exacts [.inl hd2, by rw [heq]; exact G.internal_deg u.1 hu]
      leafLab_le := fun u ↦ G.leafLab_le u.1
      existsUnique_leafLab := fun k hk1 hkn ↦ by
        obtain ⟨w, hw, huniq⟩ := G.existsUnique_leafLab k hk1 hkn
        exact ⟨⟨w, fun h ↦ by rw [h, hv0] at hw; omega⟩, hw, fun u hu ↦ Subtype.ext (huniq u.1 hu)⟩
      leafConnecting := fun e he ↦ Sym2.inductionOn e (fun u₁ u₂ (hadj' : adj'.Adj u₁ u₂) ↦ by
        let e₀ : Sym2 W := if s(u₁.1, u₂.1) = s(a, b) then s(a, v) else s(u₁.1, u₂.1)
        have he₀ : e₀ ∈ G.adj.edgeSet := by
          dsimp only [e₀]; split_ifs with hpair
          exacts [((hvn a).mpr (.inl rfl)).symm, hadj'.resolve_right hpair]
        obtain ⟨x, y, hx, hy, p, hp, hep⟩ := G.leafConnecting e₀ he₀
        have hxv : x ≠ v := fun h ↦ hx (h ▸ hv0); have hyv : y ≠ v := fun h ↦ hy (h ▸ hv0)
        obtain ⟨q, hsupp, hold, hnew⟩ := suppressWalk p.length p rfl hp hxv hyv
        refine ⟨⟨x, hxv⟩, ⟨y, hyv⟩, hx, hy, q,
          by rw [Walk.isPath_def, hsupp]; exact hnodup_drop hp.support_nodup, ?_⟩
        dsimp only [e₀] at hep; split_ifs at hep with hpair
        · have he_eq : s(u₁, u₂) = s(⟨a, ha_ne⟩, ⟨b, hb_ne⟩) :=
            Sym2.map.injective Subtype.coe_injective (by simpa using hpair)
          exact he_eq ▸ hnew hep
        · exact hold u₁ u₂ hep) he }
  have hret_le_aux : #adj'.edgeFinset + 1 - Fintype.card W' ≤
      #G.adj.edgeFinset + 1 - Fintype.card W := by
    have hsum_G := SimpleGraph.sum_degrees_eq_twice_card_edges G.adj
    have hsum_G' := SimpleGraph.sum_degrees_eq_twice_card_edges adj'
    have hpos_W : 0 < Fintype.card W := Fintype.card_pos_iff.mpr G.connected.nonempty
    have hcard_W : Fintype.card W' + 1 = Fintype.card W := by
      have h := Fintype.card_subtype_compl (fun w : W ↦ w = v); rw [Fintype.card_subtype_eq v] at h
      have := (by convert rfl : Fintype.card W' = Fintype.card {w : W // ¬ w = v}); omega
    have hsum_split : (∑ w : W, G.adj.degree w) = 2 + ∑ u : W', G.adj.degree u.1 := by
      rw [← Finset.add_sum_erase Finset.univ (fun w ↦ G.adj.degree w) (Finset.mem_univ v)]; congr 1
      · convert hvdeg
      · exact (Finset.sum_bij (s := (Finset.univ : Finset W')) (fun u _ ↦ u.1)
          (fun u _ ↦ Finset.mem_erase.mpr ⟨u.2, Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
          (fun w hw ↦ ⟨⟨w, (Finset.mem_erase.mp hw).1⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)).symm
    by_cases hnab : G.adj.Adj a b
    · have hsum_le : ∑ u : W', adj'.degree u + 2 = ∑ u : W', G.adj.degree u.1 := by
        let s2 : Finset W' := {⟨a, ha_ne⟩, ⟨b, hb_ne⟩}
        have hsum := Finset.sum_congr rfl fun (u : W') (_ : u ∈ Finset.univ) ↦ show
            adj'.degree u + (if u ∈ s2 then 1 else 0) = G.adj.degree u.1 from by
          have hu_mem : u ∈ s2 ↔ u.1 = a ∨ u.1 = b := by simp [s2, W', Subtype.ext_iff]
          by_cases hu : u.1 = a ∨ u.1 = b
          exacts [by rw [ite_eq_left (hu_mem.mpr hu)]; simpa [hu] using hdeg_adj hnab u,
            by rw [ite_eq_right (mt hu_mem.mp hu)]; simpa [hu] using hdeg_adj hnab u]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, smul_eq_mul, mul_one] at hsum
        rwa [Finset.card_pair (fun h ↦ hab (congrArg Subtype.val h))] at hsum
      omega
    · have := Finset.sum_congr rfl fun u (_ : u ∈ Finset.univ) ↦ hdeg_nonadj hnab u; omega
  refine ⟨G', by intro _ _; convert hret_le_aux,
      fun T ⟨ι, mid, hinj, hlab, hch, hnd, hsymm, hmid, hdisj⟩ ↦ ?_⟩
  have hv_not : ∀ w, ι w ≠ v := fun w heq ↦ by
    by_cases hw : T.leafLab w = 0
    · have h3 := three_le_degree_of_displays G.adj T ι mid hinj hch
        (fun _ _ h z hz ↦ (hmid h z hz).2) hdisj hw
      have h3_v : 3 ≤ G.adj.degree v := by
        calc 3 ≤ G.adj.degree (ι w) := h3
          _ = (Finset.univ.filter fun z ↦ G.adj.Adj (ι w) z).card := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext z; simp
          _ = (Finset.univ.filter fun z ↦ G.adj.Adj v z).card := by rw [heq]
          _ = G.adj.degree v := by
              rw [← SimpleGraph.card_neighborFinset_eq_degree]; congr 1; ext z; simp
      omega
    · exact hw (by have := hlab w; rw [heq, hv0] at this; exact this.symm)
  refine ⟨fun w ↦ ⟨ι w, hv_not w⟩, fun _ _ h ↦ (mid h).filterMap dropV,
    fun _ _ h ↦ hinj (congrArg Subtype.val h), hlab, ?_, ?_, ?_, ?_, ?_⟩
  · intro u₁ u₂ h; let p := walkOfChain (ι u₁) (mid h) (ι u₂) (hch h)
    obtain ⟨q, hsupp, _⟩ := suppressWalk p.length p rfl
      (by rw [Walk.isPath_def, support_walkOfChain]; exact hnd h) (hv_not u₁) (hv_not u₂)
    have hc := q.isChain_adj_support
    rw [hsupp, support_walkOfChain, List.filterMap_append, List.filterMap_cons,
      List.filterMap_cons, List.filterMap_nil] at hc
    simpa only [dropV, dite_eq_right (hv_not u₁), dite_eq_right (hv_not u₂), List.cons_append,
      List.nil_append] using hc
  · intro u₁ u₂ h; simpa only [List.filterMap_append, List.filterMap_cons, List.filterMap_nil,
      dropV, dite_eq_right (hv_not u₁), dite_eq_right (hv_not u₂), List.cons_append,
      List.nil_append] using hnodup_drop (hnd h)
  · intro _ _ h; dsimp only; rw [hsymm h, List.filterMap_reverse]
  · intro _ _ h z hz; obtain ⟨z₀, hz₀, hdz⟩ := List.mem_filterMap.mp hz
    dsimp only [dropV] at hdz; split_ifs at hdz; obtain rfl := Option.some.inj hdz
    exact ⟨(hmid h z₀ hz₀).1, fun ⟨w, hw⟩ ↦ (hmid h z₀ hz₀).2 ⟨w, congrArg Subtype.val hw⟩⟩
  · intro _ _ _ _ h₁ h₂ hne; refine List.disjoint_left.mpr fun z hz₁ hz₂ ↦ ?_
    obtain ⟨z₁, hz₁', hdz₁⟩ := List.mem_filterMap.mp hz₁
    obtain ⟨z₂, hz₂', hdz₂⟩ := List.mem_filterMap.mp hz₂
    dsimp only [dropV] at hdz₁ hdz₂; split_ifs at hdz₁; split_ifs at hdz₂
    obtain rfl : z₁ = z₂ := congrArg Subtype.val (Option.some.inj (hdz₁.trans hdz₂.symm))
    exact List.disjoint_left.mp (hdisj h₁ h₂ hne) hz₁' hz₂'

private lemma exists_raw_leafConnecting_of_semi {n r : ℕ} (hn : 3 ≤ n) :
    ∀ (k : ℕ) (W : Type) [Fintype W] (G : SemiUnrooted n W) [Fintype G.adj.edgeSet],
      Fintype.card W = k → #G.adj.edgeFinset + 1 - Fintype.card W ≤ r →
      ∀ (S : Finset (UnrootedTree n)), (∀ T ∈ S, G.DisplaysRaw T.rep.1) →
      ∃ N' : LeafConnectingNetwork n r, ∀ T ∈ S, N'.Displays T := by
  intro k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro W _ G _ hk hret S hdisp
    classical
    by_cases hdeg2 : ∃ v : W, G.leafLab v = 0 ∧ G.adj.degree v = 2
    · obtain ⟨v, hv0, hvdeg⟩ := hdeg2
      obtain ⟨G', hret', hdisp'⟩ := suppress_step G hv0 (by convert hvdeg)
      have hcard_lt : Fintype.card {w : W // w ≠ v} < k := hk ▸
        Fintype.card_lt_of_injective_of_notMem (Subtype.val : {w : W // w ≠ v} → W)
          Subtype.coe_injective (b := v) fun ⟨⟨_, hne⟩, hx⟩ ↦ hne hx
      exact ih _ hcard_lt {w : W // w ≠ v} G' rfl (hret'.trans hret) S
        fun T hT ↦ hdisp' T.rep.1 (hdisp T hT)
    · push Not at hdeg2
      let Nraw := semiUnrooted_to_raw G fun v _ hv heq ↦ hdeg2 v hv (by convert heq)
      have hret_raw : Nraw.reticCount ≤ r := by
        rw [Nraw.reticCount_eq, ← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card]
        dsimp only [Nraw, semiUnrooted_to_raw]
        rwa [← SimpleGraph.card_edgeSet, ← Nat.card_eq_fintype_card] at hret
      have hlc_raw : Nraw.IsLeafConnecting :=
        (RawUnrootedNetwork.isLeafConnecting_def Nraw).mpr G.leafConnecting
      obtain ⟨N', hN'⟩ := LeafConnectingNetwork.exists_le_retic_displays hn hret_raw
        (LeafConnectingNetwork.ofRaw Nraw rfl hlc_raw)
      refine ⟨N', fun T hT ↦ hN' T ?_⟩
      rw [← UnrootedNetwork.mk_rep T, LeafConnectingNetwork.displays_ofRaw_iff rfl hlc_raw T.rep.2]
      exact (RawUnrootedNetwork.displays_def Nraw T.rep.1).mpr (hdisp T hT)

/-- Every finite set `S` of unrooted binary trees on `n ≥ 3` leaves displayed by an
`r`-reticulation unrooted network `N` is also displayed by a leaf-connecting unrooted network
with `r` reticulations (`main.tex:959-967`). -/
theorem exists_leafConnecting_displays_of_unrootedNetwork {n r : ℕ} (hn : 3 ≤ n)
    (S : Finset (UnrootedTree n)) (N : UnrootedNetwork n r)
    (hdisp : ∀ T ∈ S, N.Displays T) :
    ∃ N' : LeafConnectingNetwork n r, ∀ T ∈ S, N'.Displays T := by
  classical
  by_cases hS : S.Nonempty
  · let V := Fin (2 * n + 2 * r - 2); let N₀ := N.rep.1
    let ex := fun T (hT : T ∈ S) ↦ (RawUnrootedNetwork.displays_def N₀ T.rep.1).mp
      ((UnrootedNetwork.displays_rep_iff N T).mp (hdisp T hT))
    let ι : ∀ T ∈ S, _ → V := fun T hT ↦ Classical.choose (ex T hT)
    let mid : ∀ (T : UnrootedTree n) (hT : T ∈ S) ⦃u v⦄, T.rep.1.adj.Adj u v → List V :=
      fun T hT ↦ Classical.choose (Classical.choose_spec (ex T hT))
    have hspec : ∀ {T} (hT : T ∈ S), Function.Injective (ι T hT) ∧
        (∀ w, N₀.leafLab (ι T hT w) = T.rep.1.leafLab w) ∧
        (∀ ⦃u v⦄ (h : T.rep.1.adj.Adj u v),
          (ι T hT u :: mid T hT h ++ [ι T hT v]).IsChain N₀.adj.Adj) ∧
        (∀ ⦃u v⦄ (h : T.rep.1.adj.Adj u v), (ι T hT u :: mid T hT h ++ [ι T hT v]).Nodup) ∧
        (∀ ⦃u v⦄ (h : T.rep.1.adj.Adj u v), mid T hT h.symm = (mid T hT h).reverse) ∧
        (∀ ⦃u v⦄ (h : T.rep.1.adj.Adj u v) (z : V),
          z ∈ mid T hT h → N₀.leafLab z = 0 ∧ z ∉ Set.range (ι T hT)) ∧
        (∀ ⦃u₁ v₁ u₂ v₂⦄ (h₁ : T.rep.1.adj.Adj u₁ v₁) (h₂ : T.rep.1.adj.Adj u₂ v₂),
          s(u₁, v₁) ≠ s(u₂, v₂) → (mid T hT h₁).Disjoint (mid T hT h₂)) :=
      fun hT ↦ Classical.choose_spec (Classical.choose_spec (ex _ hT))
    let usedG : SimpleGraph V :=
      { Adj := fun u v ↦ N₀.adj.Adj u v ∧ ∃ (T : UnrootedTree n) (hT : T ∈ S) (a b : _)
          (h : T.rep.1.adj.Adj a b),
          s(u, v) ∈ (walkOfChain (ι T hT a) (mid T hT h) (ι T hT b) ((hspec hT).2.2.1 h)).edges
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by simpa [Sym2.eq_swap] using h.2⟩⟩
        loopless := ⟨fun _ h ↦ N₀.adj.loopless.irrefl _ h.1⟩ }
    let V₀ := {v : V // ∃ u, usedG.Adj v u}
    let G₀ : SimpleGraph V₀ := usedG.induce {v : V | ∃ u, usedG.Adj v u}
    have hmem_edge : ∀ {T} (hT : T ∈ S) {u v} (h : T.rep.1.adj.Adj u v),
        (ι T hT u :: mid T hT h ++ [ι T hT v]).IsChain usedG.Adj := fun {T} hT u v h ↦ by
      let p₀ := walkOfChain (ι T hT u) (mid T hT h) (ι T hT v) ((hspec hT).2.2.1 h)
      have hc := (liftWalk p₀ (H := usedG)
        fun _ _ hadj he ↦ ⟨hadj, T, hT, u, v, h, he⟩).isChain_adj_support
      rwa [support_liftWalk, support_walkOfChain] at hc
    have hmem_of_chain : ∀ {T} (hT : T ∈ S) {u v} (h : T.rep.1.adj.Adj u v),
        ∀ z ∈ ι T hT u :: mid T hT h ++ [ι T hT v], ∃ w, usedG.Adj z w := fun {T} hT u v h z hz ↦ by
      let p₀ := walkOfChain (ι T hT u) (mid T hT h) (ι T hT v) ((hspec hT).2.2.1 h)
      obtain ⟨w, hw⟩ := exists_adj_mem_edges_of_mem_support p₀
        (fun hn ↦ h.ne ((hspec hT).1 (Walk.Nil.eq hn))) (by rw [support_walkOfChain]; exact hz)
      exact ⟨w, p₀.adj_of_mem_edges hw, T, hT, u, v, h, hw⟩
    have hι_mem : ∀ {T} (hT : T ∈ S) w, ∃ u, usedG.Adj (ι T hT w) u := fun {T} hT w ↦ by
      obtain ⟨w', hw'⟩ := (T.rep.1.adj.degree_pos_iff_exists_adj w).mp
        (by have := T.rep.1.degree_eq_one_or_three w; omega : 0 < T.rep.1.adj.degree w)
      exact hmem_of_chain hT hw' (ι T hT w) (by simp)
    have hmem_leaf : ∀ x : V, N₀.leafLab x ≠ 0 → ∃ u, usedG.Adj x u := fun x hx ↦ by
      obtain ⟨T₀, hT₀⟩ := hS
      obtain ⟨w, hw, -⟩ := T₀.rep.1.existsUnique_leafLab (N₀.leafLab x)
        (Nat.pos_of_ne_zero hx) (N₀.leafLab_le x)
      have hιw : ι T₀ hT₀ w = x := N₀.leaf_eq_of_leafLab_eq
        (by rw [(hspec hT₀).2.1 w, hw]; exact hx) (by rw [(hspec hT₀).2.1 w, hw])
      rw [← hιw]; exact hι_mem hT₀ w
    let ι' : ∀ T (hT : T ∈ S), _ → V₀ := fun T hT w ↦ ⟨ι T hT w, hι_mem hT w⟩
    let mid' : ∀ T (hT : T ∈ S) ⦃u v⦄, T.rep.1.adj.Adj u v → List V₀ := fun T hT u v h ↦
      (mid T hT h).attach.map fun z ↦ ⟨z.1, hmem_of_chain hT h z.1 (by simp [z.2])⟩
    have hmap_mid : ∀ {T} (hT : T ∈ S) ⦃u v⦄ (h : T.rep.1.adj.Adj u v),
        (mid' T hT h).map Subtype.val = mid T hT h := fun hT u v h ↦ by simp [mid', List.map_map]
    have hch' : ∀ {T} (hT : T ∈ S) ⦃u v⦄ (h : T.rep.1.adj.Adj u v),
        (ι' T hT u :: mid' T hT h ++ [ι' T hT v]).IsChain G₀.Adj := fun {T} hT u v h ↦
      isChain_of_map (f := Subtype.val) (r := usedG.Adj) <| by
        rw [List.map_append, List.map_cons, List.map_singleton, hmap_mid hT h]; exact hmem_edge hT h
    have hnd' : ∀ {T} (hT : T ∈ S) ⦃u v⦄ (h : T.rep.1.adj.Adj u v),
        (ι' T hT u :: mid' T hT h ++ [ι' T hT v]).Nodup := fun {T} hT u v h ↦
      List.Nodup.of_map Subtype.val (by simpa [ι', hmap_mid hT h] using (hspec hT).2.2.2.1 h)
    have hsymm' : ∀ {T} (hT : T ∈ S) ⦃u v⦄ (h : T.rep.1.adj.Adj u v),
        mid' T hT h.symm = (mid' T hT h).reverse := fun {T} hT u v h ↦
      List.map_injective_iff.mpr Subtype.coe_injective <| by
        rw [List.map_reverse, hmap_mid hT, hmap_mid hT, (hspec hT).2.2.2.2.1 h]
    have hmid' : ∀ {T} (hT : T ∈ S) ⦃u v⦄ (h : T.rep.1.adj.Adj u v) (z : V₀),
        z ∈ mid' T hT h → N₀.leafLab z.1 = 0 ∧ z ∉ Set.range (ι' T hT) := fun {T} hT u v h z hz ↦ by
      obtain ⟨hl0, hnr⟩ := (hspec hT).2.2.2.2.2.1 h z.1
        (hmap_mid hT h ▸ List.mem_map_of_mem (f := Subtype.val) hz)
      exact ⟨hl0, fun ⟨w, hw⟩ ↦ hnr ⟨w, congrArg Subtype.val hw⟩⟩
    have hdisj' : ∀ {T} (hT : T ∈ S) ⦃u₁ v₁ u₂ v₂⦄ (h₁ : T.rep.1.adj.Adj u₁ v₁)
        (h₂ : T.rep.1.adj.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → (mid' T hT h₁).Disjoint (mid' T hT h₂) :=
      fun {T} hT _ _ _ _ h₁ h₂ hne ↦ List.disjoint_left.mpr fun z hz₁ hz₂ ↦
        List.disjoint_left.mp ((hspec hT).2.2.2.2.2.2 h₁ h₂ hne)
          (hmap_mid hT h₁ ▸ List.mem_map_of_mem (f := Subtype.val) hz₁)
          (hmap_mid hT h₂ ▸ List.mem_map_of_mem (f := Subtype.val) hz₂)
    have walk_coe_edges : ∀ {T} (hT : T ∈ S) {u v} (h : T.rep.1.adj.Adj u v) (x₁ x₂ : V₀),
        s(x₁.1, x₂.1) ∈
          (walkOfChain (ι T hT u) (mid T hT h) (ι T hT v) ((hspec hT).2.2.1 h)).edges →
        s(x₁, x₂) ∈ (walkOfChain (ι' T hT u) (mid' T hT h) (ι' T hT v) (hch' hT h)).edges := by
      intro T hT u v h x₁ x₂ hex
      let p₀ := walkOfChain (ι' T hT u) (mid' T hT h) (ι' T hT v) (hch' hT h)
      have hmp : p₀.map (⟨Subtype.val, fun hadj ↦ hadj.1⟩ : G₀ →g N₀.adj) =
          walkOfChain (ι T hT u) (mid T hT h) (ι T hT v) ((hspec hT).2.2.1 h) :=
        Walk.ext_support <| by
          rw [Walk.support_map, support_walkOfChain _ _ _ (hch' hT h),
            support_walkOfChain _ _ _ ((hspec hT).2.2.1 h), List.map_append, List.map_cons,
            List.map_singleton]
          exact congrArg (fun m ↦ ι T hT u :: m ++ [ι T hT v]) (hmap_mid hT h)
      rw [← hmp, Walk.edges_map, List.mem_map] at hex; obtain ⟨e, he, heq⟩ := hex
      rwa [← (Sym2.map.injective Subtype.coe_injective (by rw [Sym2.map_mk]; exact heq) :
        e = s(x₁, x₂))]
    have hconn0 : G₀.Connected := by
      obtain ⟨ℓ₁, hℓ₁, -⟩ := N₀.existsUnique_leafLab 1 (by omega) (by omega)
      have hℓ₁_mem := hmem_leaf ℓ₁ (by omega)
      refine SimpleGraph.Connected.mk (nonempty := ⟨⟨ℓ₁, hℓ₁_mem⟩⟩) fun v₁ v₂ ↦ ?_
      have reach_one : ∀ v : V₀, G₀.Reachable v ⟨ℓ₁, hℓ₁_mem⟩ := fun v ↦ by
        obtain ⟨u, hu⟩ := v.2; obtain ⟨_, T, hT, x, y, hxy, hadj⟩ := id hu
        obtain ⟨w₁, hw₁, -⟩ := T.rep.1.existsUnique_leafLab 1 (by omega) (by omega)
        have hιw₁ : ι' T hT w₁ = ⟨ℓ₁, hℓ₁_mem⟩ := Subtype.ext <| N₀.leaf_eq_of_leafLab_eq
          (by rw [(hspec hT).2.1 w₁, hw₁]; omega) (by rw [(hspec hT).2.1 w₁, hw₁, hℓ₁])
        obtain ⟨q, hq⟩ := (T.rep.1.connected x w₁).exists_isPath
        obtain ⟨p₁, -⟩ := lift_path_of_displays G₀ T.rep.1 (ι' T hT) (mid' T hT)
          (fun _ _ h ↦ (hspec hT).1 (congrArg Subtype.val h)) (hch' hT) (hnd' hT) (hsymm' hT)
          (fun _ _ h z hz ↦ (hmid' hT h z hz).2) (hdisj' hT) q hq
        let p₀ := walkOfChain (ι' T hT x) (mid' T hT hxy) (ι' T hT y) (hch' hT hxy)
        have hv_supp :=
          p₀.fst_mem_support_of_mem_edges (walk_coe_edges hT hxy v ⟨u, v.1, hu.symm⟩ hadj)
        exact ((p₀.takeUntil v hv_supp).reachable.symm).trans (hιw₁ ▸ p₁.reachable)
      exact (reach_one v₁).trans (reach_one v₂).symm
    have hdeg_int : ∀ (v : V₀) [Fintype (G₀.neighborSet v)],
        N₀.leafLab v.1 = 0 → G₀.degree v = 2 ∨ G₀.degree v = 3 := fun v _ hv0 ↦ by
      have hle3 : G₀.degree v ≤ 3 := by
        rw [← N₀.degree_eq_three_of_leafLab_eq_zero hv0,
          ← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ by
          rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1)
          (fun _ _ _ _ h ↦ Subtype.ext h)
      have hge2 : 2 ≤ G₀.degree v := by
        obtain ⟨u, hu⟩ := v.2; obtain ⟨_, T, hT, x, y, hxy, hadj⟩ := id hu
        by_cases hι : ∃ w, ι' T hT w = v
        · obtain ⟨w, rfl⟩ := hι
          have h3 := three_le_degree_of_displays G₀ T.rep.1 (ι' T hT) (mid' T hT)
            (fun _ _ h ↦ (hspec hT).1 (congrArg Subtype.val h)) (hch' hT)
            (fun _ _ h z hz ↦ (hmid' hT h z hz).2) (hdisj' hT)
            (by rw [← (hspec hT).2.1 w]; exact hv0)
          have h3' : 3 ≤ G₀.degree (ι' T hT w) := by convert h3
          omega
        · let p₀ := walkOfChain (ι' T hT x) (mid' T hT hxy) (ι' T hT y) (hch' hT hxy)
          have hp₀ : p₀.IsPath := by rw [Walk.isPath_def, support_walkOfChain]; exact hnd' hT hxy
          have hv_supp :=
            p₀.fst_mem_support_of_mem_edges (walk_coe_edges hT hxy v ⟨u, v.1, hu.symm⟩ hadj)
          convert two_le_degree_of_mem_isPath p₀ hp₀ hv_supp
            (fun h ↦ hι ⟨x, h.symm⟩) (fun h ↦ hι ⟨y, h.symm⟩)
      omega
    let S₀ : SemiUnrooted n V₀ :=
      { adj := G₀, leafLab := fun v ↦ N₀.leafLab v.1, connected := hconn0
        leaf_iff_degree_one := fun v _ ↦ ⟨fun hv ↦ by
          have hle1 : G₀.degree v ≤ 1 := by
            rw [← (N₀.leafLab_ne_zero_iff_degree_eq_one v.1).mp hv,
              ← SimpleGraph.card_neighborFinset_eq_degree,
              ← SimpleGraph.card_neighborFinset_eq_degree]
            exact Finset.card_le_card_of_injOn Subtype.val (fun w hw ↦ by
              rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hw ⊢; exact hw.1)
              (fun _ _ _ _ h ↦ Subtype.ext h)
          obtain ⟨u, hu⟩ := v.2
          have hpos := (G₀.degree_pos_iff_exists_adj v).mpr ⟨⟨u, v.1, hu.symm⟩, hu⟩
          omega, fun hdeg1 ↦ by_contra fun hv0 ↦ by
          rcases hdeg_int v (not_not.mp hv0) with h2 | h3 <;> omega⟩
        internal_deg := fun v _ hv0 ↦ hdeg_int v hv0, leafLab_le := fun v ↦ N₀.leafLab_le v.1
        existsUnique_leafLab := fun k hk1 hkn ↦ by
          obtain ⟨v, hv, huniq⟩ := N₀.existsUnique_leafLab k hk1 hkn
          exact ⟨⟨v, hmem_leaf v (by omega)⟩, hv, fun u hu ↦ Subtype.ext (huniq u.1 hu)⟩
        leafConnecting := fun e he ↦ Sym2.inductionOn e (fun u₁ u₂ hadj ↦ by
          obtain ⟨T, hT, x, y, hxy, hin⟩ := (hadj : usedG.Adj u₁.1 u₂.1).2
          obtain ⟨lx, ly, hlx, hly, q, hq, heq⟩ := ((RawUnrootedNetwork.isLeafConnecting_def _).mp
            (RawUnrootedNetwork.IsLeafConnecting.of_reticCount_eq_zero T.rep.1 T.rep.2))
              s(x, y) hxy
          obtain ⟨p, hp, _, hedges⟩ := lift_path_of_displays G₀ T.rep.1 (ι' T hT) (mid' T hT)
            (fun _ _ h ↦ (hspec hT).1 (congrArg Subtype.val h)) (hch' hT) (hnd' hT) (hsymm' hT)
            (fun _ _ h z hz ↦ (hmid' hT h z hz).2) (hdisj' hT) q hq
          exact ⟨ι' T hT lx, ι' T hT ly, by rw [(hspec hT).2.1 lx]; exact hlx,
            by rw [(hspec hT).2.1 ly]; exact hly, p, hp,
            hedges x y hxy heq s(u₁, u₂) (walk_coe_edges hT hxy u₁ u₂ hin)⟩) he }
    have hret0 : #G₀.edgeFinset + 1 - Fintype.card V₀ ≤ r := by
      obtain ⟨T₀, hT₀_le, hT₀_tree⟩ := hconn0.exists_isTree_le
      let R' : SimpleGraph V :=
        { Adj := fun x y ↦ N₀.adj.Adj x y ∧ (∀ hx : ∃ u, usedG.Adj x u,
            ∀ hy : ∃ u, usedG.Adj y u, G₀.Adj ⟨x, hx⟩ ⟨y, hy⟩ → T₀.Adj ⟨x, hx⟩ ⟨y, hy⟩)
          symm := ⟨fun _ _ ⟨h1, h2⟩ ↦ ⟨h1.symm, fun hy hx hg ↦ (h2 hx hy hg.symm).symm⟩⟩
          loopless := ⟨fun _ ⟨h1, _⟩ ↦ N₀.adj.loopless.irrefl _ h1⟩ }
      have hR'_conn : R'.Connected := SimpleGraph.Connected.mk (nonempty := N₀.connected.nonempty)
        fun x y ↦ by
          obtain ⟨p⟩ := N₀.connected x y; induction p with
          | nil => exact .rfl
          | @cons u v _ huv _ ih =>
            refine .trans ?_ ih; by_cases hr : R'.Adj u v; · exact hr.reachable
            · have hnot : ¬ (∀ hu hy, G₀.Adj ⟨u, hu⟩ ⟨v, hy⟩ → T₀.Adj ⟨u, hu⟩ ⟨v, hy⟩) :=
                fun h ↦ hr ⟨huv, h⟩
              push Not at hnot; obtain ⟨hu, hv, _, _⟩ := hnot
              obtain ⟨tw⟩ := hT₀_tree.connected ⟨u, hu⟩ ⟨v, hv⟩
              have lift_tw : ∀ {a b : V₀}, T₀.Walk a b → R'.Reachable a.1 b.1 := fun q ↦ by
                induction q with
                | nil => exact .rfl
                | @cons _ _ _ ha₁ _ ihq =>
                  exact (Adj.reachable (G := R') ⟨(hT₀_le ha₁).1, fun _ _ _ ↦ ha₁⟩).trans ihq
              exact lift_tw tw
      have hcard_R' : Fintype.card (Fin (2 * n + 2 * r - 2)) ≤ #R'.edgeFinset + 1 := by
        have := hR'_conn.card_vert_le_card_edgeSet_add_one
        rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, SimpleGraph.card_edgeSet] at this
      have hcard_T₀ : #T₀.edgeFinset + 1 = Fintype.card V₀ := hT₀_tree.card_edgeFinset
      have hdiff_le : #(G₀.edgeFinset \ T₀.edgeFinset) ≤ #(N₀.adj.edgeFinset \ R'.edgeFinset) := by
        refine Finset.card_le_card_of_injOn (Sym2.map Subtype.val) ?_
          fun _ _ _ _ h ↦ Sym2.map.injective Subtype.coe_injective h
        intro e he; rw [Finset.mem_coe, Finset.mem_sdiff, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeFinset] at he ⊢
        induction e using Sym2.ind with
        | _ a b => exact ⟨(he.1 : G₀.Adj a b).1, fun hr ↦ he.2 (hr.2 a.2 b.2 he.1)⟩
      have hT₀_sub : T₀.edgeFinset ⊆ G₀.edgeFinset := fun e he ↦ by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact SimpleGraph.edgeSet_mono hT₀_le he
      have hR'_sub : R'.edgeFinset ⊆ N₀.adj.edgeFinset := fun e he ↦ by
        rw [SimpleGraph.mem_edgeFinset] at he ⊢; exact Sym2.inductionOn e (fun _ _ h ↦ h.1) he
      have hle_T := Finset.card_le_card hT₀_sub; have hle_R := Finset.card_le_card hR'_sub
      rw [Finset.card_sdiff_of_subset hT₀_sub, Finset.card_sdiff_of_subset hR'_sub] at hdiff_le
      have hretN := N₀.reticCount_eq; have hretEq : N₀.reticCount = r := N.rep.2; omega
    exact exists_raw_leafConnecting_of_semi hn (Fintype.card V₀) V₀ S₀ rfl (by convert hret0) S
      fun T hT ↦ ⟨ι' T hT, mid' T hT, fun _ _ h ↦ (hspec hT).1 (congrArg Subtype.val h),
        (hspec hT).2.1, hch' hT, hnd' hT, hsymm' hT, hmid' hT, hdisj' hT⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS; subst hS
    obtain ⟨R₀, _⟩ :=
      trivialRootedNetwork_exists (n := n - 1) (t := 1) (by omega) le_rfl ∅ (by simp)
    obtain ⟨N', _⟩ := LeafConnectingNetwork.exists_le_retic_displays hn (Nat.zero_le r)
      ((unrootedTreeEquivRootedTree n (by omega)).symm (cast (by simp) R₀)).toLeafConnecting
    exact ⟨N', fun _ h ↦ (Finset.notMem_empty _ h).elim⟩

end LeafConnectingReduction

end Papers.arxiv_2508_21749
