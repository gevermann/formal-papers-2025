module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carla Ferradini, Victor Gitton, V.
   Vilasini, "Cyclic quantum causal modelling with a graph separation theorem", arXiv:2502.04168
   (v1), https://arxiv.org/abs/2502.04168. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import Papers.arxiv_2502_04168.PSepDefs
/-!
# Acyclic $p$-Separation Equivalence, `maxTeleDigraph` Examples, and Lemma 30

Formalizes Section 5.4 (`\label{sec:examples psep}`, equivalence with $d$-separation on acyclic
graphs and the maximal teleportation graph examples `\label{eq: chain_PS}`) and Appendix B.3
Lemma 30 of `arXiv:2502.04168v1` under standard Lean
axioms.

Source discrepancies (Case 1): Lemma 30 asserts $(V_1 \perp^{p,c} V_2 \mid V_3)_D \iff
(V_1 \perp^p V_2 \mid V_3)_D$ for arbitrary disjoint subsets $V_1, V_2, V_3$ with $V_1, V_2$
nonempty (`gencyclic.tex:2611-2618`). While the forward direction `(\perp^{p,c} \implies \perp^p)`
holds unconditionally (`isPSeparated_of_isClassicalPSeparated`), the converse fails when
$V_3 \neq \emptyset$ because splitting a vertex $v \in V_3$ in $G^{\mathrm{c}}_{\mathrm{tp}}$
replaces $v \to \mathrm{Ch}(v)$ by $R_v \to \mathrm{Ch}(v)$ with $R_v \notin V_3 \cup \mathcal{P}$,
opening unblocked forks through $R_v$ (`not_isClassicalPSeparated_of_isPSeparated_fourVertex` on
`fourVertSplitDigraph`). We prove the sharp repair under `Disjoint {u | ∃ e ∈ E_split, e.1.1 = u}
V₃` (`isClassicalPSeparated_of_isPSeparated_disjoint`) and deduce the unconditional equivalence when
$V_3 = \emptyset$ (`isClassicalPSeparated_empty_iff_isPSeparated_empty`).
-/
public section
namespace Papers.arxiv_2502_04168
open Relation
/-! ### 1. Signed-walk lifting and Section 5.4 acyclic equivalence -/
section AcyclicEquivalence
private lemma isAcyclic_of_nat_rank {V : Type*} {D : Digraph V} (f : V → ℕ)
    (hf : ∀ {a b : V}, D.Adj a b → f a < f b) : D.IsAcyclic := by
  have hlt : ∀ {a b : V}, TransGen D.Adj a b → f a < f b := by
    intro a b hab; induction hab with
    | single h => exact hf h
    | tail _ h ih => exact ih.trans (hf h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)
private def mapSignedWalk {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂} (f : V₁ → V₂)
    (hf : ∀ {x y : V₁}, D₁.Adj x y → D₂.Adj (f x) (f y)) :
    ∀ {u v : V₁}, Digraph.SignedWalk D₁ u v → Digraph.SignedWalk D₂ (f u) (f v)
  | _, _, .nil => .nil
  | _, _, .consFwd h rest => .consFwd (hf h) (mapSignedWalk f hf rest)
  | _, _, .consBwd h rest => .consBwd (hf h) (mapSignedWalk f hf rest)
private lemma isActive_mapSignedWalk {V₁ V₂ : Type*} {D₁ : Digraph V₁} {D₂ : Digraph V₂}
    (f : V₁ → V₂) (hf : ∀ {x y : V₁}, D₁.Adj x y → D₂.Adj (f x) (f y))
    {Z₁ : Set V₁} {Z₂ : Set V₂} (hZ : ∀ x : V₁, f x ∈ Z₂ ↔ x ∈ Z₁) :
    ∀ {u v : V₁} {w : Digraph.SignedWalk D₁ u v},
      w.IsActive Z₁ → (mapSignedWalk f hf w).IsActive Z₂ := by
  intro u v w
  induction w using Digraph.SignedWalk.IsActive.induct with
  | case1 => intro hw; exact mt (hZ _).mp hw
  | case2 => intro hw; exact ⟨mt (hZ _).mp hw.1, mt (hZ _).mp hw.2⟩
  | case3 _ _ _ _ _ _ _ ih => intro hw; exact ⟨mt (hZ _).mp hw.1, ih hw.2⟩
  | case4 _ _ _ _ _ _ _ ih =>
    intro hw; refine ⟨mt (hZ _).mp hw.1, ?_, ih hw.2.2⟩
    obtain ⟨z, hz, hmz⟩ := hw.2.1
    refine ⟨f z, (hZ z).mpr hz, ?_⟩
    clear hz; induction hmz with
    | refl => exact .refl
    | tail _ h ih_rt => exact ih_rt.tail (hf h)
  | case5 _ _ _ _ _ ih => intro hw; exact ⟨mt (hZ _).mp hw.1, ih hw.2⟩
private def IsActiveDropStart {W : Type*} {D : Digraph W} (Z : Set W) :
    ∀ {u v : W}, Digraph.SignedWalk D u v → Prop
  | _, _, .nil => True
  | _, v, .consFwd _ .nil => v ∉ Z
  | _, _, .consFwd _ (.consFwd h₂ r) => (Digraph.SignedWalk.consFwd h₂ r).IsActive Z
  | _, _, @Digraph.SignedWalk.consFwd _ _ _ m _ _ (.consBwd _ r) =>
      m ∈ D.ancestorSet Z ∧ r.IsActive Z
  | _, _, .consBwd _ r => r.IsActive Z
private lemma isActive_iff_notMem_and_isActiveDropStart {W : Type*} {D : Digraph W} {Z : Set W} :
    ∀ {u v : W} (w : Digraph.SignedWalk D u v), w.IsActive Z ↔ u ∉ Z ∧ IsActiveDropStart Z w
  | _, _, .nil => by simp [IsActiveDropStart]
  | _, _, .consFwd _ .nil => by simp [IsActiveDropStart]
  | _, _, .consFwd _ (.consFwd _ _) => by simp [IsActiveDropStart]
  | _, _, .consFwd _ (.consBwd _ _) => by simp [IsActiveDropStart]
  | _, _, .consBwd _ _ => by simp [IsActiveDropStart]
private def StartsBwd {W : Type*} {D : Digraph W} :
    ∀ {u v : W}, Digraph.SignedWalk D u v → Prop
  | _, _, .consBwd _ _ => True
  | _, _, _ => False
private noncomputable def zigZag {V : Type*} {G : Digraph V} (E_split : Set G.arcSet)
    {u w : V} (h : G.Adj u w) :
    Digraph.SignedWalk (teleDigraph G E_split) (.orig u) (.orig w) :=
  @dite _ (⟨(u, w), h⟩ ∈ E_split) (Classical.propDecidable _)
    (fun he ↦
      let e : E_split := ⟨⟨(u, w), h⟩, he⟩
      .consFwd ((teleDigraph_adj_orig_post u e).mpr rfl)
        (.consBwd ((teleDigraph_adj_pre_post e e).mpr rfl)
          (.consFwd ((teleDigraph_adj_pre_orig e w).mpr rfl) .nil)))
    (fun hne ↦ .consFwd ((teleDigraph_adj_orig_orig u w).mpr ⟨h, hne⟩) .nil)
private lemma isActiveDropStart_zigZag_append {V : Type*} {G : Digraph V}
    {E_split : Set G.arcSet} {V₃ : Set V} {x y : V} (h : G.Adj x y)
    {t : TeleVertex E_split} {r : Digraph.SignedWalk (teleDigraph G E_split) (.orig y) t}
    (hr : IsActiveDropStart (TeleVertex.orig '' V₃ ∪ postSet E_split) r)
    (hy : (StartsBwd r → .orig y ∈ (teleDigraph G E_split).ancestorSet
          (TeleVertex.orig '' V₃ ∪ postSet E_split)) ∧
        (¬ StartsBwd r → .orig y ∉ TeleVertex.orig '' V₃ ∪ postSet E_split)) :
    IsActiveDropStart (TeleVertex.orig '' V₃ ∪ postSet E_split) ((zigZag E_split h).append r) ∧
      ¬ StartsBwd ((zigZag E_split h).append r) := by
  let Zq : Set (TeleVertex E_split) := TeleVertex.orig '' V₃ ∪ postSet E_split
  by_cases he : ⟨(x, y), h⟩ ∈ E_split
  · rw [zigZag, dite_eq_left he]
    have hpost : TeleVertex.post ⟨⟨(x, y), h⟩, he⟩ ∈ (teleDigraph G E_split).ancestorSet Zq :=
      Digraph.subset_ancestorSet _ _ (.inr (post_mem_postSet _))
    have hpre : TeleVertex.pre ⟨⟨(x, y), h⟩, he⟩ ∉ Zq := by simp [Zq]
    cases r with
    | nil =>
      exact ⟨⟨hpost, hpre, hy.2 (by simp [StartsBwd])⟩, by simp [StartsBwd]⟩
    | consFwd _ _ =>
      have hr' := (isActive_iff_notMem_and_isActiveDropStart _).mpr ⟨hy.2 (by simp [StartsBwd]), hr⟩
      exact ⟨⟨hpost, hpre, hr'⟩, by simp [StartsBwd]⟩
    | consBwd _ _ =>
      exact ⟨⟨hpost, hpre, hy.1 (by simp [StartsBwd]), hr⟩, by simp [StartsBwd]⟩
  · rw [zigZag, dite_eq_right he]
    cases r with
    | nil => exact ⟨hy.2 (by simp [StartsBwd]), by simp [StartsBwd]⟩
    | consFwd _ _ =>
      exact ⟨(isActive_iff_notMem_and_isActiveDropStart _).mpr
        ⟨hy.2 (by simp [StartsBwd]), hr⟩, by simp [StartsBwd]⟩
    | consBwd _ _ => exact ⟨⟨hy.1 (by simp [StartsBwd]), hr⟩, by simp [StartsBwd]⟩
private lemma isActiveDropStart_zigZagRev_append {V : Type*} {G : Digraph V}
    {E_split : Set G.arcSet} {V₃ : Set V} {x y : V} (h : G.Adj x y)
    {t : TeleVertex E_split} {r : Digraph.SignedWalk (teleDigraph G E_split) (.orig x) t}
    (hr : IsActiveDropStart (TeleVertex.orig '' V₃ ∪ postSet E_split) r)
    (hx : .orig x ∉ TeleVertex.orig '' V₃ ∪ postSet E_split) :
    IsActiveDropStart (TeleVertex.orig '' V₃ ∪ postSet E_split)
      ((zigZag E_split h).reverse.append r) ∧
      StartsBwd ((zigZag E_split h).reverse.append r) := by
  let Zq : Set (TeleVertex E_split) := TeleVertex.orig '' V₃ ∪ postSet E_split
  have hrAct : r.IsActive Zq := (isActive_iff_notMem_and_isActiveDropStart r).mpr ⟨hx, hr⟩
  by_cases he : ⟨(x, y), h⟩ ∈ E_split
  · rw [zigZag, dite_eq_left he]
    have hpost : TeleVertex.post ⟨⟨(x, y), h⟩, he⟩ ∈ (teleDigraph G E_split).ancestorSet Zq :=
      Digraph.subset_ancestorSet _ _ (.inr (post_mem_postSet _))
    refine ⟨?_, by simp [StartsBwd]⟩
    simp only [Digraph.SignedWalk.reverse_consFwd, Digraph.SignedWalk.reverse_consBwd,
      Digraph.SignedWalk.reverse_nil, Digraph.SignedWalk.nil_append,
      Digraph.SignedWalk.consFwd_append, Digraph.SignedWalk.consBwd_append,
      IsActiveDropStart, Digraph.SignedWalk.isActive_consFwd_consBwd]
    exact ⟨by simp, hpost, hrAct⟩
  · rw [zigZag, dite_eq_right he]
    refine ⟨?_, by simp [StartsBwd]⟩
    simpa [IsActiveDropStart] using hrAct
private lemma orig_mem_teleAncestorSet_of_mem_ancestorSet {V : Type*} {G : Digraph V}
    (E_split : Set G.arcSet) {V₃ : Set V} {m : V} (hm : m ∈ G.ancestorSet V₃) :
    .orig m ∈ (teleDigraph G E_split).ancestorSet (TeleVertex.orig '' V₃ ∪ postSet E_split) := by
  obtain ⟨z, hz, hmz⟩ := hm
  induction hmz using ReflTransGen.head_induction_on with
  | refl => exact Digraph.subset_ancestorSet _ _ (.inl ⟨z, hz, rfl⟩)
  | @head a c hac _ ih =>
    by_cases he : (⟨(a, c), hac⟩ : G.arcSet) ∈ E_split
    · exact ⟨.post ⟨_, he⟩, .inr (post_mem_postSet _),
        .single ((teleDigraph_adj_orig_post a ⟨_, he⟩).mpr rfl)⟩
    · obtain ⟨w, hw, hcw⟩ := ih
      exact ⟨w, hw, .head ((teleDigraph_adj_orig_orig a c).mpr ⟨hac, he⟩) hcw⟩
private lemma teleWalk_of_isActive_signedWalk {V : Type*} {G : Digraph V}
    (E_split : Set G.arcSet) {V₃ : Set V} :
    ∀ {u v : V} (w : Digraph.SignedWalk G u v), w.IsActive V₃ →
      ∃ w' : Digraph.SignedWalk (teleDigraph G E_split) (.orig u) (.orig v),
        w'.IsActive (TeleVertex.orig '' V₃ ∪ postSet E_split) ∧
        (∀ {m : V} (h : G.Adj u m) (r : Digraph.SignedWalk G m v),
          w = .consFwd h r → ¬ StartsBwd w') := by
  let Zq : Set (TeleVertex E_split) := TeleVertex.orig '' V₃ ∪ postSet E_split
  intro u v w
  induction w using Digraph.SignedWalk.IsActive.induct with
  | case1 u =>
    intro hu; refine ⟨.nil, ?_, by rintro _ _ _ ⟨⟩⟩
    simpa [Zq] using hu
  | case2 u v h =>
    intro hw
    have hu : .orig u ∉ Zq := by simpa [Zq] using hw.1
    have hv : .orig v ∉ Zq := by simpa [Zq] using hw.2
    obtain ⟨hdrop, hnot⟩ := isActiveDropStart_zigZag_append (E_split := E_split) (V₃ := V₃) h
      (r := .nil) trivial ⟨fun hb ↦ hb.elim, fun _ ↦ hv⟩
    exact ⟨_, (isActive_iff_notMem_and_isActiveDropStart _).mpr ⟨hu, hdrop⟩,
      fun _ _ _ ↦ hnot⟩
  | case3 u _ m h₁ v₂ h₂ r ih =>
    intro hw; obtain ⟨w₂, hw₂, hnot₂⟩ := ih hw.2
    have hu : .orig u ∉ Zq := by simpa [Zq] using hw.1
    have hm : .orig m ∉ Zq := by simpa [Zq] using hw.2.start_notMem
    obtain ⟨hdrop₂, hnot₁⟩ := isActiveDropStart_zigZag_append (E_split := E_split) (V₃ := V₃) h₁
      ((isActive_iff_notMem_and_isActiveDropStart w₂).mp hw₂).2
      ⟨fun hb ↦ ((hnot₂ h₂ r rfl) hb).elim, fun _ ↦ hm⟩
    exact ⟨_, (isActive_iff_notMem_and_isActiveDropStart _).mpr ⟨hu, hdrop₂⟩, fun _ _ _ ↦ hnot₁⟩
  | case4 u _ m h₁ v₂ h₂ r ih =>
    intro hw; obtain ⟨r', hr', _⟩ := ih hw.2.2
    have hu : .orig u ∉ Zq := by simpa [Zq] using hw.1
    have hv₂ : .orig v₂ ∉ Zq := by simpa [Zq] using hw.2.2.start_notMem
    have hm : .orig m ∈ (teleDigraph G E_split).ancestorSet Zq :=
      orig_mem_teleAncestorSet_of_mem_ancestorSet E_split hw.2.1
    obtain ⟨hdrop₂, hsb₂⟩ := isActiveDropStart_zigZagRev_append (E_split := E_split) (V₃ := V₃) h₂
      ((isActive_iff_notMem_and_isActiveDropStart r').mp hr').2 hv₂
    obtain ⟨hdrop₁, hnot₁⟩ := isActiveDropStart_zigZag_append (E_split := E_split) (V₃ := V₃) h₁
      hdrop₂ ⟨fun _ ↦ hm, fun hnot ↦ (hnot hsb₂).elim⟩
    exact ⟨_, (isActive_iff_notMem_and_isActiveDropStart _).mpr ⟨hu, hdrop₁⟩, fun _ _ _ ↦ hnot₁⟩
  | case5 u _ m h₁ _ ih =>
    intro hw; obtain ⟨r', hr', _⟩ := ih hw.2
    have hu : .orig u ∉ Zq := by simpa [Zq] using hw.1
    have hm : .orig m ∉ Zq := by simpa [Zq] using hw.2.start_notMem
    obtain ⟨hdrop, _⟩ := isActiveDropStart_zigZagRev_append (E_split := E_split) (V₃ := V₃) h₁
      ((isActive_iff_notMem_and_isActiveDropStart r').mp hr').2 hm
    exact ⟨_, (isActive_iff_notMem_and_isActiveDropStart _).mpr ⟨hu, hdrop⟩, by rintro _ _ _ ⟨⟩⟩
/-- For every split arc set `E_split`, $d$-separation in `teleDigraph G E_split` relative to
`orig '' V₃ ∪ postSet E_split` implies $d$-separation in `G` relative to `V₃`
(`gencyclic.tex:1250`). -/
theorem isDSeparated_of_teleDigraph_isDSeparated {V : Type*} {G : Digraph V}
    (E_split : Set G.arcSet) {V₁ V₂ V₃ : Set V}
    (hsep : (teleDigraph G E_split).IsDSeparated (TeleVertex.orig '' V₁)
      (TeleVertex.orig '' V₂) (TeleVertex.orig '' V₃ ∪ postSet E_split)) :
    G.IsDSeparated V₁ V₂ V₃ := by
  rintro ⟨a, ha, b, hb, w, hw⟩
  obtain ⟨w', hw', _⟩ := teleWalk_of_isActive_signedWalk E_split w hw
  exact hsep ⟨.orig a, ⟨a, ha, rfl⟩, .orig b, ⟨b, hb, rfl⟩, w', hw'⟩
/-- Every $p$-separation relation in `G` implies the corresponding $d$-separation relation in `G`
(`gencyclic.tex:1250`). -/
theorem isDSeparated_of_isPSeparated {V : Type*} {G : Digraph V} {V₁ V₂ V₃ : Set V}
    (h : IsPSeparated G V₁ V₂ V₃) : G.IsDSeparated V₁ V₂ V₃ :=
  let ⟨E_split, _, hsep⟩ := h; isDSeparated_of_teleDigraph_isDSeparated E_split hsep
private def projEmpty {V : Type*} {G : Digraph V} :
    TeleVertex (∅ : Set G.arcSet) → V
  | .orig v => v
  | .pre e => False.elim e.2
  | .post e => False.elim e.2
/-- On any acyclic digraph `G`, $d$-separation implies $p$-separation by taking `E_split = ∅`
(`gencyclic.tex:1249-1250`). -/
theorem isPSeparated_of_isDSeparated_of_isAcyclic {V : Type*} {G : Digraph V} (hG : G.IsAcyclic)
    {V₁ V₂ V₃ : Set V} (hsep : G.IsDSeparated V₁ V₂ V₃) : IsPSeparated G V₁ V₂ V₃ := by
  refine ⟨∅, IsAcyclic.isValidSplitSet_empty hG, ?_⟩
  rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, w, hw⟩
  have hadj : ∀ {p q : TeleVertex (∅ : Set G.arcSet)},
      (teleDigraph G ∅).Adj p q → G.Adj (projEmpty p) (projEmpty q) := by
    intro p q hpq; cases p with
    | orig u =>
      cases q with
      | orig v => exact hpq.1
      | pre e | post e => exact e.2.elim
    | pre e | post e => exact e.2.elim
  have hZ : ∀ p : TeleVertex (∅ : Set G.arcSet),
      projEmpty p ∈ V₃ ↔ p ∈ TeleVertex.orig '' V₃ ∪ postSet (∅ : Set G.arcSet) := by
    intro p; cases p with
    | orig v => simp [projEmpty]
    | pre e | post e => exact e.2.elim
  exact hsep ⟨a, ha, b, hb, mapSignedWalk projEmpty hadj w,
    isActive_mapSignedWalk projEmpty hadj hZ hw⟩
/-- **Section 5.4 Acyclic Equivalence** (`gencyclic.tex:1249-1251`): for any acyclic digraph `G`,
$p$-separation coincides with $d$-separation. -/
theorem isPSeparated_iff_isDSeparated_of_isAcyclic {V : Type*} {G : Digraph V} (hG : G.IsAcyclic)
    (V₁ V₂ V₃ : Set V) : IsPSeparated G V₁ V₂ V₃ ↔ G.IsDSeparated V₁ V₂ V₃ :=
  ⟨isDSeparated_of_isPSeparated, isPSeparated_of_isDSeparated_of_isAcyclic hG⟩
end AcyclicEquivalence
/-! ### 2. Section 5.4 `maxTeleDigraph` examples -/
section MaxTeleExamples
private lemma walk_hits_of_closed {V : Type*} {G : SimpleGraph V} {Z : Set V} (L : V → Prop)
    {a b : V} (p : G.Walk a b) (ha : L a) (hb : ¬ L b)
    (hstep : ∀ {u v : V}, G.Adj u v → L u → u ∉ Z → L v ∨ v ∈ Z) :
    ∃ v ∈ p.support, v ∈ Z := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u v _ huv rest ih =>
    by_cases hu : u ∈ Z
    · exact ⟨u, SimpleGraph.Walk.start_mem_support _, hu⟩
    · rcases hstep huv ha hu with hv | hv
      · obtain ⟨x, hx, hxZ⟩ := ih hv hb; exact ⟨x, List.mem_cons_of_mem _ hx, hxZ⟩
      · exact ⟨v, List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support _), hv⟩
private lemma maxTeleDigraph_adj_iff {V : Type*} {D : Digraph V}
    {x y : TeleVertex (Set.univ : Set D.arcSet)} :
    (maxTeleDigraph D).Adj x y ↔ (teleDigraph D Set.univ).Adj x y := by
  rw [maxTeleDigraph_def]
private lemma isDSeparated_maxTele_zero_two_of_closed {D : Digraph (Fin 3)}
    (Z : Set (TeleVertex (Set.univ : Set D.arcSet)))
    (L : (maxTeleDigraph D).ancestorSet ({.orig 0} ∪ {.orig 2} ∪ Z) → Prop)
    (h0 : ∀ x, x.1 = .orig 0 → L x) (h2 : ∀ y, y.1 = .orig 2 → ¬ L y)
    (hfwd : ∀ {u v}, (teleDigraph D Set.univ).Adj u.1 v.1 → L u → u.1 ∉ Z → L v ∨ v.1 ∈ Z)
    (hbwd : ∀ {u v}, (teleDigraph D Set.univ).Adj v.1 u.1 → L u → u.1 ∉ Z → L v ∨ v.1 ∈ Z)
    (hcol : ∀ {u v c : (maxTeleDigraph D).ancestorSet ({.orig 0} ∪ {.orig 2} ∪ Z)},
      u ≠ v → (teleDigraph D Set.univ).Adj u.1 c.1 → (teleDigraph D Set.univ).Adj v.1 c.1 →
      L u → u.1 ∉ Z → L v ∨ v.1 ∈ Z) :
    (maxTeleDigraph D).IsDSeparated {.orig 0} {.orig 2} Z := by
  rw [Digraph.isDSeparated_iff_isMoralSeparated]
  rintro x hx y hy hxA hyA p
  rw [Set.mem_singleton_iff] at hx hy
  refine walk_hits_of_closed (Z := Subtype.val ⁻¹' Z) L p (h0 _ hx) (h2 _ hy)
    (fun {u v} huv huL huZ ↦ ?_)
  rw [Digraph.moralGraph_adj] at huv
  rcases huv.2 with hpq | hqp | ⟨c, hpc, hqc⟩
  · exact hfwd (maxTeleDigraph_adj_iff.mp (Digraph.induce_adj.mp hpq)) huL huZ
  · exact hbwd (maxTeleDigraph_adj_iff.mp (Digraph.induce_adj.mp hqp)) huL huZ
  · exact hcol huv.1 (maxTeleDigraph_adj_iff.mp (Digraph.induce_adj.mp hpc))
      (maxTeleDigraph_adj_iff.mp (Digraph.induce_adj.mp hqc)) huL huZ
/-- Chain motif: `{.orig 0}` and `{.orig 2}` are not $d$-separated in
`maxTeleDigraph chainDigraph` given only `postSet Set.univ`. -/
theorem not_isDSeparated_maxTele_chainDigraph_postSet :
    ¬ (maxTeleDigraph chainDigraph).IsDSeparated {.orig 0} {.orig 2} (postSet Set.univ) := by
  intro hsep; apply not_isDSeparated_chainDigraph_empty
  rw [maxTeleDigraph_def] at hsep
  have hsep' : (teleDigraph chainDigraph Set.univ).IsDSeparated (TeleVertex.orig '' {0})
      (TeleVertex.orig '' {2}) (TeleVertex.orig '' ∅ ∪ postSet Set.univ) := by
    simpa using hsep
  exact isDSeparated_of_teleDigraph_isDSeparated Set.univ hsep'
/-- Chain motif: conditioning on `{.orig 1} ∪ postSet Set.univ`
$d$-separates `{.orig 0}` and `{.orig 2}` in `maxTeleDigraph chainDigraph`. -/
theorem isDSeparated_maxTele_chainDigraph_one_union_postSet :
    (maxTeleDigraph chainDigraph).IsDSeparated {.orig 0} {.orig 2}
      ({.orig 1} ∪ postSet Set.univ) := by
  let Z : Set (TeleVertex (Set.univ : Set chainDigraph.arcSet)) := {.orig 1} ∪ postSet Set.univ
  let L : (maxTeleDigraph chainDigraph).ancestorSet ({.orig 0} ∪ {.orig 2} ∪ Z) → Prop :=
    fun x ↦ x.1 = .orig 0 ∨ ∃ e, x.1 = .pre e ∧ e.1.1.1 = 0
  refine isDSeparated_maxTele_zero_two_of_closed Z L
    (fun _ hx ↦ .inl hx) (fun _ hy ↦ by simp [L, hy]) ?_ ?_ ?_
  · intro u v hpq' huL _
    rcases huL with hu0 | ⟨e, he, he0⟩
    · rw [hu0] at hpq'; cases hv1 : v.1 with
      | orig _ | pre _ => simp [hv1] at hpq'
      | post e => exact .inr (by simp [Z])
    · rw [he] at hpq'; cases hv1 : v.1 with
      | orig w =>
        have h0w : chainDigraph.Adj 0 w := by
          rw [hv1, teleDigraph_adj_pre_orig] at hpq'
          exact he0 ▸ (hpq' ▸ e.1.2)
        have hw1 : w = 1 := by
          rcases h0w with ⟨_, rfl⟩ | ⟨h01, _⟩
          · rfl
          · exact absurd h01 (by decide)
        exact .inr (by simp [Z, hw1])
      | pre _ => simp [hv1] at hpq'
      | post e' => exact .inr (by simp [Z])
  · intro u v hqp' huL _
    rcases huL with hu0 | ⟨e, he, _⟩
    · rw [hu0] at hqp'; cases hv1 : v.1 with
      | orig _ | post _ => simp [hv1] at hqp'
      | pre e =>
        have h0 : chainDigraph.Adj e.1.1.1 0 := by
          rw [hv1, teleDigraph_adj_pre_orig] at hqp'
          exact hqp' ▸ e.1.2
        simp at h0
    · rw [he] at hqp'; exact (teleDigraph_not_adj_pre v.1 e hqp').elim
  · intro u v c huv hpc' hqc' huL _
    rcases huL with hu0 | ⟨e, he, he0⟩
    · rw [hu0] at hpc'; cases hc1 : c.1 with
      | orig _ | pre _ => simp [hc1] at hpc'
      | post e =>
        have he0' : e.1.1.1 = 0 := by simpa [hc1] using hpc'
        rw [hc1] at hqc'; cases hv1 : v.1 with
        | orig w =>
          have hw0 : w = 0 := by
            simp [hv1] at hqc'; exact hqc'.symm.trans he0'
          exact (huv (Subtype.ext (by rw [hu0, hv1, hw0]))).elim
        | pre e' =>
          have hee' : e' = e := by simpa [hv1] using hqc'
          exact .inl (.inr ⟨e', hv1, hee' ▸ he0'⟩)
        | post _ => simp [hv1] at hqc'
    · rw [he] at hpc'; cases hc1 : c.1 with
      | pre _ => simp [hc1] at hpc'
      | post e' =>
        have hee' : e = e' := by simpa [hc1] using hpc'
        rw [hc1, ← hee'] at hqc'; cases hv1 : v.1 with
        | orig w =>
          have hw0 : w = 0 := by
            have : e.1.1.1 = w := by simpa [hv1] using hqc'
            exact this.symm.trans he0
          exact .inl (.inl (by rw [hv1, hw0]))
        | pre e'' =>
          have hee'' : e'' = e := by simpa [hv1] using hqc'
          exact (huv (Subtype.ext (by rw [he, hv1, hee'']))).elim
        | post _ => simp [hv1] at hqc'
      | orig w =>
        have h0w : chainDigraph.Adj 0 w := by
          rw [hc1, teleDigraph_adj_pre_orig] at hpc'
          exact he0 ▸ (hpc' ▸ e.1.2)
        have hw1 : w = 1 := by
          rcases h0w with ⟨_, rfl⟩ | ⟨h01, _⟩
          · rfl
          · exact absurd h01 (by decide)
        rw [hc1, hw1] at hqc'; cases hv1 : v.1 with
        | orig _ | post _ => simp [hv1] at hqc'
        | pre e' =>
          have he'1 : e'.1.1.2 = 1 := by simpa [hv1] using hqc'
          have h0' : chainDigraph.Adj e'.1.1.1 1 := he'1 ▸ e'.1.2
          have he'0 : e'.1.1.1 = 0 := by
            rcases h0' with ⟨h, _⟩ | ⟨_, h21⟩
            · exact h
            · exact absurd h21 (by decide)
          exact .inl (.inr ⟨e', hv1, he'0⟩)
/-- Fork motif: `{.orig 0}` and `{.orig 2}` are not $d$-separated in
`maxTeleDigraph forkDigraph` given only `postSet Set.univ`. -/
theorem not_isDSeparated_maxTele_forkDigraph_postSet :
    ¬ (maxTeleDigraph forkDigraph).IsDSeparated {.orig 0} {.orig 2} (postSet Set.univ) := by
  intro hsep; apply not_isDSeparated_forkDigraph_empty
  rw [maxTeleDigraph_def] at hsep
  have hsep' : (teleDigraph forkDigraph Set.univ).IsDSeparated (TeleVertex.orig '' {0})
      (TeleVertex.orig '' {2}) (TeleVertex.orig '' ∅ ∪ postSet Set.univ) := by
    simpa using hsep
  exact isDSeparated_of_teleDigraph_isDSeparated Set.univ hsep'
/-- Fork motif: conditioning on `{.orig 1} ∪ postSet Set.univ`
$d$-separates `{.orig 0}` and `{.orig 2}` in `maxTeleDigraph forkDigraph`. -/
theorem isDSeparated_maxTele_forkDigraph_one_union_postSet :
    (maxTeleDigraph forkDigraph).IsDSeparated {.orig 0} {.orig 2}
      ({.orig 1} ∪ postSet Set.univ) := by
  let Z : Set (TeleVertex (Set.univ : Set forkDigraph.arcSet)) := {.orig 1} ∪ postSet Set.univ
  let L : (maxTeleDigraph forkDigraph).ancestorSet ({.orig 0} ∪ {.orig 2} ∪ Z) → Prop :=
    fun x ↦ x.1 = .orig 0 ∨ ∃ e, x.1 = .pre e ∧ e.1.1.2 = 0
  refine isDSeparated_maxTele_zero_two_of_closed Z L
    (fun _ hx ↦ .inl hx) (fun _ hy ↦ by simp [L, hy]) ?_ ?_ ?_
  · intro u v hpq' huL _
    rcases huL with hu0 | ⟨e, he, he0⟩
    · rw [hu0] at hpq'; cases hv1 : v.1 with
      | orig _ | pre _ => simp [hv1] at hpq'
      | post e =>
        have h0 : forkDigraph.Adj 0 e.1.1.2 := by
          have : e.1.1.1 = 0 := by simpa [hv1] using hpq'
          exact this ▸ e.1.2
        simp at h0
    · rw [he] at hpq'; cases hv1 : v.1 with
      | orig w =>
        have hw0 : w = 0 := by
          have : e.1.1.2 = w := by simpa [hv1] using hpq'
          exact this.symm.trans he0
        exact .inl (.inl (by rw [hv1, hw0]))
      | pre _ => simp [hv1] at hpq'
      | post e' => exact .inr (by simp [Z])
  · intro u v hqp' huL _
    rcases huL with hu0 | ⟨e, he, _⟩
    · rw [hu0] at hqp'; cases hv1 : v.1 with
      | orig _ | post _ => simp [hv1] at hqp'
      | pre e =>
        have he0 : e.1.1.2 = 0 := by simpa [hv1] using hqp'
        exact .inl (.inr ⟨e, hv1, he0⟩)
    · rw [he] at hqp'; exact (teleDigraph_not_adj_pre v.1 e hqp').elim
  · intro u v c huv hpc' hqc' huL _
    rcases huL with hu0 | ⟨e, he, he0⟩
    · rw [hu0] at hpc'; cases hc1 : c.1 with
      | orig _ | pre _ => simp [hc1] at hpc'
      | post e =>
        have h0 : forkDigraph.Adj 0 e.1.1.2 := by
          have : e.1.1.1 = 0 := by simpa [hc1] using hpc'
          exact this ▸ e.1.2
        simp at h0
    · rw [he] at hpc'; cases hc1 : c.1 with
      | pre _ => simp [hc1] at hpc'
      | orig w =>
        have hw0 : w = 0 := by
          have : e.1.1.2 = w := by simpa [hc1] using hpc'
          exact this.symm.trans he0
        rw [hc1, hw0] at hqc'; cases hv1 : v.1 with
        | orig _ | post _ => simp [hv1] at hqc'
        | pre e' =>
          have he'0 : e'.1.1.2 = 0 := by simpa [hv1] using hqc'
          exact .inl (.inr ⟨e', hv1, he'0⟩)
      | post e' =>
        have hee' : e = e' := by simpa [hc1] using hpc'
        rw [hc1, ← hee'] at hqc'; cases hv1 : v.1 with
        | orig w =>
          have h1w : e.1.1.1 = 1 := by
            have h10 : forkDigraph.Adj e.1.1.1 0 := he0 ▸ e.1.2
            rcases h10 with ⟨h, _⟩ | ⟨_, h20⟩
            · exact h
            · exact absurd h20 (by decide)
          have hw1 : w = 1 := by
            have : e.1.1.1 = w := by simpa [hv1] using hqc'
            exact this.symm.trans h1w
          exact .inr (by simp [Z, hw1])
        | pre e'' =>
          have hee'' : e'' = e := by simpa [hv1] using hqc'
          exact (huv (Subtype.ext (by rw [he, hv1, hee'']))).elim
        | post _ => simp [hv1] at hqc'
/-- Collider motif: conditioning on `postSet Set.univ` $d$-separates
`{.orig 0}` and `{.orig 2}` in `maxTeleDigraph colliderDigraph3`. -/
theorem isDSeparated_maxTele_colliderDigraph3_postSet :
    (maxTeleDigraph colliderDigraph3).IsDSeparated {.orig 0} {.orig 2} (postSet Set.univ) := by
  let Z : Set (TeleVertex (Set.univ : Set colliderDigraph3.arcSet)) := postSet Set.univ
  let U := (maxTeleDigraph colliderDigraph3).ancestorSet ({.orig 0} ∪ {.orig 2} ∪ Z)
  have h1_notU : TeleVertex.orig 1 ∉ U := by
    rintro ⟨z, hz, h1z⟩
    have hsink : (maxTeleDigraph colliderDigraph3).IsSink (.orig 1) := by
      intro y hy; rw [maxTeleDigraph_def] at hy; cases y with
      | orig _ | pre _ => simp at hy
      | post e =>
        have h1e : e.1.1.1 = 1 := by simpa using hy
        have hadj : colliderDigraph3.Adj 1 e.1.1.2 := h1e ▸ e.1.2
        rw [Digraph.colliderDigraphFinThree_adj] at hadj; simp at hadj
    obtain rfl := hsink.eq_of_reflTransGen h1z
    simp [Z] at hz
  let L : U → Prop := fun x ↦ x.1 = .orig 0 ∨ ∃ e, x.1 = .pre e ∧ e.1.1.1 = 0
  refine isDSeparated_maxTele_zero_two_of_closed Z L
    (fun _ hx ↦ .inl hx) (fun _ hy ↦ by simp [L, hy]) ?_ ?_ ?_
  · intro u v hpq' huL _
    rcases huL with hu0 | ⟨e, he, he0⟩
    · rw [hu0] at hpq'; cases hv1 : v.1 with
      | orig _ | pre _ => simp [hv1] at hpq'
      | post e => exact .inr (by simp [Z])
    · rw [he] at hpq'; cases hv1 : v.1 with
      | orig w =>
        have hw1 : w = 1 := by
          have hadj : colliderDigraph3.Adj 0 w := by
            have : e.1.1.2 = w := by simpa [hv1] using hpq'
            exact he0 ▸ (this ▸ e.1.2)
          fin_cases w <;>
            first | rfl | (rw [Digraph.colliderDigraphFinThree_adj] at hadj; simp at hadj)
        have hvU := v.2; rw [hv1, hw1] at hvU; exact (h1_notU hvU).elim
      | pre _ => simp [hv1] at hpq'
      | post e' => exact .inr (by simp [Z])
  · intro u v hqp' huL _
    rcases huL with hu0 | ⟨e, he, _⟩
    · rw [hu0] at hqp'; cases hv1 : v.1 with
      | orig _ | post _ => simp [hv1] at hqp'
      | pre e =>
        have h0 : colliderDigraph3.Adj e.1.1.1 0 := by
          have : e.1.1.2 = 0 := by simpa [hv1] using hqp'
          exact this ▸ e.1.2
        rw [Digraph.colliderDigraphFinThree_adj] at h0; simp at h0
    · rw [he] at hqp'; exact (teleDigraph_not_adj_pre v.1 e hqp').elim
  · intro u v c huv hpc' hqc' huL _
    rcases huL with hu0 | ⟨e, he, he0⟩
    · rw [hu0] at hpc'; cases hc1 : c.1 with
      | orig _ | pre _ => simp [hc1] at hpc'
      | post e =>
        have he0' : e.1.1.1 = 0 := by simpa [hc1] using hpc'
        rw [hc1] at hqc'; cases hv1 : v.1 with
        | orig w =>
          have hw0 : w = 0 := by
            simp [hv1] at hqc'; exact hqc'.symm.trans he0'
          exact (huv (Subtype.ext (by rw [hu0, hv1, hw0]))).elim
        | pre e' =>
          have hee' : e' = e := by simpa [hv1] using hqc'
          exact .inl (.inr ⟨e', hv1, hee' ▸ he0'⟩)
        | post _ => simp [hv1] at hqc'
    · rw [he] at hpc'; cases hc1 : c.1 with
      | pre _ => simp [hc1] at hpc'
      | orig w =>
        have hw1 : w = 1 := by
          have hadj : colliderDigraph3.Adj 0 w := by
            have : e.1.1.2 = w := by simpa [hc1] using hpc'
            exact he0 ▸ (this ▸ e.1.2)
          fin_cases w <;>
            first | rfl | (rw [Digraph.colliderDigraphFinThree_adj] at hadj; simp at hadj)
        have hcU := c.2; rw [hc1, hw1] at hcU; exact (h1_notU hcU).elim
      | post e' =>
        have hee' : e = e' := by simpa [hc1] using hpc'
        rw [hc1, ← hee'] at hqc'; cases hv1 : v.1 with
        | orig w =>
          have hw0 : w = 0 := by
            have : e.1.1.1 = w := by simpa [hv1] using hqc'
            exact this.symm.trans he0
          exact .inl (.inl (by rw [hv1, hw0]))
        | pre e'' =>
          have hee'' : e'' = e := by simpa [hv1] using hqc'
          exact (huv (Subtype.ext (by rw [he, hv1, hee'']))).elim
        | post _ => simp [hv1] at hqc'
/-- Collider motif: conditioning on `{.orig 1} ∪ postSet Set.univ`
breaks $d$-separation between `{.orig 0}` and `{.orig 2}` in `maxTeleDigraph colliderDigraph3`. -/
theorem not_isDSeparated_maxTele_colliderDigraph3_one_union_postSet :
    ¬ (maxTeleDigraph colliderDigraph3).IsDSeparated {.orig 0} {.orig 2}
      ({.orig 1} ∪ postSet Set.univ) := by
  intro hsep; apply not_isDSeparated_colliderDigraph3_singleton
  rw [maxTeleDigraph_def] at hsep
  have hsep' : (teleDigraph colliderDigraph3 Set.univ).IsDSeparated (TeleVertex.orig '' {0})
      (TeleVertex.orig '' {2}) (TeleVertex.orig '' {1} ∪ postSet Set.univ) := by
    simpa using hsep
  exact isDSeparated_of_teleDigraph_isDSeparated Set.univ hsep'
/-- Collider-with-descendant motif: in
`maxTeleDigraph colliderDescDigraph`, conditioning on `postSet Set.univ` activates `.post (1, 3)`
below `.orig 1` and $d$-connects `{.orig 0}` and `{.orig 2}`. -/
theorem not_isDSeparated_maxTele_colliderDescDigraph_postSet :
    ¬ (maxTeleDigraph colliderDescDigraph).IsDSeparated {.orig 0} {.orig 2} (postSet Set.univ) := by
  intro hsep
  let e01 : (Set.univ : Set colliderDescDigraph.arcSet) := ⟨⟨(0, 1), .inl ⟨rfl, rfl⟩⟩, trivial⟩
  let e21 : (Set.univ : Set colliderDescDigraph.arcSet) :=
    ⟨⟨(2, 1), .inr (.inl ⟨rfl, rfl⟩)⟩, trivial⟩
  let e13 : (Set.univ : Set colliderDescDigraph.arcSet) :=
    ⟨⟨(1, 3), .inr (.inr ⟨rfl, rfl⟩)⟩, trivial⟩
  have h01 : (maxTeleDigraph colliderDescDigraph).Adj (.orig 0) (.post e01) := by
    rw [maxTeleDigraph_def, teleDigraph_adj_orig_post]
  have hp01_pre : (maxTeleDigraph colliderDescDigraph).Adj (.pre e01) (.post e01) := by
    rw [maxTeleDigraph_def, teleDigraph_adj_pre_post]
  have hpre01_1 : (maxTeleDigraph colliderDescDigraph).Adj (.pre e01) (.orig 1) := by
    rw [maxTeleDigraph_def, teleDigraph_adj_pre_orig]
  have hpre21_1 : (maxTeleDigraph colliderDescDigraph).Adj (.pre e21) (.orig 1) := by
    rw [maxTeleDigraph_def, teleDigraph_adj_pre_orig]
  have hp21_pre : (maxTeleDigraph colliderDescDigraph).Adj (.pre e21) (.post e21) := by
    rw [maxTeleDigraph_def, teleDigraph_adj_pre_post]
  have h21 : (maxTeleDigraph colliderDescDigraph).Adj (.orig 2) (.post e21) := by
    rw [maxTeleDigraph_def, teleDigraph_adj_orig_post]
  let w : Digraph.SignedWalk (maxTeleDigraph colliderDescDigraph) (.orig 0) (.orig 2) :=
    .consFwd h01 (.consBwd hp01_pre (.consFwd hpre01_1
      (.consBwd hpre21_1 (.consFwd hp21_pre (.consBwd h21 .nil)))))
  refine hsep ⟨.orig 0, rfl, .orig 2, rfl, w, ?_⟩
  have hp01 : TeleVertex.post e01 ∈ (maxTeleDigraph colliderDescDigraph).ancestorSet
      (postSet Set.univ) := Digraph.subset_ancestorSet _ _ (post_mem_postSet e01)
  have ho1 : TeleVertex.orig 1 ∈ (maxTeleDigraph colliderDescDigraph).ancestorSet
      (postSet Set.univ) :=
    ⟨.post e13, post_mem_postSet e13,
      .single (by rw [maxTeleDigraph_def, teleDigraph_adj_orig_post])⟩
  have hp21 : TeleVertex.post e21 ∈ (maxTeleDigraph colliderDescDigraph).ancestorSet
      (postSet Set.univ) := Digraph.subset_ancestorSet _ _ (post_mem_postSet e21)
  refine ⟨by simp, hp01, by simp, ho1, by simp, hp21, by simp⟩
/-- Collider-with-descendant motif (`gencyclic.tex:1324`): `{0}` and `{2}` remain $p$-separated
given `∅` in `colliderDescDigraph` via the unsplit acyclic witness. -/
theorem isPSeparated_colliderDescDigraph_empty :
    IsPSeparated colliderDescDigraph {0} {2} ∅ :=
  (isPSeparated_iff_isDSeparated_of_isAcyclic colliderDescDigraph_isAcyclic {0} {2} ∅).mpr
    isDSeparated_colliderDescDigraph_empty
end MaxTeleExamples
/-! ### 3. Lemma 30: forward direction, `V₃ ≠ ∅` counterexample, and sharp repair -/
section Lemma30
private def cProj {V : Type*} {D : Digraph V} {V_split : Set V} :
    TeleVertex (splitVertEdges D V_split) → ClassicalTeleVertex V_split
  | .orig v => .orig v
  | .pre e => .pre ⟨e.1.1.1, e.2⟩
  | .post e => .post ⟨e.1.1.1, e.2⟩
/-- **Lemma 30 (Forward Direction)** (`\label{lemma: pseparation between families}`,
`gencyclic.tex:2621-2664`): classical $p$-separation implies quantum $p$-separation
unconditionally. -/
theorem isPSeparated_of_isClassicalPSeparated {V : Type*} {D : Digraph V} {V₁ V₂ V₃ : Set V}
    (h : IsClassicalPSeparated D V₁ V₂ V₃) : IsPSeparated D V₁ V₂ V₃ := by
  obtain ⟨V_split, hvalid, hcsep⟩ := h
  refine ⟨splitVertEdges D V_split, hvalid, ?_⟩
  rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, w, hw⟩
  have hadj : ∀ {p q : TeleVertex (splitVertEdges D V_split)},
      (teleDigraph D (splitVertEdges D V_split)).Adj p q →
      (classicalTeleDigraph D V_split).Adj (cProj p) (cProj q) := by
    intro p q hpq; cases p with
    | orig u =>
      cases q with
      | orig v => exact ⟨hpq.1, hpq.2⟩
      | pre e => exact (teleDigraph_not_adj_pre (.orig u) e hpq).elim
      | post e => exact hpq.symm
    | pre e =>
      cases q with
      | orig v => exact hpq ▸ e.1.2
      | pre e' => exact (teleDigraph_not_adj_pre (.pre e) e' hpq).elim
      | post e' => subst hpq; rfl
    | post e => exact (teleDigraph_not_adj_from_post e q hpq).elim
  have hZ : ∀ p : TeleVertex (splitVertEdges D V_split),
      cProj p ∈ ClassicalTeleVertex.orig '' V₃ ∪ classicalPostSet V_split ↔
      p ∈ TeleVertex.orig '' V₃ ∪ postSet (splitVertEdges D V_split) := by
    intro p; cases p <;> simp [cProj]
  exact hcsep ⟨.orig a, ⟨a, ha, rfl⟩, .orig b, ⟨b, hb, rfl⟩,
    mapSignedWalk cProj hadj w, isActive_mapSignedWalk cProj hadj hZ hw⟩
/-- Four-vertex loopless digraph with bidirected cycle `0 ↔ 1` and edges `0 → 2`, `0 → 3`,
`1 → 2`, `1 → 3`, demonstrating that `IsPSeparated` does not imply `IsClassicalPSeparated` when
`V₃ = {0, 1}`. -/
def fourVertSplitDigraph : Digraph (Fin 4) where
  Adj u v := ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3)) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
/-- Definitional equality for `fourVertSplitDigraph`. -/
lemma fourVertSplitDigraph_def : fourVertSplitDigraph =
    ⟨fun u v : Fin 4 ↦ ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3)) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)⟩ :=
  by unfold fourVertSplitDigraph; rfl
/-- Adjacency characterization for `fourVertSplitDigraph`. -/
@[simp, grind =] theorem fourVertSplitDigraph_adj (u v : Fin 4) :
    fourVertSplitDigraph.Adj u v ↔
      ((u = 0 ∨ u = 1) ∧ (v = 2 ∨ v = 3)) ∨ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
  unfold fourVertSplitDigraph; exact .rfl
/-- `fourVertSplitDigraph` is loopless. -/
theorem isLoopless_fourVertSplitDigraph : fourVertSplitDigraph.IsLoopless := by
  intro v hv; fin_cases v <;> simp at hv
/-- `{2}` and `{3}` are $p$-separated given `{0, 1}` in `fourVertSplitDigraph` by splitting the
single arc `(0, 1)`. -/
theorem isPSeparated_fourVertSplitDigraph : IsPSeparated fourVertSplitDigraph {2} {3} {0, 1} := by
  let e01 : fourVertSplitDigraph.arcSet := ⟨(0, 1), .inr (.inl ⟨rfl, rfl⟩)⟩
  let E_split : Set fourVertSplitDigraph.arcSet := {e01}
  have hvalid : IsValidSplitSet fourVertSplitDigraph E_split := by
    refine isAcyclic_of_nat_rank (fun | 1 => 0 | 0 => 1 | 2 => 2 | 3 => 3) ?_
    rintro a b ⟨hab, hnot⟩
    fin_cases a <;> fin_cases b <;> simp at hab <;> simp [E_split, e01] at hnot <;> decide
  refine ⟨E_split, hvalid, ?_⟩
  rintro ⟨x, ⟨a, ha, rfl⟩, y, ⟨b, hb, rfl⟩, w, hw⟩
  rw [Set.mem_singleton_iff] at ha hb; subst ha hb
  cases w with
  | consFwd h₁ rest =>
    rename_i m
    cases m with
    | orig v => have := h₁.1; fin_cases v <;> simp at this
    | pre e => exact teleDigraph_not_adj_pre (.orig 2) e h₁
    | post e =>
      have h20 : e01.1.1 = 2 := by rw [← e.2]; exact h₁
      simp [e01] at h20
  | consBwd h₁ rest =>
    rename_i m
    cases m with
    | orig u =>
      have hu : u = 0 ∨ u = 1 := by
        have := h₁.1; fin_cases u <;> simp_all
      exact hw.2.start_notMem (.inl ⟨u, hu, rfl⟩)
    | pre e =>
      have h12 : e01.1.2 = 2 := by rw [← e.2]; exact h₁
      simp [e01] at h12
    | post e => exact teleDigraph_not_adj_from_post e (.orig 2) h₁
/-- `{2}` and `{3}` are NOT classically $p$-separated given `{0, 1}` in `fourVertSplitDigraph`,
because any valid `V_split` must include `0` or `1` and thereby opens the fork `2 ← R_v → 3`. -/
theorem not_isClassicalPSeparated_fourVertSplitDigraph :
    ¬ IsClassicalPSeparated fourVertSplitDigraph {2} {3} {0, 1} := by
  rintro ⟨V_split, hvalid, hsep⟩
  have hsplit01 : 0 ∈ V_split ∨ 1 ∈ V_split := by
    by_contra hneither; push Not at hneither
    have h01 : (retainedDigraph fourVertSplitDigraph
        (splitVertEdges fourVertSplitDigraph V_split)).Adj 0 1 :=
      ⟨.inr (.inl ⟨rfl, rfl⟩), fun h ↦ hneither.1 h⟩
    have h10 : (retainedDigraph fourVertSplitDigraph
        (splitVertEdges fourVertSplitDigraph V_split)).Adj 1 0 :=
      ⟨.inr (.inr ⟨rfl, rfl⟩), fun h ↦ hneither.2 h⟩
    exact hvalid 0 (.head h01 (.single h10))
  have hv_adj : ∀ v : V_split, v.1 = 0 ∨ v.1 = 1 →
      (classicalTeleDigraph fourVertSplitDigraph V_split).Adj (.pre v) (.orig 2) ∧
      (classicalTeleDigraph fourVertSplitDigraph V_split).Adj (.pre v) (.orig 3) := by
    rintro v (hv0 | hv1)
    · constructor <;> simp [hv0]
    · constructor <;> simp [hv1]
  rcases hsplit01 with h0 | h1
  · obtain ⟨h2, h3⟩ := hv_adj ⟨0, h0⟩ (.inl rfl)
    exact hsep ⟨.orig 2, ⟨2, rfl, rfl⟩, .orig 3, ⟨3, rfl, rfl⟩,
      .consBwd h2 (.consFwd h3 .nil), by simp, by simp, by simp⟩
  · obtain ⟨h2, h3⟩ := hv_adj ⟨1, h1⟩ (.inr rfl)
    exact hsep ⟨.orig 2, ⟨2, rfl, rfl⟩, .orig 3, ⟨3, rfl, rfl⟩,
      .consBwd h2 (.consFwd h3 .nil), by simp, by simp, by simp⟩
/-- **Erratum Counterexample for Lemma 30** (`gencyclic.tex:2611-2618`): even for loopless
digraphs with pairwise disjoint `V₁, V₂, V₃` and nonempty `V₁, V₂`, quantum $p$-separation does
not imply classical $p$-separation when `V₃ ≠ ∅`. -/
theorem not_isClassicalPSeparated_of_isPSeparated_fourVertex :
    ∃ (D : Digraph (Fin 4)) (V₁ V₂ V₃ : Set (Fin 4)),
      D.IsLoopless ∧ Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
      V₁.Nonempty ∧ V₂.Nonempty ∧ IsPSeparated D V₁ V₂ V₃ ∧ ¬ IsClassicalPSeparated D V₁ V₂ V₃ :=
  ⟨fourVertSplitDigraph, {2}, {3}, {0, 1}, isLoopless_fourVertSplitDigraph,
    by simp, by simp, by simp, ⟨2, rfl⟩, ⟨3, rfl⟩,
    isPSeparated_fourVertSplitDigraph, not_isClassicalPSeparated_fourVertSplitDigraph⟩
private lemma not_walkIsBlockedBy_cons {W : Type*} {G : Digraph W} {Z : Set W} {a b c : W}
    {h : G.toSimpleGraphInclusive.Adj a b} {rest : G.toSimpleGraphInclusive.Walk b c}
    (hp : ¬ WalkIsBlockedBy G Z (.cons h rest)) : ¬ WalkIsBlockedBy G Z rest := by
  rintro ⟨k, hk, hblk⟩
  refine hp ⟨k + 1, by simpa using Nat.succ_lt_succ hk, ?_⟩
  simpa [SimpleGraph.Walk.getVert_cons_succ] using hblk
private lemma not_walkIsBlockedBy_head {W : Type*} {G : Digraph W} {Z : Set W} {a b c d : W}
    {h₁ : G.toSimpleGraphInclusive.Adj a b} {h₂ : G.toSimpleGraphInclusive.Adj b c}
    {rest : G.toSimpleGraphInclusive.Walk c d}
    (hp : ¬ WalkIsBlockedBy G Z (.cons h₁ (.cons h₂ rest))) :
    (G.Adj a b ∧ G.Adj c b → b ∈ G.ancestorSet Z) ∧ (¬ (G.Adj a b ∧ G.Adj c b) → b ∉ Z) := by
  have hk : 0 + 1 < (SimpleGraph.Walk.cons h₁ (.cons h₂ rest)).length := by simp
  have hv0 : (SimpleGraph.Walk.cons h₁ (.cons h₂ rest)).getVert 0 = a := rfl
  have hv1 : (SimpleGraph.Walk.cons h₁ (.cons h₂ rest)).getVert 1 = b := rfl
  have hv2 : (SimpleGraph.Walk.cons h₁ (.cons h₂ rest)).getVert 2 = c := by
    simp [SimpleGraph.Walk.getVert_cons_succ]
  refine ⟨fun ⟨hab, hcb⟩ ↦ by_contra fun hanc ↦ hp ⟨0, hk, .inl ?_⟩,
    fun hnon hbZ ↦ hp ⟨0, hk, .inr ?_⟩⟩
  · rw [hv0, hv1, hv2]; refine ⟨hab, hcb, ?_⟩
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨⟨w, hw, hwz⟩, hzZ⟩
    rw [Set.mem_singleton_iff] at hw; subst hw
    exact hanc ⟨z, hzZ, hwz⟩
  · rw [hv0, hv1, hv2]; exact ⟨hnon, hbZ⟩
private lemma orig_mem_teleAncestorSet_of_classical {V : Type*} {D : Digraph V}
    {E_split : Set D.arcSet} {V₃ : Set V} {u : V}
    (h : .orig u ∈ (classicalTeleDigraph D {w | ∃ e ∈ E_split, e.1.1 = w}).ancestorSet
      (ClassicalTeleVertex.orig '' V₃ ∪ classicalPostSet {w | ∃ e ∈ E_split, e.1.1 = w})) :
    .orig u ∈ (teleDigraph D E_split).ancestorSet (TeleVertex.orig '' V₃ ∪ postSet E_split) := by
  let V_split : Set V := {w | ∃ e ∈ E_split, e.1.1 = w}
  let Gc := classicalTeleDigraph D V_split
  let Zc : Set (ClassicalTeleVertex V_split) :=
    ClassicalTeleVertex.orig '' V₃ ∪ classicalPostSet V_split
  have haux : ∀ {x z : ClassicalTeleVertex V_split}, ReflTransGen Gc.Adj x z → z ∈ Zc →
      ∀ u₀, x = .orig u₀ → .orig u₀ ∈ (teleDigraph D E_split).ancestorSet
        (TeleVertex.orig '' V₃ ∪ postSet E_split) := by
    intro x z hxz hz
    induction hxz using ReflTransGen.head_induction_on with
    | refl =>
      intro u₀ hu₀; subst hu₀
      rcases hz with ⟨v, hv, heq⟩ | ⟨v, heq⟩
      · cases heq; exact Digraph.subset_ancestorSet _ _ (.inl ⟨_, hv, rfl⟩)
      · cases heq
    | @head a c hac _ ih =>
      intro u₀ ha; subst ha
      cases c with
      | orig w =>
        obtain ⟨haw, hu_not⟩ := hac
        have hne : (⟨(u₀, w), haw⟩ : D.arcSet) ∉ E_split := fun he ↦ hu_not ⟨_, he, rfl⟩
        obtain ⟨z', hz', hwz'⟩ := ih w rfl
        exact ⟨z', hz', .head ((teleDigraph_adj_orig_orig u₀ w).mpr ⟨haw, hne⟩) hwz'⟩
      | pre v => exact (isSource_classicalPre v (.orig u₀) hac).elim
      | post v =>
        obtain rfl : u₀ = v.1 := hac
        obtain ⟨e, he, heu⟩ := v.2
        exact ⟨.post ⟨e, he⟩, .inr (post_mem_postSet _),
          .single ((teleDigraph_adj_orig_post v.1 ⟨e, he⟩).mpr heu)⟩
  obtain ⟨z, hz, huz⟩ := h
  exact haux huz hz u rfl
/-- **Sharp Repair for Lemma 30**: if the quantum split-edge tails `{u | ∃ e ∈ E_split,
e.1.1 = u}` are disjoint from `V₃`, then $d$-separation in `teleDigraph D E_split` implies
classical $p$-separation with `V_split = {u | ∃ e ∈ E_split, e.1.1 = u}`. -/
theorem isClassicalPSeparated_of_isPSeparated_disjoint {V : Type*} {D : Digraph V}
    {V₁ V₂ V₃ : Set V}
    (h : ∃ E_split : Set D.arcSet, IsValidSplitSet D E_split ∧
      Disjoint {u | ∃ e ∈ E_split, e.1.1 = u} V₃ ∧
      (teleDigraph D E_split).IsDSeparated (TeleVertex.orig '' V₁) (TeleVertex.orig '' V₂)
        (TeleVertex.orig '' V₃ ∪ postSet E_split)) :
    IsClassicalPSeparated D V₁ V₂ V₃ := by
  classical
  obtain ⟨E_split, hvalid, hdisj, hsep⟩ := h
  let V_split : Set V := {u | ∃ e ∈ E_split, e.1.1 = u}
  have hvalid_v : IsValidSplitVertSet D V_split := by
    rw [isValidSplitVertSet_iff]
    refine Digraph.IsAcyclic.anti (D₂ := retainedDigraph D E_split) (fun u v h ↦ ?_) hvalid
    rw [retainedDigraph_adj] at h ⊢
    exact ⟨h.1, fun he ↦ h.2 ⟨_, he, rfl⟩⟩
  have hGc_acyc : (classicalTeleDigraph D V_split).IsAcyclic :=
    classicalTeleDigraph_isAcyclic hvalid_v
  let Gc := classicalTeleDigraph D V_split
  let Zc : Set (ClassicalTeleVertex V_split) :=
    ClassicalTeleVertex.orig '' V₃ ∪ classicalPostSet V_split
  let Gq := teleDigraph D E_split
  let Zq : Set (TeleVertex E_split) := TeleVertex.orig '' V₃ ∪ postSet E_split
  refine ⟨V_split, hvalid_v, ?_⟩
  rw [isDSeparated_iff_dSeparated hGc_acyc, Digraph.dSeparated_iff]
  rintro x ⟨a, ha, rfl⟩ y ⟨b, hb, rfl⟩ p ⟨hp_act, hp_path⟩
  have hb_notZc : ClassicalTeleVertex.orig b ∉ Zc := hp_act.2.1
  have hnotZ_of_notZc : ∀ {v : V}, ClassicalTeleVertex.orig v ∉ Zc → TeleVertex.orig v ∉ Zq := by
    intro v hv hmem; apply hv
    rcases hmem with ⟨w, hw, hwEq⟩ | ⟨e, heEq⟩
    · exact .inl ⟨w, hw, by cases hwEq; rfl⟩
    · cases heEq
  have hb_notZq : TeleVertex.orig b ∉ Zq := hnotZ_of_notZc hb_notZc
  have hsplit_notZq : ∀ v : V_split, TeleVertex.orig v.1 ∉ Zq := by
    rintro v (⟨w, hw, hwEq⟩ | ⟨e, heEq⟩)
    · have hvV3 : v.1 ∈ V₃ := by cases hwEq; exact hw
      exact Set.disjoint_left.mp hdisj v.2 hvV3
    · cases heEq
  have hlift : ∀ (n : ℕ) (u : V) {x₀ z₀ : ClassicalTeleVertex V_split}
      (q : Gc.toSimpleGraphInclusive.Walk x₀ z₀),
      q.length = n → x₀ = .orig u → z₀ = .orig b → q.IsPath → ¬ WalkIsBlockedBy Gc Zc q →
      ∃ w : Digraph.SignedWalk Gq (.orig u) (.orig b), IsActiveDropStart Zq w ∧
        (q.length = 0 → ¬ StartsBwd w) ∧
        (∀ {y₀} (h : Gc.toSimpleGraphInclusive.Adj x₀ y₀)
          (r : Gc.toSimpleGraphInclusive.Walk y₀ z₀), q = .cons h r →
          (Gc.Adj x₀ y₀ → ¬ StartsBwd w) ∧ (Gc.Adj y₀ x₀ → StartsBwd w)) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro u x₀ z₀ q hlen hx₀ hz₀ hpath hblk
      cases q with
      | nil =>
        have hub : u = b := ClassicalTeleVertex.orig.inj (hx₀.symm.trans hz₀)
        subst hub
        exact ⟨.nil, trivial, fun _ ↦ by simp [StartsBwd], by rintro _ _ _ ⟨⟩⟩
      | @cons _ y₀ _ h₁ rest₁ =>
        subst hx₀ hz₀
        have hstep_fwd {u₁ w₁ : V} (h_adj : D.Adj u₁ w₁)
            {r₁ : Gc.toSimpleGraphInclusive.Walk (.orig w₁) (.orig b)}
            (hr₁_len : r₁.length < n) (hr₁_path : r₁.IsPath)
            (hr₁_blk : ¬ WalkIsBlockedBy Gc Zc r₁)
            (hjunc_non : ∀ {y'} (h' : Gc.toSimpleGraphInclusive.Adj (.orig w₁) y')
              (r' : Gc.toSimpleGraphInclusive.Walk y' (.orig b)),
              r₁ = .cons h' r' → ¬ Gc.Adj y' (.orig w₁) → ClassicalTeleVertex.orig w₁ ∉ Zc)
            (hjunc_col : ∀ {y'} (h' : Gc.toSimpleGraphInclusive.Adj (.orig w₁) y')
              (r' : Gc.toSimpleGraphInclusive.Walk y' (.orig b)),
              r₁ = .cons h' r' → Gc.Adj y' (.orig w₁) →
              ClassicalTeleVertex.orig w₁ ∈ Gc.ancestorSet Zc) :
            ∃ w : Digraph.SignedWalk Gq (.orig u₁) (.orig b),
              IsActiveDropStart Zq w ∧ ¬ StartsBwd w := by
          obtain ⟨w_tail, hwt_act, hwt_nil, hwt_dir⟩ :=
            ih r₁.length hr₁_len w₁ r₁ rfl rfl rfl hr₁_path hr₁_blk
          refine ⟨(zigZag E_split h_adj).append w_tail, ?_⟩
          refine isActiveDropStart_zigZag_append h_adj hwt_act ⟨fun hsb ↦ ?_, fun hnot ↦ ?_⟩
          · cases r₁ with
            | nil => exact ((hwt_nil rfl) hsb).elim
            | @cons _ y' _ h' r' =>
              rcases h'.2 with hfwd' | hbwd'
              · exact (((hwt_dir h' r' rfl).1 hfwd') hsb).elim
              · exact orig_mem_teleAncestorSet_of_classical (hjunc_col h' r' rfl hbwd')
          · cases r₁ with
            | nil => exact hb_notZq
            | @cons _ y' _ h' r' =>
              rcases h'.2 with hfwd' | hbwd'
              · exact hnotZ_of_notZc (hjunc_non h' r' rfl
                  (hGc_acyc.isOriented.not_adj_symm hfwd'))
              · exact (hnot ((hwt_dir h' r' rfl).2 hbwd')).elim
        have hstep_bwd {u₁ w₁ : V} (h_adj : D.Adj w₁ u₁)
            {r₁ : Gc.toSimpleGraphInclusive.Walk (.orig w₁) (.orig b)}
            (hr₁_len : r₁.length < n) (hr₁_path : r₁.IsPath)
            (hr₁_blk : ¬ WalkIsBlockedBy Gc Zc r₁)
            (hjunc : ∀ {y'} (h' : Gc.toSimpleGraphInclusive.Adj (.orig w₁) y')
              (r' : Gc.toSimpleGraphInclusive.Walk y' (.orig b)),
              r₁ = .cons h' r' → ClassicalTeleVertex.orig w₁ ∉ Zc) :
            ∃ w : Digraph.SignedWalk Gq (.orig u₁) (.orig b),
              IsActiveDropStart Zq w ∧ StartsBwd w := by
          obtain ⟨w_tail, hwt_act, _, _⟩ :=
            ih r₁.length hr₁_len w₁ r₁ rfl rfl rfl hr₁_path hr₁_blk
          refine ⟨(zigZag E_split h_adj).reverse.append w_tail, ?_⟩
          refine isActiveDropStart_zigZagRev_append h_adj hwt_act ?_
          cases r₁ with
          | nil => exact hb_notZq
          | @cons _ y' _ h' r' => exact hnotZ_of_notZc (hjunc h' r' rfl)
        cases y₀ with
        | orig w =>
          have hr_len : rest₁.length < n := by simp at hlen; omega
          have hr_path : rest₁.IsPath := hpath.of_cons
          have hr_blk : ¬ WalkIsBlockedBy Gc Zc rest₁ := not_walkIsBlockedBy_cons hblk
          rcases h₁.2 with hfwd | hbwd
          · obtain ⟨w', hw'_act, hw'_not⟩ := hstep_fwd hfwd.1 hr_len hr_path hr_blk
              (fun h' r' hr' hnb ↦ (not_walkIsBlockedBy_head (hr' ▸ hblk)).2 fun hc ↦ hnb hc.2)
              (fun h' r' hr' hbd ↦ (not_walkIsBlockedBy_head (hr' ▸ hblk)).1 ⟨hfwd, hbd⟩)
            refine ⟨w', hw'_act, fun h0 ↦ by simp at h0, ?_⟩
            intro y'' h'' r'' heq; cases heq
            exact ⟨fun _ ↦ hw'_not, fun hba ↦ (hGc_acyc.isOriented.not_adj_symm hfwd hba).elim⟩
          · obtain ⟨w', hw'_act, hw'_sb⟩ := hstep_bwd hbwd.1 hr_len hr_path hr_blk
              (fun h' r' hr' ↦ (not_walkIsBlockedBy_head (hr' ▸ hblk)).2
                fun hc ↦ hGc_acyc.isOriented.not_adj_symm hbwd hc.1)
            refine ⟨w', hw'_act, fun h0 ↦ by simp at h0, ?_⟩
            intro y'' h'' r'' heq; cases heq
            exact ⟨fun hab ↦ (hGc_acyc.isOriented.not_adj_symm hbwd hab).elim, fun _ ↦ hw'_sb⟩
        | post v =>
          have h1_dir : Gc.Adj (.orig u) (.post v) :=
            h₁.2.resolve_right (isSink_classicalPost v (.orig u))
          have huv : u = v.1 := h1_dir
          cases rest₁ with
          | @cons _ z₀ _ h₂ rest₂ =>
            have h2_dir : Gc.Adj z₀ (.post v) :=
              h₂.2.resolve_left (isSink_classicalPost v z₀)
            cases z₀ with
            | orig w =>
              have hwv : w = v.1 := h2_dir
              have hdup : (ClassicalTeleVertex.orig u ::
                  (.post v :: rest₂.support)).Nodup := hpath.support_nodup
              have heq :
                  (ClassicalTeleVertex.orig u : ClassicalTeleVertex V_split) = .orig w :=
                congrArg _ (huv.trans hwv.symm)
              exact ((List.nodup_cons.mp hdup).1 (List.mem_cons_of_mem _
                ((congrArg (· ∈ rest₂.support) heq).mpr rest₂.start_mem_support))).elim
            | post v' => exact (isSink_classicalPost v' (.post v) h2_dir).elim
            | pre v' =>
              have hvv' : v' = v := h2_dir
              cases rest₂ with
              | @cons _ q₀ _ h₃ rest₃ =>
                have h3_dir : Gc.Adj (.pre v') q₀ :=
                  h₃.2.resolve_right (isSource_classicalPre v' q₀)
                cases q₀ with
                | pre v'' => exact (isSource_classicalPre v'' (.pre v') h3_dir).elim
                | post v'' =>
                  have hv'' : v' = v'' := h3_dir
                  have hdup : (ClassicalTeleVertex.post v ::
                      (.pre v' :: rest₃.support)).Nodup := hpath.of_cons.support_nodup
                  have heq :
                      (ClassicalTeleVertex.post v : ClassicalTeleVertex V_split) = .post v'' :=
                    congrArg _ (hvv'.symm.trans hv'')
                  exact ((List.nodup_cons.mp hdup).1 (List.mem_cons_of_mem _
                    ((congrArg (· ∈ rest₃.support) heq).mpr rest₃.start_mem_support))).elim
                | orig w =>
                  have hadj_vw : D.Adj u w := huv ▸ (hvv' ▸ (h3_dir : D.Adj v'.1 w))
                  have hr_len : rest₃.length < n := by simp at hlen; omega
                  have hr_path : rest₃.IsPath := hpath.of_cons.of_cons.of_cons
                  have hr_blk : ¬ WalkIsBlockedBy Gc Zc rest₃ :=
                    not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons
                      (not_walkIsBlockedBy_cons hblk))
                  have hblk2 := not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons hblk)
                  obtain ⟨w', hw'_act, hw'_not⟩ := hstep_fwd hadj_vw hr_len hr_path hr_blk
                    (fun h' r' hr' hnb ↦
                      (not_walkIsBlockedBy_head (hr' ▸ hblk2)).2 fun hc ↦ hnb hc.2)
                    (fun h' r' hr' hbd ↦
                      (not_walkIsBlockedBy_head (hr' ▸ hblk2)).1 ⟨h3_dir, hbd⟩)
                  refine ⟨w', hw'_act, fun h0 ↦ by simp at h0, ?_⟩
                  intro y'' h'' r'' heq; cases heq
                  exact ⟨fun _ ↦ hw'_not, fun hba ↦ (isSink_classicalPost v (.orig u) hba).elim⟩
        | pre v =>
          have h1_dir : Gc.Adj (.pre v) (.orig u) :=
            h₁.2.resolve_left (isSource_classicalPre v (.orig u))
          cases rest₁ with
          | @cons _ z₀ _ h₂ rest₂ =>
            have h2_dir : Gc.Adj (.pre v) z₀ :=
              h₂.2.resolve_right (isSource_classicalPre v z₀)
            cases z₀ with
            | pre v' => exact (isSource_classicalPre v' (.pre v) h2_dir).elim
            | orig w =>
              have hvu : D.Adj v.1 u := h1_dir
              have hvw : D.Adj v.1 w := h2_dir
              have hr_len : rest₂.length < n := by simp at hlen; omega
              have hr_path : rest₂.IsPath := hpath.of_cons.of_cons
              have hr_blk : ¬ WalkIsBlockedBy Gc Zc rest₂ :=
                not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons hblk)
              have hblk1 := not_walkIsBlockedBy_cons hblk
              obtain ⟨w₂, hw₂_act, hw₂_not⟩ := hstep_fwd hvw hr_len hr_path hr_blk
                (fun h' r' hr' hnb ↦
                  (not_walkIsBlockedBy_head (hr' ▸ hblk1)).2 fun hc ↦ hnb hc.2)
                (fun h' r' hr' hbd ↦
                  (not_walkIsBlockedBy_head (hr' ▸ hblk1)).1 ⟨h2_dir, hbd⟩)
              obtain ⟨hw_act, hw_sb⟩ :=
                isActiveDropStart_zigZagRev_append hvu hw₂_act (hsplit_notZq v)
              refine ⟨(zigZag E_split hvu).reverse.append w₂, hw_act,
                fun h0 ↦ by simp at h0, ?_⟩
              intro y'' h'' r'' heq; cases heq
              exact ⟨fun hab ↦ (isSource_classicalPre v (.orig u) hab).elim, fun _ ↦ hw_sb⟩
            | post v' =>
              have hvv' : v = v' := h2_dir
              cases rest₂ with
              | @cons _ q₀ _ h₃ rest₃ =>
                have h3_dir : Gc.Adj q₀ (.post v') :=
                  h₃.2.resolve_left (isSink_classicalPost v' q₀)
                cases q₀ with
                | post v'' => exact (isSink_classicalPost v'' (.post v') h3_dir).elim
                | pre v'' =>
                  have hv'' : v'' = v' := h3_dir
                  have hdup : (ClassicalTeleVertex.pre v ::
                      (.post v' :: rest₃.support)).Nodup := hpath.of_cons.support_nodup
                  have heq :
                      (ClassicalTeleVertex.pre v : ClassicalTeleVertex V_split) = .pre v'' :=
                    congrArg _ (hvv'.trans hv''.symm)
                  exact ((List.nodup_cons.mp hdup).1 (List.mem_cons_of_mem _
                    ((congrArg (· ∈ rest₃.support) heq).mpr rest₃.start_mem_support))).elim
                | orig w =>
                  have hwv : w = v'.1 := h3_dir
                  have hadj_wu : D.Adj w u := hwv ▸ (hvv' ▸ (h1_dir : D.Adj v.1 u))
                  have hr_len : rest₃.length < n := by simp at hlen; omega
                  have hr_path : rest₃.IsPath := hpath.of_cons.of_cons.of_cons
                  have hr_blk : ¬ WalkIsBlockedBy Gc Zc rest₃ :=
                    not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons
                      (not_walkIsBlockedBy_cons hblk))
                  have hblk2 := not_walkIsBlockedBy_cons (not_walkIsBlockedBy_cons hblk)
                  obtain ⟨w', hw'_act, hw'_sb⟩ := hstep_bwd hadj_wu hr_len hr_path hr_blk
                    (fun h' r' hr' ↦ (not_walkIsBlockedBy_head (hr' ▸ hblk2)).2
                      fun hc ↦ isSink_classicalPost v' (.orig w) hc.1)
                  refine ⟨w', hw'_act, fun h0 ↦ by simp at h0, ?_⟩
                  intro y'' h'' r'' heq; cases heq
                  exact ⟨fun hab ↦ (isSource_classicalPre v (.orig u) hab).elim, fun _ ↦ hw'_sb⟩
  have hp_nblk : ¬ WalkIsBlockedBy Gc Zc p :=
    ((isActiveWalk_iff_not_walkIsBlockedBy p).mp hp_act).2.2
  obtain ⟨w, hw_drop, _, _⟩ := hlift p.length a p rfl rfl rfl hp_path hp_nblk
  have ha_notZq : TeleVertex.orig a ∉ Zq := hnotZ_of_notZc hp_act.1
  exact hsep ⟨.orig a, ⟨a, ha, rfl⟩, .orig b, ⟨b, hb, rfl⟩, w,
    (isActive_iff_notMem_and_isActiveDropStart w).mpr ⟨ha_notZq, hw_drop⟩⟩
/-- **Sharp Equivalence for Empty Conditioning Set** (`\label{lemma: pseparation between families}`
when $V_3 = \emptyset$): $(V_1 \perp^{p,c} V_2 \mid \emptyset)_D \iff
(V_1 \perp^p V_2 \mid \emptyset)_D$. -/
theorem isClassicalPSeparated_empty_iff_isPSeparated_empty {V : Type*} {D : Digraph V}
    (V₁ V₂ : Set V) : IsClassicalPSeparated D V₁ V₂ ∅ ↔ IsPSeparated D V₁ V₂ ∅ :=
  ⟨isPSeparated_of_isClassicalPSeparated,
    fun ⟨E_split, hvalid, hsep⟩ ↦
      isClassicalPSeparated_of_isPSeparated_disjoint
        ⟨E_split, hvalid, disjoint_bot_right, hsep⟩⟩
end Lemma30
end Papers.arxiv_2502_04168
