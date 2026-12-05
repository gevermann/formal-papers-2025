module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ferenc Bencs, Guus Regts, "Improved bounds
   on the zeros of the chromatic polynomial of graphs and claw-free graphs", arXiv:2505.04366
   (v2), https://arxiv.org/abs/2505.04366v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2505_04366.StarForestBounds
public import Papers.arxiv_2505_04366.TreeGenerating

/-!
# Root-Deletion Lifting and Bad-Forest Structure for Claw-Free Graphs

Formalization of lexicographic edge monotonicity, neighborhood-priority vertex orders, root-deletion
lifting equivalences, and the structure of bad two-neighbor rooted
$\star$-forests (`\label{lem:structure bad}`, together with the `cycleGraph 4` counterexample to
its literal phrasing) in Section 5 of Ferenc Bencs and Guus Regts,
*Improved bounds on the zeros of the chromatic polynomial of graphs and claw-free graphs*
(`arXiv:2505.04366v2`, `SubmissionCTrervision.tex`).

All proofs hold under standard Lean axioms.

## Main declarations

- **Lexicographic edge & vertex orders**: `edgeLexLinearOrder_lt_left_of_lt`,
  `exists_vertexLinearOrder_min_neighbors`, `exists_vertexLinearOrder_min`,
  `exists_vertexLinearOrder_min_two`.
- **Root-deletion lifting & fiber reductions**: `liftStarTree`, `mem_liftStarTree_v_iff`,
  `preimage_liftStarTree`, `ncard_liftStarTree`, `rootSplit_of_isRootedTreeAt`,
  `induceComplLiftIso`, `liftStarTree_singleton_iff`, `isStarForestOn_of_liftStarTree_pair`.
- **Structure of bad two-neighbor forests**:
  `bad_starForestOn_pair_structure`, `lem_structure_bad_counterexample_cycleGraph_four`.

## Source correspondence

- `\label{lem:structure bad}` (`SubmissionCTrervision.tex:937-963`):
  `bad_starForestOn_pair_structure`, `lem_structure_bad_counterexample_cycleGraph_four`.
- `\label{eq:U expansion}` & singleton/pair fiber reductions
  (`SubmissionCTrervision.tex:989-1018`): `liftStarTree_singleton_iff`,
  `isStarForestOn_of_liftStarTree_pair`.

## Formalization notes

In `\label{lem:structure bad}` (`SubmissionCTrervision.tex:937-943`), the definition of
$\mathcal{F}^\star_{G-v, U}$ (`SubmissionCTrervision.tex:904-906`) allows a single connected
component of $F$ on $G - v$ to contain both $u_1$ and $u_2$. On `cycleGraph 4` with vertex order
$0 < 1 < 3 < 2$, $v = 0$, $U = \{1, 3\}$, and $F = \{\{1, 2\}, \{2, 3\}\}$,
$F \in \mathcal{F}^\star_{G-v, U}$ has a single non-trivial component $\{1, 2, 3\}$ and
$vU \cup F \notin \mathcal{F}^\star_{G, v}$, yet that component contains both $u_2 = 3$ and
$u_1 = 1$ (`lem_structure_bad_counterexample_cycleGraph_four`), contrary to the literal phrasing
"contains $u_2$, but not $u_1$". The sharp invariant that holds unconditionally — and suffices
verbatim for `\label{thm:main claw-free}` and `\label{thm:main CF}` via
`finsum_isStarForestOn_pair_nontrivial_right_le` — is that the component of $u_2$ in $F$ is
non-trivial (`∃ w, (fromEdgeSet F).Adj u₂ w`, hence $|F| \ge 1$, and any single non-trivial
component of $F$ contains $u_2$), proved in `bad_starForestOn_pair_structure`. See
`## Formalization Notes` in `Papers/arxiv_2505_04366/README.md`.
-/

public section

namespace Papers.arxiv_2505_04366

open SimpleGraph

/-! ### 1. Lexicographic Edge Monotonicity and Vertex Linear Orders -/

section Orders

/-- Under `@edgeLexLinearOrder V linV`, if `linV.lt u₁ u₂`, then `s(u₁, y)` is strictly smaller
than `s(u₂, y)` for every vertex `y : V`. -/
theorem edgeLexLinearOrder_lt_left_of_lt {V : Type*} (linV : LinearOrder V) {u₁ u₂ : V}
    (hu : linV.lt u₁ u₂) (y : V) :
    (@edgeLexLinearOrder V linV).lt s(u₁, y) s(u₂, y) := by
  let _ : LinearOrder V := linV
  change edgeLexLt s(u₁, y) s(u₂, y)
  rcases le_total u₂ y with hy₂ | hy₂
  · rw [edgeLexLt_mk_of_le (hu.le.trans hy₂) hy₂]
    exact Or.inl hu
  · rcases le_total u₁ y with hy₁ | hy₁
    · rw [Sym2.eq_swap (a := u₂) (b := y), edgeLexLt_mk_of_le hy₁ hy₂]
      rcases eq_or_lt_of_le hy₁ with rfl | hlt
      · exact Or.inr ⟨rfl, hu⟩
      · exact Or.inl hlt
    · rw [Sym2.eq_swap (a := u₁) (b := y), Sym2.eq_swap (a := u₂) (b := y),
        edgeLexLt_mk_of_le hy₁ hy₂]
      exact Or.inr ⟨rfl, hu⟩

/-- Every finite graph `G` and vertex `v` admit a vertex `LinearOrder` in which `v` is smallest and
all neighbors of `v` precede all other vertices distinct from `v`. -/
theorem exists_vertexLinearOrder_min_neighbors {V : Type*} [Finite V] (G : SimpleGraph V) (v : V) :
    ∃ linV : LinearOrder V, (∀ x : V, linV.le v x) ∧
      ∀ ⦃a b : V⦄, G.Adj v a → ¬ G.Adj v b → b ≠ v → linV.lt a b := by
  cases nonempty_fintype V; classical
  let N := Fintype.card V + 1
  let e := Fintype.equivFin V
  let bucket (x : V) : ℕ := if x = v then 0 else if G.Adj v x then 1 else 2
  let rank (x : V) : ℕ := bucket x * N + (e x).1
  have hrank_inj : Function.Injective rank := fun x y hxy ↦ by
    have hx_lt : (e x).1 < N := Nat.lt_succ_of_lt (e x).2
    have hy_lt : (e y).1 < N := Nat.lt_succ_of_lt (e y).2
    have hrem : (e x).1 = (e y).1 := by
      dsimp only [rank] at hxy
      rcases lt_trichotomy (bucket x) (bucket y) with hlt | heq | hgt
      · have : bucket x + 1 ≤ bucket y := hlt; nlinarith
      · rw [heq] at hxy; omega
      · have : bucket y + 1 ≤ bucket x := hgt; nlinarith
    exact e.injective (Fin.ext hrem)
  refine ⟨comapVertexLinearOrder inferInstance ⟨rank, hrank_inj⟩, fun x ↦ ?_,
    fun a b ha hb hbv ↦ ?_⟩
  · change rank v ≤ rank x
    have hv0 : bucket v = 0 := by simp [bucket]
    have hx_lt : (e v).1 < N := Nat.lt_succ_of_lt (e v).2
    by_cases hxv : x = v
    · subst hxv; exact le_rfl
    · have hbx : 1 ≤ bucket x := by dsimp [bucket]; split_ifs <;> omega
      dsimp [rank]; rw [hv0]; nlinarith
  · change rank a < rank b
    have hav : a ≠ v := ha.ne'
    have hba : bucket a = 1 := by simp [bucket, hav, ha]
    have hbb : bucket b = 2 := by simp [bucket, hbv, hb]
    have ha_lt : (e a).1 < N := Nat.lt_succ_of_lt (e a).2
    dsimp [rank]; rw [hba, hbb]; omega

/-- Every finite type `W` and element `u : W` admit a `LinearOrder` in which `u` is smallest. -/
theorem exists_vertexLinearOrder_min {W : Type*} [Finite W] (u : W) :
    ∃ linW : LinearOrder W, ∀ x : W, linW.le u x := by
  obtain ⟨linW, hmin, -⟩ := exists_vertexLinearOrder_min_neighbors (⊥ : SimpleGraph W) u
  exact ⟨linW, hmin⟩

/-- Every finite type `W` and distinct elements `u₁ ≠ u₂` admit a `LinearOrder` in which
`u₁ < u₂` are the two smallest elements of `W`. -/
theorem exists_vertexLinearOrder_min_two {W : Type*} [Finite W] {u₁ u₂ : W} (hne : u₁ ≠ u₂) :
    ∃ linW : LinearOrder W, linW.lt u₁ u₂ ∧ (∀ x : W, linW.le u₁ x) ∧
      ∀ x : W, x ≠ u₁ → linW.le u₂ x := by
  cases nonempty_fintype W; classical
  let N := Fintype.card W + 1
  let e := Fintype.equivFin W
  let bucket (x : W) : ℕ := if x = u₁ then 0 else if x = u₂ then 1 else 2
  let rank (x : W) : ℕ := bucket x * N + (e x).1
  have hrank_inj : Function.Injective rank := fun x y hxy ↦ by
    have hx_lt : (e x).1 < N := Nat.lt_succ_of_lt (e x).2
    have hy_lt : (e y).1 < N := Nat.lt_succ_of_lt (e y).2
    have hrem : (e x).1 = (e y).1 := by
      dsimp only [rank] at hxy
      rcases lt_trichotomy (bucket x) (bucket y) with hlt | heq | hgt
      · have : bucket x + 1 ≤ bucket y := hlt; nlinarith
      · rw [heq] at hxy; omega
      · have : bucket y + 1 ≤ bucket x := hgt; nlinarith
    exact e.injective (Fin.ext hrem)
  refine ⟨comapVertexLinearOrder inferInstance ⟨rank, hrank_inj⟩, ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
  · change rank u₁ < rank u₂
    have hb1 : bucket u₁ = 0 := by simp [bucket]
    have hb2 : bucket u₂ = 1 := by simp [bucket, hne.symm]
    have hlt1 : (e u₁).1 < N := Nat.lt_succ_of_lt (e u₁).2
    dsimp [rank]; rw [hb1, hb2]; omega
  · change rank u₁ ≤ rank x
    have hb1 : bucket u₁ = 0 := by simp [bucket]
    have hlt1 : (e u₁).1 < N := Nat.lt_succ_of_lt (e u₁).2
    by_cases hx1 : x = u₁
    · subst hx1; exact le_rfl
    · have hbx : 1 ≤ bucket x := by dsimp [bucket]; split_ifs <;> omega
      dsimp [rank]; rw [hb1]; nlinarith
  · change rank u₂ ≤ rank x
    have hb2 : bucket u₂ = 1 := by simp [bucket, hne.symm]
    have hlt2 : (e u₂).1 < N := Nat.lt_succ_of_lt (e u₂).2
    by_cases hx2 : x = u₂
    · subst hx2; exact le_rfl
    · have hbx : bucket x = 2 := by simp [bucket, hx, hx2]
      dsimp [rank]; rw [hb2, hbx]; omega

end Orders

/-! ### 2. Root-Deletion Lifting, Fiber Equivalences, and Structure of Bad Forests -/

section LiftAndBadStructure

variable {V : Type*}

/-- Lift a vertex subset `U` and an edge set `F` on `({v}ᶜ : Set V)` to the edge set
$vU \cup F$ on `V` by joining `v` to each `u ∈ U` and including `F`. -/
def liftStarTree (v : V) (U : Set ({v}ᶜ : Set V)) (F : Set (Sym2 ({v}ᶜ : Set V))) :
    Set (Sym2 V) :=
  (fun u : ({v}ᶜ : Set V) ↦ s(v, u.1)) '' U ∪ Sym2.map Subtype.val '' F

lemma liftStarTree_def (v : V) (U : Set ({v}ᶜ : Set V)) (F : Set (Sym2 ({v}ᶜ : Set V))) :
    liftStarTree v U F =
      (fun u : ({v}ᶜ : Set V) ↦ s(v, u.1)) '' U ∪ Sym2.map Subtype.val '' F := by rfl

private lemma walk_reachable_supp {W : Type*} {H : SimpleGraph W} {a b z : W} (p : H.Walk a b)
    (hz : z ∈ p.support) : H.Reachable a z := by
  induction p with
  | nil =>
    simp only [Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hz; subst hz; rfl
  | cons hadj q ih =>
    simp only [Walk.support_cons, List.mem_cons] at hz
    exact hz.elim (fun h ↦ h ▸ Reachable.refl _) fun h ↦ hadj.reachable.trans (ih h)

/-- Incidence of `s(v, u.1)` in `liftStarTree v U F` recovers membership `u ∈ U`. -/
lemma mem_liftStarTree_v_iff {v : V} {U : Set ({v}ᶜ : Set V)}
    {F : Set (Sym2 ({v}ᶜ : Set V))} (u : ({v}ᶜ : Set V)) :
    s(v, u.1) ∈ liftStarTree v U F ↔ u ∈ U := by
  simp only [liftStarTree_def, Set.mem_union, Set.mem_image]
  refine ⟨?_, fun hu ↦ Or.inl ⟨u, hu, rfl⟩⟩
  rintro (⟨u', hu', heq⟩ | ⟨e, -, heq⟩)
  · rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact (Subtype.ext h2) ▸ hu'
    · exact (u'.2 h2).elim
  · induction e using Sym2.ind with | _ a b =>
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact (a.2 h1).elim
    · exact (b.2 h2).elim

/-- Preimage of `liftStarTree v U F` on `({v}ᶜ : Set V)` recovers `F`. -/
lemma preimage_liftStarTree {v : V} (U : Set ({v}ᶜ : Set V))
    (F : Set (Sym2 ({v}ᶜ : Set V))) :
    {e : Sym2 ({v}ᶜ : Set V) | Sym2.map Subtype.val e ∈ liftStarTree v U F} = F := by
  ext e; simp only [Set.mem_ofPred_eq, liftStarTree_def, Set.mem_union, Set.mem_image]
  refine ⟨?_, fun he ↦ Or.inr ⟨e, he, rfl⟩⟩
  rintro (⟨u, -, heq⟩ | ⟨e', he', heq⟩)
  · induction e using Sym2.ind with | _ a b =>
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact (a.2 h1.symm).elim
    · exact (b.2 h1.symm).elim
  · exact (Sym2.map.injective Subtype.val_injective heq) ▸ he'

/-- Cardinality of `liftStarTree v U F` equals `U.ncard + F.ncard`. -/
lemma ncard_liftStarTree [Finite V] (v : V) (U : Set ({v}ᶜ : Set V))
    (F : Set (Sym2 ({v}ᶜ : Set V))) :
    (liftStarTree v U F).ncard = U.ncard + F.ncard := by
  have hdisj : Disjoint ((fun u : ({v}ᶜ : Set V) ↦ s(v, u.1)) '' U)
      (Sym2.map Subtype.val '' F) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨e, -, heq⟩
    induction e using Sym2.ind with | _ a b =>
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact a.2 h1
    · exact b.2 h2
  have hinjU : Function.Injective (fun u : ({v}ᶜ : Set V) ↦ s(v, u.1)) := fun u₁ u₂ h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨_, h2⟩
    · exact Subtype.ext h2
    · exact (u₁.2 h2).elim
  rw [liftStarTree_def, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective U hinjU,
    Set.ncard_image_of_injective F (Sym2.map.injective Subtype.val_injective)]

@[reducible]
private def liftSubgraphHom (v : V) (U : Set ({v}ᶜ : Set V)) (F : Set (Sym2 ({v}ᶜ : Set V))) :
    SimpleGraph.fromEdgeSet F →g SimpleGraph.fromEdgeSet (liftStarTree v U F) where
  toFun := Subtype.val
  map_rel' {x y} hxy :=
    ⟨Or.inr ⟨s(x, y), hxy.1, rfl⟩, Subtype.coe_ne_coe.mpr hxy.2⟩

private lemma walk_lift_avoid_root {v : V} {U : Set ({v}ᶜ : Set V)}
    {F : Set (Sym2 ({v}ᶜ : Set V))} {a b : V}
    (p : (SimpleGraph.fromEdgeSet (liftStarTree v U F)).Walk a b)
    (ha : a ∈ ({v}ᶜ : Set V)) (hb : b ∈ ({v}ᶜ : Set V)) (hnot : v ∉ p.support) :
    ∃ q : (SimpleGraph.fromEdgeSet F).Walk ⟨a, ha⟩ ⟨b, hb⟩,
      q.map (liftSubgraphHom v U F) = p := by
  induction p with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons u w z hadj r ih =>
    have hw : w ∈ ({v}ᶜ : Set V) := fun hwv ↦ hnot <|
      List.mem_cons_of_mem _ ((Set.mem_singleton_iff.mp hwv) ▸ r.start_mem_support)
    have hnot_r : v ∉ r.support := fun hvr ↦ hnot (List.mem_cons_of_mem _ hvr)
    obtain ⟨q', hq'⟩ := ih hw hb hnot_r
    have heF : s(⟨u, ha⟩, ⟨w, hw⟩) ∈ F := by
      rw [← preimage_liftStarTree U F]; exact hadj.1
    have hadjF : (SimpleGraph.fromEdgeSet F).Adj ⟨u, ha⟩ ⟨w, hw⟩ :=
      ⟨heF, Subtype.coe_ne_coe.mp hadj.2⟩
    exact ⟨Walk.cons hadjF q', by rw [Walk.map_cons, hq']⟩

private lemma liftStarTree_structure {G : SimpleGraph V} {v : V} {U : Set ({v}ᶜ : Set V)}
    (hU : ∀ u ∈ U, G.Adj v u.1) {F : Set (Sym2 ({v}ᶜ : Set V))}
    (hrf : IsRootedForestOn (G.induce ({v}ᶜ : Set V)) U F) :
    IsRootedTreeAt G v (liftStarTree v U F) ∧
      rootedTreeVerts v (liftStarTree v U F) =
        insert v (Subtype.val '' rootedForestVerts U F) ∧
      ∀ (u : ({v}ᶜ : Set V)) (_ : u ∈ U) (x : ({v}ᶜ : Set V)),
        (SimpleGraph.fromEdgeSet F).Reachable u x →
          (SimpleGraph.fromEdgeSet (liftStarTree v U F)).dist v x.1 =
            (SimpleGraph.fromEdgeSet F).dist u x + 1 := by
  classical
  let T := liftStarTree v U F
  let homF : SimpleGraph.fromEdgeSet F →g SimpleGraph.fromEdgeSet T :=
    ⟨Subtype.val, fun {a b} hab ↦ ⟨Or.inr ⟨s(a, b), hab.1, rfl⟩, Subtype.coe_ne_coe.mpr hab.2⟩⟩
  have hadj_vu : ∀ u ∈ U, (SimpleGraph.fromEdgeSet T).Adj v u.1 := fun u hu ↦
    ⟨Or.inl ⟨u, hu, rfl⟩, (hU u hu).ne⟩
  have hsub : T ⊆ G.edgeSet := by
    rintro _ (⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
    · exact G.mem_edgeSet.mpr (hU u hu)
    · induction e using Sym2.ind with | _ a b =>
      exact G.mem_edgeSet.mpr ((G.induce _).mem_edgeSet.mp (hrf.subset_edgeSet he))
  have hacyc : (SimpleGraph.fromEdgeSet T).IsAcyclic := by
    intro a c hc
    by_cases hv : v ∈ c.support
    · let c' := c.rotate v hv
      have hc' : c'.IsCycle := hc.rotate hv
      cases hc'_eq : c' with
      | nil => exact hc'.ne_nil hc'_eq
      | @cons _ w₁ _ h₁ p₁ =>
        rw [hc'_eq] at hc'
        obtain ⟨hp₁_path, hnot_e₁⟩ := (Walk.cons_isCycle_iff p₁ h₁).mp hc'
        have hp₁_rev_path : p₁.reverse.IsPath := hp₁_path.reverse
        cases hrev_eq : p₁.reverse with
        | nil => exact h₁.ne rfl
        | @cons _ w₂ _ h₂ q' =>
          rw [hrev_eq] at hp₁_rev_path
          obtain ⟨_, hv_not_q'⟩ := (Walk.cons_isPath_iff h₂ q').mp hp₁_rev_path
          have hw₁_ne : w₁ ∈ ({v}ᶜ : Set V) := h₁.ne.symm
          have hw₂_ne : w₂ ∈ ({v}ᶜ : Set V) := h₂.ne.symm
          have hu₁ : (⟨w₁, hw₁_ne⟩ : ({v}ᶜ : Set V)) ∈ U :=
            (mem_liftStarTree_v_iff ⟨w₁, hw₁_ne⟩).mp h₁.1
          have hu₂ : (⟨w₂, hw₂_ne⟩ : ({v}ᶜ : Set V)) ∈ U :=
            (mem_liftStarTree_v_iff ⟨w₂, hw₂_ne⟩).mp h₂.1
          have hu_ne : (⟨w₁, hw₁_ne⟩ : ({v}ᶜ : Set V)) ≠ ⟨w₂, hw₂_ne⟩ := fun heq ↦ by
            have hw_eq : w₁ = w₂ := congrArg Subtype.val heq
            have hm : s(v, w₂) ∈ p₁.reverse.edges := by rw [hrev_eq]; simp
            rw [Walk.edges_reverse, List.mem_reverse, ← hw_eq] at hm
            exact hnot_e₁ hm
          have hv_not_qrev : v ∉ q'.reverse.support := by
            rw [Walk.support_reverse, List.mem_reverse]; exact hv_not_q'
          obtain ⟨qf, _⟩ := walk_lift_avoid_root q'.reverse hw₁_ne hw₂_ne hv_not_qrev
          exact hrf.pairwise_not_reachable hu₁ hu₂ hu_ne ⟨qf⟩
    · have ha : a ∈ ({v}ᶜ : Set V) := fun hav ↦ hv (hav ▸ c.start_mem_support)
      obtain ⟨qf, hqf⟩ := walk_lift_avoid_root c ha ha hv
      exact hrf.isAcyclic qf
        ((Walk.isCycle_map_iff_of_injective Subtype.val_injective).mp (hqf.symm ▸ hc))
  have hreach_of_mem : ∀ (u : ({v}ᶜ : Set V)), u ∈ U → ∀ x : ({v}ᶜ : Set V),
      (SimpleGraph.fromEdgeSet F).Reachable u x →
      (SimpleGraph.fromEdgeSet T).Reachable v x.1 := fun u hu x ⟨qf⟩ ↦
    ⟨Walk.cons (hadj_vu u hu) (qf.map homF)⟩
  have hrt : IsRootedTreeAt G v T := by
    rw [isRootedTreeAt_iff]
    refine ⟨hsub, hacyc, ?_⟩
    rintro _ (⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨v, Sym2.mem_mk_left v u.1, .refl v⟩
    · obtain ⟨w, hw, u, hu, hruw⟩ := hrf.2.2.1 e he
      induction e using Sym2.ind with | _ a b =>
      refine ⟨w.1, ?_, hreach_of_mem u hu w hruw⟩
      rcases Sym2.mem_iff.mp hw with hwa | hwb
      · rw [hwa]; exact Sym2.mem_mk_left a.1 b.1
      · rw [hwb]; exact Sym2.mem_mk_right a.1 b.1
  have hverts : rootedTreeVerts v T = insert v (Subtype.val '' rootedForestVerts U F) := by
    ext z; simp only [mem_rootedTreeVerts_iff, Set.mem_insert_iff, Set.mem_image,
      mem_rootedForestVerts_iff]
    refine ⟨fun hr ↦ ?_, ?_⟩
    · by_cases hzv : z = v
      · exact Or.inl hzv
      · obtain ⟨p, hp⟩ := hr.exists_isPath
        cases p with
        | nil => exact (hzv rfl).elim
        | @cons _ w _ h₁ q =>
          obtain ⟨_, hv_not_q⟩ := (Walk.cons_isPath_iff h₁ q).mp hp
          have hw : w ∈ ({v}ᶜ : Set V) := h₁.ne.symm
          have hu : (⟨w, hw⟩ : ({v}ᶜ : Set V)) ∈ U :=
            (mem_liftStarTree_v_iff ⟨w, hw⟩).mp h₁.1
          obtain ⟨qf, _⟩ := walk_lift_avoid_root q hw hzv hv_not_q
          exact Or.inr ⟨⟨z, hzv⟩, ⟨⟨w, hw⟩, hu, ⟨qf⟩⟩, rfl⟩
    · rintro (hzv | ⟨x, ⟨u, hu, hrux⟩, rfl⟩)
      · rw [hzv]
      · exact hreach_of_mem u hu x hrux
  refine ⟨hrt, hverts, fun u hu x hrux ↦ ?_⟩
  apply le_antisymm
  · obtain ⟨qf, _, hqf⟩ := hrux.exists_path_of_dist
    exact (dist_le (Walk.cons (hadj_vu u hu) (qf.map homF))).trans_eq (by simp [hqf])
  · obtain ⟨p, hp, hp_len⟩ := (hreach_of_mem u hu x hrux).exists_path_of_dist
    revert hp hp_len
    generalize hx_val : x.1 = z at p
    rintro hp hp_len
    cases p with
    | nil => exact (x.2 hx_val).elim
    | @cons _ w _ h₁ q =>
      subst hx_val
      obtain ⟨_, hv_not_q⟩ := (Walk.cons_isPath_iff h₁ q).mp hp
      have hw : w ∈ ({v}ᶜ : Set V) := h₁.ne.symm
      have hu' : (⟨w, hw⟩ : ({v}ᶜ : Set V)) ∈ U :=
        (mem_liftStarTree_v_iff ⟨w, hw⟩).mp h₁.1
      obtain ⟨qf, hqf_map⟩ := walk_lift_avoid_root q hw x.2 hv_not_q
      have hu_eq : (⟨w, hw⟩ : ({v}ᶜ : Set V)) = u := by
        by_contra hne
        exact hrf.pairwise_not_reachable hu' hu hne (Reachable.trans ⟨qf⟩ hrux.symm)
      have hlen_q : qf.length = q.length :=
        (qf.length_map (liftSubgraphHom v U F)).symm.trans
          (congrArg (fun r : (SimpleGraph.fromEdgeSet (liftStarTree v U F)).Walk w x.1 ↦ r.length)
            hqf_map)
      have hd_le : (SimpleGraph.fromEdgeSet F).dist u x ≤ qf.length := by
        rw [← hu_eq]; exact dist_le qf
      rw [Walk.length_cons] at hp_len
      dsimp only [T] at hp_len
      omega

/-- Splitting a rooted tree `T` at `v` into its root neighborhood `U` and `G - v` forest `F`. -/
lemma rootSplit_of_isRootedTreeAt {G : SimpleGraph V} {v : V} {T : Set (Sym2 V)}
    (hT : IsRootedTreeAt G v T) :
    let U : Set ({v}ᶜ : Set V) := {u | s(v, u.1) ∈ T}
    let F : Set (Sym2 ({v}ᶜ : Set V)) := {e | Sym2.map Subtype.val e ∈ T}
    T = liftStarTree v U F ∧ (∀ u ∈ U, G.Adj v u.1) ∧
      IsRootedForestOn (G.induce ({v}ᶜ : Set V)) U F := by
  classical
  intro U F
  have hU_adj : ∀ u ∈ U, G.Adj v u.1 := fun u hu ↦ G.mem_edgeSet.mp (hT.subset_edgeSet hu)
  have hT_eq : T = liftStarTree v U F := by
    apply Set.Subset.antisymm
    · intro e he
      induction e using Sym2.ind with | _ a b =>
      have hab : G.Adj a b := G.mem_edgeSet.mp (hT.subset_edgeSet he)
      by_cases hav : a = v
      · subst hav
        exact Or.inl ⟨⟨b, hab.ne.symm⟩, he, rfl⟩
      · by_cases hbv : b = v
        · subst hbv
          exact Or.inl ⟨⟨a, hab.ne⟩, show s(b, a) ∈ T by rwa [Sym2.eq_swap], Sym2.eq_swap⟩
        · exact Or.inr ⟨s(⟨a, hav⟩, ⟨b, hbv⟩), he, rfl⟩
    · rintro _ (⟨u, hu, rfl⟩ | ⟨e, he, rfl⟩)
      · exact hu
      · exact he
  let hom : SimpleGraph.fromEdgeSet F →g SimpleGraph.fromEdgeSet T :=
    ⟨Subtype.val, fun {a b} hab ↦ ⟨hab.1, Subtype.coe_ne_coe.mpr hab.2⟩⟩
  refine ⟨hT_eq, hU_adj, fun e he ↦ ?_, hT.isAcyclic.comap hom Subtype.val_injective,
    fun e he ↦ ?_, fun u₁ hu₁ u₂ hu₂ hne ⟨qf⟩ ↦ ?_⟩
  · induction e using Sym2.ind with | _ a b =>
    exact (G.induce _).mem_edgeSet.mpr (G.mem_edgeSet.mp (hT.subset_edgeSet he))
  · induction e using Sym2.ind with | _ a b =>
    obtain ⟨p, hp⟩ := (hT.reachable_of_mem_edge he (Sym2.mem_mk_left a.1 b.1)).exists_isPath
    revert hp
    generalize ha_val : a.1 = z at p
    intro hp
    cases p with
    | nil => exact (a.2 ha_val).elim
    | @cons _ w _ h₁ q =>
      subst ha_val
      obtain ⟨_, hv_not_q⟩ := (Walk.cons_isPath_iff h₁ q).mp hp
      have hw : w ∈ ({v}ᶜ : Set V) := h₁.ne.symm
      let q' := q.map (Hom.ofLE (fromEdgeSet_mono (show T ⊆ liftStarTree v U F from hT_eq.le)))
      have hv_not_q' : v ∉ q'.support := by
        rw [Walk.support_map]; simpa using hv_not_q
      obtain ⟨qf, _⟩ := walk_lift_avoid_root q' hw a.2 hv_not_q'
      exact ⟨a, Sym2.mem_mk_left a b, ⟨w, hw⟩, h₁.1, ⟨qf⟩⟩
  · obtain ⟨p, hp⟩ := qf.toPath
    have hpT : (p.map hom).IsPath := hp.map Subtype.val_injective
    have hv_not_pT : v ∉ (p.map hom).support := by
      intro hv_mem
      obtain ⟨z, -, hzv⟩ := List.mem_map.mp (Walk.support_map hom p ▸ hv_mem)
      exact z.2 hzv
    have h₁ : (SimpleGraph.fromEdgeSet T).Adj v u₁.1 := ⟨hu₁, (hU_adj u₁ hu₁).ne⟩
    have h₂ : (SimpleGraph.fromEdgeSet T).Adj u₂.1 v :=
      ⟨show s(u₂.1, v) ∈ T by rw [Sym2.eq_swap]; exact hu₂, (hU_adj u₂ hu₂).ne'⟩
    have hc : (Walk.cons h₁ ((p.map hom).concat h₂)).IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hpT.concat hv_not_pT h₂, ?_⟩
      rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton, not_or]
      refine ⟨fun hm ↦ ?_, fun heq ↦ hne (Subtype.ext ?_)⟩
      · obtain ⟨e', -, hmap⟩ := List.mem_map.mp (Walk.edges_map hom p ▸ hm)
        induction e' using Sym2.ind with | _ x y =>
        rcases Sym2.eq_iff.mp hmap with ⟨hxv, _⟩ | ⟨_, hyv⟩
        · exact x.2 hxv
        · exact y.2 hyv
      · rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact (u₂.2 h1.symm).elim
        · exact h2
    exact hT.isAcyclic _ hc

/-- Complement graph isomorphism between `G \ V(vU ∪ F)` and `(G - v) \ V_U(F)`. -/
def induceComplLiftIso (G : SimpleGraph V) {v : V} {U : Set ({v}ᶜ : Set V)}
    (hU : ∀ u ∈ U, G.Adj v u.1) {F : Set (Sym2 ({v}ᶜ : Set V))}
    (hrf : IsRootedForestOn (G.induce ({v}ᶜ : Set V)) U F) :
    G.induce (rootedTreeVerts v (liftStarTree v U F))ᶜ ≃g
      (G.induce ({v}ᶜ : Set V)).induce (rootedForestVerts U F)ᶜ := by
  have hverts := (liftStarTree_structure hU hrf).2.1
  have hmem : ∀ z : V, z ∈ (rootedTreeVerts v (liftStarTree v U F))ᶜ ↔
      ∃ hz : z ∈ ({v}ᶜ : Set V), (⟨z, hz⟩ : ({v}ᶜ : Set V)) ∈ (rootedForestVerts U F)ᶜ := by
    intro z; rw [Set.mem_compl_iff, hverts, Set.mem_insert_iff, Set.mem_image, not_or]
    refine ⟨fun ⟨hzv, hnot⟩ ↦ ⟨hzv, fun hm ↦ hnot ⟨⟨z, hzv⟩, hm, rfl⟩⟩,
      fun ⟨hzv, hnot⟩ ↦ ⟨hzv, fun ⟨w, hw, hwz⟩ ↦
        hnot ((show w = ⟨z, hzv⟩ from Subtype.ext hwz) ▸ hw)⟩⟩
  exact
    { toEquiv :=
        { toFun := fun x ↦ ⟨⟨x.1, (hmem x.1).mp x.2 |>.1⟩, (hmem x.1).mp x.2 |>.2⟩
          invFun := fun y ↦ ⟨y.1.1, (hmem y.1.1).mpr ⟨y.1.2, y.2⟩⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := Iff.rfl }

/-- Singleton-$U$ equivalence between $\star$-trees of `G` at `v` of the form `liftStarTree v {u} F`
and $\star$-trees `F` of `G - v` at `u` when `v` is `linV`-smallest in `G` and `u` is
`linV'`-smallest in `G - v`. -/
theorem liftStarTree_singleton_iff [Finite V] {G : SimpleGraph V} {linV : LinearOrder V}
    (ord : LinearOrder (Sym2 V)) {v : V} (hv : ∀ x : V, linV.le v x)
    {u : ({v}ᶜ : Set V)} (hu_adj : G.Adj v u.1)
    {linV' : LinearOrder ({v}ᶜ : Set V)} (hu_min : ∀ x : ({v}ᶜ : Set V), linV'.le u x)
    (F : Set (Sym2 ({v}ᶜ : Set V))) :
    IsStarTreeAt G linV ord v (liftStarTree v {u} F) ↔
      IsStarTreeAt (G.induce ({v}ᶜ : Set V)) linV'
        (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) u F := by
  let G' := G.induce ({v}ᶜ : Set V)
  let ord' := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set V)))
  let T := liftStarTree v {u} F
  have hU_adj : ∀ w ∈ ({u} : Set ({v}ᶜ : Set V)), G.Adj v w.1 := fun w hw ↦
    (Set.mem_singleton_iff.mp hw) ▸ hu_adj
  rw [isStarTreeAt_iff_of_le (fun x _ ↦ hv x), isStarTreeAt_iff_of_le (fun x _ ↦ hu_min x)]
  refine ⟨fun ⟨hstT, hminT⟩ ↦ ?_, fun ⟨hstF, hminF⟩ ↦ ?_⟩
  · obtain ⟨hT_eq, -, hrf'⟩ := rootSplit_of_isRootedTreeAt hstT.isRootedTreeAt
    have hU_eq : {w : ({v}ᶜ : Set V) | s(v, w.1) ∈ T} = {u} := by
      ext w; exact mem_liftStarTree_v_iff w
    have hF_eq : {e : Sym2 ({v}ᶜ : Set V) | Sym2.map Subtype.val e ∈ T} = F :=
      preimage_liftStarTree {u} F
    have hrfF : IsRootedTreeAt G' u F := by
      rw [isRootedTreeAt_def]; rwa [hU_eq, hF_eq] at hrf'
    obtain ⟨_, hvertsT, hdistT⟩ := liftStarTree_structure hU_adj hrfF
    have hstF : IsStableRootedTreeAt G' u F := by
      rw [isStableRootedTreeAt_iff]
      refine ⟨hrfF, fun k a ha b hb hab hadj ↦ ?_⟩
      exact hstT.2 v (Set.mem_singleton v) (k + 1)
        ⟨by rw [mem_rootedTreeVerts_iff.symm, hvertsT]; exact Or.inr ⟨a, ⟨u, rfl, ha.1⟩, rfl⟩,
          (hdistT u rfl a ha.1).trans (congrArg (· + 1) ha.2)⟩
        ⟨by rw [mem_rootedTreeVerts_iff.symm, hvertsT]; exact Or.inr ⟨b, ⟨u, rfl, hb.1⟩, rfl⟩,
          (hdistT u rfl b hb.1).trans (congrArg (· + 1) hb.2)⟩
        (Subtype.coe_ne_coe.mpr hab) hadj
    refine ⟨hstF, fun a a' b hadjF hdab hadjG' ha'S hda' ↦ ?_⟩
    have hra : (SimpleGraph.fromEdgeSet F).Reachable u a :=
      hrfF.reachable_of_mem_edge hadjF.1 (Sym2.mem_mk_left a b)
    have hrb : (SimpleGraph.fromEdgeSet F).Reachable u b :=
      hrfF.reachable_of_mem_edge hadjF.1 (Sym2.mem_mk_right a b)
    have hadjT : (SimpleGraph.fromEdgeSet T).Adj a.1 b.1 :=
      ⟨Or.inr ⟨s(a, b), hadjF.1, rfl⟩, Subtype.coe_ne_coe.mpr hadjF.2⟩
    have ha'T : a'.1 ∈ rootedTreeVerts v T := by
      rw [hvertsT]; exact Or.inr ⟨a', ⟨u, rfl, ha'S⟩, rfl⟩
    exact hminT hadjT
      (by
        dsimp only [Function.Embedding.subtype_apply]
        rw [hdistT u rfl a hra, hdistT u rfl b hrb]; omega)
      hadjG' ha'T
      (by
        dsimp only [Function.Embedding.subtype_apply]
        rw [hdistT u rfl a' ha'S, hdistT u rfl a hra]; omega)
  · have hrfF : IsRootedTreeAt G' u F := hstF.isRootedTreeAt
    obtain ⟨hrtT, hvertsT, hdistT⟩ := liftStarTree_structure hU_adj hrfF
    have hmemT : ∀ z : V, (SimpleGraph.fromEdgeSet T).Reachable v z →
        z = v ∨ ∃ w : ({v}ᶜ : Set V), (SimpleGraph.fromEdgeSet F).Reachable u w ∧ w.1 = z := by
      intro z hz
      have hzm : z ∈ insert v (Subtype.val '' rootedForestVerts {u} F) := by
        rw [← hvertsT, mem_rootedTreeVerts_iff]; exact hz
      rcases hzm with hzv | ⟨w, ⟨r, hru, hrw⟩, hwz⟩
      · exact Or.inl hzv
      · rw [Set.mem_singleton_iff.mp hru] at hrw
        exact Or.inr ⟨w, hrw, hwz⟩
    have hstT : IsStableRootedTreeAt G v T := by
      rw [isStableRootedTreeAt_iff]
      refine ⟨hrtT, fun k x hx y hy hxy hadj ↦ ?_⟩
      rcases eq_or_ne x v with hxv | hxv
      · have hxk : (SimpleGraph.fromEdgeSet T).dist v v = k := hxv ▸ hx.2
        rw [SimpleGraph.dist_self] at hxk
        have hyv : y = v := by
          rcases hmemT y hy.1 with hyv | ⟨y', hry, hyeq⟩
          · exact hyv
          · subst hyeq
            have hdy := hdistT u rfl y' hry
            have hyk := hy.2; dsimp only [T] at hyk hxk; omega
        exact hxy (hxv.trans hyv.symm)
      · rcases eq_or_ne y v with hyv | hyv
        · have hyk : (SimpleGraph.fromEdgeSet T).dist v v = k := hyv ▸ hy.2
          rw [SimpleGraph.dist_self] at hyk
          rcases hmemT x hx.1 with hxv' | ⟨x', hrx, hxeq⟩
          · exact (hxv hxv').elim
          · subst hxeq
            have hdx := hdistT u rfl x' hrx
            have hxk := hx.2; dsimp only [T] at hxk hyk; omega
        · obtain ⟨x', hrx, hxeq⟩ := (hmemT x hx.1).resolve_left hxv
          obtain ⟨y', hry, hyeq⟩ := (hmemT y hy.1).resolve_left hyv
          subst hxeq hyeq
          have hdx := (hdistT u rfl x' hrx).symm.trans hx.2
          have hdy := (hdistT u rfl y' hry).symm.trans hy.2
          have hk1 : 1 ≤ k := by omega
          exact hstF.2 u (Set.mem_singleton u) (k - 1)
            ⟨hrx, by omega⟩ ⟨hry, by omega⟩ (Subtype.coe_ne_coe.mp hxy) hadj
    refine ⟨hstT, fun x x' y hadjT hdxy hadjG hx'S hdx' ↦ ?_⟩
    rcases eq_or_ne x v with hxv | hxv
    · rw [hxv, SimpleGraph.dist_self] at hdx'
      have hx'v : x' = v := by
        rcases hmemT x' hx'S with hx'v | ⟨w, hrw, hweq⟩
        · exact hx'v
        · subst hweq; have := hdistT u rfl w hrw; omega
      rw [hxv, hx'v]; exact @le_refl (Sym2 V) ord.toPreorder _
    · have hxS := hrtT.reachable_of_mem_edge hadjT.1 (Sym2.mem_mk_left x y)
      have hyS := hrtT.reachable_of_mem_edge hadjT.1 (Sym2.mem_mk_right x y)
      obtain ⟨a, hra, rfl⟩ := (hmemT x hxS).resolve_left hxv
      have hda := hdistT u rfl a hra
      have hyv : y ≠ v := by rintro rfl; rw [SimpleGraph.dist_self] at hdxy; omega
      have hx'v : x' ≠ v := by rintro rfl; rw [SimpleGraph.dist_self] at hdx'; omega
      obtain ⟨b, hrb, rfl⟩ := (hmemT y hyS).resolve_left hyv
      obtain ⟨a', hra', rfl⟩ := (hmemT x' hx'S).resolve_left hx'v
      have hdb := hdistT u rfl b hrb
      have hda' := hdistT u rfl a' hra'
      have heF : s(a, b) ∈ F := by rw [← preimage_liftStarTree {u} F]; exact hadjT.1
      exact hminF ⟨heF, Subtype.coe_ne_coe.mp hadjT.2⟩ (by omega) hadjG hra' (by omega)

/-- Pair-$U$ forward reduction: if `liftStarTree v {u₁, u₂} F` is a $\star$-tree at `v` in `G` (with
`v` `linV`-smallest) and `u₁ < u₂` are the two `linV'`-smallest vertices of `G - v`, then `F` is a
rooted forest and rooted $\star$-forest on `{u₁, u₂}` in `G - v`. -/
theorem isStarForestOn_of_liftStarTree_pair [Finite V] {G : SimpleGraph V} {linV : LinearOrder V}
    (ord : LinearOrder (Sym2 V)) {v : V} (hv : ∀ x : V, linV.le v x)
    {u₁ u₂ : ({v}ᶜ : Set V)} (hne : u₁ ≠ u₂) (hu₁_adj : G.Adj v u₁.1) (hu₂_adj : G.Adj v u₂.1)
    {linV' : LinearOrder ({v}ᶜ : Set V)}
    (hu₁_min : ∀ x : ({v}ᶜ : Set V), linV'.le u₁ x)
    (hu₂_min : ∀ x : ({v}ᶜ : Set V), x ≠ u₁ → linV'.le u₂ x)
    {F : Set (Sym2 ({v}ᶜ : Set V))}
    (hstar : IsStarTreeAt G linV ord v (liftStarTree v {u₁, u₂} F)) :
    IsRootedForestOn (G.induce ({v}ᶜ : Set V)) {u₁, u₂} F ∧
      IsStarForestOn (G.induce ({v}ᶜ : Set V)) linV'
        (comapEdgeLinearOrder ord (Function.Embedding.subtype _)) {u₁, u₂} F := by
  let G' := G.induce ({v}ᶜ : Set V)
  let ord' := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set V)))
  let T := liftStarTree v {u₁, u₂} F
  obtain ⟨hstT, hminT⟩ := (isStarTreeAt_iff_of_le (fun x _ ↦ hv x)).mp hstar
  obtain ⟨_, -, hrf'⟩ := rootSplit_of_isRootedTreeAt hstT.isRootedTreeAt
  have hU_eq : {w : ({v}ᶜ : Set V) | s(v, w.1) ∈ T} = {u₁, u₂} := by
    ext w; exact mem_liftStarTree_v_iff w
  have hF_eq : {e : Sym2 ({v}ᶜ : Set V) | Sym2.map Subtype.val e ∈ T} = F :=
    preimage_liftStarTree {u₁, u₂} F
  have hrf : IsRootedForestOn G' {u₁, u₂} F := by rwa [hU_eq, hF_eq] at hrf'
  have hnr : ¬ (SimpleGraph.fromEdgeSet F).Reachable u₁ u₂ :=
    hrf.pairwise_not_reachable (Or.inl rfl) (Or.inr rfl) hne
  refine ⟨hrf, (isStarForestOn_pair_iff_of_not_reachable hne hnr).mpr ⟨hrf, ?_⟩⟩
  have hU_adj : ∀ w ∈ ({u₁, u₂} : Set ({v}ᶜ : Set V)), G.Adj v w.1 := by
    rintro w (rfl | rfl) <;> assumption
  obtain ⟨_, hvertsT, hdistT⟩ := liftStarTree_structure hU_adj hrf
  have hcomp_star : ∀ (u : ({v}ᶜ : Set V)), u ∈ ({u₁, u₂} : Set ({v}ᶜ : Set V)) →
      (∀ x ∈ rootedTreeVerts u {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w},
        linV'.le u x) →
      IsStarTreeAt G' linV' ord' u
        {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w} := by
    intro u huU hu_le
    let Fu := {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u w}
    have hFu_sub : Fu ⊆ F := fun _ h ↦ h.1
    have hr_Fu : ∀ x : ({v}ᶜ : Set V),
        (SimpleGraph.fromEdgeSet Fu).Reachable u x ↔
          (SimpleGraph.fromEdgeSet F).Reachable u x := fun x ↦ by
      refine ⟨fun hr ↦ hr.mono (fromEdgeSet_mono hFu_sub), fun ⟨p⟩ ↦ ⟨p.transfer _ ?_⟩⟩
      intro e he
      have heF : e ∈ F := hrf.edgeSet_fromEdgeSet ▸ p.edges_subset_edgeSet he
      rw [SimpleGraph.edgeSet_fromEdgeSet]
      refine ⟨⟨heF, ?_⟩, G'.edgeSet_subset_compl_diagSet (hrf.subset_edgeSet heF)⟩
      induction e using Sym2.ind with | _ a b =>
      exact ⟨a, Sym2.mem_mk_left a b, walk_reachable_supp p (p.fst_mem_support_of_mem_edges he)⟩
    have hd_Fu : ∀ x : ({v}ᶜ : Set V), (SimpleGraph.fromEdgeSet F).Reachable u x →
        (SimpleGraph.fromEdgeSet Fu).dist u x = (SimpleGraph.fromEdgeSet F).dist u x := by
      intro x hrF
      have hrFu := (hr_Fu x).mpr hrF
      apply le_antisymm
      · obtain ⟨p, _, hp⟩ := hrF.exists_path_of_dist
        have htr : ∀ e ∈ p.edges, e ∈ (SimpleGraph.fromEdgeSet Fu).edgeSet := fun e he ↦ by
          have heF : e ∈ F := hrf.edgeSet_fromEdgeSet ▸ p.edges_subset_edgeSet he
          rw [SimpleGraph.edgeSet_fromEdgeSet]
          refine ⟨⟨heF, ?_⟩, G'.edgeSet_subset_compl_diagSet (hrf.subset_edgeSet heF)⟩
          induction e using Sym2.ind with | _ a b =>
          exact ⟨a, Sym2.mem_mk_left a b, walk_reachable_supp p (p.fst_mem_support_of_mem_edges he)⟩
        exact (dist_le (p.transfer _ htr)).trans_eq ((p.length_transfer _).trans hp)
      · obtain ⟨q, _, hq⟩ := hrFu.exists_path_of_dist
        exact (dist_le (q.map (Hom.ofLE (fromEdgeSet_mono hFu_sub)))).trans_eq
          ((q.length_map _).trans hq)
    have hrtFu : IsRootedTreeAt G' u Fu := by
      rw [isRootedTreeAt_iff]
      refine ⟨hFu_sub.trans hrf.subset_edgeSet,
        hrf.isAcyclic.anti (fromEdgeSet_mono hFu_sub), fun e he ↦ ?_⟩
      obtain ⟨w, hw, hr⟩ := he.2
      exact ⟨w, hw, (hr_Fu w).mpr hr⟩
    rw [isStarTreeAt_iff_of_le hu_le]
    have hstFu : IsStableRootedTreeAt G' u Fu := by
      rw [isStableRootedTreeAt_iff]
      refine ⟨hrtFu, fun k a ha b hb hab hadj ↦ ?_⟩
      have hraF := (hr_Fu a).mp ha.1
      have hrbF := (hr_Fu b).mp hb.1
      exact hstT.2 v (Set.mem_singleton v) (k + 1)
        ⟨by rw [mem_rootedTreeVerts_iff.symm, hvertsT]; exact Or.inr ⟨a, ⟨u, huU, hraF⟩, rfl⟩,
          (hdistT u huU a hraF).trans (congrArg (· + 1) ((hd_Fu a hraF).symm.trans ha.2))⟩
        ⟨by rw [mem_rootedTreeVerts_iff.symm, hvertsT]; exact Or.inr ⟨b, ⟨u, huU, hrbF⟩, rfl⟩,
          (hdistT u huU b hrbF).trans (congrArg (· + 1) ((hd_Fu b hrbF).symm.trans hb.2))⟩
        (Subtype.coe_ne_coe.mpr hab) hadj
    refine ⟨hstFu, fun a a' b hadjFu hdab hadjG' ha'S hda' ↦ ?_⟩
    have hraF := (hr_Fu a).mp (hrtFu.reachable_of_mem_edge hadjFu.1 (Sym2.mem_mk_left a b))
    have hrbF := (hr_Fu b).mp (hrtFu.reachable_of_mem_edge hadjFu.1 (Sym2.mem_mk_right a b))
    have hra'F := (hr_Fu a').mp ha'S
    have hadjT : (SimpleGraph.fromEdgeSet T).Adj a.1 b.1 :=
      ⟨Or.inr ⟨s(a, b), hadjFu.1.1, rfl⟩, Subtype.coe_ne_coe.mpr hadjFu.2⟩
    have ha'T : a'.1 ∈ rootedTreeVerts v T := by
      rw [hvertsT]; exact Or.inr ⟨a', ⟨u, huU, hra'F⟩, rfl⟩
    exact hminT hadjT
      (by
        dsimp only [Function.Embedding.subtype_apply]
        change (SimpleGraph.fromEdgeSet Fu).dist u a + 1 =
          (SimpleGraph.fromEdgeSet Fu).dist u b at hdab
        rw [hdistT u huU a hraF, hdistT u huU b hrbF, ← hd_Fu a hraF, ← hd_Fu b hrbF]; omega)
      hadjG' ha'T
      (by
        dsimp only [Function.Embedding.subtype_apply]
        change (SimpleGraph.fromEdgeSet Fu).dist u a' =
          (SimpleGraph.fromEdgeSet Fu).dist u a at hda'
        rw [hdistT u huU a' hra'F, hdistT u huU a hraF, ← hd_Fu a' hra'F, ← hd_Fu a hraF]; omega)
  refine ⟨hcomp_star u₁ (Or.inl rfl) (fun x _ ↦ hu₁_min x),
    hcomp_star u₂ (Or.inr rfl) fun x hx ↦ hu₂_min x fun hxu₁ ↦ hnr ?_⟩
  rw [mem_rootedTreeVerts_iff, hxu₁] at hx
  exact (hx.mono (fromEdgeSet_mono
    (s := {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u₂ w}) (t := F)
    fun _ h ↦ h.1)).symm

/-- **Structure of bad two-neighbor rooted $\star$-forests** (sharp repaired form): when `v` is
`linV`-smallest in `G`, `ord = @edgeLexLinearOrder V linV`, `U = {u₁, u₂} ⊆ N(v)` is an independent
pair in `G` with `linV.lt u₁.1 u₂.1`, `u₁ < u₂` are the two `linV'`-smallest vertices of `G - v`,
and `F ∈ IsStarForestOn (G - v) linV' ord' {u₁, u₂}` satisfies
`¬ IsStarTreeAt G linV ord v (liftStarTree v {u₁, u₂} F)`, then `u₂` has at least one incident edge
in `SimpleGraph.fromEdgeSet F` (so `1 ≤ F.ncard`, and any single non-trivial component of `F`
contains `u₂`). -/
theorem bad_starForestOn_pair_structure [Finite V] {G : SimpleGraph V} {linV : LinearOrder V}
    {v : V} (hv : ∀ x : V, linV.le v x)
    {u₁ u₂ : ({v}ᶜ : Set V)} (hu_lt : linV.lt u₁.1 u₂.1)
    (hu₁_adj : G.Adj v u₁.1) (hu₂_adj : G.Adj v u₂.1) (hind : ¬ G.Adj u₁.1 u₂.1)
    {linV' : LinearOrder ({v}ᶜ : Set V)}
    (hu₁_min : ∀ x : ({v}ᶜ : Set V), linV'.le u₁ x)
    (_hu₂_min : ∀ x : ({v}ᶜ : Set V), x ≠ u₁ → linV'.le u₂ x)
    {F : Set (Sym2 ({v}ᶜ : Set V))}
    (hF : IsStarForestOn (G.induce ({v}ᶜ : Set V)) linV'
      (comapEdgeLinearOrder (@edgeLexLinearOrder V linV) (Function.Embedding.subtype _))
      {u₁, u₂} F)
    (hbad : ¬ IsStarTreeAt G linV (@edgeLexLinearOrder V linV) v
      (liftStarTree v {u₁, u₂} F)) :
    (∃ w : ({v}ᶜ : Set V), (SimpleGraph.fromEdgeSet F).Adj u₂ w) ∧
      1 ≤ F.ncard ∧
      ∀ C : (SimpleGraph.fromEdgeSet F).ConnectedComponent,
        (∀ C' : (SimpleGraph.fromEdgeSet F).ConnectedComponent,
          ¬ C'.supp.Subsingleton → C' = C) →
        u₂ ∈ C.supp := by
  let ord := @edgeLexLinearOrder V linV
  let G' := G.induce ({v}ᶜ : Set V)
  let ord' := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set V)))
  have hne : u₁ ≠ u₂ := fun h ↦
    @lt_irrefl V linV.toPreorder u₁.1 (congrArg Subtype.val h ▸ hu_lt)
  have hex_adj : ∃ w : ({v}ᶜ : Set V), (SimpleGraph.fromEdgeSet F).Adj u₂ w := by
    by_contra! hiso₂
    apply hbad
    have hnr_u₂ : ∀ x : ({v}ᶜ : Set V),
        (SimpleGraph.fromEdgeSet F).Reachable u₂ x ↔ x = u₂ := fun x ↦ by
      refine ⟨fun ⟨p⟩ ↦ ?_, fun h ↦ by rw [h]⟩
      cases p with
      | nil => rfl
      | @cons _ w _ hadj _ => exact (hiso₂ w hadj).elim
    have hnr : ¬ (SimpleGraph.fromEdgeSet F).Reachable u₁ u₂ := fun hr ↦
      hne ((hnr_u₂ u₁).mp hr.symm)
    obtain ⟨hrf, hstar₁, _⟩ :=
      (isStarForestOn_pair_iff_of_not_reachable (G := G') (linV := linV') (ord := ord')
        hne hnr).mp hF
    have hF₁_eq : {e ∈ F | ∃ w ∈ e, (SimpleGraph.fromEdgeSet F).Reachable u₁ w} = F := by
      refine Set.Subset.antisymm (fun _ h ↦ h.1) fun e he ↦ ⟨he, ?_⟩
      obtain ⟨u, hu, hall⟩ := hrf.reachable_forall_mem_of_mem he
      rcases hu with hu₁ | hu₂
      · rw [hu₁] at hall
        exact ⟨_, Sym2.out_fst_mem e, hall _ (Sym2.out_fst_mem e)⟩
      · exfalso
        rw [Set.mem_singleton_iff.mp hu₂] at hall
        induction e using Sym2.ind with | _ a b =>
        have ha : a = u₂ := (hnr_u₂ a).mp (hall a (Sym2.mem_mk_left a b))
        have hb : b = u₂ := (hnr_u₂ b).mp (hall b (Sym2.mem_mk_right a b))
        exact (G'.mem_edgeSet.mp (hrf.subset_edgeSet he)).ne (ha.trans hb.symm)
    rw [hF₁_eq] at hstar₁
    obtain ⟨hst₁, hmin₁⟩ := (isStarTreeAt_iff_of_le (fun x _ ↦ hu₁_min x)).mp hstar₁
    have hU_adj : ∀ w ∈ ({u₁, u₂} : Set ({v}ᶜ : Set V)), G.Adj v w.1 := by
      rintro w (hw₁ | hw₂)
      · rw [hw₁]; exact hu₁_adj
      · rw [Set.mem_singleton_iff.mp hw₂]; exact hu₂_adj
    obtain ⟨hrtT, hvertsT, hdistT⟩ := liftStarTree_structure hU_adj hrf
    let T := liftStarTree v {u₁, u₂} F
    have hmemT : ∀ z : V, (SimpleGraph.fromEdgeSet T).Reachable v z →
        z = v ∨ ∃ w ∈ rootedForestVerts {u₁, u₂} F, w.1 = z := fun z hz ↦ by
      have hzm : z ∈ insert v (Subtype.val '' rootedForestVerts {u₁, u₂} F) := by
        rw [← hvertsT, mem_rootedTreeVerts_iff]; exact hz
      exact hzm
    have hd_u₁ : (SimpleGraph.fromEdgeSet T).dist v u₁.1 = 1 := by
      simpa using hdistT u₁ (Or.inl rfl) u₁ (.refl u₁)
    have hd_u₂ : (SimpleGraph.fromEdgeSet T).dist v u₂.1 = 1 := by
      simpa using hdistT u₂ (Or.inr rfl) u₂ (.refl u₂)
    have hr_cases : ∀ x : ({v}ᶜ : Set V), x ∈ rootedForestVerts {u₁, u₂} F ↔
        x = u₂ ∨ (SimpleGraph.fromEdgeSet F).Reachable u₁ x := fun x ↦ by
      simp only [mem_rootedForestVerts_iff]
      refine ⟨fun ⟨u, hu, hr⟩ ↦ ?_, ?_⟩
      · rcases hu with hu₁ | hu₂
        · rw [hu₁] at hr; exact Or.inr hr
        · rw [Set.mem_singleton_iff.mp hu₂] at hr; exact Or.inl ((hnr_u₂ x).mp hr)
      · rintro (hx₂ | hr)
        · rw [hx₂]; exact ⟨u₂, Or.inr rfl, .refl u₂⟩
        · exact ⟨u₁, Or.inl rfl, hr⟩
    rw [isStarTreeAt_iff_of_le (fun x _ ↦ hv x)]
    have hstT : IsStableRootedTreeAt G v T := by
      rw [isStableRootedTreeAt_iff]
      refine ⟨hrtT, fun k x hx y hy hxy hadj ↦ ?_⟩
      rcases eq_or_ne x v with hxv | hxv
      · have hxk : (SimpleGraph.fromEdgeSet T).dist v v = k := hxv ▸ hx.2
        rw [SimpleGraph.dist_self] at hxk
        rcases hmemT y hy.1 with hyv | ⟨y', hy'm, rfl⟩
        · exact hxy (hxv.trans hyv.symm)
        · rcases (hr_cases y').mp hy'm with hy₂ | hry
          · have hyk := hy.2; rw [hy₂, hd_u₂] at hyk; omega
          · have := hdistT u₁ (Or.inl rfl) y' hry
            have hyk := hy.2; dsimp only [T] at hyk; omega
      · rcases eq_or_ne y v with hyv | hyv
        · have hyk : (SimpleGraph.fromEdgeSet T).dist v v = k := hyv ▸ hy.2
          rw [SimpleGraph.dist_self] at hyk
          obtain ⟨x', hx'm, rfl⟩ := (hmemT x hx.1).resolve_left hxv
          rcases (hr_cases x').mp hx'm with hx₂ | hrx
          · have hxk := hx.2; rw [hx₂, hd_u₂] at hxk; omega
          · have := hdistT u₁ (Or.inl rfl) x' hrx
            have hxk := hx.2; dsimp only [T] at hxk; omega
        · obtain ⟨x', hx'm, rfl⟩ := (hmemT x hx.1).resolve_left hxv
          obtain ⟨y', hy'm, rfl⟩ := (hmemT y hy.1).resolve_left hyv
          rcases eq_or_ne k 1 with rfl | hk_ne1
          · have hx_u : x' = u₁ ∨ x' = u₂ := by
              rcases (hr_cases x').mp hx'm with hx₂ | hrx
              · exact Or.inr hx₂
              · have hd := (hdistT u₁ (Or.inl rfl) x' hrx).symm.trans hx.2
                have hd0 : (SimpleGraph.fromEdgeSet F).dist u₁ x' = 0 := by omega
                exact Or.inl ((hrx.dist_eq_zero_iff.mp hd0).symm)
            have hy_u : y' = u₁ ∨ y' = u₂ := by
              rcases (hr_cases y').mp hy'm with hy₂ | hry
              · exact Or.inr hy₂
              · have hd := (hdistT u₁ (Or.inl rfl) y' hry).symm.trans hy.2
                have hd0 : (SimpleGraph.fromEdgeSet F).dist u₁ y' = 0 := by omega
                exact Or.inl ((hry.dist_eq_zero_iff.mp hd0).symm)
            rcases hx_u with hx₁ | hx₂ <;> rcases hy_u with hy₁ | hy₂
            · exact hxy (congrArg Subtype.val (hx₁.trans hy₁.symm))
            · rw [hx₁, hy₂] at hadj; exact hind hadj
            · rw [hx₂, hy₁] at hadj; exact hind hadj.symm
            · exact hxy (congrArg Subtype.val (hx₂.trans hy₂.symm))
          · have hrx : (SimpleGraph.fromEdgeSet F).Reachable u₁ x' :=
              ((hr_cases x').mp hx'm).resolve_left fun hx₂ ↦
                hk_ne1 (hx.2.symm.trans (by rw [hx₂]; exact hd_u₂))
            have hry : (SimpleGraph.fromEdgeSet F).Reachable u₁ y' :=
              ((hr_cases y').mp hy'm).resolve_left fun hy₂ ↦
                hk_ne1 (hy.2.symm.trans (by rw [hy₂]; exact hd_u₂))
            have hdx := (hdistT u₁ (Or.inl rfl) x' hrx).symm.trans hx.2
            have hdy := (hdistT u₁ (Or.inl rfl) y' hry).symm.trans hy.2
            exact hst₁.2 u₁ (Set.mem_singleton u₁) (k - 1)
              ⟨hrx, by omega⟩ ⟨hry, by omega⟩ (Subtype.coe_ne_coe.mp hxy) hadj
    refine ⟨hstT, fun x x' y hadjT hdxy hadjG hx'S hdx' ↦ ?_⟩
    rcases eq_or_ne x v with hxv | hxv
    · rw [hxv, SimpleGraph.dist_self] at hdx'
      have hx'v : x' = v := by
        rcases hmemT x' hx'S with hx'v | ⟨w, hwm, rfl⟩
        · exact hx'v
        · rcases (hr_cases w).mp hwm with hw₂ | hrw
          · rw [hw₂] at hdx'; dsimp only [T] at hd_u₂; omega
          · have := hdistT u₁ (Or.inl rfl) w hrw; omega
      rw [hxv, hx'v]; exact @le_refl (Sym2 V) ord.toPreorder _
    · have hxS := hrtT.reachable_of_mem_edge hadjT.1 (Sym2.mem_mk_left x y)
      have hyS := hrtT.reachable_of_mem_edge hadjT.1 (Sym2.mem_mk_right x y)
      obtain ⟨a, ham, rfl⟩ := (hmemT x hxS).resolve_left hxv
      have hda_pos : 1 ≤ (SimpleGraph.fromEdgeSet T).dist v a.1 := by
        rcases (hr_cases a).mp ham with ha₂ | hra
        · rw [ha₂, hd_u₂]
        · have := hdistT u₁ (Or.inl rfl) a hra; dsimp only [T]; omega
      have hyv : y ≠ v := by
        intro hyv; rw [hyv, SimpleGraph.dist_self] at hdxy
        dsimp only [T] at hda_pos; omega
      have hx'v : x' ≠ v := by
        intro hx'v; rw [hx'v, SimpleGraph.dist_self] at hdx'
        dsimp only [T] at hda_pos; omega
      obtain ⟨b, hbm, rfl⟩ := (hmemT y hyS).resolve_left hyv
      obtain ⟨a', ha'm, rfl⟩ := (hmemT x' hx'S).resolve_left hx'v
      have heF : s(a, b) ∈ F := by rw [← preimage_liftStarTree {u₁, u₂} F]; exact hadjT.1
      have hadjF : (SimpleGraph.fromEdgeSet F).Adj a b := ⟨heF, Subtype.coe_ne_coe.mp hadjT.2⟩
      rcases eq_or_ne ((SimpleGraph.fromEdgeSet T).dist v a.1) 1 with hda1 | hda_gt1
      · have ha_u₁ : a = u₁ := by
          rcases (hr_cases a).mp ham with ha₂ | hra
          · rw [ha₂] at hadjF; exact (hiso₂ b hadjF).elim
          · have hd := (hdistT u₁ (Or.inl rfl) a hra).symm.trans hda1
            exact (hra.dist_eq_zero_iff.mp (by omega)).symm
        have ha'_u : a' = u₁ ∨ a' = u₂ := by
          rcases (hr_cases a').mp ha'm with ha'₂ | hra'
          · exact Or.inr ha'₂
          · have hd := (hdistT u₁ (Or.inl rfl) a' hra').symm.trans (hdx'.trans hda1)
            exact Or.inl (hra'.dist_eq_zero_iff.mp (by omega)).symm
        rcases ha'_u with ha'₁ | ha'₂
        · rw [ha_u₁, ha'₁]; exact @le_refl (Sym2 V) ord.toPreorder _
        · rw [ha_u₁, ha'₂]
          exact @le_of_lt (Sym2 V) ord.toPreorder _ _
            (edgeLexLinearOrder_lt_left_of_lt linV hu_lt b.1)
      · have hra : (SimpleGraph.fromEdgeSet F).Reachable u₁ a :=
          ((hr_cases a).mp ham).resolve_left fun ha₂ ↦
            hda_gt1 (by dsimp only [T] at hd_u₂ ⊢; rw [ha₂]; exact hd_u₂)
        have hrb : (SimpleGraph.fromEdgeSet F).Reachable u₁ b := hra.trans hadjF.reachable
        have hra' : (SimpleGraph.fromEdgeSet F).Reachable u₁ a' :=
          ((hr_cases a').mp ha'm).resolve_left fun ha'₂ ↦
            hda_gt1 (by dsimp only [T] at hdx' hd_u₂ ⊢; rw [← hdx', ha'₂]; exact hd_u₂)
        have hda := hdistT u₁ (Or.inl rfl) a hra
        have hdb := hdistT u₁ (Or.inl rfl) b hrb
        have hda' := hdistT u₁ (Or.inl rfl) a' hra'
        exact hmin₁ hadjF (by omega) hadjG hra' (by omega)
  obtain ⟨w, hadj_w⟩ := hex_adj
  have h1 : 1 ≤ F.ncard :=
    Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem hadj_w.1 (Set.toFinite F))
  refine ⟨⟨w, hadj_w⟩, h1, fun C huniq ↦ ?_⟩
  let C₂ := (SimpleGraph.fromEdgeSet F).connectedComponentMk u₂
  have hC₂_nt : ¬ C₂.supp.Subsingleton := fun hsub ↦
    hadj_w.ne (hsub rfl (ConnectedComponent.eq.mpr hadj_w.symm.reachable))
  rw [← huniq C₂ hC₂_nt]
  rfl

/-- **Counterexample on `cycleGraph 4` to disjointness from `u₁` in single-component bad two-root
$\star$-forests**: with `G = cycleGraph 4`, vertex order $0 < 1 < 3 < 2$, lexicographic edge order
`ord`, $v = 0$, independent neighborhood pair $U = \{1, 3\}$ ($u_1 = 1 < 3 = u_2$, smallest in
$G - 0$), and $F = \{s(1, 2), s(2, 3)\}$ on $G - 0$, `F` is a rooted $\star$-forest on `{u₁, u₂}`
with $vU \cup F \notin \mathcal{F}^\star_{G, v}$, yet `SimpleGraph.fromEdgeSet F` is connected (a
single non-trivial component of size `3`) containing **both** $u_2 = 3$ and $u_1 = 1$. -/
theorem lem_structure_bad_counterexample_cycleGraph_four :
    ∃ (linV : LinearOrder (Fin 4)),
      let ord := @edgeLexLinearOrder (Fin 4) linV
      let G := cycleGraph 4
      let v : Fin 4 := 0
      let G' := G.induce ({v}ᶜ : Set (Fin 4))
      let linV' :=
        comapVertexLinearOrder linV (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set (Fin 4))))
      let ord' := comapEdgeLinearOrder ord (Function.Embedding.subtype (· ∈ ({v}ᶜ : Set (Fin 4))))
      let u₁ : ({v}ᶜ : Set (Fin 4)) := ⟨1, by decide⟩
      let u₂ : ({v}ᶜ : Set (Fin 4)) := ⟨3, by decide⟩
      let n₂ : ({v}ᶜ : Set (Fin 4)) := ⟨2, by decide⟩
      let F : Set (Sym2 ({v}ᶜ : Set (Fin 4))) := {s(u₁, n₂), s(n₂, u₂)}
      G.IsClawFree ∧
      (∀ x : Fin 4, linV.le v x) ∧
      (∀ ⦃a b : Fin 4⦄, G.Adj v a → ¬ G.Adj v b → b ≠ v → linV.lt a b) ∧
      G.Adj v u₁.1 ∧ G.Adj v u₂.1 ∧ ¬ G.Adj u₁.1 u₂.1 ∧
      linV'.lt u₁ u₂ ∧ (∀ x : ({v}ᶜ : Set (Fin 4)), linV'.le u₁ x) ∧
      (∀ x : ({v}ᶜ : Set (Fin 4)), x ≠ u₁ → linV'.le u₂ x) ∧
      IsStarForestOn G' linV' ord' {u₁, u₂} F ∧
      ¬ IsStarTreeAt G linV ord v (liftStarTree v {u₁, u₂} F) ∧
      (SimpleGraph.fromEdgeSet F).Connected ∧
      u₁ ∈ ((SimpleGraph.fromEdgeSet F).connectedComponentMk u₂).supp ∧
      u₂ ∈ ((SimpleGraph.fromEdgeSet F).connectedComponentMk u₂).supp := by
  let σ : Fin 4 ≃ Fin 4 := Equiv.swap 2 3
  let linV : LinearOrder (Fin 4) := comapVertexLinearOrder inferInstance σ.toEmbedding
  refine ⟨linV, ?_⟩
  intro ord G v G' linV' ord' u₁ u₂ n₂ F
  have hv_min : ∀ x : Fin 4, linV.le v x := fun x ↦ by
    change σ 0 ≤ σ x; fin_cases x <;> decide
  have hnb_lt : ∀ ⦃a b : Fin 4⦄, G.Adj v a → ¬ G.Adj v b → b ≠ v → linV.lt a b := by
    intro a b
    change G.Adj v a → ¬ G.Adj v b → b ≠ v → σ a < σ b
    fin_cases a <;> fin_cases b <;> decide
  have hu₁_min : ∀ x : ({v}ᶜ : Set (Fin 4)), linV'.le u₁ x := by
    rintro ⟨x, hx⟩
    revert hx
    change x ∈ ({v}ᶜ : Set (Fin 4)) → σ 1 ≤ σ x
    fin_cases x <;> decide
  have hu₂_min : ∀ x : ({v}ᶜ : Set (Fin 4)), x ≠ u₁ → linV'.le u₂ x := by
    rintro ⟨x, hx⟩
    revert hx
    change ∀ hx : x ∈ ({v}ᶜ : Set (Fin 4)), (⟨x, hx⟩ : ({v}ᶜ : Set (Fin 4))) ≠ u₁ → σ 3 ≤ σ x
    fin_cases x <;> decide
  have hadj12 : (SimpleGraph.fromEdgeSet F).Adj u₁ n₂ := ⟨Or.inl rfl, by decide⟩
  have hadj23 : (SimpleGraph.fromEdgeSet F).Adj n₂ u₂ := ⟨Or.inr rfl, by decide⟩
  have hreachF : ∀ x : ({v}ᶜ : Set (Fin 4)), (SimpleGraph.fromEdgeSet F).Reachable u₁ x := by
    rintro ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · exact .refl u₁
    · exact hadj12.reachable
    · exact hadj12.reachable.trans hadj23.reachable
  have hacycF : (SimpleGraph.fromEdgeSet F).IsAcyclic := by
    intro a c hc
    have hcard : F.ncard ≤ 2 := by
      have : F = ({s(u₁, n₂), s(n₂, u₂)} : Finset (Sym2 ({v}ᶜ : Set (Fin 4)))) := by simp [F]
      rw [this, Set.ncard_coe_finset]; exact Finset.card_le_two
    have hge3 := hc.three_le_length
    have hlen : c.edges.length ≤ F.ncard := by
      rw [(List.toFinset_card_of_nodup hc.edges_nodup).symm, ← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard (fun e he ↦ ?_) (Set.toFinite F)
      have hm := c.edges_subset_edgeSet (List.mem_toFinset.mp he)
      rw [SimpleGraph.edgeSet_fromEdgeSet] at hm; exact hm.1
    rw [Walk.length_edges] at hlen; omega
  have hrtF : IsRootedTreeAt G' u₁ F := by
    rw [isRootedTreeAt_iff]
    refine ⟨fun e he ↦ ?_, hacycF, fun e _ ↦ ⟨_, Sym2.out_fst_mem e, hreachF _⟩⟩
    rcases he with rfl | rfl <;> decide
  have hd_n₂ : (SimpleGraph.fromEdgeSet F).dist u₁ n₂ = 1 := dist_eq_one_iff_adj.mpr hadj12
  have hd_u₂ : (SimpleGraph.fromEdgeSet F).dist u₁ u₂ = 2 := by
    apply le_antisymm
    · exact dist_le (Walk.cons hadj12 (Walk.cons hadj23 Walk.nil))
    · by_contra! hlt
      obtain ⟨p, _, hp⟩ := (hreachF u₂).exists_path_of_dist
      have hp_le : p.length ≤ 1 := by omega
      revert hp_le
      generalize hu1 : u₁ = z₁, hu2 : u₂ = z₂ at p
      intro hp_le
      cases p with
      | nil => exact absurd (hu1.trans hu2.symm) (by decide)
      | @cons _ w _ h₁ q =>
        cases q with
        | nil =>
          subst hu1 hu2
          rcases h₁.1 with h | h <;> exact absurd h (by decide)
        | cons _ _ => simp at hp_le
  have hdist_vals : ∀ x : ({v}ᶜ : Set (Fin 4)),
      (x = u₁ ∧ (SimpleGraph.fromEdgeSet F).dist u₁ x = 0) ∨
      (x = n₂ ∧ (SimpleGraph.fromEdgeSet F).dist u₁ x = 1) ∨
      (x = u₂ ∧ (SimpleGraph.fromEdgeSet F).dist u₁ x = 2) := by
    rintro ⟨x, hx⟩; fin_cases x
    · exact (hx rfl).elim
    · exact Or.inl ⟨rfl, SimpleGraph.dist_self⟩
    · exact Or.inr (Or.inl ⟨rfl, hd_n₂⟩)
    · exact Or.inr (Or.inr ⟨rfl, hd_u₂⟩)
  have hd_inj : ∀ x y : ({v}ᶜ : Set (Fin 4)),
      (SimpleGraph.fromEdgeSet F).dist u₁ x = (SimpleGraph.fromEdgeSet F).dist u₁ y → x = y := by
    intro x y hxy
    rcases hdist_vals x with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;>
      rcases hdist_vals y with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨rfl, h2⟩ <;>
      first | rfl | (rw [h1, h2] at hxy; omega)
  have hstar_u₁ : IsStarTreeAt G' linV' ord' u₁ F := by
    rw [isStarTreeAt_iff_of_le (fun x _ ↦ hu₁_min x)]
    refine ⟨isStableRootedTreeAt_iff.mpr
        ⟨hrtF, fun _ x hx y hy hxy _ ↦ hxy (hd_inj x y (hx.2.trans hy.2.symm))⟩,
      fun x x' y _ _ _ _ hdx' ↦ ?_⟩
    rw [hd_inj x' x hdx']; exact @le_refl _ ord'.toPreorder _
  have hstarOn : IsStarForestOn G' linV' ord' {u₁, u₂} F := by
    rw [isStarForestOn_iff_forall_mem_reachable]
    exact ⟨hstar_u₁.1, fun e _ ↦ ⟨_, Sym2.out_fst_mem e, u₁, Or.inl rfl, hreachF _⟩⟩
  have hnot_starT : ¬ IsStarTreeAt G linV ord v (liftStarTree v {u₁, u₂} F) := by
    intro hT
    let T := liftStarTree v {u₁, u₂} F
    have h01 : (SimpleGraph.fromEdgeSet T).Adj 0 1 := ⟨Or.inl ⟨u₁, Or.inl rfl, rfl⟩, by decide⟩
    have h12 : (SimpleGraph.fromEdgeSet T).Adj 1 2 :=
      ⟨Or.inr ⟨s(u₁, n₂), Or.inl rfl, rfl⟩, by decide⟩
    have h23 : (SimpleGraph.fromEdgeSet T).Adj 2 3 :=
      ⟨Or.inr ⟨s(n₂, u₂), Or.inr rfl, rfl⟩, by decide⟩
    have h30 : (SimpleGraph.fromEdgeSet T).Adj 3 0 :=
      ⟨show s(3, 0) ∈ T by rw [Sym2.eq_swap]; exact Or.inl ⟨u₂, Or.inr rfl, rfl⟩, by decide⟩
    let c4 : (SimpleGraph.fromEdgeSet T).Walk 0 0 :=
      Walk.cons h01 (Walk.cons h12 (Walk.cons h23 (Walk.cons h30 Walk.nil)))
    have hc4 : c4.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]; refine ⟨?_, by simp⟩
      rw [Walk.cons_isPath_iff]; exact ⟨Walk.IsPath.nil, by simp⟩
    exact hT.isAcyclic c4 hc4
  have hconn : (SimpleGraph.fromEdgeSet F).Connected :=
    { preconnected := fun x y ↦ (hreachF x).symm.trans (hreachF y)
      nonempty := ⟨u₁⟩ }
  refine ⟨isClawFree_cycleGraph_four, hv_min, hnb_lt, by decide, by decide, by decide,
    by change σ 1 < σ 3; decide, hu₁_min, hu₂_min, hstarOn, hnot_starT, hconn,
    ConnectedComponent.eq.mpr (hreachF u₂), rfl⟩

end LiftAndBadStructure

end Papers.arxiv_2505_04366
