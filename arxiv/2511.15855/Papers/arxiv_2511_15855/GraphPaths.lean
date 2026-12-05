module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Manuilov, "Paths in graphs: bounded
   geometry and property A", arXiv:2511.15855, https://arxiv.org/abs/2511.15855. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_15855.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Finite.Basic

/-!
# Graph Paths, Cycle Decomposition, Controlled Cycles, and Cactus Finiteness

Graph-theoretic path and cycle results for V. Manuilov, *Paths in graphs: bounded geometry and
property A* (`arXiv:2511.15855`), proved under standard Lean axioms:

1. **Injectivity of edge sets on rooted simple paths (Section 2, Lemma 2)**:
   * `walk_eq_of_isPath_of_edgeFinset_eq`, `RootedSimplePath.ext_edgeFinset`,
     `RootedSimplePath.edgeFinset_injective`, `EndpointSimplePath.ext_edgeFinset`,
     `EndpointSimplePath.edgeFinset_injective`.
2. **Path and cycle basics**:
   * `walkEdgeFinset_reverse`, `walkEdgeFinset_append`, `card_walkEdgeFinset_of_isPath`,
     `card_walkEdgeFinset_of_isCycle`, `two_le_length_of_isCycle`,
     `two_le_card_of_isCycleEdgeFinset`, `isCycle_append_reverse_of_internallyDisjoint`,
     `cycle_rotate`, `cycle_split_two_paths`.
3. **Eulerian symmetric-difference cycle decomposition**:
   * `walk_edge_inc_parity`, `endpoint_symmDiff_even_inc`, `even_inc_decomp_cycles`,
     `endpoint_symmDiff_decomp_cycles`, `not_cycle_subset_isPath`,
     `pathsDivergeOnCycle_iff_subset_symmDiff`.
4. **Cactus graphs have controlled cycles (Section 3, Theorem 4)**:
   * `pathEquivAtLevel_refl`, `pathEquivAtLevel_symm`,
     `IsCactusGraph.disjoint_edges_of_ne_cycles`, `IsCactusGraph.hasControlledCycles`.
5. **$\Theta$-shaped subgraphs in controlled-cycle graphs (Section 3, Lemma 5)**:
   * `HasControlledCycles.theta_two_max_cycles_eq`, `HasControlledCycles.theta_two_shortest_eq`.
6. **Finiteness of $P_v(\Gamma)$ in cactus graphs (Section 4, Remark 8)**:
   * `IsCactusGraph.endpointSimplePath_finite`.
-/

public section

namespace Papers.arxiv_2511_15855

open scoped symmDiff

variable {V E : Type*}

/-! ## Section 1: Edge-Set Injectivity on Simple Paths -/

section EdgeInjectivity

/-- If two simple paths starting at the same vertex traverse the same finite set of edges, then
they end at the same vertex and have the same ordered edge list. -/
theorem walk_eq_of_isPath_of_edgeFinset_eq [DecidableEq E] {G : Graph V E} {v₀ v₁ v₂ : V}
    {p : G.Walk v₀ v₁} {q : G.Walk v₀ v₂} (hp : p.IsPath) (hq : q.IsPath)
    (he : walkEdgeFinset p = walkEdgeFinset q) :
    v₁ = v₂ ∧ p.edges = q.edges := by
  induction p generalizing v₂ with
  | nil =>
    cases q with
    | nil => exact ⟨rfl, rfl⟩
    | cons e' h' q' =>
      have hmem : e' ∈ walkEdgeFinset (Graph.Walk.cons e' h' q') := by simp
      rw [← he] at hmem
      simp at hmem
  | @cons x y z e h p' ih =>
    cases q with
    | nil =>
      have hmem : e ∈ walkEdgeFinset (Graph.Walk.cons e h p') := by simp
      rw [he] at hmem
      simp at hmem
    | @cons _ y' _ e' h' q' =>
      have hp_cons := (Graph.Walk.isPath_cons e h p').mp hp
      have hq_cons := (Graph.Walk.isPath_cons e' h' q').mp hq
      have he_eq : e = e' := by
        by_contra hne
        have hmem : e ∈ walkEdgeFinset (Graph.Walk.cons e' h' q') := by
          rw [← he]
          simp
        rw [mem_walkEdgeFinset_iff, Graph.Walk.edges_cons, List.mem_cons] at hmem
        have heq' : e ∈ q'.edges := hmem.resolve_left hne
        have hx_mem : x ∈ q'.support := q'.mem_support_of_isLink_of_mem_edges h heq'
        exact hq_cons.2 hx_mem
      subst he_eq
      have hy_eq : y = y' := h.right_unique h'
      subst hy_eq
      have he_not_p' : e ∉ p'.edges := ((Graph.Walk.isTrail_cons e h p').mp hp.isTrail).2
      have he_not_q' : e ∉ q'.edges := ((Graph.Walk.isTrail_cons e h' q').mp hq.isTrail).2
      have he' : walkEdgeFinset p' = walkEdgeFinset q' := by
        ext a
        have ha := Finset.ext_iff.mp he a
        simp only [mem_walkEdgeFinset_iff, Graph.Walk.edges_cons, List.mem_cons] at ha ⊢
        constructor
        · intro hap
          have hne_a : a ≠ e := fun hEq ↦ he_not_p' (hEq ▸ hap)
          exact (ha.mp (Or.inr hap)).resolve_left hne_a
        · intro haq
          have hne_a : a ≠ e := fun hEq ↦ he_not_q' (hEq ▸ haq)
          exact (ha.mpr (Or.inr haq)).resolve_left hne_a
      obtain ⟨hz, hed⟩ := ih hp_cons.1 hq_cons.1 he'
      exact ⟨hz, by simp [hed]⟩

/-- Two rooted simple paths with the same edge finset are equal. -/
theorem RootedSimplePath.ext_edgeFinset {G : Graph V E} [DecidableEq E] {v₀ : V}
    {γ δ : RootedSimplePath G v₀} (h : γ.edgeFinset = δ.edgeFinset) : γ = δ := by
  rcases γ with ⟨⟨v₁, p⟩, hp⟩
  rcases δ with ⟨⟨v₂, q⟩, hq⟩
  have hwf : walkEdgeFinset p = walkEdgeFinset q := by
    ext e
    simpa [RootedSimplePath.mem_edgeFinset_iff] using Finset.ext_iff.mp h e
  obtain ⟨hv, hed⟩ := walk_eq_of_isPath_of_edgeFinset_eq hp hq hwf
  subst hv
  have hpq : p = q := Graph.Walk.ext_edges hed
  subst hpq
  rfl

/-- The edge-finset map on rooted simple paths $S(\Gamma)$ is injective. -/
theorem RootedSimplePath.edgeFinset_injective {G : Graph V E} [DecidableEq E] (v₀ : V) :
    Function.Injective (@RootedSimplePath.edgeFinset V E _ G v₀) :=
  fun _ _ h ↦ RootedSimplePath.ext_edgeFinset h

/-- Two endpoint-fixed simple paths with the same edge finset are equal. -/
theorem EndpointSimplePath.ext_edgeFinset {G : Graph V E} [DecidableEq E] {v₀ v : V}
    {γ δ : EndpointSimplePath G v₀ v} (h : γ.edgeFinset = δ.edgeFinset) : γ = δ := by
  rcases γ with ⟨p, hp⟩
  rcases δ with ⟨q, hq⟩
  have hwf : walkEdgeFinset p = walkEdgeFinset q := by
    ext e
    simpa [EndpointSimplePath.mem_edgeFinset_iff] using Finset.ext_iff.mp h e
  obtain ⟨_, hed⟩ := walk_eq_of_isPath_of_edgeFinset_eq hp hq hwf
  exact Subtype.ext (Graph.Walk.ext_edges hed)

/-- The edge-finset map on endpoint-fixed simple paths $P_v(\Gamma)$ is injective. -/
theorem EndpointSimplePath.edgeFinset_injective {G : Graph V E} [DecidableEq E] (v₀ v : V) :
    Function.Injective (@EndpointSimplePath.edgeFinset V E _ G v₀ v) :=
  fun _ _ h ↦ EndpointSimplePath.ext_edgeFinset h

end EdgeInjectivity

/-! ## Section 2: Path and Cycle Basic Lemmas -/

section PathCycleBasics

/-- Reversing a walk does not change its edge finset. -/
theorem walkEdgeFinset_reverse [DecidableEq E] {G : Graph V E} {u v : V} (p : G.Walk u v) :
    walkEdgeFinset p.reverse = walkEdgeFinset p := by
  ext e
  simp

/-- The edge finset of a concatenated walk is the union of the edge finsets. -/
theorem walkEdgeFinset_append [DecidableEq E] {G : Graph V E} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkEdgeFinset (p.append q) = walkEdgeFinset p ∪ walkEdgeFinset q := by
  ext e
  simp

/-- The cardinality of the edge finset of a simple path equals its length. -/
theorem card_walkEdgeFinset_of_isPath [DecidableEq E] {G : Graph V E} {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) :
    (walkEdgeFinset p).card = p.length := by
  rw [walkEdgeFinset_def, List.toFinset_card_of_nodup ((Graph.Walk.isTrail_def p).mp hp.isTrail),
    p.length_edges]

/-- The cardinality of the edge finset of a cycle equals its length. -/
theorem card_walkEdgeFinset_of_isCycle [DecidableEq E] {G : Graph V E} {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) :
    (walkEdgeFinset c).card = c.length := by
  rw [walkEdgeFinset_def, List.toFinset_card_of_nodup ((Graph.Walk.isTrail_def c).mp hc.isTrail),
    c.length_edges]

/-- Every cycle in a loopless graph has length at least $2$. -/
theorem two_le_length_of_isCycle {G : Graph V E} [G.Loopless] {u : V}
    {c : G.Walk u u} (hc : c.IsCycle) : 2 ≤ c.length := by
  cases c with
  | nil => exact absurd rfl hc.ne_nil
  | cons e h p =>
    cases p with
    | nil => exact absurd rfl h.ne
    | cons e' h' q =>
      simp only [Graph.Walk.length_cons]
      omega

/-- Every cycle edge finset in a loopless graph has cardinality at least $2$. -/
theorem two_le_card_of_isCycleEdgeFinset [DecidableEq E] {G : Graph V E} [G.Loopless]
    {C : Finset E} (hC : IsCycleEdgeFinset G C) : 2 ≤ C.card := by
  rw [isCycleEdgeFinset_iff] at hC
  obtain ⟨u, _, c, hc, rfl⟩ := hC
  rw [card_walkEdgeFinset_of_isCycle hc]
  exact two_le_length_of_isCycle hc

/-- Two internally disjoint and edge-disjoint simple paths between distinct vertices $u \neq v$
combine (via reversal of the second path) to form a cycle. -/
theorem isCycle_append_reverse_of_internallyDisjoint {G : Graph V E} {u v : V}
    (huv : u ≠ v) {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hint : p.InternallyDisjoint q) (hedge : p.edges.Disjoint q.edges) :
    (p.append q.reverse).IsCycle := by
  have hqrev : q.reverse.IsPath := (Graph.Walk.isPath_reverse q).mpr hq
  have hv : p.support.tail.Disjoint q.reverse.support.tail := by
    intro x hxp hxq
    have hx_ne_u : x ≠ u := by
      have hnd : (u :: p.support.tail).Nodup := by
        rw [p.cons_tail_support]
        exact hp.support_nodup
      intro hxu
      exact (List.nodup_cons.mp hnd).1 (hxu ▸ hxp)
    have hx_ne_v : x ≠ v := by
      have hnd : (v :: q.reverse.support.tail).Nodup := by
        rw [q.reverse.cons_tail_support]
        exact hqrev.support_nodup
      intro hxv
      exact (List.nodup_cons.mp hnd).1 (hxv ▸ hxq)
    have hxp_mem : x ∈ p.support := p.mem_support_iff.mpr (Or.inr hxp)
    have hxq_mem : x ∈ q.support := by
      have hmem : x ∈ q.reverse.support := q.reverse.mem_support_iff.mpr (Or.inr hxq)
      simpa using hmem
    rcases Graph.Walk.internallyDisjoint_def.mp hint x hxp_mem hxq_mem with rfl | rfl
    · exact hx_ne_u rfl
    · exact hx_ne_v rfl
  have he : p.edges.Disjoint q.reverse.edges := by
    intro e hep heq
    exact hedge hep (by simpa using heq)
  have hpos : 0 < p.length := by
    by_contra h0
    have hz : p.length = 0 := by omega
    exact huv (Graph.Walk.eq_of_length_eq_zero hz)
  exact hp.isCycle_append hqrev hv he (Or.inl hpos)

private theorem mem_support_append_iff {G : Graph V E} {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) (x : V) :
    x ∈ (p.append q).support ↔ x ∈ p.support ∨ x ∈ q.support := by
  rw [Graph.Walk.support_append, List.mem_append, q.mem_support_iff]
  constructor
  · rintro (hp | hqt)
    · exact Or.inl hp
    · exact Or.inr (Or.inr hqt)
  · rintro (hp | rfl | hqt)
    · exact Or.inl hp
    · exact Or.inl p.end_mem_support
    · exact Or.inr hqt

/-- A cycle can be rotated to start and end at any vertex $w$ in its support, preserving both its
edge finset and its vertex support. -/
theorem cycle_rotate [DecidableEq E] {G : Graph V E} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {w : V} (hw : w ∈ c.support) :
    ∃ c' : G.Walk w w, c'.IsCycle ∧ walkEdgeFinset c' = walkEdgeFinset c ∧
      (∀ x, x ∈ c'.support ↔ x ∈ c.support) := by
  classical
  by_cases hwu : w = u
  · subst hwu
    exact ⟨c, hc, rfl, fun _ ↦ Iff.rfl⟩
  · cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ y _ e h r =>
      have hcr := (Graph.Walk.cons_isCycle_iff e h r).mp hc
      have hr : r.IsPath := hcr.1
      have hwr : w ∈ r.support := by
        rw [Graph.Walk.support_cons, List.mem_cons] at hw
        exact hw.resolve_left hwu
      let q₀ : G.Walk y w := r.takeUntil w hwr
      let p : G.Walk w u := r.dropUntil w hwr
      let q : G.Walk u w := Graph.Walk.cons e h q₀
      have hr_eq : q₀.append p = r := r.takeUntil_append_dropUntil hwr
      have hsup_r : r.support = q₀.support ++ p.support.tail := by
        rw [← hr_eq, Graph.Walk.support_append]
      have hnd_r : (q₀.support ++ p.support.tail).Nodup := hsup_r ▸ hr.support_nodup
      have hdisj_sup : q₀.support.Disjoint p.support.tail :=
        fun _ h₁ h₂ ↦ (List.nodup_append.mp hnd_r).2.2 _ h₁ _ h₂ rfl
      have hu_mem_ptail : u ∈ p.support.tail := by
        have hu_mem : u ∈ p.support := p.end_mem_support
        rw [p.mem_support_iff] at hu_mem
        exact hu_mem.resolve_left (Ne.symm hwu)
      have hu_not_q0 : u ∉ q₀.support := fun huq ↦ hdisj_sup huq hu_mem_ptail
      have hq0_path : q₀.IsPath := hr.takeUntil hwr
      have hp_path : p.IsPath := hr.dropUntil hwr
      have hq_path : q.IsPath := (Graph.Walk.isPath_cons e h q₀).mpr ⟨hq0_path, hu_not_q0⟩
      have hv_disj : p.support.tail.Disjoint q.support.tail := by
        intro x hxp hxq
        exact hdisj_sup (by simpa [q] using hxq) hxp
      have he_disj : p.edges.Disjoint q.edges := by
        have hedges_c : (Graph.Walk.cons e h r).edges = q.edges ++ p.edges := by
          simp [q, ← hr_eq, Graph.Walk.edges_append]
        have hnd_e : (q.edges ++ p.edges).Nodup :=
          hedges_c ▸ (Graph.Walk.isTrail_def _).mp hc.isTrail
        exact fun _ h₁ h₂ ↦ (List.nodup_append.mp hnd_e).2.2 _ h₂ _ h₁ rfl
      have hc' : (p.append q).IsCycle :=
        hp_path.isCycle_append hq_path hv_disj he_disj (Or.inr (by simp [q]))
      refine ⟨p.append q, hc', ?_, ?_⟩
      · have hcq : q.append p = Graph.Walk.cons e h r := by
          simp [q, Graph.Walk.cons_append, hr_eq]
        rw [walkEdgeFinset_append, Finset.union_comm, ← walkEdgeFinset_append, hcq]
      · intro x
        have hcq : q.append p = Graph.Walk.cons e h r := by
          simp [q, Graph.Walk.cons_append, hr_eq]
        rw [mem_support_append_iff, or_comm, ← mem_support_append_iff, hcq]

/-- Any two distinct vertices $a \neq b$ on a cycle split it into two internally disjoint and
edge-disjoint simple paths from $a$ to $b$ whose edge finsets partition the cycle's edges and whose
vertex supports cover the cycle's support. -/
theorem cycle_split_two_paths [DecidableEq E] {G : Graph V E} {u : V} (c : G.Walk u u)
    (hc : c.IsCycle) {a b : V} (ha : a ∈ c.support) (hb : b ∈ c.support) (hab : a ≠ b) :
    ∃ p₁ p₂ : G.Walk a b, p₁.IsPath ∧ p₂.IsPath ∧ p₁.InternallyDisjoint p₂ ∧
      Disjoint (walkEdgeFinset p₁) (walkEdgeFinset p₂) ∧
      walkEdgeFinset p₁ ∪ walkEdgeFinset p₂ = walkEdgeFinset c ∧
      (∀ x, x ∈ p₁.support ∨ x ∈ p₂.support ↔ x ∈ c.support) := by
  classical
  obtain ⟨c', hc', he', hs'⟩ := cycle_rotate c hc ha
  have hb' : b ∈ c'.support := (hs' b).mpr hb
  cases c' with
  | nil => exact absurd rfl hc'.ne_nil
  | @cons _ y _ e h r =>
    have hcr := (Graph.Walk.cons_isCycle_iff e h r).mp hc'
    have hr : r.IsPath := hcr.1
    have hbr : b ∈ r.support := by
      rw [Graph.Walk.support_cons, List.mem_cons] at hb'
      exact hb'.resolve_left (Ne.symm hab)
    let q₀ : G.Walk y b := r.takeUntil b hbr
    let q : G.Walk b a := r.dropUntil b hbr
    let p₁ : G.Walk a b := Graph.Walk.cons e h q₀
    let p₂ : G.Walk a b := q.reverse
    have hr_eq : q₀.append q = r := r.takeUntil_append_dropUntil hbr
    have hsup_r : r.support = q₀.support ++ q.support.tail := by
      rw [← hr_eq, Graph.Walk.support_append]
    have hnd_r : (q₀.support ++ q.support.tail).Nodup := hsup_r ▸ hr.support_nodup
    have hdisj_sup : q₀.support.Disjoint q.support.tail :=
      fun _ h₁ h₂ ↦ (List.nodup_append.mp hnd_r).2.2 _ h₁ _ h₂ rfl
    have ha_mem_qtail : a ∈ q.support.tail := by
      have ha_mem : a ∈ q.support := q.end_mem_support
      rw [q.mem_support_iff] at ha_mem
      exact ha_mem.resolve_left hab
    have ha_not_q0 : a ∉ q₀.support := fun haq ↦ hdisj_sup haq ha_mem_qtail
    have hp₁ : p₁.IsPath :=
      (Graph.Walk.isPath_cons e h q₀).mpr ⟨hr.takeUntil hbr, ha_not_q0⟩
    have hq_path : q.IsPath := hr.dropUntil hbr
    have hp₂ : p₂.IsPath := (Graph.Walk.isPath_reverse q).mpr hq_path
    have hint : p₁.InternallyDisjoint p₂ := by
      rw [Graph.Walk.internallyDisjoint_def]
      intro x hx₁ hx₂
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hxb : x = b
        · exact Or.inr hxb
        · exfalso
          have hxq0 : x ∈ q₀.support := by
            rw [Graph.Walk.support_cons, List.mem_cons] at hx₁
            exact hx₁.resolve_left hxa
          have hxq : x ∈ q.support := by simpa [p₂] using hx₂
          have hxqt : x ∈ q.support.tail := (q.mem_support_iff.mp hxq).resolve_left hxb
          exact hdisj_sup hxq0 hxqt
    have hcq : p₁.append q = Graph.Walk.cons e h r := by
      simp [p₁, Graph.Walk.cons_append, hr_eq]
    have hedge_disj : Disjoint (walkEdgeFinset p₁) (walkEdgeFinset p₂) := by
      have hnd_e : (p₁.edges ++ q.edges).Nodup := by
        rw [← Graph.Walk.edges_append, hcq]
        exact (Graph.Walk.isTrail_def _).mp hc'.isTrail
      have hld : p₁.edges.Disjoint q.edges :=
        fun _ h₁ h₂ ↦ (List.nodup_append.mp hnd_e).2.2 _ h₁ _ h₂ rfl
      rw [Finset.disjoint_left]
      intro ed hed₁ hed₂
      rw [mem_walkEdgeFinset_iff] at hed₁ hed₂
      exact hld hed₁ (by simpa [p₂] using hed₂)
    have hunion : walkEdgeFinset p₁ ∪ walkEdgeFinset p₂ = walkEdgeFinset c := by
      rw [← he', ← hcq, walkEdgeFinset_append]
      simp [p₂, walkEdgeFinset_reverse]
    have hsup : ∀ x, x ∈ p₁.support ∨ x ∈ p₂.support ↔ x ∈ c.support := by
      intro x
      rw [← hs' x, ← hcq, mem_support_append_iff]
      simp [p₂]
    exact ⟨p₁, p₂, hp₁, hp₂, hint, hedge_disj, hunion, hsup⟩

end PathCycleBasics

/-! ## Section 3: Eulerian Symmetric-Difference Cycle Decomposition -/

section CycleDecomposition

private theorem trail_edge_inc_parity [DecidableEq E] {G : Graph V E} [G.Loopless] {u v : V}
    {p : G.Walk u v} (hp : p.IsTrail) (w : V) [DecidablePred (G.Inc · w)] :
    Odd ((walkEdgeFinset p).filter fun e ↦ G.Inc e w).card ↔ (w = u) ≠ (w = v) := by
  induction p with
  | @nil x =>
    have hwe : walkEdgeFinset (Graph.Walk.nil : G.Walk x x) = ∅ := by
      ext e
      simp
    simp [hwe]
  | @cons x y z e h p' ih =>
    have hcons := (Graph.Walk.isTrail_cons e h p').mp hp
    have hih := ih hcons.1
    have he_not : e ∉ walkEdgeFinset p' := by
      simpa [mem_walkEdgeFinset_iff] using hcons.2
    have hins : walkEdgeFinset (Graph.Walk.cons e h p') = insert e (walkEdgeFinset p') := by
      ext a
      simp
    rw [hins, Finset.filter_insert]
    have hinc_iff : G.Inc e w ↔ w = x ∨ w = y :=
      ⟨fun hw ↦ hw.eq_or_eq_of_isLink h,
        fun hw ↦ hw.elim (fun hwx ↦ hwx ▸ h.inc_left) (fun hwy ↦ hwy ▸ h.inc_right)⟩
    by_cases hwx : w = x
    · have hinc : G.Inc e w := hinc_iff.mpr (Or.inl hwx)
      have he_not_f : e ∉ (walkEdgeFinset p').filter (fun e ↦ G.Inc e w) :=
        fun hm ↦ he_not (Finset.mem_filter.mp hm).1
      rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hinc h'), Finset.card_insert_of_notMem he_not_f,
        Nat.odd_add_one, Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hih]
      subst hwx
      simp [h.ne]
    · by_cases hwy : w = y
      · have hinc : G.Inc e w := hinc_iff.mpr (Or.inr hwy)
        have he_not_f : e ∉ (walkEdgeFinset p').filter (fun e ↦ G.Inc e w) :=
          fun hm ↦ he_not (Finset.mem_filter.mp hm).1
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hinc h'), Finset.card_insert_of_notMem he_not_f,
          Nat.odd_add_one, Nat.not_odd_iff_even, ← Nat.not_odd_iff_even, hih]
        subst hwy
        simp [h.ne.symm]
      · have hinc : ¬ G.Inc e w := mt hinc_iff.mp (by tauto)
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hinc), hih]
        simp [hwx, hwy]

/-- In a loopless graph, the number of edges of a simple path `p : G.Walk u v` incident to a
vertex `w` is odd if and only if `w` is strictly one of the endpoints `u, v`. -/
theorem walk_edge_inc_parity [DecidableEq E] {G : Graph V E} [G.Loopless] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) (w : V) [DecidablePred (G.Inc · w)] :
    Odd ((walkEdgeFinset p).filter fun e ↦ G.Inc e w).card ↔ (w = u) ≠ (w = v) :=
  trail_edge_inc_parity hp.isTrail w

private theorem cycle_edge_inc_even [DecidableEq E] {G : Graph V E} [G.Loopless]
    {C : Finset E} (hC : IsCycleEdgeFinset G C) (w : V) [DecidablePred (G.Inc · w)] :
    Even (C.filter fun e ↦ G.Inc e w).card := by
  rw [isCycleEdgeFinset_iff] at hC
  obtain ⟨u, _, c, hc, rfl⟩ := hC
  rw [← Nat.not_odd_iff_even]
  intro hodd
  have h := (trail_edge_inc_parity hc.isTrail w).mp hodd
  exact h rfl

private theorem card_symmDiff_even_iff [DecidableEq E] (A B : Finset E) :
    Even (A ∆ B).card ↔ (Odd A.card ↔ Odd B.card) := by
  have hdisj : Disjoint (A ∆ B) (A ∩ B) := by
    rw [Finset.disjoint_left]
    intro e he₁ he₂
    rw [Finset.mem_symmDiff] at he₁
    rw [Finset.mem_inter] at he₂
    tauto
  have hunion : (A ∆ B) ∪ (A ∩ B) = A ∪ B := by
    ext e
    simp only [Finset.mem_union, Finset.mem_symmDiff, Finset.mem_inter]
    tauto
  have hcard1 : (A ∆ B).card + (A ∩ B).card = (A ∪ B).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard2 : (A ∪ B).card + (A ∩ B).card = A.card + B.card :=
    Finset.card_union_add_card_inter A B
  have hsum : (A ∆ B).card + 2 * (A ∩ B).card = A.card + B.card := by omega
  have hev : Even (A ∆ B).card ↔ Even (A.card + B.card) := by
    rw [← hsum, Nat.even_add]
    simp
  rw [hev, Nat.even_add, ← Nat.not_odd_iff_even, ← Nat.not_odd_iff_even]
  tauto

/-- In a loopless graph, the symmetric difference of two simple paths with the same endpoints has
even degree at every vertex. -/
theorem endpoint_symmDiff_even_inc [DecidableEq E] {G : Graph V E} [G.Loopless] {v₀ v : V}
    (γ δ : EndpointSimplePath G v₀ v) (w : V) [DecidablePred (G.Inc · w)] :
    Even ((γ.edgeFinset ∆ δ.edgeFinset).filter fun e ↦ G.Inc e w).card := by
  have hfilt : ((γ.edgeFinset ∆ δ.edgeFinset).filter fun e ↦ G.Inc e w) =
      (γ.edgeFinset.filter fun e ↦ G.Inc e w) ∆ (δ.edgeFinset.filter fun e ↦ G.Inc e w) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_symmDiff]
    tauto
  rw [hfilt, card_symmDiff_even_iff]
  have hγ : γ.edgeFinset = walkEdgeFinset γ.1 := by
    ext e
    simp
  have hδ : δ.edgeFinset = walkEdgeFinset δ.1 := by
    ext e
    simp
  rw [hγ, hδ, walk_edge_inc_parity γ.2 w, walk_edge_inc_parity δ.2 w]

private theorem exists_cycle_subset_of_even_inc [DecidableEq E] {G : Graph V E} [G.Loopless]
    {S : Finset E} [∀ w : V, DecidablePred (G.Inc · w)]
    (hne : S.Nonempty) (hSE : ∀ e ∈ S, e ∈ G.edgeSet)
    (heven : ∀ w : V, Even (S.filter fun e ↦ G.Inc e w).card) :
    ∃ C : Finset E, IsCycleEdgeFinset G C ∧ C ⊆ S := by
  classical
  let P : ℕ → Prop := fun n ↦
    ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ walkEdgeFinset p ⊆ S ∧ p.length = n
  let L : Finset ℕ := (Finset.range (S.card + 1)).filter P
  have h1_mem : 1 ∈ L := by
    obtain ⟨e₀, he₀⟩ := hne
    obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (hSE e₀ he₀)
    have hcard_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨e₀, he₀⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), x, y, hxy.toWalk, ?_, ?_, ?_⟩
    · exact (Graph.IsLink.isPath_toWalk_iff hxy).mpr hxy.ne
    · intro e he
      rw [mem_walkEdgeFinset_iff, hxy.edges_toWalk, List.mem_singleton] at he
      exact he ▸ he₀
    · exact hxy.length_toWalk
  let m := L.max' ⟨1, h1_mem⟩
  have hm_mem : m ∈ L := Finset.max'_mem L ⟨1, h1_mem⟩
  have hm_ge : 1 ≤ m := Finset.le_max' L 1 h1_mem
  obtain ⟨u, v, p, hp, hpS, hplen⟩ := (Finset.mem_filter.mp hm_mem).2
  have huv : u ≠ v := by
    intro hEq
    subst hEq
    have hnil : p.Nil := Graph.Walk.isPath_iff_nil.mp hp
    have h0 : p.length = 0 := Graph.Walk.length_eq_zero_iff.mpr hnil
    omega
  have hodd_p : Odd ((walkEdgeFinset p).filter fun e ↦ G.Inc e v).card :=
    (walk_edge_inc_parity hp v).mpr (by simp [Ne.symm huv])
  have hsub_f : (walkEdgeFinset p).filter (fun e ↦ G.Inc e v) ⊆
      S.filter (fun e ↦ G.Inc e v) :=
    Finset.filter_subset_filter _ hpS
  have hne_f : (walkEdgeFinset p).filter (fun e ↦ G.Inc e v) ≠
      S.filter (fun e ↦ G.Inc e v) := by
    intro hEq
    rw [hEq] at hodd_p
    exact (Nat.not_odd_iff_even.mpr (heven v)) hodd_p
  have hssub : (walkEdgeFinset p).filter (fun e ↦ G.Inc e v) ⊂
      S.filter (fun e ↦ G.Inc e v) :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub_f, hne_f⟩
  obtain ⟨e', he'S_f, he'p_f⟩ := Finset.exists_of_ssubset hssub
  obtain ⟨he'S, he'_inc⟩ := Finset.mem_filter.mp he'S_f
  have he'_not_p : e' ∉ p.edges := by
    intro hmem
    exact he'p_f (Finset.mem_filter.mpr ⟨mem_walkEdgeFinset_iff.mpr hmem, he'_inc⟩)
  let z := he'_inc.other
  have hlink : G.IsLink e' v z := he'_inc.isLink_other
  have hz_mem : z ∈ p.support := by
    by_contra hz_not
    let q : G.Walk z u := Graph.Walk.cons e' hlink.symm p.reverse
    have hq_path : q.IsPath := by
      rw [Graph.Walk.isPath_cons]
      exact ⟨(Graph.Walk.isPath_reverse p).mpr hp, by simpa using hz_not⟩
    have hqS : walkEdgeFinset q ⊆ S := by
      intro e he
      rw [mem_walkEdgeFinset_iff, Graph.Walk.edges_cons, List.mem_cons] at he
      rcases he with rfl | he'
      · exact he'S
      · exact hpS (mem_walkEdgeFinset_iff.mpr (by simpa using he'))
    have hq_len : q.length = m + 1 := by simp [q, hplen]
    have hq_le_card : m + 1 ≤ S.card := by
      rw [← hq_len, ← card_walkEdgeFinset_of_isPath hq_path]
      exact Finset.card_le_card hqS
    have hm1_mem : m + 1 ∈ L :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), z, u, q, hq_path, hqS, hq_len⟩
    have hm1_le : m + 1 ≤ m := Finset.le_max' L (m + 1) hm1_mem
    omega
  let r : G.Walk z v := p.dropUntil z hz_mem
  let c : G.Walk z z := Graph.Walk.cons e' hlink.symm r.reverse
  have hr_path : r.IsPath := hp.dropUntil hz_mem
  have he'_not_r : e' ∉ r.reverse.edges := by
    intro hmem
    have hr_mem : e' ∈ r.edges := by simpa using hmem
    exact he'_not_p (p.edges_dropUntil_subset_edges hz_mem hr_mem)
  have hc : c.IsCycle :=
    (Graph.Walk.cons_isCycle_iff e' hlink.symm r.reverse).mpr
      ⟨(Graph.Walk.isPath_reverse r).mpr hr_path, he'_not_r⟩
  refine ⟨walkEdgeFinset c, isCycleEdgeFinset_iff.mpr ⟨z, hlink.right_mem, c, hc, rfl⟩, ?_⟩
  intro e he
  rw [mem_walkEdgeFinset_iff, Graph.Walk.edges_cons, List.mem_cons] at he
  rcases he with rfl | he'
  · exact he'S
  · exact hpS (mem_walkEdgeFinset_iff.mpr
      (p.edges_dropUntil_subset_edges hz_mem (by simpa using he')))

/-- Every finite edge set of a loopless graph having even incidence at every vertex decomposes into
a finite collection of pairwise edge-disjoint cycles. -/
theorem even_inc_decomp_cycles [DecidableEq E] {G : Graph V E} [G.Loopless] {S : Finset E}
    {hdec : ∀ w : V, DecidablePred (G.Inc · w)}
    (hSE : ∀ e ∈ S, e ∈ G.edgeSet)
    (heven : ∀ w : V, Even (@Finset.filter _ (G.Inc · w) (hdec w) S).card) :
    ∃ 𝒞 : Finset (Finset E),
      (∀ C ∈ 𝒞, IsCycleEdgeFinset G C) ∧
      (𝒞 : Set (Finset E)).Pairwise Disjoint ∧
      𝒞.biUnion id = S := by
  let _ : ∀ w : V, DecidablePred (G.Inc · w) := hdec
  suffices h : ∀ n : ℕ, ∀ S : Finset E, S.card = n →
      (∀ e ∈ S, e ∈ G.edgeSet) →
      (∀ w : V, Even (S.filter fun e ↦ G.Inc e w).card) →
      ∃ 𝒞 : Finset (Finset E),
        (∀ C ∈ 𝒞, IsCycleEdgeFinset G C) ∧
        (𝒞 : Set (Finset E)).Pairwise Disjoint ∧
        𝒞.biUnion id = S from
    h S.card S rfl hSE heven
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro S hcard hSE heven
    by_cases hne : S.Nonempty
    · obtain ⟨C, hC, hCS⟩ := exists_cycle_subset_of_even_inc hne hSE heven
      have hC_pos : 0 < C.card := lt_of_lt_of_le (by omega) (two_le_card_of_isCycleEdgeFinset hC)
      let S' := S \ C
      have hS'_lt : S'.card < n := by
        rw [← hcard, Finset.card_sdiff_of_subset hCS]
        have hCle : C.card ≤ S.card := Finset.card_le_card hCS
        omega
      have hS'E : ∀ e ∈ S', e ∈ G.edgeSet := fun e he ↦ hSE e (Finset.mem_sdiff.mp he).1
      have hS'even : ∀ w : V, Even (S'.filter fun e ↦ G.Inc e w).card := by
        intro w
        have hdisj : Disjoint (S'.filter fun e ↦ G.Inc e w) (C.filter fun e ↦ G.Inc e w) := by
          rw [Finset.disjoint_left]
          intro e he₁ he₂
          exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp he₁).1).2
            (Finset.mem_filter.mp he₂).1
        have hunion : (S'.filter fun e ↦ G.Inc e w) ∪ (C.filter fun e ↦ G.Inc e w) =
            S.filter fun e ↦ G.Inc e w := by
          ext e
          simp only [S', Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff]
          constructor
          · rintro (⟨⟨heS, _⟩, hinc⟩ | ⟨heC, hinc⟩)
            · exact ⟨heS, hinc⟩
            · exact ⟨hCS heC, hinc⟩
          · rintro ⟨heS, hinc⟩
            by_cases heC : e ∈ C
            · exact Or.inr ⟨heC, hinc⟩
            · exact Or.inl ⟨⟨heS, heC⟩, hinc⟩
        have hsum : (S'.filter fun e ↦ G.Inc e w).card + (C.filter fun e ↦ G.Inc e w).card =
            (S.filter fun e ↦ G.Inc e w).card := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hev_sum : Even ((S'.filter fun e ↦ G.Inc e w).card +
            (C.filter fun e ↦ G.Inc e w).card) := hsum.symm ▸ heven w
        exact (Nat.even_add.mp hev_sum).mpr (cycle_edge_inc_even hC w)
      obtain ⟨𝒞', h𝒞'_cyc, h𝒞'_pw, h𝒞'_uni⟩ := ih S'.card hS'_lt S' rfl hS'E hS'even
      refine ⟨insert C 𝒞', ?_, ?_, ?_⟩
      · intro D hD
        rcases Finset.mem_insert.mp hD with rfl | hD'
        · exact hC
        · exact h𝒞'_cyc D hD'
      · intro D₁ hD₁ D₂ hD₂ hneD
        have hsub_S' : ∀ D ∈ 𝒞', D ⊆ S' := by
          intro D hD e he
          rw [← h𝒞'_uni]
          exact Finset.mem_biUnion.mpr ⟨D, hD, he⟩
        rcases Finset.mem_insert.mp hD₁ with rfl | hD₁'
        · rcases Finset.mem_insert.mp hD₂ with rfl | hD₂'
          · exact absurd rfl hneD
          · exact Finset.disjoint_of_subset_right (hsub_S' D₂ hD₂') Finset.disjoint_sdiff
        · rcases Finset.mem_insert.mp hD₂ with rfl | hD₂'
          · exact Finset.disjoint_of_subset_left (hsub_S' D₁ hD₁') Finset.sdiff_disjoint
          · exact h𝒞'_pw hD₁' hD₂' hneD
      · rw [Finset.biUnion_insert, id, h𝒞'_uni]
        exact Finset.union_sdiff_of_subset hCS
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, by simp, by simp, by simp⟩

/-- The symmetric difference of two simple paths with the same endpoints decomposes into pairwise
edge-disjoint cycles. -/
theorem endpoint_symmDiff_decomp_cycles [DecidableEq E] {G : Graph V E} [G.Loopless]
    {v₀ v : V} (γ δ : EndpointSimplePath G v₀ v) :
    ∃ 𝒞 : Finset (Finset E),
      (∀ C ∈ 𝒞, IsCycleEdgeFinset G C) ∧
      (𝒞 : Set (Finset E)).Pairwise Disjoint ∧
      𝒞.biUnion id = γ.edgeFinset ∆ δ.edgeFinset := by
  classical
  refine even_inc_decomp_cycles ?_ (fun w ↦ endpoint_symmDiff_even_inc γ δ w)
  intro e he
  rw [Finset.mem_symmDiff] at he
  rcases he with ⟨hγ, _⟩ | ⟨hδ, _⟩
  · exact γ.1.edges_subset_edgeSet ((EndpointSimplePath.mem_edgeFinset_iff γ e).mp hγ)
  · exact δ.1.edges_subset_edgeSet ((EndpointSimplePath.mem_edgeFinset_iff δ e).mp hδ)

/-- In a loopless graph, no cycle edge set can be contained in the edge set of a simple path. -/
theorem not_cycle_subset_isPath [DecidableEq E] {G : Graph V E} [G.Loopless] {u v : V}
    {p : G.Walk u v} (hp : p.IsPath) {C : Finset E} (hC : IsCycleEdgeFinset G C) :
    ¬ C ⊆ walkEdgeFinset p := by
  classical
  induction p with
  | @nil x =>
    intro hsub
    have hle : C.card ≤ 0 := by
      have h0 : walkEdgeFinset (Graph.Walk.nil : G.Walk x x) = ∅ := by
        ext e
        simp
      simpa [h0] using Finset.card_le_card hsub
    have h2 : 2 ≤ C.card := two_le_card_of_isCycleEdgeFinset hC
    omega
  | @cons x y z e h p' ih =>
    intro hsub
    have hp_cons := (Graph.Walk.isPath_cons e h p').mp hp
    have he_not_C : e ∉ C := by
      intro heC
      have he_mem_f : e ∈ C.filter fun a ↦ G.Inc a x :=
        Finset.mem_filter.mpr ⟨heC, h.inc_left⟩
      have heven : Even (C.filter fun a ↦ G.Inc a x).card := cycle_edge_inc_even hC x
      have hpos : 0 < (C.filter fun a ↦ G.Inc a x).card := Finset.card_pos.mpr ⟨e, he_mem_f⟩
      have hge2 : 1 < (C.filter fun a ↦ G.Inc a x).card := by
        obtain ⟨k, hk⟩ := heven
        omega
      obtain ⟨e', he'f, hne⟩ := Finset.exists_mem_ne hge2 e
      obtain ⟨he'C, he'_inc⟩ := Finset.mem_filter.mp he'f
      have he'_in_p : e' ∈ (Graph.Walk.cons e h p').edges :=
        mem_walkEdgeFinset_iff.mp (hsub he'C)
      rw [Graph.Walk.edges_cons, List.mem_cons] at he'_in_p
      have he'_in_p' : e' ∈ p'.edges := he'_in_p.resolve_left hne
      exact hp_cons.2 (p'.mem_support_of_isLink_of_mem_edges he'_inc.isLink_other he'_in_p')
    have hsub' : C ⊆ walkEdgeFinset p' := by
      intro a haC
      have ha_mem := mem_walkEdgeFinset_iff.mp (hsub haC)
      rw [Graph.Walk.edges_cons, List.mem_cons] at ha_mem
      have hne : a ≠ e := fun hEq ↦ he_not_C (hEq ▸ haC)
      exact mem_walkEdgeFinset_iff.mpr (ha_mem.resolve_left hne)
    exact ih hp_cons.1 hsub'

/-- Two simple paths with the same endpoints diverge on a cycle $C$ if and only if $C$ is
contained in their symmetric difference $\gamma \Delta \delta$. -/
theorem pathsDivergeOnCycle_iff_subset_symmDiff [DecidableEq E] {G : Graph V E} [G.Loopless]
    {v₀ v : V} (γ δ : EndpointSimplePath G v₀ v) {C : Finset E} (hC : IsCycleEdgeFinset G C) :
    PathsDivergeOnCycle γ.edgeFinset δ.edgeFinset C ↔ C ⊆ γ.edgeFinset ∆ δ.edgeFinset := by
  rw [pathsDivergeOnCycle_iff, pathIntersectsCycle_iff, pathIntersectsCycle_iff]
  constructor
  · rintro ⟨_, _, hdisj, hunion⟩ e heC
    rw [← hunion, Finset.mem_union] at heC
    rw [Finset.mem_symmDiff]
    rcases heC with hγ | hδ
    · refine Or.inl ⟨(Finset.mem_inter.mp hγ).1, fun heδ ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj hγ
        (Finset.mem_inter.mpr ⟨heδ, (Finset.mem_inter.mp hγ).2⟩)
    · refine Or.inr ⟨(Finset.mem_inter.mp hδ).1, fun heγ ↦ ?_⟩
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_inter.mpr ⟨heγ, (Finset.mem_inter.mp hδ).2⟩) hδ
  · intro hsub
    have hγ_eq : γ.edgeFinset = walkEdgeFinset γ.1 := by ext e; simp
    have hδ_eq : δ.edgeFinset = walkEdgeFinset δ.1 := by ext e; simp
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hCδ : C ⊆ walkEdgeFinset δ.1 := by
        rw [← hδ_eq]
        intro e heC
        have hsd := Finset.mem_symmDiff.mp (hsub heC)
        have hnotγ : e ∉ γ.edgeFinset := by
          intro hγ
          have : e ∈ γ.edgeFinset ∩ C := Finset.mem_inter.mpr ⟨hγ, heC⟩
          simp [hempty] at this
        exact (hsd.resolve_left (fun h ↦ hnotγ h.1)).1
      exact not_cycle_subset_isPath δ.2 hC hCδ
    · by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hCγ : C ⊆ walkEdgeFinset γ.1 := by
        rw [← hγ_eq]
        intro e heC
        have hsd := Finset.mem_symmDiff.mp (hsub heC)
        have hnotδ : e ∉ δ.edgeFinset := by
          intro hδ
          have : e ∈ δ.edgeFinset ∩ C := Finset.mem_inter.mpr ⟨hδ, heC⟩
          simp [hempty] at this
        exact (hsd.resolve_right (fun h ↦ hnotδ h.1)).1
      exact not_cycle_subset_isPath γ.2 hC hCγ
    · rw [Finset.disjoint_left]
      intro e heγ heδ
      have hsd := Finset.mem_symmDiff.mp (hsub (Finset.mem_inter.mp heγ).2)
      have h1 := (Finset.mem_inter.mp heγ).1
      have h2 := (Finset.mem_inter.mp heδ).1
      tauto
    · ext e
      simp only [Finset.mem_union, Finset.mem_inter]
      constructor
      · rintro (⟨_, hC⟩ | ⟨_, hC⟩) <;> exact hC
      · intro heC
        rcases Finset.mem_symmDiff.mp (hsub heC) with ⟨hγ, _⟩ | ⟨hδ, _⟩
        · exact Or.inl ⟨hγ, heC⟩
        · exact Or.inr ⟨hδ, heC⟩

private theorem eq_of_isCycleEdgeFinset_subset [DecidableEq E] {G : Graph V E} [G.Loopless]
    {C C' : Finset E} (hC : IsCycleEdgeFinset G C) (hC' : IsCycleEdgeFinset G C')
    (hsub : C ⊆ C') : C = C' := by
  apply Finset.Subset.antisymm hsub
  intro e heC'
  by_contra he_not_C
  rw [isCycleEdgeFinset_iff] at hC'
  obtain ⟨u, _, c', hc', rfl⟩ := hC'
  have he_mem : e ∈ c'.edges := mem_walkEdgeFinset_iff.mp heC'
  obtain ⟨a, b, hlink, q, r, hc'_eq⟩ := Graph.Walk.mem_edges_iff_exists_append.mp he_mem
  let p : G.Walk b a := r.append q
  have hp : p.IsPath := by
    cases q with
    | nil =>
      rw [Graph.Walk.nil_append] at hc'_eq
      rw [hc'_eq] at hc'
      have hcr := (Graph.Walk.cons_isCycle_iff e hlink r).mp hc'
      simpa [p] using hcr.1
    | @cons _ w _ e₀ h₀ q' =>
      have hsup_c' : c'.support.tail = q'.support.dropLast ++ a :: r.support := by
        rw [hc'_eq, Graph.Walk.support_append_eq_support_dropLast_append,
          Graph.Walk.support_cons, Graph.Walk.support_cons,
          List.dropLast_cons_of_ne_nil q'.support_ne_nil, List.cons_append, List.tail_cons]
      have hsup_p : p.support = r.support ++ (q'.support.dropLast ++ [a]) := by
        have hr_eq : r.support.dropLast ++ [u] = r.support := by
          simpa only [r.getLast_support] using List.dropLast_append_getLast r.support_ne_nil
        have hq'_eq : q'.support.dropLast ++ [a] = q'.support := by
          simpa only [q'.getLast_support] using List.dropLast_append_getLast q'.support_ne_nil
        rw [Graph.Walk.support_append_eq_support_dropLast_append, Graph.Walk.support_cons]
        calc
          r.support.dropLast ++ (u :: q'.support)
              = (r.support.dropLast ++ [u]) ++ q'.support := by simp [List.append_assoc]
          _ = r.support ++ (q'.support.dropLast ++ [a]) := by rw [hr_eq, hq'_eq]
      have hperm : p.support.Perm c'.support.tail := by
        rw [hsup_p, hsup_c']
        exact List.perm_append_comm.trans (List.Perm.of_eq (by simp [List.append_assoc]))
      exact (Graph.Walk.isPath_def p).mpr (hperm.nodup_iff.mpr hc'.support_tail_nodup)
  have hC_sub_p : C ⊆ walkEdgeFinset p := by
    intro x hxC
    have hx_c' : x ∈ c'.edges := mem_walkEdgeFinset_iff.mp (hsub hxC)
    rw [hc'_eq, Graph.Walk.edges_append, Graph.Walk.edges_cons, List.mem_append,
      List.mem_cons] at hx_c'
    have hne : x ≠ e := fun hEq ↦ he_not_C (hEq ▸ hxC)
    rw [mem_walkEdgeFinset_iff]
    simp only [p, Graph.Walk.edges_append, List.mem_append]
    rcases hx_c' with hxq | rfl | hxr
    · exact Or.inr hxq
    · exact absurd rfl hne
    · exact Or.inl hxr
  exact not_cycle_subset_isPath hp hC hC_sub_p

end CycleDecomposition

/-! ## Section 4: Cactus Graphs Have Controlled Cycles -/

section CactusControlledCycles

/-- The relation `PathEquivAtLevel G n` ($\sim_n$) is reflexive on $P_v(\Gamma)$. -/
theorem pathEquivAtLevel_refl [DecidableEq E] {G : Graph V E} {n : ℕ} {u v : V}
    (γ : EndpointSimplePath G u v) : PathEquivAtLevel G n γ γ := by
  rw [pathEquivAtLevel_iff, notDivergeAbove_iff]
  intro C _ _ hdiv
  rw [pathsDivergeOnCycle_iff, pathIntersectsCycle_iff] at hdiv
  obtain ⟨⟨e, he⟩, _, hdisj, _⟩ := hdiv
  exact Finset.disjoint_left.mp hdisj he he

/-- The relation `PathEquivAtLevel G n` ($\sim_n$) is symmetric on $P_v(\Gamma)$. -/
theorem pathEquivAtLevel_symm [DecidableEq E] {G : Graph V E} {n : ℕ} {u v : V}
    {γ δ : EndpointSimplePath G u v} (h : PathEquivAtLevel G n γ δ) :
    PathEquivAtLevel G n δ γ := by
  rw [pathEquivAtLevel_iff, notDivergeAbove_iff] at h ⊢
  intro C hC hn hdiv
  rw [pathsDivergeOnCycle_iff] at hdiv
  exact h C hC hn (pathsDivergeOnCycle_iff.mpr
    ⟨hdiv.2.1, hdiv.1, hdiv.2.2.1.symm,
      Finset.union_comm (δ.edgeFinset ∩ C) (γ.edgeFinset ∩ C) ▸ hdiv.2.2.2⟩)

/-- In a loopless cactus graph, any two distinct cycle edge finsets are edge-disjoint. -/
theorem IsCactusGraph.disjoint_edges_of_ne_cycles [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hG : IsCactusGraph G) {C₁ C₂ : Finset E}
    (hC₁ : IsCycleEdgeFinset G C₁) (hC₂ : IsCycleEdgeFinset G C₂) (hne : C₁ ≠ C₂) :
    Disjoint C₁ C₂ := by
  rw [isCactusGraph_iff] at hG
  rw [isCycleEdgeFinset_iff] at hC₁ hC₂
  obtain ⟨u₁, _, c₁, hc₁, rfl⟩ := hC₁
  obtain ⟨u₂, _, c₂, hc₂, rfl⟩ := hC₂
  rw [Finset.disjoint_left]
  intro e he₁ he₂
  have he₁' : e ∈ c₁.edges := mem_walkEdgeFinset_iff.mp he₁
  have he₂' : e ∈ c₂.edges := mem_walkEdgeFinset_iff.mp he₂
  obtain ⟨x, y, hxy⟩ := G.exists_isLink_of_mem_edgeSet (c₁.edges_subset_edgeSet he₁')
  have hx_mem : x ∈ {w : V | w ∈ c₁.support} ∩ {w : V | w ∈ c₂.support} :=
    ⟨c₁.mem_support_of_isLink_of_mem_edges hxy he₁',
      c₂.mem_support_of_isLink_of_mem_edges hxy he₂'⟩
  have hy_mem : y ∈ {w : V | w ∈ c₁.support} ∩ {w : V | w ∈ c₂.support} :=
    ⟨c₁.mem_support_of_isLink_of_mem_edges hxy.symm he₁',
      c₂.mem_support_of_isLink_of_mem_edges hxy.symm he₂'⟩
  exact hxy.ne (hG.2 c₁ c₂ hc₁ hc₂ hne hx_mem hy_mem)

/-- Every loopless cactus graph has controlled cycles. -/
theorem IsCactusGraph.hasControlledCycles [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hG : IsCactusGraph G) : HasControlledCycles G := by
  rw [hasControlledCycles_iff]
  refine ⟨(isCactusGraph_iff.mp hG).1, fun u v n ↦
    ⟨pathEquivAtLevel_refl, pathEquivAtLevel_symm, ?_⟩⟩
  intro γ δ ε h₁₂ h₂₃
  rw [pathEquivAtLevel_iff, notDivergeAbove_iff]
  intro C hC hn hdiv
  have hCsub : C ⊆ γ.edgeFinset ∆ ε.edgeFinset :=
    (pathsDivergeOnCycle_iff_subset_symmDiff γ ε hC).mp hdiv
  obtain ⟨𝒞₁, h𝒞₁_cyc, _, h𝒞₁_uni⟩ := endpoint_symmDiff_decomp_cycles γ δ
  obtain ⟨𝒞₂, h𝒞₂_cyc, _, h𝒞₂_uni⟩ := endpoint_symmDiff_decomp_cycles δ ε
  have hC_ne : C.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (by omega) (two_le_card_of_isCycleEdgeFinset hC))
  obtain ⟨e, heC⟩ := hC_ne
  have he_sd : e ∈ γ.edgeFinset ∆ ε.edgeFinset := hCsub heC
  have hsd_eq : γ.edgeFinset ∆ ε.edgeFinset =
      (γ.edgeFinset ∆ δ.edgeFinset) ∆ (δ.edgeFinset ∆ ε.edgeFinset) := by
    rw [symmDiff_assoc, symmDiff_symmDiff_cancel_left]
  rw [hsd_eq, Finset.mem_symmDiff] at he_sd
  rcases he_sd with ⟨he₁, _⟩ | ⟨he₂, _⟩
  · rw [← h𝒞₁_uni, Finset.mem_biUnion] at he₁
    obtain ⟨C₁, hC₁_mem, heC₁⟩ := he₁
    have hEq : C₁ = C := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hG.disjoint_edges_of_ne_cycles (h𝒞₁_cyc C₁ hC₁_mem) hC hne) heC₁ heC
    have hCsub₁ : C ⊆ γ.edgeFinset ∆ δ.edgeFinset := by
      rw [← hEq, ← h𝒞₁_uni]
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨C₁, hC₁_mem, ha⟩
    have hdiv₁ := (pathsDivergeOnCycle_iff_subset_symmDiff γ δ hC).mpr hCsub₁
    exact (notDivergeAbove_iff.mp (pathEquivAtLevel_iff.mp h₁₂)) C hC hn hdiv₁
  · rw [← h𝒞₂_uni, Finset.mem_biUnion] at he₂
    obtain ⟨C₂, hC₂_mem, heC₂⟩ := he₂
    have hEq : C₂ = C := by
      by_contra hne
      exact Finset.disjoint_left.mp
        (hG.disjoint_edges_of_ne_cycles (h𝒞₂_cyc C₂ hC₂_mem) hC hne) heC₂ heC
    have hCsub₂ : C ⊆ δ.edgeFinset ∆ ε.edgeFinset := by
      rw [← hEq, ← h𝒞₂_uni]
      intro a ha
      exact Finset.mem_biUnion.mpr ⟨C₂, hC₂_mem, ha⟩
    have hdiv₂ := (pathsDivergeOnCycle_iff_subset_symmDiff δ ε hC).mpr hCsub₂
    exact (notDivergeAbove_iff.mp (pathEquivAtLevel_iff.mp h₂₃)) C hC hn hdiv₂

end CactusControlledCycles

/-! ## Section 5: $\Theta$-Shaped Subgraphs in Controlled-Cycle Graphs -/

section ThetaSubgraphLemmas

private theorem pathEquivAtLevel_iff_of_internallyDisjoint [DecidableEq E] {G : Graph V E}
    [G.Loopless] {u v : V} (hu : u ∈ G.vertexSet) (huv : u ≠ v)
    (p q : EndpointSimplePath G u v) (hint : p.1.InternallyDisjoint q.1)
    (hedge : p.1.edges.Disjoint q.1.edges) (n : ℕ) :
    PathEquivAtLevel G n p q ↔ p.1.length + q.1.length ≤ n := by
  let c : G.Walk u u := p.1.append q.1.reverse
  have hc : c.IsCycle := isCycle_append_reverse_of_internallyDisjoint huv p.2 q.2 hint hedge
  let C : Finset E := walkEdgeFinset c
  have hC : IsCycleEdgeFinset G C := isCycleEdgeFinset_iff.mpr ⟨u, hu, c, hc, rfl⟩
  have hp_eq : p.edgeFinset = walkEdgeFinset p.1 := by ext e; simp
  have hq_eq : q.edgeFinset = walkEdgeFinset q.1 := by ext e; simp
  have hdisj : Disjoint p.edgeFinset q.edgeFinset := by
    rw [Finset.disjoint_left]
    intro e hep heq
    exact hedge ((EndpointSimplePath.mem_edgeFinset_iff p e).mp hep)
      ((EndpointSimplePath.mem_edgeFinset_iff q e).mp heq)
  have hC_sd : C = p.edgeFinset ∆ q.edgeFinset := by
    ext e
    simp only [C, c, Finset.mem_symmDiff, walkEdgeFinset_append, walkEdgeFinset_reverse,
      Finset.mem_union, hp_eq, hq_eq]
    have hd : ¬ (e ∈ walkEdgeFinset p.1 ∧ e ∈ walkEdgeFinset q.1) := by
      rintro ⟨h₁, h₂⟩
      exact Finset.disjoint_left.mp hdisj (hp_eq.symm ▸ h₁) (hq_eq.symm ▸ h₂)
    tauto
  have hC_card : C.card = p.1.length + q.1.length := by
    rw [card_walkEdgeFinset_of_isCycle hc]
    simp [c]
  constructor
  · intro heq
    by_contra hlt
    have hn : n < C.card := by omega
    have hdiv : PathsDivergeOnCycle p.edgeFinset q.edgeFinset C :=
      (pathsDivergeOnCycle_iff_subset_symmDiff p q hC).mpr (hC_sd ▸ Finset.Subset.refl C)
    exact (notDivergeAbove_iff.mp (pathEquivAtLevel_iff.mp heq)) C hC hn hdiv
  · intro hle
    rw [pathEquivAtLevel_iff, notDivergeAbove_iff]
    intro D hD hn hdiv
    have hDsub : D ⊆ C := by
      rw [hC_sd]
      exact (pathsDivergeOnCycle_iff_subset_symmDiff p q hD).mp hdiv
    have hDC : D = C := eq_of_isCycleEdgeFinset_subset hD hC hDsub
    subst hDC
    omega

/-- In a loopless graph with controlled cycles, the two greatest cycle lengths among the three
cycles of any $\Theta$-shaped subgraph are equal. -/
theorem HasControlledCycles.theta_two_max_cycles_eq [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hG : HasControlledCycles G) (T : ThetaSubgraph G) :
    let l₁ := T.γ₁.length
    let l₂ := T.γ₂.length
    let l₃ := T.γ₃.length
    (l₁ + l₂ = l₂ + l₃ ∧ l₁ + l₃ ≤ l₁ + l₂) ∨
      (l₂ + l₃ = l₁ + l₃ ∧ l₁ + l₂ ≤ l₂ + l₃) ∨
      (l₁ + l₂ = l₁ + l₃ ∧ l₂ + l₃ ≤ l₁ + l₂) := by
  let p₁ : EndpointSimplePath G T.v₁ T.v₂ := ⟨T.γ₁, T.isPath₁⟩
  let p₂ : EndpointSimplePath G T.v₁ T.v₂ := ⟨T.γ₂, T.isPath₂⟩
  let p₃ : EndpointSimplePath G T.v₁ T.v₂ := ⟨T.γ₃, T.isPath₃⟩
  have h12 : ∀ n, PathEquivAtLevel G n p₁ p₂ ↔ T.γ₁.length + T.γ₂.length ≤ n :=
    pathEquivAtLevel_iff_of_internallyDisjoint T.v₁_mem T.ne_poles p₁ p₂
      T.internallyDisjoint₁₂ T.disjoint_edges₁₂
  have h23 : ∀ n, PathEquivAtLevel G n p₂ p₃ ↔ T.γ₂.length + T.γ₃.length ≤ n :=
    pathEquivAtLevel_iff_of_internallyDisjoint T.v₁_mem T.ne_poles p₂ p₃
      T.internallyDisjoint₂₃ T.disjoint_edges₂₃
  have h13 : ∀ n, PathEquivAtLevel G n p₁ p₃ ↔ T.γ₁.length + T.γ₃.length ≤ n :=
    pathEquivAtLevel_iff_of_internallyDisjoint T.v₁_mem T.ne_poles p₁ p₃
      T.internallyDisjoint₁₃ T.disjoint_edges₁₃
  have hequiv := (hasControlledCycles_iff.mp hG).2 T.v₁ T.v₂
  have hc_le : T.γ₁.length + T.γ₃.length ≤ max (T.γ₁.length + T.γ₂.length)
      (T.γ₂.length + T.γ₃.length) := by
    let n := max (T.γ₁.length + T.γ₂.length) (T.γ₂.length + T.γ₃.length)
    exact (h13 n).mp ((hequiv n).trans ((h12 n).mpr (le_max_left _ _))
      ((h23 n).mpr (le_max_right _ _)))
  have ha_le : T.γ₁.length + T.γ₂.length ≤ max (T.γ₁.length + T.γ₃.length)
      (T.γ₂.length + T.γ₃.length) := by
    let n := max (T.γ₁.length + T.γ₃.length) (T.γ₂.length + T.γ₃.length)
    exact (h12 n).mp ((hequiv n).trans ((h13 n).mpr (le_max_left _ _))
      ((hequiv n).symm ((h23 n).mpr (le_max_right _ _))))
  have hb_le : T.γ₂.length + T.γ₃.length ≤ max (T.γ₁.length + T.γ₂.length)
      (T.γ₁.length + T.γ₃.length) := by
    let n := max (T.γ₁.length + T.γ₂.length) (T.γ₁.length + T.γ₃.length)
    exact (h23 n).mp ((hequiv n).trans ((hequiv n).symm ((h12 n).mpr (le_max_left _ _)))
      ((h13 n).mpr (le_max_right _ _)))
  omega

/-- In a loopless graph with controlled cycles, the two shortest paths of any $\Theta$-shaped
subgraph have equal length. -/
theorem HasControlledCycles.theta_two_shortest_eq [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hG : HasControlledCycles G) (T : ThetaSubgraph G) :
    (T.γ₁.length = T.γ₂.length ∧ T.γ₁.length ≤ T.γ₃.length) ∨
      (T.γ₂.length = T.γ₃.length ∧ T.γ₂.length ≤ T.γ₁.length) ∨
      (T.γ₁.length = T.γ₃.length ∧ T.γ₁.length ≤ T.γ₂.length) := by
  have h := hG.theta_two_max_cycles_eq T
  omega

end ThetaSubgraphLemmas

/-! ## Section 6: Finiteness of Endpoint Simple Paths in Cactus Graphs -/

section CactusFiniteness

/-- In a loopless cactus graph, the set $P_v(\Gamma)$ of all simple paths between any two fixed
vertices $v_0, v$ is finite. -/
theorem IsCactusGraph.endpointSimplePath_finite [DecidableEq E] {G : Graph V E} [G.Loopless]
    (hG : IsCactusGraph G) (v₀ v : V) : Finite (EndpointSimplePath G v₀ v) := by
  classical
  by_cases hne : Nonempty (EndpointSimplePath G v₀ v)
  · obtain ⟨γ₀⟩ := hne
    let ℱ : Set (Finset E) :=
      {C : Finset E | IsCycleEdgeFinset G C ∧ (γ₀.edgeFinset ∩ C).Nonempty}
    have hℱ : ℱ.Finite := by
      let f : ℱ → γ₀.edgeFinset := fun C ↦
        ⟨Classical.choose C.2.2, (Finset.mem_inter.mp (Classical.choose_spec C.2.2)).1⟩
      have hf : Function.Injective f := by
        intro C₁ C₂ hEq
        have he_eq : Classical.choose C₁.2.2 = Classical.choose C₂.2.2 :=
          congrArg Subtype.val hEq
        have he₁ : Classical.choose C₁.2.2 ∈ C₁.1 :=
          (Finset.mem_inter.mp (Classical.choose_spec C₁.2.2)).2
        have he₂ : Classical.choose C₁.2.2 ∈ C₂.1 :=
          he_eq ▸ (Finset.mem_inter.mp (Classical.choose_spec C₂.2.2)).2
        apply Subtype.ext
        by_contra hneC
        exact Finset.disjoint_left.mp
          (hG.disjoint_edges_of_ne_cycles C₁.2.1 C₂.2.1 hneC) he₁ he₂
      exact Set.finite_coe_iff.mp (Finite.of_injective f hf)
    let F : Finset (Finset E) := hℱ.toFinset
    let Φ : EndpointSimplePath G v₀ v → F.powerset := fun γ ↦
      let 𝒞 := Classical.choose (endpoint_symmDiff_decomp_cycles γ₀ γ)
      have hspec := Classical.choose_spec (endpoint_symmDiff_decomp_cycles γ₀ γ)
      ⟨𝒞, Finset.mem_powerset.mpr fun C hC ↦ by
        rw [Set.Finite.mem_toFinset]
        have hC_cyc : IsCycleEdgeFinset G C := hspec.1 C hC
        have hC_sub : C ⊆ γ₀.edgeFinset ∆ γ.edgeFinset := by
          rw [← hspec.2.2]
          intro e he
          exact Finset.mem_biUnion.mpr ⟨C, hC, he⟩
        have hdiv := (pathsDivergeOnCycle_iff_subset_symmDiff γ₀ γ hC_cyc).mpr hC_sub
        exact ⟨hC_cyc, (pathIntersectsCycle_iff.mp (pathsDivergeOnCycle_iff.mp hdiv).1)⟩⟩
    have hΦ : Function.Injective Φ := by
      intro γ₁ γ₂ hEq
      have h𝒞 : Classical.choose (endpoint_symmDiff_decomp_cycles γ₀ γ₁) =
          Classical.choose (endpoint_symmDiff_decomp_cycles γ₀ γ₂) :=
        congrArg Subtype.val hEq
      have hsd₁ := (Classical.choose_spec (endpoint_symmDiff_decomp_cycles γ₀ γ₁)).2.2
      have hsd₂ := (Classical.choose_spec (endpoint_symmDiff_decomp_cycles γ₀ γ₂)).2.2
      have hsd : γ₀.edgeFinset ∆ γ₁.edgeFinset = γ₀.edgeFinset ∆ γ₂.edgeFinset := by
        rw [← hsd₁, h𝒞, hsd₂]
      have hedge : γ₁.edgeFinset = γ₂.edgeFinset := by
        calc
          γ₁.edgeFinset = γ₀.edgeFinset ∆ (γ₀.edgeFinset ∆ γ₁.edgeFinset) :=
            (symmDiff_symmDiff_cancel_left _ _).symm
          _ = γ₀.edgeFinset ∆ (γ₀.edgeFinset ∆ γ₂.edgeFinset) := by rw [hsd]
          _ = γ₂.edgeFinset := symmDiff_symmDiff_cancel_left _ _
      exact EndpointSimplePath.ext_edgeFinset hedge
    exact Finite.of_injective Φ hΦ
  · have : IsEmpty (EndpointSimplePath G v₀ v) := not_nonempty_iff.mp hne
    infer_instance

end CactusFiniteness

end Papers.arxiv_2511_15855
