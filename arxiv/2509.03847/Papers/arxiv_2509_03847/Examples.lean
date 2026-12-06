module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Do Trong Hoang, Vadim E. Levit, Eugen
   Mandrescu, "Structural properties and characterizations of $\mathbf{W}_{p}$ class",
   arXiv:2509.03847, https://arxiv.org/abs/2509.03847. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03847.StructuralProperties
public import PaperLib.Combinatorics.StructuralDecomposition.Modular
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Examples and Witnesses for $\mathbf{W}_p$ and $\alpha$-Critical Graphs

This module formalizes Example 4.7 of Hoang, Levit, and Mandrescu (`arXiv:2509.03847v1`)
together with concrete intended-domain and boundary witnesses on canonical `SimpleGraph` carriers
under standard Lean axioms:

1. **Intended-domain witness $C_5$ (`cycleGraph 5`)**:
   - Proofs that $C_5$ is connected, triangle-free, locally triangle-free, well-covered, in
     $\mathbf{W}_2$, and $\alpha$-critical with $\alpha(C_5) = 2$, and that $(C_5)_{ab} \in
     \mathbf{W}_1$ with $\alpha((C_5)_{ab}) = 1$ for every edge $ab$ of $C_5$.
   - Joint verification (`cycleGraph_five_intended_witness`) that $C_5$ simultaneously satisfies all
     hypotheses and conclusions of the main characterization and triangle-free corollaries at
     $p = 2$.
2. **Clique corona $G \circ K_p$ (`cliqueCorona G p`)**:
   - Construction of `cliqueCorona G p` on `V ⊕ (V × Fin p)` (defined inside the paper namespace
     because `PaperLib.Combinatorics.FailedZeroForcing.Products` cannot be co-imported with
     `PaperLib.Combinatorics.SimpleGraph.WellCovered`, as both define `SimpleGraph.wheelGraph`)
     and proofs that $\alpha(G \circ K_p) = |V|$ and $G \circ K_p \in \mathbf{W}_p$ for every
     nonempty finite graph $G$ and $p \ge 1$.
   - Proof that $G \circ K_p$ is not $\alpha$-critical whenever $G$ contains at least one edge
     (and in particular whenever $G$ is connected with $n(G) > 1$),
     together with the sharp boundary witness $\overline{K_2} \circ K_p$
     ($n(\overline{K_2}) = 2 > 1$, edgeless), which is $\alpha$-critical for every $p \ge 1$.
3. **Join $(K_{n_1} \sqcup K_{n_2}) + (K_{m_1} \sqcup K_{m_2})$ via `SimpleGraph.join`**:
   - Construction of `example47cGraph n₁ n₂ m₁ m₂` on `SimpleGraph.join` and proofs that
     $\alpha = 2$, membership in $\mathbf{W}_p$ holds whenever $n_1, n_2, m_1, m_2 \ge p \ge 1$,
     non-$\alpha$-criticality holds for all $n_1, n_2, m_1, m_2 \ge p \ge 1$, and local
     triangle-freeness holds whenever $n_1, n_2, m_1, m_2 \le 2$.

## Main declarations

* `cycleGraph_five_cliqueFree_three`, `locallyTriangleFree_cycleGraph_five`,
  `cycleGraph_five_connected`, `cycleGraph_five_indepNum`, `cycleGraph_five_isWellCovered`,
  `cycleGraph_five_isWpGraph_two`, `isAlphaCritical_cycleGraph_five`,
  `cycleGraph_five_edgeLocalize_isWpGraph_one`, `cycleGraph_five_intended_witness`.
* `cliqueCorona`, `cliqueCorona_adj_inl_inl`, `cliqueCorona_adj_inl_inr`,
  `cliqueCorona_adj_inr_inl`, `cliqueCorona_adj_inr_inr`, `cliqueCorona_indepNum`,
  `cliqueCorona_isWpGraph`, `not_isCriticalEdge_cliqueCorona_of_adj`,
  `not_isAlphaCritical_cliqueCorona_of_exists_adj`,
  `not_isAlphaCritical_cliqueCorona_of_connected`, `isAlphaCritical_cliqueCorona_bot_fin_two`.
* `example47cGraph`, `example47cGraph_indepNum`, `example47cGraph_isWpGraph`,
  `not_isAlphaCritical_example47cGraph`, `locallyTriangleFree_example47cGraph`.

## Source correspondence

Formalizes Section 4, Example 4.7 (`WpGraphs_Sep_03.tex:674-680`).

## Formalization Notes

Part (b) of Example 4.7 (`WpGraphs_Sep_03.tex:677`) omits the hypothesis that `G` has at least
one edge; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2509_03847

open SimpleGraph Finset

section CountingHelper

private lemma card_le_card_sdiff_of_exists_inj {α β : Type*} [Fintype β] [DecidableEq β]
    (used : Finset α) (uncov : Finset β) (R : α → β → Prop)
    (hex : ∀ a ∈ used, ∃ b ∈ Finset.univ \ uncov, R a b)
    (hinj : ∀ a₁ ∈ used, ∀ a₂ ∈ used, ∀ b, R a₁ b → R a₂ b → a₁ = a₂) :
    used.card ≤ (Finset.univ \ uncov).card := by
  classical
  by_cases hemp : used = ∅
  · simp [hemp]
  · obtain ⟨a₀, ha₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    let b₀ : β := (hex a₀ ha₀).choose
    let g : α → β := fun a ↦ if ha : a ∈ used then (hex a ha).choose else b₀
    refine Finset.card_le_card_of_injOn g (fun a ha ↦ ?_) (fun a₁ ha₁ a₂ ha₂ hgeg ↦ ?_)
    · dsimp only [g]
      split_ifs with h
      · exact (hex a h).choose_spec.1
      · exact (h (Finset.mem_coe.mp ha)).elim
    · dsimp only [g] at hgeg
      split_ifs at hgeg with h₁ h₂
      all_goals try exact (‹_ ∉ used› (Finset.mem_coe.mp ‹_›)).elim
      exact hinj a₁ h₁ a₂ h₂ _ (hex a₁ h₁).choose_spec.2 (hgeg ▸ (hex a₂ h₂).choose_spec.2)

end CountingHelper

/-! ### 1. Intended-Domain Witness `cycleGraph 5` ($C_5$) -/

section CycleGraphFive

private lemma cycleGraph_five_no_three_clique (t : Finset (Fin 5))
    (h1 : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (cycleGraph 5).Adj x y) (h2 : t.card = 3) : False := by
  revert t
  decide

/-- The 5-cycle $C_5$ is triangle-free. -/
theorem cycleGraph_five_cliqueFree_three : (cycleGraph 5).CliqueFree 3 := fun t ht ↦
  cycleGraph_five_no_three_clique t (fun _ hx _ hy hxy ↦ ht.1 hx hy hxy) ht.2

/-- The 5-cycle $C_5$ is locally triangle-free. -/
theorem locallyTriangleFree_cycleGraph_five : LocallyTriangleFree (cycleGraph 5) :=
  LocallyTriangleFree.of_cliqueFree_three cycleGraph_five_cliqueFree_three

/-- The 5-cycle $C_5$ is connected. -/
theorem cycleGraph_five_connected : (cycleGraph 5).Connected :=
  connected_cycleGraph_add_one (n := 4)

private lemma cycleGraph_five_isIndepSet_card_le_two (M : Finset (Fin 5))
    (hM : (cycleGraph 5).IsIndepSet (M : Set (Fin 5))) : M.card ≤ 2 := by
  revert M
  decide

/-- The independence number of $C_5$ equals `2`. -/
theorem cycleGraph_five_indepNum : (cycleGraph 5).indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨M, hM⟩ := (cycleGraph 5).maximumIndepSet_exists
    rw [← maximumIndepSet_card_eq_indepNum M hM]
    exact cycleGraph_five_isIndepSet_card_le_two M hM.isIndepSet
  · have hind : (cycleGraph 5).IsIndepSet (({0, 2} : Finset (Fin 5)) : Set (Fin 5)) := by
      decide
    simpa using hind.card_le_indepNum

private lemma cycleGraph_five_maximal_card_two (S : Finset (Fin 5))
    (hS : (cycleGraph 5).IsIndepSet (S : Set (Fin 5)) ∧
      ∀ x : Fin 5, x ∉ S → ∃ y ∈ S, (cycleGraph 5).Adj y x) : S.card = 2 := by
  revert S
  decide

/-- The 5-cycle $C_5$ is well-covered. -/
theorem cycleGraph_five_isWellCovered : (cycleGraph 5).IsWellCovered := by
  rw [isWellCovered_iff_forall_finset_card_eq_indepNum]
  intro S hS
  rw [maximal_isIndepSet_finset_iff] at hS
  rw [cycleGraph_five_indepNum]
  exact cycleGraph_five_maximal_card_two S hS

private lemma cycleGraph_five_pair_extend_of_card_le_one (A₀ A₁ : Finset (Fin 5))
    (hA₀ : (cycleGraph 5).IsIndepSet (A₀ : Set (Fin 5)))
    (hA₁ : (cycleGraph 5).IsIndepSet (A₁ : Set (Fin 5)))
    (hdisj : Disjoint A₀ A₁) (hcard₁ : A₁.card ≤ 1) :
    ∃ S₀ S₁ : Finset (Fin 5),
      (cycleGraph 5).IsIndepSet (S₀ : Set (Fin 5)) ∧ S₀.card = 2 ∧
      (cycleGraph 5).IsIndepSet (S₁ : Set (Fin 5)) ∧ S₁.card = 2 ∧
      Disjoint S₀ S₁ ∧ A₀ ⊆ S₀ ∧ A₁ ⊆ S₁ := by
  revert A₀ A₁
  decide

private lemma cycleGraph_five_pair_extend_of_card_eq_two (S₁ A₀ : Finset (Fin 5))
    (hS₁ : (cycleGraph 5).IsIndepSet (S₁ : Set (Fin 5))) (hcard₁ : S₁.card = 2)
    (hA₀ : (cycleGraph 5).IsIndepSet (A₀ : Set (Fin 5))) (hdisj : Disjoint A₀ S₁) :
    ∃ S₀ : Finset (Fin 5),
      (cycleGraph 5).IsIndepSet (S₀ : Set (Fin 5)) ∧ S₀.card = 2 ∧
      Disjoint S₀ S₁ ∧ A₀ ⊆ S₀ := by
  revert S₁ A₀
  decide

/-- The 5-cycle $C_5$ belongs to $\mathbf{W}_2$. -/
theorem cycleGraph_five_isWpGraph_two : (cycleGraph 5).IsWpGraph 2 := by
  rw [isWpGraph_iff, cycleGraph_five_indepNum]
  refine ⟨by omega, by simp, fun A hAind hAdisj ↦ ?_⟩
  have hdisj01 : Disjoint (A 0) (A 1) := hAdisj (by decide)
  have hcard1_le : (A 1).card ≤ 2 := cycleGraph_five_isIndepSet_card_le_two (A 1) (hAind 1)
  by_cases h1_eq2 : (A 1).card = 2
  · obtain ⟨S₀, hS₀ind, hS₀card, hS₀disj, hA₀S₀⟩ :=
      cycleGraph_five_pair_extend_of_card_eq_two (A 1) (A 0) (hAind 1) h1_eq2 (hAind 0) hdisj01
    refine ⟨![S₀, A 1], fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨hS₀ind, hS₀card⟩
      · exact ⟨hAind 1, h1_eq2⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hS₀disj
      · exact hS₀disj.symm
      · exact (hij rfl).elim
    · fin_cases i
      · exact hA₀S₀
      · exact Finset.Subset.rfl
  · obtain ⟨S₀, S₁, hS₀ind, hS₀card, hS₁ind, hS₁card, hSdisj, hA₀S₀, hA₁S₁⟩ :=
      cycleGraph_five_pair_extend_of_card_le_one (A 0) (A 1) (hAind 0) (hAind 1) hdisj01
        (by omega)
    refine ⟨![S₀, S₁], fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i
      · exact ⟨hS₀ind, hS₀card⟩
      · exact ⟨hS₁ind, hS₁card⟩
    · fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · exact hSdisj
      · exact hSdisj.symm
      · exact (hij rfl).elim
    · fin_cases i
      · exact hA₀S₀
      · exact hA₁S₁

private lemma cycleGraph_five_exists_indep_three_deleteEdge (a b : Fin 5)
    (hab : (cycleGraph 5).Adj a b) :
    ∃ T : Finset (Fin 5),
      ((cycleGraph 5).deleteEdges {s(a, b)}).IsIndepSet (T : Set (Fin 5)) ∧ T.card = 3 := by
  revert a b
  decide

/-- The 5-cycle $C_5$ is $\alpha$-critical. -/
theorem isAlphaCritical_cycleGraph_five : IsAlphaCritical (cycleGraph 5) := by
  intro a b hab
  refine ⟨hab, ?_⟩
  obtain ⟨T, hTind, hTcard⟩ := cycleGraph_five_exists_indep_three_deleteEdge a b hab
  have hle := hTind.card_le_indepNum
  rw [hTcard] at hle
  rw [cycleGraph_five_indepNum]
  omega

private lemma cycleGraph_five_exists_non_neighbor (a b : Fin 5) :
    ∃ x : Fin 5, x ∉ (cycleGraph 5).neighborSet a ∪ (cycleGraph 5).neighborSet b := by
  revert a b
  decide

/-- For every edge $ab$ of $C_5$, the edge-localized graph $(C_5)_{ab}$ belongs to $\mathbf{W}_1$
and satisfies $\alpha((C_5)_{ab}) = \alpha(C_5) - 1 = 1$. -/
theorem cycleGraph_five_edgeLocalize_isWpGraph_one ⦃a b : Fin 5⦄
    (hab : (cycleGraph 5).Adj a b) :
    ((cycleGraph 5).edgeLocalize a b).IsWpGraph 1 ∧
      ((cycleGraph 5).edgeLocalize a b).indepNum = (cycleGraph 5).indepNum - 1 := by
  have hcrit : IsCriticalEdge (cycleGraph 5) a b := isAlphaCritical_cycleGraph_five hab
  have hα_loc : ((cycleGraph 5).edgeLocalize a b).indepNum = (cycleGraph 5).indepNum - 1 :=
    (isCriticalEdge_iff_indepNum_edgeLocalize_eq_sub_one.mp hcrit).2
  have hα_one : ((cycleGraph 5).edgeLocalize a b).indepNum = 1 := by
    rw [hα_loc, cycleGraph_five_indepNum]
  have htop : (cycleGraph 5).edgeLocalize a b = ⊤ := by
    ext u v
    simp only [top_adj]
    refine ⟨fun huv ↦ ((cycleGraph 5).edgeLocalize a b).ne_of_adj huv, fun huv ↦ ?_⟩
    by_contra hnot
    have hind : ((cycleGraph 5).edgeLocalize a b).IsIndepSet (({u, v} : Finset _) : Set _) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hxy rfl).elim
      · exact hnot
      · exact fun h ↦ hnot h.symm
      · exact (hxy rfl).elim
    have hle := hind.card_le_indepNum
    rw [Finset.card_pair huv, hα_one] at hle
    omega
  obtain ⟨x, hx⟩ := cycleGraph_five_exists_non_neighbor a b
  have hne : Nonempty {y : Fin 5 // y ∈ ((cycleGraph 5).neighborSet a ∪
      (cycleGraph 5).neighborSet b)ᶜ} := ⟨⟨x, hx⟩⟩
  refine ⟨?_, hα_loc⟩
  rw [htop]
  exact isWpGraph_completeGraph le_rfl Nat.card_pos

/-- Joint intended-domain witness: $C_5$ is connected, triangle-free, locally triangle-free,
well-covered, in $\mathbf{W}_2$, and $\alpha$-critical with $\alpha(C_5) > 1$, and every edge
localization $(C_5)_{ab}$ lies in $\mathbf{W}_1$ with $\alpha((C_5)_{ab}) = \alpha(C_5) - 1$. -/
theorem cycleGraph_five_intended_witness :
    1 < (cycleGraph 5).indepNum ∧
    (cycleGraph 5).Connected ∧
    (cycleGraph 5).CliqueFree 3 ∧
    LocallyTriangleFree (cycleGraph 5) ∧
    (cycleGraph 5).IsWellCovered ∧
    (cycleGraph 5).IsWpGraph 2 ∧
    IsAlphaCritical (cycleGraph 5) ∧
    ∀ ⦃a b : Fin 5⦄, (cycleGraph 5).Adj a b →
      ((cycleGraph 5).edgeLocalize a b).IsWpGraph 1 ∧
        ((cycleGraph 5).edgeLocalize a b).indepNum = (cycleGraph 5).indepNum - 1 :=
  ⟨by rw [cycleGraph_five_indepNum]; omega,
   cycleGraph_five_connected,
   cycleGraph_five_cliqueFree_three,
   locallyTriangleFree_cycleGraph_five,
   cycleGraph_five_isWellCovered,
   cycleGraph_five_isWpGraph_two,
   isAlphaCritical_cycleGraph_five,
   cycleGraph_five_edgeLocalize_isWpGraph_one⟩

end CycleGraphFive

/-! ### 2. Clique Corona $G \circ K_p$ -/

section CliqueCorona

-- `PaperLib.Combinatorics.FailedZeroForcing.Products` cannot be co-imported alongside
-- `PaperLib.Combinatorics.SimpleGraph.WellCovered` (both define `SimpleGraph.wheelGraph`),
-- so `cliqueCorona` specializes $G \circ K_p$ cleanly inside `namespace Papers.arxiv_2509_03847`.

/-- The clique corona $G \circ K_p$ obtained from a simple graph `G` on `V` by attaching a
complete graph $K_p$ to each vertex $v \in V$ and joining $v$ to all vertices of its copy of $K_p$.
Each fiber $\{v\} \cup (\{v\} \times \mathrm{Fin}\,p)$ forms a clique $K_{p+1}$. -/
def cliqueCorona {V : Type*} (G : SimpleGraph V) (p : ℕ) : SimpleGraph (V ⊕ (V × Fin p)) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | .inl u, .inr (v, _) => u = v
    | .inr (u, _), .inl v => u = v
    | .inr (u, i), .inr (v, j) => u = v ∧ i ≠ j
  symm := ⟨fun x y h ↦ by
    rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
    · exact G.symm.symm _ _ h
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h ↦ by
    rcases x with v | ⟨_, _⟩
    · exact G.loopless.irrefl v h
    · exact h.2 rfl⟩

@[simp]
theorem cliqueCorona_adj_inl_inl {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V) :
    (cliqueCorona G p).Adj (.inl u) (.inl v) ↔ G.Adj u v :=
  Iff.rfl

@[simp]
theorem cliqueCorona_adj_inl_inr {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V) (i : Fin p) :
    (cliqueCorona G p).Adj (.inl u) (.inr (v, i)) ↔ u = v :=
  Iff.rfl

@[simp]
theorem cliqueCorona_adj_inr_inl {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V) (i : Fin p) :
    (cliqueCorona G p).Adj (.inr (u, i)) (.inl v) ↔ u = v :=
  Iff.rfl

@[simp]
theorem cliqueCorona_adj_inr_inr {V : Type*} (G : SimpleGraph V) (p : ℕ) (u v : V)
    (i j : Fin p) :
    (cliqueCorona G p).Adj (.inr (u, i)) (.inr (v, j)) ↔ u = v ∧ i ≠ j :=
  Iff.rfl

private def coronaFiber {V : Type*} (p : ℕ) : V ⊕ (V × Fin p) → V
  | .inl v => v
  | .inr (v, _) => v

private lemma cliqueCorona_adj_of_fiber_eq_of_ne {V : Type*} (G : SimpleGraph V) (p : ℕ)
    {x y : V ⊕ (V × Fin p)} (hfib : coronaFiber p x = coronaFiber p y) (hne : x ≠ y) :
    (cliqueCorona G p).Adj x y := by
  rcases x with u | ⟨u, i⟩ <;> rcases y with v | ⟨v, j⟩
  · simp only [coronaFiber] at hfib
    exact (hne (congrArg Sum.inl hfib)).elim
  · exact hfib
  · exact hfib
  · simp only [coronaFiber] at hfib
    refine ⟨hfib, fun hij ↦ hne ?_⟩
    subst hfib hij
    rfl

private lemma cliqueCorona_injOn_fiber_of_isIndepSet {V : Type*} {G : SimpleGraph V} {p : ℕ}
    {I : Finset (V ⊕ (V × Fin p))}
    (hI : (cliqueCorona G p).IsIndepSet (I : Set (V ⊕ (V × Fin p)))) :
    Set.InjOn (coronaFiber p) (I : Set (V ⊕ (V × Fin p))) := by
  intro x hx y hy hfib
  by_contra hne
  exact hI hx hy hne (cliqueCorona_adj_of_fiber_eq_of_ne G p hfib hne)

private lemma cliqueCorona_indepSet_card_le {V : Type*} [Finite V] {G : SimpleGraph V} {p : ℕ}
    {I : Finset (V ⊕ (V × Fin p))}
    (hI : (cliqueCorona G p).IsIndepSet (I : Set (V ⊕ (V × Fin p)))) :
    I.card ≤ Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard : (I.image (coronaFiber p)).card = I.card :=
    Finset.card_image_of_injOn (cliqueCorona_injOn_fiber_of_isIndepSet hI)
  rw [← hcard, Nat.card_eq_fintype_card]
  exact Finset.card_le_univ _

/-- For every finite graph `G` and $p \ge 1$, the clique corona $G \circ K_p$ has
independence number $\alpha(G \circ K_p) = |V(G)|$. -/
theorem cliqueCorona_indepNum {V : Type*} [Finite V] (G : SimpleGraph V)
    {p : ℕ} (hp : 1 ≤ p) :
    (cliqueCorona G p).indepNum = Nat.card V := by
  classical
  have : Fintype V := Fintype.ofFinite V
  apply le_antisymm
  · obtain ⟨M, hM⟩ := (cliqueCorona G p).maximumIndepSet_exists
    rw [← maximumIndepSet_card_eq_indepNum M hM]
    exact cliqueCorona_indepSet_card_le hM.isIndepSet
  · let f : V ↪ V ⊕ (V × Fin p) :=
      ⟨fun v ↦ Sum.inr (v, ⟨0, hp⟩), fun u v h ↦ by
        injection h with h'
        exact (Prod.mk.inj h').1⟩
    let S₀ : Finset (V ⊕ (V × Fin p)) := Finset.univ.map f
    have hS₀ind : (cliqueCorona G p).IsIndepSet (S₀ : Set (V ⊕ (V × Fin p))) := by
      intro x hx y hy hxy hadj
      rw [Finset.coe_map, Set.mem_image] at hx hy
      rcases hx with ⟨u, -, rfl⟩
      rcases hy with ⟨v, -, rfl⟩
      exact hxy (by
        have huv : u = v := hadj.1
        subst huv
        rfl)
    have hle := hS₀ind.card_le_indepNum
    simpa [S₀, Nat.card_eq_fintype_card] using hle

/-- For every nonempty finite graph `G` and $p \ge 1$, the clique corona $G \circ K_p$ belongs
to $\mathbf{W}_p$. -/
theorem cliqueCorona_isWpGraph {V : Type*} [Finite V] [Nonempty V] (G : SimpleGraph V)
    {p : ℕ} (hp : 1 ≤ p) :
    (cliqueCorona G p).IsWpGraph p := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hcard_le : p ≤ Nat.card (V ⊕ (V × Fin p)) := by
    rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_fin]
    have hV : 1 ≤ Fintype.card V := Fintype.card_pos
    nlinarith
  refine ⟨hp, hcard_le, fun A hAind hAdisj ↦ ?_⟩
  let uncov : V → Finset (Fin p) := fun v ↦
    Finset.univ.filter fun k : Fin p ↦ ∀ x ∈ A k, coronaFiber p x ≠ v
  let usedR : V → Finset (Fin p) := fun v ↦
    Finset.univ.filter fun i : Fin p ↦ ∃ k : Fin p, Sum.inr (v, i) ∈ A k
  have hcard_uncov_le : ∀ v : V, (uncov v).card ≤ (Finset.univ \ usedR v).card := by
    intro v
    have hused_le : (usedR v).card ≤ (Finset.univ \ uncov v).card := by
      refine card_le_card_sdiff_of_exists_inj (usedR v) (uncov v)
        (fun i k ↦ Sum.inr (v, i) ∈ A k)
        (fun i hi ↦ ?_) (fun i _ j _ k hiA hjA ↦ ?_)
      · obtain ⟨k, hkA⟩ := (Finset.mem_filter.mp hi).2
        refine ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hk_u ↦ ?_⟩, hkA⟩
        exact (Finset.mem_filter.mp hk_u).2 (Sum.inr (v, i)) hkA rfl
      · have heq := cliqueCorona_injOn_fiber_of_isIndepSet (hAind k) hiA hjA rfl
        injection heq with h'
        exact (Prod.mk.inj h').2
    have h1 : (uncov v).card + (Finset.univ \ uncov v).card = p := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    have h2 : (usedR v).card + (Finset.univ \ usedR v).card = p := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  have hex_W : ∀ v : V, ∃ W : Finset (Fin p),
      W ⊆ Finset.univ \ usedR v ∧ W.card = (uncov v).card :=
    fun v ↦ Finset.exists_subset_card_eq (hcard_uncov_le v)
  choose W hW_sub hW_card using hex_W
  let eMatch : ∀ v : V, uncov v ≃ W v := fun v ↦
    Fintype.equivOfCardEq (by simp [hW_card v])
  let pick : V → Fin p → Finset (V ⊕ (V × Fin p)) := fun v k ↦
    if hk : k ∈ uncov v then {Sum.inr (v, (eMatch v ⟨k, hk⟩).1)} else ∅
  let S : Fin p → Finset (V ⊕ (V × Fin p)) := fun k ↦
    A k ∪ Finset.univ.biUnion (fun v : V ↦ pick v k)
  have hS_inj : ∀ k : Fin p, Set.InjOn (coronaFiber p) (S k : Set (V ⊕ (V × Fin p))) := by
    intro k x hx y hy hfib
    rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion] at hx hy
    rcases hx with hxA | ⟨v₁, -, hxP⟩ <;> rcases hy with hyA | ⟨v₂, -, hyP⟩
    · exact cliqueCorona_injOn_fiber_of_isIndepSet (hAind k) hxA hyA hfib
    · dsimp only [pick] at hyP
      split_ifs at hyP with hk₂
      · rw [Finset.mem_singleton] at hyP
        subst hyP
        exact ((Finset.mem_filter.mp hk₂).2 x hxA hfib).elim
      · exact (Finset.notMem_empty y hyP).elim
    · dsimp only [pick] at hxP
      split_ifs at hxP with hk₁
      · rw [Finset.mem_singleton] at hxP
        subst hxP
        exact ((Finset.mem_filter.mp hk₁).2 y hyA hfib.symm).elim
      · exact (Finset.notMem_empty x hxP).elim
    · dsimp only [pick] at hxP hyP
      split_ifs at hxP with hk₁ <;> split_ifs at hyP with hk₂
      all_goals try exact (Finset.notMem_empty _ ‹_›).elim
      rw [Finset.mem_singleton] at hxP hyP
      subst hxP hyP
      simp only [coronaFiber] at hfib
      subst hfib
      rfl
  have hS_surj : ∀ k : Fin p, ∀ v : V, ∃ x ∈ S k, coronaFiber p x = v := by
    intro k v
    by_cases hk : k ∈ uncov v
    · refine ⟨Sum.inr (v, (eMatch v ⟨k, hk⟩).1), Finset.mem_union_right _ ?_, rfl⟩
      refine Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, ?_⟩
      dsimp only [pick]
      rw [dite_eq_left hk]
      exact Finset.mem_singleton_self _
    · have hnot : ¬ ∀ x ∈ A k, coronaFiber p x ≠ v := by simpa [uncov] using hk
      push Not at hnot
      obtain ⟨x, hxA, hfib⟩ := hnot
      exact ⟨x, Finset.mem_union_left _ hxA, hfib⟩
  refine ⟨S, fun k ↦ ?_, fun k₁ k₂ hk₁₂ ↦ ?_, fun k ↦ Finset.subset_union_left⟩
  · refine ⟨fun x hx y hy hxy hadj ↦ ?_, ?_⟩
    · rcases x with u | ⟨u, i⟩ <;> rcases y with w | ⟨w, j⟩
      · have hxA : Sum.inl u ∈ A k := by
          rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion] at hx
          rcases hx with hxA | ⟨v, -, hxP⟩
          · exact hxA
          · dsimp only [pick] at hxP
            split_ifs at hxP
            · simp at hxP
            · exact (Finset.notMem_empty _ hxP).elim
        have hyA : Sum.inl w ∈ A k := by
          rw [Finset.mem_coe, Finset.mem_union, Finset.mem_biUnion] at hy
          rcases hy with hyA | ⟨v, -, hyP⟩
          · exact hyA
          · dsimp only [pick] at hyP
            split_ifs at hyP
            · simp at hyP
            · exact (Finset.notMem_empty _ hyP).elim
        exact hAind k hxA hyA hxy hadj
      · exact hxy (hS_inj k hx hy hadj)
      · exact hxy (hS_inj k hx hy hadj)
      · exact hxy (hS_inj k hx hy hadj.1)
    · rw [cliqueCorona_indepNum G hp, Nat.card_eq_fintype_card,
        ← Finset.card_image_of_injOn (hS_inj k)]
      have himg : (S k).image (coronaFiber p) = Finset.univ := by
        ext v
        simp only [Finset.mem_image, Finset.mem_univ, iff_true]
        exact hS_surj k v
      rw [himg, Finset.card_univ]
  · rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_union, Finset.mem_biUnion] at hz₁ hz₂
    rcases hz₁ with hzA₁ | ⟨v₁, -, hzP₁⟩ <;> rcases hz₂ with hzA₂ | ⟨v₂, -, hzP₂⟩
    · exact Finset.disjoint_left.mp (hAdisj hk₁₂) hzA₁ hzA₂
    · dsimp only [pick] at hzP₂
      split_ifs at hzP₂ with hk₂
      · rw [Finset.mem_singleton] at hzP₂
        subst hzP₂
        have hw := (eMatch v₂ ⟨k₂, hk₂⟩).2
        exact (Finset.mem_sdiff.mp (hW_sub v₂ hw)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₁, hzA₁⟩)
      · exact (Finset.notMem_empty z hzP₂).elim
    · dsimp only [pick] at hzP₁
      split_ifs at hzP₁ with hk₁
      · rw [Finset.mem_singleton] at hzP₁
        subst hzP₁
        have hw := (eMatch v₁ ⟨k₁, hk₁⟩).2
        exact (Finset.mem_sdiff.mp (hW_sub v₁ hw)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₂, hzA₂⟩)
      · exact (Finset.notMem_empty z hzP₁).elim
    · dsimp only [pick] at hzP₁ hzP₂
      split_ifs at hzP₁ with hk₁ <;> split_ifs at hzP₂ with hk₂
      all_goals try exact (Finset.notMem_empty z ‹_›).elim
      rw [Finset.mem_singleton] at hzP₁ hzP₂
      rw [hzP₁] at hzP₂
      injection hzP₂ with hprod
      rcases Prod.mk.inj hprod with ⟨rfl, hval⟩
      exact hk₁₂ (congrArg Subtype.val ((eMatch v₁).injective (Subtype.ext hval)))

/-- If `G` contains an edge `uv`, then the edge `(.inl u, .inl v)` is not critical in
$G \circ K_p$, because deleting it leaves every fiber clique $K_{p+1}$ intact. -/
theorem not_isCriticalEdge_cliqueCorona_of_adj {V : Type*} [Finite V] {G : SimpleGraph V} {p : ℕ}
    (hp : 1 ≤ p) {u v : V} (hadj : G.Adj u v) :
    ¬ IsCriticalEdge (cliqueCorona G p) (.inl u) (.inl v) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have : Nonempty V := ⟨u⟩
  intro hcrit
  let G' := (cliqueCorona G p).deleteEdges {s(.inl u, .inl v)}
  obtain ⟨M, hM⟩ := G'.maximumIndepSet_exists
  have hinj : Set.InjOn (coronaFiber p) (M : Set (V ⊕ (V × Fin p))) := by
    intro x hx y hy hfib
    by_contra hne
    have hadj_c : (cliqueCorona G p).Adj x y := cliqueCorona_adj_of_fiber_eq_of_ne G p hfib hne
    have hnot_pair : s(x, y) ∉ ({s(.inl u, .inl v)} : Set (Sym2 _)) := by
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact G.ne_of_adj hadj hfib
      · exact G.ne_of_adj hadj hfib.symm
    exact hM.isIndepSet hx hy hne (deleteEdges_adj.mpr ⟨hadj_c, hnot_pair⟩)
  have hle : G'.indepNum ≤ Nat.card V := by
    rw [← maximumIndepSet_card_eq_indepNum M hM, ← Finset.card_image_of_injOn hinj,
      Nat.card_eq_fintype_card]
    exact Finset.card_le_univ _
  dsimp only [G'] at hle
  have hlt := hcrit.2
  rw [cliqueCorona_indepNum G hp] at hlt
  omega

/-- Whenever `G` has at least one edge, $G \circ K_p$ is not $\alpha$-critical. -/
theorem not_isAlphaCritical_cliqueCorona_of_exists_adj {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : ℕ} (hp : 1 ≤ p) (h : ∃ u v : V, G.Adj u v) :
    ¬ IsAlphaCritical (cliqueCorona G p) := by
  obtain ⟨u, v, hadj⟩ := h
  intro hac
  exact not_isCriticalEdge_cliqueCorona_of_adj hp hadj (hac hadj)

/-- In particular, for any connected graph `G` with $n(G) > 1$ and $p \ge 1$, the clique corona
$G \circ K_p$ is not $\alpha$-critical. -/
theorem not_isAlphaCritical_cliqueCorona_of_connected {V : Type*} [Finite V]
    {G : SimpleGraph V} {p : ℕ} (hp : 1 ≤ p) (hconn : G.Connected) (hn : 1 < Nat.card V) :
    ¬ IsAlphaCritical (cliqueCorona G p) := by
  have : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff] at hn
  obtain ⟨u, v, huv⟩ := hn
  obtain ⟨w⟩ := hconn u v
  cases w with
  | nil => exact (huv rfl).elim
  | @cons _ w _ hadj _ => exact not_isAlphaCritical_cliqueCorona_of_exists_adj hp ⟨u, w, hadj⟩

/-- Sharpness witness for the clique corona example: for the edgeless graph $G = \overline{K_2}$
on `Fin 2` ($n(G) = 2 > 1$) and every $p \ge 1$, the clique corona
$\overline{K_2} \circ K_p \cong K_{p+1} \sqcup K_{p+1}$ is $\alpha$-critical. -/
theorem isAlphaCritical_cliqueCorona_bot_fin_two {p : ℕ} (hp : 1 ≤ p) :
    IsAlphaCritical (cliqueCorona (⊥ : SimpleGraph (Fin 2)) p) := by
  let H := cliqueCorona (⊥ : SimpleGraph (Fin 2)) p
  have hα : H.indepNum = 2 := by
    rw [cliqueCorona_indepNum _ hp, Nat.card_eq_fintype_card, Fintype.card_fin]
  intro a b hab
  refine ⟨hab, ?_⟩
  have hfib_ab : coronaFiber p a = coronaFiber p b := by
    rcases a with u | ⟨u, i⟩ <;> rcases b with v | ⟨v, j⟩
    · exact False.elim hab
    · exact hab
    · exact hab
    · exact hab.1
  let v : Fin 2 := coronaFiber p a
  let w : Fin 2 := 1 - v
  have hvw : v ≠ w := by
    have hfin : ∀ x : Fin 2, x ≠ 1 - x := by decide
    exact hfin v
  let c : Fin 2 ⊕ (Fin 2 × Fin p) := .inr (w, ⟨0, hp⟩)
  have hnot_adj_c : ∀ z : Fin 2 ⊕ (Fin 2 × Fin p), coronaFiber p z = v → ¬ H.Adj z c := by
    intro z hz hadj
    rcases z with u | ⟨u, i⟩
    · exact hvw (hz.symm.trans hadj)
    · exact hvw (hz.symm.trans hadj.1)
  have hca : c ≠ a := fun h ↦ hvw (by
    have h1 : coronaFiber p c = coronaFiber p a := congrArg (coronaFiber p) h
    dsimp only [c, coronaFiber] at h1
    exact h1.symm)
  have hcb : c ≠ b := fun h ↦ hvw (by
    have h1 : coronaFiber p c = coronaFiber p b := congrArg (coronaFiber p) h
    dsimp only [c, coronaFiber] at h1
    exact hfib_ab.trans h1.symm)
  let T : Finset (Fin 2 ⊕ (Fin 2 × Fin p)) := {a, b, c}
  have hTcard : T.card = 3 := by
    have ha_not : a ∉ ({b, c} : Finset _) := by simp [H.ne_of_adj hab, hca.symm]
    have hb_not : b ∉ ({c} : Finset _) := by simp [hcb.symm]
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not,
      Finset.card_singleton]
  have hTind : (H.deleteEdges {s(a, b)}).IsIndepSet (T : Set _) := by
    intro x hx y hy hxy hadj
    rw [deleteEdges_adj, Set.mem_singleton_iff] at hadj
    simp only [T, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact (hxy rfl).elim
    · exact hadj.2 rfl
    · exact hnot_adj_c _ rfl hadj.1
    · exact hadj.2 Sym2.eq_swap
    · exact (hxy rfl).elim
    · exact hnot_adj_c _ hfib_ab.symm hadj.1
    · exact hnot_adj_c _ rfl hadj.1.symm
    · exact hnot_adj_c _ hfib_ab.symm hadj.1.symm
    · exact (hxy rfl).elim
  have hle := hTind.card_le_indepNum
  dsimp only [H] at hle
  rw [hTcard] at hle
  rw [hα]
  omega

end CliqueCorona

/-! ### 3. Join $(K_{n_1} \sqcup K_{n_2}) + (K_{m_1} \sqcup K_{m_2})$ -/

section GraphJoinExample

/-- The family of join graphs $(K_{n_1} \sqcup K_{n_2}) + (K_{m_1} \sqcup K_{m_2})$ built via
`SimpleGraph.join`. -/
def example47cGraph (n₁ n₂ m₁ m₂ : ℕ) :
    SimpleGraph ((Fin n₁ ⊕ Fin n₂) ⊕ (Fin m₁ ⊕ Fin m₂)) :=
  (completeGraph (Fin n₁) ⊕g completeGraph (Fin n₂)).join
    (completeGraph (Fin m₁) ⊕g completeGraph (Fin m₂))

private lemma disjoint_sum_complete_indepSet_card_le_two {a b : ℕ}
    {I : Finset (Fin a ⊕ Fin b)}
    (hI : (completeGraph (Fin a) ⊕g completeGraph (Fin b)).IsIndepSet (I : Set _)) :
    I.card ≤ 2 := by
  classical
  let IL : Finset (Fin a) := Finset.univ.filter fun i ↦ Sum.inl i ∈ I
  let IR : Finset (Fin b) := Finset.univ.filter fun j ↦ Sum.inr j ∈ I
  have hIL_le : IL.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    exact hI (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      (fun h ↦ hij (Sum.inl.inj h)) (by simp [hij])
  have hIR_le : IR.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    by_contra hij
    exact hI (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      (fun h ↦ hij (Sum.inr.inj h)) (by simp [hij])
  have hsub : I ⊆ IL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ IR.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    intro x hx
    rcases x with i | j
    · exact Finset.mem_union_left _
        (Finset.mem_map.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩, rfl⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hx⟩, rfl⟩)
  have hle := Finset.card_le_card hsub
  have hunion : (IL.map ⟨Sum.inl, Sum.inl_injective⟩ ∪
      IR.map ⟨Sum.inr, Sum.inr_injective⟩).card ≤ IL.card + IR.card :=
    (Finset.card_union_le _ _).trans (by simp)
  omega

private lemma example47cGraph_indepSet_card_le_two {n₁ n₂ m₁ m₂ : ℕ}
    {I : Finset ((Fin n₁ ⊕ Fin n₂) ⊕ (Fin m₁ ⊕ Fin m₂))}
    (hI : (example47cGraph n₁ n₂ m₁ m₂).IsIndepSet (I : Set _)) :
    I.card ≤ 2 := by
  classical
  by_cases hexL : ∃ y : Fin n₁ ⊕ Fin n₂, Sum.inl y ∈ I
  · obtain ⟨y₀, hy₀⟩ := hexL
    let IL : Finset (Fin n₁ ⊕ Fin n₂) := Finset.univ.filter fun y ↦ Sum.inl y ∈ I
    have hIL_ind : (completeGraph (Fin n₁) ⊕g completeGraph (Fin n₂)).IsIndepSet (IL : Set _) :=
      fun y₁ hy₁ y₂ hy₂ hy hadj ↦
        hI (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
          (fun h ↦ hy (Sum.inl.inj h)) hadj
    have hsub : I ⊆ IL.map ⟨Sum.inl, Sum.inl_injective⟩ := by
      intro x hx
      rcases x with y | z
      · exact Finset.mem_map.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hx⟩, rfl⟩
      · exact (hI hy₀ hx (by simp) (join_adj_inl_inr y₀ z)).elim
    calc
      I.card ≤ (IL.map ⟨Sum.inl, Sum.inl_injective⟩).card := Finset.card_le_card hsub
      _ = IL.card := Finset.card_map _
      _ ≤ 2 := disjoint_sum_complete_indepSet_card_le_two hIL_ind
  · push Not at hexL
    let IR : Finset (Fin m₁ ⊕ Fin m₂) := Finset.univ.filter fun z ↦ Sum.inr z ∈ I
    have hIR_ind : (completeGraph (Fin m₁) ⊕g completeGraph (Fin m₂)).IsIndepSet (IR : Set _) :=
      fun z₁ hz₁ z₂ hz₂ hz hadj ↦
        hI (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2
          (fun h ↦ hz (Sum.inr.inj h)) hadj
    have hsub : I ⊆ IR.map ⟨Sum.inr, Sum.inr_injective⟩ := by
      intro x hx
      rcases x with y | z
      · exact (hexL y hx).elim
      · exact Finset.mem_map.mpr ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_univ z, hx⟩, rfl⟩
    calc
      I.card ≤ (IR.map ⟨Sum.inr, Sum.inr_injective⟩).card := Finset.card_le_card hsub
      _ = IR.card := Finset.card_map _
      _ ≤ 2 := disjoint_sum_complete_indepSet_card_le_two hIR_ind

/-- Whenever $n_1, n_2 \ge p \ge 1$, the join graph
$(K_{n_1} \sqcup K_{n_2}) + (K_{m_1} \sqcup K_{m_2})$ has independence number `2`. -/
theorem example47cGraph_indepNum {p n₁ n₂ m₁ m₂ : ℕ}
    (hp : 1 ≤ p) (hn₁ : p ≤ n₁) (hn₂ : p ≤ n₂) :
    (example47cGraph n₁ n₂ m₁ m₂).indepNum = 2 := by
  apply le_antisymm
  · obtain ⟨M, hM⟩ := (example47cGraph n₁ n₂ m₁ m₂).maximumIndepSet_exists
    rw [← maximumIndepSet_card_eq_indepNum M hM]
    exact example47cGraph_indepSet_card_le_two hM.isIndepSet
  · let a₀ : (Fin n₁ ⊕ Fin n₂) ⊕ (Fin m₁ ⊕ Fin m₂) := .inl (.inl ⟨0, by omega⟩)
    let b₀ : (Fin n₁ ⊕ Fin n₂) ⊕ (Fin m₁ ⊕ Fin m₂) := .inl (.inr ⟨0, by omega⟩)
    have hab₀ : a₀ ≠ b₀ := by simp [a₀, b₀]
    have hind : (example47cGraph n₁ n₂ m₁ m₂).IsIndepSet (({a₀, b₀} : Finset _) : Set _) := by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [example47cGraph, a₀, b₀]
    have hle := hind.card_le_indepNum
    rwa [Finset.card_pair hab₀] at hle

private lemma disjoint_sum_complete_extend {ι : Type*} [Fintype ι]
    {a b : ℕ} (ha : Fintype.card ι ≤ a) (hb : Fintype.card ι ≤ b)
    (B : ι → Finset (Fin a ⊕ Fin b))
    (hBind : ∀ k, (completeGraph (Fin a) ⊕g completeGraph (Fin b)).IsIndepSet (B k : Set _))
    (hBdisj : Pairwise (Function.onFun Disjoint B)) :
    ∃ T : ι → Finset (Fin a ⊕ Fin b),
      (∀ k, (completeGraph (Fin a) ⊕g completeGraph (Fin b)).IsNIndepSet 2 (T k)) ∧
      Pairwise (Function.onFun Disjoint T) ∧
      ∀ k, B k ⊆ T k := by
  classical
  let usedL : Finset (Fin a) := Finset.univ.filter fun i : Fin a ↦ ∃ k : ι, Sum.inl i ∈ B k
  let uncovL : Finset ι := Finset.univ.filter fun k : ι ↦ ∀ i : Fin a, Sum.inl i ∉ B k
  have hcardL : uncovL.card ≤ (Finset.univ \ usedL).card := by
    have husedL : usedL.card ≤ (Finset.univ \ uncovL).card := by
      refine card_le_card_sdiff_of_exists_inj usedL uncovL (fun i k ↦ Sum.inl i ∈ B k)
        (fun i hi ↦ ?_) (fun i _ j _ k hiB hjB ↦ ?_)
      · obtain ⟨k, hkB⟩ := (Finset.mem_filter.mp hi).2
        refine ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hku ↦ ?_⟩, hkB⟩
        exact (Finset.mem_filter.mp hku).2 i hkB
      · by_contra hij
        exact hBind k hiB hjB (fun h ↦ hij (Sum.inl.inj h)) (by simp [hij])
    have h1 : uncovL.card + (Finset.univ \ uncovL).card = Fintype.card ι := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    have h2 : usedL.card + (Finset.univ \ usedL).card = a := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  obtain ⟨WL, hWL_sub, hWL_card⟩ := Finset.exists_subset_card_eq hcardL
  let eL : uncovL ≃ WL := Fintype.equivOfCardEq (by simp [hWL_card])
  let usedR : Finset (Fin b) := Finset.univ.filter fun j : Fin b ↦ ∃ k : ι, Sum.inr j ∈ B k
  let uncovR : Finset ι := Finset.univ.filter fun k : ι ↦ ∀ j : Fin b, Sum.inr j ∉ B k
  have hcardR : uncovR.card ≤ (Finset.univ \ usedR).card := by
    have husedR : usedR.card ≤ (Finset.univ \ uncovR).card := by
      refine card_le_card_sdiff_of_exists_inj usedR uncovR (fun j k ↦ Sum.inr j ∈ B k)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ k hj₁B hj₂B ↦ ?_)
      · obtain ⟨k, hkB⟩ := (Finset.mem_filter.mp hj).2
        refine ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hku ↦ ?_⟩, hkB⟩
        exact (Finset.mem_filter.mp hku).2 j hkB
      · by_contra hij
        exact hBind k hj₁B hj₂B (fun h ↦ hij (Sum.inr.inj h)) (by simp [hij])
    have h1 : uncovR.card + (Finset.univ \ uncovR).card = Fintype.card ι := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    have h2 : usedR.card + (Finset.univ \ usedR).card = b := by
      rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin]
    omega
  obtain ⟨WR, hWR_sub, hWR_card⟩ := Finset.exists_subset_card_eq hcardR
  let eR : uncovR ≃ WR := Fintype.equivOfCardEq (by simp [hWR_card])
  let addL : ι → Finset (Fin a ⊕ Fin b) := fun k ↦
    if hk : k ∈ uncovL then {Sum.inl (eL ⟨k, hk⟩).1} else ∅
  let addR : ι → Finset (Fin a ⊕ Fin b) := fun k ↦
    if hk : k ∈ uncovR then {Sum.inr (eR ⟨k, hk⟩).1} else ∅
  let T : ι → Finset (Fin a ⊕ Fin b) := fun k ↦ B k ∪ addL k ∪ addR k
  have hT_uniqueL : ∀ k : ι, ∃! i : Fin a, Sum.inl i ∈ T k := by
    intro k
    by_cases hk : k ∈ uncovL
    · refine ⟨(eL ⟨k, hk⟩).1, ?_, fun i hi ↦ ?_⟩
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
        dsimp only [addL]; rw [dite_eq_left hk]; exact Finset.mem_singleton_self _
      · simp only [T, addL, addR, dite_eq_left hk, Finset.mem_union, Finset.mem_singleton] at hi
        split_ifs at hi with hkR
        · simp only [Finset.mem_singleton] at hi
          rcases hi with (hiB | hiL) | hiR
          · exact ((Finset.mem_filter.mp hk).2 i hiB).elim
          · exact Sum.inl.inj hiL
          · cases hiR
        · simp only [Finset.notMem_empty, or_false] at hi
          rcases hi with hiB | hiL
          · exact ((Finset.mem_filter.mp hk).2 i hiB).elim
          · exact Sum.inl.inj hiL
    · have hnot : ¬ ∀ i : Fin a, Sum.inl i ∉ B k := by simpa [uncovL] using hk
      push Not at hnot
      obtain ⟨i₀, hi₀B⟩ := hnot
      refine ⟨i₀, Finset.mem_union_left _ (Finset.mem_union_left _ hi₀B), fun i hi ↦ ?_⟩
      simp only [T, addL, addR, dite_eq_right hk, Finset.mem_union, Finset.notMem_empty,
        or_false] at hi
      split_ifs at hi with hkR
      · simp only [Finset.mem_singleton] at hi
        rcases hi with hiB | hiR
        · by_contra hii₀
          exact hBind k hiB hi₀B (fun h ↦ hii₀ (Sum.inl.inj h)) (by simp [hii₀])
        · cases hiR
      · simp only [Finset.notMem_empty, or_false] at hi
        by_contra hii₀
        exact hBind k hi hi₀B (fun h ↦ hii₀ (Sum.inl.inj h)) (by simp [hii₀])
  have hT_uniqueR : ∀ k : ι, ∃! j : Fin b, Sum.inr j ∈ T k := by
    intro k
    by_cases hk : k ∈ uncovR
    · refine ⟨(eR ⟨k, hk⟩).1, ?_, fun j hj ↦ ?_⟩
      · refine Finset.mem_union_right _ ?_
        dsimp only [addR]; rw [dite_eq_left hk]; exact Finset.mem_singleton_self _
      · simp only [T, addL, addR, dite_eq_left hk, Finset.mem_union, Finset.mem_singleton] at hj
        split_ifs at hj with hkL
        · simp only [Finset.mem_singleton] at hj
          rcases hj with (hjB | hjL) | hjR
          · exact ((Finset.mem_filter.mp hk).2 j hjB).elim
          · cases hjL
          · exact Sum.inr.inj hjR
        · simp only [Finset.notMem_empty, or_false] at hj
          rcases hj with hjB | hjR
          · exact ((Finset.mem_filter.mp hk).2 j hjB).elim
          · exact Sum.inr.inj hjR
    · have hnot : ¬ ∀ j : Fin b, Sum.inr j ∉ B k := by simpa [uncovR] using hk
      push Not at hnot
      obtain ⟨j₀, hj₀B⟩ := hnot
      refine ⟨j₀, Finset.mem_union_left _ (Finset.mem_union_left _ hj₀B), fun j hj ↦ ?_⟩
      simp only [T, addL, addR, dite_eq_right hk, Finset.mem_union, Finset.notMem_empty,
        or_false] at hj
      split_ifs at hj with hkL
      · simp only [Finset.mem_singleton] at hj
        rcases hj with hiB | hiL
        · by_contra hjj₀
          exact hBind k hiB hj₀B (fun h ↦ hjj₀ (Sum.inr.inj h)) (by simp [hjj₀])
        · cases hiL
      · simp only [Finset.notMem_empty, or_false] at hj
        by_contra hjj₀
        exact hBind k hj hj₀B (fun h ↦ hjj₀ (Sum.inr.inj h)) (by simp [hjj₀])
  refine ⟨T, fun k ↦ ?_, fun k₁ k₂ hk₁₂ ↦ ?_, fun k ↦
    Finset.subset_union_left.trans Finset.subset_union_left⟩
  · obtain ⟨i₀, hi₀T, hi₀_uniq⟩ := hT_uniqueL k
    obtain ⟨j₀, hj₀T, hj₀_uniq⟩ := hT_uniqueR k
    have hTeq : T k = {Sum.inl i₀, Sum.inr j₀} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases x with i | j
        · exact Or.inl (congrArg Sum.inl (hi₀_uniq i hx))
        · exact Or.inr (congrArg Sum.inr (hj₀_uniq j hx))
      · rintro (rfl | rfl) <;> assumption
    rw [hTeq]
    refine ⟨?_, Finset.card_pair (by simp)⟩
    intro x hx y hy hxy
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
  · rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [T, Finset.mem_union] at hz₁ hz₂
    rcases hz₁ with (hzB₁ | hzL₁) | hzR₁ <;> rcases hz₂ with (hzB₂ | hzL₂) | hzR₂
    · exact Finset.disjoint_left.mp (hBdisj hk₁₂) hzB₁ hzB₂
    · dsimp only [addL] at hzL₂
      split_ifs at hzL₂ with hk₂
      · rw [Finset.mem_singleton] at hzL₂
        subst hzL₂
        exact (Finset.mem_sdiff.mp (hWL_sub (eL ⟨k₂, hk₂⟩).2)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₁, hzB₁⟩)
      · exact (Finset.notMem_empty z hzL₂).elim
    · dsimp only [addR] at hzR₂
      split_ifs at hzR₂ with hk₂
      · rw [Finset.mem_singleton] at hzR₂
        subst hzR₂
        exact (Finset.mem_sdiff.mp (hWR_sub (eR ⟨k₂, hk₂⟩).2)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₁, hzB₁⟩)
      · exact (Finset.notMem_empty z hzR₂).elim
    · dsimp only [addL] at hzL₁
      split_ifs at hzL₁ with hk₁
      · rw [Finset.mem_singleton] at hzL₁
        subst hzL₁
        exact (Finset.mem_sdiff.mp (hWL_sub (eL ⟨k₁, hk₁⟩).2)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₂, hzB₂⟩)
      · exact (Finset.notMem_empty z hzL₁).elim
    · dsimp only [addL] at hzL₁ hzL₂
      split_ifs at hzL₁ with hk₁ <;> split_ifs at hzL₂ with hk₂
      all_goals try exact (Finset.notMem_empty z ‹_›).elim
      rw [Finset.mem_singleton] at hzL₁ hzL₂
      rw [hzL₁] at hzL₂
      exact hk₁₂ (congrArg Subtype.val ((eL).injective (Subtype.ext (Sum.inl.inj hzL₂))))
    · dsimp only [addL] at hzL₁
      dsimp only [addR] at hzR₂
      split_ifs at hzL₁ with hk₁ <;> split_ifs at hzR₂ with hk₂
      all_goals try exact (Finset.notMem_empty z ‹_›).elim
      rw [Finset.mem_singleton] at hzL₁ hzR₂
      rw [hzL₁] at hzR₂
      cases hzR₂
    · dsimp only [addR] at hzR₁
      split_ifs at hzR₁ with hk₁
      · rw [Finset.mem_singleton] at hzR₁
        subst hzR₁
        exact (Finset.mem_sdiff.mp (hWR_sub (eR ⟨k₁, hk₁⟩).2)).2
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k₂, hzB₂⟩)
      · exact (Finset.notMem_empty z hzR₁).elim
    · dsimp only [addR] at hzR₁
      dsimp only [addL] at hzL₂
      split_ifs at hzR₁ with hk₁ <;> split_ifs at hzL₂ with hk₂
      all_goals try exact (Finset.notMem_empty z ‹_›).elim
      rw [Finset.mem_singleton] at hzR₁ hzL₂
      rw [hzR₁] at hzL₂
      cases hzL₂
    · dsimp only [addR] at hzR₁ hzR₂
      split_ifs at hzR₁ with hk₁ <;> split_ifs at hzR₂ with hk₂
      all_goals try exact (Finset.notMem_empty z ‹_›).elim
      rw [Finset.mem_singleton] at hzR₁ hzR₂
      rw [hzR₁] at hzR₂
      exact hk₁₂ (congrArg Subtype.val ((eR).injective (Subtype.ext (Sum.inr.inj hzR₂))))

/-- For $n_1, n_2, m_1, m_2 \ge p \ge 1$, the graph
$(K_{n_1} \sqcup K_{n_2}) + (K_{m_1} \sqcup K_{m_2})$ belongs to $\mathbf{W}_p$. -/
theorem example47cGraph_isWpGraph {p n₁ n₂ m₁ m₂ : ℕ}
    (hp : 1 ≤ p) (hn₁ : p ≤ n₁) (hn₂ : p ≤ n₂) (hm₁ : p ≤ m₁) (hm₂ : p ≤ m₂) :
    (example47cGraph n₁ n₂ m₁ m₂).IsWpGraph p := by
  classical
  let G47 := example47cGraph n₁ n₂ m₁ m₂
  have hcard_le : p ≤ Nat.card ((Fin n₁ ⊕ Fin n₂) ⊕ (Fin m₁ ⊕ Fin m₂)) := by
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
    omega
  refine ⟨hp, hcard_le, fun A hAind hAdisj ↦ ?_⟩
  let idxL : Finset (Fin p) := Finset.univ.filter fun k : Fin p ↦
    ∃ y : Fin n₁ ⊕ Fin n₂, Sum.inl y ∈ A k
  let idxR : Finset (Fin p) := Finset.univ \ idxL
  have hcard_idxL : Fintype.card idxL ≤ p := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ idxL).trans (by simp)
  have hcard_idxR : Fintype.card idxR ≤ p := by
    rw [Fintype.card_coe]; exact (Finset.card_le_univ idxR).trans (by simp)
  let BL : idxL → Finset (Fin n₁ ⊕ Fin n₂) := fun k ↦
    Finset.univ.filter fun y : Fin n₁ ⊕ Fin n₂ ↦ Sum.inl y ∈ A k.1
  have hBL_ind : ∀ k : idxL,
      (completeGraph (Fin n₁) ⊕g completeGraph (Fin n₂)).IsIndepSet (BL k : Set _) :=
    fun k y₁ hy₁ y₂ hy₂ hy hadj ↦
      hAind k.1 (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
        (fun h ↦ hy (Sum.inl.inj h)) hadj
  have hBL_disj : Pairwise (Function.onFun Disjoint BL) := by
    intro k₁ k₂ hk₁₂
    rw [Function.onFun, Finset.disjoint_left]
    intro y hy₁ hy₂
    exact Finset.disjoint_left.mp (hAdisj (fun h ↦ hk₁₂ (Subtype.ext h)))
      (Finset.mem_filter.mp hy₁).2 (Finset.mem_filter.mp hy₂).2
  obtain ⟨TL, hTL_max, hTL_disj, hBL_sub⟩ :=
    disjoint_sum_complete_extend (hcard_idxL.trans hn₁) (hcard_idxL.trans hn₂) BL hBL_ind hBL_disj
  let BR : idxR → Finset (Fin m₁ ⊕ Fin m₂) := fun k ↦
    Finset.univ.filter fun z : Fin m₁ ⊕ Fin m₂ ↦ Sum.inr z ∈ A k.1
  have hBR_ind : ∀ k : idxR,
      (completeGraph (Fin m₁) ⊕g completeGraph (Fin m₂)).IsIndepSet (BR k : Set _) :=
    fun k z₁ hz₁ z₂ hz₂ hz hadj ↦
      hAind k.1 (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2
        (fun h ↦ hz (Sum.inr.inj h)) hadj
  have hBR_disj : Pairwise (Function.onFun Disjoint BR) := by
    intro k₁ k₂ hk₁₂
    rw [Function.onFun, Finset.disjoint_left]
    intro z hz₁ hz₂
    exact Finset.disjoint_left.mp (hAdisj (fun h ↦ hk₁₂ (Subtype.ext h)))
      (Finset.mem_filter.mp hz₁).2 (Finset.mem_filter.mp hz₂).2
  obtain ⟨TR, hTR_max, hTR_disj, hBR_sub⟩ :=
    disjoint_sum_complete_extend (hcard_idxR.trans hm₁) (hcard_idxR.trans hm₂) BR hBR_ind hBR_disj
  let S : Fin p → Finset ((Fin n₁ ⊕ Fin n₂) ⊕ (Fin m₁ ⊕ Fin m₂)) := fun k ↦
    if hk : k ∈ idxL then (TL ⟨k, hk⟩).map ⟨Sum.inl, Sum.inl_injective⟩
    else (TR ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).map
      ⟨Sum.inr, Sum.inr_injective⟩
  have hα : G47.indepNum = 2 := example47cGraph_indepNum hp hn₁ hn₂
  refine ⟨S, fun k ↦ ?_, fun k₁ k₂ hk₁₂ ↦ ?_, fun k ↦ ?_⟩
  · dsimp only [S]
    split_ifs with hk
    · refine ⟨fun x hx y hy hxy hadj ↦ ?_, ?_⟩
      · rw [Finset.coe_map, Set.mem_image] at hx hy
        rcases hx with ⟨y₁, hy₁, rfl⟩
        rcases hy with ⟨y₂, hy₂, rfl⟩
        exact (hTL_max ⟨k, hk⟩).1 hy₁ hy₂ (fun h ↦ hxy (congrArg Sum.inl h)) hadj
      · rw [Finset.card_map, (hTL_max ⟨k, hk⟩).2, hα]
    · refine ⟨fun x hx y hy hxy hadj ↦ ?_, ?_⟩
      · rw [Finset.coe_map, Set.mem_image] at hx hy
        rcases hx with ⟨z₁, hz₁, rfl⟩
        rcases hy with ⟨z₂, hz₂, rfl⟩
        exact (hTR_max ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).1 hz₁ hz₂
          (fun h ↦ hxy (congrArg Sum.inr h)) hadj
      · rw [Finset.card_map,
          (hTR_max ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩).2, hα]
  · dsimp only [S]
    rw [Function.onFun]
    split_ifs with hk₁ hk₂ hk₂
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨y₂, hy₂, heq⟩
      have hy12 : y₁ = y₂ := Sum.inl.inj heq.symm
      subst hy12
      exact Finset.disjoint_left.mp (hTL_disj (fun h ↦ hk₁₂ (congrArg Subtype.val h))) hy₁ hy₂
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨y₁, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨z₂, _, heq⟩
      cases heq
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨z₁, _, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨y₂, _, heq⟩
      cases heq
    · rw [Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases Finset.mem_map.mp hx₁ with ⟨z₁, hz₁, rfl⟩
      rcases Finset.mem_map.mp hx₂ with ⟨z₂, hz₂, heq⟩
      have hz12 : z₁ = z₂ := Sum.inr.inj heq.symm
      subst hz12
      exact Finset.disjoint_left.mp (hTR_disj (fun h ↦ hk₁₂ (congrArg Subtype.val h))) hz₁ hz₂
  · intro x hx
    dsimp only [S]
    split_ifs with hk
    · rcases x with y | z
      · refine Finset.mem_map.mpr ⟨y, hBL_sub ⟨k, hk⟩ ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, hx⟩
      · obtain ⟨y₀, hy₀⟩ := (Finset.mem_filter.mp hk).2
        exact (hAind k hy₀ hx (by simp) (join_adj_inl_inr y₀ z)).elim
    · rcases x with y | z
      · exact (hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, y, hx⟩)).elim
      · refine Finset.mem_map.mpr
          ⟨z, hBR_sub ⟨k, Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, hk⟩⟩ ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, hx⟩

/-- Whenever $n_1, n_2, m_1 \ge p \ge 1$ (in particular when $n_1, n_2, m_1, m_2 \ge p \ge 1$),
the join graph $(K_{n_1} \sqcup K_{n_2}) + (K_{m_1} \sqcup K_{m_2})$ is not $\alpha$-critical,
because no cross edge between the two join summands is critical. -/
theorem not_isAlphaCritical_example47cGraph {p n₁ n₂ m₁ m₂ : ℕ}
    (hp : 1 ≤ p) (hn₁ : p ≤ n₁) (hn₂ : p ≤ n₂) (hm₁ : p ≤ m₁) :
    ¬ IsAlphaCritical (example47cGraph n₁ n₂ m₁ m₂) := by
  classical
  let G47 := example47cGraph n₁ n₂ m₁ m₂
  let a : (Fin n₁ ⊕ Fin n₂) ⊕ (Fin m₁ ⊕ Fin m₂) := .inl (.inl ⟨0, by omega⟩)
  let b : (Fin n₁ ⊕ Fin n₂) ⊕ (Fin m₁ ⊕ Fin m₂) := .inr (.inl ⟨0, by omega⟩)
  have hab : G47.Adj a b :=
    join_adj_inl_inr (Sum.inl (⟨0, by omega⟩ : Fin n₁)) (Sum.inl (⟨0, by omega⟩ : Fin m₁))
  intro hac
  have hcrit := hac hab
  let Gdel := G47.deleteEdges {s(a, b)}
  obtain ⟨M, hM⟩ := Gdel.maximumIndepSet_exists
  have hMle : M.card ≤ 2 := by
    by_cases hcross : (∃ y : Fin n₁ ⊕ Fin n₂, Sum.inl y ∈ M) ∧
        (∃ z : Fin m₁ ⊕ Fin m₂, Sum.inr z ∈ M)
    · obtain ⟨⟨y₀, hy₀⟩, ⟨z₀, hz₀⟩⟩ := hcross
      have hsub : M ⊆ {a, b} := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases x with y | z
        · left
          by_contra hxa
          have hadj_del : Gdel.Adj (Sum.inl y) (Sum.inr z₀) := by
            rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
            refine ⟨join_adj_inl_inr y z₀, ?_⟩
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hxa h1
            · dsimp only [b] at h1; cases h1
          exact hM.isIndepSet hx hz₀ (by simp) hadj_del
        · right
          by_contra hxb
          have hadj_del : Gdel.Adj (Sum.inl y₀) (Sum.inr z) := by
            rw [deleteEdges_adj, Set.mem_singleton_iff, Sym2.eq_iff]
            refine ⟨join_adj_inl_inr y₀ z, ?_⟩
            rintro (⟨_, h2⟩ | ⟨_, h2⟩)
            · exact hxb h2
            · dsimp only [a] at h2; cases h2
          exact hM.isIndepSet hy₀ hx (by simp) hadj_del
      exact (Finset.card_le_card hsub).trans (Finset.card_insert_le a {b})
    · have hMind : G47.IsIndepSet (M : Set _) := by
        intro x hx y hy hxy hadj
        have hnot_pair : s(x, y) ∉ ({s(a, b)} : Set (Sym2 _)) := by
          rw [Set.mem_singleton_iff, Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact hcross ⟨⟨_, hx⟩, ⟨_, hy⟩⟩
          · exact hcross ⟨⟨_, hy⟩, ⟨_, hx⟩⟩
        exact hM.isIndepSet hx hy hxy (deleteEdges_adj.mpr ⟨hadj, hnot_pair⟩)
      exact example47cGraph_indepSet_card_le_two hMind
  have hlt := hcrit.2
  rw [← maximumIndepSet_card_eq_indepNum M hM, example47cGraph_indepNum hp hn₁ hn₂] at hlt
  omega

private lemma card_finset_subtype_le_of_surj {α β : Type*} [Fintype β] {P : α → Prop}
    (g : β → α) (hsurj : ∀ a, P a → ∃ b : β, g b = a)
    (t : Finset {a : α // P a}) :
    t.card ≤ Fintype.card β := by
  classical
  have hsub : t.image Subtype.val ⊆ Finset.univ.image g := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨u, _, rfl⟩
    obtain ⟨b, hb⟩ := hsurj u.1 u.2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ b, hb⟩
  calc
    t.card = (t.image Subtype.val).card :=
      (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (Finset.univ.image g).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset β).card := Finset.card_image_le
    _ = Fintype.card β := Finset.card_univ

/-- Whenever $n_1, n_2, m_1, m_2 \le 2$, the graph
$(K_{n_1} \sqcup K_{n_2}) + (K_{m_1} \sqcup K_{m_2})$ is locally triangle-free. -/
theorem locallyTriangleFree_example47cGraph {n₁ n₂ m₁ m₂ : ℕ}
    (hn₁ : n₁ ≤ 2) (hn₂ : n₂ ≤ 2) (hm₁ : m₁ ≤ 2) (hm₂ : m₂ ≤ 2) :
    LocallyTriangleFree (example47cGraph n₁ n₂ m₁ m₂) := by
  intro x t ht
  have hcard3 := ht.2
  rcases x with (i | j) | (i | j)
  · have hle := card_finset_subtype_le_of_surj (fun k : Fin n₂ ↦ Sum.inl (Sum.inr k))
      (fun y hy ↦ by
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hy
        rcases y with (iu | ju) | zu
        · by_cases hiu : iu = i
          · exact (hy.1 (by simp [hiu])).elim
          · exact (hy.2 (by simp [example47cGraph, Ne.symm hiu])).elim
        · exact ⟨ju, rfl⟩
        · exact (hy.2 (by simp [example47cGraph])).elim) t
    rw [Fintype.card_fin] at hle; omega
  · have hle := card_finset_subtype_le_of_surj (fun k : Fin n₁ ↦ Sum.inl (Sum.inl k))
      (fun y hy ↦ by
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hy
        rcases y with (iu | ju) | zu
        · exact ⟨iu, rfl⟩
        · by_cases hju : ju = j
          · exact (hy.1 (by simp [hju])).elim
          · exact (hy.2 (by simp [example47cGraph, Ne.symm hju])).elim
        · exact (hy.2 (by simp [example47cGraph])).elim) t
    rw [Fintype.card_fin] at hle; omega
  · have hle := card_finset_subtype_le_of_surj (fun k : Fin m₂ ↦ Sum.inr (Sum.inr k))
      (fun y hy ↦ by
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hy
        rcases y with yu | (iu | ju)
        · exact (hy.2 (by simp [example47cGraph])).elim
        · by_cases hiu : iu = i
          · exact (hy.1 (by simp [hiu])).elim
          · exact (hy.2 (by simp [example47cGraph, Ne.symm hiu])).elim
        · exact ⟨ju, rfl⟩) t
    rw [Fintype.card_fin] at hle; omega
  · have hle := card_finset_subtype_le_of_surj (fun k : Fin m₁ ↦ Sum.inr (Sum.inl k))
      (fun y hy ↦ by
        simp only [Set.mem_compl_iff, mem_closedNeighborSet, not_or] at hy
        rcases y with yu | (iu | ju)
        · exact (hy.2 (by simp [example47cGraph])).elim
        · exact ⟨iu, rfl⟩
        · by_cases hju : ju = j
          · exact (hy.1 (by simp [hju])).elim
          · exact (hy.2 (by simp [example47cGraph, Ne.symm hju])).elim) t
    rw [Fintype.card_fin] at hle; omega

end GraphJoinExample

end Papers.arxiv_2509_03847
