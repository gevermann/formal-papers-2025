module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duncan Adamson, George B. Mertzios, Paul G.
   Spirakis, "Maintaining Bipartite Colourings on Temporal Graphs on a Budget",
   arXiv:2511.20338, https://arxiv.org/abs/2511.20338. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_20338.Defs

/-!
# Auxiliary Static Graph `α(𝒢)` and Factor-2 `MinUnCut` Sandwich

Formalizes the structural core of Section 4 (`main.tex:367–424`) of *Maintaining Bipartite
Colourings on Temporal Graphs on a Budget* (`arXiv:2511.20338`):

* The auxiliary static graph `α(𝒢) = (V_α, E_α)` (`auxiliaryGraph`) on `V × Fin T` whose edge set
  is the disjoint union of temporal edges `C` and same-snapshot odd-walk edges `S`
  (`main.tex:380–382`).
* **Lemma 2** (`lem:colouring_to_auxilary_graph`, `main.tex:387–401`): every proper temporal
  sequence `2`-colouring `Ψ` yields a `2`-colouring of `α(𝒢)` with exactly `Ψ.cost` monochromatic
  edges.
* **Lemma 3** (`lem:auxilary_graph_to_bipartite`, `main.tex:403–422`): on any always-bipartite
  temporal graph `𝒢`, every `2`-colouring of `α(𝒢)` with `C` monochromatic edges repairs to a
  proper temporal sequence `2`-colouring of `𝒢` of cost at most `2 * C`.
* Exact `2`-factor optimum sandwich `minUnCutCost (α(𝒢)) ≤ 𝒢.minCost Bool ≤ 2 * minUnCutCost (α(𝒢))`
  and exact vertex/edge size bounds `|V_α| = n * T`, `|E_α| ≤ n * (T - 1) + T * n^2`.

## Main definitions

* `Papers.arxiv_2511_20338.spatialGraph`
* `Papers.arxiv_2511_20338.temporalEdgeAdj`
* `Papers.arxiv_2511_20338.auxiliaryGraph`
* `Papers.arxiv_2511_20338.initColor`
* `Papers.arxiv_2511_20338.auxColoringOfTemporal`
* `Papers.arxiv_2511_20338.repairStatic`
* `Papers.arxiv_2511_20338.repairedTemporalColoring`

## Main results

* `Papers.arxiv_2511_20338.spatialGraph_adj_iff_reachable_ne`
* `Papers.arxiv_2511_20338.monoEdgeCount_auxiliaryGraph_eq`
* `Papers.arxiv_2511_20338.lemma_2_colouring_to_auxiliary_graph`
* `Papers.arxiv_2511_20338.lemma_3_auxiliary_graph_to_bipartite`
* `Papers.arxiv_2511_20338.minUnCutCost_auxiliaryGraph_le_minCost`
* `Papers.arxiv_2511_20338.minCost_le_two_mul_minUnCutCost_auxiliaryGraph`
-/

public section

namespace Papers.arxiv_2511_20338

universe u

/-! ### Parity Along Walks and the Auxiliary Static Graph `α(𝒢)` -/

/-- Parity flips on `k + 1`. -/
theorem decide_odd_succ_nat (k : ℕ) : decide (Odd (k + 1)) = !decide (Odd k) := by
  by_cases h : Odd k
  · have h2 : ¬ Odd (k + 1) := by
      rcases h with ⟨m, rfl⟩
      rintro ⟨r, hr⟩
      omega
    simp [h, h2]
  · have h2 : Odd (k + 1) := by
      rw [Nat.not_odd_iff_even] at h
      rcases h with ⟨m, rfl⟩
      exact ⟨m, by omega⟩
    simp [h, h2]

/-- Along any walk in a `2`-coloured graph, vertex colours alternate with walk-length parity. -/
theorem coloring_walk_parity {V : Type u} {G : SimpleGraph V} (φ : G.Coloring Bool)
    {u v : V} (w : G.Walk u v) : φ v = xor (φ u) (decide (Odd w.length)) := by
  induction w with
  | nil => simp
  | cons hadj p ih =>
    have hne : φ _ ≠ φ _ := φ.valid hadj
    rw [ih, SimpleGraph.Walk.length_cons, decide_odd_succ_nat]
    cases ha : φ _ <;> cases hb : φ _ <;> cases hc : decide (Odd p.length) <;> simp_all

/-- The same-snapshot odd-walk graph `S_t` of a static graph `H`: two distinct vertices are
adjacent iff they are joined by an odd-length walk in `H`. On a bipartite graph this coincides
with lying in the same connected component and opposite colour classes (`main.tex:382`). -/
def spatialGraph {V : Type u} (H : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ w : H.Walk u v, Odd w.length
  symm := ⟨fun _ _ ⟨hne, w, hw⟩ => ⟨hne.symm, w.reverse, by simpa using hw⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization for `spatialGraph`. -/
theorem spatialGraph_adj {V : Type u} {H : SimpleGraph V} {u v : V} :
    (spatialGraph H).Adj u v ↔ u ≠ v ∧ ∃ w : H.Walk u v, Odd w.length :=
  Iff.rfl

/-- Adjacency in `spatialGraph H` is equivalent, for any proper `2`-colouring `φ` of `H`, to
lying in the same connected component with distinct `φ`-colours (`main.tex:382`). -/
theorem spatialGraph_adj_iff_reachable_ne {V : Type u} {H : SimpleGraph V}
    (φ : H.Coloring Bool) (u v : V) :
    (spatialGraph H).Adj u v ↔ H.Reachable u v ∧ φ u ≠ φ v := by
  constructor
  · rintro ⟨_, w, hw⟩
    refine ⟨⟨w⟩, ?_⟩
    have hp := coloring_walk_parity φ w
    simp only [hw, decide_true] at hp
    rw [hp]
    cases φ u <;> decide
  · rintro ⟨⟨w⟩, hne⟩
    have hp := coloring_walk_parity φ w
    have hodd : Odd w.length := by
      by_contra hnot
      simp only [hnot, decide_false, Bool.xor_false] at hp
      exact hne hp.symm
    exact ⟨fun h => hne (h ▸ rfl), w, hodd⟩

/-- Temporal-edge relation `C` on `V × Fin T`: `(v, t)` is adjacent to `(v, t + 1)`
(`main.tex:380`). -/
def temporalEdgeAdj {V : Type u} {T : ℕ} (x y : V × Fin T) : Prop :=
  x.1 = y.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1)

/-- Characterization of `temporalEdgeAdj`. -/
theorem temporalEdgeAdj_iff {V : Type u} {T : ℕ} {x y : V × Fin T} :
    temporalEdgeAdj x y ↔ x.1 = y.1 ∧ (x.2.1 + 1 = y.2.1 ∨ y.2.1 + 1 = x.2.1) :=
  Iff.rfl

/-- The auxiliary static graph `α(𝒢) = (V_α, E_α)` of Section 4 (`main.tex:380–382`). -/
def auxiliaryGraph {V : Type u} {T : ℕ} (𝒢 : TemporalGraph V T) : SimpleGraph (V × Fin T) where
  Adj x y := temporalEdgeAdj x y ∨ (x.2 = y.2 ∧ (spatialGraph (𝒢.snapshot x.2)).Adj x.1 y.1)
  symm := ⟨fun x y h => by
    rcases h with ⟨hv, hd⟩ | ⟨ht, hs⟩
    · exact Or.inl ⟨hv.symm, hd.symm⟩
    · refine Or.inr ⟨ht.symm, ?_⟩
      rw [← ht]
      exact hs.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨_, hd⟩ | ⟨_, hs⟩
    · omega
    · exact hs.1 rfl⟩

/-- Adjacency characterization for `auxiliaryGraph`. -/
theorem auxiliaryGraph_adj {V : Type u} {T : ℕ} {𝒢 : TemporalGraph V T} {x y : V × Fin T} :
    (auxiliaryGraph 𝒢).Adj x y ↔
      temporalEdgeAdj x y ∨ (x.2 = y.2 ∧ (spatialGraph (𝒢.snapshot x.2)).Adj x.1 y.1) :=
  Iff.rfl

/-- Upper bound on the edge count of `α(𝒢)`: `|E_α| ≤ n * (T - 1) + T * n^2`. -/
theorem card_auxiliaryGraph_edges_le {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) [DecidableRel (auxiliaryGraph 𝒢).Adj] :
    (auxiliaryGraph 𝒢).edgeFinset.card ≤ Fintype.card V * (T - 1) + T * Fintype.card V ^ 2 := by
  classical
  let E_T := (auxiliaryGraph 𝒢).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun (x y : V × Fin T) => decide (x.2 ≠ y.2), fun _ _ => by simp [ne_comm]⟩ e = true
  let E_S := (auxiliaryGraph 𝒢).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun (x y : V × Fin T) => decide (x.2 = y.2), fun _ _ => by simp [eq_comm]⟩ e = true
  have hunion : (auxiliaryGraph 𝒢).edgeFinset = E_T ∪ E_S := by
    ext e
    simp only [E_T, E_S, Finset.mem_union, Finset.mem_filter]
    refine e.inductionOn fun x y => ?_
    simp only [Sym2.lift_mk, decide_eq_true_eq]
    tauto
  have hT : E_T.card ≤ Fintype.card V * (T - 1) := by
    let f : V × Fin (T - 1) → Sym2 (V × Fin T) :=
      fun p => s((p.1, ⟨p.2.1, by omega⟩), (p.1, ⟨p.2.1 + 1, by omega⟩))
    have hsub : E_T ⊆ Finset.univ.image f := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      refine e.inductionOn (fun x y h => ?_) he
      rcases h with ⟨hadj, hne⟩
      change (auxiliaryGraph 𝒢).Adj x y at hadj
      simp only [Sym2.lift_mk, decide_eq_true_eq] at hne
      rcases hadj with ⟨hv, hd | hd⟩ | ⟨ht, _⟩
      · refine Finset.mem_image.mpr ⟨(x.1, ⟨x.2.1, by omega⟩), Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hx : (x.1, (⟨x.2.1, by omega⟩ : Fin T)) = x := Prod.ext rfl (Fin.ext rfl)
        have hy : (x.1, (⟨x.2.1 + 1, by omega⟩ : Fin T)) = y := Prod.ext hv (Fin.ext hd)
        rw [hx, hy]
      · refine Finset.mem_image.mpr ⟨(y.1, ⟨y.2.1, by omega⟩), Finset.mem_univ _, ?_⟩
        dsimp only [f]
        have hy : (y.1, (⟨y.2.1, by omega⟩ : Fin T)) = y := Prod.ext rfl (Fin.ext rfl)
        have hx : (y.1, (⟨y.2.1 + 1, by omega⟩ : Fin T)) = x := Prod.ext hv.symm (Fin.ext hd)
        rw [hy, hx, Sym2.eq_swap]
      · exact (hne ht).elim
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hS : E_S.card ≤ T * Fintype.card V ^ 2 := by
    let f : Fin T × V × V → Sym2 (V × Fin T) := fun p => s((p.2.1, p.1), (p.2.2, p.1))
    have hsub : E_S ⊆ Finset.univ.image f := by
      intro e he
      rw [Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      refine e.inductionOn (fun x y h => ?_) he
      rcases h with ⟨_, ht⟩
      simp only [Sym2.lift_mk, decide_eq_true_eq] at ht
      refine Finset.mem_image.mpr ⟨(x.2, x.1, y.1), Finset.mem_univ _, ?_⟩
      dsimp only [f]
      have hy : (y.1, x.2) = y := Prod.ext rfl ht
      rw [hy]
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp [sq]))
  rw [hunion]
  exact (Finset.card_union_le _ _).trans (Nat.add_le_add hT hS)

/-! ### Monochromatic Edge Decomposition and Lemma 2 -/

/-- Initial (not necessarily proper) temporal `2`-colouring induced by a `2`-colouring `χ` of
`α(𝒢)`: `initColor χ t v = χ(v, t) ⊕ Odd(t)` (`main.tex:409`). -/
@[expose] def initColor {V : Type u} {T : ℕ} (χ : V × Fin T → Bool) (t : Fin T) (v : V) : Bool :=
  xor (χ (v, t)) (decide (Odd t.1))

/-- Evaluation formula for `initColor`. -/
theorem initColor_apply {V : Type u} {T : ℕ} (χ : V × Fin T → Bool) (t : Fin T) (v : V) :
    initColor χ t v = xor (χ (v, t)) (decide (Odd t.1)) := rfl

private theorem sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) := rfl

/-- Exact decomposition of monochromatic edges of `α(𝒢)` into temporal changes of `initColor χ`
and per-snapshot spatial monochromatic edges. -/
theorem monoEdgeCount_auxiliaryGraph_eq {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) (χ : V × Fin T → Bool) :
    monoEdgeCount (auxiliaryGraph 𝒢) χ =
      seqCost (initColor χ) +
        ∑ t : Fin T, monoEdgeCount (spatialGraph (𝒢.snapshot t)) (fun v => χ (v, t)) := by
  classical
  rw [monoEdgeCount_eq_card_filter]
  let M := (auxiliaryGraph 𝒢).edgeFinset.filter fun e =>
    Sym2.lift ⟨fun x y => decide (χ x = χ y), fun _ _ => by simp [eq_comm]⟩ e = true
  let M_T := M.filter fun e =>
    Sym2.lift ⟨fun (x y : V × Fin T) => decide (x.2 ≠ y.2), fun _ _ => by simp [ne_comm]⟩ e = true
  let M_S := M.filter fun e =>
    Sym2.lift ⟨fun (x y : V × Fin T) => decide (x.2 = y.2), fun _ _ => by simp [eq_comm]⟩ e = true
  have hunion : M = M_T ∪ M_S := by
    ext e
    simp only [M_T, M_S, Finset.mem_union, Finset.mem_filter]
    refine e.inductionOn fun x y => ?_
    simp only [Sym2.lift_mk, decide_eq_true_eq]
    tauto
  have hdisj : Disjoint M_T M_S := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    simp only [M_T, M_S, Finset.mem_filter] at h1 h2
    refine e.inductionOn (fun x y h1 h2 => ?_) h1 h2
    simp only [Sym2.lift_mk, decide_eq_true_eq] at h1 h2
    exact h1.2 h2.2
  have hM : M.card = M_T.card + M_S.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  change M.card = _
  rw [hM]
  congr 1
  · -- Temporal monochromatic edges = `seqCost (initColor χ)`
    rw [seqCost_eq_sum]
    have hsum : (∑ t : Fin (T - 1), hammingDist (initColor χ ⟨t.1, by omega⟩)
        (initColor χ ⟨t.1 + 1, by omega⟩)) =
        (Finset.univ.filter fun p : Fin (T - 1) × V =>
          initColor χ ⟨p.1.1, by omega⟩ p.2 ≠ initColor χ ⟨p.1.1 + 1, by omega⟩ p.2).card := by
      simp_rw [hammingDist]
      rw [← Finset.card_sigma]
      refine Finset.card_bij (fun p _ => (p.1, p.2)) ?_ ?_ ?_
      · intro ⟨t, v⟩ hp
        simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hp ⊢
        exact hp
      · rintro ⟨t₁, v₁⟩ _ ⟨t₂, v₂⟩ _ heq
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rfl
      · rintro ⟨t, v⟩ hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        exact ⟨⟨t, v⟩, by simp [hp], rfl⟩
    rw [hsum]
    symm
    refine Finset.card_bij
      (fun (p : Fin (T - 1) × V) _ =>
        s((p.2, (⟨p.1.1, by omega⟩ : Fin T)), (p.2, (⟨p.1.1 + 1, by omega⟩ : Fin T))))
      ?_ ?_ ?_
    · rintro ⟨t, v⟩ hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hxeq : χ (v, ⟨t.1, by omega⟩) = χ (v, ⟨t.1 + 1, by omega⟩) := by
        simp only [initColor, decide_odd_succ_nat] at hp
        cases ha : χ (v, ⟨t.1, by omega⟩) <;>
          cases hb : χ (v, ⟨t.1 + 1, by omega⟩) <;>
          cases hc : decide (Odd t.1) <;> simp_all
      simp only [M_T, M, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq]
      refine ⟨⟨Or.inl ⟨rfl, Or.inl rfl⟩, hxeq⟩, ?_⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
    · rintro ⟨t₁, v₁⟩ _ ⟨t₂, v₂⟩ _ heq
      rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, h2⟩
      · rcases Prod.mk.inj h1 with ⟨rfl, ht⟩
        have htv : t₁.1 = t₂.1 := by simpa using congrArg Fin.val ht
        exact Prod.ext (Fin.ext htv) rfl
      · have ht1 := congrArg Fin.val (Prod.mk.inj h1).2
        have ht2 := congrArg Fin.val (Prod.mk.inj h2).2
        simp at ht1 ht2
        omega
    · intro e he
      simp only [M_T, M, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      refine e.inductionOn (fun x y h => ?_) he
      rcases h with ⟨⟨hadj, hχ⟩, hne⟩
      change (auxiliaryGraph 𝒢).Adj x y at hadj
      simp only [Sym2.lift_mk, decide_eq_true_eq] at hχ hne
      rcases hadj with ⟨hv, hd | hd⟩ | ⟨ht, _⟩
      · refine ⟨(⟨x.2.1, by omega⟩, x.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, initColor, decide_odd_succ_nat]
          have hx : (x.1, (⟨x.2.1, by omega⟩ : Fin T)) = x := Prod.ext rfl (Fin.ext rfl)
          have hy : (x.1, (⟨x.2.1 + 1, by omega⟩ : Fin T)) = y := Prod.ext hv (Fin.ext hd)
          rw [hx, hy, hχ]
          cases χ y <;> cases decide (Odd x.2.1) <;> decide
        · have hx : (x.1, (⟨x.2.1, by omega⟩ : Fin T)) = x := Prod.ext rfl (Fin.ext rfl)
          have hy : (x.1, (⟨x.2.1 + 1, by omega⟩ : Fin T)) = y := Prod.ext hv (Fin.ext hd)
          rw [hx, hy]
      · refine ⟨(⟨y.2.1, by omega⟩, y.1), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, initColor, decide_odd_succ_nat]
          have hy : (y.1, (⟨y.2.1, by omega⟩ : Fin T)) = y := Prod.ext rfl (Fin.ext rfl)
          have hx : (y.1, (⟨y.2.1 + 1, by omega⟩ : Fin T)) = x := Prod.ext hv.symm (Fin.ext hd)
          rw [hy, hx, hχ]
          cases χ y <;> cases decide (Odd y.2.1) <;> decide
        · have hy : (y.1, (⟨y.2.1, by omega⟩ : Fin T)) = y := Prod.ext rfl (Fin.ext rfl)
          have hx : (y.1, (⟨y.2.1 + 1, by omega⟩ : Fin T)) = x := Prod.ext hv.symm (Fin.ext hd)
          rw [hy, hx, Sym2.eq_swap]
      · exact (hne ht).elim
  · -- Spatial monochromatic edges = sum over snapshots `t`
    simp_rw [monoEdgeCount_eq_card_filter]
    rw [← Finset.card_sigma]
    symm
    refine Finset.card_bij
      (fun (p : Σ t : Fin T, Sym2 V) _ => Sym2.map (fun v => (v, p.1)) p.2) ?_ ?_ ?_
    · rintro ⟨t, e⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
        true_and] at hp
      refine e.inductionOn (fun u v h => ?_) hp
      rcases h with ⟨hadj, hχ⟩
      change (spatialGraph (𝒢.snapshot t)).Adj u v at hadj
      simp only [Sym2.lift_mk, decide_eq_true_eq] at hχ
      rw [sym2_map_mk]
      simp only [M_S, M, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq]
      exact ⟨⟨Or.inr ⟨rfl, hadj⟩, hχ⟩, trivial⟩
    · rintro ⟨t₁, e₁⟩ _ ⟨t₂, e₂⟩ _ heq
      refine e₁.inductionOn (fun u₁ v₁ => ?_) heq
      refine e₂.inductionOn (fun u₂ v₂ heq => ?_)
      rw [sym2_map_mk, sym2_map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, _⟩
        rfl
      · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
        rcases Prod.mk.inj h2 with ⟨rfl, _⟩
        exact Sigma.ext rfl (heq_of_eq Sym2.eq_swap)
    · intro e he
      simp only [M_S, M, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
      refine e.inductionOn (fun x y h => ?_) he
      rcases h with ⟨⟨hadj, hχ⟩, ht⟩
      change (auxiliaryGraph 𝒢).Adj x y at hadj
      simp only [Sym2.lift_mk, decide_eq_true_eq] at hχ ht
      rcases hadj with ⟨_, hd | hd⟩ | ⟨_, hs⟩
      · omega
      · omega
      · refine ⟨⟨x.2, s(x.1, y.1)⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter,
            SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq, true_and]
          refine ⟨hs, ?_⟩
          have hy : (y.1, x.2) = y := Prod.ext rfl ht
          rw [hy]
          exact hχ
        · rw [sym2_map_mk]
          have hy : (y.1, x.2) = y := Prod.ext rfl ht
          rw [hy]

/-- The `2`-colouring of `α(𝒢)` induced by a proper temporal sequence `2`-colouring `Ψ`
(`main.tex:394`). -/
@[expose] def auxColoringOfTemporal {V : Type u} {T : ℕ} {𝒢 : TemporalGraph V T}
    (Ψ : TemporalColoring 𝒢 Bool) : V × Fin T → Bool :=
  fun p => xor (Ψ.color p.2 p.1) (decide (Odd p.2.1))

/-- **Lemma 2 (`lem:colouring_to_auxilary_graph`, explicit witness, `main.tex:387–401`)**:
`auxColoringOfTemporal Ψ` induces exactly `Ψ.cost` monochromatic edges in `α(𝒢)`. -/
theorem lemma_2_auxColoring_monoEdgeCount {V : Type u} [Fintype V] {T : ℕ}
    {𝒢 : TemporalGraph V T} (Ψ : TemporalColoring 𝒢 Bool) :
    monoEdgeCount (auxiliaryGraph 𝒢) (auxColoringOfTemporal Ψ) = Ψ.cost := by
  rw [monoEdgeCount_auxiliaryGraph_eq]
  have hinit : initColor (auxColoringOfTemporal Ψ) = fun t v => Ψ.color t v := by
    funext t v
    simp only [initColor, auxColoringOfTemporal]
    cases Ψ.color t v <;> cases decide (Odd t.1) <;> decide
  have hspatial : ∀ t : Fin T,
      monoEdgeCount (spatialGraph (𝒢.snapshot t))
        (fun v => auxColoringOfTemporal Ψ (v, t)) = 0 := by
    intro t
    rw [monoEdgeCount_eq_zero_iff]
    intro u v huv
    have hne := ((spatialGraph_adj_iff_reachable_ne (Ψ.color t) u v).mp huv).2
    simp only [auxColoringOfTemporal]
    cases ha : Ψ.color t u <;> cases hb : Ψ.color t v <;>
      cases decide (Odd t.1) <;> simp_all
  rw [hinit, Finset.sum_eq_zero fun t _ => hspatial t, Nat.add_zero,
    TemporalColoring.cost_eq_seqCost]

/-- **Lemma 2 (`lem:colouring_to_auxilary_graph`, `main.tex:387–401`)**: given any proper temporal
sequence `2`-colouring `Ψ` of `𝒢`, there exists a `2`-colouring of `α(𝒢)` with exactly `Ψ.cost`
monochromatic edges. -/
theorem lemma_2_colouring_to_auxiliary_graph {V : Type u} [Fintype V] {T : ℕ}
    {𝒢 : TemporalGraph V T} (Ψ : TemporalColoring 𝒢 Bool) :
    ∃ χ : V × Fin T → Bool, monoEdgeCount (auxiliaryGraph 𝒢) χ = Ψ.cost :=
  ⟨auxColoringOfTemporal Ψ, lemma_2_auxColoring_monoEdgeCount Ψ⟩

/-! ### Component Repair and Lemma 3 -/

/-- Elementary inequality behind Lemma 3 (`main.tex:416`): in any connected component of a
bipartite graph, flipping the smaller of the agreeing/disagreeing sets touches at most as many
vertices as there are monochromatic spatial edges in that component. -/
private theorem min_le_cross_prod {a₀ a₁ b₀ b₁ : ℕ}
    (h : (1 ≤ a₀ + b₀ ∧ 1 ≤ a₁ + b₁) ∨ a₀ + a₁ + b₀ + b₁ ≤ 1) :
    min (a₀ + a₁) (b₀ + b₁) ≤ a₀ * b₁ + a₁ * b₀ := by
  rcases h with ⟨h0, h1⟩ | hle
  · by_cases ha0 : a₀ = 0
    · subst ha0
      by_cases hb1 : b₁ = 0
      · subst hb1
        have ha1 : 1 ≤ a₁ := by omega
        have hb0 : 1 ≤ b₀ := by omega
        have hle1 : a₁ ≤ a₁ * b₀ := Nat.le_mul_of_pos_right a₁ hb0
        exact (Nat.min_le_left _ _).trans (by simpa using hle1)
      · have hb0 : 1 ≤ b₀ := by omega
        have hle1 : a₁ ≤ a₁ * b₀ := Nat.le_mul_of_pos_right a₁ hb0
        exact (Nat.min_le_left _ _).trans (by simpa using hle1)
    · by_cases ha1 : a₁ = 0
      · subst ha1
        have ha0' : 1 ≤ a₀ := by omega
        have hb1 : 1 ≤ b₁ := by omega
        have hle1 : a₀ ≤ a₀ * b₁ := Nat.le_mul_of_pos_right a₀ hb1
        exact (Nat.min_le_left _ _).trans (by simpa using hle1)
      · have ha0' : 1 ≤ a₀ := by omega
        have ha1' : 1 ≤ a₁ := by omega
        have h1' : b₁ ≤ a₀ * b₁ := Nat.le_mul_of_pos_left b₁ ha0'
        have h2' : b₀ ≤ a₁ * b₀ := Nat.le_mul_of_pos_left b₀ ha1'
        exact (Nat.min_le_right _ _).trans (by omega)
  · have hzero : a₀ + a₁ = 0 ∨ b₀ + b₁ = 0 := by omega
    rcases hzero with h1 | h2
    · rw [h1, Nat.zero_min]; exact Nat.zero_le _
    · rw [h2, Nat.min_zero]; exact Nat.zero_le _

/-- Component-wise static repair of an arbitrary `2`-colouring `init` using a proper `2`-colouring
`φ` of a bipartite graph `H`: on each connected component `K`, keep `φ` if at least as many
vertices of `K` agree with `φ` as disagree, and flip to `!φ` otherwise (`main.tex:412–416`). -/
noncomputable def repairStatic {V : Type u} [Fintype V] (H : SimpleGraph V) (φ : H.Coloring Bool)
    (init : V → Bool) : H.Coloring Bool :=
  let _ := Classical.decEq H.ConnectedComponent
  let flip (K : H.ConnectedComponent) : Bool :=
    decide (
      (Finset.univ.filter fun v : V => H.connectedComponentMk v = K ∧ init v = φ v).card <
      (Finset.univ.filter fun v : V => H.connectedComponentMk v = K ∧ init v ≠ φ v).card)
  SimpleGraph.Coloring.mk (fun v => xor (φ v) (flip (H.connectedComponentMk v))) fun {u v} huv => by
    have hcomp : H.connectedComponentMk u = H.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil⟩
    have hne : φ u ≠ φ v := φ.valid huv
    rw [hcomp]
    cases ha : φ u <;> cases hb : φ v <;> cases flip (H.connectedComponentMk v) <;> simp_all

/-- Evaluation formula for `repairStatic`. -/
theorem repairStatic_apply {V : Type u} [Fintype V] (H : SimpleGraph V) (φ : H.Coloring Bool)
    (init : V → Bool) (v : V) :
    let _ := Classical.decEq H.ConnectedComponent
    repairStatic H φ init v =
      xor (φ v) (decide (
        (Finset.univ.filter fun w : V =>
          H.connectedComponentMk w = H.connectedComponentMk v ∧ init w = φ w).card <
        (Finset.univ.filter fun w : V =>
          H.connectedComponentMk w = H.connectedComponentMk v ∧ init w ≠ φ w).card)) := by
  rfl

/-- Static repair bound (core of Lemma 3, `main.tex:416`): the number of vertices flipped by
`repairStatic H φ init` is at most `monoEdgeCount (spatialGraph H) init`. -/
theorem hammingDist_repairStatic_le_monoEdgeCount_spatialGraph {V : Type u} [Fintype V]
    (H : SimpleGraph V) (φ : H.Coloring Bool) (init : V → Bool) :
    hammingDist (fun v => repairStatic H φ init v) init ≤
      monoEdgeCount (spatialGraph H) init := by
  classical
  let A (K : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => H.connectedComponentMk v = K ∧ init v = φ v
  let B (K : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => H.connectedComponentMk v = K ∧ init v ≠ φ v
  let S₀₀ (K : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => H.connectedComponentMk v = K ∧ φ v = false ∧ init v = false
  let S₁₁ (K : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => H.connectedComponentMk v = K ∧ φ v = true ∧ init v = true
  let S₀₁ (K : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => H.connectedComponentMk v = K ∧ φ v = false ∧ init v = true
  let S₁₀ (K : H.ConnectedComponent) : Finset V :=
    Finset.univ.filter fun v => H.connectedComponentMk v = K ∧ φ v = true ∧ init v = false
  have hA_card : ∀ K, (A K).card = (S₀₀ K).card + (S₁₁ K).card := by
    intro K
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [A, S₀₀, S₁₁, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases init v <;> cases φ v <;> simp
    · rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [S₀₀, S₁₁, Finset.mem_filter] at h1 h2
      exact Bool.false_ne_true (h1.2.2.1.symm.trans h2.2.2.1)
  have hB_card : ∀ K, (B K).card = (S₀₁ K).card + (S₁₀ K).card := by
    intro K
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext v
      simp only [B, S₀₁, S₁₀, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      cases init v <;> cases φ v <;> simp
    · rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [S₀₁, S₁₀, Finset.mem_filter] at h1 h2
      exact Bool.false_ne_true (h1.2.2.1.symm.trans h2.2.2.1)
  have hham : hammingDist (fun v => repairStatic H φ init v) init =
      ∑ K : H.ConnectedComponent, min (A K).card (B K).card := by
    rw [hammingDist]
    have hpart : (Finset.univ.filter fun v : V => repairStatic H φ init v ≠ init v).card =
        ∑ K : H.ConnectedComponent,
          (Finset.univ.filter fun v : V =>
            H.connectedComponentMk v = K ∧ repairStatic H φ init v ≠ init v).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
        exact ⟨fun h => ⟨H.connectedComponentMk v, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
      · intro K₁ _ K₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro v h1 h2
        simp only [Finset.mem_filter] at h1 h2
        exact hne (h1.2.1.symm.trans h2.2.1)
    rw [hpart]
    refine Finset.sum_congr rfl fun K _ => ?_
    by_cases hlt : (A K).card < (B K).card
    · rw [Nat.min_eq_left hlt.le]
      congr 1
      ext v
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl, hne⟩
        refine ⟨rfl, ?_⟩
        rw [repairStatic_apply] at hne
        have hlt' : (Finset.univ.filter fun w : V =>
            H.connectedComponentMk w = H.connectedComponentMk v ∧ init w = φ w).card <
            (Finset.univ.filter fun w : V =>
              H.connectedComponentMk w = H.connectedComponentMk v ∧ init w ≠ φ w).card := by
          convert hlt
        simp only [hlt', decide_true] at hne
        cases ha : init v <;> cases hb : φ v <;> simp_all
      · rintro ⟨rfl, heq⟩
        refine ⟨rfl, ?_⟩
        rw [repairStatic_apply]
        have hlt' : (Finset.univ.filter fun w : V =>
            H.connectedComponentMk w = H.connectedComponentMk v ∧ init w = φ w).card <
            (Finset.univ.filter fun w : V =>
              H.connectedComponentMk w = H.connectedComponentMk v ∧ init w ≠ φ w).card := by
          convert hlt
        simp only [hlt', decide_true, heq]
        cases φ v <;> decide
    · rw [Nat.min_eq_right (Nat.le_of_not_lt hlt)]
      congr 1
      ext v
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨rfl, hne⟩
        refine ⟨rfl, ?_⟩
        rw [repairStatic_apply] at hne
        have hnot' : ¬ (Finset.univ.filter fun w : V =>
            H.connectedComponentMk w = H.connectedComponentMk v ∧ init w = φ w).card <
            (Finset.univ.filter fun w : V =>
              H.connectedComponentMk w = H.connectedComponentMk v ∧ init w ≠ φ w).card := by
          convert hlt
        simp only [hnot', decide_false, Bool.xor_false] at hne
        exact hne.symm
      · rintro ⟨rfl, hne⟩
        refine ⟨rfl, ?_⟩
        rw [repairStatic_apply]
        have hnot' : ¬ (Finset.univ.filter fun w : V =>
            H.connectedComponentMk w = H.connectedComponentMk v ∧ init w = φ w).card <
            (Finset.univ.filter fun w : V =>
              H.connectedComponentMk w = H.connectedComponentMk v ∧ init w ≠ φ w).card := by
          convert hlt
        simp only [hnot', decide_false, Bool.xor_false]
        exact hne.symm
  have hcomp_bound : ∀ K : H.ConnectedComponent,
      min (A K).card (B K).card ≤ (S₀₀ K).card * (S₁₀ K).card + (S₁₁ K).card * (S₀₁ K).card := by
    intro K
    rw [hA_card K, hB_card K]
    apply min_le_cross_prod
    by_cases hcard : (Finset.univ.filter fun v : V => H.connectedComponentMk v = K).card ≤ 1
    · right
      have hAB : (A K).card + (B K).card =
          (Finset.univ.filter fun v : V => H.connectedComponentMk v = K).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext v
          simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          tauto
        · rw [Finset.disjoint_left]
          intro v h1 h2
          simp only [A, B, Finset.mem_filter] at h1 h2
          exact h2.2.2 h1.2.2
      rw [hA_card K, hB_card K] at hAB
      omega
    · left
      have hgt : 1 < (Finset.univ.filter fun v : V => H.connectedComponentMk v = K).card := by omega
      obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      have hreach : H.Reachable u v := SimpleGraph.ConnectedComponent.exact (hu.trans hv.symm)
      obtain ⟨w⟩ := hreach
      cases w with
      | nil => exact (huv rfl).elim
      | cons hadj p =>
        rename_i z
        have hz : H.connectedComponentMk z = K :=
          (SimpleGraph.ConnectedComponent.sound
            ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩).symm.trans hu
        have hne : φ u ≠ φ z := φ.valid hadj
        have h0 : 1 ≤ (S₀₀ K).card + (S₀₁ K).card := by
          cases hφu : φ u
          · cases hiu : init u
            · have : 0 < (S₀₀ K).card := Finset.card_pos.mpr ⟨u, by simp [S₀₀, hu, hφu, hiu]⟩
              omega
            · have : 0 < (S₀₁ K).card := Finset.card_pos.mpr ⟨u, by simp [S₀₁, hu, hφu, hiu]⟩
              omega
          · have hφz : φ z = false := by cases h : φ z <;> simp_all
            cases hiz : init z
            · have : 0 < (S₀₀ K).card := Finset.card_pos.mpr ⟨z, by simp [S₀₀, hz, hφz, hiz]⟩
              omega
            · have : 0 < (S₀₁ K).card := Finset.card_pos.mpr ⟨z, by simp [S₀₁, hz, hφz, hiz]⟩
              omega
        have h1 : 1 ≤ (S₁₁ K).card + (S₁₀ K).card := by
          cases hφu : φ u
          · have hφz : φ z = true := by cases h : φ z <;> simp_all
            cases hiz : init z
            · have : 0 < (S₁₀ K).card := Finset.card_pos.mpr ⟨z, by simp [S₁₀, hz, hφz, hiz]⟩
              omega
            · have : 0 < (S₁₁ K).card := Finset.card_pos.mpr ⟨z, by simp [S₁₁, hz, hφz, hiz]⟩
              omega
          · cases hiu : init u
            · have : 0 < (S₁₀ K).card := Finset.card_pos.mpr ⟨u, by simp [S₁₀, hu, hφu, hiu]⟩
              omega
            · have : 0 < (S₁₁ K).card := Finset.card_pos.mpr ⟨u, by simp [S₁₁, hu, hφu, hiu]⟩
              omega
        exact ⟨h0, h1⟩
  have hmono : ∑ K : H.ConnectedComponent,
      ((S₀₀ K).card * (S₁₀ K).card + (S₁₁ K).card * (S₀₁ K).card) ≤
      monoEdgeCount (spatialGraph H) init := by
    rw [monoEdgeCount_eq_card_filter]
    let pairSet (K : H.ConnectedComponent) : Finset (V × V) :=
      S₀₀ K ×ˢ S₁₀ K ∪ S₀₁ K ×ˢ S₁₁ K
    have hpair_card : ∀ K, (pairSet K).card =
        (S₀₀ K).card * (S₁₀ K).card + (S₁₁ K).card * (S₀₁ K).card := by
      intro K
      rw [Finset.card_union_of_disjoint, Finset.card_product, Finset.card_product,
        Nat.mul_comm (S₀₁ K).card]
      rw [Finset.disjoint_left]
      rintro ⟨u, v⟩ h1 h2
      simp only [Finset.mem_product, S₀₀, S₀₁, Finset.mem_filter] at h1 h2
      exact Bool.false_ne_true (h1.1.2.2.2.symm.trans h2.1.2.2.2)
    simp_rw [← hpair_card]
    rw [← Finset.card_sigma]
    refine Finset.card_le_card_of_injOn (fun p => s(p.2.1, p.2.2)) ?_ ?_
    · rintro ⟨K, u, v⟩ hp
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, pairSet,
        Finset.mem_union, Finset.mem_product, S₀₀, S₁₀, S₀₁, S₁₁, Finset.mem_filter] at hp
      rw [Finset.mem_coe, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (spatialGraph H).Adj u v ∧ _
      rw [spatialGraph_adj_iff_reachable_ne φ]
      simp only [Sym2.lift_mk, decide_eq_true_eq]
      rcases hp with ⟨⟨huK, huφ, hui⟩, ⟨hvK, hvφ, hvi⟩⟩ | ⟨⟨huK, huφ, hui⟩, ⟨hvK, hvφ, hvi⟩⟩
      · exact ⟨⟨SimpleGraph.ConnectedComponent.exact (huK.trans hvK.symm), by simp [huφ, hvφ]⟩,
          by simp [hui, hvi]⟩
      · exact ⟨⟨SimpleGraph.ConnectedComponent.exact (huK.trans hvK.symm), by simp [huφ, hvφ]⟩,
          by simp [hui, hvi]⟩
    · rintro ⟨K₁, u₁, v₁⟩ h1 ⟨K₂, u₂, v₂⟩ h2 heq
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, pairSet,
        Finset.mem_union, Finset.mem_product, S₀₀, S₁₀, S₀₁, S₁₁, Finset.mem_filter] at h1 h2
      have hφ1 : φ u₁ = false ∧ φ v₁ = true := by
        rcases h1 with ⟨⟨_, h, _⟩, ⟨_, h', _⟩⟩ | ⟨⟨_, h, _⟩, ⟨_, h', _⟩⟩ <;> exact ⟨h, h'⟩
      have hφ2 : φ u₂ = false ∧ φ v₂ = true := by
        rcases h2 with ⟨⟨_, h, _⟩, ⟨_, h', _⟩⟩ | ⟨⟨_, h, _⟩, ⟨_, h', _⟩⟩ <;> exact ⟨h, h'⟩
      have hK1 : H.connectedComponentMk u₁ = K₁ := by
        rcases h1 with ⟨⟨h, _, _⟩, _⟩ | ⟨⟨h, _, _⟩, _⟩ <;> exact h
      have hK2 : H.connectedComponentMk u₂ = K₂ := by
        rcases h2 with ⟨⟨h, _, _⟩, _⟩ | ⟨⟨h, _, _⟩, _⟩ <;> exact h
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hK : K₁ = K₂ := hK1.symm.trans hK2
        subst hK
        rfl
      · exact absurd (hφ1.1.symm.trans hφ2.2) Bool.false_ne_true
  rw [hham]
  exact (Finset.sum_le_sum fun K _ => hcomp_bound K).trans hmono

/-- Temporal repair of a `2`-colouring `χ` of `α(𝒢)` using a supplied family of snapshot proper
`2`-colourings `φ` (`main.tex:409–419`). -/
noncomputable def repairedTemporalColoring {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) (φ : ∀ t : Fin T, (𝒢.snapshot t).Coloring Bool)
    (χ : V × Fin T → Bool) : TemporalColoring 𝒢 Bool where
  color t := repairStatic (𝒢.snapshot t) (φ t) (initColor χ t)

/-- Evaluation of `repairedTemporalColoring` at snapshot `t` and vertex `v`. -/
theorem repairedTemporalColoring_color {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) (φ : ∀ t : Fin T, (𝒢.snapshot t).Coloring Bool)
    (χ : V × Fin T → Bool) (t : Fin T) (v : V) :
    (repairedTemporalColoring 𝒢 φ χ).color t v =
      repairStatic (𝒢.snapshot t) (φ t) (initColor χ t) v := by
  rfl

/-- Cost bound for `repairedTemporalColoring`: at most `2 * monoEdgeCount (auxiliaryGraph 𝒢) χ`
(`main.tex:403–422`). -/
theorem cost_repairedTemporalColoring_le {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) (φ : ∀ t : Fin T, (𝒢.snapshot t).Coloring Bool)
    (χ : V × Fin T → Bool) :
    (repairedTemporalColoring 𝒢 φ χ).cost ≤ 2 * monoEdgeCount (auxiliaryGraph 𝒢) χ := by
  rw [TemporalColoring.cost_eq_seqCost, seqCost_eq_sum, monoEdgeCount_auxiliaryGraph_eq,
    seqCost_eq_sum]
  let rep (t : Fin T) (v : V) : Bool := repairStatic (𝒢.snapshot t) (φ t) (initColor χ t) v
  have hstep : ∀ t : Fin (T - 1),
      hammingDist (rep ⟨t.1, by omega⟩) (rep ⟨t.1 + 1, by omega⟩) ≤
        hammingDist (rep ⟨t.1, by omega⟩) (initColor χ ⟨t.1, by omega⟩) +
        hammingDist (initColor χ ⟨t.1, by omega⟩) (initColor χ ⟨t.1 + 1, by omega⟩) +
        hammingDist (rep ⟨t.1 + 1, by omega⟩) (initColor χ ⟨t.1 + 1, by omega⟩) := by
    intro t
    have h1 := hammingDist_triangle (rep ⟨t.1, by omega⟩) (initColor χ ⟨t.1, by omega⟩)
      (rep ⟨t.1 + 1, by omega⟩)
    have h2 := hammingDist_triangle (initColor χ ⟨t.1, by omega⟩) (initColor χ ⟨t.1 + 1, by omega⟩)
      (rep ⟨t.1 + 1, by omega⟩)
    rw [hammingDist_comm (initColor χ ⟨t.1 + 1, by omega⟩) (rep ⟨t.1 + 1, by omega⟩)] at h2
    omega
  have hsum_le : (∑ t : Fin (T - 1), hammingDist (rep ⟨t.1, by omega⟩) (rep ⟨t.1 + 1, by omega⟩)) ≤
      (∑ t : Fin (T - 1), hammingDist (rep ⟨t.1, by omega⟩) (initColor χ ⟨t.1, by omega⟩)) +
      (∑ t : Fin (T - 1), hammingDist (initColor χ ⟨t.1, by omega⟩)
        (initColor χ ⟨t.1 + 1, by omega⟩)) +
      (∑ t : Fin (T - 1), hammingDist (rep ⟨t.1 + 1, by omega⟩)
        (initColor χ ⟨t.1 + 1, by omega⟩)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun t _ => hstep t
  have hleft : (∑ t : Fin (T - 1),
      hammingDist (rep ⟨t.1, by omega⟩) (initColor χ ⟨t.1, by omega⟩)) ≤
      ∑ t : Fin T, hammingDist (rep t) (initColor χ t) := by
    let emb : Fin (T - 1) ↪ Fin T := ⟨fun t => ⟨t.1, by omega⟩, fun a b h =>
      Fin.ext (by simpa using congrArg Fin.val h)⟩
    have hle := Finset.sum_le_sum_of_subset
      (f := fun t : Fin T => hammingDist (rep t) (initColor χ t))
      (Finset.subset_univ (Finset.univ.map emb))
    rw [Finset.sum_map] at hle
    exact hle
  have hright : (∑ t : Fin (T - 1),
      hammingDist (rep ⟨t.1 + 1, by omega⟩) (initColor χ ⟨t.1 + 1, by omega⟩)) ≤
      ∑ t : Fin T, hammingDist (rep t) (initColor χ t) := by
    let emb : Fin (T - 1) ↪ Fin T := ⟨fun t => ⟨t.1 + 1, by omega⟩, fun a b h =>
      Fin.ext (by have := congrArg Fin.val h; simp at this; omega)⟩
    have hle := Finset.sum_le_sum_of_subset
      (f := fun t : Fin T => hammingDist (rep t) (initColor χ t))
      (Finset.subset_univ (Finset.univ.map emb))
    rw [Finset.sum_map] at hle
    exact hle
  have hsp : ∑ t : Fin T, hammingDist (rep t) (initColor χ t) ≤
      ∑ t : Fin T, monoEdgeCount (spatialGraph (𝒢.snapshot t)) (fun v => χ (v, t)) := by
    refine Finset.sum_le_sum fun t _ => ?_
    have hbound := hammingDist_repairStatic_le_monoEdgeCount_spatialGraph
      (𝒢.snapshot t) (φ t) (initColor χ t)
    refine hbound.trans (le_of_eq ?_)
    refine monoEdgeCount_congr_adj (spatialGraph (𝒢.snapshot t)) fun u v _ => ?_
    simp only [initColor]
    cases χ (u, t) <;> cases χ (v, t) <;> cases decide (Odd t.1) <;> decide
  change (∑ t : Fin (T - 1), hammingDist (rep ⟨t.1, by omega⟩) (rep ⟨t.1 + 1, by omega⟩)) ≤ _
  omega

/-- **Lemma 3 (`lem:auxilary_graph_to_bipartite`, `main.tex:403–422`)**: on any always-bipartite
temporal graph `𝒢`, any `2`-colouring `χ` of `α(𝒢)` inducing at most `C` monochromatic edges
yields a proper temporal sequence `2`-colouring `Ψ` of `𝒢` with cost at most `2 * C`. -/
theorem lemma_3_auxiliary_graph_to_bipartite {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) (hBip : 𝒢.IsAlwaysBipartite)
    (χ : V × Fin T → Bool) {C : ℕ} (hC : monoEdgeCount (auxiliaryGraph 𝒢) χ ≤ C) :
    ∃ Ψ : TemporalColoring 𝒢 Bool, Ψ.cost ≤ 2 * C := by
  let φ : ∀ t : Fin T, (𝒢.snapshot t).Coloring Bool :=
    fun t => Classical.choice
      (isBipartite_iff_nonempty_coloring_bool.mp ((TemporalGraph.isAlwaysBipartite_iff.mp hBip) t))
  exact ⟨repairedTemporalColoring 𝒢 φ χ,
    (cost_repairedTemporalColoring_le 𝒢 φ χ).trans (Nat.mul_le_mul_left 2 hC)⟩

/-- Lower half of the Theorem 2 optimum sandwich: `minUnCutCost (α(𝒢)) ≤ 𝒢.minCost Bool`. -/
theorem minUnCutCost_auxiliaryGraph_le_minCost {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) (hBip : 𝒢.IsAlwaysBipartite) :
    minUnCutCost (auxiliaryGraph 𝒢) ≤ 𝒢.minCost Bool := by
  obtain ⟨Ψ, hΨ, -⟩ :=
    𝒢.exists_temporalColoring_cost_eq_minCost (TemporalGraph.nonempty_temporalColoring_bool hBip)
  obtain ⟨χ, hχ⟩ := lemma_2_colouring_to_auxiliary_graph Ψ
  exact (minUnCutCost_le (auxiliaryGraph 𝒢) χ).trans (hχ.trans hΨ).le

/-- Upper half of the Theorem 2 optimum sandwich: `𝒢.minCost Bool ≤ 2 * minUnCutCost (α(𝒢))`. -/
theorem minCost_le_two_mul_minUnCutCost_auxiliaryGraph {V : Type u} [Fintype V] {T : ℕ}
    (𝒢 : TemporalGraph V T) (hBip : 𝒢.IsAlwaysBipartite) :
    𝒢.minCost Bool ≤ 2 * minUnCutCost (auxiliaryGraph 𝒢) := by
  obtain ⟨χ, hχ⟩ := exists_coloring_monoEdgeCount_eq_minUnCutCost (auxiliaryGraph 𝒢)
  obtain ⟨Ψ, hΨ⟩ := lemma_3_auxiliary_graph_to_bipartite 𝒢 hBip χ hχ.le
  exact (TemporalGraph.minCost_le Ψ).trans hΨ

end Papers.arxiv_2511_20338
