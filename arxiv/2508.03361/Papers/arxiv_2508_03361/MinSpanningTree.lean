module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Baguley, Andreas Göbel, Nicolas
   Klodt, George Skretas, John Sylvester, Viktor Zamaraev, "Temporal Exploration of Random
   Spanning Tree Models", arXiv:2508.03361 (v1), https://arxiv.org/abs/2508.03361. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_03361.Basic
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Chain

/-!
# Minimum-Weight Spanning Trees, Fast Forest Partitions, and Tree Euler Tours

Deterministic graph-theoretic foundations for Section 4 of Baguley, Göbel, Klodt, Skretas,
Sylvester, and Zamaraev, *Temporal Exploration of Random Spanning Tree Models*
(`arXiv:2508.03361v1`), proved under standard Lean axioms.

## Main declarations

- `edgeProb`, `edgeWeight`: marginal appearance probabilities $p_e$ and weights $w_e = 1/p_e$.
- `card_edgeFinset_add_card_components`, `kruskalForest`, `kruskalForest_threshold_edges`:
  acyclic component counts and Kruskal minimum-weight spanning forest.
- `exists_spanningTree_weight_le`, `exists_spanningTree_weight_le_four_mul`,
  `exists_spanningTree_weight_le_of_support`: existence of a spanning tree $T_{\min} \le G$ with
  positive edge probabilities and total weight $\sum_{e \in T_{\min}} 1/p_e \le |E(G)|$
  (`eq:assumpt`).
- `walkWeight`, `treePathWeight`, `treeDiam`, `backbone_removed_card_le`,
  `exists_fast_forest_partition`: forest weighted diameter, backbone component bound
  (`eq:edgesinL`), and fast-component partition (`clm:notmancfastcomps`).
- `DirectedTour`, `DirectedTour.count_undir_le_two`, `DirectedTour.length_le`,
  `DirectedTour.sum_weight_le`, `exists_directedTour_of_isTree`: closed directed Euler tour of a
  finite tree traversing each undirected edge at most twice.

## Source correspondence

- Section 4 (`arXiv:2508.03361v1`, `main.tex` L1070–1114 & L1208–1222).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_03361

open MeasureTheory SimpleGraph
open scoped Papers.arxiv_2508_03361

/-! ### Edge marginal probabilities and weights -/

/-- Marginal probability that edge `e` appears in a random graph drawn from `μ`. -/
noncomputable def edgeProb {V : Type*} (μ : Measure (SimpleGraph V)) (e : Sym2 V) : ℝ :=
  μ.real {F : SimpleGraph V | e ∈ F.edgeSet}

theorem edgeProb_def {V : Type*} (μ : Measure (SimpleGraph V)) (e : Sym2 V) :
    edgeProb μ e = μ.real {F : SimpleGraph V | e ∈ F.edgeSet} := by rfl

/-- Inverse-probability edge weight $w_e = 1 / p_e$ (totalized to `0` when $p_e = 0$). -/
noncomputable def edgeWeight {V : Type*} (μ : Measure (SimpleGraph V)) (e : Sym2 V) : ℝ :=
  (edgeProb μ e)⁻¹

theorem edgeWeight_def {V : Type*} (μ : Measure (SimpleGraph V)) (e : Sym2 V) :
    edgeWeight μ e = (edgeProb μ e)⁻¹ := by rfl

theorem edgeProb_nonneg {V : Type*} (μ : Measure (SimpleGraph V)) (e : Sym2 V) :
    0 ≤ edgeProb μ e := measureReal_nonneg

theorem edgeProb_le_one {V : Type*} (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (e : Sym2 V) : edgeProb μ e ≤ 1 := by
  rw [edgeProb_def]; exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le

theorem edgeWeight_nonneg {V : Type*} (μ : Measure (SimpleGraph V)) (e : Sym2 V) :
    0 ≤ edgeWeight μ e := inv_nonneg.mpr (edgeProb_nonneg μ e)

theorem edgeWeight_pos_of_edgeProb_pos {V : Type*} {μ : Measure (SimpleGraph V)} {e : Sym2 V}
    (hpos : 0 < edgeProb μ e) : 0 < edgeWeight μ e := inv_pos.mpr hpos

theorem one_le_edgeWeight {V : Type*} {μ : Measure (SimpleGraph V)} [IsProbabilityMeasure μ]
    {e : Sym2 V} (hpos : 0 < edgeProb μ e) : 1 ≤ edgeWeight μ e := by
  rw [edgeWeight_def, one_le_inv₀ hpos]; exact edgeProb_le_one μ e

theorem edgeProb_mul_edgeWeight {V : Type*} {μ : Measure (SimpleGraph V)} {e : Sym2 V}
    (hpos : 0 < edgeProb μ e) : edgeProb μ e * edgeWeight μ e = 1 := mul_inv_cancel₀ hpos.ne'

theorem edgeWeight_mul_edgeProb {V : Type*} {μ : Measure (SimpleGraph V)} {e : Sym2 V}
    (hpos : 0 < edgeProb μ e) : edgeWeight μ e * edgeProb μ e = 1 := inv_mul_cancel₀ hpos.ne'

/-! ### Connected component counts and Kruskal minimum-weight spanning forest -/

/-- A finite acyclic graph on `|V|` vertices satisfies `|E(H)| + c(H) = |V|`. -/
theorem card_edgeFinset_add_card_components {V : Type*} [Fintype V] {H : SimpleGraph V}
    [Fintype H.edgeSet] (hH : H.IsAcyclic) :
    H.edgeFinset.card + Nat.card H.ConnectedComponent = Fintype.card V := by
  have h := hH.ncard_edgeSet_add_card_connectedComponent
  rw [Nat.card_eq_fintype_card, Set.ncard_eq_toFinset_card' H.edgeSet] at h
  simpa [SimpleGraph.edgeFinset] using h

/-- Graphs with the same reachability relation have the same number of connected components. -/
theorem card_connectedComponent_congr {V : Type*} {H₁ H₂ : SimpleGraph V}
    (h : H₁.Reachable = H₂.Reachable) :
    Nat.card H₁.ConnectedComponent = Nat.card H₂.ConnectedComponent :=
  Nat.card_congr
    { toFun := Quot.lift H₂.connectedComponentMk fun _ _ hr ↦
        ConnectedComponent.sound (h ▸ hr)
      invFun := Quot.lift H₁.connectedComponentMk fun _ _ hr ↦
        ConnectedComponent.sound (h.symm ▸ hr)
      left_inv := fun c ↦ c.ind fun _ ↦ rfl
      right_inv := fun c ↦ c.ind fun _ ↦ rfl }

/-- Adding edges cannot increase the number of connected components. -/
theorem card_connectedComponent_anti {V : Type*} [Finite V] {H₁ H₂ : SimpleGraph V}
    (h : H₁ ≤ H₂) : Nat.card H₂.ConnectedComponent ≤ Nat.card H₁.ConnectedComponent := by
  refine Nat.card_le_card_of_surjective (ConnectedComponent.map (Hom.ofLE h)) fun C ↦ ?_
  obtain ⟨v, rfl⟩ := C.exists_rep; exact ⟨H₁.connectedComponentMk v, rfl⟩

private noncomputable def edgesFinset {V : Type*} [Finite V] (H : SimpleGraph V) :
    Finset (Sym2 V) := @Set.toFinset _ H.edgeSet (Fintype.ofFinite _)

private theorem mem_edgesFinset {V : Type*} [Finite V] {H : SimpleGraph V} {e : Sym2 V} :
    e ∈ edgesFinset H ↔ e ∈ H.edgeSet := @Set.mem_toFinset _ H.edgeSet (Fintype.ofFinite _) e

private theorem edgesFinset_inj {V : Type*} [Finite V] {H₁ H₂ : SimpleGraph V}
    (h : edgesFinset H₁ = edgesFinset H₂) : H₁ = H₂ :=
  SimpleGraph.edgeSet_inj.mp (Set.ext fun _ ↦ by rw [← mem_edgesFinset, ← mem_edgesFinset, h])

private theorem edgesFinset_eq_edgeFinset {V : Type*} [Finite V] (H : SimpleGraph V)
    [Fintype H.edgeSet] : edgesFinset H = H.edgeFinset := by ext; simp [mem_edgesFinset]

private theorem card_edgesFinset {V : Type*} [Finite V] (H : SimpleGraph V) :
    (edgesFinset H).card = H.edgeSet.ncard := by
  have := Fintype.ofFinite H.edgeSet
  rw [edgesFinset_eq_edgeFinset, Set.ncard_eq_toFinset_card' H.edgeSet]; rfl

private theorem edgesFinset_inf_fromEdgeSet {V : Type*} [Finite V] (H : SimpleGraph V)
    (p : Sym2 V → Prop) [DecidablePred p] :
    edgesFinset (H ⊓ SimpleGraph.fromEdgeSet {e | p e}) = (edgesFinset H).filter p := by
  ext e
  simp only [mem_edgesFinset, edgeSet_inf, Set.mem_inter_iff, edgeSet_fromEdgeSet,
    Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_filter]
  exact ⟨fun ⟨hH, hp, _⟩ ↦ ⟨hH, hp⟩, fun ⟨hH, hp⟩ ↦ ⟨hH, hp, H.not_isDiag_of_mem_edgeSet hH⟩⟩

private noncomputable def extendAcyclic {V : Type*} (F H' : SimpleGraph V) : SimpleGraph V := by
  classical
  exact if h : F ≤ H' ∧ F.IsAcyclic then
    Classical.choose (H'.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic h.1 h.2)
  else F

private theorem extendAcyclic_spec {V : Type*} {F H' : SimpleGraph V}
    (hFH' : F ≤ H') (hF : F.IsAcyclic) :
    F ≤ extendAcyclic F H' ∧ extendAcyclic F H' ≤ H' ∧ (extendAcyclic F H').IsAcyclic ∧
      (extendAcyclic F H').Reachable = H'.Reachable := by
  classical
  unfold extendAcyclic
  split_ifs with h
  · exact Classical.choose_spec (H'.exists_isAcyclic_reachable_eq_le_of_le_of_isAcyclic h.1 h.2)
  · exact absurd ⟨hFH', hF⟩ h

private noncomputable def kruskalAux {V : Type*} (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (F : SimpleGraph V) : List ℝ → SimpleGraph V
  | [] => F
  | t :: ts => kruskalAux H w (extendAcyclic F (H ⊓ SimpleGraph.fromEdgeSet {e | w e ≤ t})) ts

private theorem kruskalAux_spec {V : Type*} (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    ∀ {ts : List ℝ} {F : SimpleGraph V}, F ≤ H → F.IsAcyclic → ts.Pairwise (· ≤ ·) →
      (∀ t ∈ ts, F ≤ H ⊓ SimpleGraph.fromEdgeSet {e | w e ≤ t}) →
      let K := kruskalAux H w F ts
      F ≤ K ∧ K ≤ H ∧ K.IsAcyclic ∧
        ∀ t ∈ ts, (K ⊓ SimpleGraph.fromEdgeSet {e | w e ≤ t}).Reachable =
          (H ⊓ SimpleGraph.fromEdgeSet {e | w e ≤ t}).Reachable
  | [], _, hFH, hF, _, _ => ⟨le_rfl, hFH, hF, fun _ h ↦ nomatch h⟩
  | t₀ :: ts', F, _, hF, hsort, hF_le => by
    rw [List.pairwise_cons] at hsort
    let H₀ := H ⊓ SimpleGraph.fromEdgeSet {e | w e ≤ t₀}
    let F₁ := extendAcyclic F H₀
    have hsp := extendAcyclic_spec (hF_le t₀ List.mem_cons_self) hF
    have ih := kruskalAux_spec H w (hsp.2.1.trans inf_le_left) hsp.2.2.1 hsort.2 fun t ht ↦
      hsp.2.1.trans (inf_le_inf_left H (fromEdgeSet_mono fun _ he ↦ le_trans he (hsort.1 t ht)))
    refine ⟨hsp.1.trans ih.1, ih.2.1, ih.2.2.1, fun t ht ↦ ?_⟩
    rcases List.mem_cons.mp ht with rfl | ht'
    · exact le_antisymm (Reachable.mono' (inf_le_inf_right _ ih.2.1))
        (hsp.2.2.2 ▸ Reachable.mono' (le_inf ih.1 (hsp.2.1.trans inf_le_right)))
    · exact ih.2.2.2 t ht'

/-- Kruskal minimum-weight spanning forest of a finite graph `H` with respect to edge weights `w`,
constructed by extending an acyclic subgraph across sorted weight levels. -/
noncomputable def kruskalForest {V : Type*} [Finite V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) : SimpleGraph V := by
  classical
  exact kruskalAux H w ⊥ (((edgesFinset H).image w).sort (· ≤ ·))

private theorem kruskalForest_spec {V : Type*} [Finite V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    kruskalForest H w ≤ H ∧ (kruskalForest H w).IsAcyclic ∧
      ∀ t ∈ ((edgesFinset H).image w).sort (· ≤ ·),
        (kruskalForest H w ⊓ SimpleGraph.fromEdgeSet {e | w e ≤ t}).Reachable =
          (H ⊓ SimpleGraph.fromEdgeSet {e | w e ≤ t}).Reachable := by
  classical
  have h := kruskalAux_spec H w bot_le isAcyclic_bot
    (Finset.pairwise_sort ((edgesFinset H).image w) (· ≤ ·)) (fun _ _ ↦ bot_le)
  exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem kruskalForest_le {V : Type*} [Finite V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    kruskalForest H w ≤ H := (kruskalForest_spec H w).1

theorem kruskalForest_isAcyclic {V : Type*} [Finite V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    (kruskalForest H w).IsAcyclic := (kruskalForest_spec H w).2.1

/-- For every threshold `t`, the `< t`-weight subgraph of `kruskalForest H w` has the same
reachability relation as the `< t`-weight subgraph of `H`. -/
theorem kruskalForest_threshold_reachable {V : Type*} [Finite V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (t : ℝ) :
    (kruskalForest H w ⊓ SimpleGraph.fromEdgeSet {e | w e < t}).Reachable =
      (H ⊓ SimpleGraph.fromEdgeSet {e | w e < t}).Reachable := by
  classical
  let S := (edgesFinset H).filter (fun e ↦ w e < t)
  by_cases hS : S.Nonempty
  · let t₀ := (S.image w).max' (hS.image w)
    rcases Finset.mem_image.mp (Finset.max'_mem (S.image w) (hS.image w)) with ⟨e₀, he₀S, he₀w⟩
    have ht₀_mem : t₀ ∈ ((edgesFinset H).image w).sort (· ≤ ·) :=
      (Finset.mem_sort (r := (· ≤ ·))).mpr
        (Finset.mem_image.mpr ⟨e₀, (Finset.mem_filter.mp he₀S).1, he₀w⟩)
    have ht₀_lt : t₀ < t := by
      rw [show t₀ = w e₀ from he₀w.symm]; exact (Finset.mem_filter.mp he₀S).2
    have hinf_eq : ∀ G' ≤ H, G' ⊓ SimpleGraph.fromEdgeSet {e | w e < t} =
        G' ⊓ SimpleGraph.fromEdgeSet {e | w e ≤ t₀} := fun G' hG' ↦ by
      apply edgesFinset_inj; simp only [edgesFinset_inf_fromEdgeSet]; ext e
      simp only [Finset.mem_filter]
      refine ⟨fun ⟨he, hlt⟩ ↦ ⟨he, Finset.le_max' (S.image w) _ (Finset.mem_image.mpr ⟨e,
        Finset.mem_filter.mpr ⟨mem_edgesFinset.mpr (edgeSet_mono hG' (mem_edgesFinset.mp he)),
          hlt⟩, rfl⟩)⟩, fun ⟨he, hle⟩ ↦ ⟨he, lt_of_le_of_lt hle ht₀_lt⟩⟩
    rw [hinf_eq _ (kruskalForest_le H w), hinf_eq _ le_rfl]
    exact (kruskalForest_spec H w).2.2 t₀ ht₀_mem
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hH_bot : H ⊓ SimpleGraph.fromEdgeSet {e | w e < t} = ⊥ := edgesFinset_inj (by
      rw [edgesFinset_inf_fromEdgeSet]; change S = _; rw [hS]; ext e; simp [mem_edgesFinset])
    rw [le_bot_iff.mp ((inf_le_inf_right _ (kruskalForest_le H w)).trans hH_bot.le), hH_bot]

theorem kruskalForest_reachable {V : Type*} [Finite V] (H : SimpleGraph V) (w : Sym2 V → ℝ) :
    (kruskalForest H w).Reachable = H.Reachable := by
  classical
  by_cases hE : (edgesFinset H).Nonempty
  · let t : ℝ := ((edgesFinset H).image w).max' (hE.image w) + 1
    have hle_lt : ∀ G' ≤ H, G' ⊓ SimpleGraph.fromEdgeSet {e | w e < t} = G' := fun G' hG' ↦
      edgesFinset_inj (by
        rw [edgesFinset_inf_fromEdgeSet]; ext e
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro he
        have hle := Finset.le_max' ((edgesFinset H).image w) (w e) (Finset.mem_image_of_mem w
          (mem_edgesFinset.mpr (edgeSet_mono hG' (mem_edgesFinset.mp he))))
        linarith)
    simpa [hle_lt _ (kruskalForest_le H w), hle_lt _ le_rfl] using
      kruskalForest_threshold_reachable H w t
  · rw [Finset.not_nonempty_iff_eq_empty] at hE
    have hH_bot : H = ⊥ := edgesFinset_inj (by rw [hE]; ext e; simp [mem_edgesFinset])
    rw [le_bot_iff.mp ((kruskalForest_le H w).trans hH_bot.le), hH_bot]

theorem kruskalForest_same_reachable {V : Type*} [Finite V] (H : SimpleGraph V) (w : Sym2 V → ℝ)
    (u v : V) : (kruskalForest H w).Reachable u v ↔ H.Reachable u v := by
  rw [kruskalForest_reachable]

theorem kruskalForest_isTree_of_connected {V : Type*} [Finite V] {H : SimpleGraph V}
    (w : Sym2 V → ℝ) (hH : H.Connected) : (kruskalForest H w).IsTree := by
  have : Nonempty V := hH.nonempty
  exact ⟨⟨fun u v ↦ (kruskalForest_same_reachable H w u v).mpr (hH.preconnected u v)⟩,
    kruskalForest_isAcyclic H w⟩

/-- Number of edges of `kruskalForest H w` with weight `≥ t` equals `c(H_{< t}) - c(H)`. -/
theorem kruskalForest_threshold_edges {V : Type*} [Finite V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (t : ℝ) :
    {e ∈ (kruskalForest H w).edgeSet | t ≤ w e}.ncard + Nat.card H.ConnectedComponent =
      Nat.card (H ⊓ SimpleGraph.fromEdgeSet {e | w e < t}).ConnectedComponent := by
  classical
  let K := kruskalForest H w
  let Klt := K ⊓ SimpleGraph.fromEdgeSet {e | w e < t}
  let Hlt := H ⊓ SimpleGraph.fromEdgeSet {e | w e < t}
  have hK_eq : K.edgeSet.ncard + Nat.card K.ConnectedComponent = Nat.card V :=
    (kruskalForest_isAcyclic H w).ncard_edgeSet_add_card_connectedComponent
  have hKlt_eq : Klt.edgeSet.ncard + Nat.card Klt.ConnectedComponent = Nat.card V :=
    ((kruskalForest_isAcyclic H w).anti (inf_le_left : Klt ≤ K))
      |>.ncard_edgeSet_add_card_connectedComponent
  have hc_K : Nat.card K.ConnectedComponent = Nat.card H.ConnectedComponent :=
    card_connectedComponent_congr (kruskalForest_reachable H w)
  have hc_Klt : Nat.card Klt.ConnectedComponent = Nat.card Hlt.ConnectedComponent :=
    card_connectedComponent_congr (kruskalForest_threshold_reachable H w t)
  have hKlt_card : Klt.edgeSet.ncard = ((edgesFinset K).filter (fun e ↦ w e < t)).card := by
    rw [← card_edgesFinset Klt, edgesFinset_inf_fromEdgeSet]
  have := Fintype.ofFinite {e | e ∈ K.edgeSet ∧ t ≤ w e}
  have hge_card : {e ∈ K.edgeSet | t ≤ w e}.ncard =
      ((edgesFinset K).filter (fun e ↦ ¬ w e < t)).card := by
    rw [Set.ncard_eq_toFinset_card' {e ∈ K.edgeSet | t ≤ w e}]
    congr 1; ext e; simp [mem_edgesFinset, not_lt]
  have hpart := Finset.card_filter_add_card_filter_not (s := edgesFinset K) (p := fun e ↦ w e < t)
  change {e ∈ K.edgeSet | t ≤ w e}.ncard + Nat.card H.ConnectedComponent =
    Nat.card Hlt.ConnectedComponent
  rw [← card_edgesFinset K, hc_K] at hK_eq
  rw [hKlt_card, hc_Klt] at hKlt_eq
  rw [hge_card]; omega

/-! ### MST weight bound (`eq:assumpt`) -/

private theorem measureReal_eq_sum_singleton {V : Type*}
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (A : Set (SimpleGraph V))
    [Fintype (SimpleGraph V)] [DecidablePred (· ∈ A)] :
    μ.real A = ∑ F : SimpleGraph V, if F ∈ A then μ.real {F} else 0 := by
  classical
  have hA : A = ⋃ F ∈ A.toFinset, ({F} : Set (SimpleGraph V)) := by ext F; simp
  have hsum : μ.real A = ∑ F ∈ A.toFinset, μ.real {F} := by
    conv_lhs => rw [hA]
    exact measureReal_biUnion_finset (fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne)
      (fun _ _ ↦ trivial)
  rw [hsum, ← Finset.sum_filter]; congr 1; ext F; simp

private theorem expected_edges_outside_ge_components_sub_one {V : Type*} [Finite V]
    [DecidableEq V] {G_supp H : SimpleGraph V} (μ : Measure (SimpleGraph V))
    [IsProbabilityMeasure μ]
    (hsupp : ∀ F : SimpleGraph V, 0 < μ.real {F} → F ≤ G_supp ∧ F.IsTree) :
    ((Nat.card H.ConnectedComponent - 1 : ℕ) : ℝ) ≤
      ∑ e ∈ edgesFinset G_supp \ edgesFinset H, edgeProb μ e := by
  classical
  have : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective
  have : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  have hsum_one : ∑ F : SimpleGraph V, μ.real {F} = 1 := by
    have h := measureReal_eq_sum_singleton μ Set.univ
    simp only [probReal_univ, Set.mem_univ, ↓reduceIte] at h; exact h.symm
  have hrhs : ∑ e ∈ edgesFinset G_supp \ edgesFinset H, edgeProb μ e =
      ∑ F : SimpleGraph V, μ.real {F} * (((edgesFinset G_supp \ edgesFinset H).filter
        (fun e ↦ e ∈ F.edgeSet)).card : ℝ) := by
    calc _ = ∑ e ∈ edgesFinset G_supp \ edgesFinset H,
              ∑ F : SimpleGraph V, if e ∈ F.edgeSet then μ.real {F} else 0 :=
            Finset.sum_congr rfl fun e _ ↦ measureReal_eq_sum_singleton μ {F | e ∈ F.edgeSet}
      _ = ∑ F : SimpleGraph V, ∑ e ∈ edgesFinset G_supp \ edgesFinset H,
            if e ∈ F.edgeSet then μ.real {F} else 0 := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ ↦ by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hrhs]
  calc ((Nat.card H.ConnectedComponent - 1 : ℕ) : ℝ)
      = ∑ F : SimpleGraph V, μ.real {F} * ((Nat.card H.ConnectedComponent - 1 : ℕ) : ℝ) := by
        rw [← Finset.sum_mul, hsum_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun F _ ↦ by
        rcases eq_or_lt_of_le (measureReal_nonneg (μ := μ) (s := {F})) with h0 | hpos
        · rw [← h0, zero_mul, zero_mul]
        · obtain ⟨hFG, hFT⟩ := hsupp F hpos
          refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) hpos.le
          have h1 := (hFT.isAcyclic.anti (inf_le_left : F ⊓ H ≤ F))
            |>.ncard_edgeSet_add_card_connectedComponent
          have h2 := hFT.ncard_edgeSet_add_one
          have h3 := card_connectedComponent_anti (inf_le_right : F ⊓ H ≤ H)
          have h4 : (edgesFinset (F ⊓ H)).card = (edgesFinset F ∩ edgesFinset H).card := by
            congr 1; ext; simp [mem_edgesFinset]
          have h5 : (edgesFinset G_supp \ edgesFinset H).filter (fun e ↦ e ∈ F.edgeSet) =
              edgesFinset F \ edgesFinset H := by
            ext e; simp only [Finset.mem_filter, Finset.mem_sdiff, mem_edgesFinset]
            exact ⟨fun ⟨⟨_, hne⟩, hF⟩ ↦ ⟨hF, hne⟩,
              fun ⟨hF, hne⟩ ↦ ⟨⟨edgeSet_mono hFG hF, hne⟩, hF⟩⟩
          have h6 := Finset.card_inter_add_card_sdiff (edgesFinset F) (edgesFinset H)
          rw [← card_edgesFinset] at h1 h2; rw [h4] at h1; rw [h5]; omega

private def abelSum (a : ℝ) (f : ℝ → ℝ) : List ℝ → ℝ
  | [] => 0
  | x :: xs => (x - a) * f x + abelSum x f xs

private theorem abelSum_sum {ι : Type*} (S : Finset ι) (F : ℝ → ι → ℝ) :
    ∀ (ws : List ℝ) (a : ℝ),
      abelSum a (fun t ↦ ∑ e ∈ S, F t e) ws = ∑ e ∈ S, abelSum a (fun t ↦ F t e) ws
  | [], _ => by simp [abelSum]
  | x :: xs, a => by
    simp [abelSum, Finset.mul_sum, Finset.sum_add_distrib, abelSum_sum S F xs x]

private theorem abelSum_mono {f g : ℝ → ℝ} :
    ∀ {ws : List ℝ} {a : ℝ}, ws.Pairwise (· ≤ ·) → (∀ x ∈ ws, a ≤ x) →
      (∀ t ∈ ws, f t ≤ g t) → abelSum a f ws ≤ abelSum a g ws
  | [], _, _, _, _ => le_rfl
  | x :: xs, a, hsort, ha, hfg => by
    rw [List.pairwise_cons] at hsort
    exact add_le_add (mul_le_mul_of_nonneg_left (hfg x List.mem_cons_self)
      (sub_nonneg.mpr (ha x List.mem_cons_self)))
      (abelSum_mono hsort.2 hsort.1 fun t ht ↦ hfg t (List.mem_cons_of_mem x ht))

private theorem abelSum_ite_zero {v c : ℝ} :
    ∀ {ws : List ℝ} {a : ℝ}, ws.Pairwise (· < ·) → (∀ x ∈ ws, a < x) → v ≤ a →
      abelSum a (fun t ↦ if t ≤ v then c else 0) ws = 0
  | [], _, _, _, _ => rfl
  | x :: xs, a, hsort, ha, hva => by
    rw [List.pairwise_cons] at hsort
    have hx := ha x List.mem_cons_self
    have hnot : ¬ x ≤ v := not_le_of_gt (lt_of_le_of_lt hva hx)
    simp only [abelSum, hnot, ↓reduceIte, mul_zero, zero_add]
    exact abelSum_ite_zero hsort.2 hsort.1 (hva.trans hx.le)

private theorem abelSum_ite_mem {v c : ℝ} :
    ∀ {ws : List ℝ} {a : ℝ}, ws.Pairwise (· < ·) → (∀ x ∈ ws, a < x) → v ∈ ws →
      abelSum a (fun t ↦ if t ≤ v then c else 0) ws = (v - a) * c
  | [], _, _, _, hv => nomatch hv
  | x :: xs, a, hsort, ha, hv => by
    rw [List.pairwise_cons] at hsort
    rcases List.mem_cons.mp hv with rfl | hxs
    · simp only [abelSum, le_refl, ↓reduceIte]
      rw [abelSum_ite_zero hsort.2 hsort.1 le_rfl, add_zero]
    · have hxv : x ≤ v := (hsort.1 v hxs).le
      simp only [abelSum, hxv, ↓reduceIte]
      rw [abelSum_ite_mem hsort.2 hsort.1 hxs]; ring

/-- **MST weight bound (`eq:assumpt`)**: for any probability measure `μ` supported on spanning
trees of a finite graph `G`, there exists a spanning tree `T_min ≤ G` whose edges all have
strictly positive probability under `μ` and whose total inverse-probability weight is at most
`|E(G)|`. -/
theorem exists_spanningTree_weight_le {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ F ∂μ, F ≤ G ∧ F.IsTree) :
    ∃ T_min : SimpleGraph V, T_min ≤ G ∧ T_min.IsTree ∧
      (∀ e ∈ T_min.edgeSet, 0 < edgeProb μ e) ∧
      ∀ [Fintype T_min.edgeSet],
        ∑ e ∈ T_min.edgeFinset, edgeWeight μ e ≤ (G.edgeFinset.card : ℝ) := by
  classical
  have : Finite (SimpleGraph V) :=
    Finite.of_injective SimpleGraph.edgeSet SimpleGraph.edgeSet_injective
  have : Fintype (SimpleGraph V) := Fintype.ofFinite (SimpleGraph V)
  let G_supp : SimpleGraph V := G ⊓ SimpleGraph.fromEdgeSet {e | 0 < edgeProb μ e}
  have hGsupp_pos : ∀ e ∈ edgesFinset G_supp, 0 < edgeProb μ e := fun e he ↦ by
    rw [edgesFinset_inf_fromEdgeSet] at he; exact (Finset.mem_filter.mp he).2
  have hsupp : ∀ F : SimpleGraph V, 0 < μ.real {F} → F ≤ G_supp ∧ F.IsTree := fun F hpos ↦ by
    have hFG : F ≤ G ∧ F.IsTree := by
      by_contra hnot
      have h0 : μ {F} = 0 :=
        measure_mono_null (fun F' hF' ↦ by rwa [Set.mem_singleton_iff.mp hF']) (ae_iff.mp hμ)
      simp [Measure.real, h0] at hpos
    refine ⟨le_inf hFG.1 ?_, hFG.2⟩
    rw [SimpleGraph.le_fromEdgeSet_iff]
    intro e heF
    change 0 < edgeProb μ e; rw [edgeProb_def]
    exact lt_of_lt_of_le hpos (measureReal_mono fun F' hF' ↦ by
      rwa [Set.mem_singleton_iff.mp hF'])
  have hGsupp_conn : G_supp.Connected := by
    have hsum_one : ∑ F : SimpleGraph V, μ.real {F} = 1 := by
      have h := measureReal_eq_sum_singleton μ Set.univ
      simp only [probReal_univ, Set.mem_univ, ↓reduceIte] at h; exact h.symm
    have hex : ∃ F : SimpleGraph V, 0 < μ.real {F} := by
      by_contra hall; push Not at hall
      linarith [Finset.sum_nonpos fun F (_ : F ∈ Finset.univ) ↦ hall F]
    rcases hex with ⟨F₀, hF₀_pos⟩
    obtain ⟨hF₀_le, hF₀_tree⟩ := hsupp F₀ hF₀_pos
    have : Nonempty V := hF₀_tree.connected.nonempty
    exact ⟨fun u v ↦ (hF₀_tree.connected.preconnected u v).mono hF₀_le⟩
  let w := edgeWeight μ; let T := kruskalForest G_supp w
  have hT_le : T ≤ G_supp := kruskalForest_le G_supp w
  refine ⟨T, hT_le.trans inf_le_left, kruskalForest_isTree_of_connected w hGsupp_conn,
    fun e he ↦ hGsupp_pos e (mem_edgesFinset.mpr (edgeSet_mono hT_le he)), ?_⟩
  intro _
  rw [← edgesFinset_eq_edgeFinset T, ← edgesFinset_eq_edgeFinset G]
  let ws : List ℝ := ((edgesFinset G_supp).image w).sort (· ≤ ·)
  have hws_lt : ws.Pairwise (· < ·) := (List.pairwise_and_iff.mpr
    ⟨Finset.pairwise_sort _ _, Finset.sort_nodup _ _⟩).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hws_pos : ∀ x ∈ ws, 0 < x := fun x hx ↦ by
    rcases Finset.mem_image.mp ((Finset.mem_sort (r := (· ≤ ·))).mp hx) with ⟨e, he, rfl⟩
    exact edgeWeight_pos_of_edgeProb_pos (hGsupp_pos e he)
  have hmem_ws : ∀ e ∈ edgesFinset G_supp, w e ∈ ws := fun e he ↦
    (Finset.mem_sort (r := (· ≤ ·))).mpr (Finset.mem_image_of_mem w he)
  have hcomp_one : Nat.card G_supp.ConnectedComponent = 1 :=
    SimpleGraph.card_connectedComponent_eq_one_iff.mpr hGsupp_conn
  calc ∑ e ∈ edgesFinset T, w e
      = ∑ e ∈ edgesFinset T, abelSum 0 (fun t ↦ if t ≤ w e then 1 else 0) ws :=
        Finset.sum_congr rfl fun e he ↦ by
          rw [abelSum_ite_mem hws_lt hws_pos (hmem_ws e
            (mem_edgesFinset.mpr (edgeSet_mono hT_le (mem_edgesFinset.mp he)))),
            sub_zero, mul_one]
    _ = abelSum 0 (fun t ↦ (((edgesFinset T).filter (fun e ↦ t ≤ w e)).card : ℝ)) ws := by
        rw [← abelSum_sum]; congr 1; ext t; rw [← Finset.sum_filter]; simp
    _ ≤ abelSum 0
          (fun t ↦ ∑ e ∈ (edgesFinset G_supp).filter (fun e ↦ t ≤ w e), edgeProb μ e) ws := by
        refine abelSum_mono (hws_lt.imp le_of_lt) (fun x hx ↦ (hws_pos x hx).le) fun t _ ↦ ?_
        let Hlt := G_supp ⊓ SimpleGraph.fromEdgeSet {e | w e < t}
        have hth := kruskalForest_threshold_edges G_supp w t
        have := Fintype.ofFinite {e | e ∈ T.edgeSet ∧ t ≤ w e}
        have hnc : {e ∈ T.edgeSet | t ≤ w e}.ncard =
            ((edgesFinset T).filter (fun e ↦ t ≤ w e)).card := by
          rw [Set.ncard_eq_toFinset_card' {e ∈ T.edgeSet | t ≤ w e}]
          congr 1; ext; simp [mem_edgesFinset]
        have hcard_eq : ((edgesFinset T).filter (fun e ↦ t ≤ w e)).card =
            Nat.card Hlt.ConnectedComponent - 1 := by
          change {e ∈ T.edgeSet | t ≤ w e}.ncard + Nat.card G_supp.ConnectedComponent =
            Nat.card Hlt.ConnectedComponent at hth
          omega
        have hsdiff : edgesFinset G_supp \ edgesFinset Hlt =
            (edgesFinset G_supp).filter (fun e ↦ t ≤ w e) := by
          rw [show edgesFinset Hlt = (edgesFinset G_supp).filter (fun e ↦ w e < t) from
            edgesFinset_inf_fromEdgeSet G_supp _]
          ext e; simp only [Finset.mem_sdiff, Finset.mem_filter]
          exact ⟨fun ⟨he, hnot⟩ ↦ ⟨he, not_lt.mp fun hlt ↦ hnot ⟨he, hlt⟩⟩,
            fun ⟨he, hge⟩ ↦ ⟨he, fun ⟨_, hlt⟩ ↦ not_lt_of_ge hge hlt⟩⟩
        rw [hcard_eq, ← hsdiff]
        exact expected_edges_outside_ge_components_sub_one μ hsupp
    _ = ∑ e ∈ edgesFinset G_supp,
          abelSum 0 (fun t ↦ if t ≤ w e then edgeProb μ e else 0) ws := by
        rw [← abelSum_sum]; congr 1; ext t; rw [Finset.sum_filter]
    _ = ∑ _e ∈ edgesFinset G_supp, (1 : ℝ) := Finset.sum_congr rfl fun e he ↦ by
        rw [abelSum_ite_mem hws_lt hws_pos (hmem_ws e he), sub_zero,
          edgeWeight_mul_edgeProb (hGsupp_pos e he)]
    _ = ((edgesFinset G_supp).card : ℝ) := by simp
    _ ≤ ((edgesFinset G).card : ℝ) := by
        exact_mod_cast Finset.card_le_card fun e he ↦
          mem_edgesFinset.mpr (edgeSet_mono inf_le_left (mem_edgesFinset.mp he))

/-- Version of `exists_spanningTree_weight_le` matching Eq. `(eq:assumpt)` with factor `4`. -/
theorem exists_spanningTree_weight_le_four_mul {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ]
    (hμ : ∀ᵐ F ∂μ, F ≤ G ∧ F.IsTree) :
    ∃ T_min : SimpleGraph V, T_min ≤ G ∧ T_min.IsTree ∧
      (∀ e ∈ T_min.edgeSet, 0 < edgeProb μ e) ∧
      ∀ [Fintype T_min.edgeSet],
        ∑ e ∈ T_min.edgeFinset, edgeWeight μ e ≤ 4 * (G.edgeFinset.card : ℝ) := by
  rcases exists_spanningTree_weight_le μ hμ with ⟨T_min, hle, htree, hpos, hsum⟩
  refine ⟨T_min, hle, htree, hpos, ?_⟩
  intro _; exact hsum.trans (by linarith [Nat.cast_nonneg (α := ℝ) G.edgeFinset.card])

/-- Variant of `exists_spanningTree_weight_le` phrased via a support set `T` with `μ Tᶜ = 0`. -/
theorem exists_spanningTree_weight_le_of_support {V : Type*} [Finite V] {G : SimpleGraph V}
    [Fintype G.edgeSet] {T : Set (SimpleGraph V)} (hT : ∀ F ∈ T, F ≤ G ∧ F.IsTree)
    (μ : Measure (SimpleGraph V)) [IsProbabilityMeasure μ] (hμ : μ Tᶜ = 0) :
    ∃ T_min : SimpleGraph V, T_min ≤ G ∧ T_min.IsTree ∧
      (∀ e ∈ T_min.edgeSet, 0 < edgeProb μ e) ∧
      ∀ [Fintype T_min.edgeSet],
        ∑ e ∈ T_min.edgeFinset, edgeWeight μ e ≤ (G.edgeFinset.card : ℝ) :=
  exists_spanningTree_weight_le μ (ae_iff.mpr (measure_mono_null
    (show {F | ¬ (F ≤ G ∧ F.IsTree)} ⊆ Tᶜ from fun F hF hFT ↦ hF (hT F hFT)) hμ))

/-! ### Weighted path distances, forest diameter, and fast-component partition -/

/-- Sum of edge weights along a walk `p`. -/
def walkWeight {V : Type*} {F : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (p : F.Walk u v) : ℝ := (p.edges.map w).sum

theorem walkWeight_def {V : Type*} {F : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (p : F.Walk u v) : walkWeight w p = (p.edges.map w).sum := by rfl

@[simp]
theorem walkWeight_nil {V : Type*} {F : SimpleGraph V} (w : Sym2 V → ℝ) (u : V) :
    walkWeight w (Walk.nil : F.Walk u u) = 0 := by rfl

@[simp]
theorem walkWeight_cons {V : Type*} {F : SimpleGraph V} (w : Sym2 V → ℝ) {u v x : V}
    (h : F.Adj u v) (p : F.Walk v x) :
    walkWeight w (Walk.cons h p) = w s(u, v) + walkWeight w p := by rfl

@[simp]
theorem walkWeight_append {V : Type*} {F : SimpleGraph V} (w : Sym2 V → ℝ) {u v x : V}
    (p : F.Walk u v) (q : F.Walk v x) :
    walkWeight w (p.append q) = walkWeight w p + walkWeight w q := by
  simp [walkWeight_def, Walk.edges_append]

@[simp]
theorem walkWeight_reverse {V : Type*} {F : SimpleGraph V} (w : Sym2 V → ℝ) {u v : V}
    (p : F.Walk u v) : walkWeight w p.reverse = walkWeight w p := by
  simp [walkWeight_def, Walk.edges_reverse]

theorem walkWeight_nonneg {V : Type*} {F : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ F.edgeSet, 0 ≤ w e) {u v : V} (p : F.Walk u v) : 0 ≤ walkWeight w p := by
  rw [walkWeight_def]
  exact List.sum_nonneg fun r hr ↦ by
    rcases List.mem_map.mp hr with ⟨e, he, rfl⟩; exact hw e (p.edges_subset_edgeSet he)

@[simp]
theorem walkWeight_mapLe {V : Type*} {F₁ F₂ : SimpleGraph V} (h : F₁ ≤ F₂) (w : Sym2 V → ℝ)
    {u v : V} (p : F₁.Walk u v) : walkWeight w (p.mapLe h) = walkWeight w p := by
  simp [walkWeight_def, Walk.edges_map]

/-- Weighted path distance between `u` and `v` in a forest `F` (zero if not reachable). -/
noncomputable def treePathWeight {V : Type*} (F : SimpleGraph V) (w : Sym2 V → ℝ)
    (u v : V) : ℝ := by
  classical
  exact if h : F.Reachable u v then walkWeight w (Classical.choose h.exists_isPath) else 0

theorem treePathWeight_of_not_reachable {V : Type*} {F : SimpleGraph V} (w : Sym2 V → ℝ)
    {u v : V} (h : ¬ F.Reachable u v) : treePathWeight F w u v = 0 := by
  classical
  unfold treePathWeight; split_ifs; rfl

theorem treePathWeight_eq_walkWeight {V : Type*} {F : SimpleGraph V} (hF : F.IsAcyclic)
    (w : Sym2 V → ℝ) {u v : V} {p : F.Walk u v} (hp : p.IsPath) :
    treePathWeight F w u v = walkWeight w p := by
  classical
  have hr : F.Reachable u v := p.reachable
  unfold treePathWeight; split_ifs
  have hval : Classical.choose hr.exists_isPath = p := congrArg Subtype.val
    ((hF.subsingleton_path u v).elim
      ⟨Classical.choose hr.exists_isPath, Classical.choose_spec hr.exists_isPath⟩ ⟨p, hp⟩)
  rw [hval]

@[simp]
theorem treePathWeight_self {V : Type*} {F : SimpleGraph V} (hF : F.IsAcyclic)
    (w : Sym2 V → ℝ) (u : V) : treePathWeight F w u u = 0 :=
  treePathWeight_eq_walkWeight hF w Walk.IsPath.nil

theorem treePathWeight_symm {V : Type*} {F : SimpleGraph V} (hF : F.IsAcyclic)
    (w : Sym2 V → ℝ) (u v : V) : treePathWeight F w u v = treePathWeight F w v u := by
  by_cases hr : F.Reachable u v
  · rcases hr.exists_isPath with ⟨p, hp⟩
    rw [treePathWeight_eq_walkWeight hF w hp, treePathWeight_eq_walkWeight hF w hp.reverse,
      walkWeight_reverse]
  · rw [treePathWeight_of_not_reachable w hr, treePathWeight_of_not_reachable w fun h ↦ hr h.symm]

theorem treePathWeight_nonneg {V : Type*} {F : SimpleGraph V} {w : Sym2 V → ℝ}
    (hw : ∀ e ∈ F.edgeSet, 0 ≤ w e) (u v : V) : 0 ≤ treePathWeight F w u v := by
  unfold treePathWeight; split_ifs; exacts [walkWeight_nonneg hw _, le_rfl]

theorem treePathWeight_congr_le {V : Type*} {F₁ F₂ : SimpleGraph V} (hF₂ : F₂.IsAcyclic)
    (h : F₁ ≤ F₂) (w : Sym2 V → ℝ) {u v : V} (hr : F₁.Reachable u v) :
    treePathWeight F₁ w u v = treePathWeight F₂ w u v := by
  rcases hr.exists_isPath with ⟨p, hp⟩
  rw [treePathWeight_eq_walkWeight (hF₂.anti h) w hp,
    treePathWeight_eq_walkWeight hF₂ w (hp.mapLe h), walkWeight_mapLe]

/-- Maximum weighted path distance across all reachable pairs of vertices in a finite forest. -/
noncomputable def treeDiam {V : Type*} [Finite V] (F : SimpleGraph V) (w : Sym2 V → ℝ) : ℝ := by
  classical
  have : Fintype V := Fintype.ofFinite V
  exact (insert (0 : ℝ) ((Finset.univ : Finset (V × V)).image
    (fun p ↦ treePathWeight F w p.1 p.2))).max' (Finset.insert_nonempty _ _)

theorem treeDiam_nonneg {V : Type*} [Finite V] (F : SimpleGraph V) (w : Sym2 V → ℝ) :
    0 ≤ treeDiam F w := by
  classical
  unfold treeDiam; exact Finset.le_max' _ 0 (Finset.mem_insert_self 0 _)

theorem treePathWeight_le_treeDiam {V : Type*} [Finite V] (F : SimpleGraph V) (w : Sym2 V → ℝ)
    (u v : V) : treePathWeight F w u v ≤ treeDiam F w := by
  classical
  unfold treeDiam; apply Finset.le_max'
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨(u, v), rfl⟩

theorem treeDiam_le_iff {V : Type*} [Finite V] {F : SimpleGraph V} {w : Sym2 V → ℝ}
    {B : ℝ} (hB : 0 ≤ B) :
    treeDiam F w ≤ B ↔ ∀ u v : V, F.Reachable u v → treePathWeight F w u v ≤ B := by
  classical
  refine ⟨fun h u v _ ↦ (treePathWeight_le_treeDiam F w u v).trans h, fun h ↦ ?_⟩
  unfold treeDiam; refine Finset.max'_le _ _ _ fun r hr ↦ ?_
  rcases Finset.mem_insert.mp hr with rfl | hr'
  · exact hB
  · rcases Finset.mem_image.mp hr' with ⟨⟨u, v⟩, _, rfl⟩
    by_cases hreach : F.Reachable u v
    · exact h u v hreach
    · rw [treePathWeight_of_not_reachable w hreach]; exact hB

/-- **Backbone component bound (`eq:edgesinL`)**: removing all edges of a weighted tree `T`
with weight exceeding `4 * M / α` deletes at most `α` edges and leaves at most `α + 1` connected
components. -/
theorem backbone_removed_card_le {V : Type*} [Finite V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e)
    {M α : ℝ} (hM : 0 < M) (hα : 0 < α) (hW : ∑ e ∈ T.edgeFinset, w e ≤ 4 * M) :
    let L : Set (Sym2 V) := {e ∈ T.edgeSet | w e ≤ 4 * M / α}
    let F := SimpleGraph.fromEdgeSet L
    ((T.edgeSet \ L).ncard : ℝ) ≤ α ∧ (Nat.card F.ConnectedComponent : ℝ) ≤ α + 1 := by
  classical
  intro L F
  let Lf := T.edgeFinset.filter (fun e ↦ w e ≤ 4 * M / α)
  have hF_le : F ≤ T := by rw [SimpleGraph.fromEdgeSet_le]; exact fun _ he ↦ he.1.1
  have hF_edges : edgesFinset F = Lf := by
    ext e
    simp only [F, L, Lf, mem_edgesFinset, edgeSet_fromEdgeSet, Set.mem_sdiff, Set.mem_ofPred_eq,
      Finset.mem_filter, mem_edgeFinset]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, T.not_isDiag_of_mem_edgeSet h.1⟩⟩
  have hsdiff : (T.edgeSet \ L).ncard = (T.edgeFinset \ Lf).card := by
    have := Fintype.ofFinite ↑(T.edgeSet \ L)
    rw [Set.ncard_eq_toFinset_card' (T.edgeSet \ L)]; congr 1; ext e
    simp only [Set.mem_toFinset, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.mem_sdiff,
      mem_edgeFinset, Finset.mem_filter, L, Lf]
  have hheavy : ((T.edgeFinset \ Lf).card : ℝ) * (4 * M / α) ≤ 4 * M := by
    calc ((T.edgeFinset \ Lf).card : ℝ) * (4 * M / α)
        = ∑ _e ∈ T.edgeFinset \ Lf, (4 * M / α) := by simp
      _ ≤ ∑ e ∈ T.edgeFinset \ Lf, w e := Finset.sum_le_sum fun e he ↦ by
          rw [Finset.mem_sdiff, Finset.mem_filter] at he
          exact (lt_of_not_ge fun hle ↦ he.2 ⟨he.1, hle⟩).le
      _ ≤ ∑ e ∈ T.edgeFinset, w e := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
          fun e he _ ↦ hw e (mem_edgeFinset.mp he)
      _ ≤ 4 * M := hW
  have hremoved : ((T.edgeFinset \ Lf).card : ℝ) ≤ α := by
    have hmul := (mul_le_mul_iff_left₀ hα).mpr hheavy
    have hcalc : ((T.edgeFinset \ Lf).card : ℝ) * (4 * M / α) * α =
        ((T.edgeFinset \ Lf).card : ℝ) * (4 * M) := by field_simp
    exact le_of_mul_le_mul_right (by linarith) (by linarith : (0 : ℝ) < 4 * M)
  have hcomp_eq : Nat.card F.ConnectedComponent = (T.edgeFinset \ Lf).card + 1 := by
    have h1 := (hT.isAcyclic.anti hF_le).ncard_edgeSet_add_card_connectedComponent
    have h2 := hT.ncard_edgeSet_add_one
    have h3 := Finset.card_sdiff_add_card_eq_card (show Lf ⊆ T.edgeFinset from
      Finset.filter_subset _ _)
    rw [← card_edgesFinset, hF_edges] at h1
    rw [← card_edgesFinset, edgesFinset_eq_edgeFinset] at h2; omega
  rw [hsdiff, hcomp_eq]; exact ⟨hremoved, by push_cast; linarith⟩

/-! #### Fast-component iterative splitting helpers -/

private noncomputable def compEdgeFinset {V : Type*} [Finite V] (H : SimpleGraph V)
    (C : H.ConnectedComponent) : Finset (Sym2 V) := by
  classical
  exact (edgesFinset H).filter (fun e ↦ ∀ v ∈ e, v ∈ C.supp)

private noncomputable def compWeight {V : Type*} [Finite V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (C : H.ConnectedComponent) : ℝ :=
  ∑ e ∈ compEdgeFinset H C, w e

private noncomputable def heavyCount {V : Type*} [Finite V] (H : SimpleGraph V)
    (w : Sym2 V → ℝ) (θ : ℝ) : ℕ :=
  {C : H.ConnectedComponent | θ ≤ compWeight H w C}.ncard

private theorem heavyCount_mul_le {V : Type*} [Finite V] (H : SimpleGraph V)
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) (θ : ℝ) :
    (heavyCount H w θ : ℝ) * θ ≤ ∑ e ∈ edgesFinset H, w e := by
  classical
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset H.ConnectedComponent)
      (compEdgeFinset H) := fun C₁ _ C₂ _ hne ↦ by
    change Disjoint (compEdgeFinset H C₁) (compEdgeFinset H C₂)
    rw [Finset.disjoint_left]; rintro ⟨u, v⟩ h₁ h₂
    exact hne (ConnectedComponent.eq_of_common_vertex
      ((Finset.mem_filter.mp h₁).2 u (Sym2.mem_mk_left u v))
      ((Finset.mem_filter.mp h₂).2 u (Sym2.mem_mk_left u v)))
  have hunion : Finset.univ.biUnion (compEdgeFinset H) = edgesFinset H := by
    ext ⟨u, v⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, compEdgeFinset, Finset.mem_filter]
    refine ⟨fun ⟨_, he, _⟩ ↦ he, fun he ↦ ⟨H.connectedComponentMk u, he, fun z hz ↦ ?_⟩⟩
    rcases Sym2.mem_iff.mp hz with rfl | rfl
    · exact ConnectedComponent.connectedComponentMk_mem
    · exact (ConnectedComponent.mem_supp_congr_adj _ (mem_edgesFinset.mp he)).mp
        ConnectedComponent.connectedComponentMk_mem
  have hsum_all : ∑ C : H.ConnectedComponent, compWeight H w C = ∑ e ∈ edgesFinset H, w e := by
    rw [← hunion, Finset.sum_biUnion hdisj]; rfl
  let S := Finset.univ.filter (fun C : H.ConnectedComponent ↦ θ ≤ compWeight H w C)
  have hcard : heavyCount H w θ = S.card := by
    rw [heavyCount, Set.ncard_eq_toFinset_card']; congr 1; ext; simp [S]
  rw [hcard, ← hsum_all]
  calc (S.card : ℝ) * θ = ∑ _C ∈ S, θ := by simp
    _ ≤ ∑ C ∈ S, compWeight H w C := Finset.sum_le_sum fun _ hC ↦ (Finset.mem_filter.mp hC).2
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Finset.sum_nonneg fun e he ↦ hw e (mem_edgesFinset.mp (Finset.mem_filter.mp he).1)

private theorem walk_split_balanced {V : Type*} {H : SimpleGraph V} {w : Sym2 V → ℝ}
    {D : ℝ} (hD : 0 < D) (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e ∧ w e ≤ D / 6) :
    ∀ {u v : V} (p : H.Walk u v) (acc : ℝ), acc < D / 2 → D < acc + walkWeight w p →
      ∃ (x y : V) (_ : H.Adj x y) (p₁ : H.Walk u x) (p₂ : H.Walk y v),
        p.edges = p₁.edges ++ s(x, y) :: p₂.edges ∧
        D / 3 ≤ acc + walkWeight w p₁ ∧ D / 3 ≤ walkWeight w p₂
  | _, _, .nil, _, hacc, hgt => by simp only [walkWeight_nil, add_zero] at hgt; linarith
  | a, _, @Walk.cons _ _ _ b _ hab q, acc, hacc, hgt => by
    have hab_w := hw s(a, b) hab
    rw [walkWeight_cons] at hgt
    by_cases hcross : D / 2 ≤ acc + w s(a, b)
    · exact ⟨a, b, hab, .nil, q, rfl, by simp; linarith, by linarith⟩
    · rcases walk_split_balanced hD hw q (acc + w s(a, b))
          (lt_of_not_ge hcross) (by linarith) with ⟨x, y, hadj, q₁, q₂, hedges, h1, h2⟩
      exact ⟨x, y, hadj, .cons hab q₁, q₂, by simp [hedges],
        by rw [walkWeight_cons]; linarith, h2⟩

private theorem walkWeight_le_compWeight {V : Type*} [Finite V] {H : SimpleGraph V}
    {w : Sym2 V → ℝ} (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) {u v : V} (p : H.Walk u v)
    (hnd : p.edges.Nodup) : walkWeight w p ≤ compWeight H w (H.connectedComponentMk u) := by
  classical
  have hsub : p.edges.toFinset ⊆ compEdgeFinset H (H.connectedComponentMk u) := fun e he ↦ by
    have he' := List.mem_toFinset.mp he
    exact Finset.mem_filter.mpr ⟨mem_edgesFinset.mpr (p.edges_subset_edgeSet he'), fun z hz ↦
      ConnectedComponent.sound (p.reachable_of_mem_support
        (Walk.mem_support_of_mem_edges he' hz) (Walk.start_mem_support p))⟩
  rw [walkWeight_def, ← List.sum_toFinset _ hnd]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
    hw e (mem_edgesFinset.mp (Finset.mem_filter.mp he).1)

private theorem split_balanced_edge {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsAcyclic) {w : Sym2 V → ℝ} (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e)
    {D : ℝ} (hD : 0 < D) (hw_le : ∀ e ∈ H.edgeSet, w e ≤ D / 6) (hdiam : D < treeDiam H w) :
    ∃ H' : SimpleGraph V, H' ≤ H ∧ H'.edgeSet.ncard < H.edgeSet.ncard ∧
      Nat.card H'.ConnectedComponent = Nat.card H.ConnectedComponent + 1 ∧
      heavyCount H w (D / 3) + 1 ≤ heavyCount H' w (D / 3) := by
  classical
  have hex_pair : ∃ u v : V, H.Reachable u v ∧ D < treePathWeight H w u v := by
    by_contra hall; push Not at hall
    exact not_le_of_gt hdiam ((treeDiam_le_iff hD.le).mpr hall)
  rcases hex_pair with ⟨u, v, hr, hgt⟩
  rcases hr.exists_isPath with ⟨p, hp⟩
  rw [treePathWeight_eq_walkWeight hH w hp] at hgt
  rcases walk_split_balanced hD (fun e he ↦ ⟨hw e he, hw_le e he⟩) p 0 (by linarith)
      (by linarith) with ⟨x, y, hadj, p₁, p₂, hedges, hw₁_ge, hw₂_ge⟩
  rw [zero_add] at hw₁_ge
  rcases List.nodup_append.mp (hedges ▸ hp.isTrail.edges_nodup) with ⟨hnd₁, hnd_tl, hdisj_p⟩
  rcases List.nodup_cons.mp hnd_tl with ⟨hxy_not₂, hnd₂⟩
  have hxy_not₁ : s(x, y) ∉ p₁.edges := fun h ↦ hdisj_p _ h _ List.mem_cons_self rfl
  let H' := H.deleteEdges {s(x, y)}
  have hH'_le : H' ≤ H := deleteEdges_le _
  have hH'_edges : edgesFinset H' = (edgesFinset H).erase s(x, y) := by
    ext e; simp [H', mem_edgesFinset, edgeSet_deleteEdges, and_comm]
  have hH'_card_lt : H'.edgeSet.ncard < H.edgeSet.ncard := by
    rw [← card_edgesFinset, ← card_edgesFinset, hH'_edges]
    exact Finset.card_erase_lt_of_mem (mem_edgesFinset.mpr hadj)
  have hcomp_add : Nat.card H'.ConnectedComponent = Nat.card H.ConnectedComponent + 1 := by
    have h1 := hH.ncard_edgeSet_add_card_connectedComponent
    have h2 := (hH.anti hH'_le).ncard_edgeSet_add_card_connectedComponent
    have h3 : (edgesFinset H').card + 1 = (edgesFinset H).card := by
      rw [hH'_edges]; exact Finset.card_erase_add_one (mem_edgesFinset.mpr hadj)
    rw [← card_edgesFinset] at h1 h2; omega
  have hsub_H' : ∀ {a b : V} (r : H.Walk a b), s(x, y) ∉ r.edges →
      ∀ e ∈ r.edges, e ∈ H'.edgeSet := fun r hnot e he ↦ by
    rw [edgeSet_deleteEdges]
    exact ⟨r.edges_subset_edgeSet he, fun h ↦ hnot (Set.mem_singleton_iff.mp h ▸ he)⟩
  let q₁ := p₁.transfer H' (hsub_H' p₁ hxy_not₁)
  let q₂ := p₂.transfer H' (hsub_H' p₂ hxy_not₂)
  have hw_H' : ∀ e ∈ H'.edgeSet, 0 ≤ w e := fun e he ↦ hw e (edgeSet_mono hH'_le he)
  let Cx := H'.connectedComponentMk x; let Cy := H'.connectedComponentMk y
  let C₀ := H.connectedComponentMk x
  have hCx_ne_Cy : Cx ≠ Cy := fun heq ↦
    (isAcyclic_iff_forall_adj_isBridge.mp hH hadj) (ConnectedComponent.exact heq)
  have hCx_heavy : D / 3 ≤ compWeight H' w Cx := by
    have hle := walkWeight_le_compWeight hw_H' q₁ ((Walk.edges_transfer _ _).symm ▸ hnd₁)
    rw [ConnectedComponent.sound q₁.reachable, walkWeight_def, Walk.edges_transfer] at hle
    exact hw₁_ge.trans hle
  have hCy_heavy : D / 3 ≤ compWeight H' w Cy := by
    have hle := walkWeight_le_compWeight hw_H' q₂ ((Walk.edges_transfer _ _).symm ▸ hnd₂)
    rw [walkWeight_def, Walk.edges_transfer] at hle; exact hw₂_ge.trans hle
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  have : Fintype H'.ConnectedComponent := Fintype.ofFinite _
  let φ := ConnectedComponent.map (Hom.ofLE hH'_le)
  have hφ_Cy : φ Cy = C₀ := ConnectedComponent.sound hadj.symm.reachable
  let f : H.ConnectedComponent → H'.ConnectedComponent :=
    fun C ↦ if C = C₀ then Cx else H'.connectedComponentMk C.exists_rep.choose
  have hφf : ∀ C, φ (f C) = C := fun C ↦ by
    dsimp only [f]; split_ifs with h
    · exact h.symm
    · exact C.exists_rep.choose_spec
  let heavyH := Finset.univ.filter (fun C : H.ConnectedComponent ↦ D / 3 ≤ compWeight H w C)
  let heavyH' := Finset.univ.filter (fun C' : H'.ConnectedComponent ↦ D / 3 ≤ compWeight H' w C')
  have hCy_not_mem : Cy ∉ heavyH.image f := by
    rw [Finset.mem_image]; rintro ⟨C, _, hfeq⟩
    by_cases hC : C = C₀
    · exact hCx_ne_Cy (by simpa [f, hC] using hfeq)
    · exact hC ((hφf C).symm.trans (hfeq ▸ hφ_Cy))
  have hsub : insert Cy (heavyH.image f) ⊆ heavyH' := by
    intro C' hC'
    rcases Finset.mem_insert.mp hC' with rfl | hmem
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCy_heavy⟩
    · rcases Finset.mem_image.mp hmem with ⟨C, hCh, rfl⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      dsimp only [f]; split_ifs with hC
      · exact hCx_heavy
      · refine (Finset.mem_filter.mp hCh).2.trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun e he _ ↦ hw_H' e (mem_edgesFinset.mp (Finset.mem_filter.mp he).1))
        intro e he
        rcases Finset.mem_filter.mp he with ⟨heH, hall⟩
        have hz : H.connectedComponentMk C.exists_rep.choose = C := C.exists_rep.choose_spec
        refine Finset.mem_filter.mpr ⟨?_, fun a ha ↦ ?_⟩
        · rw [mem_edgesFinset, edgeSet_deleteEdges]
          refine ⟨mem_edgesFinset.mp heH, ?_⟩
          rintro rfl
          exact hC (ConnectedComponent.eq_of_common_vertex (hall x (Sym2.mem_mk_left x y))
            ConnectedComponent.connectedComponentMk_mem)
        · rcases (ConnectedComponent.exact (hz.trans (hall a ha).symm)).exists_isPath with ⟨r, _⟩
          have hnot : s(x, y) ∉ r.edges := fun hrm ↦ hC (hz.symm.trans (ConnectedComponent.sound
            (r.reachable_of_mem_support (Walk.start_mem_support r)
              (Walk.fst_mem_support_of_mem_edges r hrm))))
          exact ConnectedComponent.sound (r.transfer H' (hsub_H' r hnot)).reachable.symm
  have hheavy_le : heavyCount H w (D / 3) + 1 ≤ heavyCount H' w (D / 3) := by
    have h1 : heavyCount H' w (D / 3) = heavyH'.card := by
      rw [heavyCount, Set.ncard_eq_toFinset_card']; congr 1; ext; simp [heavyH']
    have h2 : heavyCount H w (D / 3) = heavyH.card := by
      rw [heavyCount, Set.ncard_eq_toFinset_card']; congr 1; ext; simp [heavyH]
    have h3 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hCy_not_mem,
      Finset.card_image_of_injective _ (Function.LeftInverse.injective hφf)] at h3
    omega
  exact ⟨H', hH'_le, hH'_card_lt, hcomp_add, hheavy_le⟩

private theorem exists_low_diam_subforest {V : Type*} [Finite V] {w : Sym2 V → ℝ} {D : ℝ}
    (hD : 0 < D) :
    ∀ n : ℕ, ∀ H : SimpleGraph V, H.edgeSet.ncard = n → H.IsAcyclic →
      (∀ e ∈ H.edgeSet, 0 ≤ w e) → (∀ e ∈ H.edgeSet, w e ≤ D / 6) →
      ∃ H_fast ≤ H, treeDiam H_fast w ≤ D ∧
        Nat.card H_fast.ConnectedComponent + heavyCount H w (D / 3) ≤
          Nat.card H.ConnectedComponent + heavyCount H_fast w (D / 3) := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro H hcard hH hw hw_le
    by_cases hdiam : treeDiam H w ≤ D
    · exact ⟨H, le_rfl, hdiam, le_rfl⟩
    · rcases split_balanced_edge hH hw hD hw_le (lt_of_not_ge hdiam) with
        ⟨H', hH'_le, hlt, hcomp_add, hheavy_le⟩
      rcases ih H'.edgeSet.ncard (hcard ▸ hlt) H' rfl (hH.anti hH'_le)
        (fun e he ↦ hw e (edgeSet_mono hH'_le he))
        (fun e he ↦ hw_le e (edgeSet_mono hH'_le he)) with ⟨H_fast, hle, hd, hinv⟩
      exact ⟨H_fast, hle.trans hH'_le, hd, by omega⟩

/-- **Claim `clm:notmancfastcomps` (Partitioning into fast components)**: the backbone forest `F`
of a weighted tree `T` of total weight `≤ 4 * M` admits a spanning forest `F_fast ≤ F` whose edges
all have weight `≤ 4 * M / α^2`, whose connected components each have weighted diameter `≤ M / β`,
and which has at most `α^2 + 1 + 12 * β` connected components. -/
theorem exists_fast_forest_partition {V : Type*} [Finite V] {T : SimpleGraph V}
    [Fintype T.edgeSet] (hT : T.IsTree) {w : Sym2 V → ℝ} (hw : ∀ e ∈ T.edgeSet, 0 ≤ w e)
    {M α β : ℝ} (hM : 0 < M) (hα : 0 < α) (hβ : 0 < β)
    (hW : ∑ e ∈ T.edgeFinset, w e ≤ 4 * M) (hαβ : 4 * M / α ^ 2 ≤ M / (6 * β)) :
    let F := SimpleGraph.fromEdgeSet {e ∈ T.edgeSet | w e ≤ 4 * M / α}
    ∃ F_fast : SimpleGraph V, F_fast ≤ F ∧ F_fast.IsAcyclic ∧
      (∀ e ∈ F_fast.edgeSet, w e ≤ 4 * M / α ^ 2) ∧
      (∀ u v : V, F_fast.Reachable u v → treePathWeight F_fast w u v ≤ M / β) ∧
      (Nat.card F_fast.ConnectedComponent : ℝ) ≤ α ^ 2 + 1 + 12 * β := by
  intro F
  let L' : Set (Sym2 V) := {e ∈ T.edgeSet | w e ≤ 4 * M / α ^ 2}
  let F' := SimpleGraph.fromEdgeSet L'
  have hL'_sub : L' ⊆ {e ∈ T.edgeSet | w e ≤ 4 * M / α} := by
    rintro e ⟨heT, hwe⟩; refine ⟨heT, ?_⟩
    by_cases h1 : 1 ≤ α
    · exact hwe.trans (div_le_div_of_nonneg_left (by linarith) hα (by nlinarith))
    · exact (Finset.single_le_sum (fun e' he' ↦ hw e' (mem_edgeFinset.mp he'))
        (mem_edgeFinset.mpr heT)).trans (hW.trans ((le_div_iff₀ hα).mpr (by nlinarith)))
  have hF'_le_T : F' ≤ T := by rw [SimpleGraph.fromEdgeSet_le]; exact fun _ he ↦ he.1.1
  have hF'_comp : (Nat.card F'.ConnectedComponent : ℝ) ≤ α ^ 2 + 1 :=
    (backbone_removed_card_le hT hw hM (sq_pos_of_pos hα) hW).2
  have hD : 0 < M / β := div_pos hM hβ
  have hw_F'_le : ∀ e ∈ F'.edgeSet, w e ≤ (M / β) / 6 := fun e he ↦ by
    rw [edgeSet_fromEdgeSet] at he
    exact he.1.2.trans (hαβ.trans (by ring_nf; exact le_rfl))
  rcases exists_low_diam_subforest hD F'.edgeSet.ncard F' rfl (hT.isAcyclic.anti hF'_le_T)
      (fun e he ↦ hw e (edgeSet_mono hF'_le_T he)) hw_F'_le with
      ⟨F_fast, hfast_le_F', hfast_diam, hinv⟩
  have hfast_le_T : F_fast ≤ T := hfast_le_F'.trans hF'_le_T
  have hheavy_le : (heavyCount F_fast w ((M / β) / 3) : ℝ) ≤ 12 * β := by
    have h1 := heavyCount_mul_le F_fast
      (fun e he ↦ hw e (edgeSet_mono hfast_le_T he)) ((M / β) / 3)
    have h2 : ∑ e ∈ edgesFinset F_fast, w e ≤ ∑ e ∈ T.edgeFinset, w e := by
      rw [← edgesFinset_eq_edgeFinset T]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun e he ↦ mem_edgesFinset.mpr (edgeSet_mono hfast_le_T (mem_edgesFinset.mp he)))
        (fun e he _ ↦ hw e (mem_edgesFinset.mp he))
    have h3 : (heavyCount F_fast w ((M / β) / 3) : ℝ) * (M / (3 * β)) ≤ 4 * M := by
      rw [show M / (3 * β) = (M / β) / 3 by ring]; exact h1.trans (h2.trans hW)
    have hmul := (mul_le_mul_iff_left₀ (by linarith : (0 : ℝ) < 3 * β)).mpr h3
    have hcalc : (heavyCount F_fast w ((M / β) / 3) : ℝ) * (M / (3 * β)) * (3 * β) =
        (heavyCount F_fast w ((M / β) / 3) : ℝ) * M := by field_simp
    exact le_of_mul_le_mul_right (by linarith) hM
  refine ⟨F_fast, hfast_le_F'.trans (SimpleGraph.fromEdgeSet_mono hL'_sub),
    hT.isAcyclic.anti hfast_le_T, fun e he ↦ ?_, (treeDiam_le_iff hD.le).mp hfast_diam, ?_⟩
  · have he' := edgeSet_mono hfast_le_F' he; rw [edgeSet_fromEdgeSet] at he'; exact he'.1.2
  · have hcast : (Nat.card F_fast.ConnectedComponent : ℝ) ≤
        (Nat.card F'.ConnectedComponent : ℝ) + (heavyCount F_fast w ((M / β) / 3) : ℝ) := by
      exact_mod_cast (show Nat.card F_fast.ConnectedComponent ≤
        Nat.card F'.ConnectedComponent + heavyCount F_fast w ((M / β) / 3) by omega)
    linarith

/-! ### Euler tour of a finite tree -/

/-- A closed directed Euler-type tour of a graph `H` rooted at `v₀`: a contiguous sequence of
distinct directed edges starting and ending at `v₀` that visits every vertex of `V`. -/
structure DirectedTour {V : Type*} (H : SimpleGraph V) (v₀ : V) where
  /-- Sequence of directed edges `(u, v)` traversed by the tour. -/
  steps : List (V × V)
  /-- Every step traverses an edge of `H`. -/
  valid : ∀ p ∈ steps, H.Adj p.1 p.2
  /-- Consecutive steps meet head-to-tail. -/
  chain : steps.IsChain (fun p q ↦ p.2 = q.1)
  /-- If nonempty, the tour begins at `v₀`. -/
  start_eq : ∀ p, steps.head? = some p → p.1 = v₀
  /-- If nonempty, the tour finishes at `v₀`. -/
  end_eq : ∀ p, steps.getLast? = some p → p.2 = v₀
  /-- Every vertex is either `v₀` or reached as the target of some step. -/
  visits_all : ∀ v : V, v = v₀ ∨ ∃ p ∈ steps, p.2 = v
  /-- No directed edge is traversed more than once. -/
  nodup : steps.Nodup

namespace DirectedTour

/-- Every undirected edge `e` is traversed at most twice by a `DirectedTour`. -/
theorem count_undir_le_two {V : Type*} [DecidableEq V] {H : SimpleGraph V} {v₀ : V}
    (tour : DirectedTour H v₀) (e : Sym2 V) :
    (tour.steps.filter (fun p ↦ decide (s(p.1, p.2) = e))).length ≤ 2 := by
  rcases e with ⟨a, b⟩
  let l := tour.steps.filter (fun p ↦ decide (s(p.1, p.2) = s(a, b)))
  have hsub : l.toFinset ⊆ ({(a, b), (b, a)} : Finset (V × V)) := fun p hp ↦ by
    have heq := of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hp)).2
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show p = (a, b) from Prod.ext h1 h2]; exact Finset.mem_insert_self _ _
    · rw [show p = (b, a) from Prod.ext h1 h2]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  rw [← List.toFinset_card_of_nodup (tour.nodup.filter _)]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

private theorem sum_map_eq_sum_filter {V : Type*} [DecidableEq V] {S : Finset (Sym2 V)}
    (f : Sym2 V → ℝ) (l : List (V × V)) (hl : ∀ p ∈ l, s(p.1, p.2) ∈ S) :
    (l.map (fun p ↦ f s(p.1, p.2))).sum =
      ∑ e ∈ S, ((l.filter (fun p ↦ decide (s(p.1, p.2) = e))).length : ℝ) * f e := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := hl p List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ih fun q hq ↦ hl q (List.mem_cons_of_mem p hq)]
    have hstep : ∀ e ∈ S,
        (((p :: l).filter (fun q ↦ decide (s(q.1, q.2) = e))).length : ℝ) * f e =
          (if s(p.1, p.2) = e then f e else 0) +
            ((l.filter (fun q ↦ decide (s(q.1, q.2) = e))).length : ℝ) * f e := fun e _ ↦ by
      by_cases hpe : s(p.1, p.2) = e <;> simp [hpe]; ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib, Finset.sum_ite_eq S (s(p.1, p.2)) f,
      ite_eq_left_iff.mpr fun hnot ↦ absurd hp hnot]

/-- For any nonnegative edge weights `w`, the total weight traversed by a `DirectedTour` is at
most `2 * ∑ e ∈ H.edgeFinset, w e`. -/
theorem sum_weight_le {V : Type*} {H : SimpleGraph V} [Fintype H.edgeSet] {v₀ : V}
    (tour : DirectedTour H v₀) {w : Sym2 V → ℝ} (hw : ∀ e ∈ H.edgeSet, 0 ≤ w e) :
    (tour.steps.map (fun p ↦ w s(p.1, p.2))).sum ≤ 2 * ∑ e ∈ H.edgeFinset, w e := by
  classical
  rw [sum_map_eq_sum_filter w tour.steps fun p hp ↦ mem_edgeFinset.mpr (tour.valid p hp),
    Finset.mul_sum]
  exact Finset.sum_le_sum fun e he ↦
    mul_le_mul_of_nonneg_right (by exact_mod_cast tour.count_undir_le_two e)
      (hw e (mem_edgeFinset.mp he))

/-- A `DirectedTour` of a finite graph `H` has length at most `2 * |E(H)|`. -/
theorem length_le {V : Type*} {H : SimpleGraph V} [Fintype H.edgeSet] {v₀ : V}
    (tour : DirectedTour H v₀) : tour.steps.length ≤ 2 * H.edgeFinset.card := by
  have h := tour.sum_weight_le (w := fun _ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one)
  simp only [List.map_const', List.sum_replicate, nsmul_eq_mul, mul_one, Finset.sum_const] at h
  exact_mod_cast h

end DirectedTour

/-- Every finite tree rooted at any vertex `v₀` admits a closed directed Euler tour visiting every
vertex and traversing each undirected edge at most twice. -/
theorem exists_directedTour_of_isTree {V : Type*} [Finite V] {H : SimpleGraph V}
    (hH : H.IsTree) (v₀ : V) : Nonempty (DirectedTour H v₀) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  suffices ∀ n : ℕ, ∀ {W : Type _} [Fintype W] (G : SimpleGraph W),
      Fintype.card W = n → G.IsTree → ∀ r : W, Nonempty (DirectedTour G r) from
    this (Fintype.card V) H rfl hH v₀
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G hcard hG r
    by_cases hnt : Nontrivial W
    · rcases hG.exists_ne_and_degree_eq_one with ⟨a, b, hab, ha_deg, hb_deg⟩
      obtain ⟨ℓ, hℓ_ne, hℓ_deg⟩ : ∃ ℓ : W, ℓ ≠ r ∧ G.degree ℓ = 1 :=
        if har : a = r then ⟨b, fun hbr ↦ hab (har.trans hbr.symm), hb_deg⟩ else ⟨a, har, ha_deg⟩
      rcases degree_eq_one_iff_existsUnique_adj.mp hℓ_deg with ⟨u, hℓu, _⟩
      let S : Set W := {ℓ}ᶜ
      have hcard_lt : Fintype.card S < n := by
        rw [← hcard]
        have h1 : Fintype.card S = Fintype.card W - Fintype.card {x : W // x = ℓ} :=
          Fintype.card_subtype_compl (p := fun x : W ↦ x = ℓ)
        have h2 : Fintype.card {x : W // x = ℓ} = 1 := Fintype.card_unique
        have hpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨r⟩; omega
      rcases ih (Fintype.card S) hcard_lt (G.induce S) rfl
        ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hℓ_deg, hG.isAcyclic.induce S⟩
        ⟨r, hℓ_ne.symm⟩ with ⟨tour'⟩
      let lift : S × S → W × W := fun p ↦ (p.1.1, p.2.1)
      have hlift_inj : Function.Injective lift :=
        fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ⟨⟨_, _⟩, ⟨_, _⟩⟩ h ↦ by cases h; rfl
      let base := tour'.steps.map lift
      have hbase_valid : ∀ p ∈ base, G.Adj p.1 p.2 := fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact tour'.valid q hq
      have hbase_ne_ℓ : ∀ p ∈ base, p.1 ≠ ℓ ∧ p.2 ≠ ℓ := fun p hp ↦ by
        rcases List.mem_map.mp hp with ⟨q, _, rfl⟩; exact ⟨q.1.2, q.2.2⟩
      have hbase_chain : base.IsChain (fun p q ↦ p.2 = q.1) :=
        List.isChain_map_of_isChain lift (fun _ _ h ↦ congrArg Subtype.val h) tour'.chain
      have hbase_start : ∀ p ∈ base.head?, p.1 = r := fun p hp ↦ by
        rw [List.head?_map] at hp
        rcases Option.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact congrArg Subtype.val (tour'.start_eq q hq)
      have hbase_end : ∀ p ∈ base.getLast?, p.2 = r := fun p hp ↦ by
        rw [List.getLast?_map] at hp
        rcases Option.mem_map.mp hp with ⟨q, hq, rfl⟩
        exact congrArg Subtype.val (tour'.end_eq q hq)
      have hbase_visits : ∀ v : W, v ≠ ℓ → v = r ∨ ∃ p ∈ base, p.2 = v := fun v hv ↦ by
        rcases tour'.visits_all ⟨v, hv⟩ with heq | ⟨q, hq, hqv⟩
        · exact Or.inl (congrArg Subtype.val heq)
        · exact Or.inr ⟨lift q, List.mem_map_of_mem hq, congrArg Subtype.val hqv⟩
      have hbase_nodup : base.Nodup := tour'.nodup.map hlift_inj
      have hsplit : ∃ s₁ s₂ : List (W × W), base = s₁ ++ s₂ ∧
          (s₁ = [] → u = r) ∧ (s₂ = [] → u = r) ∧
          (∀ p ∈ s₁.getLast?, p.2 = u) ∧ (∀ q ∈ s₂.head?, q.1 = u) := by
        by_cases hur : u = r
        · exact ⟨[], base, rfl, fun _ ↦ hur, fun _ ↦ hur, by simp,
            fun q hq ↦ (hbase_start q hq).trans hur.symm⟩
        · rcases (hbase_visits u hℓu.ne').resolve_left hur with ⟨p₀, hp₀_mem, hp₀_end⟩
          rcases List.append_of_mem hp₀_mem with ⟨a, s₂, heq⟩
          have hs₂_ne : s₂ ≠ [] := fun hnil ↦
            hur (hp₀_end.symm.trans (hbase_end p₀ (by simp [heq, hnil])))
          have hch := List.isChain_append.mp (heq ▸ hbase_chain)
          exact ⟨a ++ [p₀], s₂, by simpa using heq, by simp, fun h ↦ absurd h hs₂_ne,
            by simp [hp₀_end], fun q hq ↦
              ((List.isChain_cons.mp hch.2.1).1 q hq).symm.trans hp₀_end⟩
      rcases hsplit with ⟨s₁, s₂, hbase_eq, hs₁_nil, hs₂_nil, hs₁_last, hs₂_hd⟩
      have hch := List.isChain_append.mp (hbase_eq ▸ hbase_chain)
      have hnd := List.nodup_append.mp (hbase_eq ▸ hbase_nodup)
      have huℓ : (u, ℓ) ∉ s₁ ∧ (u, ℓ) ∉ s₂ :=
        ⟨fun h ↦ (hbase_ne_ℓ _ (hbase_eq ▸ List.mem_append_left _ h)).2 rfl,
         fun h ↦ (hbase_ne_ℓ _ (hbase_eq ▸ List.mem_append_right _ h)).2 rfl⟩
      have hℓu' : (ℓ, u) ∉ s₁ ∧ (ℓ, u) ∉ s₂ :=
        ⟨fun h ↦ (hbase_ne_ℓ _ (hbase_eq ▸ List.mem_append_left _ h)).1 rfl,
         fun h ↦ (hbase_ne_ℓ _ (hbase_eq ▸ List.mem_append_right _ h)).1 rfl⟩
      refine ⟨⟨s₁ ++ (u, ℓ) :: (ℓ, u) :: s₂, fun p hp ↦ ?_, ?_, fun p hp ↦ ?_, fun p hp ↦ ?_,
        fun v ↦ ?_, ?_⟩⟩
      · simp only [List.mem_append, List.mem_cons] at hp
        rcases hp with h1 | rfl | rfl | h2
        · exact hbase_valid p (hbase_eq ▸ List.mem_append_left _ h1)
        · exact hℓu.symm
        · exact hℓu
        · exact hbase_valid p (hbase_eq ▸ List.mem_append_right _ h2)
      · exact hch.1.append (List.isChain_cons_cons.mpr ⟨rfl, List.isChain_cons.mpr
          ⟨fun q hq ↦ (hs₂_hd q hq).symm, hch.2.1⟩⟩) fun p hp q hq ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
          exact hq ▸ hs₁_last p hp
      · cases hs₁ : s₁ with
        | nil =>
          simp only [hs₁, List.nil_append, List.head?_cons, Option.some.injEq] at hp
          exact hp ▸ hs₁_nil hs₁
        | cons a as =>
          rw [hs₁, List.cons_append, List.head?_cons, Option.some.injEq] at hp
          exact hbase_start p (by simp [hbase_eq, hs₁, hp])
      · cases hs₂ : s₂ with
        | nil =>
          rw [hs₂, List.getLast?_append_of_ne_nil _ (by simp)] at hp
          simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hp
          exact hp ▸ hs₂_nil hs₂
        | cons b bs =>
          have h1 : (s₁ ++ (u, ℓ) :: (ℓ, u) :: b :: bs).getLast? = (b :: bs).getLast? := by
            rw [List.getLast?_append_of_ne_nil _ (by simp)]; simp
          have h2 : base.getLast? = (b :: bs).getLast? := by
            rw [hbase_eq, hs₂, List.getLast?_append_of_ne_nil _ (by simp)]
          exact hbase_end p (h2.trans (h1.symm.trans (hs₂ ▸ hp)))
      · by_cases hv : v = ℓ
        · exact Or.inr ⟨(u, ℓ), by simp, hv.symm⟩
        · exact (hbase_visits v hv).imp_right fun ⟨p, hp, hpe⟩ ↦
            ⟨p, by rw [hbase_eq, List.mem_append] at hp; rcases hp with h | h <;> simp [h], hpe⟩
      · refine List.nodup_append.mpr ⟨hnd.1, List.nodup_cons.mpr
          ⟨by simp [hℓu.ne', huℓ.2], List.nodup_cons.mpr ⟨hℓu'.2, hnd.2.1⟩⟩, fun a ha b hb ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact fun h ↦ huℓ.1 (h ▸ ha)
        · rcases List.mem_cons.mp hb' with rfl | hb''
          · exact fun h ↦ hℓu'.1 (h ▸ ha)
          · exact hnd.2.2 a ha b hb''
    · rw [not_nontrivial_iff_subsingleton] at hnt
      exact ⟨⟨[], fun _ h ↦ absurd h List.not_mem_nil, .nil, fun _ h ↦ by simp at h,
        fun _ h ↦ by simp at h, fun v ↦ Or.inl (Subsingleton.elim v r), List.nodup_nil⟩⟩

end Papers.arxiv_2508_03361
