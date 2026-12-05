module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jasmin Katz, Xiaopan Lian, Alexandru
   Malekshahian, Andrey Shapiro, "A linear upper bound for zero-sum Ramsey numbers of bounded
   degree graphs", arXiv:2512.17790 (v2), https://arxiv.org/abs/2512.17790. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Papers.arxiv_2512_17790.Blueprints

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Greedy Blueprint Pool Construction (Section 4)

Formalization of the greedy blueprint-pair selection and fixed-vertex grouping construction used
in the proof of `\label{K_partition}` in Katz, Lian, Malekshahian, and Shapiro, "A linear upper
bound for zero-sum Ramsey numbers of bounded degree graphs" (`arXiv:2512.17790`). All results are
proved under standard Lean axioms.

## Main results

- `exists_most_common_edgeDegreeGcd`: selects a most common edge degree-gcd `κ' ∈ [1, Δ]`.
- `exists_maximal_nonOverlapping_pool`: extracts a maximal pairwise non-overlapping pool `K''`
  from edges of degree-gcd `κ'`.
- `exists_greedy_blueprint_pool`: greedily prunes `K''` to a subpool `K` while partitioning the
  auxiliary vertices needed to balance the fixed vertices `ζ(p)` modulo `κ`.
-/

public section

namespace Papers.arxiv_2512_17790

open SimpleGraph Finset

/-- Selects a most common edge degree-gcd color `κ' ∈ [1, Δ]` for a nonempty graph of maximum
degree at most `Δ`. -/
theorem exists_most_common_edgeDegreeGcd {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ : ℕ} (hΔ : 1 ≤ Δ) (hdeg : G.maxDegree ≤ Δ) :
    ∃ κ' : ℕ, 1 ≤ κ' ∧ κ' ≤ Δ ∧
      (∀ c : ℕ, #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = c) ≤
        #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = κ')) ∧
      Fintype.card G.edgeSet ≤ Δ * #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = κ') := by
  classical
  have hmem_Icc : ∀ e ∈ G.edgeFinset, edgeDegreeGcd G e ∈ Finset.Icc 1 Δ := by
    intro e he
    rw [G.mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : G.Adj x y := G.mem_edgeSet.mp he
      rw [edgeDegreeGcd_mk]
      exact Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left _ hadj.degree_pos_left,
        (Nat.gcd_le_left _ hadj.degree_pos_left).trans ((G.degree_le_maxDegree x).trans hdeg)⟩
  obtain ⟨κ', hκ'_mem, hκ'_max⟩ := Finset.exists_max_image (Finset.Icc 1 Δ)
    (fun c ↦ #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = c))
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hΔ⟩⟩
  refine ⟨κ', (Finset.mem_Icc.mp hκ'_mem).1, (Finset.mem_Icc.mp hκ'_mem).2, fun c ↦ ?_, ?_⟩
  · by_cases hc : c ∈ Finset.Icc 1 Δ
    · exact hκ'_max c hc
    · have hempty : G.edgeFinset.filter (fun e ↦ edgeDegreeGcd G e = c) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun e he hce ↦ hc (hce ▸ hmem_Icc e he)
      rw [hempty, Finset.card_empty]
      exact Nat.zero_le _
  · rw [SimpleGraph.card_edgeSet, Finset.card_eq_sum_card_fiberwise hmem_Icc]
    calc
      ∑ c ∈ Finset.Icc 1 Δ, #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = c)
          ≤ ∑ _c ∈ Finset.Icc 1 Δ, #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = κ') :=
        Finset.sum_le_sum fun c hc ↦ hκ'_max c hc
      _ = Δ * #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = κ') := by
        simp [Finset.sum_const, Nat.card_Icc]

private noncomputable def pairOfEdge {V : Type*} (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) : BlueprintPair G :=
  { fst := ⟨(Quot.out e).1⟩
    snd := ⟨(Quot.out e).2⟩
    adj := by rwa [← Quot.out_eq e, G.mem_edgeSet] at he }

private lemma pairOfEdge_edge {V : Type*} (G : SimpleGraph V) (e : Sym2 V)
    (he : e ∈ G.edgeSet) :
    s((pairOfEdge G e he).fst.freeVertex, (pairOfEdge G e he).snd.freeVertex) = e :=
  Quot.out_eq e

/-- Extracts a maximal pairwise non-overlapping pool `K''` of blueprint pairs from the edges of
`G` having degree-gcd `κ'`. -/
theorem exists_maximal_nonOverlapping_pool {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ κ' : ℕ} (hdeg : G.maxDegree ≤ Δ) :
    ∃ K'' : Finset (BlueprintPair G),
      (K'' : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping ∧
      (∀ p ∈ K'', Nat.gcd p.type₁ p.type₂ = κ') ∧
      #(G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = κ') ≤ 2 * Δ ^ 3 * #K'' := by
  classical
  let E₀ := G.edgeFinset.filter fun e ↦ edgeDegreeGcd G e = κ'
  let K₀ : Finset (BlueprintPair G) :=
    E₀.attach.image fun e ↦ pairOfEdge G e.1 (G.mem_edgeFinset.mp (Finset.mem_filter.mp e.2).1)
  have hK₀_card : #K₀ = #E₀ := by
    rw [Finset.card_image_of_injective _ ?_, Finset.card_attach]
    intro a b hab
    have heq :=
      congrArg (fun p : BlueprintPair G ↦ s(p.fst.freeVertex, p.snd.freeVertex)) hab
    dsimp only at heq
    rw [pairOfEdge_edge, pairOfEdge_edge] at heq
    exact Subtype.ext heq
  have hK₀_gcd : ∀ p ∈ K₀, Nat.gcd p.type₁ p.type₂ = κ' := by
    intro p hp
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hp
    have heE₀ := Finset.mem_filter.mp e.2
    have hgcd := congrArg (edgeDegreeGcd G) (pairOfEdge_edge G e.1 (G.mem_edgeFinset.mp heE₀.1))
    simpa [BlueprintPair.type₁_def, BlueprintPair.type₂_def, edgeDegreeGcd_mk, heE₀.2] using hgcd
  let cands := K₀.powerset.filter fun S : Finset (BlueprintPair G) ↦
    (S : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping
  obtain ⟨K'', hK''_mem, hK''_max⟩ := Finset.exists_max_image cands Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp⟩⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at hK''_mem
  rcases hK''_mem with ⟨hK''_sub, hK''_pw⟩
  have hmax : ∀ q ∈ K₀, ∃ p ∈ K'', ¬ Disjoint p.vertices q.vertices := by
    intro q hq; by_contra hnone; push Not at hnone
    have hq_not_mem : q ∉ K'' := fun hm ↦ by
      have hne := hnone q hm
      rw [Finset.disjoint_self_iff_empty] at hne
      have hmem : q.fst.freeVertex ∈ q.vertices :=
        q.iota_subset_vertices ((q.mem_iota q.fst.freeVertex).mpr (Or.inl rfl))
      simp [hne] at hmem
    have hS'_pw : ((insert q K'' : Finset (BlueprintPair G)) : Set (BlueprintPair G)).Pairwise
        BlueprintPair.NonOverlapping := by
      rw [Finset.coe_insert, Set.pairwise_insert]
      exact ⟨hK''_pw, fun p hp _ ↦
        ⟨(BlueprintPair.nonOverlapping_iff _ _).mpr (hnone p hp).symm,
         (BlueprintPair.nonOverlapping_iff _ _).mpr (hnone p hp)⟩⟩
    have hle := hK''_max (insert q K'') (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset_iff.mpr ⟨hq, hK''_sub⟩), hS'_pw⟩)
    rw [Finset.card_insert_of_notMem hq_not_mem] at hle; omega
  have hoverlap_bound : ∀ p ∈ K'',
      #(K₀.filter fun q ↦ ¬ Disjoint p.vertices q.vertices) ≤ 2 * Δ ^ 3 := by
    intro p _
    let edgeSet := (p.vertices).biUnion fun w ↦
      (G.neighborFinset w).biUnion fun z ↦ G.incidenceFinset z
    have hedgeSet_card : #edgeSet ≤ 2 * Δ ^ 3 := calc
      #edgeSet ≤ ∑ w ∈ p.vertices, #((G.neighborFinset w).biUnion fun z ↦ G.incidenceFinset z) :=
        Finset.card_biUnion_le
      _ ≤ ∑ w ∈ p.vertices, ∑ z ∈ G.neighborFinset w, #(G.incidenceFinset z) :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ w ∈ p.vertices, ∑ _z ∈ G.neighborFinset w, Δ := Finset.sum_le_sum fun _ _ ↦
        Finset.sum_le_sum fun z _ ↦
          (G.card_incidenceFinset_eq_degree z).symm ▸ (G.degree_le_maxDegree z).trans hdeg
      _ ≤ ∑ _w ∈ p.vertices, Δ * Δ := Finset.sum_le_sum fun w _ ↦ by
        rw [Finset.sum_const, G.card_neighborFinset_eq_degree, smul_eq_mul]
        exact Nat.mul_le_mul_right Δ ((G.degree_le_maxDegree w).trans hdeg)
      _ = #p.vertices * (Δ * Δ) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * Δ) * (Δ * Δ) := Nat.mul_le_mul_right _ (p.card_vertices_le_of_maxDegree hdeg)
      _ = 2 * Δ ^ 3 := by ring
    let f : BlueprintPair G → Sym2 V := fun q ↦ s(q.fst.freeVertex, q.snd.freeVertex)
    have hf_inj : Set.InjOn f (K₀.filter fun q ↦ ¬ Disjoint p.vertices q.vertices) := by
      intro q₁ hq₁ q₂ hq₂ hfeq
      obtain ⟨e₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq₁).1
      obtain ⟨e₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq₂).1
      dsimp only [f] at hfeq
      rw [pairOfEdge_edge G e₁.1 _, pairOfEdge_edge G e₂.1 _] at hfeq
      have he_eq : e₁ = e₂ := Subtype.ext hfeq
      subst he_eq; rfl
    have hf_maps : Finset.image f (K₀.filter fun q ↦ ¬ Disjoint p.vertices q.vertices) ⊆
        edgeSet := by
      intro e he
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨w, hwp, hwq⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hq).2
      rw [BlueprintPair.vertices_eq_fixedVertices_union, Finset.mem_union,
        Blueprint.mem_fixedVertices, Blueprint.mem_fixedVertices] at hwq
      refine Finset.mem_biUnion.mpr ⟨w, hwp, ?_⟩
      rcases hwq with hfw | hsw
      · exact Finset.mem_biUnion.mpr ⟨q.fst.freeVertex, (G.mem_neighborFinset _ _).mpr hfw.symm,
          G.mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr q.adj, Sym2.mem_mk_left _ _⟩⟩
      · exact Finset.mem_biUnion.mpr ⟨q.snd.freeVertex, (G.mem_neighborFinset _ _).mpr hsw.symm,
          G.mem_incidenceFinset.mpr ⟨G.mem_edgeSet.mpr q.adj, Sym2.mem_mk_right _ _⟩⟩
    exact (Finset.card_image_of_injOn hf_inj).symm.trans_le
      ((Finset.card_le_card hf_maps).trans hedgeSet_card)
  have hcard_le : #K₀ ≤ 2 * Δ ^ 3 * #K'' := calc
    #K₀ ≤ #(K''.biUnion fun p ↦ K₀.filter fun q ↦ ¬ Disjoint p.vertices q.vertices) :=
      Finset.card_le_card fun q hq ↦ by
        obtain ⟨p, hp, hnd⟩ := hmax q hq
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hq, hnd⟩⟩
    _ ≤ ∑ p ∈ K'', #(K₀.filter fun q ↦ ¬ Disjoint p.vertices q.vertices) :=
      Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ K'', 2 * Δ ^ 3 := Finset.sum_le_sum hoverlap_bound
    _ = 2 * Δ ^ 3 * #K'' := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  exact ⟨K'', hK''_pw, fun p hp ↦ hK₀_gcd p (hK''_sub hp), hK₀_card ▸ hcard_le⟩

private noncomputable def buildZetaMap {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ)
    (p : BlueprintPair G) (used : Finset V) :
    List V → Finset V → (V → Finset V) → V ⊕ (Finset V × (V → Finset V))
  | [], accUsed, f => Sum.inr (accUsed, f)
  | v :: rest, accUsed, f =>
    if κ ∣ G.degree v then
      buildZetaMap G κ p used rest (insert v accUsed) (Function.update f v {v})
    else
      let pool := (Finset.univ.filter fun w ↦ G.degree w = G.degree v) \
        (used ∪ p.zeta ∪ accUsed)
      if h : κ - 1 ≤ pool.card then
        let extra := (Finset.exists_subset_card_eq h).choose
        buildZetaMap G κ p used rest (accUsed ∪ insert v extra)
          (Function.update f v (insert v extra))
      else
        Sum.inl v

private lemma buildZetaMap_accUsed_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ)
    (p : BlueprintPair G) (used : Finset V) (vs : List V) (accUsed : Finset V)
    (f : V → Finset V) (accUsed' : Finset V) (f' : V → Finset V)
    (hres : buildZetaMap G κ p used vs accUsed f = Sum.inr (accUsed', f')) :
    accUsed ⊆ accUsed' := by
  induction vs generalizing accUsed f with
  | nil => simp only [buildZetaMap, Sum.inr.injEq, Prod.mk.injEq] at hres; rw [hres.1]
  | cons v rest ih =>
    by_cases hdvd : κ ∣ G.degree v
    · simp only [buildZetaMap, hdvd, ↓reduceIte] at hres
      exact (Finset.subset_insert v accUsed).trans (ih _ _ hres)
    · simp only [buildZetaMap, hdvd, ↓reduceIte] at hres
      split_ifs at hres with hcard
      exact Finset.subset_union_left.trans (ih _ _ hres)

private lemma buildZetaMap_inr_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {κ : ℕ} (hκ : 1 ≤ κ)
    (p : BlueprintPair G) (used : Finset V) (hused : Disjoint used p.vertices)
    (vs : List V) (hnd : vs.Nodup) (hsub : ∀ v ∈ vs, v ∈ p.zeta)
    (accUsed : Finset V) (hacc_sub : ∀ w ∈ accUsed, w ∉ used)
    (hacc_zeta : Disjoint accUsed vs.toFinset)
    (f : V → Finset V) (accUsed' : Finset V) (f' : V → Finset V)
    (hres : buildZetaMap G κ p used vs accUsed f = Sum.inr (accUsed', f')) :
    (∀ u ∉ vs, f' u = f u) ∧
    (∀ u ∈ vs, u ∈ f' u ∧ #(f' u) ≤ κ ∧ κ ∣ ∑ w ∈ f' u, G.degree w ∧
      f' u ⊆ accUsed' ∧
      Disjoint (f' u) accUsed ∧
      (∀ w ∈ f' u, w ∉ used) ∧
      Disjoint (f' u \ {u}) p.zeta ∧
      (κ ∣ G.degree u → f' u = {u}) ∧
      (¬ (κ ∣ G.degree u) → ∀ w ∈ f' u, G.degree w = G.degree u)) ∧
    (vs.toFinset : Set V).PairwiseDisjoint f' := by
  induction vs generalizing accUsed f with
  | nil =>
    simp only [buildZetaMap, Sum.inr.injEq, Prod.mk.injEq] at hres
    rcases hres with ⟨rfl, rfl⟩
    exact ⟨fun _ _ ↦ rfl, fun _ hu ↦ by simp at hu, by simp⟩
  | cons v rest ih =>
    simp only [List.nodup_cons] at hnd
    have hv_zeta : v ∈ p.zeta := hsub v (by simp)
    have hv_not_used : v ∉ used := Finset.disjoint_right.mp hused (p.zeta_subset_vertices hv_zeta)
    have hrest_sub : ∀ u ∈ rest, u ∈ p.zeta := fun u hu ↦ hsub u (by simp [hu])
    have hv_not_acc : v ∉ accUsed := Finset.disjoint_right.mp hacc_zeta (by simp)
    by_cases hdvd : κ ∣ G.degree v
    · simp only [buildZetaMap, hdvd, ↓reduceIte] at hres
      have hacc'_not_used : ∀ w ∈ insert v accUsed, w ∉ used := fun w hw ↦ by
        rcases Finset.mem_insert.mp hw with rfl | hw
        exacts [hv_not_used, hacc_sub w hw]
      have hacc'_disj : Disjoint (insert v accUsed) rest.toFinset :=
        Finset.disjoint_insert_left.mpr ⟨by simpa using hnd.1,
          hacc_zeta.mono_right fun _ hx ↦ by simp [List.mem_toFinset.mp hx]⟩
      obtain ⟨hf_out, hf_in, hf_pw⟩ := ih hnd.2 hrest_sub (insert v accUsed) hacc'_not_used
        hacc'_disj (Function.update f v {v}) hres
      have hf'v : f' v = {v} := by rw [hf_out v hnd.1, Function.update_self]
      have hsub_acc := buildZetaMap_accUsed_subset G κ p used rest _ _ _ _ hres
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
      · simp only [List.mem_cons, not_or] at hu
        rw [hf_out u hu.2, Function.update_of_ne hu.1]
      · rcases List.mem_cons.mp hu with rfl | hu
        · refine ⟨by simp [hf'v], ?_, ?_, ?_, ?_, ?_, ?_, fun _ ↦ hf'v, fun h ↦ absurd hdvd h⟩
          · rw [hf'v, Finset.card_singleton]; exact hκ
          · rw [hf'v, Finset.sum_singleton]; exact hdvd
          · rw [hf'v]
            exact Finset.singleton_subset_iff.mpr (hsub_acc (Finset.mem_insert_self _ _))
          · rw [hf'v, Finset.disjoint_singleton_left]; exact hv_not_acc
          · intro w hw; rw [hf'v, Finset.mem_singleton] at hw; exact hw ▸ hv_not_used
          · rw [hf'v, Finset.sdiff_self]; exact Finset.disjoint_empty_left _
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hf_in u hu
          exact ⟨h1, h2, h3, h4, h5.mono_right (Finset.subset_insert _ _), h6, h7, h8, h9⟩
      · rw [List.toFinset_cons, Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hf_pw, fun u hu _ ↦ ?_⟩
        have hdisj := (hf_in u (List.mem_toFinset.mp (Finset.mem_coe.mp hu))).2.2.2.2.1
        rw [hf'v]
        exact (hdisj.mono_right
          (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))).symm
    · simp only [buildZetaMap, hdvd, ↓reduceIte] at hres
      split_ifs at hres with hcard
      set pool := (Finset.univ.filter fun w ↦ G.degree w = G.degree v) \
        (used ∪ p.zeta ∪ accUsed)
      set extra := (Finset.exists_subset_card_eq hcard).choose
      have hextra_sub : extra ⊆ pool := (Finset.exists_subset_card_eq hcard).choose_spec.1
      have hextra_card : #extra = κ - 1 := (Finset.exists_subset_card_eq hcard).choose_spec.2
      have hv_not_extra : v ∉ extra := fun hv_ex ↦
        (Finset.mem_sdiff.mp (hextra_sub hv_ex)).2
          (Finset.mem_union_left _ (Finset.mem_union_right _ hv_zeta))
      have hacc'_not_used : ∀ w ∈ accUsed ∪ insert v extra, w ∉ used := fun w hw ↦ by
        rcases Finset.mem_union.mp hw with hw | hw
        · exact hacc_sub w hw
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · exact hv_not_used
          · exact fun hwu ↦ (Finset.mem_sdiff.mp (hextra_sub hw)).2
              (Finset.mem_union_left _ (Finset.mem_union_left _ hwu))
      have hacc'_disj : Disjoint (accUsed ∪ insert v extra) rest.toFinset := by
        rw [Finset.disjoint_union_left, Finset.disjoint_insert_left]
        refine ⟨hacc_zeta.mono_right (fun _ hx ↦ by simp [List.mem_toFinset.mp hx]),
          by simpa using hnd.1, Finset.disjoint_left.mpr fun w hw hwr ↦ ?_⟩
        exact (Finset.mem_sdiff.mp (hextra_sub hw)).2
          (Finset.mem_union_left _ (Finset.mem_union_right _
            (hrest_sub w (List.mem_toFinset.mp hwr))))
      obtain ⟨hf_out, hf_in, hf_pw⟩ := ih hnd.2 hrest_sub (accUsed ∪ insert v extra)
        hacc'_not_used hacc'_disj (Function.update f v (insert v extra)) hres
      have hf'v : f' v = insert v extra := by rw [hf_out v hnd.1, Function.update_self]
      have hsub_acc := buildZetaMap_accUsed_subset G κ p used rest _ _ _ _ hres
      refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
      · simp only [List.mem_cons, not_or] at hu
        rw [hf_out u hu.2, Function.update_of_ne hu.1]
      · rcases List.mem_cons.mp hu with rfl | hu
        · have hdeg_eq : ∀ w ∈ f' u, G.degree w = G.degree u := fun w hw ↦ by
            rw [hf'v, Finset.mem_insert] at hw
            rcases hw with rfl | hw
            exacts [rfl, (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hextra_sub hw)).1).2]
          refine ⟨by simp [hf'v], ?_, ?_, ?_, ?_, ?_, ?_, fun h ↦ absurd h hdvd, fun _ ↦ hdeg_eq⟩
          · rw [hf'v, Finset.card_insert_of_notMem hv_not_extra, hextra_card]; omega
          · rw [Finset.sum_congr rfl hdeg_eq, Finset.sum_const, smul_eq_mul, hf'v,
              Finset.card_insert_of_notMem hv_not_extra, hextra_card]
            have : κ - 1 + 1 = κ := by omega
            rw [this]; exact dvd_mul_right κ _
          · rw [hf'v]; exact Finset.subset_union_right.trans hsub_acc
          · rw [hf'v, Finset.disjoint_insert_left]
            exact ⟨hv_not_acc, Finset.disjoint_left.mpr fun w hw hwa ↦
              (Finset.mem_sdiff.mp (hextra_sub hw)).2 (Finset.mem_union_right _ hwa)⟩
          · intro w hw
            rw [hf'v, Finset.mem_insert] at hw
            rcases hw with rfl | hw
            exacts [hv_not_used, fun hwu ↦ (Finset.mem_sdiff.mp (hextra_sub hw)).2
              (Finset.mem_union_left _ (Finset.mem_union_left _ hwu))]
          · rw [hf'v, Finset.disjoint_left]
            intro w hw hwz
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with ⟨rfl | hwe, hne⟩
            · exact hne rfl
            · exact (Finset.mem_sdiff.mp (hextra_sub hwe)).2
                (Finset.mem_union_left _ (Finset.mem_union_right _ hwz))
        · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hf_in u hu
          exact ⟨h1, h2, h3, h4, h5.mono_right Finset.subset_union_left, h6, h7, h8, h9⟩
      · rw [List.toFinset_cons, Finset.coe_insert, Set.pairwiseDisjoint_insert]
        refine ⟨hf_pw, fun u hu _ ↦ ?_⟩
        have hdisj := (hf_in u (List.mem_toFinset.mp (Finset.mem_coe.mp hu))).2.2.2.2.1
        rw [hf'v]; exact (hdisj.mono_right Finset.subset_union_right).symm

private lemma buildZetaMap_inl_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ κ : ℕ} (hΔ : 2 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hκ_le : κ ≤ Δ) (p : BlueprintPair G) (used : Finset V)
    (vs : List V) (hnd : vs.Nodup) (hsub : ∀ v ∈ vs, v ∈ p.zeta) (accUsed : Finset V)
    (hacc_deg : ∀ d : ℕ, #(accUsed.filter fun w ↦ G.degree w = d ∧ w ∉ p.zeta) ≤
      (#(p.zeta.filter fun w ↦ G.degree w = d) -
        #(vs.toFinset.filter fun w ↦ G.degree w = d)) * (κ - 1))
    (f : V → Finset V) (v_fail : V)
    (hres : buildZetaMap G κ p used vs accUsed f = Sum.inl v_fail) :
    v_fail ∈ p.zeta ∧ ¬ (κ ∣ G.degree v_fail) ∧
      #((Finset.univ.filter fun w ↦ G.degree w = G.degree v_fail) \ used) < 2 * Δ ^ 2 := by
  induction vs generalizing accUsed f with
  | nil => simp [buildZetaMap] at hres
  | cons v rest ih =>
    simp only [List.nodup_cons] at hnd
    have hv_zeta : v ∈ p.zeta := hsub v (by simp)
    have hrest_sub : ∀ u ∈ rest, u ∈ p.zeta := fun u hu ↦ hsub u (by simp [hu])
    by_cases hdvd : κ ∣ G.degree v
    · simp only [buildZetaMap, hdvd, ↓reduceIte] at hres
      apply ih hnd.2 hrest_sub (insert v accUsed) _ _ hres
      intro d
      have hfil : (insert v accUsed).filter (fun w ↦ G.degree w = d ∧ w ∉ p.zeta) =
          accUsed.filter (fun w ↦ G.degree w = d ∧ w ∉ p.zeta) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨by rintro ⟨rfl | hw, hd, hnz⟩; exacts [absurd hv_zeta hnz, ⟨hw, hd, hnz⟩],
          fun ⟨hw, hd, hnz⟩ ↦ ⟨Or.inr hw, hd, hnz⟩⟩
      rw [hfil]
      have hle_to : #(rest.toFinset.filter fun w ↦ G.degree w = d) ≤
          #((v :: rest).toFinset.filter fun w ↦ G.degree w = d) :=
        Finset.card_le_card (Finset.filter_subset_filter _
          fun x hx ↦ List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp hx)))
      exact (hacc_deg d).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hle_to _))
    · simp only [buildZetaMap, hdvd, ↓reduceIte] at hres
      split_ifs at hres with hcard
      · set pool := (Finset.univ.filter fun w ↦ G.degree w = G.degree v) \
          (used ∪ p.zeta ∪ accUsed)
        set extra := (Finset.exists_subset_card_eq hcard).choose
        have hextra_sub : extra ⊆ pool := (Finset.exists_subset_card_eq hcard).choose_spec.1
        have hextra_card : #extra = κ - 1 := (Finset.exists_subset_card_eq hcard).choose_spec.2
        apply ih hnd.2 hrest_sub (accUsed ∪ insert v extra) _ _ hres
        intro d
        by_cases hdv : G.degree v = d
        · have hsub_fil :
              (accUsed ∪ insert v extra).filter (fun w ↦ G.degree w = d ∧ w ∉ p.zeta) ⊆
                accUsed.filter (fun w ↦ G.degree w = d ∧ w ∉ p.zeta) ∪ extra := by
            intro w hw
            simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert] at hw ⊢
            rcases hw with ⟨hw | (rfl | hw), hd, hnz⟩
            exacts [Or.inl ⟨hw, hd, hnz⟩, absurd hv_zeta hnz, Or.inr hw]
          have hcard_lhs :
              #((accUsed ∪ insert v extra).filter (fun w ↦ G.degree w = d ∧ w ∉ p.zeta)) ≤
                #(accUsed.filter fun w ↦ G.degree w = d ∧ w ∉ p.zeta) + (κ - 1) :=
            (Finset.card_le_card hsub_fil).trans
              ((Finset.card_union_le _ _).trans_eq (by rw [hextra_card]))
          have hcons_fil : (v :: rest).toFinset.filter (fun w ↦ G.degree w = d) =
              insert v (rest.toFinset.filter fun w ↦ G.degree w = d) := by
            ext w; simp only [Finset.mem_filter, List.toFinset_cons, Finset.mem_insert,
              List.mem_toFinset]
            exact ⟨by rintro ⟨rfl | hw, hd⟩; exacts [Or.inl rfl, Or.inr ⟨hw, hd⟩],
              by rintro (rfl | ⟨hw, hd⟩); exacts [⟨Or.inl rfl, hdv⟩, ⟨Or.inr hw, hd⟩]⟩
          have hcons_card : #((v :: rest).toFinset.filter fun w ↦ G.degree w = d) =
              #(rest.toFinset.filter fun w ↦ G.degree w = d) + 1 := by
            rw [hcons_fil, Finset.card_insert_of_notMem (by simp [hnd.1])]
          have hcons_le : #((v :: rest).toFinset.filter fun w ↦ G.degree w = d) ≤
              #(p.zeta.filter fun w ↦ G.degree w = d) :=
            Finset.card_le_card (Finset.filter_subset_filter _
              fun w hw ↦ hsub w (List.mem_toFinset.mp hw))
          have hprev := hacc_deg d
          rw [hcons_card] at hprev hcons_le
          have hab : #(p.zeta.filter fun w ↦ G.degree w = d) -
                #(rest.toFinset.filter fun w ↦ G.degree w = d) =
              #(p.zeta.filter fun w ↦ G.degree w = d) -
                (#(rest.toFinset.filter fun w ↦ G.degree w = d) + 1) + 1 := by
            omega
          have hrhs_eq :
              (#(p.zeta.filter fun w ↦ G.degree w = d) -
                  #(rest.toFinset.filter fun w ↦ G.degree w = d)) * (κ - 1) =
                (#(p.zeta.filter fun w ↦ G.degree w = d) -
                  (#(rest.toFinset.filter fun w ↦ G.degree w = d) + 1)) * (κ - 1) + (κ - 1) := by
            rw [hab, Nat.add_mul, one_mul]
          linarith [hcard_lhs, hprev, hrhs_eq]
        · have hfil :
              (accUsed ∪ insert v extra).filter (fun w ↦ G.degree w = d ∧ w ∉ p.zeta) =
                accUsed.filter (fun w ↦ G.degree w = d ∧ w ∉ p.zeta) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_insert]
            constructor
            · rintro ⟨hw | (rfl | hw), hd, hnz⟩
              · exact ⟨hw, hd, hnz⟩
              · exact False.elim (hnz hv_zeta)
              · exact False.elim (hdv ((Finset.mem_filter.mp
                    (Finset.mem_sdiff.mp (hextra_sub hw)).1).2.symm.trans hd))
            · exact fun ⟨hw, hd, hnz⟩ ↦ ⟨Or.inl hw, hd, hnz⟩
          rw [hfil]
          have hle_to : #(rest.toFinset.filter fun w ↦ G.degree w = d) ≤
              #((v :: rest).toFinset.filter fun w ↦ G.degree w = d) :=
            Finset.card_le_card (Finset.filter_subset_filter _
              fun x hx ↦ List.mem_toFinset.mpr (List.mem_cons_of_mem v (List.mem_toFinset.mp hx)))
          exact (hacc_deg d).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hle_to _))
      · simp only [Sum.inl.injEq] at hres; subst hres
        refine ⟨hv_zeta, hdvd, ?_⟩
        set d := G.degree v
        set pool := (Finset.univ.filter fun w ↦ G.degree w = d) \ (used ∪ p.zeta ∪ accUsed)
        have hpool_lt : #pool < κ - 1 := Nat.lt_of_not_le hcard
        have hcons_ge : 1 ≤ #((v :: rest).toFinset.filter fun w ↦ G.degree w = d) :=
          Finset.card_pos.mpr ⟨v, by simp [d]⟩
        have hacc_le : #(accUsed.filter fun w ↦ G.degree w = d ∧ w ∉ p.zeta) ≤
            (#(p.zeta.filter fun w ↦ G.degree w = d) - 1) * (κ - 1) :=
          (hacc_deg d).trans (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left hcons_ge _))
        have hcover : (Finset.univ.filter fun w ↦ G.degree w = d) \ used ⊆
            pool ∪ (p.zeta.filter fun w ↦ G.degree w = d) ∪
              (accUsed.filter fun w ↦ G.degree w = d ∧ w ∉ p.zeta) := by
          intro w hw
          simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, pool] at hw ⊢
          by_cases hwz : w ∈ p.zeta
          · exact Or.inl (Or.inr ⟨hwz, hw.1⟩)
          · by_cases hwa : w ∈ accUsed
            · exact Or.inr ⟨hwa, hw.1, hwz⟩
            · exact Or.inl (Or.inl ⟨hw.1, by simp [hw.2, hwz, hwa]⟩)
        set s_d := #(p.zeta.filter fun w ↦ G.degree w = d)
        have hs_pos : 1 ≤ s_d := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv_zeta, rfl⟩⟩
        have hs_le : s_d ≤ 2 * Δ - 2 :=
          (Finset.card_le_card (Finset.filter_subset _ _)).trans
            (p.card_zeta_le_of_maxDegree hdeg)
        have hκ_ge2 : 2 ≤ κ := by omega
        have hcard_bound := (Finset.card_le_card hcover).trans
          ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
        have h1 : (κ - 2) + s_d + (s_d - 1) * (κ - 1) + 1 = s_d * κ := by
          zify [hs_pos, show 1 ≤ κ by omega, hκ_ge2]; ring
        have h3 : (2 * Δ - 2) * Δ + 2 * Δ = 2 * Δ ^ 2 := by zify [show 2 ≤ 2 * Δ by omega]; ring
        have h2 := Nat.mul_le_mul hs_le hκ_le
        omega

private structure GreedyState {V : Type*} (G : SimpleGraph V) where
  K : Finset (BlueprintPair G)
  rem : Finset (BlueprintPair G)
  discarded : Finset (BlueprintPair G)
  used : Finset V
  parts : Finset (Finset V)
  partMap : V → Finset V
  failVertex : BlueprintPair G → V

private noncomputable def runGreedy {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (κ : ℕ) (s : GreedyState G) : GreedyState G :=
  if h : s.rem.Nonempty then
    let p := h.choose
    match buildZetaMap G κ p s.used p.zeta.toList ∅ s.partMap with
    | Sum.inl v =>
      runGreedy G κ
        { K := s.K, rem := s.rem.erase p, discarded := insert p s.discarded, used := s.used,
          parts := s.parts, partMap := s.partMap, failVertex := Function.update s.failVertex p v }
    | Sum.inr (_accUsed, f') =>
      let newUsed := p.zeta.biUnion f'
      runGreedy G κ
        { K := insert p s.K, rem := (s.rem.erase p).filter fun q ↦ Disjoint q.vertices newUsed,
          discarded := s.discarded, used := s.used ∪ newUsed,
          parts := s.parts ∪ p.zeta.image f', partMap := f', failVertex := s.failVertex }
  else s
termination_by s.rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem h.choose_spec
  · exact (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem h.choose_spec)

private structure GreedyInv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (Δ κ : ℕ)
    (K'' : Finset (BlueprintPair G)) (s : GreedyState G) : Prop where
  K_sub : s.K ⊆ K''
  rem_sub : s.rem ⊆ K''
  dis_sub : s.discarded ⊆ K''
  disj_K_rem : Disjoint s.K s.rem
  disj_K_dis : Disjoint s.K s.discarded
  disj_rem_dis : Disjoint s.rem s.discarded
  card_acc : #K'' ≤ #s.rem + #s.discarded + 2 * Δ ^ 2 * #s.K
  used_eq : s.parts.biUnion id = s.used
  parts_pw : (s.parts : Set (Finset V)).PairwiseDisjoint id
  empty_notMem : ∅ ∉ s.parts
  parts_prop : ∀ π ∈ s.parts, #π ≤ κ ∧ κ ∣ ∑ w ∈ π, G.degree w
  parts_deg_or_singleton : ∀ π ∈ s.parts,
    (∃ v ∈ s.K.biUnion BlueprintPair.zeta, π = {v} ∧ κ ∣ G.degree v) ∨
      (∀ w ∈ π, ¬ (κ ∣ G.degree w))
  disj_used_rem : ∀ q ∈ s.rem, Disjoint s.used q.vertices
  zeta_prop : ∀ p ∈ s.K, ∀ u ∈ p.zeta,
    s.partMap u ∈ s.parts ∧ u ∈ s.partMap u ∧ #(s.partMap u) ≤ κ ∧
      ∀ q ∈ s.K, Disjoint (s.partMap u \ {u}) q.vertices
  fail_mem : ∀ p ∈ s.discarded, s.failVertex p ∈ p.zeta
  fail_bound : ∀ d ∈ Finset.Icc 1 Δ,
    (s.discarded.filter fun p ↦ G.degree (s.failVertex p) = d).Nonempty →
    ∃ S_d : Finset V, #S_d < 2 * Δ ^ 2 ∧
      (∀ p ∈ s.discarded.filter fun p ↦ G.degree (s.failVertex p) = d,
        s.failVertex p ∈ S_d) ∧
      ((Finset.univ.filter fun w ↦ G.degree w = d) \ s.used) ⊆ S_d

private lemma runGreedy_spec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ κ : ℕ}
    (hΔ : 2 ≤ Δ) (hdeg : G.maxDegree ≤ Δ) (hκ_pos : 1 ≤ κ) (hκ_le : κ ≤ Δ)
    (K'' : Finset (BlueprintPair G))
    (hK''_pw : (K'' : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hK''_dvd : ∀ p ∈ K'', κ ∣ p.type₁ ∧ κ ∣ p.type₂)
    (s : GreedyState G) (hs : GreedyInv G Δ κ K'' s) :
    (runGreedy G κ s).rem = ∅ ∧ GreedyInv G Δ κ K'' (runGreedy G κ s) := by
  unfold runGreedy
  split_ifs with hrem
  · dsimp only
    set p := hrem.choose
    have hp_rem : p ∈ s.rem := hrem.choose_spec
    have hp_K'' : p ∈ K'' := hs.rem_sub hp_rem
    have hp_not_K : p ∉ s.K := Finset.disjoint_right.mp hs.disj_K_rem hp_rem
    have hp_not_dis : p ∉ s.discarded := Finset.disjoint_left.mp hs.disj_rem_dis hp_rem
    have hp_iota_dvd : ∀ u ∈ p.iota, κ ∣ G.degree u := fun u hu ↦ by
      rcases (BlueprintPair.mem_iota p u).mp hu with rfl | rfl
      · exact BlueprintPair.type₁_def p ▸ (hK''_dvd p hp_K'').1
      · exact BlueprintPair.type₂_def p ▸ (hK''_dvd p hp_K'').2
    cases hmatch : buildZetaMap G κ p s.used p.zeta.toList ∅ s.partMap with
    | inl v =>
      dsimp only
      have hv_spec := buildZetaMap_inl_spec G hΔ hdeg hκ_le p s.used p.zeta.toList
        (Finset.nodup_toList p.zeta) (fun _ hw ↦ Finset.mem_toList.mp hw) ∅
        (fun d ↦ by simp) s.partMap v hmatch
      refine runGreedy_spec G hΔ hdeg hκ_pos hκ_le K'' hK''_pw hK''_dvd _ ?_
      refine
        { K_sub := hs.K_sub
          rem_sub := (Finset.erase_subset p s.rem).trans hs.rem_sub
          dis_sub := Finset.insert_subset_iff.mpr ⟨hp_K'', hs.dis_sub⟩
          disj_K_rem := hs.disj_K_rem.mono_right (Finset.erase_subset p s.rem)
          disj_K_dis := Finset.disjoint_insert_right.mpr ⟨hp_not_K, hs.disj_K_dis⟩
          disj_rem_dis := Finset.disjoint_insert_right.mpr
            ⟨Finset.notMem_erase p s.rem, hs.disj_rem_dis.mono_left (Finset.erase_subset p s.rem)⟩
          card_acc := by
            dsimp only
            have h1 := Finset.card_erase_add_one hp_rem
            have h2 := Finset.card_insert_of_notMem hp_not_dis
            have hacc := hs.card_acc
            omega
          used_eq := hs.used_eq
          parts_pw := hs.parts_pw
          empty_notMem := hs.empty_notMem
          parts_prop := hs.parts_prop
          parts_deg_or_singleton := hs.parts_deg_or_singleton
          disj_used_rem := fun q hq ↦ hs.disj_used_rem q (Finset.mem_of_mem_erase hq)
          zeta_prop := hs.zeta_prop
          fail_mem := fun q hq ↦ by
            dsimp only
            rcases Finset.mem_insert.mp hq with rfl | hq
            · simp [hv_spec.1]
            · have hne_qp : q ≠ p := fun h ↦ hp_not_dis (h ▸ hq)
              rw [Function.update_of_ne hne_qp]; exact hs.fail_mem q hq
          fail_bound := fun d hdI hne ↦ by
            dsimp only at hne ⊢
            by_cases hdv : G.degree v = d
            · by_cases hold_ne :
                  (s.discarded.filter fun q ↦ G.degree (s.failVertex q) = d).Nonempty
              · obtain ⟨S_d, hS_card, hS_mem, hS_avail⟩ := hs.fail_bound d hdI hold_ne
                refine ⟨S_d, hS_card, fun q hq ↦ ?_, hS_avail⟩
                simp only [Finset.mem_filter, Finset.mem_insert] at hq
                rcases hq with ⟨rfl | hq, hqd⟩
                · simp only [Function.update_self]
                  exact hS_avail (Finset.mem_sdiff.mpr ⟨by simp [hdv],
                    Finset.disjoint_right.mp (hs.disj_used_rem p hp_rem)
                      (p.zeta_subset_vertices hv_spec.1)⟩)
                · have hne_qp : q ≠ p := fun h ↦ hp_not_dis (h ▸ hq)
                  have hdeg_q : G.degree (Function.update s.failVertex p v q) =
                      G.degree (s.failVertex q) :=
                    congrArg (fun x : V ↦ G.degree x) (Function.update_of_ne hne_qp _ _)
                  rw [Function.update_of_ne hne_qp]
                  rw [hdeg_q] at hqd
                  exact hS_mem q (Finset.mem_filter.mpr ⟨hq, hqd⟩)
              · refine ⟨(Finset.univ.filter fun w ↦ G.degree w = d) \ s.used,
                  hdv ▸ hv_spec.2.2, fun q hq ↦ ?_, Subset.rfl⟩
                simp only [Finset.mem_filter, Finset.mem_insert] at hq
                rcases hq with ⟨rfl | hq, hqd⟩
                · simp only [Function.update_self]
                  exact Finset.mem_sdiff.mpr ⟨by simp [hdv],
                    Finset.disjoint_right.mp (hs.disj_used_rem p hp_rem)
                      (p.zeta_subset_vertices hv_spec.1)⟩
                · have hne_qp : q ≠ p := fun h ↦ hp_not_dis (h ▸ hq)
                  have hdeg_q : G.degree (Function.update s.failVertex p v q) =
                      G.degree (s.failVertex q) :=
                    congrArg (fun x : V ↦ G.degree x) (Function.update_of_ne hne_qp _ _)
                  rw [hdeg_q] at hqd
                  exact False.elim (hold_ne ⟨q, Finset.mem_filter.mpr ⟨hq, hqd⟩⟩)
            · obtain ⟨S_d, hS_card, hS_mem, hS_avail⟩ := hs.fail_bound d hdI <| by
                obtain ⟨q, hq⟩ := hne
                simp only [Finset.mem_filter, Finset.mem_insert] at hq
                rcases hq with ⟨rfl | hq, hqd⟩
                · have hdeg_p : G.degree (Function.update s.failVertex p v p) = G.degree v :=
                    congrArg (fun x : V ↦ G.degree x) (Function.update_self _ _ _)
                  rw [hdeg_p] at hqd
                  exact absurd hqd hdv
                · have hne_qp : q ≠ p := fun h ↦ hp_not_dis (h ▸ hq)
                  have hdeg_q : G.degree (Function.update s.failVertex p v q) =
                      G.degree (s.failVertex q) :=
                    congrArg (fun x : V ↦ G.degree x) (Function.update_of_ne hne_qp _ _)
                  rw [hdeg_q] at hqd
                  exact ⟨q, Finset.mem_filter.mpr ⟨hq, hqd⟩⟩
              refine ⟨S_d, hS_card, fun q hq ↦ ?_, hS_avail⟩
              simp only [Finset.mem_filter, Finset.mem_insert] at hq
              rcases hq with ⟨rfl | hq, hqd⟩
              · have hdeg_p : G.degree (Function.update s.failVertex p v p) = G.degree v :=
                  congrArg (fun x : V ↦ G.degree x) (Function.update_self _ _ _)
                rw [hdeg_p] at hqd
                exact absurd hqd hdv
              · have hne_qp : q ≠ p := fun h ↦ hp_not_dis (h ▸ hq)
                have hdeg_q : G.degree (Function.update s.failVertex p v q) =
                    G.degree (s.failVertex q) :=
                  congrArg (fun x : V ↦ G.degree x) (Function.update_of_ne hne_qp _ _)
                rw [Function.update_of_ne hne_qp]
                rw [hdeg_q] at hqd
                exact hS_mem q (Finset.mem_filter.mpr ⟨hq, hqd⟩) }
    | inr res =>
      rcases res with ⟨accUsed, f'⟩
      dsimp only
      obtain ⟨hf_out, hf_in, hf_pw⟩ := buildZetaMap_inr_spec G hκ_pos p s.used
        (hs.disj_used_rem p hp_rem) p.zeta.toList (Finset.nodup_toList p.zeta)
        (fun _ hw ↦ Finset.mem_toList.mp hw) ∅ (fun _ hw ↦ by simp at hw)
        (Finset.disjoint_empty_left _) s.partMap accUsed f' hmatch
      have hf_in_zeta : ∀ u ∈ p.zeta, u ∈ f' u ∧ #(f' u) ≤ κ ∧ κ ∣ ∑ w ∈ f' u, G.degree w ∧
          (∀ w ∈ f' u, w ∉ s.used) ∧ Disjoint (f' u \ {u}) p.zeta ∧
          (κ ∣ G.degree u → f' u = {u}) ∧
          (¬ (κ ∣ G.degree u) → ∀ w ∈ f' u, G.degree w = G.degree u) := fun u hu ↦ by
        obtain ⟨a, b, c, _, _, e, g, h, i⟩ := hf_in u (Finset.mem_toList.mpr hu)
        exact ⟨a, b, c, e, g, h, i⟩
      let newUsed := p.zeta.biUnion f'
      have hnewUsed_disj_sused : Disjoint s.used newUsed :=
        Finset.disjoint_right.mpr fun w hw ↦ by
          obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp hw
          exact (hf_in_zeta u hu).2.2.2.1 w hwu
      have hnew_parts_pw :
          ((p.zeta.image f' : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
        intro A hA B hB hne
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
        exact hf_pw (by simp [hu]) (by simp [hv]) (fun h ↦ hne (congrArg f' h))
      have hnew_extra_card : #(newUsed \ p.zeta) ≤ 2 * Δ ^ 2 - 1 := by
        have hsub_sdiff : newUsed \ p.zeta ⊆ p.zeta.biUnion fun u ↦ f' u \ {u} := fun w hw ↦ by
          obtain ⟨u, hu, hwu⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hw).1
          exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_sdiff.mpr
            ⟨hwu, fun hweq ↦ (Finset.mem_sdiff.mp hw).2 ((Finset.mem_singleton.mp hweq) ▸ hu)⟩⟩
        have hcard_each : ∀ u ∈ p.zeta, #(f' u \ {u}) ≤ κ - 1 := fun u hu ↦ by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr
            (Finset.singleton_subset_iff.mpr (hf_in_zeta u hu).1), Finset.card_singleton]
          have := (hf_in_zeta u hu).2.1; omega
        calc
          #(newUsed \ p.zeta) ≤ #(p.zeta.biUnion fun u ↦ f' u \ {u}) :=
            Finset.card_le_card hsub_sdiff
          _ ≤ ∑ u ∈ p.zeta, #(f' u \ {u}) := Finset.card_biUnion_le
          _ ≤ ∑ _u ∈ p.zeta, (κ - 1) := Finset.sum_le_sum hcard_each
          _ = #p.zeta * (κ - 1) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ (2 * Δ - 2) * (Δ - 1) :=
            Nat.mul_le_mul (p.card_zeta_le_of_maxDegree hdeg) (Nat.sub_le_sub_right hκ_le 1)
          _ ≤ 2 * Δ ^ 2 - 1 := by
            have : 1 ≤ 2 * Δ ^ 2 := by nlinarith
            zify [show 2 ≤ 2 * Δ by omega, show 1 ≤ Δ by omega, this]; nlinarith
      refine runGreedy_spec G hΔ hdeg hκ_pos hκ_le K'' hK''_pw hK''_dvd _ ?_
      refine
        { K_sub := Finset.insert_subset_iff.mpr ⟨hp_K'', hs.K_sub⟩
          rem_sub := ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _)).trans hs.rem_sub
          dis_sub := hs.dis_sub
          disj_K_rem := Finset.disjoint_insert_left.mpr
            ⟨fun hm ↦ Finset.notMem_erase p s.rem (Finset.mem_filter.mp hm).1,
              hs.disj_K_rem.mono_right
                ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))⟩
          disj_K_dis := Finset.disjoint_insert_left.mpr ⟨hp_not_dis, hs.disj_K_dis⟩
          disj_rem_dis := hs.disj_rem_dis.mono_left
            ((Finset.filter_subset _ _).trans (Finset.erase_subset _ _))
          card_acc := by
            dsimp only
            classical
            let killed := (s.rem.erase p).filter fun q ↦ ¬ Disjoint q.vertices newUsed
            have hkilled_split :
                #((s.rem.erase p).filter fun q ↦ Disjoint q.vertices newUsed) + #killed =
                  #(s.rem.erase p) :=
              Finset.card_filter_add_card_filter_not _
            have hkilled_le : #killed ≤ #(newUsed \ p.zeta) := by
              have hex : ∀ q ∈ killed, ∃ w ∈ newUsed \ p.zeta, w ∈ q.vertices := fun q hq ↦ by
                obtain ⟨w, hwq, hwn⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hq).2
                refine ⟨w, Finset.mem_sdiff.mpr ⟨hwn, fun hwz ↦ ?_⟩, hwq⟩
                have hq_K'' := hs.rem_sub (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1)
                have hne_qp : q ≠ p :=
                  fun h ↦ Finset.notMem_erase p s.rem (h ▸ (Finset.mem_filter.mp hq).1)
                exact Finset.disjoint_left.mp
                  ((BlueprintPair.nonOverlapping_iff _ _).mp (hK''_pw hq_K'' hp_K'' hne_qp))
                  hwq (p.zeta_subset_vertices hwz)
              let wit : BlueprintPair G → V := fun q ↦
                if hq : q ∈ killed then (hex q hq).choose else p.fst.freeVertex
              have hwit_new : ∀ q ∈ killed, wit q ∈ newUsed \ p.zeta := fun q hq ↦ by
                dsimp only [wit]; split_ifs; exact (hex q hq).choose_spec.1
              have hwit_q : ∀ q ∈ killed, wit q ∈ q.vertices := fun q hq ↦ by
                dsimp only [wit]; split_ifs; exact (hex q hq).choose_spec.2
              have hinj : Set.InjOn wit killed := fun q₁ hq₁ q₂ hq₂ heq ↦ by
                by_contra hne
                have hdisj := (BlueprintPair.nonOverlapping_iff _ _).mp (hK''_pw
                  (hs.rem_sub (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq₁).1))
                  (hs.rem_sub (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq₂).1)) hne)
                exact Finset.disjoint_left.mp hdisj (hwit_q q₁ hq₁) (heq ▸ hwit_q q₂ hq₂)
              exact (Finset.card_image_of_injOn hinj).symm.trans_le
                (Finset.card_le_card (Finset.image_subset_iff.mpr hwit_new))
            have hrem_erase := Finset.card_erase_add_one hp_rem
            have hK_ins := Finset.card_insert_of_notMem hp_not_K
            have hacc := hs.card_acc
            dsimp only [newUsed] at hkilled_split
            have hpos_d2 : 1 ≤ 2 * Δ ^ 2 := by nlinarith
            have hkilled_bound : #killed + 1 ≤ 2 * Δ ^ 2 := by omega
            rw [hK_ins, Nat.mul_add, Nat.mul_one]
            omega
          used_eq := by
            dsimp only
            rw [Finset.union_biUnion, hs.used_eq]
            congr 1; ext v; simp
          parts_pw := by
            dsimp only; rw [Finset.coe_union]
            refine hs.parts_pw.union hnew_parts_pw fun π₁ hπ₁ π₂ hπ₂ _ ↦ ?_
            obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hπ₂
            exact hnewUsed_disj_sused.mono (hs.used_eq ▸ Finset.subset_biUnion_of_mem id hπ₁)
              (Finset.subset_biUnion_of_mem f' hu)
          empty_notMem := by
            dsimp only; rw [Finset.mem_union, not_or]
            refine ⟨hs.empty_notMem, fun hmem ↦ ?_⟩
            obtain ⟨u, hu, heq⟩ := Finset.mem_image.mp hmem
            have hum := (hf_in_zeta u hu).1; rw [heq] at hum; simp at hum
          parts_prop := fun π hπ ↦ by
            rcases Finset.mem_union.mp hπ with hπ | hπ
            · exact hs.parts_prop π hπ
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hπ
              exact ⟨(hf_in_zeta u hu).2.1, (hf_in_zeta u hu).2.2.1⟩
          parts_deg_or_singleton := fun π hπ ↦ by
            rcases Finset.mem_union.mp hπ with hπ | hπ
            · rcases hs.parts_deg_or_singleton π hπ with ⟨v, hv, hπeq⟩ | hndvd
              · obtain ⟨q, hq, hqv⟩ := Finset.mem_biUnion.mp hv
                exact Or.inl ⟨v, Finset.mem_biUnion.mpr
                  ⟨q, Finset.mem_insert_of_mem hq, hqv⟩, hπeq⟩
              · exact Or.inr hndvd
            · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hπ
              by_cases hdu : κ ∣ G.degree u
              · exact Or.inl ⟨u, Finset.mem_biUnion.mpr ⟨p, Finset.mem_insert_self _ _, hu⟩,
                  (hf_in_zeta u hu).2.2.2.2.2.1 hdu, hdu⟩
              · exact Or.inr fun w hw ↦ (hf_in_zeta u hu).2.2.2.2.2.2 hdu w hw ▸ hdu
          disj_used_rem := fun q hq ↦ Finset.disjoint_union_left.mpr
            ⟨hs.disj_used_rem q (Finset.mem_of_mem_erase (Finset.mem_filter.mp hq).1),
              (Finset.mem_filter.mp hq).2.symm⟩
          zeta_prop := fun q hq u hu ↦ by
            dsimp only
            rcases Finset.mem_insert.mp hq with rfl | hq
            · refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu),
                (hf_in_zeta u hu).1, (hf_in_zeta u hu).2.1, fun r hr ↦ ?_⟩
              rcases Finset.mem_insert.mp hr with rfl | hr
              · rw [BlueprintPair.vertices_eq_iota_union_zeta, Finset.disjoint_union_right]
                refine ⟨?_, (hf_in_zeta u hu).2.2.2.2.1⟩
                by_cases hdu : κ ∣ G.degree u
                · rw [(hf_in_zeta u hu).2.2.2.2.2.1 hdu, Finset.sdiff_self]
                  exact Finset.disjoint_empty_left _
                · exact Finset.disjoint_left.mpr fun w hw hwi ↦ hdu
                    ((hf_in_zeta u hu).2.2.2.2.2.2 hdu w (Finset.mem_sdiff.mp hw).1 ▸
                      hp_iota_dvd w hwi)
              · rw [BlueprintPair.vertices_eq_iota_union_zeta, Finset.disjoint_union_right]
                constructor
                · by_cases hdu : κ ∣ G.degree u
                  · rw [(hf_in_zeta u hu).2.2.2.2.2.1 hdu, Finset.sdiff_self]
                    exact Finset.disjoint_empty_left _
                  · refine Finset.disjoint_left.mpr fun w hw hwi ↦ hdu ?_
                    have hdw := (hf_in_zeta u hu).2.2.2.2.2.2 hdu w (Finset.mem_sdiff.mp hw).1
                    rw [← hdw]
                    rcases (BlueprintPair.mem_iota r w).mp hwi with rfl | rfl
                    · exact BlueprintPair.type₁_def r ▸ (hK''_dvd r (hs.K_sub hr)).1
                    · exact BlueprintPair.type₂_def r ▸ (hK''_dvd r (hs.K_sub hr)).2
                · refine Finset.disjoint_left.mpr fun w hw hwr ↦
                    (hf_in_zeta u hu).2.2.2.1 w (Finset.mem_sdiff.mp hw).1 ?_
                  obtain ⟨hpart, hmem_part, _⟩ := hs.zeta_prop r hr w hwr
                  exact hs.used_eq ▸ Finset.mem_biUnion.mpr ⟨s.partMap w, hpart, hmem_part⟩
            · have hne_qp : q ≠ p := fun h ↦ hp_not_K (h ▸ hq)
              have hu_not_pz : u ∉ p.zeta := fun huz ↦
                Finset.disjoint_left.mp
                  ((BlueprintPair.nonOverlapping_iff _ _).mp
                    (hK''_pw (hs.K_sub hq) hp_K'' hne_qp))
                  (q.zeta_subset_vertices hu) (p.zeta_subset_vertices huz)
              rw [hf_out u (by simpa using hu_not_pz)]
              obtain ⟨h1, h2, h3, h4⟩ := hs.zeta_prop q hq u hu
              refine ⟨Finset.mem_union_left _ h1, h2, h3, fun r hr ↦ ?_⟩
              rcases Finset.mem_insert.mp hr with rfl | hr
              · exact (hs.disj_used_rem p hp_rem).mono_left fun w hw ↦ hs.used_eq ▸
                  Finset.mem_biUnion.mpr ⟨s.partMap u, h1, (Finset.mem_sdiff.mp hw).1⟩
              · exact h4 r hr
          fail_mem := hs.fail_mem
          fail_bound := fun d hdI hne ↦ by
            dsimp only at hne ⊢
            obtain ⟨S_d, hS_card, hS_mem, hS_avail⟩ := hs.fail_bound d hdI hne
            exact ⟨S_d, hS_card, hS_mem, fun w hw ↦ hS_avail (Finset.mem_sdiff.mpr
              ⟨(Finset.mem_sdiff.mp hw).1, fun hwu ↦
                (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_left _ hwu)⟩)⟩ }
  · exact ⟨Finset.not_nonempty_iff_eq_empty.mp hrem, hs⟩
termination_by s.rem.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem hrem.choose_spec
  · exact (Finset.card_filter_le _ _).trans_lt (Finset.card_erase_lt_of_mem hrem.choose_spec)

/-- Runs the greedy construction on a pairwise non-overlapping pool `K''` of blueprint pairs
whose endpoints have degree-gcd `κ'`, returning a subpool `K ⊆ K''` and a partial partition
`parts` covering `used` (`\label{K_partition}`). -/
theorem exists_greedy_blueprint_pool {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {Δ κ' κ : ℕ}
    (hΔ : 2 ≤ Δ) (hdeg : G.maxDegree ≤ Δ)
    (hκ_pos : 1 ≤ κ) (hκ_le : κ ≤ Δ) (hκ_dvd : κ ∣ κ')
    (K'' : Finset (BlueprintPair G))
    (hK''_pw : (K'' : Set (BlueprintPair G)).Pairwise BlueprintPair.NonOverlapping)
    (hK''_gcd : ∀ p ∈ K'', Nat.gcd p.type₁ p.type₂ = κ') :
    ∃ (K : Finset (BlueprintPair G)) (used : Finset V) (parts : Finset (Finset V))
        (partMap : V → Finset V),
      K ⊆ K'' ∧
      #K'' ≤ 2 * Δ ^ 3 + 2 * Δ ^ 2 * #K ∧
      parts.biUnion id = used ∧
      (parts : Set (Finset V)).PairwiseDisjoint id ∧
      ∅ ∉ parts ∧
      (∀ π ∈ parts, #π ≤ κ ∧ κ ∣ ∑ w ∈ π, G.degree w) ∧
      (∀ π ∈ parts,
        (∃ v ∈ K.biUnion BlueprintPair.zeta, π = {v} ∧ κ ∣ G.degree v) ∨
          (∀ w ∈ π, ¬ (κ ∣ G.degree w))) ∧
      (∀ p ∈ K, ∀ u ∈ p.zeta,
        partMap u ∈ parts ∧ u ∈ partMap u ∧ #(partMap u) ≤ κ ∧
          ∀ q ∈ K, Disjoint (partMap u \ {u}) q.vertices) := by
  have hK''_dvd : ∀ p ∈ K'', κ ∣ p.type₁ ∧ κ ∣ p.type₂ := fun p hp ↦
    ⟨hκ_dvd.trans (hK''_gcd p hp ▸ Nat.gcd_dvd_left _ _),
      hκ_dvd.trans (hK''_gcd p hp ▸ Nat.gcd_dvd_right _ _)⟩
  let s₀ : GreedyState G :=
    ⟨∅, K'', ∅, ∅, ∅, fun _ ↦ ∅, fun p ↦ p.fst.freeVertex⟩
  have hs₀ : GreedyInv G Δ κ K'' s₀ :=
    ⟨Finset.empty_subset _, Subset.rfl, Finset.empty_subset _, Finset.disjoint_empty_left _,
      Finset.disjoint_empty_left _, Finset.disjoint_empty_right _, by simp [s₀], by simp [s₀],
      by simp [s₀], by simp [s₀], fun _ h ↦ by simp [s₀] at h, fun _ h ↦ by simp [s₀] at h,
      fun _ _ ↦ Finset.disjoint_empty_left _, fun _ h ↦ by simp [s₀] at h,
      fun _ h ↦ by simp [s₀] at h, fun _ _ h ↦ by simp [s₀] at h⟩
  obtain ⟨hrem_empty, hinv⟩ :=
    runGreedy_spec G hΔ hdeg hκ_pos hκ_le K'' hK''_pw hK''_dvd s₀ hs₀
  set s := runGreedy G κ s₀
  have hdis_card : #s.discarded ≤ 2 * Δ ^ 3 := by
    have hcover : s.discarded ⊆ (Finset.Icc 1 Δ).biUnion fun d ↦
        s.discarded.filter fun p ↦ G.degree (s.failVertex p) = d := fun p hp ↦ by
      have hpos : 0 < G.degree (s.failVertex p) := by
        rcases ((BlueprintPair.mem_zeta p _).mp (hinv.fail_mem p hp)).1 with h1 | h2
        exacts [h1.degree_pos_right, h2.degree_pos_right]
      exact Finset.mem_biUnion.mpr ⟨G.degree (s.failVertex p),
        Finset.mem_Icc.mpr ⟨hpos, (G.degree_le_maxDegree _).trans hdeg⟩,
        Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
    have hdeg_le : ∀ d ∈ Finset.Icc 1 Δ,
        #(s.discarded.filter fun p ↦ G.degree (s.failVertex p) = d) ≤ 2 * Δ ^ 2 := fun d hd ↦ by
      by_cases hne : (s.discarded.filter fun p ↦ G.degree (s.failVertex p) = d).Nonempty
      · obtain ⟨S_d, hS_card, hS_mem, _⟩ := hinv.fail_bound d hd hne
        have hinj : Set.InjOn s.failVertex
            (s.discarded.filter fun p ↦ G.degree (s.failVertex p) = d) := by
          intro p₁ hp₁ p₂ hp₂ heq; by_contra hne_p
          exact Finset.disjoint_left.mp
            ((BlueprintPair.nonOverlapping_iff _ _).mp
              (hK''_pw (hinv.dis_sub (Finset.mem_filter.mp hp₁).1)
                (hinv.dis_sub (Finset.mem_filter.mp hp₂).1) hne_p))
            (p₁.zeta_subset_vertices (hinv.fail_mem p₁ (Finset.mem_filter.mp hp₁).1))
            (heq ▸ p₂.zeta_subset_vertices (hinv.fail_mem p₂ (Finset.mem_filter.mp hp₂).1))
        exact (Finset.card_image_of_injOn hinj).symm.trans_le
          ((Finset.card_le_card (Finset.image_subset_iff.mpr hS_mem)).trans hS_card.le)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
    calc
      #s.discarded ≤ #((Finset.Icc 1 Δ).biUnion fun d ↦
          s.discarded.filter fun p ↦ G.degree (s.failVertex p) = d) := Finset.card_le_card hcover
      _ ≤ ∑ d ∈ Finset.Icc 1 Δ,
          #(s.discarded.filter fun p ↦ G.degree (s.failVertex p) = d) := Finset.card_biUnion_le
      _ ≤ ∑ _d ∈ Finset.Icc 1 Δ, 2 * Δ ^ 2 := Finset.sum_le_sum hdeg_le
      _ = 2 * Δ ^ 3 := by simp [Finset.sum_const, Nat.card_Icc]; ring
  have hK''_bound : #K'' ≤ 2 * Δ ^ 3 + 2 * Δ ^ 2 * #s.K := by
    have hacc := hinv.card_acc
    rw [hrem_empty, Finset.card_empty, zero_add] at hacc
    omega
  exact ⟨s.K, s.used, s.parts, s.partMap, hinv.K_sub, hK''_bound, hinv.used_eq, hinv.parts_pw,
    hinv.empty_notMem, hinv.parts_prop, hinv.parts_deg_or_singleton, hinv.zeta_prop⟩

end Papers.arxiv_2512_17790
