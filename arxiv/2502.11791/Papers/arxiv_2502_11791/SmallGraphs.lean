module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annachiara Korchmaros, Peter F. Stadler,
   "Forbidden configurations and dominating bicliques in undirected 2-quasi best match graphs",
   arXiv:2502.11791, https://arxiv.org/abs/2502.11791. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11791.QuasiBestMatch

/-!
# Classification of Small 2qBMGs on $P_4$, $C_4$, and $P_5$

Formalizes Propositions 3.6, 3.7, and 3.8 (`\label{prop:P5}`, and
`\label{thm:C4-cases}`) of Korchmaros and Stadler, *Forbidden configurations and dominating
bicliques in undirected 2-quasi best match graphs* (`arXiv:2502.11791`), in Lean with standard
axioms:

1. **Classification on `P_4`**:
   constructs the four pairwise non-isomorphic `2qBMG`s `p4QBMG` (indexed by `Fin 4`) on `Fin 4`
   with inclusive underlying simple graph `pathGraph 4` (from Figure 3(b)), and proves that every
   `2qBMG` with underlying graph isomorphic to `pathGraph 4` is isomorphic to a unique `p4QBMG k`.
2. **Classification on `C_4`**:
   constructs the ten pairwise non-isomorphic `2qBMG`s `c4QBMG` (indexed by `Fin 10`) on `Fin 4`
   with inclusive underlying simple graph `cycleGraph 4` (cf. Figure 3(a) and `Errata`), and
   proves that every `2qBMG` with underlying graph isomorphic to `cycleGraph 4` is isomorphic to a
   unique `c4QBMG k`.
3. **Classification on `P_5`**:
   constructs the six pairwise non-isomorphic `2qBMG`s `p5QBMG` (indexed by `Fin 6`) on `Fin 5`
   with inclusive underlying simple graph `pathGraph 5` (from Figure 2(a)), and proves that every
   `2qBMG` with underlying graph isomorphic to `pathGraph 5` is isomorphic to a unique `p5QBMG k`.

## Main declarations

- `p4QBMG`, `isTwoQBMG_p4QBMG`, `p4QBMG_toSimpleGraph`,
  `p4QBMG_not_iso_of_ne`, `existsUnique_iso_p4QBMG_of_isTwoQBMG_pathGraph_four`,
  `existsUnique_iso_p4QBMG_of_iso`
- `c4QBMG`, `isTwoQBMG_c4QBMG`, `c4QBMG_toSimpleGraph`,
  `c4QBMG_not_iso_of_ne`, `existsUnique_iso_c4QBMG_of_isTwoQBMG_cycleGraph_four`,
  `existsUnique_iso_c4QBMG_of_iso`
- `p5QBMG`, `isTwoQBMG_p5QBMG`, `p5QBMG_toSimpleGraph`,
  `p5QBMG_not_iso_of_ne`, `existsUnique_iso_p5QBMG_of_isTwoQBMG_pathGraph_five`,
  `existsUnique_iso_p5QBMG_of_iso`

## Source correspondence

- `\label{prop:P5}` (Figure `fig:p5`(a)): `p5QBMG` and
  `existsUnique_iso_p5QBMG_of_isTwoQBMG_pathGraph_five`.
- `\label{thm:P4-cases}` (Figure `fig:c4`(b)): `p4QBMG` and
  `existsUnique_iso_p4QBMG_of_isTwoQBMG_pathGraph_four`.
- `\label{thm:C4-cases}` (Figure `fig:c4`(a)): `c4QBMG` and
  `existsUnique_iso_c4QBMG_of_isTwoQBMG_cycleGraph_four`.
-/

@[expose] public section

namespace Papers.arxiv_2502_11791

/-! ### 1. Computable Criteria, Degree-Pair Invariants, and Edge-State Encodings -/

section FiniteCriteria

private def isProperTwoColoringBool {n : ℕ} (D : Digraph (Fin n)) (σ : Fin n → Bool)
    [DecidableRel D.Adj] : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    if D.Adj u v then σ u != σ v else true

private lemma isProperTwoColoringBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n))
    (σ : Fin n → Bool) [DecidableRel D.Adj] :
    isProperTwoColoringBool D σ = true ↔ IsProperTwoColoring D σ := by
  simp only [isProperTwoColoringBool, List.all_eq_true, List.mem_finRange, true_implies,
    isProperTwoColoring_iff]
  refine ⟨fun h u v huv ↦ ?_, fun h u v ↦ ?_⟩
  · have h1 := h u v
    simp only [huv, ↓reduceIte, bne_iff_ne] at h1
    exact h1
  · split_ifs with huv
    · exact bne_iff_ne.mpr (h huv)
    · rfl

private def isN1FreeBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun t ↦
    if D.Adj u t && u != t then
      (List.finRange n).all fun w ↦
        if D.Adj t w && t != w && u != w then
          (List.finRange n).all fun v ↦
            !(decide (D.Adj v w) && (u != v) && (t != v) && (w != v) &&
              !decide (D.Adj u v) && !decide (D.Adj v u))
        else true
    else true

private lemma isN1FreeBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (hloop : D.IsLoopless) :
    isN1FreeBool D = true ↔ IsN1Free D := by
  rw [isN1Free_iff_not_hasN1Config_of_isLoopless hloop]
  simp only [isN1FreeBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h u t w v
    rw [hasN1Config_iff]
    rintro ⟨hnodup, huv, hvu, hut, hvw, htw⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true] at hnodup
    have h1 := h u t
    have hut_cond : (decide (D.Adj u t) && u != t) = true := by
      simp [hut, hnodup.1.1]
    simp only [hut_cond, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h1
    have h2 := h1 w
    have htw_cond : (decide (D.Adj t w) && t != w && u != w) = true := by
      simp [htw, hnodup.2.1.1, hnodup.1.2.1]
    simp only [htw_cond, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h2
    have h3 := h2 v
    have h_uv : (u != v) = true := bne_iff_ne.mpr hnodup.1.2.2
    have h_tv : (t != v) = true := bne_iff_ne.mpr hnodup.2.1.2
    have h_wv : (w != v) = true := bne_iff_ne.mpr hnodup.2.2.1
    simp only [hvw, decide_true, h_uv, h_tv, h_wv, huv, decide_false, Bool.not_false, hvu] at h3
    simp at h3
  · intro h u t
    split_ifs with h1
    · rw [List.all_eq_true]; intro w _
      split_ifs with h2
      · rw [List.all_eq_true]; intro v _
        rw [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.and_eq_false_iff,
          Bool.and_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
        by_contra hcon
        simp only [not_or, Bool.not_eq_false, Bool.not_eq_true', decide_eq_false_iff_not,
          bne_iff_ne, ne_eq] at hcon
        rcases hcon with ⟨⟨⟨⟨⟨hvw_d, huv⟩, htv⟩, hwv⟩, hnuv⟩, hnvu⟩
        have hvw : D.Adj v w := of_not_not hvw_d
        simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h1 h2
        have hnodup : [u, t, w, v].Nodup := by
          simp [h1.2, h2.2, huv, h2.1.2, htv, hwv]
        exact h u t w v (hasN1Config_iff.mpr ⟨hnodup, hnuv, hnvu, h1.1, hvw, h2.1.1⟩)
      · rfl
    · rfl

private def isBiTransitiveBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    if D.Adj u v then
      (List.finRange n).all fun w ↦
        if D.Adj v w then
          (List.finRange n).all fun t ↦ if D.Adj w t then decide (D.Adj u t) else true
        else true
    else true

private lemma isBiTransitiveBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] :
    isBiTransitiveBool D = true ↔ IsBiTransitive D := by
  rw [isBiTransitive_iff]
  simp only [isBiTransitiveBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h u v w t huv hvw hwt
    have h1 := h u v
    simp only [huv, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h1
    have h2 := h1 w
    simp only [hvw, ↓reduceIte, List.all_eq_true, List.mem_finRange, true_implies] at h2
    have h3 := h2 t
    simp only [hwt, ↓reduceIte, decide_eq_true_eq] at h3
    exact h3
  · intro h u v
    split_ifs with huv
    · rw [List.all_eq_true]; intro w _
      split_ifs with hvw
      · rw [List.all_eq_true]; intro t _
        split_ifs with hwt
        · exact decide_eq_true (h huv hvw hwt)
        · rfl
      · rfl
    · rfl

private def hasNestedOutNeighborsBool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    if u != v && (List.finRange n).any fun w ↦ decide (D.Adj u w && D.Adj v w) then
      (List.finRange n).all (fun z ↦ !decide (D.Adj u z) || decide (D.Adj v z)) ||
        (List.finRange n).all (fun z ↦ !decide (D.Adj v z) || decide (D.Adj u z))
    else true

private lemma hasNestedOutNeighborsBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n))
    [DecidableRel D.Adj] :
    hasNestedOutNeighborsBool D = true ↔ HasNestedOutNeighbors D := by
  rw [hasNestedOutNeighbors_def]
  simp only [hasNestedOutNeighborsBool, List.all_eq_true, List.mem_finRange, true_implies]
  constructor
  · intro h u v huv ⟨w, hw1, hw2⟩
    have h1 := h u v
    have hcond : (u != v && (List.finRange n).any fun w ↦ decide (D.Adj u w && D.Adj v w)) =
        true := by
      simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange,
        decide_eq_true_eq, true_and]
      exact ⟨huv, w, hw1, hw2⟩
    simp only [hcond, ↓reduceIte, Bool.or_eq_true, List.all_eq_true, List.mem_finRange,
      Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, true_implies] at h1
    rcases h1 with hsub | hsub
    · exact .inl fun z hz ↦ (hsub z).resolve_left (not_not.mpr hz)
    · exact .inr fun z hz ↦ (hsub z).resolve_left (not_not.mpr hz)
  · intro h u v
    split_ifs with hcond
    · simp only [Bool.and_eq_true, bne_iff_ne, List.any_eq_true, List.mem_finRange,
        decide_eq_true_eq, true_and] at hcond
      obtain ⟨huv, w, hw1, hw2⟩ := hcond
      simp only [Bool.or_eq_true, List.all_eq_true, List.mem_finRange, Bool.not_eq_true',
        decide_eq_false_iff_not, decide_eq_true_eq, true_implies]
      rcases h huv ⟨w, hw1, hw2⟩ with hsub | hsub
      · left; intro z
        by_cases hz : D.Adj u z
        · exact .inr (hsub hz)
        · exact .inl hz
      · right; intro z
        by_cases hz : D.Adj v z
        · exact .inr (hsub hz)
        · exact .inl hz
    · rfl

private lemma isTwoQBMG_of_checks {n : ℕ} (hpos : 0 < n) (D : Digraph (Fin n)) (σ : Fin n → Bool)
    [DecidableRel D.Adj]
    (hc : isProperTwoColoringBool D σ = true)
    (hn1 : isN1FreeBool D = true)
    (hn2 : isBiTransitiveBool D = true)
    (hn3 : hasNestedOutNeighborsBool D = true) : IsTwoQBMG D := by
  have : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have hσ := (isProperTwoColoringBool_eq_true_iff D σ).mp hc
  exact isTwoQBMG_iff.mpr ⟨⟨σ, hσ⟩,
    (isN1FreeBool_eq_true_iff D hσ.isLoopless).mp hn1,
    (isBiTransitiveBool_eq_true_iff D).mp hn2,
    (hasNestedOutNeighborsBool_eq_true_iff D).mp hn3⟩

private def degPairCount {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj]
    (a b : ℕ) : ℕ :=
  (List.finRange n).countP fun v ↦
    (List.finRange n).countP (fun w ↦ decide (D.Adj v w)) == a &&
    (List.finRange n).countP (fun w ↦ decide (D.Adj w v)) == b

private lemma countP_finRange_eq_card_filter {n : ℕ} (p : Fin n → Bool) :
    (List.finRange n).countP p = (Finset.univ.filter fun x : Fin n ↦ p x = true).card := by
  rw [List.countP_eq_length_filter]
  have hnodup : ((List.finRange n).filter p).Nodup := (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnodup]
  congr 1
  ext x
  simp

private lemma outDegBool_eq {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (v : Fin n) :
    (List.finRange n).countP (fun w ↦ decide (D.Adj v w)) = D.outDegree v := by
  classical
  rw [countP_finRange_eq_card_filter, D.outDegree_eq_card_filter]
  congr 1

private lemma inDegBool_eq {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] (v : Fin n) :
    (List.finRange n).countP (fun w ↦ decide (D.Adj w v)) = D.inDegree v := by
  classical
  rw [countP_finRange_eq_card_filter, D.inDegree_eq_card_filter]
  congr 1

private lemma degPairCount_iso_eq {n : ℕ} {D E : Digraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel E.Adj] (φ : D.Iso E) (a b : ℕ) :
    degPairCount E a b = degPairCount D a b := by
  classical
  dsimp only [degPairCount]
  simp_rw [outDegBool_eq, inDegBool_eq, countP_finRange_eq_card_filter]
  refine Finset.card_bij (fun w _ ↦ φ.symm w) (fun w hw ↦ ?_)
    (fun _ _ _ _ h ↦ φ.symm.injective h) (fun v hv ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      at hw ⊢
    rw [← φ.outDegree_eq (φ.symm w), ← φ.inDegree_eq (φ.symm w), φ.apply_symm_apply]
    exact hw
  · refine ⟨φ v, ?_, φ.symm_apply_apply v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, beq_iff_eq]
      at hv ⊢
    rw [φ.outDegree_eq v, φ.inDegree_eq v]
    exact hv

private def hasPath3Bool {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] : Bool :=
  (List.finRange n).any fun u ↦ (List.finRange n).any fun v ↦
    if D.Adj u v then
      (List.finRange n).any fun w ↦
        if D.Adj v w then (List.finRange n).any fun t ↦ decide (D.Adj w t) else false
    else false

private lemma hasPath3Bool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) [DecidableRel D.Adj] :
    hasPath3Bool D = true ↔ ∃ u v w t : Fin n, D.Adj u v ∧ D.Adj v w ∧ D.Adj w t := by
  simp only [hasPath3Bool, List.any_eq_true, List.mem_finRange, true_and]
  constructor
  · rintro ⟨u, v, h1⟩
    by_cases huv : D.Adj u v
    · simp only [huv, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and] at h1
      rcases h1 with ⟨w, h2⟩
      by_cases hvw : D.Adj v w
      · simp only [hvw, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and,
          decide_eq_true_eq] at h2
        rcases h2 with ⟨t, hwt⟩
        exact ⟨u, v, w, t, huv, hvw, hwt⟩
      · simp [hvw] at h2
    · simp [huv] at h1
  · rintro ⟨u, v, w, t, huv, hvw, hwt⟩
    refine ⟨u, v, ?_⟩
    simp only [huv, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and]
    refine ⟨w, ?_⟩
    simp only [hvw, ↓reduceIte, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨t, hwt⟩

private lemma hasPath3Bool_iso_eq {n : ℕ} {D E : Digraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel E.Adj] (φ : D.Iso E) :
    hasPath3Bool D = hasPath3Bool E := by
  refine Bool.eq_iff_iff.mpr ?_
  rw [hasPath3Bool_eq_true_iff, hasPath3Bool_eq_true_iff]
  constructor
  · rintro ⟨u, v, w, t, huv, hvw, hwt⟩
    exact ⟨φ u, φ v, φ w, φ t, φ.map_rel_iff.mpr huv, φ.map_rel_iff.mpr hvw,
      φ.map_rel_iff.mpr hwt⟩
  · rintro ⟨u, v, w, t, huv, hvw, hwt⟩
    exact ⟨φ.symm u, φ.symm v, φ.symm w, φ.symm t, φ.symm.map_rel_iff.mpr huv,
      φ.symm.map_rel_iff.mpr hvw, φ.symm.map_rel_iff.mpr hwt⟩

private def isUnderlyingBool {n : ℕ} (D : Digraph (Fin n)) (G : SimpleGraph (Fin n))
    [DecidableRel D.Adj] [DecidableRel G.Adj] : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    decide (u ≠ v ∧ (D.Adj u v ∨ D.Adj v u)) == decide (G.Adj u v)

private lemma isUnderlyingBool_eq_true_iff {n : ℕ} (D : Digraph (Fin n)) (G : SimpleGraph (Fin n))
    [DecidableRel D.Adj] [DecidableRel G.Adj] :
    isUnderlyingBool D G = true ↔ D.toSimpleGraphInclusive = G := by
  simp only [isUnderlyingBool, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, decide_eq_decide]
  exact ⟨fun h ↦ by ext u v; exact h u v, fun h u v ↦ by rw [← h]; rfl⟩

private def pairHasArc (s : Fin 3) (dir : Bool) : Bool :=
  match s with
  | 0 => dir
  | 1 => !dir
  | 2 => true

private noncomputable def edgeState {n : ℕ} (D : Digraph (Fin n)) (u v : Fin n) : Fin 3 := by
  classical exact if D.Adj u v then (if D.Adj v u then 2 else 0) else 1

private lemma pairHasArc_edgeState_true {n : ℕ} {D : Digraph (Fin n)} {u v : Fin n}
    (_ : D.Adj u v ∨ D.Adj v u) :
    pairHasArc (edgeState D u v) true = true ↔ D.Adj u v := by
  classical
  dsimp only [edgeState]
  split_ifs with h1 h2 <;> simp [pairHasArc, h1]

private lemma pairHasArc_edgeState_false {n : ℕ} {D : Digraph (Fin n)} {u v : Fin n}
    (huv : D.Adj u v ∨ D.Adj v u) :
    pairHasArc (edgeState D u v) false = true ↔ D.Adj v u := by
  classical
  dsimp only [edgeState]
  split_ifs with h1 h2
  · simp [pairHasArc, h2]
  · simp [pairHasArc, h2]
  · simp [pairHasArc, huv.resolve_left h1]

private def edgeStatesAdj {n : ℕ} (edges : List (Fin n × Fin n × Fin 3))
    (u v : Fin n) : Bool :=
  edges.any fun e ↦
    (e.1 == u && e.2.1 == v && pairHasArc e.2.2 true) ||
    (e.2.1 == u && e.1 == v && pairHasArc e.2.2 false)

private lemma eq_digraphOfEdgeStates {n : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    (hloop : D.IsLoopless) (hG : D.toSimpleGraphInclusive = G)
    (edges : List (Fin n × Fin n))
    (hedges : ∀ x y : Fin n, G.Adj x y ↔ (x, y) ∈ edges ∨ (y, x) ∈ edges) :
    D = ⟨fun u v ↦
      edgeStatesAdj (edges.map fun e ↦ (e.1, e.2, edgeState D e.1 e.2)) u v = true⟩ := by
  ext u v
  have hadj_iff : (D.Adj u v ∨ D.Adj v u) ↔ G.Adj u v := by
    rw [← hG, toSimpleGraphInclusive_adj_iff hloop]
  simp only [edgeStatesAdj, List.any_map, List.any_eq_true, Function.comp_apply,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, Prod.exists]
  constructor
  · intro huv
    have hGuv : G.Adj u v := hadj_iff.mp (.inl huv)
    rcases (hedges u v).mp hGuv with hmem | hmem
    · refine ⟨u, v, hmem, .inl ⟨⟨rfl, rfl⟩, ?_⟩⟩
      exact (pairHasArc_edgeState_true (.inl huv)).mpr huv
    · refine ⟨v, u, hmem, .inr ⟨⟨rfl, rfl⟩, ?_⟩⟩
      exact (pairHasArc_edgeState_false (.inr huv)).mpr huv
  · rintro ⟨a, b, hab, ⟨⟨rfl, rfl⟩, h⟩ | ⟨⟨rfl, rfl⟩, h⟩⟩
    · have hGab : G.Adj a b := (hedges a b).mpr (.inl hab)
      exact (pairHasArc_edgeState_true (hadj_iff.mpr hGab)).mp h
    · have hGba : G.Adj b a := (hedges a b).mpr (.inl hab) |>.symm
      exact (pairHasArc_edgeState_false (hadj_iff.mpr hGba).symm).mp h

private def isIsoViaList {n : ℕ} (D E : Digraph (Fin n)) (perms : List (Equiv.Perm (Fin n)))
    [DecidableRel D.Adj] [DecidableRel E.Adj] : Bool :=
  perms.any fun π ↦ (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    decide (D.Adj u v) == decide (E.Adj (π u) (π v))

private lemma isIsoViaList_eq_true_implies {n : ℕ} {D E : Digraph (Fin n)}
    {perms : List (Equiv.Perm (Fin n))} [DecidableRel D.Adj] [DecidableRel E.Adj]
    (h : isIsoViaList D E perms = true) : Nonempty (D.Iso E) := by
  simp only [isIsoViaList, List.any_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    beq_iff_eq, decide_eq_decide] at h
  obtain ⟨π, -, hπ⟩ := h
  exact ⟨⟨π, fun {a b} ↦ (hπ a b).symm⟩⟩

private theorem not_iso_of_degSig {n : ℕ} {D E : Digraph (Fin n)}
    [DecidableRel D.Adj] [DecidableRel E.Adj] {a b : ℕ}
    (hne : degPairCount D a b ≠ degPairCount E a b) : IsEmpty (D.Iso E) :=
  ⟨fun φ ↦ hne (degPairCount_iso_eq φ a b).symm⟩

private theorem existsUnique_of_isTwoQBMG_classification {V : Type*} {n k : ℕ} {D : Digraph V}
    {rep : Fin k → Digraph (Fin n)}
    (hnot : ∀ ⦃i j : Fin k⦄, i ≠ j → IsEmpty ((rep i).Iso (rep j)))
    (hex : ∃ i : Fin k, Nonempty (D.Iso (rep i))) :
    ∃! i : Fin k, Nonempty (D.Iso (rep i)) := by
  rcases hex with ⟨i, ⟨φ⟩⟩
  refine ⟨i, ⟨φ⟩, fun j ⟨φ'⟩ ↦ ?_⟩
  by_contra hne
  exact (hnot hne).false (φ'.symm.trans φ)

private theorem transport_classification {V : Type*} {n k : ℕ} {D : Digraph V}
    {G : SimpleGraph (Fin n)} {rep : Fin k → Digraph (Fin n)}
    (e : D.toSimpleGraphInclusive ≃g G)
    (hnot : ∀ ⦃i j : Fin k⦄, i ≠ j → IsEmpty ((rep i).Iso (rep j)))
    (hclass : ∀ E : Digraph (Fin n),
      IsTwoQBMG E → E.toSimpleGraphInclusive = G → ∃! i : Fin k, Nonempty (E.Iso (rep i)))
    (hD : IsTwoQBMG D) : ∃! i : Fin k, Nonempty (D.Iso (rep i)) := by
  let E : Digraph (Fin n) := ⟨fun x y ↦ D.Adj (e.symm x) (e.symm y)⟩
  let φ : D.Iso E := ⟨e.toEquiv, by intro u v; simp [E]⟩
  have hE : IsTwoQBMG E := hD.of_iso φ
  have hEG : E.toSimpleGraphInclusive = G := by
    ext x y
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, E]
    rw [← e.symm.map_adj_iff]
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact and_congr ⟨fun h heq ↦ h (e.symm.injective heq), fun h heq ↦ h (congrArg e.symm heq)⟩
      Iff.rfl
  obtain ⟨i, ⟨ψ⟩, _⟩ := hclass E hE hEG
  exact existsUnique_of_isTwoQBMG_classification hnot ⟨i, ⟨φ.trans ψ⟩⟩

private lemma classify_from_stateDigraph {n m : ℕ} {D : Digraph (Fin n)} {G : SimpleGraph (Fin n)}
    {rep : Fin m → Digraph (Fin n)} {auts : List (Equiv.Perm (Fin n))}
    [∀ k, DecidableRel (rep k).Adj]
    (hD : IsTwoQBMG D) (hG : D.toSimpleGraphInclusive = G)
    (edges : List (Fin n × Fin n))
    (hedges : ∀ x y : Fin n, G.Adj x y ↔ (x, y) ∈ edges ∨ (y, x) ∈ edges)
    (hnot : ∀ ⦃i j : Fin m⦄, i ≠ j → IsEmpty ((rep i).Iso (rep j)))
    (hvalid : let Db : Digraph (Fin n) :=
        ⟨fun u v ↦
          edgeStatesAdj (edges.map fun e ↦ (e.1, e.2, edgeState D e.1 e.2)) u v = true⟩
      !(isN1FreeBool Db && isBiTransitiveBool Db && hasNestedOutNeighborsBool Db) ||
        (List.finRange m).any (fun k ↦ isIsoViaList Db (rep k) auts) = true) :
    ∃! k : Fin m, Nonempty (D.Iso (rep k)) := by
  have : Nonempty (Fin n) := hD.nonempty
  obtain ⟨⟨σ, hσ⟩, -⟩ := isTwoQBMG_iff.mp hD
  have hloop := hσ.isLoopless
  let Db : Digraph (Fin n) :=
    ⟨fun u v ↦ edgeStatesAdj (edges.map fun e ↦ (e.1, e.2, edgeState D e.1 e.2)) u v = true⟩
  have hDeq : D = Db := eq_digraphOfEdgeStates hloop hG edges hedges
  have hDb := hDeq ▸ hD
  obtain ⟨-, hN1b, hN2b, hN3b⟩ := isTwoQBMG_iff.mp hDb
  have hc1 := (isN1FreeBool_eq_true_iff Db (hDeq ▸ hloop)).mpr hN1b
  have hc2 := (isBiTransitiveBool_eq_true_iff Db).mpr hN2b
  have hc3 := (hasNestedOutNeighborsBool_eq_true_iff Db).mpr hN3b
  have hor := hvalid
  dsimp only at hor
  rw [hc1, hc2, hc3] at hor
  simp only [Bool.and_self, Bool.not_true, Bool.false_or, decide_eq_true_eq, List.any_eq_true,
    List.mem_finRange, true_and] at hor
  obtain ⟨k, hk⟩ := hor
  obtain ⟨φ⟩ := isIsoViaList_eq_true_implies hk
  exact existsUnique_of_isTwoQBMG_classification hnot ⟨k, ⟨hDeq ▸ φ⟩⟩

end FiniteCriteria

/-! ### 2. The Four Non-Isomorphic `2qBMG`s on `P_4` -/

section P4Cases

/-- Arc list for the `k`-th canonical `2qBMG` on `P_4`. -/
def p4Arcs (k : Fin 4) : List (Fin 4 × Fin 4) :=
  match k with
  | 0 => [(1, 0), (2, 1), (2, 3)]
  | 1 => [(1, 0), (1, 2), (3, 2)]
  | 2 => [(1, 0), (1, 2), (2, 3), (3, 2)]
  | 3 => [(1, 0), (1, 2), (2, 1), (2, 3)]

/-- The `4` canonical non-isomorphic `2qBMG`s whose inclusive underlying simple graph is
`SimpleGraph.pathGraph 4` (`0 - 1 - 2 - 3`). -/
def p4QBMG (k : Fin 4) : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ p4Arcs k

private instance (k : Fin 4) : DecidableRel (p4QBMG k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ p4Arcs k))

private def altColoring (n : ℕ) : Fin n → Bool := fun i ↦ decide (i.val % 2 = 0)

/-- Each `p4QBMG k` is a `2qBMG`. -/
theorem isTwoQBMG_p4QBMG (k : Fin 4) : IsTwoQBMG (p4QBMG k) := by
  fin_cases k <;>
    exact isTwoQBMG_of_checks (by decide) _ (altColoring 4)
      (by decide) (by decide) (by decide) (by decide)

/-- Each `p4QBMG k` has `SimpleGraph.pathGraph 4` as its inclusive underlying simple graph. -/
theorem p4QBMG_toSimpleGraph (k : Fin 4) :
    (p4QBMG k).toSimpleGraphInclusive = SimpleGraph.pathGraph 4 := by
  fin_cases k <;> exact (isUnderlyingBool_eq_true_iff _ _).mp (by decide)

/-- Distinct `p4QBMG` members are non-isomorphic. -/
theorem p4QBMG_not_iso_of_ne {i j : Fin 4} (hne : i ≠ j) :
    IsEmpty ((p4QBMG i).Iso (p4QBMG j)) := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hne
    | exact not_iso_of_degSig (a := 0) (b := 2) (by decide)
    | exact not_iso_of_degSig (a := 1) (b := 2) (by decide)
    | exact not_iso_of_degSig (a := 2) (b := 1) (by decide)

private def path4Auts : List (Equiv.Perm (Fin 4)) :=
  [Equiv.refl _,
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }]

private abbrev p4StateDigraph (s₀ s₁ s₂ : Fin 3) : Digraph (Fin 4) :=
  ⟨fun u v ↦ edgeStatesAdj [(0, 1, s₀), (1, 2, s₁), (2, 3, s₂)] u v = true⟩

private lemma p4States_valid :
    ∀ s₀ s₁ s₂ : Fin 3,
      let Db := p4StateDigraph s₀ s₁ s₂
      !(isN1FreeBool Db && isBiTransitiveBool Db && hasNestedOutNeighborsBool Db) ||
        (List.finRange 4).any (fun k ↦ isIsoViaList Db (p4QBMG k) path4Auts) = true := by
  decide

/-- Every `2qBMG` on `Fin 4` whose inclusive underlying simple graph is `pathGraph 4` is isomorphic
to a unique `p4QBMG k`. -/
theorem existsUnique_iso_p4QBMG_of_isTwoQBMG_pathGraph_four {D : Digraph (Fin 4)}
    (hD : IsTwoQBMG D) (hG : D.toSimpleGraphInclusive = SimpleGraph.pathGraph 4) :
    ∃! k : Fin 4, Nonempty (D.Iso (p4QBMG k)) :=
  classify_from_stateDigraph hD hG [(0, 1), (1, 2), (2, 3)]
    (by intro x y; fin_cases x <;> fin_cases y <;> decide)
    (fun ⦃_ _⦄ ↦ p4QBMG_not_iso_of_ne)
    (p4States_valid (edgeState D 0 1) (edgeState D 1 2) (edgeState D 2 3))

/-- Every `2qBMG` whose underlying undirected graph is isomorphic to `pathGraph 4` is isomorphic
to a unique `p4QBMG k`. -/
theorem existsUnique_iso_p4QBMG_of_iso {V : Type*} {D : Digraph V} (hD : IsTwoQBMG D)
    (e : D.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 4) :
    ∃! k : Fin 4, Nonempty (D.Iso (p4QBMG k)) :=
  transport_classification e (fun ⦃_ _⦄ ↦ p4QBMG_not_iso_of_ne)
    (fun _ h1 h2 ↦ existsUnique_iso_p4QBMG_of_isTwoQBMG_pathGraph_four h1 h2) hD

end P4Cases

/-! ### 3. The Ten Non-Isomorphic `2qBMG`s on `C_4` -/

section C4Cases

/-- Arc list for the `k`-th canonical `2qBMG` on `C_4`. -/
def c4Arcs (k : Fin 10) : List (Fin 4 × Fin 4) :=
  match k with
  | 0 => [(1, 0), (2, 1), (3, 0), (3, 2)]
  | 1 => [(1, 0), (2, 1), (2, 3), (3, 0)]
  | 2 => [(0, 3), (1, 0), (2, 1), (2, 3), (3, 0)]
  | 3 => [(1, 0), (2, 1), (2, 3), (3, 0), (3, 2)]
  | 4 => [(1, 0), (1, 2), (3, 0), (3, 2)]
  | 5 => [(0, 3), (1, 0), (1, 2), (3, 0), (3, 2)]
  | 6 => [(0, 3), (1, 0), (1, 2), (2, 3), (3, 0), (3, 2)]
  | 7 => [(0, 3), (1, 0), (1, 2), (2, 1), (2, 3), (3, 0)]
  | 8 => [(1, 0), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2)]
  | 9 => [(0, 1), (0, 3), (1, 0), (1, 2), (2, 1), (2, 3), (3, 0), (3, 2)]

/-- The `10` canonical non-isomorphic `2qBMG`s on `Fin 4` whose inclusive underlying simple graph is
`SimpleGraph.cycleGraph 4` (`0 - 1 - 2 - 3 - 0`). -/
def c4QBMG (k : Fin 10) : Digraph (Fin 4) where
  Adj u v := (u, v) ∈ c4Arcs k

private instance (k : Fin 10) : DecidableRel (c4QBMG k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ c4Arcs k))

/-- Each `c4QBMG k` is a `2qBMG`. -/
theorem isTwoQBMG_c4QBMG (k : Fin 10) : IsTwoQBMG (c4QBMG k) := by
  fin_cases k <;>
    exact isTwoQBMG_of_checks (by decide) _ (altColoring 4)
      (by decide) (by decide) (by decide) (by decide)

/-- Each `c4QBMG k` has `SimpleGraph.cycleGraph 4` as its inclusive underlying simple graph. -/
theorem c4QBMG_toSimpleGraph (k : Fin 10) :
    (c4QBMG k).toSimpleGraphInclusive = SimpleGraph.cycleGraph 4 := by
  fin_cases k <;> exact (isUnderlyingBool_eq_true_iff _ _).mp (by decide)

/-- Distinct `c4QBMG` members are non-isomorphic. -/
theorem c4QBMG_not_iso_of_ne {i j : Fin 10} (hne : i ≠ j) :
    IsEmpty ((c4QBMG i).Iso (c4QBMG j)) := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hne
    | exact not_iso_of_degSig (a := 0) (b := 2) (by decide)
    | exact not_iso_of_degSig (a := 1) (b := 1) (by decide)
    | exact not_iso_of_degSig (a := 1) (b := 2) (by decide)
    | exact not_iso_of_degSig (a := 2) (b := 0) (by decide)
    | exact ⟨fun φ ↦ by
        have h := hasPath3Bool_iso_eq φ
        exact Bool.false_ne_true (by revert h; decide)⟩

private def rotPerm (r : Fin 4) : Equiv.Perm (Fin 4) where
  toFun i := i + r
  invFun i := i - r
  left_inv i := by simp
  right_inv i := by simp

private def refPerm (r : Fin 4) : Equiv.Perm (Fin 4) where
  toFun i := -(i + r)
  invFun i := -i - r
  left_inv i := by simp
  right_inv i := by simp

private def c4Auts : List (Equiv.Perm (Fin 4)) :=
  [rotPerm 0, rotPerm 1, rotPerm 2, rotPerm 3, refPerm 0, refPerm 1, refPerm 2, refPerm 3]

private abbrev c4StateDigraph (s₀ s₁ s₂ s₃ : Fin 3) : Digraph (Fin 4) :=
  ⟨fun u v ↦ edgeStatesAdj [(0, 1, s₀), (1, 2, s₁), (2, 3, s₂), (3, 0, s₃)] u v = true⟩

private lemma c4States_valid :
    ∀ s₀ s₁ s₂ s₃ : Fin 3,
      let Db := c4StateDigraph s₀ s₁ s₂ s₃
      !(isN1FreeBool Db && isBiTransitiveBool Db && hasNestedOutNeighborsBool Db) ||
        (List.finRange 10).any (fun k ↦ isIsoViaList Db (c4QBMG k) c4Auts) = true := by
  decide

/-- Every `2qBMG` on `Fin 4` whose inclusive underlying simple graph is `cycleGraph 4` is
isomorphic to a unique `c4QBMG k`. -/
theorem existsUnique_iso_c4QBMG_of_isTwoQBMG_cycleGraph_four {D : Digraph (Fin 4)}
    (hD : IsTwoQBMG D) (hG : D.toSimpleGraphInclusive = SimpleGraph.cycleGraph 4) :
    ∃! k : Fin 10, Nonempty (D.Iso (c4QBMG k)) :=
  classify_from_stateDigraph hD hG [(0, 1), (1, 2), (2, 3), (3, 0)]
    (by intro x y; fin_cases x <;> fin_cases y <;> decide)
    (fun ⦃_ _⦄ ↦ c4QBMG_not_iso_of_ne)
    (c4States_valid (edgeState D 0 1) (edgeState D 1 2) (edgeState D 2 3) (edgeState D 3 0))

/-- Every `2qBMG` whose underlying undirected graph is isomorphic to `cycleGraph 4` is isomorphic
to a unique `c4QBMG k`. -/
theorem existsUnique_iso_c4QBMG_of_iso {V : Type*} {D : Digraph V} (hD : IsTwoQBMG D)
    (e : D.toSimpleGraphInclusive ≃g SimpleGraph.cycleGraph 4) :
    ∃! k : Fin 10, Nonempty (D.Iso (c4QBMG k)) :=
  transport_classification e (fun ⦃_ _⦄ ↦ c4QBMG_not_iso_of_ne)
    (fun _ h1 h2 ↦ existsUnique_iso_c4QBMG_of_isTwoQBMG_cycleGraph_four h1 h2) hD

end C4Cases

/-! ### 4. The Six Non-Isomorphic `2qBMG`s on `P_5` -/

section P5Cases

/-- Arc list for the `k`-th canonical `2qBMG` on `P_5`. -/
def p5Arcs (k : Fin 6) : List (Fin 5 × Fin 5) :=
  match k with
  | 0 => [(1, 0), (2, 1), (2, 3), (4, 3)]
  | 1 => [(1, 0), (2, 1), (2, 3), (3, 4)]
  | 2 => [(1, 0), (2, 1), (2, 3), (3, 4), (4, 3)]
  | 3 => [(0, 1), (2, 1), (2, 3), (4, 3)]
  | 4 => [(0, 1), (2, 1), (2, 3), (3, 4), (4, 3)]
  | 5 => [(0, 1), (1, 0), (2, 1), (2, 3), (3, 4), (4, 3)]

/-- The `6` canonical non-isomorphic `2qBMG`s on `Fin 5` whose inclusive underlying simple graph is
`SimpleGraph.pathGraph 5` (`0 - 1 - 2 - 3 - 4`). -/
def p5QBMG (k : Fin 6) : Digraph (Fin 5) where
  Adj u v := (u, v) ∈ p5Arcs k

private instance (k : Fin 6) : DecidableRel (p5QBMG k).Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u, v) ∈ p5Arcs k))

/-- Each `p5QBMG k` is a `2qBMG`. -/
theorem isTwoQBMG_p5QBMG (k : Fin 6) : IsTwoQBMG (p5QBMG k) := by
  fin_cases k <;>
    exact isTwoQBMG_of_checks (by decide) _ (altColoring 5)
      (by decide) (by decide) (by decide) (by decide)

/-- Each `p5QBMG k` has `SimpleGraph.pathGraph 5` as its inclusive underlying simple graph. -/
theorem p5QBMG_toSimpleGraph (k : Fin 6) :
    (p5QBMG k).toSimpleGraphInclusive = SimpleGraph.pathGraph 5 := by
  fin_cases k <;> exact (isUnderlyingBool_eq_true_iff _ _).mp (by decide)

/-- Distinct `p5QBMG` members are non-isomorphic. -/
theorem p5QBMG_not_iso_of_ne {i j : Fin 6} (hne : i ≠ j) :
    IsEmpty ((p5QBMG i).Iso (p5QBMG j)) := by
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hne
    | exact not_iso_of_degSig (a := 0) (b := 1) (by decide)
    | exact not_iso_of_degSig (a := 0) (b := 2) (by decide)

private def path5Auts : List (Equiv.Perm (Fin 5)) :=
  [Equiv.refl _,
    { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }]

private abbrev p5StateDigraph (s₀ s₁ s₂ s₃ : Fin 3) : Digraph (Fin 5) :=
  ⟨fun u v ↦ edgeStatesAdj [(0, 1, s₀), (1, 2, s₁), (2, 3, s₂), (3, 4, s₃)] u v = true⟩

private lemma p5States_valid :
    ∀ s₀ s₁ s₂ s₃ : Fin 3,
      let Db := p5StateDigraph s₀ s₁ s₂ s₃
      !(isN1FreeBool Db && isBiTransitiveBool Db && hasNestedOutNeighborsBool Db) ||
        (List.finRange 6).any (fun k ↦ isIsoViaList Db (p5QBMG k) path5Auts) = true := by
  decide

/-- Every `2qBMG` on `Fin 5` whose inclusive underlying simple graph is `pathGraph 5` is isomorphic
to a unique `p5QBMG k`. -/
theorem existsUnique_iso_p5QBMG_of_isTwoQBMG_pathGraph_five {D : Digraph (Fin 5)}
    (hD : IsTwoQBMG D) (hG : D.toSimpleGraphInclusive = SimpleGraph.pathGraph 5) :
    ∃! k : Fin 6, Nonempty (D.Iso (p5QBMG k)) :=
  classify_from_stateDigraph hD hG [(0, 1), (1, 2), (2, 3), (3, 4)]
    (by intro x y; fin_cases x <;> fin_cases y <;> decide)
    (fun ⦃_ _⦄ ↦ p5QBMG_not_iso_of_ne)
    (p5States_valid (edgeState D 0 1) (edgeState D 1 2) (edgeState D 2 3) (edgeState D 3 4))

/-- Every `2qBMG` whose underlying undirected graph is isomorphic to `pathGraph 5` is isomorphic
to a unique `p5QBMG k`. -/
theorem existsUnique_iso_p5QBMG_of_iso {V : Type*} {D : Digraph V} (hD : IsTwoQBMG D)
    (e : D.toSimpleGraphInclusive ≃g SimpleGraph.pathGraph 5) :
    ∃! k : Fin 6, Nonempty (D.Iso (p5QBMG k)) :=
  transport_classification e (fun ⦃_ _⦄ ↦ p5QBMG_not_iso_of_ne)
    (fun _ h1 h2 ↦ existsUnique_iso_p5QBMG_of_isTwoQBMG_pathGraph_five h1 h2) hD

end P5Cases

end Papers.arxiv_2502_11791
