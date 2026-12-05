module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Phan, "A simple proof that the edge density of Fon-der-Flaass (3,4)-graph is >=
(7/16)(1-o(1))", arXiv:2507.17666v1 (2025-07-23), https://arxiv.org/abs/2507.17666v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2507_17666/README.md. -/

public import Papers.arxiv_2507_17666.VertexDeletionIdentity

/-!
# Vertex-Deletion Reduction to Complete Graphs (`arXiv:2507.17666`, Section 3)

Formalizes Section 3 of `arXiv:2507.17666` on top of
`Papers.arxiv_2507_17666.VertexDeletionIdentity` and `SimpleGraph.deleteVertex` under standard
Lean axioms:

1. **Zero-weight deletion invariance**: `bfLagrangian_eq_delete_right_of_zero` and
   `bfLagrangian_eq_delete_left_of_zero`, showing that deleting a zero-weight vertex leaves
   `bfLagrangian` unchanged when merging into a distinct non-adjacent vertex.
2. **Vertex-deletion reduction lemma**: `bfLagrangian_le_delete_left_or_right`,
   showing that for any non-adjacent vertices `a ≠ b` and probability weights `w : V → ℝ`,
   either `bfLagrangian G w ≤ bfLagrangian (G.deleteVertex b) (mergeWeight w a b)` or
   `bfLagrangian G w ≤ bfLagrangian (G.deleteVertex a) (mergeWeight w b a)`.
3. **Isomorphism invariance and inductive reduction to `⊤`**: `bfLagrangian_congr_equiv` and
   `exists_top_fin_bfLagrangian_ge`, reducing `bfLagrangian G w` on any finite graph `G` to
   `bfLagrangian (⊤ : SimpleGraph (Fin m)) w'` with `1 ≤ m`.

## Main declarations

- `bfLagrangian_eq_delete_right_of_zero`, `bfLagrangian_eq_delete_left_of_zero`
- `bfLagrangian_le_delete_left_or_right`
- `bfLagrangian_congr_equiv`, `exists_top_fin_bfLagrangian_ge`

## Source correspondence

`main.tex`:
- Section 3 ( and inductive reduction to complete graphs):
  `bfLagrangian_eq_delete_right_of_zero`, `bfLagrangian_eq_delete_left_of_zero`,
  `bfLagrangian_le_delete_left_or_right`, `bfLagrangian_congr_equiv`,
  `exists_top_fin_bfLagrangian_ge`.
-/

public section

open Finset

namespace Papers.arxiv_2507_17666

section ZeroWeightAndReduction

variable {V : Type*}

private lemma sum_adj_deleteVertex_of_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) {a b : V} [DecidableRel (G.deleteVertex a).Adj]
    (hab : a ≠ b) (hwa : w a = 0) (φ : ℝ → ℝ → ℝ)
    (hφ0_left : ∀ y, φ 0 y = 0) (hφ0_right : ∀ x, φ x 0 = 0) :
    ∑ x : V, ∑ y : V, (if G.Adj x y then φ (w x) (w y) else 0) =
      ∑ x : {v : V // v ≠ a}, ∑ y : {v : V // v ≠ a},
        if (G.deleteVertex a).Adj x y then φ (mergeWeight w b a x)
          (mergeWeight w b a y) else 0 := by
  let W : Finset V := (univ.erase a).erase b
  have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have hw_eq : ∀ x : {v : V // v ≠ a}, mergeWeight w b a x = w x.1 := fun x ↦ by
    by_cases hxb : x.1 = b
    · rw [mergeWeight_apply_eq hxb, hxb, hwa, add_zero]
    · rw [mergeWeight_apply_ne hxb]
  have hrow : ∀ f : V → ℝ, ∑ y : V, f y = f a + f b + ∑ y ∈ W, f y := fun f ↦ by
    rw [← add_sum_erase univ f (mem_univ a), ← add_sum_erase (univ.erase a) f hb_mem]; ring
  have hrow_a : ∑ y : V, (if G.Adj a y then φ (w a) (w y) else 0) = 0 :=
    sum_eq_zero fun y _ ↦ by simp [hwa, hφ0_left]
  have hcol_a : ∀ x : V, (if G.Adj x a then φ (w x) (w a) else 0) = 0 := fun x ↦ by
    simp [hwa, hφ0_right]
  rw [hrow (fun x ↦ ∑ y : V, if G.Adj x y then φ (w x) (w y) else 0), hrow_a, zero_add]
  have hinner : ∀ x : V,
      ∑ y : V, (if G.Adj x y then φ (w x) (w y) else 0) =
        (if G.Adj x b then φ (w x) (w b) else 0) +
          ∑ y ∈ W, if G.Adj x y then φ (w x) (w y) else 0 :=
    fun x ↦ by rw [hrow, hcol_a x, zero_add]
  rw [hinner b, sum_congr rfl fun x _ ↦ hinner x, sum_add_distrib]
  simp only [G.loopless.irrefl, ↓reduceIte, zero_add]
  let hb : {v : V // v ≠ a} := ⟨b, hab.symm⟩
  have hsub_split : ∀ g : {v : V // v ≠ a} → ℝ, ∑ x, g x = g hb + ∑ x ∈ univ.erase hb, g x :=
    fun g ↦ (add_sum_erase univ g (mem_univ hb)).symm
  have hbij : ∀ g : V → ℝ, ∑ x ∈ W, g x = ∑ x ∈ univ.erase hb, g x.1 := fun g ↦
    sum_bij (fun x hx ↦ (⟨x, (mem_erase.mp (mem_erase.mp hx).2).1⟩ : {v : V // v ≠ a}))
      (fun x hx ↦ mem_erase.mpr
        ⟨fun h ↦ (mem_erase.mp hx).1 (congrArg Subtype.val h), mem_univ _⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun x hx ↦ ⟨x.1, mem_erase.mpr ⟨fun h ↦ (mem_erase.mp hx).1 (Subtype.ext h),
        mem_erase.mpr ⟨x.2, mem_univ _⟩⟩, Subtype.ext rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsub_split (fun x ↦ ∑ y : {v : V // v ≠ a},
      if (G.deleteVertex a).Adj x y then φ (mergeWeight w b a x) (mergeWeight w b a y) else 0),
    hsub_split (fun y ↦
      if (G.deleteVertex a).Adj hb y then φ (mergeWeight w b a hb) (mergeWeight w b a y) else 0)]
  have h0 : (if (G.deleteVertex a).Adj hb hb then
      φ (mergeWeight w b a hb) (mergeWeight w b a hb) else 0) = 0 := by simp
  rw [h0, zero_add, hbij (fun y ↦ if G.Adj b y then φ (w b) (w y) else 0)]
  have hhb_row :
      ∑ y ∈ univ.erase hb, (if G.Adj b y.1 then φ (w b) (w y.1) else 0) =
        ∑ y ∈ univ.erase hb, (if (G.deleteVertex a).Adj hb y then
          φ (mergeWeight w b a hb) (mergeWeight w b a y) else 0) := by
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hw_eq hb, hw_eq y]
    by_cases hG : G.Adj b y.1 <;> simp [hb, hG]
  rw [hhb_row, hbij (fun x ↦ if G.Adj x b then φ (w x) (w b) else 0),
    hbij (fun x ↦ ∑ y ∈ W, if G.Adj x y then φ (w x) (w y) else 0), ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun x _ ↦ ?_
  rw [hsub_split (fun y ↦
    if (G.deleteVertex a).Adj x y then φ (mergeWeight w b a x) (mergeWeight w b a y) else 0)]
  congr 1
  · rw [hw_eq x, hw_eq hb]
    by_cases hG : G.Adj x.1 b <;> simp [hb, hG]
  · rw [hbij (fun y ↦ if G.Adj x.1 y then φ (w x.1) (w y) else 0)]
    refine sum_congr rfl fun y _ ↦ ?_
    rw [hw_eq x, hw_eq y]
    by_cases hG : G.Adj x.1 y.1 <;> simp [hG]

/-- When `w a = 0` (`a ≠ b`), deleting vertex `a` leaves `L_{BF}` unchanged:
`bfLagrangian G w = bfLagrangian (G.deleteVertex a) (mergeWeight w b a)`. -/
theorem bfLagrangian_eq_delete_right_of_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) {a b : V} (hab : a ≠ b) (hwa : w a = 0) :
    bfLagrangian G w = bfLagrangian (G.deleteVertex a) (mergeWeight w b a) := by
  classical
  have hw_eq : ∀ x : {v : V // v ≠ a}, mergeWeight w b a x = w x.1 := fun x ↦ by
    by_cases hxb : x.1 = b
    · rw [mergeWeight_apply_eq hxb, hxb, hwa, add_zero]
    · rw [mergeWeight_apply_ne hxb]
  rw [bfLagrangian_eq_double_sum, TauCeti.UniformHypergraph.lagrangianPoly_def,
    bfLagrangian_eq_double_sum, TauCeti.UniformHypergraph.lagrangianPoly_def]
  have hhyp :
      ∑ e ∈ (bfHypergraph G).edges, ∏ v ∈ e, w v =
        ∑ e ∈ (bfHypergraph (G.deleteVertex a)).edges, ∏ v ∈ e, mergeWeight w b a v := by
    rw [← sum_filter_add_sum_filter_not (bfHypergraph G).edges (a ∈ ·)]
    have hzero : ∑ e ∈ (bfHypergraph G).edges.filter (a ∈ ·), ∏ v ∈ e, w v = 0 :=
      sum_eq_zero fun e he ↦ prod_eq_zero (mem_filter.mp he).2 hwa
    rw [hzero, zero_add]
    symm
    refine sum_bij (fun e _ ↦ e.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
    · intro e he
      refine mem_filter.mpr ⟨(map_mem_bfHypergraph_deleteVertex_iff G a e).mp he, fun ha ↦ ?_⟩
      rcases mem_map.mp ha with ⟨x, _, hxa⟩
      exact x.2 hxa
    · intro e₁ _ e₂ _ hEq
      exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hEq
    · intro e he
      rcases mem_filter.mp he with ⟨heG, hanot⟩
      let esub : Finset {v : V // v ≠ a} := e.subtype (fun v ↦ v ≠ a)
      have hmap : esub.map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
        ext v
        simp only [esub, mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨_, _, hm, h⟩ ↦ h ▸ hm, fun hm ↦ ⟨v, fun h ↦ hanot (h ▸ hm), hm, rfl⟩⟩
      exact ⟨esub, (map_mem_bfHypergraph_deleteVertex_iff G a esub).mpr (hmap ▸ heG), hmap⟩
    · intro e _
      rw [prod_map]
      exact prod_congr rfl fun x _ ↦ hw_eq x
  rw [hhyp,
    sum_adj_deleteVertex_of_zero G w hab hwa (fun u v ↦ u ^ 2 * v)
      (fun _ ↦ by ring) (fun _ ↦ by ring),
    sum_adj_deleteVertex_of_zero G w hab hwa (fun u v ↦ u * v)
      (fun _ ↦ by ring) (fun _ ↦ by ring)]

/-- When `w b = 0` (`a ≠ b`), deleting vertex `b` leaves `L_{BF}` unchanged:
`bfLagrangian G w = bfLagrangian (G.deleteVertex b) (mergeWeight w a b)`. -/
theorem bfLagrangian_eq_delete_left_of_zero [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) {a b : V} (hab : a ≠ b) (hwb : w b = 0) :
    bfLagrangian G w = bfLagrangian (G.deleteVertex b) (mergeWeight w a b) :=
  bfLagrangian_eq_delete_right_of_zero G w hab.symm hwb

/-- **Vertex-deletion reduction lemma**: for any non-adjacent vertices `a ≠ b`
and probability weights `w : V → ℝ`, either
`bfLagrangian G w ≤ bfLagrangian (G.deleteVertex b) (mergeWeight w a b)` or
`bfLagrangian G w ≤ bfLagrangian (G.deleteVertex a) (mergeWeight w b a)`. -/
theorem bfLagrangian_le_delete_left_or_right [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) {w : V → ℝ}
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) {a b : V} (hab : a ≠ b)
    (hnot : ¬ G.Adj a b) :
    bfLagrangian G w ≤ bfLagrangian (G.deleteVertex b) (mergeWeight w a b) ∨
      bfLagrangian G w ≤ bfLagrangian (G.deleteVertex a) (mergeWeight w b a) := by
  classical
  by_cases hwa0 : w a = 0
  · exact Or.inr (le_of_eq (bfLagrangian_eq_delete_right_of_zero G w hab hwa0))
  · by_cases hwb0 : w b = 0
    · exact Or.inl (le_of_eq (bfLagrangian_eq_delete_left_of_zero G w hab hwb0))
    · have hwa : 0 < w a := lt_of_le_of_ne (hw_nonneg a) (Ne.symm hwa0)
      have hwb : 0 < w b := lt_of_le_of_ne (hw_nonneg b) (Ne.symm hwb0)
      have hid := bfLagrangian_reduce_identity G w hab hnot
      have hmin := commonNbrWeight_le_min_nbrWeight G hw_nonneg hab hnot
      have habs := abs_nbrWeight_sub_le_one G hw_nonneg hw_sum a b
      have hsq_le : (nbrWeight G w a - nbrWeight G w b) ^ 2 ≤
          |nbrWeight G w a - nbrWeight G w b| := by
        rw [← sq_abs (nbrWeight G w a - nbrWeight G w b)]
        nlinarith [abs_nonneg (nbrWeight G w a - nbrWeight G w b)]
      have hmin_eq : min (nbrWeight G w a) (nbrWeight G w b) =
          ((1 : ℝ) / 2) * (nbrWeight G w a + nbrWeight G w b -
            |nbrWeight G w a - nbrWeight G w b|) := by
        rw [min_def]
        split_ifs with h
        · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
        · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]; ring
      have hmid_nonneg :
          0 ≤ ((1 : ℝ) / 2) * (nbrWeight G w a + nbrWeight G w b -
            (nbrWeight G w a - nbrWeight G w b) ^ 2) - commonNbrWeight G w a b := by
        linarith
      have hrhs_nonneg :
          0 ≤ w a * w b * (w a + w b) *
            (((1 : ℝ) / 2) * (nbrWeight G w a + nbrWeight G w b -
              (nbrWeight G w a - nbrWeight G w b) ^ 2) - commonNbrWeight G w a b) := by
        positivity
      rw [← hid] at hrhs_nonneg
      by_contra hnot_or
      push Not at hnot_or
      have h1 :
          w a * bfLagrangian (G.deleteVertex b) (mergeWeight w a b) < w a * bfLagrangian G w :=
        mul_lt_mul_of_pos_left hnot_or.1 hwa
      have h2 :
          w b * bfLagrangian (G.deleteVertex a) (mergeWeight w b a) < w b * bfLagrangian G w :=
        mul_lt_mul_of_pos_left hnot_or.2 hwb
      linarith

end ZeroWeightAndReduction

section CompleteGraphReduction

variable {U V : Type*}

/-- Invariance of `bfLagrangian` under graph isomorphism `e : U ≃ V`. -/
theorem bfLagrangian_congr_equiv [Fintype U] [Fintype V] {G : SimpleGraph U}
    {H : SimpleGraph V} (e : U ≃ V) (he : ∀ u₁ u₂ : U, G.Adj u₁ u₂ ↔ H.Adj (e u₁) (e u₂))
    (w : V → ℝ) : bfLagrangian G (w ∘ e) = bfLagrangian H w := by
  classical
  rw [bfLagrangian_eq_double_sum, TauCeti.UniformHypergraph.lagrangianPoly_def,
    bfLagrangian_eq_double_sum, TauCeti.UniformHypergraph.lagrangianPoly_def]
  have hhyp :
      ∑ s ∈ (bfHypergraph G).edges, ∏ u ∈ s, w (e u) =
        ∑ t ∈ (bfHypergraph H).edges, ∏ v ∈ t, w v := by
    refine sum_bij (fun s _ ↦ s.map e.toEmbedding) ?_ ?_ ?_ ?_
    · intro s hs
      rw [mem_bfHypergraph_edges_iff] at hs ⊢
      have hs3 : #(s.map e.toEmbedding) = 3 := by simpa using hs.1
      refine ⟨hs3, (two_le_inducedEdgeCount_iff_three hs3).mpr ?_⟩
      rcases (two_le_inducedEdgeCount_iff_three hs.1).mp hs.2 with
        ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
      exact ⟨e x, mem_map_of_mem _ hx, e y, mem_map_of_mem _ hy,
        e z, mem_map_of_mem _ hz, e.injective.ne hxy, e.injective.ne hyz,
        e.injective.ne hxz, (he x y).mp hadj1, (he x z).mp hadj2⟩
    · intro s₁ _ s₂ _ hEq
      exact Finset.map_injective e.toEmbedding hEq
    · intro t ht
      rw [mem_bfHypergraph_edges_iff] at ht
      let s : Finset U := t.map e.symm.toEmbedding
      have hs3 : #s = 3 := by simpa [s] using ht.1
      have hmap : s.map e.toEmbedding = t := by ext v; simp [s]
      refine ⟨s,
        mem_bfHypergraph_edges_iff.mpr ⟨hs3, (two_le_inducedEdgeCount_iff_three hs3).mpr ?_⟩,
        hmap⟩
      rcases (two_le_inducedEdgeCount_iff_three ht.1).mp ht.2 with
        ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
      refine ⟨e.symm x, mem_map_of_mem _ hx, e.symm y, mem_map_of_mem _ hy,
        e.symm z, mem_map_of_mem _ hz, e.symm.injective.ne hxy, e.symm.injective.ne hyz,
        e.symm.injective.ne hxz, (he _ _).mpr (by simpa using hadj1),
        (he _ _).mpr (by simpa using hadj2)⟩
    · intro s _
      rw [prod_map]
      rfl
  have hsum2 :
      ∑ x : U, ∑ y : U, (if G.Adj x y then (w (e x)) ^ 2 * w (e y) else 0) =
        ∑ x : V, ∑ y : V, (if H.Adj x y then (w x) ^ 2 * w y else 0) := by
    rw [← Equiv.sum_comp e.symm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
    refine sum_congr rfl fun y _ ↦ ?_
    simp [he]
  have hsum1 :
      ∑ x : U, ∑ y : U, (if G.Adj x y then w (e x) * w (e y) else 0) =
        ∑ x : V, ∑ y : V, (if H.Adj x y then w x * w y else 0) := by
    rw [← Equiv.sum_comp e.symm]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [← Equiv.sum_comp e.symm]
    refine sum_congr rfl fun y _ ↦ ?_
    simp [he]
  simp only [Function.comp_apply]
  rw [hhyp, hsum2, hsum1]

private lemma exists_top_fin_bfLagrangian_ge_aux :
    ∀ n : ℕ, ∀ {V : Type*} [Fintype V], Fintype.card V = n →
      ∀ (G : SimpleGraph V) (w : V → ℝ), (∀ x, 0 ≤ w x) → ∑ x, w x = 1 →
        ∃ (m : ℕ) (w' : Fin m → ℝ), 1 ≤ m ∧ (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧
          bfLagrangian G w ≤ bfLagrangian (⊤ : SimpleGraph (Fin m)) w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    intro V _ hcard G w hw_nonneg hw_sum
    classical
    by_cases htop : G = ⊤
    · subst htop
      have hpos : 0 < Fintype.card V := by
        by_contra h0
        have h0' : Fintype.card V = 0 := by omega
        have : IsEmpty V := Fintype.card_eq_zero_iff.mp h0'
        simp at hw_sum
      let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
      let w' : Fin (Fintype.card V) → ℝ := w ∘ e.symm
      have hw'_nonneg : ∀ i, 0 ≤ w' i := fun i ↦ hw_nonneg (e.symm i)
      have hw'_sum : ∑ i, w' i = 1 := (Equiv.sum_comp e.symm w).trans hw_sum
      have heq : bfLagrangian (⊤ : SimpleGraph V) w =
          bfLagrangian (⊤ : SimpleGraph (Fin (Fintype.card V))) w' := by
        have hw_comp : w = w' ∘ e := by ext x; simp [w']
        conv_lhs => rw [hw_comp]
        exact bfLagrangian_congr_equiv e (fun u₁ u₂ ↦ by simp [e.injective.ne_iff]) w'
      exact ⟨Fintype.card V, w', hpos, hw'_nonneg, hw'_sum, le_of_eq heq⟩
    · have hex : ∃ a b : V, a ≠ b ∧ ¬ G.Adj a b := by
        by_contra hno
        push Not at hno
        apply htop
        ext u v
        simp only [SimpleGraph.top_adj]
        exact ⟨fun hadj ↦ hadj.ne, hno u v⟩
      rcases hex with ⟨a, b, hab, hnot⟩
      have hcard_lt : Fintype.card {v : V // v ≠ b} < k := by
        rw [← hcard]
        have hsub : Fintype.card {v : V // v ≠ b} = Fintype.card V - 1 := by
          have hc := Fintype.card_subtype_compl (fun v : V ↦ v = b)
          simp only [Fintype.card_unique] at hc
          exact hc
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
        omega
      have hcard_lt' : Fintype.card {v : V // v ≠ a} < k := by
        rw [← hcard]
        have hsub : Fintype.card {v : V // v ≠ a} = Fintype.card V - 1 := by
          have hc := Fintype.card_subtype_compl (fun v : V ↦ v = a)
          simp only [Fintype.card_unique] at hc
          exact hc
        have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨a⟩
        omega
      rcases bfLagrangian_le_delete_left_or_right G hw_nonneg hw_sum hab hnot with hleft | hright
      · obtain ⟨m, w', hm1, hw'_nonneg, hw'_sum, hle⟩ :=
          ih _ hcard_lt rfl (G.deleteVertex b) (mergeWeight w a b)
            (mergeWeight_nonneg hw_nonneg a b) ((sum_mergeWeight hab).trans hw_sum)
        exact ⟨m, w', hm1, hw'_nonneg, hw'_sum, hleft.trans hle⟩
      · obtain ⟨m, w', hm1, hw'_nonneg, hw'_sum, hle⟩ :=
          ih _ hcard_lt' rfl (G.deleteVertex a) (mergeWeight w b a)
            (mergeWeight_nonneg hw_nonneg b a) ((sum_mergeWeight hab.symm).trans hw_sum)
        exact ⟨m, w', hm1, hw'_nonneg, hw'_sum, hright.trans hle⟩

/-- **Reduction to complete graphs**: for any simple graph `G` on a finite vertex type `V` and
probability vertex weights `w : V → ℝ`, there exist `m ≥ 1` and probability weights
`w' : Fin m → ℝ` such that `bfLagrangian G w ≤ bfLagrangian (⊤ : SimpleGraph (Fin m)) w'`. -/
theorem exists_top_fin_bfLagrangian_ge [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_sum : ∑ x, w x = 1) :
    ∃ (m : ℕ) (w' : Fin m → ℝ), 1 ≤ m ∧ (∀ i, 0 ≤ w' i) ∧ ∑ i, w' i = 1 ∧
      bfLagrangian G w ≤ bfLagrangian (⊤ : SimpleGraph (Fin m)) w' :=
  exists_top_fin_bfLagrangian_ge_aux (Fintype.card V) rfl G w hw_nonneg hw_sum

end CompleteGraphReduction

end Papers.arxiv_2507_17666
