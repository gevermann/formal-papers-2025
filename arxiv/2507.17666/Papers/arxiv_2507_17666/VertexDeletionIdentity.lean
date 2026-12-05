module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Veronica Phan, "A simple proof that the edge density of Fon-der-Flaass (3,4)-graph is >=
(7/16)(1-o(1))", arXiv:2507.17666v1 (2025-07-23), https://arxiv.org/abs/2507.17666v1. Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv_2507_17666/README.md. -/

public import Papers.arxiv_2507_17666.Defs

/-!
# Weight Merging, Neighborhood Weights, and the Vertex-Deletion Identity (`arXiv:2507.17666`)

Formalizes vertex-weight merging, neighborhood weights `S_a` and `S_{a,b}`, and the
exact vertex-deletion identity for `L_{BF}` when `a ≠ b` and `¬ G.Adj a b` in Section 3 of
`arXiv:2507.17666`. All results are proved under standard Lean axioms.

## Main declarations

- `mergeWeight`, `mergeWeight_def`, `mergeWeight_apply_eq`, `mergeWeight_apply_ne`,
  `mergeWeight_nonneg`, `sum_mergeWeight`
- `nbrWeight`, `nbrWeight_def`, `nbrWeight_eq_sum`, `nbrWeight_nonneg`, `nbrWeight_le_one`,
  `abs_nbrWeight_sub_le_one`
- `commonNbrWeight`, `commonNbrWeight_def`, `commonNbrWeight_eq_sum_adj`,
  `commonNbrWeight_le_nbrWeight_left`, `commonNbrWeight_le_nbrWeight_right`,
  `commonNbrWeight_le_min_nbrWeight`
- `bfLagrangian_reduce_identity`

## Source correspondence

`main.tex` (Section 3):
- Weight merging on `G_a = G.deleteVertex b` and `G_b = G.deleteVertex a`: `mergeWeight` and its
  evaluation, nonnegativity, and sum-preservation lemmas.
- Neighborhood weights `S_a`, `S_b`, and `S_{a,b}`: `nbrWeight`, `commonNbrWeight`, and their
  comparison bounds.
- Exact algebraic expansion preceding : `bfLagrangian_reduce_identity`.
-/

public section

open Finset

namespace Papers.arxiv_2507_17666

section Weights

variable {V : Type*}

/-- Redistributed vertex weights on `{v : V // v ≠ b}`, merging `w b` into `w a`. -/
noncomputable def mergeWeight (w : V → ℝ) (a b : V) (x : {v : V // v ≠ b}) : ℝ := by
  classical exact if x.1 = a then w a + w b else w x.1

/-- Definitional unfolding of `mergeWeight`. -/
lemma mergeWeight_def (w : V → ℝ) (a b : V) (x : {v : V // v ≠ b}) :
    mergeWeight w a b x = by classical exact if x.1 = a then w a + w b else w x.1 := by
  rfl

/-- Evaluating `mergeWeight w a b` at `a`. -/
@[simp, grind =] lemma mergeWeight_apply_eq {w : V → ℝ} {a b : V} {x : {v : V // v ≠ b}}
    (hx : x.1 = a) : mergeWeight w a b x = w a + w b := by
  classical
  rw [mergeWeight_def]
  simp [hx]

/-- Evaluating `mergeWeight w a b` off `a`. -/
@[simp, grind =] lemma mergeWeight_apply_ne {w : V → ℝ} {a b : V} {x : {v : V // v ≠ b}}
    (hx : x.1 ≠ a) : mergeWeight w a b x = w x.1 := by
  classical
  rw [mergeWeight_def]
  simp [hx]

/-- Merging nonnegative weights preserves nonnegativity. -/
lemma mergeWeight_nonneg {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (a b : V) (x : {v : V // v ≠ b}) :
    0 ≤ mergeWeight w a b x := by
  classical
  by_cases hx : x.1 = a
  · rw [mergeWeight_apply_eq hx]
    exact add_nonneg (hw a) (hw b)
  · rw [mergeWeight_apply_ne hx]
    exact hw x.1

/-- Merging weights preserves the total vertex weight sum when `a ≠ b`. -/
lemma sum_mergeWeight [Fintype V] [DecidableEq V] {w : V → ℝ} {a b : V} (hab : a ≠ b) :
    ∑ x : {v : V // v ≠ b}, mergeWeight w a b x = ∑ x : V, w x := by
  let ha : {v : V // v ≠ b} := ⟨a, hab⟩
  have hha : mergeWeight w a b ha = w a + w b := mergeWeight_apply_eq rfl
  rw [← add_sum_erase univ (mergeWeight w a b) (mem_univ ha), hha]
  have hrest :
      ∑ x ∈ univ.erase ha, mergeWeight w a b x = ∑ v ∈ (univ.erase a).erase b, w v := by
    refine sum_bij (fun x _ ↦ x.1)
      (fun x hx ↦ mem_erase.mpr ⟨x.2, mem_erase.mpr ⟨fun hxa ↦ (mem_erase.mp hx).1
        (Subtype.ext hxa), mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (mem_erase.mp hv).1⟩, mem_erase.mpr
        ⟨fun h ↦ (mem_erase.mp (mem_erase.mp hv).2).1 (congrArg Subtype.val h), mem_univ _⟩, rfl⟩)
      (fun x hx ↦ mergeWeight_apply_ne fun hxa ↦ (mem_erase.mp hx).1 (Subtype.ext hxa))
  rw [hrest]
  have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have hsplit : ∑ v : V, w v = w a + w b + ∑ v ∈ (univ.erase a).erase b, w v := by
    rw [← add_sum_erase univ w (mem_univ a), ← add_sum_erase (univ.erase a) w hb_mem]
    ring
  linarith

/-- The neighborhood weight `S_a = ∑_{x : G.Adj a x} w x`. -/
noncomputable def nbrWeight [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (a : V) : ℝ := by
  classical exact ∑ x : V, if G.Adj a x then w x else 0

/-- Definitional unfolding of `nbrWeight`. -/
lemma nbrWeight_def [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (a : V) :
    nbrWeight G w a = by classical exact ∑ x : V, if G.Adj a x then w x else 0 := by
  rfl

/-- Evaluation of `nbrWeight G w a` using an explicit `[DecidableRel G.Adj]` instance. -/
lemma nbrWeight_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) (a : V) :
    nbrWeight G w a = ∑ x : V, if G.Adj a x then w x else 0 := by
  rw [nbrWeight_def]
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : G.Adj a x <;> simp [h]

/-- On nonnegative weights, `nbrWeight G w a` is nonnegative. -/
lemma nbrWeight_nonneg [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) (a : V) :
    0 ≤ nbrWeight G w a := by
  classical
  rw [nbrWeight_eq_sum]
  exact sum_nonneg fun x _ ↦ by split_ifs <;> [exact hw x; exact le_rfl]

/-- On nonnegative weights summing to `1`, `nbrWeight G w a ≤ 1`. -/
lemma nbrWeight_le_one [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x, w x = 1) (a : V) : nbrWeight G w a ≤ 1 := by
  classical
  rw [nbrWeight_eq_sum, ← hw_sum]
  exact sum_le_sum fun x _ ↦ by split_ifs <;> [exact le_rfl; exact hw x]

/-- On probability weights, `|nbrWeight G w a - nbrWeight G w b| ≤ 1`. -/
lemma abs_nbrWeight_sub_le_one [Fintype V] (G : SimpleGraph V) {w : V → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hw_sum : ∑ x, w x = 1) (a b : V) : |nbrWeight G w a - nbrWeight G w b| ≤ 1 := by
  have ha0 := nbrWeight_nonneg G hw a
  have hb0 := nbrWeight_nonneg G hw b
  have ha1 := nbrWeight_le_one G hw hw_sum a
  have hb1 := nbrWeight_le_one G hw hw_sum b
  rw [abs_le]
  constructor <;> linarith

/-- The triple weight `S_{a, b} = ∑_{x : {a, b, x} ∈ BF(G)} w x`. -/
noncomputable def commonNbrWeight [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (a b : V) : ℝ := by
  classical exact ∑ x : V, if ({a, b, x} : Finset V) ∈ (bfHypergraph G).edges then w x else 0

/-- Definitional unfolding of `commonNbrWeight`. -/
lemma commonNbrWeight_def [Fintype V] (G : SimpleGraph V) (w : V → ℝ) (a b : V) :
    commonNbrWeight G w a b = by
      classical
      exact ∑ x : V, if ({a, b, x} : Finset V) ∈ (bfHypergraph G).edges then w x else 0 := by
  rfl

/-- When `a ≠ b` and `¬ G.Adj a b`, `commonNbrWeight G w a b` sums `w x` over common neighbors
`x` of `a` and `b`. -/
lemma commonNbrWeight_eq_sum_adj [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {w : V → ℝ} {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    commonNbrWeight G w a b = ∑ x : V, if G.Adj a x ∧ G.Adj b x then w x else 0 := by
  classical
  rw [commonNbrWeight_def]
  refine sum_congr rfl fun x _ ↦ ?_
  have hiff : ({a, b, x} : Finset V) ∈ (bfHypergraph G).edges ↔ G.Adj a x ∧ G.Adj b x := by
    by_cases hxa : x = a
    · have hpair : ({a, b, x} : Finset V) = {a, b} := by
        ext z; simp only [mem_insert, mem_singleton, hxa]; tauto
      rw [mem_bfHypergraph_edges_iff, hpair, card_pair hab]
      simp [hxa]
    · by_cases hxb : x = b
      · have hpair : ({a, b, x} : Finset V) = {a, b} := by
          ext z; simp only [mem_insert, mem_singleton, hxb]; tauto
        rw [mem_bfHypergraph_edges_iff, hpair, card_pair hab]
        simp [hxb, hnot]
      · have hcard : #({a, b, x} : Finset V) = 3 := by
          rw [card_insert_of_notMem (by simp [hab, Ne.symm hxa]), card_pair (Ne.symm hxb)]
        rw [mem_bfHypergraph_edges_iff, two_le_inducedEdgeCount_iff_three hcard]
        constructor
        · rintro ⟨_, u, hu, v, hv, z, hz, huv, hvz, huz, hadj1, hadj2⟩
          simp only [mem_insert, mem_singleton] at hu hv hz
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
            rcases hz with rfl | rfl | rfl
          all_goals try (exfalso; first | exact huv rfl | exact hvz rfl | exact huz rfl)
          all_goals first
            | exact absurd hadj1 hnot
            | exact absurd hadj2 hnot
            | exact absurd hadj1.symm hnot
            | exact absurd hadj2.symm hnot
            | exact ⟨hadj1.symm, hadj2.symm⟩
            | exact ⟨hadj2.symm, hadj1.symm⟩
        · rintro ⟨hax, hbx⟩
          exact ⟨hcard, x, by simp, a, by simp, b, by simp, hxa, hab, hxb, hax.symm, hbx.symm⟩
  by_cases h : G.Adj a x ∧ G.Adj b x <;> simp [hiff, h]

/-- Upper bound `S_{a, b} ≤ S_a` when `w` is nonnegative, `a ≠ b`, and `¬ G.Adj a b`. -/
lemma commonNbrWeight_le_nbrWeight_left [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    commonNbrWeight G w a b ≤ nbrWeight G w a := by
  classical
  rw [commonNbrWeight_eq_sum_adj G hab hnot, nbrWeight_eq_sum]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hax : G.Adj a x <;> by_cases hbx : G.Adj b x <;> simp [hax, hbx, hw x]

/-- Upper bound `S_{a, b} ≤ S_b` when `w` is nonnegative, `a ≠ b`, and `¬ G.Adj a b`. -/
lemma commonNbrWeight_le_nbrWeight_right [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    commonNbrWeight G w a b ≤ nbrWeight G w b := by
  classical
  rw [commonNbrWeight_eq_sum_adj G hab hnot, nbrWeight_eq_sum]
  refine sum_le_sum fun x _ ↦ ?_
  by_cases hax : G.Adj a x <;> by_cases hbx : G.Adj b x <;> simp [hax, hbx, hw x]

/-- Combined bound `S_{a, b} ≤ min S_a S_b` when `w` is nonnegative, `a ≠ b`, and `¬ G.Adj a b`.
-/
lemma commonNbrWeight_le_min_nbrWeight [Fintype V] (G : SimpleGraph V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    commonNbrWeight G w a b ≤ min (nbrWeight G w a) (nbrWeight G w b) :=
  le_min (commonNbrWeight_le_nbrWeight_left G hw hab hnot)
    (commonNbrWeight_le_nbrWeight_right G hw hab hnot)

end Weights

section ReductionIdentity

variable {V : Type*}

/-- A `3`-subset of `{v : V // v ≠ b}` is a hyperedge of `BF(G - b)` iff its image in `V` is a
hyperedge of `BF(G)`. -/
lemma map_mem_bfHypergraph_deleteVertex_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (b : V) (e : Finset {v : V // v ≠ b}) :
    e ∈ (bfHypergraph (G.deleteVertex b)).edges ↔
      e.map ⟨Subtype.val, Subtype.val_injective⟩ ∈ (bfHypergraph G).edges := by
  classical
  rw [mem_bfHypergraph_edges_iff, mem_bfHypergraph_edges_iff, card_map]
  refine and_congr_right fun he3 ↦ ?_
  have he3' : #(e.map ⟨Subtype.val, Subtype.val_injective⟩) = 3 := by simpa using he3
  rw [two_le_inducedEdgeCount_iff_three he3, two_le_inducedEdgeCount_iff_three he3']
  constructor
  · rintro ⟨x, hx, y, hy, z, hz, hxy, hyz, hxz, hadj1, hadj2⟩
    refine ⟨x.1, mem_map.mpr ⟨x, hx, rfl⟩, y.1, mem_map.mpr ⟨y, hy, rfl⟩,
      z.1, mem_map.mpr ⟨z, hz, rfl⟩, fun h ↦ hxy (Subtype.ext h), fun h ↦ hyz (Subtype.ext h),
      fun h ↦ hxz (Subtype.ext h), (G.deleteVertex_adj b x y).mp hadj1,
      (G.deleteVertex_adj b x z).mp hadj2⟩
  · rintro ⟨x', hx', y', hy', z', hz', hxy, hyz, hxz, hadj1, hadj2⟩
    rcases mem_map.mp hx' with ⟨x, hx, rfl⟩
    rcases mem_map.mp hy' with ⟨y, hy, rfl⟩
    rcases mem_map.mp hz' with ⟨z, hz, rfl⟩
    exact ⟨x, hx, y, hy, z, hz, fun h ↦ hxy (congrArg Subtype.val h),
      fun h ↦ hyz (congrArg Subtype.val h), fun h ↦ hxz (congrArg Subtype.val h),
      (G.deleteVertex_adj b x y).mpr hadj1, (G.deleteVertex_adj b x z).mpr hadj2⟩

private lemma sum_edges_bfHypergraph_deleteVertex_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (w : V → ℝ) (a b : V) :
    ∑ e ∈ (bfHypergraph (G.deleteVertex b)).edges, ∏ v ∈ e, mergeWeight w a b v =
      (w a + w b) *
        (∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∈ ·),
          ∏ v ∈ e.erase a, w v) +
        ∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∉ ·), ∏ v ∈ e, w v := by
  have hbij :
      ∑ e ∈ (bfHypergraph (G.deleteVertex b)).edges, ∏ v ∈ e, mergeWeight w a b v =
        ∑ e ∈ (bfHypergraph G).edges.filter (b ∉ ·),
          ∏ v ∈ e, (if v = a then w a + w b else w v) := by
    refine sum_bij (fun e _ ↦ e.map ⟨Subtype.val, Subtype.val_injective⟩) ?_ ?_ ?_ ?_
    · intro e he
      refine mem_filter.mpr ⟨(map_mem_bfHypergraph_deleteVertex_iff G b e).mp he, ?_⟩
      intro hb
      rcases mem_map.mp hb with ⟨x, _, hxb⟩
      exact x.2 hxb
    · intro e₁ _ e₂ _ hEq
      exact Finset.map_injective ⟨Subtype.val, Subtype.val_injective⟩ hEq
    · intro e he
      rcases mem_filter.mp he with ⟨heG, hbnot⟩
      let esub : Finset {v : V // v ≠ b} := e.subtype (fun v ↦ v ≠ b)
      have hmap : esub.map ⟨Subtype.val, Subtype.val_injective⟩ = e := by
        ext v
        simp only [esub, mem_map, mem_subtype, Function.Embedding.coeFn_mk, Subtype.exists]
        exact ⟨fun ⟨_, _, hm, h⟩ ↦ h ▸ hm, fun hm ↦ ⟨v, fun h ↦ hbnot (h ▸ hm), hm, rfl⟩⟩
      refine ⟨esub, (map_mem_bfHypergraph_deleteVertex_iff G b esub).mpr (hmap ▸ heG), hmap⟩
    · intro e _
      rw [prod_map]
      refine prod_congr rfl fun v _ ↦ ?_
      by_cases hv : v.1 = a <;> simp [hv]
  rw [hbij, ← sum_filter_add_sum_filter_not ((bfHypergraph G).edges.filter (b ∉ ·)) (a ∈ ·)]
  congr 1
  · rw [mul_sum]
    refine sum_congr rfl fun e he ↦ ?_
    rw [← prod_erase_mul e (fun v ↦ if v = a then w a + w b else w v) (mem_filter.mp he).2,
      mul_comm]
    simp only [↓reduceIte]
    congr 1
    exact prod_congr rfl fun v hv ↦ by simp [(mem_erase.mp hv).1]
  · refine sum_congr rfl fun e he ↦ prod_congr rfl fun v hv ↦ ?_
    have hne : v ≠ a := fun h ↦ (mem_filter.mp he).2 (h ▸ hv)
    simp [hne]

private lemma sum_edges_bfHypergraph_split [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) {a b : V} (hab : a ≠ b) :
    ∑ e ∈ (bfHypergraph G).edges, ∏ v ∈ e, w v =
      w a * w b * commonNbrWeight G w a b +
        w a * (∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∈ ·),
          ∏ v ∈ e.erase a, w v) +
        w b * (∑ e ∈ ((bfHypergraph G).edges.filter (a ∉ ·)).filter (b ∈ ·),
          ∏ v ∈ e.erase b, w v) +
        ∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∉ ·), ∏ v ∈ e, w v := by
  classical
  have h1 := (sum_filter_add_sum_filter_not (bfHypergraph G).edges (b ∈ ·) (∏ v ∈ ·, w v)).symm
  have h2 := (sum_filter_add_sum_filter_not
    ((bfHypergraph G).edges.filter (b ∈ ·)) (a ∈ ·) (∏ v ∈ ·, w v)).symm
  have h3 := (sum_filter_add_sum_filter_not
    ((bfHypergraph G).edges.filter (b ∉ ·)) (a ∈ ·) (∏ v ∈ ·, w v)).symm
  have hcard_ab : ∀ {y : V}, y = a ∨ y = b → #({a, b, y} : Finset V) = 2 := by
    rintro y (h | h) <;> { rw [h]; simp [card_pair hab, card_pair hab.symm] }
  have hab_sum :
      ∑ e ∈ ((bfHypergraph G).edges.filter (b ∈ ·)).filter (a ∈ ·), ∏ v ∈ e, w v =
        w a * w b * commonNbrWeight G w a b := by
    have hmul :
        w a * w b * commonNbrWeight G w a b =
          ∑ x ∈ univ.filter (fun x : V ↦ ({a, b, x} : Finset V) ∈ (bfHypergraph G).edges),
            w a * w b * w x := by
      rw [commonNbrWeight_def, mul_sum, sum_filter]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [mul_ite, mul_zero]; convert rfl
    rw [hmul]
    symm
    refine sum_bij (fun x _ ↦ {a, b, x}) ?_ ?_ ?_ ?_
    · intro x hx
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hx).2, by simp⟩, by simp⟩
    · intro x₁ hx₁ x₂ _ hEq
      have h1_mem := (mem_bfHypergraph_edges_iff.mp (mem_filter.mp hx₁).2).1
      have hne_a : x₁ ≠ a := fun h ↦ by have := hcard_ab (Or.inl h); omega
      have hne_b : x₁ ≠ b := fun h ↦ by have := hcard_ab (Or.inr h); omega
      have hmem : x₁ ∈ ({a, b, x₂} : Finset V) := by rw [← hEq]; simp
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd rfl hne_a
      · exact absurd rfl hne_b
      · rfl
    · intro e he
      rcases mem_filter.mp he with ⟨he1, hae⟩
      rcases mem_filter.mp he1 with ⟨heG, hbe⟩
      have he3 : #e = 3 := (mem_bfHypergraph_edges_iff.mp heG).1
      have hcard1 : #((e.erase a).erase b) = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hab.symm, hbe⟩), card_erase_of_mem hae, he3]
      rcases card_eq_one.mp hcard1 with ⟨x, hx⟩
      have hx_mem : x ∈ (e.erase a).erase b := by rw [hx]; exact mem_singleton_self x
      have hxe : x ∈ e := mem_of_mem_erase (mem_of_mem_erase hx_mem)
      have hxb : x ≠ b := ne_of_mem_erase hx_mem
      have hxa : x ≠ a := ne_of_mem_erase (mem_of_mem_erase hx_mem)
      have he_eq : {a, b, x} = e := by
        refine eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
        · simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl <;> assumption
        · rw [he3, card_insert_of_notMem (by simp [hab, hxa.symm]), card_pair hxb.symm]
      exact ⟨x, mem_filter.mpr ⟨mem_univ x, he_eq ▸ heG⟩, he_eq⟩
    · intro x hx
      have he3 : #({a, b, x} : Finset V) = 3 :=
        (mem_bfHypergraph_edges_iff.mp (mem_filter.mp hx).2).1
      have hxa : a ≠ x := fun h ↦ by have := hcard_ab (Or.inl h.symm); omega
      have hxb : b ≠ x := fun h ↦ by have := hcard_ab (Or.inr h.symm); omega
      rw [prod_insert (by simp [hab, hxa]), prod_pair hxb]; ring
  have ha_sum :
      ∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∈ ·), ∏ v ∈ e, w v =
        w a * ∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∈ ·),
          ∏ v ∈ e.erase a, w v := by
    rw [mul_sum]
    exact sum_congr rfl fun e he ↦ by rw [← prod_erase_mul e w (mem_filter.mp he).2, mul_comm]
  have hb_sum :
      ∑ e ∈ ((bfHypergraph G).edges.filter (b ∈ ·)).filter (a ∉ ·), ∏ v ∈ e, w v =
        w b * ∑ e ∈ ((bfHypergraph G).edges.filter (a ∉ ·)).filter (b ∈ ·),
          ∏ v ∈ e.erase b, w v := by
    have hfilt :
        ((bfHypergraph G).edges.filter (b ∈ ·)).filter (a ∉ ·) =
          ((bfHypergraph G).edges.filter (a ∉ ·)).filter (b ∈ ·) := by
      ext e; simp only [mem_filter]; tauto
    rw [hfilt, mul_sum]
    exact sum_congr rfl fun e he ↦ by rw [← prod_erase_mul e w (mem_filter.mp he).2, mul_comm]
  rw [h1, h2, h3, hab_sum, ha_sum, hb_sum]; ring

private lemma nbrWeight_eq_sum_erase [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    nbrWeight G w a = ∑ x ∈ (univ.erase a).erase b, if G.Adj a x then w x else 0 := by
  rw [nbrWeight_eq_sum]
  have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  rw [← add_sum_erase univ _ (mem_univ a), ← add_sum_erase (univ.erase a) _ hb_mem]
  simp [hnot]

private lemma sum_adj_split [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → ℝ) {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) (φ : ℝ → ℝ → ℝ) :
    ∑ x : V, ∑ y : V, (if G.Adj x y then φ (w x) (w y) else 0) =
      (∑ x ∈ (univ.erase a).erase b, if G.Adj a x then φ (w a) (w x) + φ (w x) (w a) else 0) +
        (∑ x ∈ (univ.erase a).erase b, if G.Adj b x then φ (w b) (w x) + φ (w x) (w b) else 0) +
        ∑ x ∈ (univ.erase a).erase b, ∑ y ∈ (univ.erase a).erase b,
          if G.Adj x y then φ (w x) (w y) else 0 := by
  let W : Finset V := (univ.erase a).erase b
  have hb_mem : b ∈ univ.erase a := mem_erase.mpr ⟨hab.symm, mem_univ _⟩
  have hnot_ba : ¬ G.Adj b a := fun h ↦ hnot h.symm
  have hrow : ∀ f : V → ℝ, ∑ y : V, f y = f a + f b + ∑ y ∈ W, f y := fun f ↦ by
    rw [← add_sum_erase univ f (mem_univ a), ← add_sum_erase (univ.erase a) f hb_mem]; ring
  rw [hrow (fun x ↦ ∑ y : V, if G.Adj x y then φ (w x) (w y) else 0), hrow, hrow]
  simp only [G.loopless.irrefl, hnot, hnot_ba, ↓reduceIte, zero_add]
  have hW : ∑ x ∈ W, ∑ y : V, (if G.Adj x y then φ (w x) (w y) else 0) =
      (∑ x ∈ W, if G.Adj a x then φ (w x) (w a) else 0) +
        (∑ x ∈ W, if G.Adj b x then φ (w x) (w b) else 0) +
        ∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then φ (w x) (w y) else 0 := by
    have hin : ∀ x ∈ W, ∑ y : V, (if G.Adj x y then φ (w x) (w y) else 0) =
        (if G.Adj a x then φ (w x) (w a) else 0) +
          (if G.Adj b x then φ (w x) (w b) else 0) +
          ∑ y ∈ W, if G.Adj x y then φ (w x) (w y) else 0 := fun x _ ↦ by
      rw [hrow]; simp only [G.adj_comm x a, G.adj_comm x b]
    rw [sum_congr rfl hin, sum_add_distrib, sum_add_distrib]
  rw [hW, ← add_assoc]
  have hp : ∀ u : V,
      (∑ x ∈ W, if G.Adj u x then φ (w u) (w x) else 0) +
        (∑ x ∈ W, if G.Adj u x then φ (w x) (w u) else 0) =
      ∑ x ∈ W, if G.Adj u x then φ (w u) (w x) + φ (w x) (w u) else 0 := fun u ↦ by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  linarith [hp a, hp b]

private lemma sum_adj_deleteVertex_split [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : a ≠ b)
    [DecidableRel (G.deleteVertex b).Adj] (φ : ℝ → ℝ → ℝ) :
    ∑ x : {v : V // v ≠ b}, ∑ y : {v : V // v ≠ b},
        (if (G.deleteVertex b).Adj x y then φ (mergeWeight w a b x) (mergeWeight w a b y) else 0) =
      (∑ x ∈ (univ.erase a).erase b,
          if G.Adj a x then φ (w a + w b) (w x) + φ (w x) (w a + w b) else 0) +
        ∑ x ∈ (univ.erase a).erase b, ∑ y ∈ (univ.erase a).erase b,
          if G.Adj x y then φ (w x) (w y) else 0 := by
  let W : Finset V := (univ.erase a).erase b
  let ha : {v : V // v ≠ b} := ⟨a, hab⟩
  let f : {v : V // v ≠ b} → {v : V // v ≠ b} → ℝ := fun x y ↦
    if (G.deleteVertex b).Adj x y then φ (mergeWeight w a b x) (mergeWeight w a b y) else 0
  have hsum : ∀ g : {v : V // v ≠ b} → ℝ, ∑ x, g x = g ha + ∑ x ∈ univ.erase ha, g x := fun g ↦
    (add_sum_erase univ g (mem_univ ha)).symm
  have hbij : ∀ g : V → ℝ, ∑ x ∈ univ.erase ha, g x.1 = ∑ x ∈ W, g x := fun g ↦
    sum_bij (fun x _ ↦ x.1)
      (fun x hx ↦ mem_erase.mpr ⟨x.2, mem_erase.mpr ⟨fun hxa ↦ (mem_erase.mp hx).1
        (Subtype.ext hxa), mem_univ _⟩⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun x hx ↦ ⟨⟨x, (mem_erase.mp hx).1⟩, mem_erase.mpr
        ⟨fun h ↦ (mem_erase.mp (mem_erase.mp hx).2).1 (congrArg Subtype.val h), mem_univ _⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have hha : mergeWeight w a b ha = w a + w b := mergeWeight_apply_eq rfl
  rw [hsum (fun x ↦ ∑ y, f x y), hsum (f ha)]
  have h0 : f ha ha = 0 := by change (if (G.deleteVertex b).Adj ha ha then _ else 0) = 0; simp
  have hrow_a : ∑ y ∈ univ.erase ha, f ha y =
      ∑ x ∈ W, if G.Adj a x then φ (w a + w b) (w x) else 0 := by
    rw [← hbij (fun x ↦ if G.Adj a x then φ (w a + w b) (w x) else 0)]
    refine sum_congr rfl fun y hy ↦ ?_
    have hya : y.1 ≠ a := fun h ↦ (mem_erase.mp hy).1 (Subtype.ext h)
    change (if (G.deleteVertex b).Adj ha y then
      φ (mergeWeight w a b ha) (mergeWeight w a b y) else 0) = _
    rw [hha, mergeWeight_apply_ne hya]
    by_cases hG : G.Adj a y.1 <;> simp [ha, hG]
  have hrow_rest : ∑ x ∈ univ.erase ha, ∑ y, f x y =
      (∑ x ∈ W, if G.Adj a x then φ (w x) (w a + w b) else 0) +
        ∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then φ (w x) (w y) else 0 := by
    have hx_split : ∀ x ∈ univ.erase ha, ∑ y, f x y =
        (if G.Adj a x.1 then φ (w x.1) (w a + w b) else 0) +
          ∑ y ∈ W, if G.Adj x.1 y then φ (w x.1) (w y) else 0 := fun x hx ↦ by
      have hxa : x.1 ≠ a := fun h ↦ (mem_erase.mp hx).1 (Subtype.ext h)
      rw [hsum (f x)]
      congr 1
      · change (if (G.deleteVertex b).Adj x ha then
          φ (mergeWeight w a b x) (mergeWeight w a b ha) else 0) = _
        rw [mergeWeight_apply_ne hxa, hha]
        by_cases hG : G.Adj a x.1 <;> simp [ha, G.adj_comm x.1 a, hG]
      · rw [← hbij (fun y ↦ if G.Adj x.1 y then φ (w x.1) (w y) else 0)]
        refine sum_congr rfl fun y hy ↦ ?_
        have hya : y.1 ≠ a := fun h ↦ (mem_erase.mp hy).1 (Subtype.ext h)
        change (if (G.deleteVertex b).Adj x y then
          φ (mergeWeight w a b x) (mergeWeight w a b y) else 0) = _
        rw [mergeWeight_apply_ne hxa, mergeWeight_apply_ne hya]
        by_cases hG : G.Adj x.1 y.1 <;> simp [hG]
    rw [sum_congr rfl hx_split, sum_add_distrib,
      hbij (fun x ↦ if G.Adj a x then φ (w x) (w a + w b) else 0),
      hbij (fun x ↦ ∑ y ∈ W, if G.Adj x y then φ (w x) (w y) else 0)]
  rw [h0, zero_add, hrow_a, hrow_rest, ← add_assoc]
  congr 1
  rw [← sum_add_distrib]
  exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring

private lemma bfLagrangian_deleteVertex_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (w : V → ℝ) {a b : V} (hab : a ≠ b)
    (hnot : ¬ G.Adj a b) :
    bfLagrangian (G.deleteVertex b) (mergeWeight w a b) =
      ((w a + w b) *
        (∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∈ ·), ∏ v ∈ e.erase a, w v) +
        ∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∉ ·), ∏ v ∈ e, w v) +
      ((1 : ℝ) / 2) * ((w a + w b) ^ 2 * nbrWeight G w a +
        (w a + w b) * (∑ x ∈ (univ.erase a).erase b, if G.Adj a x then (w x) ^ 2 else 0) +
        ∑ x ∈ (univ.erase a).erase b, ∑ y ∈ (univ.erase a).erase b,
          if G.Adj x y then (w x) ^ 2 * w y else 0) -
      ((1 : ℝ) / 8) * (2 * (w a + w b) * nbrWeight G w a +
        ∑ x ∈ (univ.erase a).erase b, ∑ y ∈ (univ.erase a).erase b,
          if G.Adj x y then w x * w y else 0) ^ 2 := by
  let _ := SimpleGraph.instDecidableRelDeleteVertexAdj G b
  let W : Finset V := (univ.erase a).erase b
  have hSa := nbrWeight_eq_sum_erase G w hab hnot
  rw [bfLagrangian_eq_double_sum, TauCeti.UniformHypergraph.lagrangianPoly_def,
    sum_edges_bfHypergraph_deleteVertex_eq G w a b,
    sum_adj_deleteVertex_split G w hab (fun u v ↦ u ^ 2 * v),
    sum_adj_deleteVertex_split G w hab (fun u v ↦ u * v)]
  have h1 :
      ∑ x ∈ W, (if G.Adj a x then (w a + w b) ^ 2 * w x + (w x) ^ 2 * (w a + w b) else 0) =
        (w a + w b) ^ 2 * nbrWeight G w a +
          (w a + w b) * ∑ x ∈ W, if G.Adj a x then (w x) ^ 2 else 0 := by
    rw [hSa, mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  have h2 :
      ∑ x ∈ W, (if G.Adj a x then (w a + w b) * w x + w x * (w a + w b) else 0) =
        2 * (w a + w b) * nbrWeight G w a := by
    rw [hSa, mul_sum]
    exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  rw [h1, h2]

/-- Exact algebraic reduction identity for
`w a * L_{BF}(G - b) + w b * L_{BF}(G - a) - (w a + w b) * L_{BF}(G)` whenever `a ≠ b` and
`¬ G.Adj a b` (, lines 88–89). -/
theorem bfLagrangian_reduce_identity [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (w : V → ℝ) {a b : V} (hab : a ≠ b) (hnot : ¬ G.Adj a b) :
    w a * bfLagrangian (G.deleteVertex b) (mergeWeight w a b) +
        w b * bfLagrangian (G.deleteVertex a) (mergeWeight w b a) -
        (w a + w b) * bfLagrangian G w =
      w a * w b * (w a + w b) *
        (((1 : ℝ) / 2) * (nbrWeight G w a + nbrWeight G w b -
          (nbrWeight G w a - nbrWeight G w b) ^ 2) - commonNbrWeight G w a b) := by
  classical
  let W : Finset V := (univ.erase a).erase b
  have hW_symm : (univ.erase b).erase a = W := by ext x; simp only [W, mem_erase]; tauto
  have hH0_symm : ((bfHypergraph G).edges.filter (a ∉ ·)).filter (b ∉ ·) =
      ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∉ ·) := by
    ext e; simp only [mem_filter]; tauto
  have hSa := nbrWeight_eq_sum_erase G w hab hnot
  have hSb : nbrWeight G w b = ∑ x ∈ W, if G.Adj b x then w x else 0 :=
    hW_symm ▸ nbrWeight_eq_sum_erase G w hab.symm (fun h ↦ hnot h.symm)
  have hlin1 : ∀ u, nbrWeight G w u = (∑ x ∈ W, if G.Adj u x then w x else 0) →
      ∑ x ∈ W, (if G.Adj u x then (w u) ^ 2 * w x + (w x) ^ 2 * w u else 0) =
        (w u) ^ 2 * nbrWeight G w u + w u * ∑ x ∈ W, if G.Adj u x then (w x) ^ 2 else 0 :=
    fun u hSu ↦ by
      rw [hSu, mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  have hlin2 : ∀ u, nbrWeight G w u = (∑ x ∈ W, if G.Adj u x then w x else 0) →
      ∑ x ∈ W, (if G.Adj u x then w u * w x + w x * w u else 0) = 2 * w u * nbrWeight G w u :=
    fun u hSu ↦ by rw [hSu, mul_sum]; exact sum_congr rfl fun x _ ↦ by split_ifs <;> ring
  have hC2_G :
      ∑ x : V, ∑ y : V, (if G.Adj x y then (w x) ^ 2 * w y else 0) =
        (w a) ^ 2 * nbrWeight G w a + w a * (∑ x ∈ W, if G.Adj a x then (w x) ^ 2 else 0) +
          (w b) ^ 2 * nbrWeight G w b + w b * (∑ x ∈ W, if G.Adj b x then (w x) ^ 2 else 0) +
          ∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then (w x) ^ 2 * w y else 0 := by
    rw [sum_adj_split G w hab hnot (fun u v ↦ u ^ 2 * v), hlin1 a hSa, hlin1 b hSb]; ring
  have hE_G :
      ∑ x : V, ∑ y : V, (if G.Adj x y then w x * w y else 0) =
        2 * w a * nbrWeight G w a + 2 * w b * nbrWeight G w b +
          ∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then w x * w y else 0 := by
    rw [sum_adj_split G w hab hnot (fun u v ↦ u * v), hlin2 a hSa, hlin2 b hSb]
  have hLG :
      bfLagrangian G w =
        (w a * w b * commonNbrWeight G w a b +
          w a * (∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∈ ·),
            ∏ v ∈ e.erase a, w v) +
          w b * (∑ e ∈ ((bfHypergraph G).edges.filter (a ∉ ·)).filter (b ∈ ·),
            ∏ v ∈ e.erase b, w v) +
          ∑ e ∈ ((bfHypergraph G).edges.filter (b ∉ ·)).filter (a ∉ ·), ∏ v ∈ e, w v) +
        ((1 : ℝ) / 2) * ((w a) ^ 2 * nbrWeight G w a +
          w a * (∑ x ∈ W, if G.Adj a x then (w x) ^ 2 else 0) +
          (w b) ^ 2 * nbrWeight G w b + w b * (∑ x ∈ W, if G.Adj b x then (w x) ^ 2 else 0) +
          ∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then (w x) ^ 2 * w y else 0) -
        ((1 : ℝ) / 8) * (2 * w a * nbrWeight G w a + 2 * w b * nbrWeight G w b +
          ∑ x ∈ W, ∑ y ∈ W, if G.Adj x y then w x * w y else 0) ^ 2 := by
    rw [bfLagrangian_eq_double_sum, TauCeti.UniformHypergraph.lagrangianPoly_def,
      sum_edges_bfHypergraph_split G w hab, hC2_G, hE_G]
  rw [hLG, bfLagrangian_deleteVertex_eq G w hab hnot,
    bfLagrangian_deleteVertex_eq G w hab.symm (fun h ↦ hnot h.symm), hW_symm, hH0_symm]
  ring

end ReductionIdentity

end Papers.arxiv_2507_17666
