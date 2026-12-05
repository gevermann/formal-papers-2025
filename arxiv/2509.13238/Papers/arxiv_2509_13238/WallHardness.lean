module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Ramya, Pratik Shastri, "On the Hardness
   of Order Finding and Equivalence Testing for ROABPs", arXiv:2509.13238,
   https://arxiv.org/abs/2509.13238. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_13238.WallCompleteness

import Mathlib.Data.Fin.Tuple.Sort

/-!
# Soundness and Unconditional NP-Hardness of `CutWidth3` and `LinearRankWidth`

This module proves the unified soundness theorem (`wallSimpleGraph_soundness`) for the brick-slab
wall reduction and derives unconditionally under standard Lean axioms that both subcubic cutwidth
(`CutWidth3`, Problem 2.6, `preliminaries.tex:44-46`) and linear rank-width over any field `F`
(`LinearRankWidth F`, Problem 2.8, `preliminaries.tex:56-58`) are `NP`-hard.

## Main results

* `Papers.arxiv_2509_13238.WallReduction.toCutWidth3_mem_iff`: correctness of
  `CutWidth ≤_p CutWidth3`.
* `Papers.arxiv_2509_13238.WallReduction.toLinearRankWidth_mem_iff`: correctness of
  `CutWidth ≤_p LinearRankWidth F` uniformly over every field `F`.
* `Papers.arxiv_2509_13238.CutWidth3_npHard`: `NPHard encCutWidth CutWidth3`.
* `Papers.arxiv_2509_13238.LinearRankWidth_npHard`:
  `∀ (F : Type*) [Field F], NPHard encLinearRankWidth (LinearRankWidth F)`.
-/

public section

namespace Papers.arxiv_2509_13238

open Finset Cslib.Complexity

namespace WallReduction

/-! ### Unified Soundness of the Brick-Slab Wall Reduction -/

section Soundness

/-- Starting column of slab `s : Fin (2 * Q)`: `s < Q` is left wing, `Q ≤ s` is right wing. -/
private def slabCol (Q : ℕ) (s : Fin (2 * Q)) : ℕ :=
  if s.val < Q then 3 * s.val else 3 * Q + 2 + 3 * (s.val - Q)

private theorem slabCol_left_le {Q : ℕ} {s : Fin (2 * Q)} (hs : s.val < Q) :
    slabCol Q s + 1 + 2 ≤ 3 * Q := by
  simp only [slabCol, ite_eq_left hs]; omega

private theorem slabCol_right_ge {Q : ℕ} {s : Fin (2 * Q)} (hs : ¬ s.val < Q) :
    3 * Q + 2 ≤ slabCol Q s := by
  simp only [slabCol, ite_eq_right hs]; omega

private theorem slabCol_add_one_lt {C m : ℕ} (s : Fin (2 * wingSlabs C m)) :
    slabCol (wingSlabs C m) s + 1 < wallCols C m := by
  rw [wallCols_eq]; simp only [slabCol]; split_ifs <;> have := s.isLt <;> omega

private theorem slabCol_dist_ge_two {Q : ℕ} {s₁ s₂ : Fin (2 * Q)} (hne : s₁ ≠ s₂) :
    slabCol Q s₁ + 2 < slabCol Q s₂ ∨ slabCol Q s₂ + 2 < slabCol Q s₁ := by
  have hne' : s₁.val ≠ s₂.val := Fin.val_ne_of_ne hne
  simp only [slabCol]
  split_ifs <;> omega

/-- The `2 * M` vertices of slab `s` in wall `v`. -/
private def slabVerts {C n m : ℕ} (v : Fin n) (s : Fin (2 * wingSlabs C m)) :
    Finset (WallVert n (wallHeight C m) (wallCols C m)) :=
  Finset.univ.filter fun a =>
    a.1 = v ∧ (a.2.2.val = slabCol (wingSlabs C m) s ∨ a.2.2.val = slabCol (wingSlabs C m) s + 1)

/-- Every 2-column brick slab is connected: if `P` splits `slabVerts v s`, some internal edge of
the slab crosses `(P, Pᶜ)`. -/
private theorem slab_split_exists_edge {C n : ℕ} {es : List (ℕ × ℕ)}
    {hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n}
    (P : Finset (WallVert n (wallHeight C es.length) (wallCols C es.length)))
    (v : Fin n) (s : Fin (2 * wingSlabs C es.length))
    (h1 : ∃ a ∈ slabVerts v s, a ∈ P) (h2 : ∃ b ∈ slabVerts v s, b ∉ P) :
    ∃ a ∈ slabVerts v s, ∃ b ∈ slabVerts v s,
      a ∈ P ∧ b ∈ Pᶜ ∧ (wallSimpleGraph C n es hes).Adj a b := by
  let M := wallHeight C es.length
  let Q := wingSlabs C es.length
  let L := wallCols C es.length
  let W := wallSimpleGraph C n es hes
  let c0 := slabCol Q s
  have hc0_lt : c0 < L := Nat.lt_of_succ_lt (slabCol_add_one_lt (C := C) (m := es.length) s)
  have hc1_lt : c0 + 1 < L := slabCol_add_one_lt s
  have hMpos : 0 < M := wallHeight_pos C es.length
  by_contra hno
  push Not at hno
  have hagree : ∀ (a b : WallVert n M L), a ∈ slabVerts v s → b ∈ slabVerts v s →
      W.Adj a b → (a ∈ P ↔ b ∈ P) := by
    intro a b ha hb hadj
    constructor
    · intro haP; by_contra hbP; exact hno a ha b hb haP (Finset.mem_compl.mpr hbP) hadj
    · intro hbP; by_contra haP; exact hno b hb a ha hbP (Finset.mem_compl.mpr haP) hadj.symm
  have hmem0 : ∀ r : Fin M, (v, r, ⟨c0, hc0_lt⟩) ∈ slabVerts v s := fun r =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩
  have hmem1 : ∀ r : Fin M, (v, r, ⟨c0 + 1, hc1_lt⟩) ∈ slabVerts v s := fun r =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inr rfl⟩
  have hhoriz : ∀ r : Fin M, W.Adj (v, r, ⟨c0, hc0_lt⟩) (v, r, ⟨c0 + 1, hc1_lt⟩) := fun r =>
    Or.inl ⟨rfl, rfl, Or.inl rfl⟩
  have hv0 : ∀ (r : ℕ) (hr : r + 1 < M), r % 2 = 0 →
      W.Adj (v, ⟨r, by omega⟩, ⟨c0, hc0_lt⟩) (v, ⟨r + 1, hr⟩, ⟨c0, hc0_lt⟩) := by
    intro r hr hpar
    refine Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩)
    dsimp only [c0, slabCol]
    by_cases hs : s.val < Q
    · rw [ite_eq_left hs]; exact ⟨s.val, hs, Or.inl ⟨rfl, hpar⟩⟩
    · rw [ite_eq_right hs]
      exact ⟨s.val - Q, by have := s.isLt; omega, Or.inr (Or.inr (Or.inl ⟨rfl, hpar⟩))⟩
  have hv1 : ∀ (r : ℕ) (hr : r + 1 < M), r % 2 = 1 →
      W.Adj (v, ⟨r, by omega⟩, ⟨c0 + 1, hc1_lt⟩) (v, ⟨r + 1, hr⟩, ⟨c0 + 1, hc1_lt⟩) := by
    intro r hr hpar
    refine Or.inr (Or.inl ⟨rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩)
    dsimp only [c0, slabCol]
    by_cases hs : s.val < Q
    · rw [ite_eq_left hs]; exact ⟨s.val, hs, Or.inr (Or.inl ⟨rfl, hpar⟩)⟩
    · rw [ite_eq_right hs]
      exact ⟨s.val - Q, by have := s.isLt; omega, Or.inr (Or.inr (Or.inr ⟨by omega, hpar⟩))⟩
  have hall : ∀ (r : ℕ) (hr : r < M),
      ((v, ⟨r, hr⟩, ⟨c0, hc0_lt⟩) ∈ P ↔ (v, ⟨0, hMpos⟩, ⟨c0, hc0_lt⟩) ∈ P) ∧
      ((v, ⟨r, hr⟩, ⟨c0 + 1, hc1_lt⟩) ∈ P ↔ (v, ⟨0, hMpos⟩, ⟨c0, hc0_lt⟩) ∈ P) := by
    intro r
    induction r with
    | zero =>
      intro hr
      exact ⟨Iff.rfl, (hagree _ _ (hmem0 _) (hmem1 _) (hhoriz _)).symm⟩
    | succ r ih =>
      intro hr
      obtain ⟨ih0, ih1⟩ := ih (by omega)
      by_cases hpar : r % 2 = 0
      · have hstep0 : (v, ⟨r + 1, hr⟩, ⟨c0, hc0_lt⟩) ∈ P ↔ (v, ⟨r, by omega⟩, ⟨c0, hc0_lt⟩) ∈ P :=
          (hagree _ _ (hmem0 _) (hmem0 _) (hv0 r hr hpar)).symm
        have hstep1 : (v, ⟨r + 1, hr⟩, ⟨c0 + 1, hc1_lt⟩) ∈ P ↔ (v, ⟨r + 1, hr⟩, ⟨c0, hc0_lt⟩) ∈ P :=
          (hagree _ _ (hmem0 _) (hmem1 _) (hhoriz _)).symm
        exact ⟨hstep0.trans ih0, hstep1.trans (hstep0.trans ih0)⟩
      · have hpar1 : r % 2 = 1 := by omega
        have hstep1 : (v, ⟨r + 1, hr⟩, ⟨c0 + 1, hc1_lt⟩) ∈ P ↔
            (v, ⟨r, by omega⟩, ⟨c0 + 1, hc1_lt⟩) ∈ P :=
          (hagree _ _ (hmem1 _) (hmem1 _) (hv1 r hr hpar1)).symm
        have hstep0 : (v, ⟨r + 1, hr⟩, ⟨c0, hc0_lt⟩) ∈ P ↔ (v, ⟨r + 1, hr⟩, ⟨c0 + 1, hc1_lt⟩) ∈ P :=
          hagree _ _ (hmem0 _) (hmem1 _) (hhoriz _)
        exact ⟨hstep0.trans (hstep1.trans ih1), hstep1.trans ih1⟩
  have hmem_iff : ∀ a ∈ slabVerts v s, a ∈ P ↔ (v, ⟨0, hMpos⟩, ⟨c0, hc0_lt⟩) ∈ P := by
    intro a ha
    obtain ⟨hav, hcol | hcol⟩ := (Finset.mem_filter.mp ha).2
    · have haeq : a = (v, a.2.1, ⟨c0, hc0_lt⟩) :=
        Prod.ext hav (Prod.ext rfl (Fin.ext hcol))
      rw [haeq]; exact (hall a.2.1.val a.2.1.isLt).1
    · have haeq : a = (v, a.2.1, ⟨c0 + 1, hc1_lt⟩) :=
        Prod.ext hav (Prod.ext rfl (Fin.ext hcol))
      rw [haeq]; exact (hall a.2.1.val a.2.1.isLt).2
  obtain ⟨a, ha, haP⟩ := h1
  obtain ⟨b, hb, hbP⟩ := h2
  exact hbP ((hmem_iff b hb).mpr ((hmem_iff a ha).mp haP))

/-- Among any collection `T` of more than `target` slabs in a single wall `v`, at least one slab
lies completely in `P` or completely in `Pᶜ`. -/
private theorem exists_unsplit_slab {C n : ℕ} {es : List (ℕ × ℕ)}
    {hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n}
    (metric : Finset (WallVert n (wallHeight C es.length) (wallCols C es.length)) → ℕ)
    (hmetric : ∀ (P : Finset (WallVert n (wallHeight C es.length) (wallCols C es.length)))
      (k : ℕ) (a b : Fin k → WallVert n (wallHeight C es.length) (wallCols C es.length)),
      (∀ i, a i ∈ P) → (∀ i, b i ∈ Pᶜ) →
      (∀ i, (wallSimpleGraph C n es hes).Adj (a i) (b i)) →
      (∀ i j, i < j → ¬ (wallSimpleGraph C n es hes).Adj (a i) (b j)) → k ≤ metric P)
    (P : Finset (WallVert n (wallHeight C es.length) (wallCols C es.length)))
    (v : Fin n) (T : Finset (Fin (2 * wingSlabs C es.length)))
    {target : ℕ} (hP : metric P ≤ target) (hT : target < T.card) :
    ∃ s ∈ T, slabVerts v s ⊆ P ∨ slabVerts v s ⊆ Pᶜ := by
  classical
  by_contra hall
  push Not at hall
  have hsplit : ∀ s ∈ T,
      ∃ p : WallVert n (wallHeight C es.length) (wallCols C es.length) ×
          WallVert n (wallHeight C es.length) (wallCols C es.length),
        p.1 ∈ slabVerts v s ∧ p.2 ∈ slabVerts v s ∧ p.1 ∈ P ∧ p.2 ∈ Pᶜ ∧
          (wallSimpleGraph C n es hes).Adj p.1 p.2 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hall s hs
    rw [Finset.not_subset] at h1 h2
    obtain ⟨b, hb, hbP⟩ := h1
    obtain ⟨a, ha, haPc⟩ := h2
    have haP : a ∈ P := by simpa using haPc
    obtain ⟨x, hx, y, hy, hxP, hyPc, hadj⟩ := slab_split_exists_edge P v s ⟨a, ha, haP⟩ ⟨b, hb, hbP⟩
    exact ⟨(x, y), hx, hy, hxP, hyPc, hadj⟩
  let eT : Fin T.card ≃ T := (Fintype.equivFinOfCardEq (by simp)).symm
  let pick (i : Fin T.card) := Classical.choose (hsplit (eT i).1 (eT i).2)
  have hpick (i : Fin T.card) :
      (pick i).1 ∈ slabVerts v (eT i).1 ∧ (pick i).2 ∈ slabVerts v (eT i).1 ∧
        (pick i).1 ∈ P ∧ (pick i).2 ∈ Pᶜ ∧ (wallSimpleGraph C n es hes).Adj (pick i).1 (pick i).2 :=
    Classical.choose_spec (hsplit (eT i).1 (eT i).2)
  have hle := hmetric P T.card (fun i => (pick i).1) (fun i => (pick i).2)
    (fun i => (hpick i).2.2.1) (fun i => (hpick i).2.2.2.1) (fun i => (hpick i).2.2.2.2)
    (fun i j hij hadj => by
      have hne : (eT i).1 ≠ (eT j).1 := fun h =>
        (ne_of_lt hij) (eT.injective (Subtype.ext h))
      have hdist := slabCol_dist_ge_two hne
      have hc1 := (Finset.mem_filter.mp (hpick i).1).2.2
      have hc2 := (Finset.mem_filter.mp (hpick j).2.1).2.2
      have hv1 := (Finset.mem_filter.mp (hpick i).1).2.1
      have hv2 := (Finset.mem_filter.mp (hpick j).2.1).2.1
      rcases hadj with ⟨_, _, h | h⟩ | ⟨_, h, _⟩ | ⟨_, _, _, eIdx, _, _, he⟩
      · rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rcases hdist with hd | hd <;> omega
      · rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rcases hdist with hd | hd <;> omega
      · have hval := congrArg Fin.val h
        rcases hc1 with h1 | h1 <;> rcases hc2 with h2 | h2 <;> rcases hdist with hd | hd <;> omega
      · have hlt := hes (es[eIdx.val]) (List.getElem_mem eIdx.isLt)
        have hvv := congrArg Fin.val (hv1.trans hv2.symm)
        rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega)
  omega

/-- Walking horizontally along row `r` of wall `v` from `c₁ ∈ P` to `c₂ ∈ Pᶜ` (`c₁ < c₂`) yields a
crossing horizontal edge `(c, c + 1)` inside `[c₁, c₂]`. -/
private theorem exists_horiz_crossing_right {n M L : ℕ} (P : Finset (WallVert n M L))
    (v : Fin n) (r : Fin M) {c₁ c₂ : Fin L} (hlt : c₁.val < c₂.val)
    (h1 : (v, r, c₁) ∈ P) (h2 : (v, r, c₂) ∉ P) :
    ∃ (c : ℕ) (hc : c + 1 < L), c₁.val ≤ c ∧ c + 1 ≤ c₂.val ∧
      (v, r, ⟨c, by omega⟩) ∈ P ∧ (v, r, ⟨c + 1, hc⟩) ∉ P := by
  have haux : ∀ d : ℕ, ∀ (c : ℕ) (hc : c + d < L),
      (v, r, ⟨c, by omega⟩) ∈ P → (v, r, ⟨c + d, hc⟩) ∉ P →
      ∃ (x : ℕ) (hx : x + 1 < L), c ≤ x ∧ x + 1 ≤ c + d ∧
        (v, r, ⟨x, by omega⟩) ∈ P ∧ (v, r, ⟨x + 1, hx⟩) ∉ P := by
    intro d
    induction d with
    | zero => intro c _ hp hnp; exact absurd hp hnp
    | succ d ih =>
      intro c hc hp hnp
      by_cases hmid : (v, r, ⟨c + 1, by omega⟩) ∈ P
      · obtain ⟨x, hx, hcx, hxd, hxp, hxnp⟩ :=
        ih (c + 1) (by omega) hmid (by simpa [add_assoc, add_comm 1 d] using hnp)
        exact ⟨x, hx, by omega, by omega, hxp, hxnp⟩
      · exact ⟨c, by omega, le_rfl, by omega, hp, hmid⟩
  have hres := haux (c₂.val - c₁.val) c₁.val (by omega)
    (by convert h1) (by convert h2; omega)
  obtain ⟨x, hx, h1x, h2x, hxp, hxnp⟩ := hres
  exact ⟨x, hx, h1x, by omega, hxp, hxnp⟩

/-- Walking horizontally along row `r` of wall `v` from `c₁ ∈ P` to `c₂ ∈ Pᶜ` (`c₂ < c₁`) yields a
crossing horizontal edge `(c, c - 1)` inside `[c₂, c₁]`. -/
private theorem exists_horiz_crossing_left {n M L : ℕ} (P : Finset (WallVert n M L))
    (v : Fin n) (r : Fin M) {c₁ c₂ : Fin L} (hlt : c₂.val < c₁.val)
    (h1 : (v, r, c₁) ∈ P) (h2 : (v, r, c₂) ∉ P) :
    ∃ (c : ℕ) (hc : c < L), c₂.val + 1 ≤ c ∧ c ≤ c₁.val ∧
      (v, r, ⟨c, hc⟩) ∈ P ∧ (v, r, ⟨c - 1, by omega⟩) ∉ P := by
  have haux : ∀ d : ℕ, ∀ (c : ℕ) (hc : c + d < L),
      (v, r, ⟨c + d, hc⟩) ∈ P → (v, r, ⟨c, by omega⟩) ∉ P →
      ∃ (x : ℕ) (hx : x < L), c + 1 ≤ x ∧ x ≤ c + d ∧
        (v, r, ⟨x, hx⟩) ∈ P ∧ (v, r, ⟨x - 1, by omega⟩) ∉ P := by
    intro d
    induction d with
    | zero => intro c _ hp hnp; exact absurd hp hnp
    | succ d ih =>
      intro c hc hp hnp
      by_cases hmid : (v, r, ⟨c + d, by omega⟩) ∈ P
      · obtain ⟨x, hx, hcx, hxd, hxp, hxnp⟩ := ih c (by omega) hmid hnp
        exact ⟨x, hx, hcx, by omega, hxp, hxnp⟩
      · exact ⟨c + d + 1, hc, by omega, le_rfl, hp, by simpa using hmid⟩
  have hres := haux (c₁.val - c₂.val) c₂.val (by omega)
    (by convert h1; omega) (by convert h2)
  obtain ⟨x, hx, h1x, h2x, hxp, hxnp⟩ := hres
  exact ⟨x, hx, h1x, by omega, hxp, hxnp⟩

/-- Block 1 witness: given two distinct columns `c₁` (in `P`) and `c₂` (in `Pᶜ`) of wall `v`,
produces `M` crossing horizontal edges inside `[min c₁ c₂, max c₁ c₂]` forming a lower-triangular
submatrix (`i < j → ¬ W.Adj (a i) (b j)`). -/
private theorem block1_witness {C n : ℕ} {es : List (ℕ × ℕ)}
    {hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n}
    (P : Finset (WallVert n (wallHeight C es.length) (wallCols C es.length)))
    (v : Fin n) {c₁ c₂ : Fin (wallCols C es.length)} (hne : c₁ ≠ c₂)
    (h1 : ∀ r, (v, r, c₁) ∈ P) (h2 : ∀ r, (v, r, c₂) ∉ P) :
    ∃ a b : Fin (wallHeight C es.length) →
        WallVert n (wallHeight C es.length) (wallCols C es.length),
      (∀ i, a i ∈ P) ∧ (∀ i, b i ∈ Pᶜ) ∧
      (∀ i, (wallSimpleGraph C n es hes).Adj (a i) (b i)) ∧
      (∀ i, (a i).1 = v ∧ (b i).1 = v) ∧
      (∀ i, min c₁.val c₂.val ≤ (a i).2.2.val ∧ (a i).2.2.val ≤ max c₁.val c₂.val ∧
            min c₁.val c₂.val ≤ (b i).2.2.val ∧ (b i).2.2.val ≤ max c₁.val c₂.val) ∧
      (∀ i j, i < j → ¬ (wallSimpleGraph C n es hes).Adj (a i) (b j)) := by
  classical
  let M := wallHeight C es.length
  let L := wallCols C es.length
  let W := wallSimpleGraph C n es hes
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
  · have hex : ∀ r : Fin M, ∃ (c : ℕ) (hc : c + 1 < L),
        c₁.val ≤ c ∧ c + 1 ≤ c₂.val ∧ (v, r, ⟨c, by omega⟩) ∈ P ∧ (v, r, ⟨c + 1, hc⟩) ∉ P :=
      fun r => exists_horiz_crossing_right P v r hlt (h1 r) (h2 r)
    let xCol : Fin M → ℕ := fun r => Classical.choose (hex r)
    have hxSpec (r : Fin M) : ∃ hc : xCol r + 1 < L,
        c₁.val ≤ xCol r ∧ xCol r + 1 ≤ c₂.val ∧
          (v, r, ⟨xCol r, by omega⟩) ∈ P ∧ (v, r, ⟨xCol r + 1, hc⟩) ∉ P :=
      Classical.choose_spec (hex r)
    let p : Equiv.Perm (Fin M) := Tuple.sort xCol
    have hmono : Monotone (xCol ∘ p) := Tuple.monotone_sort xCol
    let a : Fin M → WallVert n M L := fun i =>
      (v, p i, ⟨xCol (p i), by have := (hxSpec (p i)).1; omega⟩)
    let b : Fin M → WallVert n M L := fun i =>
      (v, p i, ⟨xCol (p i) + 1, (hxSpec (p i)).1⟩)
    refine ⟨a, b, fun i => (hxSpec (p i)).2.2.2.1,
      fun i => Finset.mem_compl.mpr (hxSpec (p i)).2.2.2.2,
      fun i => Or.inl ⟨rfl, rfl, Or.inl rfl⟩,
      fun _ => ⟨rfl, rfl⟩,
      fun i => by
        have hlo := (hxSpec (p i)).2.1
        have hhi := (hxSpec (p i)).2.2.1
        dsimp only [a, b]
        omega,
      fun i j hij hadj => ?_⟩
    have hne_r : p i ≠ p j := fun h => (ne_of_lt hij) (p.injective h)
    have hle_x : xCol (p i) ≤ xCol (p j) := hmono (le_of_lt hij)
    rcases hadj with ⟨_, hreq, _⟩ | ⟨_, hceq, _⟩ | ⟨_, _, _, eIdx, _, _, he⟩
    · exact hne_r hreq
    · have := congrArg Fin.val hceq; dsimp only [a, b] at this; omega
    · have hlt_e := hes (es[eIdx.val]) (List.getElem_mem eIdx.isLt)
      rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only [a, b] at ha hb <;> omega
  · have hex : ∀ r : Fin M, ∃ (c : ℕ) (hc : c < L),
        c₂.val + 1 ≤ c ∧ c ≤ c₁.val ∧ (v, r, ⟨c, hc⟩) ∈ P ∧ (v, r, ⟨c - 1, by omega⟩) ∉ P :=
      fun r => exists_horiz_crossing_left P v r hgt (h1 r) (h2 r)
    let xCol : Fin M → ℕ := fun r => Classical.choose (hex r)
    have hxSpec (r : Fin M) : ∃ hc : xCol r < L,
        c₂.val + 1 ≤ xCol r ∧ xCol r ≤ c₁.val ∧
          (v, r, ⟨xCol r, hc⟩) ∈ P ∧ (v, r, ⟨xCol r - 1, by omega⟩) ∉ P :=
      Classical.choose_spec (hex r)
    let p : Equiv.Perm (Fin M) := Tuple.sort (fun r => L - xCol r)
    have hmono : Monotone ((fun r => L - xCol r) ∘ p) := Tuple.monotone_sort _
    let a : Fin M → WallVert n M L := fun i =>
      (v, p i, ⟨xCol (p i), (hxSpec (p i)).1⟩)
    let b : Fin M → WallVert n M L := fun i =>
      (v, p i, ⟨xCol (p i) - 1, by have := (hxSpec (p i)).1; omega⟩)
    refine ⟨a, b, fun i => (hxSpec (p i)).2.2.2.1,
      fun i => Finset.mem_compl.mpr (hxSpec (p i)).2.2.2.2,
      fun i => Or.inl ⟨rfl, rfl, Or.inr (by
        have := (hxSpec (p i)).2.1; dsimp only [a, b]; omega)⟩,
      fun _ => ⟨rfl, rfl⟩,
      fun i => by
        have hlo := (hxSpec (p i)).2.1
        have hhi := (hxSpec (p i)).2.2.1
        dsimp only [a, b]
        omega,
      fun i j hij hadj => ?_⟩
    have hne_r : p i ≠ p j := fun h => (ne_of_lt hij) (p.injective h)
    have hge_x : xCol (p j) ≤ xCol (p i) := by
      have hm := hmono (le_of_lt hij)
      have h1lt := (hxSpec (p i)).1
      have h2lt := (hxSpec (p j)).1
      dsimp only [Function.comp_apply] at hm
      omega
    rcases hadj with ⟨_, hreq, _⟩ | ⟨_, hceq, _⟩ | ⟨_, _, _, eIdx, _, _, he⟩
    · exact hne_r hreq
    · have hval := congrArg Fin.val hceq
      have hlo := (hxSpec (p j)).2.1
      dsimp only [a, b] at hval
      omega
    · have hlt_e := hes (es[eIdx.val]) (List.getElem_mem eIdx.isLt)
      rcases he with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> dsimp only [a, b] at ha hb <;> omega

/-- Master unified soundness theorem: if any linear layout `Π` of `wallSimpleGraph C n es hes`
achieves `metric (layoutPrefix Π k) ≤ target` for all `k` (where `metric` satisfies the
lower-triangular submatrix bound and `target ≤ M + C * m + 1`), then `idxGraph G` has a linear
ordering `π` with `M + C * cutSize (idxGraph G) (layoutPrefix π i) ≤ target` for all proper
prefixes `0 < i < n`. -/
private theorem wallSimpleGraph_soundness (C : ℕ) (hC : 0 < C) (G : Cslib.Complexity.Graph)
    (metric : Finset (WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
      (wallCols C (canonicalEdges G).length)) → ℕ)
    (hmetric :
      let n := G.distinctVertices.length
      let es := canonicalEdges G
      let hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun e he =>
        let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩
      ∀ (P : Finset (WallVert n (wallHeight C es.length) (wallCols C es.length)))
        (k : ℕ) (a b : Fin k → WallVert n (wallHeight C es.length) (wallCols C es.length)),
        (∀ i, a i ∈ P) → (∀ i, b i ∈ Pᶜ) →
        (∀ i, (wallSimpleGraph C n es hes).Adj (a i) (b i)) →
        (∀ i j, i < j → ¬ (wallSimpleGraph C n es hes).Adj (a i) (b j)) → k ≤ metric P)
    (target : ℕ)
    (htarget : target ≤ wallHeight C (canonicalEdges G).length + C * (canonicalEdges G).length + 1)
    (wallOrder : Fin (Fintype.card (WallVert G.distinctVertices.length
      (wallHeight C (canonicalEdges G).length) (wallCols C (canonicalEdges G).length))) ≃
      WallVert G.distinctVertices.length (wallHeight C (canonicalEdges G).length)
        (wallCols C (canonicalEdges G).length))
    (hwallOrder : ∀ k ≤ Fintype.card (WallVert G.distinctVertices.length
      (wallHeight C (canonicalEdges G).length) (wallCols C (canonicalEdges G).length)),
      metric (layoutPrefix wallOrder k) ≤ target) :
    ∃ π : Fin (Fintype.card (Fin G.distinctVertices.length)) ≃ Fin G.distinctVertices.length,
      ∀ i ≤ G.distinctVertices.length, 0 < i → i < G.distinctVertices.length →
        wallHeight C (canonicalEdges G).length + C * cutSize (idxGraph G) (layoutPrefix π i) ≤
          target := by
  classical
  let n := G.distinctVertices.length
  let es := canonicalEdges G
  let m := es.length
  let M := wallHeight C m
  let Q := wingSlabs C m
  let L := wallCols C m
  let S := midCol C m
  let hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n := fun e he =>
    let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩
  let W := wallSimpleGraph C n es hes
  have hQ_pos : 0 < Q := wingSlabs_pos C m
  have hM_pos : 0 < M := wallHeight_pos C m
  have hS_lt : S < L := midCol_lt_wallCols C m
  have hQtgt : target < Q - 1 := by
    rw [wallHeight_eq] at htarget
    have hQ_eq : Q = 4 * C * (canonicalEdges G).length + 8 := wingSlabs_eq C m
    have hmul : 3 * C * (canonicalEdges G).length + C * (canonicalEdges G).length =
        4 * C * (canonicalEdges G).length := by ring
    omega
  have h2Qtgt : target < 2 * Q := by omega
  -- First step `tL v` when `layoutPrefix wallOrder k` contains a complete slab of wall `v`
  have hex_left :
      ∀ v : Fin n, ∃ k : ℕ, ∃ s : Fin (2 * Q), slabVerts v s ⊆ layoutPrefix wallOrder k := by
    intro v
    refine ⟨Fintype.card (WallVert n M L), ⟨0, by omega⟩, ?_⟩
    rw [layoutPrefix_card wallOrder]
    exact Finset.subset_univ _
  let tL (v : Fin n) : ℕ := Nat.find (hex_left v)
  have htL_spec (v : Fin n) : ∃ s : Fin (2 * Q), slabVerts v s ⊆ layoutPrefix wallOrder (tL v) :=
    Nat.find_spec (hex_left v)
  have htL_min (v : Fin n) {k : ℕ} (hk : k < tL v) (s : Fin (2 * Q)) :
      ¬ slabVerts v s ⊆ layoutPrefix wallOrder k :=
    fun h => Nat.find_min (hex_left v) hk ⟨s, h⟩
  have htL_le (v : Fin n) : tL v ≤ Fintype.card (WallVert n M L) :=
    Nat.find_min' (hex_left v) ⟨⟨0, by omega⟩,
      by rw [layoutPrefix_card wallOrder]; exact Finset.subset_univ _⟩
  have htL_pos (v : Fin n) : 0 < tL v := by
    by_contra h0; push Not at h0
    have h0' : tL v = 0 := by omega
    obtain ⟨s, hs⟩ := htL_spec v
    rw [h0', layoutPrefix_zero] at hs
    have hmem : (v, ⟨0, hM_pos⟩,
        ⟨slabCol Q s, Nat.lt_of_succ_lt (slabCol_add_one_lt (C := C) (m := m) s)⟩) ∈
        slabVerts v s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩
    exact Finset.notMem_empty _ (hs hmem)
  -- At step `tL v`, the newly added vertex belongs to EVERY complete slab of `v`
  have htL_sub_lt (v : Fin n) :
      tL v - 1 < Fintype.card (WallVert G.distinctVertices.length
        (wallHeight C (canonicalEdges G).length) (wallCols C (canonicalEdges G).length)) :=
    (Nat.sub_lt (htL_pos v) one_pos).trans_le (htL_le v)
  have hnew_mem : ∀ (v : Fin n) (s : Fin (2 * Q)),
      slabVerts v s ⊆ layoutPrefix wallOrder (tL v) →
        wallOrder ⟨tL v - 1, htL_sub_lt v⟩ ∈ slabVerts v s := by
    intro v s hs
    by_contra hnot
    refine htL_min v (by have := htL_pos v; omega : tL v - 1 < tL v) s fun x hx => ?_
    have hxP := mem_layoutPrefix.mp (hs hx)
    rw [mem_layoutPrefix]
    have hne : x ≠ wallOrder ⟨tL v - 1, htL_sub_lt v⟩ :=
      fun h => hnot (h ▸ hx)
    have hne_val : (wallOrder.symm x).val ≠ tL v - 1 := fun h => by
      have : wallOrder.symm x = ⟨tL v - 1, htL_sub_lt v⟩ := Fin.ext h
      exact hne (by simpa using congrArg wallOrder this)
    have := htL_pos v
    omega
  have htL_inj : Function.Injective tL := by
    intro v₁ v₂ heq
    obtain ⟨s₁, hs₁⟩ := htL_spec v₁
    obtain ⟨s₂, hs₂⟩ := htL_spec v₂
    have hm1 := (Finset.mem_filter.mp (hnew_mem v₁ s₁ hs₁)).2.1
    have hm2 := (Finset.mem_filter.mp (hnew_mem v₂ s₂ hs₂)).2.1
    have hsame : wallOrder ⟨tL v₁ - 1, htL_sub_lt v₁⟩ =
        wallOrder ⟨tL v₂ - 1, htL_sub_lt v₂⟩ := by
      congr 1; exact Fin.ext (by dsimp only; omega)
    rw [hsame] at hm1
    exact hm1.symm.trans hm2
  -- Sort `Fin n` by strictly increasing `tL`
  let pSort : Equiv.Perm (Fin n) := Tuple.sort tL
  let π : Fin (Fintype.card (Fin n)) ≃ Fin n := (finCongr (Fintype.card_fin n)).trans pSort
  have htL_strict : ∀ i j : Fin n, i < j → tL (pSort i) < tL (pSort j) := fun i j hij =>
    lt_of_le_of_ne (Tuple.monotone_sort tL (le_of_lt hij))
      (fun h => (ne_of_lt hij) (pSort.injective (htL_inj h)))
  refine ⟨π, fun i hi hi0 hin => ?_⟩
  let v : Fin n := pSort ⟨i, hin⟩
  let t := tL v
  let P := layoutPrefix wallOrder t
  let U := layoutPrefix π i
  have hPt : metric P ≤ target := hwallOrder t (htL_le v)
  -- Characterize `U`: `z ∈ U ↔ tL z < t`
  have hU_iff : ∀ z : Fin n, z ∈ U ↔ tL z < t := by
    intro z
    rw [mem_layoutPrefix]
    have hval : (π.symm z).val = (pSort.symm z).val := by
      simp [π, finCongr_symm, finCongr_apply]
    rw [hval]
    constructor
    · intro hlt
      simpa [v, t] using htL_strict (pSort.symm z) ⟨i, hin⟩ hlt
    · intro hlt
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have : pSort.symm z = ⟨i, hin⟩ := Fin.ext heq.symm
        have hzv : z = v := by simpa [v] using congrArg pSort this
        rw [hzv] at hlt
        exact lt_irrefl _ hlt
      · have := htL_strict ⟨i, hin⟩ (pSort.symm z) hgt
        simp only [Equiv.apply_symm_apply] at this
        exact lt_asymm hlt this
  -- Unique complete slab `sStar` of wall `v` in `P`
  obtain ⟨sStar, hsStar⟩ := htL_spec v
  have hsStar_uniq : ∀ s : Fin (2 * Q), slabVerts v s ⊆ P → s = sStar := by
    intro s hs
    by_contra hne
    have hm1 := (Finset.mem_filter.mp (hnew_mem v s hs)).2.2
    have hm2 := (Finset.mem_filter.mp (hnew_mem v sStar hsStar)).2.2
    have hdist := slabCol_dist_ge_two hne
    dsimp only [Q, m, es] at hm1 hm2 hdist
    rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2 <;> rcases hdist with hd | hd <;> omega
  -- Untouched slab `sSame` in `sStar`'s wing and untouched slab `sOpp` in opposite wing
  let leftWing : Finset (Fin (2 * Q)) := Finset.univ.filter fun s => s.val < Q
  let rightWing : Finset (Fin (2 * Q)) := Finset.univ.filter fun s => Q ≤ s.val
  have hleft_card : leftWing.card = Q := by
    refine (Finset.card_bij (fun s _ => s.val)
      (fun s hs => Finset.mem_range.mpr (Finset.mem_filter.mp hs).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun q hq => ⟨⟨q, by have := Finset.mem_range.mp hq; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hq⟩, rfl⟩)).trans
      (Finset.card_range Q)
  have hright_card : rightWing.card = Q := by
    refine (Finset.card_bij (fun s _ => s.val - Q)
      (fun s hs => Finset.mem_range.mpr (by
        have := s.isLt; have := (Finset.mem_filter.mp hs).2; omega))
      (fun s₁ h₁ s₂ h₂ h => Fin.ext (by
        have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega))
      (fun q hq => ⟨⟨Q + q, by have := Finset.mem_range.mp hq; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩, by simp⟩)).trans
      (Finset.card_range Q)
  let sameWing := if sStar.val < Q then leftWing else rightWing
  let oppWing := if sStar.val < Q then rightWing else leftWing
  have hsStar_in_same : sStar ∈ sameWing := by
    dsimp only [sameWing]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  have hsame_erase_card : (sameWing.erase sStar).card = Q - 1 := by
    rw [Finset.card_erase_of_mem hsStar_in_same]
    dsimp only [sameWing]; split_ifs <;> simp [hleft_card, hright_card]
  have hopp_card : oppWing.card = Q := by
    dsimp only [oppWing]; split_ifs <;> simp [hleft_card, hright_card]
  obtain ⟨sSame, hsSame_mem, hsSame_sub⟩ :=
    exists_unsplit_slab metric hmetric P v (sameWing.erase sStar) hPt (by omega)
  have hsSame_ne : sSame ≠ sStar := (Finset.mem_erase.mp hsSame_mem).1
  have hsSame_Pc : slabVerts v sSame ⊆ Pᶜ :=
    hsSame_sub.resolve_left fun h => hsSame_ne (hsStar_uniq sSame h)
  obtain ⟨sOpp, hsOpp_mem, hsOpp_sub⟩ :=
    exists_unsplit_slab metric hmetric P v oppWing hPt (by omega)
  have hsOpp_ne : sOpp ≠ sStar := by
    intro h; subst h
    dsimp only [oppWing] at hsOpp_mem; split_ifs at hsOpp_mem with h
    · have := (Finset.mem_filter.mp hsOpp_mem).2; omega
    · have := (Finset.mem_filter.mp hsOpp_mem).2; omega
  have hsOpp_Pc : slabVerts v sOpp ⊆ Pᶜ :=
    hsOpp_sub.resolve_left fun h => hsOpp_ne (hsStar_uniq sOpp h)
  -- Columns `cStar`, `cSame`, `cOpp`
  let cStar : Fin L :=
    ⟨slabCol Q sStar, Nat.lt_of_succ_lt (slabCol_add_one_lt (C := C) (m := m) sStar)⟩
  let cSame : Fin L :=
    ⟨slabCol Q sSame, Nat.lt_of_succ_lt (slabCol_add_one_lt (C := C) (m := m) sSame)⟩
  let cOpp : Fin L :=
    ⟨slabCol Q sOpp, Nat.lt_of_succ_lt (slabCol_add_one_lt (C := C) (m := m) sOpp)⟩
  have hcStar_ne_cSame : cStar ≠ cSame := fun h => by
    have := slabCol_dist_ge_two hsSame_ne
    have hv := congrArg Fin.val h
    dsimp only [cStar, cSame, Q, m, es] at hv this; omega
  have hcStar_P : ∀ r : Fin M, (v, r, cStar) ∈ P := fun r =>
    hsStar (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩)
  have hcSame_nP : ∀ r : Fin M, (v, r, cSame) ∉ P := fun r =>
    Finset.mem_compl.mp (hsSame_Pc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩))
  have hcOpp_nP : ∀ r : Fin M, (v, r, cOpp) ∉ P := fun r =>
    Finset.mem_compl.mp (hsOpp_Pc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩))
  -- Build Block 1 (`M` pairs) on wall `v` between `cStar` and `cSame`
  obtain ⟨a1, b1, ha1P, hb1Pc, hadj1, hv1, hcol1, htri1⟩ :=
    block1_witness P v hcStar_ne_cSame hcStar_P hcSame_nP
  -- Wing separation between Block 1 and `S` / `cOpp`
  have hwing_sep :
      (∀ i : Fin M, (a1 i).2.2.val + 2 ≤ S ∧ (b1 i).2.2.val + 2 ≤ S ∧ S + 2 ≤ cOpp.val) ∨
      (∀ i : Fin M, S + 2 ≤ (a1 i).2.2.val ∧ S + 2 ≤ (b1 i).2.2.val ∧ cOpp.val + 2 ≤ S) := by
    by_cases hsL : sStar.val < Q
    · left
      have hsSameL : sSame.val < Q := by
        have hm := (Finset.mem_erase.mp hsSame_mem).2
        simp only [sameWing, ite_eq_left hsL, leftWing, Finset.mem_filter] at hm; exact hm.2
      have hsOppR : ¬ sOpp.val < Q := by
        simp only [oppWing, ite_eq_left hsL, rightWing, Finset.mem_filter] at hsOpp_mem; omega
      have h1 := slabCol_left_le hsL
      have h2 := slabCol_left_le hsSameL
      have h3 := slabCol_right_ge hsOppR
      intro i; have hci := hcol1 i
      simp only [cStar, cSame, cOpp, S, midCol_eq, Q, m, es] at hci h1 h2 h3 ⊢; omega
    · right
      have hsSameR : ¬ sSame.val < Q := by
        have hm := (Finset.mem_erase.mp hsSame_mem).2
        simp only [sameWing, ite_eq_right hsL, rightWing, Finset.mem_filter] at hm; omega
      have hsOppL : sOpp.val < Q := by
        simp only [oppWing, ite_eq_right hsL, leftWing, Finset.mem_filter] at hsOpp_mem
        exact hsOpp_mem.2
      have h1 := slabCol_right_ge hsL
      have h2 := slabCol_right_ge hsSameR
      have h3 := slabCol_left_le hsOppL
      intro i; have hci := hcol1 i
      simp only [cStar, cSame, cOpp, S, midCol_eq, Q, m, es] at hci h1 h2 h3 ⊢; omega
  -- Helper: every `z ∈ U` has a complete column `c_z ∈ P`, and every `y ∉ U` (`y ≠ v`) has `c_y ∈
  -- Pᶜ`
  have hz_left : ∀ z ∈ U, ∃ c : Fin L, ∀ r : Fin M, (z, r, c) ∈ P := by
    intro z hz
    have hlt : tL z < t := (hU_iff z).mp hz
    obtain ⟨sz, hsz⟩ := htL_spec z
    let cz : Fin L := ⟨slabCol Q sz, Nat.lt_of_succ_lt (slabCol_add_one_lt (C := C) (m := m) sz)⟩
    refine ⟨cz, fun r => ?_⟩
    have hmem : (z, r, cz) ∈ slabVerts z sz :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩
    have hm := mem_layoutPrefix.mp (hsz hmem)
    exact mem_layoutPrefix.mpr (lt_trans hm hlt)
  have hy_right : ∀ y : Fin n, y ∉ U → y ≠ v → ∃ c : Fin L, ∀ r : Fin M, (y, r, c) ∉ P := by
    intro y hy hyne
    have hgt : t < tL y := by
      have hge : t ≤ tL y := Nat.le_of_not_lt fun h => hy ((hU_iff y).mpr h)
      exact lt_of_le_of_ne hge fun h => hyne (htL_inj h.symm)
    obtain ⟨sy, _, hsy⟩ :=
      exists_unsplit_slab metric hmetric P y Finset.univ hPt (by simpa using h2Qtgt)
    have hsy_Pc : slabVerts y sy ⊆ Pᶜ := hsy.resolve_left fun h => htL_min y hgt sy h
    let cy : Fin L := ⟨slabCol Q sy, Nat.lt_of_succ_lt (slabCol_add_one_lt (C := C) (m := m) sy)⟩
    exact ⟨cy, fun r => Finset.mem_compl.mp
      (hsy_Pc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, Or.inl rfl⟩))⟩
  -- For every crossing `(eIdx, copy)` build a crossing pair `(a_e, b_e)` on row `2*(C*eIdx + copy)`
  -- completely decoupled from Block 1
  have hblock234 : ∀ (eIdx : Fin m) (copy : Fin C), eIdx ∈ crossingEdgeIdx G U →
      let r : Fin M := ⟨2 * (C * eIdx.val + copy.val), by
        have h1 : C * (eIdx.val + 1) ≤ C * m := Nat.mul_le_mul_left C eIdx.isLt
        have := copy.isLt
        have hM_eq : M = 3 * C * m + 4 := wallHeight_eq C m
        nlinarith⟩
      ∃ a b : WallVert n M L,
        a ∈ P ∧ b ∈ Pᶜ ∧ W.Adj a b ∧ a.2.1 = r ∧ b.2.1 = r ∧
        (∀ i : Fin M, ¬ W.Adj (a1 i) b) := by
    intro eIdx copy heCross r
    have hcr := mem_crossingEdgeIdx.mp heCross
    -- Identify the endpoint `z ∈ U` and `y ∉ U`
    let z : Fin n := if (edgeEnds G eIdx).1 ∈ U then (edgeEnds G eIdx).1 else (edgeEnds G eIdx).2
    let y : Fin n := if (edgeEnds G eIdx).1 ∈ U then (edgeEnds G eIdx).2 else (edgeEnds G eIdx).1
    have hzU : z ∈ U := by
      dsimp only [z]; split_ifs with h
      · exact h
      · rcases hcr with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact absurd h1 h
        · exact h2
    have hyU : y ∉ U := by
      dsimp only [y]; split_ifs with h
      · rcases hcr with ⟨_, h2⟩ | ⟨_, h1⟩
        · exact h2
        · exact absurd h h1
      · exact h
    have hext_adj : W.Adj (z, r, ⟨S, hS_lt⟩) (y, r, ⟨S, hS_lt⟩) := by
      refine Or.inr (Or.inr ⟨rfl, rfl, rfl, eIdx, copy, rfl, ?_⟩)
      dsimp only [z, y]; split_ifs
      · exact Or.inl ⟨edgeEnds_fst_val G eIdx, edgeEnds_snd_val G eIdx⟩
      · exact Or.inr ⟨edgeEnds_snd_val G eIdx, edgeEnds_fst_val G eIdx⟩
    have hno_adj_ne_v : ∀ x : WallVert n M L, x.1 ≠ v → ∀ i : Fin M, ¬ W.Adj (a1 i) x := by
      intro x hxv i hadj
      rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨haS, _, _, _⟩
      · exact hxv (h1.symm.trans (hv1 i).1)
      · exact hxv (h1.symm.trans (hv1 i).1)
      · rcases hwing_sep with hL | hR
        · have := (hL i).1; dsimp only [S, m, es] at *; omega
        · have := (hR i).1; dsimp only [S, m, es] at *; omega
    have hno_adj_colS : ∀ x : WallVert n M L, x.2.2.val = S → ∀ i : Fin M, ¬ W.Adj (a1 i) x := by
      intro x hxS i hadj
      rcases hadj with ⟨_, _, h | h⟩ | ⟨_, h, _⟩ | ⟨haS, _, _, _⟩
      · rcases hwing_sep with h' | h' <;> have := (h' i).1 <;> dsimp only [S, m, es] at * <;> omega
      · rcases hwing_sep with h' | h' <;> have := (h' i).1 <;> dsimp only [S, m, es] at * <;> omega
      · have hval := congrArg Fin.val h
        rcases hwing_sep with h' | h' <;> have := (h' i).1 <;> dsimp only [S, m, es] at * <;> omega
      · rcases hwing_sep with h' | h' <;> have := (h' i).1 <;> dsimp only [S, m, es] at * <;> omega
    have hwalk_wall : ∀ (u : Fin n) (cA cB : Fin L),
        (u, r, cA) ∈ P → (u, r, cB) ∉ P →
        ∃ a b : WallVert n M L,
          a ∈ P ∧ b ∈ Pᶜ ∧ W.Adj a b ∧ a.1 = u ∧ b.1 = u ∧ a.2.1 = r ∧ b.2.1 = r ∧
          min cA.val cB.val ≤ b.2.2.val ∧ b.2.2.val ≤ max cA.val cB.val := by
      intro u cA cB hA hB
      have hne : cA ≠ cB := fun h => hB (h ▸ hA)
      rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · obtain ⟨c, hc, hlo, hhi, hp, hnp⟩ := exists_horiz_crossing_right P u r hlt hA hB
        exact ⟨(u, r, ⟨c, by omega⟩), (u, r, ⟨c + 1, hc⟩), hp, Finset.mem_compl.mpr hnp,
          Or.inl ⟨rfl, rfl, Or.inl rfl⟩, rfl, rfl, rfl, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
      · obtain ⟨c, hc, hlo, hhi, hp, hnp⟩ := exists_horiz_crossing_left P u r hgt hA hB
        exact ⟨(u, r, ⟨c, hc⟩), (u, r, ⟨c - 1, by omega⟩), hp, Finset.mem_compl.mpr hnp,
          Or.inl ⟨rfl, rfl, Or.inr (by dsimp only; omega)⟩, rfl, rfl, rfl, rfl,
          by dsimp only; omega, by dsimp only; omega⟩
    obtain ⟨cz, hcz⟩ := hz_left z hzU
    have hz_ne_v : z ≠ v := fun h => by have := (hU_iff z).mp hzU; rw [h] at this; omega
    by_cases hyv : y = v
    · by_cases hvSP : (v, r, ⟨S, hS_lt⟩) ∈ P
      · -- Block 2: walk along row `r` of wall `v` from `S` to `cOpp`
        obtain ⟨a, b, haP, hbPc, hadj, _, _, har, hbr, hblo, hbhi⟩ :=
          hwalk_wall v ⟨S, hS_lt⟩ cOpp hvSP (hcOpp_nP r)
        refine ⟨a, b, haP, hbPc, hadj, har, hbr, fun i hadj' => ?_⟩
        rcases hwing_sep with hL | hR
        · have h1 := (hL i).1; have h3 := (hL i).2.2
          have hb_ge : S ≤ b.2.2.val := by dsimp only at hblo; omega
          rcases hadj' with ⟨_, _, h | h⟩ | ⟨_, h, _⟩ | ⟨haS, _, _, _⟩
          · omega
          · omega
          · have := congrArg Fin.val h; omega
          · omega
        · have h1 := (hR i).1; have h3 := (hR i).2.2
          have hb_le : b.2.2.val ≤ S := by dsimp only at hbhi; omega
          rcases hadj' with ⟨_, _, h | h⟩ | ⟨_, h, _⟩ | ⟨haS, _, _, _⟩
          · omega
          · omega
          · have := congrArg Fin.val h; omega
          · omega
      · -- Block 3: walk from `(z, r, cz) ∈ P` to `(z, r, S)` to `(v, r, S) ∉ P`
        by_cases hzSP : (z, r, ⟨S, hS_lt⟩) ∈ P
        · exact ⟨(z, r, ⟨S, hS_lt⟩), (v, r, ⟨S, hS_lt⟩), hzSP, Finset.mem_compl.mpr hvSP,
            hyv ▸ hext_adj, rfl, rfl, hno_adj_colS _ rfl⟩
        · obtain ⟨a, b, haP, hbPc, hadj, _, hbu, har, hbr, _, _⟩ :=
            hwalk_wall z cz ⟨S, hS_lt⟩ (hcz r) hzSP
          exact ⟨a, b, haP, hbPc, hadj, har, hbr, hno_adj_ne_v b (hbu.symm ▸ hz_ne_v)⟩
    · -- Block 4: `y ≠ v`, walk from `(z, r, cz) ∈ P` via `(z, r, S)` and `(y, r, S)` to `∉ P`
      obtain ⟨cy, hcy⟩ := hy_right y hyU hyv
      by_cases hzSP : (z, r, ⟨S, hS_lt⟩) ∈ P
      · by_cases hySP : (y, r, ⟨S, hS_lt⟩) ∈ P
        · obtain ⟨a, b, haP, hbPc, hadj, _, hbu, har, hbr, _, _⟩ :=
            hwalk_wall y ⟨S, hS_lt⟩ cy hySP (hcy r)
          exact ⟨a, b, haP, hbPc, hadj, har, hbr, hno_adj_ne_v b (hbu.symm ▸ hyv)⟩
        · exact ⟨(z, r, ⟨S, hS_lt⟩), (y, r, ⟨S, hS_lt⟩), hzSP, Finset.mem_compl.mpr hySP,
            hext_adj, rfl, rfl, hno_adj_ne_v _ hyv⟩
      · obtain ⟨a, b, haP, hbPc, hadj, _, hbu, har, hbr, _, _⟩ :=
          hwalk_wall z cz ⟨S, hS_lt⟩ (hcz r) hzSP
        exact ⟨a, b, haP, hbPc, hadj, har, hbr, hno_adj_ne_v b (hbu.symm ▸ hz_ne_v)⟩
  -- Concatenate Block 1 (`M` pairs) and Blocks 2–4 (`C * (crossingEdgeIdx G U).card` pairs)
  let crossProd : Finset (Fin m × Fin C) := crossingEdgeIdx G U ×ˢ Finset.univ
  have hcross_card : crossProd.card = C * cutSize (idxGraph G) U := by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, card_crossingEdgeIdx_eq_cutSize,
      Nat.mul_comm]
  let eCross : Fin (C * cutSize (idxGraph G) U) ≃ crossProd :=
    (Fintype.equivFinOfCardEq (by simpa using hcross_card)).symm
  let pickB (j : Fin (C * cutSize (idxGraph G) U)) :=
    Classical.choose
      (hblock234 (eCross j).1.1 (eCross j).1.2 (Finset.mem_product.mp (eCross j).2).1)
  have hpickB (j : Fin (C * cutSize (idxGraph G) U)) :=
    Classical.choose_spec
      (hblock234 (eCross j).1.1 (eCross j).1.2 (Finset.mem_product.mp (eCross j).2).1)
  let pickA (j : Fin (C * cutSize (idxGraph G) U)) : WallVert n M L := (pickB j)
  let pickB2 (j : Fin (C * cutSize (idxGraph G) U)) := Classical.choose (hpickB j)
  have hpickB2 (j : Fin (C * cutSize (idxGraph G) U)) := Classical.choose_spec (hpickB j)
  let K := M + C * cutSize (idxGraph G) U
  let aAll : Fin K → WallVert n M L := fun idx =>
    if h : idx.val < M then a1 ⟨idx.val, h⟩
    else pickA ⟨idx.val - M, by omega⟩
  let bAll : Fin K → WallVert n M L := fun idx =>
    if h : idx.val < M then b1 ⟨idx.val, h⟩
    else pickB2 ⟨idx.val - M, by omega⟩
  have hle_K : K ≤ metric P := hmetric P K aAll bAll
    (fun idx => by
      dsimp only [aAll]; split_ifs with h
      · exact ha1P _
      · exact (hpickB2 _).1)
    (fun idx => by
      dsimp only [bAll]; split_ifs with h
      · exact hb1Pc _
      · exact (hpickB2 _).2.1)
    (fun idx => by
      dsimp only [aAll, bAll]; split_ifs with h
      · exact hadj1 _
      · exact (hpickB2 _).2.2.1)
    (fun idx₁ idx₂ hlt => by
      dsimp only [aAll, bAll]
      split_ifs with h1 h2 h2
      · exact htri1 ⟨idx₁.val, h1⟩ ⟨idx₂.val, h2⟩ hlt
      · exact (hpickB2 _).2.2.2.2.2 ⟨idx₁.val, h1⟩
      · omega
      · -- Both in Blocks 2–4: distinct even rows have `|r₁ - r₂| ≥ 2`, so cannot be adjacent!
        intro hadj
        let j₁ : Fin (C * cutSize (idxGraph G) U) := ⟨idx₁.val - M, by omega⟩
        let j₂ : Fin (C * cutSize (idxGraph G) U) := ⟨idx₂.val - M, by omega⟩
        change W.Adj (pickA j₁) (pickB2 j₂) at hadj
        have hjne : j₁ ≠ j₂ := fun h => by
          have := congrArg Fin.val h; dsimp only [j₁, j₂] at this; omega
        have hene : (eCross j₁).1 ≠ (eCross j₂).1 :=
          fun h => hjne (eCross.injective (Subtype.ext h))
        have hr1 : (pickA j₁).2.1.val = 2 * (C * (eCross j₁).1.1.val + (eCross j₁).1.2.val) :=
          congrArg Fin.val (hpickB2 j₁).2.2.2.1
        have hr2 : (pickB2 j₂).2.1.val = 2 * (C * (eCross j₂).1.1.val + (eCross j₂).1.2.val) :=
          congrArg Fin.val (hpickB2 j₂).2.2.2.2.1
        have hr_ne : (pickA j₁).2.1.val ≠ (pickB2 j₂).2.1.val := fun h => by
          have ⟨he, ht⟩ := extRow_inj hC (hr1.symm.trans (h.trans hr2))
          exact hene (Prod.ext he ht)
        have hr_dist : (pickA j₁).2.1.val + 1 < (pickB2 j₂).2.1.val ∨
            (pickB2 j₂).2.1.val + 1 < (pickA j₁).2.1.val := by omega
        rcases hadj with ⟨_, hreq, _⟩ | ⟨_, _, ⟨h, _⟩ | ⟨h, _⟩⟩ | ⟨_, _, hreq, _⟩
        · exact hr_ne (congrArg Fin.val hreq)
        · rcases hr_dist with hd | hd <;> omega
        · rcases hr_dist with hd | hd <;> omega
        · exact hr_ne (congrArg Fin.val hreq))
  exact hle_K.trans hPt

end Soundness

/-! ### Correctness and Unconditional NP-Hardness of `CutWidth3` and `LinearRankWidth F` -/

private theorem empty_mem_CutWidth3 : (⟨⟨[], []⟩, 0⟩ : CutWidthInstance) ∈ CutWidth3 := by
  rw [mem_CutWidth3]
  refine ⟨hasMaxDegreeLe_iff.mpr fun v => absurd v.2 List.not_mem_nil, ?_⟩
  rw [cutwidth_le_iff]
  have : IsEmpty { v // v ∈ ([] : List ℕ) } := ⟨fun v => List.not_mem_nil v.2⟩
  have hcard0 : Fintype.card { v // v ∈ ([] : List ℕ) } = 0 := Fintype.card_eq_zero
  have : IsEmpty (Fin (Fintype.card { v // v ∈ ([] : List ℕ) })) := by rw [hcard0]; infer_instance
  refine ⟨Equiv.equivOfIsEmpty _ _, (cutwidthOfOrder_le_iff _ _).mpr fun k _ => ?_⟩
  have hemp : layoutPrefix (Equiv.equivOfIsEmpty
      (Fin (Fintype.card { v // v ∈ ([] : List ℕ) })) { v // v ∈ ([] : List ℕ) }) k = ∅ := by
    ext ⟨v, hv⟩; exact absurd hv List.not_mem_nil
  rw [hemp]; simp

private theorem empty_mem_LinearRankWidth (F : Type*) [Field F] :
    (⟨⟨[], []⟩, 0⟩ : LinearRankWidthInstance) ∈ LinearRankWidth F := by
  rw [mem_LinearRankWidth, linearRankWidth_le_iff]
  have : IsEmpty { v // v ∈ ([] : List ℕ) } := ⟨fun v => List.not_mem_nil v.2⟩
  have hcard0 : Fintype.card { v // v ∈ ([] : List ℕ) } = 0 := Fintype.card_eq_zero
  have : IsEmpty (Fin (Fintype.card { v // v ∈ ([] : List ℕ) })) := by rw [hcard0]; infer_instance
  refine ⟨Equiv.equivOfIsEmpty _ _, (linearRankWidthOfOrder_le_iff F _ _).mpr fun k _ => ?_⟩
  have hemp : layoutPrefix (Equiv.equivOfIsEmpty
      (Fin (Fintype.card { v // v ∈ ([] : List ℕ) })) { v // v ∈ ([] : List ℕ) }) k = ∅ := by
    ext ⟨v, hv⟩; exact absurd hv List.not_mem_nil
  rw [hemp]; simp [SimpleGraph.cutRankOver_empty]

/-- Correctness of the polynomial-time reduction `CutWidth ≤_p CutWidth3`. -/
theorem toCutWidth3_mem_iff (x : CutWidthInstance) :
    toCutWidth3 x ∈ CutWidth3 ↔ x ∈ CutWidth := by
  let G := x.graph
  let m := (canonicalEdges G).length
  by_cases hbig : m ≤ x.bound
  · rw [toCutWidth3_of_ge hbig]
    simp only [empty_mem_CutWidth3, true_iff]
    rw [mem_CutWidth]
    have hm_eq : m = G.induced.edgeFinset.card := length_canonicalEdges_eq_card_edgeFinset G
    exact (cutwidth_le_card_edgeFinset G.induced).trans (by omega)
  · rw [toCutWidth3_of_lt (Nat.lt_of_not_ge hbig)]
    have hcw_eq : cutwidth G.induced = cutwidth (idxGraph G) := Iso.cutwidth_eq (idxGraph_iso G)
    have hwall_eq : cutwidth (wallGraph 2 G).induced =
        cutwidth (wallSimpleGraph 2 G.distinctVertices.length (canonicalEdges G)
          (fun e he => let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩)) :=
      Iso.cutwidth_eq (wallGraph_iso 2 G)
    rw [mem_CutWidth3, mem_CutWidth]
    dsimp only
    rw [hcw_eq, hwall_eq]
    constructor
    · rintro ⟨_, hcwW⟩
      rw [cutwidth_le_iff] at hcwW ⊢
      obtain ⟨wallOrder, hwallOrder⟩ := hcwW
      obtain ⟨π, hπ⟩ := wallSimpleGraph_soundness 2 (by omega) G
        (fun P => cutSize (wallSimpleGraph 2 G.distinctVertices.length (canonicalEdges G)
          (fun e he => let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩)) P)
        (fun P k a b ha hb hd hl => card_le_cutSize_of_lowerTriangular _ P a b ha hb hd hl)
        (wallHeight 2 (canonicalEdges G).length + 2 * x.bound + 1)
        (by dsimp only [m] at hbig; omega)
        wallOrder
        (fun k hk => (cutSize_layoutPrefix_le_cutwidthOfOrder _ wallOrder hk).trans hwallOrder)
      refine ⟨π, (cutwidthOfOrder_le_iff (idxGraph G) π).mpr fun i hi => ?_⟩
      rw [Fintype.card_fin] at hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hin : i = G.distinctVertices.length
        · have hpref : layoutPrefix π i = Finset.univ := by
            rw [hin]; simpa [Fintype.card_fin] using layoutPrefix_card π
          rw [hpref, cutSize_univ]
          exact Nat.zero_le _
        · have := hπ i hi (by omega) (by omega)
          omega
    · intro hcw
      refine ⟨hasMaxDegreeLe_wallGraph 2 G, ?_⟩
      exact (wallSimpleGraph_completeness.{0} 2 (by omega) G hcw).1

/-- Correctness of the uniform polynomial-time reduction `CutWidth ≤_p LinearRankWidth F` over
every field `F`. -/
theorem toLinearRankWidth_mem_iff (F : Type*) [Field F] (x : CutWidthInstance) :
    toLinearRankWidth x ∈ LinearRankWidth F ↔ x ∈ CutWidth := by
  let G := x.graph
  let m := (canonicalEdges G).length
  by_cases hbig : m ≤ x.bound
  · rw [toLinearRankWidth_of_ge hbig]
    simp only [empty_mem_LinearRankWidth F, true_iff]
    rw [mem_CutWidth]
    have hm_eq : m = G.induced.edgeFinset.card := length_canonicalEdges_eq_card_edgeFinset G
    exact (cutwidth_le_card_edgeFinset G.induced).trans (by omega)
  · rw [toLinearRankWidth_of_lt (Nat.lt_of_not_ge hbig)]
    have hcw_eq : cutwidth G.induced = cutwidth (idxGraph G) := Iso.cutwidth_eq (idxGraph_iso G)
    have hwall_eq : linearRankWidth F (wallGraph 1 G).induced =
        linearRankWidth F (wallSimpleGraph 1 G.distinctVertices.length (canonicalEdges G)
          (fun e he => let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩)) :=
      Iso.linearRankWidth_eq F (wallGraph_iso 1 G)
    rw [mem_LinearRankWidth, mem_CutWidth]
    dsimp only
    rw [hcw_eq, hwall_eq]
    constructor
    · intro hlrw
      rw [linearRankWidth_le_iff] at hlrw
      rw [cutwidth_le_iff]
      obtain ⟨wallOrder, hwallOrder⟩ := hlrw
      obtain ⟨π, hπ⟩ := wallSimpleGraph_soundness 1 (by omega) G
        (fun P => (wallSimpleGraph 1 G.distinctVertices.length (canonicalEdges G)
          (fun e he => let h := (canonicalEdges_mem_iff G e).mp he; ⟨h.1, h.2.1⟩)).cutRankOver F
          (P : Set _))
        (fun P k a b ha hb hd hl => card_le_cutRankOver_of_lowerTriangular F _ P a b ha hb hd hl)
        (wallHeight 1 (canonicalEdges G).length + x.bound) (by dsimp only [m] at hbig; omega)
        wallOrder
        (fun k hk => (cutRankOver_layoutPrefix_le F _ wallOrder hk).trans hwallOrder)
      refine ⟨π, (cutwidthOfOrder_le_iff (idxGraph G) π).mpr fun i hi => ?_⟩
      rw [Fintype.card_fin] at hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · by_cases hin : i = G.distinctVertices.length
        · have hpref : layoutPrefix π i = Finset.univ := by
            rw [hin]; simpa [Fintype.card_fin] using layoutPrefix_card π
          rw [hpref, cutSize_univ]
          exact Nat.zero_le _
        · have := hπ i hi (by omega) (by omega)
          omega
    · intro hcw
      exact (wallSimpleGraph_completeness 1 (by omega) G hcw).2 rfl F

end WallReduction

/-- `CutWidth` reduces in polynomial time to `CutWidth3` (max degree `≤ 3`). -/
theorem polyTimeReducible_CutWidth_CutWidth3 :
    PolyTimeReducible encCutWidth encCutWidth CutWidth CutWidth3 :=
  ⟨WallReduction.toCutWidth3, WallReduction.computableInPolyTime_toCutWidth3,
    fun x => (WallReduction.toCutWidth3_mem_iff x).symm⟩

/-- **Unconditional NP-hardness of subcubic `CutWidth3`** (Problem 2.6, `preliminaries.tex:44-46`)
under standard Lean axioms. -/
theorem CutWidth3_npHard : NPHard encCutWidth CutWidth3 :=
  GavrilReduction.CutWidth_npHard.trans polyTimeReducible_CutWidth_CutWidth3

/-- `CutWidth` reduces in polynomial time to `LinearRankWidth F` uniformly over every field `F`. -/
theorem polyTimeReducible_CutWidth_LinearRankWidth (F : Type*) [Field F] :
    PolyTimeReducible encCutWidth encLinearRankWidth CutWidth (LinearRankWidth F) :=
  ⟨WallReduction.toLinearRankWidth, WallReduction.computableInPolyTime_toLinearRankWidth,
    fun x => (WallReduction.toLinearRankWidth_mem_iff F x).symm⟩

/-- **Unconditional NP-hardness of `LinearRankWidth F`** (Problem 2.8,
`preliminaries.tex:56-58`) over EVERY field `F`, under standard
Lean axioms. -/
theorem LinearRankWidth_npHard (F : Type*) [Field F] :
    NPHard encLinearRankWidth (LinearRankWidth F) :=
  GavrilReduction.CutWidth_npHard.trans (polyTimeReducible_CutWidth_LinearRankWidth F)

end Papers.arxiv_2509_13238
