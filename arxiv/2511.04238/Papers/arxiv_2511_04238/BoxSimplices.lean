module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raju Kumar Gupta, Sourav Sarkar, Samir
   Shukla, "On the Vietoris-Rips Complexes of Integer Lattices", arXiv:2511.04238 (v1),
   https://arxiv.org/abs/2511.04238v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04238.MaximalSimplices

import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.BigOperators

/-!
# Maximal Simplices and Closed-Neighborhood Containment in $\Delta_m^{n, 2}$

Maximal-simplex extensions, Lemma 4.2 characterizing maximal simplices of $\Delta_m^{n, 2}$,
box-center membership, dimension bound $2n$, and closed-neighborhood containment for
$2$-simplices and $(\ge 4)$-simplices for `arXiv:2511.04238 (v1)` (*On the Vietoris-Rips Complexes
of Integer Lattices*), proved under standard Lean axioms.

## Main declarations
- Maximal-simplex extensions and Lemma 4.2:
  `exists_maximal_simplex_superset_intRipsComplex_two`,
  `exists_maximal_simplex_superset_boxRipsComplex_two`, `maximal_simplex_boxRipsComplex_two`,
  `isMaximal_pairSquare_boxRipsComplex_two`.
- Box closed-neighborhood containment and dimension bound:
  `box_center_mem_gridBoxSet_of_two_le_card`, `card_le_two_mul_add_one_of_mem_boxRipsComplex_two`,
  `exists_closedGridNbhd_superset_of_five_le_card_boxRipsComplex`,
  `triangle_subset_closedGridNbhd_box_of_mem`.

## Source correspondence
- `Rips_Complexes_of_Integer_Lattices.tex` (`arXiv:2511.04238v1`):
  Lemma 4.2 (`\label{thm:maximalsimplex_m_case}`, L1202–1213), 2-simplex containment in Lemma 4.9
  (`\label{lemma:critical_2}`, L1486–1494), and dimension bound / $(\ge 4)$-simplex containment in
  Lemma 4.10 (`\label{lemma:critical_4 or more}`, L1505–1510).
-/

public section

namespace Papers.arxiv_2511_04238

open Set Combinatorics.Grid SimpleGraph

/-! ### 1. Maximal-Simplex Extensions and Lemma 4.2 -/

/-- Every simplex of `intRipsComplex n 2` is contained in a maximal simplex of
`intRipsComplex n 2`. -/
theorem exists_maximal_simplex_superset_intRipsComplex_two {n : ℕ} {σ : Finset (Fin n → ℤ)}
    (hσ : σ ∈ intRipsComplex n 2) :
    ∃ τ : Finset (Fin n → ℤ), σ ⊆ τ ∧ Maximal (· ∈ (intRipsComplex n 2).faces) τ := by
  classical
  obtain ⟨x₀, hx₀⟩ := (mem_intRipsComplex_iff.mp hσ).1
  let B : Finset (Fin n → ℤ) := intL1Ball x₀ 2
  have hsubB : ∀ {τ : Finset (Fin n → ℤ)}, σ ⊆ τ → τ ∈ intRipsComplex n 2 → τ ⊆ B :=
    fun hστ hτ y hy ↦ mem_intL1Ball.mpr ((mem_intRipsComplex_iff.mp hτ).2 x₀ (hστ hx₀) y hy)
  let C : Finset (Finset (Fin n → ℤ)) :=
    B.powerset.filter fun τ ↦ σ ⊆ τ ∧ τ ∈ intRipsComplex n 2
  have hσC : σ ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hsubB Subset.rfl hσ), Subset.rfl, hσ⟩
  obtain ⟨τ, hτC, hmax⟩ := Finset.exists_max_image C Finset.card ⟨σ, hσC⟩
  have hτ_filt := Finset.mem_filter.mp hτC
  refine ⟨τ, hτ_filt.2.1, hτ_filt.2.2, fun τ' hτ' hττ' ↦ ?_⟩
  have hτ'C : τ' ∈ C := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (hsubB (hτ_filt.2.1.trans hττ') hτ'), hτ_filt.2.1.trans hττ', hτ'⟩
  exact (Finset.eq_of_subset_of_card_le hττ' (hmax τ' hτ'C)).symm.subset

/-- Every simplex of `boxRipsComplex n m 2` is contained in a maximal simplex of
`boxRipsComplex n m 2`. -/
theorem exists_maximal_simplex_superset_boxRipsComplex_two {n m : ℕ} {σ : Finset (gridBoxSet n m)}
    (hσ : σ ∈ boxRipsComplex n m 2) :
    ∃ τ : Finset (gridBoxSet n m), σ ⊆ τ ∧ Maximal (· ∈ (boxRipsComplex n m 2).faces) τ := by
  classical
  let F : Finset (Finset (gridBoxSet n m)) := (finite_faces_boxRipsComplex n m 2).toFinset
  let C : Finset (Finset (gridBoxSet n m)) := F.filter fun τ ↦ σ ⊆ τ
  have hσC : σ ∈ C := Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr hσ, Subset.rfl⟩
  obtain ⟨τ, hτC, hmax⟩ := Finset.exists_max_image C Finset.card ⟨σ, hσC⟩
  have hτ_filt := Finset.mem_filter.mp hτC
  refine ⟨τ, hτ_filt.2, (Set.Finite.mem_toFinset _).mp hτ_filt.1, fun τ' hτ' hττ' ↦ ?_⟩
  have hτ'C : τ' ∈ C := Finset.mem_filter.mpr
    ⟨(Set.Finite.mem_toFinset _).mpr hτ', hτ_filt.2.trans hττ'⟩
  exact (Finset.eq_of_subset_of_card_le hττ' (hmax τ' hτ'C)).symm.subset

/-- For `2 ≤ n`, the coordinate image of any maximal simplex of `boxRipsComplex n m 2` is the
intersection with `gridBoxFinset n m` of one of the three maximal simplex types of
`intRipsComplex n 2`. -/
theorem maximal_simplex_boxRipsComplex_two {n m : ℕ} (hn : 2 ≤ n) {τ : Finset (gridBoxSet n m)}
    (hτ : Maximal (· ∈ (boxRipsComplex n m 2).faces) τ) :
    (∃ x : Fin n → ℤ, τ.image Subtype.val = closedGridNbhd x ∩ gridBoxFinset n m) ∨
      (∃ (x : Fin n → ℤ) (u v : SignedCoord n), u.1 ≠ v.1 ∧
        τ.image Subtype.val =
          ({x, shiftOne x u, shiftOne x v, shiftPair x u v} : Finset (Fin n → ℤ)) ∩
            gridBoxFinset n m) ∨
      (∃ (x : Fin n → ℤ) (u v w : SignedCoord n), u.1 ≠ v.1 ∧ v.1 ≠ w.1 ∧ u.1 ≠ w.1 ∧
        τ.image Subtype.val =
          ({x, shiftPair x u v, shiftPair x v w, shiftPair x u w} : Finset (Fin n → ℤ)) ∩
            gridBoxFinset n m) := by
  have hτ_mem := mem_boxRipsComplex_iff.mp hτ.1
  let σ : Finset (Fin n → ℤ) := τ.image Subtype.val
  have hσ_mem : σ ∈ intRipsComplex n 2 := by
    refine mem_intRipsComplex_iff.mpr ⟨hτ_mem.1.image _, fun a ha b hb ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    exact hτ_mem.2 u hu v hv
  obtain ⟨σmax, hσσmax, hmax⟩ := exists_maximal_simplex_superset_intRipsComplex_two hσ_mem
  have hσ_eq : σ = σmax ∩ gridBoxFinset n m := by
    refine Finset.Subset.antisymm (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_inter.mpr ⟨hσσmax hz, mem_gridBoxFinset_iff.mpr (mem_gridBoxSet_iff.mp u.2)⟩
    · obtain ⟨hzmax, hzbox⟩ := Finset.mem_inter.mp hz
      let v : gridBoxSet n m := ⟨z, mem_gridBoxSet_iff.mpr (mem_gridBoxFinset_iff.mp hzbox)⟩
      have hv_mem : insert v τ ∈ (boxRipsComplex n m 2).faces := by
        refine mem_boxRipsComplex_iff.mpr ⟨Finset.insert_nonempty v τ, fun a ha b hb ↦ ?_⟩
        have ha' : a.1 ∈ σmax := by
          rcases Finset.mem_insert.mp ha with rfl | haτ
          · exact hzmax
          · exact hσσmax (Finset.mem_image_of_mem _ haτ)
        have hb' : b.1 ∈ σmax := by
          rcases Finset.mem_insert.mp hb with rfl | hbτ
          · exact hzmax
          · exact hσσmax (Finset.mem_image_of_mem _ hbτ)
        exact (mem_intRipsComplex_iff.mp hmax.1).2 a.1 ha' b.1 hb'
      have hvτ : v ∈ τ := hτ.2 hv_mem (Finset.subset_insert v τ) (Finset.mem_insert_self v τ)
      exact Finset.mem_image_of_mem _ hvτ
  rcases maximal_simplex_intRipsComplex_two hn hmax with
    ⟨x, rfl⟩ | ⟨x, u, v, huv, rfl⟩ | ⟨x, u, v, w, huv, hvw, huw, rfl⟩
  · exact Or.inl ⟨x, hσ_eq⟩
  · exact Or.inr (Or.inl ⟨x, u, v, huv, hσ_eq⟩)
  · exact Or.inr (Or.inr ⟨x, u, v, w, huv, hvw, huw, hσ_eq⟩)

/-- Any square `{x, shiftOne x u, shiftOne x v, shiftPair x u v}` (`u.1 ≠ v.1`) inside
`gridBoxSet n m` gives a maximal simplex of `boxRipsComplex n m 2`. -/
theorem isMaximal_pairSquare_boxRipsComplex_two {n m : ℕ} {τ : Finset (gridBoxSet n m)}
    {x : Fin n → ℤ} {u v : SignedCoord n} (huv : u.1 ≠ v.1)
    (hτ : τ.image Subtype.val = {x, shiftOne x u, shiftOne x v, shiftPair x u v}) :
    Maximal (· ∈ (boxRipsComplex n m 2).faces) τ := by
  have hmax := isMaximal_pairSquare_intRipsComplex_two x huv
  have hτ_mem : τ ∈ (boxRipsComplex n m 2).faces := by
    have hmem := mem_intRipsComplex_iff.mp (hτ ▸ hmax.1)
    refine mem_boxRipsComplex_iff.mpr ⟨Finset.image_nonempty.mp hmem.1, fun a ha b hb ↦ ?_⟩
    exact hmem.2 a.1 (Finset.mem_image_of_mem _ ha) b.1 (Finset.mem_image_of_mem _ hb)
  refine ⟨hτ_mem, fun σ hσ hτσ a haσ ↦ ?_⟩
  have hσ_int : σ.image Subtype.val ∈ (intRipsComplex n 2).faces := by
    have hsm := mem_boxRipsComplex_iff.mp hσ
    refine mem_intRipsComplex_iff.mpr ⟨hsm.1.image _, fun p hp q hq ↦ ?_⟩
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hq
    exact hsm.2 a' ha' b' hb'
  have hsub := hmax.2 hσ_int (hτ ▸ Finset.image_subset_image hτσ)
  have ha_img : a.1 ∈ τ.image Subtype.val := hτ ▸ hsub (Finset.mem_image_of_mem _ haσ)
  obtain ⟨b, hbτ, hba⟩ := Finset.mem_image.mp ha_img
  exact (Subtype.ext hba).symm ▸ hbτ

/-! ### 2. Closed-Neighborhood Containment in $\Delta_m^{n, 2}$ -/

private lemma mem_gridBoxSet_of_subset_closedGridNbhd_of_two_le_card {n m : ℕ}
    {σ : Finset (Fin n → ℤ)} {v : Fin n → ℤ} (hcard : 2 ≤ σ.card)
    (hnbhd : σ ⊆ closedGridNbhd v) (hbox : σ ⊆ gridBoxFinset n m) :
    v ∈ gridBoxSet n m := by
  by_contra hv_not
  rw [mem_gridBoxSet_iff] at hv_not
  push Not at hv_not
  obtain ⟨i, hi⟩ := hv_not
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := Finset.one_lt_card.mp (by omega : 1 < σ.card)
  have hfix : ∀ y ∈ σ, ∀ j : Fin n, y j = if j = i then (if v i < 0 then 0 else (m : ℤ))
      else v j := by
    intro y hy j
    have hybox := mem_gridBoxFinset_iff.mp (hbox hy) i
    have hydist : intL1Dist v y ≤ 1 := mem_closedGridNbhd_iff.mp (hnbhd hy)
    rw [intL1Dist_def, intL1Norm_def] at hydist
    simp only [Pi.sub_apply] at hydist
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hydist
    have hi_abs_ge : 1 ≤ (v i - y i).natAbs := by
      rcases (show v i < 0 ∨ (m : ℤ) < v i by
        by_cases hlt : v i < 0
        · exact Or.inl hlt
        · exact Or.inr (hi (not_lt.mp hlt))) with hlt | hgt <;> omega
    have hi_abs_eq : (v i - y i).natAbs = 1 := by omega
    have hrest_zero : ∑ k ∈ Finset.univ.erase i, (v k - y k).natAbs = 0 := by omega
    by_cases hj : j = i
    · subst hj
      rcases (show v j < 0 ∨ (m : ℤ) < v j by
        by_cases hlt : v j < 0
        · exact Or.inl hlt
        · exact Or.inr (hi (not_lt.mp hlt))) with hlt | hgt
      · simp only [↓reduceIte, hlt]; omega
      · have hnlt : ¬ v j < 0 := by omega
        simp only [↓reduceIte, hnlt]; omega
    · simp only [hj, ↓reduceIte]
      have h0 := Finset.sum_eq_zero_iff.mp hrest_zero j
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
      omega
  exact hne (funext fun j ↦ (hfix y₁ hy₁ j).trans (hfix y₂ hy₂ j).symm)

/-- If `closedGridNbhd v ∩ gridBoxFinset n m` contains at least two points, then `v` itself
belongs to `gridBoxSet n m`. -/
theorem box_center_mem_gridBoxSet_of_two_le_card {n m : ℕ} {v : Fin n → ℤ}
    (hcard : 2 ≤ (closedGridNbhd v ∩ gridBoxFinset n m).card) : v ∈ gridBoxSet n m :=
  mem_gridBoxSet_of_subset_closedGridNbhd_of_two_le_card hcard Finset.inter_subset_left
    Finset.inter_subset_right

private lemma card_le_three_of_mem_intRipsComplex_two_dim_one {m : ℕ}
    {σ : Finset (gridBoxSet 1 m)} (hσ : σ ∈ boxRipsComplex 1 m 2) : σ.card ≤ 3 := by
  let S : Finset ℤ := σ.image fun x ↦ x.1 0
  have hS_ne : S.Nonempty := ((mem_boxRipsComplex_iff.mp hσ).1).image _
  let a : ℤ := S.min' hS_ne
  obtain ⟨xa, hxa, hxa0⟩ := Finset.mem_image.mp (Finset.min'_mem S hS_ne)
  have hsub : S ⊆ {a, a + 1, a + 2} := fun t ht ↦ by
    obtain ⟨xt, hxt, rfl⟩ := Finset.mem_image.mp ht
    have hle : a ≤ xt.1 0 := Finset.min'_le S _ ht
    have hd : intL1Dist xa.1 xt.1 ≤ 2 := (mem_boxRipsComplex_iff.mp hσ).2 xa hxa xt hxt
    rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_one] at hd
    simp only [Pi.sub_apply, hxa0] at hd
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hinj : Function.Injective (fun x : gridBoxSet 1 m ↦ x.1 0) := fun x y h ↦
    Subtype.ext (funext fun i ↦ (Fin.fin_one_eq_zero i).symm ▸ h)
  rw [← Finset.card_image_of_injective σ hinj]
  have h3 : ({a, a + 1, a + 2} : Finset ℤ).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))
  exact (Finset.card_le_card hsub).trans h3

private lemma card_le_one_of_zero_dim {m : ℕ} (σ : Finset (gridBoxSet 0 m)) : σ.card ≤ 1 :=
  Finset.card_le_one.mpr fun _ _ _ _ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i)

private lemma card_insert4_le {α : Type*} [DecidableEq α] (a b c d : α) :
    ({a, b, c, d} : Finset α).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
    ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (by simp)))))

/-- Every simplex `σ ∈ boxRipsComplex n m 2` has at most `2 * n + 1` vertices
(dimension at most `2 * n`). -/
theorem card_le_two_mul_add_one_of_mem_boxRipsComplex_two {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2) : σ.card ≤ 2 * n + 1 := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn; exact (card_le_one_of_zero_dim σ).trans (by decide)
  · exact (card_le_three_of_mem_intRipsComplex_two_dim_one hσ).trans (by decide)
  · obtain ⟨τ, hστ, hmax⟩ := exists_maximal_simplex_superset_boxRipsComplex_two hσ
    have hle : σ.card ≤ (τ.image Subtype.val).card :=
      (Finset.card_le_card hστ).trans (Finset.card_image_of_injective τ Subtype.coe_injective).ge
    rcases maximal_simplex_boxRipsComplex_two hn2 hmax with
      ⟨x, hx⟩ | ⟨x, u, v, _, hx⟩ | ⟨x, u, v, w, _, _, _, hx⟩ <;> rw [hx] at hle
    · exact hle.trans ((Finset.card_le_card Finset.inter_subset_left).trans
        (card_closedGridNbhd x).le)
    · exact hle.trans ((Finset.card_le_card Finset.inter_subset_left).trans
        ((card_insert4_le _ _ _ _).trans (by omega)))
    · exact hle.trans ((Finset.card_le_card Finset.inter_subset_left).trans
        ((card_insert4_le _ _ _ _).trans (by omega)))

/-- Every `(≥ 4)`-simplex (`5 ≤ σ.card`) of `boxRipsComplex n m 2` is contained in the closed
unit neighborhood `closedGridNbhd v.1` of a box vertex `v : gridBoxSet n m`. -/
theorem exists_closedGridNbhd_superset_of_five_le_card_boxRipsComplex {n m : ℕ}
    {σ : Finset (gridBoxSet n m)} (hσ : σ ∈ boxRipsComplex n m 2) (hcard : 5 ≤ σ.card) :
    ∃ v : gridBoxSet n m, σ.image Subtype.val ⊆ closedGridNbhd v.1 := by
  have hn : 2 ≤ n := by
    by_contra hn_lt
    rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
    · have := card_le_one_of_zero_dim σ; omega
    · have := card_le_three_of_mem_intRipsComplex_two_dim_one hσ; omega
  obtain ⟨τ, hστ, hmax⟩ := exists_maximal_simplex_superset_boxRipsComplex_two hσ
  have himg_sub : σ.image Subtype.val ⊆ τ.image Subtype.val := Finset.image_subset_image hστ
  have h5 : 5 ≤ (τ.image Subtype.val).card := by
    rw [Finset.card_image_of_injective _ Subtype.coe_injective]
    exact hcard.trans (Finset.card_le_card hστ)
  rcases maximal_simplex_boxRipsComplex_two hn hmax with
    ⟨x, hx⟩ | ⟨x, u, v, _, hx⟩ | ⟨x, u, v, w, _, _, _, hx⟩
  · have hnbhd : σ.image Subtype.val ⊆ closedGridNbhd x :=
      himg_sub.trans (hx ▸ Finset.inter_subset_left)
    have hbox : σ.image Subtype.val ⊆ gridBoxFinset n m :=
      himg_sub.trans (hx ▸ Finset.inter_subset_right)
    have h2 : 2 ≤ (σ.image Subtype.val).card := by
      rw [Finset.card_image_of_injective _ Subtype.coe_injective]; omega
    exact ⟨⟨x, mem_gridBoxSet_of_subset_closedGridNbhd_of_two_le_card h2 hnbhd hbox⟩, hnbhd⟩
  · rw [hx] at h5
    have h4 := (Finset.card_le_card (Finset.inter_subset_left (s₂ := gridBoxFinset n m))).trans
      (card_insert4_le x (shiftOne x u) (shiftOne x v) (shiftPair x u v))
    omega
  · rw [hx] at h5
    have h4 := (Finset.card_le_card (Finset.inter_subset_left (s₂ := gridBoxFinset n m))).trans
      (card_insert4_le x (shiftPair x u v) (shiftPair x v w) (shiftPair x u w))
    omega

private lemma mem_gridBoxSet_of_forall_coord_exists {n m : ℕ} {S : Finset (Fin n → ℤ)}
    (hS : S ⊆ gridBoxFinset n m) {z : Fin n → ℤ} (hz : ∀ j : Fin n, ∃ y ∈ S, z j = y j) :
    z ∈ gridBoxSet n m := by
  refine mem_gridBoxSet_iff.mpr fun j ↦ ?_
  obtain ⟨y, hyS, hyj⟩ := hz j
  rw [hyj]
  exact mem_gridBoxFinset_iff.mp (hS hyS) j

private lemma mem_of_subset_four_notMem {α : Type*} [DecidableEq α] {S : Finset α}
    (hcard : S.card = 3) {a b c d : α} (hsub : S ⊆ {a, b, c, d}) (ha : a ∉ S) :
    b ∈ S ∧ c ∈ S ∧ d ∈ S ∧ S ⊆ {b, c, d} := by
  have hsub3 : S ⊆ {b, c, d} := fun z hz ↦ by
    have hz' := hsub hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
    rcases hz' with rfl | hz'
    · exact absurd hz ha
    · exact hz'
  have hmem : ∀ p q r : α, S ⊆ {p, q, r} → p ∈ S := fun p q r hpqr ↦ by
    by_contra hp
    have h2 : S ⊆ {q, r} := fun z hz ↦ by
      have hz' := hpqr hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
      rcases hz' with rfl | hz'
      · exact absurd hz hp
      · exact hz'
    have hc2 : ({q, r} : Finset α).card ≤ 2 := (Finset.card_insert_le _ _).trans (by simp)
    have := (Finset.card_le_card h2).trans hc2
    omega
  refine ⟨hmem b c d hsub3, hmem c b d fun z hz ↦ ?_, hmem d b c fun z hz ↦ ?_, hsub3⟩
  · have := hsub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
  · have := hsub3 hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto

private lemma mem_of_subset_four_notMem₂ {α : Type*} [DecidableEq α] {S : Finset α}
    (hcard : S.card = 3) {a b c d : α} (hsub : S ⊆ {a, b, c, d}) (hb : b ∉ S) :
    a ∈ S ∧ c ∈ S ∧ d ∈ S ∧ S ⊆ {a, c, d} :=
  mem_of_subset_four_notMem hcard (fun z hz ↦ by
    have := hsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl <;> simp) hb

private lemma mem_of_subset_four_notMem₃ {α : Type*} [DecidableEq α] {S : Finset α}
    (hcard : S.card = 3) {a b c d : α} (hsub : S ⊆ {a, b, c, d}) (hc : c ∉ S) :
    a ∈ S ∧ b ∈ S ∧ d ∈ S ∧ S ⊆ {a, b, d} :=
  mem_of_subset_four_notMem hcard (fun z hz ↦ by
    have := hsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl <;> simp) hc

private lemma mem_of_subset_four_notMem₄ {α : Type*} [DecidableEq α] {S : Finset α}
    (hcard : S.card = 3) {a b c d : α} (hsub : S ⊆ {a, b, c, d}) (hd : d ∉ S) :
    a ∈ S ∧ b ∈ S ∧ c ∈ S ∧ S ⊆ {a, b, c} :=
  mem_of_subset_four_notMem hcard (fun z hz ↦ by
    have := hsub hz; simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
    rcases this with rfl | rfl | rfl | rfl <;> simp) hd

private lemma exists_closedGridNbhd_tet_corner {n m : ℕ} {S : Finset (Fin n → ℤ)}
    (hS_box : S ⊆ gridBoxFinset n m) {x : Fin n → ℤ} {a b c : SignedCoord n}
    (hab : a.1 ≠ b.1) (hx : x ∈ S) (hxa : shiftPair x a b ∈ S)
    (hsub : S ⊆ {x, shiftPair x a b, shiftPair x a c}) :
    ∃ v : gridBoxSet n m, S ⊆ closedGridNbhd v.1 := by
  let center : Fin n → ℤ := shiftOne x a
  have hc_mem : center ∈ gridBoxSet n m := by
    refine mem_gridBoxSet_of_forall_coord_exists hS_box fun j ↦ ?_
    by_cases hj : j = a.1
    · subst hj
      refine ⟨shiftPair x a b, hxa, ?_⟩
      simp only [center, shiftOne_apply, ↓reduceIte, shiftPair_apply_of_ne x hab a.1]
    · refine ⟨x, hx, ?_⟩
      simp only [center, shiftOne_apply, hj, ↓reduceIte]
  refine ⟨⟨center, hc_mem⟩, fun z hz ↦ ?_⟩
  have hz' := hsub hz
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
  rcases hz' with rfl | rfl | rfl <;> simp [mem_closedGridNbhd_iff, center]

/-- Every `2`-simplex (`σ.card = 3`) of `boxRipsComplex n m 2` is contained in the closed unit
neighborhood `closedGridNbhd v.1` of a box vertex `v : gridBoxSet n m`. -/
theorem triangle_subset_closedGridNbhd_box_of_mem {n m : ℕ} {σ : Finset (gridBoxSet n m)}
    (hσ : σ ∈ boxRipsComplex n m 2) (hcard : σ.card = 3) :
    ∃ v : gridBoxSet n m, σ.image Subtype.val ⊆ closedGridNbhd v.1 := by
  let S : Finset (Fin n → ℤ) := σ.image Subtype.val
  have hS_card : S.card = 3 := by
    rw [Finset.card_image_of_injective _ Subtype.coe_injective]; exact hcard
  have hS_box : S ⊆ gridBoxFinset n m := fun z hz ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hz
    exact mem_gridBoxFinset_iff.mpr (mem_gridBoxSet_iff.mp a.2)
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have hn : n = 0 := by omega
    subst hn; have := card_le_one_of_zero_dim σ; omega
  · let T : Finset ℤ := S.image fun x ↦ x 0
    have hT_ne : T.Nonempty := (Finset.card_pos.mp (by omega : 0 < S.card)).image _
    let a : ℤ := T.min' hT_ne
    obtain ⟨xa, hxa, hxa0⟩ := Finset.mem_image.mp (Finset.min'_mem T hT_ne)
    have hsubT : T ⊆ {a, a + 1, a + 2} := fun t ht ↦ by
      obtain ⟨xt, hxt, rfl⟩ := Finset.mem_image.mp ht
      have hle : a ≤ xt 0 := Finset.min'_le T _ ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxa
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hxt
      have hd := (mem_boxRipsComplex_iff.mp hσ).2 u hu v hv
      rw [intL1Dist_def, intL1Norm_def, Fin.sum_univ_one] at hd
      simp only [Pi.sub_apply, hxa0] at hd
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    have hT_card : T.card = 3 := by
      have hinj : Function.Injective (fun x : Fin 1 → ℤ ↦ x 0) := fun x y h ↦
        funext fun i ↦ (Fin.fin_one_eq_zero i).symm ▸ h
      rw [Finset.card_image_of_injective _ hinj, hS_card]
    have hT_eq : T = {a, a + 1, a + 2} := by
      refine Finset.eq_of_subset_of_card_le hsubT ?_
      have hle3 : ({a, a + 1, a + 2} : Finset ℤ).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
          ((Finset.card_insert_le _ _).trans (by simp)))
      omega
    have ha1_mem : a + 1 ∈ T := by rw [hT_eq]; simp
    obtain ⟨xm, hxmS, hxm0⟩ := Finset.mem_image.mp ha1_mem
    refine ⟨⟨xm, mem_gridBoxSet_iff.mpr (mem_gridBoxFinset_iff.mp (hS_box hxmS))⟩,
      fun y hyS ↦ ?_⟩
    have hyT : y 0 ∈ ({a, a + 1, a + 2} : Finset ℤ) := by
      rw [← hT_eq]; exact Finset.mem_image_of_mem _ hyS
    rw [mem_closedGridNbhd_iff, intL1Dist_def, intL1Norm_def, Fin.sum_univ_one]
    simp only [Pi.sub_apply, hxm0]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hyT; omega
  · obtain ⟨τ, hστ, hmax⟩ := exists_maximal_simplex_superset_boxRipsComplex_two hσ
    have hSτ : S ⊆ τ.image Subtype.val := Finset.image_subset_image hστ
    rcases maximal_simplex_boxRipsComplex_two hn2 hmax with
      ⟨x, hx⟩ | ⟨x, u, v, huv, hx⟩ | ⟨x, u, v, w, huv, hvw, huw, hx⟩
    · have hnbhd : S ⊆ closedGridNbhd x := hSτ.trans (hx ▸ Finset.inter_subset_left)
      exact ⟨⟨x, mem_gridBoxSet_of_subset_closedGridNbhd_of_two_le_card
        (by omega : 2 ≤ S.card) hnbhd hS_box⟩, hnbhd⟩
    · have hS4 : S ⊆ {x, shiftOne x u, shiftOne x v, shiftPair x u v} :=
        hSτ.trans (hx ▸ Finset.inter_subset_left)
      by_cases h4 : shiftPair x u v ∈ S
      · by_cases h3 : shiftOne x v ∈ S
        · by_cases h2 : shiftOne x u ∈ S
          · by_cases h1 : x ∈ S
            · have hsub : ({x, shiftOne x u, shiftOne x v, shiftPair x u v} :
                  Finset (Fin n → ℤ)) ⊆ S := fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl <;> assumption
              have hne1 : x ≠ shiftOne x u := fun h ↦ by
                have := intL1Dist_self_shiftOne x u; rw [← h, intL1Dist_self] at this; omega
              have hne2 : x ≠ shiftOne x v := fun h ↦ by
                have := intL1Dist_self_shiftOne x v; rw [← h, intL1Dist_self] at this; omega
              have hne3 : x ≠ shiftPair x u v := fun h ↦ by
                have := intL1Dist_self_shiftPair_of_ne x huv
                rw [← h, intL1Dist_self] at this; omega
              have hne4 : shiftOne x u ≠ shiftOne x v := fun h ↦
                huv (congrArg Prod.fst (shiftOne_injective_right x h))
              have hne5 : shiftOne x u ≠ shiftPair x u v := fun h ↦ by
                have := intL1Dist_shiftOne_shiftPair x u v; rw [← h, intL1Dist_self] at this; omega
              have hne6 : shiftOne x v ≠ shiftPair x u v := fun h ↦ by
                have := intL1Dist_shiftOne_shiftPair x v u
                rw [shiftPair_comm, ← h, intL1Dist_self] at this; omega
              have hcard4 : ({x, shiftOne x u, shiftOne x v, shiftPair x u v} :
                  Finset (Fin n → ℤ)).card = 4 := by
                simp [Finset.card_insert_of_notMem, hne1, hne2, hne3, hne4, hne5, hne6]
              have := Finset.card_le_card hsub; omega
            · refine ⟨⟨shiftPair x u v, mem_gridBoxSet_iff.mpr
                (mem_gridBoxFinset_iff.mp (hS_box h4))⟩, fun z hz ↦ ?_⟩
              dsimp only; have hz' := hS4 hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
              rcases hz' with rfl | rfl | rfl | rfl
              · exact absurd hz h1
              · rw [mem_closedGridNbhd_iff, intL1Dist_comm, intL1Dist_shiftOne_shiftPair]
              · rw [mem_closedGridNbhd_iff, intL1Dist_comm, shiftPair_comm,
                  intL1Dist_shiftOne_shiftPair]
              · rw [mem_closedGridNbhd_iff, intL1Dist_self]; decide
          · obtain ⟨_, _, _, hsub3⟩ := mem_of_subset_four_notMem₂ hS_card hS4 h2
            refine ⟨⟨shiftOne x v, mem_gridBoxSet_iff.mpr
              (mem_gridBoxFinset_iff.mp (hS_box h3))⟩, fun z hz ↦ ?_⟩
            dsimp only; have hz' := hsub3 hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
            rcases hz' with rfl | rfl | rfl
            · rw [mem_closedGridNbhd_iff, intL1Dist_shiftOne_self]
            · rw [mem_closedGridNbhd_iff, intL1Dist_self]; decide
            · rw [mem_closedGridNbhd_iff, shiftPair_comm, intL1Dist_shiftOne_shiftPair]
        · obtain ⟨_, h2, _, hsub3⟩ := mem_of_subset_four_notMem₃ hS_card hS4 h3
          refine ⟨⟨shiftOne x u, mem_gridBoxSet_iff.mpr
            (mem_gridBoxFinset_iff.mp (hS_box h2))⟩, fun z hz ↦ ?_⟩
          dsimp only; have hz' := hsub3 hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
          rcases hz' with rfl | rfl | rfl
          · rw [mem_closedGridNbhd_iff, intL1Dist_shiftOne_self]
          · rw [mem_closedGridNbhd_iff, intL1Dist_self]; decide
          · rw [mem_closedGridNbhd_iff, intL1Dist_shiftOne_shiftPair]
      · obtain ⟨h1, _, _, hsub3⟩ := mem_of_subset_four_notMem₄ hS_card hS4 h4
        refine ⟨⟨x, mem_gridBoxSet_iff.mpr (mem_gridBoxFinset_iff.mp (hS_box h1))⟩,
          fun z hz ↦ ?_⟩
        dsimp only; have hz' := hsub3 hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl | rfl
        · rw [mem_closedGridNbhd_iff, intL1Dist_self]; decide
        · rw [mem_closedGridNbhd_iff, intL1Dist_self_shiftOne]
        · rw [mem_closedGridNbhd_iff, intL1Dist_self_shiftOne]
    · have hS4 : S ⊆ {x, shiftPair x u v, shiftPair x v w, shiftPair x u w} :=
        hSτ.trans (hx ▸ Finset.inter_subset_left)
      by_cases h1 : x ∈ S
      · by_cases h4 : shiftPair x u w ∈ S
        · by_cases h3 : shiftPair x v w ∈ S
          · by_cases h2 : shiftPair x u v ∈ S
            · have hsub : ({x, shiftPair x u v, shiftPair x v w, shiftPair x u w} :
                  Finset (Fin n → ℤ)) ⊆ S := fun z hz ↦ by
                simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl | rfl | rfl <;> assumption
              have hne1 : x ≠ shiftPair x u v := fun h ↦ by
                have := intL1Dist_self_shiftPair_of_ne x huv
                rw [← h, intL1Dist_self] at this; omega
              have hne2 : x ≠ shiftPair x v w := fun h ↦ by
                have := intL1Dist_self_shiftPair_of_ne x hvw
                rw [← h, intL1Dist_self] at this; omega
              have hne3 : x ≠ shiftPair x u w := fun h ↦ by
                have := intL1Dist_self_shiftPair_of_ne x huw
                rw [← h, intL1Dist_self] at this; omega
              have hne4 : shiftPair x u v ≠ shiftPair x v w := fun h ↦ by
                have hd := intL1Dist_shiftPair_shiftPair_left x v u w
                rw [shiftPair_comm x v u, h, intL1Dist_self] at hd
                split_ifs at hd with huw'; exact huw (congrArg Prod.fst huw')
              have hne5 : shiftPair x u v ≠ shiftPair x u w := fun h ↦ by
                have hd := intL1Dist_shiftPair_shiftPair_left x u v w
                rw [h, intL1Dist_self] at hd
                split_ifs at hd with hvw'; exact hvw (congrArg Prod.fst hvw')
              have hne6 : shiftPair x v w ≠ shiftPair x u w := fun h ↦ by
                have hd := intL1Dist_shiftPair_shiftPair_left x w v u
                rw [shiftPair_comm x w v, shiftPair_comm x w u, h, intL1Dist_self] at hd
                split_ifs at hd with huv'; exact huv (congrArg Prod.fst huv').symm
              have hcard4 : ({x, shiftPair x u v, shiftPair x v w, shiftPair x u w} :
                  Finset (Fin n → ℤ)).card = 4 := by
                simp [Finset.card_insert_of_notMem, hne1, hne2, hne3, hne4, hne5, hne6]
              have := Finset.card_le_card hsub; omega
            · obtain ⟨_, _, _, hsub3⟩ := mem_of_subset_four_notMem₂ hS_card hS4 h2
              have hsub' : S ⊆ {x, shiftPair x w v, shiftPair x w u} := fun z hz ↦ by
                have := hsub3 hz
                simp only [Finset.mem_insert, Finset.mem_singleton,
                  shiftPair_comm x w v, shiftPair_comm x w u] at this ⊢; exact this
              exact exists_closedGridNbhd_tet_corner hS_box hvw.symm h1
                (shiftPair_comm x v w ▸ h3) hsub'
          · obtain ⟨_, h2, _, hsub3⟩ := mem_of_subset_four_notMem₃ hS_card hS4 h3
            exact exists_closedGridNbhd_tet_corner hS_box huv h1 h2 hsub3
        · obtain ⟨_, h2, _, hsub3⟩ := mem_of_subset_four_notMem₄ hS_card hS4 h4
          have hsub' : S ⊆ {x, shiftPair x v u, shiftPair x v w} := fun z hz ↦ by
            have := hsub3 hz
            simp only [Finset.mem_insert, Finset.mem_singleton,
              shiftPair_comm x v u] at this ⊢; exact this
          exact exists_closedGridNbhd_tet_corner hS_box huv.symm h1
            (shiftPair_comm x u v ▸ h2) hsub'
      · obtain ⟨h2, h3, _, hsub3⟩ := mem_of_subset_four_notMem hS_card hS4 h1
        let c : Fin n → ℤ := shiftOne (shiftPair x u v) w
        have hc_mem : c ∈ gridBoxSet n m := by
          refine mem_gridBoxSet_of_forall_coord_exists hS_box fun j ↦ ?_
          by_cases hj : j = w.1
          · subst hj
            refine ⟨shiftPair x v w, h3, ?_⟩
            simp only [c, shiftOne_apply, ↓reduceIte, shiftPair_apply_of_ne x huv w.1,
              huw.symm, hvw.symm, shiftPair_apply_of_ne x hvw w.1]
          · refine ⟨shiftPair x u v, h2, ?_⟩
            simp only [c, shiftOne_apply, hj, ↓reduceIte]
        refine ⟨⟨c, hc_mem⟩, fun z hz ↦ ?_⟩
        have hz' := hsub3 hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        rcases hz' with rfl | rfl | rfl
        · rw [mem_closedGridNbhd_iff]; dsimp only [c]; simp
        · have hc_eq : c = shiftOne (shiftPair x v w) u := by
            dsimp only [c]
            rw [shiftOne_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint,
              shiftOne_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint,
              add_assoc x _ _, add_comm (intAxisPoint n u.1 _), ← add_assoc x _ _,
              add_right_comm (x + intAxisPoint n v.1 _) _ _]
          rw [mem_closedGridNbhd_iff]; dsimp only; rw [hc_eq]; simp
        · have hc_eq : c = shiftOne (shiftPair x u w) v := by
            dsimp only [c]
            rw [shiftOne_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint,
              shiftOne_eq_add_intAxisPoint, shiftPair_eq_add_intAxisPoint,
              add_right_comm (x + intAxisPoint n u.1 _) _ _]
          rw [mem_closedGridNbhd_iff]; dsimp only; rw [hc_eq]; simp

end Papers.arxiv_2511_04238
