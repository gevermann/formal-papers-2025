module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Ghalavand, Sandi Klavžar, Ning Yang,
   "On decycling and forest numbers of Cartesian products of trees", arXiv:2501.06902,
   https://arxiv.org/abs/2501.06902, DOI: https://doi.org/10.1007/s40840-025-01972-9. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06902.MatchingPrism
public import Papers.arxiv_2501_06902.StarUpperBound

/-!
# Equality Characterization for Decycling and Forest Numbers of Tree Products

Formalization under standard Lean axioms of Section 3 and the first two results of Section 4
from Ali Ghalavand, Sandi Klavžar, and Ning Yang, *On decycling and forest numbers of Cartesian
products of trees* (`arXiv:2501.06902`, `GKN-Revised_version.tex`):

1. **Strict lower bounds when non-star factors appear**:
   - When `2 ≤ n < n'` and `T'` is a tree of order `n'` not isomorphic to `S_{n'}`, any feedback
     vertex set of `T □ T'` of size `≤ n - 1` either leaves two vertical fibers and two horizontal
     fibers empty (ruled out by the cross-subgraph cycle obstruction) or leaves exactly one
     vertical fiber empty and hits every remaining vertical fiber in a single vertex, which yields
     an induced `P_2 □ P_4` subgraph hit in at most one vertex, contradicting `∇(P_2 □ P_4) ≥ 2`
     (`card_le_decyclingNum_boxProd_of_card_lt_of_not_isStar`,
     `le_decyclingNum_boxProd_of_lt_of_not_iso_starGraph`).
   - When `n = n' ≥ 4` and neither `T` nor `T'` is a star, commutativity of `□` reduces to the
     same two-case obstruction, giving `n ≤ (T □ T').decyclingNum`
     (`card_le_decyclingNum_boxProd_of_card_eq_of_not_isStar`,
     `le_decyclingNum_boxProd_of_eq_of_not_iso_starGraph`).
2. **Complete equality characterization for `∇(T □ T')` and `f(T □ T')`**:
   - For finite trees `T` and `T'` of orders `2 ≤ n ≤ n'`, `(T □ T').decyclingNum = n - 1` (and
     equivalently `(T □ T').forestNum = n * n' - n + 1`) holds if and only if at least one of
     `T, T'` is a star when `n = n'`, and if and only if `T'` is a star when `n < n'`
     (`decyclingNum_boxProd_eq_card_sub_one_iff_of_card_eq`,
     `decyclingNum_boxProd_eq_card_sub_one_iff_of_card_lt`,
     `decyclingNum_boxProd_eq_sub_one_characterization`,
     `forestNum_boxProd_eq_iff_of_card_eq`,
     `forestNum_boxProd_eq_iff_of_card_lt`,
     `forestNum_boxProd_le_and_eq_characterization`).
3. **Products where the star is the smaller factor**:
   - When `2 ≤ n' < n` and `T` is a non-star tree of order `n`,
     `n' ≤ (T □ S_{n'}).decyclingNum ≤ n - 1`
     (`card_le_decyclingNum_boxProd_isStar_and_le`,
     `decyclingNum_boxProd_small_star_bounds`).
   - When `T` is a nontrivial non-star tree of order `n + 1`,
     `(S_n □ T).decyclingNum = n` and `(S_n □ T).forestNum = n ^ 2`
     (`decyclingNum_and_forestNum_isStar_boxProd_of_card_eq_succ`,
     `decyclingNum_and_forestNum_starGraph_boxProd_succ`).
4. **Concrete non-vacuity and sharpness witnesses** on `pathGraph 3`, `pathGraph 4`, and
   `starGraph`.

## Main declarations

- **Non-star lower bounds**:
  `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_of_card_lt_of_not_isStar`,
  `Papers.arxiv_2501_06902.le_decyclingNum_boxProd_of_lt_of_not_iso_starGraph`,
  `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_of_card_eq_of_not_isStar`,
  `Papers.arxiv_2501_06902.le_decyclingNum_boxProd_of_eq_of_not_iso_starGraph`.
- **Equality characterization**:
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_card_sub_one_iff_of_card_eq`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_card_sub_one_iff_of_card_lt`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_sub_one_characterization`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_eq_iff_of_card_eq`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_eq_iff_of_card_lt`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_le_and_eq_characterization`.
- **Small-star factor bounds**:
  `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_isStar_and_le`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_small_star_bounds`,
  `Papers.arxiv_2501_06902.decyclingNum_and_forestNum_isStar_boxProd_of_card_eq_succ`,
  `Papers.arxiv_2501_06902.decyclingNum_and_forestNum_starGraph_boxProd_succ`.
- **Concrete witnesses**:
  `Papers.arxiv_2501_06902.four_le_decyclingNum_pathGraph_four_boxProd_four`,
  `Papers.arxiv_2501_06902.three_le_decyclingNum_pathGraph_three_boxProd_four`,
  `Papers.arxiv_2501_06902.decyclingNum_pathGraph_four_boxProd_starGraph_two_bounds`,
  `Papers.arxiv_2501_06902.decyclingNum_starGraph_three_boxProd_pathGraph_four`,
  `Papers.arxiv_2501_06902.forestNum_starGraph_three_boxProd_pathGraph_four`.

## Source correspondence

Corresponds to `GKN-Revised_version.tex` (`arXiv:2501.06902`):
- Section 3, Lemma 3.1 (lines 136–154):
  `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_of_card_lt_of_not_isStar`,
  `Papers.arxiv_2501_06902.le_decyclingNum_boxProd_of_lt_of_not_iso_starGraph`,
  `Papers.arxiv_2501_06902.three_le_decyclingNum_pathGraph_three_boxProd_four`.
- Section 3, Lemma 3.2 (lines 156–165):
  `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_of_card_eq_of_not_isStar`,
  `Papers.arxiv_2501_06902.le_decyclingNum_boxProd_of_eq_of_not_iso_starGraph`.
- Section 3, Theorem 3.3 (lines 170–180):
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_card_sub_one_iff_of_card_eq`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_card_sub_one_iff_of_card_lt`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_eq_sub_one_characterization`.
- Section 3, Corollary 3.4 (lines 185–191):
  `Papers.arxiv_2501_06902.forestNum_boxProd_eq_iff_of_card_eq`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_eq_iff_of_card_lt`,
  `Papers.arxiv_2501_06902.forestNum_boxProd_le_and_eq_characterization`.
- Section 4, Theorem 4.1 (lines 200–207):
  `Papers.arxiv_2501_06902.card_le_decyclingNum_boxProd_isStar_and_le`,
  `Papers.arxiv_2501_06902.decyclingNum_boxProd_small_star_bounds`,
  `Papers.arxiv_2501_06902.decyclingNum_pathGraph_four_boxProd_starGraph_two_bounds`.
- Section 4, Corollary 4.2 (lines 209–212):
  `Papers.arxiv_2501_06902.decyclingNum_and_forestNum_isStar_boxProd_of_card_eq_succ`,
  `Papers.arxiv_2501_06902.decyclingNum_and_forestNum_starGraph_boxProd_succ`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_06902

open SimpleGraph

/-! ### 1. Pigeonhole Single-Vertex Layer Decomposition and `P_2 □ P_4` Obstruction -/

section LayerObstruction

private noncomputable def rightSlice {V W : Type*} (S : Finset (V × W)) (v : V) :
    Finset (V × W) := by
  classical
  exact S.filter fun p ↦ p.1 = v

private lemma mem_rightSlice {V W : Type*} {S : Finset (V × W)} {v : V} {p : V × W} :
    p ∈ rightSlice S v ↔ p ∈ S ∧ p.1 = v := by
  classical
  simp [rightSlice]

private lemma sum_card_rightSlice {V W : Type*} [Fintype V] (S : Finset (V × W)) :
    ∑ v : V, (rightSlice S v).card = S.card := by
  classical
  have h := Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (s := S) (t := Finset.univ)
    (fun _ _ ↦ Finset.mem_univ _)
  refine (Finset.sum_congr rfl fun _ _ ↦ rfl).trans h.symm

private lemma card_rightSlice_eq_zero_iff {V W : Type*} {S : Finset (V × W)} {v : V} :
    (rightSlice S v).card = 0 ↔ ∀ u : W, (v, u) ∉ S := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h u hu ↦ h (v, u) (mem_rightSlice.mpr ⟨hu, rfl⟩), fun h p hp ↦ ?_⟩
  rcases mem_rightSlice.mp hp with ⟨hpS, rfl⟩
  exact h p.2 hpS

private lemma exists_unique_empty_right_layer {V W : Type*} [Fintype V]
    {S : Finset (V × W)} (hcard : S.card + 1 ≤ Fintype.card V)
    (hno2 : ¬ ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ (∀ u : W, (v₁, u) ∉ S) ∧ (∀ u : W, (v₂, u) ∉ S)) :
    ∃ vᵢ : V, (∀ u : W, (vᵢ, u) ∉ S) ∧ ∀ v : V, v ≠ vᵢ → (rightSlice S v).card = 1 := by
  classical
  have hex : ∃ vᵢ : V, ∀ u : W, (vᵢ, u) ∉ S := by
    by_contra hall
    push Not at hall
    have hge1 : ∀ v ∈ (Finset.univ : Finset V), 1 ≤ (rightSlice S v).card := fun v _ ↦ by
      obtain ⟨u, hu⟩ := hall v
      exact Finset.one_le_card.mpr ⟨(v, u), mem_rightSlice.mpr ⟨hu, rfl⟩⟩
    have hsum := Finset.sum_le_sum hge1
    rw [sum_card_rightSlice] at hsum
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at hsum
    omega
  obtain ⟨vᵢ, hvᵢ⟩ := hex
  have hpos : ∀ v : V, v ≠ vᵢ → 1 ≤ (rightSlice S v).card := by
    intro v hne
    by_contra hlt
    have hz : (rightSlice S v).card = 0 := by omega
    exact hno2 ⟨v, vᵢ, hne, card_rightSlice_eq_zero_iff.mp hz, hvᵢ⟩
  have hsum_erase :
      ∑ v ∈ Finset.univ.erase vᵢ, (rightSlice S v).card =
        ∑ v ∈ Finset.univ.erase vᵢ, 1 := by
    have hadd := Finset.add_sum_erase Finset.univ (fun v ↦ (rightSlice S v).card)
      (Finset.mem_univ vᵢ)
    rw [sum_card_rightSlice, card_rightSlice_eq_zero_iff.mpr hvᵢ, zero_add] at hadd
    have hle_sum : ∑ v ∈ Finset.univ.erase vᵢ, 1 ≤ ∑ v ∈ Finset.univ.erase vᵢ,
        (rightSlice S v).card :=
      Finset.sum_le_sum fun v hv ↦ hpos v (Finset.mem_erase.mp hv).1
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ vᵢ),
      Finset.card_univ, smul_eq_mul, mul_one] at hle_sum ⊢
    omega
  have hall1 := (Finset.sum_eq_sum_iff_of_le
    (fun v hv ↦ hpos v (Finset.mem_erase.mp hv).1)).mp hsum_erase.symm
  refine ⟨vᵢ, hvᵢ, fun v hne ↦ ?_⟩
  exact (hall1 v (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ v⟩)).symm

private lemma exists_adj_of_two_le_card {V : Type*} [Fintype V] {T : SimpleGraph V}
    (hconn : T.Connected) (hV : 2 ≤ Fintype.card V) (vᵢ : V) :
    ∃ vₗ : V, T.Adj vᵢ vₗ := by
  classical
  have hcard_erase : (Finset.univ.erase vᵢ).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ vᵢ), Finset.card_univ]
  have hpos : 0 < (Finset.univ.erase vᵢ).card := by omega
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
  have hne : w ≠ vᵢ := (Finset.mem_erase.mp hw).1
  obtain ⟨p⟩ := hconn vᵢ w
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ u _ hadj _ => exact ⟨u, hadj⟩

private def boxProdTwoFourEmb {V W : Type*} {T : SimpleGraph V} {T' : SimpleGraph W}
    {vᵢ vₗ : V} (hadj : T.Adj vᵢ vₗ) (f : pathGraph 4 ↪g T') :
    pathGraph 2 □ pathGraph 4 ↪g T □ T' where
  toFun q := (if q.1 = 0 then vᵢ else vₗ, f q.2)
  inj' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    obtain ⟨ha, hb⟩ := Prod.mk.inj h
    have ha' : a₁ = a₂ := by
      fin_cases a₁ <;> fin_cases a₂
      · rfl
      · change vᵢ = vₗ at ha; exact (hadj.ne ha).elim
      · change vₗ = vᵢ at ha; exact (hadj.ne ha.symm).elim
      · rfl
    exact Prod.ext ha' (f.injective hb)
  map_rel_iff' := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    have h1 : T.Adj (if a₁ = 0 then vᵢ else vₗ) (if a₂ = 0 then vᵢ else vₗ) ↔
        (pathGraph 2).Adj a₁ a₂ := by
      fin_cases a₁ <;> fin_cases a₂ <;>
        simp [hadj, hadj.symm, (by decide : (pathGraph 2).Adj 0 1),
          (by decide : (pathGraph 2).Adj 1 0)]
    have h2 : (if a₁ = 0 then vᵢ else vₗ) = (if a₂ = 0 then vᵢ else vₗ) ↔ a₁ = a₂ := by
      fin_cases a₁ <;> fin_cases a₂ <;> simp [hadj.ne, hadj.ne']
    change (T □ T').Adj (if a₁ = 0 then vᵢ else vₗ, f b₁) (if a₂ = 0 then vᵢ else vₗ, f b₂) ↔
      (pathGraph 2 □ pathGraph 4).Adj (a₁, b₁) (a₂, b₂)
    rw [boxProd_adj, boxProd_adj, f.map_rel_iff, f.injective.eq_iff, h1, h2]

private lemma not_isFeedbackVertexSet_of_not_two_empty_right_layers_of_not_isStar
    {V W : Type*} [Fintype V] {T : SimpleGraph V} {T' : SimpleGraph W}
    (hV : 2 ≤ Fintype.card V) (hT : T.IsTree) (hT' : T'.IsTree) (hT'_not : ¬ T'.IsStar)
    {S : Finset (V × W)} (hcard : S.card + 1 ≤ Fintype.card V)
    (hno2 : ¬ ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ (∀ u : W, (v₁, u) ∉ S) ∧ (∀ u : W, (v₂, u) ∉ S)) :
    ¬ (T □ T').IsFeedbackVertexSet (S : Set (V × W)) := by
  classical
  intro hS
  obtain ⟨vᵢ, hvᵢ, hslice1⟩ := exists_unique_empty_right_layer hcard hno2
  obtain ⟨vₗ, hadj⟩ := exists_adj_of_two_le_card hT.connected hV vᵢ
  obtain ⟨f⟩ := hT'.nonempty_pathGraph_four_embedding_of_not_isStar hT'_not
  let φ : pathGraph 2 □ pathGraph 4 ↪g T □ T' := boxProdTwoFourEmb hadj f
  let SY : Finset (Fin 2 × Fin 4) := Finset.univ.filter fun q ↦ φ q ∈ S
  have hSY_fvs : (pathGraph 2 □ pathGraph 4).IsFeedbackVertexSet (SY : Set (Fin 2 × Fin 4)) := by
    rw [isFeedbackVertexSet_iff]
    let g : (pathGraph 2 □ pathGraph 4).induce (SY : Set (Fin 2 × Fin 4))ᶜ →g
        (T □ T').induce (S : Set (V × W))ᶜ :=
      { toFun := fun q ↦ ⟨φ q.1, fun hmem ↦ q.2 (Finset.mem_coe.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩))⟩
        map_rel' := fun hadj' ↦ φ.map_rel_iff.mpr hadj' }
    exact (isFeedbackVertexSet_iff.mp hS).comap g fun q₁ q₂ hq ↦
      Subtype.ext (φ.injective (congrArg Subtype.val hq))
  have hSY_ge : 2 ≤ SY.card :=
    two_le_decyclingNum_pathGraph_two_boxProd_four.trans hSY_fvs.decyclingNum_le_card
  have himg_sub : SY.image φ ⊆ rightSlice S vₗ := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨⟨a, b⟩, hq, rfl⟩
    have hpS : φ (a, b) ∈ S := (Finset.mem_filter.mp hq).2
    fin_cases a
    · exact (hvᵢ (f b) hpS).elim
    · exact mem_rightSlice.mpr ⟨hpS, rfl⟩
  have hSY_le : SY.card ≤ 1 := by
    calc SY.card = (SY.image φ).card := (Finset.card_image_of_injective SY φ.injective).symm
      _ ≤ (rightSlice S vₗ).card := Finset.card_le_card himg_sub
      _ = 1 := hslice1 vₗ hadj.ne'
  omega

end LayerObstruction

/-! ### 2. Strict Lower Bounds for Non-Star Tree Products -/

section NonStarLowerBounds

/-- For finite trees `T` on `V` and `T'` on `W` with `2 ≤ Fintype.card V < Fintype.card W` and
`¬ T'.IsStar`, the decycling number of `T □ T'` is at least `Fintype.card V`. -/
theorem card_le_decyclingNum_boxProd_of_card_lt_of_not_isStar {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hV2 : 2 ≤ Fintype.card V) (hlt : Fintype.card V < Fintype.card W)
    (hT'_not : ¬ T'.IsStar) :
    Fintype.card V ≤ (T □ T').decyclingNum := by
  rw [le_decyclingNum_iff]
  intro S hS
  by_contra hltS
  by_cases h2 : ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ (∀ u : W, (v₁, u) ∉ S) ∧ (∀ u : W, (v₂, u) ∉ S)
  · obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := h2
    obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ :=
      exists_two_empty_left_layers_of_card_add_two_le (S := S) (by omega)
    exact not_isFeedbackVertexSet_of_two_disjoint_layers hT hT' hv hu hv₁ hv₂ hu₁ hu₂ hS
  · exact not_isFeedbackVertexSet_of_not_two_empty_right_layers_of_not_isStar
      hV2 hT hT' hT'_not (by omega) h2 hS

/-- For finite trees `T` and `T'` of orders `n` and `n'` with `2 ≤ n < n'` and `T' ≇ S_{n'}`,
`n ≤ (T □ T').decyclingNum`. -/
theorem le_decyclingNum_boxProd_of_lt_of_not_iso_starGraph {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} {n n' : ℕ}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n')
    (hn2 : 2 ≤ n) (hnn' : n < n')
    (hnot_iso : IsEmpty (T' ≃g starGraph (⟨0, by omega⟩ : Fin n'))) :
    n ≤ (T □ T').decyclingNum := by
  have hT'_not : ¬ T'.IsStar := fun hstar ↦
    hnot_iso.false ((isStar_iff_nonempty_iso_starGraph hn' ⟨0, by omega⟩).mp hstar).some
  rw [← hn]
  exact card_le_decyclingNum_boxProd_of_card_lt_of_not_isStar hT hT' (by omega) (by omega) hT'_not

/-- For finite trees `T` on `V` and `T'` on `W` of equal order `Fintype.card V = Fintype.card W ≥ 4`
such that neither `T` nor `T'` is a star, `Fintype.card V ≤ (T □ T').decyclingNum`. -/
theorem card_le_decyclingNum_boxProd_of_card_eq_of_not_isStar {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hV4 : 4 ≤ Fintype.card V) (heq : Fintype.card V = Fintype.card W)
    (hT_not : ¬ T.IsStar) (hT'_not : ¬ T'.IsStar) :
    Fintype.card V ≤ (T □ T').decyclingNum := by
  rw [le_decyclingNum_iff]
  intro S hS
  by_cases h2R : ∃ v₁ v₂ : V, v₁ ≠ v₂ ∧ (∀ u : W, (v₁, u) ∉ S) ∧ (∀ u : W, (v₂, u) ∉ S)
  · by_cases h2L : ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ (∀ v : V, (v, u₁) ∉ S) ∧ (∀ v : V, (v, u₂) ∉ S)
    · by_contra _
      obtain ⟨v₁, v₂, hv, hv₁, hv₂⟩ := h2R
      obtain ⟨u₁, u₂, hu, hu₁, hu₂⟩ := h2L
      exact not_isFeedbackVertexSet_of_two_disjoint_layers hT hT' hv hu hv₁ hv₂ hu₁ hu₂ hS
    · by_contra hltS
      let S' : Finset (W × V) := S.map (Equiv.prodComm V W).toEmbedding
      let e : (T' □ T).induce (S' : Set (W × V))ᶜ →g (T □ T').induce (S : Set (V × W))ᶜ :=
        { toFun := fun p ↦ ⟨(p.1.2, p.1.1), fun hpS ↦ p.2 (Finset.mem_coe.mpr
            (Finset.mem_map.mpr ⟨(p.1.2, p.1.1), hpS, rfl⟩))⟩
          map_rel' := fun hadj ↦ (boxProdComm T' T).map_rel_iff.mpr hadj }
      have hS'_fvs : (T' □ T).IsFeedbackVertexSet (S' : Set (W × V)) := by
        rw [isFeedbackVertexSet_iff]
        exact (isFeedbackVertexSet_iff.mp hS).comap e fun x y hxy ↦ by
          have hpair : (x.1.2, x.1.1) = (y.1.2, y.1.1) := congrArg Subtype.val hxy
          exact Subtype.ext (Prod.ext (Prod.mk.inj hpair).2 (Prod.mk.inj hpair).1)
      have hno2' :
          ¬ ∃ u₁ u₂ : W, u₁ ≠ u₂ ∧ (∀ v : V, (u₁, v) ∉ S') ∧ (∀ v : V, (u₂, v) ∉ S') := by
        rintro ⟨u₁, u₂, hu, hu₁, hu₂⟩
        refine h2L ⟨u₁, u₂, hu, fun v hv ↦ hu₁ v ?_, fun v hv ↦ hu₂ v ?_⟩ <;>
          exact Finset.mem_map.mpr ⟨(v, _), hv, rfl⟩
      have hS'_card : S'.card = S.card := Finset.card_map _
      exact not_isFeedbackVertexSet_of_not_two_empty_right_layers_of_not_isStar
        (by omega) hT' hT hT_not (by omega) hno2' hS'_fvs
  · by_contra hltS
    exact not_isFeedbackVertexSet_of_not_two_empty_right_layers_of_not_isStar
      (by omega) hT hT' hT'_not (by omega) h2R hS

/-- For finite trees `T` and `T'` both of order `n ≥ 4` with `T ≇ S_n` and `T' ≇ S_n`,
`n ≤ (T □ T').decyclingNum`. -/
theorem le_decyclingNum_boxProd_of_eq_of_not_iso_starGraph {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} {n : ℕ}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n) (hn4 : 4 ≤ n)
    (hnot_T : IsEmpty (T ≃g starGraph (⟨0, by omega⟩ : Fin n)))
    (hnot_T' : IsEmpty (T' ≃g starGraph (⟨0, by omega⟩ : Fin n))) :
    n ≤ (T □ T').decyclingNum := by
  have hT_not : ¬ T.IsStar := fun hstar ↦
    hnot_T.false ((isStar_iff_nonempty_iso_starGraph hn ⟨0, by omega⟩).mp hstar).some
  have hT'_not : ¬ T'.IsStar := fun hstar ↦
    hnot_T'.false ((isStar_iff_nonempty_iso_starGraph hn' ⟨0, by omega⟩).mp hstar).some
  rw [← hn]
  exact card_le_decyclingNum_boxProd_of_card_eq_of_not_isStar
    hT hT' (by omega) (by omega) hT_not hT'_not

end NonStarLowerBounds

/-! ### 3. Equality Characterization for Decycling and Forest Numbers -/

section EqualityCharacterization

/-- Equality characterization for `∇(T □ T')` on finite trees of equal order:
`(T □ T').decyclingNum = Fintype.card V - 1` iff at least one of `T, T'` is a star. -/
theorem decyclingNum_boxProd_eq_card_sub_one_iff_of_card_eq {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree) (heq : Fintype.card V = Fintype.card W) :
    (T □ T').decyclingNum = Fintype.card V - 1 ↔ T.IsStar ∨ T'.IsStar := by
  constructor
  · intro hdec
    by_cases hV3 : Fintype.card V ≤ 3
    · exact Or.inl (hT.isStar_of_card_le_three hV3)
    · by_contra hneither
      push Not at hneither
      have hge := card_le_decyclingNum_boxProd_of_card_eq_of_not_isStar
        hT hT' (by omega) heq hneither.1 hneither.2
      omega
  · rintro (hT_star | hT'_star)
    · rw [decyclingNum_congr (boxProdComm T T'),
        decyclingNum_boxProd_isStar_eq hT' hT_star (by omega), heq]
    · exact decyclingNum_boxProd_isStar_eq hT hT'_star (by omega)

/-- Equality characterization for `∇(T □ T')` on finite trees with `2 ≤ |V| < |W|`:
`(T □ T').decyclingNum = Fintype.card V - 1` iff `T'` is a star. -/
theorem decyclingNum_boxProd_eq_card_sub_one_iff_of_card_lt {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hV2 : 2 ≤ Fintype.card V) (hlt : Fintype.card V < Fintype.card W) :
    (T □ T').decyclingNum = Fintype.card V - 1 ↔ T'.IsStar := by
  constructor
  · intro hdec
    by_contra hT'_not
    have hge := card_le_decyclingNum_boxProd_of_card_lt_of_not_isStar hT hT' hV2 hlt hT'_not
    omega
  · intro hT'_star
    exact decyclingNum_boxProd_isStar_eq hT hT'_star (by omega)

/-- Complete characterization of equality in `∇(T □ T') ≥ n - 1` for finite trees `T, T'` of
orders `2 ≤ n ≤ n'`:
- if `n = n'`, then `(T □ T').decyclingNum = n - 1` iff `T ≃g S_n` or `T' ≃g S_{n'}`;
- if `n < n'`, then `(T □ T').decyclingNum = n - 1` iff `T' ≃g S_{n'}`. -/
theorem decyclingNum_boxProd_eq_sub_one_characterization {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} {n n' : ℕ}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n')
    (hn2 : 2 ≤ n) (hnn' : n ≤ n') :
    (n = n' → ((T □ T').decyclingNum = n - 1 ↔
      Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin n)) ∨
        Nonempty (T' ≃g starGraph (⟨0, by omega⟩ : Fin n')))) ∧
    (n < n' → ((T □ T').decyclingNum = n - 1 ↔
      Nonempty (T' ≃g starGraph (⟨0, by omega⟩ : Fin n')))) := by
  refine ⟨fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · subst heq
    have h1 := decyclingNum_boxProd_eq_card_sub_one_iff_of_card_eq hT hT' (hn.trans hn'.symm)
    rw [hn] at h1
    rw [h1, isStar_iff_nonempty_iso_starGraph hn ⟨0, by omega⟩,
      isStar_iff_nonempty_iso_starGraph hn' ⟨0, by omega⟩]
  · have h1 := decyclingNum_boxProd_eq_card_sub_one_iff_of_card_lt hT hT' (by omega) (by omega)
    rw [hn] at h1
    rw [h1, isStar_iff_nonempty_iso_starGraph hn' ⟨0, by omega⟩]

/-- Equality characterization for `f(T □ T')` on finite trees of equal order:
`(T □ T').forestNum = Fintype.card V * Fintype.card W - Fintype.card V + 1` iff at least one of
`T, T'` is a star. -/
theorem forestNum_boxProd_eq_iff_of_card_eq {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree) (heq : Fintype.card V = Fintype.card W) :
    (T □ T').forestNum = Fintype.card V * Fintype.card W - Fintype.card V + 1 ↔
      T.IsStar ∨ T'.IsStar := by
  have hV_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr hT.connected.nonempty
  have hsum := (T □ T').decyclingNum_add_forestNum
  have hlow := card_sub_one_le_decyclingNum_boxProd hT hT' (by omega)
  have hmul : Fintype.card V ≤ Fintype.card V * Fintype.card W :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Fintype.card_prod] at hsum
  rw [← decyclingNum_boxProd_eq_card_sub_one_iff_of_card_eq hT hT' heq]
  omega

/-- Equality characterization for `f(T □ T')` on finite trees with `2 ≤ |V| < |W|`:
`(T □ T').forestNum = Fintype.card V * Fintype.card W - Fintype.card V + 1` iff `T'` is a star. -/
theorem forestNum_boxProd_eq_iff_of_card_lt {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hV2 : 2 ≤ Fintype.card V) (hlt : Fintype.card V < Fintype.card W) :
    (T □ T').forestNum = Fintype.card V * Fintype.card W - Fintype.card V + 1 ↔
      T'.IsStar := by
  have hsum := (T □ T').decyclingNum_add_forestNum
  have hlow := card_sub_one_le_decyclingNum_boxProd hT hT' (by omega)
  have hmul : Fintype.card V ≤ Fintype.card V * Fintype.card W :=
    Nat.le_mul_of_pos_right _ (by omega)
  rw [Fintype.card_prod] at hsum
  rw [← decyclingNum_boxProd_eq_card_sub_one_iff_of_card_lt hT hT' hV2 hlt]
  omega

/-- Upper bound and complete equality characterization for `f(T □ T')` on finite trees `T, T'` of
orders `2 ≤ n ≤ n'`:
- `(T □ T').forestNum ≤ n * n' - n + 1`;
- if `n = n'`, then `(T □ T').forestNum = n * n' - n + 1` iff `T ≃g S_n` or `T' ≃g S_{n'}`;
- if `n < n'`, then `(T □ T').forestNum = n * n' - n + 1` iff `T' ≃g S_{n'}`. -/
theorem forestNum_boxProd_le_and_eq_characterization {V W : Type*} [Fintype V] [Fintype W]
    {T : SimpleGraph V} {T' : SimpleGraph W} {n n' : ℕ}
    (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : Fintype.card V = n) (hn' : Fintype.card W = n')
    (hn2 : 2 ≤ n) (hnn' : n ≤ n') :
    (T □ T').forestNum ≤ n * n' - n + 1 ∧
    (n = n' → ((T □ T').forestNum = n * n' - n + 1 ↔
      Nonempty (T ≃g starGraph (⟨0, by omega⟩ : Fin n)) ∨
        Nonempty (T' ≃g starGraph (⟨0, by omega⟩ : Fin n')))) ∧
    (n < n' → ((T □ T').forestNum = n * n' - n + 1 ↔
      Nonempty (T' ≃g starGraph (⟨0, by omega⟩ : Fin n')))) := by
  have hsum := (T □ T').decyclingNum_add_forestNum
  have hlow := card_sub_one_le_decyclingNum_boxProd hT hT' (by omega)
  have hmul : n ≤ n * n' := Nat.le_mul_of_pos_right _ (by omega)
  rw [Fintype.card_prod, hn, hn'] at hsum
  refine ⟨by omega, fun heq ↦ ?_, fun hlt ↦ ?_⟩
  · subst heq
    have h1 := forestNum_boxProd_eq_iff_of_card_eq hT hT' (hn.trans hn'.symm)
    rw [hn, hn'] at h1
    rw [h1, isStar_iff_nonempty_iso_starGraph hn ⟨0, by omega⟩,
      isStar_iff_nonempty_iso_starGraph hn' ⟨0, by omega⟩]
  · have h1 := forestNum_boxProd_eq_iff_of_card_lt hT hT' (by omega) (by omega)
    rw [hn, hn'] at h1
    rw [h1, isStar_iff_nonempty_iso_starGraph hn' ⟨0, by omega⟩]

end EqualityCharacterization

/-! ### 4. Cartesian Products Where the Star Is the Smaller Factor -/

section SmallStarFactor

/-- For a finite non-star tree `T` on `V` and a finite star `S` on `U` with
`2 ≤ Fintype.card U < Fintype.card V`, `Fintype.card U ≤ (T □ S).decyclingNum ≤ Fintype.card V - 1`.
-/
theorem card_le_decyclingNum_boxProd_isStar_and_le {V U : Type*} [Fintype V] [Fintype U]
    {T : SimpleGraph V} {S : SimpleGraph U}
    (hT : T.IsTree) (hS : S.IsStar) (hT_not : ¬ T.IsStar)
    (hU2 : 2 ≤ Fintype.card U) (hlt : Fintype.card U < Fintype.card V) :
    Fintype.card U ≤ (T □ S).decyclingNum ∧
      (T □ S).decyclingNum ≤ Fintype.card V - 1 := by
  refine ⟨?_, decyclingNum_boxProd_isStar_le hT hS⟩
  rw [decyclingNum_congr (boxProdComm T S)]
  exact card_le_decyclingNum_boxProd_of_card_lt_of_not_isStar
    (isTree_of_isStar hS) hT hU2 hlt hT_not

/-- For `2 ≤ n' < n` and a finite tree `T` of order `n` not isomorphic to `S_n`,
`n' ≤ (T □ S_{n'}).decyclingNum ≤ n - 1`. -/
theorem decyclingNum_boxProd_small_star_bounds {V : Type*} [Fintype V]
    {T : SimpleGraph V} {n n' : ℕ}
    (hT : T.IsTree) (hn : Fintype.card V = n)
    (hn'2 : 2 ≤ n') (hn'n : n' < n)
    (hnot_iso : IsEmpty (T ≃g starGraph (⟨0, by omega⟩ : Fin n))) :
    n' ≤ (T □ starGraph (⟨0, by omega⟩ : Fin n')).decyclingNum ∧
      (T □ starGraph (⟨0, by omega⟩ : Fin n')).decyclingNum ≤ n - 1 := by
  have hT_not : ¬ T.IsStar := fun hstar ↦
    hnot_iso.false ((isStar_iff_nonempty_iso_starGraph hn ⟨0, by omega⟩).mp hstar).some
  have hbounds := card_le_decyclingNum_boxProd_isStar_and_le
    hT (isStar_starGraph (⟨0, by omega⟩ : Fin n')) hT_not (by simp [hn'2]) (by simp [hn, hn'n])
  simpa [hn] using hbounds

/-- For a finite non-star tree `T` on `V` with `Fintype.card V = n + 1` and a finite star `S` on
`U` with `Fintype.card U = n`, `(S □ T).decyclingNum = n` and `(S □ T).forestNum = n ^ 2`. -/
theorem decyclingNum_and_forestNum_isStar_boxProd_of_card_eq_succ {V U : Type*}
    [Fintype V] [Fintype U] {T : SimpleGraph V} {S : SimpleGraph U} {n : ℕ}
    (hT : T.IsTree) (hS : S.IsStar) (hT_not : ¬ T.IsStar)
    (hV : Fintype.card V = n + 1) (hU : Fintype.card U = n) :
    (S □ T).decyclingNum = n ∧ (S □ T).forestNum = n ^ 2 := by
  have h4 : 4 ≤ Fintype.card V := hT.four_le_card_of_not_isStar hT_not
  have hbounds := card_le_decyclingNum_boxProd_isStar_and_le hT hS hT_not (by omega) (by omega)
  have hdec : (S □ T).decyclingNum = n := by
    rw [decyclingNum_congr (boxProdComm S T)]
    omega
  refine ⟨hdec, ?_⟩
  rw [(S □ T).forestNum_eq_card_sub_decyclingNum, hdec, Fintype.card_prod, hU, hV]
  have : n * (n + 1) - n = n ^ 2 := by
    calc n * (n + 1) - n = n * n + n - n := by ring_nf
      _ = n * n := Nat.add_sub_cancel _ _
      _ = n ^ 2 := (sq n).symm
  exact this

/-- For a nontrivial finite tree `T` of order `n + 1` not isomorphic to `S_{n+1}`,
`(S_n □ T).decyclingNum = n` and `(S_n □ T).forestNum = n ^ 2`. -/
theorem decyclingNum_and_forestNum_starGraph_boxProd_succ {V : Type*} [Fintype V] [Nontrivial V]
    {T : SimpleGraph V} {n : ℕ}
    (hT : T.IsTree) (hn : Fintype.card V = n + 1)
    (hnot_iso : IsEmpty (T ≃g starGraph (⟨0, Nat.succ_pos n⟩ : Fin (n + 1)))) :
    (starGraph (⟨0, by
      have : 1 < n + 1 := hn ▸ Fintype.one_lt_card
      omega⟩ : Fin n) □ T).decyclingNum = n ∧
    (starGraph (⟨0, by
      have : 1 < n + 1 := hn ▸ Fintype.one_lt_card
      omega⟩ : Fin n) □ T).forestNum = n ^ 2 := by
  have hT_not : ¬ T.IsStar := fun hstar ↦
    hnot_iso.false ((isStar_iff_nonempty_iso_starGraph hn ⟨0, Nat.succ_pos n⟩).mp hstar).some
  have h1 : 1 < n + 1 := hn ▸ Fintype.one_lt_card
  exact decyclingNum_and_forestNum_isStar_boxProd_of_card_eq_succ
    hT (isStar_starGraph (⟨0, by omega⟩ : Fin n)) hT_not hn (Fintype.card_fin n)

end SmallStarFactor

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On the non-star `4`-vertex path `P_4`, `4 ≤ (P_4 □ P_4).decyclingNum`, witnessing
non-vacuity and sharpness of the equal-order non-star lower bound. -/
theorem four_le_decyclingNum_pathGraph_four_boxProd_four :
    4 ≤ (pathGraph 4 □ pathGraph 4).decyclingNum := by
  have hT : (pathGraph 4).IsTree := ⟨connected_pathGraph_add_one 3, isAcyclic_pathGraph 4⟩
  simpa using card_le_decyclingNum_boxProd_of_card_eq_of_not_isStar
    hT hT (by simp) rfl not_isStar_pathGraph_four not_isStar_pathGraph_four

/-- On the `3`-vertex path `P_3` and non-star `4`-vertex path `P_4`,
`3 ≤ (P_3 □ P_4).decyclingNum`, witnessing non-vacuity and sharpness of the strict-order
non-star lower bound. -/
theorem three_le_decyclingNum_pathGraph_three_boxProd_four :
    3 ≤ (pathGraph 3 □ pathGraph 4).decyclingNum := by
  have hT₃ : (pathGraph 3).IsTree := ⟨connected_pathGraph_add_one 2, isAcyclic_pathGraph 3⟩
  have hT₄ : (pathGraph 4).IsTree := ⟨connected_pathGraph_add_one 3, isAcyclic_pathGraph 4⟩
  have hnot_iso : IsEmpty (pathGraph 4 ≃g starGraph (⟨0, by omega⟩ : Fin 4)) :=
    ⟨fun e ↦ not_isStar_pathGraph_four
      ((isStar_iff_nonempty_iso_starGraph (Fintype.card_fin 4) ⟨0, by omega⟩).mpr ⟨e⟩)⟩
  exact le_decyclingNum_boxProd_of_lt_of_not_iso_starGraph (n := 3) (n' := 4)
    hT₃ hT₄ (Fintype.card_fin 3) (Fintype.card_fin 4) (by omega) (by omega) hnot_iso

/-- For the non-star `4`-vertex path `P_4` and `2`-vertex star `S_2`,
`2 ≤ (P_4 □ S_2).decyclingNum ≤ 3`, witnessing non-vacuity of the small-star bounds. -/
theorem decyclingNum_pathGraph_four_boxProd_starGraph_two_bounds :
    2 ≤ (pathGraph 4 □ starGraph (0 : Fin 2)).decyclingNum ∧
      (pathGraph 4 □ starGraph (0 : Fin 2)).decyclingNum ≤ 3 := by
  have hT : (pathGraph 4).IsTree := ⟨connected_pathGraph_add_one 3, isAcyclic_pathGraph 4⟩
  have hnot_iso : IsEmpty (pathGraph 4 ≃g starGraph (⟨0, by omega⟩ : Fin 4)) :=
    ⟨fun e ↦ not_isStar_pathGraph_four
      ((isStar_iff_nonempty_iso_starGraph (Fintype.card_fin 4) ⟨0, by omega⟩).mpr ⟨e⟩)⟩
  have h0 : (0 : Fin 2) = ⟨0, by omega⟩ := by decide
  rw [h0]
  exact decyclingNum_boxProd_small_star_bounds (n := 4) (n' := 2)
    hT (Fintype.card_fin 4) (by omega) (by omega) hnot_iso

/-- The product `S_3 □ P_4` of the `3`-vertex star and `4`-vertex path has decycling number `3`,
witnessing non-vacuity of the small-star product theorem. -/
theorem decyclingNum_starGraph_three_boxProd_pathGraph_four :
    (starGraph (0 : Fin 3) □ pathGraph 4).decyclingNum = 3 := by
  have hT : (pathGraph 4).IsTree := ⟨connected_pathGraph_add_one 3, isAcyclic_pathGraph 4⟩
  have hnot_iso : IsEmpty (pathGraph 4 ≃g starGraph (⟨0, Nat.succ_pos 3⟩ : Fin 4)) :=
    ⟨fun e ↦ not_isStar_pathGraph_four
      ((isStar_iff_nonempty_iso_starGraph (Fintype.card_fin 4) ⟨0, Nat.succ_pos 3⟩).mpr ⟨e⟩)⟩
  have h0 : (0 : Fin 3) = ⟨0, by decide⟩ := by decide
  rw [h0]
  exact (decyclingNum_and_forestNum_starGraph_boxProd_succ (n := 3)
    hT (Fintype.card_fin 4) hnot_iso).1

/-- The product `S_3 □ P_4` has forest number `9 = 3 ^ 2`. -/
theorem forestNum_starGraph_three_boxProd_pathGraph_four :
    (starGraph (0 : Fin 3) □ pathGraph 4).forestNum = 9 := by
  have hT : (pathGraph 4).IsTree := ⟨connected_pathGraph_add_one 3, isAcyclic_pathGraph 4⟩
  have h := (decyclingNum_and_forestNum_isStar_boxProd_of_card_eq_succ (n := 3)
    hT (isStar_starGraph (0 : Fin 3)) not_isStar_pathGraph_four (by simp) (by simp)).2
  norm_num at h
  exact h

end Witnesses

end Papers.arxiv_2501_06902
