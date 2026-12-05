module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Benjamin Ward, "A note on
   limsup sets of annuli", arXiv:2502.09807, https://arxiv.org/abs/2502.09807v1, DOI:
   https://doi.org/10.1112/mtk.70023. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09807.RectanglesMTP

import Mathlib.Data.Fintype.Pi

/-!
# Single-Round Vitali-Packing Cantor Step for General Product Wang–Wu MTPRR

Provides the finite-window Vitali rectangle selection, maximal `2δ`-separated coordinate ball
packing, and weighted branch-sum bounds (`roundWeightLb`, `roundMeetSubConst`, `roundMeetAllConst`,
`MultiRectRound`, `MultiRectRoundOk`, `multiRectRound_single_step`) on general product
`δ_j`-Ahlfors-regular probability spaces `(prodSet X, prodMeasure μ, δ)`, used by
`Papers.arxiv_2502_09807.WangWuMTP` to prove Theorem 3.3 (`\label{MTPRR}`, `main.tex:401-414`)
of Mumtaz Hussain and Benjamin Ward, *A note on limsup sets of annuli* (`arXiv:2502.09807`).

## Main declarations

- `Papers.arxiv_2502_09807.roundWeightLb`,
  `Papers.arxiv_2502_09807.roundMeetSubConst`,
  `Papers.arxiv_2502_09807.roundMeetAllConst`
- `Papers.arxiv_2502_09807.MultiRectRound`
- `Papers.arxiv_2502_09807.MultiRectRoundOk`
- `Papers.arxiv_2502_09807.multiRectRound_single_step`

## Source correspondence

- `main.tex` (`arXiv:2502.09807`, Subsection 3.1,
  Theorem `\label{MTPRR}`, lines 401–414).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2502_09807

/-! ### Finite-Window Vitali Rectangle Selection and Maximal-Separated Child Step -/

section WangWuSingleRound

/-- Per-round lower-bound prefactor on total child ball weight for Ahlfors factor constants
`(δ, c₁, c₂)`. -/
noncomputable def roundWeightLb {d : ℕ} (δ c₁ c₂ : Fin d → ℝ) : ℝ :=
  (∏ j : Fin d, c₁ j) ^ 2 / (2 * (800 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) ^ 2)

/-- Definitional unfolding of `Papers.arxiv_2502_09807.roundWeightLb`. -/
theorem roundWeightLb_def {d : ℕ} (δ c₁ c₂ : Fin d → ℝ) :
    roundWeightLb δ c₁ c₂ =
      (∏ j : Fin d, c₁ j) ^ 2 /
        (2 * (800 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) ^ 2) := rfl

/-- Sub-unit ball-intersection prefactor for Ahlfors factor constants `(δ, c₁, c₂)`. -/
noncomputable def roundMeetSubConst {d : ℕ} (δ c₁ c₂ : Fin d → ℝ) : ℝ :=
  (20 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) ^ 2 / (∏ j : Fin d, c₁ j) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2502_09807.roundMeetSubConst`. -/
theorem roundMeetSubConst_def {d : ℕ} (δ c₁ c₂ : Fin d → ℝ) :
    roundMeetSubConst δ c₁ c₂ =
      (20 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) ^ 2 / (∏ j : Fin d, c₁ j) ^ 2 := rfl

/-- Large-scale ball-intersection prefactor for Ahlfors factor constants `(δ, c₁, c₂)`. -/
noncomputable def roundMeetAllConst {d : ℕ} (δ c₁ c₂ : Fin d → ℝ) : ℝ :=
  (5 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) ^ 2 / (∏ j : Fin d, c₁ j) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2502_09807.roundMeetAllConst`. -/
theorem roundMeetAllConst_def {d : ℕ} (δ c₁ c₂ : Fin d → ℝ) :
    roundMeetAllConst δ c₁ c₂ =
      (5 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) ^ 2 / (∏ j : Fin d, c₁ j) ^ 2 := rfl

private lemma finset_prod_le_prod_nonneg {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma lt_finset_univ_inf {d : ℕ} (R₀ : Fin d → ℝ≥0∞) {x : ℝ≥0∞} (hx : x < ⊤)
    (h : ∀ j, x < R₀ j) : x < Finset.univ.inf R₀ := by
  have hgen : ∀ s : Finset (Fin d), x < s.inf R₀ := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using hx
    | insert j s _ ih => simp [lt_min_iff, h j, ih]
  exact hgen Finset.univ

private lemma measure_biUnion_list_le {α β : Type*} [MeasurableSpace β] (ν : Measure β)
    (S : α → Set β) (g : α → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    ∀ l : List α,
      (∀ u ∈ l, 0 ≤ g u ∧ ν (S u) ≤ ENNReal.ofReal (K * g u)) →
      ν (⋃ u ∈ l, S u) ≤ ENNReal.ofReal (K * (l.map g).sum)
  | [], _ => by simp
  | u :: rest, hl => by
    have hu := hl u (List.mem_cons_self ..)
    have hcons : (⋃ v ∈ u :: rest, S v) = S u ∪ ⋃ v ∈ rest, S v := by ext x; simp
    rw [hcons]
    refine (measure_union_le _ _).trans ?_
    refine (add_le_add hu.2 (measure_biUnion_list_le ν S g K hK rest
      fun v hv ↦ hl v (List.mem_cons_of_mem _ hv))).trans_eq ?_
    rw [← ENNReal.ofReal_add (mul_nonneg hK hu.1)
      (mul_nonneg hK (List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
        exact (hl v (List.mem_cons_of_mem _ hv)).1))]
    simp only [List.map_cons, List.sum_cons, mul_add]

private lemma measure_biUnion_list_ge_of_pairwiseDisjoint {α β : Type*} [MeasurableSpace β]
    (ν : Measure β) (S : α → Set β) (g : α → ℝ) (K : ℝ) (hK : 0 ≤ K) :
    ∀ l : List α,
      l.Pairwise (fun u v ↦ Disjoint (S u) (S v)) →
      (∀ u ∈ l, MeasurableSet (S u) ∧ 0 ≤ g u ∧ ENNReal.ofReal (K * g u) ≤ ν (S u)) →
      ENNReal.ofReal (K * (l.map g).sum) ≤ ν (⋃ u ∈ l, S u)
  | [], _, _ => by simp
  | u :: rest, hpw, hl => by
    rw [List.pairwise_cons] at hpw
    have hu := hl u (List.mem_cons_self ..)
    have hcons : (⋃ v ∈ u :: rest, S v) = S u ∪ ⋃ v ∈ rest, S v := by ext x; simp
    rw [hcons, measure_union]
    · simp only [List.map_cons, List.sum_cons, mul_add]
      rw [ENNReal.ofReal_add (mul_nonneg hK hu.2.1)
        (mul_nonneg hK (List.sum_nonneg fun x hx ↦ by
          rcases List.mem_map.mp hx with ⟨v, hv, rfl⟩
          exact (hl v (List.mem_cons_of_mem _ hv)).2.1))]
      exact add_le_add hu.2.2 (measure_biUnion_list_ge_of_pairwiseDisjoint ν S g K hK rest hpw.2
        fun v hv ↦ hl v (List.mem_cons_of_mem _ hv))
    · rw [Set.disjoint_iUnion_right]
      exact fun v ↦ Set.disjoint_iUnion_right.mpr fun hv ↦ hpw.1 v hv
    · exact MeasurableSet.biUnion rest.finite_toSet.countable fun v hv ↦
        (hl v (List.mem_cons_of_mem _ hv)).1

private lemma sum_map_filter_nonEmpty_le {α β : Type*} (f : α → List β) (w : β → ℝ)
    (g : α → ℝ) (K : ℝ) :
    ∀ l : List α,
      (∀ u ∈ l, f u ≠ [] → ((f u).map w).sum ≤ K * g u) →
      (l.map fun u ↦ ((f u).map w).sum).sum ≤
        K * ((l.filter fun u ↦ !(f u).isEmpty).map g).sum
  | [], _ => by simp
  | u :: rest, hl => by
    have ih := sum_map_filter_nonEmpty_le f w g K rest
      fun v hv ↦ hl v (List.mem_cons_of_mem _ hv)
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    cases hfu : (f u).isEmpty with
    | true => simp [List.isEmpty_iff.mp hfu, ih]
    | false =>
      simp only [Bool.not_false, ↓reduceIte, List.map_cons, List.sum_cons, mul_add]
      exact add_le_add (hl u (List.mem_cons_self ..) fun h0 ↦ by simp [h0] at hfu) ih

private lemma sublist_flatMap_of_nodup {α β : Type*} (childList : α → List β) :
    ∀ l : List α, l.Nodup → ∀ S : List β, S.Sublist (l.flatMap childList) →
      ∃ f : α → List β, (∀ u ∈ l, (f u).Sublist (childList u)) ∧ S = l.flatMap f
  | [], _, S, hS => by
    rw [List.flatMap_nil, List.sublist_nil] at hS; subst hS
    exact ⟨fun _ ↦ [], by simp, rfl⟩
  | a :: rest, hnd, S, hS => by
    classical
    rw [List.nodup_cons] at hnd; rw [List.flatMap_cons] at hS
    obtain ⟨S₁, S₂, rfl, hS₁, hS₂⟩ := List.sublist_append_iff.mp hS
    obtain ⟨f₂, hf₂_sub, hf₂_eq⟩ := sublist_flatMap_of_nodup childList rest hnd.2 S₂ hS₂
    refine ⟨fun u ↦ if u = a then S₁ else f₂ u, fun u hu ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hu with rfl | hut
      · simp [hS₁]
      · simp [show u ≠ a from fun h ↦ hnd.1 (h ▸ hut), hf₂_sub u hut]
    · rw [List.flatMap_cons, hf₂_eq]; simp only [↓reduceIte]; congr 1
      have hcongr : ∀ l' : List α, a ∉ l' →
          l'.flatMap (fun u ↦ if u = a then S₁ else f₂ u) = l'.flatMap f₂ := fun l' ↦ by
        induction l' with
        | nil => intro _; rfl
        | cons b bs ih_l =>
          intro ha_not
          simp only [List.flatMap_cons, show b ≠ a from fun h ↦ ha_not (h ▸ List.mem_cons_self ..),
            ↓reduceIte, ih_l fun h ↦ ha_not (List.mem_cons_of_mem _ h)]
      exact (hcongr rest hnd.1).symm

private lemma sum_map_sublist_le_of_nonneg {β : Type*} (w : β → ℝ) :
    ∀ {s l : List β}, s.Sublist l → (∀ b ∈ l, 0 ≤ w b) → (s.map w).sum ≤ (l.map w).sum
  | _, _, .slnil, _ => by simp
  | _, _, .cons a _, hl => by
    simp only [List.map_cons, List.sum_cons]
    linarith [hl a (List.mem_cons_self ..),
      sum_map_sublist_le_of_nonneg w ‹_› fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)]
  | _, _, .cons_cons _ _, hl => by
    simp only [List.map_cons, List.sum_cons]
    linarith [sum_map_sublist_le_of_nonneg w ‹_› fun b hb ↦ hl b (List.mem_cons_of_mem _ hb)]

private lemma greedy_rect_vitali_list {d : ℕ} {E : Fin d → Type*} [∀ j, PseudoMetricSpace (E j)]
    (R : ℕ → Fin d → ℝ) (hR_pos : ∀ k j, 0 < R k j) :
    ∀ L : List (ℕ × (∀ j, E j)), L.Pairwise (fun u v ↦ ∀ j, R v.1 j ≤ R u.1 j) →
      ∃ G : List (ℕ × (∀ j, E j)),
        G.Sublist L ∧
        G.Pairwise (fun u v ↦
          Disjoint (closedProdRect u.2 (R u.1)) (closedProdRect v.2 (R v.1))) ∧
        (⋃ u ∈ L, prodRect u.2 (R u.1)) ⊆
          ⋃ u ∈ G, closedProdRect u.2 (fun j ↦ 5 * R u.1 j)
  | [], _ => ⟨[], List.Sublist.slnil, List.Pairwise.nil, by simp⟩
  | u :: rest, hpw => by
    classical
    rw [List.pairwise_cons] at hpw
    let rest' := rest.filter (fun v ↦
      decide (Disjoint (closedProdRect u.2 (R u.1)) (closedProdRect v.2 (R v.1))))
    have hrest'_sub : rest'.Sublist rest := List.filter_sublist
    obtain ⟨G', hG'_sub, hG'_pw, hG'_cov⟩ := greedy_rect_vitali_list R hR_pos rest'
      (hpw.2.sublist hrest'_sub)
    refine ⟨u :: G', List.Sublist.cons_cons u (hG'_sub.trans hrest'_sub),
      List.pairwise_cons.mpr ⟨fun v hv ↦ ?_, hG'_pw⟩, ?_⟩
    · exact of_decide_eq_true (List.mem_filter.mp (hG'_sub.subset hv)).2
    · intro x hx
      rcases mem_iUnion₂.mp hx with ⟨v, hvL, hxv⟩
      rcases List.mem_cons.mp hvL with rfl | hv_rest
      · refine mem_iUnion₂.mpr ⟨v, List.mem_cons_self .., mem_closedProdRect_iff.mpr fun j ↦ ?_⟩
        linarith [mem_prodRect_iff.mp hxv j, hR_pos v.1 j]
      · by_cases hdisj : Disjoint (closedProdRect u.2 (R u.1)) (closedProdRect v.2 (R v.1))
        · have hv' : v ∈ rest' := List.mem_filter.mpr ⟨hv_rest, decide_eq_true hdisj⟩
          rcases mem_iUnion₂.mp (hG'_cov (mem_iUnion₂.mpr ⟨v, hv', hxv⟩)) with ⟨w, hwG', hxw⟩
          exact mem_iUnion₂.mpr ⟨w, List.mem_cons_of_mem u hwG', hxw⟩
        · rw [Set.not_disjoint_iff] at hdisj
          obtain ⟨z, hzu, hzv⟩ := hdisj
          refine mem_iUnion₂.mpr ⟨u, List.mem_cons_self .., mem_closedProdRect_iff.mpr fun j ↦ ?_⟩
          have htri1 := dist_triangle (x j) (v.2 j) (z j)
          rw [dist_comm (v.2 j) (z j)] at htri1
          linarith [mem_prodRect_iff.mp hxv j, mem_closedProdRect_iff.mp hzv j,
            mem_closedProdRect_iff.mp hzu j, hpw.1 v hv_rest j, hR_pos u.1 j,
            dist_triangle (x j) (z j) (u.2 j)]
termination_by l _ => l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Radius bound for `3`-disjoint sublists of closed balls meeting a ball of radius `ρ`. -/
lemma sublist_rad_le_of_pairwise_three_disjoint {α : Type*} [PseudoMetricSpace α]
    {l S : List (α × ℝ × ℝ)} (hS : S.Sublist l)
    (hpw : l.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))))
    (hS_len : 2 ≤ S.length) {y : α} {ρ : ℝ}
    (hmeet : ∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty)
    (hpos : ∀ b ∈ l, 0 < b.2.1) : ∀ b ∈ S, b.2.1 ≤ ρ := by
  have hSpw := hpw.sublist hS
  intro b₁ hb₁; by_contra hlt; push Not at hlt
  have hex : ∃ b₂ ∈ S, Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1))
      (Metric.closedBall b₂.1 (3 * b₂.2.1)) := by
    match S, hS_len, hSpw, hb₁ with
    | a :: c :: _, _, hSpw, hb₁ =>
      rw [List.pairwise_cons] at hSpw
      rcases List.mem_cons.mp hb₁ with rfl | hb₁t
      · exact ⟨c, List.mem_cons_of_mem _ (List.mem_cons_self ..), hSpw.1 c (List.mem_cons_self ..)⟩
      · exact ⟨a, List.mem_cons_self .., (hSpw.1 b₁ hb₁t).symm⟩
  obtain ⟨b₂, hb₂, hdisj⟩ := hex
  obtain ⟨v₁, hv₁B, hv₁y⟩ := hmeet b₁ hb₁; obtain ⟨v₂, hv₂B, hv₂y⟩ := hmeet b₂ hb₂
  rw [Metric.mem_closedBall] at hv₁B hv₂B; rw [Metric.mem_ball] at hv₁y hv₂y
  have hb₂_pos : 0 < b₂.2.1 := hpos b₂ (hS.subset hb₂)
  refine Set.disjoint_left.mp hdisj ?_ (Metric.closedBall_subset_closedBall (by linarith) hv₂B)
  rw [Metric.mem_closedBall]
  have htri := (dist_triangle v₂ y v₁).trans (add_le_add hv₂y.le (dist_comm v₁ y ▸ hv₁y.le))
  linarith [dist_triangle v₂ v₁ b₁.1]

/-- Finite-window multi-level Vitali-packing Cantor round on a product space `∀ j, E j`. -/
structure MultiRectRound {d : ℕ} (E : Fin d → Type*) where
  /-- Selected `(level, center)` pairs of pairwise disjoint ambient hyperrectangles. -/
  rects : List (ℕ × (∀ j, E j))
  /-- Maximum `limsup` index among `rects`. -/
  k_max : ℕ
  /-- Minimum mesh scale `δ_min` across `rects`. -/
  δ_min : ℝ
  /-- Weighted child closed balls `(center, radius, weight)` inside the shrunk rectangles. -/
  children : List ((∀ j, E j) × ℝ × ℝ)

/-- Invariants satisfied by a single round `rd : MultiRectRound E` on `(prodSet X, δ, c₁, c₂)`. -/
structure MultiRectRoundOk {d : ℕ} {E : Fin d → Type*} [∀ j, PseudoMetricSpace (E j)]
    (hd : 1 ≤ d) (X : ∀ j, Set (E j)) (δ c₁ c₂ a t : Fin d → ℝ) (r_reg : ℝ)
    (J : ℕ → Set (∀ j, E j)) (r : ℕ → ℝ) (c : ∀ j, E j) (r_L : ℝ)
    (m₀ : ℕ) (rd : MultiRectRound E) : Prop where
  /-- Nonempty rectangle list. -/
  rects_ne : rd.rects ≠ []
  /-- Upper bound on level indices. -/
  k_max_ge : ∀ u ∈ rd.rects, u.1 ≤ rd.k_max
  /-- Positivity of `δ_min`. -/
  δ_min_pos : 0 < rd.δ_min
  /-- Lower bound on `δ_min`. -/
  δ_min_le : ∀ u ∈ rd.rects,
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    rd.δ_min ≤ (r u.1) ^ (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ a i + t i))
  /-- Level, scale, containment, and membership properties of each selected rectangle. -/
  rects_mem : ∀ u ∈ rd.rects, m₀ ≤ u.1 ∧ 0 < r u.1 ∧ r u.1 < 1 ∧
    (∀ j, (r u.1) ^ a j ≤ min (r_L / 8) r_reg) ∧ u.2 ∈ J u.1 ∧ u.2 ∈ prodSet X ∧
    closedProdRect u.2 (fun j ↦ (r u.1) ^ a j) ⊆ Metric.closedBall c (3 * r_L / 4)
  /-- Pairwise disjointness of the closed ambient rectangles. -/
  rects_disj : rd.rects.Pairwise (fun u v ↦
    Disjoint (closedProdRect u.2 (fun j ↦ (r u.1) ^ a j))
      (closedProdRect v.2 (fun j ↦ (r v.1) ^ a j)))
  /-- Total child weight lower bound. -/
  sum_lb : roundWeightLb δ c₁ c₂ * r_L ^ (∑ j : Fin d, δ j) ≤ (rd.children.map (·.2.2)).sum
  /-- Support membership, radius, weight, and shrunk-rectangle containment for each child ball. -/
  ch_mem : ∀ b ∈ rd.children, b.1 ∈ prodSet X ∧ 0 < b.2.1 ∧ rd.δ_min / 4 ≤ b.2.1 ∧
    b.2.1 ≤ r_L / 4 ∧ 0 < b.2.2 ∧ b.2.2 ≤ b.2.1 ^ weightedWangWuDim δ a t ∧
    ∃ u ∈ rd.rects,
      Metric.closedBall b.1 (3 * b.2.1) ⊆ prodRect u.2 (fun j ↦ (r u.1) ^ (a j + t j)) ∧
      (∀ j, dist (b.1 j) (u.2 j) ≤ (r u.1) ^ (a j + t j) / 5)
  /-- Pairwise `3`-disjointness of all child balls across the round. -/
  ch_pw : rd.children.Pairwise (fun b₁ b₂ ↦
    Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1)))
  /-- Sub-unit ball meeting weight bound with exponent `weightedWangWuDim δ a t`. -/
  ch_bd_s : ∀ (y : ∀ j, E j) (ρ : ℝ) (S : List ((∀ j, E j) × ℝ × ℝ)),
    0 < ρ → ρ < min 1 r_reg → S.Sublist rd.children →
    (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
    (∀ b ∈ S, b.2.1 ≤ ρ) →
    (S.map (·.2.2)).sum ≤ roundMeetSubConst δ c₁ c₂ * ρ ^ weightedWangWuDim δ a t
  /-- Large-scale ball meeting weight bound with ambient Ahlfors exponent `∑ j, δ j`. -/
  ch_bd_d : ∀ (y : ∀ j, E j) (ρ : ℝ) (S : List ((∀ j, E j) × ℝ × ℝ)),
    0 < ρ → ρ ≤ r_reg → (∀ u ∈ rd.rects, ∀ j, (r u.1) ^ a j ≤ ρ) → S.Sublist rd.children →
    (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
    (∀ b ∈ S, b.2.1 ≤ ρ) →
    (S.map (·.2.2)).sum ≤ roundMeetAllConst δ c₁ c₂ * ρ ^ (∑ j : Fin d, δ j)

private lemma measure_inter_eq_of_compl_eq_zero {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {X₀ : Set α} (hcompl : μ X₀ᶜ = 0) (S : Set α) :
    μ (X₀ ∩ S) = μ S := by
  refine le_antisymm (measure_mono inter_subset_right) ?_
  have hsub : S ⊆ (X₀ ∩ S) ∪ X₀ᶜ := fun x hx ↦ by
    by_cases hxX : x ∈ X₀ <;> [exact Or.inl ⟨hxX, hx⟩; exact Or.inr hxX]
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by rw [hcompl, add_zero]))

private lemma closedProdRect_measure_bounds {d : ℕ} {E : Fin d → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} [∀ j, SigmaFinite (μ j)]
    {δ c₁ c₂ : Fin d → ℝ} {R₀ : Fin d → ℝ≥0∞}
    (hreg : ∀ j, MeasureTheory.IsAhlforsRegularUpTo (μ j) (δ j) (c₁ j) (c₂ j) (R₀ j) (X j))
    (hcompl : ∀ j, (μ j) (X j)ᶜ = 0)
    (z : ∀ j, E j) (hz : z ∈ prodSet X) (R : Fin d → ℝ)
    (hR_pos : ∀ j, 0 < R j) (hR_lt : ∀ j, ENNReal.ofReal (R j) < R₀ j) :
    ENNReal.ofReal ((∏ j : Fin d, c₁ j) * ∏ j : Fin d, (R j) ^ δ j) ≤
        (prodMeasure μ) (closedProdRect z R) ∧
      (prodMeasure μ) (closedProdRect z R) ≤
        ENNReal.ofReal ((∏ j : Fin d, c₂ j) * ∏ j : Fin d, (R j) ^ δ j) := by
  rw [closedProdRect_def, prodMeasure_pi]
  have hlow_eq : ENNReal.ofReal ((∏ j : Fin d, c₁ j) * ∏ j : Fin d, (R j) ^ δ j) =
      ∏ j : Fin d, ENNReal.ofReal (c₁ j * (R j) ^ δ j) := by
    rw [← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      mul_nonneg (hreg j).c₁_pos.le (Real.rpow_nonneg (hR_pos j).le _)]
  have hup_eq : ENNReal.ofReal ((∏ j : Fin d, c₂ j) * ∏ j : Fin d, (R j) ^ δ j) =
      ∏ j : Fin d, ENNReal.ofReal (c₂ j * (R j) ^ δ j) := by
    rw [← Finset.prod_mul_distrib, ENNReal.ofReal_prod_of_nonneg fun j _ ↦
      mul_nonneg (hreg j).c₂_pos.le (Real.rpow_nonneg (hR_pos j).le _)]
  rw [hlow_eq, hup_eq]
  refine ⟨?_, ?_⟩
  · gcongr with j
    rw [← measure_inter_eq_of_compl_eq_zero (hcompl j)]
    exact (hreg j).le_measure_inter_closedBall (mem_prodSet_iff.mp hz j) (hR_pos j) (hR_lt j)
  · gcongr with j
    rw [← measure_inter_eq_of_compl_eq_zero (hcompl j)]
    exact (hreg j).measure_inter_closedBall_le (mem_prodSet_iff.mp hz j) (hR_pos j) (hR_lt j)

private lemma finset_card_le_of_separated_subset_closedBall {α : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ₀ : Measure α} {X₀ : Set α} {δ₀ c₁₀ c₂₀ : ℝ} {R₀₀ : ℝ≥0∞}
    (hreg : MeasureTheory.IsAhlforsRegularUpTo μ₀ δ₀ c₁₀ c₂₀ R₀₀ X₀)
    (hcompl : μ₀ X₀ᶜ = 0) {F : Finset α} (hFX : (F : Set α) ⊆ X₀)
    {δu : ℝ} (hδ_pos : 0 < δu) (hδ_lt : ENNReal.ofReal δu < R₀₀)
    (hdisj : (F : Set α).PairwiseDisjoint (fun q ↦ Metric.closedBall q δu))
    {x₀ : α} (hx₀ : x₀ ∈ X₀) {R_big : ℝ} (hR_big_pos : 0 < R_big)
    (hR_big_lt : ENNReal.ofReal R_big < R₀₀)
    (hsub : ∀ q ∈ F, Metric.closedBall q δu ⊆ Metric.closedBall x₀ R_big) :
    (F.card : ℝ) ≤ (c₂₀ / c₁₀) * (R_big / δu) ^ δ₀ := by
  have hc₁_pos : 0 < c₁₀ * δu ^ δ₀ := mul_pos hreg.c₁_pos (Real.rpow_pos_of_pos hδ_pos δ₀)
  have hsum_enn : ENNReal.ofReal ((F.card : ℝ) * (c₁₀ * δu ^ δ₀)) ≤
      ENNReal.ofReal (c₂₀ * R_big ^ δ₀) := by
    calc ENNReal.ofReal ((F.card : ℝ) * (c₁₀ * δu ^ δ₀))
        = ∑ _ ∈ F, ENNReal.ofReal (c₁₀ * δu ^ δ₀) := by
            rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
              ENNReal.ofReal_natCast]
      _ ≤ ∑ q ∈ F, μ₀ (Metric.closedBall q δu) := by
            refine Finset.sum_le_sum fun q hq ↦ ?_
            rw [← measure_inter_eq_of_compl_eq_zero hcompl]
            exact hreg.le_measure_inter_closedBall (hFX hq) hδ_pos hδ_lt
      _ = μ₀ (⋃ q ∈ F, Metric.closedBall q δu) :=
            (measure_biUnion_finset hdisj fun _ _ ↦ measurableSet_closedBall).symm
      _ ≤ μ₀ (Metric.closedBall x₀ R_big) := measure_mono (iUnion₂_subset hsub)
      _ = μ₀ (X₀ ∩ Metric.closedBall x₀ R_big) :=
            (measure_inter_eq_of_compl_eq_zero hcompl _).symm
      _ ≤ ENNReal.ofReal (c₂₀ * R_big ^ δ₀) :=
            hreg.measure_inter_closedBall_le hx₀ hR_big_pos hR_big_lt
  have hreal := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hreg.c₂_pos.le (Real.rpow_nonneg hR_big_pos.le δ₀))).mp hsum_enn
  calc (F.card : ℝ) ≤ (c₂₀ * R_big ^ δ₀) / (c₁₀ * δu ^ δ₀) :=
        (le_div_iff₀ hc₁_pos).mpr hreal
    _ = (c₂₀ / c₁₀) * (R_big / δu) ^ δ₀ := by
        rw [Real.div_rpow hR_big_pos.le hδ_pos.le]
        field_simp [hreg.c₁_pos.ne', (Real.rpow_pos_of_pos hδ_pos δ₀).ne']

private lemma exists_coord_packing_finset {α : Type*}
    [PseudoMetricSpace α] [MeasurableSpace α] [BorelSpace α]
    {μ₀ : Measure α} {X₀ : Set α} {δ₀ c₁₀ c₂₀ : ℝ} {R₀₀ : ℝ≥0∞}
    (hreg : MeasureTheory.IsAhlforsRegularUpTo μ₀ δ₀ c₁₀ c₂₀ R₀₀ X₀)
    (hcompl : μ₀ X₀ᶜ = 0) {z₀ : α} (hz₀ : z₀ ∈ X₀)
    {R'₀ δu : ℝ} (hδ_pos : 0 < δu) (hδ_le : δu ≤ R'₀)
    (h10R : ENNReal.ofReal (10 * R'₀) < R₀₀) :
    ∃ P : Finset α,
      (∀ q ∈ P, q ∈ X₀ ∧ dist q z₀ ≤ R'₀ / 5) ∧
      (∀ q₁ ∈ P, ∀ q₂ ∈ P, q₁ ≠ q₂ → 2 * δu < dist q₁ q₂) ∧
      (c₁₀ / ((10 : ℝ) ^ δ₀ * c₂₀)) * (R'₀ / δu) ^ δ₀ ≤ (P.card : ℝ) ∧
      (P.card : ℝ) ≤ ((2 : ℝ) ^ δ₀ * c₂₀ / c₁₀) * (R'₀ / δu) ^ δ₀ ∧
      (∀ (y₀ : α) (ρ : ℝ), δu / 4 ≤ ρ →
        ∀ S : Finset α, S ⊆ P →
          (∀ q ∈ S, (Metric.closedBall q (δu / 4) ∩ Metric.ball y₀ ρ).Nonempty) →
          (S.card : ℝ) ≤ ((8 : ℝ) ^ δ₀ * c₂₀ / c₁₀) * (min R'₀ ρ / δu) ^ δ₀) := by
  classical
  have hR'_pos : 0 < R'₀ := hδ_pos.trans_le hδ_le
  let A₀ : Set α := X₀ ∩ Metric.closedBall z₀ (R'₀ / 5)
  let r_nn : ℝ≥0 := ⟨δu, hδ_pos.le⟩
  have hr_nn_pos : 0 < r_nn := NNReal.coe_pos.mp hδ_pos
  have hpack_ne : Metric.packingNumber (2 * r_nn) A₀ ≠ ⊤ := by
    by_cases hle5 : δu ≤ R'₀ / 5
    · have h2R5 : ENNReal.ofReal (2 * (R'₀ / 5)) < R₀₀ :=
        (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h10R
      have hb := hreg.packingNumber_inter_closedBall_le hz₀ (by positivity) h2R5 hr_nn_pos hle5
      exact ENat.toENNReal_ne_top.mp (hb.trans_lt ENNReal.ofReal_lt_top).ne
    · push Not at hle5
      have hed : Metric.ediam A₀ ≤ (2 * r_nn : ℝ≥0) := Metric.ediam_le fun x hx y hy ↦ by
        have htri := dist_triangle x z₀ y; rw [dist_comm z₀ y] at htri
        rw [edist_dist]
        refine (ENNReal.ofReal_le_ofReal ?_).trans_eq ENNReal.ofReal_coe_nnreal
        change dist x y ≤ 2 * δu
        linarith [Metric.mem_closedBall.mp hx.2, Metric.mem_closedBall.mp hy.2]
      have hle1 : Metric.packingNumber (2 * r_nn) A₀ ≤ 1 := by
        rw [Metric.packingNumber]
        refine iSup₂_le fun C hCA ↦ iSup_le fun hCsep ↦ ?_
        have hsub_sing : C.Subsingleton := fun x hx y hy ↦ by
          by_contra hne
          exact not_lt_of_ge ((edist_le_ediam_of_mem (hCA hx) (hCA hy)).trans hed) (hCsep hx hy hne)
        rcases C.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
        · simp
        · rw [show C = {x} from Set.ext fun y ↦ ⟨fun hy ↦ hsub_sing hy hx, fun hy ↦ hy ▸ hx⟩]
          simp
      exact (hle1.trans_lt (by norm_num : (1 : ℕ∞) < ⊤)).ne
  let U_set : Set α := Metric.maximalSeparatedSet (2 * r_nn) A₀
  have hU_fin : U_set.Finite := by
    rw [← Set.encard_lt_top_iff, Metric.encard_maximalSeparatedSet hpack_ne]
    exact hpack_ne.lt_top
  let P : Finset α := hU_fin.toFinset
  have hP_mem : ∀ q ∈ P, q ∈ X₀ ∧ dist q z₀ ≤ R'₀ / 5 := fun q hq ↦ by
    have hqA : q ∈ A₀ := Metric.maximalSeparatedSet_subset (hU_fin.mem_toFinset.mp hq)
    exact ⟨hqA.1, Metric.mem_closedBall.mp hqA.2⟩
  have hP_sep : ∀ q₁ ∈ P, ∀ q₂ ∈ P, q₁ ≠ q₂ → 2 * δu < dist q₁ q₂ := fun q₁ hq₁ q₂ hq₂ hne ↦ by
    have hgt : ((2 * r_nn : ℝ≥0) : ℝ≥0∞) < edist q₁ q₂ :=
      Metric.isSeparated_maximalSeparatedSet (hU_fin.mem_toFinset.mp hq₁)
        (hU_fin.mem_toFinset.mp hq₂) hne
    rw [edist_dist, ENNReal.coe_lt_ofReal, NNReal.coe_mul, NNReal.coe_ofNat] at hgt
    exact hgt
  have hP_disj : (P : Set α).PairwiseDisjoint (fun q ↦ Metric.closedBall q δu) :=
    fun q₁ hq₁ q₂ hq₂ hne ↦ Set.disjoint_left.mpr fun w hw₁ hw₂ ↦ by
      have htri := dist_triangle q₁ w q₂; rw [dist_comm q₁ w] at htri
      linarith [hP_sep q₁ hq₁ q₂ hq₂ hne, Metric.mem_closedBall.mp hw₁,
        Metric.mem_closedBall.mp hw₂]
  have hδ_lt_R₀ : ENNReal.ofReal δu < R₀₀ :=
    (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h10R
  have hP_card_le : (P.card : ℝ) ≤ ((2 : ℝ) ^ δ₀ * c₂₀ / c₁₀) * (R'₀ / δu) ^ δ₀ := by
    have hle := finset_card_le_of_separated_subset_closedBall hreg hcompl
      (fun q hq ↦ (hP_mem q hq).1) hδ_pos hδ_lt_R₀ hP_disj hz₀ (by positivity : 0 < 2 * R'₀)
      ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h10R) fun q hq w hw ↦ by
        rw [Metric.mem_closedBall] at hw ⊢
        linarith [dist_triangle w q z₀, (hP_mem q hq).2]
    refine hle.trans_eq ?_
    rw [show 2 * R'₀ / δu = 2 * (R'₀ / δu) by ring,
      Real.mul_rpow zero_le_two (div_nonneg hR'_pos.le hδ_pos.le)]
    ring
  have hP_card_ge : (c₁₀ / ((10 : ℝ) ^ δ₀ * c₂₀)) * (R'₀ / δu) ^ δ₀ ≤ (P.card : ℝ) := by
    have hcov : A₀ ⊆ ⋃ q ∈ P, Metric.closedBall q (2 * δu) := by
      intro x hxA
      have hc := Metric.isCover_iff_subset_iUnion_closedBall.mp
        (Metric.isCover_maximalSeparatedSet hpack_ne) hxA
      rcases mem_iUnion₂.mp hc with ⟨q, hqU, hxq⟩
      refine mem_iUnion₂.mpr ⟨q, hU_fin.mem_toFinset.mpr hqU, ?_⟩
      rw [Metric.mem_closedBall] at hxq ⊢
      exact hxq.trans_eq (by rw [NNReal.coe_mul, NNReal.coe_ofNat]; rfl)
    have hR5_lt : ENNReal.ofReal (R'₀ / 5) < R₀₀ :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h10R
    have h2δ_lt : ENNReal.ofReal (2 * δu) < R₀₀ :=
      (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h10R
    have hsum_enn : ENNReal.ofReal (c₁₀ * (R'₀ / 5) ^ δ₀) ≤
        ENNReal.ofReal ((P.card : ℝ) * (c₂₀ * (2 * δu) ^ δ₀)) := by
      calc ENNReal.ofReal (c₁₀ * (R'₀ / 5) ^ δ₀)
          ≤ μ₀ A₀ := hreg.le_measure_inter_closedBall hz₀ (by positivity) hR5_lt
        _ ≤ μ₀ (⋃ q ∈ P, Metric.closedBall q (2 * δu)) := measure_mono hcov
        _ ≤ ∑ q ∈ P, μ₀ (Metric.closedBall q (2 * δu)) := measure_biUnion_finset_le P _
        _ ≤ ∑ _ ∈ P, ENNReal.ofReal (c₂₀ * (2 * δu) ^ δ₀) := by
              refine Finset.sum_le_sum fun q hq ↦ ?_
              rw [← measure_inter_eq_of_compl_eq_zero hcompl]
              exact hreg.measure_inter_closedBall_le (hP_mem q hq).1 (by positivity) h2δ_lt
        _ = ENNReal.ofReal ((P.card : ℝ) * (c₂₀ * (2 * δu) ^ δ₀)) := by
              rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
                ENNReal.ofReal_natCast]
    have h2δ_pos : 0 < c₂₀ * (2 * δu) ^ δ₀ :=
      mul_pos hreg.c₂_pos (Real.rpow_pos_of_pos (by positivity) δ₀)
    have hreal := (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (Nat.cast_nonneg _) h2δ_pos.le)).mp hsum_enn
    calc (c₁₀ / ((10 : ℝ) ^ δ₀ * c₂₀)) * (R'₀ / δu) ^ δ₀
        = (c₁₀ * (R'₀ / 5) ^ δ₀) / (c₂₀ * (2 * δu) ^ δ₀) := by
            rw [show R'₀ / 5 = R'₀ * (5 : ℝ)⁻¹ by ring,
              Real.mul_rpow hR'_pos.le (by norm_num), Real.inv_rpow (by norm_num),
              Real.mul_rpow zero_le_two hδ_pos.le, Real.div_rpow hR'_pos.le hδ_pos.le,
              show (10 : ℝ) ^ δ₀ = (5 : ℝ) ^ δ₀ * (2 : ℝ) ^ δ₀ by
                rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
            field_simp [hreg.c₂_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) δ₀).ne',
              (Real.rpow_pos_of_pos zero_lt_two δ₀).ne', (Real.rpow_pos_of_pos hδ_pos δ₀).ne']
      _ ≤ (P.card : ℝ) := (div_le_iff₀ h2δ_pos).mpr hreal
  refine ⟨P, hP_mem, hP_sep, hP_card_ge, hP_card_le, fun y₀ ρ hδ4 S hSP hmeet ↦ ?_⟩
  have hρ_pos : 0 < ρ := (by positivity : 0 < δu / 4).trans_le hδ4
  rcases le_or_gt R'₀ ρ with hle_ρ | hlt_ρ
  · rw [min_eq_left hle_ρ]
    have hcoef_le : (2 : ℝ) ^ δ₀ * c₂₀ / c₁₀ ≤ (8 : ℝ) ^ δ₀ * c₂₀ / c₁₀ :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by norm_num) (by norm_num) hreg.nonneg_dim)
          hreg.c₂_pos.le) hreg.c₁_pos.le
    exact (Nat.cast_le.mpr (Finset.card_le_card hSP)).trans
      (hP_card_le.trans (mul_le_mul_of_nonneg_right hcoef_le
        (Real.rpow_nonneg (div_nonneg hR'_pos.le hδ_pos.le) δ₀)))
  · rw [min_eq_right hlt_ρ.le]
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg (div_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) δ₀) hreg.c₂_pos.le)
        hreg.c₁_pos.le) (Real.rpow_nonneg (div_nonneg hρ_pos.le hδ_pos.le) δ₀)
    · let q₀ : α := hSne.choose
      have hq₀S : q₀ ∈ S := hSne.choose_spec
      obtain ⟨w₀, hw₀B, hw₀Y⟩ := hmeet q₀ hq₀S
      have hq₀y : dist q₀ y₀ < 2 * ρ := by
        have htri := dist_triangle q₀ w₀ y₀; rw [dist_comm q₀ w₀] at htri
        linarith [Metric.mem_closedBall.mp hw₀B, Metric.mem_ball.mp hw₀Y]
      have hle := finset_card_le_of_separated_subset_closedBall hreg hcompl
        (fun q hq ↦ (hP_mem q (hSP hq)).1) hδ_pos hδ_lt_R₀
        (hP_disj.subset (Finset.coe_subset.mpr hSP)) (hP_mem q₀ (hSP hq₀S)).1
        (by positivity : 0 < 8 * ρ) ((ENNReal.ofReal_le_ofReal (by linarith)).trans_lt h10R)
        fun q hq z hz ↦ by
          obtain ⟨wq, hwqB, hwqY⟩ := hmeet q hq
          have htri_q := dist_triangle q wq y₀; rw [dist_comm q wq] at htri_q
          have hqy : dist q y₀ < 2 * ρ :=
            by linarith [Metric.mem_closedBall.mp hwqB, Metric.mem_ball.mp hwqY]
          rw [Metric.mem_closedBall]
          have htri2 := dist_triangle q y₀ q₀; rw [dist_comm y₀ q₀] at htri2
          linarith [Metric.mem_closedBall.mp hz, dist_triangle z q q₀]
      refine hle.trans_eq ?_
      rw [show 8 * ρ / δu = 8 * (ρ / δu) by ring,
        Real.mul_rpow (by norm_num) (div_nonneg hρ_pos.le hδ_pos.le)]
      ring

private lemma list_length_le_finset_card_of_subset {α : Type*} :
    ∀ (l : List α) (S : Finset α), l.Nodup → (∀ x ∈ l, x ∈ S) → l.length ≤ S.card
  | [], _, _, _ => Nat.zero_le _
  | a :: as, S, hnd, hsub => by
    classical
    rw [List.nodup_cons] at hnd
    have haS : a ∈ S := hsub a (List.mem_cons_self ..)
    have ih := list_length_le_finset_card_of_subset as (S.erase a) hnd.2 fun x hx ↦
      Finset.mem_erase.mpr ⟨fun h ↦ hnd.1 (h ▸ hx), hsub x (List.mem_cons_of_mem _ hx)⟩
    have hcard := Finset.card_erase_add_one haS
    simp only [List.length_cons]; omega

private lemma nodup_of_pairwise_disjoint_closedBall {α : Type*} [PseudoMetricSpace α] :
    ∀ l : List (α × ℝ × ℝ),
      l.Pairwise (fun b₁ b₂ ↦
        Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) →
      (∀ b ∈ l, 0 ≤ b.2.1) →
      l.Nodup
  | [], _, _ => List.nodup_nil
  | b :: bs, hpw, hnonneg => by
    rw [List.pairwise_cons] at hpw
    rw [List.nodup_cons]
    refine ⟨fun hb_mem ↦ ?_,
      nodup_of_pairwise_disjoint_closedBall bs hpw.2
        fun x hx ↦ hnonneg x (List.mem_cons_of_mem _ hx)⟩
    have hb_pos : 0 ≤ 3 * b.2.1 := mul_nonneg (by norm_num) (hnonneg b (List.mem_cons_self ..))
    exact Set.disjoint_left.mp (hpw.1 b hb_mem) (Metric.mem_closedBall_self hb_pos)
      (Metric.mem_closedBall_self hb_pos)

private lemma exists_rect_children_list {d : ℕ} {E : Fin d → Type*}
    [∀ j, PseudoMetricSpace (E j)] [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)}
    {δ c₁ c₂ : Fin d → ℝ} {R₀ : Fin d → ℝ≥0∞}
    (hreg : ∀ j, MeasureTheory.IsAhlforsRegularUpTo (μ j) (δ j) (c₁ j) (c₂ j) (R₀ j) (X j))
    (hcompl : ∀ j, (μ j) (X j)ᶜ = 0)
    {z : ∀ j, E j} (hz : z ∈ prodSet X) {R'u : Fin d → ℝ} {δu wu : ℝ}
    (hδ_pos : 0 < δu) (hδ_le_R' : ∀ j, δu ≤ R'u j)
    (h10R' : ∀ j, ENNReal.ofReal (10 * R'u j) < R₀ j) (hwu : 0 ≤ wu) :
    ∃ cl : List ((∀ j, E j) × ℝ × ℝ),
      ((∏ j : Fin d, c₁ j) / ((10 : ℝ) ^ (∑ j : Fin d, δ j) * ∏ j : Fin d, c₂ j)) *
          ((∏ j : Fin d, (R'u j) ^ δ j) / δu ^ (∑ j : Fin d, δ j)) * wu ≤
          (cl.map (·.2.2)).sum ∧
      (cl.map (·.2.2)).sum ≤
          ((2 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) / ∏ j : Fin d, c₁ j) *
            ((∏ j : Fin d, (R'u j) ^ δ j) / δu ^ (∑ j : Fin d, δ j)) * wu ∧
      (∀ b ∈ cl, b.1 ∈ prodSet X ∧ b.2.2 = wu ∧ b.2.1 = δu / 4 ∧
        Metric.closedBall b.1 (3 * b.2.1) ⊆ prodRect z R'u ∧
        (∀ j, dist (b.1 j) (z j) ≤ R'u j / 5)) ∧
      cl.Pairwise (fun b₁ b₂ ↦
        Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) ∧
      (∀ (y : ∀ j, E j) (ρ : ℝ) (S : List ((∀ j, E j) × ℝ × ℝ)),
        δu / 4 ≤ ρ → S.Sublist cl →
        (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
        (S.map (·.2.2)).sum ≤
          ((8 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) / ∏ j : Fin d, c₁ j) *
            (∏ j : Fin d, (min (R'u j) ρ / δu) ^ δ j) * wu) := by
  classical
  choose P hP_mem hP_sep hP_ge hP_le hP_meet using fun j ↦
    exists_coord_packing_finset (hreg j) (hcompl j) (mem_prodSet_iff.mp hz j) hδ_pos
      (hδ_le_R' j) (h10R' j)
  let QFin : Finset (∀ j, E j) := Fintype.piFinset P
  let cl : List ((∀ j, E j) × ℝ × ℝ) := QFin.toList.map fun q ↦ (q, δu / 4, wu)
  have hsum_cl : (cl.map (·.2.2)).sum = (QFin.card : ℝ) * wu := by
    simp only [cl, List.map_map, Function.comp_def, List.map_const', Finset.length_toList,
      List.sum_replicate, nsmul_eq_mul]
  have hQ_card : (QFin.card : ℝ) = ∏ j : Fin d, ((P j).card : ℝ) := by
    simp [QFin, Fintype.card_piFinset]
  have hcl_pw : cl.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) := by
    dsimp only [cl]; rw [List.pairwise_map]
    refine QFin.nodup_toList.imp_of_mem fun {q₁ q₂} hq₁ hq₂ hne ↦ ?_
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have hsep := hP_sep j (q₁ j) (Fintype.mem_piFinset.mp (Finset.mem_toList.mp hq₁) j)
      (q₂ j) (Fintype.mem_piFinset.mp (Finset.mem_toList.mp hq₂) j) hj
    refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    have htri := dist_triangle (q₁ j) (x j) (q₂ j); rw [dist_comm (q₁ j) (x j)] at htri
    linarith [(dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hx₁) j,
      (dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hx₂) j]
  have hprod_lb_alg :
      ∏ j : Fin d, ((c₁ j / ((10 : ℝ) ^ δ j * c₂ j)) * (R'u j / δu) ^ δ j) =
        ((∏ j : Fin d, c₁ j) / ((10 : ℝ) ^ (∑ j : Fin d, δ j) * ∏ j : Fin d, c₂ j)) *
          ((∏ j : Fin d, (R'u j) ^ δ j) / δu ^ (∑ j : Fin d, δ j)) := by
    have hdiv : ∏ j : Fin d, ((c₁ j / ((10 : ℝ) ^ δ j * c₂ j)) * (R'u j / δu) ^ δ j) =
        ∏ j : Fin d, ((c₁ j / ((10 : ℝ) ^ δ j * c₂ j)) * ((R'u j) ^ δ j / δu ^ δ j)) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [Real.div_rpow (hδ_pos.le.trans (hδ_le_R' j)) hδ_pos.le]
    rw [hdiv]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib,
      ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 10), ← Real.rpow_sum_of_pos hδ_pos]
  have hprod_ub_alg :
      ∏ j : Fin d, (((2 : ℝ) ^ δ j * c₂ j / c₁ j) * (R'u j / δu) ^ δ j) =
        ((2 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) / ∏ j : Fin d, c₁ j) *
          ((∏ j : Fin d, (R'u j) ^ δ j) / δu ^ (∑ j : Fin d, δ j)) := by
    have hdiv : ∏ j : Fin d, (((2 : ℝ) ^ δ j * c₂ j / c₁ j) * (R'u j / δu) ^ δ j) =
        ∏ j : Fin d, (((2 : ℝ) ^ δ j * c₂ j / c₁ j) * ((R'u j) ^ δ j / δu ^ δ j)) :=
      Finset.prod_congr rfl fun j _ ↦ by
        rw [Real.div_rpow (hδ_pos.le.trans (hδ_le_R' j)) hδ_pos.le]
    rw [hdiv]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib,
      ← Real.rpow_sum_of_pos zero_lt_two, ← Real.rpow_sum_of_pos hδ_pos]
  refine ⟨cl, ?_, ?_, ?_, hcl_pw, ?_⟩
  · rw [hsum_cl, hQ_card, ← hprod_lb_alg]
    refine mul_le_mul_of_nonneg_right (finset_prod_le_prod_nonneg Finset.univ _ _
      (fun j _ ↦ ?_) fun j _ ↦ hP_ge j) hwu
    exact mul_nonneg (div_nonneg (hreg j).c₁_pos.le
      (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (hreg j).c₂_pos.le))
      (Real.rpow_nonneg (div_nonneg (hδ_pos.le.trans (hδ_le_R' j)) hδ_pos.le) _)
  · rw [hsum_cl, hQ_card, ← hprod_ub_alg]
    exact mul_le_mul_of_nonneg_right (finset_prod_le_prod_nonneg Finset.univ _ _
      (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦ hP_le j) hwu
  · intro b hb
    rcases List.mem_map.mp hb with ⟨q, hqL, rfl⟩
    have hqQ : q ∈ QFin := Finset.mem_toList.mp hqL
    refine ⟨mem_prodSet_iff.mpr fun j ↦ (hP_mem j (q j) (Fintype.mem_piFinset.mp hqQ j)).1,
      rfl, rfl, fun x hx ↦ mem_prodRect_iff.mpr fun j ↦ ?_,
      fun j ↦ (hP_mem j (q j) (Fintype.mem_piFinset.mp hqQ j)).2⟩
    linarith [(dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hx) j,
      (hP_mem j (q j) (Fintype.mem_piFinset.mp hqQ j)).2, hδ_le_R' j,
      dist_triangle (x j) (q j) (z j)]
  · intro y ρ S hδ4 hS hmeet
    have hρ_pos : 0 < ρ := (by positivity : 0 < δu / 4).trans_le hδ4
    let Sj : ∀ j : Fin d, Finset (E j) := fun j ↦
      (P j).filter fun qj ↦ (Metric.closedBall qj (δu / 4) ∩ Metric.ball (y j) ρ).Nonempty
    let Qm : Finset (∀ j, E j) := Fintype.piFinset Sj
    have hS_nd : S.Nodup := nodup_of_pairwise_disjoint_closedBall S (hcl_pw.sublist hS)
      fun b hb ↦ by rcases List.mem_map.mp (hS.subset hb) with ⟨_, _, rfl⟩; positivity
    have hS1_nd : (S.map Prod.fst).Nodup := by
      refine List.Nodup.map_on ?_ hS_nd
      intro b₁ hb₁ b₂ hb₂ heq
      rcases List.mem_map.mp (hS.subset hb₁) with ⟨_, _, rfl⟩
      rcases List.mem_map.mp (hS.subset hb₂) with ⟨_, _, rfl⟩
      exact Prod.ext heq rfl
    have hS1_sub : ∀ q ∈ S.map Prod.fst, q ∈ Qm := by
      intro q hq
      rcases List.mem_map.mp hq with ⟨b, hbS, rfl⟩
      obtain ⟨w, hwB, hwY⟩ := hmeet b hbS
      rcases List.mem_map.mp (hS.subset hbS) with ⟨q', hq'L, rfl⟩
      have hq'Q : q' ∈ QFin := Finset.mem_toList.mp hq'L
      refine Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mp hq'Q j, w j, ?_, ?_⟩
      · exact Metric.mem_closedBall.mpr
          ((dist_pi_le_iff (by positivity)).mp (Metric.mem_closedBall.mp hwB) j)
      · exact Metric.mem_ball.mpr ((dist_pi_lt_iff hρ_pos).mp (Metric.mem_ball.mp hwY) j)
    have hlen_le : S.length ≤ Qm.card := by
      simpa using list_length_le_finset_card_of_subset (S.map Prod.fst) Qm hS1_nd hS1_sub
    have hQm_le : (Qm.card : ℝ) ≤
        ((8 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) / ∏ j : Fin d, c₁ j) *
          ∏ j : Fin d, (min (R'u j) ρ / δu) ^ δ j := by
      have halg : ∏ j : Fin d, (((8 : ℝ) ^ δ j * c₂ j / c₁ j) * (min (R'u j) ρ / δu) ^ δ j) =
          ((8 : ℝ) ^ (∑ j : Fin d, δ j) * (∏ j : Fin d, c₂ j) / ∏ j : Fin d, c₁ j) *
            ∏ j : Fin d, (min (R'u j) ρ / δu) ^ δ j := by
        simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib,
          ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 8)]
      rw [← halg, show (Qm.card : ℝ) = ∏ j : Fin d, ((Sj j).card : ℝ) by
        simp [Qm, Fintype.card_piFinset]]
      exact finset_prod_le_prod_nonneg Finset.univ _ _ (fun _ _ ↦ Nat.cast_nonneg _) fun j _ ↦
        hP_meet j (y j) ρ hδ4 (Sj j) (Finset.filter_subset _ _)
          fun q hq ↦ (Finset.mem_filter.mp hq).2
    have hsum_S : (S.map (·.2.2)).sum = (S.length : ℝ) * wu := by
      have hw_all : ∀ b ∈ S, b.2.2 = wu := fun b hb ↦ by
        rcases List.mem_map.mp (hS.subset hb) with ⟨_, _, rfl⟩; rfl
      clear hS_nd hS1_nd hS1_sub hlen_le hQm_le
      induction S with
      | nil => simp
      | cons b bs ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
        rw [hw_all b (List.mem_cons_self ..),
          ih ((List.sublist_cons_self b bs).trans hS)
            (fun x hx ↦ hmeet x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hw_all x (List.mem_cons_of_mem _ hx))]
        ring
    rw [hsum_S]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hlen_le).trans hQm_le) hwu

private lemma multiRectRound_vitali_select {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (hd : 1 ≤ d) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ c₁ c₂ : Fin d → ℝ}
    {R₀ : Fin d → ℝ≥0∞}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (hreg : ∀ j, MeasureTheory.IsAhlforsRegularUpTo (μ j) (δ j) (c₁ j) (c₂ j) (R₀ j) (X j))
    {r_reg : ℝ} (hr_reg_pos : 0 < r_reg)
    (h10r_reg : ∀ j, ENNReal.ofReal (10 * r_reg) < R₀ j)
    {a t : Fin d → ℝ} (ha : ∀ j, 0 < a j) (hsum_t : 0 < ∑ j : Fin d, δ j * t j)
    {J : ℕ → Set (∀ j, E j)}
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k) (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ) (prodSet X \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop) = 0)
    {c : ∀ j, E j} (hc : c ∈ prodSet X) {r_L : ℝ} (hr_L : 0 < r_L) (hr_L_le : r_L ≤ r_reg)
    {C_prev : Set (∀ j, E j)}
    (hC_vol : (prodMeasure μ) C_prev ≤
      ENNReal.ofReal (1 / 4) * (prodMeasure μ) (Metric.ball c (r_L / 2)))
    (m₀ : ℕ) {η_rad η_vol : ℝ} (hη_rad : 0 < η_rad) (hη_vol : 0 < η_vol) :
    let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
    let a_min : ℝ := Finset.univ.inf' Finset.univ_nonempty a
    let Δ : ℝ := ∑ j : Fin d, δ j
    let C₁ : ℝ := ∏ j : Fin d, c₁ j
    let C₂ : ℝ := ∏ j : Fin d, c₂ j
    ∃ G : List (ℕ × (∀ j, E j)),
      G ≠ [] ∧
      G.Pairwise (fun u v ↦
        Disjoint (closedProdRect u.2 (fun j ↦ (r u.1) ^ a j))
          (closedProdRect v.2 (fun j ↦ (r v.1) ^ a j))) ∧
      ENNReal.ofReal ((1 / 2 : ℝ) * (C₁ * (r_L / 4) ^ Δ)) ≤
        (prodMeasure μ) (⋃ u ∈ G, closedProdRect u.2 (fun j ↦ 5 * (r u.1) ^ a j)) ∧
      (∀ u ∈ G,
        m₀ ≤ u.1 ∧ u.2 ∈ J u.1 ∧
        (prodRect u.2 (fun j ↦ (r u.1) ^ a j) \ C_prev).Nonempty ∧
        0 < r u.1 ∧ r u.1 < 1 ∧
        (r u.1) ^ a_min ≤ η_rad ∧
        (∀ j, (r u.1) ^ a j ≤ min (r_L / 8) r_reg) ∧
        closedProdRect u.2 (fun j ↦ (r u.1) ^ a j) ⊆ Metric.closedBall c (3 * r_L / 4) ∧
        ((2 : ℝ) ^ Δ * C₂ / C₁) * (r u.1) ^ (∑ j : Fin d, δ j * t j) ≤ η_vol) := by
  classical
  intro _ a_min Δ C₁ C₂
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : IsProbabilityMeasure (prodMeasure μ) := isProbabilityMeasure_prodMeasure hX
  have : ∀ j, SecondCountableTopology (E j) :=
    fun j ↦ UniformSpace.secondCountable_of_separable (E j)
  have hC₁_pos : 0 < C₁ := Finset.prod_pos fun j _ ↦ (hreg j).c₁_pos
  have ha_min_pos : 0 < a_min := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ ha j
  let R : ℕ → Fin d → ℝ := fun k j ↦ (r k) ^ (a j)
  have hR_pos_all : ∀ (k : ℕ) (j : Fin d), 0 < R k j := fun k _ ↦
    Real.rpow_pos_of_pos (hr_pos k) _
  have hpow_tend : ∀ {e : ℝ}, 0 < e → Filter.Tendsto (fun k ↦ (r k) ^ e) Filter.atTop (𝓝 0) :=
    fun {e} he ↦ by
      simpa [Function.comp_def, Real.zero_rpow he.ne'] using
        ((Real.continuous_rpow_const he.le).tendsto 0).comp hr_tend
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp ((Filter.eventually_ge_atTop m₀).and
    ((hr_tend.eventually (gt_mem_nhds one_pos)).and
      (((hpow_tend ha_min_pos).eventually
        (gt_mem_nhds (lt_min hη_rad (lt_min (by positivity : 0 < r_L / 8) hr_reg_pos)))).and
        (((hpow_tend hsum_t).const_mul ((2 : ℝ) ^ Δ * C₂ / C₁)).eventually
          (gt_mem_nhds (by simpa using hη_vol))))))
  let B₁ : Set (∀ j, E j) := Metric.ball c (r_L / 2)
  have hB₁_lb : ENNReal.ofReal (C₁ * (r_L / 4) ^ Δ) ≤ (prodMeasure μ) B₁ := by
    have hr4_lt : ENNReal.ofReal (r_L / 4) < Finset.univ.inf R₀ :=
      lt_finset_univ_inf R₀ ENNReal.ofReal_lt_top fun j ↦
        (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt (h10r_reg j)
    refine ((isAhlforsRegularUpTo_prodMeasure hreg).le_measure_inter_closedBall hc
      (by positivity) hr4_lt).trans ?_
    exact measure_mono (inter_subset_right.trans
      (Metric.closedBall_subset_ball (by linarith : r_L / 4 < r_L / 2)))
  have hB₁_pos : 0 < (prodMeasure μ) B₁ :=
    (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hB₁_lb
  have hB₁_ne_top : (prodMeasure μ) B₁ ≠ ⊤ := measure_ne_top _ _
  let W₀ : Set (∀ j, E j) := Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (R k)) Filter.atTop
  have hW₀_null : (prodMeasure μ) (B₁ \ W₀) = 0 := by
    have hsub : B₁ \ W₀ ⊆ (prodSet X \ W₀) ∪ (prodSet X)ᶜ := fun x ⟨_, hxW⟩ ↦ by
      by_cases hxX : x ∈ prodSet X <;> [exact Or.inl ⟨hxX, hxW⟩; exact Or.inr hxX]
    exact measure_mono_null hsub (measure_union_null hfull (prodMeasure_compl_eq_zero hX))
  have hB₁_diff_ge :
      ENNReal.ofReal (3 / 4) * (prodMeasure μ) B₁ ≤ (prodMeasure μ) ((B₁ \ C_prev) ∩ W₀) := by
    have h1 : (prodMeasure μ) B₁ ≤
        (prodMeasure μ) ((B₁ \ C_prev) ∩ W₀) + (prodMeasure μ) (B₁ \ W₀) +
          (prodMeasure μ) C_prev := by
      calc (prodMeasure μ) B₁
          ≤ (prodMeasure μ) (((B₁ \ C_prev) ∩ W₀) ∪ (B₁ \ W₀) ∪ C_prev) :=
            measure_mono fun x hx ↦ by
              by_cases hxW : x ∈ W₀
              · by_cases hxC : x ∈ C_prev
                · exact Or.inr hxC
                · exact Or.inl (Or.inl ⟨⟨hx, hxC⟩, hxW⟩)
              · exact Or.inl (Or.inr ⟨hx, hxW⟩)
        _ ≤ (prodMeasure μ) ((B₁ \ C_prev) ∩ W₀) + (prodMeasure μ) (B₁ \ W₀) +
              (prodMeasure μ) C_prev :=
            (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    rw [hW₀_null, add_zero] at h1
    have hsplit : ENNReal.ofReal (3 / 4) * (prodMeasure μ) B₁ +
        ENNReal.ofReal (1 / 4) * (prodMeasure μ) B₁ = (prodMeasure μ) B₁ := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [← hsplit] at h1
    exact ENNReal.le_of_add_le_add_right
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB₁_ne_top)
      (h1.trans (add_le_add_right hC_vol _))
  let Idx := { p : ℕ × (∀ j, E j) //
    N₀ ≤ p.1 ∧ p.2 ∈ J p.1 ∧ (prodRect p.2 (R p.1) ∩ (B₁ \ C_prev)).Nonempty }
  let U_cov : Idx → Set (∀ j, E j) := fun p ↦ prodRect p.1.2 (R p.1.1)
  have hcov_W₀ : (B₁ \ C_prev) ∩ W₀ ⊆ ⋃ p : Idx, U_cov p := by
    intro x ⟨hxB, hxW⟩
    rw [Filter.mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hxW
    obtain ⟨k, hkN, hxk⟩ := hxW N₀
    rcases mem_iUnion₂.mp hxk with ⟨y, hyJ, hxy⟩
    exact Set.mem_iUnion.mpr ⟨⟨(k, y), hkN, hyJ, ⟨x, hxy, hxB⟩⟩, hxy⟩
  obtain ⟨T_idx, hT_count, hT_eq⟩ := isOpen_iUnion_countable U_cov fun _ ↦ isOpen_prodRect _ _
  have hT_ne : T_idx.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hvol0 : (prodMeasure μ) ((B₁ \ C_prev) ∩ W₀) = 0 :=
      measure_mono_null (hcov_W₀.trans (by rw [← hT_eq, hemp]; simp)) measure_empty
    rw [hvol0] at hB₁_diff_ge
    exact not_lt_of_ge hB₁_diff_ge
      (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hB₁_pos.ne')
  obtain ⟨φ, hφ_eq⟩ := hT_count.exists_eq_range hT_ne
  have hcov_nat : (B₁ \ C_prev) ∩ W₀ ⊆ ⋃ m : ℕ, U_cov (φ m) := by
    intro x hx
    rcases Set.mem_iUnion.mp (hcov_W₀ hx) with ⟨p, hxp⟩
    have hxp' : x ∈ ⋃ i ∈ T_idx, U_cov i := by rw [hT_eq]; exact Set.mem_iUnion.mpr ⟨p, hxp⟩
    rcases mem_iUnion₂.mp hxp' with ⟨q, hqT, hxq⟩
    rcases (hφ_eq ▸ hqT) with ⟨m, rfl⟩
    exact Set.mem_iUnion.mpr ⟨m, hxq⟩
  let S_part : ℕ → Set (∀ j, E j) := fun M ↦ ⋃ m ∈ Finset.range M, U_cov (φ m)
  have hunion_part : (⋃ M : ℕ, S_part M) = ⋃ m : ℕ, U_cov (φ m) := by
    ext x; simp only [S_part, mem_iUnion, Finset.mem_range]
    exact ⟨fun ⟨_, j, _, h⟩ ↦ ⟨j, h⟩, fun ⟨j, h⟩ ↦ ⟨j + 1, j, Nat.lt_succ_self j, h⟩⟩
  have htend_part : Filter.Tendsto (fun M ↦ (prodMeasure μ) (S_part M)) Filter.atTop
      (𝓝 ((prodMeasure μ) (⋃ m : ℕ, U_cov (φ m)))) := by
    rw [← hunion_part]
    exact tendsto_measure_iUnion_atTop (s := S_part) (μ := prodMeasure μ) fun _ _ hmn ↦
      biUnion_mono (Finset.range_mono hmn) fun _ _ ↦ Set.Subset.rfl
  have hlt_lim :
      ENNReal.ofReal (1 / 2) * (prodMeasure μ) B₁ < (prodMeasure μ) (⋃ m : ℕ, U_cov (φ m)) := by
    refine lt_of_lt_of_le ?_ (hB₁_diff_ge.trans (measure_mono hcov_nat))
    rw [mul_comm (ENNReal.ofReal (1 / 2)), mul_comm (ENNReal.ofReal (3 / 4))]
    exact ENNReal.mul_lt_mul_right hB₁_pos.ne' hB₁_ne_top
      ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by norm_num))
  obtain ⟨M, hM_gt⟩ := Filter.eventually_atTop.mp (htend_part.eventually (lt_mem_nhds hlt_lim))
  let L_raw : List (ℕ × (∀ j, E j)) := (Finset.range M).toList.map fun m ↦ (φ m).1
  let L : List (ℕ × (∀ j, E j)) := L_raw.mergeSort (fun u v ↦ decide (r v.1 ≤ r u.1))
  have hL_perm : L.Perm L_raw := List.mergeSort_perm L_raw _
  have hL_pw_R : L.Pairwise (fun u v ↦ ∀ j, R v.1 j ≤ R u.1 j) :=
    ((List.pairwise_mergeSort
      (le := fun u v : ℕ × (∀ j, E j) ↦ decide (r v.1 ≤ r u.1))
      (fun a b c h1 h2 ↦
        decide_eq_true (LE.le.trans (of_decide_eq_true h2) (of_decide_eq_true h1)))
      (fun a b ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total (r b.1) (r a.1))
      L_raw).imp fun h ↦ of_decide_eq_true h).imp
      fun {_ v} huv j ↦ Real.rpow_le_rpow (hr_pos v.1).le huv (ha j).le
  obtain ⟨G, hG_sub, hG_pw, hG_cov⟩ := greedy_rect_vitali_list R hR_pos_all L hL_pw_R
  have hG_cov_vol : ENNReal.ofReal (1 / 2) * (prodMeasure μ) B₁ ≤
      (prodMeasure μ) (⋃ u ∈ G, closedProdRect u.2 (fun j ↦ 5 * R u.1 j)) := by
    have hsub_part : S_part M ⊆ ⋃ u ∈ G, closedProdRect u.2 (fun j ↦ 5 * R u.1 j) :=
      Set.Subset.trans (fun x hx ↦ by
        rcases mem_iUnion₂.mp hx with ⟨m, hm, hxm⟩
        exact mem_iUnion₂.mpr ⟨(φ m).1, hL_perm.mem_iff.mpr
          (List.mem_map.mpr ⟨m, Finset.mem_toList.mpr hm, rfl⟩), hxm⟩) hG_cov
    exact (hM_gt M le_rfl).le.trans (measure_mono hsub_part)
  have hG_ne : G ≠ [] := by
    intro h0; rw [h0] at hG_cov_vol
    have hemp : (⋃ u ∈ ([] : List (ℕ × (∀ j, E j))),
        closedProdRect u.2 (fun j ↦ 5 * R u.1 j)) = ∅ := by simp
    rw [hemp, measure_empty] at hG_cov_vol
    exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' hB₁_pos.ne').ne'
      (le_antisymm hG_cov_vol zero_le)
  refine ⟨G, hG_ne, hG_pw, ?_, fun u hu ↦ ?_⟩
  · rw [ENNReal.ofReal_mul (by norm_num)]
    exact (mul_le_mul_of_nonneg_left hB₁_lb zero_le).trans hG_cov_vol
  · obtain ⟨m, _, rfl⟩ := List.mem_map.mp (hL_perm.mem_iff.mp (hG_sub.subset hu))
    obtain ⟨hkN, hyJ, ⟨p, hpR, hpB, hpC⟩⟩ := (φ m).2
    obtain ⟨hm₀, hr1, hrad, hvol⟩ := hN₀ (φ m).1.1 hkN
    have hr0 := hr_pos (φ m).1.1
    have hR_le : ∀ j, R (φ m).1.1 j ≤ min (r_L / 8) r_reg := fun j ↦
      (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (Finset.inf'_le a (Finset.mem_univ j))).trans
        (hrad.le.trans (min_le_right _ _))
    refine ⟨hm₀, hyJ, ⟨p, hpR, hpC⟩, hr0, hr1, hrad.le.trans (min_le_left _ _), hR_le,
      fun w hw ↦ ?_, hvol.le⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]; intro j
    have htri1 := dist_triangle (w j) ((φ m).1.2 j) (p j)
    rw [dist_comm ((φ m).1.2 j) (p j)] at htri1
    linarith [mem_closedProdRect_iff.mp hw j, mem_prodRect_iff.mp hpR j,
      (dist_pi_lt_iff (by positivity)).mp (Metric.mem_ball.mp hpB) j,
      (hR_le j).trans (min_le_left _ _), dist_triangle (w j) (p j) (c j)]

private lemma multiRectRound_meet_bounds {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (hd : 1 ≤ d) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} [∀ j, SigmaFinite (μ j)]
    {δ c₁ c₂ : Fin d → ℝ} {R₀ : Fin d → ℝ≥0∞}
    (hreg : ∀ j, MeasureTheory.IsAhlforsRegularUpTo (μ j) (δ j) (c₁ j) (c₂ j) (R₀ j) (X j))
    (hcompl : ∀ j, (μ j) (X j)ᶜ = 0) (hcompl_prod : (prodMeasure μ) (prodSet X)ᶜ = 0)
    {r_reg : ℝ} (h10r_reg : ∀ j, ENNReal.ofReal (10 * r_reg) < R₀ j)
    {a t : Fin d → ℝ} (hδ : ∀ j, 0 < δ j) (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    {r : ℕ → ℝ} {G : List (ℕ × (∀ j, E j))} (hG_nodup : G.Nodup)
    (hG_pw : G.Pairwise (fun u v ↦
      Disjoint (closedProdRect u.2 (fun j ↦ (r u.1) ^ a j))
        (closedProdRect v.2 (fun j ↦ (r v.1) ^ a j))))
    (hG_r : ∀ u ∈ G, 0 < r u.1 ∧ r u.1 < 1)
    {childList : (ℕ × (∀ j, E j)) → List ((∀ j, E j) × ℝ × ℝ)}
    (hch_pos : ∀ b ∈ G.flatMap childList, b.1 ∈ prodSet X ∧ 0 < b.2.1)
    (hsingle : ∀ u ∈ G,
      let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
      let Δ : ℝ := ∑ j : Fin d, δ j
      let C₁ : ℝ := ∏ j : Fin d, c₁ j
      let C₂ : ℝ := ∏ j : Fin d, c₂ j
      let R : Fin d → ℝ := fun j ↦ (r u.1) ^ a j
      let R' : Fin d → ℝ := fun j ↦ (r u.1) ^ (a j + t j)
      let δu : ℝ := (r u.1) ^ (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a j + t j))
      let wu : ℝ := (4 : ℝ)⁻¹ ^ Δ * δu ^ Δ * (∏ j, (R j) ^ δ j) / (∏ j, (R' j) ^ δ j)
      ((childList u).map (·.2.2)).sum ≤ ((2 : ℝ) ^ Δ * C₂ / C₁) * ((∏ j, (R' j) ^ δ j) / δu ^ Δ) *
        wu ∧
      (∀ b ∈ childList u, b.1 ∈ prodSet X ∧ b.2.2 = wu ∧ b.2.1 = δu / 4 ∧
        (∀ j, dist (b.1 j) (u.2 j) ≤ R' j / 5)) ∧
      (∀ (y : ∀ j, E j) (ρ : ℝ) (S : List ((∀ j, E j) × ℝ × ℝ)),
        δu / 4 ≤ ρ → S.Sublist (childList u) →
        (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
        (S.map (·.2.2)).sum ≤
          ((8 : ℝ) ^ Δ * C₂ / C₁) * (∏ j, (min (R' j) ρ / δu) ^ δ j) * wu)) :
    (∀ (y : ∀ j, E j) (ρ : ℝ) (S : List ((∀ j, E j) × ℝ × ℝ)),
      0 < ρ → ρ < min 1 r_reg → S.Sublist (G.flatMap childList) →
      (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
      (∀ b ∈ S, b.2.1 ≤ ρ) →
      (S.map (·.2.2)).sum ≤ roundMeetSubConst δ c₁ c₂ * ρ ^ weightedWangWuDim δ a t) ∧
    (∀ (y : ∀ j, E j) (ρ : ℝ) (S : List ((∀ j, E j) × ℝ × ℝ)),
      0 < ρ → ρ ≤ r_reg → (∀ u ∈ G, ∀ j, (r u.1) ^ a j ≤ ρ) →
      S.Sublist (G.flatMap childList) →
      (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
      (∀ b ∈ S, b.2.1 ≤ ρ) →
      (S.map (·.2.2)).sum ≤ roundMeetAllConst δ c₁ c₂ * ρ ^ (∑ j : Fin d, δ j)) := by
  have : ∀ j, SecondCountableTopology (E j) :=
    fun j ↦ UniformSpace.secondCountable_of_separable (E j)
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let Δ : ℝ := ∑ j : Fin d, δ j
  let C₁ : ℝ := ∏ j : Fin d, c₁ j
  let C₂ : ℝ := ∏ j : Fin d, c₂ j
  have hC₁_pos : 0 < C₁ := Finset.prod_pos fun j _ ↦ (hreg j).c₁_pos
  have hC₂_pos : 0 < C₂ := Finset.prod_pos fun j _ ↦ (hreg j).c₂_pos
  have hreg_prod := isAhlforsRegularUpTo_prodMeasure hreg
  let R : ℕ → Fin d → ℝ := fun k j ↦ (r k) ^ a j
  let R' : ℕ → Fin d → ℝ := fun k j ↦ (r k) ^ (a j + t j)
  let δ_m : ℕ → ℝ := fun k ↦ (r k) ^ (Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a j + t j))
  let wOf : ℕ → ℝ := fun k ↦
    (4 : ℝ)⁻¹ ^ Δ * (δ_m k) ^ Δ * (∏ j, (R k j) ^ δ j) / (∏ j, (R' k j) ^ δ j)
  have hvol_min : ∀ (y : ∀ j, E j) (ρ : ℝ) (G_act : List (ℕ × (∀ j, E j))),
      0 < ρ → ρ ≤ r_reg → G_act.Sublist G →
      (∀ u ∈ G_act, ∃ b₀ ∈ childList u,
        (Metric.closedBall b₀.1 b₀.2.1 ∩ Metric.ball y ρ).Nonempty ∧ b₀.2.1 ≤ ρ) →
      (G_act.map fun u ↦ ∏ j : Fin d, (min (R u.1 j) ρ) ^ δ j).sum ≤
        ((10 : ℝ) ^ Δ * C₂ / C₁) * ρ ^ Δ := by
    intro y ρ G_act hρ0 hρ_reg hG_act_sub hact_ex
    rcases eq_or_ne G_act [] with rfl | hact_ne
    · simp only [List.map_nil, List.sum_nil]; positivity
    · obtain ⟨u₁, hu₁_act⟩ := List.exists_mem_of_ne_nil G_act hact_ne
      obtain ⟨b₁, hb₁_cl, ⟨v₁, hv₁B, hv₁Y⟩, hb₁_rad⟩ := hact_ex u₁ hu₁_act
      obtain ⟨hb₁_X, hb₁_pos⟩ := hch_pos b₁
        (List.mem_flatMap.mpr ⟨u₁, hG_act_sub.subset hu₁_act, hb₁_cl⟩)
      have hb₁_y : ∀ j, dist (b₁.1 j) (y j) < 2 * ρ := fun j ↦ by
        have htri := dist_triangle (b₁.1 j) (v₁ j) (y j)
        rw [dist_comm (b₁.1 j) (v₁ j)] at htri
        linarith [(dist_pi_le_iff hb₁_pos.le).mp (Metric.mem_closedBall.mp hv₁B) j,
          (dist_pi_lt_iff hρ0).mp (Metric.mem_ball.mp hv₁Y) j]
      have hgen_v := measure_biUnion_list_ge_of_pairwiseDisjoint (prodMeasure μ)
        (fun u ↦ closedProdRect u.2 (R u.1) ∩ Metric.closedBall b₁.1 (5 * ρ))
        (fun u ↦ ∏ j : Fin d, (min (R u.1 j) ρ) ^ δ j) (C₁ * (2 : ℝ)⁻¹ ^ Δ) (by positivity)
        G_act ((hG_pw.sublist hG_act_sub).imp fun h ↦ h.mono inter_subset_left inter_subset_left)
        fun u hu_act ↦ by
          have huG : u ∈ G := hG_act_sub.subset hu_act
          obtain ⟨b₀, hb₀_cl, ⟨v₀, hv₀B, hv₀Y⟩, hb₀_rad⟩ := hact_ex u hu_act
          obtain ⟨hb₀_X, hb₀_pos⟩ := hch_pos b₀ (List.mem_flatMap.mpr ⟨u, huG, hb₀_cl⟩)
          obtain ⟨hr0, hr1⟩ := hG_r u huG
          have hRpos : ∀ j, 0 < R u.1 j := fun _ ↦ Real.rpow_pos_of_pos hr0 _
          have hb₀_dist : ∀ j, dist (b₀.1 j) (u.2 j) ≤ R' u.1 j / 5 :=
            ((hsingle u huG).2.1 b₀ hb₀_cl).2.2.2
          have hb₀_y : ∀ j, dist (b₀.1 j) (y j) < 2 * ρ := fun j ↦ by
            have htri := dist_triangle (b₀.1 j) (v₀ j) (y j)
            rw [dist_comm (b₀.1 j) (v₀ j)] at htri
            linarith [(dist_pi_le_iff hb₀_pos.le).mp (Metric.mem_closedBall.mp hv₀B) j,
              (dist_pi_lt_iff hρ0).mp (Metric.mem_ball.mp hv₀Y) j]
          have hsub_box : closedProdRect b₀.1 (fun j ↦ min (R u.1 j) ρ / 2) ⊆
              closedProdRect u.2 (R u.1) ∩ Metric.closedBall b₁.1 (5 * ρ) := fun w hw ↦ by
            refine ⟨mem_closedProdRect_iff.mpr fun j ↦ ?_, ?_⟩
            · have hR'R : R' u.1 j ≤ R u.1 j :=
                Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (le_add_of_nonneg_right (ht j))
              linarith [mem_closedProdRect_iff.mp hw j, hb₀_dist j, min_le_left (R u.1 j) ρ,
                hRpos j, dist_triangle (w j) (b₀.1 j) (u.2 j)]
            · rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]; intro j
              have htri2 := dist_triangle (w j) (y j) (b₁.1 j)
              rw [dist_comm (y j) (b₁.1 j)] at htri2
              linarith [mem_closedProdRect_iff.mp hw j, min_le_right (R u.1 j) ρ,
                dist_triangle (w j) (b₀.1 j) (y j), hb₀_y j, hb₁_y j]
          refine ⟨(measurableSet_closedProdRect _ _).inter measurableSet_closedBall,
            Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (le_min (hRpos j).le hρ0.le) _, ?_⟩
          have hb := (closedProdRect_measure_bounds hreg hcompl b₀.1 hb₀_X
            (fun j ↦ min (R u.1 j) ρ / 2) (fun j ↦ half_pos (lt_min (hRpos j) hρ0))
            fun j ↦ (ENNReal.ofReal_le_ofReal (by
              linarith [min_le_right (R u.1 j) ρ])).trans_lt (h10r_reg j)).1
          refine (le_trans (ENNReal.ofReal_le_ofReal ?_) hb).trans (measure_mono hsub_box)
          have h2p : ∏ j : Fin d, (min (R u.1 j) ρ / 2) ^ δ j =
              (2 : ℝ)⁻¹ ^ Δ * ∏ j : Fin d, (min (R u.1 j) ρ) ^ δ j := by
            have hm : ∏ j : Fin d, (min (R u.1 j) ρ / 2) ^ δ j =
                ∏ j : Fin d, ((2 : ℝ)⁻¹ ^ δ j * (min (R u.1 j) ρ) ^ δ j) :=
              Finset.prod_congr rfl fun j _ ↦ by
                rw [div_eq_mul_inv, mul_comm, Real.mul_rpow (by norm_num)
                  (le_min (hRpos j).le hρ0.le)]
            rw [hm, Finset.prod_mul_distrib,
              ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)]
          dsimp only [C₁]; rw [h2p, mul_assoc]
      have h5ρ_lt : ENNReal.ofReal (5 * ρ) < Finset.univ.inf R₀ :=
        lt_finset_univ_inf R₀ ENNReal.ofReal_lt_top fun j ↦
          (ENNReal.ofReal_le_ofReal (by linarith)).trans_lt (h10r_reg j)
      have hB5_up : (prodMeasure μ) (Metric.closedBall b₁.1 (5 * ρ)) ≤
          ENNReal.ofReal (C₂ * (5 * ρ) ^ Δ) := by
        rw [← measure_inter_eq_of_compl_eq_zero hcompl_prod]
        exact hreg_prod.measure_inter_closedBall_le hb₁_X (by positivity) h5ρ_lt
      have hcomb := (hgen_v.trans
        (measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right))).trans hB5_up
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hcomb
      have halg : C₂ * (5 * ρ) ^ Δ =
          (C₁ * (2 : ℝ)⁻¹ ^ Δ) * (((10 : ℝ) ^ Δ * C₂ / C₁) * ρ ^ Δ) := by
        rw [Real.mul_rpow (by norm_num) hρ0.le, Real.inv_rpow (by norm_num),
          show (10 : ℝ) ^ Δ = (2 : ℝ) ^ Δ * (5 : ℝ) ^ Δ by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
        field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos zero_lt_two Δ).ne']
      rw [halg] at hreal
      exact le_of_mul_le_mul_left hreal (by positivity : 0 < C₁ * (2 : ℝ)⁻¹ ^ Δ)
  have hsum_flat_gen : ∀ (f : (ℕ × (∀ j, E j)) → List ((∀ j, E j) × ℝ × ℝ))
      (l : List (ℕ × (∀ j, E j))),
      ((l.flatMap f).map (·.2.2)).sum = (l.map fun u ↦ ((f u).map (·.2.2)).sum).sum := by
    intro f l; induction l with | nil => simp | cons _ _ ih => simp [ih]
  refine ⟨fun y ρ S hρ0 hρ_min hS hmeet hrad ↦ ?_,
    fun y ρ S hρ0 hρ_reg hR_le_ρ hS hmeet hrad ↦ ?_⟩
  · have hρ1 : ρ < 1 := hρ_min.trans_le (min_le_left _ _)
    have hρ_reg : ρ ≤ r_reg := (hρ_min.trans_le (min_le_right _ _)).le
    obtain ⟨f, hf_sub, rfl⟩ := sublist_flatMap_of_nodup childList G hG_nodup S hS
    rw [hsum_flat_gen f G]
    let G_act : List (ℕ × (∀ j, E j)) := G.filter fun u ↦ !(f u).isEmpty
    have hact_sum : (G.map fun u ↦ ((f u).map (·.2.2)).sum).sum ≤
        ((2 : ℝ) ^ Δ * C₂ / C₁) * ρ ^ (weightedWangWuDim δ a t - Δ) *
          (G_act.map fun u ↦ ∏ j : Fin d, (min (R u.1 j) ρ) ^ δ j).sum := by
      refine sum_map_filter_nonEmpty_le f (·.2.2) (fun u ↦ ∏ j : Fin d, (min (R u.1 j) ρ) ^ δ j)
        (((2 : ℝ) ^ Δ * C₂ / C₁) * ρ ^ (weightedWangWuDim δ a t - Δ)) G fun u huG hne_fu ↦ ?_
      obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil (f u) hne_fu
      have hb₀_in : b₀ ∈ G.flatMap f := List.mem_flatMap.mpr ⟨u, huG, hb₀⟩
      obtain ⟨hr0, hr1⟩ := hG_r u huG
      have hb₀_r := ((hsingle u huG).2.1 b₀ ((hf_sub u huG).subset hb₀)).2.2.1
      have h1 := (hsingle u huG).2.2 y ρ (f u) (hb₀_r ▸ hrad b₀ hb₀_in) (hf_sub u huG)
        fun b hb ↦ hmeet b (List.mem_flatMap.mpr ⟨u, huG, hb⟩)
      have hδ_pos : 0 < δ_m u.1 := Real.rpow_pos_of_pos hr0 _
      have hRpos : ∀ j, 0 < R u.1 j := fun _ ↦ Real.rpow_pos_of_pos hr0 _
      have hR'pos : ∀ j, 0 < R' u.1 j := fun _ ↦ Real.rpow_pos_of_pos hr0 _
      have hpR' : (∏ j : Fin d, (R' u.1 j) ^ δ j) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (hR'pos j) _).ne'
      have halg : ((8 : ℝ) ^ Δ * C₂ / C₁) *
          (∏ j : Fin d, (min (R' u.1 j) ρ / δ_m u.1) ^ δ j) * wOf u.1 =
          ((2 : ℝ) ^ Δ * C₂ / C₁) *
            ∏ j : Fin d, (min (R' u.1 j) ρ / R' u.1 j * R u.1 j) ^ δ j := by
        dsimp only [wOf]
        have hprod_l : (∏ j : Fin d, (min (R' u.1 j) ρ / δ_m u.1) ^ δ j) =
            (∏ j : Fin d, (min (R' u.1 j) ρ) ^ δ j) / (δ_m u.1) ^ Δ := by
          have hm : (∏ j : Fin d, (min (R' u.1 j) ρ / δ_m u.1) ^ δ j) =
              ∏ j : Fin d, ((min (R' u.1 j) ρ) ^ δ j / (δ_m u.1) ^ δ j) :=
            Finset.prod_congr rfl fun j _ ↦ Real.div_rpow
              (le_min (hR'pos j).le hρ0.le) hδ_pos.le (δ j)
          rw [hm, Finset.prod_div_distrib, ← Real.rpow_sum_of_pos hδ_pos]
        have hprod_r : ∏ j : Fin d, (min (R' u.1 j) ρ / R' u.1 j * R u.1 j) ^ δ j =
            (∏ j : Fin d, (min (R' u.1 j) ρ) ^ δ j) /
              (∏ j : Fin d, (R' u.1 j) ^ δ j) * (∏ j : Fin d, (R u.1 j) ^ δ j) := by
          have hm : ∏ j : Fin d, (min (R' u.1 j) ρ / R' u.1 j * R u.1 j) ^ δ j =
              ∏ j : Fin d, (((min (R' u.1 j) ρ) ^ δ j / (R' u.1 j) ^ δ j) *
                (R u.1 j) ^ δ j) :=
            Finset.prod_congr rfl fun j _ ↦ by
              rw [Real.mul_rpow (div_nonneg (le_min (hR'pos j).le hρ0.le) (hR'pos j).le)
                  (hRpos j).le,
                Real.div_rpow (le_min (hR'pos j).le hρ0.le) (hR'pos j).le]
          rw [hm, Finset.prod_mul_distrib, Finset.prod_div_distrib]
        rw [hprod_l, hprod_r, show (8 : ℝ) ^ Δ = (2 : ℝ) ^ Δ * (4 : ℝ) ^ Δ by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num,
          Real.inv_rpow (by norm_num)]
        field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) Δ).ne',
          (Real.rpow_pos_of_pos hδ_pos Δ).ne', hpR']
      exact (halg ▸ h1).trans ((mul_le_mul_of_nonneg_left
        (weightedWangWu_rect_meet_bound hδ ha ht hr0 hr1 hρ0 hρ1)
        (by positivity)).trans_eq (by dsimp only [R]; ring))
    have hvol_act := hvol_min y ρ G_act hρ0 hρ_reg List.filter_sublist fun u hu_act ↦ by
      have hu_mem := List.mem_filter.mp hu_act
      obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil (f u) (fun h0 ↦ by simp [h0] at hu_mem)
      have hb₀_in : b₀ ∈ G.flatMap f := List.mem_flatMap.mpr ⟨u, hu_mem.1, hb₀⟩
      exact ⟨b₀, (hf_sub u hu_mem.1).subset hb₀, hmeet b₀ hb₀_in, hrad b₀ hb₀_in⟩
    calc (G.map fun u ↦ ((f u).map (·.2.2)).sum).sum
        ≤ ((2 : ℝ) ^ Δ * C₂ / C₁) * ρ ^ (weightedWangWuDim δ a t - Δ) *
            (((10 : ℝ) ^ Δ * C₂ / C₁) * ρ ^ Δ) :=
          hact_sum.trans (mul_le_mul_of_nonneg_left hvol_act (by positivity))
      _ = roundMeetSubConst δ c₁ c₂ * ρ ^ weightedWangWuDim δ a t := by
          dsimp only [roundMeetSubConst, C₁, C₂, Δ]
          rw [Real.rpow_sub hρ0,
            show (20 : ℝ) ^ (∑ j : Fin d, δ j) =
              (2 : ℝ) ^ (∑ j : Fin d, δ j) * (10 : ℝ) ^ (∑ j : Fin d, δ j) by
              rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
          field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos hρ0 (∑ j, δ j)).ne']
  · obtain ⟨f, hf_sub, rfl⟩ := sublist_flatMap_of_nodup childList G hG_nodup S hS
    rw [hsum_flat_gen f G]
    let G_act : List (ℕ × (∀ j, E j)) := G.filter fun u ↦ !(f u).isEmpty
    have hact_sum : (G.map fun u ↦ ((f u).map (·.2.2)).sum).sum ≤
        (C₂ / ((2 : ℝ) ^ Δ * C₁)) *
          (G_act.map fun u ↦ ∏ j : Fin d, (min (R u.1 j) ρ) ^ δ j).sum := by
      refine sum_map_filter_nonEmpty_le f (·.2.2) (fun u ↦ ∏ j : Fin d, (min (R u.1 j) ρ) ^ δ j)
        (C₂ / ((2 : ℝ) ^ Δ * C₁)) G fun u huG _ ↦ ?_
      have hr0 := (hG_r u huG).1
      have hδ_pos : 0 < δ_m u.1 := Real.rpow_pos_of_pos hr0 _
      have hw_nn : 0 ≤ wOf u.1 := by dsimp only [wOf]; positivity
      have hsub_sum : ((f u).map (·.2.2)).sum ≤ ((childList u).map (·.2.2)).sum :=
        sum_map_sublist_le_of_nonneg (·.2.2) (hf_sub u huG) fun b hb ↦ by
          rw [((hsingle u huG).2.1 b hb).2.1]; exact hw_nn
      have hpR' : (∏ j : Fin d, (R' u.1 j) ^ δ j) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr0 _) _).ne'
      have hmin_eq : ∏ j : Fin d, (R u.1 j) ^ δ j = ∏ j : Fin d, (min (R u.1 j) ρ) ^ δ j :=
        Finset.prod_congr rfl fun j _ ↦ by rw [min_eq_left (hR_le_ρ u huG j)]
      have h1 : ((childList u).map (·.2.2)).sum ≤
          ((2 : ℝ) ^ Δ * C₂ / C₁) * ((∏ j, (R' u.1 j) ^ δ j) / (δ_m u.1) ^ Δ) * wOf u.1 :=
        (hsingle u huG).1
      refine (hsub_sum.trans h1).trans_eq ?_
      rw [← hmin_eq]; dsimp only [wOf]
      rw [Real.inv_rpow (by norm_num), show (4 : ℝ) ^ Δ = (2 : ℝ) ^ Δ * (2 : ℝ) ^ Δ by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
      field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos zero_lt_two Δ).ne',
        (Real.rpow_pos_of_pos hδ_pos Δ).ne', hpR']
    have hvol_act := hvol_min y ρ G_act hρ0 hρ_reg List.filter_sublist fun u hu_act ↦ by
      have hu_mem := List.mem_filter.mp hu_act
      obtain ⟨b₀, hb₀⟩ := List.exists_mem_of_ne_nil (f u) (fun h0 ↦ by simp [h0] at hu_mem)
      have hb₀_in : b₀ ∈ G.flatMap f := List.mem_flatMap.mpr ⟨u, hu_mem.1, hb₀⟩
      exact ⟨b₀, (hf_sub u hu_mem.1).subset hb₀, hmeet b₀ hb₀_in, hrad b₀ hb₀_in⟩
    calc (G.map fun u ↦ ((f u).map (·.2.2)).sum).sum
        ≤ (C₂ / ((2 : ℝ) ^ Δ * C₁)) * (((10 : ℝ) ^ Δ * C₂ / C₁) * ρ ^ Δ) :=
          hact_sum.trans (mul_le_mul_of_nonneg_left hvol_act (by positivity))
      _ = roundMeetAllConst δ c₁ c₂ * ρ ^ Δ := by
          dsimp only [roundMeetAllConst, C₁, C₂, Δ]
          rw [show (10 : ℝ) ^ (∑ j : Fin d, δ j) =
              (2 : ℝ) ^ (∑ j : Fin d, δ j) * (5 : ℝ) ^ (∑ j : Fin d, δ j) by
              rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
          field_simp [hC₁_pos.ne', (Real.rpow_pos_of_pos zero_lt_two (∑ j, δ j)).ne']

/-- Single-round extraction on `(prodSet X, prodMeasure μ)` avoiding a small-measure set
`C_prev`. -/
theorem multiRectRound_single_step {d : ℕ} {E : Fin d → Type*}
    [∀ j, MetricSpace (E j)] [∀ j, SeparableSpace (E j)]
    [∀ j, MeasurableSpace (E j)] [∀ j, BorelSpace (E j)]
    (hd : 1 ≤ d) {X : ∀ j, Set (E j)} {μ : ∀ j, Measure (E j)} {δ c₁ c₂ : Fin d → ℝ}
    {R₀ : Fin d → ℝ≥0∞}
    (hX : ∀ j, IsAhlforsProbFactor (X j) (μ j) (δ j))
    (hreg : ∀ j, MeasureTheory.IsAhlforsRegularUpTo (μ j) (δ j) (c₁ j) (c₂ j) (R₀ j) (X j))
    {r_reg : ℝ} (hr_reg_pos : 0 < r_reg)
    (h10r_reg : ∀ j, ENNReal.ofReal (10 * r_reg) < R₀ j)
    {a t : Fin d → ℝ} (ha : ∀ j, 0 < a j) (ht : ∀ j, 0 ≤ t j)
    (hsum_t : 0 < ∑ j : Fin d, δ j * t j)
    {J : ℕ → Set (∀ j, E j)} (hJ_X : ∀ k, ∀ y ∈ J k, y ∈ prodSet X)
    {r : ℕ → ℝ} (hr_pos : ∀ k, 0 < r k)
    (hr_tend : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hfull : (prodMeasure μ) (prodSet X \
      Filter.limsup (fun k ↦ ⋃ y ∈ J k, prodRect y (fun j ↦ (r k) ^ (a j))) Filter.atTop) = 0)
    {c : ∀ j, E j} (hc : c ∈ prodSet X) {r_L : ℝ} (hr_L : 0 < r_L) (hr_L_le : r_L ≤ r_reg)
    {C_prev : Set (∀ j, E j)}
    (hC_vol : (prodMeasure μ) C_prev ≤
      ENNReal.ofReal (1 / 4) * (prodMeasure μ) (Metric.ball c (r_L / 2)))
    (m₀ : ℕ) {η_rad η_vol : ℝ} (hη_rad : 0 < η_rad) (hη_vol : 0 < η_vol) :
    ∃ rd : MultiRectRound E,
      MultiRectRoundOk hd X δ c₁ c₂ a t r_reg J r c r_L m₀ rd ∧
      (∀ u ∈ rd.rects, (prodRect u.2 (fun j ↦ (r u.1) ^ a j) \ C_prev).Nonempty) ∧
      (∀ u ∈ rd.rects, (r u.1) ^ (let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd;
        Finset.univ.inf' Finset.univ_nonempty a) ≤ η_rad) ∧
      (prodMeasure μ) (⋃ u ∈ rd.rects, closedProdRect u.2 (fun j ↦
        2 * (r u.1) ^ (a j + t j))) ≤ ENNReal.ofReal η_vol := by
  classical
  have : ∀ j, IsProbabilityMeasure (μ j) := fun j ↦ (hX j).isProbabilityMeasure
  have : IsProbabilityMeasure (prodMeasure μ) := isProbabilityMeasure_prodMeasure hX
  have hδ : ∀ j, 0 < δ j := fun j ↦ (hX j).δ_pos
  have hcompl : ∀ j, (μ j) (X j)ᶜ = 0 := fun j ↦ (hX j).measure_compl_eq_zero
  have hcompl_prod : (prodMeasure μ) (prodSet X)ᶜ = 0 := prodMeasure_compl_eq_zero hX
  let _ : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  let Δ : ℝ := ∑ j : Fin d, δ j
  let C₁ : ℝ := ∏ j : Fin d, c₁ j
  let C₂ : ℝ := ∏ j : Fin d, c₂ j
  have hC₁_pos : 0 < C₁ := Finset.prod_pos fun j _ ↦ (hreg j).c₁_pos
  have hC₂_pos : 0 < C₂ := Finset.prod_pos fun j _ ↦ (hreg j).c₂_pos
  let A_max : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun j ↦ a j + t j)
  let R : ℕ → Fin d → ℝ := fun k j ↦ (r k) ^ (a j)
  let R' : ℕ → Fin d → ℝ := fun k j ↦ (r k) ^ (a j + t j)
  let δ_m : ℕ → ℝ := fun k ↦ (r k) ^ A_max
  let wOf : ℕ → ℝ := fun k ↦
    (4 : ℝ)⁻¹ ^ Δ * (δ_m k) ^ Δ * (∏ j, (R k j) ^ δ j) / (∏ j, (R' k j) ^ δ j)
  have hR_pos_all : ∀ (k : ℕ) (j : Fin d), 0 < R k j := fun k _ ↦
    Real.rpow_pos_of_pos (hr_pos k) _
  obtain ⟨G, hG_ne, hG_pw, hG_cov_lb, hG_props⟩ := multiRectRound_vitali_select hd hX hreg
    hr_reg_pos h10r_reg ha hsum_t hr_pos hr_tend hfull hc hr_L hr_L_le hC_vol m₀ hη_rad hη_vol
  have hex_cl : ∀ u : ℕ × (∀ j, E j),
      ∃ cl : List ((∀ j, E j) × ℝ × ℝ), u ∈ G →
        (C₁ / ((10 : ℝ) ^ Δ * C₂)) * ((∏ j, (R' u.1 j) ^ δ j) / (δ_m u.1) ^ Δ) * wOf u.1 ≤
          (cl.map (·.2.2)).sum ∧
        (cl.map (·.2.2)).sum ≤
          ((2 : ℝ) ^ Δ * C₂ / C₁) * ((∏ j, (R' u.1 j) ^ δ j) / (δ_m u.1) ^ Δ) * wOf u.1 ∧
        (∀ b ∈ cl, b.1 ∈ prodSet X ∧ b.2.2 = wOf u.1 ∧ b.2.1 = δ_m u.1 / 4 ∧
          Metric.closedBall b.1 (3 * b.2.1) ⊆ prodRect u.2 (R' u.1) ∧
          (∀ j, dist (b.1 j) (u.2 j) ≤ R' u.1 j / 5)) ∧
        cl.Pairwise (fun b₁ b₂ ↦
          Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1))
            (Metric.closedBall b₂.1 (3 * b₂.2.1))) ∧
        (∀ (y : ∀ j, E j) (ρ : ℝ) (S : List ((∀ j, E j) × ℝ × ℝ)),
          δ_m u.1 / 4 ≤ ρ → S.Sublist cl →
          (∀ b ∈ S, (Metric.closedBall b.1 b.2.1 ∩ Metric.ball y ρ).Nonempty) →
          (S.map (·.2.2)).sum ≤
            ((8 : ℝ) ^ Δ * C₂ / C₁) * (∏ j, (min (R' u.1 j) ρ / δ_m u.1) ^ δ j) * wOf u.1) := by
    intro u
    by_cases hu : u ∈ G
    · obtain ⟨_, hyJ, _, hr0, hr1, _, hR_le, _, _⟩ := hG_props u hu
      obtain ⟨cl, hcl⟩ := exists_rect_children_list hreg hcompl (hJ_X u.1 u.2 hyJ)
        (δu := δ_m u.1) (wu := wOf u.1) (R'u := R' u.1) (Real.rpow_pos_of_pos hr0 _)
        (fun j ↦ Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le
          (Finset.le_sup' (fun i ↦ a i + t i) (Finset.mem_univ j)))
        (fun j ↦ (ENNReal.ofReal_le_ofReal (by
          have h1 : R' u.1 j ≤ R u.1 j :=
            Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (le_add_of_nonneg_right (ht j))
          linarith [(hR_le j).trans (min_le_right _ _)])).trans_lt (h10r_reg j))
        (by dsimp only [wOf]; positivity)
      exact ⟨cl, fun _ ↦ hcl⟩
    · exact ⟨[], fun h ↦ False.elim (hu h)⟩
  choose childList hsingle_props using hex_cl
  let children : List ((∀ j, E j) × ℝ × ℝ) := G.flatMap childList
  let k_max : ℕ := G.foldr (fun u m ↦ max u.1 m) 0
  let δ_min : ℝ := G.foldr (fun u m ↦ min (δ_m u.1) m) 1
  have hk_max_ge : ∀ u ∈ G, u.1 ≤ k_max := by
    have hgen : ∀ l : List (ℕ × (∀ j, E j)), ∀ u ∈ l, u.1 ≤ l.foldr (fun v m ↦ max v.1 m) 0 := by
      intro l; induction l with
      | nil => simp
      | cons a rest ih =>
        intro u hu; exact (List.mem_cons.mp hu).elim (· ▸ le_max_left _ _) fun ht ↦
          (ih u ht).trans (le_max_right _ _)
    exact hgen G
  have hδ_min_pos : 0 < δ_min := by
    have hgen : ∀ l : List (ℕ × (∀ j, E j)), (∀ u ∈ l, 0 < δ_m u.1) →
        0 < l.foldr (fun u m ↦ min (δ_m u.1) m) 1 := by
      intro l; induction l with
      | nil => intro _; exact one_pos
      | cons a rest ih =>
        intro hl; exact lt_min (hl a (List.mem_cons_self ..))
          (ih fun u hu ↦ hl u (List.mem_cons_of_mem _ hu))
    exact hgen G fun u hu ↦ Real.rpow_pos_of_pos (hG_props u hu).2.2.2.1 _
  have hδ_min_le : ∀ u ∈ G, δ_min ≤ δ_m u.1 := by
    have hgen : ∀ l : List (ℕ × (∀ j, E j)),
        ∀ u ∈ l, l.foldr (fun v m ↦ min (δ_m v.1) m) 1 ≤ δ_m u.1 := by
      intro l; induction l with
      | nil => simp
      | cons a rest ih =>
        intro u hu; exact (List.mem_cons.mp hu).elim (· ▸ min_le_left _ _) fun ht ↦
          (min_le_right _ _).trans (ih u ht)
    exact hgen G
  have hvol_G_lb : (C₁ / (2 * (20 : ℝ) ^ Δ * C₂)) * r_L ^ Δ ≤
      (G.map fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j).sum := by
    have hcov_le := measure_biUnion_list_le (prodMeasure μ)
      (fun u ↦ closedProdRect u.2 (fun j ↦ 5 * R u.1 j))
      (fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j) ((5 : ℝ) ^ Δ * C₂) (by positivity) G fun u huG ↦ by
        refine ⟨Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hR_pos_all u.1 j).le _, ?_⟩
        obtain ⟨_, hyJ, _, _, _, _, hR_le, _, _⟩ := hG_props u huG
        have hb := (closedProdRect_measure_bounds hreg hcompl u.2 (hJ_X u.1 u.2 hyJ)
          (fun j ↦ 5 * R u.1 j) (fun j ↦ mul_pos (by norm_num) (hR_pos_all u.1 j))
          fun j ↦ (ENNReal.ofReal_le_ofReal (by
            linarith [(hR_le j).trans (min_le_right _ _)])).trans_lt (h10r_reg j)).2
        refine hb.trans_eq (congrArg ENNReal.ofReal ?_)
        have h5 : ∏ j : Fin d, (5 * R u.1 j) ^ δ j =
            (5 : ℝ) ^ Δ * ∏ j : Fin d, (R u.1 j) ^ δ j := by
          have hmul : ∏ j : Fin d, (5 * R u.1 j) ^ δ j =
              ∏ j : Fin d, ((5 : ℝ) ^ δ j * (R u.1 j) ^ δ j) :=
            Finset.prod_congr rfl fun j _ ↦ Real.mul_rpow (by norm_num) (hR_pos_all u.1 j).le
          rw [hmul, Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos (by norm_num : (0 : ℝ) < 5)]
        dsimp only [C₂]; rw [h5]; ring
    have hsum_nn : 0 ≤ (5 : ℝ) ^ Δ * C₂ *
        (G.map fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j).sum :=
      mul_nonneg (by positivity) (List.sum_nonneg fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨v, _, rfl⟩
        exact Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hR_pos_all v.1 j).le _)
    have hreal := (ENNReal.ofReal_le_ofReal_iff hsum_nn).mp (hG_cov_lb.trans hcov_le)
    have halg : (1 / 2 : ℝ) * (C₁ * (r_L / 4) ^ Δ) =
        ((5 : ℝ) ^ Δ * C₂) * ((C₁ / (2 * (20 : ℝ) ^ Δ * C₂)) * r_L ^ Δ) := by
      rw [Real.div_rpow hr_L.le (by norm_num),
        show (20 : ℝ) ^ Δ = (4 : ℝ) ^ Δ * (5 : ℝ) ^ Δ by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
      field_simp [hC₂_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) Δ).ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 5) Δ).ne']
    exact le_of_mul_le_mul_left (halg ▸ hreal) (by positivity : (0 : ℝ) < (5 : ℝ) ^ Δ * C₂)
  have hsum_children_lb : roundWeightLb δ c₁ c₂ * r_L ^ Δ ≤ (children.map (·.2.2)).sum := by
    have hsum_single_lb : ∀ u ∈ G,
        (C₁ / ((40 : ℝ) ^ Δ * C₂)) * (∏ j : Fin d, (R u.1 j) ^ δ j) ≤
          ((childList u).map (·.2.2)).sum := fun u hu ↦ by
      have hlb : (C₁ / ((10 : ℝ) ^ Δ * C₂)) *
          ((∏ j : Fin d, (R' u.1 j) ^ δ j) / (δ_m u.1) ^ Δ) * wOf u.1 ≤
          ((childList u).map (·.2.2)).sum := (hsingle_props u hu).1
      have hr0 := (hG_props u hu).2.2.2.1
      have hδ_pos : 0 < δ_m u.1 := Real.rpow_pos_of_pos hr0 _
      have hpR' : (∏ j : Fin d, (R' u.1 j) ^ δ j) ≠ 0 :=
        (Finset.prod_pos fun j _ ↦ Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hr0 _) _).ne'
      refine (le_of_eq ?_).trans hlb
      dsimp only [wOf]
      rw [show (40 : ℝ) ^ Δ = (10 : ℝ) ^ Δ * (4 : ℝ) ^ Δ by
          rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num,
        Real.inv_rpow (by norm_num)]
      field_simp [hC₂_pos.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) Δ).ne',
        (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) Δ).ne',
        (Real.rpow_pos_of_pos hδ_pos Δ).ne', hpR']
    have hgen : ∀ l : List (ℕ × (∀ j, E j)),
        (∀ u ∈ l, (C₁ / ((40 : ℝ) ^ Δ * C₂)) * (∏ j : Fin d, (R u.1 j) ^ δ j) ≤
          ((childList u).map (·.2.2)).sum) →
        (C₁ / ((40 : ℝ) ^ Δ * C₂)) * (l.map fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j).sum ≤
          ((l.flatMap childList).map (·.2.2)).sum := by
      intro l; induction l with
      | nil => simp
      | cons a rest ih =>
        intro hl; simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append,
          List.sum_append, mul_add]
        exact add_le_add (hl a (List.mem_cons_self ..))
          (ih fun u hu ↦ hl u (List.mem_cons_of_mem _ hu))
    calc roundWeightLb δ c₁ c₂ * r_L ^ Δ
        = (C₁ / ((40 : ℝ) ^ Δ * C₂)) * ((C₁ / (2 * (20 : ℝ) ^ Δ * C₂)) * r_L ^ Δ) := by
          dsimp only [roundWeightLb, C₁, C₂, Δ]
          rw [show (800 : ℝ) ^ (∑ j : Fin d, δ j) =
              (40 : ℝ) ^ (∑ j : Fin d, δ j) * (20 : ℝ) ^ (∑ j : Fin d, δ j) by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num]
          field_simp [hC₂_pos.ne',
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 40) (∑ j, δ j)).ne',
            (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 20) (∑ j, δ j)).ne']
      _ ≤ (children.map (·.2.2)).sum :=
          (mul_le_mul_of_nonneg_left hvol_G_lb (by positivity)).trans (hgen G hsum_single_lb)
  have hvol_shrunk_le :
      (prodMeasure μ) (⋃ u ∈ G, closedProdRect u.2 (fun j ↦ 2 * R' u.1 j)) ≤
        ENNReal.ofReal η_vol := by
    have hdisj_sum_le1 : C₁ * (G.map fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j).sum ≤ 1 := by
      have hmeas_le := measure_biUnion_list_ge_of_pairwiseDisjoint (prodMeasure μ)
        (fun u ↦ closedProdRect u.2 (R u.1)) (fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j) C₁
        hC₁_pos.le G hG_pw fun u huG ↦ by
          refine ⟨measurableSet_closedProdRect _ _,
            Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hR_pos_all u.1 j).le _, ?_⟩
          obtain ⟨_, hyJ, _, _, _, _, hR_le, _, _⟩ := hG_props u huG
          exact (closedProdRect_measure_bounds hreg hcompl u.2 (hJ_X u.1 u.2 hyJ) (R u.1)
            (hR_pos_all u.1) fun j ↦ (ENNReal.ofReal_le_ofReal (by
              linarith [(hR_le j).trans (min_le_right _ _)])).trans_lt (h10r_reg j)).1
      exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp
        ((hmeas_le.trans (prob_le_one (μ := prodMeasure μ))).trans_eq ENNReal.ofReal_one.symm)
    have hsh_le := measure_biUnion_list_le (prodMeasure μ)
      (fun u ↦ closedProdRect u.2 (fun j ↦ 2 * R' u.1 j))
      (fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j) (C₁ * η_vol) (by positivity) G fun u huG ↦ by
        refine ⟨Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hR_pos_all u.1 j).le _, ?_⟩
        obtain ⟨_, hyJ, _, hr0, hr1, _, hR_le, _, hvol_u⟩ := hG_props u huG
        have hb := (closedProdRect_measure_bounds hreg hcompl u.2 (hJ_X u.1 u.2 hyJ)
          (fun j ↦ 2 * R' u.1 j) (fun j ↦ mul_pos zero_lt_two (Real.rpow_pos_of_pos hr0 _))
          fun j ↦ (ENNReal.ofReal_le_ofReal (by
            have h1 : R' u.1 j ≤ R u.1 j :=
              Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (le_add_of_nonneg_right (ht j))
            linarith [(hR_le j).trans (min_le_right _ _)])).trans_lt (h10r_reg j)).2
        refine hb.trans (ENNReal.ofReal_le_ofReal ?_)
        have h2p : ∏ j : Fin d, (2 * R' u.1 j) ^ δ j =
            (2 : ℝ) ^ Δ * (∏ j : Fin d, (R u.1 j) ^ δ j) *
              (r u.1) ^ (∑ j : Fin d, δ j * t j) := by
          have hR'split : ∀ j : Fin d, (2 * R' u.1 j) ^ δ j =
              (2 : ℝ) ^ δ j * (R u.1 j) ^ δ j * (r u.1) ^ (δ j * t j) := fun j ↦ by
            dsimp only [R, R']
            rw [Real.mul_rpow zero_le_two (Real.rpow_pos_of_pos hr0 _).le,
              Real.rpow_add hr0, Real.mul_rpow (Real.rpow_pos_of_pos hr0 _).le
                (Real.rpow_pos_of_pos hr0 _).le,
              ← Real.rpow_mul hr0.le (t j) (δ j), mul_comm (t j) (δ j), mul_assoc]
          simp only [hR'split, Finset.prod_mul_distrib,
            ← Real.rpow_sum_of_pos zero_lt_two, ← Real.rpow_sum_of_pos hr0]; rfl
        have hprod : C₂ * ∏ j : Fin d, (2 * R' u.1 j) ^ δ j =
            (C₁ * ∏ j : Fin d, (R u.1 j) ^ δ j) *
              (((2 : ℝ) ^ Δ * C₂ / C₁) * (r u.1) ^ (∑ j : Fin d, δ j * t j)) := by
          dsimp only [C₂]; rw [h2p]; field_simp [hC₁_pos.ne']
        rw [hprod, show (C₁ * η_vol) * ∏ j : Fin d, (R u.1 j) ^ δ j =
            (C₁ * ∏ j : Fin d, (R u.1 j) ^ δ j) * η_vol by ring]
        exact mul_le_mul_of_nonneg_left hvol_u
          (mul_nonneg hC₁_pos.le
            (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hR_pos_all u.1 j).le _))
    refine hsh_le.trans (ENNReal.ofReal_le_ofReal ?_)
    calc (C₁ * η_vol) * (G.map fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j).sum
        = η_vol * (C₁ * (G.map fun u ↦ ∏ j : Fin d, (R u.1 j) ^ δ j).sum) := by ring
      _ ≤ η_vol * 1 := mul_le_mul_of_nonneg_left hdisj_sum_le1 hη_vol.le
      _ = η_vol := mul_one _
  have hG_nodup : G.Nodup :=
    hG_pw.imp fun {u₁ _} hdisj h_eq ↦ by
      subst h_eq
      have hself : u₁.2 ∈ closedProdRect u₁.2 (R u₁.1) :=
        mem_closedProdRect_iff.mpr fun j ↦ by simp [(hR_pos_all _ j).le]
      exact Set.disjoint_left.mp hdisj hself hself
  have hch_mem : ∀ b ∈ children, b.1 ∈ prodSet X ∧ 0 < b.2.1 ∧ δ_min / 4 ≤ b.2.1 ∧
      b.2.1 ≤ r_L / 4 ∧ 0 < b.2.2 ∧ b.2.2 ≤ b.2.1 ^ weightedWangWuDim δ a t ∧
      ∃ u ∈ G,
        Metric.closedBall b.1 (3 * b.2.1) ⊆ prodRect u.2 (R' u.1) ∧
        (∀ j, dist (b.1 j) (u.2 j) ≤ R' u.1 j / 5) := by
    intro b hb
    rcases List.mem_flatMap.mp hb with ⟨u, huG, hbu⟩
    obtain ⟨_, _, _, hr0, hr1, _, hR_le, _, _⟩ := hG_props u huG
    obtain ⟨hb_X, hbu_w, hbu_r, hbu_sub, hbu_dist⟩ := (hsingle_props u huG).2.2.1 b hbu
    have hδ_pos : 0 < δ_m u.1 := Real.rpow_pos_of_pos hr0 _
    have hδ_le_R : δ_m u.1 ≤ R u.1 ⟨0, hd⟩ :=
      (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le
        (Finset.le_sup' (fun j ↦ a j + t j) (Finset.mem_univ ⟨0, hd⟩))).trans
        (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le (le_add_of_nonneg_right (ht ⟨0, hd⟩)))
    have hR_le8 : R u.1 ⟨0, hd⟩ ≤ r_L / 8 := (hR_le ⟨0, hd⟩).trans (min_le_left _ _)
    exact ⟨hb_X, hbu_r ▸ div_pos hδ_pos (by norm_num),
      hbu_r ▸ div_le_div_of_nonneg_right (hδ_min_le u huG) (by norm_num), by linarith,
      by rw [hbu_w]; dsimp only [wOf]; positivity,
      by rw [hbu_w, hbu_r]; exact weightedWangWu_u_le_rpow hd hδ ha ht hr0 hr1,
      u, huG, hbu_sub, hbu_dist⟩
  have hch_pw : children.Pairwise (fun b₁ b₂ ↦
      Disjoint (Metric.closedBall b₁.1 (3 * b₁.2.1)) (Metric.closedBall b₂.1 (3 * b₂.2.1))) := by
    dsimp only [children]; rw [List.pairwise_flatMap]
    refine ⟨fun u hu ↦ (hsingle_props u hu).2.2.2.1,
      hG_pw.imp_of_mem fun {u₁ u₂} hu₁ hu₂ hdisj b₁ hb₁ b₂ hb₂ ↦ ?_⟩
    obtain ⟨_, _, _, hr0₁, hr1₁, _, _, _, _⟩ := hG_props u₁ hu₁
    obtain ⟨_, _, _, hr0₂, hr1₂, _, _, _, _⟩ := hG_props u₂ hu₂
    obtain ⟨_, _, _, hsub₁, _⟩ := (hsingle_props u₁ hu₁).2.2.1 b₁ hb₁
    obtain ⟨_, _, _, hsub₂, _⟩ := (hsingle_props u₂ hu₂).2.2.1 b₂ hb₂
    exact hdisj.mono
      (fun x hx ↦ mem_closedProdRect_iff.mpr fun j ↦ ((mem_prodRect_iff.mp (hsub₁ hx) j).le).trans
        (Real.rpow_le_rpow_of_exponent_ge hr0₁ hr1₁.le (le_add_of_nonneg_right (ht j))))
      (fun x hx ↦ mem_closedProdRect_iff.mpr fun j ↦ ((mem_prodRect_iff.mp (hsub₂ hx) j).le).trans
        (Real.rpow_le_rpow_of_exponent_ge hr0₂ hr1₂.le (le_add_of_nonneg_right (ht j))))
  obtain ⟨hch_bd_s, hch_bd_d⟩ := multiRectRound_meet_bounds hd hreg hcompl hcompl_prod h10r_reg
    hδ ha ht hG_nodup hG_pw (fun u hu ↦ ⟨(hG_props u hu).2.2.2.1, (hG_props u hu).2.2.2.2.1⟩)
    (fun b hb ↦ ⟨(hch_mem b hb).1, (hch_mem b hb).2.1⟩)
    fun u hu ↦ ⟨(hsingle_props u hu).2.1,
      fun b hb ↦ ⟨((hsingle_props u hu).2.2.1 b hb).1, ((hsingle_props u hu).2.2.1 b hb).2.1,
        ((hsingle_props u hu).2.2.1 b hb).2.2.1, ((hsingle_props u hu).2.2.1 b hb).2.2.2.2⟩,
      (hsingle_props u hu).2.2.2.2⟩
  refine ⟨⟨G, k_max, δ_min, children⟩,
    ⟨hG_ne, hk_max_ge, hδ_min_pos, hδ_min_le,
      fun u hu ↦ ⟨(hG_props u hu).1, (hG_props u hu).2.2.2.1, (hG_props u hu).2.2.2.2.1,
        (hG_props u hu).2.2.2.2.2.2.1, (hG_props u hu).2.1,
        hJ_X u.1 u.2 (hG_props u hu).2.1, (hG_props u hu).2.2.2.2.2.2.2.1⟩,
      hG_pw, hsum_children_lb, hch_mem, hch_pw, hch_bd_s, hch_bd_d⟩,
    fun u hu ↦ (hG_props u hu).2.2.1,
    fun u hu ↦ (hG_props u hu).2.2.2.2.2.1,
    hvol_shrunk_le⟩

end WangWuSingleRound

end Papers.arxiv_2502_09807
