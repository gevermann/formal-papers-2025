module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Soobin Choi, Valentina Cepeda, Andres Gomez, and Shaoning Han, "Rank-one convexification for
quadratic optimization problems with step function penalties", arXiv:2504.16330 (v1),
https://arxiv.org/abs/2504.16330. Original paper copyright (c) 2025 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2504_16330/README.md. -/

public import Papers.arxiv_2504_16330.IndicatorHull

/-!
# Closed Convex Hulls for Two-Sided Rank-One Quadratic Sets with Step Penalties

This module characterizes the closure of the convex hull for two-sided sign-indicator rank-one
quadratic epigraph sets (`rankOneSet d`), together with closedness, convexity, and second-order
cone (SOCP) representations.

## Main declarations

* `Papers.arxiv_2504_16330.isClosed_rankOneRelaxPos`,
  `Papers.arxiv_2504_16330.convex_rankOneRelaxPos`,
  `Papers.arxiv_2504_16330.isClosed_rankOneHullSet`,
  `Papers.arxiv_2504_16330.convex_rankOneHullSet`:
  closedness and convexity of the two-sided candidate hull sets.
* `Papers.arxiv_2504_16330.mem_rankOneRelaxPos_iff_socp`:
  extended SOCP reformulation of `rankOneRelaxPos d`.
* `Papers.arxiv_2504_16330.rankOneSet_subset_rankOneRelaxPos`:
  validity of `rankOneRelaxPos d` for `rankOneSet d` when `0 ≤ d`.
* `Papers.arxiv_2504_16330.closure_convexHull_rankOneSet_of_pos`:
  closed convex hull of `rankOneSet d` for strictly positive `d`.
* `Papers.arxiv_2504_16330.closure_convexHull_rankOneSet`:
  closed convex hull of `rankOneSet d` for arbitrary `d`.
* `Papers.arxiv_2504_16330.closure_convexHull_rankOneSet_dim_one`:
  specialization to `Fin 1` with `d = 1`.

## Source correspondence

Corresponds to `arXiv:2504.16330v1` (`main.tex`), Section 4:
* `prop:valid` and SOCP representation (`eq:socp_rep`):
  `rankOneSet_subset_rankOneRelaxPos`, `mem_rankOneRelaxPos_iff_socp`.
* `propo:rank1`: `closure_convexHull_rankOneSet_of_pos`.
* `theo:hullGen`: `closure_convexHull_rankOneSet`.
* `rem:1dim`: `closure_convexHull_rankOneSet_dim_one`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Set Filter Topology
open scoped BigOperators ENNReal

namespace Papers.arxiv_2504_16330

/-! ### Algebraic, splitting, and hull helpers -/

private lemma posPart_combo_le {a b u₁ u₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    posPart (a * u₁ + b * u₂) ≤ a * posPart u₁ + b * posPart u₂ := by
  simp only [posPart_def, max_le_iff]
  refine ⟨?_, add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _))⟩
  linarith [mul_le_mul_of_nonneg_left (le_max_left u₁ 0) ha,
    mul_le_mul_of_nonneg_left (le_max_left u₂ 0) hb]

private lemma negPart_combo_le_neg {a b u₁ u₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    -negPart (a * u₁ + b * u₂) ≤ a * (-negPart u₁) + b * (-negPart u₂) := by
  have h : -negPart (a * u₁ + b * u₂) = posPart (a * (-u₁) + b * (-u₂)) := by
    rw [← posPart_neg]; ring_nf
  rw [h, ← posPart_neg u₁, ← posPart_neg u₂]
  exact posPart_combo_le ha hb

/-- Shared closedness criterion for rank-one perspective hull sets parameterized by continuous
denominator functions `r₁` and `r₂`. -/
lemma isClosed_hullSet_helper {n : Type*} [Fintype n] (d : n → ℝ)
    (S : Set ((n → ℝ) × (n → ℝ) × ℝ)) {r₁ r₂ : (n → ℝ) → ℝ}
    (hr₁ : Continuous r₁) (hr₂ : Continuous r₂)
    (hS : ∀ x z t, (x, z, t) ∈ S ↔ InUnitBox z ∧ 0 ≤ t ∧
      posPart (dotProduct d x) ^ 2 ≤ t * r₁ z ∧ negPart (dotProduct d x) ^ 2 ≤ t * r₂ z) :
    IsClosed S := by
  have heq : S = {p : (n → ℝ) × (n → ℝ) × ℝ | InUnitBox p.2.1} ∩
      {p : (n → ℝ) × (n → ℝ) × ℝ | 0 ≤ p.2.2} ∩
      {p : (n → ℝ) × (n → ℝ) × ℝ | posPart (dotProduct d p.1) ^ 2 ≤ p.2.2 * r₁ p.2.1} ∩
      {p : (n → ℝ) × (n → ℝ) × ℝ | negPart (dotProduct d p.1) ^ 2 ≤ p.2.2 * r₂ p.2.1} := by
    ext ⟨x, z, t⟩; rw [hS]; simp [and_assoc]
  rw [heq]
  have hcont_dot : Continuous (fun p : (n → ℝ) × (n → ℝ) × ℝ ↦ dotProduct d p.1) := by
    simp only [dotProduct]; fun_prop
  have hcont_pos : Continuous (fun p : (n → ℝ) × (n → ℝ) × ℝ ↦ posPart (dotProduct d p.1) ^ 2) := by
    simp only [posPart_def]; fun_prop
  have hcont_neg : Continuous (fun p : (n → ℝ) × (n → ℝ) × ℝ ↦ negPart (dotProduct d p.1) ^ 2) := by
    simp only [negPart_def]; fun_prop
  refine (((isClosed_inUnitBox.preimage (continuous_fst.comp continuous_snd)).inter
    (isClosed_le continuous_const (continuous_snd.comp continuous_snd))).inter
    (isClosed_le hcont_pos (continuous_snd.snd.mul (hr₁.comp continuous_snd.fst)))).inter
    (isClosed_le hcont_neg (continuous_snd.snd.mul (hr₂.comp continuous_snd.fst)))

/-- Shared convexity criterion for rank-one perspective hull sets parameterized by affine
nonnegative functions `L₁` and `L₂` capped at `1`. -/
lemma convex_hullSet_helper {n : Type*} [Fintype n] (d : n → ℝ)
    (S : Set ((n → ℝ) × (n → ℝ) × ℝ)) (L₁ L₂ : (n → ℝ) → ℝ)
    (hL₁_nn : ∀ z, InUnitBox z → 0 ≤ L₁ z) (hL₂_nn : ∀ z, InUnitBox z → 0 ≤ L₂ z)
    (hL₁_aff : ∀ z₁ z₂ a b, a + b = 1 → L₁ (a • z₁ + b • z₂) = a * L₁ z₁ + b * L₁ z₂)
    (hL₂_aff : ∀ z₁ z₂ a b, a + b = 1 → L₂ (a • z₁ + b • z₂) = a * L₂ z₁ + b * L₂ z₂)
    (hS : ∀ x z t, (x, z, t) ∈ S ↔ InUnitBox z ∧ 0 ≤ t ∧
      posPart (dotProduct d x) ^ 2 ≤ t * min 1 (L₁ z) ∧
      negPart (dotProduct d x) ^ 2 ≤ t * min 1 (L₂ z)) :
    Convex ℝ S := by
  rintro ⟨x₁, z₁, t₁⟩ h₁ ⟨x₂, z₂, t₂⟩ h₂ a b ha hb hab
  rw [hS] at h₁ h₂
  rcases h₁ with ⟨hz₁, ht₁, hp₁, hn₁⟩
  rcases h₂ with ⟨hz₂, ht₂, hp₂, hn₂⟩
  change (a • x₁ + b • x₂, a • z₁ + b • z₂, a * t₁ + b * t₂) ∈ S
  rw [hS]
  have ht : 0 ≤ a * t₁ + b * t₂ := add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)
  have hdot : dotProduct d (a • x₁ + b • x₂) = a * dotProduct d x₁ + b * dotProduct d x₂ := by
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨inUnitBox_convex hz₁ hz₂ ha hb hab, ht, ?_, ?_⟩
  · have hpos_le : posPart (dotProduct d (a • x₁ + b • x₂)) ≤
        a * posPart (dotProduct d x₁) + b * posPart (dotProduct d x₂) := by
      rw [hdot]; exact posPart_combo_le ha hb
    have hsq : posPart (dotProduct d (a • x₁ + b • x₂)) ^ 2 ≤
        (a * posPart (dotProduct d x₁) + b * posPart (dotProduct d x₂)) ^ 2 :=
      pow_le_pow_left₀ (posPart_nonneg _) hpos_le 2
    have hcombo := combo_sq_le_mul ha hb ht₁ ht₂
      (le_min zero_le_one (hL₁_nn z₁ hz₁)) (le_min zero_le_one (hL₁_nn z₂ hz₂)) hp₁ hp₂
    rw [hL₁_aff z₁ z₂ a b hab]
    exact hsq.trans (hcombo.trans (mul_le_mul_of_nonneg_left (combo_min_one_le ha hb hab) ht))
  · have hneg_le : -negPart (dotProduct d (a • x₁ + b • x₂)) ≤
        a * (-negPart (dotProduct d x₁)) + b * (-negPart (dotProduct d x₂)) := by
      rw [hdot]; exact negPart_combo_le_neg ha hb
    have hsq : negPart (dotProduct d (a • x₁ + b • x₂)) ^ 2 ≤
        (a * (-negPart (dotProduct d x₁)) + b * (-negPart (dotProduct d x₂))) ^ 2 := by
      simpa [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr (negPart_nonpos _)) hneg_le 2
    have hn1' : (-negPart (dotProduct d x₁)) ^ 2 ≤ t₁ * min 1 (L₂ z₁) := by
      simpa [neg_sq] using hn₁
    have hn2' : (-negPart (dotProduct d x₂)) ^ 2 ≤ t₂ * min 1 (L₂ z₂) := by
      simpa [neg_sq] using hn₂
    have hcombo := combo_sq_le_mul ha hb ht₁ ht₂
      (le_min zero_le_one (hL₂_nn z₁ hz₁)) (le_min zero_le_one (hL₂_nn z₂ hz₂)) hn1' hn2'
    rw [hL₂_aff z₁ z₂ a b hab]
    exact hsq.trans (hcombo.trans (mul_le_mul_of_nonneg_left (combo_min_one_le ha hb hab) ht))

/-- Continuous linear map reassembling coordinates partitioned by a decidable predicate `P`. -/
noncomputable def splitCombineMap {n : Type*} (P : n → Prop) [DecidablePred P] :
    (({i : n // P i} → ℝ) × ({i : n // P i} → ℝ) × ℝ) ×
        (({i : n // ¬ P i} → ℝ) × ({i : n // ¬ P i} → ℝ)) →L[ℝ]
      ((n → ℝ) × (n → ℝ) × ℝ) :=
  { toFun := fun q ↦
      (fun i ↦ if h : P i then q.1.1 ⟨i, h⟩ else q.2.1 ⟨i, h⟩,
       fun i ↦ if h : P i then q.1.2.1 ⟨i, h⟩ else q.2.2 ⟨i, h⟩, q.1.2.2)
    map_add' := fun _ _ ↦ Prod.ext (funext fun i ↦ by
        simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> rfl)
      (Prod.ext (funext fun i ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> rfl) rfl)
    map_smul' := fun _ _ ↦ Prod.ext (funext fun i ↦ by
        simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> rfl)
      (Prod.ext (funext fun i ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> rfl) rfl)
    cont := by
      refine Continuous.prodMk ?_ (Continuous.prodMk ?_
        ((continuous_snd.comp continuous_snd).comp continuous_fst)) <;>
        refine continuous_pi fun i ↦ ?_ <;> split_ifs with h <;> fun_prop }

/-- Evaluation of `splitCombineMap` on a partitioned pair. -/
@[simp]
lemma splitCombineMap_apply {n : Type*} (P : n → Prop) [DecidablePred P] (q) :
    splitCombineMap P q =
      (fun i ↦ if h : P i then q.1.1 ⟨i, h⟩ else q.2.1 ⟨i, h⟩,
       fun i ↦ if h : P i then q.1.2.1 ⟨i, h⟩ else q.2.2 ⟨i, h⟩, q.1.2.2) := rfl

/-- Restricts `dotProduct d x` to the strictly positive coordinates of a nonnegative `d`. -/
lemma split_nonneg_dot_eq {n : Type*} [Fintype n] {d : n → ℝ} (hd : ∀ i, 0 ≤ d i)
    (x : n → ℝ) :
    dotProduct d x = dotProduct (fun i : {i : n // 0 < d i} ↦ d i.1) (fun i ↦ x i.1) := by
  classical
  have hsplit : ∑ i : n, d i * x i =
      (∑ i : {i : n // 0 < d i}, d i.1 * x i.1) +
        ∑ i : {i : n // ¬ 0 < d i}, d i.1 * x i.1 :=
    (Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < d i) (fun i ↦ d i * x i)).symm
  have hzero : ∑ i : {i : n // ¬ 0 < d i}, d i.1 * x i.1 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [le_antisymm (not_lt.mp i.2) (hd i.1)]
  simpa [dotProduct, hzero] using hsplit

/-- Transfers closed-convex-hull membership across positive-support and zero-support factors. -/
lemma split_nonneg_mem_closure {n : Type*} (d : n → ℝ)
    [DecidablePred fun i ↦ 0 < d i] (S_full : Set ((n → ℝ) × (n → ℝ) × ℝ))
    (S_pos : Set (({i : n // 0 < d i} → ℝ) × ({i : n // 0 < d i} → ℝ) × ℝ))
    (S_zero : Set (({i : n // ¬ 0 < d i} → ℝ) × ({i : n // ¬ 0 < d i} → ℝ)))
    (himg : ⇑(splitCombineMap (fun i ↦ 0 < d i)) '' (S_pos ×ˢ S_zero) ⊆ S_full)
    {x z : n → ℝ} {t : ℝ}
    (hxS : (fun i : {i : n // 0 < d i} ↦ x i.1, fun i ↦ z i.1, t) ∈ closure (convexHull ℝ S_pos))
    (hxT : (fun i : {i : n // ¬ 0 < d i} ↦ x i.1, fun i ↦ z i.1) ∈
      closure (convexHull ℝ S_zero)) :
    (x, z, t) ∈ closure (convexHull ℝ S_full) := by
  let comb := splitCombineMap (fun i ↦ 0 < d i)
  have hprod : ((fun i : {i : n // 0 < d i} ↦ x i.1, fun i ↦ z i.1, t),
      (fun i : {i : n // ¬ 0 < d i} ↦ x i.1, fun i ↦ z i.1)) ∈
      closure (convexHull ℝ (S_pos ×ˢ S_zero)) := by
    rw [convexHull_prod, closure_prod_eq]; exact ⟨hxS, hxT⟩
  have hcomb_eq : comb ((fun i : {i : n // 0 < d i} ↦ x i.1, fun i ↦ z i.1, t),
      (fun i : {i : n // ¬ 0 < d i} ↦ x i.1, fun i ↦ z i.1)) = (x, z, t) := by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl) <;>
      by_cases h : 0 < d i <;> simp [comb]
  rw [← hcomb_eq]
  have himg_conv : ⇑comb '' convexHull ℝ (S_pos ×ˢ S_zero) =
      convexHull ℝ (⇑comb '' (S_pos ×ˢ S_zero)) :=
    comb.toLinearMap.toAffineMap.image_convexHull _
  refine closure_mono (convexHull_mono himg) ?_
  rw [← himg_conv]
  exact image_closure_subset_closure_image comb.continuous ⟨_, hprod, rfl⟩

/-! ### Closedness, convexity, and SOCP representations -/

private lemma mem_rankOneRelaxPos_iff_ineqs {n : Type*} [Fintype n] (d : n → ℝ)
    {x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ rankOneRelaxPos d ↔ InUnitBox z ∧ 0 ≤ t ∧
      posPart (dotProduct d x) ^ 2 ≤ t * min 1 (∑ i, z i) ∧
      negPart (dotProduct d x) ^ 2 ≤ t * min 1 (∑ i, (1 - z i)) := by
  rw [mem_rankOneRelaxPos]
  exact and_congr_right fun hz ↦ quadDiv_posPart_add_negPart_le_coe_iff _
    (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz i).1))
    (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2)) t

private lemma mem_rankOneHullSet_iff_ineqs {n : Type*} [Fintype n] (d : n → ℝ)
    {x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ rankOneHullSet d ↔ InUnitBox z ∧ 0 ≤ t ∧
      posPart (dotProduct d x) ^ 2 ≤
        t * min 1 ((∑ i ∈ posSupp d, z i) + ∑ i ∈ negSupp d, (1 - z i)) ∧
      negPart (dotProduct d x) ^ 2 ≤
        t * min 1 ((∑ i ∈ negSupp d, z i) + ∑ i ∈ posSupp d, (1 - z i)) := by
  rw [mem_rankOneHullSet]
  exact and_congr_right fun hz ↦ quadDiv_posPart_add_negPart_le_coe_iff _
    (le_min zero_le_one (add_nonneg (Finset.sum_nonneg fun i _ ↦ (hz i).1)
      (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2)))
    (le_min zero_le_one (add_nonneg (Finset.sum_nonneg fun i _ ↦ (hz i).1)
      (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2))) t

/-- The continuous relaxation `rankOneRelaxPos d` is closed. -/
theorem isClosed_rankOneRelaxPos {n : Type*} [Fintype n] (d : n → ℝ) :
    IsClosed (rankOneRelaxPos d) :=
  isClosed_hullSet_helper d _ (by fun_prop) (by fun_prop)
    (fun _ _ _ ↦ mem_rankOneRelaxPos_iff_ineqs d)

/-- The continuous relaxation `rankOneRelaxPos d` is convex. -/
theorem convex_rankOneRelaxPos {n : Type*} [Fintype n] (d : n → ℝ) :
    Convex ℝ (rankOneRelaxPos d) :=
  convex_hullSet_helper d _ (fun z ↦ ∑ i, z i) (fun z ↦ ∑ i, (1 - z i))
    (fun z hz ↦ Finset.sum_nonneg fun i _ ↦ (hz i).1)
    (fun z hz ↦ Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2)
    (fun _ _ _ _ _ ↦ by simp [Finset.sum_add_distrib, Finset.mul_sum])
    (fun z₁ z₂ a b hab ↦ by
      have hid : ∀ i, 1 - (a * z₁ i + b * z₂ i) = a * (1 - z₁ i) + b * (1 - z₂ i) := fun i ↦ by
        calc 1 - (a * z₁ i + b * z₂ i) = (a + b) - (a * z₁ i + b * z₂ i) := by rw [hab]
          _ = a * (1 - z₁ i) + b * (1 - z₂ i) := by ring
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum])
    (fun _ _ _ ↦ mem_rankOneRelaxPos_iff_ineqs d)

/-- The general rank-one convex hull candidate `rankOneHullSet d` is closed. -/
theorem isClosed_rankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    IsClosed (rankOneHullSet d) :=
  isClosed_hullSet_helper d _ (by fun_prop) (by fun_prop)
    (fun _ _ _ ↦ mem_rankOneHullSet_iff_ineqs d)

/-- The general rank-one convex hull candidate `rankOneHullSet d` is convex. -/
theorem convex_rankOneHullSet {n : Type*} [Fintype n] (d : n → ℝ) :
    Convex ℝ (rankOneHullSet d) := by
  have haff : ∀ S T : Finset n, ∀ z₁ z₂ : n → ℝ, ∀ a b : ℝ, a + b = 1 →
      (∑ i ∈ S, (a • z₁ + b • z₂) i) + ∑ i ∈ T, (1 - (a • z₁ + b • z₂) i) =
        a * ((∑ i ∈ S, z₁ i) + ∑ i ∈ T, (1 - z₁ i)) +
          b * ((∑ i ∈ S, z₂ i) + ∑ i ∈ T, (1 - z₂ i)) := fun S T z₁ z₂ a b hab ↦ by
    have hid : ∀ i, 1 - (a * z₁ i + b * z₂ i) = a * (1 - z₁ i) + b * (1 - z₂ i) := fun i ↦ by
      calc 1 - (a * z₁ i + b * z₂ i) = (a + b) - (a * z₁ i + b * z₂ i) := by rw [hab]
        _ = a * (1 - z₁ i) + b * (1 - z₂ i) := by ring
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simp_rw [hid, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  exact convex_hullSet_helper d _
    (fun z ↦ (∑ i ∈ posSupp d, z i) + ∑ i ∈ negSupp d, (1 - z i))
    (fun z ↦ (∑ i ∈ negSupp d, z i) + ∑ i ∈ posSupp d, (1 - z i))
    (fun z hz ↦ add_nonneg (Finset.sum_nonneg fun i _ ↦ (hz i).1)
      (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2))
    (fun z hz ↦ add_nonneg (Finset.sum_nonneg fun i _ ↦ (hz i).1)
      (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2))
    (haff (posSupp d) (negSupp d)) (haff (negSupp d) (posSupp d))
    (fun _ _ _ ↦ mem_rankOneHullSet_iff_ineqs d)

/-- Extended rotated second-order cone reformulation of `rankOneRelaxPos d`. -/
theorem mem_rankOneRelaxPos_iff_socp {n : Type*} [Fintype n] {d x z : n → ℝ} {t : ℝ} :
    (x, z, t) ∈ rankOneRelaxPos d ↔
      ∃ wPos wNeg rPos rNeg : ℝ,
        dotProduct d x = wPos + wNeg ∧ 0 ≤ wPos ∧ wNeg ≤ 0 ∧ 0 ≤ t ∧
          wPos ^ 2 ≤ t * rPos ∧ wNeg ^ 2 ≤ t * rNeg ∧
          0 ≤ rPos ∧ rPos ≤ 1 ∧ rPos ≤ ∑ i, z i ∧
          0 ≤ rNeg ∧ rNeg ≤ 1 ∧ rNeg ≤ ∑ i, (1 - z i) ∧ InUnitBox z := by
  rw [mem_rankOneRelaxPos_iff_ineqs]
  constructor
  · rintro ⟨hz, ht, hpos, hneg⟩
    exact ⟨posPart (dotProduct d x), negPart (dotProduct d x),
      min 1 (∑ i, z i), min 1 (∑ i, (1 - z i)),
      (posPart_add_negPart _).symm, posPart_nonneg _, negPart_nonpos _, ht, hpos, hneg,
      le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz i).1), min_le_left _ _, min_le_right _ _,
      le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz i).2),
      min_le_left _ _, min_le_right _ _, hz⟩
  · rintro ⟨wPos, wNeg, rPos, rNeg, hsum, hwPos, hwNeg, ht, hsqPos, hsqNeg,
      -, hrPos1, hrPosSum, -, hrNeg1, hrNegSum, hz⟩
    refine ⟨hz, ht, ?_, ?_⟩
    · have hpos_le : posPart (dotProduct d x) ≤ wPos := by
        rw [posPart_def, max_le_iff]; exact ⟨by linarith, hwPos⟩
      exact (pow_le_pow_left₀ (posPart_nonneg _) hpos_le 2).trans
        (hsqPos.trans (mul_le_mul_of_nonneg_left (le_min hrPos1 hrPosSum) ht))
    · have hneg_le : -negPart (dotProduct d x) ≤ -wNeg := by
        rw [negPart_def]; exact neg_le_neg (le_min (by linarith) hwNeg)
      have hsq : negPart (dotProduct d x) ^ 2 ≤ wNeg ^ 2 := by
        simpa [neg_sq] using pow_le_pow_left₀ (neg_nonneg.mpr (negPart_nonpos _)) hneg_le 2
      exact hsq.trans (hsqNeg.trans (mul_le_mul_of_nonneg_left (le_min hrNeg1 hrNegSum) ht))

/-! ### Two-sided rank-one convexification -/

private lemma rankOneSet_subset_rankOneHullSet_of_nonneg {n : Type*} [Fintype n] {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    rankOneSet d ⊆ rankOneHullSet d := by
  rintro ⟨x, z, t⟩ hmem
  rw [mem_rankOneSet] at hmem; rcases hmem with ⟨hz, ht, hsign⟩
  rw [mem_rankOneHullSet_iff_ineqs]
  have hneg_empty : negSupp d = ∅ := negSupp_eq_empty_of_nonneg hd
  refine ⟨hz.inUnitBox, (sq_nonneg _).trans ht, ?_, ?_⟩
  · rw [hneg_empty, Finset.sum_empty, add_zero]
    rcases sum_binary_eq_zero_or_ge_one (posSupp d) hz with hz0 | hge1
    · have hdot_nonpos : dotProduct d x ≤ 0 := Finset.sum_nonpos fun i _ ↦ by
        by_cases hi : 0 < d i
        · exact mul_nonpos_of_nonneg_of_nonpos (hd i)
            (((signIndicator_iff_of_isBinary hz).mp hsign i).2 (hz0 i (mem_posSupp.mpr hi)))
        · simp [le_antisymm (not_lt.mp hi) (hd i)]
      rw [posPart_of_nonpos hdot_nonpos]
      simpa using mul_nonneg ((sq_nonneg _).trans ht)
        (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ (hz.inUnitBox i).1))
    · rw [min_eq_left hge1, mul_one]
      have hsq : posPart (dotProduct d x) ^ 2 ≤ (dotProduct d x) ^ 2 := by
        rw [← posPart_sq_add_negPart_sq (dotProduct d x)]
        exact le_add_of_nonneg_right (sq_nonneg _)
      exact hsq.trans ht
  · rw [hneg_empty, Finset.sum_empty, zero_add]
    have hbin1 : ∀ i, (1 - z i) = 0 ∨ (1 - z i) = 1 := fun i ↦ by
      rcases hz i with h | h <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)]
    rcases sum_binary_eq_zero_or_ge_one (posSupp d) hbin1 with hz1 | hge1
    · have hdot_nonneg : 0 ≤ dotProduct d x := Finset.sum_nonneg fun i _ ↦ by
        by_cases hi : 0 < d i
        · have hi1 : z i = 1 := by linarith [hz1 i (mem_posSupp.mpr hi)]
          exact mul_nonneg (hd i) (((signIndicator_iff_of_isBinary hz).mp hsign i).1 hi1)
        · simp [le_antisymm (not_lt.mp hi) (hd i)]
      rw [negPart_of_nonneg hdot_nonneg]
      simpa using mul_nonneg ((sq_nonneg _).trans ht)
        (le_min zero_le_one (Finset.sum_nonneg fun i _ ↦ sub_nonneg.mpr (hz.inUnitBox i).2))
    · rw [min_eq_left hge1, mul_one]
      have hsq : negPart (dotProduct d x) ^ 2 ≤ (dotProduct d x) ^ 2 := by
        rw [← posPart_sq_add_negPart_sq (dotProduct d x)]; exact le_add_of_nonneg_left (sq_nonneg _)
      exact hsq.trans ht

/-- When `d ≥ 0`, `rankOneRelaxPos d` is a valid relaxation of `rankOneSet d`. -/
theorem rankOneSet_subset_rankOneRelaxPos {n : Type*} [Fintype n] {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    rankOneSet d ⊆ rankOneRelaxPos d := by
  intro p hp
  have hmem := rankOneSet_subset_rankOneHullSet_of_nonneg hd hp
  rcases p with ⟨x, z, t⟩
  rw [mem_rankOneHullSet_iff_ineqs] at hmem; rw [mem_rankOneRelaxPos_iff_ineqs]
  have hneg_empty : negSupp d = ∅ := negSupp_eq_empty_of_nonneg hd
  simp only [hneg_empty, Finset.sum_empty, add_zero, zero_add] at hmem
  have h1 : min 1 (∑ i ∈ posSupp d, z i) ≤ min 1 (∑ i, z i) := min_le_min le_rfl
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hmem.1 i).1)
  have h2 : min 1 (∑ i ∈ posSupp d, (1 - z i)) ≤ min 1 (∑ i, (1 - z i)) := min_le_min le_rfl
    (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sub_nonneg.mpr (hmem.1 i).2)
  exact ⟨hmem.1, hmem.2.1, hmem.2.2.1.trans (mul_le_mul_of_nonneg_left h1 hmem.2.1),
    hmem.2.2.2.trans (mul_le_mul_of_nonneg_left h2 hmem.2.1)⟩

/-- Closed convex hull of `rankOneSet d` when every coordinate of `d` is strictly positive. -/
theorem closure_convexHull_rankOneSet_of_pos {n : Type*} [Fintype n] {d : n → ℝ}
    (hd : ∀ i, 0 < d i) :
    closure (convexHull ℝ (rankOneSet d)) = rankOneRelaxPos d := by
  classical
  refine eq_closure_convexHull_of_closed_convex_of_support
    (rankOneSet_subset_rankOneRelaxPos fun i ↦ (hd i).le)
    (isClosed_rankOneRelaxPos d) (convex_rankOneRelaxPos d) ?_
  intro f c hf ⟨x, z, t⟩ hp
  rw [mem_rankOneRelaxPos_iff_ineqs] at hp; rcases hp with ⟨hz, ht, hpos, hneg⟩
  have hred := support_linear_reduction (fun i ↦ (hd i).ne') (rankOneSet d)
    (fun s hs ↦ (mem_rankOneSet).mpr ⟨fun _ ↦ Or.inl rfl, by simpa using hs, fun _ ↦ by simp⟩)
    (fun u hu ↦ (mem_rankOneSet).mpr ⟨hu, by simp, fun _ ↦ by simp⟩)
    (fun i ↦ ⟨⟨Pi.single i 1, fun s hs ↦ (mem_rankOneSet).mpr
        ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk], le_rfl,
          fun k ↦ by by_cases hk : k = i <;> simp [hk, hs.le]⟩⟩,
      ⟨0, fun s hs ↦ (mem_rankOneSet).mpr
        ⟨fun _ ↦ Or.inl rfl, le_rfl, fun k ↦ by by_cases hk : k = i <;> simp [hk, hs.le]⟩⟩⟩)
    (fun i j hij ↦ ⟨Pi.single i 1, fun s hs ↦ (mem_rankOneSet).mpr
      ⟨fun k ↦ by by_cases hk : k = i <;> simp [hk],
        by simp [dotProduct_sub, dotProduct_smul, smul_eq_mul, (hd i).ne', (hd j).ne'],
        fun k ↦ by
          rcases eq_or_ne k i with rfl | hki
          · simp [hij, div_nonneg hs.le (hd k).le]
          · rcases eq_or_ne k j with rfl | hkj
            · simp [hij.symm, div_nonneg hs.le (hd k).le]
            · simp [hki, hkj]⟩⟩)
    f c hf
  rcases hred with hγ0 | ⟨γ, η, _, hmem', hback⟩
  · exact hγ0 x z t hz
  · let β' : n → ℝ := γ⁻¹ • fun i ↦ f (0, Pi.single i 1, 0)
    rcases le_total η 0 with hη_nonpos | hη_nonneg
    · have hstep := eta_perspective_step (fun i ↦ (hd i).ne') hmem'
        (fun u hu ↦ (mem_rankOneSet).mpr ⟨hu, by simp, fun _ ↦ by simp⟩)
        (fun j u hu hj1 ↦ (mem_rankOneSet).mpr ⟨hu,
          by simp [dotProduct_single, mul_div_cancel₀ _ (hd j).ne']; ring_nf; rfl,
          fun k ↦ by
            rcases eq_or_ne k j with rfl | hk
            · have hx_nn : 0 ≤ -η / 2 / d k := div_nonneg (by linarith) (hd k).le
              simp [hj1, hx_nn]
            · simp [hk]⟩) hz ht hpos
      have hneg_nn : 0 ≤ η * negPart (dotProduct d x) :=
        mul_nonneg_of_nonpos_of_nonpos hη_nonpos (negPart_nonpos _)
      have hsplit : dotProduct d x = posPart (dotProduct d x) + negPart (dotProduct d x) :=
        (posPart_add_negPart _).symm
      exact hback x z t (by rw [hsplit]; linarith)
    · let S' : Set ((n → ℝ) × (n → ℝ) × ℝ) :=
        {p | (p.1, (fun i ↦ 1 - p.2.1 i), p.2.2) ∈ rankOneSet d}
      have hmem_v : ∀ x' v' t', (x', v', t') ∈ S' →
          γ⁻¹ * c - ∑ i, β' i ≤ η * dotProduct d x' + dotProduct (-β') v' + t' := by
        intro x' v' t' hv'
        have hle := hmem' x' (fun i ↦ 1 - v' i) t' hv'
        have hβ_eq : dotProduct β' (fun i ↦ 1 - v' i) = ∑ i, β' i + dotProduct (-β') v' := by
          simp only [dotProduct, Pi.neg_apply, neg_mul, mul_sub, mul_one, Finset.sum_sub_distrib,
            Finset.sum_neg_distrib]; ring
        rw [hβ_eq] at hle; linarith
      have hstep := eta_perspective_step (fun i ↦ (hd i).ne') hmem_v
        (fun v hv ↦ (mem_rankOneSet).mpr ⟨fun i ↦ by rcases hv i with h | h <;> simp [h],
          by simp, fun _ ↦ by simp⟩)
        (fun j v hv hj1 ↦ (mem_rankOneSet).mpr
          ⟨fun i ↦ by rcases hv i with h | h <;> simp [h],
          by simp [dotProduct_single, mul_div_cancel₀ _ (hd j).ne']; ring_nf; rfl,
          fun k ↦ by
            rcases eq_or_ne k j with rfl | hk
            · have hx_np : -η / 2 / d k ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith)
                (hd k).le
              simp [hj1, hx_np]
            · simp [hk]⟩)
        (fun i ↦ ⟨sub_nonneg.mpr (hz i).2, sub_le_self _ (hz i).1⟩) ht hneg
      have hβ_eq : dotProduct β' z = ∑ i, β' i + dotProduct (-β') (fun i ↦ 1 - z i) := by
        simp only [dotProduct, Pi.neg_apply, neg_mul, mul_sub, mul_one, Finset.sum_sub_distrib,
          Finset.sum_neg_distrib]; ring
      have hpos_nn : 0 ≤ η * posPart (dotProduct d x) := mul_nonneg hη_nonneg (posPart_nonneg _)
      have hsplit : dotProduct d x = posPart (dotProduct d x) + negPart (dotProduct d x) :=
        (posPart_add_negPart _).symm
      exact hback x z t (by rw [hsplit, hβ_eq]; linarith)

private lemma closure_convexHull_rankOneSet_of_nonneg {n : Type*} [Fintype n] {d : n → ℝ}
    (hd : ∀ i, 0 ≤ d i) :
    closure (convexHull ℝ (rankOneSet d)) = rankOneHullSet d := by
  classical
  refine Subset.antisymm (closure_minimal (convexHull_min
    (rankOneSet_subset_rankOneHullSet_of_nonneg hd) (convex_rankOneHullSet d))
    (isClosed_rankOneHullSet d)) ?_
  rintro ⟨x, z, t⟩ hp
  let S := {i : n // 0 < d i}
  let dS : S → ℝ := fun i ↦ d i.1
  have hdS : ∀ i : S, 0 < dS i := fun i ↦ i.2
  have hposSupp_eq : ∀ u : n → ℝ, ∑ i ∈ posSupp d, u i = ∑ i : S, u i.1 := fun u ↦ by
    have hfilt : posSupp d = Finset.univ.filter (fun i ↦ 0 < d i) := by ext i; simp [mem_posSupp]
    rw [hfilt, Finset.sum_filter, ← Fintype.sum_subtype_add_sum_subtype (fun i ↦ 0 < d i)
      (fun i ↦ if 0 < d i then u i else 0)]
    have h1 : ∑ i : S, (if 0 < d i.1 then u i.1 else 0) = ∑ i : S, u i.1 :=
      Finset.sum_congr rfl fun i _ ↦ ite_eq_left i.2
    have h2 : ∑ i : {i : n // ¬ 0 < d i}, (if 0 < d i.1 then u i.1 else 0) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ ite_eq_right i.2
    rw [h1, h2, add_zero]
  rw [mem_rankOneHullSet] at hp
  refine split_nonneg_mem_closure d (rankOneSet d) (rankOneSet dS)
    (signIndicatorSet {i : n // ¬ 0 < d i}) ?_ ?_ ?_
  · rintro _ ⟨⟨⟨a₁, b₁, t'⟩, ⟨a₂, b₂⟩⟩, ⟨h1, h2⟩, rfl⟩
    rw [mem_rankOneSet, isBinary_def, signIndicator_def] at h1 ⊢
    rw [mem_signIndicatorSet, isBinary_def, signIndicator_def] at h2
    refine ⟨fun i ↦ ?_, ?_, fun i ↦ ?_⟩
    · by_cases h : 0 < d i <;> [simpa [h] using h1.1 ⟨i, h⟩; simpa [h] using h2.1 ⟨i, h⟩]
    · have hdot' : dotProduct d (splitCombineMap (fun i ↦ 0 < d i) ((a₁, b₁, t'), (a₂, b₂))).1 =
          dotProduct dS a₁ := by
        rw [split_nonneg_dot_eq hd]; exact Finset.sum_congr rfl fun i _ ↦ by simp [i.2, dS]
      rw [hdot']; exact h1.2.1
    · by_cases h : 0 < d i <;> [simpa [h] using h1.2.2 ⟨i, h⟩; simpa [h] using h2.2 ⟨i, h⟩]
  · rw [closure_convexHull_rankOneSet_of_pos hdS, mem_rankOneRelaxPos]
    refine ⟨fun i ↦ hp.1 i.1, ?_⟩
    simpa [split_nonneg_dot_eq hd x, hposSupp_eq, negSupp_eq_empty_of_nonneg hd] using hp.2
  · rw [closure_convexHull_signIndicatorSet]; exact fun i ↦ hp.1 i.1

/-- Closed convex hull of the rank-one quadratic epigraph set `rankOneSet d` for an arbitrary
coefficient vector `d : n → ℝ`. -/
theorem closure_convexHull_rankOneSet {n : Type*} [Fintype n] (d : n → ℝ) :
    closure (convexHull ℝ (rankOneSet d)) = rankOneHullSet d := by
  classical
  let L : ((n → ℝ) × (n → ℝ) × ℝ) ≃ₗ[ℝ] ((n → ℝ) × (n → ℝ) × ℝ) :=
    { toFun := fun p ↦ (fun i ↦ if d i < 0 then -p.1 i else p.1 i,
        fun i ↦ if d i < 0 then -p.2.1 i else p.2.1 i, p.2.2)
      invFun := fun p ↦ (fun i ↦ if d i < 0 then -p.1 i else p.1 i,
        fun i ↦ if d i < 0 then -p.2.1 i else p.2.1 i, p.2.2)
      map_add' := fun _ _ ↦ Prod.ext
        (funext fun i ↦ by simp only [Prod.fst_add, Pi.add_apply]; split_ifs <;> ring)
        (Prod.ext
          (funext fun i ↦ by simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply]
                             split_ifs <;> ring) rfl)
      map_smul' := fun _ _ ↦ Prod.ext
        (funext fun i ↦ by
          simp only [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          split_ifs <;> ring)
        (Prod.ext
          (funext fun i ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            split_ifs <;> ring) rfl)
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (funext fun i ↦ by dsimp; split_ifs <;> simp)
        (Prod.ext (funext fun i ↦ by dsimp; split_ifs <;> simp) rfl)
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext (funext fun i ↦ by dsimp; split_ifs <;> simp)
        (Prod.ext (funext fun i ↦ by dsimp; split_ifs <;> simp) rfl) }
  let φ_aff : ((n → ℝ) × (n → ℝ) × ℝ) →ᵃ[ℝ] ((n → ℝ) × (n → ℝ) × ℝ) :=
    (AffineEquiv.constVAdd ℝ ((n → ℝ) × (n → ℝ) × ℝ)
      (0, fun i ↦ if d i < 0 then 1 else 0, 0)).toAffineMap.comp L.toAffineMap
  have hφ_apply : ∀ x z t, φ_aff (x, z, t) =
      (fun i ↦ if d i < 0 then -x i else x i,
       fun i ↦ if d i < 0 then 1 - z i else z i, t) := fun x z t ↦ by
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (by simp [φ_aff, L]))
    · by_cases h : d i < 0 <;> simp [φ_aff, L, h]
    · by_cases h : d i < 0 <;> simp [φ_aff, L, h, sub_eq_add_neg, add_comm]
  have hφ_invol : ∀ p, φ_aff (φ_aff p) = p := fun ⟨x, z, t⟩ ↦ by
    rw [hφ_apply, hφ_apply]
    refine Prod.ext (funext fun i ↦ ?_) (Prod.ext (funext fun i ↦ ?_) rfl) <;>
      by_cases h : d i < 0 <;> simp [h]
  have hφ_cont : Continuous φ_aff := by
    have heq : (φ_aff : ((n → ℝ) × (n → ℝ) × ℝ) → ((n → ℝ) × (n → ℝ) × ℝ)) =
        fun p ↦ (fun i ↦ if d i < 0 then -p.1 i else p.1 i,
          fun i ↦ if d i < 0 then 1 - p.2.1 i else p.2.1 i, p.2.2) :=
      funext fun ⟨x, z, t⟩ ↦ hφ_apply x z t
    rw [heq]
    refine Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_snd.snd) <;>
      refine continuous_pi fun i ↦ ?_ <;> split_ifs <;> fun_prop
  let φ_homeo : ((n → ℝ) × (n → ℝ) × ℝ) ≃ₜ ((n → ℝ) × (n → ℝ) × ℝ) :=
    { toFun := φ_aff, invFun := φ_aff, left_inv := hφ_invol, right_inv := hφ_invol,
      continuous_toFun := hφ_cont, continuous_invFun := hφ_cont }
  let d' : n → ℝ := fun i ↦ if d i < 0 then -d i else d i
  have hd' : ∀ i, 0 ≤ d' i := fun i ↦ by by_cases h : d i < 0 <;> simp [d', h] <;> linarith
  have hdot_eq : ∀ x : n → ℝ, dotProduct d (fun i ↦ if d i < 0 then -x i else x i) =
      dotProduct d' x := fun x ↦ Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : d i < 0 <;> simp [d', h]
  have hposSupp_d' : posSupp d' = suppFinset d := by
    ext i; simp only [mem_posSupp, mem_suppFinset, d']
    rcases lt_trichotomy (d i) 0 with h | h | h
    · simp [h, h.ne]
    · simp [h]
    · simp [h, h.not_gt, h.ne']
  have hnegSupp_d' : negSupp d' = ∅ := negSupp_eq_empty_of_nonneg hd'
  have hsum_pos : ∀ z : n → ℝ,
      (∑ i ∈ posSupp d, if d i < 0 then 1 - z i else z i) +
        (∑ i ∈ negSupp d, (1 - if d i < 0 then 1 - z i else z i)) = ∑ i ∈ posSupp d', z i := by
    intro z
    rw [hposSupp_d', ← posSupp_union_negSupp d, Finset.sum_union (disjoint_posSupp_negSupp d)]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [mem_posSupp] at hi; simp [not_lt.mpr hi.le]
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [mem_negSupp] at hi; simp [hi]
  have hsum_neg : ∀ z : n → ℝ,
      (∑ i ∈ negSupp d, if d i < 0 then 1 - z i else z i) +
        (∑ i ∈ posSupp d, (1 - if d i < 0 then 1 - z i else z i)) =
        ∑ i ∈ posSupp d', (1 - z i) := by
    intro z
    rw [hposSupp_d', ← posSupp_union_negSupp d, Finset.sum_union (disjoint_posSupp_negSupp d),
      add_comm]
    congr 1
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [mem_posSupp] at hi; simp [not_lt.mpr hi.le]
    · exact Finset.sum_congr rfl fun i hi ↦ by rw [mem_negSupp] at hi; simp [hi]
  have himg_pre : ∀ s : Set ((n → ℝ) × (n → ℝ) × ℝ), ⇑φ_aff '' s = ⇑φ_aff ⁻¹' s := fun s ↦ by
    change ⇑φ_homeo.toEquiv '' s = ⇑φ_homeo.toEquiv.symm ⁻¹' s
    exact φ_homeo.toEquiv.image_eq_preimage_symm s
  have hS_img : ⇑φ_aff '' rankOneSet d = rankOneSet d' := by
    ext ⟨x, z, t⟩; rw [himg_pre]
    change φ_aff (x, z, t) ∈ rankOneSet d ↔ (x, z, t) ∈ rankOneSet d'
    rw [hφ_apply, mem_rankOneSet, mem_rankOneSet, hdot_eq, isBinary_def, isBinary_def,
      signIndicator_def, signIndicator_def]
    refine and_congr ?_ (and_congr Iff.rfl ?_)
    · refine forall_congr' fun i ↦ ?_
      by_cases h : d i < 0
      · simp only [h, ↓reduceIte]
        constructor <;>
          (rintro (h0 | h0) <;> [exact Or.inr (by linarith); exact Or.inl (by linarith)])
      · simp only [h, ↓reduceIte]
    · refine forall_congr' fun i ↦ ?_
      by_cases h : d i < 0
      · simp only [h, ↓reduceIte]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      · simp only [h, ↓reduceIte]
  have hK_img : ⇑φ_aff '' rankOneHullSet d = rankOneHullSet d' := by
    ext ⟨x, z, t⟩; rw [himg_pre]
    change φ_aff (x, z, t) ∈ rankOneHullSet d ↔ (x, z, t) ∈ rankOneHullSet d'
    rw [hφ_apply, mem_rankOneHullSet, mem_rankOneHullSet, hdot_eq, hsum_pos, hsum_neg,
      inUnitBox_def, inUnitBox_def]
    simp only [hnegSupp_d', Finset.sum_empty, add_zero, zero_add]
    refine and_congr (forall_congr' fun i ↦ ?_) Iff.rfl
    by_cases h : d i < 0
    · simp only [h, ↓reduceIte]
      exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩⟩
    · simp only [h, ↓reduceIte]
  have he_hull : ⇑φ_aff '' closure (convexHull ℝ (rankOneSet d)) =
      closure (convexHull ℝ (rankOneSet d')) := by
    have himg_cl : ⇑φ_aff '' closure (convexHull ℝ (rankOneSet d)) =
        closure (⇑φ_aff '' convexHull ℝ (rankOneSet d)) := φ_homeo.image_closure _
    have himg_conv : ⇑φ_aff '' convexHull ℝ (rankOneSet d) =
        convexHull ℝ (⇑φ_aff '' rankOneSet d) := φ_aff.image_convexHull _
    rw [himg_cl, himg_conv, hS_img]
  rw [closure_convexHull_rankOneSet_of_nonneg hd', ← hK_img] at he_hull
  exact Set.image_injective.mpr φ_homeo.injective he_hull

/-- One-dimensional specialization of the rank-one closed convex hull description for `Fin 1` with
unit coefficient vector. -/
theorem closure_convexHull_rankOneSet_dim_one :
    closure (convexHull ℝ (rankOneSet (fun _ : Fin 1 ↦ (1 : ℝ)))) =
      {p : (Fin 1 → ℝ) × (Fin 1 → ℝ) × ℝ |
        0 ≤ p.2.1 0 ∧ p.2.1 0 ≤ 1 ∧
          ((quadDiv (posPart (p.1 0)) (p.2.1 0) +
            quadDiv (negPart (p.1 0)) (1 - p.2.1 0) : ℝ≥0∞) : EReal) ≤
            (p.2.2 : EReal)} := by
  rw [closure_convexHull_rankOneSet_of_pos (fun _ ↦ zero_lt_one)]
  ext ⟨x, z, t⟩
  simp only [mem_rankOneRelaxPos, inUnitBox_def, Fin.forall_fin_one, dotProduct,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, one_mul, Set.mem_ofPred_eq]
  constructor <;> [rintro ⟨⟨hz0, hz1⟩, hle⟩; rintro ⟨hz0, hz1, hle⟩]
  · exact ⟨hz0, hz1, by simpa [min_eq_right hz1, min_eq_right (sub_le_self 1 hz0)] using hle⟩
  · exact ⟨⟨hz0, hz1⟩, by simpa [min_eq_right hz1, min_eq_right (sub_le_self 1 hz0)] using hle⟩

end Papers.arxiv_2504_16330
