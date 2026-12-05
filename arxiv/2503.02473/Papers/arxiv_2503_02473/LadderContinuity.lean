module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youri Davydov, Vladimir Rotar, "Point
   Process Approach to the Winner Problem", arXiv:2503.02473, https://arxiv.org/abs/2503.02473.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2503.02473/README.md.
-/

public import Papers.arxiv_2503_02473.Continuity

import Mathlib.Basic.Real.Basic

/-!
# Vague Continuity of the Ladder Process Functional $L$

This module establishes the vague continuity of the ladder process functional
$L : \mathbb{K} \to \mathcal{D}[0, 1]$ (`ladderFunctional`) on the subspace of integer-valued
locally finite measures at every point configuration in `IsSimpleDistinctConfig`
(`main.tex:301-303`).

## Main declarations

- `Papers.«arxiv-2503.02473».continuousWithinAt_ladderFunctional`: vague continuity of
  `ladderFunctional` within `{ κ' | (κ' : Measure (I × RPlus)).IsIntegerValued }` at every
  $\kappa$ satisfying `IsSimpleDistinctConfig κ`.

## Source correspondence

- `main.tex` (Section 3, lines 301–303):
  - `continuousWithinAt_ladderFunctional`.
-/

public section

noncomputable section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology
open scoped CompactlySupported ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2503_02473

section LadderContinuity

open RPlus

private def composeTimeChangeList {α : Type*} (f : α → ProbabilityTheory.TimeChange01) :
    List α → ProbabilityTheory.TimeChange01
  | [] => 1
  | z :: zs => f z * composeTimeChangeList f zs

private lemma composeTimeChangeList_apply_of_disjoint {α : Type*}
    (f : α → ProbabilityTheory.TimeChange01) (a b : α → I) :
    ∀ {l : List α}, l.Nodup →
      (∀ x ∈ l, ∀ y ∈ l, x ≠ y → Disjoint (Set.Icc (a x) (b x)) (Set.Icc (a y) (b y))) →
      (∀ x ∈ l, ∀ t : I, t ∉ Set.Icc (a x) (b x) → f x t = t) →
      (∀ x ∈ l, ∀ t ∈ Set.Icc (a x) (b x), f x t ∈ Set.Icc (a x) (b x)) →
      (∀ t : I, (∀ x ∈ l, t ∉ Set.Icc (a x) (b x)) → composeTimeChangeList f l t = t) ∧
      (∀ x ∈ l, ∀ t ∈ Set.Icc (a x) (b x), composeTimeChangeList f l t = f x t)
  | [], _, _, _, _ => ⟨fun _ _ ↦ rfl, fun _ hx ↦ absurd hx (List.not_mem_nil)⟩
  | z :: zs, hnd, hdisj, hfix, hmem => by
    rw [List.nodup_cons] at hnd
    obtain ⟨ih_out, ih_in⟩ := composeTimeChangeList_apply_of_disjoint f a b hnd.2
      (fun x hx y hy hxy ↦
        hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hxy)
      (fun x hx ↦ hfix x (List.mem_cons_of_mem _ hx))
      (fun x hx ↦ hmem x (List.mem_cons_of_mem _ hx))
    refine ⟨fun t ht ↦ ?_, fun x hx t ht ↦ ?_⟩
    · simp only [composeTimeChangeList, ProbabilityTheory.TimeChange01.mul_apply]
      rw [ih_out t fun y hy ↦ ht y (List.mem_cons_of_mem _ hy),
        hfix z (List.mem_cons_self ..) t (ht z (List.mem_cons_self ..))]
    · simp only [composeTimeChangeList, ProbabilityTheory.TimeChange01.mul_apply]
      rcases List.mem_cons.mp hx with rfl | hxs
      · rw [ih_out t fun y hy ↦ Set.disjoint_left.mp
          (hdisj x (List.mem_cons_self ..) y (List.mem_cons_of_mem _ hy)
            (fun h ↦ hnd.1 (h ▸ hy))) ht]
      · rw [ih_in x hxs t ht]
        exact hfix z (List.mem_cons_self ..) (f x t)
          (Set.disjoint_right.mp (hdisj z (List.mem_cons_self ..) x
            (List.mem_cons_of_mem _ hxs) (fun h ↦ hnd.1 (h.symm ▸ hxs)))
            (hmem x (List.mem_cons_of_mem _ hxs) t ht))

private lemma eq_zero_of_isIntegerValued_lt_half {μ : Measure (I × RPlus)}
    (hμ : μ.IsIntegerValued) {A : Set (I × RPlus)} (hA : MeasurableSet A) (hlt : μ A < 1 / 2) :
    μ A = 0 := by
  rcases hμ.exists_eq_natCast hA (hlt.trans (by norm_num)) with ⟨n, hn⟩
  rw [hn] at hlt ⊢
  have hn0 : n = 0 := by
    by_contra hne
    exact not_lt_of_ge (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne : (1 : ℝ≥0∞) ≤ n)
      (hlt.trans (by norm_num))
  simp [hn0]

private lemma one_le_of_isIntegerValued_ne_zero {μ : Measure (I × RPlus)}
    (hμ : μ.IsIntegerValued) {A : Set (I × RPlus)} (hne : μ A ≠ 0) : 1 ≤ μ A :=
  hμ.one_le_apply hne

private lemma le_one_of_isIntegerValued_lt_two {μ : Measure (I × RPlus)}
    (hμ : μ.IsIntegerValued) {A : Set (I × RPlus)} (hA : MeasurableSet A) (hlt : μ A < 2) :
    μ A ≤ 1 := by
  rcases hμ.exists_eq_natCast hA (hlt.trans (by norm_num)) with ⟨n, hn⟩
  rw [hn] at hlt ⊢
  have hn1 : n ≤ 1 := by
    by_contra hgt; push Not at hgt
    exact not_lt_of_ge (by exact_mod_cast hgt : (2 : ℝ≥0∞) ≤ n) hlt
  exact_mod_cast hn1

private lemma ladderStep_le_of_measure_lt_half (κ : LocallyFiniteMeasure (I × RPlus)) (w : I)
    (htop : (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ {RPlus.top}) < 1 / 2)
    {y : ℝ} (hy : 0 < y)
    (hlt : (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ tailSet y hy) < 1 / 2) :
    ladderStep κ w ≤ y := by
  by_contra hgt; push Not at hgt
  exact not_lt_of_ge ((le_ladderStep_iff_of_top_lt κ htop hy).mp hgt.le) hlt

private lemma mem_pts_imp_le_ladderStep {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {w : I}
    (htop : (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ {RPlus.top}) < 1 / 2)
    {q : I × RPlus} (hq : q ∈ (configOfMeasure κ).pts) (hqw : revI q.1 ≤ w)
    {y : ℝ} (hy : 0 < y) (hqy : y ≤ q.2.val.toReal) :
    y ≤ ladderStep κ w := by
  rw [le_ladderStep_iff_of_top_lt κ htop hy]
  have hq_top : q.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hq (RPlus.ext h)
  refine (by norm_num : (1 / 2 : ℝ≥0∞) ≤ 1).trans (one_le_measure_of_mem_pts hκ
    (measurableSet_Ici.prod (measurableSet_tailSet hy)) hq
    ⟨by simpa [revI_revI] using revI_le_revI_iff.mpr hqw, ?_⟩)
  rw [mem_tailSet, ← ENNReal.ofReal_toReal hq_top]; exact ENNReal.ofReal_le_ofReal hqy

private lemma ladderStep_le_of_forall_pts {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {w : I}
    (htop : (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ {RPlus.top}) < 1 / 2)
    {y : ℝ} (hy : 0 < y)
    (hall : ∀ q ∈ (configOfMeasure κ).pts, revI q.1 ≤ w → q.2.val.toReal ≤ y) :
    ladderStep κ w ≤ y := by
  by_contra hgt; push Not at hgt
  set y' : ℝ := (y + ladderStep κ w) / 2 with hy'_def
  have hy' : 0 < y' := by linarith
  have h1 := (le_ladderStep_iff_of_top_lt κ htop hy').mp (by linarith)
  have hdisj : Disjoint (configOfMeasure κ).pts (Set.Ici (revI w) ×ˢ tailSet y' hy') := by
    rw [Set.disjoint_left]; intro q hq ⟨hq1, hq2⟩
    have hq_top : q.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hq (RPlus.ext h)
    have hq_le := hall q hq (by simpa [revI_revI] using revI_le_revI_iff.mpr hq1)
    have hy_le : y' ≤ q.2.val.toReal := by
      simpa [ENNReal.toReal_ofReal hy'.le] using
        (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hq_top).mpr hq2
    linarith
  rw [measure_eq_zero_of_disjoint_pts hκ
    (measurableSet_Ici.prod (measurableSet_tailSet hy')) hdisj] at h1
  exact not_lt_of_ge h1 (by norm_num)

private lemma measure_eq_zero_of_sub_eq_one {μ : Measure (I × RPlus)}
    {A B C : Set (I × RPlus)} (hC : MeasurableSet C)
    (hBA : B ⊆ A) (hCA : C ⊆ A) (hA_le1 : μ A ≤ 1) (hB_ge1 : 1 ≤ μ B) (hBC_disj : Disjoint B C) :
    μ C = 0 := by
  have hsum : μ B + μ C ≤ 1 :=
    (measure_union hBC_disj hC ▸ measure_mono (Set.union_subset hBA hCA)).trans hA_le1
  have hB_eq1 : μ B = 1 := le_antisymm ((measure_mono hBA).trans hA_le1) hB_ge1
  rw [hB_eq1] at hsum; by_contra hne
  exact not_lt_of_ge hsum (ENNReal.lt_add_right ENNReal.one_ne_top hne)

private structure LadderGrid (κ : LocallyFiniteMeasure (I × RPlus)) (r : ℝ) where
  a₀ : ℝ
  ha₀_pos : 0 < a₀
  ha₀_lt : a₀ < r / 4
  ha₀_avoid : ∀ q ∈ (configOfMeasure κ).pts, q.2 ≠ ofReal ha₀_pos
  S : Finset (I × RPlus)
  hS_mem : ∀ p : I × RPlus, p ∈ S ↔ p ∈ (configOfMeasure κ).pts ∧ ENNReal.ofReal a₀ ≤ p.2.val
  hS_props : ∀ p ∈ S,
    p.2.val ≠ ⊤ ∧ 0 < p.1 ∧ p.1 < 1 ∧ 0 < revI p.1 ∧ revI p.1 < 1 ∧ a₀ < p.2.val.toReal
  δ : ℝ
  hδ_pos : 0 < δ
  hδ_le : δ ≤ r / 4
  hδ_bnd : ∀ p ∈ S, δ < (revI p.1 : ℝ) ∧ (revI p.1 : ℝ) + δ < 1 ∧ a₀ < p.2.val.toReal - δ
  hδ_sep : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
    2 * δ < |(revI p₁.1 : ℝ) - (revI p₂.1 : ℝ)| ∧
    2 * δ < |p₁.2.val.toReal - p₂.2.val.toReal|
  u_lo : S → I
  u_mid : S → I
  u_hi : S → I
  y_lo : S → ℝ
  y_hi : S → ℝ
  hy_lo : ∀ p : S, 0 < y_lo p
  hy_hi : ∀ p : S, 0 < y_hi p
  hu_lo_gt : ∀ p : S, (revI p.1.1 : ℝ) - δ / 2 < (u_lo p : ℝ)
  hu_lo_lt : ∀ p : S, u_lo p < revI p.1.1
  hu_mid_gt : ∀ p : S, revI p.1.1 < u_mid p
  hu_mid_lt : ∀ p : S, (u_mid p : ℝ) < (revI p.1.1 : ℝ) + δ / 4
  hu_hi_gt : ∀ p : S, u_mid p < u_hi p
  hu_hi_lt : ∀ p : S, (u_hi p : ℝ) < (revI p.1.1 : ℝ) + δ / 2
  hy_lo_gt : ∀ p : S, p.1.2.val.toReal - δ / 4 < y_lo p
  hy_lo_lt : ∀ p : S, y_lo p < p.1.2.val.toReal
  hy_hi_gt : ∀ p : S, p.1.2.val.toReal < y_hi p
  hy_hi_lt : ∀ p : S, y_hi p < p.1.2.val.toReal + δ / 2
  U_set : Finset I
  Y_set : Finset ℝ
  h0_U : (0 : I) ∈ U_set
  h1_U : (1 : I) ∈ U_set
  hu_lo_U : ∀ p : S, u_lo p ∈ U_set
  hu_mid_U : ∀ p : S, u_mid p ∈ U_set
  hu_hi_U : ∀ p : S, u_hi p ∈ U_set
  ha₀_Y : a₀ ∈ Y_set
  hy_lo_Y : ∀ p : S, y_lo p ∈ Y_set
  hy_hi_Y : ∀ p : S, y_hi p ∈ Y_set
  hY_pos : ∀ y ∈ Y_set, 0 < y
  hU_av : ∀ u ∈ U_set, ∀ q ∈ (configOfMeasure κ).pts, q.1 ≠ revI u
  hY_av : ∀ y ∈ Y_set, ∀ (hy : 0 < y), ∀ q ∈ (configOfMeasure κ).pts, q.2 ≠ ofReal hy

private lemma exists_ladderGrid {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) {r : ℝ} (hr_pos : 0 < r) :
    Nonempty (LadderGrid κ r) := by
  classical
  obtain ⟨a₀, ha₀_pos, ha₀_gt, ha₀_lt, ha₀_avoid⟩ :=
    exists_ofReal_notMem_snd_pts (κ := κ) (by positivity : 0 < r / 8) (by linarith : r / 8 < r / 4)
  have hS_fin : ((configOfMeasure κ).pts ∩
      ((Set.univ : Set I) ×ˢ tailSet a₀ ha₀_pos)).Finite :=
    (configOfMeasure κ).finite_inter
      (IsCompact.prod isCompact_univ (isCompact_tailSet _)).isBounded
  let S : Finset (I × RPlus) := hS_fin.toFinset
  have hS_mem (p : I × RPlus) :
      p ∈ S ↔ p ∈ (configOfMeasure κ).pts ∧ ENNReal.ofReal a₀ ≤ p.2.val := by
    simp [S, tailSet]
  have hS_props : ∀ p ∈ S,
      p.2.val ≠ ⊤ ∧ 0 < p.1 ∧ p.1 < 1 ∧ 0 < revI p.1 ∧ revI p.1 < 1 ∧ a₀ < p.2.val.toReal := by
    intro p hp
    rcases (hS_mem p).mp hp with ⟨hp_pts, hp_tail⟩
    have hp_not_top : p.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hp_pts (RPlus.ext h)
    obtain ⟨hp_ne0, hp_ne1⟩ := fst_ne_zero_one_of_mem_pts hκ hp_pts
    have hp_t0 : 0 < p.1 := pos_iff_ne_zero.mpr hp_ne0
    have hp_t1 : p.1 < 1 := lt_of_le_of_ne unitInterval.le_one' hp_ne1
    have hle : a₀ ≤ p.2.val.toReal := by
      simpa [ENNReal.toReal_ofReal ha₀_pos.le] using
        (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top hp_not_top).mpr hp_tail
    have hp_gt : a₀ < p.2.val.toReal := lt_of_le_of_ne hle fun heq ↦ ha₀_avoid p hp_pts
      (RPlus.ext (by simp [heq, ENNReal.ofReal_toReal hp_not_top]))
    exact ⟨hp_not_top, hp_t0, hp_t1,
      Subtype.coe_lt_coe.mp (sub_pos.mpr (Subtype.coe_lt_coe.mpr hp_t1)),
      Subtype.coe_lt_coe.mp (sub_lt_self 1 (Subtype.coe_lt_coe.mpr hp_t0)), hp_gt⟩
  let f₁ : I × RPlus → ℝ := fun p ↦
    min ((revI p.1 : ℝ) / 2) (min ((1 - (revI p.1 : ℝ)) / 2) ((p.2.val.toReal - a₀) / 2))
  let f₂ : (I × RPlus) × (I × RPlus) → ℝ := fun q ↦
    if q.1 = q.2 then 1 else
      min (|(revI q.1.1 : ℝ) - (revI q.2.1 : ℝ)| / 3) (|q.1.2.val.toReal - q.2.2.val.toReal| / 3)
  let d₁ : ℝ := if hS : S.Nonempty then S.inf' hS f₁ else 1
  let d₂ : ℝ := if hSS : (S ×ˢ S).Nonempty then (S ×ˢ S).inf' hSS f₂ else 1
  let δ : ℝ := min (r / 4) (min d₁ d₂)
  have hd₁_pos : 0 < d₁ := by
    dsimp only [d₁]; split_ifs with hS
    · refine (Finset.lt_inf'_iff hS).mpr fun p hp ↦ lt_min (half_pos (hS_props p hp).2.2.2.1)
        (lt_min ?_ ?_)
      · linarith [show (revI p.1 : ℝ) < 1 from (hS_props p hp).2.2.2.2.1]
      · linarith [(hS_props p hp).2.2.2.2.2]
    · exact zero_lt_one
  have hd₂_pos : 0 < d₂ := by
    dsimp only [d₂]; split_ifs with hSS
    · refine (Finset.lt_inf'_iff hSS).mpr fun q hq ↦ ?_
      rcases Finset.mem_product.mp hq with ⟨hq1, hq2⟩
      dsimp only [f₂]; split_ifs with heq
      · exact zero_lt_one
      · refine lt_min (div_pos (abs_pos.mpr (sub_ne_zero.mpr fun hrev ↦ ?_)) (by norm_num))
          (div_pos (abs_pos.mpr (sub_ne_zero.mpr fun hval ↦ ?_)) (by norm_num))
        · exact (distinct_coords_of_mem_pts hκ ((hS_mem q.1).mp hq1).1
            ((hS_mem q.2).mp hq2).1 heq).1
            (by simpa [revI_revI] using congrArg revI (Subtype.ext hrev))
        · apply (distinct_coords_of_mem_pts hκ ((hS_mem q.1).mp hq1).1
            ((hS_mem q.2).mp hq2).1 heq).2
          ext; rw [← ENNReal.ofReal_toReal (hS_props q.1 hq1).1,
            ← ENNReal.ofReal_toReal (hS_props q.2 hq2).1, hval]
    · exact zero_lt_one
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min hd₁_pos hd₂_pos)
  have hδ_le : δ ≤ r / 4 := min_le_left _ _
  have hδ_bnd : ∀ p ∈ S,
      δ < (revI p.1 : ℝ) ∧ (revI p.1 : ℝ) + δ < 1 ∧ a₀ < p.2.val.toReal - δ := by
    intro p hp
    have hd₁_le : δ ≤ f₁ p := (min_le_right _ _).trans ((min_le_left _ _).trans
      (by dsimp only [d₁]; rw [dite_eq_left ⟨p, hp⟩]; exact Finset.inf'_le f₁ hp))
    have h1 := hd₁_le.trans (min_le_left _ _)
    have h2 := hd₁_le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 := hd₁_le.trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨by linarith [(hS_props p hp).2.2.2.1],
      by linarith [show (revI p.1 : ℝ) < 1 from (hS_props p hp).2.2.2.2.1],
      by linarith [(hS_props p hp).2.2.2.2.2]⟩
  have hδ_sep : ∀ p₁ ∈ S, ∀ p₂ ∈ S, p₁ ≠ p₂ →
      2 * δ < |(revI p₁.1 : ℝ) - (revI p₂.1 : ℝ)| ∧
      2 * δ < |p₁.2.val.toReal - p₂.2.val.toReal| := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hp₁₂ : (p₁, p₂) ∈ S ×ˢ S := Finset.mem_product.mpr ⟨hp₁, hp₂⟩
    have hd₂_le : δ ≤ f₂ (p₁, p₂) := (min_le_right _ _).trans ((min_le_right _ _).trans
      (by dsimp only [d₂]; rw [dite_eq_left ⟨(p₁, p₂), hp₁₂⟩]; exact Finset.inf'_le f₂ hp₁₂))
    dsimp only [f₂] at hd₂_le; rw [ite_eq_right hne] at hd₂_le
    have hpos1 : 0 < |(revI p₁.1 : ℝ) - (revI p₂.1 : ℝ)| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦
      (distinct_coords_of_mem_pts hκ ((hS_mem p₁).mp hp₁).1 ((hS_mem p₂).mp hp₂).1 hne).1
        (by simpa [revI_revI] using congrArg revI (Subtype.ext h)))
    have hpos2 : 0 < |p₁.2.val.toReal - p₂.2.val.toReal| := abs_pos.mpr (sub_ne_zero.mpr fun h ↦ by
      apply (distinct_coords_of_mem_pts hκ ((hS_mem p₁).mp hp₁).1 ((hS_mem p₂).mp hp₂).1 hne).2
      ext; rw [← ENNReal.ofReal_toReal (hS_props p₁ hp₁).1,
        ← ENNReal.ofReal_toReal (hS_props p₂ hp₂).1, h])
    have h1 := hd₂_le.trans (min_le_left _ _)
    have h2 := hd₂_le.trans (min_le_right _ _)
    exact ⟨by linarith, by linarith⟩
  have hex_grid : ∀ p : S,
      ∃ (u₁ uₘ u₂ : I) (y₁ y₂ : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂),
        (revI p.1.1 : ℝ) - δ / 2 < (u₁ : ℝ) ∧ u₁ < revI p.1.1 ∧
        revI p.1.1 < uₘ ∧ (uₘ : ℝ) < (revI p.1.1 : ℝ) + δ / 4 ∧
        uₘ < u₂ ∧ (u₂ : ℝ) < (revI p.1.1 : ℝ) + δ / 2 ∧
        p.1.2.val.toReal - δ / 4 < y₁ ∧ y₁ < p.1.2.val.toReal ∧
        p.1.2.val.toReal < y₂ ∧ y₂ < p.1.2.val.toReal + δ / 2 ∧
        (∀ q ∈ (configOfMeasure κ).pts, q.1 ≠ revI u₁ ∧ q.1 ≠ revI uₘ ∧ q.1 ≠ revI u₂) ∧
        (∀ q ∈ (configOfMeasure κ).pts, q.2 ≠ ofReal hy₁ ∧ q.2 ≠ ofReal hy₂) := by
    intro p
    let u₁_lo : I := ⟨(revI p.1.1 : ℝ) - δ / 2,
      by linarith [(hδ_bnd p.1 p.2).1], by linarith [(hδ_bnd p.1 p.2).2.1, (revI p.1.1).2.2]⟩
    obtain ⟨w₁, hw₁_gt, hw₁_lt, hw₁_av⟩ :=
      exists_I_notMem_fst_pts (κ := κ) (x := p.1.1) (y := revI u₁_lo) (by
        rw [← revI_revI p.1.1]
        exact revI_lt_revI_iff.mpr (Subtype.coe_lt_coe.mp
          (by dsimp only [u₁_lo]; linarith)))
    let uₘ_hi : I := ⟨(revI p.1.1 : ℝ) + δ / 4,
      by linarith [(revI p.1.1).2.1], by linarith [(hδ_bnd p.1 p.2).2.1]⟩
    obtain ⟨wₘ, hwₘ_gt, hwₘ_lt, hwₘ_av⟩ :=
      exists_I_notMem_fst_pts (κ := κ) (x := revI uₘ_hi) (y := p.1.1) (by
        rw [← revI_revI p.1.1]
        exact revI_lt_revI_iff.mpr (Subtype.coe_lt_coe.mp
          (by dsimp only [uₘ_hi]; linarith)))
    let u₂_hi : I := ⟨(revI p.1.1 : ℝ) + δ / 2,
      by linarith [(revI p.1.1).2.1], by linarith [(hδ_bnd p.1 p.2).2.1]⟩
    have hwₘ_lt_uₘ : (revI wₘ : ℝ) < (uₘ_hi : ℝ) :=
      Subtype.coe_lt_coe.mpr (by simpa [revI_revI] using revI_lt_revI_iff.mpr hwₘ_gt)
    obtain ⟨w₂, hw₂_gt, hw₂_lt, hw₂_av⟩ :=
      exists_I_notMem_fst_pts (κ := κ) (x := revI u₂_hi) (y := wₘ) (by
        rw [← revI_revI wₘ]
        exact revI_lt_revI_iff.mpr (Subtype.coe_lt_coe.mp
          (by dsimp only [u₂_hi]; dsimp only [uₘ_hi] at hwₘ_lt_uₘ; linarith)))
    obtain ⟨y₁, hy₁, hy₁_gt, hy₁_lt, hy₁_av⟩ :=
      exists_ofReal_notMem_snd_pts (κ := κ) (by linarith [(hδ_bnd p.1 p.2).2.2])
        (sub_lt_self p.1.2.val.toReal (by positivity : 0 < δ / 4))
    obtain ⟨y₂, hy₂, hy₂_gt, hy₂_lt, hy₂_av⟩ :=
      exists_ofReal_notMem_snd_pts (κ := κ) (by linarith [(hS_props p.1 p.2).2.2.2.2.2])
        (lt_add_of_pos_right p.1.2.val.toReal (half_pos hδ_pos))
    refine ⟨revI w₁, revI wₘ, revI w₂, y₁, y₂, hy₁, hy₂,
      Subtype.coe_lt_coe.mpr (by simpa [revI_revI] using revI_lt_revI_iff.mpr hw₁_lt),
      revI_lt_revI_iff.mpr hw₁_gt,
      revI_lt_revI_iff.mpr hwₘ_lt, hwₘ_lt_uₘ,
      revI_lt_revI_iff.mpr hw₂_lt,
      Subtype.coe_lt_coe.mpr (by simpa [revI_revI] using revI_lt_revI_iff.mpr hw₂_gt),
      hy₁_gt, hy₁_lt, hy₂_gt, hy₂_lt,
      fun q hq ↦ ⟨by simpa [revI_revI] using hw₁_av q hq,
        by simpa [revI_revI] using hwₘ_av q hq, by simpa [revI_revI] using hw₂_av q hq⟩,
      fun q hq ↦ ⟨hy₁_av q hq, hy₂_av q hq⟩⟩
  choose u_lo u_mid u_hi y_lo y_hi hy_lo hy_hi hu_lo_gt hu_lo_lt hu_mid_gt hu_mid_lt
    hu_hi_gt hu_hi_lt hy_lo_gt hy_lo_lt hy_hi_gt hy_hi_lt hu_av hy_av using hex_grid
  let U_set : Finset I :=
    {0, 1} ∪ S.attach.image u_lo ∪ S.attach.image u_mid ∪ S.attach.image u_hi
  let Y_set : Finset ℝ := {a₀} ∪ S.attach.image y_lo ∪ S.attach.image y_hi
  refine ⟨⟨a₀, ha₀_pos, ha₀_lt, ha₀_avoid, S, hS_mem, hS_props, δ, hδ_pos, hδ_le,
    hδ_bnd, hδ_sep, u_lo, u_mid, u_hi, y_lo, y_hi, hy_lo, hy_hi,
    hu_lo_gt, hu_lo_lt, hu_mid_gt, hu_mid_lt, hu_hi_gt, hu_hi_lt,
    hy_lo_gt, hy_lo_lt, hy_hi_gt, hy_hi_lt, U_set, Y_set,
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_self _ _))),
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))),
    fun p ↦ Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ p)))),
    fun p ↦ Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ p))),
    fun p ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ p)),
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_singleton_self _)),
    fun p ↦ Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image_of_mem _ (Finset.mem_attach _ p))),
    fun p ↦ Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ p)),
    fun y hy ↦ ?_, fun u hu q hq ↦ ?_, fun y hy _ q hq ↦ ?_⟩⟩
  · simp only [Y_set, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists] at hy
    rcases hy with (rfl | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact ha₀_pos
    · exact hy_lo ⟨p, hp⟩
    · exact hy_hi ⟨p, hp⟩
  · simp only [U_set, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hu
    rcases hu with (((rfl | rfl) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · rw [revI_zero]; exact (fst_ne_zero_one_of_mem_pts hκ hq).2
    · rw [revI_one]; exact (fst_ne_zero_one_of_mem_pts hκ hq).1
    · exact (hu_av ⟨p, hp⟩ q hq).1
    · exact (hu_av ⟨p, hp⟩ q hq).2.1
    · exact (hu_av ⟨p, hp⟩ q hq).2.2
  · simp only [Y_set, Finset.mem_union, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists] at hy
    rcases hy with (rfl | ⟨p, hp, rfl⟩) | ⟨p, hp, rfl⟩
    · exact ha₀_avoid q hq
    · exact (hy_av ⟨p, hp⟩ q hq).1
    · exact (hy_av ⟨p, hp⟩ q hq).2

private lemma dist_ladderFunctional_lt_of_grid {κ κ' : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) (hκ'_int : (κ' : Measure (I × RPlus)).IsIntegerValued)
    {ε r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ ε) (G : LadderGrid κ r)
    (htop' : (κ' : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) < 1 / 2)
    (hgrid' : ∀ u ∈ G.U_set, ∀ y ∈ G.Y_set, ∀ (hy : 0 < y),
      (((κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) = 0 ∧
          (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) < 1 / 4) ∨
       (1 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) ∧
          3 / 4 ≤ (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy))) ∧
      ((κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) = 1 →
          (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) < 9 / 8)) :
    dist (ladderFunctional κ') (ladderFunctional κ) < ε := by
  classical
  have htop_u (w : I) : (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ {RPlus.top}) < 1 / 2 :=
    (measure_mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).trans_lt
      (by rw [hκ.top_measure_eq_zero]; norm_num)
  have htop'_u (w : I) :
      (κ' : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ {RPlus.top}) < 1 / 2 :=
    (measure_mono (Set.prod_mono (Set.subset_univ _) Set.Subset.rfl)).trans_lt htop'
  have hmem_S : ∀ q ∈ (configOfMeasure κ).pts, G.a₀ < q.2.val.toReal → q ∈ G.S := by
    intro q hq hgt
    have hq_top : q.2.val ≠ ⊤ := fun h ↦ snd_ne_top_of_mem_pts hκ hq (RPlus.ext h)
    exact (G.hS_mem q).mpr
      ⟨hq, by rw [← ENNReal.ofReal_toReal hq_top]; exact ENNReal.ofReal_le_ofReal hgt.le⟩
  have hdisj_Icc : ∀ p₁ ∈ G.S.attach.toList, ∀ p₂ ∈ G.S.attach.toList, p₁ ≠ p₂ →
      Disjoint (Set.Icc (G.u_lo p₁) (G.u_hi p₁)) (Set.Icc (G.u_lo p₂) (G.u_hi p₂)) := by
    intro p₁ _ p₂ _ hne; rw [Set.disjoint_left]; intro t ht1 ht2
    have hsep := (G.hδ_sep p₁.1 p₁.2 p₂.1 p₂.2 (fun h ↦ hne (Subtype.ext h))).1
    have h1 : |(t : ℝ) - (revI p₁.1.1 : ℝ)| ≤ G.δ / 2 := abs_le.mpr
      ⟨by linarith [Subtype.coe_le_coe.mpr ht1.1, G.hu_lo_gt p₁],
       by linarith [Subtype.coe_le_coe.mpr ht1.2, G.hu_hi_lt p₁]⟩
    have h2 : |(t : ℝ) - (revI p₂.1.1 : ℝ)| ≤ G.δ / 2 := abs_le.mpr
      ⟨by linarith [Subtype.coe_le_coe.mpr ht2.1, G.hu_lo_gt p₂],
       by linarith [Subtype.coe_le_coe.mpr ht2.2, G.hu_hi_lt p₂]⟩
    have htri := abs_sub_le (revI p₁.1.1 : ℝ) (t : ℝ) (revI p₂.1.1 : ℝ)
    rw [abs_sub_comm (revI p₁.1.1 : ℝ) (t : ℝ)] at htri; linarith [G.hδ_pos]
  have hladder_κ_U : ∀ w ∈ G.U_set,
      (ladderStep κ w ≤ G.a₀ ∧
        (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ tailSet G.a₀ G.ha₀_pos) = 0) ∨
      ∃ p : G.S, revI p.1.1 < w ∧ ladderStep κ w = p.1.2.val.toReal ∧
        (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ tailSet (G.y_lo p) (G.hy_lo p)) ≥ 1 ∧
        (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ tailSet (G.y_hi p) (G.hy_hi p)) = 0 := by
    intro w hw
    let Sw := G.S.filter (fun p ↦ revI p.1 ≤ w)
    by_cases hSw : Sw.Nonempty
    · obtain ⟨pStar, hpStarmem, hpStarmax⟩ :=
        Finset.exists_max_image Sw (fun p ↦ p.2.val.toReal) hSw
      have hpStarS : pStar ∈ G.S := (Finset.mem_filter.mp hpStarmem).1
      have hpStarle : revI pStar.1 ≤ w := (Finset.mem_filter.mp hpStarmem).2
      have hpStarlt : revI pStar.1 < w := lt_of_le_of_ne hpStarle fun heq ↦
        G.hU_av w hw pStar ((G.hS_mem pStar).mp hpStarS).1 (by rw [← heq, revI_revI])
      let pS : G.S := ⟨pStar, hpStarS⟩
      have hpStarpos : 0 < pStar.2.val.toReal :=
        G.ha₀_pos.trans (G.hS_props pStar hpStarS).2.2.2.2.2
      refine Or.inr ⟨pS, hpStarlt, le_antisymm
        (ladderStep_le_of_forall_pts hκ (htop_u w) hpStarpos fun q hq hqw ↦ ?_)
        (mem_pts_imp_le_ladderStep hκ (htop_u w) ((G.hS_mem pStar).mp hpStarS).1
          hpStarle hpStarpos le_rfl), ?_, ?_⟩
      · by_cases hqa₀ : q.2.val.toReal ≤ G.a₀
        · linarith [(G.hS_props pStar hpStarS).2.2.2.2.2]
        · exact hpStarmax q (Finset.mem_filter.mpr ⟨hmem_S q hq (not_le.mp hqa₀), hqw⟩)
      · refine one_le_measure_of_mem_pts hκ (measurableSet_Ici.prod (measurableSet_tailSet _))
          ((G.hS_mem pStar).mp hpStarS).1
          ⟨by simpa [revI_revI] using revI_le_revI_iff.mpr hpStarle, ?_⟩
        rw [mem_tailSet, ← ENNReal.ofReal_toReal (G.hS_props pStar hpStarS).1]
        exact ENNReal.ofReal_le_ofReal (G.hy_lo_lt pS).le
      · refine measure_eq_zero_of_disjoint_pts hκ
          (measurableSet_Ici.prod (measurableSet_tailSet _)) ?_
        rw [Set.disjoint_left]; intro q hq ⟨hq1, hq2⟩
        have hqS : q ∈ G.S := (G.hS_mem q).mpr ⟨hq,
          (ENNReal.ofReal_le_ofReal
            (by linarith [G.hy_hi_gt pS, (G.hS_props pStar hpStarS).2.2.2.2.2])).trans hq2⟩
        have hqle := hpStarmax q (Finset.mem_filter.mpr ⟨hqS,
          by simpa [revI_revI] using revI_le_revI_iff.mpr hq1⟩)
        have hqval : G.y_hi pS ≤ q.2.val.toReal := by
          simpa [ENNReal.toReal_ofReal (G.hy_hi pS).le] using
            (ENNReal.toReal_le_toReal ENNReal.ofReal_ne_top (G.hS_props q hqS).1).mpr hq2
        linarith [G.hy_hi_gt pS]
    · rw [Finset.not_nonempty_iff_eq_empty] at hSw
      have hz :
          (κ : Measure (I × RPlus)) (Set.Ici (revI w) ×ˢ tailSet G.a₀ G.ha₀_pos) = 0 := by
        refine measure_eq_zero_of_disjoint_pts hκ
          (measurableSet_Ici.prod (measurableSet_tailSet _)) ?_
        rw [Set.disjoint_left]; intro q hq ⟨hq1, hq2⟩
        have hqSw : q ∈ Sw := Finset.mem_filter.mpr ⟨(G.hS_mem q).mpr ⟨hq, hq2⟩,
          by simpa [revI_revI] using revI_le_revI_iff.mpr hq1⟩
        rw [hSw] at hqSw; exact Finset.notMem_empty q hqSw
      refine Or.inl ⟨ladderStep_le_of_measure_lt_half κ w (htop_u w) G.ha₀_pos
        (by rw [hz]; norm_num), hz⟩
  have h12_le_34 : (1 / 2 : ℝ≥0∞) ≤ 3 / 4 := by
    rw [one_div, ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top),
      show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ← mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    norm_num
  have h98_lt2 : (9 / 8 : ℝ≥0∞) < 2 := by
    rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
    norm_num
  have hdiff_U : ∀ w ∈ G.U_set, |ladderStep κ' w - ladderStep κ w| ≤ r / 4 := by
    intro w hw
    rcases hladder_κ_U w hw with ⟨hle_a₀, hz⟩ | ⟨p, _, heq_y, hge1, hz⟩
    · have hle'_a₀ := ladderStep_le_of_measure_lt_half κ' w (htop'_u w) G.ha₀_pos
        (((hgrid' w hw G.a₀ G.ha₀_Y G.ha₀_pos).1.resolve_right
          (fun h ↦ by rw [hz] at h; exact not_lt_of_ge h.1 zero_lt_one)).2.trans (by norm_num))
      rw [abs_le]
      exact ⟨by linarith [ladderStep_nonneg κ' w, G.ha₀_lt],
             by linarith [ladderStep_nonneg κ w, G.ha₀_lt]⟩
    · have hge_lo : G.y_lo p ≤ ladderStep κ' w := by
        rw [le_ladderStep_iff_of_top_lt κ' (htop'_u w) (G.hy_lo p)]
        exact h12_le_34.trans
          ((hgrid' w hw (G.y_lo p) (G.hy_lo_Y p) (G.hy_lo p)).1.resolve_left
            (fun h ↦ by rw [h.1] at hge1; exact not_lt_of_ge hge1 zero_lt_one)).2
      have hle_hi := ladderStep_le_of_measure_lt_half κ' w (htop'_u w) (G.hy_hi p)
        (((hgrid' w hw (G.y_hi p) (G.hy_hi_Y p) (G.hy_hi p)).1.resolve_right
          (fun h ↦ by rw [hz] at h; exact not_lt_of_ge h.1 zero_lt_one)).2.trans (by norm_num))
      rw [heq_y, abs_le]
      exact ⟨by linarith [G.hy_lo_gt p, G.hδ_le], by linarith [G.hy_hi_lt p, G.hδ_le]⟩
  have hconst_no_atom : ∀ u v : I, u ≤ v →
      (∀ q ∈ G.S, ¬ (u < revI q.1 ∧ revI q.1 ≤ v)) → |ladderStep κ v - ladderStep κ u| ≤ G.a₀ := by
    intro u v huv hno
    have hmono := ladderStep_monoOn κ huv (htop_u v)
    have hle_max : ladderStep κ v ≤ max G.a₀ (ladderStep κ u) := by
      refine ladderStep_le_of_forall_pts hκ (htop_u v)
        (lt_of_lt_of_le G.ha₀_pos (le_max_left _ _)) fun q hq hqv ↦ ?_
      by_cases hqa₀ : q.2.val.toReal ≤ G.a₀
      · exact hqa₀.trans (le_max_left _ _)
      · have hqu : revI q.1 ≤ u := le_of_not_gt fun hgt ↦
          hno q (hmem_S q hq (not_le.mp hqa₀)) ⟨hgt, hqv⟩
        exact (mem_pts_imp_le_ladderStep hκ (htop_u u) hq hqu
          (G.ha₀_pos.trans (not_le.mp hqa₀)) le_rfl).trans (le_max_right _ _)
    rw [abs_of_nonneg (sub_nonneg.mpr hmono)]
    rcases le_max_iff.mp hle_max with h1 | h2 <;>
      linarith [ladderStep_nonneg κ u, G.ha₀_pos]
  have hno_other_S : ∀ (p : G.S) (q : I × RPlus), q ∈ G.S → q ≠ p.1 →
      revI q.1 ∉ Set.Icc (G.u_lo p) (G.u_hi p) := by
    intro p q hq hne hmem
    have hsep := (G.hδ_sep q hq p.1 p.2 hne).1
    have h1 : |(revI q.1 : ℝ) - (revI p.1.1 : ℝ)| ≤ G.δ / 2 := abs_le.mpr
      ⟨by linarith [Subtype.coe_le_coe.mpr hmem.1, G.hu_lo_gt p],
       by linarith [Subtype.coe_le_coe.mpr hmem.2, G.hu_hi_lt p]⟩
    linarith [G.hδ_pos]
  have hex_vp : ∀ p : G.S, ∃ v : I, G.u_lo p < v ∧ v < G.u_hi p ∧
      (∀ t ∈ Set.Ico (G.u_lo p) v, |ladderStep κ' t - ladderStep κ (G.u_lo p)| ≤ r / 2) ∧
      (∀ t ∈ Set.Icc v (G.u_hi p), |ladderStep κ' t - ladderStep κ (G.u_mid p)| ≤ r / 2) := by
    intro p
    by_cases hjump : ladderStep κ (G.u_lo p) < p.1.2.val.toReal
    · have hlo_lt_y : ladderStep κ' (G.u_lo p) < G.y_lo p := by
        rcases hladder_κ_U (G.u_lo p) (G.hu_lo_U p) with
          ⟨_, hz⟩ | ⟨pStar, hpStarlt, heq_y, _, hz⟩
        · have hle_a₀ := ladderStep_le_of_measure_lt_half κ' (G.u_lo p) (htop'_u (G.u_lo p))
            G.ha₀_pos (((hgrid' (G.u_lo p) (G.hu_lo_U p) G.a₀ G.ha₀_Y G.ha₀_pos).1.resolve_right
              (fun h ↦ by rw [hz] at h; exact not_lt_of_ge h.1 zero_lt_one)).2.trans
              (by norm_num))
          linarith [(G.hδ_bnd p.1 p.2).2.2, G.hy_lo_gt p, G.hδ_pos]
        · have hle_hi := ladderStep_le_of_measure_lt_half κ' (G.u_lo p) (htop'_u (G.u_lo p))
            (G.hy_hi pStar) (((hgrid' (G.u_lo p) (G.hu_lo_U p) (G.y_hi pStar)
              (G.hy_hi_Y pStar) (G.hy_hi pStar)).1.resolve_right
              (fun h ↦ by rw [hz] at h; exact not_lt_of_ge h.1 zero_lt_one)).2.trans
              (by norm_num))
          have hne_p : pStar.1 ≠ p.1 := fun heq ↦ not_lt_of_gt (heq ▸ hpStarlt) (G.hu_lo_lt p)
          have hsep_y := (G.hδ_sep pStar.1 pStar.2 p.1 p.2 hne_p).2
          rw [abs_of_neg (sub_neg.mpr (by linarith : pStar.1.2.val.toReal < p.1.2.val.toReal)),
            neg_sub] at hsep_y
          linarith [G.hy_hi_lt pStar, G.hy_lo_gt p]
      have hκ_mid_ge : 1 ≤ (κ : Measure (I × RPlus))
          (Set.Ici (revI (G.u_mid p)) ×ˢ tailSet (G.y_lo p) (G.hy_lo p)) := by
        refine one_le_measure_of_mem_pts hκ (measurableSet_Ici.prod (measurableSet_tailSet _))
          ((G.hS_mem p.1).mp p.2).1
          ⟨by simpa [revI_revI] using revI_le_revI_iff.mpr (G.hu_mid_gt p).le, ?_⟩
        rw [mem_tailSet, ← ENNReal.ofReal_toReal (G.hS_props p.1 p.2).1]
        exact ENNReal.ofReal_le_ofReal (G.hy_lo_lt p).le
      have hmid_ge_y : G.y_lo p ≤ ladderStep κ' (G.u_mid p) := by
        rw [le_ladderStep_iff_of_top_lt κ' (htop'_u (G.u_mid p)) (G.hy_lo p)]
        exact h12_le_34.trans
          ((hgrid' (G.u_mid p) (G.hu_mid_U p) (G.y_lo p) (G.hy_lo_Y p) (G.hy_lo p)).1.resolve_left
            (fun h ↦ by rw [h.1] at hκ_mid_ge; exact not_lt_of_ge hκ_mid_ge zero_lt_one)).2
      let Ep : Set I :=
        { u : I | u ∈ Set.Icc (G.u_lo p) (G.u_hi p) ∧ G.y_lo p ≤ ladderStep κ' u }
      have hEp_mid : G.u_mid p ∈ Ep :=
        ⟨⟨(G.hu_lo_lt p).le.trans (G.hu_mid_gt p).le, (G.hu_hi_gt p).le⟩, hmid_ge_y⟩
      let v : I := sInf Ep
      have hv_le_mid : v ≤ G.u_mid p := csInf_le (OrderBot.bddBelow Ep) hEp_mid
      have hv_gt_lo : G.u_lo p < v := by
        have hrc := (isCadlagOnIcc_ladderStep_of_top_lt κ' htop').1 (G.u_lo p)
          ((G.hu_lo_lt p).trans
            ((G.hu_mid_gt p).trans ((G.hu_hi_gt p).trans_le unitInterval.le_one')))
        rw [Metric.tendsto_nhdsWithin_nhds] at hrc
        obtain ⟨η, hη, hball'⟩ := hrc (G.y_lo p - ladderStep κ' (G.u_lo p)) (sub_pos.mpr hlo_lt_y)
        let u_t : I := min (G.u_mid p) ⟨min 1 ((G.u_lo p : ℝ) + η / 2),
          le_min zero_le_one (add_nonneg (G.u_lo p).2.1 (by positivity)), min_le_left _ _⟩
        have hu_t_gt : G.u_lo p < u_t := lt_min ((G.hu_lo_lt p).trans (G.hu_mid_gt p))
          (Subtype.coe_lt_coe.mp (lt_min
            ((Subtype.coe_lt_coe.mpr
              ((G.hu_lo_lt p).trans ((G.hu_mid_gt p).trans (G.hu_hi_gt p)))).trans_le
              (G.u_hi p).2.2) (lt_add_of_pos_right _ (half_pos hη))))
        refine hu_t_gt.trans_le (le_csInf ⟨G.u_mid p, hEp_mid⟩ fun u hu ↦ ?_)
        by_contra hlt_ut; push Not at hlt_ut
        rcases eq_or_lt_of_le hu.1.1 with rfl | hgt_lo
        · linarith [hu.2]
        · have hd : dist u (G.u_lo p) < η := by
            rw [Subtype.dist_eq, Real.dist_eq,
              abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hgt_lo))]
            have h1 : (u : ℝ) < (u_t : ℝ) := Subtype.coe_lt_coe.mpr hlt_ut
            have h2 : (u_t : ℝ) ≤ (G.u_lo p : ℝ) + η / 2 :=
              (min_le_right _ _).trans (min_le_right _ _)
            linarith
          have hd_val := hball' hgt_lo hd
          rw [Real.dist_eq, abs_lt] at hd_val; linarith [hu.2]
      have hv_ge_y : G.y_lo p ≤ ladderStep κ' v := by
        refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
        have hrc := (isCadlagOnIcc_ladderStep_of_top_lt κ' htop').1 v
          ((hv_le_mid.trans_lt (G.hu_hi_gt p)).trans_le unitInterval.le_one')
        rw [Metric.tendsto_nhdsWithin_nhds] at hrc
        obtain ⟨η, hη, hball'⟩ := hrc ε' hε'
        let u_r : I := min (G.u_hi p) ⟨min 1 ((v : ℝ) + η / 2),
          le_min zero_le_one (add_nonneg v.2.1 (by positivity)), min_le_left _ _⟩
        have hv_lt_ur : v < u_r := lt_min (hv_le_mid.trans_lt (G.hu_hi_gt p))
          (Subtype.coe_lt_coe.mp (lt_min
            ((Subtype.coe_lt_coe.mpr (hv_le_mid.trans_lt (G.hu_hi_gt p))).trans_le
              (G.u_hi p).2.2)
            (lt_add_of_pos_right _ (half_pos hη))))
        obtain ⟨u', hu'Ep, hu'_lt⟩ :=
          (csInf_lt_iff (OrderBot.bddBelow Ep) ⟨G.u_mid p, hEp_mid⟩).mp hv_lt_ur
        have hd_ur : dist u_r v < η := by
          rw [Subtype.dist_eq, Real.dist_eq,
            abs_of_pos (sub_pos.mpr (Subtype.coe_lt_coe.mpr hv_lt_ur))]
          have h2 : (u_r : ℝ) ≤ (v : ℝ) + η / 2 := (min_le_right _ _).trans (min_le_right _ _)
          linarith
        have h1 := (abs_lt.mp (hball' hv_lt_ur hd_ur)).2
        have h2 := ladderStep_monoOn κ' hu'_lt.le (htop'_u u_r)
        linarith [hu'Ep.2]
      refine ⟨v, hv_gt_lo, hv_le_mid.trans_lt (G.hu_hi_gt p), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
      · have ht_lt_y : ladderStep κ' t < G.y_lo p := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (csInf_le (OrderBot.bddBelow Ep)
            ⟨⟨ht.1, ht.2.le.trans (hv_le_mid.trans_lt (G.hu_hi_gt p)).le⟩, hge⟩) ht.2
        have hκ'_t_lo : (κ' : Measure (I × RPlus))
            (Set.Ici (revI t) ×ˢ tailSet (G.y_lo p) (G.hy_lo p)) = 0 :=
          eq_zero_of_isIntegerValued_lt_half hκ'_int
            (measurableSet_Ici.prod (measurableSet_tailSet _))
            (lt_of_not_ge fun hge ↦ not_lt_of_ge
              ((le_ladderStep_iff_of_top_lt κ' (htop'_u t) (G.hy_lo p)).mpr hge) ht_lt_y)
        have hex_yprev : ∃ (y_prev : ℝ) (hy_prev : 0 < y_prev), y_prev ∈ G.Y_set ∧
            y_prev ≤ G.y_lo p ∧ ladderStep κ (G.u_lo p) ≤ y_prev ∧
            |y_prev - ladderStep κ (G.u_lo p)| ≤ r / 4 ∧
            (κ : Measure (I × RPlus))
              (Set.Ici (revI (G.u_mid p)) ×ˢ tailSet y_prev hy_prev) = 1 := by
          rcases hladder_κ_U (G.u_lo p) (G.hu_lo_U p) with ⟨hle_a₀, hz_lo⟩ |
              ⟨pStar, hpStarlt, heq_y, _, hz_lo⟩
          · refine ⟨G.a₀, G.ha₀_pos, G.ha₀_Y,
              by linarith [(G.hδ_bnd p.1 p.2).2.2, G.hy_lo_gt p, G.hδ_pos], hle_a₀,
              by rw [abs_of_nonneg (sub_nonneg.mpr hle_a₀)]
                 linarith [ladderStep_nonneg κ (G.u_lo p), G.ha₀_lt],
              measure_eq_one_of_inter_pts_eq_singleton hκ (p := p.1)
                (measurableSet_Ici.prod (measurableSet_tailSet _)) ?_⟩
            ext q; simp only [mem_inter_iff, mem_prod, Set.mem_Ici, mem_tailSet, mem_singleton_iff]
            refine ⟨fun ⟨hq, hq1, hq2⟩ ↦ ?_, ?_⟩
            · have hq_not_lo : ¬ (revI q.1 ≤ G.u_lo p) := fun hle ↦ by
                have h1 := one_le_measure_of_mem_pts hκ
                  (measurableSet_Ici.prod (measurableSet_tailSet G.ha₀_pos))
                  hq ⟨by simpa [revI_revI] using revI_le_revI_iff.mpr hle, hq2⟩
                rw [hz_lo] at h1; exact not_lt_of_ge h1 zero_lt_one
              by_contra hne
              exact hno_other_S p q ((G.hS_mem q).mpr ⟨hq, hq2⟩) hne ⟨(lt_of_not_ge hq_not_lo).le,
                (by simpa [revI_revI] using revI_le_revI_iff.mpr hq1 : revI q.1 ≤ G.u_mid p).trans
                  (G.hu_hi_gt p).le⟩
            · rintro rfl
              refine ⟨((G.hS_mem p.1).mp p.2).1,
                by simpa [revI_revI] using revI_le_revI_iff.mpr (G.hu_mid_gt p).le, ?_⟩
              rw [← ENNReal.ofReal_toReal (G.hS_props p.1 p.2).1]
              exact ENNReal.ofReal_le_ofReal (G.hS_props p.1 p.2).2.2.2.2.2.le
          · have hne_p : pStar.1 ≠ p.1 := fun heq ↦ not_lt_of_gt (heq ▸ hpStarlt) (G.hu_lo_lt p)
            have hsep_y := (G.hδ_sep pStar.1 pStar.2 p.1 p.2 hne_p).2
            rw [abs_of_neg (sub_neg.mpr (heq_y ▸ hjump)), neg_sub] at hsep_y
            refine ⟨G.y_hi pStar, G.hy_hi pStar, G.hy_hi_Y pStar,
              by linarith [G.hy_hi_lt pStar, G.hy_lo_gt p], heq_y ▸ (G.hy_hi_gt pStar).le,
              by rw [heq_y, abs_of_nonneg (sub_nonneg.mpr (G.hy_hi_gt pStar).le)]
                 linarith [G.hy_hi_lt pStar, G.hδ_le],
              measure_eq_one_of_inter_pts_eq_singleton hκ (p := p.1)
                (measurableSet_Ici.prod (measurableSet_tailSet _)) ?_⟩
            ext q; simp only [mem_inter_iff, mem_prod, Set.mem_Ici, mem_tailSet, mem_singleton_iff]
            refine ⟨fun ⟨hq, hq1, hq2⟩ ↦ ?_, ?_⟩
            · have hqS : q ∈ G.S := (G.hS_mem q).mpr ⟨hq,
                (ENNReal.ofReal_le_ofReal
                  (by linarith [G.hy_hi_gt pStar, (G.hS_props pStar.1 pStar.2).2.2.2.2.2])).trans
                  hq2⟩
              have hq_not_lo : ¬ (revI q.1 ≤ G.u_lo p) := fun hle ↦ by
                have h1 := one_le_measure_of_mem_pts hκ
                  (measurableSet_Ici.prod (measurableSet_tailSet (G.hy_hi pStar)))
                  hq ⟨by simpa [revI_revI] using revI_le_revI_iff.mpr hle, hq2⟩
                rw [hz_lo] at h1; exact not_lt_of_ge h1 zero_lt_one
              by_contra hne
              exact hno_other_S p q hqS hne ⟨(lt_of_not_ge hq_not_lo).le,
                (by simpa [revI_revI] using revI_le_revI_iff.mpr hq1 : revI q.1 ≤ G.u_mid p).trans
                  (G.hu_hi_gt p).le⟩
            · rintro rfl
              refine ⟨((G.hS_mem p.1).mp p.2).1,
                by simpa [revI_revI] using revI_le_revI_iff.mpr (G.hu_mid_gt p).le, ?_⟩
              rw [← ENNReal.ofReal_toReal (G.hS_props p.1 p.2).1]
              exact ENNReal.ofReal_le_ofReal (by linarith [G.hy_hi_lt pStar])
        obtain ⟨y_prev, hy_prev, hy_prev_in, hy_prev_le_lo, hlo_le_yprev, hyprev_close,
          hκ_mid_prev⟩ := hex_yprev
        have hκ'_mid_prev_le1 : (κ' : Measure (I × RPlus))
            (Set.Ici (revI (G.u_mid p)) ×ˢ tailSet y_prev hy_prev) ≤ 1 :=
          le_one_of_isIntegerValued_lt_two hκ'_int
            (measurableSet_Ici.prod (measurableSet_tailSet _))
            (lt_trans
              ((hgrid' (G.u_mid p) (G.hu_mid_U p) y_prev hy_prev_in hy_prev).2 hκ_mid_prev)
              h98_lt2)
        have hκ'_mid_lo_ge1 : 1 ≤ (κ' : Measure (I × RPlus))
            (Set.Ici (revI (G.u_mid p)) ×ˢ tailSet (G.y_lo p) (G.hy_lo p)) :=
          one_le_of_isIntegerValued_ne_zero hκ'_int fun h0 ↦ by
            have h1 :=
              (le_ladderStep_iff_of_top_lt κ' (htop'_u (G.u_mid p)) (G.hy_lo p)).mp hmid_ge_y
            rw [h0] at h1; exact not_lt_of_ge h1 (by norm_num)
        have hκ'_t_prev : (κ' : Measure (I × RPlus))
            (Set.Ici (revI t) ×ˢ tailSet y_prev hy_prev) = 0 := by
          let B_sub := Set.Ici (revI (G.u_mid p)) ×ˢ tailSet (G.y_lo p) (G.hy_lo p)
          let C_sub := (Set.Ici (revI t) ×ˢ tailSet y_prev hy_prev) \ B_sub
          have hC0 : (κ' : Measure (I × RPlus)) C_sub = 0 :=
            measure_eq_zero_of_sub_eq_one
              ((measurableSet_Ici.prod (measurableSet_tailSet _)).diff
                (measurableSet_Ici.prod (measurableSet_tailSet _)))
              (Set.prod_mono Set.Subset.rfl
                fun _ hy ↦ (ENNReal.ofReal_le_ofReal hy_prev_le_lo).trans hy)
              (Set.sdiff_subset.trans (Set.prod_mono
                (Set.Ici_subset_Ici.mpr (revI_le_revI_iff.mpr (ht.2.le.trans hv_le_mid)))
                Set.Subset.rfl))
              hκ'_mid_prev_le1 hκ'_mid_lo_ge1 disjoint_sdiff_self_right
          have hsub : Set.Ici (revI t) ×ˢ tailSet y_prev hy_prev ⊆
              C_sub ∪ (Set.Ici (revI t) ×ˢ tailSet (G.y_lo p) (G.hy_lo p)) := by
            intro q hq; by_cases hqB : q ∈ B_sub
            · exact Or.inr ⟨hq.1, hqB.2⟩
            · exact Or.inl ⟨hq, hqB⟩
          exact measure_mono_null hsub (measure_union_null hC0 hκ'_t_lo)
        have hle_yprev := ladderStep_le_of_measure_lt_half κ' t (htop'_u t) hy_prev
          (by rw [hκ'_t_prev]; norm_num)
        have hge_lo' := hdiff_U (G.u_lo p) (G.hu_lo_U p)
        have hmono_lo := ladderStep_monoOn κ' ht.1 (htop'_u t)
        rw [abs_le] at hyprev_close hge_lo' ⊢
        exact ⟨by linarith, by linarith⟩
      · have hmono1 := ladderStep_monoOn κ' ht.1 (htop'_u t)
        have hmono2 := ladderStep_monoOn κ' ht.2 (htop'_u (G.u_hi p))
        have hhi_diff := hdiff_U (G.u_hi p) (G.hu_hi_U p)
        have hp_pos : 0 < p.1.2.val.toReal :=
          G.ha₀_pos.trans (G.hS_props p.1 p.2).2.2.2.2.2
        have hmid_eq_p : ladderStep κ (G.u_mid p) = p.1.2.val.toReal := by
          refine le_antisymm
            (ladderStep_le_of_forall_pts hκ (htop_u (G.u_mid p)) hp_pos fun q hq hqm ↦ ?_)
            (mem_pts_imp_le_ladderStep hκ (htop_u (G.u_mid p)) ((G.hS_mem p.1).mp p.2).1
              (G.hu_mid_gt p).le hp_pos le_rfl)
          by_cases hqa₀ : q.2.val.toReal ≤ G.a₀
          · linarith [(G.hS_props p.1 p.2).2.2.2.2.2]
          · by_cases hqp : q = p.1
            · rw [hqp]
            · have hq_lo : revI q.1 ≤ G.u_lo p := le_of_not_ge fun hgt ↦
                hno_other_S p q (hmem_S q hq (not_le.mp hqa₀)) hqp
                  ⟨hgt, hqm.trans (G.hu_hi_gt p).le⟩
              exact (mem_pts_imp_le_ladderStep hκ (htop_u (G.u_lo p)) hq hq_lo
                (G.ha₀_pos.trans (not_le.mp hqa₀)) le_rfl).trans hjump.le
        have hhi_eq_mid : ladderStep κ (G.u_hi p) = ladderStep κ (G.u_mid p) := by
          refine le_antisymm ?_ (ladderStep_monoOn κ (G.hu_hi_gt p).le (htop_u (G.u_hi p)))
          rw [hmid_eq_p]
          refine ladderStep_le_of_forall_pts hκ (htop_u (G.u_hi p)) hp_pos fun q hq hqh ↦ ?_
          by_cases hqa₀ : q.2.val.toReal ≤ G.a₀
          · linarith [(G.hS_props p.1 p.2).2.2.2.2.2]
          · by_cases hqp : q = p.1
            · rw [hqp]
            · have hq_lo : revI q.1 ≤ G.u_lo p := le_of_not_ge fun hgt ↦
                hno_other_S p q (hmem_S q hq (not_le.mp hqa₀)) hqp ⟨hgt, hqh⟩
              exact (mem_pts_imp_le_ladderStep hκ (htop_u (G.u_lo p)) hq hq_lo
                (G.ha₀_pos.trans (not_le.mp hqa₀)) le_rfl).trans hjump.le
        rw [abs_le] at hhi_diff ⊢
        exact ⟨by linarith [G.hy_lo_gt p, G.hδ_le], by linarith⟩
    · push Not at hjump
      refine ⟨revI p.1.1, G.hu_lo_lt p, (G.hu_mid_gt p).trans (G.hu_hi_gt p), fun t ht ↦ ?_,
        fun t ht ↦ ?_⟩
      all_goals
        have hhi_le : ladderStep κ (G.u_hi p) ≤ max G.a₀ (ladderStep κ (G.u_lo p)) := by
          refine ladderStep_le_of_forall_pts hκ (htop_u (G.u_hi p))
            (lt_of_lt_of_le G.ha₀_pos (le_max_left _ _)) fun q hq hqh ↦ ?_
          by_cases hqa₀ : q.2.val.toReal ≤ G.a₀
          · exact hqa₀.trans (le_max_left _ _)
          · by_cases hqp : q = p.1
            · rw [hqp]; exact hjump.trans (le_max_right _ _)
            · have hq_lo : revI q.1 ≤ G.u_lo p := le_of_not_ge fun hgt ↦
                hno_other_S p q (hmem_S q hq (not_le.mp hqa₀)) hqp ⟨hgt, hqh⟩
              exact (mem_pts_imp_le_ladderStep hκ (htop_u (G.u_lo p)) hq hq_lo
                (G.ha₀_pos.trans (not_le.mp hqa₀)) le_rfl).trans (le_max_right _ _)
        have hhi_add : ladderStep κ (G.u_hi p) ≤ ladderStep κ (G.u_lo p) + r / 4 := by
          rcases le_max_iff.mp hhi_le with h1 | h2 <;>
            linarith [G.ha₀_lt, ladderStep_nonneg κ (G.u_lo p)]
        have hmono_k2 := ladderStep_monoOn κ ((G.hu_lo_lt p).le.trans (G.hu_mid_gt p).le)
          (htop_u (G.u_mid p))
        have hmono_k3 := ladderStep_monoOn κ (G.hu_hi_gt p).le (htop_u (G.u_hi p))
        have hmono'_lo := ladderStep_monoOn κ' (u₁ := G.u_lo p)
          (by first | exact ht.1 | exact (G.hu_lo_lt p).le.trans ht.1) (htop'_u t)
        have hmono'_hi := ladderStep_monoOn κ'
          (by
            first
            | exact ht.2.le.trans ((G.hu_mid_gt p).trans (G.hu_hi_gt p)).le
            | exact ht.2)
          (htop'_u (G.u_hi p))
        have hlo_d := abs_le.mp (hdiff_U (G.u_lo p) (G.hu_lo_U p))
        have hhi_d := abs_le.mp (hdiff_U (G.u_hi p) (G.hu_hi_U p))
        rcases hlo_d with ⟨hlo1, hlo2⟩
        rcases hhi_d with ⟨hhi1, hhi2⟩
        rw [abs_le]; exact ⟨by linarith, by linarith⟩
  choose v hv_lo_lt hv_hi_gt hv_left hv_right using hex_vp
  let f_tc : G.S → ProbabilityTheory.TimeChange01 := fun p ↦
    bumpTimeChange (G.hu_lo_lt p) ((G.hu_mid_gt p).trans (G.hu_hi_gt p))
      (hv_lo_lt p) (hv_hi_gt p)
  let lam : ProbabilityTheory.TimeChange01 := composeTimeChangeList f_tc G.S.attach.toList
  obtain ⟨hlam_out, hlam_in⟩ := composeTimeChangeList_apply_of_disjoint f_tc G.u_lo G.u_hi
    (Finset.nodup_toList _) hdisj_Icc
    (fun p _ t ht ↦ by
      rcases not_and_or.mp ht with hlt | hgt
      · exact bumpTimeChange_apply_of_le_left _ _ _ _ (le_of_not_ge hlt)
      · exact bumpTimeChange_apply_of_right_le _ _ _ _ (le_of_not_ge hgt))
    (fun p _ t ht ↦ bumpTimeChange_mem_Icc _ _ _ _ ht.1 ht.2)
  let B_pts : Finset I := {0, 1} ∪ G.S.attach.image G.u_lo ∪ G.S.attach.image G.u_hi
  have hB_sub_U : B_pts ⊆ G.U_set := by
    intro u hu; simp only [B_pts, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton, Finset.mem_image] at hu ⊢
    rcases hu with ((rfl | rfl) | ⟨p, _, rfl⟩) | ⟨p, _, rfl⟩
    · exact G.h0_U
    · exact G.h1_U
    · exact G.hu_lo_U p
    · exact G.hu_hi_U p
  have hcost : ProbabilityTheory.skorokhodJ1Cost (ladderFunctional κ') (ladderFunctional κ) lam ≤
      3 * r / 4 := by
    refine ProbabilityTheory.skorokhodJ1Cost_le (fun t ↦ ?_) (fun t ↦ ?_)
    · by_cases hex : ∃ p ∈ G.S.attach.toList, t ∈ Set.Icc (G.u_lo p) (G.u_hi p)
      · rcases hex with ⟨p, hp, ht⟩
        rw [hlam_in p hp t ht]
        have hmem := bumpTimeChange_mem_Icc (G.hu_lo_lt p) ((G.hu_mid_gt p).trans (G.hu_hi_gt p))
          (hv_lo_lt p) (hv_hi_gt p) ht.1 ht.2
        have h1 : |(t : ℝ) - (revI p.1.1 : ℝ)| ≤ G.δ / 2 := abs_le.mpr
          ⟨by linarith [Subtype.coe_le_coe.mpr ht.1, G.hu_lo_gt p],
           by linarith [Subtype.coe_le_coe.mpr ht.2, G.hu_hi_lt p]⟩
        have h2 : |(f_tc p t : ℝ) - (revI p.1.1 : ℝ)| ≤ G.δ / 2 := abs_le.mpr
          ⟨by linarith [Subtype.coe_le_coe.mpr hmem.1, G.hu_lo_gt p],
           by linarith [Subtype.coe_le_coe.mpr hmem.2, G.hu_hi_lt p]⟩
        have htri := abs_sub_le (f_tc p t : ℝ) (revI p.1.1 : ℝ) (t : ℝ)
        rw [abs_sub_comm (revI p.1.1 : ℝ) (t : ℝ)] at htri
        linarith [G.hδ_le]
      · push Not at hex
        rw [hlam_out t hex, sub_self, abs_zero]
        positivity
    · rw [ladderFunctional_apply_of_top_lt htop' (lam t),
        ladderFunctional_apply_of_top_lt (by rw [hκ.top_measure_eq_zero]; norm_num) t]
      by_cases hex : ∃ p ∈ G.S.attach.toList, t ∈ Set.Icc (G.u_lo p) (G.u_hi p)
      · rcases hex with ⟨p, hp, ht⟩
        rw [hlam_in p hp t ht]
        have hmem := bumpTimeChange_mem_Icc (G.hu_lo_lt p) ((G.hu_mid_gt p).trans (G.hu_hi_gt p))
          (hv_lo_lt p) (hv_hi_gt p) ht.1 ht.2
        by_cases ht_lt : t < revI p.1.1
        · have hlam_lt : f_tc p t < v p := by
            rw [← bumpTimeChange_apply_mid (G.hu_lo_lt p)
              ((G.hu_mid_gt p).trans (G.hu_hi_gt p)) (hv_lo_lt p) (hv_hi_gt p)]
            exact (f_tc p).strictMono ht_lt
          have h1 := abs_le.mp (hv_left p (f_tc p t) ⟨hmem.1, hlam_lt⟩)
          have h2 := abs_le.mp (hconst_no_atom (G.u_lo p) t ht.1 fun q hqS ⟨hq1, hq2⟩ ↦ by
            by_cases hqp : q = p.1
            · subst hqp; exact not_lt_of_ge hq2 ht_lt
            · exact hno_other_S p q hqS hqp ⟨hq1.le, hq2.trans ht.2⟩)
          rw [abs_le]; exact ⟨by linarith [G.ha₀_lt], by linarith [G.ha₀_lt]⟩
        · push Not at ht_lt
          have hv_le : v p ≤ f_tc p t := by
            rw [← bumpTimeChange_apply_mid (G.hu_lo_lt p)
              ((G.hu_mid_gt p).trans (G.hu_hi_gt p)) (hv_lo_lt p) (hv_hi_gt p)]
            exact (f_tc p).monotone ht_lt
          have h1 := abs_le.mp (hv_right p (f_tc p t) ⟨hv_le, hmem.2⟩)
          have hno_mid_t :
              ∀ q ∈ G.S, ¬ (min t (G.u_mid p) < revI q.1 ∧ revI q.1 ≤ max t (G.u_mid p)) := by
            intro q hqS ⟨hq1, hq2⟩
            have hgt_rev : revI p.1.1 < revI q.1 :=
              lt_of_le_of_lt (le_min ht_lt (G.hu_mid_gt p).le) hq1
            have hqp : q ≠ p.1 := fun heq ↦ by subst heq; exact lt_irrefl _ hgt_rev
            exact hno_other_S p q hqS hqp ⟨(G.hu_lo_lt p).le.trans hgt_rev.le,
              hq2.trans (max_le ht.2 (G.hu_hi_gt p).le)⟩
          have h2 := abs_le.mp (hconst_no_atom (min t (G.u_mid p)) (max t (G.u_mid p))
            (min_le_max) hno_mid_t)
          rcases h1 with ⟨h1a, h1b⟩
          have hcases := le_total t (G.u_mid p)
          rw [abs_le]
          rcases hcases with htm | hmt
          · rw [min_eq_left htm, max_eq_right htm] at h2
            rcases h2 with ⟨h2a, h2b⟩
            exact ⟨by linarith [G.ha₀_lt], by linarith [G.ha₀_lt]⟩
          · rw [min_eq_right hmt, max_eq_left hmt] at h2
            rcases h2 with ⟨h2a, h2b⟩
            exact ⟨by linarith [G.ha₀_lt], by linarith [G.ha₀_lt]⟩
      · push Not at hex
        rw [hlam_out t hex]
        let L_set := B_pts.filter (· ≤ t)
        let R_set := B_pts.filter (t ≤ ·)
        have hL_ne : L_set.Nonempty :=
          ⟨0, Finset.mem_filter.mpr ⟨by simp [B_pts], unitInterval.nonneg'⟩⟩
        have hR_ne : R_set.Nonempty :=
          ⟨1, Finset.mem_filter.mpr ⟨by simp [B_pts], unitInterval.le_one'⟩⟩
        let uL := L_set.max' hL_ne
        let uR := R_set.min' hR_ne
        have huL_mem : uL ∈ L_set := Finset.max'_mem L_set hL_ne
        have huR_mem : uR ∈ R_set := Finset.min'_mem R_set hR_ne
        have huL_le : uL ≤ t := (Finset.mem_filter.mp huL_mem).2
        have hle_uR : t ≤ uR := (Finset.mem_filter.mp huR_mem).2
        have hcL := abs_le.mp (hconst_no_atom uL t huL_le fun q hqS ⟨hq1, hq2⟩ ↦ by
          let qS : G.S := ⟨q, hqS⟩
          have hnot_Icc := hex qS (Finset.mem_toList.mpr (Finset.mem_attach G.S qS))
          have hhi_lt_t : G.u_hi qS < t := lt_of_not_ge fun hle ↦
            hnot_Icc ⟨(G.hu_lo_lt qS).le.trans hq2, hle⟩
          have hhi_le_uL : G.u_hi qS ≤ uL := Finset.le_max' L_set (G.u_hi qS)
            (Finset.mem_filter.mpr ⟨by simp [B_pts], hhi_lt_t.le⟩)
          exact not_lt_of_ge hhi_le_uL (hq1.trans ((G.hu_mid_gt qS).trans (G.hu_hi_gt qS))))
        have hcR := abs_le.mp (hconst_no_atom t uR hle_uR fun q hqS ⟨hq1, hq2⟩ ↦ by
          let qS : G.S := ⟨q, hqS⟩
          have hnot_Icc := hex qS (Finset.mem_toList.mpr (Finset.mem_attach G.S qS))
          have ht_lt_lo : t < G.u_lo qS := lt_of_not_ge fun hle ↦
            hnot_Icc ⟨hle, hq1.le.trans ((G.hu_mid_gt qS).trans (G.hu_hi_gt qS)).le⟩
          have huR_le_lo : uR ≤ G.u_lo qS := Finset.min'_le R_set (G.u_lo qS)
            (Finset.mem_filter.mpr ⟨by simp [B_pts], ht_lt_lo.le⟩)
          exact lt_irrefl _ ((hq2.trans huR_le_lo).trans_lt (G.hu_lo_lt qS)))
        have hdL := abs_le.mp (hdiff_U uL (hB_sub_U (Finset.mem_filter.mp huL_mem).1))
        have hdR := abs_le.mp (hdiff_U uR (hB_sub_U (Finset.mem_filter.mp huR_mem).1))
        have hmL := ladderStep_monoOn κ' huL_le (htop'_u t)
        have hmR := ladderStep_monoOn κ' hle_uR (htop'_u uR)
        rw [abs_le]; exact ⟨by linarith [G.ha₀_lt], by linarith [G.ha₀_lt]⟩
  rw [SkorokhodD01.dist_eq]
  exact ((ProbabilityTheory.skorokhodJ1Dist_le_cost _ _ lam).trans hcost).trans_lt (by linarith)

/-- Vague continuity of the ladder process map $L(\kappa)$ within the space of integer-valued
point configurations at every $\kappa$ in `IsSimpleDistinctConfig`
(`main.tex:301-303`). -/
theorem continuousWithinAt_ladderFunctional {κ : LocallyFiniteMeasure (I × RPlus)}
    (hκ : IsSimpleDistinctConfig κ) :
    ContinuousWithinAt ladderFunctional
      { κ' : LocallyFiniteMeasure (I × RPlus) | (κ' : Measure (I × RPlus)).IsIntegerValued } κ := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  let r : ℝ := min ε (1 / 2)
  have hr_pos : 0 < r := lt_min hε (by norm_num)
  obtain ⟨G⟩ := exists_ladderGrid hκ hr_pos
  have hev_top : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      (κ' : Measure (I × RPlus)) (Set.univ ×ˢ {RPlus.top}) < 1 / 2 := by
    have hcomp := IsCompact.prod (isCompact_univ : IsCompact (Set.univ : Set I))
      (Set.finite_singleton RPlus.top).isCompact
    exact (LocallyFiniteMeasure.tendsto_measure_of_null_frontier (tendsto_id (x := 𝓝 κ))
      (MeasurableSet.univ.prod (measurableSet_singleton RPlus.top))
      (by rw [hcomp.isClosed.closure_eq]; exact hcomp)
      (measure_mono_null
        (by have h := frontier_subset_closure (s := (Set.univ : Set I) ×ˢ {RPlus.top})
            rwa [hcomp.isClosed.closure_eq] at h)
        hκ.top_measure_eq_zero)).eventually_lt_const (by rw [hκ.top_measure_eq_zero]; norm_num)
  have hev_grid : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
      ∀ u ∈ G.U_set, ∀ y ∈ G.Y_set, ∀ (hy : 0 < y),
        (((κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) = 0 ∧
            (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) < 1 / 4) ∨
         (1 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) ∧
            3 / 4 ≤ (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy))) ∧
        ((κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) = 1 →
            (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy) < 9 / 8) := by
    rw [Filter.eventually_all_finset]; intro u hu
    rw [Filter.eventually_all_finset]; intro y hy
    have hy_pos := G.hY_pos y hy
    have htend := tendsto_measure_Ici_prod_tailSet hκ (revI u) hy_pos (G.hU_av u hu)
      (G.hY_av y hy hy_pos)
    have h1 : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
        (((κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy_pos) = 0 ∧
            (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy_pos) < 1 / 4) ∨
         (1 ≤ (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy_pos) ∧
            3 / 4 ≤ (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy_pos))) := by
      rcases eq_or_ne ((κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy_pos)) 0
        with h0 | hne
      · exact (htend.eventually_lt_const (by rw [h0]; norm_num)).mono fun _ h ↦ Or.inl ⟨h0, h⟩
      · have hge1 := one_le_of_isIntegerValued_ne_zero hκ.isIntegerValued hne
        have h34_lt1 : (3 / 4 : ℝ≥0∞) < 1 := by
          rw [ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
          norm_num
        exact (Filter.Tendsto.eventually_const_lt (lt_of_lt_of_le h34_lt1 hge1) htend).mono
          fun _ h ↦ Or.inr ⟨hge1, h.le⟩
    have h2 : ∀ᶠ κ' : LocallyFiniteMeasure (I × RPlus) in 𝓝 κ,
        (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy_pos) = 1 →
          (κ' : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy_pos) < 9 / 8 := by
      by_cases hm1 : (κ : Measure (I × RPlus)) (Set.Ici (revI u) ×ˢ tailSet y hy_pos) = 1
      · refine (htend.eventually_lt_const ?_).mono fun _ h _ ↦ h
        rw [hm1, ENNReal.lt_div_iff_mul_lt (Or.inl (by norm_num)) (Or.inl ENNReal.ofNat_ne_top)]
        norm_num
      · exact Filter.Eventually.of_forall fun _ h ↦ absurd h hm1
    filter_upwards [h1, h2] with κ' h1' h2' _; exact ⟨h1', h2'⟩
  rw [eventually_nhdsWithin_iff]
  exact (hev_top.and hev_grid).mono fun κ' ⟨htop', hgrid'⟩ hκ'_int ↦
    dist_ladderFunctional_lt_of_grid hκ hκ'_int hr_pos (min_le_left _ _) G htop' hgrid'

end LadderContinuity

end Papers.arxiv_2503_02473
