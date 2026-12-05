module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ian M. Musson, "Catalan numbers and a
   conjecture on the maximum composition length of a Kac module", arXiv:2509.10868,
   https://arxiv.org/abs/2509.10868. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_10868.WeightCapDiagrams
public import Papers.arxiv_2509_10868.TallyAndMoves
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LocalExtr

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.LinearAlgebra.AffineSpace.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Extrema of Tally Functions and Bounds on Potential Moves

This module formalizes Subsections 2.4–2.5 (and the tally-extremum remarks of Section 1.3) of
Ian M. Musson, *Catalan numbers and a conjecture on the maximum composition length of a Kac
module* (`arXiv:2509.10868`).

## Source correspondence

* Section 1.3 (EVT remarks): `card_localMax_eq_card_localMin`, `finite_tallyReal_zeros`,
  `not_localExtremum_of_not_int`.
* Subsection 2.4 (4-way partition of `ℤ`): `localMaxSet`, `localMinSet`, `slopePosSet`,
  `slopeNegSet`, `localMax`, `localMin`, `slopePos`, `slopeNegOn`, `slopeNegSet_nonempty`,
  `localMaxSet_union_localMinSet_union_slopePosSet_union_slopeNegSet`.
* `Lemma 2.12` (`\label{LE1}`, Eqs. `(2.9)`–`(2.10)`): `supp_eq_localMax_union_slopePos`,
  `disjoint_localMax_slopePos`, `supportInterval_dots_eq_localMin_union_slopeNegOn`,
  `disjoint_localMin_slopeNegOn`, `one_le_card_localMin`,
  `card_localMin_eq_one_iff_shiftEq_kostantWeight`.
* `Lemma 2.13`: `card_potentialMoves_le_pred_of_slopePos_nonempty`,
  `potentialMoves_eq_Icc_of_slopePos_empty_of_slopeNegOn_nonempty`,
  `card_potentialMoves_le_pred_of_slopeNegOn_nonempty`.
* `Proposition 1.4`: `isZigzag_iff_slopePos_empty_and_slopeNegOn_empty`,
  `potentialMoves_of_isZigzag`, `potentialMoves_standardWeight`,
  `card_potentialMoves_standardWeight`, `card_potentialMovesStar_le`,
  `card_potentialMovesStar_eq_iff`.

## Formalization Notes

* `Lemma 2.13(a)`: The proof assumes all zeros in
  `S = {b ∈ T_f⁻¹(0) | b ≤ a, f(b) = ·}` lie in `𝕀 = [a_1 - 1, a_r]`, whereas e.g.
  `f = (1, 2)` has `-1 ∈ S \ 𝕀`. The theorem itself holds by mapping each `b ∈ S` to the right
  endpoint of its maximal `·`-run (`min {x ∈ f⁻¹(×) | b < x} - 1 ∈ localMin f hr`), which is
  injective because `tally` strictly decreases along `·`-runs.
* `Lemma 2.13(b)`: The statement writes `f_- ≠ ∅` instead of `f_- ∩ 𝕀 ≠ ∅`.
  Since `f_-` is always nonempty (`slopeNegSet_nonempty`), the literal hypothesis holds even for
  the standard alternating weight (`lemma213b_unrestricted_counterexample`). The proof itself
  uses a maximal `c ∈ f_- ∩ 𝕀`, giving the repaired statement
  `card_potentialMoves_le_pred_of_slopeNegOn_nonempty`.
-/

public section

namespace Papers.arxiv_2509_10868

open Finset

/-! ### Local extrema and derivative-slope sets -/

/-- The set of integers at which the continuous tally function attains a local maximum. -/
noncomputable def localMaxSet (f : WeightFn) (hr : 0 < f.atypicality) : Set ℤ :=
  {b : ℤ | IsLocalMax (tallyReal f hr) (b : ℝ)}

/-- The set of integers at which the continuous tally function attains a local minimum. -/
noncomputable def localMinSet (f : WeightFn) (hr : 0 < f.atypicality) : Set ℤ :=
  {b : ℤ | IsLocalMin (tallyReal f hr) (b : ℝ)}

/-- The set of integers at which the continuous tally function has derivative `+1`. -/
noncomputable def slopePosSet (f : WeightFn) (hr : 0 < f.atypicality) : Set ℤ :=
  {b : ℤ | HasDerivAt (tallyReal f hr) 1 (b : ℝ)}

/-- The set of integers at which the continuous tally function has derivative `-1`. -/
noncomputable def slopeNegSet (f : WeightFn) (hr : 0 < f.atypicality) : Set ℤ :=
  {b : ℤ | HasDerivAt (tallyReal f hr) (-1) (b : ℝ)}

theorem localMaxSet_def (f : WeightFn) (hr : 0 < f.atypicality) :
    localMaxSet f hr = {b : ℤ | IsLocalMax (tallyReal f hr) (b : ℝ)} := by rfl

theorem localMinSet_def (f : WeightFn) (hr : 0 < f.atypicality) :
    localMinSet f hr = {b : ℤ | IsLocalMin (tallyReal f hr) (b : ℝ)} := by rfl

theorem slopePosSet_def (f : WeightFn) (hr : 0 < f.atypicality) :
    slopePosSet f hr = {b : ℤ | HasDerivAt (tallyReal f hr) 1 (b : ℝ)} := by rfl

theorem slopeNegSet_def (f : WeightFn) (hr : 0 < f.atypicality) :
    slopeNegSet f hr = {b : ℤ | HasDerivAt (tallyReal f hr) (-1) (b : ℝ)} := by rfl

private theorem kthCross_eq_of_eq {f g : WeightFn} (h : f = g) (k : Fin f.atypicality) :
    f.kthCross k = g.kthCross (k.cast (congrArg WeightFn.atypicality h)) := by
  subst h; rfl

private theorem eq_false_of_maxCross_lt {f : WeightFn} (hr : 0 < f.atypicality) {x : ℤ}
    (hx : f.maxCross hr < x) : f x = false := by
  by_contra h
  have := WeightFn.le_maxCross_of_mem_supp hr
    (WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false h))
  omega

private theorem hasDerivAt_tallyReal_int_iff (f : WeightFn) (hr : 0 < f.atypicality)
    (b : ℤ) (k : ℝ) :
    HasDerivAt (tallyReal f hr) k (b : ℝ) ↔
      k = (if f b = true then (1 : ℝ) else -1) ∧
      k = (if f (b + 1) = true then (1 : ℝ) else -1) := by
  set s₁ : ℝ := if f b = true then 1 else -1
  set s₂ : ℝ := if f (b + 1) = true then 1 else -1
  constructor
  · intro h
    have htend : Filter.Tendsto (slope (tallyReal f hr) (b : ℝ))
        (nhdsWithin (b : ℝ) {(b : ℝ)}ᶜ) (nhds k) :=
      hasDerivAt_iff_tendsto_slope.mp h
    have hright : Filter.Tendsto (slope (tallyReal f hr) (b : ℝ))
        (nhdsWithin (b : ℝ) (Set.Ioo (b : ℝ) ((b : ℝ) + 1))) (nhds s₂) := by
      refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_
      have hne : x - (b : ℝ) ≠ 0 := by linarith [hx.1]
      rw [slope_def_field, tallyReal_int,
        tallyReal_eq_on_Icc f hr b (Set.Ioo_subset_Icc_self hx)]
      field_simp [hne]
      ring
    have hleft : Filter.Tendsto (slope (tallyReal f hr) (b : ℝ))
        (nhdsWithin (b : ℝ) (Set.Ioo ((b : ℝ) - 1) (b : ℝ))) (nhds s₁) := by
      refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_of_mem self_mem_nhdsWithin fun x hx => ?_
      have hne : x - (b : ℝ) ≠ 0 := by linarith [hx.2]
      rw [slope_def_field, tallyReal_int,
        tallyReal_eq_on_Icc_pred f hr b (Set.Ioo_subset_Icc_self hx)]
      field_simp [hne]
      ring
    have hne_r : (nhdsWithin (b : ℝ) (Set.Ioo (b : ℝ) ((b : ℝ) + 1))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo (by linarith : (b : ℝ) ≠ (b : ℝ) + 1)]; exact ⟨le_rfl, by linarith⟩)
    have hne_l : (nhdsWithin (b : ℝ) (Set.Ioo ((b : ℝ) - 1) (b : ℝ))).NeBot :=
      mem_closure_iff_nhdsWithin_neBot.mp
        (by rw [closure_Ioo (by linarith : (b : ℝ) - 1 ≠ (b : ℝ))]; exact ⟨by linarith, le_rfl⟩)
    have hle_r : nhdsWithin (b : ℝ) (Set.Ioo (b : ℝ) ((b : ℝ) + 1)) ≤
        nhdsWithin (b : ℝ) {(b : ℝ)}ᶜ :=
      nhdsWithin_mono _ fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hx.1]
    have hle_l : nhdsWithin (b : ℝ) (Set.Ioo ((b : ℝ) - 1) (b : ℝ)) ≤
        nhdsWithin (b : ℝ) {(b : ℝ)}ᶜ :=
      nhdsWithin_mono _ fun x hx => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        linarith [hx.2]
    exact ⟨tendsto_nhds_unique (htend.mono_left hle_l) hleft,
      tendsto_nhds_unique (htend.mono_left hle_r) hright⟩
  · rintro ⟨rfl, hs⟩
    have hlin : HasDerivAt (fun y : ℝ => (tally f hr b : ℝ) + s₁ * (y - b)) (s₁ * 1) (b : ℝ) :=
      (((hasDerivAt_id (b : ℝ)).sub_const (b : ℝ)).const_mul s₁).const_add (tally f hr b : ℝ)
    rw [mul_one] at hlin
    refine hlin.congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        (b : ℝ) ∈ Set.Ioo ((b : ℝ) - 1) ((b : ℝ) + 1))) fun x hx => ?_)
    by_cases hxb : x ≤ (b : ℝ)
    · rw [tallyReal_eq_on_Icc_pred f hr b ⟨hx.1.le, hxb⟩]
      ring
    · rw [tallyReal_eq_on_Icc f hr b ⟨le_of_not_ge hxb, hx.2.le⟩]
      dsimp only [s₂] at hs
      rw [← hs]

theorem mem_localMaxSet_iff (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    b ∈ localMaxSet f hr ↔ f b = true ∧ f (b + 1) = false := by
  rw [localMaxSet_def, Set.mem_ofPred_eq]
  constructor
  · intro hmax
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hmax
    set ε : ℝ := min (δ / 2) (1 / 2)
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_le : ε ≤ 1 / 2 := min_le_right _ _
    have hl := hd (y := (b : ℝ) - ε) (by
      rw [Real.dist_eq, show (b : ℝ) - ε - b = -ε by ring, abs_neg, abs_of_pos hε]; exact hε_lt)
    have hr' := hd (y := (b : ℝ) + ε) (by
      rw [Real.dist_eq, show (b : ℝ) + ε - b = ε by ring, abs_of_pos hε]; exact hε_lt)
    rw [tallyReal_int, tallyReal_eq_on_Icc_pred f hr b ⟨by linarith, by linarith⟩] at hl
    rw [tallyReal_int, tallyReal_eq_on_Icc f hr b ⟨by linarith, by linarith⟩] at hr'
    constructor
    · cases hfb : f b
      · rw [hfb] at hl; simp at hl; linarith
      · rfl
    · cases hfb1 : f (b + 1)
      · rfl
      · rw [hfb1] at hr'; simp at hr'; linarith
  · rintro ⟨hfb, hfb1⟩
    refine Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        (b : ℝ) ∈ Set.Ioo ((b : ℝ) - 1) ((b : ℝ) + 1))) fun x hx => ?_
    rw [tallyReal_int]
    by_cases hxb : x ≤ (b : ℝ)
    · rw [tallyReal_eq_on_Icc_pred f hr b ⟨hx.1.le, hxb⟩, hfb]; simp; linarith
    · rw [tallyReal_eq_on_Icc f hr b ⟨le_of_not_ge hxb, hx.2.le⟩, hfb1]; simp; linarith

theorem mem_localMinSet_iff (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    b ∈ localMinSet f hr ↔ f b = false ∧ f (b + 1) = true := by
  rw [localMinSet_def, Set.mem_ofPred_eq]
  constructor
  · intro hmin
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hmin
    set ε : ℝ := min (δ / 2) (1 / 2)
    have hε : 0 < ε := lt_min (by linarith) (by norm_num)
    have hε_lt : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε_le : ε ≤ 1 / 2 := min_le_right _ _
    have hl := hd (y := (b : ℝ) - ε) (by
      rw [Real.dist_eq, show (b : ℝ) - ε - b = -ε by ring, abs_neg, abs_of_pos hε]; exact hε_lt)
    have hr' := hd (y := (b : ℝ) + ε) (by
      rw [Real.dist_eq, show (b : ℝ) + ε - b = ε by ring, abs_of_pos hε]; exact hε_lt)
    rw [tallyReal_int, tallyReal_eq_on_Icc_pred f hr b ⟨by linarith, by linarith⟩] at hl
    rw [tallyReal_int, tallyReal_eq_on_Icc f hr b ⟨by linarith, by linarith⟩] at hr'
    constructor
    · cases hfb : f b
      · rfl
      · rw [hfb] at hl; simp at hl; linarith
    · cases hfb1 : f (b + 1)
      · rw [hfb1] at hr'; simp at hr'; linarith
      · rfl
  · rintro ⟨hfb, hfb1⟩
    refine Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ :
        (b : ℝ) ∈ Set.Ioo ((b : ℝ) - 1) ((b : ℝ) + 1))) fun x hx => ?_
    rw [tallyReal_int]
    by_cases hxb : x ≤ (b : ℝ)
    · rw [tallyReal_eq_on_Icc_pred f hr b ⟨hx.1.le, hxb⟩, hfb]; simp; linarith
    · rw [tallyReal_eq_on_Icc f hr b ⟨le_of_not_ge hxb, hx.2.le⟩, hfb1]; simp; linarith

theorem mem_slopePosSet_iff (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    b ∈ slopePosSet f hr ↔ f b = true ∧ f (b + 1) = true := by
  rw [slopePosSet_def, Set.mem_ofPred_eq, hasDerivAt_tallyReal_int_iff]
  cases f b <;> cases f (b + 1) <;> norm_num

theorem mem_slopeNegSet_iff (f : WeightFn) (hr : 0 < f.atypicality) (b : ℤ) :
    b ∈ slopeNegSet f hr ↔ f b = false ∧ f (b + 1) = false := by
  rw [slopeNegSet_def, Set.mem_ofPred_eq, hasDerivAt_tallyReal_int_iff]
  cases f b <;> cases f (b + 1) <;> norm_num

theorem slopeNegSet_nonempty (f : WeightFn) (hr : 0 < f.atypicality) :
    (slopeNegSet f hr).Nonempty := by
  refine ⟨f.maxCross hr + 1, (mem_slopeNegSet_iff f hr _).mpr ⟨?_, ?_⟩⟩
  · exact eq_false_of_maxCross_lt hr (by omega)
  · exact eq_false_of_maxCross_lt hr (by omega)

/-- No non-integer real point is a local maximum or local minimum of `tallyReal f hr`. -/
theorem not_localExtremum_of_not_int (f : WeightFn) (hr : 0 < f.atypicality) {x : ℝ}
    (hx : ∀ b : ℤ, (b : ℝ) ≠ x) :
    ¬ IsLocalMax (tallyReal f hr) x ∧ ¬ IsLocalMin (tallyReal f hr) x := by
  set b : ℤ := ⌊x⌋
  have hbx : (b : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (hx b)
  have hxb1 : x < (b : ℝ) + 1 := Int.lt_floor_add_one x
  have hlin : ∀ {δ : ℝ}, 0 < δ →
      ∃ y₁ y₂ : ℝ, dist y₁ x < δ ∧ dist y₂ x < δ ∧
        tallyReal f hr y₁ < tallyReal f hr x ∧ tallyReal f hr x < tallyReal f hr y₂ := by
    intro δ hδ
    set ε : ℝ := min (δ / 2) (min ((x - b) / 2) (((b : ℝ) + 1 - x) / 2))
    have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by linarith))
    have hε1 : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hε2 : ε ≤ (x - b) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    have hε3 : ε ≤ ((b : ℝ) + 1 - x) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    have hx_eq := tallyReal_eq_on_Icc f hr b ⟨hbx.le, hxb1.le⟩
    have hm_eq := tallyReal_eq_on_Icc f hr b ⟨by linarith, by linarith⟩ (x := x - ε)
    have hp_eq := tallyReal_eq_on_Icc f hr b ⟨by linarith, by linarith⟩ (x := x + ε)
    have hdm : dist (x - ε) x < δ := by
      rw [Real.dist_eq, show x - ε - x = -ε by ring, abs_neg, abs_of_pos hε]; exact hε1
    have hdp : dist (x + ε) x < δ := by
      rw [Real.dist_eq, show x + ε - x = ε by ring, abs_of_pos hε]; exact hε1
    cases hfb : f (b + 1)
    · rw [hfb] at hx_eq hm_eq hp_eq
      refine ⟨x + ε, x - ε, hdp, hdm, ?_, ?_⟩ <;> simp at hx_eq hm_eq hp_eq <;> linarith
    · rw [hfb] at hx_eq hm_eq hp_eq
      refine ⟨x - ε, x + ε, hdm, hdp, ?_, ?_⟩ <;> simp at hx_eq hm_eq hp_eq <;> linarith
  constructor
  · intro hmax
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hmax
    obtain ⟨_, y₂, _, hdy₂, _, hlt⟩ := hlin hδ
    exact not_lt_of_ge (hd hdy₂) hlt
  · intro hmin
    obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff.mp hmin
    obtain ⟨y₁, _, hdy₁, _, hlt, _⟩ := hlin hδ
    exact not_lt_of_ge (hd hdy₁) hlt

theorem localMaxSet_union_localMinSet_union_slopePosSet_union_slopeNegSet
    (f : WeightFn) (hr : 0 < f.atypicality) :
    localMaxSet f hr ∪ localMinSet f hr ∪ slopePosSet f hr ∪ slopeNegSet f hr = Set.univ := by
  ext b
  simp only [Set.mem_union, Set.mem_univ, iff_true, mem_localMaxSet_iff, mem_localMinSet_iff,
    mem_slopePosSet_iff, mem_slopeNegSet_iff]
  cases f b <;> cases f (b + 1) <;> simp

theorem disjoint_localMaxSet_localMinSet (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (localMaxSet f hr) (localMinSet f hr) := by
  rw [Set.disjoint_left]
  intro b h1 h2
  rw [mem_localMaxSet_iff] at h1; rw [mem_localMinSet_iff] at h2
  rw [h1.1] at h2; cases h2.1

theorem disjoint_localMaxSet_slopePosSet (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (localMaxSet f hr) (slopePosSet f hr) := by
  rw [Set.disjoint_left]
  intro b h1 h2
  rw [mem_localMaxSet_iff] at h1; rw [mem_slopePosSet_iff] at h2
  rw [h1.2] at h2; cases h2.2

theorem disjoint_localMaxSet_slopeNegSet (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (localMaxSet f hr) (slopeNegSet f hr) := by
  rw [Set.disjoint_left]
  intro b h1 h2
  rw [mem_localMaxSet_iff] at h1; rw [mem_slopeNegSet_iff] at h2
  rw [h1.1] at h2; cases h2.1

theorem disjoint_localMinSet_slopePosSet (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (localMinSet f hr) (slopePosSet f hr) := by
  rw [Set.disjoint_left]
  intro b h1 h2
  rw [mem_localMinSet_iff] at h1; rw [mem_slopePosSet_iff] at h2
  rw [h1.1] at h2; cases h2.1

theorem disjoint_localMinSet_slopeNegSet (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (localMinSet f hr) (slopeNegSet f hr) := by
  rw [Set.disjoint_left]
  intro b h1 h2
  rw [mem_localMinSet_iff] at h1; rw [mem_slopeNegSet_iff] at h2
  rw [h1.2] at h2; cases h2.2

theorem disjoint_slopePosSet_slopeNegSet (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (slopePosSet f hr) (slopeNegSet f hr) := by
  rw [Set.disjoint_left]
  intro b h1 h2
  rw [mem_slopePosSet_iff] at h1; rw [mem_slopeNegSet_iff] at h2
  rw [h1.1] at h2; cases h2.1

/-! ### Finite sets `localMax`, `localMin`, `slopePos`, and `slopeNegOn` -/

/-- The finite set of integer local maxima of `tallyReal f hr`. -/
noncomputable def localMax (f : WeightFn) (_hr : 0 < f.atypicality) : Finset ℤ :=
  f.supp.filter (fun b => f (b + 1) = false)

/-- The finite set of integer local minima of `tallyReal f hr`. -/
noncomputable def localMin (f : WeightFn) (hr : 0 < f.atypicality) : Finset ℤ :=
  (supportInterval f hr).filter (fun b => f b = false ∧ f (b + 1) = true)

/-- The finite set of integers where `tallyReal f hr` has derivative `+1`. -/
noncomputable def slopePos (f : WeightFn) (_hr : 0 < f.atypicality) : Finset ℤ :=
  f.supp.filter (fun b => f (b + 1) = true)

/-- The finite set of integers in `supportInterval f hr` where `tallyReal f hr` has
derivative `-1`. -/
noncomputable def slopeNegOn (f : WeightFn) (hr : 0 < f.atypicality) : Finset ℤ :=
  (supportInterval f hr).filter (fun b => f b = false ∧ f (b + 1) = false)

theorem localMax_def (f : WeightFn) (hr : 0 < f.atypicality) :
    localMax f hr = f.supp.filter (fun b => f (b + 1) = false) := by rfl

theorem localMin_def (f : WeightFn) (hr : 0 < f.atypicality) :
    localMin f hr = (supportInterval f hr).filter (fun b => f b = false ∧ f (b + 1) = true) := by
  rfl

theorem slopePos_def (f : WeightFn) (hr : 0 < f.atypicality) :
    slopePos f hr = f.supp.filter (fun b => f (b + 1) = true) := by rfl

theorem slopeNegOn_def (f : WeightFn) (hr : 0 < f.atypicality) :
    slopeNegOn f hr =
      (supportInterval f hr).filter (fun b => f b = false ∧ f (b + 1) = false) := by rfl

@[simp]
theorem mem_localMax {f : WeightFn} {hr : 0 < f.atypicality} {b : ℤ} :
    b ∈ localMax f hr ↔ f b = true ∧ f (b + 1) = false := by
  simp [localMax]

@[simp]
theorem mem_localMin {f : WeightFn} {hr : 0 < f.atypicality} {b : ℤ} :
    b ∈ localMin f hr ↔ f b = false ∧ f (b + 1) = true := by
  simp only [localMin, Finset.mem_filter, mem_supportInterval]
  refine ⟨fun h => h.2, fun ⟨hfb, hfb1⟩ => ⟨?_, hfb, hfb1⟩⟩
  have h1 := WeightFn.minCross_le_of_mem_supp hr (WeightFn.mem_supp.mpr hfb1)
  have h2 := WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr hfb1)
  omega

@[simp]
theorem mem_slopePos {f : WeightFn} {hr : 0 < f.atypicality} {b : ℤ} :
    b ∈ slopePos f hr ↔ f b = true ∧ f (b + 1) = true := by
  simp [slopePos]

@[simp]
theorem mem_slopeNegOn {f : WeightFn} {hr : 0 < f.atypicality} {b : ℤ} :
    b ∈ slopeNegOn f hr ↔ b ∈ supportInterval f hr ∧ f b = false ∧ f (b + 1) = false := by
  simp [slopeNegOn]

theorem coe_localMax_eq_localMaxSet (f : WeightFn) (hr : 0 < f.atypicality) :
    (localMax f hr : Set ℤ) = localMaxSet f hr := by
  ext b; simp [mem_localMaxSet_iff]

theorem coe_localMin_eq_localMinSet (f : WeightFn) (hr : 0 < f.atypicality) :
    (localMin f hr : Set ℤ) = localMinSet f hr := by
  ext b; simp [mem_localMinSet_iff]

theorem coe_slopePos_eq_slopePosSet (f : WeightFn) (hr : 0 < f.atypicality) :
    (slopePos f hr : Set ℤ) = slopePosSet f hr := by
  ext b; simp [mem_slopePosSet_iff]

theorem coe_slopeNegOn_eq_slopeNegSet_inter (f : WeightFn) (hr : 0 < f.atypicality) :
    (slopeNegOn f hr : Set ℤ) = slopeNegSet f hr ∩ (supportInterval f hr : Set ℤ) := by
  ext b; simp [mem_slopeNegSet_iff, and_comm]

/-! ### Support decompositions and equal extremum count -/

theorem supp_eq_localMax_union_slopePos (f : WeightFn) (hr : 0 < f.atypicality) :
    f.supp = localMax f hr ∪ slopePos f hr := by
  ext b
  simp only [WeightFn.mem_supp, Finset.mem_union, mem_localMax, mem_slopePos]
  cases f b <;> cases f (b + 1) <;> simp

theorem disjoint_localMax_slopePos (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (localMax f hr) (slopePos f hr) := by
  rw [Finset.disjoint_left]
  intro b h1 h2
  rw [mem_localMax] at h1; rw [mem_slopePos] at h2
  rw [h1.2] at h2; cases h2.2

theorem card_localMax_add_card_slopePos (f : WeightFn) (hr : 0 < f.atypicality) :
    (localMax f hr).card + (slopePos f hr).card = f.atypicality := by
  rw [WeightFn.atypicality_def, supp_eq_localMax_union_slopePos f hr,
    Finset.card_union_of_disjoint (disjoint_localMax_slopePos f hr)]

theorem supportInterval_dots_eq_localMin_union_slopeNegOn
    (f : WeightFn) (hr : 0 < f.atypicality) :
    (supportInterval f hr).filter (fun b => f b = false) =
      localMin f hr ∪ slopeNegOn f hr := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_union, mem_localMin, mem_slopeNegOn]
  constructor
  · rintro ⟨hbI, hfb⟩
    cases hfb1 : f (b + 1)
    · exact Or.inr ⟨hbI, hfb, rfl⟩
    · exact Or.inl ⟨hfb, rfl⟩
  · rintro (⟨hfb, hfb1⟩ | ⟨hbI, hfb, _⟩)
    · have h1 := WeightFn.minCross_le_of_mem_supp hr (WeightFn.mem_supp.mpr hfb1)
      have h2 := WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr hfb1)
      exact ⟨mem_supportInterval.mpr ⟨by omega, by omega⟩, hfb⟩
    · exact ⟨hbI, hfb⟩

theorem disjoint_localMin_slopeNegOn (f : WeightFn) (hr : 0 < f.atypicality) :
    Disjoint (localMin f hr) (slopeNegOn f hr) := by
  rw [Finset.disjoint_left]
  intro b h1 h2
  rw [mem_localMin] at h1; rw [mem_slopeNegOn] at h2
  rw [h1.2] at h2; cases h2.2.2

private theorem sum_Icc_sub_succ (g : ℤ → ℤ) {u v : ℤ} (huv : u ≤ v) :
    ∑ b ∈ Finset.Icc u v, (g b - g (b + 1)) = g u - g (v + 1) := by
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, v = u + n := ⟨(v - u).toNat, by omega⟩
  clear huv
  induction n with
  | zero => simp
  | succ n ih =>
    have hins : Finset.Icc u (u + ((n + 1 : ℕ) : ℤ)) =
        insert (u + (n : ℤ) + 1) (Finset.Icc u (u + (n : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; push_cast; omega
    have hnot : u + (n : ℤ) + 1 ∉ Finset.Icc u (u + (n : ℤ)) := by
      simp only [Finset.mem_Icc]; omega
    rw [hins, Finset.sum_insert hnot, ih,
      show u + ((n + 1 : ℕ) : ℤ) + 1 = u + (n : ℤ) + 1 + 1 by push_cast; ring]
    ring

/-- The continuous tally function has equally many integer local maxima and local minima. -/
theorem card_localMax_eq_card_localMin (f : WeightFn) (hr : 0 < f.atypicality) :
    (localMax f hr).card = (localMin f hr).card := by
  let g : ℤ → ℤ := fun b => if f b = true then 1 else 0
  have htel : ∑ b ∈ supportInterval f hr, (g b - g (b + 1)) = 0 := by
    rw [supportInterval_def, sum_Icc_sub_succ g (by have := f.minCross_le_maxCross hr; omega)]
    have h1 : f (f.minCross hr - 1) = false :=
      WeightFn.eq_false_of_lt_minCross hr (by omega)
    have h2 : f (f.maxCross hr + 1) = false :=
      eq_false_of_maxCross_lt hr (by omega)
    simp [g, h1, h2]
  have hpoint : ∀ b : ℤ, g b - g (b + 1) =
      (if b ∈ localMax f hr then (1 : ℤ) else 0) -
        (if b ∈ localMin f hr then (1 : ℤ) else 0) := by
    intro b
    simp only [g, mem_localMax, mem_localMin]
    cases f b <;> cases f (b + 1) <;> simp
  have hsub_max : localMax f hr ⊆ supportInterval f hr := by
    intro b hb
    rw [mem_localMax] at hb
    rw [mem_supportInterval]
    have h1 := WeightFn.minCross_le_of_mem_supp hr (WeightFn.mem_supp.mpr hb.1)
    have h2 := WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr hb.1)
    omega
  have hsub_min : localMin f hr ⊆ supportInterval f hr := by
    intro b hb
    rw [mem_localMin] at hb
    rw [mem_supportInterval]
    have h1 := WeightFn.minCross_le_of_mem_supp hr (WeightFn.mem_supp.mpr hb.2)
    have h2 := WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr hb.2)
    omega
  have hsum : ∑ b ∈ supportInterval f hr, (g b - g (b + 1)) =
      ((localMax f hr).card : ℤ) - ((localMin f hr).card : ℤ) := by
    simp only [hpoint, Finset.sum_sub_distrib, Finset.sum_boole]
    rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_max,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hsub_min]
  omega

theorem one_le_card_localMin (f : WeightFn) (hr : 0 < f.atypicality) :
    1 ≤ (localMin f hr).card := by
  refine Finset.card_pos.mpr ⟨f.minCross hr - 1, mem_localMin.mpr ⟨?_, ?_⟩⟩
  · exact WeightFn.eq_false_of_lt_minCross hr (by omega)
  · rw [show f.minCross hr - 1 + 1 = f.minCross hr by ring]
    exact WeightFn.minCross_eq_true f hr

/-- A weight function of positive atypicality has a unique local minimum if and only if it is
shift-equivalent to the Kostant weight. -/
theorem card_localMin_eq_one_iff_shiftEq_kostantWeight
    (f : WeightFn) (hr : 0 < f.atypicality) :
    (localMin f hr).card = 1 ↔ WeightFn.ShiftEq f (WeightFn.kostantWeight f.atypicality) := by
  have hmin_mem : f.minCross hr - 1 ∈ localMin f hr := by
    rw [mem_localMin]
    exact ⟨WeightFn.eq_false_of_lt_minCross hr (by omega), by
      rw [show f.minCross hr - 1 + 1 = f.minCross hr by ring]
      exact WeightFn.minCross_eq_true f hr⟩
  constructor
  · intro hcard
    have hsing : localMin f hr = {f.minCross hr - 1} := by
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
      have hmem : f.minCross hr - 1 ∈ ({a} : Finset ℤ) := ha ▸ hmin_mem
      rw [Finset.mem_singleton] at hmem
      rwa [← hmem] at ha
    have hall : ∀ b : ℤ, f.minCross hr ≤ b → b ≤ f.maxCross hr → f b = true := by
      intro b hb1 hb2
      by_contra hbf
      have hfb : f b = false := Bool.eq_false_iff.mpr hbf
      let s := (Finset.Icc b (f.maxCross hr)).filter (fun x => f x = false)
      have hs : s.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hb2⟩, hfb⟩⟩
      let m := s.max' hs
      have hm_mem : m ∈ s := Finset.max'_mem s hs
      have hm_icc := (Finset.mem_filter.mp hm_mem).1
      have hm_f : f m = false := (Finset.mem_filter.mp hm_mem).2
      have hm_le : m ≤ f.maxCross hr := (Finset.mem_Icc.mp hm_icc).2
      have hm_ge : b ≤ m := (Finset.mem_Icc.mp hm_icc).1
      have hm_lt : m < f.maxCross hr := lt_of_le_of_ne hm_le fun heq => by
        rw [heq, WeightFn.maxCross_eq_true f hr] at hm_f; cases hm_f
      have hm1_true : f (m + 1) = true := by
        by_contra hne
        have hm1_s : m + 1 ∈ s := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Bool.eq_false_iff.mpr hne⟩
        have := Finset.le_max' s (m + 1) hm1_s
        omega
      have hm_loc : m ∈ localMin f hr := mem_localMin.mpr ⟨hm_f, hm1_true⟩
      rw [hsing, Finset.mem_singleton] at hm_loc
      omega
    have hsupp : f.supp = Finset.Icc (f.minCross hr) (f.maxCross hr) := by
      ext b
      rw [WeightFn.mem_supp, Finset.mem_Icc]
      exact ⟨fun hb => ⟨WeightFn.minCross_le_of_mem_supp hr (WeightFn.mem_supp.mpr hb),
        WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr hb)⟩,
        fun ⟨h1, h2⟩ => hall b h1 h2⟩
    have hcard_icc : (f.maxCross hr + 1 - f.minCross hr).toNat = f.atypicality := by
      rw [WeightFn.atypicality_def, hsupp, Int.card_Icc]
    have hmax_eq : f.maxCross hr = f.minCross hr + (f.atypicality : ℤ) - 1 := by
      have hle := f.minCross_le_maxCross hr
      omega
    rw [WeightFn.shiftEq_iff_kthCross]
    refine ⟨(WeightFn.atypicality_kostantWeight f.atypicality).symm, 1 - f.minCross hr,
      fun k => ?_⟩
    have hk_eq : f.kthCross k = f.minCross hr + (k : ℤ) := by
      refine WeightFn.kthCross_eq_of_strictMono rfl
        (g := fun i : Fin f.atypicality => f.minCross hr + (i : ℤ))
        (fun i => ?_) (fun a b hab => by dsimp; omega) k
      rw [hsupp, Finset.mem_Icc]
      omega
    rw [WeightFn.kthCross_kostantWeight, hk_eq]
    dsimp; ring
  · intro hsh
    obtain ⟨c, hc⟩ := (WeightFn.shiftEq_def _ _).mp (WeightFn.shiftEq_symm hsh)
    have hmin_eq : f.minCross hr = 1 + c := by
      have hk0 : f.kthCross ⟨0, hr⟩ = 1 + c := by
        have h1 := WeightFn.kthCross_shift c (WeightFn.kostantWeight f.atypicality)
          ⟨0, by simpa using hr⟩
        rw [WeightFn.kthCross_kostantWeight] at h1
        rw [kthCross_eq_of_eq hc ⟨0, hr⟩, Fin.cast_mk, h1]; simp
      rw [WeightFn.minCross_eq_kthCross, hk0]
    have hsing : localMin f hr = {f.minCross hr - 1} := by
      ext b
      rw [mem_localMin, Finset.mem_singleton, hmin_eq]
      constructor
      · rintro ⟨hfb, hfb1⟩
        rw [hc, WeightFn.shift_apply] at hfb hfb1
        obtain ⟨k, hk, hkeq⟩ := (WeightFn.kostantWeight_eq_true f.atypicality _).mp hfb1
        by_cases hk0 : k = 0
        · subst hk0; push_cast at hkeq; omega
        · exfalso
          have htrue : WeightFn.kostantWeight f.atypicality (b - c) = true :=
            (WeightFn.kostantWeight_eq_true f.atypicality _).mpr ⟨k - 1, by omega, by
              have : (k - 1 : ℕ) + 1 = k := by omega
              push_cast at hkeq ⊢; omega⟩
          rw [htrue] at hfb; cases hfb
      · rintro rfl
        rw [show 1 + c - 1 = f.minCross hr - 1 by omega]
        exact mem_localMin.mp hmin_mem
    rw [hsing, Finset.card_singleton]

/-- The continuous tally function has only finitely many real zeros. -/
theorem finite_tallyReal_zeros (f : WeightFn) (hr : 0 < f.atypicality) :
    {x : ℝ | tallyReal f hr x = 0}.Finite := by
  let S : Finset ℝ :=
    insert (1 + (f.maxCross hr : ℝ) - 2 * (f.atypicality : ℝ))
      (insert (1 + (f.maxCross hr : ℝ))
        ((supportInterval f hr).image fun b : ℤ =>
          (b : ℝ) - (if f (b + 1) = true then (1 : ℝ) else -1) * (tally f hr b : ℝ)))
  refine S.finite_toSet.subset fun x hx => ?_
  rw [Set.mem_ofPred_eq] at hx
  rw [Finset.mem_coe]
  by_cases h1 : x ≤ (f.minCross hr : ℝ) - 1
  · have h := tallyReal_eq_of_le_minCross_sub_one f hr h1
    rw [hx] at h
    exact Finset.mem_insert.mpr (Or.inl (by linarith))
  · by_cases h2 : (f.maxCross hr : ℝ) ≤ x
    · have h := tallyReal_eq_of_maxCross_le f hr h2
      rw [hx] at h
      exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (by linarith)))
    · push Not at h1 h2
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image.mpr ?_))
      set b : ℤ := ⌊x⌋
      have hbx : (b : ℝ) ≤ x := Int.floor_le x
      have hxb1 : x ≤ (b : ℝ) + 1 := (Int.lt_floor_add_one x).le
      have hb_min : f.minCross hr - 1 ≤ b := by
        have : ((f.minCross hr - 1 : ℤ) : ℝ) < x := by push_cast; exact h1
        exact Int.le_floor.mpr this.le
      have hb_max : b ≤ f.maxCross hr := by
        have : (b : ℝ) ≤ (f.maxCross hr : ℝ) := hbx.trans h2.le
        exact Int.cast_le.mp this
      have heq := tallyReal_eq_on_Icc f hr b ⟨hbx, hxb1⟩
      rw [hx] at heq
      refine ⟨b, mem_supportInterval.mpr ⟨hb_min, hb_max⟩, ?_⟩
      cases hfb : f (b + 1)
      · rw [hfb] at heq
        simp only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at heq ⊢
        linarith
      · rw [hfb] at heq
        simp only [↓reduceIte, one_mul] at heq ⊢
        linarith

/-! ### Bounds on potential moves -/

/-- The number of potential moves is bounded above by the number of local minima. -/
theorem card_potentialMoves_le_card_localMin (f : WeightFn) (hr : 0 < f.atypicality) :
    (potentialMoves f hr).card ≤ (localMin f hr).card := by
  let img : Finset ℤ :=
    (potentialMoves f hr).image (fun i : ℕ => f.maxCross hr + 1 - 2 * (i : ℤ))
  have hcard_img : img.card = (potentialMoves f hr).card := by
    refine Finset.card_image_of_injective _ fun i j hij => ?_
    omega
  have hS : ∀ b ∈ img, tally f hr b = 0 ∧ b < f.maxCross hr ∧ f b = false := by
    intro b hb
    have hset := Set.ext_iff.mp (image_potentialMoves_eq_setOf f hr) b
    rw [Finset.mem_coe] at hset
    obtain ⟨ht0, hble, hfb, _⟩ := hset.mp hb
    have hlt : b < f.maxCross hr := lt_of_le_of_ne hble fun heq => by
      rw [heq, WeightFn.maxCross_eq_true f hr] at hfb; cases hfb
    exact ⟨ht0, hlt, hfb⟩
  let nextCross : ℤ → ℤ := fun b =>
    if h : (f.supp.filter (fun x => b < x)).Nonempty then
      (f.supp.filter (fun x => b < x)).min' h
    else 0
  have hne : ∀ b ∈ img, (f.supp.filter (fun x => b < x)).Nonempty := fun b hb =>
    ⟨f.maxCross hr, Finset.mem_filter.mpr ⟨f.maxCross_mem_supp hr, (hS b hb).2.1⟩⟩
  have hnext_mem : ∀ b ∈ img, nextCross b ∈ f.supp ∧ b < nextCross b := by
    intro b hb
    have h := hne b hb
    simp only [nextCross, dite_eq_left h]
    exact Finset.mem_filter.mp (Finset.min'_mem _ h)
  have hnext_min : ∀ b ∈ img, ∀ y : ℤ, b < y → y < nextCross b → f y = false := by
    intro b hb y hby hyn
    by_contra hfy
    have h := hne b hb
    have hy_mem : y ∈ f.supp.filter (fun x => b < x) :=
      Finset.mem_filter.mpr ⟨WeightFn.mem_supp.mpr (Bool.eq_true_of_not_eq_false hfy), hby⟩
    have hle := Finset.min'_le _ y hy_mem
    simp only [nextCross, dite_eq_left h] at hyn
    omega
  let φ : ℤ → ℤ := fun b => nextCross b - 1
  have hmaps : Set.MapsTo φ (img : Set ℤ) (localMin f hr : Set ℤ) := by
    intro b hb
    rw [Finset.mem_coe] at hb ⊢
    rw [mem_localMin]
    obtain ⟨hm_supp, hbm⟩ := hnext_mem b hb
    refine ⟨?_, ?_⟩
    · by_cases hbeq : b = φ b
      · rw [← hbeq]; exact (hS b hb).2.2
      · exact hnext_min b hb (φ b) (by dsimp [φ] at hbeq ⊢; omega) (by dsimp [φ]; omega)
    · rw [show φ b + 1 = nextCross b by dsimp [φ]; ring]
      exact WeightFn.mem_supp.mp hm_supp
  have hinj : Set.InjOn φ (img : Set ℤ) := by
    intro b₁ hb₁ b₂ hb₂ heq
    rw [Finset.mem_coe] at hb₁ hb₂
    by_contra hne_b
    have hnext_eq : nextCross b₁ = nextCross b₂ := by dsimp [φ] at heq; omega
    suffices hlt_contra : ∀ u ∈ img, ∀ v ∈ img, u < v → nextCross u = nextCross v → False by
      rcases lt_or_gt_of_ne hne_b with h | h
      · exact hlt_contra b₁ hb₁ b₂ hb₂ h hnext_eq
      · exact hlt_contra b₂ hb₂ b₁ hb₁ h hnext_eq.symm
    intro u hu v hv huv hnuv
    have hvn := (hnext_mem v hv).2
    have hall : ∀ y ∈ Finset.Ioc u v, f y = false := by
      intro y hy
      rw [Finset.mem_Ioc] at hy
      exact hnext_min u hu y hy.1 (by omega)
    have hdiff := tallyAt_sub_eq_sum_Ioc (f.maxCross hr) f huv.le
    rw [← tally_def, ← tally_def, (hS u hu).1, (hS v hv).1] at hdiff
    have hsum : ∑ y ∈ Finset.Ioc u v, (if f y = true then (1 : ℤ) else -1) =
        ∑ _y ∈ Finset.Ioc u v, (-1 : ℤ) :=
      Finset.sum_congr rfl fun y hy => by rw [hall y hy]; rfl
    rw [hsum, Finset.sum_const, nsmul_eq_mul] at hdiff
    have hv_mem : v ∈ Finset.Ioc u v := Finset.mem_Ioc.mpr ⟨huv, le_rfl⟩
    have hpos_card : 0 < (Finset.Ioc u v).card := Finset.card_pos.mpr ⟨v, hv_mem⟩
    omega
  rw [← hcard_img]
  exact Finset.card_le_card_of_injOn φ hmaps hinj

/-- If `slopePos f hr` is nonempty, then `f` has at most `#f - 1` potential moves. -/
theorem card_potentialMoves_le_pred_of_slopePos_nonempty
    (f : WeightFn) (hr : 0 < f.atypicality) (hpos : (slopePos f hr).Nonempty) :
    (potentialMoves f hr).card ≤ f.atypicality - 1 := by
  have h1 := card_potentialMoves_le_card_localMin f hr
  have h2 := card_localMax_eq_card_localMin f hr
  have h3 := card_localMax_add_card_slopePos f hr
  have h4 : 1 ≤ (slopePos f hr).card := Finset.card_pos.mpr hpos
  omega

private theorem alternating_suffix_props (f : WeightFn) (hr : 0 < f.atypicality)
    {u : ℤ} (halt : ∀ x : ℤ, u ≤ x → x ≤ f.maxCross hr → f (x + 1) = !f x) :
    ∀ m : ℕ, u ≤ f.maxCross hr - (m : ℤ) →
      (Even m → f (f.maxCross hr - m) = true ∧ tally f hr (f.maxCross hr - m) = 1) ∧
      (Odd m → f (f.maxCross hr - m) = false ∧ tally f hr (f.maxCross hr - m) = 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => ?_, fun hodd => absurd hodd (by decide)⟩
    simp [WeightFn.maxCross_eq_true f hr, tally_maxCross f hr]
  | succ m ih =>
    intro hm
    have ihm := ih (by omega)
    have hstep := halt (f.maxCross hr - (m + 1 : ℕ)) hm (by omega)
    have hplus : f.maxCross hr - ((m + 1 : ℕ) : ℤ) + 1 = f.maxCross hr - (m : ℤ) := by
      push_cast; ring
    rw [hplus] at hstep
    have htp := tally_pred f hr (f.maxCross hr - (m : ℤ))
    have hsub : f.maxCross hr - (m : ℤ) - 1 = f.maxCross hr - ((m + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [hsub] at htp
    refine ⟨fun hev => ?_, fun hodd => ?_⟩
    · have hmo : Odd m := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp hev)
      obtain ⟨hfm, htm⟩ := ihm.2 hmo
      rw [hfm] at hstep htp
      have hf1 : f (f.maxCross hr - ((m + 1 : ℕ) : ℤ)) = true := by
        cases hval : f (f.maxCross hr - ((m + 1 : ℕ) : ℤ)) <;> simp_all
      exact ⟨hf1, by rw [htp, htm]; simp⟩
    · have hme : Even m := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      obtain ⟨hfm, htm⟩ := ihm.1 hme
      rw [hfm] at hstep htp
      have hf1 : f (f.maxCross hr - ((m + 1 : ℕ) : ℤ)) = false := by
        cases hval : f (f.maxCross hr - ((m + 1 : ℕ) : ℤ)) <;> simp_all
      exact ⟨hf1, by rw [htp, htm]; simp⟩

private theorem tally_ge_one_left_of_slopePos_empty (f : WeightFn) (hr : 0 < f.atypicality)
    (hpos : slopePos f hr = ∅) {c : ℤ} (hfc : f c = false) (htc : 1 ≤ tally f hr c) :
    ∀ n : ℕ, 1 ≤ tally f hr (c - n) ∧ (f (c - n) = true → 2 ≤ tally f hr (c - n)) := by
  intro n
  induction n with
  | zero =>
    simpa [hfc] using htc
  | succ n ih =>
    have htp := tally_pred f hr (c - (n : ℤ))
    have hsub : c - (n : ℤ) - 1 = c - ((n + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hsub] at htp
    cases hfn : f (c - (n : ℤ))
    · rw [hfn] at htp; simp only [Bool.false_eq_true, ↓reduceIte] at htp
      exact ⟨by omega, fun _ => by omega⟩
    · rw [hfn] at htp; simp only [↓reduceIte] at htp
      have h2 := ih.2 hfn
      have hprev : f (c - ((n + 1 : ℕ) : ℤ)) = false := by
        by_contra hne
        have hmem : c - ((n + 1 : ℕ) : ℤ) ∈ slopePos f hr := by
          rw [mem_slopePos]
          refine ⟨Bool.eq_true_of_not_eq_false hne, ?_⟩
          rw [show c - ((n + 1 : ℕ) : ℤ) + 1 = c - (n : ℤ) by push_cast; ring]
          exact hfn
        rw [hpos] at hmem; exact Finset.notMem_empty _ hmem
      exact ⟨by omega, fun ht => by rw [hprev] at ht; cases ht⟩

/-- Structural decomposition at the maximal element `c ∈ slopeNegOn f hr` when
`slopePos f hr = ∅`: the tally stays at least `T_f(a_r) = 1` on `(-∞, c]`, the suffix
`[a_{j+1} - 1, a_r]` is a zigzag of rank `r - j`, and
`legalMoves f hr = potentialMoves f hr = Icc 1 (r - j)`. -/
theorem potentialMoves_eq_Icc_of_slopePos_empty_of_slopeNegOn_nonempty
    (f : WeightFn) (hr : 0 < f.atypicality) (hpos : slopePos f hr = ∅)
    (hneg : (slopeNegOn f hr).Nonempty) :
    let c := (slopeNegOn f hr).max' hneg
    ∃ j : ℕ, ∃ _hj1 : 1 ≤ j, ∃ hjr : j < f.atypicality,
      f.kthCross ⟨j - 1, by omega⟩ < c ∧
      c < f.kthCross ⟨j, hjr⟩ ∧
      (∀ b ≤ c, tally f hr (f.maxCross hr) ≤ tally f hr b) ∧
      potentialMoves f hr = Finset.Icc 1 (f.atypicality - j) ∧
      legalMoves f hr = potentialMoves f hr := by
  intro c
  have hc_mem : c ∈ slopeNegOn f hr := Finset.max'_mem _ hneg
  obtain ⟨hc_I, hfc, hfc1⟩ := mem_slopeNegOn.mp hc_mem
  obtain ⟨hc_min, hc_max⟩ := mem_supportInterval.mp hc_I
  have hmin_lt_c : f.minCross hr < c := by
    have hne1 : c ≠ f.minCross hr - 1 := fun heq => by
      have : f (c + 1) = true := by
        rw [heq, show f.minCross hr - 1 + 1 = f.minCross hr by ring]
        exact WeightFn.minCross_eq_true f hr
      rw [this] at hfc1; cases hfc1
    have hne2 : c ≠ f.minCross hr := fun heq => by
      rw [heq, WeightFn.minCross_eq_true f hr] at hfc; cases hfc
    omega
  have hc1_lt_max : c + 1 < f.maxCross hr := by
    have hne1 : c ≠ f.maxCross hr := fun heq => by
      rw [heq, WeightFn.maxCross_eq_true f hr] at hfc; cases hfc
    have hne2 : c + 1 ≠ f.maxCross hr := fun heq => by
      rw [heq, WeightFn.maxCross_eq_true f hr] at hfc1; cases hfc1
    omega
  have halt : ∀ x : ℤ, c + 1 ≤ x → x ≤ f.maxCross hr → f (x + 1) = !f x := by
    intro x hx1 hx2
    cases hfx : f x
    · cases hfx1 : f (x + 1)
      · exfalso
        have hx_neg : x ∈ slopeNegOn f hr := mem_slopeNegOn.mpr
          ⟨mem_supportInterval.mpr ⟨by omega, hx2⟩, hfx, hfx1⟩
        have := Finset.le_max' (slopeNegOn f hr) x hx_neg
        omega
      · rfl
    · cases hfx1 : f (x + 1)
      · rfl
      · exfalso
        have hx_pos : x ∈ slopePos f hr := mem_slopePos.mpr ⟨hfx, hfx1⟩
        rw [hpos] at hx_pos; exact Finset.notMem_empty _ hx_pos
  have hsuf := alternating_suffix_props f hr halt
  let Sleft := f.supp.filter (fun x => x < c)
  let j := Sleft.card
  have hj1 : 1 ≤ j := Finset.card_pos.mpr
    ⟨f.minCross hr, Finset.mem_filter.mpr ⟨f.minCross_mem_supp hr, hmin_lt_c⟩⟩
  have hjr : j < f.atypicality := by
    rw [WeightFn.atypicality_def]
    refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
    have hm := hsub (f.maxCross_mem_supp hr)
    have := (Finset.mem_filter.mp hm).2
    omega
  have hlt_iff : ∀ k : Fin f.atypicality, f.kthCross k < c ↔ k.1 < j := by
    have himg : Sleft = (Finset.univ.filter (fun k : Fin f.atypicality => f.kthCross k < c)).image
        f.kthCross := by
      ext x
      simp only [Sleft, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hx, hxc⟩
        obtain ⟨k, rfl⟩ := WeightFn.mem_supp_iff_exists_kthCross.mp hx
        exact ⟨k, hxc, rfl⟩
      · rintro ⟨k, hkc, rfl⟩
        exact ⟨f.kthCross_mem_supp k, hkc⟩
    have hcard_fin :
        (Finset.univ.filter (fun k : Fin f.atypicality => f.kthCross k < c)).card = j := by
      dsimp [j]; rw [himg, Finset.card_image_of_injective _ f.kthCross_strictMono.injective]
    have hprefix : Finset.univ.filter (fun k : Fin f.atypicality => f.kthCross k < c) =
        Finset.univ.filter (fun k : Fin f.atypicality => k.1 < j) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro k hk
        rw [Finset.mem_filter] at hk ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hge
        have hsub : Finset.univ.filter (fun i : Fin f.atypicality => i.1 ≤ k.1) ⊆
            Finset.univ.filter (fun i : Fin f.atypicality => f.kthCross i < c) := by
          intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, lt_of_le_of_lt
            (f.kthCross_strictMono.monotone (Fin.le_def.mpr hi.2)) hk.2⟩
        have hle := Finset.card_le_card hsub
        rw [hcard_fin] at hle
        have hcard_le : (Finset.univ.filter (fun i : Fin f.atypicality => i.1 ≤ k.1)).card =
            k.1 + 1 := by
          have : (Finset.univ.filter (fun i : Fin f.atypicality => i.1 ≤ k.1)).image Fin.val =
              Finset.range (k.1 + 1) := by
            ext m
            simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
              Finset.mem_range]
            exact ⟨by rintro ⟨i, hi, rfl⟩; omega,
              fun hm => ⟨⟨m, by omega⟩, by dsimp; omega, rfl⟩⟩
          rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
        omega
      · rw [hcard_fin]
        have : (Finset.univ.filter (fun k : Fin f.atypicality => k.1 < j)).image Fin.val =
            Finset.range j := by
          ext m
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hm => ⟨⟨m, by omega⟩, hm, rfl⟩⟩
        rw [← Finset.card_image_of_injective _ Fin.val_injective, this, Finset.card_range]
    intro k
    have h := Finset.ext_iff.mp hprefix k
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h
  have hk_left : f.kthCross ⟨j - 1, by omega⟩ < c :=
    (hlt_iff ⟨j - 1, by omega⟩).mpr (by dsimp; omega)
  have hk_right : c < f.kthCross ⟨j, hjr⟩ := by
    have hnot : ¬ f.kthCross ⟨j, hjr⟩ < c := mt (hlt_iff ⟨j, hjr⟩).mp (by dsimp; omega)
    have hne : f.kthCross ⟨j, hjr⟩ ≠ c := fun heq => by
      have := WeightFn.mem_supp.mp (f.kthCross_mem_supp ⟨j, hjr⟩)
      rw [heq, hfc] at this; cases this
    omega
  set N : ℕ := (f.maxCross hr - (c + 1)).toNat
  have hN : (N : ℤ) = f.maxCross hr - (c + 1) := Int.toNat_of_nonneg (by omega)
  have hN_odd : Odd N := by
    by_contra hno
    have hev : Even N := Nat.not_odd_iff_even.mp hno
    have h1 := (hsuf N (by omega)).1 hev
    rw [show f.maxCross hr - (N : ℤ) = c + 1 by omega, hfc1] at h1
    cases h1.1
  obtain ⟨t, htN⟩ := hN_odd
  have htc1 : tally f hr (c + 1) = 0 := by
    have h1 := (hsuf N (by omega)).2 ⟨t, htN⟩
    rw [show f.maxCross hr - (N : ℤ) = c + 1 by omega] at h1
    exact h1.2
  have htc : tally f hr c = 1 := by
    have htp := tally_pred f hr (c + 1)
    rw [show c + 1 - 1 = c by ring, hfc1, htc1] at htp
    simpa using htp
  have hleft_ge : ∀ b ≤ c, tally f hr (f.maxCross hr) ≤ tally f hr b := by
    intro b hbc
    rw [tally_maxCross]
    obtain ⟨n, hn⟩ : ∃ n : ℕ, b = c - n := ⟨(c - b).toNat, by omega⟩
    rw [hn]
    exact (tally_ge_one_left_of_slopePos_empty f hr hpos hfc (by omega) n).1
  have hSright_eq : f.supp.filter (fun x => c < x) =
      (Finset.range (t + 1)).image (fun k : ℕ => f.maxCross hr - 2 * (k : ℤ)) := by
    ext x
    simp only [Finset.mem_filter, WeightFn.mem_supp, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hfx, hcx⟩
      have hxle := WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr hfx)
      have hx1 : c + 1 ≤ x := by omega
      set m : ℕ := (f.maxCross hr - x).toNat
      have hm : (m : ℤ) = f.maxCross hr - x := Int.toNat_of_nonneg (by omega)
      have hm_le : m ≤ N := by omega
      have hm_ev : Even m := by
        by_contra hne
        have h1 := (hsuf m (by omega)).2 (Nat.not_even_iff_odd.mp hne)
        rw [show f.maxCross hr - (m : ℤ) = x by omega, hfx] at h1
        cases h1.1
      obtain ⟨k, hk⟩ := hm_ev
      refine ⟨k, by omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      have h2k : Even (2 * k) := ⟨k, by ring⟩
      have h1 := (hsuf (2 * k) (by omega)).1 h2k
      refine ⟨?_, by omega⟩
      push_cast at h1; exact h1.1
  have hSright_card : (f.supp.filter (fun x => c < x)).card = f.atypicality - j := by
    have hdisj : Disjoint Sleft (f.supp.filter (fun x => c < x)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hunion : f.supp = Sleft ∪ f.supp.filter (fun x => c < x) := by
      ext x
      simp only [Sleft, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx
        have hne : x ≠ c := fun heq => by
          rw [heq, WeightFn.mem_supp, hfc] at hx; cases hx
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨hx, h⟩
        · exact Or.inr ⟨hx, h⟩
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hcard : f.supp.card = Sleft.card + (f.supp.filter (fun x => c < x)).card := by
      conv_lhs => rw [hunion]
      exact Finset.card_union_of_disjoint hdisj
    have hsum : f.atypicality = j + (f.supp.filter (fun x => c < x)).card := by
      rw [WeightFn.atypicality_def, hcard]
    omega
  have ht_eq : t + 1 = f.atypicality - j := by
    rw [← hSright_card, hSright_eq,
      Finset.card_image_of_injective _ (fun a b h => by omega), Finset.card_range]
  have hpm : potentialMoves f hr = Finset.Icc 1 (f.atypicality - j) := by
    ext i
    rw [mem_potentialMoves, Finset.mem_Icc]
    constructor
    · intro hm
      have hi1 : 1 ≤ i := one_le_of_mem_potentialMoves (mem_potentialMoves.mpr hm)
      refine ⟨hi1, ?_⟩
      by_contra hgt
      have hb_le : f.maxCross hr + 1 - 2 * (i : ℤ) ≤ c := by omega
      have hge := hleft_ge _ hb_le
      rw [tally_maxCross, tally_eq_zero_of_isPotentialMove hr hm] at hge
      omega
    · rintro ⟨hi1, hile⟩
      have hm_odd : Odd (2 * i - 1) := ⟨i - 1, by omega⟩
      have h1 := (hsuf (2 * i - 1) (by omega)).2 hm_odd
      have hsub_eq : f.maxCross hr - ((2 * i - 1 : ℕ) : ℤ) = f.maxCross hr + 1 - 2 * (i : ℤ) := by
        omega
      rw [hsub_eq] at h1
      rw [isPotentialMove_iff]
      refine ⟨by omega, h1.1, WeightFn.maxCross_eq_true f hr, ?_⟩
      rw [isBalanced_iff_tally f hr (by omega), tally_maxCross_sub_one, h1.2]
  have hlm : legalMoves f hr = potentialMoves f hr := by
    refine Finset.Subset.antisymm (legalMoves_subset_potentialMoves f hr) fun i hi => ?_
    rw [hpm, Finset.mem_Icc] at hi
    rw [mem_legalMoves, isLegalMove_iff_tally_nonneg_maxCross]
    refine ⟨mem_potentialMoves.mp (hpm ▸ Finset.mem_Icc.mpr hi), fun x hx => ?_⟩
    rw [Finset.mem_Ioc] at hx
    set m : ℕ := (f.maxCross hr - (x - 1)).toNat
    have hm : (m : ℤ) = f.maxCross hr - (x - 1) := Int.toNat_of_nonneg (by omega)
    have hmu : c + 1 ≤ f.maxCross hr - (m : ℤ) := by omega
    rcases Nat.even_or_odd m with hev | hodd
    · have h1 := (hsuf m hmu).1 hev
      rw [show f.maxCross hr - (m : ℤ) = x - 1 by omega] at h1; omega
    · have h1 := (hsuf m hmu).2 hodd
      rw [show f.maxCross hr - (m : ℤ) = x - 1 by omega] at h1; omega
  exact ⟨j, hj1, hjr, hk_left, hk_right, hleft_ge, hpm, hlm⟩

/-- If `slopePos f hr = ∅` and `slopeNegOn f hr` is nonempty, then `f` has at most `#f - 1`
potential moves. -/
theorem card_potentialMoves_le_pred_of_slopeNegOn_nonempty
    (f : WeightFn) (hr : 0 < f.atypicality) (hpos : slopePos f hr = ∅)
    (hneg : (slopeNegOn f hr).Nonempty) :
    (potentialMoves f hr).card ≤ f.atypicality - 1 := by
  obtain ⟨j, hj1, _, _, _, _, hpm, _⟩ :=
    potentialMoves_eq_Icc_of_slopePos_empty_of_slopeNegOn_nonempty f hr hpos hneg
  rw [hpm, Nat.card_Icc]
  omega

/-- Counterexample showing that replacing `slopeNegOn f hr` by the global `slopeNegSet f hr`
would fail: `standardWeight 1` has `slopePos = ∅` and nonempty `slopeNegSet`, yet has
`1` potential move (not `≤ 0`). -/
theorem lemma213b_unrestricted_counterexample :
    let f := WeightFn.standardWeight 1
    have hr : 0 < f.atypicality := by simp [f]
    slopePos f hr = ∅ ∧ (slopeNegSet f hr).Nonempty ∧
      ¬ (potentialMoves f hr).card ≤ f.atypicality - 1 := by
  intro f hr
  have hpos : slopePos f hr = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro b hb
    obtain ⟨h1, h2⟩ := mem_slopePos.mp hb
    obtain ⟨k1, hk1, heq1⟩ := (WeightFn.standardWeight_eq_true 1 b).mp h1
    obtain ⟨k2, hk2, heq2⟩ := (WeightFn.standardWeight_eq_true 1 (b + 1)).mp h2
    omega
  have hmax : f.maxCross hr = 2 := by
    have h1 := WeightFn.maxCross_eq_true f hr
    obtain ⟨k, hk, heq⟩ := (WeightFn.standardWeight_eq_true 1 _).mp h1
    omega
  have hmem1 : 1 ∈ potentialMoves f hr := by
    rw [mem_potentialMoves, isPotentialMove_iff, hmax, isBalanced_iff]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · by_contra h
      obtain ⟨k, hk, heq⟩ :=
        (WeightFn.standardWeight_eq_true 1 _).mp (Bool.eq_true_of_not_eq_false h)
      omega
    · exact (WeightFn.standardWeight_eq_true 1 2).mpr ⟨0, by omega, by norm_num⟩
    · have hIoo : Finset.Ioo (1 : ℤ) 2 = ∅ := by decide
      simp [hIoo]
  have hcard : 1 ≤ (potentialMoves f hr).card := Finset.card_pos.mpr ⟨1, hmem1⟩
  have hat : f.atypicality = 1 := WeightFn.atypicality_standardWeight 1
  exact ⟨hpos, slopeNegSet_nonempty f hr, by omega⟩

/-! ### Zigzag characterization and sharp upper bound on `|PM^* f|` -/

/-- A weight function of positive atypicality is a zigzag diagram if and only if both
`slopePos f hr` and `slopeNegOn f hr` are empty. -/
theorem isZigzag_iff_slopePos_empty_and_slopeNegOn_empty
    (f : WeightFn) (hr : 0 < f.atypicality) :
    IsZigzag f ↔ slopePos f hr = ∅ ∧ slopeNegOn f hr = ∅ := by
  constructor
  · intro hz
    have hbounds := (isZigzag_iff_tally_bounds f).mp hz hr
    refine ⟨?_, ?_⟩
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨hfb, hfb1⟩ := mem_slopePos.mp hb
      have hb_min := WeightFn.minCross_le_of_mem_supp hr (WeightFn.mem_supp.mpr hfb)
      have hb1_max := WeightFn.le_maxCross_of_mem_supp hr (WeightFn.mem_supp.mpr hfb1)
      have h0 := hbounds (b - 1) (mem_supportInterval.mpr ⟨by omega, by omega⟩)
      have h1 := hbounds b (mem_supportInterval.mpr ⟨by omega, by omega⟩)
      have h2 := hbounds (b + 1) (mem_supportInterval.mpr ⟨by omega, by omega⟩)
      have hp := tally_pred f hr b
      have hs := tally_succ f hr b
      rw [hfb] at hp; rw [hfb1] at hs; simp at hp hs; omega
    · rw [Finset.eq_empty_iff_forall_notMem]
      intro b hb
      obtain ⟨hbI, hfb, hfb1⟩ := mem_slopeNegOn.mp hb
      obtain ⟨hmin, hmax⟩ := mem_supportInterval.mp hbI
      have hne_min : b ≠ f.minCross hr - 1 := fun heq => by
        have : f (b + 1) = true := by
          rw [heq, show f.minCross hr - 1 + 1 = f.minCross hr by ring]
          exact WeightFn.minCross_eq_true f hr
        rw [this] at hfb1; cases hfb1
      have hne_max : b ≠ f.maxCross hr := fun heq => by
        rw [heq, WeightFn.maxCross_eq_true f hr] at hfb; cases hfb
      have h0 := hbounds (b - 1) (mem_supportInterval.mpr ⟨by omega, by omega⟩)
      have h1 := hbounds b hbI
      have h2 := hbounds (b + 1) (mem_supportInterval.mpr ⟨by omega, by omega⟩)
      have hp := tally_pred f hr b
      have hs := tally_succ f hr b
      rw [hfb] at hp; rw [hfb1] at hs; simp at hp hs; omega
  · rintro ⟨hpos, hneg⟩
    have halt : ∀ x : ℤ, f.minCross hr - 1 ≤ x → x ≤ f.maxCross hr → f (x + 1) = !f x := by
      intro x hx1 hx2
      cases hfx : f x
      · cases hfx1 : f (x + 1)
        · exfalso
          have hx_neg : x ∈ slopeNegOn f hr :=
            mem_slopeNegOn.mpr ⟨mem_supportInterval.mpr ⟨hx1, hx2⟩, hfx, hfx1⟩
          rw [hneg] at hx_neg; exact Finset.notMem_empty _ hx_neg
        · rfl
      · cases hfx1 : f (x + 1)
        · rfl
        · exfalso
          have hx_pos : x ∈ slopePos f hr := mem_slopePos.mpr ⟨hfx, hfx1⟩
          rw [hpos] at hx_pos; exact Finset.notMem_empty _ hx_pos
    have hsuf := alternating_suffix_props f hr halt
    rw [isZigzag_iff_tally_bounds]
    intro hr' x hx
    change x ∈ supportInterval f hr at hx
    obtain ⟨hx1, hx2⟩ := mem_supportInterval.mp hx
    set m : ℕ := (f.maxCross hr - x).toNat
    have hm : (m : ℤ) = f.maxCross hr - x := Int.toNat_of_nonneg (by omega)
    rcases Nat.even_or_odd m with hev | hodd
    · have h1 := (hsuf m (by omega)).1 hev
      rw [show f.maxCross hr - (m : ℤ) = x by omega] at h1; omega
    · have h1 := (hsuf m (by omega)).2 hodd
      rw [show f.maxCross hr - (m : ℤ) = x by omega] at h1; omega

/-- Every zigzag weight of positive atypicality `r` has potential move set `{1, ..., r}`. -/
theorem potentialMoves_of_isZigzag {f : WeightFn} (hz : IsZigzag f) (hr : 0 < f.atypicality) :
    potentialMoves f hr = Finset.Icc 1 f.atypicality := by
  ext i
  rw [mem_potentialMoves, Finset.mem_Icc]
  constructor
  · intro hm
    exact ⟨one_le_of_mem_potentialMoves (mem_potentialMoves.mpr hm),
      le_atypicality_of_mem_potentialMoves (mem_potentialMoves.mpr hm)⟩
  · rintro ⟨hi1, hir⟩
    obtain ⟨hpos, hneg⟩ := (isZigzag_iff_slopePos_empty_and_slopeNegOn_empty f hr).mp hz
    have halt : ∀ x : ℤ, f.minCross hr - 1 ≤ x → x ≤ f.maxCross hr → f (x + 1) = !f x := by
      intro x hx1 hx2
      cases hfx : f x
      · cases hfx1 : f (x + 1)
        · exfalso
          have hx_neg : x ∈ slopeNegOn f hr :=
            mem_slopeNegOn.mpr ⟨mem_supportInterval.mpr ⟨hx1, hx2⟩, hfx, hfx1⟩
          rw [hneg] at hx_neg; exact Finset.notMem_empty _ hx_neg
        · rfl
      · cases hfx1 : f (x + 1)
        · rfl
        · exfalso
          have hx_pos : x ∈ slopePos f hr := mem_slopePos.mpr ⟨hfx, hfx1⟩
          rw [hpos] at hx_pos; exact Finset.notMem_empty _ hx_pos
    have hsh := (isZigzag_iff_shiftEq_standardWeight f).mp hz
    obtain ⟨c, hc⟩ := (WeightFn.shiftEq_def _ _).mp (WeightFn.shiftEq_symm hsh)
    have hspan : f.maxCross hr - f.minCross hr = 2 * ((f.atypicality : ℤ) - 1) := by
      have hmin_eq : f.minCross hr = 2 + c := by
        rw [WeightFn.minCross_eq_kthCross]
        have h1 := WeightFn.kthCross_shift c (WeightFn.standardWeight f.atypicality)
          ⟨0, by simpa using hr⟩
        rw [WeightFn.kthCross_standardWeight] at h1
        rw [kthCross_eq_of_eq hc ⟨0, hr⟩, Fin.cast_mk, h1]; simp
      have hmax_eq : f.maxCross hr = 2 * (f.atypicality : ℤ) + c := by
        rw [WeightFn.maxCross_eq_kthCross]
        have h1 := WeightFn.kthCross_shift c (WeightFn.standardWeight f.atypicality)
          ⟨f.atypicality - 1, by simpa using Nat.sub_lt hr Nat.one_pos⟩
        rw [WeightFn.kthCross_standardWeight] at h1
        rw [kthCross_eq_of_eq hc ⟨f.atypicality - 1, Nat.sub_lt hr Nat.one_pos⟩, Fin.cast_mk, h1]
        dsimp; omega
      omega
    have hm_odd : Odd (2 * i - 1) := ⟨i - 1, by omega⟩
    have h1 := (alternating_suffix_props f hr halt (2 * i - 1) (by omega)).2 hm_odd
    have hsub_eq : f.maxCross hr - ((2 * i - 1 : ℕ) : ℤ) = f.maxCross hr + 1 - 2 * (i : ℤ) := by
      omega
    rw [hsub_eq] at h1
    rw [isPotentialMove_iff]
    refine ⟨by omega, h1.1, WeightFn.maxCross_eq_true f hr, ?_⟩
    rw [isBalanced_iff_tally f hr (by omega), tally_maxCross_sub_one, h1.2]

theorem potentialMoves_standardWeight (r : ℕ)
    (hr : 0 < (WeightFn.standardWeight r).atypicality) :
    potentialMoves (WeightFn.standardWeight r) hr = Finset.Icc 1 r := by
  rw [potentialMoves_of_isZigzag (isZigzag_standardWeight r) hr,
    WeightFn.atypicality_standardWeight]

theorem card_potentialMoves_standardWeight (r : ℕ)
    (hr : 0 < (WeightFn.standardWeight r).atypicality) :
    (potentialMoves (WeightFn.standardWeight r) hr).card = r := by
  rw [potentialMoves_standardWeight r hr, Nat.card_Icc]
  omega

/-- The augmented potential move set has cardinality at most `#f + 1`. -/
theorem card_potentialMovesStar_le (f : WeightFn) :
    (potentialMovesStar f).card ≤ f.atypicality + 1 := by
  by_cases hr : 0 < f.atypicality
  · rw [card_potentialMovesStar_eq f hr]
    have hsub : potentialMoves f hr ⊆ Finset.Icc 1 f.atypicality := by
      rw [potentialMoves_def]; exact Finset.filter_subset _ _
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  · rw [potentialMovesStar_def, dite_eq_right hr, Finset.card_singleton]
    omega

/-- Equality `|PM^* f| = #f + 1` holds if and only if `f` is shift-equivalent to the standard
alternating weight. -/
theorem card_potentialMovesStar_eq_iff (f : WeightFn) :
    (potentialMovesStar f).card = f.atypicality + 1 ↔
      WeightFn.ShiftEq f (WeightFn.standardWeight f.atypicality) := by
  rw [← isZigzag_iff_shiftEq_standardWeight f]
  by_cases hr : 0 < f.atypicality
  · rw [card_potentialMovesStar_eq f hr, Nat.add_right_cancel_iff]
    constructor
    · intro hcard
      rw [isZigzag_iff_slopePos_empty_and_slopeNegOn_empty f hr]
      have hpos : slopePos f hr = ∅ := by
        by_contra hne
        have hle := card_potentialMoves_le_pred_of_slopePos_nonempty f hr
          (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      have hneg : slopeNegOn f hr = ∅ := by
        by_contra hne
        have hle := card_potentialMoves_le_pred_of_slopeNegOn_nonempty f hr hpos
          (Finset.nonempty_iff_ne_empty.mpr hne)
        omega
      exact ⟨hpos, hneg⟩
    · intro hz
      rw [potentialMoves_of_isZigzag hz hr, Nat.card_Icc]
      omega
  · have hr0 : f.atypicality = 0 := Nat.eq_zero_of_not_pos hr
    rw [potentialMovesStar_def, dite_eq_right hr, Finset.card_singleton, hr0]
    exact ⟨fun _ => (isZigzag_iff f).mpr fun h => absurd h hr, fun _ => rfl⟩

end Papers.arxiv_2509_10868
