module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominika Burešová, "A countable Boolean
   algebra that is Reichenbach's common cause complete", arXiv:2501.14567 (v1),
   https://arxiv.org/abs/2501.14567v1. Original paper copyright (c) 2025 Dominika Burešová, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2501_14567.IntervalAlgebra

import Mathlib.Analysis.Real.Cardinality
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.RankAndCardinality

/-!
# Cardinality, Failure of `σ`-Completeness, and Dense Proper Subfields of `ℝ`

This module specializes the subfield half-open interval Boolean algebra `intervalSubalgebra K` to
the rational subfield `⊥ : Subfield ℝ` and to uncountable proper dense subfields of `ℝ`, from
Sections 1 and 3 of Dominika Burešová, *"A countable Boolean algebra that is Reichenbach's common
cause complete"* (`arXiv:2501.14567v1`):

1. **Rational specialization and failure of `σ`-completeness**: the countable rational interval
   algebra `ratIntervalSubalgebra` (`K = ⊥`) and measure `ratIntervalProb`, countability whenever
   `[Countable K]`, nontriviality and infinitude for every `K`, and an explicit nonempty countable
   family in `ratIntervalSubalgebra` admitting no least upper bound
   (`not_exists_countable_isLUB_ratIntervalSubalgebra`).
2. **Uncountable dense proper subfields of `ℝ`**: uncountability of `intervalSubalgebra K` whenever
   `¬ Countable K`, density in `ℝ` of every subfield `K : Subfield ℝ`, and existence of a proper
   uncountable dense subfield of `ℝ` via transcendence bases over `ℚ`
   (`exists_proper_uncountable_dense_subfield_real`).

## Main declarations

- `Papers.arxiv_2501_14567.ratIntervalSubalgebra`,
  `Papers.arxiv_2501_14567.ratIntervalProb`,
  `Papers.arxiv_2501_14567.countable_intervalSubalgebra`,
  `Papers.arxiv_2501_14567.instCountableRatIntervalSubalgebra`,
  `Papers.arxiv_2501_14567.instNontrivialIntervalSubalgebra`,
  `Papers.arxiv_2501_14567.instInfiniteIntervalSubalgebra`,
  `Papers.arxiv_2501_14567.not_exists_countable_isLUB_ratIntervalSubalgebra`
- `Papers.arxiv_2501_14567.uncountable_intervalSubalgebra_of_not_countable`,
  `Papers.arxiv_2501_14567.dense_subfield_real`,
  `Papers.arxiv_2501_14567.exists_proper_uncountable_dense_subfield_real`

## Source correspondence

- `main.tex` (`arXiv:2501.14567v1`, Sections 1 and 3):
  - Introduction (non-necessity of `σ`-completeness, lines 89–96):
    `ratIntervalSubalgebra`, `not_exists_countable_isLUB_ratIntervalSubalgebra`.
  - Countability of rational half-open interval algebra (Proposition 3.5, lines 219–224):
    `ratIntervalSubalgebra`, `ratIntervalProb`, `countable_intervalSubalgebra`,
    `instCountableRatIntervalSubalgebra`, `instNontrivialIntervalSubalgebra`,
    `instInfiniteIntervalSubalgebra`.
  - Uncountable dense division-subring generalization (lines 225–228; every division subring of
    the commutative field `ℝ` is a subfield `Subfield ℝ`):
    `uncountable_intervalSubalgebra_of_not_countable`, `dense_subfield_real`,
    `exists_proper_uncountable_dense_subfield_real`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_14567

open BooleanAlgebra

/-! ### Rational specialization, countability, infinitude, and failure of `σ`-completeness -/

/-- The countable Boolean subalgebra of `Set (Set.Ioc (0 : ℝ) 1)` consisting of finite unions of
left-open right-closed subintervals `(a, b] ⊆ (0, 1]` with rational endpoints (`⊥ : Subfield ℝ`). -/
@[nolint defsWithUnderscore]
noncomputable abbrev ratIntervalSubalgebra :
    BooleanSubalgebra (Set (Set.Ioc (0 : ℝ) 1)) :=
  intervalSubalgebra ⊥

/-- Restriction of Lebesgue measure on `(0, 1]` to `ratIntervalSubalgebra`. -/
@[nolint defsWithUnderscore]
noncomputable abbrev ratIntervalProb : ProbMeasure ratIntervalSubalgebra :=
  intervalProb ⊥

private lemma mem_bot_subfield_real_iff {x : ℝ} :
    x ∈ (⊥ : Subfield ℝ) ↔ ∃ q : ℚ, (q : ℝ) = x := by
  have hbot : (⊥ : Subfield ℝ) = (Rat.castHom ℝ).fieldRange :=
    le_antisymm _root_.bot_le fun y hy ↦ by
      obtain ⟨q, rfl⟩ := hy
      exact SubfieldClass.ratCast_mem (⊥ : Subfield ℝ) q
  rw [hbot, RingHom.mem_fieldRange]
  rfl

/-- Whenever `K : Subfield ℝ` is countable, `intervalSubalgebra K` is countable. -/
theorem countable_intervalSubalgebra (K : Subfield ℝ) [Countable K] :
    Countable (intervalSubalgebra K) := by
  classical
  choose F hF hU using fun x : intervalSubalgebra K ↦ mem_intervalSubalgebra_iff.mp x.2
  let encode : intervalSubalgebra K → Finset (K × K) := fun x ↦
    (F x).attach.image fun p ↦
      (⟨p.1.1, (hF x p.1 p.2).1⟩, ⟨p.1.2, (hF x p.1 p.2).2.1⟩)
  have heq : ∀ x : intervalSubalgebra K,
      (x : Set (Set.Ioc (0 : ℝ) 1)) = ⋃ q ∈ encode x, halfOpenIoc (q.1 : ℝ) (q.2 : ℝ) := by
    intro x
    rw [hU x]
    dsimp only [encode]
    rw [Finset.set_biUnion_finset_image]
    ext y
    simp
  refine Function.Injective.countable (f := encode) fun x y hxy ↦ Subtype.ext ?_
  rw [heq x, heq y, hxy]

/-- The rational half-open interval algebra `ratIntervalSubalgebra` is countable. -/
instance instCountableRatIntervalSubalgebra : Countable ratIntervalSubalgebra := by
  have hsurj :
      Function.Surjective
        (fun q : ℚ ↦ (⟨(q : ℝ), SubfieldClass.ratCast_mem (⊥ : Subfield ℝ) q⟩ :
          (⊥ : Subfield ℝ))) :=
    fun x ↦ by
      obtain ⟨q, hq⟩ := mem_bot_subfield_real_iff.mp x.2
      exact ⟨q, Subtype.ext hq⟩
  have : Countable (⊥ : Subfield ℝ) := hsurj.countable
  exact countable_intervalSubalgebra ⊥

/-- For every subfield `K : Subfield ℝ`, `intervalSubalgebra K` is nontrivial (`⊥ ≠ ⊤`). -/
instance instNontrivialIntervalSubalgebra (K : Subfield ℝ) :
    Nontrivial (intervalSubalgebra K) :=
  ⟨⟨⊥, ⊤, fun h ↦ by
    have hp := congrArg (intervalProb K) h
    rw [(intervalProb K).map_bot, (intervalProb K).map_top] at hp
    norm_num at hp⟩⟩

/-- For every subfield `K : Subfield ℝ`, `intervalSubalgebra K` is infinite. -/
instance instInfiniteIntervalSubalgebra (K : Subfield ℝ) :
    Infinite (intervalSubalgebra K) :=
  IsAtomless.instInfinite

/-- `ratIntervalSubalgebra` is not `σ`-complete: the countable nonempty family of rational
subintervals `(0, q]` with `0 < q < √2 / 2` admits no least upper bound in
`ratIntervalSubalgebra`. -/
theorem not_exists_countable_isLUB_ratIntervalSubalgebra :
    ∃ S : Set ratIntervalSubalgebra,
      S.Countable ∧ S.Nonempty ∧ ¬ ∃ u : ratIntervalSubalgebra, IsLUB S u := by
  let α : ℝ := Real.sqrt 2 / 2
  have hsqrt_gt_one : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hsqrt_lt_two : Real.sqrt 2 < 2 :=
    (Real.sqrt_lt' zero_lt_two).mpr (by norm_num)
  have hα_gt_half : (1 / 2 : ℝ) < α := by dsimp [α]; linarith
  have hα_lt_one : α < 1 := by dsimp [α]; linarith
  let Q₀ : Set ℚ := {q : ℚ | 0 < (q : ℝ) ∧ (q : ℝ) < α}
  let f : Q₀ → ratIntervalSubalgebra := fun q ↦
    intervalElem ⊥ 0 (q.1 : ℝ) (zero_mem ⊥) (SubfieldClass.ratCast_mem (⊥ : Subfield ℝ) q.1)
      le_rfl q.2.1.le (q.2.2.le.trans hα_lt_one.le)
  have hhalf : (1 / 2 : ℚ) ∈ Q₀ := by
    refine ⟨by norm_num, ?_⟩
    simpa [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hα_gt_half
  refine ⟨Set.range f, Set.countable_range f, ⟨f ⟨1 / 2, hhalf⟩, ⟨⟨1 / 2, hhalf⟩, rfl⟩⟩, ?_⟩
  rintro ⟨u, hu⟩
  have hge : α ≤ ratIntervalProb u := by
    by_contra hlt
    push Not at hlt
    have hmax : max (ratIntervalProb u) 0 < α := max_lt hlt (by linarith)
    obtain ⟨q, hq_gt, hq_lt⟩ := exists_rat_btwn hmax
    have hq0 : 0 < (q : ℝ) := (le_max_right _ _).trans_lt hq_gt
    have hqu : f ⟨q, hq0, hq_lt⟩ ≤ u := hu.1 ⟨⟨q, hq0, hq_lt⟩, rfl⟩
    have hprob := ratIntervalProb.mono hqu
    have hfq : ratIntervalProb (f ⟨q, hq0, hq_lt⟩) = (q : ℝ) := by
      change intervalProb ⊥ (intervalElem ⊥ 0 (q : ℝ) _ _ _ _ _) = (q : ℝ)
      rw [intervalProb_intervalElem, sub_zero]
    linarith [le_max_left (ratIntervalProb u) 0]
  have hle : ratIntervalProb u ≤ α := by
    by_contra hgt
    push Not at hgt
    have hmin : α < min (ratIntervalProb u) 1 := lt_min hgt hα_lt_one
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn hmin
    have hr0 : 0 ≤ (r : ℝ) := by linarith
    have hr1 : (r : ℝ) ≤ 1 := (hr_lt.trans_le (min_le_right _ _)).le
    let w : ratIntervalSubalgebra :=
      intervalElem ⊥ 0 (r : ℝ) (zero_mem ⊥) (SubfieldClass.ratCast_mem (⊥ : Subfield ℝ) r)
        le_rfl hr0 hr1
    have hw_ub : w ∈ upperBounds (Set.range f) := by
      rintro _ ⟨q, rfl⟩
      exact intervalElem_le_intervalElem ⊥ (zero_mem ⊥)
        (SubfieldClass.ratCast_mem (⊥ : Subfield ℝ) q.1) (zero_mem ⊥)
        (SubfieldClass.ratCast_mem (⊥ : Subfield ℝ) r) le_rfl q.2.1.le
        (q.2.2.le.trans hα_lt_one.le) le_rfl hr0 hr1 le_rfl (q.2.2.trans hr_gt).le
    have huw : u ≤ w := hu.2 hw_ub
    have hprob := ratIntervalProb.mono huw
    have hwr : ratIntervalProb w = (r : ℝ) := by
      change intervalProb ⊥ (intervalElem ⊥ 0 (r : ℝ) _ _ _ _ _) = (r : ℝ)
      rw [intervalProb_intervalElem, sub_zero]
    linarith [min_le_left (ratIntervalProb u) 1]
  have heq : ratIntervalProb u = α := le_antisymm hle hge
  obtain ⟨q, hq⟩ := mem_bot_subfield_real_iff.mp (heq ▸ intervalProb_mem_subfield ⊥ u)
  apply irrational_sqrt_two
  refine ⟨2 * q, ?_⟩
  push_cast
  dsimp [α] at hq
  linarith

/-! ### Uncountable dense proper subfields of `ℝ` -/

/-- Whenever a subfield `K : Subfield ℝ` is uncountable, `intervalSubalgebra K` is uncountable. -/
theorem uncountable_intervalSubalgebra_of_not_countable {K : Subfield ℝ} (hK : ¬ Countable K) :
    ¬ Countable (intervalSubalgebra K) := by
  classical
  intro hcnt
  apply hK
  let Kpos := {x : K // (0 : ℝ) < (x : ℝ)}
  let φ : Kpos → intervalSubalgebra K := fun x ↦
    have hxpos : 0 < 1 + (x.1 : ℝ) := by linarith [x.2]
    intervalElem K 0 (1 / (1 + (x.1 : ℝ))) (zero_mem K)
      (K.div_mem (one_mem K) (K.add_mem (one_mem K) x.1.2)) le_rfl
      (div_nonneg zero_le_one hxpos.le)
      ((div_le_one hxpos).mpr (by linarith [x.2]))
  have hφ_inj : Function.Injective φ := by
    intro x₁ x₂ hφ
    have hp := congrArg (intervalProb K) hφ
    simp only [φ, intervalProb_intervalElem, sub_zero] at hp
    have hx₁ : 1 + (x₁.1 : ℝ) ≠ 0 := by linarith [x₁.2]
    have hx₂ : 1 + (x₂.1 : ℝ) ≠ 0 := by linarith [x₂.2]
    have heq : 1 + (x₁.1 : ℝ) = 1 + (x₂.1 : ℝ) := by
      rw [one_div, one_div, inv_inj] at hp
      exact hp
    exact Subtype.ext (Subtype.ext (by linarith))
  have : Countable Kpos := hφ_inj.countable
  let ψ : K → Option (Kpos ⊕ Kpos) := fun z ↦
    if hz : (0 : ℝ) < (z : ℝ) then some (Sum.inl ⟨z, hz⟩)
    else if hzn : (z : ℝ) < 0 then
      some (Sum.inr ⟨-z, by rw [Subfield.coe_neg]; linarith⟩)
    else none
  have hψ_inj : Function.Injective ψ := by
    intro z₁ z₂ hψ
    by_cases hz₁ : (0 : ℝ) < (z₁ : ℝ)
    · by_cases hz₂ : (0 : ℝ) < (z₂ : ℝ)
      · dsimp only [ψ] at hψ
        rw [dite_eq_left hz₁, dite_eq_left hz₂] at hψ
        exact congrArg Subtype.val (Sum.inl.inj (Option.some.inj hψ))
      · by_cases hzn₂ : (z₂ : ℝ) < 0 <;> simp [ψ, hz₁, hz₂, hzn₂] at hψ
    · by_cases hzn₁ : (z₁ : ℝ) < 0
      · by_cases hz₂ : (0 : ℝ) < (z₂ : ℝ)
        · simp [ψ, hz₁, hzn₁, hz₂] at hψ
        · by_cases hzn₂ : (z₂ : ℝ) < 0
          · dsimp only [ψ] at hψ
            rw [dite_eq_right hz₁, dite_eq_left hzn₁, dite_eq_right hz₂, dite_eq_left hzn₂] at hψ
            exact neg_inj.mp (congrArg Subtype.val (Sum.inr.inj (Option.some.inj hψ)))
          · simp [ψ, hz₁, hzn₁, hz₂, hzn₂] at hψ
      · by_cases hz₂ : (0 : ℝ) < (z₂ : ℝ)
        · simp [ψ, hz₁, hzn₁, hz₂] at hψ
        · by_cases hzn₂ : (z₂ : ℝ) < 0
          · simp [ψ, hz₁, hzn₁, hz₂, hzn₂] at hψ
          · simp only [not_lt] at hz₁ hzn₁ hz₂ hzn₂
            exact Subtype.ext (by linarith)
  exact hψ_inj.countable

/-- Every subfield `K : Subfield ℝ` is topologically dense in `ℝ` (since `ℚ ⊆ K`). -/
theorem dense_subfield_real (K : Subfield ℝ) : Dense (K : Set ℝ) :=
  Rat.denseRange_cast.mono (by rintro _ ⟨q, rfl⟩; exact SubfieldClass.ratCast_mem K q)

/-- There exists a proper subfield `K < ⊤` of `ℝ` that is both dense in `ℝ` and uncountable,
constructed by adjoining `s \ {t₀}` over `ℚ` for a transcendence basis `s` of `ℝ` over `ℚ` and
`t₀ ∈ s`. -/
theorem exists_proper_uncountable_dense_subfield_real :
    ∃ K : Subfield ℝ, K < ⊤ ∧ Dense (K : Set ℝ) ∧ ¬ Countable K := by
  open scoped IntermediateField.algebraAdjoinAdjoin in
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis ℚ ℝ
  have hR_uncount : Cardinal.aleph0 < Cardinal.mk ℝ :=
    Cardinal.aleph0_lt_mk_iff.mpr (inferInstance : Uncountable ℝ)
  have hQ_le : Cardinal.mk ℚ ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hs_nonempty : Nonempty s := by
    by_contra hempty
    rw [not_nonempty_iff] at hempty
    have halg : Algebra.IsAlgebraic ℚ ℝ := hs.isEmpty_iff_isAlgebraic.mp hempty
    have hle : Cardinal.mk ℝ ≤ Cardinal.aleph0 :=
      (Algebra.IsAlgebraic.cardinalMk_le_max ℚ ℝ).trans (max_le hQ_le le_rfl)
    exact not_le_of_gt hR_uncount hle
  have hs_uncount : ¬ Countable s := by
    intro hcnt
    have hcard := hs.lift_cardinalMk_eq_max_lift
    simp only [Cardinal.lift_id] at hcard
    have hs_le : Cardinal.mk s ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    have hR_le : Cardinal.mk ℝ ≤ Cardinal.aleph0 := by
      rw [hcard]
      exact sup_le (sup_le hQ_le hs_le) le_rfl
    exact not_le_of_gt hR_uncount hR_le
  obtain ⟨t₀⟩ := hs_nonempty
  let s' : Set ℝ := s \ {(t₀ : ℝ)}
  have hs'_uncount : ¬ s'.Countable := by
    intro hcnt
    have hs_cnt : s.Countable :=
      (hcnt.insert (t₀ : ℝ)).mono (Set.subset_insert_sdiff_singleton _ _)
    exact hs_uncount hs_cnt.to_subtype
  let L : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ s'
  let K : Subfield ℝ := L.toSubfield
  refine ⟨K, lt_top_iff_ne_top.mpr ?_, dense_subfield_real K, ?_⟩
  · intro htop
    have ht₀L : (t₀ : ℝ) ∈ L := by
      change (t₀ : ℝ) ∈ (K : Set ℝ)
      rw [htop]
      trivial
    have hu_img : ((↑) : s → ℝ) '' ({t₀}ᶜ : Set s) = s' := by
      ext y
      simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff, Subtype.exists, s',
        Set.mem_sdiff]
      constructor
      · rintro ⟨y, hy, hne, rfl⟩
        exact ⟨hy, fun h ↦ hne (Subtype.ext h)⟩
      · rintro ⟨hy, hne⟩
        exact ⟨y, hy, fun h ↦ hne (congrArg Subtype.val h), rfl⟩
    have htrans : Transcendental (Algebra.adjoin ℚ s') (t₀ : ℝ) := by
      rw [← hu_img]
      exact hs.1.transcendental_adjoin (s := ({t₀}ᶜ : Set s)) (i := t₀) (by simp)
    have halgL : IsAlgebraic (Algebra.adjoin ℚ s') (⟨(t₀ : ℝ), ht₀L⟩ : L) :=
      Algebra.IsAlgebraic.isAlgebraic _
    exact htrans (halgL.algHom (IsScalarTower.toAlgHom (Algebra.adjoin ℚ s') L ℝ))
  · intro hKcnt
    have hKset : (K : Set ℝ).Countable := Set.countable_coe_iff.mp hKcnt
    exact hs'_uncount (hKset.mono (IntermediateField.subset_adjoin ℚ s'))

end Papers.arxiv_2501_14567
