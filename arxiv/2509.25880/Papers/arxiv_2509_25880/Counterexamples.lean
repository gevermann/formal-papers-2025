module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Luke Bayzid, Alexandre Madeira, and Manuel A. Martins, "A Function-Set Framework: General
Properties and Applications to Modal Logic", arXiv:2509.25880 (v1; EPTCS 430, 2025, pp. 1-7;
DOI: 10.4204/EPTCS.430.1), https://arxiv.org/abs/2509.25880v1. Original paper copyright (c) 2025
L. Bayzid, A. Madeira, & M. A. Martins, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.Order.SuccPred.Fin
public import Papers.arxiv_2509_25880.Determinability

import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Countable-Time Iterator and Determinability Counterexamples

This module formalizes four counterexamples clarifying the hypotheses needed for the equivalence
between determinability and the existence of an iterator in Section 2.1 (lines 113–148) of Luke
Bayzid, Alexandre Madeira, and Manuel A. Martins, *A Function-Set Framework: General Properties and
Applications to Modal Logic* (arXiv:2509.25880, EPTCS 430, 2025, pp. 1–7):

1. Over the dense countable linear order `ℚ`, no element admits an order-theoretic immediate
   successor (`Papers.arxiv_2509_25880.rat_not_exists_immediate_succ`), and the singleton step
   context `Papers.arxiv_2509_25880.ratStepContext` is determinable
   (`Papers.arxiv_2509_25880.ratStepContext_isDeterminable`) while admitting no literal arithmetic
   `+ 1` iterator (`Papers.arxiv_2509_25880.not_hasAddOneIterator_ratStepContext`).
2. Over `Papers.arxiv_2509_25880.TwoCopyInt` (two lexicographic copies of `ℤ`, isomorphic to
   `Bool ×ₗ ℤ`), time is nonempty, countable, linearly ordered, equipped with a `SuccOrder`
   without maximal elements, and fails `IsSuccArchimedean`
   (`Papers.arxiv_2509_25880.not_isSuccArchimedean_twoCopyInt`); the prefix-closed constant
   singleton context `Papers.arxiv_2509_25880.twoCopyIntConstContext` admits an order-theoretic
   iterator (`Papers.arxiv_2509_25880.twoCopyIntConstContext_hasIterator`) while failing to be
   determinable (`Papers.arxiv_2509_25880.twoCopyIntConstContext_not_isDeterminable`).
3. Without trajectory prefix-limit closure `Papers.arxiv_2509_25880.IsPrefixClosed`, an infinite
   context over `ℕ` can admit an iterator while failing to be determinable
   (`Papers.arxiv_2509_25880.not_isDeterminable_prefixUnclosedWitness`).
4. Without `NoMaxOrder T`, a prefix-closed two-element context over `Fin 2` can admit an iterator
   while failing to be determinable (`Papers.arxiv_2509_25880.not_isDeterminable_fin2Witness`).

## Main declarations

- `Papers.arxiv_2509_25880.isPrefixClosed_singleton`: every singleton context over a preordered
  time type is prefix-closed.
- `Papers.arxiv_2509_25880.rat_not_exists_immediate_succ`: no rational number has an immediate
  successor in `ℚ`.
- `Papers.arxiv_2509_25880.isEmpty_succOrder_rat`: `ℚ` admits no `SuccOrder` instance.
- `Papers.arxiv_2509_25880.HasAddOneIterator`: literal arithmetic `t + 1` iterator property for
  contexts over `[LE T] [Add T] [One T]`.
- `Papers.arxiv_2509_25880.ratStepInstance`, `Papers.arxiv_2509_25880.ratStepContext`,
  `Papers.arxiv_2509_25880.ratStepContext_nonempty`,
  `Papers.arxiv_2509_25880.ratStepContext_isPrefixClosed`,
  `Papers.arxiv_2509_25880.ratStepContext_isDeterminable`,
  `Papers.arxiv_2509_25880.not_hasAddOneIterator_ratStepContext`,
  `Papers.arxiv_2509_25880.exists_countable_isDeterminable_not_hasAddOneIterator`: determinable
  singleton step context over `ℚ` with no `+ 1` iterator.
- `Papers.arxiv_2509_25880.TwoCopyInt`, `Papers.arxiv_2509_25880.twoCopyIntEquivLex`,
  `Papers.arxiv_2509_25880.not_isSuccArchimedean_twoCopyInt`: countable linear `SuccOrder` with
  `NoMaxOrder` and `¬ IsSuccArchimedean`.
- `Papers.arxiv_2509_25880.twoCopyIntConstContext`,
  `Papers.arxiv_2509_25880.twoCopyIntConstContext_nonempty`,
  `Papers.arxiv_2509_25880.twoCopyIntConstContext_isPrefixClosed`,
  `Papers.arxiv_2509_25880.twoCopyIntConstContext_hasIterator`,
  `Papers.arxiv_2509_25880.twoCopyIntConstContext_not_isDeterminable`,
  `Papers.arxiv_2509_25880.exists_countable_noMaxOrder_hasIterator_not_isDeterminable`: nonempty
  prefix-closed context with an iterator that is not determinable.
- `Papers.arxiv_2509_25880.not_isDeterminable_prefixUnclosedWitness`,
  `Papers.arxiv_2509_25880.not_isDeterminable_fin2Witness`: sharpness counterexamples showing
  that `IsPrefixClosed` and `NoMaxOrder T` cannot be dropped from Theorem 2.2.

## Source correspondence

- Section 2.1 (lines 113–133):
  `Papers.arxiv_2509_25880.HasAddOneIterator`,
  `Papers.arxiv_2509_25880.rat_not_exists_immediate_succ`,
  `Papers.arxiv_2509_25880.ratStepInstance`, `Papers.arxiv_2509_25880.ratStepContext`,
  `Papers.arxiv_2509_25880.ratStepContext_isDeterminable`,
  `Papers.arxiv_2509_25880.not_hasAddOneIterator_ratStepContext`,
  `Papers.arxiv_2509_25880.exists_countable_isDeterminable_not_hasAddOneIterator`.
- Section 2.1 (lines 135–148):
  `Papers.arxiv_2509_25880.TwoCopyInt`, `Papers.arxiv_2509_25880.twoCopyIntEquivLex`,
  `Papers.arxiv_2509_25880.not_isSuccArchimedean_twoCopyInt`,
  `Papers.arxiv_2509_25880.twoCopyIntConstContext`,
  `Papers.arxiv_2509_25880.twoCopyIntConstContext_hasIterator`,
  `Papers.arxiv_2509_25880.twoCopyIntConstContext_not_isDeterminable`,
  `Papers.arxiv_2509_25880.exists_countable_noMaxOrder_hasIterator_not_isDeterminable`,
  `Papers.arxiv_2509_25880.not_isDeterminable_prefixUnclosedWitness`,
  `Papers.arxiv_2509_25880.not_isDeterminable_fin2Witness`.

## Formalization notes

1. **Countable determinable-to-iterator implication (Section 2.1, lines 113–133)**: A statement
   discrepancy arises if $t + 1$ is interpreted literally on an arbitrary countable linear order:
   `ℚ` is countable and linearly ordered without immediate successors, and `ratStepContext` is
   determinable (via piecewise-linear rescaling on upper rays) yet has no `+ 1` iterator because
   monotone bijections `Set.Ici 0 → Set.Ici (3 / 2)` need not send `0 + 1` to `3 / 2 + 1`.
   Formulating iterators via `[SuccOrder T]` (`Order.succ t`) resolves this unconditionally in
   `Papers.arxiv_2509_25880.hasIterator_of_isDeterminable`.
2. **Countable iterator-to-determinable implication (Section 2.1, lines 135–148)**: Even over a
   nonempty, countable, linearly ordered `SuccOrder` without maximal elements and for a nonempty
   `IsPrefixClosed` context, `[IsSuccArchimedean T]` cannot be omitted: on `TwoCopyInt`
   ($\mathbf{2} \times_{\mathrm{lex}} \mathbb{Z}$), the upper ray `Set.Ici ⟨false, 0⟩` contains two
   copies of `ℕ` and `ℤ` whereas `Set.Ici ⟨true, 0⟩` is order-isomorphic to `ℕ`, so
   `twoCopyIntConstContext` admits an iterator while admitting no order isomorphism between those
   upper rays. Likewise, neither `IsPrefixClosed`
   (`Papers.arxiv_2509_25880.not_isDeterminable_prefixUnclosedWitness`) nor `NoMaxOrder T`
   (`Papers.arxiv_2509_25880.not_isDeterminable_fin2Witness`) can be omitted.
-/

public section

namespace Papers.arxiv_2509_25880

universe u v w

/-! ### Prefix-closure of singleton contexts -/

section SingletonPrefixClosed

variable {E : Type u} {T : Type v} {S : Type w} [Preorder T]

/-- Every singleton context `{ω₀}` over a preordered time type is prefix-closed. -/
theorem isPrefixClosed_singleton (ω₀ : E × T → S) :
    IsPrefixClosed ({ω₀} : Set (E × T → S)) := by
  rw [isPrefixClosed_iff]
  intro ω hprefix
  rw [Set.mem_singleton_iff]
  funext ⟨e, s⟩
  obtain ⟨ω', hω', heq⟩ := hprefix s
  rw [Set.mem_singleton_iff] at hω'
  rw [← heq e s le_rfl, hω']

end SingletonPrefixClosed

/-! ### Dense countable time `ℚ` under arithmetic `t + 1` -/

section RatAddOneCounterexample

/-- No rational number `q : ℚ` admits an order-theoretic immediate successor in `ℚ`. -/
theorem rat_not_exists_immediate_succ (q : ℚ) :
    ¬ ∃ s : ℚ, q < s ∧ ∀ r : ℚ, q < r → s ≤ r := by
  rintro ⟨s, hqs, hmin⟩
  have hmid_gt : q < (q + s) / 2 := by linarith
  have hmid_lt : (q + s) / 2 < s := by linarith
  exact not_le_of_gt hmid_lt (hmin ((q + s) / 2) hmid_gt)

/-- `ℚ` admits no `SuccOrder` instance because no rational number has an immediate successor. -/
theorem isEmpty_succOrder_rat : IsEmpty (SuccOrder ℚ) := by
  refine ⟨fun inst ↦ ?_⟩
  exact rat_not_exists_immediate_succ (0 : ℚ)
    ⟨@Order.succ ℚ _ inst 0, @Order.lt_succ_of_not_isMax ℚ _ inst 0 (not_isMax 0),
      fun r hr ↦ @Order.succ_le_of_lt ℚ _ inst 0 r hr⟩

/-- A context `Ω` over a time type `T` equipped with `[LE T]`, `[Add T]`, and `[One T]` *has an
arithmetic `+ 1` iterator* if there is a map `i` from active states of `Ω` to sets of active states
of `Ω` computing `{timeCurry ω' (t + 1) | ω' ∈ consistencyContext Ω ω t}` solely from
`timeCurry ω t`. -/
def HasAddOneIterator {E : Type u} {T : Type v} {S : Type w} [LE T] [Add T] [One T]
    (Ω : Set (E × T → S)) : Prop :=
  ∃ i : activeStates Ω → Set (activeStates Ω),
    ∀ (ω : E × T → S) (hω : ω ∈ Ω) (t : T),
      Subtype.val '' i ⟨timeCurry ω t, timeCurry_mem_activeStates hω t⟩ =
        {b : E → S | ∃ ω' ∈ consistencyContext Ω ω t, timeCurry ω' (t + 1) = b}

theorem hasAddOneIterator_def {E : Type u} {T : Type v} {S : Type w} [LE T] [Add T] [One T]
    (Ω : Set (E × T → S)) :
    HasAddOneIterator Ω =
      (∃ i : activeStates Ω → Set (activeStates Ω),
        ∀ (ω : E × T → S) (hω : ω ∈ Ω) (t : T),
          Subtype.val '' i ⟨timeCurry ω t, timeCurry_mem_activeStates hω t⟩ =
            {b : E → S | ∃ ω' ∈ consistencyContext Ω ω t, timeCurry ω' (t + 1) = b}) := by
  rfl

@[simp, grind =]
theorem hasAddOneIterator_iff {E : Type u} {T : Type v} {S : Type w} [LE T] [Add T] [One T]
    {Ω : Set (E × T → S)} :
    HasAddOneIterator Ω ↔
      ∃ i : activeStates Ω → Set (activeStates Ω),
        ∀ (ω : E × T → S) (hω : ω ∈ Ω) (t : T),
          Subtype.val '' i ⟨timeCurry ω t, timeCurry_mem_activeStates hω t⟩ =
            {b : E → S | ∃ ω' ∈ consistencyContext Ω ω t, timeCurry ω' (t + 1) = b} := by
  rfl

/-- Step timeline on `Unit × ℚ → Bool` taking value `false` for `t < 2` and `true` for `2 ≤ t`. -/
def ratStepInstance : Unit × ℚ → Bool :=
  fun p ↦ decide ((2 : ℚ) ≤ p.2)

theorem ratStepInstance_def :
    ratStepInstance = fun p : Unit × ℚ ↦ decide ((2 : ℚ) ≤ p.2) := by
  rfl

@[simp, grind =]
theorem ratStepInstance_apply (p : Unit × ℚ) :
    ratStepInstance p = decide ((2 : ℚ) ≤ p.2) := by
  rfl

/-- Singleton context `{ratStepInstance}` over entity type `Unit`, countable dense time `ℚ`, and
state type `Bool`. -/
def ratStepContext : Set (Unit × ℚ → Bool) :=
  {ratStepInstance}

theorem ratStepContext_def : ratStepContext = {ratStepInstance} := by
  rfl

@[simp, grind =]
theorem mem_ratStepContext {ω : Unit × ℚ → Bool} :
    ω ∈ ratStepContext ↔ ω = ratStepInstance := by
  rfl

/-- The singleton step context `ratStepContext` is nonempty. -/
theorem ratStepContext_nonempty : ratStepContext.Nonempty :=
  ⟨ratStepInstance, mem_ratStepContext.mpr rfl⟩

/-- The singleton step context `ratStepContext` is prefix-closed. -/
theorem ratStepContext_isPrefixClosed : IsPrefixClosed ratStepContext :=
  isPrefixClosed_singleton ratStepInstance

private def ratPiecewiseRescale (t t' x : ℚ) : ℚ :=
  if x < 2 then t' + (x - t) * ((2 - t') / (2 - t)) else x

private lemma ratPiecewiseRescale_lt_two_iff {t t' : ℚ} (ht : t < 2) (ht' : t' < 2) (x : ℚ) :
    ratPiecewiseRescale t t' x < 2 ↔ x < 2 := by
  dsimp only [ratPiecewiseRescale]
  split_ifs with hx
  · simp only [hx, iff_true]
    have hden_pos : 0 < 2 - t := by linarith
    have hnum_pos : 0 < 2 - t' := by linarith
    have hx_pos : 0 < 2 - x := by linarith
    have hquot_pos : 0 < (2 - t') / (2 - t) := div_pos hnum_pos hden_pos
    have hprod_pos : 0 < (2 - x) * ((2 - t') / (2 - t)) := mul_pos hx_pos hquot_pos
    have hid : 2 - (t' + (x - t) * ((2 - t') / (2 - t))) = (2 - x) * ((2 - t') / (2 - t)) := by
      have hne : (2 : ℚ) - t ≠ 0 := by linarith
      field_simp
      ring
    linarith
  · simp only [hx]

private lemma ratPiecewiseRescale_ge {t t' x : ℚ} (ht : t < 2) (ht' : t' < 2) (hx : t ≤ x) :
    t' ≤ ratPiecewiseRescale t t' x := by
  dsimp only [ratPiecewiseRescale]
  split_ifs with hx2
  · have hden_pos : 0 < 2 - t := by linarith
    have hnum_nonneg : 0 ≤ 2 - t' := by linarith
    have hx_nonneg : 0 ≤ x - t := by linarith
    have hterm_nonneg : 0 ≤ (x - t) * ((2 - t') / (2 - t)) :=
      mul_nonneg hx_nonneg (div_nonneg hnum_nonneg hden_pos.le)
    linarith
  · linarith

private lemma ratPiecewiseRescale_of_lt {t t' x : ℚ} (hx : x < 2) :
    ratPiecewiseRescale t t' x = t' + (x - t) * ((2 - t') / (2 - t)) := by
  simp only [ratPiecewiseRescale, hx, ↓reduceIte]

private lemma ratPiecewiseRescale_of_not_lt {t t' x : ℚ} (hx : ¬ x < 2) :
    ratPiecewiseRescale t t' x = x := by
  simp only [ratPiecewiseRescale, hx, ↓reduceIte]

private lemma ratPiecewiseRescale_cancel {t t' : ℚ} (ht : t < 2) (ht' : t' < 2) (x : ℚ) :
    ratPiecewiseRescale t' t (ratPiecewiseRescale t t' x) = x := by
  have hiff := ratPiecewiseRescale_lt_two_iff ht ht' x
  by_cases hx : x < 2
  · have hy : ratPiecewiseRescale t t' x < 2 := hiff.mpr hx
    rw [ratPiecewiseRescale_of_lt hy, ratPiecewiseRescale_of_lt hx]
    have hne : (2 : ℚ) - t ≠ 0 := by linarith
    have hne' : (2 : ℚ) - t' ≠ 0 := by linarith
    field_simp
    ring
  · have hy : ¬ ratPiecewiseRescale t t' x < 2 := mt hiff.mp hx
    rw [ratPiecewiseRescale_of_not_lt hy, ratPiecewiseRescale_of_not_lt hx]

private lemma ratPiecewiseRescale_mono {t t' : ℚ} (ht : t < 2) (ht' : t' < 2) :
    Monotone (ratPiecewiseRescale t t') := by
  intro x y hxy
  have hden_pos : 0 < 2 - t := by linarith
  have hnum_pos : 0 < 2 - t' := by linarith
  have hquot_nonneg : 0 ≤ (2 - t') / (2 - t) := (div_pos hnum_pos hden_pos).le
  by_cases hx : x < 2
  · by_cases hy : y < 2
    · rw [ratPiecewiseRescale_of_lt hx, ratPiecewiseRescale_of_lt hy]
      have hdiff : 0 ≤ (y - x) * ((2 - t') / (2 - t)) :=
        mul_nonneg (by linarith) hquot_nonneg
      linarith
    · have hlt := (ratPiecewiseRescale_lt_two_iff ht ht' x).mpr hx
      rw [ratPiecewiseRescale_of_not_lt hy]
      linarith
  · have hy : ¬ y < 2 := by linarith
    rw [ratPiecewiseRescale_of_not_lt hx, ratPiecewiseRescale_of_not_lt hy]
    exact hxy

private lemma futureSet_ratStepContext_eq (t : ℚ) :
    futureSet ratStepContext ratStepInstance t = {futureRestrict t ratStepInstance} := by
  ext f
  simp only [mem_futureSet, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ω', hω', rfl⟩
    have hmem : ω' ∈ ratStepContext := consistencyContext_subset _ _ _ hω'
    rw [mem_ratStepContext] at hmem
    rw [hmem]
  · rintro rfl
    exact ⟨ratStepInstance, mem_consistencyContext_self (mem_ratStepContext.mpr rfl) t, rfl⟩

/-- The singleton step context `ratStepContext` over `ℚ` is determinable. -/
theorem ratStepContext_isDeterminable : IsDeterminable ratStepContext := by
  rw [isDeterminable_iff]
  intro ω hω ω' hω' t t' heq
  rw [mem_ratStepContext] at hω hω'
  subst hω hω'
  have hdec : decide ((2 : ℚ) ≤ t) = decide ((2 : ℚ) ≤ t') := by
    simpa [timeCurry_apply, ratStepInstance_apply] using congrFun heq ()
  have hiff_two : (2 : ℚ) ≤ t ↔ (2 : ℚ) ≤ t' := by
    simpa [decide_eq_decide] using hdec
  by_cases ht : (2 : ℚ) ≤ t
  · have ht' : (2 : ℚ) ≤ t' := hiff_two.mp ht
    let τ : Set.Ici t → Set.Ici t' := fun x ↦
      ⟨x.1 - t + t', Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp x.2])⟩
    let σ : Set.Ici t' → Set.Ici t := fun y ↦
      ⟨y.1 - t' + t, Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp y.2])⟩
    refine ⟨τ, ?_, ?_, ?_⟩
    · intro x₁ x₂ hx
      change x₁.1 - t + t' ≤ x₂.1 - t + t'
      linarith [Subtype.coe_le_coe.mpr hx]
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨σ, fun x ↦ Subtype.ext (by dsimp [τ, σ]; ring),
          fun y ↦ Subtype.ext (by dsimp [τ, σ]; ring)⟩
    · rw [futureSet_ratStepContext_eq t, futureSet_ratStepContext_eq t', Set.image_singleton]
      congr 1
      funext x e
      simp only [Function.comp_apply, futureRestrict_apply, timeCurry_apply, ratStepInstance_apply,
        decide_eq_decide]
      constructor <;> intro _
      · exact ht'.trans (τ x).2
      · exact ht.trans x.2
  · have ht_lt : t < 2 := lt_of_not_ge ht
    have ht'_lt : t' < 2 := lt_of_not_ge (mt hiff_two.mpr ht)
    let τ : Set.Ici t → Set.Ici t' := fun x ↦
      ⟨ratPiecewiseRescale t t' x.1, ratPiecewiseRescale_ge ht_lt ht'_lt x.2⟩
    let σ : Set.Ici t' → Set.Ici t := fun y ↦
      ⟨ratPiecewiseRescale t' t y.1, ratPiecewiseRescale_ge ht'_lt ht_lt y.2⟩
    refine ⟨τ, ?_, ?_, ?_⟩
    · intro x₁ x₂ hx
      exact ratPiecewiseRescale_mono ht_lt ht'_lt hx
    · exact Function.bijective_iff_has_inverse.mpr
        ⟨σ, fun x ↦ Subtype.ext (ratPiecewiseRescale_cancel ht_lt ht'_lt x.1),
          fun y ↦ Subtype.ext (ratPiecewiseRescale_cancel ht'_lt ht_lt y.1)⟩
    · rw [futureSet_ratStepContext_eq t, futureSet_ratStepContext_eq t', Set.image_singleton]
      congr 1
      funext x e
      simp only [Function.comp_apply, futureRestrict_apply, timeCurry_apply, ratStepInstance_apply,
        decide_eq_decide]
      rw [← not_lt, ← not_lt]
      exact (ratPiecewiseRescale_lt_two_iff ht_lt ht'_lt x.1).not.symm

/-- The determinable step context `ratStepContext` over `ℚ` admits no arithmetic `+ 1` iterator. -/
theorem not_hasAddOneIterator_ratStepContext : ¬ HasAddOneIterator ratStepContext := by
  rintro ⟨i, hi⟩
  have hmem : ratStepInstance ∈ ratStepContext := mem_ratStepContext.mpr rfl
  have heq : timeCurry ratStepInstance (0 : ℚ) = timeCurry ratStepInstance (3 / 2 : ℚ) := by
    funext e
    simp only [timeCurry_apply, ratStepInstance_apply, decide_eq_decide]
    constructor <;> intro h <;> linarith
  have hsub : (⟨timeCurry ratStepInstance (0 : ℚ), timeCurry_mem_activeStates hmem 0⟩ :
      activeStates ratStepContext) =
      ⟨timeCurry ratStepInstance (3 / 2 : ℚ), timeCurry_mem_activeStates hmem (3 / 2)⟩ :=
    Subtype.ext heq
  have hsets :
      {b : Unit → Bool |
        ∃ ω' ∈ consistencyContext ratStepContext ratStepInstance (0 : ℚ),
          timeCurry ω' (0 + 1) = b} =
      {b : Unit → Bool |
        ∃ ω' ∈ consistencyContext ratStepContext ratStepInstance (3 / 2 : ℚ),
          timeCurry ω' (3 / 2 + 1) = b} := by
    rw [← hi ratStepInstance hmem 0, ← hi ratStepInstance hmem (3 / 2), hsub]
  have hrhs : timeCurry ratStepInstance (3 / 2 + 1 : ℚ) ∈
      {b : Unit → Bool |
        ∃ ω' ∈ consistencyContext ratStepContext ratStepInstance (3 / 2 : ℚ),
          timeCurry ω' (3 / 2 + 1) = b} :=
    ⟨ratStepInstance, mem_consistencyContext_self hmem (3 / 2), rfl⟩
  rw [← hsets] at hrhs
  obtain ⟨ω', hω', hcur⟩ := hrhs
  have hω'eq : ω' = ratStepInstance := mem_ratStepContext.mp (consistencyContext_subset _ _ _ hω')
  subst hω'eq
  have hval := congrFun hcur ()
  simp only [timeCurry_apply, ratStepInstance_apply] at hval
  have h2le1 : (2 : ℚ) ≤ 0 + 1 :=
    of_decide_eq_true (hval.trans (decide_eq_true (by linarith : (2 : ℚ) ≤ 3 / 2 + 1)))
  linarith

/-- There exists a nonempty, countable, linearly ordered time type `T` equipped with `Add T` and
`One T` that has no order-theoretic immediate successors, together with a nonempty, prefix-closed,
determinable context `Ω : Set (Unit × T → Bool)` admitting no arithmetic `+ 1` iterator. -/
theorem exists_countable_isDeterminable_not_hasAddOneIterator :
    ∃ (T : Type) (_ : LinearOrder T) (_ : Add T) (_ : One T) (Ω : Set (Unit × T → Bool)),
      Nonempty T ∧ Countable T ∧
        (∀ q : T, ¬ ∃ s : T, q < s ∧ ∀ r : T, q < r → s ≤ r) ∧
        Ω.Nonempty ∧ IsPrefixClosed Ω ∧ IsDeterminable Ω ∧ ¬ HasAddOneIterator Ω :=
  ⟨ℚ, inferInstance, inferInstance, inferInstance, ratStepContext, inferInstance, inferInstance,
    rat_not_exists_immediate_succ, ratStepContext_nonempty, ratStepContext_isPrefixClosed,
    ratStepContext_isDeterminable, not_hasAddOneIterator_ratStepContext⟩

end RatAddOneCounterexample

/-! ### Non-`IsSuccArchimedean` countable successor order `TwoCopyInt` -/

section TwoCopyIntCounterexample

/-- Two lexicographic copies of `ℤ`, representing the ordered sum of two copies of `ℤ`
(`Bool ×ₗ ℤ`). -/
@[ext]
structure TwoCopyInt : Type where
  /-- Boolean index selecting the lower (`false`) or upper (`true`) copy of `ℤ`. -/
  copy : Bool
  /-- Integer coordinate within the selected copy of `ℤ`. -/
  val : ℤ
  deriving DecidableEq

/-- Canonical equivalence between `TwoCopyInt` and the lexicographic product `Bool ×ₗ ℤ`. -/
def twoCopyIntEquivLex : TwoCopyInt ≃ Bool ×ₗ ℤ where
  toFun x := toLex (x.copy, x.val)
  invFun p := ⟨(ofLex p).1, (ofLex p).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem twoCopyIntEquivLex_def :
    twoCopyIntEquivLex =
      ⟨fun x ↦ toLex (x.copy, x.val), fun p ↦ ⟨(ofLex p).1, (ofLex p).2⟩,
        fun _ ↦ rfl, fun _ ↦ rfl⟩ := by
  rfl

@[simp, grind =]
theorem twoCopyIntEquivLex_apply (x : TwoCopyInt) :
    twoCopyIntEquivLex x = toLex (x.copy, x.val) := by
  cases x
  rfl

@[simp, grind =]
theorem twoCopyIntEquivLex_symm_apply (p : Bool ×ₗ ℤ) :
    twoCopyIntEquivLex.symm p = ⟨(ofLex p).1, (ofLex p).2⟩ := by
  rfl

/-- `TwoCopyInt` is inhabited by `⟨false, 0⟩`. -/
instance instNonemptyTwoCopyInt : Nonempty TwoCopyInt :=
  ⟨⟨false, 0⟩⟩

/-- `TwoCopyInt` is countable via its injection into `Bool × ℤ`. -/
instance instCountableTwoCopyInt : Countable TwoCopyInt :=
  Function.Injective.countable (f := fun x : TwoCopyInt ↦ (x.copy, x.val))
    (fun x y h ↦ by
      ext
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h)

/-- Computable lexicographic `LinearOrder` on `TwoCopyInt`, lifted along `twoCopyIntEquivLex`. -/
instance instLinearOrderTwoCopyInt : LinearOrder TwoCopyInt :=
  LinearOrder.lift' twoCopyIntEquivLex twoCopyIntEquivLex.injective

/-- Characterization of `≤` on `TwoCopyInt` in terms of `copy` and `val`. -/
theorem TwoCopyInt.le_iff {x y : TwoCopyInt} :
    x ≤ y ↔ x.copy < y.copy ∨ x.copy = y.copy ∧ x.val ≤ y.val :=
  Prod.Lex.toLex_le_toLex

/-- Characterization of `<` on `TwoCopyInt` in terms of `copy` and `val`. -/
theorem TwoCopyInt.lt_iff {x y : TwoCopyInt} :
    x < y ↔ x.copy < y.copy ∨ x.copy = y.copy ∧ x.val < y.val :=
  Prod.Lex.toLex_lt_toLex

/-- Successor order on `TwoCopyInt` advancing the integer coordinate `x.val` by `1` within the
same copy `x.copy`. -/
instance instSuccOrderTwoCopyInt : SuccOrder TwoCopyInt :=
  SuccOrder.ofSuccLeIff (fun x ↦ ⟨x.copy, x.val + 1⟩) (fun {a b} ↦ by
    rw [TwoCopyInt.le_iff, TwoCopyInt.lt_iff]
    exact or_congr_right (and_congr_right fun _ ↦ Int.add_one_le_iff))

@[simp, grind =]
theorem succ_twoCopyInt (x : TwoCopyInt) :
    Order.succ x = ⟨x.copy, x.val + 1⟩ :=
  rfl

@[simp, grind =]
theorem succ_iterate_twoCopyInt (n : ℕ) (x : TwoCopyInt) :
    Order.succ^[n] x = ⟨x.copy, x.val + n⟩ := by
  cases x with
  | mk _ _ =>
    induction n with
    | zero =>
      ext <;> simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, succ_twoCopyInt]
      ext
      · rfl
      · dsimp only
        omega

/-- `TwoCopyInt` has no maximal element because `⟨x.copy, x.val + 1⟩` is strictly larger than
`x`. -/
instance instNoMaxOrderTwoCopyInt : NoMaxOrder TwoCopyInt where
  exists_gt x := ⟨⟨x.copy, x.val + 1⟩, TwoCopyInt.lt_iff.mpr (Or.inr ⟨rfl, by dsimp; omega⟩)⟩

/-- `TwoCopyInt` is not successor-archimedean: `⟨false, 0⟩ ≤ ⟨true, 0⟩`, yet every iterate of
`Order.succ` starting at `⟨false, 0⟩` remains in the `false` copy. -/
theorem not_isSuccArchimedean_twoCopyInt : ¬ IsSuccArchimedean TwoCopyInt := by
  intro harch
  have hle : (⟨false, 0⟩ : TwoCopyInt) ≤ ⟨true, 0⟩ :=
    TwoCopyInt.le_iff.mpr (Or.inl (by decide))
  obtain ⟨n, hn⟩ := @IsSuccArchimedean.exists_succ_iterate_of_le TwoCopyInt _ _ harch _ _ hle
  rw [succ_iterate_twoCopyInt] at hn
  have hcopy := congrArg TwoCopyInt.copy hn
  exact Bool.false_ne_true hcopy

/-- Constant singleton context `{fun _ ↦ false}` over entity type `Unit`, time type `TwoCopyInt`,
and state type `Bool`. -/
def twoCopyIntConstContext : Set (Unit × TwoCopyInt → Bool) :=
  {fun _ ↦ false}

theorem twoCopyIntConstContext_def :
    twoCopyIntConstContext = {fun _ : Unit × TwoCopyInt ↦ false} := by
  rfl

@[simp, grind =]
theorem mem_twoCopyIntConstContext {ω : Unit × TwoCopyInt → Bool} :
    ω ∈ twoCopyIntConstContext ↔ ω = fun _ ↦ false := by
  rfl

/-- The constant singleton context `twoCopyIntConstContext` is nonempty. -/
theorem twoCopyIntConstContext_nonempty : twoCopyIntConstContext.Nonempty :=
  ⟨fun _ ↦ false, mem_twoCopyIntConstContext.mpr rfl⟩

/-- The constant singleton context `twoCopyIntConstContext` is prefix-closed. -/
theorem twoCopyIntConstContext_isPrefixClosed : IsPrefixClosed twoCopyIntConstContext :=
  isPrefixClosed_singleton (fun _ ↦ false)

/-- The constant singleton context `twoCopyIntConstContext` admits an order-theoretic iterator. -/
theorem twoCopyIntConstContext_hasIterator : HasIterator twoCopyIntConstContext := by
  rw [hasIterator_iff_exists_total]
  refine ⟨fun _ ↦ {fun _ ↦ false}, fun ω hω t ↦ ?_⟩
  rw [mem_twoCopyIntConstContext] at hω
  subst hω
  ext b
  simp only [mem_consistencyNextStates, Set.mem_singleton_iff]
  constructor
  · rintro ⟨ω', hω', rfl⟩
    have hω'mem : ω' = fun _ ↦ false :=
      mem_twoCopyIntConstContext.mp (consistencyContext_subset _ _ _ hω')
    subst hω'mem
    rfl
  · rintro rfl
    exact ⟨fun _ ↦ false,
      mem_consistencyContext_self (mem_twoCopyIntConstContext.mpr rfl) t, rfl⟩

/-- The constant singleton context `twoCopyIntConstContext` is not determinable because the upper
rays `Set.Ici ⟨false, 0⟩` and `Set.Ici ⟨true, 0⟩` are not order-isomorphic. -/
theorem twoCopyIntConstContext_not_isDeterminable : ¬ IsDeterminable twoCopyIntConstContext := by
  intro hdet
  let ω₀ : Unit × TwoCopyInt → Bool := fun _ ↦ false
  have hω₀ : ω₀ ∈ twoCopyIntConstContext := mem_twoCopyIntConstContext.mpr rfl
  let t : TwoCopyInt := ⟨false, 0⟩
  let t' : TwoCopyInt := ⟨true, 0⟩
  have heq : timeCurry ω₀ t = timeCurry ω₀ t' := rfl
  obtain ⟨e, -⟩ := isDeterminable_iff_exists_orderIso.mp hdet ω₀ hω₀ ω₀ hω₀ t t' heq
  let z : Set.Ici t := ⟨t', TwoCopyInt.le_iff.mpr (Or.inl (by decide))⟩
  let y : Set.Ici t' := e z
  have hy_ge : t' ≤ y.1 := y.2
  have hy_copy : y.1.copy = true ∧ 0 ≤ y.1.val := by
    rcases TwoCopyInt.le_iff.mp hy_ge with hlt | ⟨hcp, hval⟩
    · exact absurd hlt (by cases y.1.copy <;> decide)
    · exact ⟨hcp.symm, hval⟩
  let k : ℕ := y.1.val.toNat + 1
  let x : Set.Ici t := ⟨Order.succ^[k] t, Order.le_succ_iterate k t⟩
  have hxz : x < z := by
    change Order.succ^[k] t < t'
    rw [succ_iterate_twoCopyInt]
    exact TwoCopyInt.lt_iff.mpr (Or.inl Bool.false_lt_true)
  have hexz : e x < y := e.strictMono hxz
  have hex_eq : e x = ⟨Order.succ^[k] t', Order.le_succ_iterate k t'⟩ :=
    orderIso_Ici_apply_succ_iterate e k
  have hlt_val : Order.succ^[k] t' < y.1 := by
    have hsub : (e x).1 < y.1 := hexz
    rwa [hex_eq] at hsub
  rw [succ_iterate_twoCopyInt, TwoCopyInt.lt_iff] at hlt_val
  rcases hlt_val with hlt_cp | ⟨_, hval_lt⟩
  · dsimp only [t'] at hlt_cp
    rw [hy_copy.1] at hlt_cp
    exact lt_irrefl true hlt_cp
  · dsimp only [t', k] at hval_lt
    have hy_nonneg : 0 ≤ y.1.val := hy_copy.2
    omega

/-- There exists a nonempty, countable, linearly ordered `SuccOrder` `T` with `NoMaxOrder T` (and
`¬ IsSuccArchimedean T`) together with a nonempty, prefix-closed context `Ω : Set (Unit × T → Bool)`
that admits an iterator while failing to be determinable. -/
theorem exists_countable_noMaxOrder_hasIterator_not_isDeterminable :
    ∃ (T : Type) (_ : LinearOrder T) (_ : SuccOrder T) (Ω : Set (Unit × T → Bool)),
      Nonempty T ∧ Countable T ∧ NoMaxOrder T ∧ ¬ IsSuccArchimedean T ∧
        Ω.Nonempty ∧ IsPrefixClosed Ω ∧ HasIterator Ω ∧ ¬ IsDeterminable Ω :=
  ⟨TwoCopyInt, inferInstance, inferInstance, twoCopyIntConstContext, inferInstance, inferInstance,
    inferInstance, not_isSuccArchimedean_twoCopyInt, twoCopyIntConstContext_nonempty,
    twoCopyIntConstContext_isPrefixClosed, twoCopyIntConstContext_hasIterator,
    twoCopyIntConstContext_not_isDeterminable⟩

end TwoCopyIntCounterexample

/-! ### Sharpness counterexamples for repaired iterator-to-determinability converse -/

section SharpnessWitnesses

/-- Without prefix-limit closure `IsPrefixClosed`, an infinite context over `ℕ` (with nontrivial
entity type `Fin 2`) can admit an iterator while failing to be determinable. -/
theorem not_isDeterminable_prefixUnclosedWitness :
    ∃ Ω : Set (Fin 2 × ℕ → Bool), Ω.Nonempty ∧ HasIterator Ω ∧ ¬ IsDeterminable Ω := by
  let Ω : Set (Fin 2 × ℕ → Bool) :=
    {ω | ω (0, 0) = false ∨ ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ω (0, t) = false}
  have hne : Ω.Nonempty := ⟨fun _ ↦ false, Or.inl rfl⟩
  have hit : HasIterator Ω := by
    rw [hasIterator_iff_exists_total]
    refine ⟨fun _ ↦ Set.univ, fun ω hω t ↦ ?_⟩
    ext b
    simp only [mem_consistencyNextStates, Set.mem_univ, iff_true]
    let ω' : Fin 2 × ℕ → Bool := fun p ↦
      if p.2 ≤ t then ω p else if p.2 = t + 1 then b p.1 else false
    refine ⟨ω', mem_consistencyContext.mpr ⟨?_, fun e s hs ↦ by simp [ω', hs]⟩, ?_⟩
    · rcases hω with h0 | hN
      · left; simp [ω', h0]
      · right; refine ⟨t + 2, fun u hu ↦ ?_⟩
        simp [ω', show ¬ u ≤ t by omega, show u ≠ t + 1 by omega]
    · funext e; rw [timeCurry_apply, Order.succ_eq_add_one]; simp [ω']
  have hndet : ¬ IsDeterminable Ω := by
    intro hdet
    let ω₁ : Fin 2 × ℕ → Bool := fun p ↦ if p.2 = 0 then false else true
    let ω₂ : Fin 2 × ℕ → Bool := fun p ↦ if p.2 = 0 then true else false
    have hω₁ : ω₁ ∈ Ω := Or.inl rfl
    have hω₂ : ω₂ ∈ Ω := Or.inr ⟨1, fun t ht ↦ by simp [ω₂, show t ≠ 0 by omega]⟩
    have heq : timeCurry ω₁ 1 = timeCurry ω₂ 0 := by funext e; simp [ω₁, ω₂]
    obtain ⟨e, hfut⟩ := isDeterminable_iff_exists_orderIso.mp hdet ω₁ hω₁ ω₂ hω₂ 1 0 heq
    have hmem : futureRestrict 1 ω₁ ∈ futureSet Ω ω₁ 1 := futureRestrict_mem_futureSet hω₁ 1
    rw [hfut] at hmem
    obtain ⟨g, ⟨ω', hω', rfl⟩, hcomp⟩ := hmem
    have hω'_zero : ω' (0, 0) = true := (mem_consistencyContext.mp hω').2 0 0 le_rfl
    have hω'_ev : ∃ N : ℕ, ∀ t : ℕ, N ≤ t → ω' (0, t) = false := by
      rcases consistencyContext_subset Ω ω₂ 0 hω' with h0 | hN
      · exact absurd (h0.symm.trans hω'_zero) (by decide)
      · exact hN
    obtain ⟨N, hN⟩ := hω'_ev
    let x : Set.Ici (1 : ℕ) := ⟨N + 1, by simp⟩
    have hy_ge : N ≤ (e x).1 := by
      have hN1 : (⟨Order.succ^[N] (1 : ℕ), Order.le_succ_iterate N 1⟩ : Set.Ici (1 : ℕ)) ≤ x := by
        change Order.succ^[N] (1 : ℕ) ≤ N + 1
        rw [Nat.succ_eq_succ, Nat.succ_iterate]
        omega
      have he_mono := e.monotone hN1
      rw [orderIso_Ici_apply_succ_iterate e N] at he_mono
      have hval_le : Order.succ^[N] (0 : ℕ) ≤ (e x).1 := he_mono
      rw [Nat.succ_eq_succ, Nat.succ_iterate, Nat.zero_add] at hval_le
      exact hval_le
    have hval := congrFun (congrFun hcomp x) 0
    simp only [Function.comp_apply, futureRestrict_apply, timeCurry_apply] at hval
    rw [hN (e x).1 hy_ge] at hval
    simp [ω₁, x] at hval
  exact ⟨Ω, hne, hit, hndet⟩

/-- Without `NoMaxOrder T`, a closed context over a finite linear order (`Fin 2`, with nontrivial
entity type `Fin 2`) can admit an iterator while failing to be determinable. -/
theorem not_isDeterminable_fin2Witness :
    ∃ Ω : Set (Fin 2 × Fin 2 → Fin 2),
      Ω.Nonempty ∧ IsPrefixClosed Ω ∧ HasIterator Ω ∧ ¬ IsDeterminable Ω := by
  let ω₁ : Fin 2 × Fin 2 → Fin 2 := fun _ ↦ 0
  let ω₂ : Fin 2 × Fin 2 → Fin 2 := fun p ↦ if p.2 = 0 then 1 else 0
  let Ω : Set (Fin 2 × Fin 2 → Fin 2) := {ω₁, ω₂}
  have hne : Ω.Nonempty := ⟨ω₁, Set.mem_insert _ _⟩
  have hclosed : IsPrefixClosed Ω := by
    rw [isPrefixClosed_iff]
    intro ω hprefix
    obtain ⟨ω', hω', heq⟩ := hprefix 1
    have hfull : ω' = ω := funext fun ⟨e, s⟩ ↦ heq e s (Fin.le_last s)
    rwa [← hfull]
  have hit : HasIterator Ω := by
    rw [hasIterator_iff_exists_total]
    refine ⟨fun _ ↦ {fun _ ↦ 0}, fun ω hω t ↦ ?_⟩
    ext b
    simp only [mem_consistencyNextStates, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ω', hω', rfl⟩
      funext e
      have hsucc1 : Order.succ t = 1 := by fin_cases t <;> decide
      rw [timeCurry_apply, hsucc1]
      rcases consistencyContext_subset Ω ω t hω' with rfl | rfl <;> rfl
    · rintro rfl
      refine ⟨ω, mem_consistencyContext_self hω t, ?_⟩
      funext e
      have hsucc1 : Order.succ t = 1 := by fin_cases t <;> decide
      rw [timeCurry_apply, hsucc1]
      rcases hω with rfl | rfl <;> rfl
  have hndet : ¬ IsDeterminable Ω := by
    intro hdet
    have heq : timeCurry ω₁ 0 = timeCurry ω₂ 1 := by funext e; simp [ω₁, ω₂]
    obtain ⟨e, -⟩ := isDeterminable_iff_exists_orderIso.mp hdet ω₁
      (Set.mem_insert _ _) ω₂ (Set.mem_insert_of_mem _ (Set.mem_singleton _)) 0 1 heq
    let z₀ : Set.Ici (0 : Fin 2) := ⟨0, by decide⟩
    let z₁ : Set.Ici (0 : Fin 2) := ⟨1, by decide⟩
    have h01 : z₀ ≠ z₁ := by decide
    have himg : e z₀ = e z₁ := by
      have h0 := (e z₀).2
      have h1 := (e z₁).2
      change (1 : Fin 2) ≤ (e z₀).1 at h0
      change (1 : Fin 2) ≤ (e z₁).1 at h1
      exact Subtype.ext (Fin.ext (by omega))
    exact h01 (e.injective himg)
  exact ⟨Ω, hne, hclosed, hit, hndet⟩

end SharpnessWitnesses

end Papers.arxiv_2509_25880
