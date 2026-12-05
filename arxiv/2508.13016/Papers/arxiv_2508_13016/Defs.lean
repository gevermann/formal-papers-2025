module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jacek Marchwicki, Błażej Żmija, "Bounded
   ranges of cardinal functions", arXiv:2508.13016, https://arxiv.org/abs/2508.13016. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Instances.CantorSet

import PaperLib.Topology.Instances.BrouwerCantor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.MetricSpace.Perfect
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# Core Definitions for Achievement Sets and Cardinal Functions

This module defines the fundamental objects of Jacek Marchwicki and Błażej Żmija's
*Bounded ranges of cardinal functions* (`arXiv:2508.13016`), inside
`namespace Papers.arxiv_2508_13016`:

1. **Achievement sets and cardinal functions**: `subsum`, `achievementSet`, `cardinalFun`, and
   `cardinalRange`, with compactness, symmetry, scaling, rearrangement invariance, and the
   dichotomy showing `cardinalFun x t ∈ ℕ₊ ∪ {ℵ₀, 𝔠}` on `achievementSet x`.
2. **Sequence operations**: prepending `consSeq`, finite-prefix prepending `prependFin`, finite
   sequence extension `extendFin`, tail sequences `tailSeq`, and tail sums `tailSum`.
3. **Dyadic sets, cardinality invariant sets, multiplication, and primality**: `isDyadicReal`,
   `dyadicUnit`, `cis`, `mulSet`, `mulFamily`, and `IsPrimeSet`.
4. **Topological achievement classes and range families**: `IsCantorSet`, `IsSingleInterval`,
   `IsFiniteUnionIntervals`, `IsMultiUnionIntervals`, `IsCantorval`, together with `FClass`,
   `CClass`, `IClass`, `I1Class`, `IGt1Class`, `CvClass`, and `RClass`.

## Main declarations

- `Papers.arxiv_2508_13016.subsum`
- `Papers.arxiv_2508_13016.achievementSet`
- `Papers.arxiv_2508_13016.cardinalFun`
- `Papers.arxiv_2508_13016.cardinalRange`
- `Papers.arxiv_2508_13016.consSeq`
- `Papers.arxiv_2508_13016.tailSeq`
- `Papers.arxiv_2508_13016.tailSum`
- `Papers.arxiv_2508_13016.extendFin`
- `Papers.arxiv_2508_13016.prependFin`
- `Papers.arxiv_2508_13016.isDyadicReal`
- `Papers.arxiv_2508_13016.dyadicUnit`
- `Papers.arxiv_2508_13016.cis`
- `Papers.arxiv_2508_13016.mulSet`
- `Papers.arxiv_2508_13016.mulFamily`
- `Papers.arxiv_2508_13016.IsPrimeSet`
- `Papers.arxiv_2508_13016.FClass`
- `Papers.arxiv_2508_13016.IClass`
- `Papers.arxiv_2508_13016.I1Class`
- `Papers.arxiv_2508_13016.IGt1Class`
- `Papers.arxiv_2508_13016.CClass`
- `Papers.arxiv_2508_13016.CvClass`
- `Papers.arxiv_2508_13016.RClass`

## Source correspondence

- `arXiv:2508.13016`, Section 1 (definitions of achievement set, cardinal function, classes
  $\mathcal{I}$, $\mathcal{I}_1$, $\Cv$, $\mathcal{C}$, $\mathcal{F}$, $\mathcal{R}$),
  Section 2 (multiplication of sets and families), Section 3 (`tailSum`), Section 4 (`dyadicUnit`),
  Section 5 (`consSeq`, `cis`), Section 6 (`IsPrimeSet`, `IGt1Class`).

## Formalization Notes

None.
-/

public section

open Filter Set Topology
open scoped Cardinal

namespace Papers.arxiv_2508_13016

/-! ### Subsums, achievement sets, and cardinal functions -/

/-- The subsum associated to a `{0, 1}`-choice function `ε` on the nonzero terms of `x`. -/
noncomputable def subsum (x : ℕ → ℝ) (ε : {n : ℕ // x n ≠ 0} → Bool) : ℝ :=
  ∑' i : {n : ℕ // x n ≠ 0}, if ε i then x i.1 else 0

/-- Definitional unfolding of `subsum`. -/
theorem subsum_def (x : ℕ → ℝ) (ε : {n : ℕ // x n ≠ 0} → Bool) :
    subsum x ε = ∑' i : {n : ℕ // x n ≠ 0}, if ε i then x i.1 else 0 := by
  rfl

/-- Every term family `(if ε i then x i.1 else 0)` is summable when `x` is summable. -/
theorem summable_subsum_terms {x : ℕ → ℝ} (hx_sum : Summable x)
    (ε : {n : ℕ // x n ≠ 0} → Bool) :
    Summable (fun i : {n : ℕ // x n ≠ 0} ↦ if ε i then x i.1 else 0) := by
  have hx_sub : Summable (fun i : {n : ℕ // x n ≠ 0} ↦ |x i.1|) :=
    hx_sum.abs.comp_injective Subtype.val_injective
  refine Summable.of_norm_bounded hx_sub fun i ↦ ?_
  cases ε i <;> simp

/-- Every subsum of a nonnegative summable sequence is nonnegative. -/
theorem subsum_nonneg {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (ε : {n : ℕ // x n ≠ 0} → Bool) : 0 ≤ subsum x ε := by
  rw [subsum_def]
  refine tsum_nonneg fun i ↦ ?_
  cases ε i <;> simp [hx_nonneg]

/-- Every subsum of a nonnegative summable sequence is bounded above by `∑' n, x n`. -/
theorem subsum_le_tsum {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n) (hx_sum : Summable x)
    (ε : {n : ℕ // x n ≠ 0} → Bool) : subsum x ε ≤ ∑' n, x n := by
  rw [subsum_def]
  have h1 : (∑' i : {n : ℕ // x n ≠ 0}, if ε i then x i.1 else 0) ≤
      ∑' i : {n : ℕ // x n ≠ 0}, x i.1 := by
    refine (summable_subsum_terms hx_sum ε).tsum_le_tsum (fun i ↦ ?_)
      (hx_sum.comp_injective Subtype.val_injective)
    cases ε i <;> simp [hx_nonneg]
  have h2 : (∑' i : {n : ℕ // x n ≠ 0}, x i.1) = ∑' n, x n :=
    tsum_subtype_eq_of_support_subset (s := {n : ℕ | x n ≠ 0})
      (Function.support_subset_iff.mpr fun _ hn ↦ hn)
  exact h1.trans_eq h2

@[simp]
theorem subsum_const_false (x : ℕ → ℝ) :
    subsum x (fun _ ↦ false) = 0 := by
  simp [subsum_def]

@[simp]
theorem subsum_const_true {x : ℕ → ℝ} :
    subsum x (fun _ ↦ true) = ∑' n, x n := by
  rw [subsum_def]
  simp only [↓reduceIte]
  exact tsum_subtype_eq_of_support_subset (s := {n : ℕ | x n ≠ 0})
    (Function.support_subset_iff.mpr fun _ hn ↦ hn)

/-- Replacing a selector `ε` by its pointwise complement subtracts `subsum x ε` from `∑' n, x n`. -/
theorem subsum_neg_complement {x : ℕ → ℝ} (hx_sum : Summable x)
    (ε : {n : ℕ // x n ≠ 0} → Bool) :
    subsum x (fun i ↦ !(ε i)) = (∑' n, x n) - subsum x ε := by
  have hsum1 := summable_subsum_terms hx_sum ε
  have hsum2 := summable_subsum_terms hx_sum (fun i ↦ !(ε i))
  have hadd : subsum x ε + subsum x (fun i ↦ !(ε i)) = ∑' n, x n := by
    rw [subsum_def, subsum_def, ← hsum1.tsum_add hsum2]
    have hfun : (fun i : {n : ℕ // x n ≠ 0} ↦
        (if ε i then x i.1 else 0) + (if !(ε i) then x i.1 else 0)) =
        fun i : {n : ℕ // x n ≠ 0} ↦ x i.1 := by
      ext i
      cases ε i <;> simp
    rw [hfun]
    exact tsum_subtype_eq_of_support_subset (s := {n : ℕ | x n ≠ 0})
      (Function.support_subset_iff.mpr fun _ hn ↦ hn)
  linarith

/-- Continuity of `subsum x` on the Cantor-cube space `{n : ℕ // x n ≠ 0} → Bool`. -/
theorem continuous_subsum {x : ℕ → ℝ} (hx_sum : Summable x) :
    Continuous (subsum x) := by
  rw [show subsum x = fun ε ↦ ∑' i : {n : ℕ // x n ≠ 0}, if ε i then x i.1 else 0 by
    ext ε; exact subsum_def x ε]
  refine continuous_tsum (f := fun i (ε : {n : ℕ // x n ≠ 0} → Bool) ↦ if ε i then x i.1 else 0)
    (fun i ↦ ?_) (hx_sum.abs.comp_injective Subtype.val_injective) (fun i ε ↦ ?_)
  · exact (continuous_of_discreteTopology (f := fun b : Bool ↦ if b then x i.1 else 0)).comp
      (continuous_apply i)
  · cases ε i <;> simp

/-- The achievement set `A(x)` of all subsums of `x`. -/
noncomputable def achievementSet (x : ℕ → ℝ) : Set ℝ :=
  Set.range (subsum x)

/-- Definitional unfolding of `achievementSet`. -/
theorem achievementSet_def (x : ℕ → ℝ) :
    achievementSet x = Set.range (subsum x) := by
  rfl

@[simp]
theorem mem_achievementSet_iff {x : ℕ → ℝ} {t : ℝ} :
    t ∈ achievementSet x ↔ ∃ ε : {n : ℕ // x n ≠ 0} → Bool, subsum x ε = t :=
  Iff.rfl

theorem zero_mem_achievementSet (x : ℕ → ℝ) : 0 ∈ achievementSet x :=
  ⟨fun _ ↦ false, subsum_const_false x⟩

theorem tsum_mem_achievementSet (x : ℕ → ℝ) :
    (∑' n, x n) ∈ achievementSet x :=
  ⟨fun _ ↦ true, subsum_const_true⟩

theorem achievementSet_subset_Icc {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n) (hx_sum : Summable x) :
    achievementSet x ⊆ Set.Icc 0 (∑' n, x n) := by
  rintro t ⟨ε, rfl⟩
  exact ⟨subsum_nonneg hx_nonneg ε, subsum_le_tsum hx_nonneg hx_sum ε⟩

theorem isCompact_achievementSet {x : ℕ → ℝ} (hx_sum : Summable x) :
    IsCompact (achievementSet x) :=
  isCompact_range (continuous_subsum hx_sum)

theorem isClosed_achievementSet {x : ℕ → ℝ} (hx_sum : Summable x) :
    IsClosed (achievementSet x) :=
  (isCompact_achievementSet hx_sum).isClosed

/-- The cardinal function `f_x(t)` counting the representations of `t` as a subsum of `x`
(equal to `0` outside `achievementSet x`). -/
noncomputable def cardinalFun (x : ℕ → ℝ) (t : ℝ) : Cardinal :=
  Cardinal.mk {ε : {n : ℕ // x n ≠ 0} → Bool // subsum x ε = t}

/-- Definitional unfolding of `cardinalFun`. -/
theorem cardinalFun_def (x : ℕ → ℝ) (t : ℝ) :
    cardinalFun x t = Cardinal.mk {ε : {n : ℕ // x n ≠ 0} → Bool // subsum x ε = t} := by
  rfl

@[simp]
theorem cardinalFun_eq_zero_of_notMem {x : ℕ → ℝ} {t : ℝ} (ht : t ∉ achievementSet x) :
    cardinalFun x t = 0 := by
  rw [cardinalFun_def, Cardinal.mk_eq_zero_iff]
  refine ⟨fun ⟨ε, hε⟩ ↦ ht ⟨ε, hε⟩⟩

theorem cardinalFun_pos_of_mem {x : ℕ → ℝ} {t : ℝ} (ht : t ∈ achievementSet x) :
    0 < cardinalFun x t := by
  obtain ⟨ε, hε⟩ := ht
  rw [cardinalFun_def, pos_iff_ne_zero, Cardinal.mk_ne_zero_iff]
  exact ⟨⟨ε, hε⟩⟩

theorem one_le_cardinalFun_of_mem {x : ℕ → ℝ} {t : ℝ} (ht : t ∈ achievementSet x) :
    1 ≤ cardinalFun x t := by
  rw [Cardinal.one_le_iff_pos]
  exact cardinalFun_pos_of_mem ht

theorem cardinalFun_ne_zero_iff {x : ℕ → ℝ} {t : ℝ} :
    cardinalFun x t ≠ 0 ↔ t ∈ achievementSet x :=
  ⟨fun h ↦ by_contra fun ht ↦ h (cardinalFun_eq_zero_of_notMem ht),
   fun ht ↦ (cardinalFun_pos_of_mem ht).ne'⟩

theorem cardinalFun_zero_eq_one {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n) (hx_sum : Summable x) :
    cardinalFun x 0 = 1 := by
  rw [cardinalFun_def, Cardinal.eq_one_iff_unique]
  refine ⟨⟨?_⟩, ⟨⟨fun _ ↦ false, subsum_const_false x⟩⟩⟩
  rintro ⟨ε₁, hε₁⟩ ⟨ε₂, hε₂⟩
  have hfalse : ∀ ε : {n : ℕ // x n ≠ 0} → Bool, subsum x ε = 0 → ∀ i, ε i = false := by
    intro ε hε j
    by_contra hj
    have hbj : ε j = true := by cases h : ε j <;> simp_all
    have hpos : 0 < x j.1 := lt_of_le_of_ne (hx_nonneg j.1) j.2.symm
    have hle : x j.1 ≤ subsum x ε := by
      rw [subsum_def]
      have hsum := summable_subsum_terms hx_sum ε
      have hle' := hsum.le_tsum j (fun k _ ↦ by cases ε k <;> simp [hx_nonneg])
      simpa [hbj] using hle'
    linarith
  ext1; ext k
  change ε₁ k = ε₂ k
  rw [hfalse ε₁ hε₁ k, hfalse ε₂ hε₂ k]

theorem cardinalFun_symm {x : ℕ → ℝ} (hx_sum : Summable x) (t : ℝ) :
    cardinalFun x ((∑' n, x n) - t) = cardinalFun x t := by
  rw [cardinalFun_def, cardinalFun_def]
  refine Cardinal.mk_congr
    { toFun := fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ !(ε i), by
        rw [subsum_neg_complement hx_sum, hε]
        ring⟩
      invFun := fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ !(ε i), by
        rw [subsum_neg_complement hx_sum, hε]⟩
      left_inv := fun ⟨ε, _⟩ ↦ by ext1; ext i; simp
      right_inv := fun ⟨ε, _⟩ ↦ by ext1; ext i; simp }

theorem cardinalFun_tsum_eq_one {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n) (hx_sum : Summable x) :
    cardinalFun x (∑' n, x n) = 1 := by
  have h := cardinalFun_symm hx_sum 0
  rw [sub_zero] at h
  rw [h, cardinalFun_zero_eq_one hx_nonneg hx_sum]

/-- The range of the cardinal function of `x`, i.e., `f_x '' A(x)`. -/
noncomputable def cardinalRange (x : ℕ → ℝ) : Set Cardinal :=
  cardinalFun x '' achievementSet x

/-- Definitional unfolding of `cardinalRange`. -/
theorem cardinalRange_def (x : ℕ → ℝ) :
    cardinalRange x = cardinalFun x '' achievementSet x := by
  rfl

@[simp]
theorem mem_cardinalRange_iff {x : ℕ → ℝ} {c : Cardinal} :
    c ∈ cardinalRange x ↔ ∃ t ∈ achievementSet x, cardinalFun x t = c :=
  Iff.rfl

theorem one_mem_cardinalRange {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n) (hx_sum : Summable x) :
    (1 : Cardinal) ∈ cardinalRange x :=
  ⟨0, zero_mem_achievementSet x, cardinalFun_zero_eq_one hx_nonneg hx_sum⟩

/-- Every value of `cardinalFun x t` on `achievementSet x` lies in `ℕ₊ ∪ {ℵ₀, 𝔠}`. -/
theorem cardinalFun_mem_range_values {x : ℕ → ℝ} (hx_sum : Summable x)
    {t : ℝ} (ht : t ∈ achievementSet x) :
    (∃ n : ℕ, 1 ≤ n ∧ cardinalFun x t = n) ∨
      cardinalFun x t = ℵ₀ ∨ cardinalFun x t = 𝔠 := by
  let S : Set ({n : ℕ // x n ≠ 0} → Bool) := {ε | subsum x ε = t}
  have hmk : cardinalFun x t = #S := rfl
  by_cases hfin : S.Finite
  · have : Fintype S := hfin.fintype
    left
    refine ⟨Fintype.card S, ?_, ?_⟩
    · have hne : Nonempty S := by
        obtain ⟨ε, hε⟩ := ht
        exact ⟨⟨ε, hε⟩⟩
      exact Fintype.card_pos
    · exact hmk.trans (Cardinal.mk_fintype S)
  · by_cases hcnt : S.Countable
    · right; left
      rw [hmk]
      exact le_antisymm (Cardinal.mk_le_aleph0_iff.mpr hcnt)
        (Cardinal.infinite_iff.mp (Set.infinite_coe_iff.mpr hfin))
    · right; right
      have hclosed : IsClosed S :=
        isClosed_singleton.preimage (continuous_subsum hx_sum)
      obtain ⟨f, hfS, -, hfinj⟩ := hclosed.exists_nat_bool_injection_of_not_countable hcnt
      have hle1 : 𝔠 ≤ #S := by
        have h1 : #(ℕ → Bool) ≤ #S :=
          Cardinal.mk_le_of_injective (f := fun s ↦ (⟨f s, hfS ⟨s, rfl⟩⟩ : S))
            fun a b hab ↦ hfinj (congrArg Subtype.val hab)
        have hmk2 : #(ℕ → Bool) = 𝔠 := by simp
        rwa [← hmk2]
      have hle2 : #S ≤ 𝔠 := by
        have h1 : #S ≤ #({n : ℕ // x n ≠ 0} → Bool) := by
          exact Cardinal.mk_subtype_le fun ε ↦ subsum x ε = t
        have h2 : #({n : ℕ // x n ≠ 0} → Bool) ≤ #(ℕ → Bool) := by
          refine Cardinal.mk_le_of_injective
            (f := fun ε (n : ℕ) ↦ if h : x n ≠ 0 then ε ⟨n, h⟩ else false) fun ε₁ ε₂ heq ↦ ?_
          ext ⟨n, hn⟩
          have h := congrFun heq n
          dsimp only at h
          split_ifs at h
          exact h
        have hmk2 : #(ℕ → Bool) = 𝔠 := by simp
        exact h1.trans (h2.trans_eq hmk2)
      exact hmk.trans (le_antisymm hle2 hle1)

/-! ### Scaling and rearrangement invariance -/

theorem cardinalFun_smul {x : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) (t : ℝ) :
    cardinalFun (fun n ↦ c * x n) (c * t) = cardinalFun x t := by
  let eIdx : {n : ℕ // c * x n ≠ 0} ≃ {n : ℕ // x n ≠ 0} :=
    Equiv.subtypeEquivRight fun n ↦ by simp [hc]
  rw [cardinalFun_def, cardinalFun_def]
  refine Cardinal.mk_congr
    { toFun := fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ ε (eIdx.symm i), by
        have hsum : subsum (fun n ↦ c * x n) ε =
            c * subsum x (fun i ↦ ε (eIdx.symm i)) := by
          rw [subsum_def, subsum_def, ← eIdx.symm.tsum_eq, ← tsum_mul_left]
          refine tsum_congr fun i ↦ ?_
          cases ε (eIdx.symm i) <;> simp [eIdx]
        rw [hsum] at hε
        exact mul_left_cancel₀ hc hε⟩
      invFun := fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ ε (eIdx i), by
        have hsum : subsum (fun n ↦ c * x n) (fun i ↦ ε (eIdx i)) =
            c * subsum x ε := by
          rw [subsum_def, subsum_def, ← eIdx.tsum_eq, ← tsum_mul_left]
          refine tsum_congr fun i ↦ ?_
          cases ε (eIdx i) <;> simp [eIdx]
        rw [hsum, hε]⟩
      left_inv := fun ⟨ε, _⟩ ↦ by ext1; ext i; simp
      right_inv := fun ⟨ε, _⟩ ↦ by ext1; ext i; simp }

theorem achievementSet_smul {x : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    achievementSet (fun n ↦ c * x n) = (c * ·) '' achievementSet x := by
  ext y
  constructor
  · intro hy
    refine ⟨y / c, ?_, by field_simp⟩
    rw [← cardinalFun_ne_zero_iff, ← cardinalFun_smul hc (y / c)]
    simpa [mul_div_cancel₀ _ hc, cardinalFun_ne_zero_iff] using hy
  · rintro ⟨t, ht, rfl⟩
    rw [← cardinalFun_ne_zero_iff, cardinalFun_smul hc t, cardinalFun_ne_zero_iff]
    exact ht

theorem cardinalRange_smul {x : ℕ → ℝ} {c : ℝ} (hc : c ≠ 0) :
    cardinalRange (fun n ↦ c * x n) = cardinalRange x := by
  ext m
  simp only [mem_cardinalRange_iff, achievementSet_smul hc]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    exact ⟨t, ht, (cardinalFun_smul hc t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨c * t, ⟨t, ht, rfl⟩, cardinalFun_smul hc t⟩

theorem cardinalFun_rearrange {x y : ℕ → ℝ}
    (e : {n : ℕ // y n ≠ 0} ≃ {n : ℕ // x n ≠ 0}) (he : ∀ i, y i.1 = x (e i).1) (t : ℝ) :
    cardinalFun y t = cardinalFun x t := by
  rw [cardinalFun_def, cardinalFun_def]
  refine Cardinal.mk_congr
    { toFun := fun ⟨ε, hε⟩ ↦ ⟨fun j ↦ ε (e.symm j), by
        rw [subsum_def, ← e.tsum_eq]
        convert hε using 1
        rw [subsum_def]
        refine tsum_congr fun i ↦ ?_
        simp [he i]⟩
      invFun := fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ ε (e i), by
        rw [subsum_def, ← e.symm.tsum_eq]
        convert hε using 1
        rw [subsum_def]
        refine tsum_congr fun j ↦ ?_
        have hj := he (e.symm j)
        simp only [Equiv.apply_symm_apply] at hj
        simp [hj]⟩
      left_inv := fun ⟨ε, _⟩ ↦ by ext1; ext i; simp
      right_inv := fun ⟨ε, _⟩ ↦ by ext1; ext j; simp }

theorem achievementSet_rearrange {x y : ℕ → ℝ}
    (e : {n : ℕ // y n ≠ 0} ≃ {n : ℕ // x n ≠ 0}) (he : ∀ i, y i.1 = x (e i).1) :
    achievementSet y = achievementSet x := by
  ext t
  rw [← cardinalFun_ne_zero_iff, ← cardinalFun_ne_zero_iff, cardinalFun_rearrange e he t]

theorem cardinalRange_rearrange {x y : ℕ → ℝ}
    (e : {n : ℕ // y n ≠ 0} ≃ {n : ℕ // x n ≠ 0}) (he : ∀ i, y i.1 = x (e i).1) :
    cardinalRange y = cardinalRange x := by
  ext c
  simp only [mem_cardinalRange_iff, achievementSet_rearrange e he, cardinalFun_rearrange e he]

private noncomputable def greedyMax {x : ℕ → ℝ} (hx_sum : Summable x)
    (s : Set ℕ) (hs_ne : s.Nonempty) (hs_sub : s ⊆ {n : ℕ | x n ≠ 0}) : ℕ := by
  classical
  let n₀ := hs_ne.some
  have hn₀ : n₀ ∈ s := hs_ne.some_mem
  have hn₀_nz : x n₀ ≠ 0 := hs_sub hn₀
  have hfin : (s ∩ {n : ℕ | |x n₀| ≤ |x n|}).Finite := by
    have ht : Tendsto x atTop (nhds 0) := hx_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht |x n₀| (abs_pos.mpr hn₀_nz)
    refine (Finset.range N).finite_toSet.subset fun m hm ↦ ?_
    by_contra hge
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hge
    have hlt := hN m hge
    rw [Real.dist_eq, sub_zero] at hlt
    exact not_le_of_gt hlt hm.2
  exact (Finset.exists_max_image hfin.toFinset (fun n ↦ |x n|)
    ⟨n₀, hfin.mem_toFinset.mpr ⟨hn₀, by simp⟩⟩).choose

private lemma greedyMax_mem {x : ℕ → ℝ} (hx_sum : Summable x)
    (s : Set ℕ) (hs_ne : s.Nonempty) (hs_sub : s ⊆ {n : ℕ | x n ≠ 0}) :
    greedyMax hx_sum s hs_ne hs_sub ∈ s := by
  classical
  let n₀ := hs_ne.some
  have hn₀ : n₀ ∈ s := hs_ne.some_mem
  have hn₀_nz : x n₀ ≠ 0 := hs_sub hn₀
  have hfin : (s ∩ {n : ℕ | |x n₀| ≤ |x n|}).Finite := by
    have ht : Tendsto x atTop (nhds 0) := hx_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht |x n₀| (abs_pos.mpr hn₀_nz)
    refine (Finset.range N).finite_toSet.subset fun m hm ↦ ?_
    by_contra hge
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hge
    have hlt := hN m hge
    rw [Real.dist_eq, sub_zero] at hlt
    exact not_le_of_gt hlt hm.2
  have hspec := (Finset.exists_max_image hfin.toFinset (fun n ↦ |x n|)
    ⟨n₀, hfin.mem_toFinset.mpr ⟨hn₀, by simp⟩⟩).choose_spec.1
  change (Finset.exists_max_image hfin.toFinset (fun n ↦ |x n|)
    ⟨n₀, hfin.mem_toFinset.mpr ⟨hn₀, by simp⟩⟩).choose ∈ s
  exact (hfin.mem_toFinset.mp hspec).1

private lemma greedyMax_max {x : ℕ → ℝ} (hx_sum : Summable x)
    (s : Set ℕ) (hs_ne : s.Nonempty) (hs_sub : s ⊆ {n : ℕ | x n ≠ 0})
    {m : ℕ} (hm : m ∈ s) :
    |x m| ≤ |x (greedyMax hx_sum s hs_ne hs_sub)| := by
  classical
  let n₀ := hs_ne.some
  have hn₀ : n₀ ∈ s := hs_ne.some_mem
  have hn₀_nz : x n₀ ≠ 0 := hs_sub hn₀
  have hfin : (s ∩ {n : ℕ | |x n₀| ≤ |x n|}).Finite := by
    have ht : Tendsto x atTop (nhds 0) := hx_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht |x n₀| (abs_pos.mpr hn₀_nz)
    refine (Finset.range N).finite_toSet.subset fun m hm ↦ ?_
    by_contra hge
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hge
    have hlt := hN m hge
    rw [Real.dist_eq, sub_zero] at hlt
    exact not_le_of_gt hlt hm.2
  have hspec := (Finset.exists_max_image hfin.toFinset (fun n ↦ |x n|)
    ⟨n₀, hfin.mem_toFinset.mpr ⟨hn₀, by simp⟩⟩).choose_spec
  change |x m| ≤ |x (Finset.exists_max_image hfin.toFinset (fun n ↦ |x n|)
    ⟨n₀, hfin.mem_toFinset.mpr ⟨hn₀, by simp⟩⟩).choose|
  by_cases hle : |x n₀| ≤ |x m|
  · exact hspec.2 m (hfin.mem_toFinset.mpr ⟨hm, hle⟩)
  · exact le_trans (le_of_not_ge hle) (hfin.mem_toFinset.mp hspec.1).2

private noncomputable def greedySelect (x : ℕ → ℝ) (hx_sum : Summable x)
    (hinf : {n : ℕ | x n ≠ 0}.Infinite) : ℕ → ℕ
  | 0 => greedyMax hx_sum {n : ℕ | x n ≠ 0} hinf.nonempty (Set.Subset.refl _)
  | k + 1 =>
    let prev : Finset ℕ := Finset.univ.image fun j : Fin (k + 1) ↦
      greedySelect x hx_sum hinf j.1
    greedyMax hx_sum ({n : ℕ | x n ≠ 0} \ (prev : Set ℕ))
      (hinf.sdiff prev.finite_toSet).nonempty Set.sdiff_subset
termination_by k => k
decreasing_by exact j.2

private lemma greedySelect_zero (x : ℕ → ℝ) (hx_sum : Summable x)
    (hinf : {n : ℕ | x n ≠ 0}.Infinite) :
    greedySelect x hx_sum hinf 0 =
      greedyMax hx_sum {n : ℕ | x n ≠ 0} hinf.nonempty (Set.Subset.refl _) := by
  simp [greedySelect]

private lemma greedySelect_succ (x : ℕ → ℝ) (hx_sum : Summable x)
    (hinf : {n : ℕ | x n ≠ 0}.Infinite) (k : ℕ) :
    greedySelect x hx_sum hinf (k + 1) =
      let prev : Finset ℕ := Finset.univ.image fun j : Fin (k + 1) ↦
        greedySelect x hx_sum hinf j.1
      greedyMax hx_sum ({n : ℕ | x n ≠ 0} \ (prev : Set ℕ))
        (hinf.sdiff prev.finite_toSet).nonempty Set.sdiff_subset := by
  conv_lhs => rw [greedySelect]

private lemma greedySelect_mem {x : ℕ → ℝ} (hx_sum : Summable x)
    (hinf : {n : ℕ | x n ≠ 0}.Infinite) (k : ℕ) :
    x (greedySelect x hx_sum hinf k) ≠ 0 := by
  cases k with
  | zero =>
    rw [greedySelect_zero]
    exact greedyMax_mem hx_sum {n : ℕ | x n ≠ 0} hinf.nonempty (Set.Subset.refl _)
  | succ k =>
    rw [greedySelect_succ]
    exact (greedyMax_mem hx_sum _ _ Set.sdiff_subset).1

private lemma greedySelect_notMem_prev {x : ℕ → ℝ} (hx_sum : Summable x)
    (hinf : {n : ℕ | x n ≠ 0}.Infinite) (k : ℕ) :
    ∀ j < k + 1, greedySelect x hx_sum hinf (k + 1) ≠ greedySelect x hx_sum hinf j := by
  intro j hj hEq
  have hmem : greedySelect x hx_sum hinf (k + 1) ∈
      ((Finset.univ.image fun i : Fin (k + 1) ↦ greedySelect x hx_sum hinf i.1) : Set ℕ) :=
    Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, hEq.symm⟩)
  rw [greedySelect_succ] at hmem
  exact (greedyMax_mem hx_sum _ _ Set.sdiff_subset).2 hmem

private lemma greedySelect_injective {x : ℕ → ℝ} (hx_sum : Summable x)
    (hinf : {n : ℕ | x n ≠ 0}.Infinite) :
    Function.Injective (greedySelect x hx_sum hinf) := by
  intro i j hij
  rcases lt_trichotomy i j with h | rfl | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    exact absurd hij.symm (greedySelect_notMem_prev hx_sum hinf k i h)
  · rfl
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    exact absurd hij (greedySelect_notMem_prev hx_sum hinf k j h)

private lemma greedySelect_max {x : ℕ → ℝ} (hx_sum : Summable x)
    (hinf : {n : ℕ | x n ≠ 0}.Infinite) (k : ℕ) :
    ∀ m, x m ≠ 0 → (∀ j < k, m ≠ greedySelect x hx_sum hinf j) →
      |x m| ≤ |x (greedySelect x hx_sum hinf k)| := by
  cases k with
  | zero =>
    intro m hm _
    rw [greedySelect_zero]
    exact greedyMax_max hx_sum {n : ℕ | x n ≠ 0} hinf.nonempty (Set.Subset.refl _) hm
  | succ k =>
    intro m hm hprev
    rw [greedySelect_succ]
    have hnot : m ∉
        ((Finset.univ.image fun i : Fin (k + 1) ↦ greedySelect x hx_sum hinf i.1) : Set ℕ) := by
      rw [Finset.mem_coe, Finset.mem_image]
      rintro ⟨j, -, rfl⟩
      exact hprev j.1 j.2 rfl
    exact greedyMax_max hx_sum _ _ Set.sdiff_subset ⟨hm, hnot⟩

private lemma greedySelect_surjective {x : ℕ → ℝ} (hx_sum : Summable x)
    (hinf : {n : ℕ | x n ≠ 0}.Infinite) :
    ∀ m, x m ≠ 0 → ∃ k, greedySelect x hx_sum hinf k = m := by
  intro m hm
  by_contra hno
  push Not at hno
  have hle : ∀ k, |x m| ≤ |x (greedySelect x hx_sum hinf k)| := fun k ↦
    greedySelect_max hx_sum hinf k m hm fun j _ hEq ↦ hno j hEq.symm
  have ht : Tendsto x atTop (nhds 0) := hx_sum.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at ht
  obtain ⟨N, hN⟩ := ht |x m| (abs_pos.mpr hm)
  have hlt_bound : Set.Infinite (Set.range (greedySelect x hx_sum hinf)) :=
    Set.infinite_range_of_injective (greedySelect_injective hx_sum hinf)
  have hdiff := hlt_bound.sdiff (Finset.range N).finite_toSet
  obtain ⟨n, ⟨k, rfl⟩, hn⟩ := hdiff.nonempty
  have hge : N ≤ greedySelect x hx_sum hinf k := by
    by_contra hlt
    exact hn (Finset.mem_coe.mpr (Finset.mem_range.mpr (lt_of_not_ge hlt)))
  have hdist := hN (greedySelect x hx_sum hinf k) hge
  rw [Real.dist_eq, sub_zero] at hdist
  exact not_le_of_gt hdist (hle k)

/-- Any nonnegative summable sequence with infinitely many nonzero terms can be rearranged into a
strictly positive, nonincreasing, summable sequence with identical achievement set and cardinal
range. -/
theorem exists_antitone_pos_rearrangement {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n)
    (hx_sum : Summable x) (hinf : {n : ℕ | x n ≠ 0}.Infinite) :
    ∃ y : ℕ → ℝ, (∀ n, 0 < y n) ∧ Antitone y ∧ Summable y ∧
      achievementSet y = achievementSet x ∧ cardinalRange y = cardinalRange x := by
  classical
  let g := greedySelect x hx_sum hinf
  let y : ℕ → ℝ := fun k ↦ x (g k)
  have hy_pos : ∀ k, 0 < y k := fun k ↦
    lt_of_le_of_ne (hx_nonneg (g k)) (greedySelect_mem hx_sum hinf k).symm
  have hy_anti : Antitone y := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hle := greedySelect_max hx_sum hinf k (g (k + 1)) (greedySelect_mem hx_sum hinf (k + 1))
      (fun j hj ↦ greedySelect_notMem_prev hx_sum hinf k j (Nat.lt_succ_of_lt hj))
    rwa [abs_of_nonneg (hx_nonneg _), abs_of_nonneg (hx_nonneg _)] at hle
  have hy_sum : Summable y := hx_sum.comp_injective (greedySelect_injective hx_sum hinf)
  have hsurj : ∀ m, x m ≠ 0 → ∃ k, g k = m := greedySelect_surjective hx_sum hinf
  let invF : {n : ℕ // x n ≠ 0} → {n : ℕ // y n ≠ 0} := fun ⟨m, hm⟩ ↦
    ⟨(hsurj m hm).choose, by
      have hk : g (hsurj m hm).choose = m := (hsurj m hm).choose_spec
      change x (g (hsurj m hm).choose) ≠ 0
      rw [hk]
      exact hm⟩
  let e : {n : ℕ // y n ≠ 0} ≃ {n : ℕ // x n ≠ 0} :=
    { toFun := fun ⟨k, _⟩ ↦ ⟨g k, greedySelect_mem hx_sum hinf k⟩
      invFun := invF
      left_inv := fun ⟨k, _⟩ ↦ by
        ext1
        exact greedySelect_injective hx_sum hinf
          (hsurj (g k) (greedySelect_mem hx_sum hinf k)).choose_spec
      right_inv := fun ⟨m, hm⟩ ↦ by
        ext1
        exact (hsurj m hm).choose_spec }
  refine ⟨y, hy_pos, hy_anti, hy_sum, achievementSet_rearrange e (fun _ ↦ rfl),
    cardinalRange_rearrange e (fun _ ↦ rfl)⟩

/-! ### Prepending, finite sequences, and tail sums -/

/-- Prepending a real number `y` to a sequence `x` (`y ⊎ x`). -/
def consSeq (y : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => y
  | n + 1 => x n

theorem consSeq_def (y : ℝ) (x : ℕ → ℝ) (n : ℕ) :
    consSeq y x n = match n with | 0 => y | k + 1 => x k := by
  cases n <;> rfl

@[simp]
theorem consSeq_zero (y : ℝ) (x : ℕ → ℝ) : consSeq y x 0 = y := by
  rfl

@[simp]
theorem consSeq_succ (y : ℝ) (x : ℕ → ℝ) (n : ℕ) : consSeq y x (n + 1) = x n := by
  rfl

@[simp]
theorem summable_consSeq_iff {y : ℝ} {x : ℕ → ℝ} :
    Summable (consSeq y x) ↔ Summable x := by
  exact (summable_nat_add_iff (f := consSeq y x) 1).symm

theorem tsum_consSeq {y : ℝ} {x : ℕ → ℝ} (hx : Summable x) :
    ∑' n, consSeq y x n = y + ∑' n, x n := by
  rw [(summable_consSeq_iff.mpr hx).tsum_eq_zero_add]
  simp

theorem cardinalFun_consSeq {y : ℝ} (hy : y ≠ 0) {x : ℕ → ℝ}
    (hx_sum : Summable x) (t : ℝ) :
    cardinalFun (consSeq y x) t = cardinalFun x t + cardinalFun x (t - y) := by
  let e : {n : ℕ // consSeq y x n ≠ 0} ≃ Unit ⊕ {n : ℕ // x n ≠ 0} :=
    { toFun := fun ⟨n, hn⟩ ↦ match n, hn with
        | 0, _ => Sum.inl ()
        | k + 1, hk => Sum.inr ⟨k, by simpa using hk⟩
      invFun := fun
        | Sum.inl () => ⟨0, by simpa using hy⟩
        | Sum.inr ⟨k, hk⟩ => ⟨k + 1, by simpa using hk⟩
      left_inv := fun ⟨n, hn⟩ ↦ by cases n <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨⟩ | ⟨k, hk⟩ <;> rfl }
  have hsum_split : ∀ ε : {n : ℕ // consSeq y x n ≠ 0} → Bool,
      subsum (consSeq y x) ε =
        (if ε ⟨0, by simpa using hy⟩ then y else 0) +
          subsum x (fun i ↦ ε ⟨i.1 + 1, by simpa using i.2⟩) := by
    intro ε
    have hL : Summable (fun u : Unit ↦
        if ε (e.symm (Sum.inl u)) then consSeq y x (e.symm (Sum.inl u)).1 else 0) :=
      Summable.of_finite
    have hR : Summable (fun i : {n : ℕ // x n ≠ 0} ↦
        if ε (e.symm (Sum.inr i)) then consSeq y x (e.symm (Sum.inr i)).1 else 0) := by
      refine Summable.of_norm_bounded (hx_sum.abs.comp_injective Subtype.val_injective) fun i ↦ ?_
      cases ε (e.symm (Sum.inr i)) <;> simp [e]
    rw [subsum_def, ← e.symm.tsum_eq, Summable.tsum_sum hL hR]
    simp [e, subsum_def]
  rw [cardinalFun_def, cardinalFun_def, cardinalFun_def]
  have he_iff : ∀ η : Bool × ({n : ℕ // x n ≠ 0} → Bool),
      subsum (consSeq y x) (fun i ↦ match e i with
        | Sum.inl () => η.1
        | Sum.inr j => η.2 j) = (if η.1 then y else 0) + subsum x η.2 := by
    intro ⟨b, η⟩
    exact hsum_split (fun i ↦ match e i with | Sum.inl () => b | Sum.inr j => η j)
  let toProd : {ε : {n : ℕ // consSeq y x n ≠ 0} → Bool // subsum (consSeq y x) ε = t} →
      {p : Bool × ({n : ℕ // x n ≠ 0} → Bool) // (if p.1 then y else 0) + subsum x p.2 = t} :=
    fun ⟨ε, hε⟩ ↦ ⟨(ε ⟨0, by simpa using hy⟩, fun i ↦ ε ⟨i.1 + 1, by simpa using i.2⟩), by
      rw [← hsum_split ε, hε]⟩
  let fromProd :
      {p : Bool × ({n : ℕ // x n ≠ 0} → Bool) // (if p.1 then y else 0) + subsum x p.2 = t} →
      {ε : {n : ℕ // consSeq y x n ≠ 0} → Bool // subsum (consSeq y x) ε = t} :=
    fun ⟨⟨b, η⟩, hp⟩ ↦ ⟨fun i ↦ match e i with | Sum.inl () => b | Sum.inr j => η j, by
      rw [he_iff ⟨b, η⟩, hp]⟩
  have hmkProd :
      #{p : Bool × ({n : ℕ // x n ≠ 0} → Bool) // (if p.1 then y else 0) + subsum x p.2 = t} =
        #{ε : {n : ℕ // x n ≠ 0} → Bool // subsum x ε = t} +
          #{ε : {n : ℕ // x n ≠ 0} → Bool // subsum x ε = t - y} := by
    let eBool :
        {p : Bool × ({n : ℕ // x n ≠ 0} → Bool) // (if p.1 then y else 0) + subsum x p.2 = t} ≃
        {ε : {n : ℕ // x n ≠ 0} → Bool // subsum x ε = t} ⊕
          {ε : {n : ℕ // x n ≠ 0} → Bool // subsum x ε = t - y} :=
      { toFun := fun ⟨⟨b, η⟩, hp⟩ ↦ match b, hp with
          | false, h0 => Sum.inl ⟨η, by simpa using h0⟩
          | true, h1 => Sum.inr ⟨η, by
              have h1' : y + subsum x η = t := by simpa using h1
              linarith⟩
        invFun := fun
          | Sum.inl ⟨η, hη⟩ => ⟨(false, η), by simpa using hη⟩
          | Sum.inr ⟨η, hη⟩ => ⟨(true, η), by simp only [↓reduceIte]; linarith⟩
        left_inv := fun ⟨⟨b, η⟩, _⟩ ↦ by cases b <;> rfl
        right_inv := fun s ↦ by rcases s with ⟨η, _⟩ | ⟨η, _⟩ <;> rfl }
    rw [Cardinal.mk_congr eBool]
    simp
  rw [← hmkProd]
  refine Cardinal.mk_congr
    { toFun := toProd
      invFun := fromProd
      left_inv := fun ⟨ε, _⟩ ↦ by
        ext1; ext ⟨n, hn⟩
        cases n <;> rfl
      right_inv := fun ⟨⟨b, η⟩, _⟩ ↦ by
        ext1; rfl }

theorem achievementSet_consSeq {y : ℝ} (hy : y ≠ 0) {x : ℕ → ℝ} (hx_sum : Summable x) :
    achievementSet (consSeq y x) = achievementSet x ∪ (fun t ↦ y + t) '' achievementSet x := by
  ext t
  rw [← cardinalFun_ne_zero_iff, cardinalFun_consSeq hy hx_sum t]
  simp only [Set.mem_union, Set.mem_image, ← cardinalFun_ne_zero_iff]
  constructor
  · intro hne
    by_cases h1 : cardinalFun x t = 0
    · right
      refine ⟨t - y, ?_, by ring⟩
      intro h2
      exact hne (by simp [h1, h2])
    · left; exact h1
  · rintro (h1 | ⟨s, hs, rfl⟩)
    · exact fun h ↦ h1 (add_eq_zero.mp h).1
    · intro h
      have h2 := (add_eq_zero.mp h).2
      simp only [add_sub_cancel_left] at h2
      exact hs h2

/-- The `k`-th tail sequence `(x (n + k))_{n : ℕ}`. -/
def tailSeq (k : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ x (n + k)

@[simp]
theorem tailSeq_apply (k : ℕ) (x : ℕ → ℝ) (n : ℕ) : tailSeq k x n = x (n + k) := by
  rfl

@[simp]
theorem tailSeq_zero (x : ℕ → ℝ) : tailSeq 0 x = x := by
  ext n; simp

theorem tailSeq_succ (k : ℕ) (x : ℕ → ℝ) : tailSeq k x = consSeq (x k) (tailSeq (k + 1) x) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    simp only [tailSeq_apply, consSeq_succ]
    congr 1
    omega

theorem summable_tailSeq {k : ℕ} {x : ℕ → ℝ} (hx : Summable x) : Summable (tailSeq k x) :=
  (summable_nat_add_iff k).mpr hx

/-- The tail sum `r_n = ∑' k, x (n + k + 1)` (remainder strictly after index `n`). -/
noncomputable def tailSum (x : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑' k, x (n + k + 1)

theorem tailSum_def (x : ℕ → ℝ) (n : ℕ) : tailSum x n = ∑' k, x (n + k + 1) := by
  rfl

theorem tailSum_eq_tsum_tailSeq (x : ℕ → ℝ) (n : ℕ) :
    tailSum x n = ∑' k, tailSeq (n + 1) x k := by
  rw [tailSum_def]
  refine tsum_congr fun k ↦ ?_
  simp only [tailSeq_apply]
  congr 1
  omega

theorem tsum_eq_x_add_tailSum {x : ℕ → ℝ} (hx : Summable x) :
    ∑' n, x n = x 0 + tailSum x 0 := by
  rw [hx.tsum_eq_zero_add, tailSum_def]
  simp [add_comm]

theorem tailSum_eq_x_add_tailSum {x : ℕ → ℝ} (hx : Summable x) (n : ℕ) :
    tailSum x n = x (n + 1) + tailSum x (n + 1) := by
  rw [tailSum_eq_tsum_tailSeq, tailSum_eq_tsum_tailSeq]
  have hs := summable_tailSeq (k := n + 1) hx
  rw [hs.tsum_eq_zero_add]
  simp only [tailSeq_apply, zero_add]
  congr 1
  refine tsum_congr fun k ↦ ?_
  congr 1
  omega

theorem tailSum_nonneg {x : ℕ → ℝ} (hx_nonneg : ∀ n, 0 ≤ x n) (n : ℕ) :
    0 ≤ tailSum x n :=
  tsum_nonneg fun _ ↦ hx_nonneg _

theorem tailSum_pos_of_pos {x : ℕ → ℝ} (hx_pos : ∀ n, 0 < x n) (hx_sum : Summable x) (n : ℕ) :
    0 < tailSum x n := by
  rw [tailSum_eq_x_add_tailSum hx_sum]
  linarith [hx_pos (n + 1), tailSum_nonneg (fun k ↦ (hx_pos k).le) (n + 1)]

theorem tailSum_tendsto_zero {x : ℕ → ℝ} (hx_sum : Summable x) :
    Tendsto (tailSum x) atTop (nhds 0) := by
  have htsum : Tendsto (fun n ↦ ∑' k, x (k + n)) atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have ht := hx_sum.hasSum.tendsto_sum_nat
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have heq : ∑' k, x (k + n) = (∑' k, x k) - ∑ k ∈ Finset.range n, x k := by
      have := hx_sum.sum_add_tsum_nat_add n
      linarith
    rw [Real.dist_eq, sub_zero, heq, ← Real.dist_eq, dist_comm]
    exact hN n hn
  have h3 := htsum.comp (tendsto_add_atTop_nat 1)
  refine h3.congr fun n ↦ ?_
  simp only [Function.comp_apply, tailSum_def]
  exact tsum_congr fun k ↦ by ring_nf

/-- Extending a finite sequence `v : Fin k → ℝ` by zeros to `ℕ → ℝ`. -/
def extendFin {k : ℕ} (v : Fin k → ℝ) : ℕ → ℝ :=
  fun n ↦ if h : n < k then v ⟨n, h⟩ else 0

@[simp]
theorem extendFin_lt {k : ℕ} (v : Fin k → ℝ) {n : ℕ} (hn : n < k) :
    extendFin v n = v ⟨n, hn⟩ := by
  simp [extendFin, hn]

@[simp]
theorem extendFin_ge {k : ℕ} (v : Fin k → ℝ) {n : ℕ} (hn : k ≤ n) :
    extendFin v n = 0 := by
  simp [extendFin, not_lt_of_ge hn]

theorem summable_extendFin {k : ℕ} (v : Fin k → ℝ) : Summable (extendFin v) := by
  refine summable_of_ne_finset_zero (s := Finset.range k) fun n hn ↦ ?_
  rw [Finset.mem_range, not_lt] at hn
  exact extendFin_ge v hn

theorem tsum_extendFin {k : ℕ} (v : Fin k → ℝ) :
    ∑' n, extendFin v n = ∑ i : Fin k, v i := by
  rw [tsum_eq_sum (s := Finset.range k) fun n hn ↦ by
    rw [Finset.mem_range, not_lt] at hn; exact extendFin_ge v hn]
  rw [← Fin.sum_univ_eq_sum_range (fun n ↦ extendFin v n) k]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact extendFin_lt v i.2

theorem cardinalFun_extendFin {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i ≠ 0) (t : ℝ) :
    cardinalFun (extendFin v) t =
      Cardinal.mk {ε : Fin k → Bool // ∑ i : Fin k, (if ε i then v i else 0) = t} := by
  let e : {n : ℕ // extendFin v n ≠ 0} ≃ Fin k :=
    { toFun := fun ⟨n, hn⟩ ↦ ⟨n, by by_contra hge; exact hn (extendFin_ge v (not_lt.mp hge))⟩
      invFun := fun i ↦ ⟨i.1, by simp [hv i]⟩
      left_inv := fun ⟨n, _⟩ ↦ rfl
      right_inv := fun ⟨i, _⟩ ↦ rfl }
  rw [cardinalFun_def]
  refine Cardinal.mk_congr
    { toFun := fun ⟨ε, hε⟩ ↦ ⟨fun i ↦ ε (e.symm i), by
        rw [← hε, subsum_def]
        have heq : (∑' i : {n : ℕ // extendFin v n ≠ 0}, if ε i then extendFin v i.1 else 0) =
            ∑' i : Fin k, if ε (e.symm i) then v i else 0 := by
          rw [← e.symm.tsum_eq]
          refine tsum_congr fun i ↦ ?_
          cases ε (e.symm i) <;> simp [e]
        rw [heq, tsum_fintype]⟩
      invFun := fun ⟨ε, hε⟩ ↦ ⟨fun j ↦ ε (e j), by
        rw [subsum_def]
        have heq : (∑' j : {n : ℕ // extendFin v n ≠ 0}, if ε (e j) then extendFin v j.1 else 0) =
            ∑' i : Fin k, if ε i then v i else 0 := by
          rw [← e.symm.tsum_eq]
          refine tsum_congr fun i ↦ ?_
          simp only [Equiv.apply_symm_apply]
          cases ε i <;> simp [e]
        rw [heq, tsum_fintype, hε]⟩
      left_inv := fun ⟨ε, _⟩ ↦ by ext1; ext j; simp
      right_inv := fun ⟨ε, _⟩ ↦ by ext1; ext i; simp }

theorem achievementSet_extendFin {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i ≠ 0) :
    achievementSet (extendFin v) =
      Set.range (fun ε : Fin k → Bool ↦ ∑ i : Fin k, if ε i then v i else 0) := by
  ext t
  rw [← cardinalFun_ne_zero_iff, cardinalFun_extendFin hv t, Cardinal.mk_ne_zero_iff]
  exact ⟨fun ⟨ε, hε⟩ ↦ ⟨ε, hε⟩, fun ⟨ε, hε⟩ ↦ ⟨ε, hε⟩⟩

theorem finite_achievementSet_extendFin {k : ℕ} (v : Fin k → ℝ) :
    (achievementSet (extendFin v)).Finite := by
  let e : {n : ℕ // extendFin v n ≠ 0} → Fin k :=
    fun ⟨n, hn⟩ ↦ ⟨n, by by_contra hge; exact hn (extendFin_ge v (not_lt.mp hge))⟩
  have hinj : Function.Injective e := fun ⟨a, _⟩ ⟨b, _⟩ hab ↦ by
    ext1; exact congrArg Fin.val hab
  have _ : Finite {n : ℕ // extendFin v n ≠ 0} := Finite.of_injective e hinj
  exact Set.finite_range (subsum (extendFin v))

/-- Prepending a finite prefix `v : Fin k → ℝ` to an infinite sequence `x : ℕ → ℝ`. -/
def prependFin {k : ℕ} (v : Fin k → ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun n ↦ if h : n < k then v ⟨n, h⟩ else x (n - k)

@[simp]
theorem prependFin_lt {k : ℕ} (v : Fin k → ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : n < k) :
    prependFin v x n = v ⟨n, hn⟩ := by
  simp [prependFin, hn]

@[simp]
theorem prependFin_ge {k : ℕ} (v : Fin k → ℝ) (x : ℕ → ℝ) {n : ℕ} (hn : k ≤ n) :
    prependFin v x n = x (n - k) := by
  simp [prependFin, not_lt_of_ge hn]

theorem prependFin_zero (v : Fin 0 → ℝ) (x : ℕ → ℝ) : prependFin v x = x := by
  ext n; simp

theorem prependFin_succ {k : ℕ} (v : Fin (k + 1) → ℝ) (x : ℕ → ℝ) :
    prependFin v x = consSeq (v 0) (prependFin (Fin.tail v) x) := by
  ext n
  cases n with
  | zero => simp
  | succ m =>
    by_cases hm : m < k
    · have hm' : m + 1 < k + 1 := Nat.succ_lt_succ hm
      simp [hm, hm', Fin.tail]
    · have hm' : ¬ m + 1 < k + 1 := by omega
      rw [prependFin_ge v x (Nat.le_of_not_lt hm'), consSeq_succ,
        prependFin_ge (Fin.tail v) x (Nat.le_of_not_lt hm), Nat.succ_sub_succ]

theorem summable_prependFin {k : ℕ} (v : Fin k → ℝ) {x : ℕ → ℝ} (hx : Summable x) :
    Summable (prependFin v x) := by
  rw [← summable_nat_add_iff k]
  refine hx.congr fun n ↦ ?_
  simp

theorem tsum_prependFin {k : ℕ} (v : Fin k → ℝ) {x : ℕ → ℝ} (hx : Summable x) :
    ∑' n, prependFin v x n = (∑ i : Fin k, v i) + ∑' n, x n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prependFin_succ, tsum_consSeq (summable_prependFin (Fin.tail v) hx), ih,
      Fin.sum_univ_succ, add_assoc]
    rfl

theorem cardinalFun_prependFin {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i ≠ 0) {x : ℕ → ℝ}
    (hx_sum : Summable x) (t : ℝ) :
    cardinalFun (prependFin v x) t =
      ∑ ε : Fin k → Bool, cardinalFun x (t - ∑ i : Fin k, if ε i then v i else 0) := by
  induction k generalizing t with
  | zero =>
    rw [prependFin_zero]
    simp
  | succ k ih =>
    have hv_tail : ∀ i : Fin k, Fin.tail v i ≠ 0 := fun i ↦ hv i.succ
    rw [prependFin_succ, cardinalFun_consSeq (hv 0) (summable_prependFin (Fin.tail v) hx_sum) t,
      ih hv_tail t, ih hv_tail (t - v 0)]
    let eBool : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
      { toFun := fun ε ↦ (ε 0, fun i ↦ ε i.succ)
        invFun := fun ⟨b, η⟩ ↦ Fin.cons b η
        left_inv := fun ε ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    symm
    refine Fintype.sum_equiv eBool
      (fun ε ↦ cardinalFun x (t - ∑ i : Fin (k + 1), if ε i then v i else 0))
      (fun p : Bool × (Fin k → Bool) ↦
        cardinalFun x (t - ((if p.1 then v 0 else 0) +
          ∑ i : Fin k, if p.2 i then Fin.tail v i else 0))) ?_ |>.trans ?_
    · intro ε
      simp only [eBool, Equiv.coe_fn_mk]
      congr 2
      rw [Fin.sum_univ_succ]
      rfl
    · rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true, zero_add, sub_add_eq_sub_sub]
      rw [add_comm]

theorem achievementSet_prependFin {k : ℕ} {v : Fin k → ℝ} (hv : ∀ i, v i ≠ 0) {x : ℕ → ℝ}
    (hx_sum : Summable x) :
    achievementSet (prependFin v x) =
      ⋃ ε : Fin k → Bool, (fun t ↦ (∑ i : Fin k, if ε i then v i else 0) + t) ''
        achievementSet x := by
  ext t
  rw [← cardinalFun_ne_zero_iff, cardinalFun_prependFin hv hx_sum t]
  simp only [Set.mem_iUnion, Set.mem_image, ← cardinalFun_ne_zero_iff]
  constructor
  · intro hne
    by_contra hnone
    push Not at hnone
    apply hne
    refine Finset.sum_eq_zero fun ε _ ↦ ?_
    by_contra hε
    exact hnone ε (t - ∑ i : Fin k, if ε i then v i else 0) hε (by ring)
  · rintro ⟨ε, s, hs, rfl⟩ hsum
    have hzero := Finset.sum_eq_zero_iff.mp hsum ε (Finset.mem_univ ε)
    simp only [add_sub_cancel_left] at hzero
    exact hs hzero

/-! ### Dyadic numbers, cardinality invariant sets, multiplication, and prime sets -/

/-- A real number is dyadic if it is `m / 2 ^ k` for some `k : ℕ` and `m : ℤ`. -/
def isDyadicReal (t : ℝ) : Prop :=
  ∃ (k : ℕ) (m : ℤ), t = (m : ℝ) / (2 : ℝ) ^ k

/-- The set `𝒟` of dyadic rationals in `[0, 1]`. -/
def dyadicUnit : Set ℝ :=
  {t : ℝ | t ∈ Set.Icc 0 1 ∧ isDyadicReal t}

theorem isDyadicReal_def (t : ℝ) :
    isDyadicReal t ↔ ∃ (k : ℕ) (m : ℤ), t = (m : ℝ) / (2 : ℝ) ^ k :=
  Iff.rfl

theorem dyadicUnit_def (t : ℝ) :
    t ∈ dyadicUnit ↔ t ∈ Set.Icc 0 1 ∧ isDyadicReal t :=
  Iff.rfl

@[simp]
theorem mem_dyadicUnit_iff {t : ℝ} :
    t ∈ dyadicUnit ↔ t ∈ Set.Icc 0 1 ∧ isDyadicReal t :=
  Iff.rfl

theorem isDyadicReal_zero : isDyadicReal 0 := ⟨0, 0, by simp⟩
theorem isDyadicReal_one : isDyadicReal 1 := ⟨0, 1, by simp⟩

theorem isDyadicReal_inv_two_pow (k : ℕ) : isDyadicReal (1 / (2 : ℝ) ^ k) :=
  ⟨k, 1, by simp⟩

theorem isDyadicReal_add {a b : ℝ} (ha : isDyadicReal a) (hb : isDyadicReal b) :
    isDyadicReal (a + b) := by
  obtain ⟨ka, ma, rfl⟩ := ha
  obtain ⟨kb, mb, rfl⟩ := hb
  refine ⟨ka + kb, ma * 2 ^ kb + mb * 2 ^ ka, ?_⟩
  push_cast
  rw [pow_add]
  field_simp

theorem isDyadicReal_neg {a : ℝ} (ha : isDyadicReal a) : isDyadicReal (-a) := by
  obtain ⟨k, m, rfl⟩ := ha
  exact ⟨k, -m, by push_cast; ring⟩

theorem isDyadicReal_sub {a b : ℝ} (ha : isDyadicReal a) (hb : isDyadicReal b) :
    isDyadicReal (a - b) := by
  rw [sub_eq_add_neg]
  exact isDyadicReal_add ha (isDyadicReal_neg hb)

theorem isDyadicReal_add_iff_left {a b : ℝ} (ha : isDyadicReal a) :
    isDyadicReal (a + b) ↔ isDyadicReal b :=
  ⟨fun hab ↦ by simpa using isDyadicReal_sub hab ha, isDyadicReal_add ha⟩

theorem isDyadicReal_sub_iff_left {a b : ℝ} (hb : isDyadicReal b) :
    isDyadicReal (a - b) ↔ isDyadicReal a :=
  ⟨fun hab ↦ by simpa using isDyadicReal_add hab hb, fun ha ↦ isDyadicReal_sub ha hb⟩

theorem countable_isDyadicReal : {t : ℝ | isDyadicReal t}.Countable := by
  have hsub : {t : ℝ | isDyadicReal t} ⊆
      Set.range (fun p : ℕ × ℤ ↦ (p.2 : ℝ) / (2 : ℝ) ^ p.1) := by
    rintro t ⟨k, m, rfl⟩
    exact ⟨(k, m), rfl⟩
  exact (Set.countable_range _).mono hsub

theorem dense_isDyadicReal : Dense {t : ℝ | isDyadicReal t} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  rw [Metric.isOpen_iff] at hU
  obtain ⟨r, hr, hball⟩ := hU x hx
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hr zero_lt_two) (by norm_num : (1 / 2 : ℝ) < 1)
  let m : ℤ := Int.floor (x * (2 : ℝ) ^ k)
  let d : ℝ := (m : ℝ) / (2 : ℝ) ^ k
  have hd_mem : d ∈ {t : ℝ | isDyadicReal t} := ⟨k, m, rfl⟩
  have hk' : (1 : ℝ) / (2 : ℝ) ^ k < r / 2 := by simpa using hk
  have hdist : dist d x < r := by
    rw [Real.dist_eq, abs_sub_lt_iff]
    have hfl := Int.floor_le (x * (2 : ℝ) ^ k)
    have hlt := Int.lt_floor_add_one (x * (2 : ℝ) ^ k)
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
    have hd_le : d ≤ x := (div_le_iff₀ h2pos).mpr hfl
    have hx_lt : x < d + 1 / (2 : ℝ) ^ k := by
      rw [← mul_lt_mul_iff_right₀ h2pos]
      have heq : (d + 1 / (2 : ℝ) ^ k) * (2 : ℝ) ^ k = (m + 1 : ℝ) := by
        dsimp [d]; field_simp
      linarith [hlt]
    constructor <;> linarith
  exact ⟨d, hball hdist, hd_mem⟩

/-- The cardinality invariant set `Cis(x)` of positive `y` such that `y ⊎ x` has the same
cardinal range as `x`. -/
noncomputable def cis (x : ℕ → ℝ) : Set ℝ :=
  {y : ℝ | 0 < y ∧ cardinalRange (consSeq y x) = cardinalRange x}

theorem cis_def (x : ℕ → ℝ) (y : ℝ) :
    y ∈ cis x ↔ 0 < y ∧ cardinalRange (consSeq y x) = cardinalRange x :=
  Iff.rfl

@[simp]
theorem mem_cis_iff {x : ℕ → ℝ} {y : ℝ} :
    y ∈ cis x ↔ 0 < y ∧ cardinalRange (consSeq y x) = cardinalRange x :=
  Iff.rfl

/-- Elementwise product `X · Y` of two sets of cardinals. -/
def mulSet (X Y : Set Cardinal) : Set Cardinal :=
  {c | ∃ a ∈ X, ∃ b ∈ Y, c = a * b}

theorem mulSet_def (X Y : Set Cardinal) (c : Cardinal) :
    c ∈ mulSet X Y ↔ ∃ a ∈ X, ∃ b ∈ Y, c = a * b :=
  Iff.rfl

@[simp]
theorem mem_mulSet_iff {X Y : Set Cardinal} {c : Cardinal} :
    c ∈ mulSet X Y ↔ ∃ a ∈ X, ∃ b ∈ Y, c = a * b :=
  Iff.rfl

@[simp]
theorem mulSet_singleton_one (X : Set Cardinal) : mulSet X {1} = X := by
  ext c; simp

@[simp]
theorem singleton_one_mulSet (X : Set Cardinal) : mulSet {1} X = X := by
  ext c; simp

/-- Pairwise product `ℱ₁ · ℱ₂` of two families of sets of cardinals. -/
def mulFamily (F₁ F₂ : Set (Set Cardinal)) : Set (Set Cardinal) :=
  {M | ∃ X ∈ F₁, ∃ Y ∈ F₂, M = mulSet X Y}

theorem mulFamily_def (F₁ F₂ : Set (Set Cardinal)) (M : Set Cardinal) :
    M ∈ mulFamily F₁ F₂ ↔ ∃ X ∈ F₁, ∃ Y ∈ F₂, M = mulSet X Y :=
  Iff.rfl

@[simp]
theorem mem_mulFamily_iff {F₁ F₂ : Set (Set Cardinal)} {M : Set Cardinal} :
    M ∈ mulFamily F₁ F₂ ↔ ∃ X ∈ F₁, ∃ Y ∈ F₂, M = mulSet X Y :=
  Iff.rfl

/-- A set `P` of cardinals is a prime set if `P = A · B` implies `A = {1}` or `B = {1}`. -/
def IsPrimeSet (P : Set Cardinal) : Prop :=
  ∀ A B : Set Cardinal, P = mulSet A B → A = {1} ∨ B = {1}

theorem isPrimeSet_def (P : Set Cardinal) :
    IsPrimeSet P ↔ ∀ A B : Set Cardinal, P = mulSet A B → A = {1} ∨ B = {1} :=
  Iff.rfl

/-! ### Topological types of achievement sets and range classes -/

/-- `K` is a single nontrivial closed interval `[a, b]` with `a < b`. -/
def IsSingleInterval (K : Set ℝ) : Prop :=
  ∃ a b : ℝ, a < b ∧ K = Set.Icc a b

theorem isSingleInterval_def (K : Set ℝ) :
    IsSingleInterval K ↔ ∃ a b : ℝ, a < b ∧ K = Set.Icc a b :=
  Iff.rfl

/-- `K` is a nonempty finite union of nontrivial closed intervals. -/
def IsFiniteUnionIntervals (K : Set ℝ) : Prop :=
  ∃ s : Finset (ℝ × ℝ), s.Nonempty ∧ (∀ p ∈ s, p.1 < p.2) ∧ K = ⋃ p ∈ s, Set.Icc p.1 p.2

theorem isFiniteUnionIntervals_def (K : Set ℝ) :
    IsFiniteUnionIntervals K ↔
      ∃ s : Finset (ℝ × ℝ), s.Nonempty ∧ (∀ p ∈ s, p.1 < p.2) ∧ K = ⋃ p ∈ s, Set.Icc p.1 p.2 :=
  Iff.rfl

/-- `K` is a finite union of at least two pairwise disjoint nontrivial closed intervals. -/
def IsMultiUnionIntervals (K : Set ℝ) : Prop :=
  ∃ s : Finset (ℝ × ℝ), 2 ≤ s.card ∧ (∀ p ∈ s, p.1 < p.2) ∧
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2)) ∧
    K = ⋃ p ∈ s, Set.Icc p.1 p.2

theorem isMultiUnionIntervals_def (K : Set ℝ) :
    IsMultiUnionIntervals K ↔
      ∃ s : Finset (ℝ × ℝ), 2 ≤ s.card ∧ (∀ p ∈ s, p.1 < p.2) ∧
        (∀ p ∈ s, ∀ q ∈ s, p ≠ q → Disjoint (Set.Icc p.1 p.2) (Set.Icc q.1 q.2)) ∧
        K = ⋃ p ∈ s, Set.Icc p.1 p.2 :=
  Iff.rfl

/-- `K` is a Cantor set (homeomorphic to `cantorSet`). -/
def IsCantorSet (K : Set ℝ) : Prop :=
  Nonempty (K ≃ₜ cantorSet)

theorem isCantorSet_def (K : Set ℝ) : IsCantorSet K ↔ Nonempty (K ≃ₜ cantorSet) :=
  Iff.rfl

/-- `K` is a Cantorval: nonempty compact subset of `ℝ` equal to the closure of its nonempty
interior, with no nontrivial closed interval forming an open subset of `K`. -/
def IsCantorval (K : Set ℝ) : Prop :=
  IsCompact K ∧ K.Nonempty ∧ closure (interior K) = K ∧ (interior K).Nonempty ∧
    ∀ a b : ℝ, a < b → Set.Icc a b ⊆ K → ¬ IsOpen ((Subtype.val : K → ℝ) ⁻¹' Set.Icc a b)

theorem isCantorval_def (K : Set ℝ) :
    IsCantorval K ↔
      IsCompact K ∧ K.Nonempty ∧ closure (interior K) = K ∧ (interior K).Nonempty ∧
        ∀ a b : ℝ, a < b → Set.Icc a b ⊆ K → ¬ IsOpen ((Subtype.val : K → ℝ) ⁻¹' Set.Icc a b) :=
  Iff.rfl

theorem IsSingleInterval.to_finiteUnionIntervals {K : Set ℝ} (h : IsSingleInterval K) :
    IsFiniteUnionIntervals K := by
  obtain ⟨a, b, hab, rfl⟩ := h
  exact ⟨{(a, b)}, Finset.singleton_nonempty _, by simp [hab], by simp⟩

theorem IsMultiUnionIntervals.to_finiteUnionIntervals {K : Set ℝ} (h : IsMultiUnionIntervals K) :
    IsFiniteUnionIntervals K := by
  obtain ⟨s, hs2, hlt, _, hK⟩ := h
  exact ⟨s, Finset.card_pos.mp (by omega), hlt, hK⟩

theorem IsMultiUnionIntervals.not_isSingleInterval {K : Set ℝ} (h : IsMultiUnionIntervals K) :
    ¬ IsSingleInterval K := by
  rintro ⟨a, b, _, rfl⟩
  obtain ⟨s, hs2, hlt, hdisj, hK⟩ := h
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp (Nat.lt_of_lt_of_le Nat.one_lt_two hs2)
  have h1 : IsPreconnected (Set.Icc a b) := isPreconnected_Icc
  have hp_sub : Set.Icc p.1 p.2 ⊆ Set.Icc a b := by
    rw [hK]; exact Set.subset_biUnion_of_mem (u := fun r : ℝ × ℝ ↦ Set.Icc r.1 r.2) hp
  have hq_sub : Set.Icc q.1 q.2 ⊆ Set.Icc a b := by
    rw [hK]; exact Set.subset_biUnion_of_mem (u := fun r : ℝ × ℝ ↦ Set.Icc r.1 r.2) hq
  have hrest_closed : IsClosed (⋃ r ∈ s.erase p, Set.Icc r.1 r.2) :=
    (s.erase p).finite_toSet.isClosed_biUnion fun _ _ ↦ isClosed_Icc
  let u : Set ℝ := (⋃ r ∈ s.erase p, Set.Icc r.1 r.2)ᶜ
  let v : Set ℝ := (Set.Icc p.1 p.2)ᶜ
  have hu : IsOpen u := hrest_closed.isOpen_compl
  have hv : IsOpen v := isClosed_Icc.isOpen_compl
  have hcov : Set.Icc a b ⊆ u ∪ v := by
    intro x hx
    rw [hK, Set.mem_iUnion₂] at hx
    obtain ⟨r, hr, hxr⟩ := hx
    by_cases hrp : r = p
    · left
      intro hxrest
      simp only [Set.mem_iUnion, exists_prop] at hxrest
      obtain ⟨r', hr', hxr'⟩ := hxrest
      have hr'' := Finset.mem_erase.mp hr'
      exact (hdisj p hp r' hr''.2 hr''.1.symm).le_bot ⟨hrp ▸ hxr, hxr'⟩
    · right
      intro hxp
      exact (hdisj p hp r hr (Ne.symm hrp)).le_bot ⟨hxp, hxr⟩
  have hpu : (Set.Icc a b ∩ u).Nonempty := by
    refine ⟨p.1, hp_sub ⟨le_rfl, (hlt p hp).le⟩, ?_⟩
    intro hxrest
    simp only [Set.mem_iUnion, exists_prop] at hxrest
    obtain ⟨r, hr, hxr⟩ := hxrest
    have hr' := Finset.mem_erase.mp hr
    exact (hdisj p hp r hr'.2 hr'.1.symm).le_bot ⟨⟨le_rfl, (hlt p hp).le⟩, hxr⟩
  have hqv : (Set.Icc a b ∩ v).Nonempty := by
    refine ⟨q.1, hq_sub ⟨le_rfl, (hlt q hq).le⟩, ?_⟩
    intro hxp
    exact (hdisj p hp q hq hpq).le_bot ⟨hxp, ⟨le_rfl, (hlt q hq).le⟩⟩
  obtain ⟨x, hxab, hxu, hxv⟩ := h1 u v hu hv hcov hpu hqv
  rw [hK, Set.mem_iUnion₂] at hxab
  obtain ⟨r, hr, hxr⟩ := hxab
  by_cases hrp : r = p
  · exact hxv (hrp ▸ hxr)
  · exact hxu (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hrp, hr⟩) hxr)

/-- The class `ℱ` of cardinal ranges of finite achievement sets. -/
noncomputable def FClass : Set (Set Cardinal) :=
  {M | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧ (achievementSet x).Finite ∧
    cardinalRange x = M}

/-- The class `ℐ` of cardinal ranges of achievement sets that are finite unions of closed
intervals. -/
noncomputable def IClass : Set (Set Cardinal) :=
  {M | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧ IsFiniteUnionIntervals (achievementSet x) ∧
    cardinalRange x = M}

/-- The class `ℐ₁` of cardinal ranges of interval-filling sequences. -/
noncomputable def I1Class : Set (Set Cardinal) :=
  {M | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧ IsSingleInterval (achievementSet x) ∧
    cardinalRange x = M}

/-- The class `ℐ_{>1}` of cardinal ranges of achievement sets that are finite unions of at least
two disjoint closed intervals. -/
noncomputable def IGt1Class : Set (Set Cardinal) :=
  {M | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧ IsMultiUnionIntervals (achievementSet x) ∧
    cardinalRange x = M}

/-- The class `𝒞` of cardinal ranges of Cantor achievement sets. -/
noncomputable def CClass : Set (Set Cardinal) :=
  {M | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧ IsCantorSet (achievementSet x) ∧
    cardinalRange x = M}

/-- The class `𝒞_v` of cardinal ranges of Cantorval achievement sets. -/
noncomputable def CvClass : Set (Set Cardinal) :=
  {M | ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧ IsCantorval (achievementSet x) ∧
    cardinalRange x = M}

/-- The class `ℛ = ℐ ∪ 𝒞_v ∪ 𝒞 ∪ ℱ` of all possible cardinal ranges of summable sequences. -/
noncomputable def RClass : Set (Set Cardinal) :=
  IClass ∪ CvClass ∪ CClass ∪ FClass

@[simp]
theorem mem_FClass_iff {M : Set Cardinal} :
    M ∈ FClass ↔ ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧ (achievementSet x).Finite ∧
      cardinalRange x = M :=
  Iff.rfl

@[simp]
theorem mem_IClass_iff {M : Set Cardinal} :
    M ∈ IClass ↔ ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧
      IsFiniteUnionIntervals (achievementSet x) ∧ cardinalRange x = M :=
  Iff.rfl

@[simp]
theorem mem_I1Class_iff {M : Set Cardinal} :
    M ∈ I1Class ↔ ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧
      IsSingleInterval (achievementSet x) ∧ cardinalRange x = M :=
  Iff.rfl

@[simp]
theorem mem_IGt1Class_iff {M : Set Cardinal} :
    M ∈ IGt1Class ↔ ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧
      IsMultiUnionIntervals (achievementSet x) ∧ cardinalRange x = M :=
  Iff.rfl

@[simp]
theorem mem_CClass_iff {M : Set Cardinal} :
    M ∈ CClass ↔ ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧
      IsCantorSet (achievementSet x) ∧ cardinalRange x = M :=
  Iff.rfl

@[simp]
theorem mem_CvClass_iff {M : Set Cardinal} :
    M ∈ CvClass ↔ ∃ x : ℕ → ℝ, (∀ n, 0 ≤ x n) ∧ Summable x ∧
      IsCantorval (achievementSet x) ∧ cardinalRange x = M :=
  Iff.rfl

@[simp]
theorem mem_RClass_iff {M : Set Cardinal} :
    M ∈ RClass ↔ M ∈ IClass ∨ M ∈ CvClass ∨ M ∈ CClass ∨ M ∈ FClass := by
  simp only [RClass, Set.mem_union]
  tauto

theorem I1Class_subset_IClass : I1Class ⊆ IClass := by
  rintro M ⟨x, hx0, hxs, h1, rfl⟩
  exact ⟨x, hx0, hxs, h1.to_finiteUnionIntervals, rfl⟩

theorem IGt1Class_subset_IClass : IGt1Class ⊆ IClass := by
  rintro M ⟨x, hx0, hxs, hm, rfl⟩
  exact ⟨x, hx0, hxs, hm.to_finiteUnionIntervals, rfl⟩

/-- Any `M ∈ I1Class` is realized by a strictly positive, nonincreasing, summable,
interval-filling sequence. -/
theorem exists_antitone_pos_of_mem_I1Class {M : Set Cardinal} (hM : M ∈ I1Class) :
    ∃ x : ℕ → ℝ, (∀ n, 0 < x n) ∧ Antitone x ∧ Summable x ∧
      IsSingleInterval (achievementSet x) ∧ cardinalRange x = M := by
  obtain ⟨x₀, hx₀0, hx₀s, hI, rfl⟩ := hM
  have hinf_A : (achievementSet x₀).Infinite := by
    obtain ⟨a, b, hab, hEq⟩ := hI
    rw [hEq]
    exact Set.Icc_infinite hab
  have hinf_supp : {n : ℕ | x₀ n ≠ 0}.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have : Finite {n : ℕ // x₀ n ≠ 0} := hfin.to_subtype
    exact hinf_A (Set.finite_range _)
  obtain ⟨y, hy_pos, hy_anti, hy_sum, hy_A, hy_R⟩ :=
    exists_antitone_pos_rearrangement hx₀0 hx₀s hinf_supp
  exact ⟨y, hy_pos, hy_anti, hy_sum, hy_A ▸ hI, hy_R⟩

/-- Any `M ∈ CClass` is realized by a strictly positive, nonincreasing, summable sequence. -/
theorem exists_antitone_pos_of_mem_CClass {M : Set Cardinal} (hM : M ∈ CClass) :
    ∃ x : ℕ → ℝ, (∀ n, 0 < x n) ∧ Antitone x ∧ Summable x ∧
      IsCantorSet (achievementSet x) ∧ cardinalRange x = M := by
  obtain ⟨x₀, hx₀0, hx₀s, hC, rfl⟩ := hM
  have hinf_A : (achievementSet x₀).Infinite := by
    obtain ⟨e⟩ := hC
    have hunc : ¬ (achievementSet x₀).Countable := by
      intro hcnt
      have : Countable (achievementSet x₀) := hcnt.to_subtype
      have : Countable cantorSet := Countable.of_equiv _ e.toEquiv
      have hcon : #(ℕ → Bool) = 𝔠 := by
        rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat]
        simp
      have hcb : Countable (ℕ → Bool) :=
        Countable.of_equiv _ cantorSetHomeomorphNatToBool.toEquiv
      have hle : #(ℕ → Bool) ≤ ℵ₀ := Cardinal.mk_le_aleph0
      rw [hcon] at hle
      exact hle.not_gt Cardinal.aleph0_lt_continuum
    exact fun hf ↦ hunc hf.countable
  have hinf_supp : {n : ℕ | x₀ n ≠ 0}.Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have : Finite {n : ℕ // x₀ n ≠ 0} := hfin.to_subtype
    exact hinf_A (Set.finite_range _)
  obtain ⟨y, hy_pos, hy_anti, hy_sum, hy_A, hy_R⟩ :=
    exists_antitone_pos_rearrangement hx₀0 hx₀s hinf_supp
  exact ⟨y, hy_pos, hy_anti, hy_sum, hy_A ▸ hC, hy_R⟩

end Papers.arxiv_2508_13016
