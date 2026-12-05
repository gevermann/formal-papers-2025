/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susanna F. de Rezende and Marc Vinyals,
   "Lifting with Colourful Sunflowers", lipics-ccc-2025-36, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2025.36. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SpreadLemma
public import Papers.lipics_ccc_2025_36.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting with Colourful Sunflowers — Full Range Lemma and Error Column Density

Formalizes Section 2.1 (Lemma 13, Claim 14, Claim 15, Lemma 16) and Claim 17 of Section 2.2
from *Lifting with Colourful Sunflowers* by Susanna F. de Rezende and Marc Vinyals
(LIPIcs CCC 2025, `doi:10.4230/LIPIcs.CCC.2025.36`), strictly under standard Lean axioms.

## Main definitions

* `Papers.lipics_ccc_2025_36.HasBlockwiseMinEntropyOn`, `HasBlockwiseMinEntropy`: blockwise
  min-entropy condition for subsets `X ⊆ [m]^N`.
* `Papers.lipics_ccc_2025_36.componentList`, `componentListFamily`: component list set system
  `ℱ = {S_x | x ∈ X}` over `[N] × [m]`.

## Main results

* `Papers.lipics_ccc_2025_36.lemma_13_robust_sunflower`: Lemma 13 (Robust Sunflower / Spread
  Lemma, recalled from `PaperLib.SetFamily.spread_lemma`).
* `Papers.lipics_ccc_2025_36.claim_14_minEntropy_iff_spread`: Claim 14 (blockwise min-entropy
  `log r` iff component list family is `r`-spread).
* `Papers.lipics_ccc_2025_36.claim_15_monotonicity`: Claim 15 (monotonicity / shift compression
  for non-binary indexing).
* `Papers.lipics_ccc_2025_36.lemma_16_full_range`: Lemma 16 (Full Range Lemma over arbitrary
  finite alphabets `Λ`).
* `Papers.lipics_ccc_2025_36.claim_17_error_column_density`: Claim 17 (union bound on error
  column density indexed by partial assignments `(α, β)`).
-/

public section

namespace Papers.lipics_ccc_2025_36

open PaperLib

/-! ### 1. Lemma 13: Robust Sunflower (Spread) Lemma -/

/-- **Lemma 13** ([42, 51, 9]): There exists a universal constant `K > 0` such that for any
nonempty `r`-spread set family `ℱ` of subsets of `A` of size at most `s ≥ 2` and any
`0 < p, ε ≤ 1 / 2` with `r ≥ K · (1 / p) · log (s / ε)`, a `p`-random subset `W ⊆ A` contains no
set of `ℱ` with probability at most `ε`. -/
theorem lemma_13_robust_sunflower :
    ∃ K : ℝ, 0 < K ∧
      ∀ {α : Type*} [DecidableEq α] (A : Finset α) (ℱ : Finset (Finset α)) (s : ℕ)
        {p ε r : ℝ},
        ℱ.Nonempty →
        (∀ S ∈ ℱ, S ⊆ A) →
        (∀ S ∈ ℱ, S.card ≤ s) →
        2 ≤ s →
        0 < p → p ≤ 1 / 2 →
        0 < ε → ε ≤ 1 / 2 →
        K * (1 / p) * Real.log ((s : ℝ) / ε) ≤ r →
        SetFamily.IsSpread r ℱ →
        SetFamily.bernoulliMissProb A p ℱ ≤ ε :=
  SetFamily.spread_lemma

/-! ### 2. Blockwise Min-Entropy, Component Lists, and Claim 14 -/

/-- A subset `X ⊆ [m]^N` has blockwise min-entropy `log r` with respect to `J ⊆ [N]` if for every
`I ⊆ J` and every `β : I → [m]`, at most `r ^ (-|I|) * |X|` elements of `X` restrict to `β` on `I`,
stated cleanly as `|{x ∈ X | x|_I = β}| * r ^ |I| ≤ |X|`. -/
@[expose] def HasBlockwiseMinEntropyOn {N m : ℕ} (X : Finset (Fin N → Fin m)) (J : Finset (Fin N))
    (r : ℝ) : Prop :=
  ∀ I ⊆ J, ∀ β : I → Fin m,
    ((X.filter fun x ↦ ∀ i : I, x i.val = β i).card : ℝ) * r ^ I.card ≤ X.card

/-- Blockwise min-entropy `log r` on all coordinates `J = Finset.univ`. -/
@[expose] def HasBlockwiseMinEntropy {N m : ℕ} (X : Finset (Fin N → Fin m)) (r : ℝ) : Prop :=
  HasBlockwiseMinEntropyOn X Finset.univ r

/-- Equivalent probability formulation of `HasBlockwiseMinEntropyOn` for `0 < r` and nonempty
`X`. -/
theorem hasBlockwiseMinEntropyOn_iff_prob {N m : ℕ} {X : Finset (Fin N → Fin m)}
    (hX : X.Nonempty) {J : Finset (Fin N)} {r : ℝ} (hr : 0 < r) :
    HasBlockwiseMinEntropyOn X J r ↔
      ∀ I ⊆ J, ∀ β : I → Fin m,
        ((X.filter fun x ↦ ∀ i : I, x i.val = β i).card : ℝ) / X.card ≤ r ^ (-(I.card : ℤ)) := by
  have hXpos : (0 : ℝ) < X.card := Nat.cast_pos.mpr hX.card_pos
  constructor
  · intro h I hIJ β
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hXpos]
    have hrp : (0 : ℝ) < r ^ I.card := pow_pos hr I.card
    rw [← mul_le_mul_iff_right₀ hrp, mul_inv_cancel_left₀ hrp.ne', mul_comm]
    exact h I hIJ β
  · intro h I hIJ β
    have hI := h I hIJ β
    rw [zpow_neg, zpow_natCast, div_le_iff₀ hXpos] at hI
    have hrp : (0 : ℝ) < r ^ I.card := pow_pos hr I.card
    have hmul := (mul_le_mul_iff_right₀ hrp).mpr hI
    rw [mul_inv_cancel_left₀ hrp.ne', mul_comm] at hmul
    exact hmul

/-- The component list `S_x = {(i, x_i) | i ∈ [N]} ⊆ [N] × [m]` of a vector `x ∈ [m]^N`. -/
def componentList {N m : ℕ} (x : Fin N → Fin m) : Finset (Fin N × Fin m) :=
  Finset.univ.image fun i ↦ (i, x i)

/-- Membership in `componentList x`. -/
@[simp] theorem mem_componentList {N m : ℕ} {x : Fin N → Fin m} {p : Fin N × Fin m} :
    p ∈ componentList x ↔ x p.1 = p.2 := by
  simp only [componentList, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi⟩
    have h1 := congrArg Prod.fst hi
    have h2 := congrArg Prod.snd hi
    dsimp only at h1 h2
    rw [← h1, h2]
  · intro h
    exact ⟨p.1, Prod.ext rfl h⟩

/-- Every component list has cardinality `N`. -/
@[simp] theorem card_componentList {N m : ℕ} (x : Fin N → Fin m) :
    (componentList x).card = N := by
  unfold componentList
  rw [Finset.card_image_of_injective _ (fun i j h ↦ congrArg Prod.fst h), Finset.card_fin]

/-- The map `x ↦ componentList x` is injective. -/
theorem componentList_injective {N m : ℕ} :
    Function.Injective (componentList (N := N) (m := m)) := by
  intro x y h
  funext i
  have hi : (i, x i) ∈ componentList y := by rw [← h]; exact mem_componentList.mpr rfl
  exact (mem_componentList.mp hi).symm

/-- The component list set system `ℱ = {S_x | x ∈ X}` of a set `X ⊆ [m]^N`. -/
def componentListFamily {N m : ℕ} (X : Finset (Fin N → Fin m)) :
    Finset (Finset (Fin N × Fin m)) :=
  X.image componentList

/-- `componentListFamily X` has the same cardinality as `X`. -/
@[simp] theorem card_componentListFamily {N m : ℕ} (X : Finset (Fin N → Fin m)) :
    (componentListFamily X).card = X.card :=
  Finset.card_image_of_injective X componentList_injective

/-- **Claim 14** ([37]): A set `X ⊆ [m]^N` has blockwise min-entropy `log r` if and only if its
component list set system `componentListFamily X` is `r`-spread. -/
theorem claim_14_minEntropy_iff_spread {N m : ℕ} (X : Finset (Fin N → Fin m)) (r : ℝ) :
    HasBlockwiseMinEntropy X r ↔ SetFamily.IsSpread r (componentListFamily X) := by
  constructor
  · intro hME Z
    by_cases hfunc : ∀ p ∈ Z, ∀ q ∈ Z, p.1 = q.1 → p.2 = q.2
    · -- `Z` is the graph of a partial function `β : I → Fin m` on `I = Z.image Prod.fst`.
      let I : Finset (Fin N) := Z.image Prod.fst
      have hcard_eq : Z.card = I.card := by
        symm
        refine Finset.card_image_of_injOn fun p hp q hq hEq ↦ ?_
        exact Prod.ext hEq (hfunc p hp q hq hEq)
      have hex : ∀ i : I, ∃ a : Fin m, (i.val, a) ∈ Z := by
        intro ⟨i, hi⟩
        obtain ⟨⟨i', a⟩, hpZ, hp1⟩ := Finset.mem_image.mp hi
        dsimp only at hp1
        exact ⟨a, hp1 ▸ hpZ⟩
      classical
      let β : I → Fin m := fun i ↦ (hex i).choose
      have hβ_mem : ∀ i : I, (i.val, β i) ∈ Z := fun i ↦ (hex i).choose_spec
      have hZ_iff : ∀ x : Fin N → Fin m, Z ⊆ componentList x ↔ ∀ i : I, x i.val = β i := by
        intro x
        constructor
        · intro hZx i
          exact mem_componentList.mp (hZx (hβ_mem i))
        · intro hx p hpZ
          have hpI : p.1 ∈ I := Finset.mem_image_of_mem Prod.fst hpZ
          have hval : p.2 = β ⟨p.1, hpI⟩ := hfunc p hpZ (p.1, β ⟨p.1, hpI⟩) (hβ_mem ⟨p.1, hpI⟩) rfl
          rw [mem_componentList, hval]
          exact hx ⟨p.1, hpI⟩
      have hcard_flt : ((componentListFamily X).filter fun S ↦ Z ⊆ S).card =
          (X.filter fun x ↦ ∀ i : I, x i.val = β i).card := by
        rw [componentListFamily, Finset.filter_image]
        rw [Finset.card_image_of_injective _ componentList_injective]
        congr 1
        ext x
        simp only [Finset.mem_filter, hZ_iff]
      rw [hcard_flt, hcard_eq, card_componentListFamily]
      exact hME I (Finset.subset_univ I) β
    · -- `Z` has two distinct values on one coordinate, so no `componentList x` contains it.
      push Not at hfunc
      obtain ⟨p, hpZ, q, hqZ, h1, h2⟩ := hfunc
      have hemp : (componentListFamily X).filter (fun S ↦ Z ⊆ S) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro S hS hZS
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
        have hp := mem_componentList.mp (hZS hpZ)
        have hq := mem_componentList.mp (hZS hqZ)
        rw [h1] at hp
        exact h2 (hp.symm.trans hq)
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
  · intro hsp I _ β
    let Z : Finset (Fin N × Fin m) := I.attach.image fun i ↦ (i.val, β i)
    have hZ_card : Z.card = I.card := by
      unfold Z
      rw [Finset.card_image_of_injective _ (fun a b h ↦ Subtype.ext (congrArg Prod.fst h)),
        Finset.card_attach]
    have hZ_iff : ∀ x : Fin N → Fin m, Z ⊆ componentList x ↔ ∀ i : I, x i.val = β i := by
      intro x
      simp only [Z, Finset.image_subset_iff, Finset.mem_attach, true_implies, mem_componentList]
    have hcard_flt : (X.filter fun x ↦ ∀ i : I, x i.val = β i).card =
        ((componentListFamily X).filter fun S ↦ Z ⊆ S).card := by
      rw [componentListFamily, Finset.filter_image,
        Finset.card_image_of_injective _ componentList_injective]
      congr 1
      ext x
      simp only [Finset.mem_filter, hZ_iff]
    rw [hcard_flt, ← hZ_card, ← card_componentListFamily X]
    exact hsp Z

/-! ### 3. Claim 15: Monotonicity (Coordinate Compression) -/

/-- Single-cell compression step for Claim 15: replacing `β x i₀` with `γ i₀` on all `x ∈ X` with
`x i₀ = j₀` cannot decrease the number of `y ∈ (Λ^m)^N` avoiding `β`. -/
private lemma monotonicity_step {N m : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (X : Finset (Fin N → Fin m)) (β : (Fin N → Fin m) → (Fin N → Λ)) (γ : Fin N → Λ)
    (i₀ : Fin N) (j₀ : Fin m) :
    let β' : (Fin N → Fin m) → (Fin N → Λ) := fun x i ↦
      if i = i₀ ∧ x i₀ = j₀ then γ i₀ else β x i
    (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ β x).card ≤
    (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ β' x).card := by
  intro β'
  -- If `Λ` is empty, `∀ y` is empty when `N * m > 0` or `β x = β' x` when `Λ` is empty.
  by_cases hΛ : Nonempty Λ
  · obtain ⟨a₀⟩ := hΛ
    -- Group `y` by fixing `(i₀, j₀)` to `a₀` and varying the entry `a : Λ` at `(i₀, j₀)`.
    let setCell : (Fin N → Fin m → Λ) → Λ → (Fin N → Fin m → Λ) := fun y a ↦
      Function.update y i₀ (Function.update (y i₀) j₀ a)
    let Base : Finset (Fin N → Fin m → Λ) :=
      Finset.univ.filter fun y ↦ y i₀ j₀ = a₀
    let e : (Base × Λ) ≃ (Fin N → Fin m → Λ) :=
      { toFun := fun p ↦ setCell p.1.val p.2
        invFun := fun y ↦ (⟨setCell y a₀, by simp [Base, setCell]⟩, y i₀ j₀)
        left_inv := fun ⟨⟨y, hy⟩, a⟩ ↦ by
          have hy0 : y i₀ j₀ = a₀ := (Finset.mem_filter.mp hy).2
          ext i j
          · simp only [setCell]
            by_cases hi : i = i₀
            · subst hi
              by_cases hj : j = j₀
              · subst hj; simp [hy0]
              · simp [hj]
            · simp [hi]
          · simp [setCell]
        right_inv := fun y ↦ by
          funext i j
          simp only [setCell]
          by_cases hi : i = i₀
          · subst hi
            simp [Function.update_eq_self]
          · simp [hi] }
    have hcount : ∀ f : (Fin N → Fin m) → (Fin N → Λ),
        (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ f x).card =
          ∑ y ∈ Base,
            (Finset.univ.filter fun a : Λ ↦
              ∀ x ∈ X, indGadgetN x (setCell y a) ≠ f x).card := by
      intro f
      have h1 : (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦
            ∀ x ∈ X, indGadgetN x y ≠ f x).card =
          (Finset.univ.filter fun p : Base × Λ ↦
            ∀ x ∈ X, indGadgetN x (setCell p.1.val p.2) ≠ f x).card := by
        symm
        refine Finset.card_bij (fun p _ ↦ e p) ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ hEq; exact e.injective hEq
        · intro y hy
          refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          simpa only [show setCell (e.symm y).1.val (e.symm y).2 = e (e.symm y) from rfl,
            e.apply_symm_apply] using hy
      rw [h1]
      trans ∑ p : Base, (Finset.univ.filter fun a : Λ ↦
          ∀ x ∈ X, indGadgetN x (setCell p.val a) ≠ f x).card
      · rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.card_filter]
      · exact Finset.sum_coe_sort Base (fun y ↦
          (Finset.univ.filter fun a : Λ ↦ ∀ x ∈ X, indGadgetN x (setCell y a) ≠ f x).card)
    rw [hcount β, hcount β']
    refine Finset.sum_le_sum fun y _ ↦ ?_
    -- Compare allowed values of `a : Λ` for `β` vs `β'` at fixed fiber `y`.
    let badOld : Finset Λ := Finset.univ.filter fun a ↦ ∃ x ∈ X, indGadgetN x (setCell y a) = β x
    let badNew : Finset Λ := Finset.univ.filter fun a ↦ ∃ x ∈ X, indGadgetN x (setCell y a) = β' x
    have hcomp : ∀ (f : (Fin N → Fin m) → (Fin N → Λ)),
        (Finset.univ.filter fun a : Λ ↦ ∀ x ∈ X, indGadgetN x (setCell y a) ≠ f x).card =
          Fintype.card Λ -
            (Finset.univ.filter fun a : Λ ↦ ∃ x ∈ X, indGadgetN x (setCell y a) = f x).card := by
      intro f
      have hdisj : Disjoint
          (Finset.univ.filter fun a : Λ ↦ ∀ x ∈ X, indGadgetN x (setCell y a) ≠ f x)
          (Finset.univ.filter fun a : Λ ↦ ∃ x ∈ X, indGadgetN x (setCell y a) = f x) := by
        rw [Finset.disjoint_left]
        intro a ha1 ha2
        obtain ⟨x, hx, hEq⟩ := (Finset.mem_filter.mp ha2).2
        exact (Finset.mem_filter.mp ha1).2 x hx hEq
      have hunion :
          (Finset.univ.filter fun a : Λ ↦ ∀ x ∈ X, indGadgetN x (setCell y a) ≠ f x) ∪
          (Finset.univ.filter fun a : Λ ↦ ∃ x ∈ X, indGadgetN x (setCell y a) = f x) =
            Finset.univ := by
        ext a
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h : ∃ x ∈ X, indGadgetN x (setCell y a) = f x
        · exact Or.inr h
        · push Not at h; exact Or.inl h
      have hsum := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ] at hsum
      omega
    rw [hcomp β, hcomp β']
    refine Nat.sub_le_sub_left ?_ (Fintype.card Λ)
    change badNew.card ≤ badOld.card
    -- Show `badNew.card ≤ badOld.card`.
    by_cases hother : ∃ x ∈ X, x i₀ ≠ j₀ ∧ indGadgetN x (setCell y a₀) = β x
    · -- An `x` with `x i₀ ≠ j₀` already hits `β x` independent of `a`, so `badOld = univ`.
      obtain ⟨x, hxX, hne, hhit⟩ := hother
      have hall : badOld = Finset.univ := by
        ext a
        simp only [badOld, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        refine ⟨x, hxX, ?_⟩
        funext i
        have hi := congrFun hhit i
        simp only [indGadgetN_coord, setCell] at hi ⊢
        by_cases h1 : i = i₀
        · subst h1
          simpa [Function.update_of_ne hne] using hi
        · simpa [Function.update_of_ne h1] using hi
      rw [hall]
      exact Finset.card_le_univ _
    · -- Every witness for `badNew` must have `x i₀ = j₀`, forcing `a = γ i₀`.
      have hsub_sing : badNew ⊆ {γ i₀} := by
        intro a ha
        obtain ⟨x, hxX, hhit⟩ := (Finset.mem_filter.mp ha).2
        by_cases hxj : x i₀ = j₀
        · have hi0 := congrFun hhit i₀
          simp only [indGadgetN_coord, setCell, Function.update_self, hxj, β', and_self,
            ↓reduceIte] at hi0
          exact Finset.mem_singleton.mpr hi0
        · exfalso
          apply hother
          refine ⟨x, hxX, hxj, ?_⟩
          funext i
          have hi := congrFun hhit i
          simp only [indGadgetN_coord, setCell, β'] at hi ⊢
          by_cases h1 : i = i₀
          · subst h1
            simp only [hxj, and_false, ↓reduceIte, Function.update_self,
              Function.update_of_ne hxj] at hi ⊢
            exact hi
          · simp only [h1, false_and, ↓reduceIte, Function.update_of_ne h1] at hi ⊢
            exact hi
      by_cases hne : badNew.Nonempty
      · obtain ⟨a, ha⟩ := hne
        obtain ⟨x, hxX, hhit⟩ := (Finset.mem_filter.mp ha).2
        have hxj : x i₀ = j₀ := by
          by_contra hxj
          apply hother
          refine ⟨x, hxX, hxj, ?_⟩
          funext i
          have hi := congrFun hhit i
          simp only [indGadgetN_coord, setCell, β'] at hi ⊢
          by_cases h1 : i = i₀
          · subst h1
            simp only [hxj, and_false, ↓reduceIte, Function.update_self,
              Function.update_of_ne hxj] at hi ⊢
            exact hi
          · simp only [h1, false_and, ↓reduceIte, Function.update_of_ne h1] at hi ⊢
            exact hi
        have hold_mem : β x i₀ ∈ badOld := by
          simp only [badOld, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨x, hxX, ?_⟩
          funext i
          by_cases h1 : i = i₀
          · subst h1
            simp [indGadgetN_coord, setCell, hxj]
          · have hi := congrFun hhit i
            simp only [indGadgetN_coord, setCell, Function.update_of_ne h1, β', h1, false_and,
              ↓reduceIte] at hi ⊢
            exact hi
        have h1 : badNew.card ≤ 1 := (Finset.card_le_card hsub_sing).trans (by simp)
        have h2 : 1 ≤ badOld.card := Finset.card_pos.mpr ⟨β x i₀, hold_mem⟩
        omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        exact Nat.zero_le _
  · -- `Λ` is empty.
    have hEq : β = β' := by
      funext x i
      exact False.elim (hΛ ⟨β x i⟩)
    rw [hEq]

/-- **Claim 15 (Monotonicity)**: For all `X ⊆ [m]^N`, `β : X → Λ^N`, and `γ ∈ Λ^N`, replacing
each per-row forbidden output `β x` with the constant output `γ` does not decrease the number of
`y ∈ (Λ^m)^N` avoiding all forbidden outputs. -/
theorem claim_15_monotonicity {N m : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (X : Finset (Fin N → Fin m)) (β : (Fin N → Fin m) → (Fin N → Λ)) (γ : Fin N → Λ) :
    (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ β x).card ≤
    (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ γ).card := by
  have hgen : ∀ S : Finset (Fin N × Fin m),
      (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ β x).card ≤
      (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦
        ∀ x ∈ X, indGadgetN x y ≠ fun i ↦ if (i, x i) ∈ S then γ i else β x i).card := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      refine ih.trans ?_
      have hstep := monotonicity_step X
        (fun x i ↦ if (i, x i) ∈ S then γ i else β x i) γ p.1 p.2
      refine hstep.trans_eq ?_
      congr 2
      funext y
      refine propext (forall₂_congr fun x _ ↦ ?_)
      suffices hfn :
          (fun i ↦ if i = p.1 ∧ x p.1 = p.2 then γ p.1
            else if (i, x i) ∈ S then γ i else β x i) =
          (fun i ↦ if (i, x i) ∈ insert p S then γ i else β x i) by
        dsimp only
        rw [hfn]
      funext i
      by_cases hi : i = p.1 ∧ x p.1 = p.2
      · have hmem : (i, x i) = p := Prod.ext hi.1 (by rw [hi.1, hi.2])
        rw [ite_eq_left hi, hmem, ite_eq_left (Finset.mem_insert_self p S), hi.1]
      · have hne : (i, x i) ≠ p := by
          intro hEq
          exact hi ⟨congrArg Prod.fst hEq,
            by rw [← congrArg Prod.fst hEq]; exact congrArg Prod.snd hEq⟩
        simp [hi, hne]
  simpa using hgen Finset.univ

/-! ### 4. Lemma 16: Full Range Lemma -/

/-- Exact fiber counting identity connecting uniform `y ∈ (Λ^m)^N` avoiding `γ` to the Bernoulli
subset miss probability with `p = 1 / |Λ|`. -/
private lemma card_avoid_const_eq_bernoulliMissProb {N m : ℕ} {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] (hΛ : 0 < Fintype.card Λ)
    (X : Finset (Fin N → Fin m)) (γ : Fin N → Λ) :
    ((Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ γ).card : ℝ) =
      (Fintype.card Λ : ℝ) ^ (m * N) *
        SetFamily.bernoulliMissProb (Finset.univ : Finset (Fin N × Fin m))
          (1 / (Fintype.card Λ : ℝ)) (componentListFamily X) := by
  let A : Finset (Fin N × Fin m) := Finset.univ
  let p : ℝ := 1 / (Fintype.card Λ : ℝ)
  have hΛpos : (0 : ℝ) < Fintype.card Λ := Nat.cast_pos.mpr hΛ
  -- Map `y` to its match set `W(y) = {(i, j) | y i j = γ i}`.
  let matchSet : (Fin N → Fin m → Λ) → Finset (Fin N × Fin m) := fun y ↦
    A.filter fun q ↦ y q.1 q.2 = γ q.1
  have havoid_iff : ∀ y : Fin N → Fin m → Λ,
      (∀ x ∈ X, indGadgetN x y ≠ γ) ↔ ∀ S ∈ componentListFamily X, ¬ S ⊆ matchSet y := by
    intro y
    constructor
    · intro h S hS hsub
      obtain ⟨x, hxX, rfl⟩ := Finset.mem_image.mp hS
      apply h x hxX
      funext i
      have hi : (i, x i) ∈ matchSet y := hsub (mem_componentList.mpr rfl)
      exact (Finset.mem_filter.mp hi).2
    · intro h x hxX hEq
      apply h (componentList x) (Finset.mem_image_of_mem componentList hxX)
      intro ⟨i, j⟩ hmem
      have hxi : x i = j := mem_componentList.mp hmem
      simp only [matchSet, Finset.mem_filter, Finset.mem_univ, true_and, A]
      rw [← hxi]
      exact congrFun hEq i
  -- Count the fiber `{y | matchSet y = W}` for any `W : Finset (Fin N × Fin m)`.
  have hfiber : ∀ W : Finset (Fin N × Fin m),
      ((Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ matchSet y = W).card : ℝ) =
        ((Fintype.card Λ - 1 : ℕ) : ℝ) ^ (N * m - W.card) := by
    intro W
    -- Biject `{y | matchSet y = W}` with `(q : {q : Fin N × Fin m // q ∉ W}) → {a : Λ // a ≠ γ
    -- q.1.1}`.
    let Target := (q : {q : Fin N × Fin m // q ∉ W}) → {a : Λ // a ≠ γ q.val.1}
    let toT : {y : Fin N → Fin m → Λ // matchSet y = W} → Target := fun ⟨y, hy⟩ ⟨q, hq⟩ ↦
      ⟨y q.1 q.2, fun hEq ↦ hq (by
        rw [← hy]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, hEq⟩)⟩
    let ofT : Target → {y : Fin N → Fin m → Λ // matchSet y = W} := fun f ↦
      ⟨fun i j ↦ if h : (i, j) ∈ W then γ i else (f ⟨(i, j), h⟩).val, by
        ext ⟨i, j⟩
        simp only [matchSet, Finset.mem_filter, Finset.mem_univ, true_and, A]
        by_cases h : (i, j) ∈ W
        · simp [h]
        · simp only [h, ↓reduceDIte, iff_false]
          exact (f ⟨(i, j), h⟩).property⟩
    have heq_card : (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ matchSet y = W).card =
        Fintype.card Target := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_congr ⟨toT, ofT, ?_, ?_⟩
      · rintro ⟨y, hy⟩
        apply Subtype.ext
        funext i j
        dsimp only [toT, ofT]
        split_ifs with h
        · rw [← hy] at h
          exact ((Finset.mem_filter.mp h).2).symm
        · rfl
      · intro f
        funext ⟨⟨i, j⟩, h⟩
        apply Subtype.ext
        simp [toT, ofT, h]
    rw [heq_card]
    have hcardT : Fintype.card Target = (Fintype.card Λ - 1) ^ (N * m - W.card) := by
      rw [Fintype.card_pi]
      have hfactor : ∀ q : {q : Fin N × Fin m // q ∉ W},
          Fintype.card {a : Λ // a ≠ γ q.val.1} = Fintype.card Λ - 1 := by
        intro q
        rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      simp_rw [hfactor]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_coe]
    rw [hcardT]
    norm_cast
  -- Partition the filtered set by `matchSet y = W` over `W ∈ A.powerset`.
  have hpart :
      ((Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ γ).card : ℝ) =
        ∑ W ∈ A.powerset,
          if ∀ S ∈ componentListFamily X, ¬ S ⊆ W then
            ((Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ matchSet y = W).card : ℝ)
          else 0 := by
    have hnat :
        (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ γ).card =
          ∑ W ∈ A.powerset,
            if ∀ S ∈ componentListFamily X, ¬ S ⊆ W then
              (Finset.univ.filter fun y : Fin N → Fin m → Λ ↦ matchSet y = W).card
            else 0 := by
      rw [← Finset.sum_filter]
      rw [← Finset.card_biUnion]
      · congr 1
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powerset, havoid_iff]
        constructor
        · intro hy
          exact ⟨matchSet y, ⟨Finset.subset_univ _, hy⟩, rfl⟩
        · rintro ⟨W, ⟨_, hW⟩, rfl⟩
          exact hW
      · intro W₁ _ W₂ _ hne
        exact Finset.disjoint_left.mpr fun y hy1 hy2 ↦
          hne ((Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2)
    rw [hnat, Nat.cast_sum]
    refine Finset.sum_congr rfl fun W _ ↦ by split_ifs <;> simp
  rw [hpart, SetFamily.mul_bernoulliMissProb]
  refine Finset.sum_congr rfl fun W hW ↦ ?_
  split_ifs with hcond
  · rw [hfiber W]
    have hAcard : A.card = N * m := by simp [A]
    have hsub1 : ((Fintype.card Λ - 1 : ℕ) : ℝ) = (Fintype.card Λ : ℝ) - 1 := by
      rw [Nat.cast_sub hΛ, Nat.cast_one]
    have hmn : m * N = A.card := by rw [hAcard, Nat.mul_comm]
    rw [hsub1, hmn, SetFamily.mul_bernoulliWeight_one_div A hΛpos.ne' (Finset.mem_powerset.mp hW),
      hAcard]
  · rfl

/-- **Lemma 16 (Full Range Lemma)**: There exists a universal constant `K > 0` such that if
`X ⊆ [m]^N` is nonempty with blockwise min-entropy `log r`, `Y ⊆ (Λ^m)^N` has
`|Y| > ε · |Λ|^{m N}` (with `0 < ε ≤ 1 / 2`), and `r ≥ K · |Λ| · log (N / ε)`, then there exists
`x* ∈ X` such that `Ind_m^N(x*, Y) = Λ^N`. -/
theorem lemma_16_full_range :
    ∃ K : ℝ, 0 < K ∧
      ∀ {N m : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
        (X : Finset (Fin N → Fin m)) (Y : Finset (Fin N → Fin m → Λ))
        {r ε : ℝ},
        X.Nonempty →
        HasBlockwiseMinEntropy X r →
        0 < ε → ε ≤ 1 / 2 →
        ε * (Fintype.card Λ : ℝ) ^ (m * N) < (Y.card : ℝ) →
        K * (Fintype.card Λ : ℝ) * Real.log ((N : ℝ) / ε) ≤ r →
        ∃ x ∈ X, ∀ β : Fin N → Λ, ∃ y ∈ Y, indGadgetN x y = β := by
  obtain ⟨K₀, hK₀pos, hspread⟩ := lemma_13_robust_sunflower
  refine ⟨max K₀ 1, by positivity, ?_⟩
  intro N m Λ _ _ X Y r ε hX hME hε0 hε1 hY hr
  have hK₀_le : K₀ ≤ max K₀ 1 := le_max_left _ _
  have h1_le : (1 : ℝ) ≤ max K₀ 1 := le_max_right _ _
  -- Handle degenerate cases `|Λ| = 0`, `|Λ| = 1`, `N = 0`, `N = 1`, and main case `N ≥ 2, |Λ| ≥ 2`.
  by_cases hN0 : N = 0
  · subst hN0
    obtain ⟨x, hx⟩ := hX
    have hYpos : (0 : ℝ) < Y.card := lt_of_le_of_lt (by positivity) hY
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hYpos)
    exact ⟨x, hx, fun β ↦ ⟨y, hy, funext fun i ↦ i.elim0⟩⟩
  by_cases hΛ0 : Fintype.card Λ = 0
  · exfalso
    have : IsEmpty Λ := Fintype.card_eq_zero_iff.mp hΛ0
    have hm0 : m ≠ 0 := by
      intro hm
      subst hm
      obtain ⟨x, _⟩ := hX
      exact Fin.elim0 (x ⟨0, Nat.pos_of_ne_zero hN0⟩)
    have hmn : m * N ≠ 0 := Nat.mul_ne_zero hm0 hN0
    have hY0 : Y.card = 0 := by
      have : IsEmpty (Fin N → Fin m → Λ) := by
        refine ⟨fun f ↦ IsEmpty.false (f ⟨0, Nat.pos_of_ne_zero hN0⟩ ⟨0, Nat.pos_of_ne_zero hm0⟩)⟩
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty Y)
    rw [hY0, hΛ0, Nat.cast_zero, zero_pow hmn, mul_zero] at hY
    linarith
  by_cases hΛ1 : Fintype.card Λ = 1
  · obtain ⟨x, hx⟩ := hX
    have hYpos : (0 : ℝ) < Y.card := lt_of_le_of_lt (by positivity) hY
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (Nat.cast_pos.mp hYpos)
    have : Subsingleton Λ := Fintype.card_le_one_iff_subsingleton.mp hΛ1.le
    exact ⟨x, hx, fun β ↦ ⟨y, hy, Subsingleton.elim _ _⟩⟩
  have hΛ2 : 2 ≤ Fintype.card Λ := by omega
  have hΛpos : 0 < Fintype.card Λ := by omega
  have hΛreal : (2 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast hΛ2
  have hp0 : 0 < 1 / (Fintype.card Λ : ℝ) := by positivity
  have hp1 : 1 / (Fintype.card Λ : ℝ) ≤ 1 / 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hΛreal
  -- Suppose for contradiction that every `x ∈ X` misses some output `β x`.
  by_contra hnot
  push Not at hnot
  classical
  let β : (Fin N → Fin m) → (Fin N → Λ) := fun x ↦
    if hx : x ∈ X then (hnot x hx).choose else fun _ ↦ (Fintype.card_pos_iff.mp hΛpos).some
  have hβ : ∀ x ∈ X, ∀ y ∈ Y, indGadgetN x y ≠ β x := fun x hx y hy ↦ by
    simpa [β, hx] using (hnot x hx).choose_spec y hy
  let γ : Fin N → Λ := fun _ ↦ (Fintype.card_pos_iff.mp hΛpos).some
  -- Count `|Y|` via Claim 15 and fiber counting.
  have hY_le_miss : (Y.card : ℝ) ≤
      (Fintype.card Λ : ℝ) ^ (m * N) *
        SetFamily.bernoulliMissProb (Finset.univ : Finset (Fin N × Fin m))
          (1 / (Fintype.card Λ : ℝ)) (componentListFamily X) := by
    rw [← card_avoid_const_eq_bernoulliMissProb hΛpos X γ]
    have h1 : Y ⊆ Finset.univ.filter fun y ↦ ∀ x ∈ X, indGadgetN x y ≠ β x := by
      intro y hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun x hx ↦ hβ x hx y hy⟩
    exact_mod_cast (Finset.card_le_card h1).trans (claim_15_monotonicity X β γ)
  -- Bound `bernoulliMissProb` by `ε`.
  have hmiss_le :
      SetFamily.bernoulliMissProb (Finset.univ : Finset (Fin N × Fin m))
        (1 / (Fintype.card Λ : ℝ)) (componentListFamily X) ≤ ε := by
    by_cases hN1 : N = 1
    · -- Direct calculation for `N = 1`: `X` has at least `r` distinct elements in `Fin m`.
      subst hN1
      have hX_ge_r : r ≤ (X.card : ℝ) := by
        obtain ⟨x₀, hx₀⟩ := hX
        have h1 := hME Finset.univ (Finset.subset_univ _) (fun i ↦ x₀ i.val)
        simp only [Finset.card_univ, Fintype.card_fin, pow_one] at h1
        have hmem : x₀ ∈ X.filter (fun x ↦ ∀ i : (Finset.univ : Finset (Fin 1)), x i.val =
          x₀ i.val) :=
          Finset.mem_filter.mpr ⟨hx₀, fun _ ↦ rfl⟩
        have hpos : (1 : ℝ) ≤ ((X.filter fun x ↦
            ∀ i : (Finset.univ : Finset (Fin 1)), x i.val = x₀ i.val).card : ℝ) := by
          exact_mod_cast Finset.card_pos.mpr ⟨x₀, hmem⟩
        have hrpos : 0 ≤ r := by
          have hlog : 0 ≤ Real.log (((1 : ℕ) : ℝ) / ε) := by
            rw [Nat.cast_one]
            exact Real.log_nonneg (by rw [one_le_div hε0]; linarith)
          exact le_trans (by positivity) hr
        nlinarith
      -- Number of `y : Fin 1 → Fin m → Λ` avoiding `γ` on all `x ∈ X` is `(|Λ| - 1)^|X| * |Λ|^(m -
      -- |X|)`.
      let S : Finset (Fin m) := X.image fun x ↦ x 0
      have hScard : S.card = X.card := by
        refine Finset.card_image_of_injective X fun x₁ x₂ hEq ↦ ?_
        funext i; fin_cases i; exact hEq
      have hS_le_m : S.card ≤ m := (Finset.card_le_univ S).trans_eq (Fintype.card_fin m)
      have hcnt_eq :
          ((Finset.univ.filter fun y : Fin 1 → Fin m → Λ ↦ ∀ x ∈ X, indGadgetN x y ≠ γ).card : ℝ) =
            ((Fintype.card Λ - 1 : ℕ) : ℝ) ^ S.card *
              (Fintype.card Λ : ℝ) ^ (m - S.card) := by
        let Target := (j : Fin m) → {a : Λ // j ∈ S → a ≠ γ 0}
        let e : {y : Fin 1 → Fin m → Λ // ∀ x ∈ X, indGadgetN x y ≠ γ} ≃ Target :=
          { toFun := fun ⟨y, hy⟩ j ↦ ⟨y 0 j, fun hj hEq ↦ by
              obtain ⟨x, hxX, hxj⟩ := Finset.mem_image.mp hj
              apply hy x hxX
              funext i; fin_cases i
              simpa [indGadgetN_coord, hxj] using hEq⟩
            invFun := fun f ↦ ⟨fun _ j ↦ (f j).val, fun x hxX hEq ↦ by
              have hmem : x 0 ∈ S := Finset.mem_image_of_mem _ hxX
              exact (f (x 0)).property hmem (congrFun hEq 0)⟩
            left_inv := fun ⟨y, _⟩ ↦ Subtype.ext (funext fun i ↦ by fin_cases i; rfl)
            right_inv := fun f ↦ funext fun j ↦ Subtype.ext rfl }
        have hnat : (Finset.univ.filter fun y : Fin 1 → Fin m → Λ ↦
              ∀ x ∈ X, indGadgetN x y ≠ γ).card = Fintype.card Target := by
          rw [← Fintype.card_subtype]
          exact Fintype.card_congr e
        rw [hnat, Fintype.card_pi]
        have hprod : ∏ j : Fin m, Fintype.card {a : Λ // j ∈ S → a ≠ γ 0} =
            (Fintype.card Λ - 1) ^ S.card * Fintype.card Λ ^ (m - S.card) := by
          rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin m ↦ j ∈ S)]
          have h1 : ∏ j ∈ Finset.univ.filter (· ∈ S),
              Fintype.card {a : Λ // j ∈ S → a ≠ γ 0} = (Fintype.card Λ - 1) ^ S.card := by
            have hfl : Finset.univ.filter (· ∈ S) = S := by ext j; simp
            rw [hfl]
            calc ∏ j ∈ S, Fintype.card {a : Λ // j ∈ S → a ≠ γ 0}
                = ∏ _j ∈ S, (Fintype.card Λ - 1) := by
                  refine Finset.prod_congr rfl fun j hj ↦ ?_
                  have : Fintype.card {a : Λ // j ∈ S →
                    a ≠ γ 0} = Fintype.card {a : Λ // a ≠ γ 0} :=
                    Fintype.card_congr ⟨fun ⟨a, h⟩ ↦ ⟨a, h hj⟩, fun ⟨a, h⟩ ↦ ⟨a, fun _ ↦ h⟩,
                      fun _ ↦ rfl, fun _ ↦ rfl⟩
                  rw [this, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
              _ = (Fintype.card Λ - 1) ^ S.card := Finset.prod_const _
          have h2 : ∏ j ∈ Finset.univ.filter (· ∉ S),
              Fintype.card {a : Λ // j ∈ S → a ≠ γ 0} = Fintype.card Λ ^ (m - S.card) := by
            have hfl : Finset.univ.filter (· ∉ S) = Sᶜ := by ext j; simp
            rw [hfl]
            calc ∏ j ∈ Sᶜ, Fintype.card {a : Λ // j ∈ S → a ≠ γ 0}
                = ∏ _j ∈ Sᶜ, Fintype.card Λ := by
                  refine Finset.prod_congr rfl fun j hj ↦ ?_
                  have hnj : j ∉ S := Finset.mem_compl.mp hj
                  exact Fintype.card_congr ⟨fun ⟨a, _⟩ ↦ a, fun a ↦ ⟨a, fun h ↦ absurd h hnj⟩,
                    fun _ ↦ rfl, fun _ ↦ rfl⟩
              _ = Fintype.card Λ ^ Sᶜ.card := Finset.prod_const _
              _ = Fintype.card Λ ^ (m - S.card) := by rw [Finset.card_compl, Fintype.card_fin]
          rw [h1, h2]
        rw [hprod]
        norm_cast
      have hmiss_eq :
          SetFamily.bernoulliMissProb (Finset.univ : Finset (Fin 1 × Fin m))
            (1 / (Fintype.card Λ : ℝ)) (componentListFamily X) =
          (1 - 1 / (Fintype.card Λ : ℝ)) ^ S.card := by
        have hmul := card_avoid_const_eq_bernoulliMissProb hΛpos X γ
        rw [hcnt_eq, mul_one] at hmul
        have hpowpos : (0 : ℝ) < (Fintype.card Λ : ℝ) ^ m := by positivity
        have hsub1 : ((Fintype.card Λ - 1 : ℕ) : ℝ) = (Fintype.card Λ : ℝ) - 1 := by
          rw [Nat.cast_sub hΛpos, Nat.cast_one]
        have hm_eq : m = S.card + (m - S.card) := by omega
        have hdiv : ((Fintype.card Λ - 1 : ℕ) : ℝ) ^ S.card *
            (Fintype.card Λ : ℝ) ^ (m - S.card) =
            (Fintype.card Λ : ℝ) ^ m * (1 - 1 / (Fintype.card Λ : ℝ)) ^ S.card := by
          have hpow : (Fintype.card Λ : ℝ) ^ m =
              (Fintype.card Λ : ℝ) ^ S.card * (Fintype.card Λ : ℝ) ^ (m - S.card) := by
            rw [← pow_add, ← hm_eq]
          rw [hsub1, hpow]
          have hΛne : (Fintype.card Λ : ℝ) ≠ 0 := by linarith
          have h1 : 1 - 1 / (Fintype.card Λ : ℝ) =
              ((Fintype.card Λ : ℝ) - 1) / (Fintype.card Λ : ℝ) := by
            rw [sub_div, div_self hΛne]
          have hpow_ne : (Fintype.card Λ : ℝ) ^ S.card ≠ 0 := pow_ne_zero _ hΛne
          rw [h1, div_pow, mul_comm ((Fintype.card Λ : ℝ) ^ S.card), mul_assoc,
            mul_div_cancel₀ _ hpow_ne, mul_comm]
        rw [hdiv] at hmul
        exact (mul_left_cancel₀ hpowpos.ne' hmul).symm
      rw [hmiss_eq]
      have hstep1 : (1 - 1 / (Fintype.card Λ : ℝ)) ^ S.card ≤
          Real.exp (-(S.card : ℝ) / (Fintype.card Λ : ℝ)) := by
        have h1 : 1 - 1 / (Fintype.card Λ : ℝ) ≤ Real.exp (-(1 / (Fintype.card Λ : ℝ))) := by
          have := Real.add_one_le_exp (-(1 / (Fintype.card Λ : ℝ)))
          linarith
        calc (1 - 1 / (Fintype.card Λ : ℝ)) ^ S.card
            ≤ (Real.exp (-(1 / (Fintype.card Λ : ℝ)))) ^ S.card :=
              pow_le_pow_left₀ (by linarith) h1 S.card
          _ = Real.exp ((S.card : ℝ) * -(1 / (Fintype.card Λ : ℝ))) := by
              rw [← Real.exp_nat_mul]
          _ = Real.exp (-(S.card : ℝ) / (Fintype.card Λ : ℝ)) := by ring_nf
      refine hstep1.trans ?_
      have hexp_le : Real.exp (-(S.card : ℝ) / (Fintype.card Λ : ℝ)) ≤ Real.exp (Real.log ε) := by
        apply Real.exp_le_exp.mpr
        rw [hScard]
        have hlog_ge : Real.log ((1 : ℝ) / ε) ≤ r / (Fintype.card Λ : ℝ) := by
          rw [le_div_iff₀ (by positivity)]
          have hlog_nn : 0 ≤ Real.log ((1 : ℝ) / ε) :=
            Real.log_nonneg (by rw [one_le_div hε0]; linarith)
          have hr1 : 1 * (Fintype.card Λ : ℝ) * Real.log ((1 : ℝ) / ε) ≤ r := by
            calc 1 * (Fintype.card Λ : ℝ) * Real.log ((1 : ℝ) / ε)
                ≤ max K₀ 1 * (Fintype.card Λ : ℝ) * Real.log ((1 : ℝ) / ε) := by
                  gcongr
              _ ≤ r := by simpa using hr
          linarith
        have hlog_neg : Real.log ((1 : ℝ) / ε) = -Real.log ε := by
          rw [one_div, Real.log_inv]
        rw [hlog_neg] at hlog_ge
        have hX_div : r / (Fintype.card Λ : ℝ) ≤ (X.card : ℝ) / (Fintype.card Λ : ℝ) :=
          div_le_div_of_nonneg_right hX_ge_r (by positivity)
        rw [neg_div]
        linarith
      rwa [Real.exp_log hε0] at hexp_le
    · -- Main case `N ≥ 2`: apply Lemma 13 directly to `componentListFamily X`.
      have hN2 : 2 ≤ N := by omega
      have hsp : SetFamily.IsSpread r (componentListFamily X) :=
        (claim_14_minEntropy_iff_spread X r).mp hME
      have hne : (componentListFamily X).Nonempty := hX.image componentList
      have hsub : ∀ S ∈ componentListFamily X, S ⊆ (Finset.univ : Finset (Fin N × Fin m)) :=
        fun _ _ ↦ Finset.subset_univ _
      have hcard : ∀ S ∈ componentListFamily X, S.card ≤ N := by
        intro S hS
        obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
        rw [card_componentList]
      have hr' : K₀ * (1 / (1 / (Fintype.card Λ : ℝ))) * Real.log ((N : ℝ) / ε) ≤ r := by
        rw [one_div_one_div]
        have hlog_nn : 0 ≤ Real.log ((N : ℝ) / ε) :=
          Real.log_nonneg (by
            rw [one_le_div hε0]
            have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
            linarith)
        calc K₀ * (Fintype.card Λ : ℝ) * Real.log ((N : ℝ) / ε)
            ≤ max K₀ 1 * (Fintype.card Λ : ℝ) * Real.log ((N : ℝ) / ε) := by gcongr
          _ ≤ r := hr
      exact hspread Finset.univ (componentListFamily X) N hne hsub hcard hN2 hp0 hp1 hε0 hε1 hr' hsp
  have hcontr : (Y.card : ℝ) ≤ ε * (Fintype.card Λ : ℝ) ^ (m * N) := by
    calc (Y.card : ℝ)
        ≤ (Fintype.card Λ : ℝ) ^ (m * N) *
            SetFamily.bernoulliMissProb (Finset.univ : Finset (Fin N × Fin m))
              (1 / (Fintype.card Λ : ℝ)) (componentListFamily X) := hY_le_miss
      _ ≤ (Fintype.card Λ : ℝ) ^ (m * N) * ε :=
          mul_le_mul_of_nonneg_left hmiss_le (by positivity)
      _ = ε * (Fintype.card Λ : ℝ) ^ (m * N) := mul_comm _ _
  linarith

/-! ### 5. Claim 17: Union Bound on Error Column Density -/

/-- Number of pairs `(I, α)` with `I ⊆ Fin n`, `|I| ≤ w`, and `α : I → Fin m` is at most
`(m * n) ^ (2 * w)` whenever `1 ≤ w` and `2 ≤ m * n`. -/
theorem card_partial_alice_le {n m w : ℕ} (hw : 1 ≤ w) (hmn : 2 ≤ m * n) :
    (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
      m ^ I.card : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ (2 * w) := by
  have hsum :
      (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w), m ^ I.card) =
        ∑ i ∈ Finset.range (w + 1), n.choose i * m ^ i := by
    have hpart :
        (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w) =
          (Finset.range (w + 1)).biUnion fun i ↦
            (Finset.univ : Finset (Fin n)).powersetCard i := by
      ext I
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
      constructor
      · intro h; exact ⟨I.card, Nat.lt_succ_of_le h, rfl⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hpart, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcongr : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard i, m ^ I.card =
          ∑ _I ∈ (Finset.univ : Finset (Fin n)).powersetCard i, m ^ i :=
        Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_powersetCard.mp hI).2]
      rw [hcongr, Finset.sum_const, Finset.card_powersetCard, Finset.card_fin, smul_eq_mul]
    · intro i _ j _ hij
      exact Finset.disjoint_left.mpr fun I hIi hIj ↦
        hij ((Finset.mem_powersetCard.mp hIi).2.symm.trans (Finset.mem_powersetCard.mp hIj).2)
  have hchoose_le : ∀ i : ℕ, n.choose i ≤ n ^ i := fun i ↦ by
    calc n.choose i = n.descFactorial i / i.factorial :=
          Nat.choose_eq_descFactorial_div_factorial n i
      _ ≤ n.descFactorial i := Nat.div_le_self _ _
      _ ≤ n ^ i := Nat.descFactorial_le_pow n i
  have hgeom : ∀ k : ℕ, ∑ i ∈ Finset.range (k + 1), (m * n) ^ i ≤ (m * n) ^ (k + 1) := by
    intro k
    induction k with
    | zero => simp; omega
    | succ k ih =>
      rw [Finset.sum_range_succ]
      calc (∑ i ∈ Finset.range (k + 1), (m * n) ^ i) + (m * n) ^ (k + 1)
          ≤ (m * n) ^ (k + 1) + (m * n) ^ (k + 1) := Nat.add_le_add_right ih _
        _ = 2 * (m * n) ^ (k + 1) := by ring
        _ ≤ (m * n) * (m * n) ^ (k + 1) := Nat.mul_le_mul_right _ hmn
        _ = (m * n) ^ (k + 1 + 1) := (pow_succ' (m * n) (k + 1)).symm
  have hnat :
      ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w), m ^ I.card ≤
        (m * n) ^ (2 * w) := by
    rw [hsum]
    calc ∑ i ∈ Finset.range (w + 1), n.choose i * m ^ i
        ≤ ∑ i ∈ Finset.range (w + 1), n ^ i * m ^ i :=
          Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_right _ (hchoose_le i)
      _ = ∑ i ∈ Finset.range (w + 1), (m * n) ^ i := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [mul_pow, mul_comm]
      _ ≤ (m * n) ^ (w + 1) := hgeom w
      _ ≤ (m * n) ^ (2 * w) := Nat.pow_le_pow_right (by omega) (by omega)
  exact_mod_cast hnat

/-- **Claim 17**: Consider a collection of subsets `E(I, α, β) ⊆ Ω` indexed by subsets `I ⊆ Fin n`
with `|I| ≤ w`, `α : I → Fin m`, and `β : I → Λ` (with `|Λ| ≤ m * n`, `1 ≤ w`, `2 ≤ m * n`). If
every set has density at most `((m * n : ℝ) ^ (-(4 * w : ℤ)))` in `Ω`, then the union of all sets
has density at most `((m * n : ℝ) ^ (-(w : ℤ)))` in `Ω`. -/
theorem claim_17_error_column_density {n m w : ℕ} {Λ Ω : Type*}
    [Fintype Λ] [Fintype Ω] [DecidableEq Ω]
    (hw : 1 ≤ w) (hmn : 2 ≤ m * n) (hΛ : Fintype.card Λ ≤ m * n) (hΩ : 0 < Fintype.card Ω)
    (E : (I : Finset (Fin n)) → (I → Fin m) → (I → Λ) → Finset Ω)
    (hdens : ∀ I : Finset (Fin n), I.card ≤ w → ∀ α : I → Fin m, ∀ β : I → Λ,
      ((E I α β).card : ℝ) / Fintype.card Ω ≤ ((m * n : ℕ) : ℝ) ^ (-(4 * w : ℤ))) :
    ((((Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w)).biUnion fun I ↦
        (Finset.univ : Finset (I → Fin m)).biUnion fun α ↦
          (Finset.univ : Finset (I → Λ)).biUnion fun β ↦ E I α β).card : ℝ) /
      Fintype.card Ω ≤ ((m * n : ℕ) : ℝ) ^ (-(w : ℤ)) := by
  classical
  have hΩpos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr hΩ
  have hmn_pos : (0 : ℝ) < ((m * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m * n)
  have hE_le : ∀ I : Finset (Fin n), I.card ≤ w → ∀ α : I → Fin m, ∀ β : I → Λ,
      ((E I α β).card : ℝ) ≤ ((m * n : ℕ) : ℝ) ^ (-(4 * w : ℤ)) * Fintype.card Ω := by
    intro I hI α β
    exact (div_le_iff₀ hΩpos).mp (hdens I hI α β)
  rw [div_le_iff₀ hΩpos]
  have hbi1 :
      ((((Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w)).biUnion fun I ↦
          (Finset.univ : Finset (I → Fin m)).biUnion fun α ↦
            (Finset.univ : Finset (I → Λ)).biUnion fun β ↦ E I α β).card : ℝ) ≤
        ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
          ∑ α : I → Fin m, ∑ β : I → Λ, ((E I α β).card : ℝ) := by
    have hnat :
        (((Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w)).biUnion fun I ↦
            (Finset.univ : Finset (I → Fin m)).biUnion fun α ↦
              (Finset.univ : Finset (I → Λ)).biUnion fun β ↦ E I α β).card ≤
          ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
            ∑ α : I → Fin m, ∑ β : I → Λ, (E I α β).card := by
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun I _ ↦ ?_)
      refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun α _ ↦ ?_)
      exact Finset.card_biUnion_le
    exact_mod_cast hnat
  refine hbi1.trans ?_
  calc ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
        ∑ α : I → Fin m, ∑ β : I → Λ, ((E I α β).card : ℝ)
      ≤ ∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
        ∑ _α : I → Fin m, ∑ _β : I → Λ,
          (((m * n : ℕ) : ℝ) ^ (-(4 * w : ℤ)) * Fintype.card Ω) := by
        refine Finset.sum_le_sum fun I hI ↦ Finset.sum_le_sum fun α _ ↦ Finset.sum_le_sum fun β _ ↦
          hE_le I (Finset.mem_filter.mp hI).2 α β
    _ = (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
          ((m ^ I.card : ℕ) : ℝ) * ((Fintype.card Λ ^ I.card : ℕ) : ℝ)) *
        (((m * n : ℕ) : ℝ) ^ (-(4 * w : ℤ)) * Fintype.card Ω) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ ↦ ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
          Fintype.card_fin, nsmul_eq_mul]
        ring
    _ ≤ (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
          ((m ^ I.card : ℕ) : ℝ) * (((m * n : ℕ) : ℝ) ^ w)) *
        (((m * n : ℕ) : ℝ) ^ (-(4 * w : ℤ)) * Fintype.card Ω) := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun I hI ↦ ?_) (by positivity)
        have hIw : I.card ≤ w := (Finset.mem_filter.mp hI).2
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have h1 : Fintype.card Λ ^ I.card ≤ (m * n) ^ w :=
          (Nat.pow_le_pow_left hΛ I.card).trans (Nat.pow_le_pow_right (by omega) hIw)
        exact_mod_cast h1
    _ = (∑ I ∈ (Finset.univ : Finset (Fin n)).powerset.filter (fun I ↦ I.card ≤ w),
          (m ^ I.card : ℝ)) * (((m * n : ℕ) : ℝ) ^ w *
          (((m * n : ℕ) : ℝ) ^ (-(4 * w : ℤ)) * Fintype.card Ω)) := by
        rw [← Finset.sum_mul]; push_cast; ring
    _ ≤ (((m * n : ℕ) : ℝ) ^ (2 * w)) * (((m * n : ℕ) : ℝ) ^ w *
          (((m * n : ℕ) : ℝ) ^ (-(4 * w : ℤ)) * Fintype.card Ω)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        simpa using card_partial_alice_le (n := n) (m := m) hw hmn
    _ = ((m * n : ℕ) : ℝ) ^ (-(w : ℤ)) * Fintype.card Ω := by
        have hpow : ((m * n : ℕ) : ℝ) ^ (2 * w) *
            (((m * n : ℕ) : ℝ) ^ w * ((m * n : ℕ) : ℝ) ^ (-(4 * w : ℤ))) =
            ((m * n : ℕ) : ℝ) ^ (-(w : ℤ)) := by
          rw [← zpow_natCast ((m * n : ℕ) : ℝ) (2 * w), ← zpow_natCast ((m * n : ℕ) : ℝ) w,
            ← zpow_add₀ hmn_pos.ne', ← zpow_add₀ hmn_pos.ne']
          congr 1
          omega
        linarith [congrArg (· * (Fintype.card Ω : ℝ)) hpow]

end Papers.lipics_ccc_2025_36
