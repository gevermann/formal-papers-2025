module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditi Laddha, Madhusudhan Reddy Pittu, "An
   Algorithmic Upper Bound for Permanents via a Permanental Schur Inequality", arXiv:2509.08121
   (v1), https://arxiv.org/abs/2509.08121. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_08121.CycleDecomposition

import PaperLib.LinearAlgebra.Permanent.BlockDiagonal
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Cycle-Cover Bounds for Cleared Schur Ratios

This module formalizes the inductive cycle-cover bound (`alphaPivotCoeff_le_beta_bound`), the
even- and odd-degree coefficient sums (`sum_alphaPivotCoeff_filter_even_le`,
`sum_alphaPivotCoeff_filter_odd_le`), and the cleared Schur-ratio full-cycle upper bound
(`cycleSum_schurRatio_le`) forming the combinatorial core of `\label{lem:cycles_bound}` in Aditi
Laddha and Madhusudhan Reddy Pittu, *"An Algorithmic Upper Bound for Permanents via a Permanental
Schur Inequality"* (`arXiv:2509.08121v1`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `alphaPivotCoeff_le_beta_bound`: recursive cycle-cover upper bound on `alphaPivotCoeff M ℓ`
  for `2 ≤ ℓ` in terms of `betaPivotCoeff` on `{s : S // s ≠ i₀}`.
* `sum_alphaPivotCoeff_filter_even_le`, `sum_alphaPivotCoeff_filter_odd_le`: even- and
  odd-degree polynomial sum bounds matching the cleared Schur permanent.
* `cycleSum_schurRatio_le`: combined cleared Schur-ratio upper bound with factor `C_even + C_odd`.

## Source correspondence

Corresponds to the recursive cycle-cover bound and even/odd summation step of
`\label{lem:cycles_bound}` in `main.tex` (lines 914–979).
(In the proof of `\label{lem:cycles_bound}`, `main.tex:882` displays `(k - ℓ + 1)`
instead of `(k - ℓ)` as the exponent of `b_{t,t}`, whereas `|S \ {t+k}| = k - 1` gives true
exponent `(k - 1) - ℓ + 1 = k - ℓ`, matching `main.tex:969, 975`; `permanent_schurCleared_S0_eq`
proves the exact exponent `k - ℓ` internally.)
-/

public section

namespace Papers.arxiv_2509_08121

open Equiv Finset
open scoped Matrix

section InductiveBound

private def insertPivot {S : Type*} [DecidableEq S] (i₀ : S) (Y : Finset {s : S // s ≠ i₀}) :
    Finset S :=
  insert i₀ (Y.map ⟨Subtype.val, Subtype.val_injective⟩)

private lemma permanent_insertPivot_eq {S : Type*} [DecidableEq S]
    (i₀ : S) (M : Matrix (Option S) (Option S) ℝ) (Y : Finset {s : S // s ≠ i₀}) :
    let S₀ := {s : S // s ≠ i₀}
    let M_S0 : Matrix (Option S₀) (Option S₀) ℝ :=
      M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)
    (M.submatrix (Option.map (fun x : {x : insertPivot i₀ Y // x.1 ≠ i₀} ↦ x.1.1))
        (Option.map (fun x : {x : insertPivot i₀ Y // x.1 ≠ i₀} ↦ x.1.1))).permanent =
      M none none * betaPivotCoeff
        (M_S0.submatrix (Option.map (Subtype.val : Y → S₀)) (Option.map Subtype.val)) 0 +
      betaPivotCoeff
        (M_S0.submatrix (Option.map (Subtype.val : Y → S₀)) (Option.map Subtype.val)) 1 := by
  intro S₀ M_S0
  let e₁ : Y ≃ {x : insertPivot i₀ Y // x.1 ≠ i₀} :=
    { toFun := fun ⟨y, hy⟩ ↦
        ⟨⟨y.1, Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨y, hy, rfl⟩)⟩, y.2⟩
      invFun := fun ⟨⟨s, hs⟩, hne⟩ ↦ ⟨⟨s, hne⟩, by
        rcases Finset.mem_insert.mp hs with rfl | hmap
        · exact absurd rfl hne
        · rcases Finset.mem_map.mp hmap with ⟨y, hy, hy'⟩
          change y.1 = s at hy'; exact (Subtype.ext hy' : y = ⟨s, hne⟩) ▸ hy⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  have hpe : (M.submatrix (Option.map (fun x : {x : insertPivot i₀ Y // x.1 ≠ i₀} ↦ x.1.1))
        (Option.map (fun x : {x : insertPivot i₀ Y // x.1 ≠ i₀} ↦ x.1.1))).permanent =
      (M_S0.submatrix (Option.map (Subtype.val : Y → S₀)) (Option.map Subtype.val)).permanent := by
    rw [← Matrix.permanent_submatrix_equiv_block_diagonal
      (Equiv.optionCongr e₁) (Equiv.optionCongr e₁) _]
    congr 1; ext o₁ o₂; cases o₁ <;> cases o₂ <;> rfl
  rw [hpe, permanent_option_split]; rfl

private lemma compl_insertPivot_sum_eq {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (M : Matrix (Option S) (Option S) ℝ) (Y : Finset {s : S // s ≠ i₀}) (k : ℕ) :
    let S₀ := {s : S // s ≠ i₀}
    let M_S0 : Matrix (Option S₀) (Option S₀) ℝ :=
      M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)
    ∑ g ∈ Finset.univ.filter (fun g : {s : S // s ∉ insertPivot i₀ Y} →
          Option {s : S // s ∉ insertPivot i₀ Y} ↦
          IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k),
        cycleCoverWeight (M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g =
      ∑ g ∈ Finset.univ.filter (fun g : {y : S₀ // y ∉ Y} → Option {y : S₀ // y ∉ Y} ↦
          IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = k),
        cycleCoverWeight (M_S0.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g := by
  intro S₀ M_S0
  let e₂ : {y : S₀ // y ∉ Y} ≃ {s : S // s ∉ insertPivot i₀ Y} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, fun hm ↦ by
        rcases Finset.mem_insert.mp hm with heq | hmap
        · exact y.2 heq
        · rcases Finset.mem_map.mp hmap with ⟨y', hy', hy'eq⟩
          change y'.1 = y.1 at hy'eq; exact hy (Subtype.ext hy'eq ▸ hy')⟩
      invFun := fun ⟨s, hs⟩ ↦
        have hne : s ≠ i₀ := fun heq ↦ hs (by subst heq; exact Finset.mem_insert_self _ _)
        ⟨⟨s, hne⟩, fun hy ↦
          hs (Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨s, hne⟩, hy, rfl⟩))⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [← sum_cycleCover_eq_equiv
    (M.submatrix (Option.map (Subtype.val : {s : S // s ∉ insertPivot i₀ Y} → S))
      (Option.map Subtype.val)) e₂ k]
  refine Finset.sum_congr rfl fun g _ ↦ ?_
  congr 1; ext o₁ o₂; cases o₁ <;> cases o₂ <;> rfl

private lemma sum_filter_proper_insertPivot {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (F : Finset S → ℝ) (hU : F (insertPivot i₀ Finset.univ) = 0) :
    ∑ X ∈ Finset.univ.filter (fun X : Finset S ↦ i₀ ∈ X ∧ X.card < Fintype.card S), F X =
      ∑ Y : Finset {s : S // s ≠ i₀}, F (insertPivot i₀ Y) := by
  let S₀ := {s : S // s ≠ i₀}
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (Finset.univ : Finset S₀)),
    hU, zero_add]
  refine Finset.sum_bij (fun X _ ↦ Finset.univ.filter fun y : S₀ ↦ y.1 ∈ X) ?_ ?_ ?_ ?_
  · intro X hXm
    rw [Finset.mem_erase]; refine ⟨fun hEq ↦ ?_, Finset.mem_univ _⟩
    have hsub : Finset.univ ⊆ X := fun s _ ↦ by
      by_cases hsi : s = i₀
      · subst hsi; exact (Finset.mem_filter.mp hXm).2.1
      · have hy : (⟨s, hsi⟩ : S₀) ∈ Finset.univ.filter (fun y : S₀ ↦ y.1 ∈ X) := by
          rw [hEq]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp hy).2
    have hcard := Finset.card_le_card hsub; rw [Finset.card_univ] at hcard
    have hlt := (Finset.mem_filter.mp hXm).2.2; omega
  · intro X₁ h₁ X₂ h₂ h; ext s
    by_cases hsi : s = i₀
    · subst hsi; simp [(Finset.mem_filter.mp h₁).2.1, (Finset.mem_filter.mp h₂).2.1]
    · simpa using congrArg (fun Y : Finset S₀ ↦ (⟨s, hsi⟩ : S₀) ∈ Y) h
  · intro Y hY
    have hlt : (insertPivot i₀ Y).card < Fintype.card S := by
      obtain ⟨y₀, hy₀⟩ : ∃ y : S₀, y ∉ Y := by
        by_contra hall; push Not at hall
        exact (Finset.mem_erase.mp hY).1 (Finset.eq_univ_iff_forall.mpr hall)
      exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun hEq ↦ by
        rcases Finset.mem_insert.mp (hEq ▸ Finset.mem_univ y₀.1) with heq | hmap
        · exact y₀.2 heq
        · rcases Finset.mem_map.mp hmap with ⟨y', hy', hy'eq⟩
          change y'.1 = y₀.1 at hy'eq; exact hy₀ (Subtype.ext hy'eq ▸ hy'))
    refine ⟨insertPivot i₀ Y,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_insert_self _ _, hlt⟩, ?_⟩
    ext ⟨s, hs⟩; simp [insertPivot, hs]
  · intro X hXm
    have hphi : insertPivot i₀ (Finset.univ.filter fun y : S₀ ↦ y.1 ∈ X) = X := by
      ext s; by_cases hsi : s = i₀
      · subst hsi; simp [insertPivot, (Finset.mem_filter.mp hXm).2.1]
      · simp [insertPivot, hsi]
    rw [hphi]

private lemma sum_beta_glue_split {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (M : Matrix (Option S) (Option S) ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    let S₀ := {s : S // s ≠ i₀}
    let M_S0 : Matrix (Option S₀) (Option S₀) ℝ :=
      M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)
    ∑ Y : Finset S₀,
      (M.submatrix (Option.map (fun x : {x : insertPivot i₀ Y // x.1 ≠ i₀} ↦ x.1.1))
          (Option.map (fun x : {x : insertPivot i₀ Y // x.1 ≠ i₀} ↦ x.1.1))).permanent *
      (∑ g ∈ Finset.univ.filter (fun g : {s : S // s ∉ insertPivot i₀ Y} →
            Option {s : S // s ∉ insertPivot i₀ Y} ↦
            IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1),
          cycleCoverWeight (M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g) =
      M none none * ∑ h ∈ Finset.univ.filter (fun h : S₀ → Option S₀ ↦
          IsCycleCover h ∧ (inNone h).card = ℓ - 1), cycleCoverWeight M_S0 h +
      (ℓ : ℝ) * ∑ h ∈ Finset.univ.filter (fun h : S₀ → Option S₀ ↦
          IsCycleCover h ∧ (inNone h).card = ℓ), cycleCoverWeight M_S0 h := by
  intro S₀ M_S0
  have hterm : ∀ Y : Finset S₀,
      (M.submatrix (Option.map (fun x : {x : insertPivot i₀ Y // x.1 ≠ i₀} ↦ x.1.1))
          (Option.map (fun x : {x : insertPivot i₀ Y // x.1 ≠ i₀} ↦ x.1.1))).permanent *
      (∑ g ∈ Finset.univ.filter (fun g : {s : S // s ∉ insertPivot i₀ Y} →
            Option {s : S // s ∉ insertPivot i₀ Y} ↦
            IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1),
          cycleCoverWeight (M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g) =
      M none none *
        ((∑ f ∈ Finset.univ.filter (fun f : Y → Option Y ↦ IsCycleCover f ∧ (inNone f).card = 0),
            cycleCoverWeight
              (M_S0.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) f) *
         (∑ g ∈ Finset.univ.filter (fun g : {y : S₀ // y ∉ Y} → Option {y : S₀ // y ∉ Y} ↦
            IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1),
            cycleCoverWeight
              (M_S0.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g)) +
        ((∑ f ∈ Finset.univ.filter (fun f : Y → Option Y ↦ IsCycleCover f ∧ (inNone f).card = 1),
            cycleCoverWeight
              (M_S0.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) f) *
         (∑ g ∈ Finset.univ.filter (fun g : {y : S₀ // y ∉ Y} → Option {y : S₀ // y ∉ Y} ↦
            IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1),
            cycleCoverWeight
              (M_S0.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g)) := by
    intro Y
    rw [permanent_insertPivot_eq i₀ M Y, compl_insertPivot_sum_eq i₀ M Y (ℓ - 1),
      betaPivotCoeff_eq_factorial_sum, betaPivotCoeff_eq_factorial_sum,
      Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, one_mul]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  congr 1
  · rw [← Finset.mul_sum]
    simpa [Nat.choose_zero_right] using
      congrArg (M none none * ·) (sum_cycleCover_glue M_S0 0 (ℓ - 1))
  · have hg := sum_cycleCover_glue M_S0 1 (ℓ - 1)
    have hadd : 1 + (ℓ - 1) = ℓ := by omega
    rwa [hadd, Nat.choose_one_right] at hg

/-- Inductive cycle-cover upper bound on `alphaPivotCoeff M ℓ` for `2 ≤ ℓ`. -/
theorem alphaPivotCoeff_le_beta_bound {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (M : Matrix (Option S) (Option S) ℝ) (hM : ∀ x y, 0 ≤ M x y)
    (C : ℝ) {ℓ : ℕ} (hℓ : 2 ≤ ℓ)
    (hX : ∀ X : Finset S, i₀ ∈ X → X.card < Fintype.card S →
      cycleSum (M.submatrix (Option.map Subtype.val : Option X → Option S)
        (Option.map Subtype.val)) ≤
        C * (M.submatrix (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))
          (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))).permanent) :
    alphaPivotCoeff M ℓ ≤
      C * (M none none * betaPivotCoeff
        (M.submatrix (Option.map (Subtype.val : {s : S // s ≠ i₀} → S))
          (Option.map Subtype.val)) (ℓ - 1) +
        betaPivotCoeff
          (M.submatrix (Option.map (Subtype.val : {s : S // s ≠ i₀} → S))
            (Option.map Subtype.val)) ℓ) := by
  let S₀ := {s : S // s ≠ i₀}
  let M_S0 : Matrix (Option S₀) (Option S₀) ℝ :=
    M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)
  let gSum : (X : Finset S) → ℝ := fun X ↦
    ∑ g ∈ Finset.univ.filter (fun g : {s : S // s ∉ X} → Option {s : S // s ∉ X} ↦
        IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1),
      cycleCoverWeight (M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)) g
  let permX : (X : Finset S) → ℝ := fun X ↦
    (M.submatrix (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))
      (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))).permanent
  have h1 : alphaPivotCoeff M ℓ = (Nat.factorial (ℓ - 1) : ℝ) *
      ∑ X ∈ Finset.univ.filter (fun X : Finset S ↦ i₀ ∈ X ∧ X.card < Fintype.card S),
        cycleSum (M.submatrix (Option.map Subtype.val : Option X → Option S)
          (Option.map Subtype.val)) * gSum X := by
    rw [alphaPivotCoeff_eq_factorial_sum M (by omega), sum_cycleCover_eq_split M i₀ hℓ]
    congr 1; refine Finset.sum_congr rfl fun X hXm ↦ ?_
    have : Nonempty X := ⟨⟨i₀, (Finset.mem_filter.mp hXm).2.1⟩⟩
    have hcc := alphaPivotCoeff_eq_factorial_sum
      (M.submatrix (Option.map Subtype.val : Option X → Option S) (Option.map Subtype.val)) le_rfl
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, one_mul, alphaPivotCoeff_one] at hcc
    rw [← hcc]
  have h2 : ∑ X ∈ Finset.univ.filter (fun X : Finset S ↦ i₀ ∈ X ∧ X.card < Fintype.card S),
        cycleSum (M.submatrix (Option.map Subtype.val : Option X → Option S)
          (Option.map Subtype.val)) * gSum X ≤
      C * ∑ X ∈ Finset.univ.filter (fun X : Finset S ↦ i₀ ∈ X ∧ X.card < Fintype.card S),
        permX X * gSum X := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun X hXm ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (hX X (Finset.mem_filter.mp hXm).2.1 (Finset.mem_filter.mp hXm).2.2)
      (Finset.sum_nonneg fun g _ ↦ cycleCoverWeight_nonneg (fun _ _ ↦ hM _ _) g)
  have hemp : permX (insertPivot i₀ Finset.univ) * gSum (insertPivot i₀ Finset.univ) = 0 := by
    have hf : (Finset.univ.filter (fun g : {s : S // s ∉ insertPivot i₀ Finset.univ} →
        Option {s : S // s ∉ insertPivot i₀ Finset.univ} ↦
        IsCycleCover g ∧ NoPureCycles g ∧ (inNone g).card = ℓ - 1)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro g _ hc
      have h0 : Fintype.card {s : S // s ∉ insertPivot i₀ Finset.univ} = 0 := by
        rw [Fintype.card_eq_zero_iff]; refine ⟨fun ⟨s, hs⟩ ↦ hs ?_⟩
        by_cases hsi : s = i₀
        · subst hsi; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨⟨s, hsi⟩, Finset.mem_univ _, rfl⟩)
      have hle := Finset.card_le_univ (inNone g); omega
    simp [gSum, hf]
  have h3 := sum_filter_proper_insertPivot i₀ (fun X ↦ permX X * gSum X) hemp
  have hsplit := sum_beta_glue_split i₀ M hℓ
  calc
    alphaPivotCoeff M ℓ
        ≤ (Nat.factorial (ℓ - 1) : ℝ) * (C * (M none none *
            ∑ h ∈ Finset.univ.filter (fun h : S₀ → Option S₀ ↦
              IsCycleCover h ∧ (inNone h).card = ℓ - 1), cycleCoverWeight M_S0 h +
            (ℓ : ℝ) * ∑ h ∈ Finset.univ.filter (fun h : S₀ → Option S₀ ↦
              IsCycleCover h ∧ (inNone h).card = ℓ), cycleCoverWeight M_S0 h)) := by
          rw [h1]
          exact mul_le_mul_of_nonneg_left (h2.trans (by rw [h3, hsplit])) (Nat.cast_nonneg _)
    _ = C * (M none none * betaPivotCoeff M_S0 (ℓ - 1) + betaPivotCoeff M_S0 ℓ) := by
          rw [betaPivotCoeff_eq_factorial_sum M_S0 (ℓ - 1), betaPivotCoeff_eq_factorial_sum M_S0 ℓ]
          have hfac : (Nat.factorial (ℓ - 1) : ℝ) * (ℓ : ℝ) = (Nat.factorial ℓ : ℝ) := by
            exact_mod_cast (show Nat.factorial (ℓ - 1) * ℓ = Nat.factorial ℓ by
              cases ℓ with | zero => omega | succ k => simp [Nat.factorial_succ, mul_comm])
          set A := ∑ h ∈ Finset.univ.filter (fun h : S₀ → Option S₀ ↦
            IsCycleCover h ∧ (inNone h).card = ℓ - 1), cycleCoverWeight M_S0 h
          set B := ∑ h ∈ Finset.univ.filter (fun h : S₀ → Option S₀ ↦
            IsCycleCover h ∧ (inNone h).card = ℓ), cycleCoverWeight M_S0 h
          set b := M none none
          calc
            (Nat.factorial (ℓ - 1) : ℝ) * (C * (b * A + (ℓ : ℝ) * B))
                = C * (b * ((Nat.factorial (ℓ - 1) : ℝ) * A) +
                    ((Nat.factorial (ℓ - 1) : ℝ) * (ℓ : ℝ)) * B) := by ring
            _ = C * (b * ((Nat.factorial (ℓ - 1) : ℝ) * A) + (Nat.factorial ℓ : ℝ) * B) := by
                rw [hfac]

private lemma permanent_schurCleared_S0_eq {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (M : Matrix (Option S) (Option S) ℝ) :
    M none none * (Matrix.of fun i j : {s : S // s ≠ i₀} ↦
      M none none * M (some i.1) (some j.1) + M (some i.1) none * M none (some j.1)).permanent =
    ∑ m ∈ Finset.range (Fintype.card S + 1),
      betaPivotCoeff (M.submatrix (Option.map (Subtype.val : {s : S // s ≠ i₀} → S))
        (Option.map Subtype.val)) m * M none none ^ (Fintype.card S - m) := by
  let S₀ := {s : S // s ≠ i₀}
  let M_S0 : Matrix (Option S₀) (Option S₀) ℝ :=
    M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)
  have hcard : Fintype.card S₀ + 1 = Fintype.card S := by
    let he : Option S₀ ≃ S :=
      { toFun := Option.elim' i₀ Subtype.val
        invFun := fun s ↦ if hs : s = i₀ then none else some ⟨s, hs⟩
        left_inv := fun o ↦ by cases o with | none => simp | some s => simp [s.2]
        right_inv := fun s ↦ by by_cases hs : s = i₀ <;> simp [hs] }
    simpa using Fintype.card_congr he
  have hperm := permanent_schurCleared_eq_sum_beta M_S0
  change M_S0 none none * (Matrix.of fun i j : S₀ ↦
    M_S0 none none * M_S0 (some i) (some j) + M_S0 (some i) none * M_S0 none (some j)).permanent = _
  rw [hperm, Finset.sum_range_succ _ (Fintype.card S),
    betaPivotCoeff_eq_zero_of_lt M_S0 (by omega), zero_mul, add_zero, hcard]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hlt : m < Fintype.card S := Finset.mem_range.mp hm
  have hexp : Fintype.card S₀ - m + 1 = Fintype.card S - m := by omega
  rw [hexp]; rfl

/-- Even-degree `alphaPivotCoeff` bound in the cleared Schur-ratio induction. -/
theorem sum_alphaPivotCoeff_filter_even_le {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (M : Matrix (Option S) (Option S) ℝ) (hM : ∀ x y, 0 ≤ M x y)
    {C_even : ℝ} (hC : 0 ≤ C_even)
    (h0 : cycleSum (M.submatrix some some) ≤
      C_even * (M.submatrix (some ∘ (Subtype.val : {s : S // s ≠ i₀} → S))
        (some ∘ Subtype.val)).permanent)
    (h2 : ∀ X : Finset S, i₀ ∈ X → X.card < Fintype.card S →
      cycleSum (M.submatrix (Option.map Subtype.val : Option X → Option S)
        (Option.map Subtype.val)) ≤
        C_even * (M.submatrix (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))
          (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))).permanent) :
    ∑ ℓ ∈ (Finset.range (Fintype.card S + 1)).filter Even,
        alphaPivotCoeff M ℓ * M none none ^ (Fintype.card S - ℓ) ≤
      C_even * (M none none * (Matrix.of fun i j : {s : S // s ≠ i₀} ↦
        M none none * M (some i.1) (some j.1) +
          M (some i.1) none * M none (some j.1)).permanent) := by
  let S₀ := {s : S // s ≠ i₀}
  let M_S0 : Matrix (Option S₀) (Option S₀) ℝ :=
    M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)
  let k := Fintype.card S
  let f : ℕ → ℝ := fun m ↦ betaPivotCoeff M_S0 m * M none none ^ (k - m)
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦
    mul_nonneg (betaPivotCoeff_nonneg (fun _ _ ↦ hM _ _) m) (pow_nonneg (hM none none) _)
  let E := (Finset.range (k + 1)).filter Even
  let O := (Finset.range (k + 1)).filter Odd
  have h0_mem : 0 ∈ E := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos k), ⟨0, rfl⟩⟩
  have hstep : ∑ ℓ ∈ E, alphaPivotCoeff M ℓ * M none none ^ (k - ℓ) ≤
      C_even * (f 0 + ∑ ℓ ∈ E.erase 0, (f (ℓ - 1) + f ℓ)) := by
    rw [← Finset.add_sum_erase E _ h0_mem, mul_add]
    refine add_le_add ?_ ?_
    · dsimp only [f]; rw [alphaPivotCoeff_zero, betaPivotCoeff_zero, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right h0 (pow_nonneg (hM none none) _)
    · rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
      have hℓ_ne := (Finset.mem_erase.mp hℓ).1
      have hℓ_m := Finset.mem_filter.mp (Finset.mem_erase.mp hℓ).2
      have hℓ_le : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ_m.1)
      have hℓ2 : 2 ≤ ℓ := by rcases hℓ_m.2 with ⟨t, ht⟩; omega
      have hpow : M none none * M none none ^ (k - ℓ) = M none none ^ (k - (ℓ - 1)) := by
        rw [show k - (ℓ - 1) = (k - ℓ) + 1 by omega, pow_succ']
      calc
        alphaPivotCoeff M ℓ * M none none ^ (k - ℓ)
            ≤ C_even * (M none none * betaPivotCoeff M_S0 (ℓ - 1) + betaPivotCoeff M_S0 ℓ) *
                M none none ^ (k - ℓ) :=
              mul_le_mul_of_nonneg_right (alphaPivotCoeff_le_beta_bound i₀ M hM C_even hℓ2 h2)
                (pow_nonneg (hM none none) _)
        _ = C_even * (betaPivotCoeff M_S0 (ℓ - 1) * (M none none * M none none ^ (k - ℓ)) +
                betaPivotCoeff M_S0 ℓ * M none none ^ (k - ℓ)) := by ring
        _ = C_even * (f (ℓ - 1) + f ℓ) := by rw [hpow]
  have hodd_le : ∑ ℓ ∈ E.erase 0, f (ℓ - 1) ≤ ∑ m ∈ O, f m := by
    rw [← Finset.sum_image (fun ℓ₁ h₁ ℓ₂ h₂ h ↦ by
      have := (Finset.mem_erase.mp h₁).1; have := (Finset.mem_erase.mp h₂).1; omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ hf_nn m)
    rcases Finset.mem_image.mp hm with ⟨ℓ, hℓ, rfl⟩
    have hne := (Finset.mem_erase.mp hℓ).1
    have hlm := Finset.mem_filter.mp (Finset.mem_erase.mp hℓ).2
    have hlt := Finset.mem_range.mp hlm.1
    rcases hlm.2 with ⟨t, ht⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨t - 1, by omega⟩⟩
  have hfull : f 0 + ∑ ℓ ∈ E.erase 0, (f (ℓ - 1) + f ℓ) ≤ ∑ m ∈ Finset.range (k + 1), f m := by
    rw [Finset.sum_add_distrib]
    have heven := Finset.add_sum_erase E f h0_mem
    have hsplit : ∑ ℓ ∈ E, f ℓ + ∑ m ∈ O, f m = ∑ m ∈ Finset.range (k + 1), f m := by
      rw [show O = (Finset.range (k + 1)).filter (fun n ↦ ¬ Even n) by
        ext n; simp [O, Nat.not_even_iff_odd]]
      exact Finset.sum_filter_add_sum_filter_not _ Even f
    linarith
  exact hstep.trans ((mul_le_mul_of_nonneg_left hfull hC).trans (by
    rw [permanent_schurCleared_S0_eq i₀ M]))

/-- Odd-degree `alphaPivotCoeff` bound in the cleared Schur-ratio induction. -/
theorem sum_alphaPivotCoeff_filter_odd_le {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (M : Matrix (Option S) (Option S) ℝ) (hM : ∀ x y, 0 ≤ M x y)
    {C_odd : ℝ} (hC : 0 ≤ C_odd)
    (h1 : cycleSum M ≤
      C_odd * (M.submatrix (Option.map (Subtype.val : {s : S // s ≠ i₀} → S))
        (Option.map Subtype.val)).permanent)
    (h2 : ∀ X : Finset S, i₀ ∈ X → X.card < Fintype.card S →
      cycleSum (M.submatrix (Option.map Subtype.val : Option X → Option S)
        (Option.map Subtype.val)) ≤
        C_odd * (M.submatrix (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))
          (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))).permanent) :
    ∑ ℓ ∈ (Finset.range (Fintype.card S + 1)).filter Odd,
        alphaPivotCoeff M ℓ * M none none ^ (Fintype.card S - ℓ) ≤
      C_odd * (M none none * (Matrix.of fun i j : {s : S // s ≠ i₀} ↦
        M none none * M (some i.1) (some j.1) +
          M (some i.1) none * M none (some j.1)).permanent) := by
  have : Nonempty S := ⟨i₀⟩
  let S₀ := {s : S // s ≠ i₀}
  let M_S0 : Matrix (Option S₀) (Option S₀) ℝ :=
    M.submatrix (Option.map Subtype.val) (Option.map Subtype.val)
  let k := Fintype.card S
  let f : ℕ → ℝ := fun m ↦ betaPivotCoeff M_S0 m * M none none ^ (k - m)
  have hf_nn : ∀ m, 0 ≤ f m := fun m ↦
    mul_nonneg (betaPivotCoeff_nonneg (fun _ _ ↦ hM _ _) m) (pow_nonneg (hM none none) _)
  let E := (Finset.range (k + 1)).filter Even
  let O := (Finset.range (k + 1)).filter Odd
  have hstep : ∑ ℓ ∈ O, alphaPivotCoeff M ℓ * M none none ^ (k - ℓ) ≤
      C_odd * ∑ ℓ ∈ O, (f (ℓ - 1) + f ℓ) := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun ℓ hℓ ↦ ?_
    have hlm := Finset.mem_filter.mp hℓ
    have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hlm.1)
    have hpos : 1 ≤ ℓ := Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at hlm
    have hpow : M none none * M none none ^ (k - ℓ) = M none none ^ (k - (ℓ - 1)) := by
      rw [show k - (ℓ - 1) = (k - ℓ) + 1 by omega, pow_succ']
    have hbd : alphaPivotCoeff M ℓ ≤
        C_odd * (M none none * betaPivotCoeff M_S0 (ℓ - 1) + betaPivotCoeff M_S0 ℓ) := by
      by_cases hℓ1 : ℓ = 1
      · subst hℓ1
        change alphaPivotCoeff M 1 ≤
          C_odd * (M_S0 none none * betaPivotCoeff M_S0 0 + betaPivotCoeff M_S0 1)
        rw [alphaPivotCoeff_one, ← permanent_option_split M_S0]; exact h1
      · exact alphaPivotCoeff_le_beta_bound i₀ M hM C_odd (by omega) h2
    calc
      alphaPivotCoeff M ℓ * M none none ^ (k - ℓ)
          ≤ C_odd * (M none none * betaPivotCoeff M_S0 (ℓ - 1) + betaPivotCoeff M_S0 ℓ) *
              M none none ^ (k - ℓ) := mul_le_mul_of_nonneg_right hbd (pow_nonneg (hM none none) _)
      _ = C_odd * (betaPivotCoeff M_S0 (ℓ - 1) * (M none none * M none none ^ (k - ℓ)) +
              betaPivotCoeff M_S0 ℓ * M none none ^ (k - ℓ)) := by ring
      _ = C_odd * (f (ℓ - 1) + f ℓ) := by rw [hpow]
  have heven_le : ∑ ℓ ∈ O, f (ℓ - 1) ≤ ∑ m ∈ E, f m := by
    rw [← Finset.sum_image (fun ℓ₁ h₁ ℓ₂ h₂ h ↦ by
      have : ℓ₁ ≠ 0 := fun h0 ↦ by simp [O, h0] at h₁
      have : ℓ₂ ≠ 0 := fun h0 ↦ by simp [O, h0] at h₂
      omega)]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ ?_) (fun m _ _ ↦ hf_nn m)
    rcases Finset.mem_image.mp hm with ⟨ℓ, hℓ, rfl⟩
    have hlm := Finset.mem_filter.mp hℓ
    have hlt := Finset.mem_range.mp hlm.1
    rcases hlm.2 with ⟨t, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ⟨t, by omega⟩⟩
  have hfull : ∑ ℓ ∈ O, (f (ℓ - 1) + f ℓ) ≤ ∑ m ∈ Finset.range (k + 1), f m := by
    rw [Finset.sum_add_distrib]
    have hsplit : ∑ m ∈ E, f m + ∑ ℓ ∈ O, f ℓ = ∑ m ∈ Finset.range (k + 1), f m := by
      rw [show O = (Finset.range (k + 1)).filter (fun n ↦ ¬ Even n) by
        ext n; simp [O, Nat.not_even_iff_odd]]
      exact Finset.sum_filter_add_sum_filter_not _ Even f
    linarith
  exact hstep.trans ((mul_le_mul_of_nonneg_left hfull hC).trans (by
    rw [permanent_schurCleared_S0_eq i₀ M]))

/-- Cleared Schur-ratio upper bound combining the even- and odd-degree cycle-cover bounds. -/
theorem cycleSum_schurRatio_le {S : Type*} [Fintype S] [DecidableEq S]
    (i₀ : S) (M : Matrix (Option S) (Option S) ℝ) (hM : ∀ x y, 0 ≤ M x y)
    {C_even C_odd : ℝ} (hC_even : 0 ≤ C_even) (hC_odd : 0 ≤ C_odd)
    (h0 : cycleSum (M.submatrix some some) ≤
      C_even * (M.submatrix (some ∘ (Subtype.val : {s : S // s ≠ i₀} → S))
        (some ∘ Subtype.val)).permanent)
    (h1 : cycleSum M ≤
      C_odd * (M.submatrix (Option.map (Subtype.val : {s : S // s ≠ i₀} → S))
        (Option.map Subtype.val)).permanent)
    (h2e : ∀ X : Finset S, i₀ ∈ X → X.card < Fintype.card S →
      cycleSum (M.submatrix (Option.map Subtype.val : Option X → Option S)
        (Option.map Subtype.val)) ≤
        C_even * (M.submatrix (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))
          (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))).permanent)
    (h2o : ∀ X : Finset S, i₀ ∈ X → X.card < Fintype.card S →
      cycleSum (M.submatrix (Option.map Subtype.val : Option X → Option S)
        (Option.map Subtype.val)) ≤
        C_odd * (M.submatrix (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))
          (Option.map (fun x : {x : X // x.1 ≠ i₀} ↦ x.1.1))).permanent) :
    ∑ σ ∈ Finset.univ.filter Equiv.Perm.IsFullCycle,
        ∏ i : S, (M none none * M (some i) (some (σ i)) +
          M (some i) none * M none (some (σ i))) ≤
      (C_even + C_odd) * (M none none * (Matrix.of fun i j : {s : S // s ≠ i₀} ↦
        M none none * M (some i.1) (some j.1) +
          M (some i.1) none * M none (some j.1)).permanent) := by
  rw [cycleSum_schurCleared_eq_sum_alpha]
  have hsplit : ∑ ℓ ∈ Finset.range (Fintype.card S + 1),
      alphaPivotCoeff M ℓ * M none none ^ (Fintype.card S - ℓ) =
      (∑ ℓ ∈ (Finset.range (Fintype.card S + 1)).filter Even,
        alphaPivotCoeff M ℓ * M none none ^ (Fintype.card S - ℓ)) +
      (∑ ℓ ∈ (Finset.range (Fintype.card S + 1)).filter Odd,
        alphaPivotCoeff M ℓ * M none none ^ (Fintype.card S - ℓ)) := by
    rw [show (Finset.range (Fintype.card S + 1)).filter Odd =
        (Finset.range (Fintype.card S + 1)).filter (fun n ↦ ¬ Even n) by
      ext n; simp [Nat.not_even_iff_odd]]
    exact (Finset.sum_filter_add_sum_filter_not _ Even _).symm
  rw [hsplit, add_mul]
  exact add_le_add (sum_alphaPivotCoeff_filter_even_le i₀ M hM hC_even h0 h2e)
    (sum_alphaPivotCoeff_filter_odd_le i₀ M hM hC_odd h1 h2o)

end InductiveBound

end Papers.arxiv_2509_08121
