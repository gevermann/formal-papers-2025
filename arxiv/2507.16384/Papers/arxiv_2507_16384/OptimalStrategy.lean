module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Sturma, Michèle Wigger, "Typicality
   with Feedback", arXiv:2507.16384 (v1), https://arxiv.org/abs/2507.16384v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_16384.TreeOptimality

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Dominance of `optimalStrategy` on Well-Ordered Trees and Lemma 2

Formalization of Stage 2 of the tree-based optimality proof and Lemma 2
from Section 2.1.1 of *Typicality with Feedback* (`arXiv:2507.16384v1`).

## Main declarations

- `treeSuccessProb_le_optimalStrategy_of_isWellOrdered`: Stage 2 dominance of `optimalStrategy` on
  any well-ordered tree via minimal exit cylinders.
- `optimalStrategy_maximizes_feedbackExceedProb`: Lemma 2, proving that
  `optimalStrategy W a a' b μ n` (`a' ≠ a`) maximizes `feedbackExceedProb W a b μ h` over all
  causal feedback strategies `h`.

## Source correspondence

In `main.tex` (`arXiv:2507.16384v1`):
- Stage 2 (`main.tex:320-331`): `treeSuccessProb_le_optimalStrategy_of_isWellOrdered`.
- Lemma `\label{lem:optimal}` (`main.tex:199-206`):
  `optimalStrategy_maximizes_feedbackExceedProb`.
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory

namespace Papers.arxiv_2507_16384

/-! ### Stage 2: dominance of `optimalStrategy` on well-ordered trees (`lem:optimal`) -/

section Stage2

variable {X Y : Type*}

private def rawPrefixScore [DecidableEq Y] (W : DiscreteChannel X Y) (a : X) (b : Y)
    {k : ℕ} (p : Fin k → Y) : ℝ :=
  ∑ i : Fin k, ((if p i = b then (1 : ℝ) else 0) - (W a b).toReal)

private lemma sum_feedbackOutputPMF_cylinder [Fintype Y] [DecidableEq Y] (W : DiscreteChannel X Y)
    {n : ℕ} (h : FeedbackStrategy X Y n) :
    ∀ (m : ℕ) (k : ℕ) (hk : k + m = n) (p : Fin k → Y),
      (∑ y : Fin n → Y,
        if ∀ j : Fin k, y ⟨j.1, j.2.trans_le (by omega)⟩ = p j then
          (feedbackOutputPMF W h y).toReal
        else 0) =
      ∏ j : Fin k, (W (prefixInputs h (by omega) p j) (p j)).toReal
  | 0, k, hk, p => by
    subst hk
    have huniq : ∀ y : Fin k → Y, (∀ j : Fin k, y j = p j) ↔ y = p :=
      fun y ↦ ⟨fun h ↦ funext h, fun h ↦ h ▸ fun _ ↦ rfl⟩
    simp [huniq, strategyInputs_def, prefixInputs_def]
  | m + 1, k, hk, p => by
    have hk1 : k + 1 ≤ n := by omega
    have hpart : ∀ y : Fin n → Y,
        (if ∀ j : Fin k, y ⟨j.1, j.2.trans_le (by omega)⟩ = p j then
          (feedbackOutputPMF W h y).toReal else 0) =
        ∑ x : Y,
          if ∀ j : Fin (k + 1), y ⟨j.1, j.2.trans_le hk1⟩ = Fin.snoc (α := fun _ ↦ Y) p x j then
            (feedbackOutputPMF W h y).toReal else 0 := fun y ↦ by
      by_cases hp : ∀ j : Fin k, y ⟨j.1, j.2.trans_le (by omega)⟩ = p j
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hp)]
        let x₀ : Y := y ⟨k, hk1⟩
        have huniq : ∀ x : Y,
            (∀ j : Fin (k + 1), y ⟨j.1, j.2.trans_le hk1⟩ = Fin.snoc (α := fun _ ↦ Y) p x j) ↔
              x = x₀ := fun x ↦ by
          constructor
          · intro hall
            have hlast := hall (Fin.last k)
            rw [Fin.snoc_last] at hlast
            exact hlast.symm
          · intro hx
            subst hx
            intro j
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp j.isLt) with hlt | heq
            · have hj : j = (⟨j.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
              rw [hj, Fin.snoc_castSucc]
              exact hp ⟨j.1, hlt⟩
            · have hj : j = Fin.last k := Fin.ext heq
              rw [hj, Fin.snoc_last]
              rfl
        simp_rw [huniq]
        rw [Finset.sum_ite_eq' Finset.univ x₀,
          ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ x₀))]
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hp h)]
        refine (Finset.sum_eq_zero fun x _ ↦ ?_).symm
        exact ite_eq_right_iff.mpr fun hall ↦ False.elim (hp fun j ↦ by
          have hcast := hall j.castSucc
          rw [Fin.snoc_castSucc] at hcast
          exact hcast)
    simp_rw [hpart]
    rw [Finset.sum_comm]
    have hstep : ∀ x : Y,
        (∑ y : Fin n → Y,
          if ∀ j : Fin (k + 1), y ⟨j.1, j.2.trans_le hk1⟩ = Fin.snoc (α := fun _ ↦ Y) p x j then
            (feedbackOutputPMF W h y).toReal else 0) =
        (∏ j : Fin k, (W (prefixInputs h (by omega) p j) (p j)).toReal) *
          (W (h ⟨k, hk1⟩ p) x).toReal := fun x ↦ by
      rw [sum_feedbackOutputPMF_cylinder W h m (k + 1) (by omega) (Fin.snoc (α := fun _ ↦ Y) p x),
        Fin.prod_univ_castSucc]
      congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        rw [prefixInputs_castSucc, Fin.init_snoc, Fin.snoc_castSucc]
      · rw [prefixInputs_last, Fin.init_snoc, Fin.snoc_last]
    simp_rw [hstep, ← Finset.mul_sum, PMF.sum_toReal_eq_one, mul_one]

private def IsMinimalExit [DecidableEq Y] (W : DiscreteChannel X Y) (a : X) (b : Y)
    (μ : ℝ) (n : ℕ) (k : Fin (n + 1)) (p : Fin k.1 → Y) : Prop :=
  (n : ℝ) * μ < |rawPrefixScore W a b p| ∧
    ∀ (j : ℕ) (hj : j < k.1),
      |rawPrefixScore W a b (fun i : Fin j ↦ p ⟨i.1, i.2.trans hj⟩)| ≤ (n : ℝ) * μ

private lemma treeScore_exceed_implies_prefix [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} {a : X} (b : Y) (μ : ℝ) {T : LabeledTree X Y n}
    (hwo : IsWellOrdered a T) {y : Fin n → Y}
    (hgt : |treeScore W a b T y| > (n : ℝ) * μ) :
    ∃ (k : ℕ) (hk : k ≤ n),
      |rawPrefixScore W a b (fun i : Fin k ↦ y ⟨i.1, i.2.trans_le hk⟩)| > (n : ℝ) * μ := by
  by_cases hall : ∀ i : Fin n, treeLeafInputs T y i = a
  · refine ⟨n, le_rfl, ?_⟩
    have hsc : treeScore W a b T y = rawPrefixScore W a b y := by
      rw [treeScore_def, rawPrefixScore]
      exact Finset.sum_congr rfl fun i _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (hall i))
    rwa [← hsc]
  · push Not at hall
    let S : Finset (Fin n) := Finset.univ.filter fun i ↦ treeLeafInputs T y i ≠ a
    obtain ⟨i₀, hi₀⟩ := hall
    have hS_ne : S.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
    let m₀ := S.min' hS_ne
    have hm₀_ne : treeLeafInputs T y m₀ ≠ a :=
      (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
    have hbefore : ∀ i : Fin n, i.1 < m₀.1 → treeLeafInputs T y i = a := fun i hilt ↦ by
      by_contra hne
      exact not_lt.mpr (Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)) hilt
    have hafter : ∀ i : Fin n, m₀.1 ≤ i.1 → treeLeafInputs T y i ≠ a := fun i hge ha_i ↦
      hm₀_ne (by rw [treeLeafInputs_def] at ha_i ⊢; exact hwo.label_ancestor hge ha_i)
    refine ⟨m₀.1, m₀.isLt.le, ?_⟩
    have hsc : treeScore W a b T y =
        rawPrefixScore W a b (fun i : Fin m₀.1 ↦ y ⟨i.1, i.2.trans m₀.isLt⟩) := by
      rw [treeScore_def, rawPrefixScore,
        ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < m₀.1)]
      have hzero :
          (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ ¬ i.1 < m₀.1,
            if treeLeafInputs T y i = a then
              ((if y i = b then (1 : ℝ) else 0) - (W a b).toReal) else 0) = 0 :=
        Finset.sum_eq_zero fun i hi ↦
          ite_eq_right_iff.mpr fun h ↦
            False.elim (hafter i (not_lt.mp (Finset.mem_filter.mp hi).2) h)
      rw [hzero, add_zero]
      refine Finset.sum_bij (fun i hi ↦ (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m₀.1))
        ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin m₀.1 → ℕ) h)
      · intro j _
        refine ⟨⟨j.1, j.isLt.trans m₀.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩, Fin.ext rfl⟩
      · intro i hi
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hbefore i (Finset.mem_filter.mp hi).2))]
    rwa [← hsc]

private lemma isWellOrdered_all_a_before_minimalExit [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} {a : X} (b : Y) (μ : ℝ) {T : LabeledTree X Y n}
    (hwo : IsWellOrdered a T) {k : Fin (n + 1)} {p : Fin k.1 → Y}
    (hmin : IsMinimalExit W a b μ n k p) {y₀ : Fin n → Y}
    (hext₀ : ∀ j : Fin k.1, y₀ ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ k.isLt)⟩ = p j)
    (hgt₀ : |treeScore W a b T y₀| > (n : ℝ) * μ) {i : Fin n} (hilt : i.1 < k.1) :
    T.label i (fun j : Fin i.1 ↦ p ⟨j.1, j.2.trans hilt⟩) = a := by
  have heq_pre : (fun j : Fin i.1 ↦ p ⟨j.1, j.2.trans hilt⟩) =
      (fun j : Fin i.1 ↦ y₀ ⟨j.1, j.2.trans i.isLt⟩) :=
    funext fun j ↦ (hext₀ ⟨j.1, j.2.trans hilt⟩).symm
  rw [heq_pre]
  change treeLeafInputs T y₀ i = a
  by_contra hne
  let S : Finset (Fin n) := Finset.univ.filter fun j ↦ treeLeafInputs T y₀ j ≠ a
  have hS_ne : S.Nonempty := ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
  let m₀ := S.min' hS_ne
  have hm₀_ne : treeLeafInputs T y₀ m₀ ≠ a :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS_ne)).2
  have hm₀_le_i : m₀.1 ≤ i.1 :=
    Finset.min'_le S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
  have hbefore : ∀ j : Fin n, j.1 < m₀.1 → treeLeafInputs T y₀ j = a := fun j hjlt ↦ by
    by_contra hjne
    exact not_lt.mpr (Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne⟩)) hjlt
  have hafter : ∀ j : Fin n, m₀.1 ≤ j.1 → treeLeafInputs T y₀ j ≠ a := fun j hge ha_j ↦
    hm₀_ne (by rw [treeLeafInputs_def] at ha_j ⊢; exact hwo.label_ancestor hge ha_j)
  have hsc : treeScore W a b T y₀ =
      rawPrefixScore W a b (fun j : Fin m₀.1 ↦ p ⟨j.1, j.2.trans (hm₀_le_i.trans_lt hilt)⟩) := by
    rw [treeScore_def, rawPrefixScore,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.1 < m₀.1)]
    have hzero :
        (∑ j ∈ Finset.univ.filter fun j : Fin n ↦ ¬ j.1 < m₀.1,
          if treeLeafInputs T y₀ j = a then
            ((if y₀ j = b then (1 : ℝ) else 0) - (W a b).toReal) else 0) = 0 :=
      Finset.sum_eq_zero fun j hj ↦
        ite_eq_right_iff.mpr fun h ↦ False.elim (hafter j (not_lt.mp (Finset.mem_filter.mp hj).2) h)
    rw [hzero, add_zero]
    refine Finset.sum_bij (fun j hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin m₀.1))
      ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro _ _ _ _ h; exact Fin.ext (congrArg (Fin.val : Fin m₀.1 → ℕ) h)
    · intro r _
      refine ⟨⟨r.1, r.isLt.trans m₀.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.isLt⟩, Fin.ext rfl⟩
    · intro j hj
      have hjlt : j.1 < m₀.1 := (Finset.mem_filter.mp hj).2
      rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h (hbefore j hjlt)),
        hext₀ ⟨j.1, hjlt.trans (hm₀_le_i.trans_lt hilt)⟩]
  rw [hsc] at hgt₀
  exact not_le.mpr hgt₀ (hmin.2 m₀.1 (hm₀_le_i.trans_lt hilt))

private lemma optimalStrategy_all_a_before_minimalExit [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) {n : ℕ} {a a' : X} (ha' : a' ≠ a) (b : Y) (μ : ℝ)
    {k : Fin (n + 1)} {p : Fin k.1 → Y} (hmin : IsMinimalExit W a b μ n k p)
    {i : Fin n} (hilt : i.1 < k.1) :
    prefixInputs (optimalStrategy W a a' b μ n) (Nat.le_of_lt_succ k.isLt) p ⟨i.1, hilt⟩ = a := by
  have hk_pos : 0 < k.1 := Nat.zero_lt_of_lt hilt
  let k' := k.1 - 1
  have hk'_lt : k' < n := by have := Nat.le_of_lt_succ k.isLt; omega
  let p' : Fin k' → Y := fun j ↦ p ⟨j.1, by omega⟩
  have hstay : ∀ (j : ℕ) (hj : j ≤ k'),
      |∑ r : Fin j, ((if p' ⟨r.1, r.2.trans_le hj⟩ = b then (1 : ℝ) else 0) -
        (W a b).toReal)| ≤ (n : ℝ) * μ := fun j hj ↦ hmin.2 j (by omega)
  obtain ⟨hall_a, hsc_eq⟩ := prefixScore_optimalStrategy_of_all_le W ha' b μ hk'_lt.le p' hstay
  rcases Nat.lt_or_eq_of_le (Nat.lt_iff_le_pred hk_pos |>.mp hilt) with hlt' | heq'
  · exact hall_a ⟨i.1, hlt'⟩
  · have happ := optimalStrategy_apply W a a' b μ n ⟨k', hk'_lt⟩ p'
    have hscore_le :
        |prefixScore W a b (optimalStrategy W a a' b μ n) hk'_lt.le p'| ≤ (n : ℝ) * μ := by
      rw [hsc_eq]
      exact hmin.2 k' (by omega)
    rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hscore_le)] at happ
    have hi_last : (⟨i.1, hilt⟩ : Fin k.1) =
        (⟨k', by omega⟩ : Fin k.1) := Fin.ext heq'
    rw [hi_last, prefixInputs_def]
    exact happ

/-- **Stage 2 (`main.tex:320-331`)**: On every well-ordered tree `T`, `treeSuccessProb W a b μ T`
is bounded above by `feedbackExceedProb W a b μ (optimalStrategy W a a' b μ n)`. -/
theorem treeSuccessProb_le_optimalStrategy_of_isWellOrdered [Fintype Y] [DecidableEq X]
    [DecidableEq Y] (W : DiscreteChannel X Y) {n : ℕ} {a a' : X} (ha' : a' ≠ a) (b : Y)
    (μ : ℝ) {T : LabeledTree X Y n} (hwo : IsWellOrdered a T) :
    treeSuccessProb W a b μ T ≤
      feedbackExceedProb W a b μ (optimalStrategy W a a' b μ n) := by
  classical
  let hStar := optimalStrategy W a a' b μ n
  let P := Σ k : Fin (n + 1), (Fin k.1 → Y)
  have hex_unique : ∀ (y : Fin n → Y)
      (hex : ∃ (k : ℕ) (hk : k ≤ n),
        |rawPrefixScore W a b (fun i : Fin k ↦ y ⟨i.1, i.2.trans_le hk⟩)| > (n : ℝ) * μ),
      ∃! kp : P,
        IsMinimalExit W a b μ n kp.1 kp.2 ∧
          ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j := by
    intro y hex
    let m := Nat.find hex
    have hm_spec := Nat.find_spec hex
    let kp₀ : P := ⟨⟨m, Nat.lt_succ_of_le hm_spec.1⟩, fun j ↦ y ⟨j.1, j.2.trans_le hm_spec.1⟩⟩
    refine ⟨kp₀, ⟨⟨hm_spec.2, fun j hj ↦ ?_⟩, fun _ ↦ rfl⟩, ?_⟩
    · by_contra hgt
      push Not at hgt
      exact Nat.find_min hex hj ⟨hj.le.trans hm_spec.1, hgt⟩
    · rintro ⟨k, p⟩ ⟨hmin, hext⟩
      have heq_m : k.1 = m := by
        apply le_antisymm
        · by_contra hgt
          push Not at hgt
          have hle := hmin.2 m hgt
          have hpre_eq : (fun i : Fin m ↦ p ⟨i.1, i.2.trans hgt⟩) =
              (fun i : Fin m ↦ y ⟨i.1, i.2.trans_le hm_spec.1⟩) :=
            funext fun i ↦ (hext ⟨i.1, i.2.trans hgt⟩).symm
          rw [hpre_eq] at hle
          exact not_le.mpr hm_spec.2 hle
        · refine Nat.find_min' hex ⟨Nat.le_of_lt_succ k.isLt, ?_⟩
          have hpre_eq : (fun i : Fin k.1 ↦ y ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ k.isLt)⟩) = p :=
            funext hext
          rw [hpre_eq]
          exact hmin.1
      have hk_eq : k = kp₀.1 := Fin.ext heq_m
      subst hk_eq
      have hp_eq : p = kp₀.2 := funext fun j ↦ (hext j).symm
      subst hp_eq
      rfl
  let gT : (Fin n → Y) → ℝ := fun y ↦
    if |treeScore W a b T y| > (n : ℝ) * μ then treeWeight W T y else 0
  have hT_part : treeSuccessProb W a b μ T =
      ∑ kp : P, ∑ y : Fin n → Y,
        if IsMinimalExit W a b μ n kp.1 kp.2 ∧
            (∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) then
          gT y else 0 := by
    rw [treeSuccessProb_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hgt : |treeScore W a b T y| > (n : ℝ) * μ
    · obtain ⟨kp₀, hkp₀, huniq⟩ := hex_unique y (treeScore_exceed_implies_prefix W b μ hwo hgt)
      have hrew : ∀ kp : P,
          (if IsMinimalExit W a b μ n kp.1 kp.2 ∧
              (∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) then
            gT y else 0) =
          if kp = kp₀ then gT y else 0 := fun kp ↦ by
        by_cases hkp : kp = kp₀
        · subst hkp
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hkp₀),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        · have hnot : ¬ (IsMinimalExit W a b μ n kp.1 kp.2 ∧
              ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) :=
            fun h ↦ hkp (huniq kp h)
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hkp h)]
      rw [Finset.sum_congr rfl fun kp _ ↦ hrew kp, Finset.sum_ite_eq' Finset.univ kp₀,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ kp₀))]
    · dsimp [gT]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt h)]
      exact (Finset.sum_eq_zero fun kp _ ↦ by simp only [ite_self]).symm
  have hStar_ge :
      (∑ kp : P, ∑ y : Fin n → Y,
        if IsMinimalExit W a b μ n kp.1 kp.2 ∧
            (∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) then
          (feedbackOutputPMF W hStar y).toReal else 0) ≤
      feedbackExceedProb W a b μ hStar := by
    rw [feedbackExceedProb_def, Finset.sum_comm]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    by_cases hgt : |feedbackScore W a b hStar y| > (n : ℝ) * μ
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hgt)]
      have hex := (feedbackScore_optimalStrategy_exceed_iff W ha' b μ n y).mp hgt
      obtain ⟨kp₀, hkp₀, huniq⟩ := hex_unique y hex
      have hrew : ∀ kp : P,
          (if IsMinimalExit W a b μ n kp.1 kp.2 ∧
              (∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) then
            (feedbackOutputPMF W hStar y).toReal else 0) =
          if kp = kp₀ then (feedbackOutputPMF W hStar y).toReal else 0 := fun kp ↦ by
        by_cases hkp : kp = kp₀
        · subst hkp
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hkp₀),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        · have hnot : ¬ (IsMinimalExit W a b μ n kp.1 kp.2 ∧
              ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) :=
            fun h ↦ hkp (huniq kp h)
          rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hnot h),
            ite_eq_right_iff.mpr fun h ↦ False.elim (hkp h)]
      rw [Finset.sum_congr rfl fun kp _ ↦ hrew kp, Finset.sum_ite_eq' Finset.univ kp₀,
        ite_eq_left_iff.mpr fun h ↦ False.elim (h (Finset.mem_univ kp₀))]
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hgt h)]
      refine Finset.sum_nonpos fun kp _ ↦ ?_
      split_ifs with hcond
      · exfalso
        apply hgt
        refine (feedbackScore_optimalStrategy_exceed_iff W ha' b μ n y).mpr
          ⟨kp.1.1, Nat.le_of_lt_succ kp.1.isLt, ?_⟩
        have hpre_eq :
            (fun i : Fin kp.1.1 ↦ y ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩) = kp.2 :=
          funext hcond.2
        change |rawPrefixScore W a b
          (fun i : Fin kp.1.1 ↦ y ⟨i.1, i.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩)| > (n : ℝ) * μ
        rw [hpre_eq]
        exact hcond.1.1
      · exact le_rfl
  rw [hT_part]
  refine (Finset.sum_le_sum fun kp _ ↦ ?_).trans hStar_ge
  by_cases hmin : IsMinimalExit W a b μ n kp.1 kp.2
  · by_cases hex₀ : ∃ y₀ : Fin n → Y,
        (∀ j : Fin kp.1.1, y₀ ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) ∧
          |treeScore W a b T y₀| > (n : ℝ) * μ
    · obtain ⟨y₀, hext₀, hgt₀⟩ := hex₀
      have hrew_lhs : ∀ y : Fin n → Y,
          (if IsMinimalExit W a b μ n kp.1 kp.2 ∧
              (∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) then
            gT y else 0) ≤
          if ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j then
            (feedbackOutputPMF W (strategyTreeEquiv.symm T) y).toReal else 0 := fun y ↦ by
        by_cases hext :
            ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j
        · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hmin, hext⟩),
            ite_eq_left_iff.mpr fun h ↦ False.elim (h hext)]
          dsimp [gT]
          split_ifs
          · exact (treeWeight_eq_toReal_feedbackOutputPMF W T y).le
          · exact ENNReal.toReal_nonneg
        · simp [hext]
      have hrew_rhs : ∀ y : Fin n → Y,
          (if IsMinimalExit W a b μ n kp.1 kp.2 ∧
              (∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j) then
            (feedbackOutputPMF W hStar y).toReal else 0) =
          if ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j then
            (feedbackOutputPMF W hStar y).toReal else 0 := fun y ↦ by
        by_cases hext :
            ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j
        · simp [hmin, hext]
        · simp [hext]
      have hk_le := Nat.le_of_lt_succ kp.1.isLt
      calc
        (∑ y : Fin n → Y,
            if IsMinimalExit W a b μ n kp.1 kp.2 ∧
                (∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le hk_le⟩ = kp.2 j) then gT y else 0)
          ≤ ∑ y : Fin n → Y,
              if ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le hk_le⟩ = kp.2 j then
                (feedbackOutputPMF W (strategyTreeEquiv.symm T) y).toReal else 0 :=
            Finset.sum_le_sum fun y _ ↦ hrew_lhs y
        _ = ∏ j : Fin kp.1.1,
              (W (prefixInputs (strategyTreeEquiv.symm T) hk_le kp.2 j) (kp.2 j)).toReal :=
            sum_feedbackOutputPMF_cylinder W (strategyTreeEquiv.symm T)
              (n - kp.1.1) kp.1.1 (Nat.add_sub_of_le hk_le) kp.2
        _ = ∏ j : Fin kp.1.1, (W a (kp.2 j)).toReal :=
            Finset.prod_congr rfl fun j _ ↦ by
              rw [prefixInputs_def, strategyTreeEquiv_symm_apply,
                isWellOrdered_all_a_before_minimalExit W b μ hwo hmin hext₀ hgt₀ j.isLt]
        _ = ∏ j : Fin kp.1.1, (W (prefixInputs hStar hk_le kp.2 j) (kp.2 j)).toReal :=
            Finset.prod_congr rfl fun j _ ↦ by
              have hja : prefixInputs (optimalStrategy W a a' b μ n) hk_le kp.2 j = a :=
                optimalStrategy_all_a_before_minimalExit W ha' b μ hmin
                  (i := ⟨j.1, Nat.lt_of_lt_of_le j.isLt hk_le⟩) j.isLt
              change (W a (kp.2 j)).toReal =
                (W (prefixInputs (optimalStrategy W a a' b μ n) hk_le kp.2 j) (kp.2 j)).toReal
              rw [hja]
        _ = ∑ y : Fin n → Y,
              if ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le hk_le⟩ = kp.2 j then
                (feedbackOutputPMF W hStar y).toReal else 0 :=
            (sum_feedbackOutputPMF_cylinder W hStar
              (n - kp.1.1) kp.1.1 (Nat.add_sub_of_le hk_le) kp.2).symm
        _ = ∑ y : Fin n → Y,
              if IsMinimalExit W a b μ n kp.1 kp.2 ∧
                  (∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le hk_le⟩ = kp.2 j) then
                (feedbackOutputPMF W hStar y).toReal else 0 :=
            Finset.sum_congr rfl fun y _ ↦ (hrew_rhs y).symm
    · push Not at hex₀
      refine Finset.sum_le_sum fun y _ ↦ ?_
      by_cases hext : ∀ j : Fin kp.1.1, y ⟨j.1, j.2.trans_le (Nat.le_of_lt_succ kp.1.isLt)⟩ = kp.2 j
      · have hle_sc : |treeScore W a b T y| ≤ (n : ℝ) * μ := hex₀ y hext
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hmin, hext⟩),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hmin, hext⟩)]
        dsimp [gT]
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (not_lt.mpr hle_sc h)]
        exact ENNReal.toReal_nonneg
      · simp [hext]
  · simp [hmin]

/-- **Lemma 2 (`lem:optimal`, `main.tex:199-206`)**: Among all causal feedback strategies `h` of
blocklength `n`, `optimalStrategy W a a' b μ n` (`a' ≠ a`) maximizes the exceedance probability
`P(|S_n(h, a, b)| > n μ)`. -/
theorem optimalStrategy_maximizes_feedbackExceedProb [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (W : DiscreteChannel X Y) (a a' : X) (ha' : a' ≠ a) (b : Y) (μ : ℝ) (n : ℕ)
    (h : FeedbackStrategy X Y n) :
    feedbackExceedProb W a b μ h ≤
      feedbackExceedProb W a b μ (optimalStrategy W a a' b μ n) := by
  rw [← treeSuccessProb_strategyTreeEquiv]
  obtain ⟨T', hwo', hle⟩ := exists_isWellOrdered_treeSuccessProb_le W a b μ (strategyTreeEquiv h)
  exact hle.trans (treeSuccessProb_le_optimalStrategy_of_isWellOrdered W ha' b μ hwo')

end Stage2

end Papers.arxiv_2507_16384

end
