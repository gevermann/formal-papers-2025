/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Betken, Aljosa Marjanovic, Katharina
   Proksch, "Extending Characterizations of Multivariate Laws via Distance Distributions",
   arXiv:2511.04870, https://arxiv.org/abs/2511.04870. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04870.Canberra
public import Papers.arxiv_2511_04870.Entropic

import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Bray--Curtis Dissimilarity: Ricotta--Podani Decomposition, Ball Volumes, and Characterization

Formalization of Section 3, Example 4 (lines 779--793) and Section 2 /
Section 4 global ratio remarks (lines 546, 796) of `arXiv:2511.04870`, together with the
counterexample refuting the claim at line 792 that Bray--Curtis ball volumes on `ℝ^k_{>0}` (`k ≥ 2`)
share the Canberra asymptotic volume factor `∏ i, x_i`.

## Main declarations

- `Papers.«arxiv-2511.04870».brayCurtisDist`, `Papers.«arxiv-2511.04870».brayCurtisWeight`,
  `Papers.«arxiv-2511.04870».brayCurtisDelta`: Bray--Curtis dissimilarity, Ricotta--Podani weights,
  and true asymptotic volume ratio `((∑ i, x_i) / (∑ i, ξ_i)) ^ k`.
- `Papers.«arxiv-2511.04870».brayCurtisDist_isGenDist`,
  `Papers.«arxiv-2511.04870».brayCurtisDist_symm`,
  `Papers.«arxiv-2511.04870».measurable_brayCurtisDist`: generalized distance, symmetry, and
  measurability on `PosVec k`.
- `Papers.«arxiv-2511.04870».brayCurtisWeight_pos`,
  `Papers.«arxiv-2511.04870».brayCurtisWeight_lt_one`,
  `Papers.«arxiv-2511.04870».sum_brayCurtisWeight_eq_one`,
  `Papers.«arxiv-2511.04870».brayCurtisDist_eq_sum_brayCurtisWeight_mul_canberra1D`: Ricotta--Podani
  weighted Canberra representation.
- `Papers.«arxiv-2511.04870».hBall_brayCurtisDist_subset`,
  `Papers.«arxiv-2511.04870».pi_Ico_subset_hBall_brayCurtisDist`,
  `Papers.«arxiv-2511.04870».brayCurtisDist_hBallVolume_le`,
  `Papers.«arxiv-2511.04870».brayCurtisDist_hBallVolume_ge`: sharp global ball inclusions and
  volume bounds for `0 < t < 1`.
- `Papers.«arxiv-2511.04870».isVolumeRegular_brayCurtisDist`,
  `Papers.«arxiv-2511.04870».ae_isHLebesgueDiffAt_brayCurtisDist`,
  `Papers.«arxiv-2511.04870».brayCurtis_characterization`,
  `Papers.«arxiv-2511.04870».not_bddAbove_brayCurtisDelta`: volume regularity, a.e. Lebesgue
  differentiability for all `f ∈ L¹(posMeasure k)`, Theorem 3 characterization, and global
  unboundedness of `brayCurtisDelta`.
- `Papers.«arxiv-2511.04870».brayCurtis_not_volumeRegular_canberraDelta`: counterexample
  showing that for `2 ≤ k`, `brayCurtisDist k` is not volume-regular with `canberraDelta k`.

## Source correspondence

- `main.tex` (`arXiv:2511.04870`):
  - Section 2 (line 546) & Section 4 (line 796): `not_bddAbove_brayCurtisDelta`
  - Section 3, Example 4 (lines 778--793): Ricotta--Podani decomposition, ball volume bounds,
    `isVolumeRegular_brayCurtisDist`, `ae_isHLebesgueDiffAt_brayCurtisDist`,
    `brayCurtis_characterization`

## Formalization notes

One mathematical discrepancy in Section 3, Example 4 (line 792):
- Line 792 claims that because Bray--Curtis is a weighted Canberra distance with weights
  `0 < ω_i < 1`, Bray--Curtis balls satisfy the same asymptotics as the Canberra case. While the
  radius scaling `t^k` matches Canberra and the conditions of Theorem 3 hold, `ω_i` is not bounded
  away from `0` near coordinate axes, so for `k ≥ 2` the spatial volume factor is
  `(∑ i, x_i) ^ k` (`brayCurtisDelta`) rather than Canberra's `∏ i, x_i` (`canberraDelta`), and
  `IsVolumeRegular` with `canberraDelta` fails (`brayCurtis_not_volumeRegular_canberraDelta`).
-/

public section

open Filter Function MeasureTheory Metric ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_04870

section DefinitionsAndRicottaPodani

/-- Bray--Curtis dissimilarity on `PosVec k` (`ℝ^k_{>0}`, Section 3, Example 4). -/
@[expose] noncomputable def brayCurtisDist (k : ℕ) (x y : PosVec k) : ℝ :=
  if ∑ i : Fin k, (x.1 i + y.1 i) = 0 then 0
  else (∑ i : Fin k, |x.1 i - y.1 i|) / (∑ i : Fin k, (x.1 i + y.1 i))

/-- Definitional unfolding of `brayCurtisDist`. -/
theorem brayCurtisDist_def (k : ℕ) :
    brayCurtisDist k = fun x y : PosVec k ↦
      if ∑ i : Fin k, (x.1 i + y.1 i) = 0 then 0
      else (∑ i : Fin k, |x.1 i - y.1 i|) / (∑ i : Fin k, (x.1 i + y.1 i)) := rfl

/-- Evaluation of `brayCurtisDist`. -/
@[simp, grind =]
theorem brayCurtisDist_apply (k : ℕ) (x y : PosVec k) :
    brayCurtisDist k x y =
      if ∑ i : Fin k, (x.1 i + y.1 i) = 0 then 0
      else (∑ i : Fin k, |x.1 i - y.1 i|) / (∑ i : Fin k, (x.1 i + y.1 i)) := rfl

/-- Ricotta--Podani coordinate weights `ω_i(x, y) = (x_i + y_i) / ∑_j (x_j + y_j)`
(Section 3, Example 4, line 790). -/
@[expose] noncomputable def brayCurtisWeight (k : ℕ) (x y : PosVec k) (i : Fin k) : ℝ :=
  if ∑ j : Fin k, (x.1 j + y.1 j) = 0 then 0
  else (x.1 i + y.1 i) / (∑ j : Fin k, (x.1 j + y.1 j))

/-- Definitional unfolding of `brayCurtisWeight`. -/
theorem brayCurtisWeight_def (k : ℕ) :
    brayCurtisWeight k = fun (x y : PosVec k) (i : Fin k) ↦
      if ∑ j : Fin k, (x.1 j + y.1 j) = 0 then 0
      else (x.1 i + y.1 i) / (∑ j : Fin k, (x.1 j + y.1 j)) := rfl

/-- Evaluation of `brayCurtisWeight`. -/
@[simp, grind =]
theorem brayCurtisWeight_apply (k : ℕ) (x y : PosVec k) (i : Fin k) :
    brayCurtisWeight k x y i =
      if ∑ j : Fin k, (x.1 j + y.1 j) = 0 then 0
      else (x.1 i + y.1 i) / (∑ j : Fin k, (x.1 j + y.1 j)) := rfl

/-- True asymptotic ball-volume ratio `((∑ i, x_i) / (∑ i, y_i)) ^ k` for Bray--Curtis balls on
`PosVec k` (`1 ≤ k`). -/
@[expose] noncomputable def brayCurtisDelta (k : ℕ) (x y : PosVec k) : ℝ :=
  ((∑ i : Fin k, x.1 i) / (∑ i : Fin k, y.1 i)) ^ k

/-- Definitional unfolding of `brayCurtisDelta`. -/
theorem brayCurtisDelta_def (k : ℕ) :
    brayCurtisDelta k = fun x y : PosVec k ↦
      ((∑ i : Fin k, x.1 i) / (∑ i : Fin k, y.1 i)) ^ k := rfl

/-- Evaluation of `brayCurtisDelta`. -/
@[simp, grind =]
theorem brayCurtisDelta_apply (k : ℕ) (x y : PosVec k) :
    brayCurtisDelta k x y = ((∑ i : Fin k, x.1 i) / (∑ i : Fin k, y.1 i)) ^ k := rfl

private lemma sum_pos_posVec {k : ℕ} (hk : 1 ≤ k) (x : PosVec k) : 0 < ∑ i : Fin k, x.1 i :=
  Finset.sum_pos (fun i _ ↦ x.2 i) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

private lemma sum_add_posVec {k : ℕ} (hk : 1 ≤ k) (x y : PosVec k) :
    0 < ∑ i : Fin k, (x.1 i + y.1 i) :=
  Finset.sum_pos (fun i _ ↦ add_pos (x.2 i) (y.2 i)) ⟨⟨0, hk⟩, Finset.mem_univ _⟩

/-- Quotient formula for `brayCurtisDist` when `1 ≤ k`. -/
theorem brayCurtisDist_eq_of_one_le {k : ℕ} (hk : 1 ≤ k) (x y : PosVec k) :
    brayCurtisDist k x y = (∑ i : Fin k, |x.1 i - y.1 i|) / (∑ i : Fin k, (x.1 i + y.1 i)) := by
  rw [brayCurtisDist_apply, ite_eq_right (sum_add_posVec hk x y).ne']

/-- Quotient formula for `brayCurtisWeight` when `1 ≤ k`. -/
theorem brayCurtisWeight_eq_of_one_le {k : ℕ} (hk : 1 ≤ k) (x y : PosVec k) (i : Fin k) :
    brayCurtisWeight k x y i = (x.1 i + y.1 i) / (∑ j : Fin k, (x.1 j + y.1 j)) := by
  rw [brayCurtisWeight_apply, ite_eq_right (sum_add_posVec hk x y).ne']

/-- Nonnegativity of `brayCurtisDist k`. -/
theorem brayCurtisDist_nonneg (k : ℕ) (x y : PosVec k) : 0 ≤ brayCurtisDist k x y := by
  rw [brayCurtisDist_apply]; split_ifs
  · exact le_rfl
  · exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.sum_nonneg fun i _ ↦ add_nonneg (x.2 i).le (y.2 i).le)

/-- Strict upper bound `brayCurtisDist k x y < 1` on `PosVec k`. -/
theorem brayCurtisDist_lt_one (k : ℕ) (x y : PosVec k) : brayCurtisDist k x y < 1 := by
  by_cases hk0 : k = 0
  · subst hk0; simp [brayCurtisDist_apply]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [brayCurtisDist_eq_of_one_le hk]
    refine (div_lt_one (sum_add_posVec hk x y)).mpr ?_
    refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩ fun i _ ↦ ?_
    exact abs_sub_lt_iff.mpr ⟨by linarith [x.2 i, y.2 i], by linarith [x.2 i, y.2 i]⟩

/-- Identity of indiscernibles for `brayCurtisDist k` on `PosVec k`. -/
theorem brayCurtisDist_eq_zero_iff (k : ℕ) (x y : PosVec k) :
    brayCurtisDist k x y = 0 ↔ x = y := by
  by_cases hk0 : k = 0
  · subst hk0
    have hxy : x = y := Subtype.ext (funext fun i ↦ Fin.elim0 i)
    simp [brayCurtisDist_apply, hxy]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hden_pos : 0 < ∑ i : Fin k, (x.1 i + y.1 i) := sum_add_posVec hk x y
    rw [brayCurtisDist_eq_of_one_le hk, div_eq_zero_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
    rcases h with hsum | hzero
    · rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at hsum
      exact Subtype.ext (funext fun i ↦
        sub_eq_zero.mp (abs_eq_zero.mp (hsum i (Finset.mem_univ i))))
    · exact absurd hzero hden_pos.ne'

/-- `brayCurtisDist k` is a generalized distance function on `PosVec k`. -/
theorem brayCurtisDist_isGenDist (k : ℕ) : IsGenDist (brayCurtisDist k) :=
  ⟨brayCurtisDist_nonneg k, brayCurtisDist_eq_zero_iff k⟩

/-- Symmetry of `brayCurtisDist k`. -/
theorem brayCurtisDist_symm (k : ℕ) (x y : PosVec k) :
    brayCurtisDist k x y = brayCurtisDist k y x := by
  by_cases hk0 : k = 0
  · subst hk0; simp [brayCurtisDist_apply]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [brayCurtisDist_eq_of_one_le hk, brayCurtisDist_eq_of_one_le hk]
    congr 1
    · exact Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (x.1 i) (y.1 i)
    · exact Finset.sum_congr rfl fun i _ ↦ add_comm (x.1 i) (y.1 i)

private lemma continuous_sum_univ {α : Type*} [TopologicalSpace α] {k : ℕ}
    (g : Fin k → α → ℝ) (hg : ∀ i : Fin k, Continuous (g i)) :
    Continuous (fun a ↦ ∑ i : Fin k, g i a) := by
  induction k with
  | zero => simp [continuous_const]
  | succ n ih =>
    simp_rw [Fin.sum_univ_succ]
    exact (hg 0).add (ih (fun i ↦ g i.succ) fun i ↦ hg i.succ)

/-- Joint continuity of `brayCurtisDist k` on the positive orthant subtype
`{x : Fin k → ℝ // ∀ i : Fin k, 0 < x i}`. -/
theorem continuous_brayCurtisDist (k : ℕ) :
    Continuous (fun p : {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i} ×
        {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i} ↦
      brayCurtisDist k p.1 p.2) := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : (fun p : {x : Fin 0 → ℝ // ∀ i : Fin 0, 0 < x i} ×
        {x : Fin 0 → ℝ // ∀ i : Fin 0, 0 < x i} ↦ brayCurtisDist 0 p.1 p.2) = 0 := by
      funext ⟨x, y⟩
      let x' : PosVec 0 := x
      let y' : PosVec 0 := y
      change brayCurtisDist 0 x' y' = 0
      simp [brayCurtisDist_apply]
    rw [h0]; exact continuous_const
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hfun : (fun p : {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i} ×
          {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i} ↦ brayCurtisDist k p.1 p.2) =
        fun p ↦ (∑ i : Fin k, |p.1.1 i - p.2.1 i|) / ∑ i : Fin k, (p.1.1 i + p.2.1 i) :=
      funext fun p ↦ brayCurtisDist_eq_of_one_le hk p.1 p.2
    rw [hfun]
    have hnum : Continuous (fun p : {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i} ×
          {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i} ↦ ∑ i : Fin k, |p.1.1 i - p.2.1 i|) :=
      continuous_sum_univ _ fun i ↦
        (((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).sub
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))).abs
    have hden : Continuous (fun p : {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i} ×
          {x : Fin k → ℝ // ∀ i : Fin k, 0 < x i} ↦ ∑ i : Fin k, (p.1.1 i + p.2.1 i)) :=
      continuous_sum_univ _ fun i ↦
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).add
          ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
    exact hnum.div hden fun p ↦ (sum_add_posVec hk p.1 p.2).ne'

/-- Joint measurability of `brayCurtisDist k` on `PosVec k × PosVec k`. -/
theorem measurable_brayCurtisDist (k : ℕ) :
    Measurable (Function.uncurry (brayCurtisDist k)) := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : Function.uncurry (brayCurtisDist 0) = 0 := by
      ext ⟨x, y⟩; simp [brayCurtisDist_apply]
    rw [h0]; exact measurable_const
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    have hfun : Function.uncurry (brayCurtisDist k) = fun p : PosVec k × PosVec k ↦
        (∑ i : Fin k, |p.1.1 i - p.2.1 i|) / ∑ i : Fin k, (p.1.1 i + p.2.1 i) := by
      ext ⟨x, y⟩; exact brayCurtisDist_eq_of_one_le hk x y
    rw [hfun]
    have hval : Measurable (Subtype.val : PosVec k → Fin k → ℝ) :=
      (posVec_measurableEmbedding k).measurable
    have hnum : Measurable (fun p : PosVec k × PosVec k ↦ ∑ i : Fin k, |p.1.1 i - p.2.1 i|) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        continuous_abs.measurable.comp
          (((measurable_pi_apply i).comp (hval.comp measurable_fst)).sub
            ((measurable_pi_apply i).comp (hval.comp measurable_snd)))
    have hden : Measurable (fun p : PosVec k × PosVec k ↦ ∑ i : Fin k, (p.1.1 i + p.2.1 i)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp (hval.comp measurable_fst)).add
          ((measurable_pi_apply i).comp (hval.comp measurable_snd))
    exact hnum.div hden

/-- Ricotta--Podani weights are strictly positive (`0 < brayCurtisWeight k x y i`). -/
theorem brayCurtisWeight_pos (k : ℕ) (x y : PosVec k) (i : Fin k) :
    0 < brayCurtisWeight k x y i := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rw [brayCurtisWeight_eq_of_one_le hk]
  exact div_pos (add_pos (x.2 i) (y.2 i)) (sum_add_posVec hk x y)

/-- Ricotta--Podani weights are bounded above by `1`. -/
theorem brayCurtisWeight_le_one (k : ℕ) (x y : PosVec k) (i : Fin k) :
    brayCurtisWeight k x y i ≤ 1 := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  rw [brayCurtisWeight_eq_of_one_le hk]
  exact (div_le_one (sum_add_posVec hk x y)).mpr
    (Finset.single_le_sum (fun j _ ↦ (add_pos (x.2 j) (y.2 j)).le) (Finset.mem_univ i))

/-- For `2 ≤ k`, Ricotta--Podani weights satisfy `brayCurtisWeight k x y i < 1`. -/
theorem brayCurtisWeight_lt_one {k : ℕ} (hk : 2 ≤ k) (x y : PosVec k) (i : Fin k) :
    brayCurtisWeight k x y i < 1 := by
  have hk1 : 1 ≤ k := by omega
  rw [brayCurtisWeight_eq_of_one_le hk1]
  refine (div_lt_one (sum_add_posVec hk1 x y)).mpr ?_
  let j : Fin k := ⟨if i.1 = 0 then 1 else 0, by split_ifs <;> omega⟩
  have hj : j ≠ i := fun h ↦ by
    have hv := congrArg Fin.val h
    dsimp [j] at hv; split_ifs at hv <;> omega
  have hpair : (x.1 i + y.1 i) + (x.1 j + y.1 j) ≤ ∑ m : Fin k, (x.1 m + y.1 m) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin k))
      (fun m ↦ x.1 m + y.1 m) (Finset.mem_univ i)
    rw [← hsplit]
    have hle_j : x.1 j + y.1 j ≤ ∑ m ∈ Finset.univ.erase i, (x.1 m + y.1 m) :=
      Finset.single_le_sum (fun m _ ↦ (add_pos (x.2 m) (y.2 m)).le)
        (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    linarith
  linarith [add_pos (x.2 j) (y.2 j)]

/-- Continuity of the `i`-th Ricotta--Podani weight on the positive orthant subtype. -/
theorem continuous_brayCurtisWeight (k : ℕ) (i : Fin k) :
    Continuous (fun p : {x : Fin k → ℝ // ∀ j : Fin k, 0 < x j} ×
        {x : Fin k → ℝ // ∀ j : Fin k, 0 < x j} ↦
      brayCurtisWeight k p.1 p.2 i) := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)
  have hfun : (fun p : {x : Fin k → ℝ // ∀ j : Fin k, 0 < x j} ×
        {x : Fin k → ℝ // ∀ j : Fin k, 0 < x j} ↦ brayCurtisWeight k p.1 p.2 i) =
      fun p ↦ (p.1.1 i + p.2.1 i) / ∑ j : Fin k, (p.1.1 j + p.2.1 j) :=
    funext fun p ↦ brayCurtisWeight_eq_of_one_le hk p.1 p.2 i
  rw [hfun]
  have hnum : Continuous (fun p : {x : Fin k → ℝ // ∀ j : Fin k, 0 < x j} ×
        {x : Fin k → ℝ // ∀ j : Fin k, 0 < x j} ↦ p.1.1 i + p.2.1 i) :=
    ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).add
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  have hden : Continuous (fun p : {x : Fin k → ℝ // ∀ j : Fin k, 0 < x j} ×
        {x : Fin k → ℝ // ∀ j : Fin k, 0 < x j} ↦ ∑ j : Fin k, (p.1.1 j + p.2.1 j)) :=
    continuous_sum_univ _ fun j ↦
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).add
        ((continuous_apply j).comp (continuous_subtype_val.comp continuous_snd))
  exact hnum.div hden fun p ↦ (sum_add_posVec hk p.1 p.2).ne'

/-- For `1 ≤ k`, the Ricotta--Podani weights sum to `1`. -/
theorem sum_brayCurtisWeight_eq_one {k : ℕ} (hk : 1 ≤ k) (x y : PosVec k) :
    ∑ i : Fin k, brayCurtisWeight k x y i = 1 := by
  simp_rw [brayCurtisWeight_eq_of_one_le hk]
  rw [← Finset.sum_div, div_self (sum_add_posVec hk x y).ne']

/-- Ricotta--Podani decomposition (line 786): Bray--Curtis dissimilarity equals the
`brayCurtisWeight`-weighted sum of 1D Canberra distances. -/
theorem brayCurtisDist_eq_sum_brayCurtisWeight_mul_canberra1D (k : ℕ) (x y : PosVec k) :
    brayCurtisDist k x y = ∑ i : Fin k, brayCurtisWeight k x y i * canberra1D (x.1 i) (y.1 i) := by
  by_cases hk0 : k = 0
  · subst hk0; simp [brayCurtisDist_apply]
  · have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
    rw [brayCurtisDist_eq_of_one_le hk]
    have hterm : ∀ i : Fin k, brayCurtisWeight k x y i * canberra1D (x.1 i) (y.1 i) =
        |x.1 i - y.1 i| / ∑ j : Fin k, (x.1 j + y.1 j) := fun i ↦ by
      have hsum_pos : 0 < x.1 i + y.1 i := add_pos (x.2 i) (y.2 i)
      have hcanb : canberra1D (x.1 i) (y.1 i) = |x.1 i - y.1 i| / (x.1 i + y.1 i) := by
        rw [canberra1D_apply, abs_of_pos (x.2 i), abs_of_pos (y.2 i), ite_eq_right hsum_pos.ne']
      rw [brayCurtisWeight_eq_of_one_le hk, hcanb]
      field_simp [hsum_pos.ne', (sum_add_posVec hk x y).ne']
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_div]

end DefinitionsAndRicottaPodani

section BallInclusionsAndVolumeBounds

private lemma measurableSet_posVec (k : ℕ) :
    MeasurableSet {x : Fin k → ℝ | ∀ i : Fin k, 0 < x i} := by
  have hpi : {x : Fin k → ℝ | ∀ i : Fin k, 0 < x i} = Set.univ.pi (fun _ ↦ Ioi (0 : ℝ)) := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, Set.mem_Ioi, forall_true_left]
  exact hpi ▸ MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

private lemma posMeasure_map_val (k : ℕ) :
    (posMeasure k).map Subtype.val =
      volume.restrict {z : Fin k → ℝ | ∀ i : Fin k, 0 < z i} := by
  rw [posMeasure_def]
  exact map_comap_subtype_coe (measurableSet_posVec k) volume

private lemma ae_posMeasure_of_ae_volume {k : ℕ} {P : (Fin k → ℝ) → Prop}
    (hP : ∀ᵐ z ∂(volume : Measure (Fin k → ℝ)), P z) :
    ∀ᵐ x : PosVec k ∂(posMeasure k), P x.1 := by
  have h1 : ∀ᵐ x ∂((posMeasure k).map Subtype.val), P x := by
    rw [posMeasure_map_val]; exact ae_restrict_of_ae hP
  exact (posVec_measurableEmbedding k).ae_map_iff.mp h1

private lemma posMeasure_setIntegral_image {k : ℕ} (s : Set (PosVec k))
    (hs : MeasurableSet s) (φ : (Fin k → ℝ) → ℝ) :
    ∫ y in s, φ y.1 ∂(posMeasure k) = ∫ z in Subtype.val '' s, φ z ∂volume := by
  have himg_meas : MeasurableSet (Subtype.val '' s) :=
    (posVec_measurableEmbedding k).measurableSet_image.mpr hs
  have hsub : Subtype.val '' s ⊆ {z : Fin k → ℝ | ∀ i : Fin k, 0 < z i} := by
    rintro _ ⟨(y : PosVec k), _, rfl⟩; exact y.2
  have h1 : ∫ z in Subtype.val '' s, φ z ∂((posMeasure k).map Subtype.val) =
      ∫ y in s, φ y.1 ∂(posMeasure k) := by
    have hmap := (posVec_measurableEmbedding k).setIntegral_map
      (μ := posMeasure k) φ (Subtype.val '' s)
    exact hmap.trans (congrArg (fun t : Set (PosVec k) ↦
      ∫ y in t, φ y.1 ∂(posMeasure k)) (Subtype.val_injective.preimage_image s))
  rw [← h1, posMeasure_map_val, Measure.restrict_restrict himg_meas, inter_eq_left.mpr hsub]

private lemma mem_posVec_image_brayCurtisBall {k : ℕ} (hk : 1 ≤ k) {x : PosVec k} {t : ℝ}
    {z : Fin k → ℝ} :
    z ∈ Subtype.val '' hBall (brayCurtisDist k) x t ↔
      (∀ i : Fin k, 0 < z i) ∧
        (∑ i : Fin k, |x.1 i - z i|) / (∑ i : Fin k, (x.1 i + z i)) < t := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    let y' : PosVec k := ⟨y.1, y.2⟩
    have hy' : brayCurtisDist k x y' < t := hy
    rw [brayCurtisDist_eq_of_one_le hk] at hy'
    exact ⟨y.2, hy'⟩
  · intro ⟨hz, hlt⟩
    let y : PosVec k := ⟨z, hz⟩
    refine ⟨y, ?_, rfl⟩
    change brayCurtisDist k x y < t
    rw [brayCurtisDist_eq_of_one_le hk]; exact hlt

private lemma sum_abs_sub_lt_of_div_lt {k : ℕ} {xv yv : Fin k → ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) (hden : 0 < ∑ i : Fin k, (xv i + yv i))
    (hdiv : (∑ i : Fin k, |xv i - yv i|) / (∑ i : Fin k, (xv i + yv i)) < t) :
    ∑ i : Fin k, |yv i - xv i| < (2 * t / (1 - t)) * ∑ i : Fin k, xv i := by
  have hy' : ∑ i : Fin k, |xv i - yv i| < t * ∑ i : Fin k, (xv i + yv i) :=
    (div_lt_iff₀ hden).mp hdiv
  have hsum_add_le : ∑ i : Fin k, (xv i + yv i) ≤
      2 * (∑ i : Fin k, xv i) + ∑ i : Fin k, |xv i - yv i| := by
    have hsplit : ∑ i : Fin k, (xv i + yv i) =
        2 * (∑ i : Fin k, xv i) + ∑ i : Fin k, (yv i - xv i) := by
      have hterm : ∀ i : Fin k, xv i + yv i = 2 * xv i + (yv i - xv i) := fun i ↦ by ring
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsplit]
    have hle : ∑ i : Fin k, (yv i - xv i) ≤ ∑ i : Fin k, |xv i - yv i| :=
      Finset.sum_le_sum fun i _ ↦ by rw [abs_sub_comm]; exact le_abs_self (yv i - xv i)
    linarith
  have hmul_le : t * ∑ i : Fin k, (xv i + yv i) ≤
      t * (2 * (∑ i : Fin k, xv i) + ∑ i : Fin k, |xv i - yv i|) :=
    mul_le_mul_of_nonneg_left hsum_add_le ht0.le
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hcomm : ∑ i : Fin k, |yv i - xv i| = ∑ i : Fin k, |xv i - yv i| :=
    Finset.sum_congr rfl fun i _ ↦ abs_sub_comm (yv i) (xv i)
  have hlt : ∑ i : Fin k, |xv i - yv i| < (2 * t * ∑ i : Fin k, xv i) / (1 - t) := by
    rw [lt_div_iff₀ h1mt]; nlinarith
  rw [hcomm, div_mul_eq_mul_div]; exact hlt

private lemma sum_abs_sub_lt_of_mem_hBall_brayCurtisDist {k : ℕ} (hk : 1 ≤ k) {x y : PosVec k}
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hy : y ∈ hBall (brayCurtisDist k) x t) :
    ∑ i : Fin k, |y.1 i - x.1 i| < (2 * t / (1 - t)) * ∑ i : Fin k, x.1 i := by
  have hy' : brayCurtisDist k x y < t := hy
  rw [brayCurtisDist_eq_of_one_le hk] at hy'
  exact sum_abs_sub_lt_of_div_lt ht0 ht1 (sum_add_posVec hk x y) hy'

/-- Outer coordinate-box enclosure for Bray--Curtis balls (`1 ≤ k`, `0 < t < 1`). -/
theorem hBall_brayCurtisDist_subset {k : ℕ} (hk : 1 ≤ k) (x : PosVec k) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    Subtype.val '' hBall (brayCurtisDist k) x t ⊆
      Set.univ.pi fun i : Fin k ↦
        Ioo (x.1 i - (2 * t / (1 - t)) * ∑ j : Fin k, x.1 j)
          (x.1 i + (2 * t / (1 - t)) * ∑ j : Fin k, x.1 j) := by
  rintro _ ⟨(y : PosVec k), hy, rfl⟩ i _
  have hsum := sum_abs_sub_lt_of_mem_hBall_brayCurtisDist hk ht0 ht1 hy
  have hi : |y.1 i - x.1 i| < (2 * t / (1 - t)) * ∑ j : Fin k, x.1 j :=
    (Finset.single_le_sum (f := fun j : Fin k ↦ |y.1 j - x.1 j|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans_lt hsum
  rcases abs_sub_lt_iff.mp hi with ⟨h1, h2⟩
  exact ⟨by linarith, by linarith⟩

/-- Inner half-open cube enclosure inside a Bray--Curtis ball (`1 ≤ k`, `0 < t`). -/
theorem pi_Ico_subset_hBall_brayCurtisDist {k : ℕ} (hk : 1 ≤ k) (x : PosVec k) {t : ℝ}
    (ht0 : 0 < t) :
    Set.univ.pi (fun i : Fin k ↦ Ico (x.1 i) (x.1 i + (2 * t / k) * ∑ j : Fin k, x.1 j)) ⊆
      Subtype.val '' hBall (brayCurtisDist k) x t := by
  intro z hz
  have hz_pos : ∀ i : Fin k, 0 < z i := fun i ↦ lt_of_lt_of_le (x.2 i) (hz i (Set.mem_univ i)).1
  rw [mem_posVec_image_brayCurtisBall hk]
  refine ⟨hz_pos, ?_⟩
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let xv : Fin k → ℝ := x.1
  let S : ℝ := ∑ j : Fin k, xv j
  have hS_pos : 0 < S := sum_pos_posVec hk x
  have hnum : ∑ i : Fin k, |xv i - z i| < 2 * t * S := by
    calc ∑ i : Fin k, |xv i - z i|
        < ∑ _i : Fin k, (2 * t / k) * S := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ by
          have hzi := hz i (Set.mem_univ i)
          rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hzi.1)]
          linarith [hzi.2]
      _ = 2 * t * S := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          field_simp [hk_pos.ne']
  have hden : 2 * S ≤ ∑ i : Fin k, (xv i + z i) := by
    calc 2 * S = ∑ i : Fin k, (xv i + xv i) := by
          dsimp only [S]
          simp_rw [← two_mul, ← Finset.mul_sum]
      _ ≤ ∑ i : Fin k, (xv i + z i) :=
          Finset.sum_le_sum fun i _ ↦ by linarith [(hz i (Set.mem_univ i)).1]
  have hden_pos : 0 < ∑ i : Fin k, (xv i + z i) := lt_of_lt_of_le (by positivity) hden
  rw [div_lt_iff₀ hden_pos]
  calc ∑ i : Fin k, |xv i - z i| < t * (2 * S) := by linarith
    _ ≤ t * ∑ i : Fin k, (xv i + z i) := mul_le_mul_of_nonneg_left hden ht0.le

private lemma volume_pi_Ioo_brayCurtis {k : ℕ} (x : Fin k → ℝ) (hx : 0 ≤ ∑ j : Fin k, x j)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    volume (Set.univ.pi fun i : Fin k ↦
        Ioo (x i - (2 * t / (1 - t)) * ∑ j : Fin k, x j)
          (x i + (2 * t / (1 - t)) * ∑ j : Fin k, x j)) =
      ENNReal.ofReal ((4 * t / (1 - t)) ^ k * (∑ i : Fin k, x i) ^ k) := by
  let S : ℝ := ∑ i : Fin k, x i
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  rw [Real.volume_pi_Ioo]
  have hlen : ∀ i : Fin k,
      ENNReal.ofReal ((x i + (2 * t / (1 - t)) * S) - (x i - (2 * t / (1 - t)) * S)) =
        ENNReal.ofReal ((4 * t / (1 - t)) * S) := fun i ↦ by
    congr 1; ring
  rw [Finset.prod_congr rfl fun i _ ↦ hlen i, Finset.prod_const, Finset.card_fin]
  have hS_nn : 0 ≤ S := hx
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow]

private lemma volume_pi_Ico_brayCurtis {k : ℕ} (hk : 1 ≤ k) (x : Fin k → ℝ)
    (hx : 0 ≤ ∑ j : Fin k, x j) {t : ℝ} (ht0 : 0 ≤ t) :
    volume (Set.univ.pi fun i : Fin k ↦
        Ico (x i) (x i + (2 * t / k) * ∑ j : Fin k, x j)) =
      ENNReal.ofReal ((2 * t / k) ^ k * (∑ i : Fin k, x i) ^ k) := by
  let S : ℝ := ∑ i : Fin k, x i
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  rw [Real.volume_pi_Ico]
  have hlen : ∀ i : Fin k,
      ENNReal.ofReal ((x i + (2 * t / k) * S) - x i) =
        ENNReal.ofReal ((2 * t / k) * S) := fun i ↦ by
    congr 1; ring
  rw [Finset.prod_congr rfl fun i _ ↦ hlen i, Finset.prod_const, Finset.card_fin]
  have hS_nn : 0 ≤ S := hx
  rw [← ENNReal.ofReal_pow (by positivity), mul_pow]

private lemma posMeasure_hBall_brayCurtisDist_pos_lt_top {k : ℕ} (hk : 1 ≤ k) (x : PosVec k)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    0 < posMeasure k (hBall (brayCurtisDist k) x t) ∧
      posMeasure k (hBall (brayCurtisDist k) x t) < ⊤ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have hS_pos : 0 < ∑ i : Fin k, x.1 i := sum_pos_posVec hk x
  refine ⟨?_, ?_⟩
  · rw [posMeasure_apply]
    have hlo_pos : 0 < (2 * t / k) ^ k * (∑ i : Fin k, x.1 i) ^ k := by positivity
    exact lt_of_lt_of_le
      ((volume_pi_Ico_brayCurtis hk x.1 hS_pos.le ht0.le).symm ▸ ENNReal.ofReal_pos.mpr hlo_pos)
      (measure_mono (pi_Ico_subset_hBall_brayCurtisDist hk x ht0))
  · rw [posMeasure_apply]
    exact lt_of_le_of_lt
      ((measure_mono (hBall_brayCurtisDist_subset hk x ht0 ht1)).trans_eq
        (volume_pi_Ioo_brayCurtis x.1 hS_pos.le ht0.le ht1))
      ENNReal.ofReal_lt_top

/-- Global upper ball-volume bound `Φ_{BC}(x, t) ≤ (4 t / (1 - t))^k (∑ i, x_i)^k` for `1 ≤ k`
and `0 < t < 1`. -/
theorem brayCurtisDist_hBallVolume_le {k : ℕ} (hk : 1 ≤ k) (x : PosVec k) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    hBallVolume (posMeasure k) (brayCurtisDist k) x t ≤
      (4 * t / (1 - t)) ^ k * (∑ i : Fin k, x.1 i) ^ k := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht1
  have hS_nn : 0 ≤ ∑ i : Fin k, x.1 i := (sum_pos_posVec hk x).le
  rw [hBallVolume_def, posMeasure_apply]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono (hBall_brayCurtisDist_subset hk x ht0 ht1)).trans_eq
      (volume_pi_Ioo_brayCurtis x.1 hS_nn ht0.le ht1))

/-- Global lower ball-volume bound `(2 t / k)^k (∑ i, x_i)^k ≤ Φ_{BC}(x, t)` for `1 ≤ k`
and `0 < t < 1`. -/
theorem brayCurtisDist_hBallVolume_ge {k : ℕ} (hk : 1 ≤ k) (x : PosVec k) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1) :
    (2 * t / k) ^ k * (∑ i : Fin k, x.1 i) ^ k ≤
      hBallVolume (posMeasure k) (brayCurtisDist k) x t := by
  have hS_nn : 0 ≤ ∑ i : Fin k, x.1 i := (sum_pos_posVec hk x).le
  have hfin : volume (Subtype.val '' hBall (brayCurtisDist k) x t) ≠ ⊤ := by
    have hlt := (posMeasure_hBall_brayCurtisDist_pos_lt_top hk x ht0 ht1).2
    rw [posMeasure_apply] at hlt
    exact hlt.ne
  rw [hBallVolume_def, posMeasure_apply]
  exact (ENNReal.ofReal_le_iff_le_toReal hfin).mp
    ((volume_pi_Ico_brayCurtis hk x.1 hS_nn ht0.le) ▸
      measure_mono (pi_Ico_subset_hBall_brayCurtisDist hk x ht0))

end BallInclusionsAndVolumeBounds

section VolumeRegularityDifferentiabilityAndCharacterization

private lemma brayCurtisDist_hBallVolume_le_eight {k : ℕ} (hk : 1 ≤ k) (x : PosVec k) {t : ℝ}
    (ht0 : 0 < t) (ht2 : t < 1 / 2) :
    hBallVolume (posMeasure k) (brayCurtisDist k) x t ≤
      (8 * t) ^ k * (∑ i : Fin k, x.1 i) ^ k := by
  have h1mt : 1 / 2 < 1 - t := by linarith
  have hbase : 4 * t / (1 - t) ≤ 8 * t := by rw [div_le_iff₀ (by linarith)]; nlinarith
  have hS_nn : 0 ≤ ∑ i : Fin k, x.1 i := (sum_pos_posVec hk x).le
  exact (brayCurtisDist_hBallVolume_le hk x ht0 (by linarith)).trans
    (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (by positivity) (by linarith)) hbase k)
      (pow_nonneg hS_nn k))

private lemma brayCurtisDelta_eq_div {k : ℕ} (x ξ : PosVec k) :
    brayCurtisDelta k x ξ = (∑ i : Fin k, x.1 i) ^ k / (∑ i : Fin k, ξ.1 i) ^ k := by
  rw [brayCurtisDelta_apply, div_pow]

/-- For `1 ≤ k`, `brayCurtisDist k` is volume-regular on `(PosVec k, posMeasure k)` at every
`ξ : PosVec k` with asymptotic volume ratio `brayCurtisDelta k`. -/
theorem isVolumeRegular_brayCurtisDist {k : ℕ} (hk : 1 ≤ k) (ξ : PosVec k) :
    IsVolumeRegular (posMeasure k) (brayCurtisDist k) (brayCurtisDelta k) ξ := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk_nz : k ≠ 0 := by omega
  have hSξ_pos : 0 < ∑ i : Fin k, ξ.1 i := sum_pos_posVec hk ξ
  have hSξ_nn : 0 ≤ ∑ i : Fin k, ξ.1 i := hSξ_pos.le
  rw [isVolumeRegular_iff]
  refine ⟨brayCurtisDist_isGenDist k, 1 / 2, (1 / (4 * (k : ℝ))) ^ k, (4 * (k : ℝ)) ^ k,
    by norm_num, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro x t _
    exact ((measurable_brayCurtisDist k).comp (measurable_const.prodMk measurable_id))
      measurableSet_Iio
  · intro t ht
    exact posMeasure_hBall_brayCurtisDist_pos_lt_top hk ξ ht.1 (by linarith [ht.2])
  · filter_upwards with x
    have hSx_pos : 0 < ∑ i : Fin k, x.1 i := sum_pos_posVec hk x
    have hSx_nn : 0 ≤ ∑ i : Fin k, x.1 i := hSx_pos.le
    have hδ_pos : 0 < brayCurtisDelta k x ξ := by
      rw [brayCurtisDelta_apply]; exact pow_pos (div_pos hSx_pos hSξ_pos) k
    refine ⟨?_, hδ_pos, fun t ht ↦ ?_⟩
    · have hlim : Tendsto (fun t : ℝ ↦ (8 * t) ^ k * (∑ i : Fin k, x.1 i) ^ k)
          (𝓝[>] 0) (𝓝 0) := by
        simpa [zero_pow hk_nz] using
          ((((continuous_const_mul (8 : ℝ)).pow k).mul_const
            ((∑ i : Fin k, x.1 i) ^ k)).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
        (Filter.Eventually.of_forall fun t ↦ hBallVolume_nonneg _ _ _ _) ?_
      filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht'
      exact brayCurtisDist_hBallVolume_le_eight hk x ht'.1 ht'.2
    · have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := by linarith [ht.2]
      have hx_lo := brayCurtisDist_hBallVolume_ge hk x ht0 ht1
      have hx_hi := brayCurtisDist_hBallVolume_le_eight hk x ht0 ht.2
      have hξ_lo := brayCurtisDist_hBallVolume_ge hk ξ ht0 ht1
      have hξ_hi := brayCurtisDist_hBallVolume_le_eight hk ξ ht0 ht.2
      obtain ⟨hx_pos, hx_fin⟩ := posMeasure_hBall_brayCurtisDist_pos_lt_top hk x ht0 ht1
      obtain ⟨hξ_pos, hξ_fin⟩ := posMeasure_hBall_brayCurtisDist_pos_lt_top hk ξ ht0 ht1
      have hΦξ_pos : 0 < hBallVolume (posMeasure k) (brayCurtisDist k) ξ t :=
        ENNReal.toReal_pos hξ_pos.ne' hξ_fin.ne
      have hlo_div : (2 * t / k) ^ k / (8 * t) ^ k = (1 / (4 * (k : ℝ))) ^ k := by
        rw [← div_pow]; congr 1; field_simp [ht0.ne', hk_ne]; norm_num
      have hhi_div : (8 * t) ^ k / (2 * t / k) ^ k = (4 * (k : ℝ)) ^ k := by
        rw [← div_pow]; congr 1; field_simp [ht0.ne', hk_ne]; norm_num
      have hnum_hi : 0 ≤ (8 * t) ^ k * (∑ i : Fin k, x.1 i) ^ k :=
        mul_nonneg (pow_nonneg (by positivity) k) (pow_nonneg hSx_nn k)
      have hden_lo : 0 < (2 * t / k) ^ k * (∑ i : Fin k, ξ.1 i) ^ k :=
        mul_pos (pow_pos (div_pos (by positivity) hk_pos) k) (pow_pos hSξ_pos k)
      refine ⟨hx_pos, hx_fin, ?_, ?_⟩
      · rw [volumeRatio_def, brayCurtisDelta_eq_div]
        refine le_trans (le_of_eq ?_) (div_le_div₀ (hBallVolume_nonneg _ _ _ _) hx_lo hΦξ_pos hξ_hi)
        rw [mul_div_mul_comm, hlo_div]
      · rw [volumeRatio_def, brayCurtisDelta_eq_div]
        refine (div_le_div₀ hnum_hi hx_hi hden_lo hξ_lo).trans_eq ?_
        rw [mul_div_mul_comm, hhi_div]

/-- Every `f ∈ L¹(posMeasure k)` (`1 ≤ k`) is Lebesgue differentiable almost everywhere with
respect to `brayCurtisDist k`. -/
theorem ae_isHLebesgueDiffAt_brayCurtisDist {k : ℕ} (hk : 1 ≤ k) {f : PosVec k → ℝ}
    (hf : Integrable f (posMeasure k)) :
    ∀ᵐ x ∂(posMeasure k), IsHLebesgueDiffAt (posMeasure k) (brayCurtisDist k) f x := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one hk)
  let Pset : Set (Fin k → ℝ) := {z : Fin k → ℝ | ∀ i : Fin k, 0 < z i}
  have hP_meas : MeasurableSet Pset := measurableSet_posVec k
  let F : (Fin k → ℝ) → ℝ := fun z ↦ if hz : z ∈ Pset then f ⟨z, hz⟩ else 0
  have hFy : ∀ u : PosVec k, F u.1 = f u := fun u ↦ by
    dsimp [F]; split_ifs with h
    · exact congrArg f (Subtype.ext rfl)
    · exact absurd u.2 h
  have hF_comp : F ∘ Subtype.val = f := funext hFy
  have hF_on : IntegrableOn F Pset volume := by
    have hmap : Integrable F ((posMeasure k).map Subtype.val) :=
      (posVec_measurableEmbedding k).integrable_map_iff.mpr (by rw [hF_comp]; exact hf)
    rwa [posMeasure_map_val] at hmap
  have hF_ind : Pset.indicator F = F := by ext z; by_cases hz : z ∈ Pset <;> simp [F, hz]
  have hF_int : Integrable F volume := hF_ind ▸ hF_on.integrable_indicator hP_meas
  have hdiff_ae := ae_posMeasure_of_ae_volume (k := k)
    (lebesgue_diff_of_doubling_metric hF_int.locallyIntegrable)
  filter_upwards [hdiff_ae] with x hx_diff
  rw [isHLebesgueDiffAt_iff] at hx_diff ⊢
  let S : ℝ := ∑ i : Fin k, x.1 i
  have hS_pos : 0 < S := sum_pos_posVec hk x
  let R : ℝ → ℝ := fun t ↦ 4 * t * S
  have hR_tend : Tendsto R (𝓝[>] 0) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : Continuous R := (continuous_const.mul continuous_id).mul continuous_const
      exact ((hcont.tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 (by simp [R]))
    · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      exact mul_pos (mul_pos (by norm_num) ht) hS_pos
  have hlim : Tendsto (fun t ↦ (4 * (k : ℝ)) ^ k *
      ((∫ z in hBall (fun u v ↦ dist u v) x.1 (R t), |F z - F x.1| ∂volume) /
        hBallVolume volume (fun u v ↦ dist u v) x.1 (R t))) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hx_diff.comp hR_tend).const_mul ((4 * (k : ℝ)) ^ k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t _
    exact div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (hBallVolume_nonneg _ _ _ _)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := by linarith [ht.2]
    have hR_pos : 0 < R t := mul_pos (mul_pos (by norm_num) ht0) hS_pos
    let Bimg : Set (Fin k → ℝ) := Subtype.val '' hBall (brayCurtisDist k) x t
    have hB_sub_ball : Bimg ⊆ Metric.ball x.1 (R t) := by
      intro z hz
      rw [Metric.mem_ball, dist_pi_lt_iff hR_pos]
      intro i
      have hi_mem := hBall_brayCurtisDist_subset hk x ht0 ht1 hz i (Set.mem_univ i)
      have hrad_lt : (2 * t / (1 - t)) * S < R t := by
        dsimp only [S, R]
        have h1mt : 0 < 1 - t := sub_pos.mpr ht1
        have hcoeff : 2 * t / (1 - t) < 4 * t := by rw [div_lt_iff₀ h1mt]; nlinarith [ht0, ht.2]
        exact mul_lt_mul_of_pos_right hcoeff hS_pos
      have habs : |z i - x.1 i| < R t :=
        abs_sub_lt_iff.mpr ⟨by linarith [hi_mem.2, hrad_lt], by linarith [hi_mem.1, hrad_lt]⟩
      simpa [Real.dist_eq] using habs
    have hball_meas : MeasurableSet (hBall (brayCurtisDist k) x t) :=
      ((measurable_brayCurtisDist k).comp (measurable_const.prodMk measurable_id)) measurableSet_Iio
    have hint_eq : ∫ y in hBall (brayCurtisDist k) x t, |f y - f x| ∂(posMeasure k) =
        ∫ z in Bimg, |F z - F x.1| ∂volume := by
      have hfun : (fun y : PosVec k ↦ |f y - f x|) = fun y ↦ |F y.1 - F x.1| :=
        funext fun y ↦ by rw [hFy y, hFy x]
      rw [hfun]
      exact posMeasure_setIntegral_image _ hball_meas (fun z ↦ |F z - F x.1|)
    have hint_le : ∫ y in hBall (brayCurtisDist k) x t, |f y - f x| ∂(posMeasure k) ≤
        ∫ z in Metric.ball x.1 (R t), |F z - F x.1| ∂volume := by
      rw [hint_eq]
      have hball_int : IntegrableOn (fun z ↦ |F z - F x.1|) (Metric.ball x.1 (R t)) volume :=
        (hF_int.integrableOn.sub (integrableOn_const Metric.isBounded_ball.measure_lt_top.ne)).abs
      exact setIntegral_mono_set hball_int (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
        (Filter.Eventually.of_forall fun _ h ↦ hB_sub_ball h)
    have hball_eq : hBall (fun u v ↦ dist u v) x.1 (R t) = Metric.ball x.1 (R t) := by
      ext z; simp [mem_hBall, Metric.mem_ball, dist_comm]
    have hvol_ball : hBallVolume volume (fun u v ↦ dist u v) x.1 (R t) =
        (8 * t) ^ k * S ^ k := by
      rw [hBallVolume_def, hball_eq, Real.volume_pi_ball x.1 hR_pos,
        ENNReal.toReal_ofReal (by positivity), Fintype.card_fin,
        show 2 * R t = (8 * t) * S by dsimp only [R]; ring, mul_pow]
    have hΦx_lo := brayCurtisDist_hBallVolume_ge hk x ht0 ht1
    have hden_pos : 0 < (2 * t / k) ^ k * S ^ k := by positivity
    have hscale : (4 * (k : ℝ)) ^ k * (2 * t / k) ^ k = (8 * t) ^ k := by
      rw [← mul_pow]; congr 1; field_simp [hk_pos.ne']; norm_num
    rw [hball_eq]
    calc (∫ y in hBall (brayCurtisDist k) x t, |f y - f x| ∂(posMeasure k)) /
            hBallVolume (posMeasure k) (brayCurtisDist k) x t
        ≤ (∫ z in Metric.ball x.1 (R t), |F z - F x.1| ∂volume) /
            ((2 * t / k) ^ k * S ^ k) :=
          div_le_div₀ (integral_nonneg fun _ ↦ abs_nonneg _) hint_le hden_pos hΦx_lo
      _ = (4 * (k : ℝ)) ^ k * ((∫ z in Metric.ball x.1 (R t), |F z - F x.1| ∂volume) /
            hBallVolume volume (fun u v ↦ dist u v) x.1 (R t)) := by
          rw [hvol_ball, ← hscale, mul_div_assoc', mul_assoc ((4 * (k : ℝ)) ^ k),
            mul_div_mul_left _ _ (pow_ne_zero k (by positivity))]

/-- **Section 3, Example 4** (lines 779--793): Characterization of probability densities
on `PosVec k` (`1 ≤ k`) via Bray--Curtis interpoint dissimilarity distributions (Theorem 3
specialized to `brayCurtisDist k` and `brayCurtisDelta k`). -/
theorem brayCurtis_characterization {k : ℕ} (hk : 1 ≤ k) (ξ : PosVec k)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X₁ X₂ X₃ Y₁ Y₂ Y₃ : Ω → PosVec k} {f g : PosVec k → ℝ}
    (hX₁ : HasDensityLaw P (posMeasure k) X₁ f) (hX₂ : HasDensityLaw P (posMeasure k) X₂ f)
    (hX₃ : HasDensityLaw P (posMeasure k) X₃ f) (hY₁ : HasDensityLaw P (posMeasure k) Y₁ g)
    (hY₂ : HasDensityLaw P (posMeasure k) Y₂ g) (hY₃ : HasDensityLaw P (posMeasure k) Y₃ g)
    (hX12 : IndepFun X₁ X₂ P) (hY12 : IndepFun Y₁ Y₂ P) (hXY3 : IndepFun X₃ Y₃ P)
    (hf_osc : HasUnifBoundedCenteredOsc (posMeasure k) (brayCurtisDist k) f)
    (hg_osc : HasUnifBoundedCenteredOsc (posMeasure k) (brayCurtisDist k) g)
    (hfδ : Integrable (fun x ↦ f x * brayCurtisDelta k x ξ) (posMeasure k))
    (hgδ : Integrable (fun x ↦ g x * brayCurtisDelta k x ξ) (posMeasure k))
    (hf2δ : Integrable (fun x ↦ f x ^ 2 * brayCurtisDelta k x ξ) (posMeasure k))
    (hg2δ : Integrable (fun x ↦ g x ^ 2 * brayCurtisDelta k x ξ) (posMeasure k)) :
    f =ᵐ[posMeasure k] g ↔
      (IdentDistrib (fun ω ↦ brayCurtisDist k (X₁ ω) (X₂ ω))
        (fun ω ↦ brayCurtisDist k (Y₁ ω) (Y₂ ω)) P P ∧
      IdentDistrib (fun ω ↦ brayCurtisDist k (Y₁ ω) (Y₂ ω))
        (fun ω ↦ brayCurtisDist k (X₃ ω) (Y₃ ω)) P P) :=
  main_characterization (measurable_brayCurtisDist k) (isVolumeRegular_brayCurtisDist hk ξ)
    hX₁ hX₂ hX₃ hY₁ hY₂ hY₃ hX12 hY12 hXY3
    (ae_isHLebesgueDiffAt_brayCurtisDist hk hX₁.1.2.2.1)
    (ae_isHLebesgueDiffAt_brayCurtisDist hk hY₁.1.2.2.1)
    hf_osc hg_osc hfδ hgδ hf2δ hg2δ

/-- For `1 ≤ k`, `brayCurtisDelta k · ξ` is not essentially bounded above on
`(PosVec k, posMeasure k)` (Section 2, line 546; Section 4, line 796). -/
theorem not_bddAbove_brayCurtisDelta {k : ℕ} (hk : 1 ≤ k) (ξ : PosVec k) :
    ¬ ∃ M : ℝ, ∀ᵐ x : PosVec k ∂(posMeasure k), brayCurtisDelta k x ξ ≤ M := by
  rintro ⟨M, hM⟩
  have hSξ_pos : 0 < ∑ i : Fin k, ξ.1 i := sum_pos_posVec hk ξ
  let K0 : ℝ := max 1 (M + 1)
  have hK0_gt1 : 1 ≤ K0 := le_max_left _ _
  have hK0_gtM : M < K0 := lt_of_lt_of_le (lt_add_one M) (le_max_right _ _)
  let L : ℝ := K0 * ∑ i : Fin k, ξ.1 i
  have hL_pos : 0 < L := by positivity
  let U : Set (PosVec k) := {x : PosVec k | ∀ i : Fin k, x.1 i ∈ Ioo L (L + 1)}
  have himg : Subtype.val '' U = Set.univ.pi fun _ : Fin k ↦ Ioo L (L + 1) := by
    ext z; refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨(x : PosVec k), hx, rfl⟩ i _; exact hx i
    · let x : PosVec k := ⟨z, fun i ↦ lt_trans hL_pos (hz i (Set.mem_univ i)).1⟩
      exact ⟨x, fun i ↦ hz i (Set.mem_univ i), rfl⟩
  have hU_vol : posMeasure k U = 1 := by
    rw [posMeasure_apply, himg, Real.volume_pi_Ioo]
    simp only [add_sub_cancel_left, ENNReal.ofReal_one, Finset.prod_const_one]
  have hU_sub : U ⊆ {x : PosVec k | ¬ brayCurtisDelta k x ξ ≤ M} := by
    intro x hx; simp only [Set.mem_ofPred_eq, not_le]
    have hsum_gt : L < ∑ i : Fin k, x.1 i := by
      have hne : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      have hle_sum : (k : ℝ) * L < ∑ i : Fin k, x.1 i := by
        calc (k : ℝ) * L = ∑ _i : Fin k, L := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          _ < ∑ i : Fin k, x.1 i := Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ (hx i).1
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith
    have hdiv_gt : K0 < (∑ i : Fin k, x.1 i) / ∑ i : Fin k, ξ.1 i := by
      rw [lt_div_iff₀ hSξ_pos]; exact hsum_gt
    have hpow_le : K0 ≤ brayCurtisDelta k x ξ := by
      rw [brayCurtisDelta_apply]
      have hbase : 1 ≤ (∑ i : Fin k, x.1 i) / ∑ i : Fin k, ξ.1 i := hK0_gt1.trans hdiv_gt.le
      exact hdiv_gt.le.trans (le_self_pow₀ hbase (by omega))
    linarith
  have hnull : posMeasure k U = 0 := measure_mono_null hU_sub (ae_iff.mp hM)
  rw [hU_vol] at hnull; exact one_ne_zero hnull

end VolumeRegularityDifferentiabilityAndCharacterization

section BrayCurtisCounterexample

/-- **Counterexample** (Section 3, Example 4, line 792): For `2 ≤ k`,
`brayCurtisDist k` is NOT volume-regular with Canberra's spatial ratio
`canberraDelta k x.1 ξ.1 = ∏ i, |x_i / ξ_i|` (its true ratio is `brayCurtisDelta k`). -/
theorem brayCurtis_not_volumeRegular_canberraDelta {k : ℕ} (hk : 2 ≤ k) (ξ : PosVec k) :
    ¬ IsVolumeRegular (posMeasure k) (brayCurtisDist k)
      (fun x y : PosVec k ↦ canberraDelta k x.1 y.1) ξ := by
  intro hreg
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ε, c, C, hε, hc, hC, _, hξ_vol, hae⟩ := hreg.exists_bounds
  let t : ℝ := min (ε / 2) (1 / 4)
  have ht_pos : 0 < t := lt_min (half_pos hε) (by norm_num)
  have ht_ε : t < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have ht_half : t < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let Sξ : ℝ := ∑ i : Fin k, ξ.1 i
  have hSξ_pos : 0 < Sξ := sum_pos_posVec hk1 ξ
  let Pξ : ℝ := ∏ i : Fin k, |ξ.1 i|
  have hPξ_pos : 0 < Pξ := Finset.prod_pos fun i _ ↦ abs_pos.mpr (ξ.2 i).ne'
  let A : ℝ := (1 / (4 * (k : ℝ))) ^ k * (1 / Sξ) ^ k
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hA_pos : 0 < A := by positivity
  let B : ℝ := 2 * C / Pξ
  have hB_pos : 0 < B := by positivity
  let η : ℝ := min (1 / 2) (A / (2 * B))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_lt_one : η < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hη_bound : B * η ≤ A / 2 := by
    have hle := mul_le_mul_of_nonneg_left (min_le_right (1 / 2) (A / (2 * B))) hB_pos.le
    exact hle.trans_eq (by field_simp [hB_pos.ne'])
  let i₀ : Fin k := ⟨0, hk1⟩
  let U : Set (PosVec k) := {x : PosVec k |
    x.1 i₀ ∈ Ioo (1 : ℝ) 2 ∧ ∀ i : Fin k, i ≠ i₀ → x.1 i ∈ Ioo (0 : ℝ) η}
  have himg : Subtype.val '' U = Set.univ.pi fun i : Fin k ↦
      if i = i₀ then Ioo (1 : ℝ) 2 else Ioo (0 : ℝ) η := by
    ext z; refine ⟨?_, fun hz ↦ ?_⟩
    · rintro ⟨(x : PosVec k), ⟨hx0, hxi⟩, rfl⟩ i _
      dsimp only; split_ifs with hi
      · subst hi; exact hx0
      · exact hxi i hi
    · have hz_pos : ∀ i : Fin k, 0 < z i := fun i ↦ by
        have hzi := hz i (Set.mem_univ i)
        dsimp only at hzi; split_ifs at hzi
        · linarith [hzi.1]
        · exact hzi.1
      let x : PosVec k := ⟨z, hz_pos⟩
      refine ⟨x, ⟨?_, fun i hi ↦ ?_⟩, rfl⟩
      · simpa using hz i₀ (Set.mem_univ i₀)
      · have hzi := hz i (Set.mem_univ i)
        dsimp only at hzi; split_ifs at hzi with hc
        · exact absurd hc hi
        · exact hzi
  have hU_ne_zero : posMeasure k U ≠ 0 := by
    rw [posMeasure_apply, himg, MeasureTheory.volume_pi_pi]
    refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
    split_ifs
    · simp [Real.volume_Ioo]
    · simp [Real.volume_Ioo, hη_pos]
  have hx_exists : ∃ x ∈ U,
      ∀ s ∈ Ioo (0 : ℝ) ε,
        0 < posMeasure k (hBall (brayCurtisDist k) x s) ∧
        posMeasure k (hBall (brayCurtisDist k) x s) < ⊤ ∧
        c * canberraDelta k x.1 ξ.1 ≤ volumeRatio (posMeasure k) (brayCurtisDist k) x ξ s ∧
        volumeRatio (posMeasure k) (brayCurtisDist k) x ξ s ≤ C * canberraDelta k x.1 ξ.1 := by
    by_contra hno
    have hsub : U ⊆ {x : PosVec k | ¬ (Tendsto (fun s ↦ hBallVolume (posMeasure k)
        (brayCurtisDist k) x s) (𝓝[>] 0) (𝓝 0) ∧ 0 < canberraDelta k x.1 ξ.1 ∧
        ∀ s ∈ Ioo (0 : ℝ) ε,
          0 < posMeasure k (hBall (brayCurtisDist k) x s) ∧
          posMeasure k (hBall (brayCurtisDist k) x s) < ⊤ ∧
          c * canberraDelta k x.1 ξ.1 ≤ volumeRatio (posMeasure k) (brayCurtisDist k) x ξ s ∧
          volumeRatio (posMeasure k) (brayCurtisDist k) x ξ s ≤
            C * canberraDelta k x.1 ξ.1)} :=
      fun x hx hp ↦ hno ⟨x, hx, hp.2.2⟩
    exact hU_ne_zero (le_antisymm ((measure_mono hsub).trans (ae_iff.mp hae).le) bot_le)
  obtain ⟨x, hxU, hx_vol⟩ := hx_exists
  have hprod_x : ∏ i : Fin k, x.1 i < 2 * η := by
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin k)) (fun i ↦ x.1 i)
      (Finset.mem_univ i₀)
    rw [← hsplit]
    let j₀ : Fin k := ⟨1, by omega⟩
    have hj₀_ne : j₀ ≠ i₀ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [j₀, i₀] at hv; omega
    have hj₀ : j₀ ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj₀_ne, Finset.mem_univ j₀⟩
    have hprod_erase : ∏ i ∈ Finset.univ.erase i₀, x.1 i ≤ η := by
      calc ∏ i ∈ Finset.univ.erase i₀, x.1 i
          = x.1 j₀ * ∏ i ∈ (Finset.univ.erase i₀).erase j₀, x.1 i := by
            rw [Finset.mul_prod_erase _ _ hj₀]
        _ ≤ η * 1 := by
            refine mul_le_mul (hxU.2 j₀ hj₀_ne).2.le ?_
              (Finset.prod_nonneg fun _ _ ↦ (x.2 _).le) hη_pos.le
            exact (Finset.prod_le_prod₀ (fun _ _ ↦ (x.2 _).le) fun i hi ↦
              ((hxU.2 i (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1).2.trans
                hη_lt_one).le).trans_eq Finset.prod_const_one
        _ = η := mul_one η
    calc x.1 i₀ * ∏ i ∈ Finset.univ.erase i₀, x.1 i
        ≤ x.1 i₀ * η := mul_le_mul_of_nonneg_left hprod_erase (x.2 i₀).le
      _ < 2 * η := mul_lt_mul_of_pos_right hxU.1.2 hη_pos
  have hcanb_lt : C * canberraDelta k x.1 ξ.1 < B * η := by
    have hcanb_eq : canberraDelta k x.1 ξ.1 = (∏ i : Fin k, x.1 i) / Pξ := by
      rw [canberraDelta_apply, ← Finset.prod_div_distrib]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [abs_div, abs_of_pos (x.2 i)]
    rw [hcanb_eq]
    calc C * ((∏ i : Fin k, x.1 i) / Pξ)
        < C * ((2 * η) / Pξ) :=
          mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hprod_x hPξ_pos) hC
      _ = B * η := by dsimp only [B]; ring
  have hsum_gt : 1 < ∑ i : Fin k, x.1 i := by
    have hle := Finset.single_le_sum (fun i _ ↦ (x.2 i).le) (Finset.mem_univ i₀)
    linarith [hxU.1.1]
  have hA_lt : A < volumeRatio (posMeasure k) (brayCurtisDist k) x ξ t := by
    have ht1 : t < 1 := by linarith
    have hx_lo := brayCurtisDist_hBallVolume_ge hk1 x ht_pos ht1
    have hξ_hi := brayCurtisDist_hBallVolume_le_eight hk1 ξ ht_pos ht_half
    obtain ⟨hξ_pos, hξ_fin⟩ := posMeasure_hBall_brayCurtisDist_pos_lt_top hk1 ξ ht_pos ht1
    have hΦξ_pos : 0 < hBallVolume (posMeasure k) (brayCurtisDist k) ξ t :=
      ENNReal.toReal_pos hξ_pos.ne' hξ_fin.ne
    have hlo_div : (2 * t / k) ^ k / (8 * t) ^ k = (1 / (4 * (k : ℝ))) ^ k := by
      rw [← div_pow]; congr 1; field_simp [ht_pos.ne', hk_pos.ne']; norm_num
    have hdiv_ge : (1 / (4 * (k : ℝ))) ^ k * brayCurtisDelta k x ξ ≤
        volumeRatio (posMeasure k) (brayCurtisDist k) x ξ t := by
      rw [volumeRatio_def, brayCurtisDelta_eq_div]
      refine le_trans (le_of_eq ?_) (div_le_div₀ (hBallVolume_nonneg _ _ _ _) hx_lo hΦξ_pos hξ_hi)
      rw [mul_div_mul_comm, hlo_div]
    have hdelta_gt : (1 / Sξ) ^ k < brayCurtisDelta k x ξ := by
      rw [brayCurtisDelta_apply]
      exact pow_lt_pow_left₀ (div_lt_div_of_pos_right hsum_gt hSξ_pos) (by positivity) (by omega)
    have hA_lt' : A < (1 / (4 * (k : ℝ))) ^ k * brayCurtisDelta k x ξ := by
      dsimp only [A]; exact mul_lt_mul_of_pos_left hdelta_gt (by positivity)
    exact hA_lt'.trans_le hdiv_ge
  linarith [(hx_vol t ⟨ht_pos, ht_ε⟩).2.2.2]

end BrayCurtisCounterexample

end Papers.arxiv_2511_04870
