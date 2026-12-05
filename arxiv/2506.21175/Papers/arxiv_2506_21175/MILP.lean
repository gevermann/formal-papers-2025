module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dobler, Martin Nöllenburg, "On
   Minimizing Wiggle in Stacked Area Charts", arXiv:2506.21175,
   https://arxiv.org/abs/2506.21175. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21175.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact Mixed-Integer Linear Program for `Weighted-1-WiggleMin`

Formalization of `WiggleMILP` from Section 5.1 (`section:milp`, `main.tex:889-910`) of
Alexander Dobler and Martin Nöllenburg, *On Minimizing Wiggle in Stacked Area Charts*
(`arXiv:2506.21175`).

## Main definitions

* `Papers.arxiv_2506_21175.WiggleMILPSolution`: variable assignment `(x, y, z^abv, z^bel)`.
* `Papers.arxiv_2506_21175.IsFeasibleMILP`: constraints `(SYM)`, `(TRANS)`, `(FIXY)`,
  `(Z1)`–`(Z4)`, and `(BIN)` (`main.tex:901-908`).
* `Papers.arxiv_2506_21175.milpObj`: linear objective `(OBJ)` (`main.tex:900`).
* `Papers.arxiv_2506_21175.permToMILP`: canonical MILP solution induced by a permutation `π`.

## Main results

* `Papers.arxiv_2506_21175.permToMILP_feasible` and
  `Papers.arxiv_2506_21175.milpObj_permToMILP`: every permutation yields a feasible MILP
  solution with identical objective value.
* `Papers.arxiv_2506_21175.exists_perm_le_milpObj`: every feasible MILP solution decodes to a
  permutation whose `Weighted-1-WiggleMin` cost is at most the MILP objective.
* `Papers.arxiv_2506_21175.milp_exactness`: exact equivalence between `WiggleMILP` and
  `Weighted-1-WiggleMin`.
-/

public section

namespace Papers.arxiv_2506_21175

/-- Variable assignment for `WiggleMILP` (`main.tex:891-897`). -/
@[ext]
structure WiggleMILPSolution (n ℓ : ℕ) where
  /-- Pairwise ordering variables `x_{i, j}` (`1` iff `f_i` precedes `f_j`). -/
  x : Fin n → Fin n → ℝ
  /-- Cumulative heights `y_{i, j}` up to and including `f_i` at time point `j`. -/
  y : Fin n → Fin ℓ → ℝ
  /-- Upper-border absolute wiggle variables `z^abv_{i, j}`. -/
  zAbv : Fin n → Fin (ℓ - 1) → ℝ
  /-- Lower-border absolute wiggle variables `z^bel_{i, j}`. -/
  zBel : Fin n → Fin (ℓ - 1) → ℝ

/-- Feasibility constraints `(SYM)`, `(TRANS)`, `(FIXY)`, `(Z1)`–`(Z4)`, and `(BIN)` of
`WiggleMILP` (`main.tex:901-908`). -/
def IsFeasibleMILP {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (sol : WiggleMILPSolution n ℓ) : Prop :=
  (∀ i j : Fin n, i ≠ j → sol.x i j = 1 - sol.x j i) ∧
  (∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k → sol.x i j + sol.x j k + sol.x k i ≤ 2) ∧
  (∀ (i : Fin n) (j : Fin ℓ),
    sol.y i j = F i j + ∑ k : Fin n with k ≠ i, sol.x k i * F k j) ∧
  (∀ (i : Fin n) (j : Fin (ℓ - 1)),
    sol.y i ⟨j.val, by omega⟩ - sol.y i ⟨j.val + 1, by omega⟩ ≤ sol.zAbv i j) ∧
  (∀ (i : Fin n) (j : Fin (ℓ - 1)),
    sol.y i ⟨j.val + 1, by omega⟩ - sol.y i ⟨j.val, by omega⟩ ≤ sol.zAbv i j) ∧
  (∀ (i : Fin n) (j : Fin (ℓ - 1)),
    (sol.y i ⟨j.val, by omega⟩ - F i ⟨j.val, by omega⟩) -
      (sol.y i ⟨j.val + 1, by omega⟩ - F i ⟨j.val + 1, by omega⟩) ≤ sol.zBel i j) ∧
  (∀ (i : Fin n) (j : Fin (ℓ - 1)),
    (sol.y i ⟨j.val + 1, by omega⟩ - F i ⟨j.val + 1, by omega⟩) -
      (sol.y i ⟨j.val, by omega⟩ - F i ⟨j.val, by omega⟩) ≤ sol.zBel i j) ∧
  (∀ i j : Fin n, i ≠ j → sol.x i j = 0 ∨ sol.x i j = 1)

/-- Linear objective `(OBJ)` of `WiggleMILP` (`main.tex:900`). -/
noncomputable def milpObj {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (sol : WiggleMILPSolution n ℓ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin (ℓ - 1),
    (F i ⟨j.val, by omega⟩ + F i ⟨j.val + 1, by omega⟩) / 4 * (sol.zAbv i j + sol.zBel i j)

/-- Splitting the weighted `1`-wiggle objective by time series into upper-border and lower-border
contributions (`main.tex:910`). -/
theorem weightedOneWiggleCost_eq_split {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ)
    (π : Equiv.Perm (Fin n)) :
    weightedPWiggleCost 1 F π =
      ∑ r : Fin n, ∑ j : Fin (ℓ - 1),
        (F r ⟨j.val, by omega⟩ + F r ⟨j.val + 1, by omega⟩) / 4 *
          (|wiggle F π ((π.symm r).val + 1) j| + |wiggle F π (π.symm r).val j|) := by
  rw [weightedPWiggleCost_eq_sum]
  -- Reindex the RHS from `r` to `i = π.symm r` (so `r = π i`).
  have hreindex :
      ∑ r : Fin n, ∑ j : Fin (ℓ - 1),
          (F r ⟨j.val, by omega⟩ + F r ⟨j.val + 1, by omega⟩) / 4 *
            (|wiggle F π ((π.symm r).val + 1) j| + |wiggle F π (π.symm r).val j|) =
        ∑ i : Fin n, ∑ j : Fin (ℓ - 1),
          (F (π i) ⟨j.val, by omega⟩ + F (π i) ⟨j.val + 1, by omega⟩) / 4 *
            (|wiggle F π (i.val + 1) j| + |wiggle F π i.val j|) := by
    refine Fintype.sum_equiv π.symm _ _ fun r => ?_
    simp
  rw [hreindex, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  -- Expand `borderWeight` and shift the `i + 1` term.
  have hlhs :
      ∑ i : Fin n, borderWeight F π i j * |wiggle F π (i.val + 1) j| ^ 1 =
        (∑ i : Fin n, (F (π i) ⟨j.val, by omega⟩ + F (π i) ⟨j.val + 1, by omega⟩) / 4 *
          |wiggle F π (i.val + 1) j|) +
        (∑ i : Fin n,
          (if h : i.val + 1 < n then
            (F (π ⟨i.val + 1, h⟩) ⟨j.val, by omega⟩ +
              F (π ⟨i.val + 1, h⟩) ⟨j.val + 1, by omega⟩) / 4 *
              |wiggle F π (i.val + 1) j|
          else 0)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [borderWeight_eq, pow_one]
    split_ifs with h <;> ring
  have hshift :
      ∑ i : Fin n,
          (if h : i.val + 1 < n then
            (F (π ⟨i.val + 1, h⟩) ⟨j.val, by omega⟩ +
              F (π ⟨i.val + 1, h⟩) ⟨j.val + 1, by omega⟩) / 4 *
              |wiggle F π (i.val + 1) j|
          else 0) =
        ∑ i : Fin n,
          (F (π i) ⟨j.val, by omega⟩ + F (π i) ⟨j.val + 1, by omega⟩) / 4 *
            |wiggle F π i.val j| := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val + 1 < n)]
    have hzero1 :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ i.val + 1 < n),
            (if h : i.val + 1 < n then
              (F (π ⟨i.val + 1, h⟩) ⟨j.val, by omega⟩ +
                F (π ⟨i.val + 1, h⟩) ⟨j.val + 1, by omega⟩) / 4 *
                |wiggle F π (i.val + 1) j|
            else 0) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have hnot : ¬ i.val + 1 < n := (Finset.mem_filter.mp hi).2
        simp [hnot]
    rw [hzero1, add_zero]
    symm
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => i.val = 0)]
    have hzero2 :
        ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val = 0),
            (F (π i) ⟨j.val, by omega⟩ + F (π i) ⟨j.val + 1, by omega⟩) / 4 *
              |wiggle F π i.val j| = 0 :=
      Finset.sum_eq_zero fun i hi => by
        have h0 : i.val = 0 := (Finset.mem_filter.mp hi).2
        rw [h0, wiggle_zero, abs_zero, mul_zero]
    rw [hzero2, zero_add]
    refine Finset.sum_bij (fun i hi => ⟨i.val - 1, by omega⟩) ?_ ?_ ?_ ?_
    · intro i hi
      have hne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩
    · intro i₁ hi₁ i₂ hi₂ h
      have hne1 : i₁.val ≠ 0 := (Finset.mem_filter.mp hi₁).2
      have hne2 : i₂.val ≠ 0 := (Finset.mem_filter.mp hi₂).2
      have hv : i₁.val - 1 = i₂.val - 1 := by simpa using congrArg Fin.val h
      exact Fin.ext (by omega)
    · intro b hb
      have hlt : b.val + 1 < n := (Finset.mem_filter.mp hb).2
      refine ⟨⟨b.val + 1, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, ?_⟩
      ext; dsimp
    · intro i hi
      have hne : i.val ≠ 0 := (Finset.mem_filter.mp hi).2
      have hlt : i.val - 1 + 1 < n := by omega
      have hval : i.val - 1 + 1 = i.val := by omega
      have hlt' : (⟨i.val - 1, by omega⟩ : Fin n).val + 1 < n := hlt
      rw [dite_eq_left hlt']
      simp only [hval]
  rw [hlhs, hshift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

/-- Canonical `WiggleMILP` assignment induced by a permutation `π`. -/
def permToMILP {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n)) :
    WiggleMILPSolution n ℓ where
  x i j := if (π.symm i).val < (π.symm j).val then 1 else 0
  y i j := ∑ k : Fin n with (π.symm k).val ≤ (π.symm i).val, F k j
  zAbv i j := |wiggle F π ((π.symm i).val + 1) j|
  zBel i j := |wiggle F π (π.symm i).val j|

private lemma sum_le_eq_wiggle_diff {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin n) (j : Fin (ℓ - 1)) :
    (∑ k : Fin n with (π.symm k).val ≤ (π.symm i).val, F k ⟨j.val + 1, by omega⟩) -
      (∑ k : Fin n with (π.symm k).val ≤ (π.symm i).val, F k ⟨j.val, by omega⟩) =
        wiggle F π ((π.symm i).val + 1) j := by
  rw [wiggle_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_bij (fun k _ => π.symm k) ?_ ?_ ?_ ?_
  · intro k hk
    have hle : (π.symm k).val ≤ (π.symm i).val := (Finset.mem_filter.mp hk).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
  · intro k₁ _ k₂ _ h; exact π.symm.injective h
  · intro b hb
    have hlt : b.val < (π.symm i).val + 1 := (Finset.mem_filter.mp hb).2
    refine ⟨π b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp; omega⟩, π.symm_apply_apply b⟩
  · intro k _; simp

private lemma sum_lt_eq_wiggle_diff {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n))
    (i : Fin n) (j : Fin (ℓ - 1)) :
    (∑ k : Fin n with (π.symm k).val < (π.symm i).val, F k ⟨j.val + 1, by omega⟩) -
      (∑ k : Fin n with (π.symm k).val < (π.symm i).val, F k ⟨j.val, by omega⟩) =
        wiggle F π (π.symm i).val j := by
  rw [wiggle_eq_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_bij (fun k _ => π.symm k) ?_ ?_ ?_ ?_
  · intro k hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩
  · intro k₁ _ k₂ _ h; exact π.symm.injective h
  · intro b hb
    refine ⟨π b, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa using (Finset.mem_filter.mp hb).2⟩, π.symm_apply_apply b⟩
  · intro k _; simp

/-- Every permutation induces a feasible `WiggleMILP` solution. -/
theorem permToMILP_feasible {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n)) :
    IsFeasibleMILP F (permToMILP F π) := by
  have hsub (i : Fin n) (t : Fin ℓ) :
      (permToMILP F π).y i t - F i t =
        ∑ k : Fin n with (π.symm k).val < (π.symm i).val, F k t := by
    dsimp only [permToMILP]
    have hset :
        (Finset.univ.filter fun k : Fin n => (π.symm k).val ≤ (π.symm i).val) =
          insert i (Finset.univ.filter fun k : Fin n => (π.symm k).val < (π.symm i).val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hle
        by_cases hki : k = i
        · exact Or.inl hki
        · refine Or.inr ?_
          have hne : (π.symm k).val ≠ (π.symm i).val := fun h => hki (π.symm.injective (Fin.ext h))
          omega
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact le_of_lt hlt
    have hnotmem : i ∉ Finset.univ.filter (fun k : Fin n => (π.symm k).val < (π.symm i).val) := by
      simp
    rw [hset, Finset.sum_insert hnotmem]
    ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    dsimp only [permToMILP]
    have hne : (π.symm i).val ≠ (π.symm j).val := fun h => hij (π.symm.injective (Fin.ext h))
    split_ifs <;> first | omega | norm_num
  · intro i j k _ _ _
    dsimp only [permToMILP]
    split_ifs <;> first | omega | norm_num
  · intro i j
    have hs := hsub i j
    have hfilter :
        ∑ k : Fin n with k ≠ i, (permToMILP F π).x k i * F k j =
          ∑ k : Fin n with (π.symm k).val < (π.symm i).val, F k j := by
      dsimp only [permToMILP]
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter fun k : Fin n => k ≠ i)
        (p := fun k : Fin n => (π.symm k).val < (π.symm i).val)]
      have h0 :
          ∑ k ∈ (Finset.univ.filter fun k : Fin n => k ≠ i).filter
              (fun k : Fin n => ¬ (π.symm k).val < (π.symm i).val),
              (if (π.symm k).val < (π.symm i).val then (1 : ℝ) else 0) * F k j = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hnot : ¬ (π.symm k).val < (π.symm i).val := (Finset.mem_filter.mp hk).2
          simp [hnot]
      rw [h0, add_zero]
      have hsame :
          (Finset.univ.filter fun k : Fin n => k ≠ i).filter
              (fun k : Fin n => (π.symm k).val < (π.symm i).val) =
            Finset.univ.filter fun k : Fin n => (π.symm k).val < (π.symm i).val := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hlt hki; subst hki; exact lt_irrefl _ hlt
      rw [hsame]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hlt : (π.symm k).val < (π.symm i).val := (Finset.mem_filter.mp hk).2
      simp [hlt]
    rw [hfilter]; linarith
  · intro i j
    dsimp only [permToMILP]
    have hd := sum_le_eq_wiggle_diff F π i j
    have hneg :
        (∑ k : Fin n with (π.symm k).val ≤ (π.symm i).val, F k ⟨j.val, by omega⟩) -
          (∑ k : Fin n with (π.symm k).val ≤ (π.symm i).val, F k ⟨j.val + 1, by omega⟩) =
            -wiggle F π ((π.symm i).val + 1) j := by linarith
    rw [hneg]
    exact neg_le_abs _
  · intro i j
    dsimp only [permToMILP]
    rw [sum_le_eq_wiggle_diff]
    exact le_abs_self _
  · intro i j
    rw [hsub i ⟨j.val, by omega⟩, hsub i ⟨j.val + 1, by omega⟩]
    dsimp only [permToMILP]
    have hd := sum_lt_eq_wiggle_diff F π i j
    have hneg :
        (∑ k : Fin n with (π.symm k).val < (π.symm i).val, F k ⟨j.val, by omega⟩) -
          (∑ k : Fin n with (π.symm k).val < (π.symm i).val, F k ⟨j.val + 1, by omega⟩) =
            -wiggle F π (π.symm i).val j := by linarith
    rw [hneg]
    exact neg_le_abs _
  · intro i j
    rw [hsub i ⟨j.val, by omega⟩, hsub i ⟨j.val + 1, by omega⟩]
    dsimp only [permToMILP]
    rw [sum_lt_eq_wiggle_diff]
    exact le_abs_self _
  · intro i j _
    dsimp only [permToMILP]
    split_ifs <;> simp

/-- The `WiggleMILP` objective of `permToMILP F π` equals `weightedPWiggleCost 1 F π`. -/
theorem milpObj_permToMILP {n ℓ : ℕ} (F : Fin n → Fin ℓ → ℝ) (π : Equiv.Perm (Fin n)) :
    milpObj F (permToMILP F π) = weightedPWiggleCost 1 F π := by
  rw [weightedOneWiggleCost_eq_split]
  rfl

/-- Every feasible `WiggleMILP` solution encodes a permutation whose `Weighted-1-WiggleMin` cost
is at most the MILP objective (`main.tex:910`). -/
theorem exists_perm_le_milpObj {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ} (hF : IsTimeSeriesFamily F)
    {sol : WiggleMILPSolution n ℓ} (hfeas : IsFeasibleMILP F sol) :
    ∃ π : Equiv.Perm (Fin n), weightedPWiggleCost 1 F π ≤ milpObj F sol := by
  classical
  rcases hfeas with ⟨hsym, htrans, hfixy, hz1, hz2, hz3, hz4, hbin⟩
  -- Define the strict tournament order `lt i j := i ≠ j ∧ sol.x i j = 1`.
  let lt : Fin n → Fin n → Prop := fun i j => i ≠ j ∧ sol.x i j = 1
  have hlt_trans : ∀ {a b c : Fin n}, lt a b → lt b c → lt a c := by
    intro a b c ⟨hab, hxab⟩ ⟨hbc, hxbc⟩
    have hac : a ≠ c := by
      rintro rfl
      have hs := hsym a b hab
      linarith
    refine ⟨hac, ?_⟩
    have ht := htrans a b c hab hbc hac
    have hca : sol.x c a = 0 ∨ sol.x c a = 1 := hbin c a hac.symm
    have hxca : sol.x c a = 0 := by rcases hca with h | h <;> linarith
    have hs := hsym a c hac
    linarith
  have hlt_trich : ∀ a b : Fin n, a ≠ b → lt a b ∨ lt b a := by
    intro a b hab
    rcases hbin a b hab with h0 | h1
    · right
      exact ⟨hab.symm, by linarith [hsym a b hab]⟩
    · left
      exact ⟨hab, h1⟩
  have hlt_asymm : ∀ {a b : Fin n}, lt a b → ¬ lt b a := by
    intro a b ⟨hab, hxab⟩ ⟨_, hxba⟩
    linarith [hsym a b hab]
  -- Rank `i` by its in-degree `#{k | lt k i}`.
  let rank : Fin n → Fin n := fun i =>
    ⟨(Finset.univ.filter fun k : Fin n => lt k i).card, by
      have hss : Finset.univ.filter (fun k : Fin n => lt k i) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)]
        exact ⟨i, Finset.mem_univ i, fun hm => (Finset.mem_filter.mp hm).2.1 rfl⟩
      have hlt := Finset.card_lt_card hss
      simpa using hlt⟩
  have hrank_mono : ∀ {a b : Fin n}, lt a b → (rank a).val < (rank b).val := by
    intro a b hab
    dsimp only [rank]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_iff_of_subset]
    · exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩,
        fun hm => (Finset.mem_filter.mp hm).2.1 rfl⟩
    · intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_trans (Finset.mem_filter.mp hk).2 hab⟩
  have hrank_inj : Function.Injective rank := by
    intro a b hab
    by_contra hne
    rcases hlt_trich a b hne with h | h
    · exact absurd (congrArg Fin.val hab) (ne_of_lt (hrank_mono h))
    · exact absurd (congrArg Fin.val hab) (ne_of_gt (hrank_mono h))
  let rankEquiv : Fin n ≃ Fin n :=
    Equiv.ofBijective rank (Finite.injective_iff_bijective.mp hrank_inj)
  let π : Equiv.Perm (Fin n) := rankEquiv.symm
  have hsymm_eq : ∀ i, π.symm i = rank i := fun i => by
    change rankEquiv i = rank i; rfl
  have hlt_iff : ∀ k i : Fin n, lt k i ↔ (π.symm k).val < (π.symm i).val := by
    intro k i
    rw [hsymm_eq k, hsymm_eq i]
    constructor
    · exact hrank_mono
    · intro hval
      have hki : k ≠ i := fun h => by subst h; exact lt_irrefl _ hval
      rcases hlt_trich k i hki with h | h
      · exact h
      · exfalso; exact lt_asymm hval (hrank_mono h)
  -- Show `sol.y i t` matches the prefix sum of `F` under `π`.
  have hy_lt (i : Fin n) (t : Fin ℓ) :
      sol.y i t - F i t = ∑ k : Fin n with (π.symm k).val < (π.symm i).val, F k t := by
    have hf := hfixy i t
    have hsum :
        ∑ k : Fin n with k ≠ i, sol.x k i * F k t =
          ∑ k : Fin n with (π.symm k).val < (π.symm i).val, F k t := by
      rw [← Finset.sum_filter_add_sum_filter_not
        (s := Finset.univ.filter fun k : Fin n => k ≠ i)
        (p := fun k : Fin n => sol.x k i = 1)]
      have h0 :
          ∑ k ∈ (Finset.univ.filter fun k : Fin n => k ≠ i).filter (fun k => ¬ sol.x k i = 1),
              sol.x k i * F k t = 0 :=
        Finset.sum_eq_zero fun k hk => by
          have hne : k ≠ i := (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2
          have hnot1 : sol.x k i ≠ 1 := (Finset.mem_filter.mp hk).2
          have hx0 : sol.x k i = 0 := (hbin k i hne).resolve_right hnot1
          rw [hx0, zero_mul]
      rw [h0, add_zero]
      have hset :
          (Finset.univ.filter fun k : Fin n => k ≠ i).filter (fun k => sol.x k i = 1) =
            Finset.univ.filter fun k : Fin n => (π.symm k).val < (π.symm i).val := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hlt_iff k i
      rw [hset]
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 : sol.x k i = 1 := ((hlt_iff k i).mpr (Finset.mem_filter.mp hk).2).2
      rw [h1, one_mul]
    linarith
  have hy_le (i : Fin n) (t : Fin ℓ) :
      sol.y i t = ∑ k : Fin n with (π.symm k).val ≤ (π.symm i).val, F k t := by
    have hset :
        (Finset.univ.filter fun k : Fin n => (π.symm k).val ≤ (π.symm i).val) =
          insert i (Finset.univ.filter fun k : Fin n => (π.symm k).val < (π.symm i).val) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hle
        by_cases hki : k = i
        · exact Or.inl hki
        · refine Or.inr ?_
          have hne : (π.symm k).val ≠ (π.symm i).val := fun h => hki (π.symm.injective (Fin.ext h))
          omega
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact le_of_lt hlt
    have hnotmem : i ∉ Finset.univ.filter (fun k : Fin n => (π.symm k).val < (π.symm i).val) := by
      simp
    rw [hset, Finset.sum_insert hnotmem, ← hy_lt i t]
    ring
  refine ⟨π, ?_⟩
  rw [weightedOneWiggleCost_eq_split]
  unfold milpObj
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have hw_nonneg : 0 ≤ (F i ⟨j.val, by omega⟩ + F i ⟨j.val + 1, by omega⟩) / 4 := by
    linarith [hF.nonneg i ⟨j.val, by omega⟩, hF.nonneg i ⟨j.val + 1, by omega⟩]
  refine mul_le_mul_of_nonneg_left ?_ hw_nonneg
  have habv : |wiggle F π ((π.symm i).val + 1) j| ≤ sol.zAbv i j := by
    rw [← sum_le_eq_wiggle_diff, ← hy_le i ⟨j.val + 1, by omega⟩, ← hy_le i ⟨j.val, by omega⟩]
    rw [abs_le]
    exact ⟨by linarith [hz1 i j], hz2 i j⟩
  have hbel : |wiggle F π (π.symm i).val j| ≤ sol.zBel i j := by
    rw [← sum_lt_eq_wiggle_diff, ← hy_lt i ⟨j.val + 1, by omega⟩, ← hy_lt i ⟨j.val, by omega⟩]
    rw [abs_le]
    exact ⟨by linarith [hz3 i j], hz4 i j⟩
  linarith

/-- **Exactness of `WiggleMILP`** (Section 5.1, `main.tex:889-910`): for any valid family of time
series `F` and threshold `v`, `Weighted-1-WiggleMin` has a permutation of cost `≤ v` iff
`WiggleMILP` has a feasible solution with objective `≤ v`. -/
theorem milp_exactness {n ℓ : ℕ} {F : Fin n → Fin ℓ → ℝ} (hF : IsTimeSeriesFamily F) (v : ℝ) :
    (∃ π : Equiv.Perm (Fin n), weightedPWiggleCost 1 F π ≤ v) ↔
      (∃ sol : WiggleMILPSolution n ℓ, IsFeasibleMILP F sol ∧ milpObj F sol ≤ v) := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨permToMILP F π, permToMILP_feasible F π, by rwa [milpObj_permToMILP]⟩
  · rintro ⟨sol, hfeas, hobj⟩
    obtain ⟨π, hle⟩ := exists_perm_le_milpObj hF hfeas
    exact ⟨π, hle.trans hobj⟩

/-- Unconditional non-degenerate joint-hypothesis witness for `WiggleMILP`: a 3-series,
3-time-point family with a feasible MILP solution. -/
theorem wiggleMILP_nonvacuity :
    ∃ (F : Fin 3 → Fin 3 → ℝ) (sol : WiggleMILPSolution 3 3),
      IsTimeSeriesFamily F ∧ IsFeasibleMILP F sol := by
  let F : Fin 3 → Fin 3 → ℝ :=
    ![![1, 3, 2], ![2, 1, 4], ![3, 2, 0]]
  refine ⟨F, permToMILP F (Equiv.refl (Fin 3)), ?_, permToMILP_feasible F (Equiv.refl (Fin 3))⟩
  rw [isTimeSeriesFamily_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [F, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

end Papers.arxiv_2506_21175
