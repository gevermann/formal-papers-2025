module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Illych Álvarez, Antoni López-Martínez,
   "Li-Yorke chaos on fuzzy dynamical systems", arXiv:2510.20240 (v2),
   https://arxiv.org/abs/2510.20240v2, DOI: https://doi.org/10.1016/j.ins.2026.123527. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_20240.CounterexampleOne

import Mathlib.Analysis.Real.Cardinality

/-!
# Endograph Chaos-Transfer Counterexamples (Unbounded MLY and Large-Diameter DC3)

This module formalizes Examples 3.6 and 3.7 of
Subsection 3.2 of *Li-Yorke chaos on fuzzy dynamical systems* by Illych Álvarez and Antoni
López-Martínez (`arXiv:2510.20240v2`), establishing sharpness of the boundedness and unit-diameter
hypotheses in Theorem 3.1(i)–(j):
1. **Unbounded mean Li-Yorke vs. endograph non-chaos (`ExaTwoPoint`, `exaTwoMap`)**: `(ExaTwoPoint,
   exaTwoMap)` is uniformly mean Li-Yorke chaotic (`ε = 1` on `{0} × [0, 1]`), while
   `zadehEndograph exaTwoMap` admits no mean Li-Yorke pair.
2. **Large-diameter DC3 vs. endograph isometry (`ExaThreePoint`, `exaThreeMap`)**: `(ExaThreePoint,
   exaThreeMap)` is uniformly type-3 distributionally chaotic (`(1, 2)` on `{0} × [0, 1]`), while
   `zadehEndograph exaThreeMap` is an `Isometry` and admits no `D3` pair.

## Main declarations

- `ExaTwoPoint`, `exaTwoMap`, `exaTwoSeed`, `not_countable_exaTwoSeed`,
  `isUniformMeanLiYorkeScrambledSet_exaTwoMap`, `isUniformMeanLiYorkeChaotic_exaTwoMap`,
  `not_isMeanLiYorkePair_zadehEndograph_exaTwoMap`, `not_isDC2Pair_exaTwoMap_zero_one`
- `ExaThreePoint`, `exaThreeMap`, `exaThreeSeed`, `not_countable_exaThreeSeed`,
  `isUniformDC3ScrambledSet_exaThreeMap`, `isUniformDC3Chaotic_exaThreeMap`,
  `isometry_zadehEndograph_exaThreeMap`, `not_isDC3Pair_zadehEndograph_exaThreeMap`,
  `exaThree_charFuzzy_sup_abs_sub_eq_one`

## Source correspondence

Corresponds to `arXiv:2510.20240v2`
(`2026_07_14_arXiv_Li-Yorke_fuzzy.tex`), Subsection 3.2:
- `\label{Exa_2:E_MLYC}` (lines 862–991): `ExaTwoPoint`, `exaTwoMap`,
  `isUniformMeanLiYorkeChaotic_exaTwoMap`, `not_isMeanLiYorkePair_zadehEndograph_exaTwoMap`.
- `\label{Exa_3:E_DC3}` (lines 995–1071): `ExaThreePoint`, `exaThreeMap`,
  `isUniformDC3Chaotic_exaThreeMap`, `isometry_zadehEndograph_exaThreeMap`,
  `not_isDC3Pair_zadehEndograph_exaThreeMap`.

## Formalization Notes

- In `\label{Exa_3:E_DC3}` (line 1031 of `arXiv:2510.20240v2`), the proof writes $0 < \beta < 1$
  for $\beta = \max_{x \in X} |u(x) - v(x)|$ when $u \neq v$, omitting the boundary value
  $\beta = 1$ (attained on disjoint characteristic functions, see
  `exaThree_charFuzzy_sup_abs_sub_eq_one`). Both inequalities in the proof hold on
  $0 < \beta \le 1$, so `isometry_zadehEndograph_exaThreeMap` holds without restricting $\beta < 1$.
-/

@[expose] public section

namespace Papers.arxiv_2510_20240

open Filter Set TopologicalSpace
open scoped Nat

private lemma not_countable_unitInterval_image {X : Type*} (ι : unitInterval → X)
    (hinj : Function.Injective ι) {S : Set X} (hsub : Set.range ι ⊆ S) : ¬ S.Countable := by
  intro hS
  have : Countable S := hS.to_subtype
  have : Countable unitInterval :=
    (show Function.Injective fun t : unitInterval ↦ (⟨ι t, hsub ⟨t, rfl⟩⟩ : S) from
      fun _ _ h ↦ hinj (congrArg Subtype.val h)).countable
  have hle : Cardinal.continuum ≤ Cardinal.aleph0 := by
    rw [← Cardinal.mk_unitInterval]; exact Cardinal.mk_le_aleph0
  exact Cardinal.aleph0_lt_continuum.not_ge hle

private lemma nat_abs_sub_ge_one {n m : ℕ} (hnm : n ≠ m) : 1 ≤ |(n : ℝ) - (m : ℝ)| := by
  have h1 : (1 : ℤ) ≤ |(n : ℤ) - (m : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hnm))
  exact_mod_cast h1

section ExampleTwo

/-- Point of the metric space $\mathbb{N}_0 \times [0, 1]$ in the unbounded MLY vs. endograph
counterexample. -/
@[ext] structure ExaTwoPoint where
  /-- First coordinate in $\mathbb{N}_0$. -/
  fst : ℕ
  /-- Second coordinate in `unitInterval`. -/
  snd : unitInterval

/-- Default inhabitant `(0, 0)` of `ExaTwoPoint`. -/
instance instInhabitedExaTwoPoint : Inhabited ExaTwoPoint := ⟨⟨0, 0⟩⟩

/-- Fiber distance weight for `ExaTwoPoint`: `n` on `powTwoSqSet` and `1 / 2 ^ n` elsewhere. -/
noncomputable def exaTwoPhi (n : ℕ) : ℝ :=
  by classical exact if n ∈ powTwoSqSet then (n : ℝ) else 1 / (2 ^ n : ℝ)

/-- Positivity of `exaTwoPhi`. -/
lemma exaTwoPhi_pos (n : ℕ) : 0 < exaTwoPhi n := by
  classical dsimp only [exaTwoPhi]; split_ifs with hn
  · exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h ↦ zero_notMem_powTwoSqSet (h ▸ hn))
  · positivity

private lemma exaTwoPsi_sep {n m : ℕ} (hnm : n ≠ m) : 1 ≤ |(2 ^ n : ℝ) - (2 ^ m : ℝ)| := by
  have hne : (2 ^ n : ℕ) ≠ 2 ^ m := fun h ↦ hnm (Nat.pow_right_injective (by norm_num) h)
  have h1 : (1 : ℤ) ≤ |(2 ^ n : ℤ) - (2 ^ m : ℤ)| :=
    Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
  exact_mod_cast h1

/-- On distinct fibers `n ≠ k`, `exaTwoPhi n` is bounded by `|2 ^ n - 2 ^ k|`. -/
lemma exaTwoPhi_le_abs_sub {n k : ℕ} (hnk : n ≠ k) :
    exaTwoPhi n ≤ |(2 ^ n : ℝ) - (2 ^ k : ℝ)| := by
  classical dsimp only [exaTwoPhi]; split_ifs with hn
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h ↦ zero_notMem_powTwoSqSet (h ▸ hn)
    have hpow_nat : n ≤ 2 ^ (n - 1) := by have := @Nat.lt_two_pow_self (n - 1); omega
    rcases lt_or_gt_of_ne hnk with hlt | hgt
    · have h2 : 2 ^ (n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hlt
      have hnat : n ≤ 2 ^ k - 2 ^ n := by
        have := @Nat.lt_two_pow_self n; rw [pow_succ'] at h2; omega
      have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hlt.le
      have hreal : (n : ℝ) ≤ (2 ^ k : ℝ) - (2 ^ n : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hnat; rw [Nat.cast_sub hle] at this; push_cast at this
        exact this
      exact hreal.trans (by linarith [neg_le_abs ((2 ^ n : ℝ) - (2 ^ k : ℝ))])
    · have h2' : 2 ^ k ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hsplit : 2 * 2 ^ (n - 1) = 2 ^ n := by rw [← pow_succ']; congr 1; omega
      have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hgt.le
      have hreal : (n : ℝ) ≤ (2 ^ n : ℝ) - (2 ^ k : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr (show n ≤ 2 ^ n - 2 ^ k by omega)
        rw [Nat.cast_sub hle] at this; push_cast at this; exact this
      exact hreal.trans (le_abs_self _)
  · exact (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)).trans
      (exaTwoPsi_sep hnk)

/-- Metric space structure on `ExaTwoPoint`. -/
noncomputable instance instMetricSpaceExaTwoPoint : MetricSpace ExaTwoPoint :=
  fiberMetricSpace ExaTwoPoint.fst (fun n ↦ (2 ^ n : ℝ)) exaTwoPhi exaTwoPhi_pos
    (fun n k hnk ↦ (exaTwoPhi_le_abs_sub hnk).trans
      (le_mul_of_one_le_left (abs_nonneg _) one_le_two))
    (fun n m hnm ↦ by
      have hne : (2 ^ n : ℕ) ≠ 2 ^ m := fun h ↦ hnm (Nat.pow_right_injective (by norm_num) h)
      have h1 : (1 : ℤ) ≤ |(2 ^ n : ℤ) - (2 ^ m : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
      exact_mod_cast h1)

/-- `ExaTwoPoint` carries the discrete topology. -/
instance instDiscreteTopologyExaTwoPoint : DiscreteTopology ExaTwoPoint :=
  discreteTopology_of_fiberDist ExaTwoPoint.fst (fun n ↦ (2 ^ n : ℝ)) exaTwoPhi
    (fun _ _ ↦ rfl) exaTwoPhi_pos (fun n m hnm ↦ by
      have hne : (2 ^ n : ℕ) ≠ 2 ^ m := fun h ↦ hnm (Nat.pow_right_injective (by norm_num) h)
      have h1 : (1 : ℤ) ≤ |(2 ^ n : ℤ) - (2 ^ m : ℤ)| :=
        Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne))
      exact_mod_cast h1)

@[simp, grind =] lemma exaTwoDist_of_fst_ne {x y : ExaTwoPoint} (h : x.fst ≠ y.fst) :
    dist x y = |(2 ^ x.fst : ℝ) - (2 ^ y.fst : ℝ)| :=
  fiberDist_of_fst_ne ExaTwoPoint.fst (fun n ↦ (2 ^ n : ℝ)) exaTwoPhi h

@[simp, grind =] lemma exaTwoDist_of_fst_eq_of_ne {x y : ExaTwoPoint} (h1 : x.fst = y.fst)
    (h2 : x ≠ y) :
    dist x y = by classical
      exact if x.fst ∈ powTwoSqSet then (x.fst : ℝ) else 1 / (2 ^ x.fst : ℝ) :=
  fiberDist_of_fst_eq_of_ne ExaTwoPoint.fst (fun n ↦ (2 ^ n : ℝ)) exaTwoPhi h1 h2

/-- One-step forward shift `exaTwoMap (n₁, n₂) = (n₁ + 1, n₂)` on `ExaTwoPoint`. -/
def exaTwoMap : C(ExaTwoPoint, ExaTwoPoint) :=
  ⟨fun p ↦ ⟨p.fst + 1, p.snd⟩, continuous_of_discreteTopology⟩

@[simp, grind =] lemma exaTwoMap_apply (p : ExaTwoPoint) :
    exaTwoMap p = ⟨p.fst + 1, p.snd⟩ := rfl

@[simp, grind =] lemma iterate_exaTwoMap_apply (j : ℕ) (p : ExaTwoPoint) :
    (⇑exaTwoMap)^[j] p = ⟨p.fst + j, p.snd⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, exaTwoMap_apply]; rfl

/-- `exaTwoMap` is injective. -/
theorem exaTwoMap_injective : Function.Injective exaTwoMap := fun p q h ↦ by
  have h1 : p.fst + 1 = q.fst + 1 := by simpa [exaTwoMap_apply] using congrArg ExaTwoPoint.fst h
  exact ExaTwoPoint.ext (Nat.add_right_cancel h1)
    (by simpa [exaTwoMap_apply] using congrArg ExaTwoPoint.snd h)

/-- Uncountable scrambled seed `{0} × [0, 1]` in `ExaTwoPoint`. -/
def exaTwoSeed : Set ExaTwoPoint := {p : ExaTwoPoint | p.fst = 0}

lemma exaTwoSeed_def : exaTwoSeed = {p : ExaTwoPoint | p.fst = 0} := rfl

/-- `exaTwoSeed` is uncountable. -/
theorem not_countable_exaTwoSeed : ¬ exaTwoSeed.Countable :=
  not_countable_unitInterval_image (fun t : unitInterval ↦ (⟨0, t⟩ : ExaTwoPoint))
    (fun _ _ h ↦ congrArg ExaTwoPoint.snd h) (fun _ ⟨_, ht⟩ ↦ ht ▸ rfl)

private lemma sum_Icc_one_half_pow_le (n : ℕ) : ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j ≤ 1 := by
  have heq : ∀ m : ℕ, ∑ j ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ j = 1 - (1 / 2 : ℝ) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp), ih]; ring
  rw [heq n]; linarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2) n]

private lemma two_mul_le_two_pow (k : ℕ) : 2 * k ≤ 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have h2 : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (Nat.pos_of_ne_zero hk)
      rw [pow_succ']; omega

/-- Every distinct pair in `exaTwoSeed` is a mean Li-Yorke `1`-pair for `exaTwoMap`, so
`exaTwoSeed` is a uniform mean Li-Yorke `1`-scrambled set. -/
theorem isUniformMeanLiYorkeScrambledSet_exaTwoMap :
    IsUniformMeanLiYorkeScrambledSet exaTwoMap 1 exaTwoSeed := by
  classical
  refine ⟨zero_lt_one, fun p hp q hq hpq ↦ ?_⟩
  have hdist_j : ∀ j : ℕ, dist ((⇑exaTwoMap)^[j] p) ((⇑exaTwoMap)^[j] q) =
      if j ∈ powTwoSqSet then (j : ℝ) else 1 / (2 ^ j : ℝ) := fun j ↦ by
    have hp0 : p.fst = 0 := hp; have hq0 : q.fst = 0 := hq
    rw [exaTwoDist_of_fst_eq_of_ne (by simp [hp0, hq0]) ((exaTwoMap_injective.iterate j).ne hpq)]
    simp [hp0]
  refine isMeanLiYorkeModulusPair_iff.mpr ⟨zero_lt_one, ?_, ?_⟩
  · rw [meanLimInf_eq_zero_iff]; intro δ hδ; rw [Filter.frequently_atTop]; intro N
    obtain ⟨k0, hk0⟩ := exists_nat_gt (5 / δ)
    let k : ℕ := max (max N 3) k0; have hk3 : 3 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
    let n : ℕ := 2 ^ (k ^ 2) - 1
    have hpow_ge : 2 ^ 9 ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    have hn1 : 1 ≤ n := by omega
    have hk_le_n : k ≤ n := by
      have h1 : k + 1 ≤ 2 ^ (k + 3) := by have := @Nat.lt_two_pow_self (k + 3); omega
      have h2 := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (show k + 3 ≤ k ^ 2 by nlinarith)
      omega
    refine ⟨n, le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk_le_n, hn1, ?_⟩
    let S_good := (Finset.Icc 1 n).filter (fun j ↦ j ∉ powTwoSqSet)
    let S_bad := (Finset.Icc 1 n).filter (fun j ↦ j ∈ powTwoSqSet)
    have hsplit : ∑ j ∈ Finset.Icc 1 n, dist ((⇑exaTwoMap)^[j] p) ((⇑exaTwoMap)^[j] q) =
        ∑ j ∈ S_good, (1 / 2 : ℝ) ^ j + ∑ j ∈ S_bad, (j : ℝ) := by
      rw [← (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) (fun j ↦ j ∈ powTwoSqSet)
        (fun j ↦ dist ((⇑exaTwoMap)^[j] p) ((⇑exaTwoMap)^[j] q))), add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hdist_j j, ite_eq_right_iff.mpr (fun h ↦ ((Finset.mem_filter.mp hj).2 h).elim),
          one_div_pow]
      · refine Finset.sum_congr rfl fun j hj ↦ ?_
        rw [hdist_j j, ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_filter.mp hj).2).elim)]
    have hgood_le : ∑ j ∈ S_good, (1 / 2 : ℝ) ^ j ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ by positivity).trans (sum_Icc_one_half_pow_le n)
    have hbad_sub : S_bad ⊆ (Finset.Ico 1 k).image (fun m ↦ 2 ^ (m ^ 2)) := fun j hj ↦ by
      rcases Finset.mem_filter.mp hj with ⟨hj_icc, m, hm1, rfl⟩
      have hj_le := (Finset.mem_Icc.mp hj_icc).2
      have hmk : m < k := by
        by_contra! hkm
        have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.pow_le_pow_left hkm 2); omega
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Ico.mpr ⟨hm1, hmk⟩, rfl⟩
    have hbad_nat : ∑ j ∈ S_bad, j ≤ k * 2 ^ ((k - 1) ^ 2) := by
      calc ∑ j ∈ S_bad, j ≤ ∑ _j ∈ S_bad, 2 ^ ((k - 1) ^ 2) := Finset.sum_le_sum fun j hj ↦ by
            rcases Finset.mem_filter.mp hj with ⟨hj_icc, m, -, rfl⟩
            have hj_le := (Finset.mem_Icc.mp hj_icc).2
            have hmk : m ≤ k - 1 := by
              by_contra! hkm
              have := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2)
                (Nat.pow_le_pow_left (show k ≤ m by omega) 2); omega
            exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_left hmk 2)
        _ = S_bad.card * 2 ^ ((k - 1) ^ 2) := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ k * 2 ^ ((k - 1) ^ 2) := Nat.mul_le_mul_right _
            ((Finset.card_le_card hbad_sub).trans (Finset.card_image_le.trans (by simp)))
    have hbad_le : ∑ j ∈ S_bad, (j : ℝ) ≤ (k : ℝ) * (2 ^ ((k - 1) ^ 2) : ℝ) := by
      calc ∑ j ∈ S_bad, (j : ℝ) = ((∑ j ∈ S_bad, j : ℕ) : ℝ) := by push_cast; rfl
        _ ≤ ((k * 2 ^ ((k - 1) ^ 2) : ℕ) : ℝ) := Nat.cast_le.mpr hbad_nat
        _ = (k : ℝ) * (2 ^ ((k - 1) ^ 2) : ℝ) := by push_cast; rfl
    have hn_ge_half : (2 ^ (k ^ 2 - 1) : ℝ) ≤ (n : ℝ) := by
      have hk_sq1 : 1 ≤ k ^ 2 := by nlinarith [hk3]
      have hsplit2 : 2 ^ (k ^ 2 - 1) + 2 ^ (k ^ 2 - 1) = 2 ^ (k ^ 2) := by
        calc 2 ^ (k ^ 2 - 1) + 2 ^ (k ^ 2 - 1) = 2 ^ (k ^ 2 - 1 + 1) := by ring
          _ = 2 ^ (k ^ 2) := by congr 1; omega
      exact_mod_cast (show 2 ^ (k ^ 2 - 1) ≤ 2 ^ (k ^ 2) - 1 by omega)
    have hpow_split : (2 ^ (k ^ 2 - 1) : ℝ) = (2 ^ ((k - 1) ^ 2) : ℝ) * (2 ^ (2 * k - 2) : ℝ) := by
      have hexp : k ^ 2 - 1 = (k - 1) ^ 2 + (2 * k - 2) := by
        zify [show 1 ≤ k by omega, show 1 ≤ k ^ 2 by nlinarith [hk3], show 2 ≤ 2 * k by omega]; ring
      rw [hexp, pow_add]
    have hterm1 : (1 : ℝ) / (n : ℝ) ≤ 1 / (2 ^ k : ℝ) := by
      have hk_sq : k ≤ k ^ 2 - 1 := Nat.le_sub_one_of_lt (by nlinarith [hk3])
      have hpow : (2 ^ k : ℝ) ≤ (2 ^ (k ^ 2 - 1) : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk_sq
      exact one_div_le_one_div_of_le (by positivity) (hpow.trans hn_ge_half)
    have hterm2 : ((k : ℝ) * (2 ^ ((k - 1) ^ 2) : ℝ)) / (n : ℝ) ≤ 4 / (2 ^ k : ℝ) := by
      have hdiv_le := div_le_div_of_nonneg_left (a := (k : ℝ) * (2 ^ ((k - 1) ^ 2) : ℝ))
        (by positivity) (by positivity) hn_ge_half
      rw [hpow_split, mul_comm (2 ^ ((k - 1) ^ 2) : ℝ) _,
        mul_div_mul_right _ _ (by positivity)] at hdiv_le
      refine hdiv_le.trans ?_; rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h2k : (2 * k : ℝ) ≤ (2 ^ k : ℝ) := by exact_mod_cast two_mul_le_two_pow k
      have hpow_2k : (4 : ℝ) * (2 ^ (2 * k - 2) : ℝ) = (2 ^ (2 * k) : ℝ) := by
        have hexp : 2 * k = 2 + (2 * k - 2) := by omega
        conv_rhs => rw [hexp, pow_add]; norm_num
      have hpow_mul : (2 ^ k : ℝ) * (2 ^ k : ℝ) = (2 ^ (2 * k) : ℝ) := by
        rw [← pow_add]; congr 2; omega
      rw [hpow_2k, ← hpow_mul]; nlinarith [show (0 : ℝ) ≤ (2 ^ k : ℝ) by positivity]
    have hsum_le : (∑ j ∈ Finset.Icc 1 n, dist ((⇑exaTwoMap)^[j] p) ((⇑exaTwoMap)^[j] q)) /
        (n : ℝ) ≤ 5 / (2 ^ k : ℝ) := by
      rw [hsplit, add_div]
      linarith [div_le_div_of_nonneg_right hgood_le (Nat.cast_nonneg n),
        div_le_div_of_nonneg_right hbad_le (Nat.cast_nonneg n),
        show (1 : ℝ) / (2 ^ k : ℝ) + 4 / (2 ^ k : ℝ) = 5 / (2 ^ k : ℝ) by ring]
    have h5lt : (5 : ℝ) / (2 ^ k : ℝ) < δ := by
      have hk_nat : k0 ≤ 2 ^ k :=
        le_trans (le_max_right (max N 3) k0) (Nat.lt_two_pow_self (n := k)).le
      have h5_lt : 5 / δ < (2 ^ k : ℝ) := lt_of_lt_of_le hk0 (by exact_mod_cast hk_nat)
      rw [div_lt_iff₀ (by positivity)]; have hmul := (div_lt_iff₀ hδ).mp h5_lt; linarith
    exact hsum_le.trans_lt h5lt
  · rw [ofReal_le_meanLimSup_iff zero_le_one]; intro δ hδ; rw [Filter.frequently_atTop]; intro N
    let k : ℕ := max N 1; let n : ℕ := 2 ^ (k ^ 2)
    have hkn : k ≤ n := Nat.le_of_lt ((Nat.lt_two_pow_self (n := k)).trans_le
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith [le_max_right N 1])))
    have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hkn
    refine ⟨n, le_trans (le_max_left N 1) hkn, hn1, ?_⟩
    have hterm : (n : ℝ) ≤ ∑ j ∈ Finset.Icc 1 n, dist ((⇑exaTwoMap)^[j] p) ((⇑exaTwoMap)^[j] q) :=
      calc (n : ℝ) = dist ((⇑exaTwoMap)^[n] p) ((⇑exaTwoMap)^[n] q) := by
            rw [hdist_j n, ite_eq_left_iff.mpr (fun h ↦ (h ⟨k, le_max_right N 1, rfl⟩).elim)]
        _ ≤ _ := Finset.single_le_sum (f := fun j ↦ dist ((⇑exaTwoMap)^[j] p) ((⇑exaTwoMap)^[j] q))
            (fun _ _ ↦ dist_nonneg) (Finset.mem_Icc.mpr ⟨hn1, le_rfl⟩)
    have h1le : 1 ≤ (∑ j ∈ Finset.Icc 1 n, dist ((⇑exaTwoMap)^[j] p) ((⇑exaTwoMap)^[j] q)) /
        (n : ℝ) := by rwa [le_div_iff₀ (Nat.cast_pos.mpr hn1), one_mul]
    exact lt_of_lt_of_le hδ h1le

/-- The base system `(ExaTwoPoint, exaTwoMap)` is uniformly mean Li-Yorke chaotic. -/
theorem isUniformMeanLiYorkeChaotic_exaTwoMap : IsUniformMeanLiYorkeChaotic exaTwoMap :=
  ⟨1, exaTwoSeed, not_countable_exaTwoSeed, isUniformMeanLiYorkeScrambledSet_exaTwoMap⟩

private noncomputable def levelFstTwo (u : NormalFuzzySet ExaTwoPoint) (α : unitInterval) :
    Set ℕ := ExaTwoPoint.fst '' (u.levelSet α : Set ExaTwoPoint)

private lemma levelFstTwo_iterate_zadehMap (u : NormalFuzzySet ExaTwoPoint) (j : ℕ)
    (α : unitInterval) :
    levelFstTwo ((zadehMap exaTwoMap)^[j] u) α = (· + j) '' levelFstTwo u α := by
  ext n
  simp only [levelFstTwo, levelSet_iterate_zadehMap, coe_iterate_hyperMap_apply, Set.mem_image]
  exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨x.fst, ⟨x, hx, rfl⟩, by simp⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩; exact ⟨(⇑exaTwoMap)^[j] x, ⟨x, hx, rfl⟩, by simp⟩⟩

private lemma not_isMeanLiYorkePair_zadehEndograph_exaTwoMap_case1
    {u v : NormalFuzzySet ExaTwoPoint} {α : unitInterval} {n₁ : ℕ}
    (hnv : n₁ ∈ levelFstTwo v α) (hnu : n₁ ∉ levelFstTwo u α) :
    ¬ IsMeanLiYorkePair (⇑(zadehEndograph exaTwoMap))
      (FuzzyEndograph.ofFuzzy u) (FuzzyEndograph.ofFuzzy v) := by
  classical
  rcases hnv with ⟨z, hz, hzfst⟩
  let α' : unitInterval := if α = 0 then v.toUnitInterval z else α
  have hα'_pos : (0 : ℝ) < α' := by
    by_cases h0 : α = 0
    · rw [show α' = v.toUnitInterval z from ite_eq_left_iff.mpr (fun h ↦ (h h0).elim)]
      exact (mem_levelSet_zero_iff_of_discrete v z).mp (h0 ▸ hz)
    · rw [show α' = α from ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)]
      exact show (0 : unitInterval) < α from lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0)
  have hα'_le : (α' : ℝ) ≤ v z := by
    by_cases h0 : α = 0
    · simp [α', h0]
    · rw [show α' = α from ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)]
      exact (v.mem_levelSet_iff_of_pos (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0))).mp hz
  let Su : Finset ExaTwoPoint :=
    (u.levelSet 0).isCompact.finite_of_discrete.toFinset.filter (fun x ↦ x.fst = n₁)
  let β : ℝ := if hSu : Su.Nonempty then Su.sup' hSu (fun x ↦ u x) else 0
  have hβ_nonneg : 0 ≤ β := by
    dsimp only [β]; split_ifs with hSu
    · rcases hSu with ⟨x, hx⟩; exact (u.nonneg x).trans (Finset.le_sup' (fun x ↦ u x) hx)
    · exact le_rfl
  have hβ_le_all : ∀ x : ExaTwoPoint, x.fst = n₁ → u x ≤ β := fun x hxfst ↦ by
    by_cases hux : 0 < u x
    · have hxSu : x ∈ Su := Finset.mem_filter.mpr
        ⟨(u.levelSet 0).isCompact.finite_of_discrete.mem_toFinset.mpr
          ((mem_levelSet_zero_iff_of_discrete u x).mpr hux), hxfst⟩
      have hSu : Su.Nonempty := ⟨x, hxSu⟩
      dsimp only [β]; simp only [hSu, ↓reduceDIte]
      exact Finset.le_sup' (fun x ↦ u x) hxSu
    · exact (not_lt.mp hux).trans hβ_nonneg
  have hβ_lt : β < (α' : ℝ) := by
    dsimp only [β]; split_ifs with hSu
    · obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_mem_eq_sup' hSu (fun x ↦ u x)
      have hx₀_lvl0 : x₀ ∈ u.levelSet 0 :=
        (u.levelSet 0).isCompact.finite_of_discrete.mem_toFinset.mp (Finset.mem_filter.mp hx₀).1
      have hx₀_fst : x₀.fst = n₁ := (Finset.mem_filter.mp hx₀).2
      rw [hmax]
      by_cases h0 : α = 0
      · exfalso; exact hnu ⟨x₀, h0 ▸ hx₀_lvl0, hx₀_fst⟩
      · rw [show α' = α from ite_eq_right_iff.mpr (fun h ↦ (h0 h).elim)]
        by_contra! hle
        exact hnu ⟨x₀, (u.mem_levelSet_iff_of_pos
          (lt_of_le_of_ne unitInterval.nonneg' (Ne.symm h0))).mpr hle, hx₀_fst⟩
    · exact hα'_pos
  have hsep : ∀ j : ℕ, ((α' : ℝ) - β) / 2 ≤
      dist ((⇑(zadehEndograph exaTwoMap))^[j] (FuzzyEndograph.ofFuzzy u))
        ((⇑(zadehEndograph exaTwoMap))^[j] (FuzzyEndograph.ofFuzzy v)) := fun j ↦ by
    rw [iterate_zadehEndograph_ofFuzzy, iterate_zadehEndograph_ofFuzzy, FuzzyEndograph.dist_ofFuzzy]
    by_contra! hlt; rw [distEndograph_comm] at hlt
    have hv_mem : ((⇑exaTwoMap)^[j] z, α') ∈ ((zadehMap exaTwoMap)^[j] v).endograph.1 := by
      rw [mem_endograph_iff, iterate_zadehMap_apply_of_injective exaTwoMap_injective]; exact hα'_le
    rcases ((distEndograph_le_iff (distEndograph_nonneg ((zadehMap exaTwoMap)^[j] v)
      ((zadehMap exaTwoMap)^[j] u))).mp le_rfl).1 hv_mem with ⟨⟨y, γ⟩, hyγ, hdy⟩
    rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdy
    have hdy_lt := max_lt_iff.mp (hdy.trans_lt hlt)
    by_cases hγ0 : γ = 0
    · have h2 := hdy_lt.2
      simp [hγ0, abs_of_pos hα'_pos] at h2; linarith
    · have hγpos : (0 : ℝ) < γ := lt_of_le_of_ne unitInterval.nonneg'
        (fun h ↦ hγ0 (Subtype.ext h.symm))
      by_cases hyfst : y.fst = n₁ + j
      · have hy_lvl : y ∈ (((⇑(hyperMap exaTwoMap))^[j] (u.levelSet 0) :
            NonemptyCompacts ExaTwoPoint) : Set ExaTwoPoint) := by
          rw [← levelSet_iterate_zadehMap]
          exact (mem_levelSet_zero_iff_of_discrete _ _).mpr
            (hγpos.trans_le (mem_endograph_iff.mp hyγ))
        rw [coe_iterate_hyperMap_apply] at hy_lvl; rcases hy_lvl with ⟨x, -, rfl⟩
        have hxfst : x.fst = n₁ := by
          rw [iterate_exaTwoMap_apply] at hyfst; exact Nat.add_right_cancel hyfst
        have hγ_le : (γ : ℝ) ≤ β := (mem_endograph_iff.mp hyγ).trans
          (by rw [iterate_zadehMap_apply_of_injective exaTwoMap_injective]; exact hβ_le_all x hxfst)
        have h1 : (α' : ℝ) - β ≤ |(α' : ℝ) - (γ : ℝ)| := by
          rw [abs_of_nonneg (by linarith)]; linarith
        linarith [hdy_lt.2]
      · have hne : ((⇑exaTwoMap)^[j] z).fst ≠ y.fst := by
          rw [iterate_exaTwoMap_apply]; simpa [hzfst] using fun h ↦ hyfst h.symm
        have h1 : 1 ≤ dist ((⇑exaTwoMap)^[j] z) y := by
          rw [exaTwoDist_of_fst_ne hne]; exact exaTwoPsi_sep hne
        linarith [hdy_lt.1, α'.2.2]
  intro hmly
  obtain ⟨j, hj⟩ := (proximalLimInf_eq_zero_iff.mp hmly.isLiYorkePair.1 (((α' : ℝ) - β) / 2)
    (by linarith)).exists
  linarith [hsep j]

private lemma endograph_subset_closedThickening_of_levelFstTwo_eq
    {w₁ w₂ : NormalFuzzySet ExaTwoPoint}
    (hEq : ∀ α : unitInterval, levelFstTwo w₁ α = levelFstTwo w₂ α)
    {j : ℕ} (havoid : ∀ n ∈ levelFstTwo w₁ 0, n + j ∉ powTwoSqSet) :
    (((zadehMap exaTwoMap)^[j] w₁).endograph.1 : Set (ExaTwoPoint × unitInterval)) ⊆
      closedThickening (((zadehMap exaTwoMap)^[j] w₂).endograph.1 :
        Set (ExaTwoPoint × unitInterval)) ((1 / 2 : ℝ) ^ j) := by
  classical
  rintro ⟨x, α⟩ hxα
  rcases eq_or_lt_of_le (unitInterval.nonneg' (t := α)) with hα0 | hαpos
  · subst hα0; exact ⟨(x, 0), mem_endograph_iff.mpr (((zadehMap exaTwoMap)^[j] w₂).nonneg x),
      by simp [pow_nonneg]⟩
  · have hx_lvl : x ∈ ((zadehMap exaTwoMap)^[j] w₁).levelSet α :=
      (((zadehMap exaTwoMap)^[j] w₁).mem_levelSet_iff_of_pos hαpos).mpr (mem_endograph_iff.mp hxα)
    have hfst_mem : x.fst ∈ levelFstTwo ((zadehMap exaTwoMap)^[j] w₂) α := by
      rw [levelFstTwo_iterate_zadehMap, ← hEq α, ← levelFstTwo_iterate_zadehMap]
      exact ⟨x, hx_lvl, rfl⟩
    rcases hfst_mem with ⟨y, hy_lvl, hy_fst⟩
    have hy_mem : (y, α) ∈ ((zadehMap exaTwoMap)^[j] w₂).endograph.1 :=
      mem_endograph_iff.mpr
        ((((zadehMap exaTwoMap)^[j] w₂).mem_levelSet_iff_of_pos hαpos).mp hy_lvl)
    have hx_fst0 : x.fst ∈ levelFstTwo ((zadehMap exaTwoMap)^[j] w₁) 0 :=
      ⟨x, ((zadehMap exaTwoMap)^[j] w₁).levelSet_subset_levelSet_zero α hx_lvl, rfl⟩
    rw [levelFstTwo_iterate_zadehMap] at hx_fst0; rcases hx_fst0 with ⟨n₀, hn₀, hadd⟩
    have hx_not_pow : x.fst ∉ powTwoSqSet := hadd ▸ havoid n₀ hn₀
    have hj_le_fst : j ≤ x.fst := by rw [← hadd]; exact Nat.le_add_left j n₀
    refine ⟨(y, α), hy_mem, ?_⟩
    rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, sub_self, abs_zero, max_eq_left dist_nonneg]
    by_cases hxy : x = y
    · subst hxy; simp [pow_nonneg]
    · rw [exaTwoDist_of_fst_eq_of_ne hy_fst.symm hxy,
        ite_eq_right_iff.mpr (fun h ↦ (hx_not_pow h).elim), ← one_div_pow (2 : ℝ) x.fst]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) hj_le_fst

private lemma sq_le_two_pow_add_four (m : ℕ) : m ^ 2 ≤ 2 ^ m + 4 := by
  have h5 : ∀ k : ℕ, 5 ≤ k → k ^ 2 ≤ 2 ^ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih =>
      have h2k : 2 * k + 1 ≤ k ^ 2 := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := by omega
        _ ≤ 2 ^ k + 2 ^ k := add_le_add ih ih
        _ = 2 ^ (k + 1) := by ring
  rcases lt_or_ge m 5 with hm | hm
  · interval_cases m <;> decide
  · exact (h5 m hm).trans (Nat.le_add_right _ 4)

/-- The endograph extension `zadehEndograph exaTwoMap` admits no mean Li-Yorke pair. -/
theorem not_isMeanLiYorkePair_zadehEndograph_exaTwoMap (u v : FuzzyEndograph ExaTwoPoint) :
    ¬ IsMeanLiYorkePair (⇑(zadehEndograph exaTwoMap)) u v := by
  classical
  rcases u with ⟨u₀⟩; rcases v with ⟨v₀⟩
  by_cases heq : ∀ α : unitInterval, levelFstTwo u₀ α = levelFstTwo v₀ α
  · intro hmly
    obtain ⟨δ, hδ, hfreq⟩ := pos_meanLimSup_iff.mp (isMeanLiYorkePair_iff.mp hmly).2
    let uFst : Finset ℕ :=
      (u₀.levelSet 0).isCompact.finite_of_discrete.toFinset.image ExaTwoPoint.fst
    let N : ℕ := uFst.sup id
    have hle_N : ∀ n₀ ∈ levelFstTwo u₀ 0, n₀ ≤ N := fun n₀ ⟨x, hx, hxf⟩ ↦
      hxf ▸ Finset.le_sup (f := id) (Finset.mem_image.mpr
        ⟨x, (u₀.levelSet 0).isCompact.finite_of_discrete.mem_toFinset.mpr hx, rfl⟩)
    let badPred : ℕ → Prop := fun j ↦ ∃ n₀ ∈ levelFstTwo u₀ 0, n₀ + j ∈ powTwoSqSet
    let η : ℝ := δ / (2 * ((N : ℝ) + 1))
    have hη : 0 < η := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt (3 / η ^ 2)
    let M : ℕ := max (max N 4) (max K (Nat.ceil (2 / δ) + 1))
    obtain ⟨n, ⟨hn1, hn_ge⟩, hnM⟩ := (hfreq.and_eventually (Filter.eventually_ge_atTop M)).exists
    have hn_ge_N : N ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnM
    have hn_ge_4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnM
    have hn_ge_K : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnM
    have hn_ge_2d : 2 / δ ≤ (n : ℝ) := (Nat.le_ceil (2 / δ)).trans (by
      exact_mod_cast le_trans (Nat.le_succ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hnM)))
    let d : ℕ → ℝ := fun j ↦ dist ((⇑(zadehEndograph exaTwoMap))^[j]
      (FuzzyEndograph.ofFuzzy u₀)) ((⇑(zadehEndograph exaTwoMap))^[j] (FuzzyEndograph.ofFuzzy v₀))
    let S_good := (Finset.Icc 1 n).filter (fun j ↦ ¬ badPred j)
    let S_bad := (Finset.Icc 1 n).filter badPred
    have hgood_le : ∑ j ∈ S_good, d j ≤ 1 := by
      calc ∑ j ∈ S_good, d j ≤ ∑ j ∈ S_good, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum fun j hj ↦ by
            dsimp only [d]; rw [iterate_zadehEndograph_ofFuzzy, iterate_zadehEndograph_ofFuzzy,
              FuzzyEndograph.dist_ofFuzzy]
            refine (distEndograph_le_iff (pow_nonneg (by positivity) j)).mpr
              ⟨endograph_subset_closedThickening_of_levelFstTwo_eq heq
                fun n₀ hn₀ hmem ↦ (Finset.mem_filter.mp hj).2 ⟨n₀, hn₀, hmem⟩,
               endograph_subset_closedThickening_of_levelFstTwo_eq (fun α ↦ (heq α).symm)
                fun n₀ hn₀ hmem ↦ (Finset.mem_filter.mp hj).2 ⟨n₀, heq 0 ▸ hn₀, hmem⟩⟩
        _ ≤ ∑ j ∈ Finset.Icc 1 n, (1 / 2 : ℝ) ^ j := Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
        _ ≤ 1 := sum_Icc_one_half_pow_le n
    let L : ℕ := Nat.log 2 (n + N)
    have hbad_sub :
        S_bad ⊆ (Finset.Icc 1 L ×ˢ Finset.Icc 0 N).image (fun p ↦ 2 ^ (p.1 ^ 2) - p.2) := by
      intro j hj; obtain ⟨hj_icc, n₀, hn₀, k, hk1, hpow⟩ := Finset.mem_filter.mp hj
      have hj_le := (Finset.mem_Icc.mp hj_icc).2
      have hk_le_L : k ≤ L := Nat.le_log_of_pow_le (by norm_num) (by
        calc 2 ^ k ≤ 2 ^ (k ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
          _ = n₀ + j := hpow.symm
          _ ≤ n + N := by linarith [hle_N n₀ hn₀])
      exact Finset.mem_image.mpr ⟨(k, n₀), Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hk1, hk_le_L⟩, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle_N n₀ hn₀⟩⟩,
        Nat.sub_eq_of_eq_add (by linarith : 2 ^ (k ^ 2) = j + n₀)⟩
    have hcard_nat : S_bad.card ≤ L * (N + 1) :=
      (Finset.card_le_card hbad_sub).trans
        (Finset.card_image_le.trans (by simp [Finset.card_product, Nat.card_Icc]))
    have hbad_le : ∑ j ∈ S_bad, d j ≤ (L : ℝ) * ((N : ℝ) + 1) := by
      calc ∑ j ∈ S_bad, d j ≤ ∑ _j ∈ S_bad, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by
            dsimp only [d]; rw [iterate_zadehEndograph_ofFuzzy, iterate_zadehEndograph_ofFuzzy,
              FuzzyEndograph.dist_ofFuzzy]; exact distEndograph_le_one _ _
        _ = (S_bad.card : ℝ) := by simp
        _ ≤ (L : ℝ) * ((N : ℝ) + 1) := by exact_mod_cast hcard_nat
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hL_bound : (L : ℝ) * ((N : ℝ) + 1) / (n : ℝ) < δ / 2 := by
      have hpow_le : 2 ^ L ≤ n + N := Nat.pow_log_le_self 2 (Nat.add_pos_left hn1 N).ne'
      have hL2 : (L : ℝ) ^ 2 ≤ 3 * (n : ℝ) := by
        exact_mod_cast ((sq_le_two_pow_add_four L).trans (Nat.add_le_add_right hpow_le 4)).trans
          (by linarith : n + N + 4 ≤ 3 * n)
      have hmul : 3 < (n : ℝ) * η ^ 2 :=
        (div_lt_iff₀ (sq_pos_of_pos hη)).mp (hK.trans_le (by exact_mod_cast hn_ge_K))
      have hL_lt : (L : ℝ) < η * (n : ℝ) :=
        lt_of_pow_lt_pow_left₀ 2 (by positivity) (hL2.trans_lt (by nlinarith))
      calc (L : ℝ) * ((N : ℝ) + 1) / (n : ℝ)
          < (η * (n : ℝ)) * ((N : ℝ) + 1) / (n : ℝ) := by gcongr
        _ = δ / 2 := by dsimp only [η]; field_simp [hn_pos.ne']
    have h1n : (1 : ℝ) / (n : ℝ) ≤ δ / 2 := by
      rw [div_le_div_iff₀ hn_pos zero_lt_two]; linarith [(div_le_iff₀ hδ).mp hn_ge_2d]
    have hsplit : ∑ j ∈ Finset.Icc 1 n, d j = ∑ j ∈ S_good, d j + ∑ j ∈ S_bad, d j := by
      rw [add_comm]; exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 n) badPred d).symm
    have hsum_div : (∑ j ∈ Finset.Icc 1 n, d j) / (n : ℝ) < δ := by
      rw [hsplit, add_div]
      linarith [div_le_div_of_nonneg_right hgood_le hn_pos.le,
        div_le_div_of_nonneg_right hbad_le hn_pos.le]
    exact (not_lt_of_ge hn_ge hsum_div).elim
  · push Not at heq; rcases heq with ⟨α, hne⟩
    have hdiff : (∃ n₁, n₁ ∈ levelFstTwo v₀ α ∧ n₁ ∉ levelFstTwo u₀ α) ∨
        (∃ n₁, n₁ ∈ levelFstTwo u₀ α ∧ n₁ ∉ levelFstTwo v₀ α) := by
      by_contra! hboth; exact hne (Set.Subset.antisymm hboth.2 hboth.1)
    rcases hdiff with ⟨n₁, hnv, hnu⟩ | ⟨n₁, hnu, hnv⟩
    · exact not_isMeanLiYorkePair_zadehEndograph_exaTwoMap_case1 hnv hnu
    · intro hmly
      exact not_isMeanLiYorkePair_zadehEndograph_exaTwoMap_case1 hnu hnv
        (isMeanLiYorkePair_iff.mpr (by
          rw [meanLimInf_comm, meanLimSup_comm]; exact isMeanLiYorkePair_iff.mp hmly))

/-- On `(ExaTwoPoint, exaTwoMap)`, the points `⟨0, 0⟩` and `⟨0, 1⟩` form a mean Li-Yorke `1`-pair
satisfying the self-distance bound `dist (f^[j] ⟨0, 0⟩) (f^[j] ⟨0, 0⟩) ≤ 1`, yet are not a `D2`
pair (witnessing that the pairwise bound `dist (f^[j] x) (f^[j] y) ≤ r` is essential). -/
theorem not_isDC2Pair_exaTwoMap_zero_one :
    IsMeanLiYorkeModulusPair exaTwoMap 1 ⟨0, 0⟩ ⟨0, 1⟩ ∧
      (∀ j ≥ 1, dist ((⇑exaTwoMap)^[j] ⟨0, 0⟩) ((⇑exaTwoMap)^[j] ⟨0, 0⟩) ≤ 1) ∧
      ¬ IsDC2Pair exaTwoMap ⟨0, 0⟩ ⟨0, 1⟩ := by
  classical
  have hpq : (⟨0, 0⟩ : ExaTwoPoint) ≠ ⟨0, 1⟩ :=
    fun h ↦ zero_ne_one (congrArg (fun p : ExaTwoPoint ↦ (p.snd : ℝ)) h)
  refine ⟨isUniformMeanLiYorkeScrambledSet_exaTwoMap.2 rfl rfl hpq, fun _ _ ↦ by simp,
    fun hDC2 ↦ ?_⟩
  obtain ⟨⟨ε, hε, hlow_lt⟩, _⟩ := isDC2Pair_iff_lt_one_and_eq_one.mp hDC2
  let B : Set ℕ := {j : ℕ | 1 ≤ j ∧ ε ≤ dist ((⇑exaTwoMap)^[j] ⟨0, 0⟩) ((⇑exaTwoMap)^[j] ⟨0, 1⟩)}
  have hB_pos : 0 < Dynamics.upperNaturalDensity B := by
    dsimp only [B]
    rw [upperNaturalDensity_ge_dist_eq_one_sub_lowerDistFun]
    linarith
  obtain ⟨J, hJ⟩ := exists_nat_gt (1 / ε)
  have hB_sub : ∀ n : ℕ, 1 ≤ n →
      B ∩ Set.Icc 1 n ⊆
        ↑(Finset.Icc 1 J ∪ (Finset.Icc 1 (Nat.log 2 n)).image (fun k ↦ 2 ^ (k ^ 2))) := by
    intro n _ j ⟨⟨hj1, hdist⟩, _, hjn⟩
    rw [Finset.coe_union, Set.mem_union]
    by_cases hj_pow : j ∈ powTwoSqSet
    · rcases hj_pow with ⟨k, hk1, rfl⟩
      have hk_log : k ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num)
        ((Nat.pow_le_pow_right (by norm_num) (by nlinarith : k ≤ k ^ 2)).trans hjn)
      exact Or.inr (Finset.mem_coe.mpr (Finset.mem_image.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨hk1, hk_log⟩, rfl⟩))
    · refine Or.inl (Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hj1, ?_⟩))
      by_contra! hJlt
      have hd : dist ((⇑exaTwoMap)^[j] ⟨0, 0⟩) ((⇑exaTwoMap)^[j] ⟨0, 1⟩) = 1 / (2 ^ j : ℝ) := by
        rw [exaTwoDist_of_fst_eq_of_ne (by simp) ((exaTwoMap_injective.iterate j).ne hpq)]
        simp [hj_pow]
      rw [hd] at hdist
      have hj_lt_pow : (j : ℝ) < (2 ^ j : ℝ) := by exact_mod_cast j.lt_two_pow_self
      have h1 : 1 / (2 ^ j : ℝ) < ε := by
        calc 1 / (2 ^ j : ℝ) < 1 / (j : ℝ) :=
              one_div_lt_one_div_of_lt (Nat.cast_pos.mpr hj1) hj_lt_pow
          _ < 1 / (J : ℝ) :=
              one_div_lt_one_div_of_lt (lt_of_le_of_lt (by positivity) hJ) (by exact_mod_cast hJlt)
          _ < ε := (one_div_lt hε (lt_of_le_of_lt (by positivity) hJ)).mp hJ
      linarith
  have hB_le : Dynamics.upperNaturalDensity B ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    have hη2 : 0 < η / 2 := half_pos hη
    obtain ⟨M₁, hM₁⟩ := exists_nat_gt ((J : ℝ) / (η / 2))
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (5 / (η / 2) ^ 2)
    let M : ℕ := max (max 1 4) (max M₁ M₂)
    refine Filter.limsup_le_of_le
      (Filter.isCoboundedUnder_le_of_le Filter.atTop (Dynamics.prefixCardIcc_div_nonneg B))
      ((Filter.eventually_ge_atTop M).mono fun n hnM ↦ ?_)
    have hn1 : 1 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hnM
    have hn4 : 4 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hnM
    have hnM₁ : M₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hnM
    have hnM₂ : M₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hnM
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    let F : Finset ℕ := Finset.Icc 1 J ∪ (Finset.Icc 1 (Nat.log 2 n)).image (fun k ↦ 2 ^ (k ^ 2))
    have hcard_nat : Dynamics.prefixCardIcc B n ≤ J + Nat.log 2 n := by
      rw [Dynamics.prefixCardIcc_def]
      calc (B ∩ Set.Icc 1 n).ncard ≤ (F : Set ℕ).ncard :=
            Set.ncard_le_ncard (hB_sub n hn1) F.finite_toSet
        _ = F.card := Set.ncard_coe_finset F
        _ ≤ (Finset.Icc 1 J).card +
              ((Finset.Icc 1 (Nat.log 2 n)).image (fun k ↦ 2 ^ (k ^ 2))).card :=
            Finset.card_union_le _ _
        _ ≤ J + Nat.log 2 n := add_le_add (by simp [Nat.card_Icc])
            (Finset.card_image_le.trans (by simp [Nat.card_Icc]))
    have hJ_div : (J : ℝ) / (n : ℝ) < η / 2 := by
      rw [div_lt_iff₀ hn_pos]
      have hM₁_real : (M₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hnM₁
      nlinarith [(div_lt_iff₀ hη2).mp hM₁]
    let L : ℕ := Nat.log 2 n
    have hL2 : (L : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
      have hpow_le : 2 ^ L ≤ n := Nat.pow_log_le_self 2 (show 0 < n from hn1).ne'
      exact_mod_cast ((sq_le_two_pow_add_four L).trans (Nat.add_le_add_right hpow_le 4)).trans
        (by omega : n + 4 ≤ 2 * n)
    have hmul : 5 < (n : ℝ) * (η / 2) ^ 2 :=
      (div_lt_iff₀ (sq_pos_of_pos hη2)).mp (hM₂.trans_le (by exact_mod_cast hnM₂))
    have hL_lt : (L : ℝ) < (η / 2) * (n : ℝ) :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) (hL2.trans_lt (by nlinarith))
    have hL_div : (L : ℝ) / (n : ℝ) < η / 2 := (div_lt_iff₀ hn_pos).mpr hL_lt
    calc (Dynamics.prefixCardIcc B n : ℝ) / (n : ℝ)
        ≤ ((J : ℝ) + (L : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right (by exact_mod_cast hcard_nat) hn_pos.le
      _ = (J : ℝ) / (n : ℝ) + (L : ℝ) / (n : ℝ) := add_div _ _ _
      _ ≤ η := by linarith
  exact (not_le_of_gt hB_pos hB_le).elim

end ExampleTwo

section ExampleThree

/-- Point of the metric space $\mathbb{N}_0 \times [0, 1]$ in the large-diameter DC3 vs.
endograph isometry counterexample. -/
@[ext] structure ExaThreePoint where
  /-- First coordinate in $\mathbb{N}_0$. -/
  fst : ℕ
  /-- Second coordinate in `unitInterval`. -/
  snd : unitInterval

/-- Default inhabitant `(0, 0)` of `ExaThreePoint`. -/
instance instInhabitedExaThreePoint : Inhabited ExaThreePoint := ⟨⟨0, 0⟩⟩

/-- Fiber distance weight for `ExaThreePoint`: `1` on `denseGapSet` and `2` elsewhere. -/
noncomputable def exaThreePhi (n : ℕ) : ℝ :=
  by classical exact if n ∈ denseGapSet then 1 else 2

/-- Positivity of `exaThreePhi`. -/
lemma exaThreePhi_pos (n : ℕ) : 0 < exaThreePhi n := by
  classical dsimp only [exaThreePhi]; split_ifs <;> norm_num

/-- Upper bound `exaThreePhi n ≤ 2`. -/
lemma exaThreePhi_le_two (n : ℕ) : exaThreePhi n ≤ 2 := by
  classical dsimp only [exaThreePhi]; split_ifs <;> norm_num

/-- Metric space structure on `ExaThreePoint`. -/
noncomputable instance instMetricSpaceExaThreePoint : MetricSpace ExaThreePoint :=
  natFiberMetricSpace ExaThreePoint.fst exaThreePhi exaThreePhi_pos exaThreePhi_le_two

/-- `ExaThreePoint` carries the discrete topology. -/
instance instDiscreteTopologyExaThreePoint : DiscreteTopology ExaThreePoint :=
  discreteTopology_of_natFiberDist ExaThreePoint.fst exaThreePhi (fun _ _ ↦ rfl) exaThreePhi_pos

@[simp, grind =] lemma exaThreeDist_of_fst_ne {x y : ExaThreePoint} (h : x.fst ≠ y.fst) :
    dist x y = |(x.fst : ℝ) - (y.fst : ℝ)| :=
  fiberDist_of_fst_ne ExaThreePoint.fst Nat.cast exaThreePhi h

@[simp, grind =] lemma exaThreeDist_of_fst_eq_of_ne {x y : ExaThreePoint} (h1 : x.fst = y.fst)
    (h2 : x ≠ y) :
    dist x y = by classical exact if x.fst ∈ denseGapSet then (1 : ℝ) else 2 :=
  fiberDist_of_fst_eq_of_ne ExaThreePoint.fst Nat.cast exaThreePhi h1 h2

/-- Every pair of distinct points in `ExaThreePoint` has distance at least `1`. -/
theorem exaThreePoint_one_le_dist_of_ne {x y : ExaThreePoint} (hxy : x ≠ y) : 1 ≤ dist x y := by
  classical by_cases hfst : x.fst = y.fst
  · rw [exaThreeDist_of_fst_eq_of_ne hfst hxy]; split_ifs <;> norm_num
  · rw [exaThreeDist_of_fst_ne hfst]; exact nat_abs_sub_ge_one hfst

/-- One-step forward shift `exaThreeMap (n₁, n₂) = (n₁ + 1, n₂)` on `ExaThreePoint`. -/
def exaThreeMap : C(ExaThreePoint, ExaThreePoint) :=
  ⟨fun p ↦ ⟨p.fst + 1, p.snd⟩, continuous_of_discreteTopology⟩

@[simp, grind =] lemma exaThreeMap_apply (p : ExaThreePoint) :
    exaThreeMap p = ⟨p.fst + 1, p.snd⟩ := rfl

@[simp, grind =] lemma iterate_exaThreeMap_apply (j : ℕ) (p : ExaThreePoint) :
    (⇑exaThreeMap)^[j] p = ⟨p.fst + j, p.snd⟩ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, exaThreeMap_apply]; rfl

/-- `exaThreeMap` is injective. -/
theorem exaThreeMap_injective : Function.Injective exaThreeMap := fun p q h ↦ by
  have h1 : p.fst + 1 = q.fst + 1 := by
    simpa [exaThreeMap_apply] using congrArg ExaThreePoint.fst h
  exact ExaThreePoint.ext (Nat.add_right_cancel h1)
    (by simpa [exaThreeMap_apply] using congrArg ExaThreePoint.snd h)

/-- Uncountable scrambled seed `{0} × [0, 1]` in `ExaThreePoint`. -/
def exaThreeSeed : Set ExaThreePoint := {p : ExaThreePoint | p.fst = 0}

lemma exaThreeSeed_def : exaThreeSeed = {p : ExaThreePoint | p.fst = 0} := rfl

/-- `exaThreeSeed` is uncountable. -/
theorem not_countable_exaThreeSeed : ¬ exaThreeSeed.Countable :=
  not_countable_unitInterval_image (fun t : unitInterval ↦ (⟨0, t⟩ : ExaThreePoint))
    (fun _ _ h ↦ congrArg ExaThreePoint.snd h) (fun _ ⟨_, ht⟩ ↦ ht ▸ rfl)

/-- Every distinct pair in `exaThreeSeed` is a `D3` `(1, 2)`-pair for `exaThreeMap`, so
`exaThreeSeed` is a uniform `D3` `(1, 2)`-scrambled set. -/
theorem isUniformDC3ScrambledSet_exaThreeMap :
    IsUniformDC3ScrambledSet exaThreeMap 1 2 exaThreeSeed := by
  classical
  refine ⟨zero_le_one, one_lt_two, fun p hp q hq hpq ↦ ?_⟩
  refine isDC3ModulusPair_iff.mpr ⟨zero_le_one, one_lt_two, fun δ hδ1 hδ2 ↦ ?_⟩
  have hset : {j : ℕ | 1 ≤ j ∧ dist ((⇑exaThreeMap)^[j] p) ((⇑exaThreeMap)^[j] q) < δ} =
      denseGapSet := by
    ext j
    have hp0 : p.fst = 0 := hp
    have hq0 : q.fst = 0 := hq
    have hpq_j : (⇑exaThreeMap)^[j] p ≠ (⇑exaThreeMap)^[j] q :=
      (exaThreeMap_injective.iterate j).ne hpq
    have hd : dist ((⇑exaThreeMap)^[j] p) ((⇑exaThreeMap)^[j] q) =
        if j ∈ denseGapSet then (1 : ℝ) else 2 := by
      rw [exaThreeDist_of_fst_eq_of_ne (by simp [hp0, hq0]) hpq_j]
      simp [hp0]
    simp only [Set.mem_ofPred_eq, hd]
    refine ⟨fun ⟨_, hlt⟩ ↦ by_contra fun hnot ↦ ?_, fun hmem ↦
      ⟨Nat.pos_of_ne_zero fun h0 ↦ zero_notMem_denseGapSet (h0 ▸ hmem),
       by rwa [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim)]⟩⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnot h).elim)] at hlt; linarith
  rw [lowerDistFun_def, upperDistFun_def, hset, lowerNaturalDensity_denseGapSet,
    upperNaturalDensity_denseGapSet]
  exact zero_lt_one

/-- The base system `(ExaThreePoint, exaThreeMap)` is uniformly type-3 distributionally chaotic. -/
theorem isUniformDC3Chaotic_exaThreeMap : IsUniformDC3Chaotic exaThreeMap :=
  ⟨1, 2, exaThreeSeed, not_countable_exaThreeSeed, isUniformDC3ScrambledSet_exaThreeMap⟩

private lemma sup_abs_sub_normalFuzzySet (u v : NormalFuzzySet ExaThreePoint) :
    ∃ (β : ℝ) (z : ExaThreePoint), 0 ≤ β ∧ β ≤ 1 ∧
      (∀ x : ExaThreePoint, |u x - v x| ≤ β) ∧ (u z - v z = β ∨ v z - u z = β) := by
  classical
  let S : Finset ExaThreePoint :=
    (u.levelSet 0).isCompact.finite_of_discrete.toFinset ∪
      (v.levelSet 0).isCompact.finite_of_discrete.toFinset
  have hS : S.Nonempty := let ⟨x₀, hx₀⟩ := (u.levelSet 0).nonempty
    ⟨x₀, Finset.mem_union_left _
      ((u.levelSet 0).isCompact.finite_of_discrete.mem_toFinset.mpr hx₀)⟩
  let β : ℝ := S.sup' hS (fun x ↦ |u x - v x|)
  obtain ⟨z, _, hmax⟩ := Finset.exists_mem_eq_sup' hS (fun x ↦ |u x - v x|)
  have hβ0 : 0 ≤ β := by dsimp only [β]; rw [hmax]; exact abs_nonneg _
  have hβ1 : β ≤ 1 := Finset.sup'_le hS _ fun x _ ↦ by
    have hu0 : 0 ≤ u x := u.nonneg x
    have hu1 : u x ≤ 1 := u.le_one x
    have hv0 : 0 ≤ v x := v.nonneg x
    have hv1 : v x ≤ 1 := v.le_one x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hle : ∀ x : ExaThreePoint, |u x - v x| ≤ β := fun x ↦ by
    by_cases hx : x ∈ S
    · exact Finset.le_sup' (fun x ↦ |u x - v x|) hx
    · have hux : u x = 0 := le_antisymm (not_lt.mp fun h ↦ hx (Finset.mem_union_left _
        ((u.levelSet 0).isCompact.finite_of_discrete.mem_toFinset.mpr
          ((mem_levelSet_zero_iff_of_discrete u x).mpr h)))) (u.nonneg x)
      have hvx : v x = 0 := le_antisymm (not_lt.mp fun h ↦ hx (Finset.mem_union_right _
        ((v.levelSet 0).isCompact.finite_of_discrete.mem_toFinset.mpr
          ((mem_levelSet_zero_iff_of_discrete v x).mpr h)))) (v.nonneg x)
      simp [hux, hvx, hβ0]
  have hcases : u z - v z = β ∨ v z - u z = β := by
    rcases abs_cases (u z - v z) with ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl (hmax.trans h).symm
    · exact Or.inr (by linarith [hmax.trans h])
  exact ⟨β, z, hβ0, hβ1, hle, hcases⟩

private lemma le_distEndograph_zadehMap_of_inj {g : C(ExaThreePoint, ExaThreePoint)}
    (hg : Function.Injective g) {w₁ w₂ : NormalFuzzySet ExaThreePoint} {β : ℝ}
    (hβ1 : β ≤ 1) {z : ExaThreePoint} (hz : w₁ z - w₂ z = β) :
    β ≤ distEndograph (zadehMap g w₁) (zadehMap g w₂) := by
  by_contra! hlt
  have hz_mem : (g z, w₁.toUnitInterval z) ∈ (zadehMap g w₁).endograph.1 := by
    rw [mem_endograph_iff, zadehMap_apply_of_injective hg]; rfl
  rcases ((distEndograph_le_iff (distEndograph_nonneg (zadehMap g w₁) (zadehMap g w₂))).mp
    le_rfl).1 hz_mem with ⟨⟨y, γ⟩, hyγ, hdist⟩
  rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq] at hdist
  have hlt_max := max_lt_iff.mp (hdist.trans_lt hlt)
  by_cases hy : y = g z
  · subst hy
    have hγ_le : (γ : ℝ) ≤ w₂ z := by
      simpa only [zadehMap_apply_of_injective hg] using mem_endograph_iff.mp hyγ
    have hdiff : β ≤ |(w₁.toUnitInterval z : ℝ) - (γ : ℝ)| := by
      rw [NormalFuzzySet.coe_toUnitInterval]; exact le_trans (by linarith) (le_abs_self _)
    linarith [hlt_max.2]
  · have h1 : 1 ≤ dist (g z) y := exaThreePoint_one_le_dist_of_ne (Ne.symm hy)
    linarith [hlt_max.1]

private lemma endograph_subset_closedThickening_zadehMap_of_inj
    {g : C(ExaThreePoint, ExaThreePoint)} (hg : Function.Injective g)
    {w₁ w₂ : NormalFuzzySet ExaThreePoint} {β : ℝ} (hβ : ∀ x : ExaThreePoint, |w₁ x - w₂ x| ≤ β) :
    ((zadehMap g w₁).endograph.1 : Set (ExaThreePoint × unitInterval)) ⊆
      closedThickening ((zadehMap g w₂).endograph.1 : Set (ExaThreePoint × unitInterval)) β := by
  rintro ⟨y, α⟩ hyα
  have hα_le : (α : ℝ) ≤ zadehMap g w₁ y := mem_endograph_iff.mp hyα
  by_cases hw₂ : (α : ℝ) ≤ zadehMap g w₂ y
  · exact ⟨(y, α), mem_endograph_iff.mpr hw₂, by simpa using (abs_nonneg _).trans (hβ default)⟩
  · push Not at hw₂
    have hy_lvl : y ∈ ((zadehMap g w₁).levelSet 0 : Set ExaThreePoint) :=
      (mem_levelSet_zero_iff_of_discrete _ y).mpr
        (lt_of_le_of_lt ((zadehMap g w₂).nonneg y) (hw₂.trans_le hα_le))
    rw [levelSet_zadehMap, coe_hyperMap_apply] at hy_lvl; rcases hy_lvl with ⟨y₀, -, rfl⟩
    refine ⟨(g y₀, (zadehMap g w₂).toUnitInterval (g y₀)), mem_endograph_iff.mpr le_rfl, ?_⟩
    rw [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, dist_self, max_eq_right (abs_nonneg _),
      NormalFuzzySet.coe_toUnitInterval, zadehMap_apply_of_injective hg]
    rw [zadehMap_apply_of_injective hg] at hα_le hw₂
    have hdiff : |(α : ℝ) - w₂ y₀| ≤ |w₁ y₀ - w₂ y₀| := by
      rw [abs_of_pos (sub_pos.mpr hw₂), abs_of_nonneg (by linarith)]; linarith
    exact hdiff.trans (hβ y₀)

private lemma distEndograph_zadehMap_eq_beta {g : C(ExaThreePoint, ExaThreePoint)}
    (hg : Function.Injective g) {u v : NormalFuzzySet ExaThreePoint} {β : ℝ} {z : ExaThreePoint}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (hle : ∀ x : ExaThreePoint, |u x - v x| ≤ β)
    (hz : u z - v z = β ∨ v z - u z = β) :
    distEndograph (zadehMap g u) (zadehMap g v) = β := by
  refine le_antisymm ((distEndograph_le_iff hβ0).mpr
      ⟨endograph_subset_closedThickening_zadehMap_of_inj hg hle,
       endograph_subset_closedThickening_zadehMap_of_inj hg fun x ↦ by
         rw [abs_sub_comm]; exact hle x⟩) ?_
  rcases hz with hzu | hzv
  · exact le_distEndograph_zadehMap_of_inj hg hβ1 hzu
  · rw [distEndograph_comm]; exact le_distEndograph_zadehMap_of_inj hg hβ1 hzv

/-- The endograph extension `zadehEndograph exaThreeMap` is an `Isometry`. -/
theorem isometry_zadehEndograph_exaThreeMap : Isometry (zadehEndograph exaThreeMap) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  rcases u with ⟨u₀⟩; rcases v with ⟨v₀⟩
  obtain ⟨β, z, hβ0, hβ1, hle, hz⟩ := sup_abs_sub_normalFuzzySet u₀ v₀
  rw [zadehEndograph_apply_ofFuzzy, zadehEndograph_apply_ofFuzzy, FuzzyEndograph.dist_ofFuzzy,
    FuzzyEndograph.dist_ofFuzzy]
  have h1 := distEndograph_zadehMap_eq_beta exaThreeMap_injective hβ0 hβ1 hle hz
  have h0 := distEndograph_zadehMap_eq_beta (g := ContinuousMap.id ExaThreePoint)
    Function.injective_id hβ0 hβ1 hle hz
  rw [zadehMap_id, zadehMap_id] at h0; exact h1.trans h0.symm

/-- The endograph extension `zadehEndograph exaThreeMap` admits no `D3` pair. -/
theorem not_isDC3Pair_zadehEndograph_exaThreeMap (u v : FuzzyEndograph ExaThreePoint) :
    ¬ IsDC3Pair (⇑(zadehEndograph exaThreeMap)) u v := by
  by_cases huv : u = v
  · subst huv; exact fun h ↦ h.ne rfl
  · have hconst : ∀ j : ℕ,
        dist ((⇑(zadehEndograph exaThreeMap))^[j] u) ((⇑(zadehEndograph exaThreeMap))^[j] v) =
          dist u v := fun j ↦ by
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          isometry_zadehEndograph_exaThreeMap.dist_eq, ih]
    exact (not_isLiYorkePair_and_not_isDC3Pair_of_const_pos_dist (dist_pos.mpr huv) hconst).2

/-- Disjoint singleton crisp fuzzy sets on `ExaThreePoint` are distinct and attain the boundary
supremum `sSup_x |u x - v x| = 1`. -/
theorem exaThree_charFuzzy_sup_abs_sub_eq_one :
    charFuzzy (singletonCompact (⟨0, 0⟩ : ExaThreePoint)) ≠
      charFuzzy (singletonCompact ⟨0, 1⟩) ∧
    sSup (Set.range fun x : ExaThreePoint ↦
      |charFuzzy (singletonCompact ⟨0, 0⟩) x - charFuzzy (singletonCompact ⟨0, 1⟩) x|) = 1 := by
  have hpq : (⟨0, 0⟩ : ExaThreePoint) ≠ ⟨0, 1⟩ :=
    fun h ↦ zero_ne_one (congrArg (fun p : ExaThreePoint ↦ (p.snd : ℝ)) h)
  let u := charFuzzy (singletonCompact (⟨0, 0⟩ : ExaThreePoint))
  let v := charFuzzy (singletonCompact (⟨0, 1⟩ : ExaThreePoint))
  have hubnd : ∀ x : ExaThreePoint, |u x - v x| ≤ 1 := fun x ↦ by
    have hu0 : 0 ≤ u x := u.nonneg x
    have hu1 : u x ≤ 1 := u.le_one x
    have hv0 : 0 ≤ v x := v.nonneg x
    have hv1 : v x ≤ 1 := v.le_one x
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h00 : |u ⟨0, 0⟩ - v ⟨0, 0⟩| = 1 := by
    have hu : u ⟨0, 0⟩ = 1 := charFuzzy_apply_of_mem (mem_singletonCompact_iff.mpr rfl)
    have hv : v ⟨0, 0⟩ = 0 := charFuzzy_apply_of_notMem (by simp [hpq])
    simp [hu, hv]
  exact ⟨fun h ↦ hpq (singletonCompact_injective (charFuzzy_injective h)),
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hubnd x))
      (le_csSup ⟨1, by rintro _ ⟨x, rfl⟩; exact hubnd x⟩ ⟨⟨0, 0⟩, h00⟩)⟩

end ExampleThree


end Papers.arxiv_2510_20240
