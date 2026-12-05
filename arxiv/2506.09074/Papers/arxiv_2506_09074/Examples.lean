module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassan Khandani, "Fixed Points of
   Meir-Keeler and Leader Contractions with bounded orbits in b-Metric Spaces",
   arXiv:2506.09074, https://arxiv.org/abs/2506.09074. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_09074.Hierarchy
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Examples and Strict Containment Summary

This module formalizes Section 3 of Hassan Khandani, *"Fixed Points of
Meir-Keeler and Leader Contractions with bounded orbits in b-Metric Spaces"* (`arXiv:2506.09074`),
together with the combined strict-containment statement of Proposition 2.1 and
Figure 1.

## Main declarations

- `harmonicPartialSum`, `HarmonicCarrier`, `harmonicShift`,
  `not_isBoundedSet_picardOrbit_harmonicShift`, `not_hasBoundedOrbits_harmonicShift`,
  `not_hasBoundedOrbits_harmonicShift_dist`:
  Example 1, showing that the shift on the harmonic-series space of Lu et al.
  has an unbounded Picard orbit and hence does not satisfy the bounded-orbit hypothesis of the
  fixed-point theorem.
- `LeaderExDomain`, `leaderExMap`, `dist_iterate_leaderExMap_le`,
  `isLeaderContraction_leaderExMap`, `not_isNonexpansive_leaderExMap`,
  `exists_leader_not_nonexpansiveLeader`: Example 2, exhibiting a Leader
  contraction on $[0, 3/4]$ that fails to be non-expansive ($\mathrm{N.Le} \subsetneq \mathrm{Le}$).
- `contraction_hierarchy_proper_containments`: combined strict inclusions
  $\mathrm{BW} \subsetneq \mathrm{MK}$, $\mathrm{Ma} \subsetneq \mathrm{N.Le}$,
  $\mathrm{MK} \subsetneq \mathrm{N.Le}$, and $\mathrm{N.Le} \subsetneq \mathrm{Le}$ from
  Proposition 2.1 and Figure 1.

## Source correspondence

- `Bounded_orbits.tex`:
  - Example 1 (`\label{lu-exm}`, lines 331–342): `harmonicPartialSum`,
    `HarmonicCarrier`, `harmonicShift`, `not_isBoundedSet_picardOrbit_harmonicShift`,
    `not_hasBoundedOrbits_harmonicShift`, `not_hasBoundedOrbits_harmonicShift_dist`.
  - Example 2 (`\label{leader-exm}`, lines 344–384): `LeaderExDomain`, `leaderExMap`,
    `dist_iterate_leaderExMap_eq_of_le_half`, `dist_iterate_leaderExMap_eq_of_gt_half`,
    `dist_iterate_leaderExMap_le`, `isLeaderContraction_leaderExMap`,
    `tendsto_leaderExMap_seq_dist`, `tendsto_leaderExMap_seq_map_dist`,
    `not_isNonexpansive_leaderExMap`, `exists_leader_not_nonexpansiveLeader`.
  - Proposition 2.1 (`\label{proper}`, lines 204–211) and Figure 1 (`\label{nle:diagram}`,
    lines 387–395): `contraction_hierarchy_proper_containments`.
-/

public section

namespace Papers.arxiv_2506_09074

open Filter Set
open scoped Topology

section LuExample

/-- The $(n + 1)$-st harmonic partial sum $s_n = \sum_{k=0}^{n} \frac{1}{k + 1}$. -/
@[expose] noncomputable def harmonicPartialSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1)

/-- Explicit unfolding of `harmonicPartialSum`. -/
lemma harmonicPartialSum_def (n : ℕ) :
    harmonicPartialSum n = ∑ k ∈ Finset.range (n + 1), 1 / ((k : ℝ) + 1) := rfl

/-- Base value $s_0 = 1$. -/
@[simp]
lemma harmonicPartialSum_zero : harmonicPartialSum 0 = 1 := by
  simp [harmonicPartialSum_def]

/-- Recurrence $s_{n + 1} = s_n + \frac{1}{n + 2}$. -/
lemma harmonicPartialSum_succ (n : ℕ) :
    harmonicPartialSum (n + 1) = harmonicPartialSum n + 1 / ((n : ℝ) + 2) := by
  simp only [harmonicPartialSum_def, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  ring

/-- The sequence of harmonic partial sums $(s_n)_{n \in \mathbb{N}}$ is strictly increasing. -/
theorem strictMono_harmonicPartialSum : StrictMono harmonicPartialSum := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [harmonicPartialSum_succ]
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

/-- Dyadic lower bound $s_{2^k - 1} \ge 1 + k / 2$ for all $k \in \mathbb{N}$. -/
theorem harmonicPartialSum_two_pow_sub_one_ge (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ harmonicPartialSum (2 ^ k - 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hsub : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel hpow_pos
    have heq : harmonicPartialSum (2 ^ (m + 1) - 1) =
        harmonicPartialSum (2 ^ m - 1) +
          ∑ j ∈ Finset.range (2 ^ m), 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      simp only [harmonicPartialSum_def]
      have hidx : 2 ^ (m + 1) - 1 + 1 = (2 ^ m - 1 + 1) + 2 ^ m := by omega
      rw [hidx, Finset.sum_range_add, hsub]
    have hterm : ∀ j ∈ Finset.range (2 ^ m),
        (1 : ℝ) / (2 ^ (m + 1) : ℝ) ≤ 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      intro j hj
      have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
      have hden_pos : (0 : ℝ) < ((2 ^ m + j : ℕ) : ℝ) + 1 := by positivity
      have hden_le : ((2 ^ m + j : ℕ) : ℝ) + 1 ≤ (2 ^ (m + 1) : ℝ) := by
        have hnat : (2 ^ m + j) + 1 ≤ 2 ^ (m + 1) := by omega
        exact_mod_cast hnat
      exact one_div_le_one_div_of_le hden_pos hden_le
    have hsum_ge : (1 : ℝ) / 2 ≤
        ∑ j ∈ Finset.range (2 ^ m), 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      have h1 := Finset.sum_le_sum hterm
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow,
        Nat.cast_ofNat] at h1
      have hpow_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
      have hcalc : (2 : ℝ) ^ m * (1 / (2 ^ (m + 1) : ℝ)) = 1 / 2 := by
        rw [pow_succ]
        field_simp [hpow_ne]
      linarith
    rw [heq]
    have hm_half : 1 + ((m + 1 : ℕ) : ℝ) / 2 = (1 + (m : ℝ) / 2) + 1 / 2 := by
      push_cast; ring
    linarith

/-- The carrier set $X = \{s_n \mid n \in \mathbb{N}\} \subset \mathbb{R}$ of Example 1. -/
abbrev HarmonicCarrier : Type := Set.range harmonicPartialSum

/-- Canonical element $s_n \in X$ in `HarmonicCarrier`. -/
@[expose] noncomputable def harmonicPt (n : ℕ) : HarmonicCarrier :=
  ⟨harmonicPartialSum n, ⟨n, rfl⟩⟩

/-- Every element of `HarmonicCarrier` has a unique harmonic index. -/
@[expose] noncomputable def harmonicIndex (x : HarmonicCarrier) : ℕ :=
  Classical.choose x.2

@[simp]
lemma harmonicPartialSum_harmonicIndex (x : HarmonicCarrier) :
    harmonicPartialSum (harmonicIndex x) = (x : ℝ) :=
  Classical.choose_spec x.2

@[simp]
lemma harmonicIndex_harmonicPt (n : ℕ) : harmonicIndex (harmonicPt n) = n :=
  strictMono_harmonicPartialSum.injective (harmonicPartialSum_harmonicIndex (harmonicPt n))

/-- The forward shift $T(s_n) = s_{n+1}$ on `HarmonicCarrier`. -/
@[expose] noncomputable def harmonicShift (x : HarmonicCarrier) : HarmonicCarrier :=
  harmonicPt (harmonicIndex x + 1)

/-- Explicit unfolding of `harmonicShift`. -/
lemma harmonicShift_def (x : HarmonicCarrier) :
    harmonicShift x = harmonicPt (harmonicIndex x + 1) := rfl

/-- Action of `harmonicShift` on $s_n$. -/
@[simp]
lemma harmonicShift_harmonicPt (n : ℕ) :
    harmonicShift (harmonicPt n) = harmonicPt (n + 1) := by
  simp [harmonicShift_def]

/-- Iterates of `harmonicShift` starting at $s_0 = 1$ traverse all $s_n$. -/
@[simp]
lemma iterate_harmonicShift_zero (n : ℕ) :
    (harmonicShift^[n]) (harmonicPt 0) = harmonicPt n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, harmonicShift_harmonicPt]

/-- `harmonicShift` has no fixed point on `HarmonicCarrier`. -/
theorem not_isFixedPt_harmonicShift (x : HarmonicCarrier) :
    ¬ Function.IsFixedPt harmonicShift x := by
  intro hfix
  have hval : (harmonicShift x : ℝ) = (x : ℝ) := congr_arg Subtype.val hfix
  rw [harmonicShift_def] at hval
  change harmonicPartialSum (harmonicIndex x + 1) = (x : ℝ) at hval
  rw [harmonicPartialSum_succ, harmonicPartialSum_harmonicIndex] at hval
  have hpos : (0 : ℝ) < 1 / ((harmonicIndex x : ℝ) + 2) := by positivity
  linarith

/-- The Picard orbit $\mathcal{O}_T(s_0)$ equals the entire space `HarmonicCarrier`. -/
theorem picardOrbit_harmonicShift_zero :
    picardOrbit harmonicShift (harmonicPt 0) = Set.univ := by
  ext x
  simp only [mem_picardOrbit_iff, mem_univ, iff_true]
  refine ⟨harmonicIndex x, ?_⟩
  rw [iterate_harmonicShift_zero]
  ext
  simp [harmonicPt]

/-- Under Lu et al.'s comparison condition $|x - y| / 2 \le \Delta(x, y) \le |x - y|$, the
Picard orbit $\mathcal{O}_T(s_0)$ is unbounded in $(X, \Delta)$. -/
theorem not_isBoundedSet_picardOrbit_harmonicShift {d : HarmonicCarrier → HarmonicCarrier → ℝ}
    (hd_comp : ∀ x y : HarmonicCarrier,
      |(x : ℝ) - (y : ℝ)| / 2 ≤ d x y ∧ d x y ≤ |(x : ℝ) - (y : ℝ)|) :
    ¬ BMetric.IsBoundedSet d (picardOrbit harmonicShift (harmonicPt 0)) := by
  rintro ⟨M, _, hM⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (4 * M)
  have hmem0 : harmonicPt 0 ∈ picardOrbit harmonicShift (harmonicPt 0) :=
    iterate_mem_picardOrbit harmonicShift (harmonicPt 0) 0
  have hmemk : harmonicPt (2 ^ k - 1) ∈ picardOrbit harmonicShift (harmonicPt 0) := by
    rw [← iterate_harmonicShift_zero (2 ^ k - 1)]
    exact iterate_mem_picardOrbit harmonicShift (harmonicPt 0) (2 ^ k - 1)
  have hdist_le : d (harmonicPt (2 ^ k - 1)) (harmonicPt 0) ≤ M :=
    hM _ hmemk _ hmem0
  have hlow := (hd_comp (harmonicPt (2 ^ k - 1)) (harmonicPt 0)).1
  have hs0 : (harmonicPt 0 : ℝ) = 1 := harmonicPartialSum_zero
  have hsk : 1 + (k : ℝ) / 2 ≤ (harmonicPt (2 ^ k - 1) : ℝ) :=
    harmonicPartialSum_two_pow_sub_one_ge k
  have habs : 1 + (k : ℝ) / 2 - 1 ≤
      |(harmonicPt (2 ^ k - 1) : ℝ) - (harmonicPt 0 : ℝ)| := by
    rw [hs0, abs_of_nonneg (by linarith)]
    linarith
  linarith

/-- Consequently, `harmonicShift` does not satisfy the bounded-orbits hypothesis of Theorem 2.2
for any distance `d` satisfying Lu et al.'s comparison condition. -/
theorem not_hasBoundedOrbits_harmonicShift {d : HarmonicCarrier → HarmonicCarrier → ℝ}
    (hd_comp : ∀ x y : HarmonicCarrier,
      |(x : ℝ) - (y : ℝ)| / 2 ≤ d x y ∧ d x y ≤ |(x : ℝ) - (y : ℝ)|) :
    ¬ HasBoundedOrbits d harmonicShift := by
  intro hbdd
  exact not_isBoundedSet_picardOrbit_harmonicShift hd_comp (hbdd (harmonicPt 0))

/-- Non-vacuity witness for Example 1: the Euclidean metric `dist` on
`HarmonicCarrier` satisfies the comparison inequality `\label{bounded_1}`, so `harmonicShift`
fails `HasBoundedOrbits` with respect to `dist`. -/
theorem not_hasBoundedOrbits_harmonicShift_dist :
    ¬ HasBoundedOrbits (dist : HarmonicCarrier → HarmonicCarrier → ℝ) harmonicShift :=
  not_hasBoundedOrbits_harmonicShift fun x y ↦ by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact ⟨by linarith [abs_nonneg ((x : ℝ) - (y : ℝ))], le_rfl⟩

end LuExample

section LeaderExample

/-- The closed interval $[0, 3/4] \subset \mathbb{R}$ of Example 2. -/
abbrev LeaderExDomain : Type := Set.Icc (0 : ℝ) (3 / 4)

/-- The piecewise affine mapping $T : [0, 3/4] \to [0, 3/4]$ of Example 2:
$T(x) = x / 3$ for $x \in [0, 1/2]$ and $T(x) = x / 3 + 1/4$ for $x \in (1/2, 3/4]$. -/
@[expose] noncomputable def leaderExMap (x : LeaderExDomain) : LeaderExDomain :=
  if hx : (x : ℝ) ≤ 1 / 2 then
    ⟨(x : ℝ) / 3, by linarith [x.2.1], by linarith⟩
  else
    ⟨(x : ℝ) / 3 + 1 / 4, by linarith [x.2.1], by linarith [x.2.2]⟩

/-- Explicit unfolding of `leaderExMap`. -/
lemma leaderExMap_def (x : LeaderExDomain) :
    leaderExMap x =
      if hx : (x : ℝ) ≤ 1 / 2 then
        ⟨(x : ℝ) / 3, by linarith [x.2.1], by linarith⟩
      else
        ⟨(x : ℝ) / 3 + 1 / 4, by linarith [x.2.1], by linarith [x.2.2]⟩ := rfl

/-- Evaluation of `leaderExMap` on $[0, 1/2]$. -/
lemma leaderExMap_val_of_le_half {x : LeaderExDomain} (hx : (x : ℝ) ≤ 1 / 2) :
    (leaderExMap x : ℝ) = (x : ℝ) / 3 := by
  rw [leaderExMap_def]
  split_ifs
  rfl

/-- Evaluation of `leaderExMap` on $(1/2, 3/4]$. -/
lemma leaderExMap_val_of_gt_half {x : LeaderExDomain} (hx : 1 / 2 < (x : ℝ)) :
    (leaderExMap x : ℝ) = (x : ℝ) / 3 + 1 / 4 := by
  rw [leaderExMap_def]
  split_ifs with h
  · linarith
  · rfl

/-- Every output of `leaderExMap` lies in $[0, 1/2]$. -/
theorem leaderExMap_val_le_half (x : LeaderExDomain) : (leaderExMap x : ℝ) ≤ 1 / 2 := by
  by_cases hx : (x : ℝ) ≤ 1 / 2
  · rw [leaderExMap_val_of_le_half hx]; linarith
  · rw [leaderExMap_val_of_gt_half (not_le.mp hx)]; linarith [x.2.2]

/-- For every $n \ge 0$ and $x \in [0, 3/4]$, $(T^{n+1} x) = (Tx) / 3^n$. -/
theorem iterate_succ_leaderExMap_val (n : ℕ) (x : LeaderExDomain) :
    ((leaderExMap^[n + 1]) x : ℝ) = (leaderExMap x : ℝ) / (3 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hle : ((leaderExMap^[k + 1]) x : ℝ) ≤ 1 / 2 := by
      rw [ih]
      have hpos : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hdiv : (leaderExMap x : ℝ) / (3 : ℝ) ^ k ≤ (leaderExMap x : ℝ) :=
        div_le_self (leaderExMap x).2.1 hpos
      exact hdiv.trans (leaderExMap_val_le_half x)
    rw [Function.iterate_succ_apply', leaderExMap_val_of_le_half hle, ih, pow_succ]
    ring

/-- Iterate distance identity when both $x, y \in [0, 1/2]$ and $n \ge 1$. -/
theorem dist_iterate_leaderExMap_eq_of_le_half {n : ℕ} (hn : 1 ≤ n) {x y : LeaderExDomain}
    (hx : (x : ℝ) ≤ 1 / 2) (hy : (y : ℝ) ≤ 1 / 2) :
    dist ((leaderExMap^[n]) x) ((leaderExMap^[n]) y) = dist x y / (3 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    iterate_succ_leaderExMap_val k x, iterate_succ_leaderExMap_val k y,
    leaderExMap_val_of_le_half hx, leaderExMap_val_of_le_half hy]
  have hrew : ((x : ℝ) / 3) / (3 : ℝ) ^ k - ((y : ℝ) / 3) / (3 : ℝ) ^ k =
      ((x : ℝ) - (y : ℝ)) / (3 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; ring
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k + 1))]

/-- Iterate distance identity when both $x, y \in (1/2, 3/4]$ and $n \ge 1$. -/
theorem dist_iterate_leaderExMap_eq_of_gt_half {n : ℕ} (hn : 1 ≤ n) {x y : LeaderExDomain}
    (hx : 1 / 2 < (x : ℝ)) (hy : 1 / 2 < (y : ℝ)) :
    dist ((leaderExMap^[n]) x) ((leaderExMap^[n]) y) = dist x y / (3 : ℝ) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    iterate_succ_leaderExMap_val k x, iterate_succ_leaderExMap_val k y,
    leaderExMap_val_of_gt_half hx, leaderExMap_val_of_gt_half hy]
  have hrew : ((x : ℝ) / 3 + 1 / 4) / (3 : ℝ) ^ k - ((y : ℝ) / 3 + 1 / 4) / (3 : ℝ) ^ k =
      ((x : ℝ) - (y : ℝ)) / (3 : ℝ) ^ (k + 1) := by
    rw [pow_succ]; ring
  rw [hrew, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (3 : ℝ) ^ (k + 1))]

/-- General iterate distance bound
$|T^n x - T^n y| \le \frac{|x - y|}{3^n} + \frac{1}{4 \cdot 3^{n-1}}$ for all $n \ge 1$ and
$x, y \in [0, 3/4]$ (covering all $n \ge 3$ in Example 2). -/
theorem dist_iterate_leaderExMap_le {n : ℕ} (hn : 1 ≤ n) (x y : LeaderExDomain) :
    dist ((leaderExMap^[n]) x) ((leaderExMap^[n]) y) ≤
      dist x y / (3 : ℝ) ^ n + 1 / (4 * (3 : ℝ) ^ (n - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    iterate_succ_leaderExMap_val k x, iterate_succ_leaderExMap_val k y]
  have hpow_pos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
  have hdiv_eq : |(leaderExMap x : ℝ) / (3 : ℝ) ^ k - (leaderExMap y : ℝ) / (3 : ℝ) ^ k| =
      |(leaderExMap x : ℝ) - (leaderExMap y : ℝ)| / (3 : ℝ) ^ k := by
    rw [← sub_div, abs_div, abs_of_pos hpow_pos]
  rw [hdiv_eq]
  have hstep : |(leaderExMap x : ℝ) - (leaderExMap y : ℝ)| ≤
      |(x : ℝ) - (y : ℝ)| / 3 + 1 / 4 := by
    by_cases hx : (x : ℝ) ≤ 1 / 2 <;> by_cases hy : (y : ℝ) ≤ 1 / 2
    · rw [leaderExMap_val_of_le_half hx, leaderExMap_val_of_le_half hy, ← sub_div, abs_div,
        abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
    · rw [leaderExMap_val_of_le_half hx, leaderExMap_val_of_gt_half (not_le.mp hy)]
      have hrew : (x : ℝ) / 3 - ((y : ℝ) / 3 + 1 / 4) = ((x : ℝ) - (y : ℝ)) / 3 - 1 / 4 := by ring
      rw [hrew]
      have htri : |((x : ℝ) - (y : ℝ)) / 3 - 1 / 4| ≤
          |((x : ℝ) - (y : ℝ)) / 3| + |(1 / 4 : ℝ)| := abs_sub _ _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
      exact htri
    · rw [leaderExMap_val_of_gt_half (not_le.mp hx), leaderExMap_val_of_le_half hy]
      have hrew : ((x : ℝ) / 3 + 1 / 4) - (y : ℝ) / 3 = ((x : ℝ) - (y : ℝ)) / 3 + 1 / 4 := by ring
      rw [hrew]
      have htri : |((x : ℝ) - (y : ℝ)) / 3 + 1 / 4| ≤
          |((x : ℝ) - (y : ℝ)) / 3| + |(1 / 4 : ℝ)| := abs_add_le _ _
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3),
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at htri
      exact htri
    · rw [leaderExMap_val_of_gt_half (not_le.mp hx), leaderExMap_val_of_gt_half (not_le.mp hy)]
      have hrew : ((x : ℝ) / 3 + 1 / 4) - ((y : ℝ) / 3 + 1 / 4) =
          ((x : ℝ) - (y : ℝ)) / 3 := by ring
      rw [hrew, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      linarith
  calc
    |(leaderExMap x : ℝ) - (leaderExMap y : ℝ)| / (3 : ℝ) ^ k ≤
        (|(x : ℝ) - (y : ℝ)| / 3 + 1 / 4) / (3 : ℝ) ^ k :=
      div_le_div_of_nonneg_right hstep hpow_pos.le
    _ = |(x : ℝ) - (y : ℝ)| / (3 : ℝ) ^ (k + 1) + 1 / (4 * (3 : ℝ) ^ k) := by
      rw [pow_succ]; ring

private lemma nat_add_one_le_three_pow (m : ℕ) : (m : ℝ) + 1 ≤ (3 : ℝ) ^ m := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    calc
      ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 := by push_cast; ring
      _ ≤ 3 * ((k : ℝ) + 1) := by linarith
      _ ≤ 3 * (3 : ℝ) ^ k := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (3 : ℝ) ^ (k + 1) := by rw [pow_succ]; ring

/-- `leaderExMap` is a Leader contraction on $[0, 3/4]$, following the exact choices of $r$ and
$\delta = (3^r / 2 - 1) \varepsilon$ in Example 2. -/
theorem isLeaderContraction_leaderExMap :
    IsLeaderContraction (dist : LeaderExDomain → LeaderExDomain → ℝ) leaderExMap := by
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * ε))
  let r : ℕ := m + 1
  have hr1 : 1 ≤ r := Nat.le_add_left 1 m
  have h3m_ge : (m : ℝ) + 1 ≤ (3 : ℝ) ^ m := nat_add_one_le_three_pow m
  have h3m_pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
  have h4_3m_gt : 1 / (2 * ε) < (3 : ℝ) ^ m := lt_of_lt_of_le (by linarith) h3m_ge
  have htail : 1 / (4 * (3 : ℝ) ^ (r - 1)) < ε / 2 := by
    simp only [r, Nat.add_sub_cancel]
    rw [div_lt_iff₀ (by positivity)]
    have hmul := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp h4_3m_gt
    nlinarith
  have h3r_gt : (2 : ℝ) < (3 : ℝ) ^ r := by
    have : (3 : ℝ) ^ (1 : ℕ) ≤ (3 : ℝ) ^ r := pow_le_pow_right₀ (by norm_num) hr1
    norm_num at this
    linarith
  let δ : ℝ := ((3 : ℝ) ^ r / 2 - 1) * ε
  have hδ : 0 < δ := mul_pos (by linarith) hε
  refine ⟨δ, hδ, r, hr1, fun x y hxy ↦ ?_⟩
  have hbound := dist_iterate_leaderExMap_le hr1 x y
  have h3r_pos : (0 : ℝ) < (3 : ℝ) ^ r := by positivity
  have hdiv_lt : dist x y / (3 : ℝ) ^ r < ε / 2 := by
    rw [div_lt_iff₀ h3r_pos]
    have hsum : ε + δ = ((3 : ℝ) ^ r / 2) * ε := by dsimp [δ]; ring
    rw [hsum] at hxy
    linarith
  linarith

/-- Sequence $y_k = \frac{1}{2} + \frac{1}{k + 4} \in [0, 3/4]$ used in Example 2 to show failure
of non-expansiveness at $x = 1/2$. -/
@[expose] noncomputable def leaderExSeq (k : ℕ) : LeaderExDomain :=
  ⟨1 / 2 + 1 / ((k : ℝ) + 4), by positivity, by
    have hle : 1 / ((k : ℝ) + 4) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith⟩

/-- The distinguished point $x_0 = 1/2 \in [0, 3/4]$. -/
@[expose] noncomputable def leaderExHalf : LeaderExDomain :=
  ⟨1 / 2, by norm_num, by norm_num⟩

/-- As $k \to \infty$, $\mathrm{dist}(1/2, y_k) = \frac{1}{k + 4} \to 0$. -/
theorem tendsto_leaderExMap_seq_dist :
    Tendsto (fun k : ℕ ↦ dist leaderExHalf (leaderExSeq k)) atTop (nhds 0) := by
  have heq : (fun k : ℕ ↦ dist leaderExHalf (leaderExSeq k)) =
      fun k : ℕ ↦ 1 / ((k : ℝ) + 4) := by
    ext k
    rw [Subtype.dist_eq, Real.dist_eq]
    dsimp [leaderExHalf, leaderExSeq]
    rw [show (1 / 2 : ℝ) - (1 / 2 + 1 / ((k : ℝ) + 4)) = -(1 / ((k : ℝ) + 4)) by ring,
      abs_neg, abs_of_pos (by positivity)]
  rw [heq]
  exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop)

/-- As $k \to \infty$,
$\mathrm{dist}(T(1/2), T(y_k)) = \frac{1}{4} + \frac{1}{3(k + 4)} \to \frac{1}{4}$. -/
theorem tendsto_leaderExMap_seq_map_dist :
    Tendsto (fun k : ℕ ↦ dist (leaderExMap leaderExHalf) (leaderExMap (leaderExSeq k)))
      atTop (nhds (1 / 4)) := by
  have heq : (fun k : ℕ ↦ dist (leaderExMap leaderExHalf) (leaderExMap (leaderExSeq k))) =
      fun k : ℕ ↦ 1 / 4 + 1 / (3 * ((k : ℝ) + 4)) := by
    ext k
    have hhalf : (leaderExHalf : ℝ) ≤ 1 / 2 := le_rfl
    have hgt : 1 / 2 < (leaderExSeq k : ℝ) := by
      dsimp [leaderExSeq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 4) by positivity]
    rw [Subtype.dist_eq, Real.dist_eq, leaderExMap_val_of_le_half hhalf,
      leaderExMap_val_of_gt_half hgt]
    dsimp [leaderExHalf, leaderExSeq]
    have hden : (k : ℝ) + 4 ≠ 0 := by positivity
    have hrew : (1 / 2 : ℝ) / 3 - ((1 / 2 + 1 / ((k : ℝ) + 4)) / 3 + 1 / 4) =
        -(1 / 4 + 1 / (3 * ((k : ℝ) + 4))) := by
      field_simp [hden]
      ring
    rw [hrew, abs_neg, abs_of_pos (by positivity)]
  rw [heq]
  have htail : Tendsto (fun k : ℕ ↦ 1 / (3 * ((k : ℝ) + 4))) atTop (nhds 0) := by
    have hden : Tendsto (fun k : ℕ ↦ 3 * ((k : ℝ) + 4)) atTop atTop :=
      (tendsto_atTop_add_const_right atTop (4 : ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    exact (tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden
  simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).add htail

/-- `leaderExMap` is not non-expansive on $[0, 3/4]$ (even at $k = 0$,
$\mathrm{dist}(T(1/2), T(3/4)) = 1/3 > 1/4 = \mathrm{dist}(1/2, 3/4)$). -/
theorem not_isNonexpansive_leaderExMap :
    ¬ IsNonexpansive (dist : LeaderExDomain → LeaderExDomain → ℝ) leaderExMap := by
  intro hne
  have h0 := hne leaderExHalf (leaderExSeq 0)
  have hhalf : (leaderExHalf : ℝ) ≤ 1 / 2 := le_rfl
  have hgt : 1 / 2 < (leaderExSeq 0 : ℝ) := by dsimp [leaderExSeq]; norm_num
  rw [Subtype.dist_eq, Subtype.dist_eq, Real.dist_eq, Real.dist_eq,
    leaderExMap_val_of_le_half hhalf, leaderExMap_val_of_gt_half hgt] at h0
  dsimp [leaderExHalf, leaderExSeq] at h0
  norm_num at h0

/-- Concrete separation witness showing $\mathrm{N.Le} \subsetneq \mathrm{Le}$ on a genuine
metric space ($s = 1$). -/
theorem exists_leader_not_nonexpansiveLeader :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric 1 d ∧ IsLeaderContraction d T ∧
        ¬ IsNonexpansiveLeaderContraction d T :=
  ⟨LeaderExDomain, dist, leaderExMap, BMetric.isBMetric_dist,
    isLeaderContraction_leaderExMap, fun h ↦ not_isNonexpansive_leaderExMap h.1⟩

end LeaderExample

section HierarchySummary

/-- Combined strict-containment summary for Proposition 2.1 and Figure 1:
- $\mathrm{BW} \subseteq \mathrm{MK} \subseteq \mathrm{N.Le} \subseteq \mathrm{Le}$ and
  $\mathrm{Ma} \subseteq \mathrm{N.Le}$ on every $b$-metric space;
- each inclusion $\mathrm{BW} \subsetneq \mathrm{MK}$, $\mathrm{Ma} \subsetneq \mathrm{N.Le}$,
  $\mathrm{MK} \subsetneq \mathrm{N.Le}$, and $\mathrm{N.Le} \subsetneq \mathrm{Le}$ is
  strict on genuine metric spaces ($s = 1$). -/
theorem contraction_hierarchy_proper_containments :
    (∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric 1 d ∧ IsMeirKeelerContractionB d T ∧ ¬ IsBoydWongContraction d T) ∧
    (∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric 1 d ∧ IsNonexpansiveLeaderContraction d T ∧
        ¬ IsMatkowskiContraction d T) ∧
    (∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric 1 d ∧ IsNonexpansiveLeaderContraction d T ∧
        ¬ IsMeirKeelerContractionB d T) ∧
    (∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric 1 d ∧ IsLeaderContraction d T ∧
        ¬ IsNonexpansiveLeaderContraction d T) := by
  refine ⟨exists_meirKeeler_not_boydWong, ?_, ?_, exists_leader_not_nonexpansiveLeader⟩
  · rcases exists_meirKeeler_not_matkowski with ⟨X, d, T, hd, _, hNLe, hnotMa⟩
    exact ⟨X, d, T, hd, hNLe, hnotMa⟩
  · rcases exists_matkowski_not_meirKeeler with ⟨X, d, T, hd, _, hNLe, hnotMK⟩
    exact ⟨X, d, T, hd, hNLe, hnotMK⟩

end HierarchySummary

end Papers.arxiv_2506_09074
