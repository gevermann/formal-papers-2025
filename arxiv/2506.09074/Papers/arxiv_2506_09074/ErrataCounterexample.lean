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

public import Papers.arxiv_2506_09074.FixedPoint
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-!
# Errata Counterexamples for `arXiv:2506.09074`

This module formalizes compiling counterexamples to the mathematical discrepancies identified in
Section 2 of Hassan Khandani, *"Fixed Points of Meir-Keeler and Leader
Contractions with bounded orbits in b-Metric Spaces"* (`arXiv:2506.09074`), complementing
`Papers.arxiv_2506_09074.FixedPoint`.

## Main declarations

- `bMetricCounterexampleDist`, `isBMetric_bMetricCounterexampleDist`,
  `isComplete_bMetricCounterexampleDist`, `isNonexpansive_bMetricCounterexampleDist`,
  `hasBoundedOrbits_bMetricCounterexampleDist`,
  `isMeirKeelerContractionB_bMetricCounterexampleDist`,
  `isNonexpansiveLeaderContraction_bMetricCounterexampleDist`: family of complete $b$-metric
  distances $d_q$ on $\mathbb{N}$ parameterized by $q \in (0, 1)$, yielding a $b$-metric with
  constant $s \ge 1$ whenever $s q^2 \ge 1$, on which the shift `(· + 1)` is a non-expansive
  Meir–Keeler (hence non-expansive Leader) contraction with bounded orbits and no fixed point.
- `bMetricTwoCounterexampleDist`, `isBMetric_two_bMetricTwoCounterexampleDist`,
  `isComplete_bMetricTwoCounterexampleDist`, `isNonexpansive_bMetricTwoCounterexampleDist`,
  `hasBoundedOrbits_bMetricTwoCounterexampleDist`,
  `isMeirKeelerContractionB_bMetricTwoCounterexampleDist`,
  `isNonexpansiveLeaderContraction_bMetricTwoCounterexampleDist`,
  `thm_leader_bMetric_two_counterexample`: specialization to $q = 3 / 4$ and $s = 2$.
- `thm_leader_counterexample_of_one_lt`, `not_thm_leader`: sharp refutation of Theorem 2.2 and
  the backward direction of Remark 2.3 for **every** $b$-metric
  constant $s > 1$ via $q = (s + 1) / (2 s) \in (0, 1)$, together with the direct negation of
  Theorem 2.2.

## Source correspondence

- `Bounded_orbits.tex`, Section 2:
  - Theorem 2.2 (`\label{thm_leader}`, lines 214–216) and Remark 2.3 (lines 322–324):
    `bMetricCounterexampleDist`, `bMetricTwoCounterexampleDist`,
    `thm_leader_bMetric_two_counterexample`, `thm_leader_counterexample_of_one_lt`,
    `not_thm_leader`.
-/

public section

namespace Papers.arxiv_2506_09074

open Filter Set
open scoped Topology

section BMetricCounterexample

private noncomputable def harmSum (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1)

private lemma harmSum_succ (n : ℕ) :
    harmSum (n + 1) = harmSum n + 1 / ((n : ℝ) + 1) := by
  simp [harmSum, Finset.sum_range_succ]

private lemma strictMono_harmSum : StrictMono harmSum := by
  refine strictMono_nat_of_lt_succ fun n ↦ ?_
  rw [harmSum_succ]
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  linarith

private lemma harmSum_two_pow_ge (k : ℕ) : (k : ℝ) / 2 ≤ harmSum (2 ^ k) := by
  induction k with
  | zero => simp [harmSum]
  | succ m ih =>
    have heq : harmSum (2 ^ (m + 1)) =
        harmSum (2 ^ m) + ∑ j ∈ Finset.range (2 ^ m), 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      simp only [harmSum]
      have hidx : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by omega
      rw [hidx, Finset.sum_range_add]
    have hterm : ∀ j ∈ Finset.range (2 ^ m),
        (1 : ℝ) / (2 ^ (m + 1) : ℝ) ≤ 1 / (((2 ^ m + j : ℕ) : ℝ) + 1) := by
      intro j hj
      have hj_lt : j < 2 ^ m := Finset.mem_range.mp hj
      have hden_pos : (0 : ℝ) < ((2 ^ m + j : ℕ) : ℝ) + 1 := by positivity
      have hden_le : ((2 ^ m + j : ℕ) : ℝ) + 1 ≤ (2 ^ (m + 1) : ℝ) := by
        exact_mod_cast (by omega : (2 ^ m + j) + 1 ≤ 2 ^ (m + 1))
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
    have hm_half : ((m + 1 : ℕ) : ℝ) / 2 = (m : ℝ) / 2 + 1 / 2 := by push_cast; ring
    linarith

private lemma harmSum_tendsto_atTop : Tendsto harmSum atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * M)
  refine ⟨2 ^ k, fun n hn ↦ ?_⟩
  have h1 : M ≤ (k : ℝ) / 2 := by linarith
  have h2 : (k : ℝ) / 2 ≤ harmSum (2 ^ k) := harmSum_two_pow_ge k
  have h3 : harmSum (2 ^ k) ≤ harmSum n := strictMono_harmSum.monotone hn
  linarith

private noncomputable def harmMetric (a b : ℕ) : ℝ :=
  |harmSum a - harmSum b| / (1 + |harmSum a - harmSum b|)

private lemma harmMetric_nonneg (a b : ℕ) : 0 ≤ harmMetric a b := by
  dsimp [harmMetric]
  positivity

private lemma harmMetric_lt_one (a b : ℕ) : harmMetric a b < 1 := by
  dsimp [harmMetric]
  rw [div_lt_one (by positivity)]
  linarith [abs_nonneg (harmSum a - harmSum b)]

private lemma harmMetric_self (a : ℕ) : harmMetric a a = 0 := by
  simp [harmMetric]

private lemma harmMetric_symm (a b : ℕ) : harmMetric a b = harmMetric b a := by
  simp [harmMetric, abs_sub_comm]

private lemma harmMetric_eq_zero_iff {a b : ℕ} : harmMetric a b = 0 ↔ a = b := by
  constructor
  · intro h
    dsimp [harmMetric] at h
    have hden : (1 + |harmSum a - harmSum b|) ≠ 0 := by positivity
    rw [div_eq_zero_iff] at h
    rcases h with habs | hzero
    · exact strictMono_harmSum.injective (sub_eq_zero.mp (abs_eq_zero.mp habs))
    · exact absurd hzero hden
  · rintro rfl
    exact harmMetric_self a

private lemma harmMetric_pos_of_ne {a b : ℕ} (hab : a ≠ b) : 0 < harmMetric a b :=
  lt_of_le_of_ne (harmMetric_nonneg a b) (Ne.symm (mt harmMetric_eq_zero_iff.mp hab))

private lemma harmMetric_triangle (a b c : ℕ) :
    harmMetric a c ≤ harmMetric a b + harmMetric b c := by
  dsimp [harmMetric]
  set x : ℝ := |harmSum a - harmSum b|
  set y : ℝ := |harmSum b - harmSum c|
  set z : ℝ := |harmSum a - harmSum c|
  have hx : 0 ≤ x := abs_nonneg _
  have hy : 0 ≤ y := abs_nonneg _
  have hz : 0 ≤ z := abs_nonneg _
  have hxy : z ≤ x + y := abs_sub_le (harmSum a) (harmSum b) (harmSum c)
  have hmono : z / (1 + z) ≤ (x + y) / (1 + (x + y)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hsub : (x + y) / (1 + (x + y)) ≤ x / (1 + x) + y / (1 + y) := by
    have h1 : x / (1 + (x + y)) ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx (by linarith) (by linarith)
    have h2 : y / (1 + (x + y)) ≤ y / (1 + y) :=
      div_le_div_of_nonneg_left hy (by linarith) (by linarith)
    have hadd : (x + y) / (1 + (x + y)) = x / (1 + (x + y)) + y / (1 + (x + y)) := by
      rw [add_div]
    linarith
  exact hmono.trans hsub

private lemma abs_harmSum_succ_lt {a b : ℕ} (hab : a ≠ b) :
    |harmSum (a + 1) - harmSum (b + 1)| < |harmSum a - harmSum b| := by
  wlog hlt : a < b generalizing a b
  · have hgt : b < a := lt_of_le_of_ne (Nat.not_lt.mp hlt) hab.symm
    rw [abs_sub_comm, abs_sub_comm (harmSum a)]
    exact this hab.symm hgt
  have hsub : harmSum (b + 1) - harmSum (a + 1) =
      (harmSum b - harmSum a) - (1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1)) := by
    rw [harmSum_succ, harmSum_succ]
    ring
  have hgap_pos : 0 < 1 / ((a : ℝ) + 1) - 1 / ((b : ℝ) + 1) := by
    have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have hab_lt : (a : ℝ) + 1 < (b : ℝ) + 1 := by exact_mod_cast Nat.succ_lt_succ hlt
    linarith [one_div_lt_one_div_of_lt ha_pos hab_lt]
  have h1 : 0 < harmSum b - harmSum a := sub_pos.mpr (strictMono_harmSum hlt)
  have h2 : 0 < harmSum (b + 1) - harmSum (a + 1) :=
    sub_pos.mpr (strictMono_harmSum (Nat.succ_lt_succ hlt))
  rw [abs_sub_comm, abs_of_pos h2, abs_sub_comm (harmSum a), abs_of_pos h1, hsub]
  linarith

private lemma harmMetric_succ_lt {a b : ℕ} (hab : a ≠ b) :
    harmMetric (a + 1) (b + 1) < harmMetric a b := by
  dsimp [harmMetric]
  have hlt := abs_harmSum_succ_lt hab
  have hnonneg : 0 ≤ |harmSum (a + 1) - harmSum (b + 1)| := abs_nonneg _
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

private lemma abs_harmSum_add_le (a b k : ℕ) :
    |harmSum (a + k) - harmSum (b + k)| ≤
      ((max a b - min a b : ℕ) : ℝ) / ((k : ℝ) + 1) := by
  wlog hle : a ≤ b generalizing a b
  · have hgt : b ≤ a := le_of_not_ge hle
    rw [abs_sub_comm, max_comm a b, min_comm a b]
    exact this b a hgt
  have hdiff : harmSum (b + k) - harmSum (a + k) =
      ∑ j ∈ Finset.Ico (a + k) (b + k), 1 / ((j : ℝ) + 1) := by
    simp only [harmSum]
    rw [← Finset.sum_range_add_sum_Ico _ (Nat.add_le_add_right hle k)]
    ring
  have hnonneg : 0 ≤ harmSum (b + k) - harmSum (a + k) :=
    sub_nonneg.mpr (strictMono_harmSum.monotone (Nat.add_le_add_right hle k))
  rw [abs_sub_comm, abs_of_nonneg hnonneg, hdiff]
  have hterm : ∀ j ∈ Finset.Ico (a + k) (b + k), 1 / ((j : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
    intro j hj
    have hj_ge : a + k ≤ j := (Finset.mem_Ico.mp hj).1
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hj_ge' : (k : ℝ) + 1 ≤ (j : ℝ) + 1 := by
      exact_mod_cast (by omega : k + 1 ≤ j + 1)
    exact one_div_le_one_div_of_le hk_pos hj_ge'
  have hsum := Finset.sum_le_sum hterm
  simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul] at hsum
  have hcard : b + k - (a + k) = max a b - min a b := by omega
  rw [hcard] at hsum
  simpa only [mul_one_div] using hsum

private lemma harmMetric_tendsto_zero (a b : ℕ) :
    Tendsto (fun k ↦ harmMetric (a + k) (b + k)) atTop (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (((max a b - min a b : ℕ) : ℝ) / ε)
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (harmMetric_nonneg _ _)]
  have h1 : harmMetric (a + k) (b + k) ≤ |harmSum (a + k) - harmSum (b + k)| := by
    dsimp [harmMetric]
    exact div_le_self (abs_nonneg _) (by linarith [abs_nonneg (harmSum (a + k) - harmSum (b + k))])
  have h2 := abs_harmSum_add_le a b k
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h3 : ((max a b - min a b : ℕ) : ℝ) / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk_pos]
    have hN_lt : ((max a b - min a b : ℕ) : ℝ) / ε < (k : ℝ) + 1 := by
      have hNk : (N : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hmul := (div_lt_iff₀ hε).mp hN_lt
    linarith
  linarith

private lemma exists_pow_bucket {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ m : ℕ, q ^ (m + 1) < r ∧ r ≤ q ^ m := by
  have htend : Tendsto (fun m : ℕ ↦ q ^ m) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
  have hex : ∃ m : ℕ, q ^ m < r :=
    (htend.eventually (Iio_mem_nhds hr0)).exists
  let m₁ : ℕ := Nat.find hex
  have hm₁_spec : q ^ m₁ < r := Nat.find_spec hex
  have hm₁_ne : m₁ ≠ 0 := by
    intro h0
    rw [h0, pow_zero] at hm₁_spec
    linarith
  refine ⟨m₁ - 1, ?_, ?_⟩
  · simpa only [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm₁_ne)] using hm₁_spec
  · have hlt : m₁ - 1 < m₁ := Nat.sub_lt (Nat.pos_of_ne_zero hm₁_ne) Nat.one_pos
    exact not_lt.mp (Nat.find_min hex hlt)

private noncomputable def harmBucket (q : ℝ) (a b : ℕ) : ℕ :=
  if h : 0 < q ∧ q < 1 ∧ a ≠ b then
    Nat.find (exists_pow_bucket h.1 h.2.1 (harmMetric_pos_of_ne h.2.2) (harmMetric_lt_one a b))
  else 0

private lemma harmBucket_bounds {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ} (hab : a ≠ b) :
    q ^ (harmBucket q a b + 1) < harmMetric a b ∧
      harmMetric a b ≤ q ^ harmBucket q a b := by
  dsimp [harmBucket]
  split_ifs with h
  · exact Nat.find_spec
      (exists_pow_bucket hq0 hq1 (harmMetric_pos_of_ne hab) (harmMetric_lt_one a b))
  · exact absurd ⟨hq0, hq1, hab⟩ h

private lemma harmBucket_unique {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b m : ℕ} (hab : a ≠ b)
    (h1 : q ^ (m + 1) < harmMetric a b) (h2 : harmMetric a b ≤ q ^ m) :
    harmBucket q a b = m := by
  obtain ⟨hb1, hb2⟩ := harmBucket_bounds hq0 hq1 hab
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hpow : q ^ m ≤ q ^ (harmBucket q a b + 1) :=
      pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_of_lt hlt)
    linarith
  · have hpow : q ^ harmBucket q a b ≤ q ^ (m + 1) :=
      pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_of_lt hgt)
    linarith

private lemma harmBucket_symm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    harmBucket q a b = harmBucket q b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · obtain ⟨h1, h2⟩ := harmBucket_bounds hq0 hq1 hab
    rw [harmMetric_symm a b] at h1 h2
    exact (harmBucket_unique hq0 hq1 (Ne.symm hab) h1 h2).symm

private lemma harmBucket_le_succ {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ} (hab : a ≠ b) :
    harmBucket q a b ≤ harmBucket q (a + 1) (b + 1) := by
  have hab' : a + 1 ≠ b + 1 := by omega
  obtain ⟨h1, h2⟩ := harmBucket_bounds hq0 hq1 hab
  obtain ⟨h1', h2'⟩ := harmBucket_bounds hq0 hq1 hab'
  have hlt := harmMetric_succ_lt hab
  by_contra hgt
  push Not at hgt
  have hpow : q ^ harmBucket q a b ≤ q ^ (harmBucket q (a + 1) (b + 1) + 1) :=
    pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_of_lt hgt)
  linarith

private lemma exists_harmSteps {q : ℝ} (hq0 : 0 < q) (a b m : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ harmMetric (a + k) (b + k) ≤ q ^ (m + 1) := by
  have htend := harmMetric_tendsto_zero a b
  have hpos : (0 : ℝ) < q ^ (m + 1) := pow_pos hq0 (m + 1)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htend (q ^ (m + 1)) hpos
  refine ⟨max N 1, le_max_right N 1, ?_⟩
  have h1 := hN (max N 1) (le_max_left N 1)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (harmMetric_nonneg _ _)] at h1
  exact h1.le

private noncomputable def harmSteps (q : ℝ) (a b : ℕ) : ℕ :=
  if h : 0 < q then Nat.find (exists_harmSteps h a b (harmBucket q a b)) else 1

private lemma harmSteps_eq_find {q : ℝ} (hq0 : 0 < q) (a b : ℕ) :
    harmSteps q a b = Nat.find (exists_harmSteps hq0 a b (harmBucket q a b)) := by
  dsimp [harmSteps]
  split_ifs
  rfl

private lemma one_le_harmSteps {q : ℝ} (hq0 : 0 < q) (a b : ℕ) : 1 ≤ harmSteps q a b := by
  rw [harmSteps_eq_find hq0]
  exact (Nat.find_spec (exists_harmSteps hq0 a b (harmBucket q a b))).1

private lemma harmMetric_add_harmSteps_le {q : ℝ} (hq0 : 0 < q) (a b : ℕ) :
    harmMetric (a + harmSteps q a b) (b + harmSteps q a b) ≤ q ^ (harmBucket q a b + 1) := by
  rw [harmSteps_eq_find hq0]
  exact (Nat.find_spec (exists_harmSteps hq0 a b (harmBucket q a b))).2

private lemma harmSteps_symm {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    harmSteps q a b = harmSteps q b a := by
  have hsub : ∀ u v : ℕ, harmSteps q u v ≤ harmSteps q v u := by
    intro u v
    rw [harmSteps_eq_find hq0 u v]
    refine Nat.find_min' (exists_harmSteps hq0 u v (harmBucket q u v))
      ⟨one_le_harmSteps hq0 v u, ?_⟩
    rw [harmMetric_symm, harmBucket_symm hq0 hq1]
    exact harmMetric_add_harmSteps_le hq0 v u
  exact le_antisymm (hsub a b) (hsub b a)

private lemma harmSteps_succ_eq {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ} (hab : a ≠ b)
    (heq : harmBucket q (a + 1) (b + 1) = harmBucket q a b) :
    harmSteps q (a + 1) (b + 1) + 1 = harmSteps q a b := by
  have hk_gt : 1 < harmSteps q a b := by
    by_contra hle
    have hk1 : harmSteps q a b = 1 := le_antisymm (not_lt.mp hle) (one_le_harmSteps hq0 a b)
    have h1 := harmMetric_add_harmSteps_le hq0 a b
    rw [hk1] at h1
    have hab' : a + 1 ≠ b + 1 := by omega
    obtain ⟨h2, _⟩ := harmBucket_bounds hq0 hq1 hab'
    rw [heq] at h2
    linarith
  have hle1 : harmSteps q (a + 1) (b + 1) ≤ harmSteps q a b - 1 := by
    rw [harmSteps_eq_find hq0 (a + 1) (b + 1)]
    refine Nat.find_min' (exists_harmSteps hq0 (a + 1) (b + 1) (harmBucket q (a + 1) (b + 1)))
      ⟨by omega, ?_⟩
    have hsub : 1 + (harmSteps q a b - 1) = harmSteps q a b :=
      Nat.add_sub_cancel' (one_le_harmSteps hq0 a b)
    rw [heq, Nat.add_assoc, Nat.add_assoc, hsub]
    exact harmMetric_add_harmSteps_le hq0 a b
  have hle2 : harmSteps q a b ≤ harmSteps q (a + 1) (b + 1) + 1 := by
    rw [harmSteps_eq_find hq0 a b]
    refine Nat.find_min' (exists_harmSteps hq0 a b (harmBucket q a b)) ⟨by omega, ?_⟩
    have hspec := harmMetric_add_harmSteps_le hq0 (a + 1) (b + 1)
    rw [heq, Nat.add_assoc, Nat.add_assoc] at hspec
    simpa only [Nat.add_comm 1 (harmSteps q (a + 1) (b + 1))] using hspec
  omega

/-- Complete $b$-metric distance on $\mathbb{N}$ parameterized by $q \in (0, 1)$, witnessing that
Theorem 2.2 and Remark 2.3 fail for every $b$-metric constant $s > 1$
whenever $s q^2 \ge 1$. For $a \ne b$, if $q^{m+1} < \rho_0(a, b) \le q^m$ where
$\rho_0(a, b) = |H_a - H_b| / (1 + |H_a - H_b|)$ and $K = K(a, b) \ge 1$ is the least
$k \ge 1$ with $\rho_0(a+k, b+k) \le q^{m+1}$, then
$d_q(a, b) = q^{m+1}\bigl(1 - (1 - q) / K\bigr)$. -/
noncomputable def bMetricCounterexampleDist (q : ℝ) (a b : ℕ) : ℝ :=
  if a = b then 0
  else q ^ (harmBucket q a b + 1) * (1 - (1 - q) / (harmSteps q a b : ℝ))

/-- Self-distance vanishes for `bMetricCounterexampleDist`. -/
@[simp]
theorem bMetricCounterexampleDist_self (q : ℝ) (a : ℕ) :
    bMetricCounterexampleDist q a a = 0 := by
  simp [bMetricCounterexampleDist]

private lemma bMetricCounterexampleDist_of_ne (q : ℝ) {a b : ℕ} (hab : a ≠ b) :
    bMetricCounterexampleDist q a b =
      q ^ (harmBucket q a b + 1) * (1 - (1 - q) / (harmSteps q a b : ℝ)) := by
  dsimp [bMetricCounterexampleDist]
  simp [hab]

private lemma q_sq_harmMetric_le_dist {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (a b : ℕ) :
    q ^ 2 * harmMetric a b ≤ bMetricCounterexampleDist q a b ∧
      bMetricCounterexampleDist q a b ≤ harmMetric a b := by
  by_cases hab : a = b
  · subst hab
    simp [bMetricCounterexampleDist_self, harmMetric_self]
  · rw [bMetricCounterexampleDist_of_ne q hab]
    obtain ⟨h1, h2⟩ := harmBucket_bounds hq0 hq1 hab
    have hk_ge : (1 : ℝ) ≤ (harmSteps q a b : ℝ) := by exact_mod_cast one_le_harmSteps hq0 a b
    have hfac_low : q ≤ 1 - (1 - q) / (harmSteps q a b : ℝ) := by
      have hdiv : (1 - q) / (harmSteps q a b : ℝ) ≤ 1 - q :=
        div_le_self (sub_nonneg.mpr hq1.le) hk_ge
      linarith
    have hfac_high : 1 - (1 - q) / (harmSteps q a b : ℝ) ≤ 1 := by
      have hpos : (0 : ℝ) ≤ (1 - q) / (harmSteps q a b : ℝ) := by
        exact div_nonneg (sub_nonneg.mpr hq1.le) (by linarith)
      linarith
    have hpow_pos : (0 : ℝ) < q ^ (harmBucket q a b + 1) := pow_pos hq0 _
    constructor
    · have hpow_ge : q * q ^ harmBucket q a b = q ^ (harmBucket q a b + 1) := by rw [pow_succ']
      have hmul : q ^ 2 * q ^ harmBucket q a b ≤
          q ^ (harmBucket q a b + 1) * (1 - (1 - q) / (harmSteps q a b : ℝ)) := by
        have hsq_eq : q ^ 2 * q ^ harmBucket q a b = q ^ (harmBucket q a b + 1) * q := by
          rw [← hpow_ge]
          ring
        rw [hsq_eq]
        exact mul_le_mul_of_nonneg_left hfac_low hpow_pos.le
      have hleft : q ^ 2 * harmMetric a b ≤ q ^ 2 * q ^ harmBucket q a b :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg q)
      exact hleft.trans hmul
    · exact (mul_le_of_le_one_right hpow_pos.le hfac_high).trans h1.le

/-- For any $q \in (0, 1)$ and $s \ge 1$ with $s q^2 \ge 1$, `bMetricCounterexampleDist q` is a
genuine $b$-metric with constant $s$. -/
theorem isBMetric_bMetricCounterexampleDist {s q : ℝ} (hs : 1 ≤ s) (hq0 : 0 < q) (hq1 : q < 1)
    (hsq : 1 ≤ s * q ^ 2) :
    BMetric.IsBMetric s (bMetricCounterexampleDist q) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hlower : ∀ u v : ℕ, harmMetric u v ≤ s * bMetricCounterexampleDist q u v := by
    intro u v
    have h1 := (q_sq_harmMetric_le_dist hq0 hq1 u v).1
    have h2 : harmMetric u v ≤ (s * q ^ 2) * harmMetric u v :=
      le_mul_of_one_le_left (harmMetric_nonneg u v) hsq
    calc
      harmMetric u v ≤ (s * q ^ 2) * harmMetric u v := h2
      _ = s * (q ^ 2 * harmMetric u v) := by ring
      _ ≤ s * bMetricCounterexampleDist q u v := mul_le_mul_of_nonneg_left h1 hs_pos.le
  refine ⟨hs, fun a b ↦ ?_, fun a b ↦ ?_, fun a b ↦ ?_, fun a b c ↦ ?_⟩
  · have h1 := harmMetric_nonneg a b
    have h2 := hlower a b
    nlinarith
  · constructor
    · intro h
      have h1 := hlower a b
      rw [h, mul_zero] at h1
      exact harmMetric_eq_zero_iff.mp (le_antisymm h1 (harmMetric_nonneg a b))
    · rintro rfl
      exact bMetricCounterexampleDist_self q a
  · by_cases hab : a = b
    · subst hab; rfl
    · have hba : b ≠ a := Ne.symm hab
      rw [bMetricCounterexampleDist_of_ne q hab, bMetricCounterexampleDist_of_ne q hba,
        harmBucket_symm hq0 hq1, harmSteps_symm hq0 hq1]
  · have h1 := (q_sq_harmMetric_le_dist hq0 hq1 a b).2
    have h2 := harmMetric_triangle a c b
    have h3 := hlower a c
    have h4 := hlower c b
    linarith

/-- Completeness of `bMetricCounterexampleDist q` on $\mathbb{N}$ for every $q \in (0, 1)$. -/
theorem isComplete_bMetricCounterexampleDist {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    BMetric.IsComplete (bMetricCounterexampleDist q) := by
  intro u hu
  rw [BMetric.isCauchySeq_iff] at hu
  have hq2_pos : 0 < q ^ 2 := sq_pos_of_pos hq0
  have hrho_cauchy : BMetric.IsCauchySeq harmMetric u := by
    rw [BMetric.isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu (q ^ 2 * ε) (mul_pos hq2_pos hε)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have h1 := hN m hm n hn
    have h2 := (q_sq_harmMetric_le_dist hq0 hq1 (u m) (u n)).1
    exact lt_of_mul_lt_mul_left (h2.trans_lt h1) hq2_pos.le
  obtain ⟨N₀, hN₀⟩ := BMetric.isCauchySeq_iff.mp hrho_cauchy (1 / 4) (by norm_num)
  have hbound_harm : ∀ n ≥ N₀, harmSum (u n) ≤ harmSum (u N₀) + 1 := by
    intro n hn
    have h1 := hN₀ N₀ le_rfl n hn
    dsimp [harmMetric] at h1
    have h2 : |harmSum (u N₀) - harmSum (u n)| < 1 := by
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    linarith [le_abs_self (harmSum (u n) - harmSum (u N₀)),
      abs_sub_comm (harmSum (u N₀)) (harmSum (u n))]
  have hbound_nat : ∃ M : ℕ, ∀ n ≥ N₀, u n ≤ M := by
    obtain ⟨M, hM⟩ := (tendsto_atTop_atTop.mp harmSum_tendsto_atTop) (harmSum (u N₀) + 2)
    refine ⟨M, fun n hn ↦ ?_⟩
    by_contra hgt
    push Not at hgt
    have h1 := hM (u n) hgt.le
    have h2 := hbound_harm n hn
    linarith
  obtain ⟨M, hM⟩ := hbound_nat
  have hgap_pos : 0 < 1 / ((M : ℝ) + 1) := by positivity
  set δ : ℝ := (1 / ((M : ℝ) + 1)) / (1 + 1 / ((M : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨N₁, hN₁⟩ := BMetric.isCauchySeq_iff.mp hrho_cauchy δ hδ_pos
  set N : ℕ := max N₀ N₁
  refine ⟨u N, ?_⟩
  rw [BMetric.convergesTo_iff]
  refine tendsto_const_nhds.congr' ?_
  refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
  have h_eq : u n = u N := by
    by_contra hne
    have h1 := hN₁ N (le_max_right N₀ N₁) n (le_trans (le_max_right N₀ N₁) hn)
    have hN_le : u N ≤ M := hM N (le_max_left N₀ N₁)
    have hn_le : u n ≤ M := hM n (le_trans (le_max_left N₀ N₁) hn)
    have habs_ge : 1 / ((M : ℝ) + 1) ≤ |harmSum (u N) - harmSum (u n)| := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : harmSum (u n + 1) ≤ harmSum (u N) :=
          strictMono_harmSum.monotone (Nat.succ_le_of_lt hlt)
        rw [harmSum_succ] at hle
        have hstep_ge : 1 / ((M : ℝ) + 1) ≤ 1 / ((u n : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn_le)
        have hdiff_ge : 1 / ((M : ℝ) + 1) ≤ harmSum (u N) - harmSum (u n) := by linarith
        exact hdiff_ge.trans (le_abs_self _)
      · have hle : harmSum (u N + 1) ≤ harmSum (u n) :=
          strictMono_harmSum.monotone (Nat.succ_le_of_lt hgt)
        rw [harmSum_succ] at hle
        have hstep_ge : 1 / ((M : ℝ) + 1) ≤ 1 / ((u N : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hN_le)
        have hdiff_ge : 1 / ((M : ℝ) + 1) ≤ harmSum (u n) - harmSum (u N) := by linarith
        exact hdiff_ge.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    have hmono : δ ≤ harmMetric (u N) (u n) := by
      dsimp [harmMetric, δ]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  dsimp only
  rw [h_eq, bMetricCounterexampleDist_self]

private lemma bMetricCounterexampleDist_succ_lt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℕ}
    (hab : a ≠ b) :
    bMetricCounterexampleDist q (a + 1) (b + 1) < bMetricCounterexampleDist q a b := by
  have hab' : a + 1 ≠ b + 1 := by omega
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  rw [bMetricCounterexampleDist_of_ne q hab', bMetricCounterexampleDist_of_ne q hab]
  rcases eq_or_lt_of_le (harmBucket_le_succ hq0 hq1 hab) with heq | hlt
  · rw [← heq]
    have hk_eq := harmSteps_succ_eq hq0 hq1 hab heq.symm
    have hk_pos : (0 : ℝ) < (harmSteps q (a + 1) (b + 1) : ℝ) := by
      exact_mod_cast one_le_harmSteps hq0 (a + 1) (b + 1)
    have hk_lt : (harmSteps q (a + 1) (b + 1) : ℝ) < (harmSteps q a b : ℝ) := by
      exact_mod_cast (by omega : harmSteps q (a + 1) (b + 1) < harmSteps q a b)
    have hpow_pos : (0 : ℝ) < q ^ (harmBucket q a b + 1) := pow_pos hq0 _
    have hfrac : 1 - (1 - q) / (harmSteps q (a + 1) (b + 1) : ℝ) <
        1 - (1 - q) / (harmSteps q a b : ℝ) := by
      have hlt_inv : (1 - q) / (harmSteps q a b : ℝ) <
          (1 - q) / (harmSteps q (a + 1) (b + 1) : ℝ) :=
        div_lt_div_of_pos_left h1q_pos hk_pos hk_lt
      linarith
    exact mul_lt_mul_of_pos_left hfrac hpow_pos
  · have hpow_le : q ^ (harmBucket q (a + 1) (b + 1) + 1) ≤
        q * q ^ (harmBucket q a b + 1) := by
      rw [← pow_succ']
      exact pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_succ (Nat.succ_le_of_lt hlt))
    have hfac1_lt : 1 - (1 - q) / (harmSteps q (a + 1) (b + 1) : ℝ) < 1 := by
      have hk'_pos : (0 : ℝ) < (harmSteps q (a + 1) (b + 1) : ℝ) := by
        exact_mod_cast one_le_harmSteps hq0 (a + 1) (b + 1)
      have hpos : 0 < (1 - q) / (harmSteps q (a + 1) (b + 1) : ℝ) := div_pos h1q_pos hk'_pos
      linarith
    have hfac2 : q ≤ 1 - (1 - q) / (harmSteps q a b : ℝ) := by
      have hk_ge : (1 : ℝ) ≤ (harmSteps q a b : ℝ) := by exact_mod_cast one_le_harmSteps hq0 a b
      have hdiv : (1 - q) / (harmSteps q a b : ℝ) ≤ 1 - q := div_le_self h1q_pos.le hk_ge
      linarith
    have hpow_pos' : (0 : ℝ) < q ^ (harmBucket q (a + 1) (b + 1) + 1) := pow_pos hq0 _
    have hpow_pos : (0 : ℝ) < q ^ (harmBucket q a b + 1) := pow_pos hq0 _
    calc
      q ^ (harmBucket q (a + 1) (b + 1) + 1) *
          (1 - (1 - q) / (harmSteps q (a + 1) (b + 1) : ℝ))
        < q ^ (harmBucket q (a + 1) (b + 1) + 1) * 1 :=
          mul_lt_mul_of_pos_left hfac1_lt hpow_pos'
      _ = q ^ (harmBucket q (a + 1) (b + 1) + 1) := mul_one _
      _ ≤ q * q ^ (harmBucket q a b + 1) := hpow_le
      _ = q ^ (harmBucket q a b + 1) * q := by ring
      _ ≤ q ^ (harmBucket q a b + 1) * (1 - (1 - q) / (harmSteps q a b : ℝ)) :=
          mul_le_mul_of_nonneg_left hfac2 hpow_pos.le

/-- The successor map `(· + 1)` is non-expansive with respect to `bMetricCounterexampleDist q`
for every $q \in (0, 1)$. -/
theorem isNonexpansive_bMetricCounterexampleDist {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsNonexpansive (bMetricCounterexampleDist q) (· + 1) := by
  intro a b
  by_cases hab : a = b
  · subst hab
    simp [bMetricCounterexampleDist_self]
  · exact (bMetricCounterexampleDist_succ_lt hq0 hq1 hab).le

/-- All Picard orbits of `(· + 1)` are bounded for `bMetricCounterexampleDist q` when
$q \in (0, 1)$. -/
theorem hasBoundedOrbits_bMetricCounterexampleDist {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    HasBoundedOrbits (bMetricCounterexampleDist q) (· + 1) := by
  intro x
  refine ⟨1, zero_le_one, fun u _ v _ ↦ ?_⟩
  exact (q_sq_harmMetric_le_dist hq0 hq1 u v).2.trans (harmMetric_lt_one u v).le

private lemma exists_k_gt_of_pow_gt {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {m : ℕ} {ε : ℝ}
    (hgt : ε < q ^ (m + 1)) :
    ∃ k : ℕ, 1 ≤ k ∧ ε < q ^ (m + 1) * (1 - (1 - q) / (k : ℝ)) := by
  have hpow_pos : (0 : ℝ) < q ^ (m + 1) := pow_pos hq0 (m + 1)
  have h1q_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hdiff_pos : 0 < q ^ (m + 1) - ε := sub_pos.mpr hgt
  obtain ⟨K, hK⟩ := exists_nat_gt (q ^ (m + 1) * (1 - q) / (q ^ (m + 1) - ε))
  let k : ℕ := max K 1
  refine ⟨k, le_max_right K 1, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hK_lt : q ^ (m + 1) * (1 - q) / (q ^ (m + 1) - ε) < (k : ℝ) := by
    have hk_ge : (K : ℝ) ≤ k := by exact_mod_cast le_max_left K 1
    linarith
  have hmul : q ^ (m + 1) * (1 - q) / (k : ℝ) < q ^ (m + 1) - ε := by
    rw [div_lt_iff₀ hk_pos]
    have hmul0 := (div_lt_iff₀ hdiff_pos).mp hK_lt
    nlinarith
  have hlin : q ^ (m + 1) * (1 - (1 - q) / (k : ℝ)) =
      q ^ (m + 1) - q ^ (m + 1) * (1 - q) / (k : ℝ) := by ring
  linarith

/-- The successor map `(· + 1)` is a Meir–Keeler contraction with respect to
`bMetricCounterexampleDist q` for every $q \in (0, 1)$. -/
theorem isMeirKeelerContractionB_bMetricCounterexampleDist {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    IsMeirKeelerContractionB (bMetricCounterexampleDist q) (· + 1) := by
  intro ε hε
  have h1q_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have htend : Tendsto (fun m : ℕ ↦ q ^ (m + 1)) atTop (nhds 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1).comp (tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  let gapForM : ℕ → ℝ := fun m ↦
    if hgt : ε < q ^ (m + 1) then
      let k₀ : ℕ := Nat.find (exists_k_gt_of_pow_gt hq0 hq1 hgt)
      q ^ (m + 1) * (1 - (1 - q) / (k₀ : ℝ)) - ε
    else 1
  have hgap_pos : ∀ m : ℕ, 0 < gapForM m := by
    intro m
    dsimp [gapForM]
    split_ifs with hgt
    · exact sub_pos.mpr (Nat.find_spec (exists_k_gt_of_pow_gt hq0 hq1 hgt)).2
    · exact zero_lt_one
  let gaps : Finset ℝ := (Finset.range (M + 1)).image gapForM
  have hgaps_ne : gaps.Nonempty :=
    ⟨gapForM 0, Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))⟩
  let δ : ℝ := gaps.min' hgaps_ne
  have hδ_pos : 0 < δ := by
    rw [Finset.lt_min'_iff]
    rintro g hg
    rcases Finset.mem_image.mp hg with ⟨m, _, rfl⟩
    exact hgap_pos m
  refine ⟨δ, hδ_pos, fun a b hge hlt ↦ ?_⟩
  by_cases hab : a = b
  · subst hab
    simp [bMetricCounterexampleDist_self] at hge
    linarith
  · have hstrict : bMetricCounterexampleDist q (a + 1) (b + 1) <
        bMetricCounterexampleDist q a b := bMetricCounterexampleDist_succ_lt hq0 hq1 hab
    have hd_eq : bMetricCounterexampleDist q a b = ε := by
      refine le_antisymm ?_ hge
      by_contra hnot_le
      push Not at hnot_le
      rw [bMetricCounterexampleDist_of_ne q hab] at hnot_le
      have hk_pos : (0 : ℝ) < (harmSteps q a b : ℝ) := by
        exact_mod_cast one_le_harmSteps hq0 a b
      have hk_le : 1 - (1 - q) / (harmSteps q a b : ℝ) ≤ 1 := by
        have hpos : (0 : ℝ) ≤ (1 - q) / (harmSteps q a b : ℝ) := div_nonneg h1q_nonneg hk_pos.le
        linarith
      have hpow_pos : (0 : ℝ) < q ^ (harmBucket q a b + 1) := pow_pos hq0 _
      have hprod : q ^ (harmBucket q a b + 1) * (1 - (1 - q) / (harmSteps q a b : ℝ)) ≤
          q ^ (harmBucket q a b + 1) := mul_le_of_le_one_right hpow_pos.le hk_le
      have hm_lt : harmBucket q a b < M := by
        by_contra hm_ge
        push Not at hm_ge
        have hm_le : q ^ (harmBucket q a b + 1) ≤ q ^ (M + 1) :=
          pow_le_pow_of_le_one hq0.le hq1.le (Nat.succ_le_succ hm_ge)
        linarith
      have hgt : ε < q ^ (harmBucket q a b + 1) := by linarith
      set k₀ : ℕ := Nat.find (exists_k_gt_of_pow_gt hq0 hq1 hgt)
      have hk₀_le : k₀ ≤ harmSteps q a b :=
        Nat.find_min' (exists_k_gt_of_pow_gt hq0 hq1 hgt) ⟨one_le_harmSteps hq0 a b, hnot_le⟩
      have hk₀_pos : (0 : ℝ) < (k₀ : ℝ) := by
        have hk₀_ge : 1 ≤ k₀ := (Nat.find_spec (exists_k_gt_of_pow_gt hq0 hq1 hgt)).1
        exact_mod_cast (by omega : 0 < k₀)
      have hmono_k : 1 - (1 - q) / (k₀ : ℝ) ≤ 1 - (1 - q) / (harmSteps q a b : ℝ) := by
        have hle_k : (k₀ : ℝ) ≤ (harmSteps q a b : ℝ) := by exact_mod_cast hk₀_le
        have hdiv := div_le_div_of_nonneg_left h1q_nonneg hk₀_pos hle_k
        linarith
      have hval_ge :
          q ^ (harmBucket q a b + 1) * (1 - (1 - q) / (k₀ : ℝ)) ≤
            bMetricCounterexampleDist q a b := by
        rw [bMetricCounterexampleDist_of_ne q hab]
        exact mul_le_mul_of_nonneg_left hmono_k hpow_pos.le
      have hgap_mem : gapForM (harmBucket q a b) ∈ gaps :=
        Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
      have hδ_le : δ ≤ gapForM (harmBucket q a b) := Finset.min'_le gaps _ hgap_mem
      have hgap_eq :
          gapForM (harmBucket q a b) =
            q ^ (harmBucket q a b + 1) * (1 - (1 - q) / (k₀ : ℝ)) - ε := by
        dsimp [gapForM]
        split_ifs
        rfl
      linarith
    exact hstrict.trans_eq hd_eq

/-- The successor map `(· + 1)` on `ℕ` is a non-expansive Leader contraction with respect to
`bMetricCounterexampleDist q` for every $q \in (0, 1)$. -/
theorem isNonexpansiveLeaderContraction_bMetricCounterexampleDist {q : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) :
    IsNonexpansiveLeaderContraction (bMetricCounterexampleDist q) (· + 1) := by
  refine ⟨isNonexpansive_bMetricCounterexampleDist hq0 hq1, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, hmk⟩ := isMeirKeelerContractionB_bMetricCounterexampleDist hq0 hq1 ε hε
  refine ⟨δ, hδ, 1, le_rfl, fun a b hab ↦ ?_⟩
  simp only [Function.iterate_one]
  rcases le_or_gt ε (bMetricCounterexampleDist q a b) with hge | hlt
  · exact hmk a b hge hab
  · exact (isNonexpansive_bMetricCounterexampleDist hq0 hq1 a b).trans_lt hlt

/-- Complete $b$-metric distance (`s = 2`) on $\mathbb{N}$ witnessing that Theorem 2.2 and
Remark 2.3 fail when $s > 1$, obtained by specializing
`bMetricCounterexampleDist` to $q = 3 / 4$ ($2 \cdot (3/4)^2 = 9/8 \ge 1$). -/
noncomputable def bMetricTwoCounterexampleDist (a b : ℕ) : ℝ :=
  bMetricCounterexampleDist (3 / 4) a b

/-- Self-distance vanishes for `bMetricTwoCounterexampleDist`. -/
@[simp]
theorem bMetricTwoCounterexampleDist_self (a : ℕ) :
    bMetricTwoCounterexampleDist a a = 0 := by
  simp [bMetricTwoCounterexampleDist, bMetricCounterexampleDist_self]

/-- `bMetricTwoCounterexampleDist` is a genuine $b$-metric with constant $s = 2$. -/
theorem isBMetric_two_bMetricTwoCounterexampleDist :
    BMetric.IsBMetric 2 bMetricTwoCounterexampleDist :=
  isBMetric_bMetricCounterexampleDist (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Completeness of `bMetricTwoCounterexampleDist` on $\mathbb{N}$. -/
theorem isComplete_bMetricTwoCounterexampleDist :
    BMetric.IsComplete bMetricTwoCounterexampleDist :=
  isComplete_bMetricCounterexampleDist (by norm_num) (by norm_num)

/-- The successor map `(· + 1)` is non-expansive with respect to `bMetricTwoCounterexampleDist`. -/
theorem isNonexpansive_bMetricTwoCounterexampleDist :
    IsNonexpansive bMetricTwoCounterexampleDist (· + 1) :=
  isNonexpansive_bMetricCounterexampleDist (by norm_num) (by norm_num)

/-- All Picard orbits of `(· + 1)` are bounded for `bMetricTwoCounterexampleDist`. -/
theorem hasBoundedOrbits_bMetricTwoCounterexampleDist :
    HasBoundedOrbits bMetricTwoCounterexampleDist (· + 1) :=
  hasBoundedOrbits_bMetricCounterexampleDist (by norm_num) (by norm_num)

/-- The successor map `(· + 1)` is a Meir–Keeler contraction with respect to
`bMetricTwoCounterexampleDist`. -/
theorem isMeirKeelerContractionB_bMetricTwoCounterexampleDist :
    IsMeirKeelerContractionB bMetricTwoCounterexampleDist (· + 1) :=
  isMeirKeelerContractionB_bMetricCounterexampleDist (by norm_num) (by norm_num)

/-- The successor map `(· + 1)` on `ℕ` is a non-expansive Leader contraction with respect to
the complete $s = 2$ $b$-metric `bMetricTwoCounterexampleDist`. -/
theorem isNonexpansiveLeaderContraction_bMetricTwoCounterexampleDist :
    IsNonexpansiveLeaderContraction bMetricTwoCounterexampleDist (· + 1) :=
  isNonexpansiveLeaderContraction_bMetricCounterexampleDist (by norm_num) (by norm_num)

/-- Complete counterexample showing that Theorem 2.2 and the backward
direction of Remark 2.3 fail on complete $b$-metric spaces with coefficient $s = 2 > 1$:
`bMetricTwoCounterexampleDist` on `ℕ` (which is nonempty and nontrivial) is a complete
$b$-metric space (`s = 2`) on which the shift `(· + 1)` is a non-expansive Meir–Keeler (hence
non-expansive Leader) contraction with bounded orbits yet has no fixed point. -/
theorem thm_leader_bMetric_two_counterexample :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      Nonempty X ∧ Nontrivial X ∧ BMetric.IsBMetric 2 d ∧ BMetric.IsComplete d ∧
        IsMeirKeelerContractionB d T ∧ IsNonexpansiveLeaderContraction d T ∧
        HasBoundedOrbits d T ∧ ¬ ∃ z : X, Function.IsFixedPt T z :=
  ⟨ℕ, bMetricTwoCounterexampleDist, (· + 1),
    inferInstance, inferInstance,
    isBMetric_two_bMetricTwoCounterexampleDist,
    isComplete_bMetricTwoCounterexampleDist,
    isMeirKeelerContractionB_bMetricTwoCounterexampleDist,
    isNonexpansiveLeaderContraction_bMetricTwoCounterexampleDist,
    hasBoundedOrbits_bMetricTwoCounterexampleDist,
    not_exists_isFixedPt_succ⟩

/-- Universal counterexample showing that Theorem 2.2 and the backward
direction of Remark 2.3 fail for **every** $b$-metric constant $s > 1$: setting
$q = (s + 1) / (2 s) \in (0, 1)$ gives $s q^2 = (s + 1)^2 / (4 s) \ge 1$, so
`bMetricCounterexampleDist q` on `ℕ` is a complete $b$-metric space with constant $s$ on which
`(· + 1)` is a non-expansive Meir–Keeler and Leader contraction with bounded orbits yet has no
fixed point. -/
theorem thm_leader_counterexample_of_one_lt {s : ℝ} (hs : 1 < s) :
    ∃ (X : Type) (d : X → X → ℝ) (T : X → X),
      Nonempty X ∧ Nontrivial X ∧ BMetric.IsBMetric s d ∧ BMetric.IsComplete d ∧
        IsMeirKeelerContractionB d T ∧ IsNonexpansiveLeaderContraction d T ∧
        HasBoundedOrbits d T ∧ ¬ ∃ z : X, Function.IsFixedPt T z := by
  let q : ℝ := (s + 1) / (2 * s)
  have hs_pos : 0 < s := by linarith
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hq1 : q < 1 := by
    dsimp [q]
    rw [div_lt_one (by positivity)]
    linarith
  have hsq : 1 ≤ s * q ^ 2 := by
    dsimp [q]
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hident : s * ((s + 1) / (2 * s)) ^ 2 - 1 = (s - 1) ^ 2 / (4 * s) := by
      field_simp [hs_ne]
      ring
    have hnonneg : 0 ≤ (s - 1) ^ 2 / (4 * s) := by positivity
    linarith
  exact ⟨ℕ, bMetricCounterexampleDist q, (· + 1),
    inferInstance, inferInstance,
    isBMetric_bMetricCounterexampleDist hs.le hq0 hq1 hsq,
    isComplete_bMetricCounterexampleDist hq0 hq1,
    isMeirKeelerContractionB_bMetricCounterexampleDist hq0 hq1,
    isNonexpansiveLeaderContraction_bMetricCounterexampleDist hq0 hq1,
    hasBoundedOrbits_bMetricCounterexampleDist hq0 hq1,
    not_exists_isFixedPt_succ⟩

/-- Direct negation of Theorem 2.2 (`\label{thm_leader}`, `Bounded_orbits.tex`, lines 214–216):
it is false that every non-expansive Leader contraction with bounded orbits on a nonempty
complete $b$-metric space admits a fixed point. -/
theorem not_thm_leader :
    ¬ ∀ (X : Type) (_ : Nonempty X) (s : ℝ) (d : X → X → ℝ) (T : X → X),
      BMetric.IsBMetric s d → BMetric.IsComplete d →
      IsNonexpansiveLeaderContraction d T → HasBoundedOrbits d T →
      ∃ z : X, Function.IsFixedPt T z := by
  intro h
  obtain ⟨X, d, T, hne, _, hd, hc, _, hlead, hbdd, hnofix⟩ :=
    thm_leader_counterexample_of_one_lt (by norm_num : (1 : ℝ) < 2)
  exact hnofix (h X hne 2 d T hd hc hlead hbdd)

end BMetricCounterexample

end Papers.arxiv_2506_09074
