module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, "Abundancy of $z$-\v
   Solt\'es' digraphs", arXiv:2501.00102 (v1), https://arxiv.org/abs/2501.00102v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2501_00102.Defs

import Mathlib.Tactic.Ring

/-!
# Base Jump Sets and Full Circulant Distances

Gapped circulant jump sets `circulantBaseSet` and `circulantMinSet`, unified shortest-path
step counting (`forwardSteps`, `wrapCostBase`), and full-digraph distances and transmissions on
`D(n, [1, m])` and `D(n, circulantBaseSet m ℓ)` from Section 2 of Stijn Cambie, *"Abundancy of
$z$-\v Solt\'es' digraphs"* (`arXiv:2501.00102v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2501_00102.circulantBaseSet`, `Papers.arxiv_2501_00102.circulantMinSet`
- `Papers.arxiv_2501_00102.dist_circulant_Icc_zero`,
  `Papers.arxiv_2501_00102.dist_circulant_Icc`,
  `Papers.arxiv_2501_00102.outTransmission_circulant_Icc`,
  `Papers.arxiv_2501_00102.inTransmission_circulant_Icc`,
  `Papers.arxiv_2501_00102.outTransmission_circulantBaseSet`

## Source correspondence

- `SD.tex`: Section 2 (lines 242–298).

## Formalization Notes

In the proof of Claim 8 (`SD.tex`, lines 286–290), discarding `{m - ℓ + 1, ..., m - 2}` from
`[1, m]` increases `σ⁺(v)` by `binom(ℓ - 1, 2)` rather than `binom(ℓ, 2)`.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2501_00102

/-! ### Section 1: Base Jump Sets and Unified Shortest-Path Arithmetic -/

section BaseSetsAndArithmetic

/-- The gapped circulant jump set `[1, m - ℓ] ∪ {m - 1, m}` obtained by discarding
`{m - ℓ + 1, ..., m - 2}` from `[1, m]`. -/
def circulantBaseSet (m ℓ : ℕ) : Finset ℕ := Finset.Icc 1 (m - ℓ) ∪ {m - 1, m}

lemma circulantBaseSet_def (m ℓ : ℕ) :
    circulantBaseSet m ℓ = Finset.Icc 1 (m - ℓ) ∪ {m - 1, m} := rfl

@[simp, grind =] theorem mem_circulantBaseSet_iff {m ℓ k : ℕ} :
    k ∈ circulantBaseSet m ℓ ↔ (1 ≤ k ∧ k ≤ m - ℓ) ∨ k = m - 1 ∨ k = m := by
  simp only [circulantBaseSet_def, Finset.mem_union, Finset.mem_Icc, Finset.mem_insert,
    Finset.mem_singleton]

/-- At `ℓ = 2` (with `2 ≤ m`), `circulantBaseSet m 2` equals `Finset.Icc 1 m`. -/
@[simp] theorem circulantBaseSet_two {m : ℕ} (hm : 2 ≤ m) :
    circulantBaseSet m 2 = Finset.Icc 1 m := by
  ext k; simp only [mem_circulantBaseSet_iff, Finset.mem_Icc]; omega

/-- The minimal jump core obtained by removing all odd jumps in `[1, m - ℓ - 3]` from
`circulantBaseSet m ℓ`. -/
def circulantMinSet (m ℓ : ℕ) : Finset ℕ :=
  circulantBaseSet m ℓ \ (Finset.Icc 1 (m - ℓ - 3)).filter Odd

lemma circulantMinSet_def (m ℓ : ℕ) :
    circulantMinSet m ℓ = circulantBaseSet m ℓ \ (Finset.Icc 1 (m - ℓ - 3)).filter Odd := rfl

@[simp, grind =] theorem mem_circulantMinSet_iff {m ℓ k : ℕ} :
    k ∈ circulantMinSet m ℓ ↔
      k ∈ circulantBaseSet m ℓ ∧ ¬ (1 ≤ k ∧ k ≤ m - ℓ - 3 ∧ Odd k) := by
  simp [circulantMinSet_def, and_assoc]

/-- Every element of `circulantMinSet m ℓ` belongs to `circulantBaseSet m ℓ`. -/
theorem circulantMinSet_subset_circulantBaseSet (m ℓ : ℕ) :
    circulantMinSet m ℓ ⊆ circulantBaseSet m ℓ := Finset.sdiff_subset

private lemma pred_mul_add (k m : ℕ) (hk : 1 ≤ k) : (k - 1) * m + m = k * m :=
  calc (k - 1) * m + m = (k - 1 + 1) * m := by ring
    _ = k * m := by rw [Nat.sub_add_cancel hk]

/-- Upper and lower interval bounds for the ceiling quotient `(x + m - 1) / m` when `1 ≤ m` and
`0 < x`. -/
lemma ceilDiv_bounds {m x : ℕ} (hm : 1 ≤ m) (hx : 0 < x) :
    1 ≤ (x + m - 1) / m ∧ ((x + m - 1) / m - 1) * m + 1 ≤ x ∧ x ≤ ((x + m - 1) / m) * m := by
  have hdiv : ((x + m - 1) / m) * m + (x + m - 1) % m = x + m - 1 := by
    rw [mul_comm]; exact Nat.div_add_mod (x + m - 1) m
  have hmod : (x + m - 1) % m < m := Nat.mod_lt (x + m - 1) (by omega)
  generalize (x + m - 1) / m = q at hdiv ⊢
  generalize (x + m - 1) % m = r at hdiv hmod
  have hq1 : 1 ≤ q := by
    rcases q with _ | q
    · simp only [zero_mul, zero_add] at hdiv; omega
    · omega
  have hqm := (pred_mul_add q m hq1).symm
  exact ⟨hq1, by omega, by omega⟩

/-- Shortest-path step count from `0` to `x` in `D(n, circulantBaseSet m ℓ)` along forward
steps (before wrapping around `n`). -/
def forwardSteps (m ℓ x : ℕ) : ℕ :=
  (x + m - 1) / m +
    if 0 < x ∧ ((x + m - 1) / m) * m - ℓ < x ∧ x < ((x + m - 1) / m) * (m - 1) then 1 else 0

lemma forwardSteps_def (m ℓ x : ℕ) :
    forwardSteps m ℓ x = (x + m - 1) / m +
      if 0 < x ∧ ((x + m - 1) / m) * m - ℓ < x ∧ x < ((x + m - 1) / m) * (m - 1)
      then 1 else 0 := rfl

/-- Outside the gap window, `forwardSteps m ℓ x` equals `(x + m - 1) / m`. -/
lemma forwardSteps_eq_ceilDiv_of_not_gap {m ℓ x : ℕ}
    (h : ¬ (0 < x ∧ ((x + m - 1) / m) * m - ℓ < x ∧ x < ((x + m - 1) / m) * (m - 1))) :
    forwardSteps m ℓ x = (x + m - 1) / m := by
  simp only [forwardSteps_def, h, ↓reduceIte, add_zero]

/-- At `x = 0`, `forwardSteps m ℓ 0 = 0` for `1 ≤ m`. -/
lemma forwardSteps_zero {m : ℕ} (hm : 1 ≤ m) (ℓ : ℕ) : forwardSteps m ℓ 0 = 0 := by
  simp only [forwardSteps, lt_self_iff_false, false_and, ↓reduceIte, add_zero, zero_add]
  exact Nat.div_eq_of_lt (by omega)

/-- At `ℓ = 2`, `forwardSteps m 2 x` reduces to `(x + m - 1) / m`. -/
lemma forwardSteps_two (m x : ℕ) : forwardSteps m 2 x = (x + m - 1) / m := by
  simp only [forwardSteps]
  split_ifs with h
  · rcases h with ⟨hx, h1, h2⟩
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with rfl | hp
      · simp at h2
      · omega
    obtain ⟨hq1, _, hhigh⟩ := ceilDiv_bounds hm1 hx
    generalize (x + m - 1) / m = q at h1 h2 hq1 hhigh ⊢
    rcases eq_or_lt_of_le hq1 with rfl | hq2
    · simp only [one_mul] at h1 h2; omega
    · have := Nat.mul_sub_one q m; omega
  · rfl

/-- Characterization of `forwardSteps m ℓ x ≤ k`. -/
lemma forwardSteps_le_iff {m ℓ : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) (x k : ℕ) :
    forwardSteps m ℓ x ≤ k ↔
      (k = 0 ∧ x = 0) ∨ (1 ≤ k ∧ (x ≤ k * m - ℓ ∨ (k * (m - 1) ≤ x ∧ x ≤ k * m))) := by
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [forwardSteps_zero (by omega)]
    refine iff_of_true (Nat.zero_le k) ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨hk, .inl (Nat.zero_le _)⟩
  · obtain ⟨hq1, hlow, hhigh⟩ := ceilDiv_bounds (m := m) (by omega) hx
    simp only [forwardSteps]
    generalize (x + m - 1) / m = q at hq1 hlow hhigh ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · refine iff_of_false (by split_ifs <;> omega) ?_
      rintro (⟨_, hx0⟩ | ⟨hk, _⟩) <;> omega
    · have hkm1 : k * (m - 1) = k * m - k := Nat.mul_sub_one k m
      rcases lt_trichotomy q k with hlt | heq | hgt
      · have hqk : q * m ≤ (k - 1) * m := Nat.mul_le_mul_right m (by omega)
        have hkm := pred_mul_add k m hk
        exact iff_of_true (by split_ifs <;> omega) (.inr ⟨hk, .inl (by omega)⟩)
      · subst heq; split_ifs with hgap <;> omega
      · have hkq : k * m ≤ (q - 1) * m := Nat.mul_le_mul_right m (by omega)
        exact iff_of_false (by split_ifs <;> omega) (by omega)

/-- Positivity of `forwardSteps m ℓ x` holds iff `0 < x`. -/
lemma forwardSteps_pos_iff {m ℓ : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) {x : ℕ} :
    0 < forwardSteps m ℓ x ↔ 0 < x := by
  have := forwardSteps_le_iff hm hℓm x 0; omega

/-- For `x < m`, `forwardSteps m ℓ x ≤ 2`. -/
lemma forwardSteps_le_two_of_lt {m ℓ : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) {x : ℕ}
    (hx : x < m) : forwardSteps m ℓ x ≤ 2 :=
  (forwardSteps_le_iff hm hℓm x 2).mpr (.inr ⟨by omega, .inl (by omega)⟩)

/-- Adding any jump `s ∈ circulantBaseSet m ℓ` increases `forwardSteps` by at most `1`. -/
lemma forwardSteps_step_add {m ℓ : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) {x s : ℕ}
    (hs : s ∈ circulantBaseSet m ℓ) :
    forwardSteps m ℓ (x + s) ≤ forwardSteps m ℓ x + 1 := by
  have hk := (forwardSteps_le_iff hm hℓm x (forwardSteps m ℓ x)).mp le_rfl
  rw [forwardSteps_le_iff hm hℓm (x + s) (forwardSteps m ℓ x + 1)]
  generalize forwardSteps m ℓ x = k at hk ⊢
  refine .inr ⟨by omega, ?_⟩
  rw [mem_circulantBaseSet_iff] at hs
  have h1 : (k + 1) * m = k * m + m := by ring
  have h2 : (k + 1) * (m - 1) = k * (m - 1) + (m - 1) := by ring
  have h3 : k * (m - 1) ≤ k * m := Nat.mul_le_mul_left k (by omega)
  rcases hk with ⟨hk0, hx0⟩ | ⟨hk1, hxl | ⟨hxr1, hxr2⟩⟩
  · subst hk0; subst hx0; simp only [zero_add, one_mul]
    rcases hs with ⟨_, hsm⟩ | hs1 | hs2
    · exact .inl (by omega)
    · exact .inr ⟨by omega, by omega⟩
    · exact .inr ⟨by omega, by omega⟩
  · have hm_km : m ≤ k * m := Nat.le_mul_of_pos_left m hk1
    rcases hs with ⟨_, hsm⟩ | hs1 | hs2
    · exact .inl (by omega)
    · rw [hs1]; exact .inl (by omega)
    · rw [hs2]; exact .inl (by omega)
  · have hm_km : m ≤ k * m := Nat.le_mul_of_pos_left m hk1
    rcases hs with ⟨_, hsm⟩ | hs1 | hs2
    · exact .inl (by omega)
    · rw [hs1]; exact .inr ⟨by omega, by omega⟩
    · rw [hs2]; exact .inr ⟨by omega, by omega⟩

/-- Subtracting `1` increases `forwardSteps` by at most `1`. -/
lemma forwardSteps_step_sub_one {m ℓ : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) {x : ℕ}
    (hx : 1 ≤ x) : forwardSteps m ℓ (x - 1) ≤ forwardSteps m ℓ x + 1 := by
  have hk := (forwardSteps_le_iff hm hℓm x (forwardSteps m ℓ x)).mp le_rfl
  rw [forwardSteps_le_iff hm hℓm (x - 1) (forwardSteps m ℓ x + 1)]
  generalize forwardSteps m ℓ x = k at hk ⊢
  have h1 : (k + 1) * m = k * m + m := by ring
  refine .inr ⟨by omega, .inl ?_⟩
  rcases hk with ⟨_, hx0⟩ | ⟨_, hxl | ⟨_, hxr2⟩⟩ <;> omega

/-- Every `x ≥ 1` has a predecessor `x - s` (`s ∈ circulantBaseSet m ℓ`) reducing `forwardSteps`
by `1`. -/
lemma forwardSteps_pred {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) {x : ℕ} (hx : 1 ≤ x) :
    ∃ s ∈ circulantBaseSet m ℓ, s ≤ x ∧ forwardSteps m ℓ (x - s) + 1 = forwardSteps m ℓ x := by
  have hℓ_le_m : ℓ ≤ m := by omega
  suffices hex : ∃ s ∈ circulantBaseSet m ℓ, s ≤ x ∧
      forwardSteps m ℓ (x - s) ≤ forwardSteps m ℓ x - 1 by
    obtain ⟨s, hs, hsx, hle⟩ := hex
    have hk_pos : 1 ≤ forwardSteps m ℓ x := (forwardSteps_pos_iff hm hℓ_le_m).mpr (by omega)
    have hstep := forwardSteps_step_add hm hℓ_le_m (x := x - s) hs
    rw [Nat.sub_add_cancel hsx] at hstep
    exact ⟨s, hs, hsx, by omega⟩
  have hk_pos : 1 ≤ forwardSteps m ℓ x := (forwardSteps_pos_iff hm hℓ_le_m).mpr (by omega)
  have hk_le := (forwardSteps_le_iff hm hℓ_le_m x (forwardSteps m ℓ x)).mp le_rfl
  generalize forwardSteps m ℓ x = k at hk_pos hk_le ⊢
  by_cases hxS : x ∈ circulantBaseSet m ℓ
  · exact ⟨x, hxS, le_rfl, by rw [Nat.sub_self, forwardSteps_zero (by omega)]; omega⟩
  · have hk2 : 2 ≤ k := by
      by_contra hlt; have hk1 : k = 1 := by omega
      rw [hk1] at hk_le; rw [mem_circulantBaseSet_iff] at hxS
      rcases hk_le with ⟨h0, _⟩ | ⟨_, h1 | ⟨h2, h3⟩⟩ <;> omega
    rw [mem_circulantBaseSet_iff] at hxS
    have hm_le_km : m ≤ (k - 1) * m := by simpa using Nat.mul_le_mul_right m (by omega : 1 ≤ k - 1)
    by_cases hxm2 : x ≤ m - 2
    · have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
      exact ⟨m - ℓ, by simp [mem_circulantBaseSet_iff]; omega, by omega,
        (forwardSteps_le_iff hm hℓ_le_m _ (k - 1)).mpr (.inr ⟨by omega, .inl (by omega)⟩)⟩
    · have hkm := (pred_mul_add k m (by omega)).symm
      have hkm1 := (pred_mul_add k (m - 1) (by omega)).symm
      have hsub_le : (k - 1) * (m - 1) ≤ (k - 1) * m := Nat.mul_le_mul_left (k - 1) (by omega)
      rcases hk_le with ⟨h0, _⟩ | ⟨_, hxl | ⟨hxr1, hxr2⟩⟩
      · omega
      · exact ⟨m, by simp [mem_circulantBaseSet_iff], by omega,
          (forwardSteps_le_iff hm hℓ_le_m _ (k - 1)).mpr (.inr ⟨by omega, .inl (by omega)⟩)⟩
      · by_cases htop : x = k * m
        · exact ⟨m, by simp [mem_circulantBaseSet_iff], by omega, (forwardSteps_le_iff hm hℓ_le_m _
            (k - 1)).mpr (.inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩)⟩
        · exact ⟨m - 1, by simp [mem_circulantBaseSet_iff], by omega, (forwardSteps_le_iff hm
            hℓ_le_m _ (k - 1)).mpr (.inr ⟨by omega, .inr ⟨by omega, by omega⟩⟩)⟩

/-- Shortest-path wrap-around step count from `u` to `w < u` in `D(n, circulantBaseSet m ℓ) \ 0`
avoiding `0`. -/
def wrapCostBase (m ℓ n u w : ℕ) : ℕ :=
  forwardSteps m ℓ (n + w - u) +
    (if m ∣ (n - u) ∧ m ∣ w then 1 else 0) +
    (if 3 ≤ ℓ ∧ (m - 1) ∣ (n - u) ∧ (m - 1) ∣ w ∧
      (n - u) / (m - 1) + w / (m - 1) ≤ ℓ - 1 then 1 else 0)

lemma wrapCostBase_def (m ℓ n u w : ℕ) :
    wrapCostBase m ℓ n u w =
      forwardSteps m ℓ (n + w - u) +
        (if m ∣ (n - u) ∧ m ∣ w then 1 else 0) +
        (if 3 ≤ ℓ ∧ (m - 1) ∣ (n - u) ∧ (m - 1) ∣ w ∧
          (n - u) / (m - 1) + w / (m - 1) ≤ ℓ - 1 then 1 else 0) := rfl

/-- Positivity of `wrapCostBase` when `0 < n + w - u`. -/
lemma wrapCostBase_pos {m ℓ n u w : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) (hpos : 0 < n + w - u) :
    1 ≤ wrapCostBase m ℓ n u w := by
  have := (forwardSteps_pos_iff hm hℓm).mpr hpos
  rw [wrapCostBase_def]; omega

/-- At `ℓ = 2`, `wrapCostBase` reduces to ceiling division plus the all-`m` detour indicator. -/
lemma wrapCostBase_two (m n u w : ℕ) :
    wrapCostBase m 2 n u w =
      (n + w - u + m - 1) / m + if m ∣ (n - u) ∧ m ∣ w then 1 else 0 := by
  simp [wrapCostBase, forwardSteps_two]

/-- For `1 ≤ r < m`, `m` does not divide `r * (m - 1)`. -/
lemma not_dvd_mul_sub_one {m r : ℕ} (hm : 2 ≤ m) (hr1 : 1 ≤ r) (hrm : r < m) :
    ¬ m ∣ r * (m - 1) := by
  intro hdvd
  have h1 : r * (m - 1) + r = r * m := by
    rw [Nat.mul_sub_one]
    exact Nat.sub_add_cancel (by have := Nat.mul_le_mul_left r (by omega : 1 ≤ m); omega)
  have hdvd_r : m ∣ r := by
    have hdvd_rm : m ∣ r * m := dvd_mul_left m r
    rwa [← h1, Nat.dvd_add_right hdvd] at hdvd_rm
  exact absurd (Nat.le_of_dvd (by omega) hdvd_r) (by omega)

/-- Exact evaluation `forwardSteps m ℓ (q * m) = q` for `1 ≤ q`. -/
lemma forwardSteps_mul_m {m ℓ q : ℕ} (hm : 2 ≤ m) (hℓm : ℓ ≤ m) (hq : 1 ≤ q) :
    forwardSteps m ℓ (q * m) = q := by
  apply le_antisymm
  · exact (forwardSteps_le_iff hm hℓm _ _).mpr
      (.inr ⟨hq, .inr ⟨Nat.mul_le_mul_left q (by omega), le_rfl⟩⟩)
  · by_contra hlt
    have hle := (forwardSteps_le_iff hm hℓm (q * m) (q - 1)).mp
      (Nat.le_sub_one_of_lt (not_le.mp hlt))
    have hqm := (pred_mul_add q m hq).symm
    rcases hle with ⟨_, h0⟩ | ⟨_, h1 | ⟨_, h2⟩⟩ <;> omega

/-- Exact evaluation `forwardSteps m ℓ (q * (m - 1)) = q` for `1 ≤ q ≤ ℓ - 1`. -/
lemma forwardSteps_mul_m_sub_one {m ℓ q : ℕ} (hm : 2 ≤ m) (hℓ : 3 ≤ ℓ)
    (hℓm : 2 * ℓ ≤ m - 1) (hq1 : 1 ≤ q) (hqℓ : q ≤ ℓ - 1) :
    forwardSteps m ℓ (q * (m - 1)) = q := by
  apply le_antisymm
  · exact (forwardSteps_le_iff hm (by omega) _ _).mpr
      (.inr ⟨hq1, .inr ⟨le_rfl, Nat.mul_le_mul_left q (by omega)⟩⟩)
  · by_contra hlt
    have hle := (forwardSteps_le_iff hm (by omega) (q * (m - 1)) (q - 1)).mp
      (Nat.le_sub_one_of_lt (not_le.mp hlt))
    have hpos : 0 < q * (m - 1) := Nat.mul_pos (by omega) (by omega)
    have h1 : q * (m - 1) = q * m - q := Nat.mul_sub_one q m
    have h2 := (pred_mul_add q m hq1).symm
    have h3 : q ≤ q * m := by simpa using Nat.mul_le_mul_left q (by omega : 1 ≤ m)
    rcases hle with ⟨_, h0⟩ | ⟨_, h1' | ⟨_, h2'⟩⟩ <;> omega

/-- Characterization of `wrapCostBase m ℓ n u w ≤ k`. -/
lemma wrapCostBase_le_iff {m ℓ n u w : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (hun : u < n) (hw1 : 1 ≤ w) (k : ℕ) :
    wrapCostBase m ℓ n u w ≤ k ↔
      forwardSteps m ℓ (n + w - u) ≤ k ∧
        ¬ (n + w - u = k * m ∧ m ∣ (n - u)) ∧
        ¬ (3 ≤ ℓ ∧ 2 ≤ k ∧ k ≤ ℓ - 1 ∧ n + w - u = k * (m - 1) ∧ (m - 1) ∣ (n - u)) := by
  have hℓ_le_m : ℓ ≤ m := by omega
  let A := n - u; let B := w
  have hA1 : 1 ≤ A := by omega
  have hAB : n + w - u = A + B := by omega
  let q := forwardSteps m ℓ (A + B)
  have hq1 : 1 ≤ q := (forwardSteps_pos_iff hm hℓ_le_m).mpr (by omega)
  let P1 : Prop := m ∣ A ∧ m ∣ B
  let P2 : Prop := 3 ≤ ℓ ∧ (m - 1) ∣ A ∧ (m - 1) ∣ B ∧ A / (m - 1) + B / (m - 1) ≤ ℓ - 1
  have hP1_iff : P1 ↔ ∃ r ≥ 2, A + B = r * m ∧ m ∣ A := by
    refine ⟨fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ ↦ ?_, fun ⟨r, _, hsum, hdvdA⟩ ↦
      ⟨hdvdA, (Nat.dvd_add_right hdvdA).mp ⟨r, by rw [hsum]; ring⟩⟩⟩
    have ha1 : 1 ≤ a := by rcases a with _ | a <;> omega
    have hb1 : 1 ≤ b := by rcases b with _ | b <;> omega
    exact ⟨a + b, by omega, by rw [ha, hb]; ring, ⟨a, ha⟩⟩
  have hP2_iff : P2 ↔ ∃ r, 3 ≤ ℓ ∧ 2 ≤ r ∧ r ≤ ℓ - 1 ∧ A + B = r * (m - 1) ∧ (m - 1) ∣ A := by
    have hm1_pos : 0 < m - 1 := by omega
    constructor
    · rintro ⟨hℓ3, ⟨a, ha⟩, ⟨b, hb⟩, hdiv⟩
      have ha_div : A / (m - 1) = a := by rw [ha, mul_comm, Nat.mul_div_cancel _ hm1_pos]
      have hb_div : B / (m - 1) = b := by rw [hb, mul_comm, Nat.mul_div_cancel _ hm1_pos]
      have ha1 : 1 ≤ a := by rcases a with _ | a <;> omega
      have hb1 : 1 ≤ b := by rcases b with _ | b <;> omega
      exact ⟨a + b, hℓ3, by omega, by omega, by rw [ha, hb]; ring, ⟨a, ha⟩⟩
    · rintro ⟨r, hℓ3, hr2, hrℓ, hsum, hdvdA⟩
      have hdvdB : (m - 1) ∣ B := (Nat.dvd_add_right hdvdA).mp ⟨r, by rw [hsum]; ring⟩
      obtain ⟨a, ha⟩ := hdvdA; obtain ⟨b, hb⟩ := hdvdB
      have ha_div : A / (m - 1) = a := by rw [ha, mul_comm, Nat.mul_div_cancel _ hm1_pos]
      have hb_div : B / (m - 1) = b := by rw [hb, mul_comm, Nat.mul_div_cancel _ hm1_pos]
      have hr_eq : a + b = r := Nat.eq_of_mul_eq_mul_right hm1_pos (by
        calc (a + b) * (m - 1) = (m - 1) * a + (m - 1) * b := by ring
          _ = r * (m - 1) := by rw [← ha, ← hb, hsum])
      exact ⟨hℓ3, ⟨a, ha⟩, ⟨b, hb⟩, by omega⟩
  have hdisj : ¬ (P1 ∧ P2) := by
    rintro ⟨hp1, hp2⟩
    obtain ⟨r1, _, hsum1, _⟩ := hP1_iff.mp hp1
    obtain ⟨r2, hℓ3, hr2, hrℓ, hsum2, _⟩ := hP2_iff.mp hp2
    have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
    exact not_dvd_mul_sub_one (r := r2) hm (by omega) (by omega)
      ⟨r1, by rw [← hsum2, hsum1]; ring⟩
  have hP1_q : P1 → q ≥ 2 ∧ A + B = q * m ∧ m ∣ A := fun hp1 ↦ by
    obtain ⟨r, hr2, hsum, hdvdA⟩ := hP1_iff.mp hp1
    have hqr : q = r := by dsimp only [q]; rw [hsum, forwardSteps_mul_m hm hℓ_le_m (by omega)]
    exact ⟨by omega, hqr ▸ hsum, hdvdA⟩
  have hP2_q : P2 → 3 ≤ ℓ ∧ 2 ≤ q ∧ q ≤ ℓ - 1 ∧ A + B = q * (m - 1) ∧ (m - 1) ∣ A := fun hp2 ↦ by
    obtain ⟨r, hℓ3, hr2, hrℓ, hsum, hdvdA⟩ := hP2_iff.mp hp2
    have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
    have hqr : q = r := by
      dsimp only [q]; rw [hsum, forwardSteps_mul_m_sub_one hm hℓ3 h2ℓ (by omega) hrℓ]
    exact ⟨hℓ3, by omega, by omega, hqr ▸ hsum, hdvdA⟩
  simp only [wrapCostBase, hAB]
  change (q + (if P1 then 1 else 0) + (if P2 then 1 else 0)) ≤ k ↔
    q ≤ k ∧ ¬ (A + B = k * m ∧ m ∣ A) ∧
      ¬ (3 ≤ ℓ ∧ 2 ≤ k ∧ k ≤ ℓ - 1 ∧ A + B = k * (m - 1) ∧ (m - 1) ∣ A)
  rcases lt_trichotomy q k with hlt | rfl | hgt
  · have hlhs : q + (if P1 then 1 else 0) + (if P2 then 1 else 0) ≤ k := by
      by_cases hp1 : P1
      · have hp2 : ¬ P2 := fun hp2 ↦ hdisj ⟨hp1, hp2⟩
        simp only [hp1, hp2, ↓reduceIte]; omega
      · split_ifs <;> omega
    refine iff_of_true hlhs ⟨by omega, ?_, ?_⟩
    · rintro ⟨hsum, _⟩
      have hqk : q = k := by dsimp only [q]; rw [hsum, forwardSteps_mul_m hm hℓ_le_m (by omega)]
      omega
    · rintro ⟨hℓ3, _, hkℓ, hsum, _⟩
      have h2ℓ : 2 * ℓ ≤ m - 1 := hℓm.resolve_left (by omega)
      have hqk : q = k := by
        dsimp only [q]; rw [hsum, forwardSteps_mul_m_sub_one hm hℓ3 h2ℓ (by omega) hkℓ]
      omega
  · refine ⟨fun hlhs ↦ ?_, fun ⟨_, hn1, hn2⟩ ↦ ?_⟩
    · have hnp1 : ¬ P1 := fun hp1 ↦ by
        simp only [hp1, ↓reduceIte] at hlhs; split_ifs at hlhs <;> omega
      have hnp2 : ¬ P2 := fun hp2 ↦ by simp only [hnp1, hp2, ↓reduceIte] at hlhs; omega
      refine ⟨le_rfl, fun ⟨hsum, hdvdA⟩ ↦ hnp1 (hP1_iff.mpr ⟨q, ?_, hsum, hdvdA⟩),
        fun ⟨hℓ3, hq2, hqℓ, hsum, hdvdA⟩ ↦ hnp2 (hP2_iff.mpr ⟨q, hℓ3, hq2, hqℓ, hsum, hdvdA⟩)⟩
      by_contra h1; have hq_eq : q = 1 := by omega
      rw [hq_eq, one_mul] at hsum; exact absurd (Nat.le_of_dvd hA1 hdvdA) (by omega)
    · have hnp1 : ¬ P1 := fun hp1 ↦ hn1 (let ⟨_, hs, hd⟩ := hP1_q hp1; ⟨hs, hd⟩)
      have hnp2 : ¬ P2 := fun hp2 ↦ hn2 (hP2_q hp2)
      simp [hnp1, hnp2]
  · exact iff_of_false (by split_ifs <;> omega) (by omega)

end BaseSetsAndArithmetic

/-! ### Section 2: Distances and Transmissions in `D(n, [1, m])` and `D(n, circulantBaseSet m ℓ)` -/

section FullDistancesAndTransmissions

private lemma zmod_val_pos_of_ne_zero' {n : ℕ} [NeZero n] {x : ZMod n} (hx : x ≠ 0) :
    1 ≤ x.val :=
  Nat.pos_of_ne_zero fun h ↦ hx (ZMod.val_injective n (h.trans ZMod.val_zero.symm))

/-- Representative formula for `(x - 1).val` in `ZMod n`. -/
lemma zmod_val_sub_one' {n : ℕ} [NeZero n] (hn : 2 ≤ n) (x : ZMod n) :
    (x - 1).val = if x.val = 0 then n - 1 else x.val - 1 := by
  have hxlt := x.val_lt
  split_ifs with hx0
  · have hx : x = 0 := ZMod.val_injective n (hx0.trans ZMod.val_zero.symm)
    subst hx
    rw [zero_sub, show (-1 : ZMod n) = ((n - 1 : ℕ) : ZMod n) by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub, Nat.cast_one],
      ZMod.val_natCast_of_lt (by omega)]
  · rw [show x - 1 = ((x.val - 1 : ℕ) : ZMod n) by
      rw [Nat.cast_sub (by omega), ZMod.natCast_zmod_val, Nat.cast_one],
      ZMod.val_natCast_of_lt (by omega)]

/-- Representative formula for `(x + k).val` in `ZMod n` when `k < n`. -/
lemma zmod_val_add_nat' {n k : ℕ} [NeZero n] (hk : k < n) (x : ZMod n) :
    (x + (k : ZMod n)).val = if x.val + k < n then x.val + k else x.val + k - n := by
  have hxlt := x.val_lt
  rw [show x + (k : ZMod n) = ((x.val + k : ℕ) : ZMod n) by
    rw [Nat.cast_add, ZMod.natCast_zmod_val]]
  split_ifs with hlt
  · exact ZMod.val_natCast_of_lt hlt
  · rw [show ((x.val + k : ℕ) : ZMod n) = ((x.val + k - n : ℕ) : ZMod n) by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, sub_zero],
      ZMod.val_natCast_of_lt (by omega)]

/-- Up to the wrap cutoff `a * m + r`, forward steps do not exceed the backward distance
`a * (m + 1) + 1 + r - t`. -/
lemma forwardSteps_le_sub_of_le_cutoff {m ℓ a r t : ℕ} (hm : 2 ≤ m)
    (hℓm : ℓ ≤ m) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m) (ht : t ≤ a * m + r) :
    forwardSteps m ℓ t ≤ a * (m + 1) + 1 + r - t := by
  suffices forwardSteps m ℓ t ≤ a + 1 by
    have : a * (m + 1) = a * m + a := by ring
    omega
  rw [forwardSteps_le_iff hm hℓm t (a + 1)]
  have h1 : (a + 1) * m = a * m + m := by ring
  have h2 : (a + 1) * (m - 1) = a * m + m - a - 1 := by rw [Nat.mul_sub_one, h1]; omega
  exact .inr ⟨by omega, by omega⟩

/-- Strictly past the wrap cutoff `a * m + r + 1`, the backward distance is strictly smaller than
`forwardSteps m ℓ t`. -/
lemma sub_lt_forwardSteps_of_gt_cutoff {m ℓ a r t : ℕ} (hm : 2 ≤ m)
    (hℓm : ℓ ≤ m) (ht1 : a * m + r + 1 ≤ t) (ht2 : t < a * (m + 1) + 1 + r) :
    a * (m + 1) + 1 + r - t < forwardSteps m ℓ t := by
  have hnot : ¬ forwardSteps m ℓ t ≤ a := by
    rw [forwardSteps_le_iff hm hℓm t a]; rintro (⟨_, ht0⟩ | ⟨_, h1 | ⟨_, h2⟩⟩) <;> omega
  have : a * (m + 1) = a * m + a := by ring
  omega

/-- Distance from `0` to `x` in `circulantDigraph n (circulantBaseSet m ℓ)` at
`n = a * (m + 1) + 1 + r`. -/
theorem dist_circulantBaseSet_zero_aux {m ℓ a r : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (x : ZMod (a * (m + 1) + 1 + r)) :
    (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)).dist 0 x =
      min (forwardSteps m ℓ x.val) (a * (m + 1) + 1 + r - x.val) := by
  let n := a * (m + 1) + 1 + r
  have hn_ge : m + 2 ≤ a * (m + 1) + 1 + r := by nlinarith
  have : NeZero n := ⟨by dsimp only [n]; omega⟩
  have hℓ_le_m : ℓ ≤ m := by omega
  apply dist_eq_of_step_and_pred
    (d := fun y : ZMod n ↦ min (forwardSteps m ℓ y.val) (n - y.val))
  · rw [ZMod.val_zero, forwardSteps_zero (by omega), min_eq_left (Nat.zero_le _)]
  · intro u w hadj
    have hult : u.val < a * (m + 1) + 1 + r := u.val_lt
    rw [circulantDigraph_adj] at hadj
    rcases hadj with rfl | ⟨s, hs, rfl⟩
    · have hval := zmod_val_sub_one' (n := n) (by dsimp only [n]; omega) u
      dsimp only [n] at hval ⊢; rw [hval]
      split_ifs with hu0
      · rw [hu0, forwardSteps_zero (by omega)]; exact le_trans (min_le_right _ _) (by omega)
      · have hfs := forwardSteps_step_sub_one hm hℓ_le_m (x := u.val) (by omega)
        exact min_le_iff.mpr (Or.elim
          (le_total (forwardSteps m ℓ u.val) (a * (m + 1) + 1 + r - u.val))
          (fun h ↦ .inl (by rw [min_eq_left h]; omega))
          (fun h ↦ .inr (by rw [min_eq_right h]; omega)))
    · have hs_le_m : s ≤ m := by rw [mem_circulantBaseSet_iff] at hs; omega
      have hval := zmod_val_add_nat' (n := n) (k := s) (by dsimp only [n]; omega) u
      dsimp only [n] at hval ⊢; rw [hval]
      split_ifs with hlt
      · have hfs := forwardSteps_step_add hm hℓ_le_m (x := u.val) hs
        exact min_le_iff.mpr (Or.elim
          (le_total (forwardSteps m ℓ u.val) (a * (m + 1) + 1 + r - u.val))
          (fun h ↦ .inl (by rw [min_eq_left h]; omega))
          (fun h ↦ .inr (by rw [min_eq_right h]; omega)))
      · have hfs_pos : 1 ≤ forwardSteps m ℓ u.val :=
          (forwardSteps_pos_iff hm hℓ_le_m).mpr (by omega)
        have hd_pos : 1 ≤ min (forwardSteps m ℓ u.val) (a * (m + 1) + 1 + r - u.val) :=
          le_min hfs_pos (by omega)
        have hw_fs := forwardSteps_le_two_of_lt hm hℓ_le_m (x := u.val + s - (a * (m + 1) + 1 + r))
          (by omega)
        exact le_trans (min_le_left _ _) (by omega)
  · intro w hw0
    have hw1 : 1 ≤ w.val := zmod_val_pos_of_ne_zero' hw0
    have hwlt : w.val < a * (m + 1) + 1 + r := w.val_lt
    by_cases hcut : w.val ≤ a * m + r
    · obtain ⟨s, hs, hsw, hpred⟩ := forwardSteps_pred hm hℓ hℓm hw1
      refine ⟨((w.val - s : ℕ) : ZMod n), ?_, ?_⟩
      · rw [circulantDigraph_adj]
        exact .inr ⟨s, hs, by rw [← Nat.cast_add, Nat.sub_add_cancel hsw, ZMod.natCast_zmod_val]⟩
      · dsimp only [n]; rw [ZMod.val_natCast_of_lt (by omega),
          min_eq_left (forwardSteps_le_sub_of_le_cutoff hm hℓ_le_m hℓa hr (by omega)),
          min_eq_left (forwardSteps_le_sub_of_le_cutoff hm hℓ_le_m hℓa hr hcut), hpred]
    · refine ⟨((w.val + 1 : ℕ) : ZMod n), ?_, ?_⟩
      · rw [circulantDigraph_adj]
        exact .inl (by rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, add_sub_cancel_right])
      · dsimp only [n]
        rw [min_eq_right (le_of_lt (sub_lt_forwardSteps_of_gt_cutoff hm hℓ_le_m (by omega) hwlt))]
        by_cases htop : w.val + 1 = a * (m + 1) + 1 + r
        · rw [htop, ZMod.natCast_self, ZMod.val_zero, forwardSteps_zero (by omega)]; omega
        · rw [ZMod.val_natCast_of_lt (by omega), min_eq_right (le_of_lt
            (sub_lt_forwardSteps_of_gt_cutoff hm hℓ_le_m (by omega) (by omega)))]; omega

/-- Distance from `0` to `x` in `circulantDigraph n (Finset.Icc 1 m)` for
`n = a * (m + 1) + 1 + r` (`2 ≤ m`, `1 ≤ a`, `r ≤ m`). -/
theorem dist_circulant_Icc_zero {m a r : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hr : r ≤ m)
    (x : ZMod (a * (m + 1) + 1 + r)) :
    (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)).dist 0 x =
      min ((x.val + m - 1) / m) (a * (m + 1) + 1 + r - x.val) := by
  rw [← circulantBaseSet_two hm,
    dist_circulantBaseSet_zero_aux hm le_rfl (.inl rfl) ha (by omega) hr x, forwardSteps_two]

/-- All-pairs distance in `circulantDigraph n (Finset.Icc 1 m)` for `n = a * (m + 1) + 1 + r`
(`2 ≤ m`, `1 ≤ a`, `r ≤ m`). -/
theorem dist_circulant_Icc {m a r : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hr : r ≤ m)
    (u w : ZMod (a * (m + 1) + 1 + r)) :
    (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)).dist u w =
      min (((w - u).val + m - 1) / m) (a * (m + 1) + 1 + r - (w - u).val) := by
  have hiso := (circulantShiftIso (a * (m + 1) + 1 + r) (Finset.Icc 1 m) (-u)).dist_eq u w
  simp only [circulantShiftIso_apply, add_neg_cancel, ← sub_eq_add_neg] at hiso
  rw [← hiso, dist_circulant_Icc_zero hm ha hr (w - u)]

/-- Reindexes a sum over `ZMod n` to `Finset.range n` via `ZMod.val`. -/
lemma sum_zmod_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) [NeZero n]
    (f : ℕ → M) : (∑ x : ZMod n, f x.val) = ∑ t ∈ Finset.range n, f t :=
  Finset.sum_bij (fun x _ ↦ x.val) (fun x _ ↦ Finset.mem_range.mpr x.val_lt)
    (fun _ _ _ _ h ↦ ZMod.val_injective n h)
    (fun t ht ↦ ⟨(t : ZMod n), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp ht)⟩)
    (fun _ _ ↦ rfl)

/-- Triangular sum identity `∑ k ∈ range a, (k + 1) = (a + 1).choose 2`. -/
lemma sum_range_succ_choose_two (a : ℕ) :
    (∑ k ∈ Finset.range a, (k + 1)) = (a + 1).choose 2 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ (a + 1) 1, Nat.choose_one_right]; ring

/-- Reversed triangular sum identity `∑ j ∈ range a, (a - j) = (a + 1).choose 2`. -/
lemma sum_range_sub_choose_two (a : ℕ) :
    (∑ j ∈ Finset.range a, (a - j)) = (a + 1).choose 2 := by
  rw [← sum_range_succ_choose_two]
  exact Finset.sum_bij (fun j _ ↦ a - 1 - j)
    (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
    (fun k hk ↦ ⟨a - 1 - k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega),
      by have := Finset.mem_range.mp hk; omega⟩)
    (fun j hj ↦ by have := Finset.mem_range.mp hj; omega)

private lemma sum_ceilDiv_blocks (m a : ℕ) (hm : 1 ≤ m) :
    (∑ t ∈ Finset.range (a * m + 1), (t + m - 1) / m) = m * (a + 1).choose 2 := by
  induction a with
  | zero =>
    simp only [zero_mul, zero_add, Finset.range_one, Finset.sum_singleton]
    rw [show (1 : ℕ).choose 2 = 0 from rfl, mul_zero]; exact Nat.div_eq_of_lt (by omega)
  | succ a ih =>
    rw [show (a + 1) * m + 1 = (a * m + 1) + m by ring, Finset.sum_range_add, ih]
    have hblock : ∀ j ∈ Finset.range m, (a * m + 1 + j + m - 1) / m = a + 1 := fun j hj ↦ by
      have hjlt : j < m := Finset.mem_range.mp hj
      have h1 : (a + 1) * m ≤ a * m + 1 + j + m - 1 := by
        have : (a + 1) * m = a * m + m := by ring
        omega
      have h2 : a * m + 1 + j + m - 1 < (a + 2) * m := by
        have : (a + 2) * m = a * m + 2 * m := by ring
        omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr h2))
        ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    rw [Finset.sum_congr rfl hblock, Finset.sum_const, Finset.card_range, smul_eq_mul,
      Nat.choose_succ_succ (a + 1) 1, Nat.choose_one_right]; ring

/-- **Vertex out-transmission formula** for `circulantDigraph n (Finset.Icc 1 m)` at
`n = a * (m + 1) + 1 + r` (`2 ≤ m`, `1 ≤ a`, `r ≤ m`):
`σ⁺(v) = (m + 1) * (a + 1).choose 2 + r * (a + 1)`. -/
theorem outTransmission_circulant_Icc {m a r : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hr : r ≤ m)
    (v : ZMod (a * (m + 1) + 1 + r)) :
    outTransmission (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) v =
      (m + 1) * (a + 1).choose 2 + r * (a + 1) := by
  have : NeZero (a * (m + 1) + 1 + r) := ⟨by nlinarith⟩
  have hn_split : a * (m + 1) + 1 + r = (a * m + 1 + r) + a := by ring
  rw [outTransmission_eq_of_isVertexTransitive
      (isVertexTransitive_circulantDigraph _ (Finset.Icc 1 m)) v 0,
    outTransmission_def, Finset.sum_congr rfl (fun x _ ↦ dist_circulant_Icc_zero hm ha hr x),
    sum_zmod_eq_sum_range (a * (m + 1) + 1 + r)
      (fun t ↦ min ((t + m - 1) / m) (a * (m + 1) + 1 + r - t)),
    show Finset.range (a * (m + 1) + 1 + r) = Finset.range ((a * m + 1 + r) + a) by rw [hn_split],
    Finset.sum_range_add, Finset.sum_range_add]
  have h1 : (∑ t ∈ Finset.range (a * m + 1),
      min ((t + m - 1) / m) (a * (m + 1) + 1 + r - t)) = m * (a + 1).choose 2 := by
    have hcongr : ∀ t ∈ Finset.range (a * m + 1),
        min ((t + m - 1) / m) (a * (m + 1) + 1 + r - t) = (t + m - 1) / m := fun t ht ↦ by
      have htle := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
      rw [← forwardSteps_two m t]
      exact min_eq_left (forwardSteps_le_sub_of_le_cutoff hm hm (by omega) hr (by omega))
    rw [Finset.sum_congr rfl hcongr, sum_ceilDiv_blocks m a (by omega)]
  have h2 : (∑ j ∈ Finset.range r,
      min ((a * m + 1 + j + m - 1) / m) (a * (m + 1) + 1 + r - (a * m + 1 + j))) =
      r * (a + 1) := by
    have hcongr : ∀ j ∈ Finset.range r,
        min ((a * m + 1 + j + m - 1) / m) (a * (m + 1) + 1 + r - (a * m + 1 + j)) =
          a + 1 := fun j hj ↦ by
      have hjlt : j < r := Finset.mem_range.mp hj
      rw [← forwardSteps_two m (a * m + 1 + j),
        min_eq_left (forwardSteps_le_sub_of_le_cutoff hm hm (by omega) hr (by omega)),
        forwardSteps_two]
      have hlow : (a + 1) * m ≤ a * m + 1 + j + m - 1 := by
        have : (a + 1) * m = a * m + m := by ring
        omega
      have hhigh : a * m + 1 + j + m - 1 < (a + 2) * m := by
        have : (a + 2) * m = a * m + 2 * m := by ring
        omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr hhigh))
        ((Nat.le_div_iff_mul_le (by omega)).mpr hlow)
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h3 : (∑ j ∈ Finset.range a,
      min ((a * m + 1 + r + j + m - 1) / m) (a * (m + 1) + 1 + r - (a * m + 1 + r + j))) =
      (a + 1).choose 2 := by
    have hcongr : ∀ j ∈ Finset.range a,
        min ((a * m + 1 + r + j + m - 1) / m) (a * (m + 1) + 1 + r - (a * m + 1 + r + j)) =
          a - j := fun j hj ↦ by
      have hjlt : j < a := Finset.mem_range.mp hj
      rw [← forwardSteps_two m (a * m + 1 + r + j),
        min_eq_right (le_of_lt (sub_lt_forwardSteps_of_gt_cutoff hm hm (by omega) (by omega)))]
      omega
    rw [Finset.sum_congr rfl hcongr, sum_range_sub_choose_two]
  rw [h1, h2, h3]; ring

/-- **Vertex in-transmission formula** for `circulantDigraph n (Finset.Icc 1 m)` at
`n = a * (m + 1) + 1 + r` (`2 ≤ m`, `1 ≤ a`, `r ≤ m`). -/
theorem inTransmission_circulant_Icc {m a r : ℕ} (hm : 2 ≤ m) (ha : 1 ≤ a) (hr : r ≤ m)
    (v : ZMod (a * (m + 1) + 1 + r)) :
    inTransmission (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) v =
      (m + 1) * (a + 1).choose 2 + r * (a + 1) := by
  rw [← outTransmission_eq_inTransmission_of_isVertexTransitive
    (isVertexTransitive_circulantDigraph _ _) v]
  exact outTransmission_circulant_Icc hm ha hr v

private lemma sum_gap_indicators {m ℓ N : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ) (hℓm : ℓ ≤ m)
    (hN : (ℓ - 2) * m ≤ N) :
    (∑ t ∈ Finset.range (N + 1),
      if 0 < t ∧ ((t + m - 1) / m) * m - ℓ < t ∧ t < ((t + m - 1) / m) * (m - 1) then 1 else 0) =
      (ℓ - 1).choose 2 := by
  let S := (Finset.range (N + 1)).filter fun t ↦
    0 < t ∧ ((t + m - 1) / m) * m - ℓ < t ∧ t < ((t + m - 1) / m) * (m - 1)
  rw [show (∑ t ∈ Finset.range (N + 1),
      if 0 < t ∧ ((t + m - 1) / m) * m - ℓ < t ∧ t < ((t + m - 1) / m) * (m - 1) then 1 else 0) =
      S.card by rw [Finset.card_eq_sum_ones, Finset.sum_filter]]
  let T := (Finset.range (ℓ - 2)).sigma fun k ↦ Finset.range (ℓ - 2 - k)
  have hcardT : T.card = (ℓ - 1).choose 2 := by
    simp only [T, Finset.card_sigma, Finset.card_range, sum_range_sub_choose_two]
    congr 1; omega
  rw [← hcardT]; symm
  refine Finset.card_bij (fun p _ ↦ (p.1 + 1) * m - ℓ + 1 + p.2) ?_ ?_ ?_
  · rintro ⟨k, j⟩ hp
    simp only [T, Finset.mem_sigma, Finset.mem_range] at hp; rcases hp with ⟨hk, hj⟩; dsimp only
    have hm_km : m ≤ (k + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    have hlow : k * m + 1 ≤ (k + 1) * m - ℓ + 1 + j := by
      have : (k + 1) * m = k * m + m := by ring
      omega
    have hhigh : (k + 1) * m - ℓ + 1 + j < (k + 1) * (m - 1) := by rw [Nat.mul_sub_one]; omega
    have hq : ((k + 1) * m - ℓ + 1 + j + m - 1) / m = k + 1 := by
      have h1 : (k + 1) * m ≤ (k + 1) * m - ℓ + 1 + j + m - 1 := by
        have : (k + 1) * m = k * m + m := by ring
        omega
      have h2 : (k + 1) * m - ℓ + 1 + j + m - 1 < (k + 2) * m := by
        have : (k + 2) * m = (k + 1) * m + m := by ring
        omega
      exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr h2))
        ((Nat.le_div_iff_mul_le (by omega)).mpr h1)
    have htN : (k + 1) * m - ℓ + 1 + j ≤ N := by
      have := Nat.mul_le_mul_right m (by omega : k + 1 ≤ ℓ - 2); omega
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega, by rw [hq]; omega, by rw [hq]; exact hhigh⟩
  · rintro ⟨k₁, j₁⟩ hp₁ ⟨k₂, j₂⟩ hp₂ heq
    simp only [T, Finset.mem_sigma, Finset.mem_range] at hp₁ hp₂; dsimp only at heq
    have hm_km₁ : m ≤ (k₁ + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    have hm_km₂ : m ≤ (k₂ + 1) * m := Nat.le_mul_of_pos_left m (by omega)
    have hb₁ : k₁ * m + 1 ≤ (k₁ + 1) * m - ℓ + 1 + j₁ ∧
        (k₁ + 1) * m - ℓ + 1 + j₁ ≤ (k₁ + 1) * m := by
      have : (k₁ + 1) * m = k₁ * m + m := by ring
      omega
    have hb₂ : k₂ * m + 1 ≤ (k₂ + 1) * m - ℓ + 1 + j₂ ∧
        (k₂ + 1) * m - ℓ + 1 + j₂ ≤ (k₂ + 1) * m := by
      have : (k₂ + 1) * m = k₂ * m + m := by ring
      omega
    have hk_eq : k₁ = k₂ := by
      rcases lt_trichotomy k₁ k₂ with hlt | h | hgt
      · have : (k₁ + 1) * m ≤ k₂ * m := Nat.mul_le_mul_right m hlt
        omega
      · exact h
      · have : (k₂ + 1) * m ≤ k₁ * m := Nat.mul_le_mul_right m hgt
        omega
    subst hk_eq
    have hj_eq : j₁ = j₂ := by omega
    subst hj_eq; rfl
  · intro t ht
    simp only [S, Finset.mem_filter, Finset.mem_range] at ht
    rcases ht with ⟨_, ht0, ht1, ht2⟩
    obtain ⟨hq1, hlow, hhigh⟩ := ceilDiv_bounds (m := m) (by omega) ht0
    generalize (t + m - 1) / m = q at ht1 ht2 hq1 hlow hhigh ⊢
    have hmul : q * (m - 1) = q * m - q := Nat.mul_sub_one q m
    have hqm : m ≤ q * m := Nat.le_mul_of_pos_left m hq1
    exact ⟨⟨q - 1, t - (q * m - ℓ + 1)⟩,
      by simp only [T, Finset.mem_sigma, Finset.mem_range]; exact ⟨by omega, by omega⟩,
      by simp only [Nat.sub_add_cancel hq1]; omega⟩

/-- Replacing `[1, m]` by `circulantBaseSet m ℓ = [1, m - ℓ] ∪ {m - 1, m}` increases every vertex
out-transmission by `(ℓ - 1).choose 2`. -/
theorem outTransmission_circulantBaseSet {m ℓ a r : ℕ} (hm : 2 ≤ m) (hℓ : 2 ≤ ℓ)
    (hℓm : ℓ = 2 ∨ 2 * ℓ ≤ m - 1) (ha : 1 ≤ a) (hℓa : ℓ - 1 ≤ a) (hr : r ≤ m)
    (v : ZMod (a * (m + 1) + 1 + r)) :
    outTransmission (circulantDigraph (a * (m + 1) + 1 + r) (circulantBaseSet m ℓ)) v =
      outTransmission (circulantDigraph (a * (m + 1) + 1 + r) (Finset.Icc 1 m)) 0 +
        (ℓ - 1).choose 2 := by
  have : NeZero (a * (m + 1) + 1 + r) := ⟨by nlinarith⟩
  have hℓ_le_m : ℓ ≤ m := by omega
  have hn_split : a * (m + 1) + 1 + r = (a * m + r + 1) + a := by ring
  rw [outTransmission_eq_of_isVertexTransitive
      (isVertexTransitive_circulantDigraph _ (circulantBaseSet m ℓ)) v 0,
    outTransmission_def, outTransmission_def,
    Finset.sum_congr rfl (fun x _ ↦ dist_circulantBaseSet_zero_aux hm hℓ hℓm ha hℓa hr x),
    Finset.sum_congr rfl (fun x _ ↦ dist_circulant_Icc_zero hm ha hr x),
    sum_zmod_eq_sum_range (a * (m + 1) + 1 + r)
      (fun t ↦ min (forwardSteps m ℓ t) (a * (m + 1) + 1 + r - t)),
    sum_zmod_eq_sum_range (a * (m + 1) + 1 + r)
      (fun t ↦ min ((t + m - 1) / m) (a * (m + 1) + 1 + r - t)),
    show Finset.range (a * (m + 1) + 1 + r) = Finset.range ((a * m + r + 1) + a) by rw [hn_split],
    Finset.sum_range_add (fun t ↦ min (forwardSteps m ℓ t) (a * (m + 1) + 1 + r - t)),
    Finset.sum_range_add (fun t ↦ min ((t + m - 1) / m) (a * (m + 1) + 1 + r - t))]
  have htail : (∑ j ∈ Finset.range a,
      min (forwardSteps m ℓ (a * m + r + 1 + j))
        (a * (m + 1) + 1 + r - (a * m + r + 1 + j))) =
      ∑ j ∈ Finset.range a,
        min ((a * m + r + 1 + j + m - 1) / m)
          (a * (m + 1) + 1 + r - (a * m + r + 1 + j)) :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hjlt : j < a := Finset.mem_range.mp hj
      rw [min_eq_right (le_of_lt (sub_lt_forwardSteps_of_gt_cutoff hm hℓ_le_m (by omega)
          (by omega))), ← forwardSteps_two m (a * m + r + 1 + j),
        min_eq_right (le_of_lt (sub_lt_forwardSteps_of_gt_cutoff hm hm (by omega) (by omega)))]
  have hhead : (∑ t ∈ Finset.range (a * m + r + 1),
      min (forwardSteps m ℓ t) (a * (m + 1) + 1 + r - t)) =
      (∑ t ∈ Finset.range (a * m + r + 1),
        min ((t + m - 1) / m) (a * (m + 1) + 1 + r - t)) + (ℓ - 1).choose 2 := by
    have hL : ∀ t ∈ Finset.range (a * m + r + 1),
        min (forwardSteps m ℓ t) (a * (m + 1) + 1 + r - t) = forwardSteps m ℓ t := fun t ht ↦
      min_eq_left (forwardSteps_le_sub_of_le_cutoff hm hℓ_le_m hℓa hr
        (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))
    have hR : ∀ t ∈ Finset.range (a * m + r + 1),
        min ((t + m - 1) / m) (a * (m + 1) + 1 + r - t) = (t + m - 1) / m := fun t ht ↦ by
      rw [← forwardSteps_two m t]
      exact min_eq_left (forwardSteps_le_sub_of_le_cutoff hm hm (by omega) hr
        (Nat.le_of_lt_succ (Finset.mem_range.mp ht)))
    rw [Finset.sum_congr rfl hL, Finset.sum_congr rfl hR]
    change (∑ t ∈ Finset.range (a * m + r + 1),
      ((t + m - 1) / m +
        if 0 < t ∧ ((t + m - 1) / m) * m - ℓ < t ∧ t < ((t + m - 1) / m) * (m - 1)
        then 1 else 0)) = _
    rw [Finset.sum_add_distrib]
    congr 1
    exact sum_gap_indicators hm hℓ hℓ_le_m
      (by have := Nat.mul_le_mul_right m (by omega : ℓ - 2 ≤ a); omega)
  rw [hhead, htail]; ring

end FullDistancesAndTransmissions

end Papers.arxiv_2501_00102
