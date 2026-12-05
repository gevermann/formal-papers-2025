module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Caragiannis, Kasper Green Larsen,
   Sudarshan Shyam, "A new lower bound for multi-color discrepancy with applications to fair
   division", arXiv:2502.10516, https://arxiv.org/abs/2502.10516. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_10516.Defs
public import Papers.arxiv_2502_10516.ReverseChernoff

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multi-Color Discrepancy and Consensus `1/k`-Division Lower Bounds

This module formalizes Section 3 (`sec:disc`, `main.tex:300-434`) of
Caragiannis–Larsen–Shyam (`arXiv:2502.10516`).

## Main definitions

- `Papers.arxiv_2502_10516.discrNumElements`, `discrThreshold`: parameters `m` and
  `d = √(m / k)` used in the probabilistic construction (`main.tex:310`).
- `Papers.arxiv_2502_10516.randomSetSystem`: random set system with `S₀ = Finset.univ` and
  `n - 1` i.i.d. uniform random subsets `S₁, ..., S_{n-1}` (`main.tex:312`).
- `Papers.arxiv_2502_10516.IsBalancedColoring`, `discrEvent`: balanced colorings `X` and
  deviation events `ℰ_{i,h}` (`main.tex:314-333`).

## Main results

- `Papers.arxiv_2502_10516.badcoloring_discrepancy_gt`: Lemma 2 (`lem:badcoloring`,
  `main.tex:336-351`).
- `Papers.arxiv_2502_10516.discr_reverseChernoff_params`: Claim (`main.tex:383-389`).
- `Papers.arxiv_2502_10516.discr_compl_event_prob_lt`: Lemma 3 (`lemma:actualbound`,
  `main.tex:355-401`).
- `Papers.arxiv_2502_10516.thm_discr`, `disc_lower_bound`: Theorem 1 (`thm:discr`,
  `main.tex:302-305`).
- `Papers.arxiv_2502_10516.thm_cd`, `cd_lower_bound`: Theorem 2 (`thm:cd`,
  `main.tex:432-434`).
-/

public section

namespace Papers.arxiv_2502_10516

open Cslib.GameTheory.FairDivision.Indivisible
open scoped ENNReal

/-! ### Construction parameters, random set system, and events -/

/-- Number of elements `m = ⌊((n - 1) k) / (3 e^48 ln k)⌋` in the proof of Theorem 1
(`main.tex:310`). -/
noncomputable def discrNumElements (n k : ℕ) : ℕ :=
  Nat.floor ((((n - 1 : ℕ) : ℝ) * (k : ℝ)) / (3 * Real.exp 48 * Real.log (k : ℝ)))

/-- Target discrepancy threshold `d = √(m / k)` (`main.tex:310`). -/
noncomputable def discrThreshold (m k : ℕ) : ℝ :=
  Real.sqrt ((m : ℝ) / (k : ℝ))

/-- Set system obtained from a Boolean matrix `ω : Fin (n - 1) → Fin m → Bool`:
set `0` is the full universe `Finset.univ`, and for `1 ≤ i < n`, element `j` belongs to `S_i`
iff `ω ⟨i - 1, _⟩ j = true` (`main.tex:312`). -/
def randomSetSystem {n m : ℕ} (ω : Fin (n - 1) → Fin m → Bool) : SetSystem n m where
  sets i :=
    if h0 : i.val = 0 then
      Finset.univ
    else
      Finset.univ.filter fun j ↦ ω ⟨i.val - 1, by omega⟩ j = true

/-- A `k`-coloring `χ` belongs to the balanced class `X` (`main.tex:314-317`) if every color
class satisfies `m / k - d ≤ |χ⁻¹(h)| ≤ m / k + d`. -/
def IsBalancedColoring (m k : ℕ) (d : ℝ) (χ : Fin m → Fin k) : Prop :=
  ∀ h : Fin k, (m : ℝ) / (k : ℝ) - d ≤ ((colorClass χ h).card : ℝ) ∧
    ((colorClass χ h).card : ℝ) ≤ (m : ℝ) / (k : ℝ) + d

/-- Characterization of `IsBalancedColoring`. -/
theorem isBalancedColoring_iff {m k : ℕ} {d : ℝ} {χ : Fin m → Fin k} :
    IsBalancedColoring m k d χ ↔
      ∀ h : Fin k, (m : ℝ) / (k : ℝ) - d ≤ ((colorClass χ h).card : ℝ) ∧
        ((colorClass χ h).card : ℝ) ≤ (m : ℝ) / (k : ℝ) + d := by
  rfl

/-- Single-row event `ℰ_{i,h}` (`main.tex:326-333`):
for `h.val < k / 2`, `|χ⁻¹(h) ∩ S_i| < m / (2k) - d`;
for `k / 2 ≤ h.val`, `|χ⁻¹(h) ∩ S_i| > m / (2k) + d`. -/
def discrEvent (m k : ℕ) (d : ℝ) (χ : Fin m → Fin k) (h : Fin k) : Set (Fin m → Bool) :=
  if h.val < k / 2 then
    {row | (countTrue (colorClass χ h) row : ℝ) < (m : ℝ) / (2 * (k : ℝ)) - d}
  else
    {row | (m : ℝ) / (2 * (k : ℝ)) + d < (countTrue (colorClass χ h) row : ℝ)}

/-- Any coloring with discrepancy at most `d` on `randomSetSystem ω` (with `n > 0`) is balanced
because `S₀ = Finset.univ` (`main.tex:318-322`). -/
theorem isBalancedColoring_of_hasDiscrepancy {n m k : ℕ} (hn : 0 < n) {d : ℝ}
    {χ : Fin m → Fin k} {ω : Fin (n - 1) → Fin m → Bool}
    (hdisc : HasDiscrepancy d (randomSetSystem ω) χ) :
    IsBalancedColoring m k d χ := by
  intro h
  have h0 := hdisc.bound h ⟨0, hn⟩
  have hS0 : (randomSetSystem ω).sets ⟨0, hn⟩ = Finset.univ := by
    simp [randomSetSystem]
  rw [hS0, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, abs_le] at h0
  constructor <;> linarith

/-- Any unbalanced coloring fails `HasDiscrepancy d` on set `S₀ = Finset.univ`
(`main.tex:318-322`). -/
theorem not_hasDiscrepancy_of_not_balanced {n m k : ℕ} (hn : 0 < n) {d : ℝ}
    {χ : Fin m → Fin k} (hunb : ¬ IsBalancedColoring m k d χ)
    (ω : Fin (n - 1) → Fin m → Bool) :
    ¬ HasDiscrepancy d (randomSetSystem ω) χ :=
  fun hdisc ↦ hunb (isBalancedColoring_of_hasDiscrepancy hn hdisc)

/-! ### Lemma 2 (`lem:badcoloring`, `main.tex:336-351`) -/

/-- Lemma 2 (`lem:badcoloring`, `main.tex:336-351`): if for some random set `i : Fin (n - 1)`,
lower-half color `h₁` (`h₁.val < k / 2`), and upper-half color `h₂` (`k / 2 ≤ h₂.val`), both
events `ℰ_{i,h₁}` and `ℰ_{i,h₂}` hold, then `χ` has discrepancy strictly greater than `d`. -/
theorem badcoloring_discrepancy_gt {n m k : ℕ} {d : ℝ} {χ : Fin m → Fin k}
    {ω : Fin (n - 1) → Fin m → Bool} {i : Fin (n - 1)} {h₁ h₂ : Fin k}
    (hh₁ : h₁.val < k / 2) (hh₂ : k / 2 ≤ h₂.val)
    (he₁ : ω i ∈ discrEvent m k d χ h₁) (he₂ : ω i ∈ discrEvent m k d χ h₂) :
    ¬ HasDiscrepancy d (randomSetSystem ω) χ := by
  intro hdisc
  have hi1 : i.val + 1 < n := by omega
  let idx : Fin n := ⟨i.val + 1, hi1⟩
  have hS : (randomSetSystem ω).sets idx = Finset.univ.filter fun j ↦ ω i j = true := by
    simp only [randomSetSystem, idx, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
      Nat.add_sub_cancel]
  have hcard_inter : ∀ h : Fin k,
      (colorClass χ h ∩ (randomSetSystem ω).sets idx).card =
        countTrue (colorClass χ h) (ω i) := by
    intro h
    rw [hS, countTrue_eq_card_filter]
    congr 1
    ext j
    simp [Finset.mem_inter, Finset.mem_filter]
  have h1 : (countTrue (colorClass χ h₁) (ω i) : ℝ) < (m : ℝ) / (2 * (k : ℝ)) - d := by
    simpa only [discrEvent, hh₁, ↓reduceIte, Set.mem_ofPred_eq] using he₁
  have h2 : (m : ℝ) / (2 * (k : ℝ)) + d < (countTrue (colorClass χ h₂) (ω i) : ℝ) := by
    have hnot : ¬ h₂.val < k / 2 := not_lt.mpr hh₂
    simpa only [discrEvent, hnot, ↓reduceIte, Set.mem_ofPred_eq] using he₂
  by_cases hcmp : (m : ℝ) / (2 * (k : ℝ)) < (((randomSetSystem ω).sets idx).card : ℝ) / (k : ℝ)
  · have hd := hdisc.bound h₁ idx
    rw [hcard_inter h₁, abs_le] at hd
    linarith
  · have hd := hdisc.bound h₂ idx
    rw [hcard_inter h₂, abs_le] at hd
    linarith

/-! ### Parameter claim (`main.tex:383-389`) and Lemma 3 (`lemma:actualbound`) -/

/-- Claim (`main.tex:383-389`): for a balanced coloring `χ` with `d = √(m / k) ≥ 7`, setting
`t = |χ⁻¹(h)|` and `ε = 3 d / t` satisfies `0 < ε`, `ε ≤ 1 / 2`, and `6 ≤ ε² t`. -/
theorem discr_reverseChernoff_params {m k : ℕ} (hk : 0 < k) {χ : Fin m → Fin k}
    (hd7 : 7 ≤ discrThreshold m k)
    (hbal : IsBalancedColoring m k (discrThreshold m k) χ) (h : Fin k) :
    let d := discrThreshold m k
    let t := (colorClass χ h).card
    let ε := 3 * d / (t : ℝ)
    0 < ε ∧ ε ≤ 1 / 2 ∧ 6 ≤ ε ^ 2 * (t : ℝ) := by
  intro d t ε
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd_pos : 0 < d := by linarith
  have hdsq : d ^ 2 = (m : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  have hd_le : d ≤ (m : ℝ) / (7 * (k : ℝ)) := by
    have h7 : 7 * d ≤ d ^ 2 := by nlinarith
    rw [hdsq] at h7
    have : (m : ℝ) / (7 * (k : ℝ)) = (m : ℝ) / (k : ℝ) / 7 := by ring
    rw [this]; linarith
  obtain ⟨ht_lo, ht_hi⟩ := hbal h
  have ht_ge_6d : 6 * d ≤ (t : ℝ) := by
    have h7 : 7 * d ≤ (m : ℝ) / (k : ℝ) := by nlinarith
    linarith
  have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith
  have hε0 : 0 < ε := div_pos (by linarith) ht_pos
  have hε1 : ε ≤ 1 / 2 := by
    change 3 * d / (t : ℝ) ≤ 1 / 2
    rw [div_le_iff₀ ht_pos]
    linarith
  have ht_le : (t : ℝ) ≤ (3 / 2) * d ^ 2 := by
    have : d ≤ d ^ 2 / 2 := by nlinarith
    linarith
  have hεt : 6 ≤ ε ^ 2 * (t : ℝ) := by
    have hsimp : ε ^ 2 * (t : ℝ) = 9 * d ^ 2 / (t : ℝ) := by
      simp only [ε]; field_simp; ring
    rw [hsimp, le_div_iff₀ ht_pos]
    linarith
  exact ⟨hε0, hε1, hεt⟩

/-- Lemma 3 (`lemma:actualbound`, `main.tex:355-401`): for every balanced coloring `χ`, color
`h : Fin k`, and `d = √(m / k) ≥ 7`, the complement of `ℰ_{i,h}` has probability strictly less
than `exp (-exp (-48))`. -/
theorem discr_compl_event_prob_lt {m k : ℕ} (hk : 0 < k) {χ : Fin m → Fin k}
    (hd7 : 7 ≤ discrThreshold m k)
    (hbal : IsBalancedColoring m k (discrThreshold m k) χ) (h : Fin k) :
    uniformProb (discrEvent m k (discrThreshold m k) χ h)ᶜ < Real.exp (-Real.exp (-48)) := by
  set d := discrThreshold m k
  set S := colorClass χ h
  set t := S.card
  set ε := 3 * d / (t : ℝ)
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd_pos : 0 < d := by linarith
  have hdsq : d ^ 2 = (m : ℝ) / (k : ℝ) := Real.sq_sqrt (by positivity)
  obtain ⟨ht_lo, ht_hi⟩ := hbal h
  obtain ⟨hε0, hε1, hεt⟩ := discr_reverseChernoff_params hk hd7 hbal h
  have ht_pos : (0 : ℝ) < (t : ℝ) := by
    have : 7 * d ≤ (m : ℝ) / (k : ℝ) := by nlinarith
    linarith
  have hdiv_eq : (m : ℝ) / (2 * (k : ℝ)) = (m : ℝ) / (k : ℝ) / 2 := by ring
  -- Step 1: Lower bound `uniformProb (discrEvent m k d χ h)` via Reverse Chernoff
  have hprob_ge :
      Real.exp (-(81 / 2 * (d ^ 2 / (t : ℝ)))) ≤ uniformProb (discrEvent m k d χ h) := by
    have hexp_eq : 9 * ε ^ 2 * (t : ℝ) / 2 = 81 / 2 * (d ^ 2 / (t : ℝ)) := by
      simp only [ε]; field_simp; ring
    by_cases hh : h.val < k / 2
    · have hsub : {row : Fin m → Bool | (countTrue S row : ℝ) < (t : ℝ) / 2 * (1 - ε)} ⊆
          discrEvent m k d χ h := by
        intro row hrow
        simp only [discrEvent, hh, ↓reduceIte, Set.mem_ofPred_eq] at hrow ⊢
        have h1 : (t : ℝ) / 2 * (1 - ε) = (t : ℝ) / 2 - 3 * d / 2 := by
          simp only [ε]; field_simp
        rw [h1] at hrow
        linarith
      calc Real.exp (-(81 / 2 * (d ^ 2 / (t : ℝ))))
          = Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) := by rw [hexp_eq]
        _ ≤ (ProbabilityTheory.binomial t halfUnit).real
              {c : ℕ | (c : ℝ) < (t : ℝ) / 2 * (1 - ε)} := reverseChernoff_lt hε0 hε1 hεt
        _ = uniformProb {row : Fin m → Bool | (countTrue S row : ℝ) < (t : ℝ) / 2 * (1 - ε)} := by
            symm
            exact uniformProb_countTrue_eq_binomial S {c : ℕ | (c : ℝ) < (t : ℝ) / 2 * (1 - ε)}
        _ ≤ uniformProb (discrEvent m k d χ h) := uniformProb_mono hsub
    · have hsub : {row : Fin m → Bool | (t : ℝ) / 2 * (1 + ε) < (countTrue S row : ℝ)} ⊆
          discrEvent m k d χ h := by
        intro row hrow
        simp only [discrEvent, hh, ↓reduceIte, Set.mem_ofPred_eq] at hrow ⊢
        have h1 : (t : ℝ) / 2 * (1 + ε) = (t : ℝ) / 2 + 3 * d / 2 := by
          simp only [ε]; field_simp
        rw [h1] at hrow
        linarith
      calc Real.exp (-(81 / 2 * (d ^ 2 / (t : ℝ))))
          = Real.exp (-(9 * ε ^ 2 * (t : ℝ) / 2)) := by rw [hexp_eq]
        _ ≤ (ProbabilityTheory.binomial t halfUnit).real
              {c : ℕ | (t : ℝ) / 2 * (1 + ε) < (c : ℝ)} := reverseChernoff_gt hε0 hε1 hεt
        _ = uniformProb {row : Fin m → Bool | (t : ℝ) / 2 * (1 + ε) < (countTrue S row : ℝ)} := by
            symm
            exact uniformProb_countTrue_eq_binomial S {c : ℕ | (t : ℝ) / 2 * (1 + ε) < (c : ℝ)}
        _ ≤ uniformProb (discrEvent m k d χ h) := uniformProb_mono hsub
  -- Step 2: `81 / 2 * (d^2 / t) < 48`
  have hgt48 : Real.exp (-48) < uniformProb (discrEvent m k d χ h) := by
    have ht_lb : 6 / 7 * ((m : ℝ) / (k : ℝ)) ≤ (t : ℝ) := by
      have : 7 * d ≤ (m : ℝ) / (k : ℝ) := by nlinarith
      linarith
    have hfrac : 81 / 2 * (d ^ 2 / (t : ℝ)) < 48 := by
      rw [hdsq]
      have hm_pos : (0 : ℝ) < (m : ℝ) / (k : ℝ) := by nlinarith
      have h1 : (m : ℝ) / (k : ℝ) / (t : ℝ) ≤ 7 / 6 := by
        rw [div_le_iff₀ ht_pos]; linarith
      linarith
    exact (Real.exp_lt_exp.mpr (by linarith)).trans_le hprob_ge
  -- Step 3: `1 - Pr[E] < 1 - exp(-48) ≤ exp(-exp(-48))`
  rw [uniformProb_compl]
  have h1 : 1 - uniformProb (discrEvent m k d χ h) < 1 - Real.exp (-48) := by linarith
  have h2 : 1 - Real.exp (-48) ≤ Real.exp (-Real.exp (-48)) := by
    linarith [Real.add_one_le_exp (-Real.exp (-48))]
  exact h1.trans_le h2

/-! ### Theorem 1 (`thm:discr`, `main.tex:302-428`) and Theorem 2 (`thm:cd`, `main.tex:432-434`) -/

/-- Exact probabilistic lower bound in Theorem 1 (`main.tex:302-428`):
for `k ≥ 3 + 6 e^48` and `n ≥ 1 + 147 e^48 ln k`, with `m = discrNumElements n k` and
`d = discrThreshold m k`, there exists a set system with `n` sets over `Fin m` for which no
`k`-coloring has discrepancy at most `d`. -/
theorem exists_setSystem_discrepancy_gt {k n : ℕ}
    (hk : 3 + 6 * Real.exp 48 ≤ (k : ℝ))
    (hn : 1 + 147 * Real.exp 48 * Real.log (k : ℝ) ≤ (n : ℝ)) :
    ∃ S : SetSystem n (discrNumElements n k),
      ∀ χ : Fin (discrNumElements n k) → Fin k,
        ¬ HasDiscrepancy (discrThreshold (discrNumElements n k) k) S χ := by
  classical
  -- Step 1: Positivity and basic parameter inequalities
  have hexp48_gt : (1 : ℝ) < Real.exp 48 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hk_ge9 : (9 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_pos : 0 < k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith
    exact_mod_cast this
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hn_ge2 : 2 ≤ n := by
    have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
      have he1 : Real.exp 1 ≤ (k : ℝ) := by
        have hlt : Real.exp 1 ≤ Real.exp 48 := Real.exp_le_exp.mpr (by norm_num)
        linarith
      rw [Real.le_log_iff_exp_le hk_pos_r]
      exact he1
    have : (2 : ℝ) ≤ (n : ℝ) := by nlinarith
    exact_mod_cast this
  have hn_pos : 0 < n := by omega
  have hn1_pos : 0 < n - 1 := by omega
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ n)
  set m := discrNumElements n k
  set d := discrThreshold m k
  have hm_ge : (49 * k : ℕ) ≤ m := by
    refine Nat.le_floor ?_
    have hden : (0 : ℝ) < 3 * Real.exp 48 * Real.log (k : ℝ) := by positivity
    rw [le_div_iff₀ hden, hn1_cast]
    push_cast
    nlinarith
  have hm_le : (m : ℝ) ≤ ((n - 1 : ℕ) : ℝ) * (k : ℝ) / (3 * Real.exp 48 * Real.log (k : ℝ)) :=
    Nat.floor_le (by positivity)
  have hd7 : 7 ≤ d := by
    have h1 : (49 : ℝ) ≤ (m : ℝ) / (k : ℝ) := by
      rw [le_div_iff₀ hk_pos_r]
      have hge : ((49 * k : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
      push_cast at hge
      exact hge
    calc (7 : ℝ) = Real.sqrt (7 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
      _ ≤ Real.sqrt ((m : ℝ) / (k : ℝ)) := Real.sqrt_le_sqrt (by linarith)
  -- Step 2: For every coloring χ, Pr[HasDiscrepancy d (randomSetSystem ω) χ] < k^{-m}
  have hcol_bound : ∀ χ : Fin m → Fin k,
      uniformProb {ω : Fin (n - 1) → Fin m → Bool | HasDiscrepancy d (randomSetSystem ω) χ} <
        ((k : ℝ) ^ m)⁻¹ := by
    intro χ
    by_cases hbal : IsBalancedColoring m k d χ
    · -- Define the per-row complementary event from Lemma 2
      let lower : Finset (Fin k) := Finset.univ.filter fun h : Fin k ↦ h.val < k / 2
      let upper : Finset (Fin k) := Finset.univ.filter fun h : Fin k ↦ k / 2 ≤ h.val
      let rowA : Set (Fin m → Bool) := {row | ∀ h : {h : Fin k // h.val < k / 2},
        row ∉ discrEvent m k d χ h.1}
      let rowB : Set (Fin m → Bool) := {row | ∀ h : {h : Fin k // k / 2 ≤ h.val},
        row ∉ discrEvent m k d χ h.1}
      -- Event inclusion from Lemma 2 (`main.tex:406-410`)
      have hsub :
          {ω : Fin (n - 1) → Fin m → Bool | HasDiscrepancy d (randomSetSystem ω) χ} ⊆
            {ω : Fin (n - 1) → Fin m → Bool | ∀ i : Fin (n - 1), ω i ∈ rowA ∪ rowB} := by
        intro ω hω
        simp only [Set.mem_ofPred_eq] at hω ⊢
        intro i
        by_contra hnot
        simp only [Set.mem_union, Set.mem_ofPred_eq, rowA, rowB, not_or, not_forall,
          not_not] at hnot
        obtain ⟨⟨h₁, he₁⟩, ⟨h₂, he₂⟩⟩ := hnot
        exact badcoloring_discrepancy_gt h₁.2 h₂.2 he₁ he₂ hω
      -- Bound `uniformProb rowA` and `uniformProb rowB` by disjoint color-class independence
      have hrowA : uniformProb rowA < Real.exp (-(((k : ℝ) - 1) / 2) * Real.exp (-48)) := by
        let S : {h : Fin k // h.val < k / 2} → Finset (Fin m) := fun h ↦ colorClass χ h.1
        have hdisj :
            Pairwise fun c₁ c₂ : {h : Fin k // h.val < k / 2} ↦ Disjoint (S c₁) (S c₂) := by
          intro c₁ c₂ hne
          refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
          apply Subtype.ext
          rw [mem_colorClass] at hj₁ hj₂
          exact hj₁.symm.trans hj₂
        let E : ∀ c : {h : Fin k // h.val < k / 2}, Set ((j : S c) → Bool) := fun c ↦
          {f | ¬ ((Finset.univ.filter fun j : S c ↦ f j = true).card : ℝ) <
            (m : ℝ) / (2 * (k : ℝ)) - d}
        have hrowA_eq : rowA = {row : Fin m → Bool | ∀ c, (fun j : S c ↦ row j.1) ∈ E c} := by
          ext row
          simp only [rowA, discrEvent, Set.mem_ofPred_eq, E]
          refine forall_congr' fun c ↦ ?_
          simp only [c.2, ↓reduceIte, Set.mem_ofPred_eq, countTrue_eq_card_filter]
          have hcard : (colorClass χ c.1 |>.filter fun j ↦ row j = true).card =
              (Finset.univ.filter fun j : S c ↦ row j.1 = true).card := by
            refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
            · intro j hj; simp [(Finset.mem_filter.mp hj).2]
            · intro j₁ _ j₂ _ heq; exact congrArg Subtype.val heq
            · intro j hj
              exact ⟨j.1, Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩
          rw [hcard]
        rw [hrowA_eq, uniformProb_disjoint_family_iInter S hdisj E]
        have hterm : ∀ c : {h : Fin k // h.val < k / 2},
            uniformProb (E c) < Real.exp (-Real.exp (-48)) := by
          intro c
          have hEc : uniformProb (E c) = uniformProb (discrEvent m k d χ c.1)ᶜ := by
            have h1 := uniformProb_sub_countTrue_eq_binomial (S c)
              {r : ℕ | ¬ (r : ℝ) < (m : ℝ) / (2 * (k : ℝ)) - d}
            have h2 := uniformProb_countTrue_eq_binomial (colorClass χ c.1)
              {r : ℕ | ¬ (r : ℝ) < (m : ℝ) / (2 * (k : ℝ)) - d}
            have h3 : (discrEvent m k d χ c.1)ᶜ =
                {row : Fin m → Bool | countTrue (colorClass χ c.1) row ∈
                  {r : ℕ | ¬ (r : ℝ) < (m : ℝ) / (2 * (k : ℝ)) - d}} := by
              ext row; simp [discrEvent, c.2]
            rw [h3, h2, ← h1]
            rfl
          rw [hEc]
          exact discr_compl_event_prob_lt hk_pos hd7 hbal c.1
        have hcard_pos : 0 < Fintype.card {h : Fin k // h.val < k / 2} := by
          have hk2 : 0 < k / 2 := by
            have : (2 : ℝ) ≤ (k : ℝ) := by linarith
            have : 2 ≤ k := by exact_mod_cast this
            omega
          exact Fintype.card_pos_iff.mpr ⟨⟨⟨0, hk_pos⟩, hk2⟩⟩
        have hprod_lt : ∏ c : {h : Fin k // h.val < k / 2}, uniformProb (E c) <
            ∏ _c : {h : Fin k // h.val < k / 2}, Real.exp (-Real.exp (-48)) :=
          prod_lt_prod_of_nonneg_of_lt
            (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hcard_pos))
            (fun c _ ↦ uniformProb_nonneg _)
            (fun c _ ↦ hterm c)
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at hprod_lt
        refine hprod_lt.trans_le (Real.exp_le_exp.mpr ?_)
        have hcard_ge : ((k : ℝ) - 1) / 2 ≤ (Fintype.card {h : Fin k // h.val < k / 2} : ℝ) := by
          have hcard_eq : Fintype.card {h : Fin k // h.val < k / 2} = k / 2 := by
            rw [Fintype.card_subtype]
            trans (Finset.range (k / 2)).card
            · refine Finset.card_bij (fun (h : Fin k) _ ↦ h.val) ?_ ?_ ?_
              · intro h hh; exact Finset.mem_range.mpr (Finset.mem_filter.mp hh).2
              · intro h₁ _ h₂ _ heq; exact Fin.ext heq
              · intro r hr
                have hrk : r < k / 2 := Finset.mem_range.mp hr
                exact ⟨⟨r, by omega⟩, by simp [hrk], rfl⟩
            · exact Finset.card_range (k / 2)
          rw [hcard_eq]
          have hmod : k - 1 ≤ 2 * (k / 2) := by omega
          have hmod_r : (k : ℝ) - 1 ≤ 2 * ((k / 2 : ℕ) : ℝ) := by
            have : ((k - 1 : ℕ) : ℝ) ≤ ((2 * (k / 2) : ℕ) : ℝ) := by exact_mod_cast hmod
            rw [Nat.cast_sub hk_pos, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
            exact this
          linarith
        nlinarith [Real.exp_pos (-48)]
      have hrowB : uniformProb rowB < Real.exp (-(((k : ℝ) - 1) / 2) * Real.exp (-48)) := by
        let S : {h : Fin k // k / 2 ≤ h.val} → Finset (Fin m) := fun h ↦ colorClass χ h.1
        have hdisj :
            Pairwise fun c₁ c₂ : {h : Fin k // k / 2 ≤ h.val} ↦ Disjoint (S c₁) (S c₂) := by
          intro c₁ c₂ hne
          refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ hne ?_
          apply Subtype.ext
          rw [mem_colorClass] at hj₁ hj₂
          exact hj₁.symm.trans hj₂
        let E : ∀ c : {h : Fin k // k / 2 ≤ h.val}, Set ((j : S c) → Bool) := fun c ↦
          {f | ¬ (m : ℝ) / (2 * (k : ℝ)) + d <
            ((Finset.univ.filter fun j : S c ↦ f j = true).card : ℝ)}
        have hrowB_eq : rowB = {row : Fin m → Bool | ∀ c, (fun j : S c ↦ row j.1) ∈ E c} := by
          ext row
          simp only [rowB, discrEvent, Set.mem_ofPred_eq, E]
          refine forall_congr' fun c ↦ ?_
          have hnot : ¬ c.1.val < k / 2 := not_lt.mpr c.2
          simp only [hnot, ↓reduceIte, Set.mem_ofPred_eq, countTrue_eq_card_filter]
          have hcard : (colorClass χ c.1 |>.filter fun j ↦ row j = true).card =
              (Finset.univ.filter fun j : S c ↦ row j.1 = true).card := by
            refine Finset.card_bij (fun j hj ↦ ⟨j, (Finset.mem_filter.mp hj).1⟩) ?_ ?_ ?_
            · intro j hj; simp [(Finset.mem_filter.mp hj).2]
            · intro j₁ _ j₂ _ heq; exact congrArg Subtype.val heq
            · intro j hj
              exact ⟨j.1, Finset.mem_filter.mpr ⟨j.2, (Finset.mem_filter.mp hj).2⟩, rfl⟩
          rw [hcard]
        rw [hrowB_eq, uniformProb_disjoint_family_iInter S hdisj E]
        have hterm : ∀ c : {h : Fin k // k / 2 ≤ h.val},
            uniformProb (E c) < Real.exp (-Real.exp (-48)) := by
          intro c
          have hEc : uniformProb (E c) = uniformProb (discrEvent m k d χ c.1)ᶜ := by
            have h1 := uniformProb_sub_countTrue_eq_binomial (S c)
              {r : ℕ | ¬ (m : ℝ) / (2 * (k : ℝ)) + d < (r : ℝ)}
            have h2 := uniformProb_countTrue_eq_binomial (colorClass χ c.1)
              {r : ℕ | ¬ (m : ℝ) / (2 * (k : ℝ)) + d < (r : ℝ)}
            have hnot : ¬ c.1.val < k / 2 := not_lt.mpr c.2
            have h3 : (discrEvent m k d χ c.1)ᶜ =
                {row : Fin m → Bool | countTrue (colorClass χ c.1) row ∈
                  {r : ℕ | ¬ (m : ℝ) / (2 * (k : ℝ)) + d < (r : ℝ)}} := by
              ext row; simp [discrEvent, hnot]
            rw [h3, h2, ← h1]
            rfl
          rw [hEc]
          exact discr_compl_event_prob_lt hk_pos hd7 hbal c.1
        have hcard_pos : 0 < Fintype.card {h : Fin k // k / 2 ≤ h.val} :=
          Fintype.card_pos_iff.mpr ⟨⟨⟨k / 2, Nat.div_lt_self hk_pos (by norm_num)⟩, le_rfl⟩⟩
        have hprod_lt : ∏ c : {h : Fin k // k / 2 ≤ h.val}, uniformProb (E c) <
            ∏ _c : {h : Fin k // k / 2 ≤ h.val}, Real.exp (-Real.exp (-48)) :=
          prod_lt_prod_of_nonneg_of_lt
            (Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hcard_pos))
            (fun c _ ↦ uniformProb_nonneg _)
            (fun c _ ↦ hterm c)
        rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul] at hprod_lt
        refine hprod_lt.trans_le (Real.exp_le_exp.mpr ?_)
        have hcard_ge : ((k : ℝ) - 1) / 2 ≤ (Fintype.card {h : Fin k // k / 2 ≤ h.val} : ℝ) := by
          have hcard_eq : Fintype.card {h : Fin k // k / 2 ≤ h.val} = k - k / 2 := by
            rw [Fintype.card_subtype]
            trans (Finset.range (k - k / 2)).card
            · refine Finset.card_bij (fun (h : Fin k) _ ↦ h.val - k / 2) ?_ ?_ ?_
              · intro h hh
                have := (Finset.mem_filter.mp hh).2
                exact Finset.mem_range.mpr (by omega)
              · intro h₁ hh₁ h₂ hh₂ heq
                have := (Finset.mem_filter.mp hh₁).2
                have := (Finset.mem_filter.mp hh₂).2
                exact Fin.ext (by omega)
              · intro r hr
                have hrk : r < k - k / 2 := Finset.mem_range.mp hr
                exact ⟨⟨r + k / 2, by omega⟩, by simp, by simp⟩
            · exact Finset.card_range (k - k / 2)
          rw [hcard_eq]
          have hle_div : k / 2 ≤ k := Nat.div_le_self k 2
          have hmod : k - 1 ≤ 2 * (k - k / 2) := by omega
          have hmod_r : (k : ℝ) - 1 ≤ 2 * ((k - k / 2 : ℕ) : ℝ) := by
            have : ((k - 1 : ℕ) : ℝ) ≤ ((2 * (k - k / 2) : ℕ) : ℝ) := by exact_mod_cast hmod
            rw [Nat.cast_sub hk_pos, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at this
            exact this
          linarith
        nlinarith [Real.exp_pos (-48)]
      -- Combine rows (`main.tex:413-426`)
      have hrow_lt : uniformProb (rowA ∪ rowB) < Real.exp (-(k : ℝ) / 3 * Real.exp (-48)) := by
        have h1 : uniformProb (rowA ∪ rowB) <
            2 * Real.exp (-(((k : ℝ) - 1) / 2) * Real.exp (-48)) := by
          linarith [uniformProb_union_le rowA rowB, hrowA, hrowB]
        have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have h3 : 2 * Real.exp (-(((k : ℝ) - 1) / 2) * Real.exp (-48)) ≤
            Real.exp (1 + -(((k : ℝ) - 1) / 2) * Real.exp (-48)) := by
          rw [Real.exp_add]
          gcongr
        have h4 : 1 + -(((k : ℝ) - 1) / 2) * Real.exp (-48) ≤ -(k : ℝ) / 3 * Real.exp (-48) := by
          have hexp_inv : Real.exp 48 * Real.exp (-48) = 1 := by
            rw [← Real.exp_add]; simp
          nlinarith [Real.exp_pos (-48)]
        exact h1.trans_le (h3.trans (Real.exp_le_exp.mpr h4))
      have hpi : uniformProb {ω : Fin (n - 1) → Fin m → Bool |
            ∀ i : Fin (n - 1), ω i ∈ rowA ∪ rowB} = (uniformProb (rowA ∪ rowB)) ^ (n - 1) := by
        rw [uniformProb_pi_iInter, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have hpow_lt : (uniformProb (rowA ∪ rowB)) ^ (n - 1) <
          (Real.exp (-(k : ℝ) / 3 * Real.exp (-48))) ^ (n - 1) :=
        pow_lt_pow_left₀ hrow_lt (uniformProb_nonneg _) hn1_pos.ne'
      have hfinal_le : (Real.exp (-(k : ℝ) / 3 * Real.exp (-48))) ^ (n - 1) ≤ ((k : ℝ) ^ m)⁻¹ := by
        rw [← Real.exp_nat_mul]
        have hkm : ((k : ℝ) ^ m)⁻¹ = Real.exp (-((m : ℝ) * Real.log (k : ℝ))) := by
          rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hk_pos_r]
        rw [hkm]
        refine Real.exp_le_exp.mpr ?_
        have hden : (0 : ℝ) < 3 * Real.exp 48 * Real.log (k : ℝ) := by positivity
        have hm_mul : (m : ℝ) * (3 * Real.exp 48 * Real.log (k : ℝ)) ≤
            ((n - 1 : ℕ) : ℝ) * (k : ℝ) := (le_div_iff₀ hden).mp hm_le
        have hexp_inv : Real.exp 48 * Real.exp (-48) = 1 := by
          rw [← Real.exp_add]; simp
        have hprod := mul_le_mul_of_nonneg_right hm_mul (Real.exp_pos (-48)).le
        have hsimp : (m : ℝ) * (3 * Real.exp 48 * Real.log (k : ℝ)) * Real.exp (-48) =
            3 * ((m : ℝ) * Real.log (k : ℝ)) := by
          calc (m : ℝ) * (3 * Real.exp 48 * Real.log (k : ℝ)) * Real.exp (-48)
              = 3 * (m : ℝ) * Real.log (k : ℝ) * (Real.exp 48 * Real.exp (-48)) := by ring
            _ = 3 * ((m : ℝ) * Real.log (k : ℝ)) := by rw [hexp_inv]; ring
        rw [hsimp] at hprod
        linarith
      exact (uniformProb_mono hsub).trans_lt (by rw [hpi]; exact hpow_lt.trans_le hfinal_le)
    · -- Unbalanced colorings have probability 0 < k^{-m}
      have hempty : {ω : Fin (n - 1) → Fin m → Bool | HasDiscrepancy d (randomSetSystem ω) χ} =
          ∅ := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact not_hasDiscrepancy_of_not_balanced hn_pos hbal ω
      rw [hempty, uniformProb_eq_card_div]
      simp only [Set.mem_empty_iff_false, Finset.filter_false, Finset.card_empty, Nat.cast_zero,
        zero_div]
      positivity
  -- Step 3: Union bound over all k^m colorings
  have hsum_lt : ∑ χ : Fin m → Fin k,
      uniformProb {ω : Fin (n - 1) → Fin m → Bool |
        HasDiscrepancy d (randomSetSystem ω) χ} < 1 := by
    have hne : (Finset.univ : Finset (Fin m → Fin k)).Nonempty :=
      Finset.univ_nonempty_iff.mpr ⟨fun _ ↦ ⟨0, hk_pos⟩⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hne fun χ _ ↦ hcol_bound χ
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, mul_inv_cancel₀ (by positivity)] at hlt
    exact hlt
  obtain ⟨ω, hω⟩ := exists_not_mem_of_prob_union_lt_one Finset.univ
    (fun χ : Fin m → Fin k ↦ {ω : Fin (n - 1) → Fin m → Bool |
      HasDiscrepancy d (randomSetSystem ω) χ}) hsum_lt
  exact ⟨randomSetSystem ω, fun χ ↦ by simpa using hω χ (Finset.mem_univ χ)⟩

/-- Asymptotic lower bound helper for `discrThreshold (discrNumElements n k) k`:
`(1 / √(12 e^48)) * √(n / ln k) ≤ discrThreshold (discrNumElements n k) k`. -/
theorem discrThreshold_ge_const {k n : ℕ}
    (hk : 3 + 6 * Real.exp 48 ≤ (k : ℝ))
    (hn : 1 + 147 * Real.exp 48 * Real.log (k : ℝ) ≤ (n : ℝ)) :
    (1 / Real.sqrt (12 * Real.exp 48)) * Real.sqrt ((n : ℝ) / Real.log (k : ℝ)) ≤
      discrThreshold (discrNumElements n k) k := by
  have hexp48_gt : (1 : ℝ) < Real.exp 48 := Real.one_lt_exp_iff.mpr (by norm_num)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by linarith
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos hk_gt1
  have hlogk_ge1 : (1 : ℝ) ≤ Real.log (k : ℝ) := by
    rw [Real.le_log_iff_exp_le hk_pos]
    exact (Real.exp_le_exp.mpr (by norm_num : (1 : ℝ) ≤ 48)).trans (by linarith)
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn_ge1_nat : 1 ≤ n := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
  have hn1_cast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    simpa using Nat.cast_sub (R := ℝ) hn_ge1_nat
  set X : ℝ := ((n - 1 : ℕ) : ℝ) * (k : ℝ) / (3 * Real.exp 48 * Real.log (k : ℝ))
  have hden_pos : 0 < 3 * Real.exp 48 * Real.log (k : ℝ) := by positivity
  have hX_ge2 : (2 : ℝ) ≤ X := by
    change 2 ≤ ((n - 1 : ℕ) : ℝ) * (k : ℝ) / (3 * Real.exp 48 * Real.log (k : ℝ))
    rw [le_div_iff₀ hden_pos, hn1_cast]
    nlinarith
  have hm_ge_half : X / 2 ≤ (discrNumElements n k : ℝ) := by
    have hlt := Nat.sub_one_lt_floor X
    change X / 2 ≤ (Nat.floor X : ℝ)
    linarith
  have hdiv_ge : (n : ℝ) / (12 * Real.exp 48 * Real.log (k : ℝ)) ≤
      (discrNumElements n k : ℝ) / (k : ℝ) := by
    have hX_div : X / (2 * (k : ℝ)) = ((n - 1 : ℕ) : ℝ) / (6 * Real.exp 48 * Real.log (k : ℝ)) := by
      simp only [X]; field_simp; ring
    have hn_half : (n : ℝ) / 2 ≤ ((n - 1 : ℕ) : ℝ) := by rw [hn1_cast]; linarith
    calc (n : ℝ) / (12 * Real.exp 48 * Real.log (k : ℝ))
        = ((n : ℝ) / 2) / (6 * Real.exp 48 * Real.log (k : ℝ)) := by ring
      _ ≤ ((n - 1 : ℕ) : ℝ) / (6 * Real.exp 48 * Real.log (k : ℝ)) := by gcongr
      _ = X / (2 * (k : ℝ)) := hX_div.symm
      _ = (X / 2) / (k : ℝ) := by ring
      _ ≤ (discrNumElements n k : ℝ) / (k : ℝ) := by gcongr
  have hsq : (1 / Real.sqrt (12 * Real.exp 48)) * Real.sqrt ((n : ℝ) / Real.log (k : ℝ)) =
      Real.sqrt ((n : ℝ) / (12 * Real.exp 48 * Real.log (k : ℝ))) := by
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp
  rw [hsq, discrThreshold]
  exact Real.sqrt_le_sqrt hdiv_ge

/-- Theorem 1 (`thm:discr`, `main.tex:302-305`): there exists an absolute constant `c > 0` such
that for all integers `k ≥ 3 + 6 e^48` and `n ≥ 1 + 147 e^48 ln k`, there exists a set system
with `n` sets over a finite universe `Fin m` in which every `k`-coloring has discrepancy strictly
greater than `c * √(n / ln k)`. -/
theorem thm_discr :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ),
      3 + 6 * Real.exp 48 ≤ (k : ℝ) →
      1 + 147 * Real.exp 48 * Real.log (k : ℝ) ≤ (n : ℝ) →
      ∃ (m : ℕ) (S : SetSystem n m),
        ∀ χ : Fin m → Fin k, ¬ HasDiscrepancy (c * Real.sqrt ((n : ℝ) / Real.log (k : ℝ))) S χ := by
  refine ⟨1 / Real.sqrt (12 * Real.exp 48), by positivity, fun k n hk hn ↦ ?_⟩
  obtain ⟨S, hS⟩ := exists_setSystem_discrepancy_gt hk hn
  refine ⟨discrNumElements n k, S, fun χ hχ ↦
    hS χ (hχ.mono (discrThreshold_ge_const hk hn))⟩

/-- Corollary of Theorem 1 in terms of `disc n k` (`DISC(n, k)`). -/
theorem disc_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ),
      3 + 6 * Real.exp 48 ≤ (k : ℝ) →
      1 + 147 * Real.exp 48 * Real.log (k : ℝ) ≤ (n : ℝ) →
      ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / Real.log (k : ℝ))) ≤ disc n k := by
  obtain ⟨c, hc, h⟩ := thm_discr
  refine ⟨c, hc, fun k n hk hn ↦ ?_⟩
  obtain ⟨_, S, hS⟩ := h k n hk hn
  exact le_disc_of_no_coloring S hS

/-- Theorem 2 (`thm:cd`, `main.tex:432-434`): there exists an absolute constant `c > 0` such that
for all integers `k ≥ 3 + 6 e^48` and `n ≥ 1 + 147 e^48 ln k`, there exists an additive valuation
profile for `n` agents over `m` items admitting no `CD d` `k`-allocation for
`d = c * √(n / ln k)`. -/
theorem thm_cd :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ),
      3 + 6 * Real.exp 48 ≤ (k : ℝ) →
      1 + 147 * Real.exp 48 * Real.log (k : ℝ) ≤ (n : ℝ) →
      ∃ (m : ℕ) (W : AdditiveValuation n m ℝ),
        ∀ A : BundleAllocation k m,
          ¬ IsCD (c * Real.sqrt ((n : ℝ) / Real.log (k : ℝ))) W A := by
  obtain ⟨c, hc, h⟩ := thm_discr
  refine ⟨c, hc, fun k n hk hn ↦ ?_⟩
  have hk_pos : 0 < k := by
    have : (1 : ℝ) ≤ (k : ℝ) := by linarith [Real.exp_pos 48]
    exact_mod_cast this
  obtain ⟨m, S, hS⟩ := h k n hk hn
  refine ⟨m, S.toBinaryValuation, fun A hA ↦
    hS (completeAllocToColoring hA.isComplete) (hA.hasDiscrepancy_of_toBinaryValuation hk_pos)⟩

/-- Corollary of Theorem 2 in terms of `cd n k` (`CD(n, k)`). -/
theorem cd_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∀ (k n : ℕ),
      3 + 6 * Real.exp 48 ≤ (k : ℝ) →
      1 + 147 * Real.exp 48 * Real.log (k : ℝ) ≤ (n : ℝ) →
      ENNReal.ofReal (c * Real.sqrt ((n : ℝ) / Real.log (k : ℝ))) ≤ cd n k := by
  obtain ⟨c, hc, h⟩ := thm_cd
  refine ⟨c, hc, fun k n hk hn ↦ ?_⟩
  obtain ⟨_, W, hW⟩ := h k n hk hn
  exact le_cd_of_no_alloc W hW

end Papers.arxiv_2502_10516
