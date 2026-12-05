module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syamantak Das, Andreas Wiese, "A simpler
   QPTAS for scheduling jobs with precedence constraints", arXiv:2501.09091,
   https://arxiv.org/abs/2501.09091. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2501_09091.Partition
public import TauCeti.Data.Finset.Laminar
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Laminar Interval Family, Shifting, OPT-Consistency, and Degenerate Jobs (`arXiv:2501.09091`)

This module formalizes Sections 3.1–3.3's structural lemmas from Syamantak Das and Andreas Wiese,
*"A simpler QPTAS for scheduling jobs with precedence constraints"* (`arXiv:2501.09091`):

## Main definitions

* `laminarRho`, `laminarLevelLen`, `laminarMaxLevel`, `laminarNumLevels`, `laminarInterval`,
  `laminarFamily`: the `2^ρ`-ary laminar interval family `ℒ` on `[0, 2^t)` (`main.tex:424-441`).
* `coarseGridPts`: the interior boundary points of a coarse uniform grid refining `I`.

## Main results

* `isLaminar_laminarFamily`: every two intervals in `laminarFamily t ρ` satisfy
  `Finset.NestedOrDisjoint` (`TauCeti.Data.Finset.Laminar`).
* `laminarMaxLevel_le_nat`, `lemma_laminar_levels`, `laminarNumLevels_literal_counterexample`:
  **Lemma 2 (`main.tex:442-456`)** — exact level-index and level-count bounds together with the
  off-by-one counterexample at `n = T = 16, ε = 1 / 2` (`3` levels vs `4 / 3 + 1 = 7 / 3`).
* `lemma_shift_general`, `lemma_shift`: **Lemma 3 (`lemma:shift`, `main.tex:556-565`)** —
  pigeonhole shifting over `M` congruence classes.
* `lemma_like_OPT`, `lemma_like_OPT_uniform`: **Lemma 5 (`lemma:like-OPT`, `main.tex:640-669`)**
  — every `j ∈ topJobs` is scheduled by `OPT` inside `[r j - λ, d j + λ)`.
* `exists_coarsePt_between_of_not_forced`: every `j ∈ topJobs` not forced into any coarse segment
  has an interior coarse grid point `p ∈ [r j, d j]`.
* `lemma_deg`: **Lemma 6 (`lem:deg`, `main.tex:680-696`)** — bounding the number of degenerate
  (`r j = d j`) jobs in `topJobs` not forced into any coarse segment by `2 * m * |I| / B₀`
  (specializing to `2 * m * ε * |I| / log₂ n` when `B₀ ≥ log₂ n / ε`).
-/

public section

namespace Papers.arxiv_2501_09091

open Finset

/-! ### Section 3.1: Laminar family of intervals (`main.tex:424-456`) -/

section LaminarFamily

/-- Exact branching exponent `ρ = ⌈log₂(log₂ n / ε)⌉` (`main.tex:431`, with `q = 1 / ε`). -/
@[expose] noncomputable def laminarRho (n q : ℕ) : ℕ :=
  Nat.ceil (Real.logb 2 (Real.logb 2 n * q))

/-- Length of every interval at level `ℓ` of the `2^ρ`-ary laminar family on `[0, 2^t)`.
When `ℓ * ρ ≤ t`, level `ℓ` has intervals of length `2^(t - ℓ * ρ)`; beyond that,
the final length-1 level has intervals of length `1` (`main.tex:432-441`). -/
@[expose] def laminarLevelLen (t ρ ℓ : ℕ) : ℕ :=
  if ℓ * ρ ≤ t then 2 ^ (t - ℓ * ρ) else 1

/-- Maximum 0-based level index `ℓ_max` of the laminar family on `[0, 2^t)` (`main.tex:430-441`).
Level `0` is `[0, 2^t)`; each level with length `≥ 2^ρ` branches by `2^ρ`; if the last
branching level has length `1 < |I| < 2^ρ` (i.e. `t % ρ ≠ 0`), one final level of length-1
intervals is appended. -/
@[expose] def laminarMaxLevel (t ρ : ℕ) : ℕ :=
  if t = 0 ∨ ρ = 0 then 0
  else if t % ρ = 0 then t / ρ else t / ρ + 1

/-- Total number of levels `{0, 1, ..., laminarMaxLevel t ρ}` in the laminar family. -/
@[expose] def laminarNumLevels (t ρ : ℕ) : ℕ :=
  laminarMaxLevel t ρ + 1

/-- The `i`-th interval at level `ℓ` of the laminar family on `[0, 2^t)`. -/
@[expose] def laminarInterval (t ρ ℓ i : ℕ) : TimeInterval :=
  ⟨i * laminarLevelLen t ρ ℓ, (i + 1) * laminarLevelLen t ρ ℓ⟩

/-- Left endpoint of `laminarInterval t ρ ℓ i`. -/
theorem laminarInterval_lo (t ρ ℓ i : ℕ) :
    (laminarInterval t ρ ℓ i).lo = i * laminarLevelLen t ρ ℓ := rfl

/-- Right endpoint of `laminarInterval t ρ ℓ i`. -/
theorem laminarInterval_hi (t ρ ℓ i : ℕ) :
    (laminarInterval t ρ ℓ i).hi = (i + 1) * laminarLevelLen t ρ ℓ := rfl

/-- Beyond the branching levels (`t < ℓ * ρ`), `laminarLevelLen` equals `1`. -/
theorem laminarLevelLen_eq_one_of_gt {t ρ ℓ : ℕ} (h : t < ℓ * ρ) :
    laminarLevelLen t ρ ℓ = 1 := by
  unfold laminarLevelLen
  split_ifs <;> omega

/-- Sharp characterization of `laminarRho n q = r` from two-sided power-of-two bounds
`2^(r - 1) < log₂ n * q ≤ 2^r`. -/
theorem laminarRho_eq_of_bounds {n q r : ℕ} (hr : 1 ≤ r)
    (hlo : ((2 ^ (r - 1) : ℕ) : ℝ) < Real.logb 2 (n : ℝ) * (q : ℝ))
    (hhi : Real.logb 2 (n : ℝ) * (q : ℝ) ≤ ((2 ^ r : ℕ) : ℝ)) :
    laminarRho n q = r := by
  have hlog2pow : ∀ k : ℕ, Real.logb 2 ((2 ^ k : ℕ) : ℝ) = (k : ℝ) := fun k => by
    push_cast
    exact (Real.logb_pow (b := 2) (x := 2) (k := k)).trans (by
      rw [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one])
  unfold laminarRho
  have hpos1 : (0 : ℝ) < ((2 ^ (r - 1) : ℕ) : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < Real.logb 2 (n : ℝ) * (q : ℝ) := lt_trans hpos1 hlo
  have hgt : ((r - 1 : ℕ) : ℝ) < Real.logb 2 (Real.logb 2 (n : ℝ) * (q : ℝ)) := by
    rw [← hlog2pow (r - 1)]
    exact Real.logb_lt_logb (by norm_num) hpos1 hlo
  have hle : Real.logb 2 (Real.logb 2 (n : ℝ) * (q : ℝ)) ≤ (r : ℝ) := by
    rw [← hlog2pow r]
    exact Real.logb_le_logb_of_le (by norm_num) hpos2 hhi
  have hceil_le : Nat.ceil (Real.logb 2 (Real.logb 2 (n : ℝ) * (q : ℝ))) ≤ r :=
    Nat.ceil_le.mpr hle
  have hceil_gt : r - 1 < Nat.ceil (Real.logb 2 (Real.logb 2 (n : ℝ) * (q : ℝ))) :=
    Nat.lt_ceil.mpr hgt
  omega

/-- `laminarLevelLen t ρ ℓ` is always positive. -/
theorem laminarLevelLen_pos (t ρ ℓ : ℕ) : 0 < laminarLevelLen t ρ ℓ := by
  unfold laminarLevelLen
  split_ifs
  · exact Nat.two_pow_pos _
  · exact Nat.one_pos

/-- `laminarLevelLen t ρ ℓ` divides `2^t`. -/
theorem laminarLevelLen_dvd (t ρ ℓ : ℕ) : laminarLevelLen t ρ ℓ ∣ 2 ^ t := by
  unfold laminarLevelLen
  split_ifs with h
  · exact Nat.pow_dvd_pow 2 (Nat.sub_le t (ℓ * ρ))
  · exact one_dvd _

/-- Whenever `ℓ₁ ≤ ℓ₂`, `laminarLevelLen t ρ ℓ₂ ∣ laminarLevelLen t ρ ℓ₁`. -/
theorem laminarLevelLen_dvd_of_le {t ρ ℓ₁ ℓ₂ : ℕ} (hle : ℓ₁ ≤ ℓ₂) :
    laminarLevelLen t ρ ℓ₂ ∣ laminarLevelLen t ρ ℓ₁ := by
  unfold laminarLevelLen
  split_ifs with h2 h1 h1
  · exact Nat.pow_dvd_pow 2 (Nat.sub_le_sub_left (Nat.mul_le_mul_right ρ hle) t)
  · exact False.elim (h1 (le_trans (Nat.mul_le_mul_right ρ hle) h2))
  · exact one_dvd _
  · exact one_dvd _

/-- All intervals of the laminar family on `[0, 2^t)` represented as finite sets of time slots. -/
def laminarFamily (t ρ : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (laminarNumLevels t ρ)).biUnion fun ℓ =>
    (Finset.range (2 ^ t / laminarLevelLen t ρ ℓ)).image fun i =>
      (laminarInterval t ρ ℓ i).toFinset

/-- Two half-open aligned blocks `[i₁ * L₁, (i₁ + 1) * L₁)` and `[i₂ * L₂, (i₂ + 1) * L₂)`
with `L₂ ∣ L₁` are either nested or disjoint (`Finset.NestedOrDisjoint`). -/
private theorem aligned_nestedOrDisjoint {L₁ L₂ : ℕ} (hpos₁ : 0 < L₁)
    (hdvd : L₂ ∣ L₁) (i₁ i₂ : ℕ) :
    Finset.NestedOrDisjoint
      (TimeInterval.toFinset ⟨i₁ * L₁, (i₁ + 1) * L₁⟩)
      (TimeInterval.toFinset ⟨i₂ * L₂, (i₂ + 1) * L₂⟩) := by
  obtain ⟨q, hq⟩ := hdvd
  have hqpos : 0 < q := by
    rcases Nat.eq_zero_or_pos q with rfl | h
    · simp at hq; omega
    · exact h
  by_cases hsub : i₁ * q ≤ i₂ ∧ i₂ < (i₁ + 1) * q
  · apply Finset.NestedOrDisjoint.of_superset
    intro x hx
    simp only [TimeInterval.mem_toFinset, TimeInterval.contains_iff] at hx ⊢
    constructor
    · calc i₁ * L₁ = i₁ * (L₂ * q) := by rw [hq]
        _ = (i₁ * q) * L₂ := by ring
        _ ≤ i₂ * L₂ := Nat.mul_le_mul_right L₂ hsub.1
        _ ≤ x := hx.1
    · calc x < (i₂ + 1) * L₂ := hx.2
        _ ≤ ((i₁ + 1) * q) * L₂ := Nat.mul_le_mul_right L₂ (by omega)
        _ = (i₁ + 1) * (L₂ * q) := by ring
        _ = (i₁ + 1) * L₁ := by rw [hq]
  · apply Finset.NestedOrDisjoint.of_disjoint
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    simp only [TimeInterval.mem_toFinset, TimeInterval.contains_iff] at hx₁ hx₂
    have h1 : i₁ * L₁ = (i₁ * q) * L₂ := by rw [hq]; ring
    have h2 : (i₁ + 1) * L₁ = ((i₁ + 1) * q) * L₂ := by rw [hq]; ring
    rw [h1, h2] at hx₁
    have hlt1 : i₁ * q < i₂ + 1 := by
      by_contra hge; push Not at hge
      have := Nat.mul_le_mul_right L₂ hge
      omega
    have hlt2 : i₂ < (i₁ + 1) * q := by
      by_contra hge; push Not at hge
      have := Nat.mul_le_mul_right L₂ hge
      omega
    exact hsub ⟨by omega, hlt2⟩

/-- Every two intervals in `laminarFamily t ρ` are nested or disjoint (`TauCeti`'s
`Finset.NestedOrDisjoint`), certifying that `ℒ` is a laminar family (`main.tex:424-441`). -/
theorem isLaminar_laminarFamily (t ρ : ℕ) :
    ∀ A ∈ laminarFamily t ρ, ∀ B ∈ laminarFamily t ρ, Finset.NestedOrDisjoint A B := by
  intro A hA B hB
  simp only [laminarFamily, Finset.mem_biUnion, Finset.mem_image, Finset.mem_range] at hA hB
  obtain ⟨ℓ₁, _, i₁, _, rfl⟩ := hA
  obtain ⟨ℓ₂, _, i₂, _, rfl⟩ := hB
  rcases le_total ℓ₁ ℓ₂ with hle | hle
  · exact aligned_nestedOrDisjoint (laminarLevelLen_pos t ρ ℓ₁)
      (laminarLevelLen_dvd_of_le hle) i₁ i₂
  · exact (aligned_nestedOrDisjoint (laminarLevelLen_pos t ρ ℓ₂)
      (laminarLevelLen_dvd_of_le hle) i₂ i₁).symm

/-- Exact integer bound for **Lemma 2 (`main.tex:442-456`)**:
`laminarMaxLevel t ρ ≤ t / ρ + 1` and `laminarNumLevels t ρ ≤ t / ρ + 2`. -/
theorem laminarMaxLevel_le_nat (t ρ : ℕ) :
    laminarMaxLevel t ρ ≤ t / ρ + 1 ∧ laminarNumLevels t ρ ≤ t / ρ + 2 := by
  have h0 : 0 ≤ t / ρ := Nat.zero_le _
  unfold laminarNumLevels laminarMaxLevel
  split_ifs <;> omega

/-- **Lemma 2 (`main.tex:442-456`, real-valued bound)**: For `T = 2^t ≤ n`, `q = 1 / ε ≥ 1`,
`n ≥ 4`, and `ρ = ⌈log₂(log₂ n · q)⌉`, the maximum 0-based level index `laminarMaxLevel t ρ`
is at most `log₂ n / log₂(log₂ n · q) + 1`, and the total number of levels `laminarNumLevels t ρ`
is at most `log₂ n / log₂(log₂ n · q) + 2`. -/
theorem lemma_laminar_levels {n q t : ℕ} (hn : 4 ≤ n) (hq : 1 ≤ q) (hTn : 2 ^ t ≤ n) :
    (laminarMaxLevel t (laminarRho n q) : ℝ) ≤
      Real.logb 2 n / Real.logb 2 (Real.logb 2 n * q) + 1 ∧
    (laminarNumLevels t (laminarRho n q) : ℝ) ≤
      Real.logb 2 n / Real.logb 2 (Real.logb 2 n * q) + 2 := by
  set ρ := laminarRho n q
  have hlog2_ge : (2 : ℝ) ≤ Real.logb 2 n := by
    have hpow : ((2 : ℝ) ^ (2 : ℕ)) ≤ (n : ℝ) := by norm_num; exact_mod_cast hn
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one,
      Nat.cast_ofNat] at h1
  have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have harg_ge : (2 : ℝ) ≤ Real.logb 2 n * (q : ℝ) := by nlinarith
  have hden_ge : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 n * (q : ℝ)) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) harg_ge
    rwa [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] at h1
  have hden_pos : (0 : ℝ) < Real.logb 2 (Real.logb 2 n * (q : ℝ)) := by linarith
  have hρ_ge : Real.logb 2 (Real.logb 2 n * (q : ℝ)) ≤ (ρ : ℝ) := Nat.le_ceil _
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := lt_of_lt_of_le hden_pos hρ_ge
  have ht_le_real : (t : ℝ) ≤ Real.logb 2 n := by
    have hpow : ((2 : ℝ) ^ t) ≤ (n : ℝ) := by exact_mod_cast hTn
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hpow
    rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at h1
  have hdiv_le : ((t / ρ : ℕ) : ℝ) ≤ Real.logb 2 n / Real.logb 2 (Real.logb 2 n * (q : ℝ)) := by
    have hmul : ((t / ρ : ℕ) : ℝ) * (ρ : ℝ) ≤ (t : ℝ) := by
      exact_mod_cast Nat.div_mul_le_self t ρ
    have h1 : ((t / ρ : ℕ) : ℝ) ≤ (t : ℝ) / (ρ : ℝ) := (le_div_iff₀ hρ_pos).mpr hmul
    have h2 : (t : ℝ) / (ρ : ℝ) ≤ Real.logb 2 n / (ρ : ℝ) :=
      div_le_div_of_nonneg_right ht_le_real hρ_pos.le
    have h3 : Real.logb 2 n / (ρ : ℝ) ≤
        Real.logb 2 n / Real.logb 2 (Real.logb 2 n * (q : ℝ)) :=
      div_le_div_of_nonneg_left (by linarith) hden_pos hρ_ge
    exact h1.trans (h2.trans h3)
  obtain ⟨hmax, hnum⟩ := laminarMaxLevel_le_nat t ρ
  have hmaxR : (laminarMaxLevel t ρ : ℝ) ≤ ((t / ρ : ℕ) : ℝ) + 1 := by exact_mod_cast hmax
  have hnumR : (laminarNumLevels t ρ : ℝ) ≤ ((t / ρ : ℕ) : ℝ) + 2 := by exact_mod_cast hnum
  exact ⟨by linarith, by linarith⟩

/-- Off-by-one witness for the literal wording of **Lemma 2 (`main.tex:442-456`)**:
with `n = T = 16 = 2^4` and `ε = 1 / 2` (`q = 2`), `ρ = ⌈log₂(4 · 2)⌉ = 3` yields `3`
0-indexed levels (`ℓ = 0, 1, 2` of lengths `16, 2, 1`), which exceeds `log₂ 16 / log₂ 8 + 1 = 7 / 3`
(while `laminarMaxLevel = 2 ≤ 7 / 3` holds). -/
theorem laminarNumLevels_literal_counterexample :
    laminarRho 16 2 = 3 ∧
    laminarNumLevels 4 (laminarRho 16 2) = 3 ∧
    Real.logb 2 (16 : ℕ) / Real.logb 2 (Real.logb 2 (16 : ℕ) * (2 : ℕ)) + 1 <
      (laminarNumLevels 4 (laminarRho 16 2) : ℝ) := by
  have hlog16 : Real.logb 2 ((16 : ℕ) : ℝ) = 4 := by
    have h16 : ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
    rw [h16, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  have hlog8 : Real.logb 2 (4 * ((2 : ℕ) : ℝ)) = 3 := by
    have h8 : (4 : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
    rw [h8, Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    norm_num
  have hrho : laminarRho 16 2 = 3 := by
    unfold laminarRho
    rw [hlog16, hlog8]
    norm_num
  refine ⟨hrho, ?_, ?_⟩
  · rw [hrho]; decide
  · rw [hrho, hlog16, hlog8]
    have hnum : laminarNumLevels 4 3 = 3 := by decide
    rw [hnum]
    norm_num

end LaminarFamily

/-! ### Lemma 3: Shifting over congruence classes (`lemma:shift`, `main.tex:556-565`) -/

section Shifting

/-- General pigeonhole shifting lemma: given pairwise disjoint subsets `A ℓ ⊆ U` indexed by
`ℓ : ℕ`, modulus `M > 0`, starting offset `off`, and repetition bound `R`, there exists a
residue class `a < M` such that `M * #(⋃_{r < R} A (off + a + r * M)) ≤ #U`. -/
theorem lemma_shift_general {J : Type*} [DecidableEq J] {U : Finset J}
    (A : ℕ → Finset J) (hsub : ∀ ℓ, A ℓ ⊆ U)
    (hdisj : Pairwise fun ℓ₁ ℓ₂ => Disjoint (A ℓ₁) (A ℓ₂))
    {M : ℕ} (hM : 0 < M) (off R : ℕ) :
    ∃ a < M, M * #((Finset.range R).biUnion fun r => A (off + a + r * M)) ≤ #U := by
  let S : ℕ → Finset J := fun a => (Finset.range R).biUnion fun r => A (off + a + r * M)
  have hS_disj : Set.PairwiseDisjoint (Finset.range M : Set ℕ) S := by
    intro a₁ ha₁ a₂ ha₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at ha₁ ha₂
    rw [Function.onFun, Finset.disjoint_biUnion_left]
    intro r₁ _
    rw [Finset.disjoint_biUnion_right]
    intro r₂ _
    apply hdisj
    intro heq
    have hmod : (off + a₁ + r₁ * M) % M = (off + a₂ + r₂ * M) % M := congrArg (· % M) heq
    have h1 : (off + a₁ + r₁ * M) % M = (off + a₁) % M := by rw [Nat.add_mul_mod_self_right]
    have h2 : (off + a₂ + r₂ * M) % M = (off + a₂) % M := by rw [Nat.add_mul_mod_self_right]
    have h3 : (a₁ + off) % M = (a₂ + off) % M := by rw [Nat.add_comm a₁, Nat.add_comm a₂]; omega
    have ha : a₁ = a₂ := by
      have : (a₁ + off) - (a₂ + off) = a₁ - a₂ := by omega
      by_contra h
      rcases lt_or_gt_of_ne h with hlt | hgt
      · have hdiff : (a₂ - a₁) % M = 0 := by
          have := Nat.modEq_iff_dvd' (by omega : a₁ + off ≤ a₂ + off) |>.mp h3
          have heq' : a₂ + off - (a₁ + off) = a₂ - a₁ := by omega
          rw [heq'] at this
          exact Nat.mod_eq_zero_of_dvd this
        have hltM : a₂ - a₁ < M := by omega
        rw [Nat.mod_eq_of_lt hltM] at hdiff
        omega
      · have hdiff : (a₁ - a₂) % M = 0 := by
          have := Nat.modEq_iff_dvd' (by omega : a₂ + off ≤ a₁ + off) |>.mp h3.symm
          have heq' : a₁ + off - (a₂ + off) = a₁ - a₂ := by omega
          rw [heq'] at this
          exact Nat.mod_eq_zero_of_dvd this
        have hltM : a₁ - a₂ < M := by omega
        rw [Nat.mod_eq_of_lt hltM] at hdiff
        omega
    exact hne ha
  have hsum_le : ∑ a ∈ Finset.range M, #(S a) ≤ #U := by
    rw [← Finset.card_biUnion hS_disj]
    refine Finset.card_le_card ?_
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨a, _, hxS⟩ := hx
    rw [Finset.mem_biUnion] at hxS
    obtain ⟨r, _, hxA⟩ := hxS
    exact hsub _ hxA
  have hne_range : (Finset.range M).Nonempty := ⟨0, Finset.mem_range.mpr hM⟩
  obtain ⟨a₀, ha₀, hmin⟩ := Finset.exists_min_image (Finset.range M) (fun a => #(S a)) hne_range
  refine ⟨a₀, Finset.mem_range.mp ha₀, ?_⟩
  have hmul : M * #(S a₀) ≤ ∑ a ∈ Finset.range M, #(S a) := by
    calc M * #(S a₀) = ∑ _a ∈ Finset.range M, #(S a₀) := by simp
      _ ≤ ∑ a ∈ Finset.range M, #(S a) := Finset.sum_le_sum fun a ha => hmin a ha
  exact hmul.trans hsum_le

/-- **Lemma 3 (`lemma:shift`, `main.tex:556-565`)**: Given pairwise disjoint level sets `A ℓ` of
jobs in an instance with `#U ≤ m * T` (`m, q > 0`, `ε = 1 / q`), there is an offset
`a ∈ {0, ..., m * q - 1}` such that
`q * #(⋃_{r < R} A (a + r * (m * q) + 1)) ≤ T` (i.e. `#(⋃ ...) ≤ ε * T`). -/
theorem lemma_shift {J : Type*} [DecidableEq J] {U : Finset J}
    {m q T : ℕ} (hm : 0 < m) (hq : 0 < q) (hU : #U ≤ m * T)
    (A : ℕ → Finset J) (hsub : ∀ ℓ, A ℓ ⊆ U)
    (hdisj : Pairwise fun ℓ₁ ℓ₂ => Disjoint (A ℓ₁) (A ℓ₂)) (R : ℕ) :
    ∃ a < m * q,
      q * #((Finset.range R).biUnion fun r => A (a + r * (m * q) + 1)) ≤ T := by
  obtain ⟨a, ha, hbound⟩ := lemma_shift_general A hsub hdisj (Nat.mul_pos hm hq) 1 R
  refine ⟨a, ha, ?_⟩
  have hEq : ((Finset.range R).biUnion fun r => A (1 + a + r * (m * q))) =
      ((Finset.range R).biUnion fun r => A (a + r * (m * q) + 1)) := by
    refine Finset.biUnion_congr rfl fun r _ => ?_
    congr 1; omega
  rw [hEq] at hbound
  have h1 : m * (q * #((Finset.range R).biUnion fun r => A (a + r * (m * q) + 1))) ≤ m * T := by
    calc m * (q * #((Finset.range R).biUnion fun r => A (a + r * (m * q) + 1)))
        = m * q * #((Finset.range R).biUnion fun r => A (a + r * (m * q) + 1)) := by ring
      _ ≤ #U := hbound
      _ ≤ m * T := hU
  exact Nat.le_of_mul_le_mul_left h1 hm

end Shifting

/-! ### Lemma 5 (`lemma:like-OPT`) and Lemma 6 (`lem:deg`) (`main.tex:640-696`) -/

section OptConsistencyAndDegenerate

variable {J : Type*} [DecidableEq J]

/-- Under an `OPT`-consistent valid guess `(G, σ)` on `I`, every job `u ∈ G ∪ bottomJobs` is
scheduled by `sOpt` inside its assigned segment `P.seg (fixedSegIdx prec P G σ u)`. -/
theorem opt_mem_fixedSeg {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ sOpt : J → ℕ}
    (hGsub : G ⊆ Jbar) (hσ : ∀ g ∈ G, sOpt g = σ g)
    (hOpt : IsFeasibleOn m prec I Jbar sOpt)
    (hval : IsValidGuess m prec I G σ Jbar)
    {u : J} (hu : u ∈ G ∪ bottomJobs prec P G σ Jbar) :
    (P.seg (fixedSegIdx prec P G σ u)).contains (sOpt u) := by
  rcases Finset.mem_union.mp hu with huG | huB
  · rw [fixedSegIdx_of_mem_guess huG, hσ u huG]
    exact P.seg_findSeg_contains (hval.guess_feasible.slot_mem u huG)
  · obtain ⟨hu_sdiff, i, hforced⟩ := mem_bottomJobs.mp huB
    have hidx := fixedSegIdx_of_mem_bottomIn hval (mem_bottomJobsIn.mpr ⟨hu_sdiff, hforced⟩)
    rw [hidx]
    have hwin := earliestSlot_le_and_lt_latestSlot hOpt hGsub hσ (Finset.mem_sdiff.mp hu_sdiff).1
    exact ⟨hforced.2.1.trans hwin.1, lt_of_lt_of_le hwin.2 hforced.2.2⟩

/-- **Lemma 5 (`lemma:like-OPT`, `main.tex:640-669`)**: For any partition `P` of `I` whose
segments have length at most `lam`, and any `OPT`-consistent valid guess `(G, σ)`, every
job `j ∈ topJobs prec P G σ Jbar` satisfies `releaseDate j ≤ sOpt j + lam` and
`sOpt j < deadline j + lam` (i.e. `sOpt j ∈ [r j - lam, d j + lam)`). -/
theorem lemma_like_OPT {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {I : TimeInterval} {P : IntervalPartition I} {G Jbar : Finset J} {σ sOpt : J → ℕ}
    {lam : ℕ} (hlam : ∀ i : Fin P.numSegs, (P.seg i).len ≤ lam)
    (hGsub : G ⊆ Jbar) (hσ : ∀ g ∈ G, sOpt g = σ g)
    (hOpt : IsFeasibleOn m prec I Jbar sOpt)
    (hval : IsValidGuess m prec I G σ Jbar)
    {j : J} (hj : j ∈ topJobs prec P G σ Jbar) :
    releaseDate prec P G σ Jbar j ≤ sOpt j + lam ∧
    sOpt j < deadline prec P G σ Jbar j + lam := by
  have hjJ : j ∈ Jbar := (Finset.mem_sdiff.mp (mem_topJobs.mp hj).1).1
  have hj_cont := hOpt.slot_mem j hjJ
  rw [TimeInterval.contains_iff] at hj_cont
  constructor
  · by_cases hlt : I.lo < releaseDate prec P G σ Jbar j
    · obtain ⟨u, hu, huj, hreq⟩ := exists_pred_of_lo_lt_releaseDate hlt
      have huJ : u ∈ Jbar := by
        rcases Finset.mem_union.mp hu with huG | huB
        · exact hGsub huG
        · exact (Finset.mem_sdiff.mp (mem_bottomJobs.mp huB).1).1
      have hu_seg := opt_mem_fixedSeg hGsub hσ hOpt hval hu
      have hseg_len := hlam (fixedSegIdx prec P G σ u)
      have hprec := hOpt.prec_le u huJ j hjJ huj
      rw [TimeInterval.contains_iff] at hu_seg
      rw [TimeInterval.len_le_iff] at hseg_len
      omega
    · have := (releaseDate_bounds (prec := prec) P G Jbar σ j).1
      omega
  · by_cases hlt : deadline prec P G σ Jbar j < I.hi
    · obtain ⟨w, hw, hjw, hdeq⟩ := exists_succ_of_deadline_lt_hi hlt
      have hwJ : w ∈ Jbar := by
        rcases Finset.mem_union.mp hw with hwG | hwB
        · exact hGsub hwG
        · exact (Finset.mem_sdiff.mp (mem_bottomJobs.mp hwB).1).1
      have hw_seg := opt_mem_fixedSeg hGsub hσ hOpt hval hw
      have hseg_len := hlam (fixedSegIdx prec P G σ w)
      have hprec := hOpt.prec_le j hjJ w hwJ hjw
      rw [TimeInterval.contains_iff] at hw_seg
      rw [TimeInterval.len_le_iff] at hseg_len
      omega
    · have := (deadline_bounds (prec := prec) P G Jbar σ j).2
      omega

/-- Specialization of **Lemma 5 (`lemma:like-OPT`)** to a uniform partition `P` of segment
length `lam`. -/
theorem lemma_like_OPT_uniform {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    {lo B lam : ℕ} (hB : 0 < B)
    {G Jbar : Finset J} {σ sOpt : J → ℕ}
    (hGsub : G ⊆ Jbar) (hσ : ∀ g ∈ G, sOpt g = σ g)
    (hOpt : IsFeasibleOn m prec ⟨lo, lo + B * lam⟩ Jbar sOpt)
    (hval : IsValidGuess m prec ⟨lo, lo + B * lam⟩ G σ Jbar)
    {j : J} (hj : j ∈ topJobs prec (IntervalPartition.uniform lo B lam hB) G σ Jbar) :
    releaseDate prec (IntervalPartition.uniform lo B lam hB) G σ Jbar j ≤ sOpt j + lam ∧
    sOpt j < deadline prec (IntervalPartition.uniform lo B lam hB) G σ Jbar j + lam := by
  refine lemma_like_OPT (fun i => ?_) hGsub hσ hOpt hval hj
  rw [IntervalPartition.seg_uniform, TimeInterval.len_mk, Nat.add_mul, Nat.one_mul]
  omega

/-- Interior boundary points `{I.lo + c * step | 1 ≤ c < K}` of a `K`-segment uniform coarse grid
on `I` with step size `step`. -/
def coarseGridPts (I : TimeInterval) (K step : ℕ) : Finset ℕ :=
  ((Finset.range K).filter fun c => 0 < c).image fun c => I.lo + c * step

/-- Membership characterization for `coarseGridPts`. -/
theorem mem_coarseGridPts {I : TimeInterval} {K step p : ℕ} :
    p ∈ coarseGridPts I K step ↔ ∃ c, 0 < c ∧ c < K ∧ I.lo + c * step = p := by
  simp only [coarseGridPts, Finset.mem_image, Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨c, ⟨hcK, hcpos⟩, rfl⟩; exact ⟨c, hcpos, hcK, rfl⟩
  · rintro ⟨c, hcpos, hcK, rfl⟩; exact ⟨c, ⟨hcK, hcpos⟩, rfl⟩

/-- Cardinality bound `#(coarseGridPts I K step) ≤ K - 1` (and `≤ K`). -/
theorem card_coarseGridPts_le (I : TimeInterval) (K step : ℕ) :
    #(coarseGridPts I K step) ≤ K - 1 := by
  calc #(coarseGridPts I K step)
      ≤ #((Finset.range K).filter fun c => 0 < c) := Finset.card_image_le
    _ ≤ K - 1 := by
      cases K with
      | zero => simp
      | succ K =>
        have hsub : ((Finset.range (K + 1)).filter fun c => 0 < c) ⊆
            (Finset.range (K + 1)).erase 0 := by
          intro c hc
          rw [Finset.mem_filter] at hc
          exact Finset.mem_erase.mpr ⟨by omega, hc.1⟩
        calc #((Finset.range (K + 1)).filter fun c => 0 < c)
            ≤ #((Finset.range (K + 1)).erase 0) := Finset.card_le_card hsub
          _ = #(Finset.range (K + 1)) - 1 :=
              Finset.card_erase_of_mem (Finset.mem_range.mpr (by omega))
          _ = K := by simp

/-- Unified coarse-grid boundary theorem: suppose `I = [lo, lo + K_coarse * B₀ * lam)` has a fine
uniform partition `P_fine` into `K_coarse * B₀` segments of length `lam > 0` (`K_coarse, B₀ > 0`).
If `j ∈ topJobs` is NOT forced by `(G, σ)` into any coarse segment
`[lo + c * (B₀ * lam), lo + (c + 1) * (B₀ * lam))` (`c < K_coarse`), then there exists an
interior coarse grid point `p ∈ coarseGridPts I K_coarse (B₀ * lam)` satisfying
`releaseDate j ≤ p ∧ p ≤ deadline j`. -/
theorem exists_coarsePt_between_of_not_forced {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    (htrans : IsTrans J prec) {lo K_coarse B₀ lam : ℕ}
    (hK : 0 < K_coarse) (hB₀ : 0 < B₀) (hlam : 0 < lam)
    {G Jbar : Finset J} {σ : J → ℕ}
    (hval : IsValidGuess m prec ⟨lo, lo + (K_coarse * B₀) * lam⟩ G σ Jbar)
    {j : J}
    (hj : j ∈ topJobs prec (IntervalPartition.uniform lo (K_coarse * B₀) lam
      (Nat.mul_pos hK hB₀)) G σ Jbar)
    (hnot_coarse : ∀ c < K_coarse,
      ¬ isForcedInto prec ⟨lo, lo + (K_coarse * B₀) * lam⟩ G σ j
        ⟨lo + c * (B₀ * lam), lo + (c + 1) * (B₀ * lam)⟩) :
    ∃ p ∈ coarseGridPts ⟨lo, lo + (K_coarse * B₀) * lam⟩ K_coarse (B₀ * lam),
      releaseDate prec (IntervalPartition.uniform lo (K_coarse * B₀) lam
        (Nat.mul_pos hK hB₀)) G σ Jbar j ≤ p ∧
      p ≤ deadline prec (IntervalPartition.uniform lo (K_coarse * B₀) lam
        (Nat.mul_pos hK hB₀)) G σ Jbar j := by
  let I : TimeInterval := ⟨lo, lo + (K_coarse * B₀) * lam⟩
  set P := IntervalPartition.uniform lo (K_coarse * B₀) lam (Nat.mul_pos hK hB₀)
  set step := B₀ * lam
  have hstep_pos : 0 < step := Nat.mul_pos hB₀ hlam
  set rj := releaseDate prec P G σ Jbar j
  set dj := deadline prec P G σ Jbar j
  have hr_bounds := releaseDate_bounds (prec := prec) P G Jbar σ j
  have hd_bounds := deadline_bounds (prec := prec) P G Jbar σ j
  have hr_le_d : rj ≤ dj := releaseDate_le_deadline htrans hval hj
  -- Helper: if `lo + c * step < rj`, then `lo + c * step ≤ earliestSlot j`.
  have hlo_bound : ∀ c, c < K_coarse → lo + c * step < rj →
      lo + c * step ≤ earliestSlot prec I G σ j := by
    intro c _hc hlt
    have hlo_lt_r : I.lo < rj := by dsimp only [I]; omega
    obtain ⟨u, hu, huj, hreq⟩ := exists_pred_of_lo_lt_releaseDate hlo_lt_r
    set iu := fixedSegIdx prec P G σ u
    have hseg_u : P.seg iu = ⟨lo + iu.val * lam, lo + (iu.val + 1) * lam⟩ :=
      IntervalPartition.seg_uniform lo (K_coarse * B₀) lam (Nat.mul_pos hK hB₀) iu
    have hhi_u : lo + (iu.val + 1) * lam = rj := by
      change (P.seg iu).hi = rj at hreq
      rw [hseg_u] at hreq
      exact hreq
    have hc_le_iu : c * B₀ ≤ iu.val := by
      have : lo + (c * B₀) * lam < lo + (iu.val + 1) * lam := by
        calc lo + (c * B₀) * lam = lo + c * step := by dsimp only [step]; ring
          _ < rj := hlt
          _ = lo + (iu.val + 1) * lam := hhi_u.symm
      have hmul_lt : c * B₀ * lam < (iu.val + 1) * lam := by omega
      have : c * B₀ < iu.val + 1 := Nat.lt_of_mul_lt_mul_right hmul_lt
      omega
    have hseg_lo_ge : lo + c * step ≤ (P.seg iu).lo := by
      rw [hseg_u]
      have : c * step = (c * B₀) * lam := by dsimp only [step]; ring
      rw [this]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right lam hc_le_iu) lo
    rcases Finset.mem_union.mp hu with huG | huB
    · have hu_cont : (P.seg iu).contains (σ u) := by
        dsimp only [iu]; rw [fixedSegIdx_of_mem_guess huG]
        exact P.seg_findSeg_contains (hval.guess_feasible.slot_mem u huG)
      exact hseg_lo_ge.trans (hu_cont.1.trans (Nat.le_succ _ |>.trans
        (le_earliestSlot_iff.mpr (Or.inr ⟨u, huG, huj, le_rfl⟩))))
    · obtain ⟨hu_sdiff, iu', hfu'⟩ := mem_bottomJobs.mp huB
      have hiu_eq : iu = iu' :=
        fixedSegIdx_of_mem_bottomIn hval (mem_bottomJobsIn.mpr ⟨hu_sdiff, hfu'⟩)
      rw [hiu_eq] at hseg_lo_ge
      exact hseg_lo_ge.trans (hfu'.2.1.trans (earliestSlot_mono_prec (prec := prec) htrans huj))
  -- Dual helper: if `dj < lo + (c + 1) * step`, then `latestSlot j ≤ lo + (c + 1) * step`.
  have hhi_bound : ∀ c, c < K_coarse → dj < lo + (c + 1) * step →
      latestSlot prec I G σ j ≤ lo + (c + 1) * step := by
    intro c hc hlt
    have hR_le_hi : lo + (c + 1) * step ≤ I.hi := by
      dsimp only [I]
      have : (c + 1) * step = ((c + 1) * B₀) * lam := by dsimp only [step]; ring
      rw [this]
      exact Nat.add_le_add_left
        (Nat.mul_le_mul_right lam (Nat.mul_le_mul_right B₀ (by omega))) lo
    have hd_lt_hi : dj < I.hi := lt_of_lt_of_le hlt hR_le_hi
    obtain ⟨w, hw, hjw, hdeq⟩ := exists_succ_of_deadline_lt_hi hd_lt_hi
    set iw := fixedSegIdx prec P G σ w
    have hseg_w : P.seg iw = ⟨lo + iw.val * lam, lo + (iw.val + 1) * lam⟩ :=
      IntervalPartition.seg_uniform lo (K_coarse * B₀) lam (Nat.mul_pos hK hB₀) iw
    have hlo_w : lo + iw.val * lam = dj := by
      change (P.seg iw).lo = dj at hdeq
      rw [hseg_w] at hdeq
      exact hdeq
    have hiw_lt : iw.val + 1 ≤ (c + 1) * B₀ := by
      have : lo + iw.val * lam < lo + ((c + 1) * B₀) * lam := by
        calc lo + iw.val * lam = dj := hlo_w
          _ < lo + (c + 1) * step := hlt
          _ = lo + ((c + 1) * B₀) * lam := by dsimp only [step]; ring
      have hmul_lt : iw.val * lam < ((c + 1) * B₀) * lam := by omega
      have : iw.val < (c + 1) * B₀ := Nat.lt_of_mul_lt_mul_right hmul_lt
      omega
    have hseg_hi_le : (P.seg iw).hi ≤ lo + (c + 1) * step := by
      rw [hseg_w]
      have : (c + 1) * step = ((c + 1) * B₀) * lam := by dsimp only [step]; ring
      rw [this]
      exact Nat.add_le_add_left (Nat.mul_le_mul_right lam hiw_lt) lo
    rcases Finset.mem_union.mp hw with hwG | hwB
    · have hw_cont : (P.seg iw).contains (σ w) := by
        dsimp only [iw]; rw [fixedSegIdx_of_mem_guess hwG]
        exact P.seg_findSeg_contains (hval.guess_feasible.slot_mem w hwG)
      exact (latestSlot_le_iff.mpr (Or.inr ⟨w, hwG, hjw, le_rfl⟩)).trans
        (hw_cont.2.le.trans hseg_hi_le)
    · obtain ⟨hw_sdiff, iw', hfw'⟩ := mem_bottomJobs.mp hwB
      have hiw_eq : iw = iw' :=
        fixedSegIdx_of_mem_bottomIn hval (mem_bottomJobsIn.mpr ⟨hw_sdiff, hfw'⟩)
      rw [hiw_eq] at hseg_hi_le
      exact ((latestSlot_mono_prec (prec := prec) htrans hjw).trans hfw'.2.2).trans hseg_hi_le
  -- Prove by contradiction that some interior coarse grid point lies in `[rj, dj]`.
  by_contra hno
  push Not at hno
  by_cases hr_hi : rj = I.hi
  · set c := K_coarse - 1
    have hc : c < K_coarse := by omega
    have hR_eq : lo + (c + 1) * step = I.hi := by
      dsimp only [I]
      have hc1 : c + 1 = K_coarse := by omega
      rw [hc1]; dsimp only [step]; ring
    have hL_lt : lo + c * step < rj := by
      rw [hr_hi, ← hR_eq]; nlinarith
    have hforced : isForcedInto prec I G σ j
        ⟨lo + c * step, lo + (c + 1) * step⟩ := by
      refine ⟨by nlinarith, hlo_bound c hc hL_lt, ?_⟩
      rw [hR_eq]
      exact (le_latestSlot_iff (prec := prec)).mp le_rfl |>.1
    exact hnot_coarse c hc hforced
  · let c := (rj - lo) / step
    have hc : c < K_coarse := by
      have hr_lt : rj - lo < K_coarse * step := by
        have h1 : I.hi - lo = K_coarse * step := by dsimp only [I, step]; ring_nf; omega
        have h2 : rj < I.hi := lt_of_le_of_ne hr_bounds.2 hr_hi
        have h3 : lo ≤ rj := hr_bounds.1
        omega
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hLc_le : lo + c * step ≤ rj := by
      have hdm : c * step ≤ rj - lo := Nat.div_mul_le_self (rj - lo) step
      have h3 : lo ≤ rj := hr_bounds.1
      omega
    have hr_lt_Rc : rj < lo + (c + 1) * step := by
      have hlt : rj - lo < (c + 1) * step := by
        rw [Nat.add_mul, Nat.one_mul]
        have hdm := Nat.div_add_mod (rj - lo) step
        have hml := Nat.mod_lt (rj - lo) hstep_pos
        rw [Nat.mul_comm] at hdm
        change c * step + (rj - lo) % step = rj - lo at hdm
        omega
      have h3 : lo ≤ rj := hr_bounds.1
      omega
    have hleft : lo + c * step ≤ earliestSlot prec I G σ j := by
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · simp only [hc0, Nat.zero_mul, Nat.add_zero]
        exact le_earliestSlot_iff.mpr (Or.inl le_rfl)
      · have hLc_mem : lo + c * step ∈ coarseGridPts I K_coarse step :=
          mem_coarseGridPts.mpr ⟨c, hcpos, hc, rfl⟩
        have hLc_ne : lo + c * step ≠ rj := fun heq => by
          have := hno (lo + c * step) hLc_mem (heq ▸ le_rfl)
          omega
        exact hlo_bound c hc (lt_of_le_of_ne hLc_le hLc_ne)
    have hright : latestSlot prec I G σ j ≤ lo + (c + 1) * step := by
      by_cases hlast : c + 1 = K_coarse
      · have hR_eq : lo + (c + 1) * step = I.hi := by
          dsimp only [I]; rw [hlast]; dsimp only [step]; ring
        rw [hR_eq]
        exact (le_latestSlot_iff (prec := prec)).mp le_rfl |>.1
      · have hRc_mem : lo + (c + 1) * step ∈ coarseGridPts I K_coarse step :=
          mem_coarseGridPts.mpr ⟨c + 1, Nat.succ_pos c, by omega, rfl⟩
        have hd_lt : dj < lo + (c + 1) * step :=
          hno (lo + (c + 1) * step) hRc_mem hr_lt_Rc.le
        exact hhi_bound c hc hd_lt
    exact hnot_coarse c hc ⟨by nlinarith, hleft, hright⟩

/-- **Lemma 6 (`lem:deg`, `main.tex:680-696`)**: Suppose `I = [lo, lo + (K_coarse * B₀) * lam)`
has a fine uniform partition into `K_coarse * B₀` segments of length `lam > 0` (`K_coarse, B₀ > 0`),
and `S ⊆ topJobs` consists of top jobs not forced into any coarse segment of length `B₀ * lam`.
Then the set of degenerate jobs `D_deg := {j ∈ S | releaseDate j = deadline j}` satisfies
`#D_deg ≤ (K_coarse - 1) * (2 * m * lam)` and `B₀ * #D_deg ≤ 2 * m * I.len`. -/
theorem lemma_deg {m : ℕ} {prec : J → J → Prop} [DecidableRel prec]
    (htrans : IsTrans J prec) {lo K_coarse B₀ lam : ℕ}
    (hK : 0 < K_coarse) (hB₀ : 0 < B₀) (hlam : 0 < lam)
    {G Jbar S : Finset J} {σ sOpt : J → ℕ}
    (hGsub : G ⊆ Jbar) (hσ : ∀ g ∈ G, sOpt g = σ g)
    (hOpt : IsFeasibleOn m prec ⟨lo, lo + (K_coarse * B₀) * lam⟩ Jbar sOpt)
    (hval : IsValidGuess m prec ⟨lo, lo + (K_coarse * B₀) * lam⟩ G σ Jbar)
    (hS_sub : S ⊆ topJobs prec (IntervalPartition.uniform lo (K_coarse * B₀) lam
      (Nat.mul_pos hK hB₀)) G σ Jbar)
    (hS_not_coarse : ∀ j ∈ S, ∀ c < K_coarse,
      ¬ isForcedInto prec ⟨lo, lo + (K_coarse * B₀) * lam⟩ G σ j
        ⟨lo + c * (B₀ * lam), lo + (c + 1) * (B₀ * lam)⟩) :
    let P := IntervalPartition.uniform lo (K_coarse * B₀) lam (Nat.mul_pos hK hB₀)
    let D_deg := S.filter fun j => releaseDate prec P G σ Jbar j = deadline prec P G σ Jbar j
    #D_deg ≤ (K_coarse - 1) * (2 * m * lam) ∧
    B₀ * #D_deg ≤ 2 * m * (⟨lo, lo + (K_coarse * B₀) * lam⟩ : TimeInterval).len := by
  intro P D_deg
  let I : TimeInterval := ⟨lo, lo + (K_coarse * B₀) * lam⟩
  set pts := coarseGridPts I K_coarse (B₀ * lam)
  have hcover : D_deg ⊆ pts.biUnion fun p =>
      D_deg.filter fun j => releaseDate prec P G σ Jbar j = p := by
    intro j hj
    have hjF := Finset.mem_filter.mp hj
    obtain ⟨p, hp, hrp, hpd⟩ := exists_coarsePt_between_of_not_forced htrans hK hB₀ hlam
      hval (hS_sub hjF.1) (hS_not_coarse j hjF.1)
    have heq : releaseDate prec P G σ Jbar j = p := le_antisymm hrp (hjF.2 ▸ hpd)
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr ⟨hj, heq⟩⟩
  have hfiber : ∀ p ∈ pts,
      #(D_deg.filter fun j => releaseDate prec P G σ Jbar j = p) ≤ 2 * m * lam := by
    intro p _
    let win : Finset ℕ := Finset.Ico (p - lam) (p + lam)
    have hsub_win : (D_deg.filter fun j => releaseDate prec P G σ Jbar j = p) ⊆
        win.biUnion fun τ => Jbar.filter fun j => sOpt j = τ := by
      intro j hj
      rw [Finset.mem_filter] at hj
      have hjD := Finset.mem_filter.mp hj.1
      have hjTop := hS_sub hjD.1
      have hjJ : j ∈ Jbar := (Finset.mem_sdiff.mp (mem_topJobs.mp hjTop).1).1
      have hlike := lemma_like_OPT_uniform (Nat.mul_pos hK hB₀) hGsub hσ hOpt hval hjTop
      have hlo_opt : p - lam ≤ sOpt j := by have := hlike.1; rw [hj.2] at this; omega
      have hhi_opt : sOpt j < p + lam := by
        have := hlike.2; rw [← hjD.2, hj.2] at this; exact this
      exact Finset.mem_biUnion.mpr ⟨sOpt j, Finset.mem_Ico.mpr ⟨hlo_opt, hhi_opt⟩,
        Finset.mem_filter.mpr ⟨hjJ, rfl⟩⟩
    calc #(D_deg.filter fun j => releaseDate prec P G σ Jbar j = p)
        ≤ #(win.biUnion fun τ => Jbar.filter fun j => sOpt j = τ) := Finset.card_le_card hsub_win
      _ ≤ ∑ τ ∈ win, #(Jbar.filter fun j => sOpt j = τ) := Finset.card_biUnion_le
      _ ≤ ∑ _τ ∈ win, m := Finset.sum_le_sum fun τ _ => hOpt.card_le τ
      _ = #win * m := by simp
      _ ≤ (2 * lam) * m := Nat.mul_le_mul_right m (by simp only [win, Nat.card_Ico]; omega)
      _ = 2 * m * lam := by ring
  have hbound1 : #D_deg ≤ (K_coarse - 1) * (2 * m * lam) := by
    calc #D_deg
        ≤ #(pts.biUnion fun p => D_deg.filter fun j => releaseDate prec P G σ Jbar j = p) :=
          Finset.card_le_card hcover
      _ ≤ ∑ p ∈ pts, #(D_deg.filter fun j => releaseDate prec P G σ Jbar j = p) :=
          Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pts, (2 * m * lam) := Finset.sum_le_sum hfiber
      _ = #pts * (2 * m * lam) := by simp
      _ ≤ (K_coarse - 1) * (2 * m * lam) :=
          Nat.mul_le_mul_right _ (card_coarseGridPts_le I K_coarse (B₀ * lam))
  refine ⟨hbound1, ?_⟩
  have hIlen : I.len = (K_coarse * B₀) * lam := TimeInterval.len_add lo (K_coarse * B₀ * lam)
  calc B₀ * #D_deg
      ≤ B₀ * ((K_coarse - 1) * (2 * m * lam)) := Nat.mul_le_mul_left B₀ hbound1
    _ ≤ B₀ * (K_coarse * (2 * m * lam)) :=
        Nat.mul_le_mul_left B₀ (Nat.mul_le_mul_right _ (Nat.sub_le K_coarse 1))
    _ = 2 * m * ((K_coarse * B₀) * lam) := by ring
    _ = 2 * m * I.len := by rw [hIlen]

end OptConsistencyAndDegenerate

end Papers.arxiv_2501_09091
