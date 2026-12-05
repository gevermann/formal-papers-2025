module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Semenov, "Smooth Integer Encoding
   via Integral Balance", arXiv:2505.02259, https://arxiv.org/abs/2505.02259. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02259.Defs
public import Papers.arxiv_2505_02259.SeriesConvergence

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Threshold-Based Integer Recovery, Perturbation Stability, Table 1, and Erratum 2

Formalizes Sections 4 and 5.4 of `arXiv:2505.02259` under standard Lean axioms: threshold-based
integer recovery (`IsMinThresholdMatch`), local-minimum near-zero search (`IsLocalMinNearZero`),
triangle-inequality perturbation stability, bounded-shift (`|N - N₀| ≤ 1`) recovery under an
amplitude-separation condition, necessity of separation when perturbations are bounded by `ε / 2`,
the Erratum 2 refutation of small-`ε` local-minimum recovery, exact rational values of `partialSum`
for `N = 1, ..., 8`, the Section 5.4 benchmark recovery (`δ = 0.2`, `I* = 0.028`, `ε = 0.005`), and
a joint nonvacuity witness.

## Main declarations

- `Papers.arxiv_2505_02259.IsMinThresholdMatch`: minimal positive integer `N ≥ 1` matching
  `|I N - Istar| < ε`.
- `Papers.arxiv_2505_02259.IsLocalMinNearZero`: Section 4.1 local-minimum near-zero predicate.
- `Papers.arxiv_2505_02259.partialSum_one`, ..., `Papers.arxiv_2505_02259.partialSum_eight`:
  exact rational values of `S(1), ..., S(8)`.
- `Papers.arxiv_2505_02259.no_local_min_abs_integralMap_ge_three`,
  `Papers.arxiv_2505_02259.empty_local_min_near_zero_small_eps`: Erratum 2 refutation showing
  that `|I(k)|` has no local minima for `k ≥ 3` and that the Section 4.1 recovery set is empty
  whenever `ε ≤ δ * √(2π) / 8`.
- `Papers.arxiv_2505_02259.threshold_perturbation_triangle`,
  `Papers.arxiv_2505_02259.threshold_target_perturbation_triangle`,
  `Papers.arxiv_2505_02259.recovery_shift_le_one_of_separation`,
  `Papers.arxiv_2505_02259.recovery_shift_large_without_separation`: Section 4.2 triangle-based
  stability, faithful `±1` shift guarantee under separation, and counterexample without separation.
- `Papers.arxiv_2505_02259.example_recovery_delta_point_two`,
  `Papers.arxiv_2505_02259.nonvacuity_threshold_recovery`: Section 5.4 / Table 1 witness
  recovering `N = 8` for `δ = 1 / 5`, `I* = 28 / 1000`, `ε = 5 / 1000` and joint stability witness.

## Source correspondence

Source file: `smooth_integer_encoding.tex` (`arXiv:2505.02259`):

- Section 4.1 (`lines 335–344`): `IsLocalMinNearZero`,
  `no_local_min_abs_integralMap_ge_three`, `empty_local_min_near_zero_small_eps`.
- Section 4.2 (`lines 345–368`): `threshold_perturbation_triangle`,
  `threshold_target_perturbation_triangle`, `recovery_shift_le_one_of_separation`,
  `recovery_shift_large_without_separation`.
- Section 5.4, Table 1, and Appendix E.2 (`lines 514–556, 1220–1234`): `IsMinThresholdMatch`,
  `partialSum_one`–`partialSum_eight`, `example_recovery_delta_point_two`,
  `nonvacuity_threshold_recovery`.

## Formalization Notes

- **Erratum 2 (Section 4.1, `line 339`)**: The paper proposes recovering `N` as the smallest `k`
  such that `|I(k)| < ε` and `|I(k)|` is a local minimum. Because `|I(k)|` is strictly decreasing
  for all `k ≥ 3` (`no_local_min_abs_integralMap_ge_three`) and `|I(1)| > |I(0)| = 0`, the unique
  positive local minimum of `|I(k)|` is `k = 2` with `|I(2)| = δ * √(2π) / 8`. Hence for any
  tolerance `0 < ε ≤ δ * √(2π) / 8`, the recovery set is empty
  (`empty_local_min_near_zero_small_eps`). Section 5.4 and Appendix E.2 use the minimal threshold
  crossing `IsMinThresholdMatch` instead.
- **Section 4.2 (`lines 347–351`)**: Without an explicit separation hypothesis on earlier iterates
  and a closeness assumption at `N₀` or `N₀ + 1`, perturbations satisfying `|ΔI k| < ε / 2` can
  shift the minimal threshold match by `2` or more (`recovery_shift_large_without_separation`).
  With the separation hypothesis (`recovery_shift_le_one_of_separation`), the shift is at most `1`.
-/

public section

namespace Papers.arxiv_2505_02259

open Filter

/-- `IsMinThresholdMatch I Istar ε N` asserts that `N ≥ 1` is the smallest positive integer
satisfying `|I N - Istar| < ε`, matching the recovery criterion in Section 5.4 and Appendix E.2. -/
def IsMinThresholdMatch (I : ℕ → ℝ) (Istar ε : ℝ) (N : ℕ) : Prop :=
  1 ≤ N ∧ |I N - Istar| < ε ∧ ∀ k, 1 ≤ k → k < N → ε ≤ |I k - Istar|

lemma isMinThresholdMatch_def (I : ℕ → ℝ) (Istar ε : ℝ) (N : ℕ) :
    IsMinThresholdMatch I Istar ε N =
      (1 ≤ N ∧ |I N - Istar| < ε ∧ ∀ k, 1 ≤ k → k < N → ε ≤ |I k - Istar|) := by
  rfl

@[simp]
lemma isMinThresholdMatch_iff (I : ℕ → ℝ) (Istar ε : ℝ) (N : ℕ) :
    IsMinThresholdMatch I Istar ε N ↔
      1 ≤ N ∧ |I N - Istar| < ε ∧ ∀ k, 1 ≤ k → k < N → ε ≤ |I k - Istar| := by
  exact Iff.rfl

/-- `IsLocalMinNearZero I ε k` asserts that `k ≥ 1` satisfies `|I k| < ε` and is a discrete local
minimum of `|I|` on `ℕ`, matching Section 4.1 (`line 339`). -/
def IsLocalMinNearZero (I : ℕ → ℝ) (ε : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ |I k| < ε ∧ |I k| ≤ |I (k - 1)| ∧ |I k| ≤ |I (k + 1)|

lemma isLocalMinNearZero_def (I : ℕ → ℝ) (ε : ℝ) (k : ℕ) :
    IsLocalMinNearZero I ε k =
      (1 ≤ k ∧ |I k| < ε ∧ |I k| ≤ |I (k - 1)| ∧ |I k| ≤ |I (k + 1)|) := by
  rfl

@[simp]
lemma isLocalMinNearZero_iff (I : ℕ → ℝ) (ε : ℝ) (k : ℕ) :
    IsLocalMinNearZero I ε k ↔
      1 ≤ k ∧ |I k| < ε ∧ |I k| ≤ |I (k - 1)| ∧ |I k| ≤ |I (k + 1)| := by
  exact Iff.rfl

/-- Minimal threshold recovery uniquely determines `N`. -/
theorem isMinThresholdMatch_unique {I : ℕ → ℝ} {Istar ε : ℝ} {N₁ N₂ : ℕ}
    (h₁ : IsMinThresholdMatch I Istar ε N₁) (h₂ : IsMinThresholdMatch I Istar ε N₂) :
    N₁ = N₂ := by
  rw [isMinThresholdMatch_iff] at h₁ h₂
  rcases lt_trichotomy N₁ N₂ with hlt | rfl | hgt
  · exact absurd h₁.2.1 (not_lt.mpr (h₂.2.2 N₁ h₁.1 hlt))
  · rfl
  · exact absurd h₂.2.1 (not_lt.mpr (h₁.2.2 N₂ h₂.1 hgt))

/-- For every `δ > 0` and tolerance `ε > 0`, threshold recovery at `Istar = 0` finds a unique
minimal `N ≥ 1` with `|integralMap δ N| < ε`. -/
theorem exists_isMinThresholdMatch_integralMap {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ N, IsMinThresholdMatch (integralMap δ) 0 ε N := by
  have hlim := Metric.tendsto_atTop.mp (tendsto_integralMap_zero hδ) ε hε
  obtain ⟨M, hM⟩ := hlim
  have hex : ∃ N, 1 ≤ N ∧ |integralMap δ N - 0| < ε := by
    refine ⟨max M 1, le_max_right _ _, ?_⟩
    have h := hM (max M 1) (le_max_left _ _)
    rw [dist_zero_right, Real.norm_eq_abs] at h
    rw [sub_zero]
    exact h
  obtain ⟨N, hN1, hNlt⟩ := hex
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    rcases Classical.em (∀ k, 1 ≤ k → k < N → ε ≤ |integralMap δ k - 0|) with hmin | hnot
    · exact ⟨N, (isMinThresholdMatch_iff _ _ _ _).mpr ⟨hN1, hNlt, hmin⟩⟩
    · rw [not_forall] at hnot
      obtain ⟨k, hk⟩ := hnot
      rw [not_imp, not_imp, not_le] at hk
      exact ih k hk.2.1 hk.1 hk.2.2

/-- Exact value of the first partial sum `S(1) = -1 / 2`. -/
theorem partialSum_one : partialSum 1 = -1 / 2 := by
  have h := partialSum_succ 0
  rw [partialSum_zero, coeff_succ] at h
  rw [h]
  norm_num

/-- Exact value of `S(2) = 1 / 8`. -/
theorem partialSum_two : partialSum 2 = 1 / 8 := by
  have h := partialSum_succ 1
  rw [partialSum_one, coeff_succ] at h
  rw [h]
  norm_num

/-- Exact value of `S(3) = -1 / 6`. -/
theorem partialSum_three : partialSum 3 = -1 / 6 := by
  have h := partialSum_succ 2
  rw [partialSum_two, coeff_succ] at h
  rw [h]
  norm_num

/-- Exact value of `S(4) = 19 / 192`. -/
theorem partialSum_four : partialSum 4 = 19 / 192 := by
  have h := partialSum_succ 3
  rw [partialSum_three, coeff_succ] at h
  rw [h]
  norm_num

/-- Exact value of `S(5) = -91 / 960`. -/
theorem partialSum_five : partialSum 5 = -91 / 960 := by
  have h := partialSum_succ 4
  rw [partialSum_four, coeff_succ] at h
  rw [h]
  norm_num

/-- Exact value of `S(6) = 143 / 1920`. -/
theorem partialSum_six : partialSum 6 = 143 / 1920 := by
  have h := partialSum_succ 5
  rw [partialSum_five, coeff_succ] at h
  rw [h]
  norm_num

/-- Exact value of `S(7) = -113 / 1680`. -/
theorem partialSum_seven : partialSum 7 = -113 / 1680 := by
  have h := partialSum_succ 6
  rw [partialSum_six, coeff_succ] at h
  rw [h]
  norm_num

/-- Exact value of `S(8) = 12521 / 215040`. -/
theorem partialSum_eight : partialSum 8 = 12521 / 215040 := by
  have h := partialSum_succ 7
  rw [partialSum_seven, coeff_succ] at h
  rw [h]
  norm_num

/-- Strict decay of `|integralMap δ k|` for all `k ≥ 3` (`0 < δ`), preventing any discrete local
minimum at `k ≥ 3`. -/
theorem no_local_min_abs_integralMap_ge_three {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 3 ≤ k) :
    |integralMap δ (k + 1)| < |integralMap δ k| := by
  have hsqrt : 0 < √(2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  rw [integralMap_eq_mul_partialSum hδ, integralMap_eq_mul_partialSum hδ]
  simp_rw [abs_mul, abs_of_pos hδ, abs_of_pos hsqrt]
  exact mul_lt_mul_of_pos_left (abs_partialSum_strictAnti_ge_three hk) (by positivity)

/-- Only `k = 2` can satisfy `IsLocalMinNearZero (integralMap δ) ε k` for `0 < δ`. -/
theorem local_min_abs_integralMap_eq_two {δ ε : ℝ} (hδ : 0 < δ) {k : ℕ}
    (hk : IsLocalMinNearZero (integralMap δ) ε k) : k = 2 := by
  rw [isLocalMinNearZero_iff] at hk
  rcases hk with ⟨hk1, _, hleft, hright⟩
  have hk_cases : k = 1 ∨ k = 2 ∨ 3 ≤ k := by omega
  rcases hk_cases with rfl | rfl | hk3
  · exfalso
    rw [Nat.sub_self, integralMap_zero, abs_zero, integralMap_eq_mul_partialSum hδ, partialSum_one,
      abs_mul, abs_of_pos (by positivity : 0 < δ * √(2 * Real.pi))] at hleft
    have hpos : 0 < δ * √(2 * Real.pi) * |-1 / 2| := by positivity
    linarith
  · rfl
  · exact absurd (no_local_min_abs_integralMap_ge_three hδ hk3) (not_lt.mpr hright)

/-- Erratum 2 counterexample (Section 4.1): for every `0 < δ` and every `ε ≤ δ * √(2π) / 8` (in
particular every tolerance `0 < ε ≤ δ * √(2π) / 8`), there exists no `k : ℕ` satisfying
`IsLocalMinNearZero (integralMap δ) ε k`. -/
theorem empty_local_min_near_zero_small_eps {δ ε : ℝ} (hδ : 0 < δ)
    (hε : ε ≤ δ * √(2 * Real.pi) / 8) :
    ¬ ∃ k : ℕ, IsLocalMinNearZero (integralMap δ) ε k := by
  rintro ⟨k, hk⟩
  have hk2 : k = 2 := local_min_abs_integralMap_eq_two hδ hk
  subst hk2
  rw [isLocalMinNearZero_iff, integralMap_eq_mul_partialSum hδ, partialSum_two, abs_mul,
    abs_of_pos (by positivity : 0 < δ * √(2 * Real.pi))] at hk
  have habs : |(1 / 8 : ℝ)| = 1 / 8 := by norm_num
  rw [habs] at hk
  linarith

/-- Triangle-inequality bound from Section 4.2 (`lines 354–363`): if `|I(N)| < ε / 2` and
`|ΔI| < ε / 2`, then `|I(N) + ΔI| < ε`. -/
theorem threshold_perturbation_triangle {δ ε ΔI : ℝ} {N : ℕ}
    (hI : |integralMap δ N| < ε / 2) (hΔ : |ΔI| < ε / 2) :
    |integralMap δ N + ΔI| < ε := by
  calc
    |integralMap δ N + ΔI| ≤ |integralMap δ N| + |ΔI| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hI hΔ
    _ = ε := add_halves ε

/-- Target-shifted triangle-inequality bound: if `|I(N) - I*| < ε / 2` and `|ΔI| < ε / 2`, then
`|(I(N) + ΔI) - I*| < ε`. -/
theorem threshold_target_perturbation_triangle {δ Istar ε ΔI : ℝ} {N : ℕ}
    (hI : |integralMap δ N - Istar| < ε / 2) (hΔ : |ΔI| < ε / 2) :
    |(integralMap δ N + ΔI) - Istar| < ε := by
  calc
    |(integralMap δ N + ΔI) - Istar| = |(integralMap δ N - Istar) + ΔI| := by ring_nf
    _ ≤ |integralMap δ N - Istar| + |ΔI| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hI hΔ
    _ = ε := add_halves ε

/-- Faithful repair of Section 4.2 (`lines 347–351`): under separation `ε + |ΔI k| ≤ |I k - I*|`
for `1 ≤ k < N₀ - 1` and closeness `|I k - I*| + |ΔI k| < ε` at either `k = N₀` or `k = N₀ + 1`,
any minimal threshold match `N` of `k ↦ I k + ΔI k` satisfies `N₀ - 1 ≤ N ∧ N ≤ N₀ + 1`. -/
theorem recovery_shift_le_one_of_separation
    {I ΔI : ℕ → ℝ} {Istar ε : ℝ} {N₀ N : ℕ}
    (hN₀ : 1 ≤ N₀)
    (hsep : ∀ k, 1 ≤ k → k + 1 < N₀ → ε + |ΔI k| ≤ |I k - Istar|)
    (hnear : |I N₀ - Istar| + |ΔI N₀| < ε ∨ |I (N₀ + 1) - Istar| + |ΔI (N₀ + 1)| < ε)
    (hN : IsMinThresholdMatch (fun k ↦ I k + ΔI k) Istar ε N) :
    N₀ - 1 ≤ N ∧ N ≤ N₀ + 1 := by
  rw [isMinThresholdMatch_iff] at hN
  rcases hN with ⟨hN1, hNlt, hNmin⟩
  refine ⟨?_, ?_⟩
  · by_contra hlt
    have hlt' : N + 1 < N₀ := by omega
    have hlow := hsep N hN1 hlt'
    have htri : |I N - Istar| ≤ |(I N + ΔI N) - Istar| + |ΔI N| := by
      calc
        |I N - Istar| = |((I N + ΔI N) - Istar) + (-ΔI N)| := by ring_nf
        _ ≤ |(I N + ΔI N) - Istar| + |-ΔI N| := abs_add_le _ _
        _ = |(I N + ΔI N) - Istar| + |ΔI N| := by rw [abs_neg]
    linarith
  · by_contra hgt
    rcases hnear with h0 | h1
    · have hlt : N₀ < N := by omega
      have hge := hNmin N₀ hN₀ hlt
      have htri : |(I N₀ + ΔI N₀) - Istar| ≤ |I N₀ - Istar| + |ΔI N₀| := by
        calc
          |(I N₀ + ΔI N₀) - Istar| = |(I N₀ - Istar) + ΔI N₀| := by ring_nf
          _ ≤ |I N₀ - Istar| + |ΔI N₀| := abs_add_le _ _
      linarith
    · have hlt : N₀ + 1 < N := by omega
      have hge := hNmin (N₀ + 1) (by omega) hlt
      have htri : |(I (N₀ + 1) + ΔI (N₀ + 1)) - Istar| ≤
          |I (N₀ + 1) - Istar| + |ΔI (N₀ + 1)| := by
        calc
          |(I (N₀ + 1) + ΔI (N₀ + 1)) - Istar| =
              |(I (N₀ + 1) - Istar) + ΔI (N₀ + 1)| := by ring_nf
          _ ≤ |I (N₀ + 1) - Istar| + |ΔI (N₀ + 1)| := abs_add_le _ _
      linarith

/-- Specialization of `recovery_shift_le_one_of_separation` to `integralMap δ` with `|ΔI k| < ε / 2`
and separation `3 * ε / 2 ≤ |integralMap δ k - Istar|` for `1 ≤ k < N₀ - 1`. -/
theorem integralMap_recovery_shift_le_one
    {δ Istar ε : ℝ} {ΔI : ℕ → ℝ} {N₀ N : ℕ}
    (hN₀ : 1 ≤ N₀)
    (hI : |integralMap δ N₀ - Istar| < ε / 2)
    (hΔ : ∀ k, |ΔI k| < ε / 2)
    (hsep : ∀ k, 1 ≤ k → k + 1 < N₀ → 3 * ε / 2 ≤ |integralMap δ k - Istar|)
    (hN : IsMinThresholdMatch (fun k ↦ integralMap δ k + ΔI k) Istar ε N) :
    N₀ - 1 ≤ N ∧ N ≤ N₀ + 1 := by
  refine recovery_shift_le_one_of_separation hN₀ (fun k hk1 hklt ↦ ?_) (Or.inl ?_) hN
  · have h1 := hsep k hk1 hklt
    have h2 := hΔ k
    linarith
  · have h2 := hΔ N₀
    linarith

private lemma sqrt_two_mul_pi_bounds :
    (2506 / 1000 : ℝ) < √(2 * Real.pi) ∧ √(2 * Real.pi) < 2507 / 1000 := by
  have hpi_lo : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  have hpi_hi : Real.pi < (3.1416 : ℝ) := Real.pi_lt_d4
  refine ⟨?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
    linarith
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
    linarith

private lemma integralMap_point_two_eq (k : ℕ) :
    integralMap (1 / 5) k = (1 / 5 : ℝ) * √(2 * Real.pi) * partialSum k :=
  integralMap_eq_mul_partialSum (by norm_num : (0 : ℝ) < 1 / 5) k

/-- Counterexample showing that without the separation / local-amplitude condition, even
perturbations satisfying `∀ k, |ΔI k| < ε / 2` can shift the minimal threshold match by `2`
(`N₀ = 4` to `N = 6`). -/
theorem recovery_shift_large_without_separation :
    ∃ (δ ε : ℝ) (ΔI : ℕ → ℝ) (N₀ N : ℕ),
      0 < δ ∧ 0 < ε ∧
      (∀ k, |ΔI k| < ε / 2) ∧
      IsMinThresholdMatch (integralMap δ) 0 ε N₀ ∧
      IsMinThresholdMatch (fun k ↦ integralMap δ k + ΔI k) 0 ε N ∧
      N₀ + 2 ≤ N := by
  let ΔI : ℕ → ℝ := fun k ↦ if k = 4 then 1 / 100 else if k = 5 then -(1 / 100) else 0
  have hΔ_bound : ∀ k, |ΔI k| < (1 / 20 : ℝ) / 2 := by
    intro k
    dsimp only [ΔI]
    split_ifs <;> norm_num
  have hΔ1 : ΔI 1 = 0 := by dsimp only [ΔI]; split_ifs <;> first | omega | norm_num
  have hΔ2 : ΔI 2 = 0 := by dsimp only [ΔI]; split_ifs <;> first | omega | norm_num
  have hΔ3 : ΔI 3 = 0 := by dsimp only [ΔI]; split_ifs <;> first | omega | norm_num
  have hΔ4 : ΔI 4 = 1 / 100 := by dsimp only [ΔI]; split_ifs <;> first | omega | norm_num
  have hΔ5 : ΔI 5 = -(1 / 100) := by dsimp only [ΔI]; split_ifs <;> first | omega | norm_num
  have hΔ6 : ΔI 6 = 0 := by dsimp only [ΔI]; split_ifs <;> first | omega | norm_num
  obtain ⟨hlo, hhi⟩ := sqrt_two_mul_pi_bounds
  refine ⟨1 / 5, 1 / 20, ΔI, 4, 6, by norm_num, by norm_num, hΔ_bound, ?_, ?_, by omega⟩
  · rw [isMinThresholdMatch_iff]
    refine ⟨by omega, ?_, fun k hk1 hk4 ↦ ?_⟩
    · rw [sub_zero, integralMap_point_two_eq, partialSum_four, abs_of_pos (by positivity)]
      nlinarith
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases hk_cases with rfl | rfl | rfl
      · rw [sub_zero, integralMap_point_two_eq, partialSum_one, abs_of_neg (by nlinarith)]
        nlinarith
      · rw [sub_zero, integralMap_point_two_eq, partialSum_two, abs_of_pos (by positivity)]
        nlinarith
      · rw [sub_zero, integralMap_point_two_eq, partialSum_three, abs_of_neg (by nlinarith)]
        nlinarith
  · rw [isMinThresholdMatch_iff]
    refine ⟨by omega, ?_, fun k hk1 hk6 ↦ ?_⟩
    · rw [sub_zero, hΔ6, add_zero, integralMap_point_two_eq, partialSum_six,
        abs_of_pos (by positivity)]
      nlinarith
    · have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · rw [sub_zero, hΔ1, add_zero, integralMap_point_two_eq, partialSum_one,
          abs_of_neg (by nlinarith)]
        nlinarith
      · rw [sub_zero, hΔ2, add_zero, integralMap_point_two_eq, partialSum_two,
          abs_of_pos (by positivity)]
        nlinarith
      · rw [sub_zero, hΔ3, add_zero, integralMap_point_two_eq, partialSum_three,
          abs_of_neg (by nlinarith)]
        nlinarith
      · rw [sub_zero, hΔ4, integralMap_point_two_eq, partialSum_four, abs_of_pos (by positivity)]
        nlinarith
      · rw [sub_zero, hΔ5, integralMap_point_two_eq, partialSum_five, abs_of_neg (by nlinarith)]
        nlinarith

private lemma integralMap_point_two_neg_lt {k : ℕ} (hk : partialSum k < 0) :
    integralMap (1 / 5) k < 0 := by
  rw [integralMap_point_two_eq]
  exact mul_neg_of_pos_of_neg (by positivity) hk

private lemma example_point_two_early_sep {k : ℕ} (hk1 : 1 ≤ k) (hk8 : k < 8) :
    (6 / 1000 : ℝ) ≤ |integralMap (1 / 5) k - 28 / 1000| := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_mul_pi_bounds
  have hk_cases : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases hk_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hneg := integralMap_point_two_neg_lt (by rw [partialSum_one]; norm_num)
    rw [abs_of_neg (by linarith)]
    linarith
  · rw [integralMap_point_two_eq, partialSum_two, abs_of_pos (by nlinarith)]
    nlinarith
  · have hneg := integralMap_point_two_neg_lt (by rw [partialSum_three]; norm_num)
    rw [abs_of_neg (by linarith)]
    linarith
  · rw [integralMap_point_two_eq, partialSum_four, abs_of_pos (by nlinarith)]
    nlinarith
  · have hneg := integralMap_point_two_neg_lt (by rw [partialSum_five]; norm_num)
    rw [abs_of_neg (by linarith)]
    linarith
  · rw [integralMap_point_two_eq, partialSum_six, abs_of_pos (by nlinarith)]
    nlinarith
  · have hneg := integralMap_point_two_neg_lt (by rw [partialSum_seven]; norm_num)
    rw [abs_of_neg (by linarith)]
    linarith

/-- Section 5.4 / Table 1 concrete recovery benchmark (`lines 514–556`): for `δ = 0.2`, target
`I* = 0.028`, and tolerance `ε = 0.005`, the minimal threshold match is `N = 8`. -/
theorem example_recovery_delta_point_two :
    IsMinThresholdMatch (integralMap (1 / 5)) (28 / 1000) (5 / 1000) 8 := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_mul_pi_bounds
  rw [isMinThresholdMatch_iff]
  refine ⟨by omega, ?_, fun k hk1 hk8 ↦ ?_⟩
  · rw [integralMap_point_two_eq, partialSum_eight, abs_sub_lt_iff]
    constructor <;> nlinarith
  · exact (by norm_num : (5 / 1000 : ℝ) ≤ 6 / 1000).trans (example_point_two_early_sep hk1 hk8)

/-- Joint intended-domain nonvacuity witness combining `IsMinThresholdMatch`,
`threshold_target_perturbation_triangle`, and `recovery_shift_le_one_of_separation` on the
Section 5.4 benchmark (`δ = 1 / 5`, `I* = 28 / 1000`, `ε = 5 / 1000`, `ΔI = 1 / 1000`, `N = 8`). -/
theorem nonvacuity_threshold_recovery :
    ∃ (δ Istar ε ΔI : ℝ) (N : ℕ),
      0 < δ ∧ 0 < ε ∧ |ΔI| < ε / 2 ∧
      IsMinThresholdMatch (integralMap δ) Istar ε N ∧
      |integralMap δ N - Istar| < ε / 2 ∧
      |(integralMap δ N + ΔI) - Istar| < ε ∧
      IsMinThresholdMatch (fun k ↦ integralMap δ k + ΔI) Istar ε N ∧
      (∀ k, 1 ≤ k → k + 1 < N → ε + |ΔI| ≤ |integralMap δ k - Istar|) := by
  obtain ⟨hlo, hhi⟩ := sqrt_two_mul_pi_bounds
  have hmatch := example_recovery_delta_point_two
  have hhalf : |integralMap (1 / 5) 8 - 28 / 1000| < (5 / 1000 : ℝ) / 2 := by
    rw [integralMap_point_two_eq, partialSum_eight, abs_sub_lt_iff]
    constructor <;> nlinarith
  have hpert : |(integralMap (1 / 5) 8 + 1 / 1000) - 28 / 1000| < 5 / 1000 :=
    threshold_target_perturbation_triangle hhalf (by norm_num)
  refine ⟨1 / 5, 28 / 1000, 5 / 1000, 1 / 1000, 8, by norm_num, by norm_num, by norm_num,
    hmatch, hhalf, hpert, ?_, ?_⟩
  · rw [isMinThresholdMatch_iff]
    refine ⟨by omega, hpert, fun k hk1 hk8 ↦ ?_⟩
    have hsep := example_point_two_early_sep hk1 hk8
    have htri : |integralMap (1 / 5) k - 28 / 1000| ≤
        |(integralMap (1 / 5) k + 1 / 1000) - 28 / 1000| + (1 / 1000 : ℝ) := by
      calc
        |integralMap (1 / 5) k - 28 / 1000|
            = |((integralMap (1 / 5) k + 1 / 1000) - 28 / 1000) + (-(1 / 1000 : ℝ))| := by
              ring_nf
        _ ≤ |(integralMap (1 / 5) k + 1 / 1000) - 28 / 1000| + |-(1 / 1000 : ℝ)| :=
          abs_add_le _ _
        _ = |(integralMap (1 / 5) k + 1 / 1000) - 28 / 1000| + (1 / 1000 : ℝ) := by norm_num
    linarith
  · intro k hk1 hk7
    have hsep := example_point_two_early_sep hk1 (by omega)
    have hΔabs : |(1 / 1000 : ℝ)| = 1 / 1000 := by norm_num
    linarith

end Papers.arxiv_2505_02259
