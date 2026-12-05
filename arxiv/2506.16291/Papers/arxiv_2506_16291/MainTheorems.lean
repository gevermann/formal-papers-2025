module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Carlos Gustavo Moreira, Zhichao
   Wang, Yiwei Zhang, "On fast Lyapunov spectra for Markov-Rényi maps", arXiv:2506.16291v1,
   https://arxiv.org/abs/2506.16291v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_16291.ClassicalLyapunovSpectrum
public import Papers.arxiv_2506_16291.ClassicalSpectrumDefs
public import Papers.arxiv_2506_16291.CodingDistribution
public import Papers.arxiv_2506_16291.Defs
public import Papers.arxiv_2506_16291.Examples
public import Papers.arxiv_2506_16291.FastSpectrum
public import Papers.arxiv_2506_16291.FastSpectrumZero
public import Papers.arxiv_2506_16291.LuczakSpectrum
public import Papers.arxiv_2506_16291.ScalingEnvelopes

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Main Theorems, Qualitative Comparison, and Concrete Instantiations

Assembly of the headline theorems of Fang–Moreira–Wang–Zhang (`arXiv:2506.16291v1`), qualitative
comparisons between the fast, upper fast, lower fast, and classical Lyapunov spectra, the explicit
`(b_ψ, B_ψ, β_ψ) = (3, 4, 5)` separating scaling function from Section 1.3, and concrete
instantiations on the Gauss map and Rényi map.

## Main declarations

* `MarkovRenyiMap.theorem_1_5_iommi_lyapunov_spectrum`: Theorem 1.5 (re-exported from
  `ClassicalLyapunovSpectrum`).
* `MarkovRenyiMap.theoremA_fast_lyapunov_spectrum`: Theorem A.
* `MarkovRenyiMap.theoremB_upper_lower_fast_lyapunov_spectrum`: Theorem B.
* `spectrumVal_strictAnti`, `spectrumVal_injective`, `smallBPsi_le_bigBPsi_le_betaPsi`:
  strict antitonicity of `c ↦ 1 / ((γ - 1) c + 1)` and ordering `b_ψ ≤ B_ψ ≤ β_ψ`.
* `MarkovRenyiMap.fastLyapunovSpectrum_le_lower_le_upper_le_lyapunovTop`,
  `MarkovRenyiMap.fastLyapunovSpectrum_discontinuous_at_zero`,
  `MarkovRenyiMap.fastLyapunovSpectrum_eq_top_iff`: discontinuity at `0` (under `IsFullInterval`),
  ordering against `L(∞) = 1 / γ`, and continuity at `∞` iff `β_ψ = B_ψ`.
* `factSum`, `oddFactSum`, `evenFactSum`, `fswScaling`, `fswScaling_blocks`,
  `fswScaling_isScalingFunction`, `smallBPsi_fswScaling`, `bigBPsi_fswScaling`,
  `betaPsi_fswScaling`, `MarkovRenyiMap.three_distinct_fast_spectra`:
  the explicit Section 1.3 scaling function with `b_ψ = 3`, `B_ψ = 4`, `β_ψ = 5` realizing strictly
  separated fast, lower fast, and upper fast Lyapunov spectra for every Markov-Rényi map.
* `gaussMap_lyapunovSpectrum_top`, `renyiMap_lyapunovSpectrum_top`,
  `gaussMap_eq_renyiMap_fastLyapunovSpectrum`,
  `gaussMap_eq_renyiMap_upperFastLyapunovSpectrum`,
  `gaussMap_eq_renyiMap_lowerFastLyapunovSpectrum`,
  `gauss_and_renyi_fswScaling_spectra`: concrete instantiations on the uniformly expanding Gauss
  map and parabolic Rényi map.

## Source correspondence

* Section 1.2 (`MR_FMWZ.tex`, L184–190), Theorem 1.5:
  `MarkovRenyiMap.theorem_1_5_iommi_lyapunov_spectrum` (in `ClassicalLyapunovSpectrum`).
* Section 1.3 (`MR_FMWZ.tex`, L275–289), Theorem A:
  `MarkovRenyiMap.theoremA_fast_lyapunov_spectrum`.
* Section 1.3 (`MR_FMWZ.tex`, L312–323), Theorem B:
  `MarkovRenyiMap.theoremB_upper_lower_fast_lyapunov_spectrum`.
* Section 1.3 (`MR_FMWZ.tex`, L326–343), spectrum comparisons and `(3, 4, 5)` example:
  `MarkovRenyiMap.fastLyapunovSpectrum_discontinuous_at_zero`,
  `MarkovRenyiMap.fastLyapunovSpectrum_eq_top_iff`, `fswScaling`,
  `MarkovRenyiMap.three_distinct_fast_spectra`.
* Section 1.2–1.3 (`MR_FMWZ.tex`, Gauss and Rényi examples):
  `gaussMap_lyapunovSpectrum_top`, `renyiMap_lyapunovSpectrum_top`,
  `gaussMap_eq_renyiMap_fastLyapunovSpectrum`,
  `gaussMap_eq_renyiMap_upperFastLyapunovSpectrum`,
  `gaussMap_eq_renyiMap_lowerFastLyapunovSpectrum`, `gauss_and_renyi_fswScaling_spectra`.

## Formalization notes

Part (i) (`α = 0`) of Theorems A and B requires `IsFullInterval` (`(0, 1) ⊆ I^*`, equivalently
`∑' n, |I_n| = 1`), and Equation (5) requires `- t log C` (`geometricPressure_ge_log_tsum_rpow`);
parts (ii) and (iii) of Theorems A and B hold unconditionally for every `MarkovRenyiMap`. See
`Papers/arxiv_2506_16291/README.md`, `tenthMap_refutes_case0` in `Examples.lean`, and
`gaussMap_refutes_PB` in `ClassicalLyapunovSpectrum.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2506_16291

open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

/-! ### Section 1: Main Theorems A and B -/

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

/-- **Theorem A** (`MR_FMWZ.tex` L275–289): complete characterization of the
fast Lyapunov spectrum `F_ψ(α) = dim_H J_ψ(α)` for a Markov-Rényi map `M` and scaling function `ψ`:
(i) under `IsFullInterval`, `J_ψ(0)` has Lebesgue measure `∑ |I_n|` and `F_ψ(0) = 1`;
(ii) for `0 < α < ∞`, `J_ψ(α)` is nonempty iff `ψ` is equivalent to a positive non-decreasing
function, in which case `F_ψ(α) = 1 / ((γ - 1) β_ψ + 1)`;
(iii) `F_ψ(∞) = 1 / ((γ - 1) B_ψ + 1)`. -/
theorem theoremA_fast_lyapunov_spectrum {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    (M.IsFullInterval →
      volume (M.fastLyapunovLevelSet ψ 0) = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) ∧
      M.fastLyapunovSpectrum ψ 0 = 1) ∧
    (∀ α : ℝ≥0∞, 0 < α → α < ⊤ →
      ((M.fastLyapunovLevelSet ψ α).Nonempty ↔
        ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
          (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv ψ φ) ∧
      ((M.fastLyapunovLevelSet ψ α).Nonempty →
        M.fastLyapunovSpectrum ψ α = spectrumVal M.γ (betaPsi ψ))) ∧
    M.fastLyapunovSpectrum ψ ⊤ = spectrumVal M.γ (bigBPsi ψ) := by
  refine ⟨fun hfull ↦ ⟨M.volume_fastLyapunovLevelSet_zero hfull hψ,
      M.fastLyapunovSpectrum_zero hfull hψ⟩, fun α hα0 hα_top ↦ ?_,
    M.fastLyapunovSpectrum_top hψ⟩
  refine ⟨M.nonempty_fastLyapunovLevelSet_iff hψ hα0 hα_top, fun hne ↦ ?_⟩
  exact M.fastLyapunovSpectrum_finite hψ hα0 hα_top
    ((M.nonempty_fastLyapunovLevelSet_iff hψ hα0 hα_top).mp hne)

/-- **Theorem B** (`MR_FMWZ.tex` L312–323): complete
characterization of the upper and lower fast Lyapunov spectra `overline{F}_ψ(α)` and
`underline{F}_ψ(α)` for a Markov-Rényi map `M` and scaling function `ψ`:
(i) under `IsFullInterval`, `overline{J}_ψ(0)` and `underline{J}_ψ(0)` both have Lebesgue measure
`∑ |I_n|` and `overline{F}_ψ(0) = underline{F}_ψ(0) = 1`;
(ii) for all `0 < α ≤ ∞`, `overline{F}_ψ(α) = 1 / ((γ - 1) b_ψ + 1)` and
`underline{F}_ψ(α) = 1 / ((γ - 1) B_ψ + 1)`. -/
theorem theoremB_upper_lower_fast_lyapunov_spectrum {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    (M.IsFullInterval →
      volume (M.upperFastLyapunovLevelSet ψ 0) = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) ∧
      volume (M.lowerFastLyapunovLevelSet ψ 0) = ∑' n : ℕ+, ENNReal.ofReal (M.r n - M.l n) ∧
      M.upperFastLyapunovSpectrum ψ 0 = 1 ∧
      M.lowerFastLyapunovSpectrum ψ 0 = 1) ∧
    (∀ α : ℝ≥0∞, 0 < α →
      M.upperFastLyapunovSpectrum ψ α = spectrumVal M.γ (smallBPsi ψ) ∧
      M.lowerFastLyapunovSpectrum ψ α = spectrumVal M.γ (bigBPsi ψ)) :=
  ⟨fun hfull ↦ ⟨M.volume_upperFastLyapunovLevelSet_zero hfull hψ,
      M.volume_lowerFastLyapunovLevelSet_zero hfull hψ,
      M.upperFastLyapunovSpectrum_zero hfull hψ,
      M.lowerFastLyapunovSpectrum_zero hfull hψ⟩,
    fun _ hα ↦ ⟨M.upperFastLyapunovSpectrum_pos hψ hα,
      M.lowerFastLyapunovSpectrum_pos hψ hα⟩⟩

end MarkovRenyiMap

/-! ### Section 2: Qualitative Spectrum Comparisons -/

/-- For `γ > 1`, the spectrum map `c ↦ 1 / ((γ - 1) c + 1)` is strictly antitone on `[0, ∞]`. -/
theorem spectrumVal_strictAnti {γ : ℝ} (hγ : 1 < γ) : StrictAnti (spectrumVal γ) := by
  intro a b hab
  rw [spectrumVal_def, spectrumVal_def]
  have hγ1_pos : ENNReal.ofReal (γ - 1) ≠ 0 := (ENNReal.ofReal_pos.mpr (sub_pos.mpr hγ)).ne'
  have hmul : ENNReal.ofReal (γ - 1) * a < ENNReal.ofReal (γ - 1) * b := by
    simpa only [mul_comm] using ENNReal.mul_lt_mul_left hγ1_pos ENNReal.ofReal_ne_top hab
  have hadd : ENNReal.ofReal (γ - 1) * a + 1 < ENNReal.ofReal (γ - 1) * b + 1 :=
    ENNReal.add_lt_add_right ENNReal.one_ne_top hmul
  exact ENNReal.inv_lt_inv.mpr hadd

/-- For `γ > 1`, `c ↦ spectrumVal γ c` is injective on `[0, ∞]`. -/
theorem spectrumVal_injective {γ : ℝ} (hγ : 1 < γ) : Function.Injective (spectrumVal γ) :=
  (spectrumVal_strictAnti hγ).injective

/-- Ordering `1 ≤ b_ψ ≤ B_ψ ≤ β_ψ` for every scaling function `ψ` (`MR_FMWZ.tex`, L331). -/
theorem smallBPsi_le_bigBPsi_le_betaPsi {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) :
    1 ≤ smallBPsi ψ ∧ smallBPsi ψ ≤ bigBPsi ψ ∧ bigBPsi ψ ≤ betaPsi ψ :=
  ⟨one_le_smallBPsi hψ, smallBPsi_le_bigBPsi ψ, bigBPsi_le_betaPsi hψ.1⟩

namespace MarkovRenyiMap

variable (M : MarkovRenyiMap)

/-- Ordering of all three fast Lyapunov spectra against `L(∞) = 1 / γ < 1` for `0 < α < ∞` when
`ψ` is equivalent to a positive non-decreasing function. -/
theorem fastLyapunovSpectrum_le_lower_le_upper_le_lyapunovTop {ψ : ℕ → ℝ}
    (hψ : IsScalingFunction ψ) {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤)
    (hmono_ex : ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv ψ φ) :
    M.fastLyapunovSpectrum ψ α ≤ M.lowerFastLyapunovSpectrum ψ α ∧
    M.lowerFastLyapunovSpectrum ψ α ≤ M.upperFastLyapunovSpectrum ψ α ∧
    M.upperFastLyapunovSpectrum ψ α ≤ M.lyapunovSpectrum ⊤ ∧
    M.lyapunovSpectrum ⊤ < 1 := by
  have hord := smallBPsi_le_bigBPsi_le_betaPsi hψ
  rw [M.fastLyapunovSpectrum_finite hψ hα0 hα_top hmono_ex,
    M.lowerFastLyapunovSpectrum_pos hψ hα0,
    M.upperFastLyapunovSpectrum_pos hψ hα0, M.lyapunovSpectrum_top, ← spectrumVal_one M.hγ]
  refine ⟨spectrumVal_antitone hord.2.2, spectrumVal_antitone hord.2.1,
    spectrumVal_antitone hord.1, ?_⟩
  rw [spectrumVal_one M.hγ, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    ((div_lt_one (zero_lt_one.trans M.hγ)).mpr M.hγ)

/-- Discontinuity at zero (`MR_FMWZ.tex`, L331): under `IsFullInterval`, all three fast Lyapunov
spectra equal `1` at `α = 0` and are strictly bounded by `1 / γ < 1` for every `0 < α ≤ ∞`. -/
theorem fastLyapunovSpectrum_discontinuous_at_zero (hfull : M.IsFullInterval)
    {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ) {α : ℝ≥0∞} (hα : 0 < α) :
    M.fastLyapunovSpectrum ψ α < M.fastLyapunovSpectrum ψ 0 ∧
    M.upperFastLyapunovSpectrum ψ α < M.upperFastLyapunovSpectrum ψ 0 ∧
    M.lowerFastLyapunovSpectrum ψ α < M.lowerFastLyapunovSpectrum ψ 0 := by
  have h1γ_lt1 : ENNReal.ofReal (1 / M.γ) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
      ((div_lt_one (zero_lt_one.trans M.hγ)).mpr M.hγ)
  have hupper_lt : M.upperFastLyapunovSpectrum ψ α < 1 := by
    rw [M.upperFastLyapunovSpectrum_pos hψ hα]
    exact (spectrumVal_antitone (one_le_smallBPsi hψ)).trans_lt
      (by rwa [spectrumVal_one M.hγ])
  have hlower_lt : M.lowerFastLyapunovSpectrum ψ α < 1 := by
    rw [M.lowerFastLyapunovSpectrum_pos hψ hα]
    exact (spectrumVal_antitone (one_le_bigBPsi hψ)).trans_lt
      (by rwa [spectrumVal_one M.hγ])
  have hfast_lt : M.fastLyapunovSpectrum ψ α < 1 := by
    have hsub : M.fastLyapunovLevelSet ψ α ⊆ M.upperFastLyapunovLevelSet ψ α :=
      fun _ hx ↦ ⟨hx.1, hx.2.limsup_eq⟩
    exact (dimH_mono hsub).trans_lt hupper_lt
  rw [M.fastLyapunovSpectrum_zero hfull hψ, M.upperFastLyapunovSpectrum_zero hfull hψ,
    M.lowerFastLyapunovSpectrum_zero hfull hψ]
  exact ⟨hfast_lt, hupper_lt, hlower_lt⟩

/-- Continuity at infinity criterion (`MR_FMWZ.tex`, L331): when `ψ` is equivalent to a positive
non-decreasing function, `F_ψ(α) = F_ψ(∞)` for `0 < α < ∞` iff `β_ψ = B_ψ`. -/
theorem fastLyapunovSpectrum_eq_top_iff {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    {α : ℝ≥0∞} (hα0 : 0 < α) (hα_top : α < ⊤)
    (hmono_ex : ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv ψ φ) :
    M.fastLyapunovSpectrum ψ α = M.fastLyapunovSpectrum ψ ⊤ ↔ betaPsi ψ = bigBPsi ψ := by
  rw [M.fastLyapunovSpectrum_finite hψ hα0 hα_top hmono_ex, M.fastLyapunovSpectrum_top hψ]
  exact (spectrumVal_injective M.hγ).eq_iff

end MarkovRenyiMap

/-! ### Section 3: Explicit Separating Scaling Function (`b_ψ = 3, B_ψ = 4, β_ψ = 5`) -/

/-- Partial factorial sum `n_k = 1! + 2! + ⋯ + k!` (`MR_FMWZ.tex`, L342). -/
def factSum (k : ℕ) : ℕ := ∑ i ∈ Finset.range k, Nat.factorial (i + 1)

/-- Sum of odd factorials `1! + 3! + ⋯ + (2k - 1)!`. -/
def oddFactSum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, Nat.factorial (2 * j + 1)

/-- Sum of even factorials `2! + 4! + ⋯ + (2k)!`. -/
def evenFactSum (k : ℕ) : ℕ := ∑ j ∈ Finset.range k, Nat.factorial (2 * j + 2)

lemma factSum_zero : factSum 0 = 0 := rfl

lemma factSum_succ (k : ℕ) : factSum (k + 1) = factSum k + Nat.factorial (k + 1) :=
  Finset.sum_range_succ _ k

lemma factSum_strictMono : StrictMono factSum :=
  strictMono_nat_of_lt_succ fun k ↦ by
    rw [factSum_succ]; exact Nat.lt_add_of_pos_right (Nat.factorial_pos _)

lemma oddFactSum_zero : oddFactSum 0 = 0 := rfl

lemma oddFactSum_succ (k : ℕ) : oddFactSum (k + 1) = oddFactSum k + Nat.factorial (2 * k + 1) :=
  Finset.sum_range_succ _ k

lemma evenFactSum_zero : evenFactSum 0 = 0 := rfl

lemma evenFactSum_succ (k : ℕ) : evenFactSum (k + 1) = evenFactSum k + Nat.factorial (2 * k + 2) :=
  Finset.sum_range_succ _ k

lemma oddFactSum_add_evenFactSum (k : ℕ) : oddFactSum k + evenFactSum k = factSum (2 * k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [oddFactSum_succ, evenFactSum_succ, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      factSum_succ, factSum_succ, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    omega

lemma oddFactSum_succ_add_evenFactSum (k : ℕ) :
    oddFactSum (k + 1) + evenFactSum k = factSum (2 * k + 1) := by
  rw [oddFactSum_succ, factSum_succ, ← oddFactSum_add_evenFactSum k]; omega

private lemma factSum_le_two_mul_factorial {m : ℕ} (hm : 1 ≤ m) :
    factSum m ≤ 2 * Nat.factorial m := by
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [factSum]
    | succ m =>
      have hih := ih (Nat.succ_pos m)
      rw [factSum_succ]
      have hfac : Nat.factorial (m + 2) = (m + 2) * Nat.factorial (m + 1) :=
        Nat.factorial_succ (m + 1)
      have h2 : 2 * Nat.factorial (m + 1) ≤ Nat.factorial (m + 2) := by
        rw [hfac]; exact Nat.mul_le_mul_right _ (by omega)
      have heq : Nat.factorial (m + 1 + 1) = Nat.factorial (m + 2) := rfl
      omega

private lemma oddFactSum_le_two_mul {k : ℕ} (hk : 1 ≤ k) :
    oddFactSum k ≤ 2 * Nat.factorial (2 * k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hle : oddFactSum (m + 1) ≤ factSum (2 * m + 1) := by
    rw [← oddFactSum_succ_add_evenFactSum m]; omega
  simpa only [show 2 * (m + 1) - 1 = 2 * m + 1 by omega] using
    hle.trans (factSum_le_two_mul_factorial (by omega))

private lemma evenFactSum_le_two_mul {k : ℕ} (hk : 1 ≤ k) :
    evenFactSum k ≤ 2 * Nat.factorial (2 * k) := by
  have hle : evenFactSum k ≤ factSum (2 * k) := by
    rw [← oddFactSum_add_evenFactSum k]; omega
  exact hle.trans (factSum_le_two_mul_factorial (by omega))

private lemma fact_ge_sq {k : ℕ} (hk : 2 ≤ k) : k * k ≤ Nat.factorial (2 * k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : Nat.factorial (2 * (m + 2) - 1) =
      (2 * m + 3) * ((2 * m + 2) * Nat.factorial (2 * m + 1)) := by
    rw [show 2 * (m + 2) - 1 = 2 * m + 3 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have hpos : 1 ≤ Nat.factorial (2 * m + 1) := Nat.factorial_pos _
  have hprod : (m + 2) * (m + 2) ≤ (2 * m + 3) * (2 * m + 2) := by nlinarith
  rw [h1, ← mul_assoc]
  exact hprod.trans (Nat.le_mul_of_pos_right _ hpos)

/-- Step multiplier `ψ(n + 1) / ψ(n)` for the Section 1.3 `[FSW]` separating scaling function. -/
noncomputable def fswStep (n : ℕ) : ℝ := by
  classical
  exact
    if n = 0 then 1
    else if n = 1 then 12
    else if ∃ k : ℕ, 1 ≤ k ∧ n = factSum (2 * k) then 5
    else if ∃ k : ℕ, factSum (2 * k + 1) ≤ n ∧ n < factSum (2 * k + 2) then 4
    else 3

/-- The explicit scaling function of Section 1.3 (`MR_FMWZ.tex`, L332–342, after Fang–Shang–Wu)
with `b_ψ = 3`, `B_ψ = 4`, and `β_ψ = 5`. -/
noncomputable def fswScaling : ℕ → ℝ
  | 0 => 1
  | n + 1 => fswStep n * fswScaling n

lemma fswScaling_one : fswScaling 1 = 1 := by
  simp [fswScaling, fswStep]

private lemma fswStep_at_one : fswStep 1 = 12 := by
  simp [fswStep]

private lemma fswStep_at_even_end {k : ℕ} (hk : 1 ≤ k) :
    fswStep (factSum (2 * k)) = 5 := by
  have hgt1 : 1 < factSum (2 * k) := by
    have h1 : factSum 1 < factSum (2 * k) := factSum_strictMono (by omega)
    have : factSum 1 = 1 := by simp [factSum]
    omega
  have h0 : factSum (2 * k) ≠ 0 := by omega
  have h1 : factSum (2 * k) ≠ 1 := by omega
  have hex : ∃ j : ℕ, 1 ≤ j ∧ factSum (2 * k) = factSum (2 * j) := ⟨k, hk, rfl⟩
  simp [fswStep, h0, h1, hex]

private lemma fswStep_in_even_block {k n : ℕ} (hk : 1 ≤ k) (h1 : factSum (2 * k - 1) ≤ n)
    (h2 : n < factSum (2 * k)) (hn2 : 2 ≤ n) : fswStep n = 4 := by
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  have hnot_even : ¬ ∃ j : ℕ, 1 ≤ j ∧ n = factSum (2 * j) := by
    rintro ⟨j, _, rfl⟩
    have hlt : 2 * j < 2 * k := factSum_strictMono.lt_iff_lt.mp h2
    have hge : 2 * k - 1 ≤ 2 * j := factSum_strictMono.le_iff_le.mp h1
    omega
  have hex : ∃ j : ℕ, factSum (2 * j + 1) ≤ n ∧ n < factSum (2 * j + 2) :=
    ⟨k - 1, by simpa only [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] using h1,
      by simpa only [show 2 * (k - 1) + 2 = 2 * k by omega] using h2⟩
  simp [fswStep, hne0, hne1, hnot_even, hex]

private lemma fswStep_in_odd_block {k n : ℕ} (h1 : factSum (2 * k) < n)
    (h2 : n < factSum (2 * k + 1)) : fswStep n = 3 := by
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by
    cases k with
    | zero =>
      have h0 : factSum 0 = 0 := rfl
      have h1' : factSum (2 * 0 + 1) = 1 := by simp [factSum]
      omega
    | succ k =>
      have : factSum 1 < factSum (2 * (k + 1)) := factSum_strictMono (by omega)
      have : factSum 1 = 1 := by simp [factSum]
      omega
  have hnot_even : ¬ ∃ j : ℕ, 1 ≤ j ∧ n = factSum (2 * j) := by
    rintro ⟨j, _, rfl⟩
    have hlt : 2 * j < 2 * k + 1 := factSum_strictMono.lt_iff_lt.mp h2
    have hgt : 2 * k < 2 * j := factSum_strictMono.lt_iff_lt.mp h1
    omega
  have hnot_4 : ¬ ∃ j : ℕ, factSum (2 * j + 1) ≤ n ∧ n < factSum (2 * j + 2) := by
    rintro ⟨j, hj1, hj2⟩
    have hlt : 2 * j + 1 < 2 * k + 1 := factSum_strictMono.lt_iff_lt.mp (lt_of_le_of_lt hj1 h2)
    have hgt : 2 * k < 2 * j + 2 := factSum_strictMono.lt_iff_lt.mp (lt_trans h1 hj2)
    omega
  simp [fswStep, hne0, hne1, hnot_even, hnot_4]

private lemma fswStep_bounds {n : ℕ} (hn : 2 ≤ n) : 3 ≤ fswStep n ∧ fswStep n ≤ 5 := by
  have hne0 : n ≠ 0 := by omega
  have hne1 : n ≠ 1 := by omega
  simp only [fswStep, hne0, hne1, ↓reduceIte]
  split_ifs <;> norm_num

private lemma fswStep_ge_three {n : ℕ} (hn : 1 ≤ n) : 3 ≤ fswStep n := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [fswStep_at_one]; norm_num
  · exact (fswStep_bounds hlt).1

/-- Closed-form formula on both blocks of `fswScaling` matching `MR_FMWZ.tex` L334–340 verbatim. -/
theorem fswScaling_blocks (n : ℕ) :
    (∀ k : ℕ, 1 ≤ k → factSum (2 * k - 1) < n → n ≤ factSum (2 * k) →
      fswScaling n = (5 / 3 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (n - oddFactSum k) *
        (3 : ℝ) ^ oddFactSum k) ∧
    (∀ k : ℕ, 1 ≤ k → factSum (2 * k) < n → n ≤ factSum (2 * k + 1) →
      fswScaling n = (5 / 3 : ℝ) ^ k * (4 : ℝ) ^ evenFactSum k *
        (3 : ℝ) ^ (n - evenFactSum k)) := by
  induction n with
  | zero =>
    refine ⟨fun k hk h _ ↦ by omega, fun k hk h _ ↦ by omega⟩
  | succ m ih =>
    constructor
    · intro k hk hlo hhi
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlo) with hstart | hmid
      · cases k with
        | zero => omega
        | succ k' =>
          cases k' with
          | zero =>
            have hm1 : m = 1 := by
              have : factSum (2 * (0 + 1) - 1) = 1 := by simp [factSum]
              omega
            subst hm1
            simp [fswScaling, fswStep, oddFactSum]
            norm_num
          | succ k'' =>
            set j := k'' + 1
            have hidx : factSum (2 * (j + 1) - 1) = factSum (2 * j + 1) :=
              congrArg factSum (by omega)
            have hm_eq : m = factSum (2 * j + 1) := by omega
            have hih := ih.2 j (by omega)
              (hm_eq ▸ factSum_strictMono (by omega : 2 * j < 2 * j + 1)) (hm_eq ▸ le_rfl)
            have hm2 : 2 ≤ m := by
              have : factSum 1 < factSum (2 * j + 1) := factSum_strictMono (by omega)
              have : factSum 1 = 1 := by simp [factSum]
              omega
            have hstep : fswStep m = 4 := fswStep_in_even_block (k := j + 1) (by omega)
              (by omega) (by omega) hm2
            have hsum := oddFactSum_succ_add_evenFactSum j
            have hsub1 : m - evenFactSum j = oddFactSum (j + 1) := by omega
            have hsub2 : m + 1 - oddFactSum (j + 1) = evenFactSum j + 1 := by omega
            rw [fswScaling, hstep, hih, hsub1, hsub2, pow_succ']
            simp only [Nat.add_sub_cancel]; ring
      · have hm2 : 2 ≤ m := by
          have : factSum 1 ≤ factSum (2 * k - 1) := factSum_strictMono.monotone (by omega)
          have : factSum 1 = 1 := by simp [factSum]
          omega
        have hih := ih.1 k hk hmid (by omega)
        have hstep : fswStep m = 4 := fswStep_in_even_block hk (by omega) (by omega) hm2
        have hle_odd : oddFactSum k ≤ m := by
          have h1 : oddFactSum k ≤ factSum (2 * k - 1) := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
            rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, ← oddFactSum_succ_add_evenFactSum j]
            omega
          omega
        have hsub : m + 1 - oddFactSum k = m - oddFactSum k + 1 := by omega
        rw [fswScaling, hstep, hih, hsub, pow_succ']; ring
    · intro k hk hlo hhi
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hlo) with hstart | hmid
      · have hm_eq : m = factSum (2 * k) := hstart.symm
        have hih := ih.1 k hk (hm_eq ▸ factSum_strictMono (by omega : 2 * k - 1 < 2 * k))
          (hm_eq ▸ le_rfl)
        have hstep : fswStep m = 5 := hm_eq ▸ fswStep_at_even_end hk
        have hsum := oddFactSum_add_evenFactSum k
        have hsub1 : m - oddFactSum k = evenFactSum k := by omega
        have hsub2 : m + 1 - evenFactSum k = oddFactSum k + 1 := by omega
        have h53 : (5 / 3 : ℝ) ^ k = (5 / 3 : ℝ) * (5 / 3 : ℝ) ^ (k - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hk]
        rw [fswScaling, hstep, hih, hsub1, hsub2, pow_succ', h53]; ring
      · have hih := ih.2 k hk hmid (by omega)
        have hstep : fswStep m = 3 := fswStep_in_odd_block hmid (by omega)
        have hle_even : evenFactSum k ≤ m := by
          have h1 : evenFactSum k ≤ factSum (2 * k) := by
            rw [← oddFactSum_add_evenFactSum k]; omega
          omega
        have hsub : m + 1 - evenFactSum k = m - evenFactSum k + 1 := by omega
        rw [fswScaling, hstep, hih, hsub, pow_succ']; ring

/-- Positivity of `fswScaling n` for all `n`. -/
lemma fswScaling_pos (n : ℕ) : 0 < fswScaling n := by
  induction n with
  | zero => simp [fswScaling]
  | succ n ih =>
    rw [fswScaling]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [fswStep, fswScaling]
    · exact mul_pos (by linarith [fswStep_ge_three (Nat.one_le_iff_ne_zero.mpr hn)]) ih

/-- Exponential lower bound `3^(n - 1) ≤ fswScaling n` for all `n ≥ 1`. -/
lemma three_pow_le_fswScaling {n : ℕ} (hn : 1 ≤ n) : (3 : ℝ) ^ (n - 1) ≤ fswScaling n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp [fswScaling_one]
  | succ m ih =>
    rw [show m + 1 + 1 - 1 = m + 1 by omega, pow_succ', fswScaling]
    exact mul_le_mul (fswStep_ge_three (by omega)) (by simpa using ih) (by positivity)
      (by linarith [fswStep_ge_three (n := m + 1) (by omega)])

/-- `fswScaling` is non-decreasing on `n ≥ 1`. -/
theorem fswScaling_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : fswScaling m ≤ fswScaling n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    rw [fswScaling]
    have hge : 1 ≤ fswStep k := by linarith [fswStep_ge_three (hm.trans hmk)]
    exact ih.trans (le_mul_of_one_le_left (fswScaling_pos k).le hge)

/-- `fswScaling` is a valid scaling function (`IsScalingFunction fswScaling`). -/
theorem fswScaling_isScalingFunction : IsScalingFunction fswScaling := by
  refine ⟨fun n _ ↦ fswScaling_pos n, ?_⟩
  have hpow : Tendsto (fun n : ℕ ↦ (3 : ℝ) ^ n / (n : ℝ)) atTop atTop := by
    have h0 := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 3)
    have hpos : ∀ᶠ n : ℕ in atTop, (0 : ℝ) < (n : ℝ) / (3 : ℝ) ^ n := by
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact div_pos (Nat.cast_pos.mpr hn) (by positivity)
    have h1 := Filter.Tendsto.inv_tendsto_nhdsGT_zero
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        _ (by simpa only [pow_one] using h0) hpos)
    exact h1.congr fun n ↦ by simp [inv_div]
  refine tendsto_atTop_mono' atTop ?_ (hpow.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 3))
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hle := three_pow_le_fswScaling hn
  have hpow_eq : (1 / 3 : ℝ) * ((3 : ℝ) ^ n / (n : ℝ)) = (3 : ℝ) ^ (n - 1) / (n : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [pow_succ']; simp only [Nat.add_sub_cancel]; ring
  rw [hpow_eq]
  exact div_le_div_of_nonneg_right hle (Nat.cast_nonneg n)

/-- Growth ratio constant `β_ψ = 5` for `fswScaling`. -/
theorem betaPsi_fswScaling : betaPsi fswScaling = 5 := by
  rw [betaPsi_def]
  have hratio : ∀ n : ℕ, fswScaling (n + 1) / fswScaling n = fswStep n := fun n ↦ by
    rw [fswScaling, mul_div_cancel_right₀ _ (fswScaling_pos n).ne']
  refine le_antisymm ?_ ?_
  · refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [hratio n]
    simpa only [show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num] using
      ENNReal.ofReal_le_ofReal (fswStep_bounds hn).2
  · refine le_limsup_of_frequently_le ?_ (by isBoundedDefault)
    rw [Filter.frequently_atTop]
    intro N
    refine ⟨factSum (2 * (N + 1)), ?_, ?_⟩
    · have : 2 * (N + 1) ≤ factSum (2 * (N + 1)) := factSum_strictMono.id_le (2 * (N + 1))
      omega
    · rw [hratio, fswStep_at_even_end (Nat.succ_pos N)]; norm_num

private lemma fswScaling_global_bounds {n : ℕ} (hn : 2 ≤ n) :
    ∃ k : ℕ, 1 ≤ k ∧ factSum (2 * k - 1) < n ∧ n ≤ factSum (2 * k + 1) ∧
      (3 : ℝ) ^ n ≤ fswScaling n ∧ fswScaling n ≤ (5 / 3 : ℝ) ^ k * (4 : ℝ) ^ n := by
  have hex : ∃ k : ℕ, 1 ≤ k ∧ n ≤ factSum (2 * k + 1) :=
    ⟨n, by omega, (by omega : n ≤ 2 * n + 1).trans (factSum_strictMono.id_le (2 * n + 1))⟩
  classical
  let k := Nat.find hex
  have hk_spec := Nat.find_spec hex
  have hk1 : 1 ≤ k := hk_spec.1
  have hhi : n ≤ factSum (2 * k + 1) := hk_spec.2
  have hlo : factSum (2 * k - 1) < n := by
    rcases eq_or_lt_of_le hk1 with hkeq | hkgt
    · rw [← hkeq]; simp [factSum]; omega
    · have hmin := Nat.find_min hex (show k - 1 < k by omega)
      have h1 : 1 ≤ k - 1 := by omega
      have hnot : ¬ n ≤ factSum (2 * (k - 1) + 1) := fun h ↦ hmin ⟨h1, h⟩
      rw [show 2 * (k - 1) + 1 = 2 * k - 1 by omega] at hnot; omega
  refine ⟨k, hk1, hlo, hhi, ?_⟩
  by_cases hmid : n ≤ factSum (2 * k)
  · rw [(fswScaling_blocks n).1 k hk1 hlo hmid]
    have hle_odd : oddFactSum k ≤ n := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le' hk1
      have h1 : oddFactSum (j + 1) ≤ factSum (2 * j + 1) := by
        rw [← oddFactSum_succ_add_evenFactSum j]; omega
      have h2 : factSum (2 * j + 1) < n := by
        rw [hj, show 2 * (j + 1) - 1 = 2 * j + 1 by omega] at hlo; exact hlo
      rw [hj]; omega
    constructor
    · have h53 : (1 : ℝ) ≤ (5 / 3 : ℝ) ^ (k - 1) := one_le_pow₀ (by norm_num)
      have h34 : (3 : ℝ) ^ (n - oddFactSum k) ≤ (4 : ℝ) ^ (n - oddFactSum k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc (3 : ℝ) ^ n = 1 * (3 : ℝ) ^ (n - oddFactSum k) * (3 : ℝ) ^ oddFactSum k := by
            rw [one_mul, ← pow_add, Nat.sub_add_cancel hle_odd]
        _ ≤ (5 / 3 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (n - oddFactSum k) * (3 : ℝ) ^ oddFactSum k :=
            mul_le_mul_of_nonneg_right (mul_le_mul h53 h34 (by positivity) (by positivity))
              (by positivity)
    · have h53 : (5 / 3 : ℝ) ^ (k - 1) ≤ (5 / 3 : ℝ) ^ k :=
        pow_le_pow_right₀ (by norm_num) (Nat.sub_le k 1)
      have h34 : (3 : ℝ) ^ oddFactSum k ≤ (4 : ℝ) ^ oddFactSum k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc (5 / 3 : ℝ) ^ (k - 1) * (4 : ℝ) ^ (n - oddFactSum k) * (3 : ℝ) ^ oddFactSum k
        _ ≤ (5 / 3 : ℝ) ^ k * (4 : ℝ) ^ (n - oddFactSum k) * (4 : ℝ) ^ oddFactSum k :=
            mul_le_mul (mul_le_mul_of_nonneg_right h53 (by positivity)) h34
              (by positivity) (by positivity)
        _ = (5 / 3 : ℝ) ^ k * (4 : ℝ) ^ n := by
            rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hle_odd]
  · have hgt : factSum (2 * k) < n := not_le.mp hmid
    rw [(fswScaling_blocks n).2 k hk1 hgt hhi]
    have hle_even : evenFactSum k ≤ n := by
      have : evenFactSum k ≤ factSum (2 * k) := by rw [← oddFactSum_add_evenFactSum k]; omega
      omega
    constructor
    · have h53 : (1 : ℝ) ≤ (5 / 3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have h34 : (3 : ℝ) ^ evenFactSum k ≤ (4 : ℝ) ^ evenFactSum k :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc (3 : ℝ) ^ n = 1 * (3 : ℝ) ^ evenFactSum k * (3 : ℝ) ^ (n - evenFactSum k) := by
            rw [one_mul, ← pow_add, Nat.add_sub_of_le hle_even]
        _ ≤ (5 / 3 : ℝ) ^ k * (4 : ℝ) ^ evenFactSum k * (3 : ℝ) ^ (n - evenFactSum k) :=
            mul_le_mul_of_nonneg_right (mul_le_mul h53 h34 (by positivity) (by positivity))
              (by positivity)
    · have h34 : (3 : ℝ) ^ (n - evenFactSum k) ≤ (4 : ℝ) ^ (n - evenFactSum k) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      calc (5 / 3 : ℝ) ^ k * (4 : ℝ) ^ evenFactSum k * (3 : ℝ) ^ (n - evenFactSum k)
        _ ≤ (5 / 3 : ℝ) ^ k * (4 : ℝ) ^ evenFactSum k * (4 : ℝ) ^ (n - evenFactSum k) :=
            mul_le_mul_of_nonneg_left h34 (by positivity)
        _ = (5 / 3 : ℝ) ^ k * (4 : ℝ) ^ n := by
            rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hle_even]

private lemma tendsto_rpow_const_of_tendsto_zero {a : ℝ} (ha : 0 < a) {u : ℕ → ℝ}
    (hu : Tendsto u atTop (𝓝 0)) : Tendsto (fun n : ℕ ↦ a ^ u n) atTop (𝓝 1) := by
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow ha.ne').tendsto.comp hu

private lemma rpow_inv_nat_mul_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    (a * b ^ n) ^ ((n : ℝ)⁻¹) = a ^ ((n : ℝ)⁻¹) * b := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Real.mul_rpow ha (pow_nonneg hb n), ← Real.rpow_natCast b n,
    Real.rpow_rpow_inv hb hn_ne]

private lemma liminf_le_of_subseq_tendsto {u : ℕ → ℝ≥0∞} {idx : ℕ → ℕ} {L : ℝ≥0∞}
    (hidx : Tendsto idx atTop atTop) (hu : Tendsto (fun k ↦ u (idx k)) atTop (𝓝 L)) :
    liminf u atTop ≤ L :=
  le_of_forall_gt_imp_ge_of_dense fun x hx ↦
    liminf_le_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ by
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hidx.eventually (eventually_ge_atTop N))
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hu.eventually (gt_mem_nhds hx))
      exact ⟨idx (max K₁ K₂), hK₁ _ (le_max_left _ _), (hK₂ _ (le_max_right _ _)).le⟩)
      (by isBoundedDefault)

private lemma le_limsup_of_subseq_ge_tendsto {u : ℕ → ℝ≥0∞} {idx : ℕ → ℕ} {v : ℕ → ℝ≥0∞}
    {L : ℝ≥0∞} (hidx : Tendsto idx atTop atTop) (hv : Tendsto v atTop (𝓝 L))
    (hle : ∀ k : ℕ, v k ≤ u (idx k)) :
    L ≤ limsup u atTop :=
  le_of_forall_lt_imp_le_of_dense fun x hx ↦
    le_limsup_of_frequently_le (Filter.frequently_atTop.mpr fun N ↦ by
      obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hidx.eventually (eventually_ge_atTop N))
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hv.eventually (lt_mem_nhds hx))
      exact ⟨idx (max K₁ K₂), hK₁ _ (le_max_left _ _),
        (hK₂ _ (le_max_right _ _)).le.trans (hle _)⟩)
      (by isBoundedDefault)

/-- Lower root growth constant `b_ψ = 3` for `fswScaling`. -/
theorem smallBPsi_fswScaling : smallBPsi fswScaling = 3 := by
  rw [smallBPsi_def]
  refine le_antisymm ?_ ?_
  · have hsub : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((fswScaling (factSum (2 * k + 1))) ^
          (((factSum (2 * k + 1) : ℕ) : ℝ)⁻¹))) atTop (𝓝 (ENNReal.ofReal 3)) := by
      have hreal : Tendsto (fun k : ℕ ↦
          (fswScaling (factSum (2 * k + 1))) ^ (((factSum (2 * k + 1) : ℕ) : ℝ)⁻¹))
          atTop (𝓝 3) := by
        have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
          simpa only [Function.comp_def, one_div] using
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hhi_tend : Tendsto (fun k : ℕ ↦
            (5 / 3 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) * (4 / 3 : ℝ) ^ ((2 : ℝ) / ((k : ℝ) + 1)) * 3)
            atTop (𝓝 3) := by
          have h1 := tendsto_rpow_const_of_tendsto_zero (by norm_num : (0 : ℝ) < 5 / 3) hinv
          have h2 := tendsto_rpow_const_of_tendsto_zero (by norm_num : (0 : ℝ) < 4 / 3)
            (by simpa only [mul_zero, mul_one_div] using hinv.const_mul (2 : ℝ))
          simpa only [one_mul] using ((h1.mul h2).mul_const (3 : ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi_tend ?_ ?_
        · filter_upwards [eventually_ge_atTop 1] with k hk
          set N := factSum (2 * k + 1)
          have hN2 : 2 ≤ N := by
            have : factSum 1 < N := factSum_strictMono (by omega)
            have : factSum 1 = 1 := by simp [factSum]
            omega
          obtain ⟨_, _, _, _, h3, _⟩ := fswScaling_global_bounds hN2
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          calc (3 : ℝ) = ((3 : ℝ) ^ N) ^ ((N : ℝ)⁻¹) := by
                rw [← Real.rpow_natCast, Real.rpow_rpow_inv (by norm_num) hN_ne]
            _ ≤ (fswScaling N) ^ ((N : ℝ)⁻¹) :=
                Real.rpow_le_rpow (by positivity) h3 (by positivity)
        · filter_upwards [eventually_ge_atTop 2] with k hk
          set N := factSum (2 * k + 1)
          have hN_pos : 1 ≤ N := by
            have : 2 * k + 1 ≤ N := factSum_strictMono.id_le (2 * k + 1); omega
          have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
          have heq := (fswScaling_blocks N).2 k (by omega)
            (factSum_strictMono (by omega : 2 * k < 2 * k + 1)) le_rfl
          have hle_even : evenFactSum k ≤ N := by
            dsimp only [N]; rw [← oddFactSum_succ_add_evenFactSum k]; omega
          have hrew : fswScaling N =
              ((5 / 3 : ℝ) ^ k * (4 / 3 : ℝ) ^ evenFactSum k) * (3 : ℝ) ^ N := by
            rw [heq, show (3 : ℝ) ^ N = (3 : ℝ) ^ evenFactSum k * (3 : ℝ) ^ (N - evenFactSum k)
              by rw [← pow_add, Nat.add_sub_of_le hle_even]]
            rw [div_pow (4 : ℝ) 3 (evenFactSum k)]
            field_simp [(by positivity : (3 : ℝ) ^ evenFactSum k ≠ 0)]
          rw [hrew, rpow_inv_nat_mul_pow (by positivity) (by norm_num) hN_pos,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast (5 / 3 : ℝ),
            ← Real.rpow_natCast (4 / 3 : ℝ), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_mul (by norm_num)]
          have hfac_le : Nat.factorial (2 * k + 1) ≤ N := by
            dsimp only [N]; rw [factSum_succ]; omega
          have hk_le : (k : ℝ) * (N : ℝ)⁻¹ ≤ 1 / ((k : ℝ) + 1) := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ hN_posR (by positivity)]
            have hsq : k * (k + 1) ≤ Nat.factorial (2 * k + 1) := by
              have h1 := fact_ge_sq (k := k + 1) (by omega)
              rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega] at h1
              exact (Nat.mul_le_mul_right (k + 1) (Nat.le_succ k)).trans h1
            have : k * (k + 1) ≤ N := hsq.trans hfac_le
            have : (k : ℝ) * ((k : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast this
            linarith
          have heven_le : (evenFactSum k : ℝ) * (N : ℝ)⁻¹ ≤ 2 / ((k : ℝ) + 1) := by
            rw [← div_eq_mul_inv, div_le_div_iff₀ hN_posR (by positivity)]
            have h1 := evenFactSum_le_two_mul (k := k) (by omega)
            have h3 : Nat.factorial (2 * k + 1) = (2 * k + 1) * Nat.factorial (2 * k) :=
              Nat.factorial_succ (2 * k)
            have h4 : evenFactSum k * (k + 1) ≤ 2 * N := by
              have : 2 * Nat.factorial (2 * k) * (k + 1) ≤
                  2 * ((2 * k + 1) * Nat.factorial (2 * k)) := by
                have : (k + 1) ≤ 2 * k + 1 := by omega
                nlinarith
              nlinarith
            exact_mod_cast h4
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_le)
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) heven_le)
              (by positivity) (by positivity)) (by norm_num)
      exact (ENNReal.continuous_ofReal.tendsto 3).comp hreal
    have hcomp : Filter.Tendsto (fun k : ℕ ↦ factSum (2 * k + 1)) atTop atTop :=
      factSum_strictMono.tendsto_atTop.comp
        (StrictMono.tendsto_atTop fun _ _ h ↦ by omega)
    simpa only [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num] using
      liminf_le_of_subseq_tendsto hcomp hsub
  · refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨_, _, _, _, h3, _⟩ := fswScaling_global_bounds hn
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hle : (3 : ℝ) ≤ (fswScaling n) ^ ((n : ℝ)⁻¹) := by
      calc (3 : ℝ) = ((3 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) := by
            rw [← Real.rpow_natCast, Real.rpow_rpow_inv (by norm_num) hn_ne]
        _ ≤ (fswScaling n) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) h3 (by positivity)
    simpa only [show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num] using ENNReal.ofReal_le_ofReal hle

/-- Upper root growth constant `B_ψ = 4` for `fswScaling`. -/
theorem bigBPsi_fswScaling : bigBPsi fswScaling = 4 := by
  rw [bigBPsi_def]
  refine le_antisymm ?_ ?_
  · refine le_of_forall_gt_imp_ge_of_dense fun x hx ↦ ?_
    rcases eq_or_ne x ⊤ with rfl | hx_top
    · exact le_top
    have hx4 : (4 : ℝ) < x.toReal := by
      have : ENNReal.ofReal 4 < ENNReal.ofReal x.toReal := by
        rw [ENNReal.ofReal_toReal hx_top]; simpa using hx
      exact (ENNReal.ofReal_lt_ofReal_iff (ENNReal.toReal_pos
        (lt_of_le_of_lt zero_le hx).ne' hx_top)).mp this
    have htend : Tendsto (fun m : ℕ ↦ (5 / 3 : ℝ) ^ ((1 : ℝ) / ((m : ℝ) + 1)) * 4)
        atTop (𝓝 4) := by
      have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [one_mul] using
        (tendsto_rpow_const_of_tendsto_zero (by norm_num : (0 : ℝ) < 5 / 3) hinv).mul_const (4 : ℝ)
    obtain ⟨M, hM⟩ := eventually_atTop.mp (htend.eventually (gt_mem_nhds hx4))
    set K := max M 2
    have hK_lt : (5 / 3 : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) * 4 < x.toReal :=
      hM K (le_max_left M 2)
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_ge_atTop (max (factSum (2 * (K + 1) + 1)) 2)] with n hn
    have hn2 : 2 ≤ n := (le_max_right _ _).trans hn
    obtain ⟨k, hk1, hlo, hhi, _, h4⟩ := fswScaling_global_bounds hn2
    have hk_gt : K + 1 ≤ k := by
      have hle_n : factSum (2 * (K + 1) + 1) ≤ factSum (2 * k + 1) :=
        ((le_max_left _ _).trans hn).trans hhi
      have := factSum_strictMono.le_iff_le.mp hle_n; omega
    have hk_div : (k : ℝ) * (n : ℝ)⁻¹ ≤ 1 / ((K : ℝ) + 1) := by
      have hn_posR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [← div_eq_mul_inv, div_le_div_iff₀ hn_posR (by positivity)]
      have hfac_le : Nat.factorial (2 * k - 1) ≤ factSum (2 * k - 1) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk1
        rw [show 2 * (j + 1) - 1 = 2 * j + 1 by omega, factSum_succ]; omega
      have hsq := fact_ge_sq (k := k) (by omega)
      have hkn : k * (K + 1) ≤ n := by
        have : k * (K + 1) ≤ k * k := Nat.mul_le_mul_left k hk_gt
        omega
      have : (k : ℝ) * ((K : ℝ) + 1) ≤ (n : ℝ) := by exact_mod_cast hkn
      linarith
    have hrpow_le : (fswScaling n) ^ ((n : ℝ)⁻¹) ≤ x.toReal := by
      calc (fswScaling n) ^ ((n : ℝ)⁻¹)
        _ ≤ ((5 / 3 : ℝ) ^ k * (4 : ℝ) ^ n) ^ ((n : ℝ)⁻¹) :=
            Real.rpow_le_rpow (fswScaling_pos n).le h4 (by positivity)
        _ = (5 / 3 : ℝ) ^ ((k : ℝ) * (n : ℝ)⁻¹) * 4 := by
            rw [rpow_inv_nat_mul_pow (by positivity) (by norm_num) (by omega),
              ← Real.rpow_natCast (5 / 3 : ℝ), ← Real.rpow_mul (by norm_num)]
        _ ≤ (5 / 3 : ℝ) ^ ((1 : ℝ) / ((K : ℝ) + 1)) * 4 :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hk_div) (by norm_num)
        _ ≤ x.toReal := hK_lt.le
    exact (ENNReal.ofReal_le_ofReal hrpow_le).trans_eq (ENNReal.ofReal_toReal hx_top)
  · have hsub : Tendsto (fun k : ℕ ↦
        ENNReal.ofReal ((3 / 4 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) * 4))
        atTop (𝓝 (ENNReal.ofReal 4)) := by
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, one_div] using
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact (ENNReal.continuous_ofReal.tendsto 4).comp (by
        simpa only [one_mul] using
          (tendsto_rpow_const_of_tendsto_zero (by norm_num : (0 : ℝ) < 3 / 4) hinv).mul_const
            (4 : ℝ))
    have hcomp : Filter.Tendsto (fun k : ℕ ↦ factSum (2 * (k + 1))) atTop atTop :=
      factSum_strictMono.tendsto_atTop.comp (StrictMono.tendsto_atTop fun _ _ h ↦ by omega)
    have hge_sub : ∀ k : ℕ,
        ENNReal.ofReal ((3 / 4 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) * 4) ≤
          ENNReal.ofReal ((fswScaling (factSum (2 * (k + 1)))) ^
            (((factSum (2 * (k + 1)) : ℕ) : ℝ)⁻¹)) := fun k ↦ by
      refine ENNReal.ofReal_le_ofReal ?_
      set j := k + 1
      set N := factSum (2 * j)
      have hN_pos : 1 ≤ N := by
        have : 2 * j ≤ N := factSum_strictMono.id_le (2 * j); omega
      have hN_posR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have heq := (fswScaling_blocks N).1 j (by omega)
        (factSum_strictMono (by omega : 2 * j - 1 < 2 * j)) le_rfl
      have hle_odd : oddFactSum j ≤ N := by
        dsimp only [N]; rw [← oddFactSum_add_evenFactSum j]; omega
      have hge1 : (3 / 4 : ℝ) ^ oddFactSum j * (4 : ℝ) ^ N ≤ fswScaling N := by
        rw [heq, show (4 : ℝ) ^ N = (4 : ℝ) ^ (N - oddFactSum j) * (4 : ℝ) ^ oddFactSum j
          by rw [← pow_add, Nat.sub_add_cancel hle_odd]]
        rw [div_pow (3 : ℝ) 4 (oddFactSum j)]
        have h53 : (1 : ℝ) ≤ (5 / 3 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
        have hsimp : (3 : ℝ) ^ oddFactSum j / (4 : ℝ) ^ oddFactSum j *
            ((4 : ℝ) ^ (N - oddFactSum j) * (4 : ℝ) ^ oddFactSum j) =
            1 * (4 : ℝ) ^ (N - oddFactSum j) * (3 : ℝ) ^ oddFactSum j := by
          field_simp [(by positivity : (4 : ℝ) ^ oddFactSum j ≠ 0)]
        rw [hsimp]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h53 (by positivity))
          (by positivity)
      have hodd_div : (oddFactSum j : ℝ) * (N : ℝ)⁻¹ ≤ 1 / ((k : ℝ) + 1) := by
        rw [← div_eq_mul_inv, div_le_div_iff₀ hN_posR (by positivity)]
        have h1 := oddFactSum_le_two_mul (k := j) (by omega)
        have h2 : Nat.factorial (2 * j) ≤ N := by
          dsimp only [N]; rw [show 2 * j = (2 * j - 1) + 1 by omega, factSum_succ]; omega
        have h3 : Nat.factorial (2 * j) = (2 * j) * Nat.factorial (2 * j - 1) :=
          (Nat.mul_factorial_pred (by omega)).symm
        have h4 : oddFactSum j * j ≤ N := by nlinarith
        have : (oddFactSum j : ℝ) * (j : ℝ) ≤ (N : ℝ) := by exact_mod_cast h4
        simpa [j] using this
      calc (3 / 4 : ℝ) ^ ((1 : ℝ) / ((k : ℝ) + 1)) * 4
        _ ≤ (3 / 4 : ℝ) ^ ((oddFactSum j : ℝ) * (N : ℝ)⁻¹) * 4 :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hodd_div) (by norm_num)
        _ = ((3 / 4 : ℝ) ^ oddFactSum j * (4 : ℝ) ^ N) ^ ((N : ℝ)⁻¹) := by
            rw [rpow_inv_nat_mul_pow (by positivity) (by norm_num) hN_pos,
              ← Real.rpow_natCast (3 / 4 : ℝ), ← Real.rpow_mul (by norm_num)]
        _ ≤ (fswScaling N) ^ ((N : ℝ)⁻¹) :=
            Real.rpow_le_rpow (by positivity) hge1 (by positivity)
    simpa only [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num] using
      le_limsup_of_subseq_ge_tendsto hcomp hsub hge_sub

namespace MarkovRenyiMap

/-- Separation of all three fast Lyapunov spectra (`MR_FMWZ.tex`, Section 1.3, L331–342): for
every Markov-Rényi map `M` and every `0 < α < ∞`, `fswScaling` gives
`F_ψ(α) < underline{F}_ψ(α) < overline{F}_ψ(α)`. -/
theorem three_distinct_fast_spectra (M : MarkovRenyiMap) {α : ℝ≥0∞}
    (hα0 : 0 < α) (hα_top : α < ⊤) :
    M.fastLyapunovSpectrum fswScaling α < M.lowerFastLyapunovSpectrum fswScaling α ∧
    M.lowerFastLyapunovSpectrum fswScaling α < M.upperFastLyapunovSpectrum fswScaling α := by
  have hmono_ex : ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv fswScaling φ :=
    ⟨fswScaling, fun n _ ↦ fswScaling_pos n, fun _ _ hm hmn ↦ fswScaling_mono hm hmn,
      isScalingEquiv_refl (fun n _ ↦ fswScaling_pos n)⟩
  rw [M.fastLyapunovSpectrum_finite fswScaling_isScalingFunction hα0 hα_top hmono_ex,
    M.lowerFastLyapunovSpectrum_pos fswScaling_isScalingFunction hα0,
    M.upperFastLyapunovSpectrum_pos fswScaling_isScalingFunction hα0,
    smallBPsi_fswScaling, bigBPsi_fswScaling, betaPsi_fswScaling]
  exact ⟨spectrumVal_strictAnti M.hγ (by norm_num : (4 : ℝ≥0∞) < 5),
    spectrumVal_strictAnti M.hγ (by norm_num : (3 : ℝ≥0∞) < 4)⟩

end MarkovRenyiMap

/-! ### Section 4: Concrete Instantiations on the Gauss and Rényi Maps -/

/-- Proposition 1.6 instantiated on the Gauss map: `L_G(∞) = 1 / 2`. -/
theorem gaussMap_lyapunovSpectrum_top : gaussMap.lyapunovSpectrum ⊤ = ENNReal.ofReal (1 / 2) := by
  rw [gaussMap.lyapunovSpectrum_top, gaussMap_gamma]

/-- Proposition 1.6 instantiated on the Rényi map: `L_R(∞) = 1 / 2`. -/
theorem renyiMap_lyapunovSpectrum_top : renyiMap.lyapunovSpectrum ⊤ = ENNReal.ofReal (1 / 2) := by
  rw [renyiMap.lyapunovSpectrum_top, renyiMap_gamma]

/-- The Gauss map and Rényi map have identical fast Lyapunov spectra for every scaling function `ψ`
and every exponent `α ∈ [0, ∞]`, despite `gaussMap` being uniformly expanding and `renyiMap` having
a parabolic fixed point at `0`. -/
theorem gaussMap_eq_renyiMap_fastLyapunovSpectrum {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    (α : ℝ≥0∞) :
    gaussMap.fastLyapunovSpectrum ψ α = renyiMap.fastLyapunovSpectrum ψ α := by
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [gaussMap.fastLyapunovSpectrum_zero gaussMap_isFullInterval hψ,
      renyiMap.fastLyapunovSpectrum_zero renyiMap_isFullInterval hψ]
  · rcases eq_or_ne α ⊤ with rfl | hα_top
    · rw [gaussMap.fastLyapunovSpectrum_top hψ, renyiMap.fastLyapunovSpectrum_top hψ,
        gaussMap_gamma, renyiMap_gamma]
    · have h0 : 0 < α := pos_iff_ne_zero.mpr hα0
      have htop : α < ⊤ := lt_top_iff_ne_top.mpr hα_top
      by_cases hex : ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
          (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv ψ φ
      · rw [gaussMap.fastLyapunovSpectrum_finite hψ h0 htop hex,
          renyiMap.fastLyapunovSpectrum_finite hψ h0 htop hex, gaussMap_gamma, renyiMap_gamma]
      · have hG : gaussMap.fastLyapunovLevelSet ψ α = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp fun hne ↦
            hex ((gaussMap.nonempty_fastLyapunovLevelSet_iff hψ h0 htop).mp hne)
        have hR : renyiMap.fastLyapunovLevelSet ψ α = ∅ :=
          Set.not_nonempty_iff_eq_empty.mp fun hne ↦
            hex ((renyiMap.nonempty_fastLyapunovLevelSet_iff hψ h0 htop).mp hne)
        change dimH (gaussMap.fastLyapunovLevelSet ψ α) = dimH (renyiMap.fastLyapunovLevelSet ψ α)
        rw [hG, hR]

/-- The Gauss map and Rényi map have identical upper fast Lyapunov spectra for all `ψ` and `α`. -/
theorem gaussMap_eq_renyiMap_upperFastLyapunovSpectrum {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    (α : ℝ≥0∞) :
    gaussMap.upperFastLyapunovSpectrum ψ α = renyiMap.upperFastLyapunovSpectrum ψ α := by
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [gaussMap.upperFastLyapunovSpectrum_zero gaussMap_isFullInterval hψ,
      renyiMap.upperFastLyapunovSpectrum_zero renyiMap_isFullInterval hψ]
  · rw [gaussMap.upperFastLyapunovSpectrum_pos hψ (pos_iff_ne_zero.mpr hα0),
      renyiMap.upperFastLyapunovSpectrum_pos hψ (pos_iff_ne_zero.mpr hα0),
      gaussMap_gamma, renyiMap_gamma]

/-- The Gauss map and Rényi map have identical lower fast Lyapunov spectra for all `ψ` and `α`. -/
theorem gaussMap_eq_renyiMap_lowerFastLyapunovSpectrum {ψ : ℕ → ℝ} (hψ : IsScalingFunction ψ)
    (α : ℝ≥0∞) :
    gaussMap.lowerFastLyapunovSpectrum ψ α = renyiMap.lowerFastLyapunovSpectrum ψ α := by
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [gaussMap.lowerFastLyapunovSpectrum_zero gaussMap_isFullInterval hψ,
      renyiMap.lowerFastLyapunovSpectrum_zero renyiMap_isFullInterval hψ]
  · rw [gaussMap.lowerFastLyapunovSpectrum_pos hψ (pos_iff_ne_zero.mpr hα0),
      renyiMap.lowerFastLyapunovSpectrum_pos hψ (pos_iff_ne_zero.mpr hα0),
      gaussMap_gamma, renyiMap_gamma]

/-- Concrete intended-domain evaluation on `gaussMap` and `renyiMap` with `fswScaling` at `α = 1`:
both maps give `F_ψ(1) = 1 / 6`, `underline{F}_ψ(1) = 1 / 5`, and `overline{F}_ψ(1) = 1 / 4`,
with `gaussMap` uniformly expanding and `renyiMap` parabolic at `0`. -/
theorem gauss_and_renyi_fswScaling_spectra :
    gaussMap.IsUniformlyExpanding ∧
    renyiMap.IsParabolicFixedPt 0 ∧
    gaussMap.fastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 6) ∧
    gaussMap.lowerFastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 5) ∧
    gaussMap.upperFastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 4) ∧
    renyiMap.fastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 6) ∧
    renyiMap.lowerFastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 5) ∧
    renyiMap.upperFastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 4) := by
  have hmono_ex : ∃ φ : ℕ → ℝ, (∀ n : ℕ, 1 ≤ n → 0 < φ n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → φ m ≤ φ n) ∧ IsScalingEquiv fswScaling φ :=
    ⟨fswScaling, fun n _ ↦ fswScaling_pos n, fun _ _ hm hmn ↦ fswScaling_mono hm hmn,
      isScalingEquiv_refl (fun n _ ↦ fswScaling_pos n)⟩
  have hG1 : gaussMap.fastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 6) := by
    rw [gaussMap.fastLyapunovSpectrum_finite fswScaling_isScalingFunction zero_lt_one
      ENNReal.one_lt_top hmono_ex, gaussMap_gamma, betaPsi_fswScaling,
      show (5 : ℝ≥0∞) = ENNReal.ofReal 5 by norm_num,
      spectrumVal_ofReal (by norm_num) (by norm_num)]
    norm_num
  have hG2 : gaussMap.lowerFastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 5) := by
    rw [gaussMap.lowerFastLyapunovSpectrum_pos fswScaling_isScalingFunction zero_lt_one,
      gaussMap_gamma, bigBPsi_fswScaling,
      show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
      spectrumVal_ofReal (by norm_num) (by norm_num)]
    norm_num
  have hG3 : gaussMap.upperFastLyapunovSpectrum fswScaling 1 = ENNReal.ofReal (1 / 4) := by
    rw [gaussMap.upperFastLyapunovSpectrum_pos fswScaling_isScalingFunction zero_lt_one,
      gaussMap_gamma, smallBPsi_fswScaling,
      show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by norm_num,
      spectrumVal_ofReal (by norm_num) (by norm_num)]
    norm_num
  refine ⟨gaussMap_isUniformlyExpanding, renyiMap_parabolic_zero, hG1, hG2, hG3, ?_, ?_, ?_⟩
  · rwa [← gaussMap_eq_renyiMap_fastLyapunovSpectrum fswScaling_isScalingFunction 1]
  · rwa [← gaussMap_eq_renyiMap_lowerFastLyapunovSpectrum fswScaling_isScalingFunction 1]
  · rwa [← gaussMap_eq_renyiMap_upperFastLyapunovSpectrum fswScaling_isScalingFunction 1]

end Papers.arxiv_2506_16291
