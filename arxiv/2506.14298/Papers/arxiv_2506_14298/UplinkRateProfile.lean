module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Zhaolin Wang, Yuanwei Liu,
   and Zhiguo Ding, "Capacity Characterization of Pinching-Antenna Systems", arXiv:2506.14298 (v1),
   https://arxiv.org/abs/2506.14298v1. Original paper copyright (c) 2025 the authors, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2506_14298.Defs
public import Papers.arxiv_2506_14298.OMAPrimitives

import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Uplink Rate-Profile Optimization and Power Optimality (`arXiv:2506.14298`)

Shared uplink rate-profile characterization and transmit-power optimality foundations for two-user
pinching-antenna systems (PASS) over a single waveguide (re-exporting the OMA primitives from
`Papers.arxiv_2506_14298.OMAPrimitives`), covering:

1. **Pareto optimality and maximum-power sufficiency**: coordinatewise Pareto efficiency on
   $\mathbb{R} \times \mathbb{R}$, monotonicity and strict positive-channel monotonicity of
   per-user and sum-rate bounds with respect to transmit powers, invariance of the uplink capacity
   region under power unions over $[0, P_1] \times [0, P_2]$, compactness of the full uplink
   capacity region with a strictly positive Pareto-optimal witness on `benchConfig`, and forcing
   of full power $p_k = P_k$ at specific-region Pareto frontier points with nonzero effective
   channel.
2. **Rate-profile optimization and capacity-region equivalence**: optimality predicates for general
   and simplified uplink rate-profile programs, max-min reformulation for $\alpha \in (0, 1)$,
   continuity and compact-feasible attainment for all $\alpha \in [0, 1]$, optimal beamformer/rate
   selectors, equivalence between the full uplink capacity region and the convex hull of
   rate-profile SIC corner boxes, and explicit counterexamples showing that fixing full powers
   $(P_1, P_2)$ in the general rate-profile program can strictly decrease the optimal sum rate at
   a fixed decoding order and rate-profile factor.

## Main declarations

- `IsParetoOptimal`, `isParetoOptimal_def`, `isParetoOptimal_iff`, `perUserRate_mono_power`,
  `perUserRate_strictMono_power`, `sumRateBound_mono_power`, `sumRateBound_strictMono_power`,
  `uplinkSpecificCapacityRegion_mono_power`, `uplinkCapacityRegion_mono_power`,
  `iUnion_power_uplinkSpecificCapacityRegion_eq`, `iUnion_power_uplinkCapacityRegion_eq`,
  `isParetoOptimal_uplinkCapacityRegion_of_mem_power_union`,
  `eq_maxPower_zero_of_isParetoOptimal_uplinkSpecificCapacityRegion`,
  `eq_maxPower_one_of_isParetoOptimal_uplinkSpecificCapacityRegion`,
  `eq_maxPower_zero_of_isParetoOptimal_power_union`,
  `eq_maxPower_one_of_isParetoOptimal_power_union`, `isCompact_uplinkCapacityRegion`,
  `exists_isParetoOptimal_nonzero_benchConfig` (in `Papers.arxiv_2506_14298`).
- `IsRateProfileOptimal`, `isRateProfileOptimal_def`, `isRateProfileOptimal_iff`,
  `IsSimplifiedRateProfileOptimal`, `isSimplifiedRateProfileOptimal_def`,
  `isSimplifiedRateProfileOptimal_iff`, `rateProfileMaxMinObj`, `rateProfileMaxMinObj_def`,
  `continuous_sicFirstRate`, `continuous_sicSecondRate`, `continuous_perUserRate`,
  `continuous_sumRateBound`, `continuous_rateProfileMaxMinObj`,
  `isSimplifiedRateProfileFeasible_iff_le_rateProfileMaxMinObj`,
  `isSimplifiedRateProfileOptimal_iff_isMaxOn_rateProfileMaxMinObj`,
  `exists_isSimplifiedRateProfileOptimal`, `rateProfileOptBeamformer`,
  `rateProfileOptBeamformer_def`, `rateProfileOptRate`, `rateProfileOptRate_def`,
  `isSimplifiedRateProfileOptimal_rateProfileOptBeamformer`,
  `isFeasibleBeamformer_rateProfileOptBeamformer`,
  `uplinkCapacityRegion_eq_convexHull_rateProfile_of_optimal`,
  `uplinkCapacityRegion_eq_convexHull_rateProfile`,
  `rateProfile_eq15_to_eq16_counterexample`,
  `rateProfile_eq15_to_eq16_counterexample_interior`.

## Source correspondence

In `Manuscript.tex` (`arXiv:2506.14298v1`):
- Section III-B:
  `IsParetoOptimal`, `iUnion_power_uplinkCapacityRegion_eq`,
  `isParetoOptimal_uplinkCapacityRegion_of_mem_power_union`, `isCompact_uplinkCapacityRegion`,
  `exists_isParetoOptimal_nonzero_benchConfig`, `IsRateProfileOptimal`,
  `IsSimplifiedRateProfileOptimal`, `rateProfileMaxMinObj`,
  `exists_isSimplifiedRateProfileOptimal`, `rateProfileOptBeamformer`, `rateProfileOptRate`,
  `uplinkCapacityRegion_eq_convexHull_rateProfile_of_optimal`,
  `uplinkCapacityRegion_eq_convexHull_rateProfile`,
  `rateProfile_eq15_to_eq16_counterexample`,
  `rateProfile_eq15_to_eq16_counterexample_interior`.

## Formalization notes

- In `Manuscript.tex:246–250` (`arXiv:2506.14298v1`), the paper
  invokes Lemma 1 to simplify the general rate-profile program
  `\eqref{Rate_Profile_Uplink_General}` (Problem (15), with variable powers
  $p_k \in [0, P_k]$) to the full-power program `\eqref{Rate_Profile_Uplink_Simplified}`
  (Problem (16), fixing $p_k = P_k$) for a fixed decoding order $\bm{\pi}$ and rate-profile factor
  $\alpha \in [0, 1]$. While the resulting convex hull over both decoding orders and all
  $\alpha \in [0, 1]$ still recovers the full uplink capacity region
  (`uplinkCapacityRegion_eq_convexHull_rateProfile`), the per-$(\bm{\pi}, \alpha)$ reduction from
  Problem (15) to Problem (16) does not hold in general: because the second-decoded user's transmit
  power acts as interference in the first-decoded user's SIC rate, lowering $p_2$ strictly below
  $P_2$ under $\bm{\pi}^{\mathrm{II}}$ can strictly increase the feasible sum rate $R$ beyond the
  full-power optimum. This is formalized both on the boundary $\alpha = 1$
  (`rateProfile_eq15_to_eq16_counterexample`) and in the interior $\alpha \in (0, 1)$ with
  strictly positive powers `0 < p₂ < P₂` (`rateProfile_eq15_to_eq16_counterexample_interior`) on
  the admissible benchmark configuration `benchConfig`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2506_14298

open scoped Topology

/-! ### Pareto optimality and power monotonicity -/

/-- Coordinatewise Pareto optimality of a rate pair `r` in a subset `S : Set (ℝ × ℝ)`:
`r ∈ S` and no point `r' ∈ S` strictly improves at least one coordinate without decreasing the
other. -/
def IsParetoOptimal (S : Set (ℝ × ℝ)) (r : ℝ × ℝ) : Prop :=
  r ∈ S ∧ ∀ r' ∈ S, r.1 ≤ r'.1 → r.2 ≤ r'.2 → r' = r

/-- Definitional unfolding of `IsParetoOptimal`. -/
lemma isParetoOptimal_def (S : Set (ℝ × ℝ)) (r : ℝ × ℝ) :
    IsParetoOptimal S r ↔ r ∈ S ∧ ∀ r' ∈ S, r.1 ≤ r'.1 → r.2 ≤ r'.2 → r' = r := Iff.rfl

/-- Equivalence characterization of `IsParetoOptimal`. -/
@[simp, grind =] theorem isParetoOptimal_iff (S : Set (ℝ × ℝ)) (r : ℝ × ℝ) :
    IsParetoOptimal S r ↔ r ∈ S ∧ ∀ r' ∈ S, r.1 ≤ r'.1 → r.2 ≤ r'.2 → r' = r := Iff.rfl

/-- Monotonicity of `perUserRate` with respect to nonnegative transmit power `0 ≤ p ≤ P` when
`0 < c.σSq`. -/
theorem perUserRate_mono_power (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (k : Fin 2)
    {p P : ℝ} (hp : 0 ≤ p) (hpP : p ≤ P) (hσ : 0 < c.σSq) :
    perUserRate c p q k ≤ perUserRate c P q k := by
  rw [perUserRate_def, perUserRate_def]
  have hpos : 0 < 1 + p * ‖effectiveChannel c q k‖ ^ 2 / c.σSq := by
    have hnum : 0 ≤ p * ‖effectiveChannel c q k‖ ^ 2 := mul_nonneg hp (sq_nonneg _)
    linarith [div_nonneg hnum hσ.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos
  gcongr

/-- Strict monotonicity of `perUserRate` with respect to nonnegative transmit power `0 ≤ p < P`
when `0 < c.σSq` and `‖effectiveChannel c q k‖ ≠ 0`. -/
theorem perUserRate_strictMono_power (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) (k : Fin 2)
    {p P : ℝ} (hp : 0 ≤ p) (hpP : p < P) (hσ : 0 < c.σSq)
    (hch : ‖effectiveChannel c q k‖ ≠ 0) :
    perUserRate c p q k < perUserRate c P q k := by
  rw [perUserRate_def, perUserRate_def]
  have hpos : 0 < 1 + p * ‖effectiveChannel c q k‖ ^ 2 / c.σSq := by
    have hnum : 0 ≤ p * ‖effectiveChannel c q k‖ ^ 2 := mul_nonneg hp (sq_nonneg _)
    linarith [div_nonneg hnum hσ.le]
  have hch2 : 0 < ‖effectiveChannel c q k‖ ^ 2 := sq_pos_of_ne_zero hch
  have hmul : p * ‖effectiveChannel c q k‖ ^ 2 < P * ‖effectiveChannel c q k‖ ^ 2 :=
    mul_lt_mul_of_pos_right hpP hch2
  have hlt : 1 + p * ‖effectiveChannel c q k‖ ^ 2 / c.σSq <
      1 + P * ‖effectiveChannel c q k‖ ^ 2 / c.σSq := by
    linarith [div_lt_div_of_pos_right hmul hσ]
  exact Real.logb_lt_logb (by norm_num) hpos hlt

/-- Monotonicity of `sumRateBound` with respect to nonnegative transmit powers `0 ≤ p₁ ≤ P₁` and
`0 ≤ p₂ ≤ P₂` when `0 < c.σSq`. -/
theorem sumRateBound_mono_power (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    {p₁ p₂ P₁ P₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₁P₁ : p₁ ≤ P₁) (hp₂P₂ : p₂ ≤ P₂)
    (hσ : 0 < c.σSq) :
    sumRateBound c p₁ p₂ q ≤ sumRateBound c P₁ P₂ q := by
  rw [sumRateBound_def, sumRateBound_def]
  have hpos : 0 < 1 + (p₁ * ‖effectiveChannel c q 0‖ ^ 2 +
      p₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq := by
    have hnum : 0 ≤ p₁ * ‖effectiveChannel c q 0‖ ^ 2 + p₂ * ‖effectiveChannel c q 1‖ ^ 2 :=
      add_nonneg (mul_nonneg hp₁ (sq_nonneg _)) (mul_nonneg hp₂ (sq_nonneg _))
    linarith [div_nonneg hnum hσ.le]
  apply Real.logb_le_logb_of_le (by norm_num) hpos
  gcongr

/-- Strict monotonicity of `sumRateBound` when `0 ≤ p₁ ≤ P₁`, `0 ≤ p₂ ≤ P₂`, `0 < c.σSq`, and at
least one user has strictly larger power and nonzero effective channel. -/
theorem sumRateBound_strictMono_power (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    {p₁ p₂ P₁ P₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₁P₁ : p₁ ≤ P₁) (hp₂P₂ : p₂ ≤ P₂)
    (hσ : 0 < c.σSq)
    (hstrict : (p₁ < P₁ ∧ ‖effectiveChannel c q 0‖ ≠ 0) ∨
      (p₂ < P₂ ∧ ‖effectiveChannel c q 1‖ ≠ 0)) :
    sumRateBound c p₁ p₂ q < sumRateBound c P₁ P₂ q := by
  rw [sumRateBound_def, sumRateBound_def]
  have hpos : 0 < 1 + (p₁ * ‖effectiveChannel c q 0‖ ^ 2 +
      p₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq := by
    have hnum : 0 ≤ p₁ * ‖effectiveChannel c q 0‖ ^ 2 + p₂ * ‖effectiveChannel c q 1‖ ^ 2 :=
      add_nonneg (mul_nonneg hp₁ (sq_nonneg _)) (mul_nonneg hp₂ (sq_nonneg _))
    linarith [div_nonneg hnum hσ.le]
  have hnum_lt : p₁ * ‖effectiveChannel c q 0‖ ^ 2 + p₂ * ‖effectiveChannel c q 1‖ ^ 2 <
      P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2 := by
    rcases hstrict with ⟨h1, hch⟩ | ⟨h2, hch⟩
    · have hm1 : p₁ * ‖effectiveChannel c q 0‖ ^ 2 < P₁ * ‖effectiveChannel c q 0‖ ^ 2 :=
        mul_lt_mul_of_pos_right h1 (sq_pos_of_ne_zero hch)
      have hm2 : p₂ * ‖effectiveChannel c q 1‖ ^ 2 ≤ P₂ * ‖effectiveChannel c q 1‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hp₂P₂ (sq_nonneg _)
      linarith
    · have hm1 : p₁ * ‖effectiveChannel c q 0‖ ^ 2 ≤ P₁ * ‖effectiveChannel c q 0‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hp₁P₁ (sq_nonneg _)
      have hm2 : p₂ * ‖effectiveChannel c q 1‖ ^ 2 < P₂ * ‖effectiveChannel c q 1‖ ^ 2 :=
        mul_lt_mul_of_pos_right h2 (sq_pos_of_ne_zero hch)
      linarith
  have hlt : 1 + (p₁ * ‖effectiveChannel c q 0‖ ^ 2 + p₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq <
      1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq := by
    linarith [div_lt_div_of_pos_right hnum_lt hσ]
  exact Real.logb_lt_logb (by norm_num) hpos hlt

/-- Monotonicity of `uplinkSpecificCapacityRegion` with respect to nonnegative powers `0 ≤ p₁ ≤ P₁`
and `0 ≤ p₂ ≤ P₂` when `0 < c.σSq`. -/
theorem uplinkSpecificCapacityRegion_mono_power (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ)
    {p₁ p₂ P₁ P₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₁P₁ : p₁ ≤ P₁) (hp₂P₂ : p₂ ≤ P₂)
    (hσ : 0 < c.σSq) :
    uplinkSpecificCapacityRegion c p₁ p₂ q ⊆ uplinkSpecificCapacityRegion c P₁ P₂ q := by
  intro r hr
  rw [mem_uplinkSpecificCapacityRegion_iff] at hr ⊢
  exact ⟨hr.1, hr.2.1,
    hr.2.2.1.trans (perUserRate_mono_power c q 0 hp₁ hp₁P₁ hσ),
    hr.2.2.2.1.trans (perUserRate_mono_power c q 1 hp₂ hp₂P₂ hσ),
    hr.2.2.2.2.trans (sumRateBound_mono_power c q hp₁ hp₂ hp₁P₁ hp₂P₂ hσ)⟩

/-- Monotonicity of `uplinkCapacityRegion` with respect to nonnegative powers `0 ≤ p₁ ≤ P₁` and
`0 ≤ p₂ ≤ P₂` when `0 < c.σSq`. -/
theorem uplinkCapacityRegion_mono_power (c : WaveguideConfig) (N : ℕ)
    {p₁ p₂ P₁ P₂ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₁P₁ : p₁ ≤ P₁) (hp₂P₂ : p₂ ≤ P₂)
    (hσ : 0 < c.σSq) :
    uplinkCapacityRegion c N p₁ p₂ ⊆ uplinkCapacityRegion c N P₁ P₂ := by
  rw [uplinkCapacityRegion_def, uplinkCapacityRegion_def]
  apply convexHull_mono
  intro r hr
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr ⊢
  rcases hr with ⟨q, hq, hrq⟩
  exact ⟨q, hq, uplinkSpecificCapacityRegion_mono_power c q hp₁ hp₂ hp₁P₁ hp₂P₂ hσ hrq⟩

/-- Union of `uplinkSpecificCapacityRegion c p₁ p₂ q` over `(p₁, p₂) ∈ [0, P₁] × [0, P₂]` equals
`uplinkSpecificCapacityRegion c P₁ P₂ q` when `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`. -/
theorem iUnion_power_uplinkSpecificCapacityRegion_eq (c : WaveguideConfig) {N : ℕ}
    (q : Fin N → ℝ) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) :
    (⋃ p₁ ∈ Set.Icc (0 : ℝ) P₁, ⋃ p₂ ∈ Set.Icc (0 : ℝ) P₂,
      uplinkSpecificCapacityRegion c p₁ p₂ q) =
      uplinkSpecificCapacityRegion c P₁ P₂ q := by
  apply Set.Subset.antisymm
  · intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
    rcases hr with ⟨p₁, hp₁, p₂, hp₂, hrq⟩
    exact uplinkSpecificCapacityRegion_mono_power c q hp₁.1 hp₂.1 hp₁.2 hp₂.2 hσ hrq
  · intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
    exact ⟨P₁, ⟨hP₁, le_rfl⟩, P₂, ⟨hP₂, le_rfl⟩, hr⟩

/-- Union of `uplinkCapacityRegion c N p₁ p₂` over `(p₁, p₂) ∈ [0, P₁] × [0, P₂]` equals
`uplinkCapacityRegion c N P₁ P₂` when `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`. -/
theorem iUnion_power_uplinkCapacityRegion_eq (c : WaveguideConfig) (N : ℕ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) :
    (⋃ p₁ ∈ Set.Icc (0 : ℝ) P₁, ⋃ p₂ ∈ Set.Icc (0 : ℝ) P₂,
      uplinkCapacityRegion c N p₁ p₂) =
      uplinkCapacityRegion c N P₁ P₂ := by
  apply Set.Subset.antisymm
  · intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
    rcases hr with ⟨p₁, hp₁, p₂, hp₂, hrq⟩
    exact uplinkCapacityRegion_mono_power c N hp₁.1 hp₂.1 hp₁.2 hp₂.2 hσ hrq
  · intro r hr
    simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
    exact ⟨P₁, ⟨hP₁, le_rfl⟩, P₂, ⟨hP₂, le_rfl⟩, hr⟩

/-- Every Pareto-optimal rate pair of the power-union uplink capacity region over
`(p₁, p₂) ∈ [0, P₁] × [0, P₂]` lies in `uplinkCapacityRegion c N P₁ P₂` and is Pareto-optimal
for full powers `(P₁, P₂)` when `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`. -/
theorem isParetoOptimal_uplinkCapacityRegion_of_mem_power_union (c : WaveguideConfig) (N : ℕ)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq) {r : ℝ × ℝ}
    (hr : IsParetoOptimal
      (⋃ p₁ ∈ Set.Icc (0 : ℝ) P₁, ⋃ p₂ ∈ Set.Icc (0 : ℝ) P₂,
        uplinkCapacityRegion c N p₁ p₂) r) :
    r ∈ uplinkCapacityRegion c N P₁ P₂ ∧ IsParetoOptimal (uplinkCapacityRegion c N P₁ P₂) r := by
  rw [iUnion_power_uplinkCapacityRegion_eq c N hP₁ hP₂ hσ] at hr
  exact ⟨hr.1, hr⟩

/-- Any point of `uplinkSpecificCapacityRegion c p₁ p₂ q` (`p₁ ∈ [0, P₁]`, `p₂ ∈ [0, P₂]`) that is
Pareto-optimal in `uplinkSpecificCapacityRegion c P₁ P₂ q` forces `p₁ = P₁` whenever `0 < c.σSq` and
user 1 has nonzero effective channel `‖effectiveChannel c q 0‖ ≠ 0`. -/
theorem eq_maxPower_zero_of_isParetoOptimal_uplinkSpecificCapacityRegion
    (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) {p₁ p₂ P₁ P₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) P₁) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) P₂)
    (hσ : 0 < c.σSq) (hch : ‖effectiveChannel c q 0‖ ≠ 0) {r : ℝ × ℝ}
    (hr : r ∈ uplinkSpecificCapacityRegion c p₁ p₂ q)
    (hopt : IsParetoOptimal (uplinkSpecificCapacityRegion c P₁ P₂ q) r) :
    p₁ = P₁ := by
  by_contra hne
  have hp₁_lt : p₁ < P₁ := lt_of_le_of_ne hp₁.2 hne
  rw [mem_uplinkSpecificCapacityRegion_iff] at hr
  have hr1_lt : r.1 < perUserRate c P₁ q 0 :=
    hr.2.2.1.trans_lt (perUserRate_strictMono_power c q 0 hp₁.1 hp₁_lt hσ hch)
  have hsum_lt : r.1 + r.2 < sumRateBound c P₁ P₂ q :=
    hr.2.2.2.2.trans_lt
      (sumRateBound_strictMono_power c q hp₁.1 hp₂.1 hp₁.2 hp₂.2 hσ (Or.inl ⟨hp₁_lt, hch⟩))
  have hr2_le : r.2 ≤ perUserRate c P₂ q 1 :=
    hr.2.2.2.1.trans (perUserRate_mono_power c q 1 hp₂.1 hp₂.2 hσ)
  set δ := min (perUserRate c P₁ q 0 - r.1) (sumRateBound c P₁ P₂ q - (r.1 + r.2))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hr1_lt) (sub_pos.mpr hsum_lt)
  have hδ1 : δ ≤ perUserRate c P₁ q 0 - r.1 := min_le_left _ _
  have hδ2 : δ ≤ sumRateBound c P₁ P₂ q - (r.1 + r.2) := min_le_right _ _
  have hr'_mem : (r.1 + δ, r.2) ∈ uplinkSpecificCapacityRegion c P₁ P₂ q := by
    rw [mem_uplinkSpecificCapacityRegion_iff]
    exact ⟨by linarith [hr.1], hr.2.1, by linarith, hr2_le, by linarith⟩
  have heq := hopt.2 (r.1 + δ, r.2) hr'_mem (by linarith) le_rfl
  have h1 : r.1 + δ = r.1 := congrArg Prod.fst heq
  linarith

/-- Any point of `uplinkSpecificCapacityRegion c p₁ p₂ q` (`p₁ ∈ [0, P₁]`, `p₂ ∈ [0, P₂]`) that is
Pareto-optimal in `uplinkSpecificCapacityRegion c P₁ P₂ q` forces `p₂ = P₂` whenever `0 < c.σSq` and
user 2 has nonzero effective channel `‖effectiveChannel c q 1‖ ≠ 0`. -/
theorem eq_maxPower_one_of_isParetoOptimal_uplinkSpecificCapacityRegion
    (c : WaveguideConfig) {N : ℕ} (q : Fin N → ℝ) {p₁ p₂ P₁ P₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) P₁) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) P₂)
    (hσ : 0 < c.σSq) (hch : ‖effectiveChannel c q 1‖ ≠ 0) {r : ℝ × ℝ}
    (hr : r ∈ uplinkSpecificCapacityRegion c p₁ p₂ q)
    (hopt : IsParetoOptimal (uplinkSpecificCapacityRegion c P₁ P₂ q) r) :
    p₂ = P₂ := by
  by_contra hne
  have hp₂_lt : p₂ < P₂ := lt_of_le_of_ne hp₂.2 hne
  rw [mem_uplinkSpecificCapacityRegion_iff] at hr
  have hr2_lt : r.2 < perUserRate c P₂ q 1 :=
    hr.2.2.2.1.trans_lt (perUserRate_strictMono_power c q 1 hp₂.1 hp₂_lt hσ hch)
  have hsum_lt : r.1 + r.2 < sumRateBound c P₁ P₂ q :=
    hr.2.2.2.2.trans_lt
      (sumRateBound_strictMono_power c q hp₁.1 hp₂.1 hp₁.2 hp₂.2 hσ (Or.inr ⟨hp₂_lt, hch⟩))
  have hr1_le : r.1 ≤ perUserRate c P₁ q 0 :=
    hr.2.2.1.trans (perUserRate_mono_power c q 0 hp₁.1 hp₁.2 hσ)
  set δ := min (perUserRate c P₂ q 1 - r.2) (sumRateBound c P₁ P₂ q - (r.1 + r.2))
  have hδ : 0 < δ := lt_min (sub_pos.mpr hr2_lt) (sub_pos.mpr hsum_lt)
  have hδ1 : δ ≤ perUserRate c P₂ q 1 - r.2 := min_le_left _ _
  have hδ2 : δ ≤ sumRateBound c P₁ P₂ q - (r.1 + r.2) := min_le_right _ _
  have hr'_mem : (r.1, r.2 + δ) ∈ uplinkSpecificCapacityRegion c P₁ P₂ q := by
    rw [mem_uplinkSpecificCapacityRegion_iff]
    exact ⟨hr.1, by linarith [hr.2.1], hr1_le, by linarith, by linarith⟩
  have heq := hopt.2 (r.1, r.2 + δ) hr'_mem le_rfl (by linarith)
  have h2 : r.2 + δ = r.2 := congrArg Prod.snd heq
  linarith

/-- Specific-region power-union Pareto optimality with nonzero user 1 effective channel forces
`p₁ = P₁`. -/
theorem eq_maxPower_zero_of_isParetoOptimal_power_union (c : WaveguideConfig) {N : ℕ}
    (q : Fin N → ℝ) {p₁ p₂ P₁ P₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) P₁) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) P₂)
    (hσ : 0 < c.σSq) (hch : ‖effectiveChannel c q 0‖ ≠ 0) {r : ℝ × ℝ}
    (hr : r ∈ uplinkSpecificCapacityRegion c p₁ p₂ q)
    (hopt : IsParetoOptimal
      (⋃ u₁ ∈ Set.Icc (0 : ℝ) P₁, ⋃ u₂ ∈ Set.Icc (0 : ℝ) P₂,
        uplinkSpecificCapacityRegion c u₁ u₂ q) r) :
    p₁ = P₁ := by
  rw [iUnion_power_uplinkSpecificCapacityRegion_eq c q (hp₁.1.trans hp₁.2)
    (hp₂.1.trans hp₂.2) hσ] at hopt
  exact eq_maxPower_zero_of_isParetoOptimal_uplinkSpecificCapacityRegion c q hp₁ hp₂ hσ hch hr hopt

/-- Specific-region power-union Pareto optimality with nonzero user 2 effective channel forces
`p₂ = P₂`. -/
theorem eq_maxPower_one_of_isParetoOptimal_power_union (c : WaveguideConfig) {N : ℕ}
    (q : Fin N → ℝ) {p₁ p₂ P₁ P₂ : ℝ}
    (hp₁ : p₁ ∈ Set.Icc (0 : ℝ) P₁) (hp₂ : p₂ ∈ Set.Icc (0 : ℝ) P₂)
    (hσ : 0 < c.σSq) (hch : ‖effectiveChannel c q 1‖ ≠ 0) {r : ℝ × ℝ}
    (hr : r ∈ uplinkSpecificCapacityRegion c p₁ p₂ q)
    (hopt : IsParetoOptimal
      (⋃ u₁ ∈ Set.Icc (0 : ℝ) P₁, ⋃ u₂ ∈ Set.Icc (0 : ℝ) P₂,
        uplinkSpecificCapacityRegion c u₁ u₂ q) r) :
    p₂ = P₂ := by
  rw [iUnion_power_uplinkSpecificCapacityRegion_eq c q (hp₁.1.trans hp₁.2)
    (hp₂.1.trans hp₂.2) hσ] at hopt
  exact eq_maxPower_one_of_isParetoOptimal_uplinkSpecificCapacityRegion c q hp₁ hp₂ hσ hch hr hopt

/-! ### Rate-profile optimization and capacity-region equivalence -/

/-- Optimality predicate for the general rate-profile sum-rate maximization problem with variable
powers `p₁ ∈ [0, P₁]`, `p₂ ∈ [0, P₂]`. -/
def IsRateProfileOptimal (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder) (α P₁ P₂ : ℝ)
    (q : Fin N → ℝ) (R p₁ p₂ : ℝ) : Prop :=
  IsRateProfileFeasible c ord α P₁ P₂ q R p₁ p₂ ∧
    ∀ (q' : Fin N → ℝ) (R' p₁' p₂' : ℝ),
      IsRateProfileFeasible c ord α P₁ P₂ q' R' p₁' p₂' → R' ≤ R

/-- Definitional unfolding of `IsRateProfileOptimal`. -/
lemma isRateProfileOptimal_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R p₁ p₂ : ℝ) :
    IsRateProfileOptimal c ord α P₁ P₂ q R p₁ p₂ ↔
      IsRateProfileFeasible c ord α P₁ P₂ q R p₁ p₂ ∧
        ∀ (q' : Fin N → ℝ) (R' p₁' p₂' : ℝ),
          IsRateProfileFeasible c ord α P₁ P₂ q' R' p₁' p₂' → R' ≤ R :=
  Iff.rfl

/-- Equivalence characterization of `IsRateProfileOptimal`. -/
@[simp, grind =] theorem isRateProfileOptimal_iff (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R p₁ p₂ : ℝ) :
    IsRateProfileOptimal c ord α P₁ P₂ q R p₁ p₂ ↔
      IsRateProfileFeasible c ord α P₁ P₂ q R p₁ p₂ ∧
        ∀ (q' : Fin N → ℝ) (R' p₁' p₂' : ℝ),
          IsRateProfileFeasible c ord α P₁ P₂ q' R' p₁' p₂' → R' ≤ R :=
  Iff.rfl

/-- Optimality predicate for the simplified rate-profile sum-rate maximization problem at full
transmit powers `(P₁, P₂)`. -/
def IsSimplifiedRateProfileOptimal (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R : ℝ) : Prop :=
  IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q R ∧
    ∀ (q' : Fin N → ℝ) (R' : ℝ), IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q' R' → R' ≤ R

/-- Definitional unfolding of `IsSimplifiedRateProfileOptimal`. -/
lemma isSimplifiedRateProfileOptimal_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R : ℝ) :
    IsSimplifiedRateProfileOptimal c ord α P₁ P₂ q R ↔
      IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q R ∧
        ∀ (q' : Fin N → ℝ) (R' : ℝ),
          IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q' R' → R' ≤ R :=
  Iff.rfl

/-- Equivalence characterization of `IsSimplifiedRateProfileOptimal`. -/
@[simp, grind =] theorem isSimplifiedRateProfileOptimal_iff (c : WaveguideConfig) {N : ℕ}
    (ord : DecodingOrder) (α P₁ P₂ : ℝ) (q : Fin N → ℝ) (R : ℝ) :
    IsSimplifiedRateProfileOptimal c ord α P₁ P₂ q R ↔
      IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q R ∧
        ∀ (q' : Fin N → ℝ) (R' : ℝ),
          IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q' R' → R' ≤ R :=
  Iff.rfl

/-- Max-min rate-profile objective
$\min\{\alpha^{-1}\mathcal{R}_1^{\mathrm{U}}(\bm{\pi}, \mathbf{q}, \mathbf{P}),
(1-\alpha)^{-1}\mathcal{R}_2^{\mathrm{U}}(\bm{\pi}, \mathbf{q}, \mathbf{P})\}$. -/
def rateProfileMaxMinObj (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) : ℝ :=
  min (α⁻¹ * sicFirstRate c q ord P₁ P₂) ((1 - α)⁻¹ * sicSecondRate c q ord P₁ P₂)

/-- Definitional unfolding of `rateProfileMaxMinObj`. -/
lemma rateProfileMaxMinObj_def (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α P₁ P₂ : ℝ) (q : Fin N → ℝ) :
    rateProfileMaxMinObj c ord α P₁ P₂ q =
      min (α⁻¹ * sicFirstRate c q ord P₁ P₂) ((1 - α)⁻¹ * sicSecondRate c q ord P₁ P₂) := rfl

private lemma continuous_logb_two_of_pos {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    (hf : Continuous f) (hpos : ∀ x, 0 < f x) :
    Continuous fun x ↦ Real.logb 2 (f x) := by
  have hlog : Continuous fun x ↦ Real.log (f x) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (Real.continuousAt_log (hpos x).ne').comp (hf.continuousAt)
  have hfun : (fun x ↦ Real.logb 2 (f x)) = fun x ↦ Real.log (f x) / Real.log 2 :=
    funext fun x ↦ rfl
  rw [hfun]
  exact hlog.div_const (Real.log 2)

/-- Continuity of `q ↦ sicFirstRate c q ord P₁ P₂` on `Fin N → ℝ` when `0 < c.d`, `0 < c.σSq`,
`0 ≤ P₁`, and `0 ≤ P₂`. -/
theorem continuous_sicFirstRate (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    {P₁ P₂ : ℝ} (hd : 0 < c.d) (hσ : 0 < c.σSq) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    Continuous fun q : Fin N → ℝ ↦ sicFirstRate c q ord P₁ P₂ := by
  have hfun : (fun q : Fin N → ℝ ↦ sicFirstRate c q ord P₁ P₂) = fun q ↦
      Real.logb 2 (1 + ((if ord.firstUser = 0 then P₁ else P₂) *
          ‖effectiveChannel c q ord.firstUser‖ ^ 2) /
        ((if ord.secondUser = 0 then P₁ else P₂) *
          ‖effectiveChannel c q ord.secondUser‖ ^ 2 + c.σSq)) :=
    funext fun q ↦ sicFirstRate_def c q ord P₁ P₂
  rw [hfun]
  have hp1 : 0 ≤ (if ord.firstUser = 0 then P₁ else P₂) := by split_ifs <;> assumption
  have hp2 : 0 ≤ (if ord.secondUser = 0 then P₁ else P₂) := by split_ifs <;> assumption
  have hnum : Continuous fun q : Fin N → ℝ ↦
      (if ord.firstUser = 0 then P₁ else P₂) * ‖effectiveChannel c q ord.firstUser‖ ^ 2 :=
    continuous_const.mul (continuous_normSq_effectiveChannel c hd ord.firstUser)
  have hden : Continuous fun q : Fin N → ℝ ↦
      (if ord.secondUser = 0 then P₁ else P₂) * ‖effectiveChannel c q ord.secondUser‖ ^ 2 +
        c.σSq :=
    (continuous_const.mul (continuous_normSq_effectiveChannel c hd ord.secondUser)).add
      continuous_const
  have hden_ne : ∀ q : Fin N → ℝ,
      (if ord.secondUser = 0 then P₁ else P₂) * ‖effectiveChannel c q ord.secondUser‖ ^ 2 +
        c.σSq ≠ 0 := by
    intro q
    have hnn : 0 ≤ (if ord.secondUser = 0 then P₁ else P₂) *
        ‖effectiveChannel c q ord.secondUser‖ ^ 2 :=
      mul_nonneg hp2 (sq_nonneg _)
    linarith
  refine continuous_logb_two_of_pos (continuous_const.add (hnum.div hden hden_ne)) fun q ↦ ?_
  have hn : 0 ≤ (if ord.firstUser = 0 then P₁ else P₂) *
      ‖effectiveChannel c q ord.firstUser‖ ^ 2 :=
    mul_nonneg hp1 (sq_nonneg _)
  have hdpos : 0 < (if ord.secondUser = 0 then P₁ else P₂) *
      ‖effectiveChannel c q ord.secondUser‖ ^ 2 + c.σSq := by
    have hnn : 0 ≤ (if ord.secondUser = 0 then P₁ else P₂) *
        ‖effectiveChannel c q ord.secondUser‖ ^ 2 :=
      mul_nonneg hp2 (sq_nonneg _)
    linarith
  linarith [div_nonneg hn hdpos.le]

/-- Continuity of `q ↦ sicSecondRate c q ord P₁ P₂` on `Fin N → ℝ` when `0 < c.d`, `0 < c.σSq`,
`0 ≤ P₁`, and `0 ≤ P₂`. -/
theorem continuous_sicSecondRate (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    {P₁ P₂ : ℝ} (hd : 0 < c.d) (hσ : 0 < c.σSq) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    Continuous fun q : Fin N → ℝ ↦ sicSecondRate c q ord P₁ P₂ := by
  have hfun : (fun q : Fin N → ℝ ↦ sicSecondRate c q ord P₁ P₂) = fun q ↦
      Real.logb 2 (1 + ((if ord.secondUser = 0 then P₁ else P₂) *
          ‖effectiveChannel c q ord.secondUser‖ ^ 2) / c.σSq) :=
    funext fun q ↦ sicSecondRate_def c q ord P₁ P₂
  rw [hfun]
  have hp2 : 0 ≤ (if ord.secondUser = 0 then P₁ else P₂) := by split_ifs <;> assumption
  have harg : Continuous fun q : Fin N → ℝ ↦
      1 + ((if ord.secondUser = 0 then P₁ else P₂) *
        ‖effectiveChannel c q ord.secondUser‖ ^ 2) / c.σSq :=
    continuous_const.add
      ((continuous_const.mul
        (continuous_normSq_effectiveChannel c hd ord.secondUser)).div_const c.σSq)
  refine continuous_logb_two_of_pos harg fun q ↦ ?_
  have hn : 0 ≤ (if ord.secondUser = 0 then P₁ else P₂) *
      ‖effectiveChannel c q ord.secondUser‖ ^ 2 :=
    mul_nonneg hp2 (sq_nonneg _)
  linarith [div_nonneg hn hσ.le]

/-- Continuity of `q ↦ perUserRate c Pₖ q k` on `Fin N → ℝ` when `0 < c.d`, `0 < c.σSq`, and
`0 ≤ Pₖ`. -/
theorem continuous_perUserRate (c : WaveguideConfig) {N : ℕ} (k : Fin 2)
    {Pₖ : ℝ} (hd : 0 < c.d) (hσ : 0 < c.σSq) (hP : 0 ≤ Pₖ) :
    Continuous fun q : Fin N → ℝ ↦ perUserRate c Pₖ q k := by
  have hfun : (fun q : Fin N → ℝ ↦ perUserRate c Pₖ q k) = fun q ↦
      Real.logb 2 (1 + Pₖ * ‖effectiveChannel c q k‖ ^ 2 / c.σSq) :=
    funext fun q ↦ perUserRate_def c Pₖ q k
  rw [hfun]
  have harg : Continuous fun q : Fin N → ℝ ↦ 1 + Pₖ * ‖effectiveChannel c q k‖ ^ 2 / c.σSq :=
    continuous_const.add
      ((continuous_const.mul (continuous_normSq_effectiveChannel c hd k)).div_const c.σSq)
  refine continuous_logb_two_of_pos harg fun q ↦ ?_
  have hn : 0 ≤ Pₖ * ‖effectiveChannel c q k‖ ^ 2 := mul_nonneg hP (sq_nonneg _)
  linarith [div_nonneg hn hσ.le]

/-- Continuity of `q ↦ sumRateBound c P₁ P₂ q` on `Fin N → ℝ` when `0 < c.d`, `0 < c.σSq`,
`0 ≤ P₁`, and `0 ≤ P₂`. -/
theorem continuous_sumRateBound (c : WaveguideConfig) {N : ℕ} {P₁ P₂ : ℝ}
    (hd : 0 < c.d) (hσ : 0 < c.σSq) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    Continuous fun q : Fin N → ℝ ↦ sumRateBound c P₁ P₂ q := by
  have hfun : (fun q : Fin N → ℝ ↦ sumRateBound c P₁ P₂ q) = fun q ↦
      Real.logb 2 (1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2 +
        P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq) :=
    funext fun q ↦ sumRateBound_def c P₁ P₂ q
  rw [hfun]
  have harg : Continuous fun q : Fin N → ℝ ↦
      1 + (P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2) / c.σSq :=
    continuous_const.add
      (((continuous_const.mul (continuous_normSq_effectiveChannel c hd 0)).add
        (continuous_const.mul (continuous_normSq_effectiveChannel c hd 1))).div_const c.σSq)
  refine continuous_logb_two_of_pos harg fun q ↦ ?_
  have hn : 0 ≤ P₁ * ‖effectiveChannel c q 0‖ ^ 2 + P₂ * ‖effectiveChannel c q 1‖ ^ 2 :=
    add_nonneg (mul_nonneg hP₁ (sq_nonneg _)) (mul_nonneg hP₂ (sq_nonneg _))
  linarith [div_nonneg hn hσ.le]

/-- Continuity of `rateProfileMaxMinObj c ord α P₁ P₂` on `Fin N → ℝ` when `0 < c.d`, `0 < c.σSq`,
`0 ≤ P₁`, and `0 ≤ P₂`. -/
theorem continuous_rateProfileMaxMinObj (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    (α : ℝ) {P₁ P₂ : ℝ} (hd : 0 < c.d) (hσ : 0 < c.σSq) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    Continuous (rateProfileMaxMinObj (N := N) c ord α P₁ P₂) := by
  have hfun : rateProfileMaxMinObj (N := N) c ord α P₁ P₂ = fun q ↦
      min (α⁻¹ * sicFirstRate c q ord P₁ P₂) ((1 - α)⁻¹ * sicSecondRate c q ord P₁ P₂) :=
    funext fun q ↦ rateProfileMaxMinObj_def c ord α P₁ P₂ q
  rw [hfun]
  exact (continuous_const.mul (continuous_sicFirstRate c ord hd hσ hP₁ hP₂)).min
    (continuous_const.mul (continuous_sicSecondRate c ord hd hσ hP₁ hP₂))

/-- For `α ∈ (0, 1)`, simplified rate-profile feasibility of `(q, R)` is equivalent to
`IsFeasibleBeamformer c q`, `0 ≤ R`, and `R ≤ rateProfileMaxMinObj c ord α P₁ P₂ q`. -/
theorem isSimplifiedRateProfileFeasible_iff_le_rateProfileMaxMinObj
    (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder) {α P₁ P₂ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (q : Fin N → ℝ) (R : ℝ) :
    IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q R ↔
      IsFeasibleBeamformer c q ∧ 0 ≤ R ∧ R ≤ rateProfileMaxMinObj c ord α P₁ P₂ q := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  rw [isSimplifiedRateProfileFeasible_iff, rateProfileMaxMinObj_def, le_min_iff,
    ← le_inv_mul_iff₀ hα.1, ← le_inv_mul_iff₀ h1α]

private lemma rateProfileMaxMinObj_nonneg (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder)
    {α P₁ P₂ : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq)
    (q : Fin N → ℝ) :
    0 ≤ rateProfileMaxMinObj c ord α P₁ P₂ q := by
  rw [rateProfileMaxMinObj_def, le_min_iff]
  exact ⟨mul_nonneg (inv_nonneg.mpr hα.1.le) (sicFirstRate_nonneg c q ord hP₁ hP₂ hσ),
    mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hα.2.le))
      (sicSecondRate_nonneg c q ord hP₁ hP₂ hσ)⟩

/-- For `α ∈ (0, 1)`, `0 ≤ P₁`, `0 ≤ P₂`, and `0 < c.σSq`, `(q, R)` solves the simplified
rate-profile problem if and only if `q` maximizes `rateProfileMaxMinObj c ord α P₁ P₂` over
`IsFeasibleBeamformer c` and `R = rateProfileMaxMinObj c ord α P₁ P₂ q`. -/
theorem isSimplifiedRateProfileOptimal_iff_isMaxOn_rateProfileMaxMinObj
    (c : WaveguideConfig) {N : ℕ} (ord : DecodingOrder) {α P₁ P₂ : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) (hσ : 0 < c.σSq)
    (q : Fin N → ℝ) (R : ℝ) :
    IsSimplifiedRateProfileOptimal c ord α P₁ P₂ q R ↔
      IsFeasibleBeamformer c q ∧ R = rateProfileMaxMinObj c ord α P₁ P₂ q ∧
        IsMaxOn (rateProfileMaxMinObj c ord α P₁ P₂) {q' | IsFeasibleBeamformer c q'} q := by
  constructor
  · rintro ⟨hfeas, hmax⟩
    rw [isSimplifiedRateProfileFeasible_iff_le_rateProfileMaxMinObj c ord hα] at hfeas
    rcases hfeas with ⟨hq, _, hRle⟩
    have hobj_le : ∀ q' : Fin N → ℝ, IsFeasibleBeamformer c q' →
        rateProfileMaxMinObj c ord α P₁ P₂ q' ≤ R := by
      intro q' hq'
      have hfeas' : IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q'
          (rateProfileMaxMinObj c ord α P₁ P₂ q') :=
        (isSimplifiedRateProfileFeasible_iff_le_rateProfileMaxMinObj c ord hα q' _).mpr
          ⟨hq', rateProfileMaxMinObj_nonneg c ord hα hP₁ hP₂ hσ q', le_rfl⟩
      exact hmax q' _ hfeas'
    have hReq : R = rateProfileMaxMinObj c ord α P₁ P₂ q :=
      le_antisymm hRle (hobj_le q hq)
    refine ⟨hq, hReq, fun q' hq' ↦ ?_⟩
    rw [← hReq]
    exact hobj_le q' hq'
  · rintro ⟨hq, hReq, hmax⟩
    refine ⟨?_, ?_⟩
    · rw [isSimplifiedRateProfileFeasible_iff_le_rateProfileMaxMinObj c ord hα, hReq]
      exact ⟨hq, rateProfileMaxMinObj_nonneg c ord hα hP₁ hP₂ hσ q, le_rfl⟩
    · intro q' R' hfeas'
      rw [isSimplifiedRateProfileFeasible_iff_le_rateProfileMaxMinObj c ord hα] at hfeas'
      refine hfeas'.2.2.trans ?_
      rw [hReq]
      exact hmax hfeas'.1

/-- Existence of an optimal `(q, R)` solving the simplified rate-profile optimization problem for
every rate-profile factor `α ∈ [0, 1]` whenever `c.IsAdmissible`, `0 ≤ P₁`, `0 ≤ P₂`, and the
feasible beamformer set is nonempty. -/
theorem exists_isSimplifiedRateProfileOptimal (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) (ord : DecodingOrder) {α P₁ P₂ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) :
    ∃ (q : Fin N → ℝ) (R : ℝ), IsSimplifiedRateProfileOptimal c ord α P₁ P₂ q R := by
  have hcomp : IsCompact {q : Fin N → ℝ | IsFeasibleBeamformer c q} :=
    isCompact_isFeasibleBeamformer c
  rcases hα.1.eq_or_lt with rfl | hα0
  · obtain ⟨q, hq, hmax⟩ := hcomp.exists_isMaxOn hne
      (continuous_sicSecondRate c ord hc.d_pos hc.σSq_pos hP₁ hP₂).continuousOn
    refine ⟨q, sicSecondRate c q ord P₁ P₂, ?_⟩
    rw [isSimplifiedRateProfileOptimal_iff, isSimplifiedRateProfileFeasible_iff]
    refine ⟨⟨hq, sicSecondRate_nonneg c q ord hP₁ hP₂ hc.σSq_pos, ?_, by linarith⟩, ?_⟩
    · simpa using sicFirstRate_nonneg c q ord hP₁ hP₂ hc.σSq_pos
    · intro q' R' hfeas'
      rw [isSimplifiedRateProfileFeasible_iff] at hfeas'
      have h1 : R' ≤ sicSecondRate c q' ord P₁ P₂ := by linarith [hfeas'.2.2.2]
      exact h1.trans (hmax hfeas'.1)
  · rcases hα.2.eq_or_lt with rfl | hα1
    · obtain ⟨q, hq, hmax⟩ := hcomp.exists_isMaxOn hne
        (continuous_sicFirstRate c ord hc.d_pos hc.σSq_pos hP₁ hP₂).continuousOn
      refine ⟨q, sicFirstRate c q ord P₁ P₂, ?_⟩
      rw [isSimplifiedRateProfileOptimal_iff, isSimplifiedRateProfileFeasible_iff]
      refine ⟨⟨hq, sicFirstRate_nonneg c q ord hP₁ hP₂ hc.σSq_pos, by linarith, ?_⟩, ?_⟩
      · simpa using sicSecondRate_nonneg c q ord hP₁ hP₂ hc.σSq_pos
      · intro q' R' hfeas'
        rw [isSimplifiedRateProfileFeasible_iff] at hfeas'
        have h1 : R' ≤ sicFirstRate c q' ord P₁ P₂ := by linarith [hfeas'.2.2.1]
        exact h1.trans (hmax hfeas'.1)
    · have hαIoo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα0, hα1⟩
      obtain ⟨q, hq, hmax⟩ := hcomp.exists_isMaxOn hne
        (continuous_rateProfileMaxMinObj c ord α hc.d_pos hc.σSq_pos hP₁ hP₂).continuousOn
      refine ⟨q, rateProfileMaxMinObj c ord α P₁ P₂ q, ?_⟩
      exact (isSimplifiedRateProfileOptimal_iff_isMaxOn_rateProfileMaxMinObj c ord hαIoo hP₁ hP₂
        hc.σSq_pos q _).mpr ⟨hq, rfl, hmax⟩

/-- Optimal pinching beamformer $\mathbf{q}_{\bm{\pi}}^{\alpha}$ selected from
`exists_isSimplifiedRateProfileOptimal` for `α ∈ [0, 1]`, defaulting to an arbitrary feasible
beamformer outside `[0, 1]`. -/
noncomputable def rateProfileOptBeamformer (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (ord : DecodingOrder) (α : ℝ) : Fin N → ℝ :=
  @dite (Fin N → ℝ) (α ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
    (fun hα ↦ (exists_isSimplifiedRateProfileOptimal c hc ord hα hP₁ hP₂ hne).choose)
    (fun _ ↦ hne.some)

/-- Definitional unfolding of `rateProfileOptBeamformer`. -/
lemma rateProfileOptBeamformer_def (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (ord : DecodingOrder) (α : ℝ) :
    rateProfileOptBeamformer c hc hP₁ hP₂ hne ord α =
      @dite (Fin N → ℝ) (α ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (fun hα ↦ (exists_isSimplifiedRateProfileOptimal c hc ord hα hP₁ hP₂ hne).choose)
        (fun _ ↦ hne.some) := rfl

/-- Optimal rate-profile sum rate selected alongside `rateProfileOptBeamformer` for `α ∈ [0, 1]`,
defaulting to `0` outside `[0, 1]`. -/
noncomputable def rateProfileOptRate (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (ord : DecodingOrder) (α : ℝ) : ℝ :=
  @dite ℝ (α ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
    (fun hα ↦
      (exists_isSimplifiedRateProfileOptimal c hc ord hα hP₁ hP₂ hne).choose_spec.choose)
    (fun _ ↦ 0)

/-- Definitional unfolding of `rateProfileOptRate`. -/
lemma rateProfileOptRate_def (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (ord : DecodingOrder) (α : ℝ) :
    rateProfileOptRate c hc hP₁ hP₂ hne ord α =
      @dite ℝ (α ∈ Set.Icc (0 : ℝ) 1) (Classical.propDecidable _)
        (fun hα ↦
          (exists_isSimplifiedRateProfileOptimal c hc ord hα hP₁ hP₂ hne).choose_spec.choose)
        (fun _ ↦ 0) := rfl

/-- Specification lemma: for every `α ∈ [0, 1]`, `(rateProfileOptBeamformer, rateProfileOptRate)`
solves the simplified rate-profile optimization problem. -/
theorem isSimplifiedRateProfileOptimal_rateProfileOptBeamformer (c : WaveguideConfig)
    {N : ℕ} (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (ord : DecodingOrder) {α : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) :
    IsSimplifiedRateProfileOptimal c ord α P₁ P₂
      (rateProfileOptBeamformer c hc hP₁ hP₂ hne ord α)
      (rateProfileOptRate c hc hP₁ hP₂ hne ord α) := by
  rw [rateProfileOptBeamformer_def, rateProfileOptRate_def,
    dite_eq_left_of_eq_true (eq_true hα), dite_eq_left_of_eq_true (eq_true hα)]
  exact (exists_isSimplifiedRateProfileOptimal c hc ord hα hP₁ hP₂ hne).choose_spec.choose_spec

/-- `rateProfileOptBeamformer` always produces a feasible beamformer when `hne` holds. -/
theorem isFeasibleBeamformer_rateProfileOptBeamformer (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty)
    (ord : DecodingOrder) (α : ℝ) :
    IsFeasibleBeamformer c (rateProfileOptBeamformer c hc hP₁ hP₂ hne ord α) := by
  rw [rateProfileOptBeamformer_def]
  by_cases hα : α ∈ Set.Icc (0 : ℝ) 1
  · rw [dite_eq_left_of_eq_true (eq_true hα)]
    exact
      (exists_isSimplifiedRateProfileOptimal c hc ord hα hP₁ hP₂ hne).choose_spec.choose_spec.1.1
  · rw [dite_eq_right_of_eq_false (eq_false hα)]
    exact hne.some_mem

private lemma cornerBox_subset_iUnion_optimal_cornerBox (c : WaveguideConfig) {N : ℕ}
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (qOpt : DecodingOrder → ℝ → (Fin N → ℝ)) (ROpt : DecodingOrder → ℝ → ℝ)
    (hqOpt : ∀ ord, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsSimplifiedRateProfileOptimal c ord α P₁ P₂ (qOpt ord α) (ROpt ord α))
    (ord : DecodingOrder) {q : Fin N → ℝ} (hq : IsFeasibleBeamformer c q) :
    cornerBox c P₁ P₂ ord q ⊆
      ⋃ ord' : DecodingOrder, ⋃ α ∈ Set.Icc (0 : ℝ) 1,
        cornerBox c P₁ P₂ ord' (qOpt ord' α) := by
  intro r hr
  rw [mem_cornerBox_iff] at hr
  simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop]
  by_cases hsum0 : r.1 + r.2 = 0
  · have hr1 : r.1 = 0 := by linarith [hr.1.1, hr.2.1]
    have hr2 : r.2 = 0 := by linarith [hr.1.1, hr.2.1]
    refine ⟨ord, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [mem_cornerBox_iff, hr1, hr2]
    exact ⟨⟨le_rfl, sicUserRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos 0⟩,
      ⟨le_rfl, sicUserRate_nonneg c _ ord hP₁ hP₂ hc.σSq_pos 1⟩⟩
  · have hsum_pos : 0 < r.1 + r.2 :=
      lt_of_le_of_ne (add_nonneg hr.1.1 hr.2.1) (Ne.symm hsum0)
    let rFirst : ℝ := if ord.firstUser = 0 then r.1 else r.2
    let rSecond : ℝ := if ord.secondUser = 0 then r.1 else r.2
    have hrFirst_nn : 0 ≤ rFirst := by
      dsimp [rFirst]
      split_ifs
      · exact hr.1.1
      · exact hr.2.1
    have hrSecond_nn : 0 ≤ rSecond := by
      dsimp [rSecond]
      split_ifs
      · exact hr.1.1
      · exact hr.2.1
    have hR_eq : rFirst + rSecond = r.1 + r.2 := by
      cases ord <;> simp [rFirst, rSecond, add_comm]
    let R : ℝ := r.1 + r.2
    let α : ℝ := rFirst / R
    have hα0 : 0 ≤ α := div_nonneg hrFirst_nn hsum_pos.le
    have hα1 : α ≤ 1 := (div_le_one hsum_pos).mpr (by linarith [hR_eq, hrSecond_nn])
    have hα_mem : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα0, hα1⟩
    have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have hαR : α * R = rFirst := by
      dsimp [α, R]
      field_simp [hsum_pos.ne']
    have h1αR : (1 - α) * R = rSecond := by
      have hsub : (1 - α) * R = R - α * R := by ring
      rw [hsub, hαR]
      dsimp [R]
      linarith [hR_eq]
    have hrFirst_le : rFirst ≤ sicFirstRate c q ord P₁ P₂ := by
      cases ord
      · simpa [rFirst, sicUserRate_orderI_one] using hr.2.2
      · simpa [rFirst, sicUserRate_orderII_zero] using hr.1.2
    have hrSecond_le : rSecond ≤ sicSecondRate c q ord P₁ P₂ := by
      cases ord
      · simpa [rSecond, sicUserRate_orderI_zero] using hr.1.2
      · simpa [rSecond, sicUserRate_orderII_one] using hr.2.2
    have hfeas : IsSimplifiedRateProfileFeasible c ord α P₁ P₂ q R := by
      rw [isSimplifiedRateProfileFeasible_iff]
      exact ⟨hq, hsum_pos.le, hαR.symm ▸ hrFirst_le, h1αR.symm ▸ hrSecond_le⟩
    obtain ⟨hopt_feas, hopt_max⟩ := hqOpt ord α hα_mem
    have hR_le : R ≤ ROpt ord α := hopt_max q R hfeas
    rw [isSimplifiedRateProfileFeasible_iff] at hopt_feas
    have hopt_first : rFirst ≤ sicFirstRate c (qOpt ord α) ord P₁ P₂ := by
      have h1 : α * R ≤ α * ROpt ord α := mul_le_mul_of_nonneg_left hR_le hα0
      linarith [hαR, hopt_feas.2.2.1]
    have hopt_second : rSecond ≤ sicSecondRate c (qOpt ord α) ord P₁ P₂ := by
      have h2 : (1 - α) * R ≤ (1 - α) * ROpt ord α := mul_le_mul_of_nonneg_left hR_le h1α_nn
      linarith [h1αR, hopt_feas.2.2.2]
    refine ⟨ord, α, hα_mem, ?_⟩
    rw [mem_cornerBox_iff]
    cases ord
    · rw [sicUserRate_orderI_zero, sicUserRate_orderI_one]
      simp only [rFirst, rSecond, DecodingOrder.firstUser_orderI, DecodingOrder.secondUser_orderI,
        Fin.isValue, one_ne_zero, ↓reduceIte] at hopt_first hopt_second
      exact ⟨⟨hr.1.1, hopt_second⟩, ⟨hr.2.1, hopt_first⟩⟩
    · rw [sicUserRate_orderII_zero, sicUserRate_orderII_one]
      simp only [rFirst, rSecond, DecodingOrder.firstUser_orderII, DecodingOrder.secondUser_orderII,
        Fin.isValue, one_ne_zero, ↓reduceIte] at hopt_first hopt_second
      exact ⟨⟨hr.1.1, hopt_first⟩, ⟨hr.2.1, hopt_second⟩⟩

/-- Rate-profile characterization of the full uplink capacity region: for any family of optimal
simplified rate-profile solutions `(qOpt ord α, ROpt ord α)` over all `ord : DecodingOrder` and
`α ∈ [0, 1]`, `uplinkCapacityRegion c N P₁ P₂` equals the convex hull of the corresponding SIC
corner boxes. -/
theorem uplinkCapacityRegion_eq_convexHull_rateProfile_of_optimal (c : WaveguideConfig)
    (N : ℕ) (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (qOpt : DecodingOrder → ℝ → (Fin N → ℝ)) (ROpt : DecodingOrder → ℝ → ℝ)
    (hqOpt : ∀ ord, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      IsSimplifiedRateProfileOptimal c ord α P₁ P₂ (qOpt ord α) (ROpt ord α)) :
    uplinkCapacityRegion c N P₁ P₂ =
      convexHull ℝ
        (⋃ ord : DecodingOrder, ⋃ α ∈ Set.Icc (0 : ℝ) 1,
          cornerBox c P₁ P₂ ord (qOpt ord α)) := by
  apply Set.Subset.antisymm
  · rw [uplinkCapacityRegion_def]
    refine convexHull_min ?_ (convex_convexHull ℝ _)
    intro r hr
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop] at hr
    rcases hr with ⟨q, hq, hrq⟩
    rw [uplinkSpecificCapacityRegion_eq_convexHull_cornerBox c hP₁ hP₂ hc.σSq_pos q] at hrq
    refine convexHull_min ?_ (convex_convexHull ℝ _) hrq
    exact Set.union_subset
      ((cornerBox_subset_iUnion_optimal_cornerBox c hc hP₁ hP₂ qOpt ROpt hqOpt .orderI hq).trans
        (subset_convexHull ℝ _))
      ((cornerBox_subset_iUnion_optimal_cornerBox c hc hP₁ hP₂ qOpt ROpt hqOpt .orderII hq).trans
        (subset_convexHull ℝ _))
  · refine convexHull_min ?_ ?_
    · intro r hr
      simp only [Set.mem_iUnion, Set.mem_Icc, exists_prop] at hr
      rcases hr with ⟨ord, α, hα, hrbox⟩
      have hq_feas : IsFeasibleBeamformer c (qOpt ord α) := (hqOpt ord α hα).1.1
      have hsub := cornerBox_subset_uplinkSpecificCapacityRegion c hP₁ hP₂ hc.σSq_pos ord
        (qOpt ord α) hrbox
      rw [uplinkCapacityRegion_def]
      exact subset_convexHull ℝ _ (Set.mem_biUnion hq_feas hsub)
    · rw [uplinkCapacityRegion_def]
      exact convex_convexHull ℝ _

/-- Rate-profile characterization of `uplinkCapacityRegion c N P₁ P₂` specialized to the canonical
selector `rateProfileOptBeamformer`. -/
theorem uplinkCapacityRegion_eq_convexHull_rateProfile (c : WaveguideConfig) (N : ℕ)
    (hc : c.IsAdmissible) {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂)
    (hne : {q : Fin N → ℝ | IsFeasibleBeamformer c q}.Nonempty) :
    uplinkCapacityRegion c N P₁ P₂ =
      convexHull ℝ
        (⋃ ord : DecodingOrder, ⋃ α ∈ Set.Icc (0 : ℝ) 1,
          cornerBox c P₁ P₂ ord (rateProfileOptBeamformer c hc hP₁ hP₂ hne ord α)) :=
  uplinkCapacityRegion_eq_convexHull_rateProfile_of_optimal c N hc hP₁ hP₂
    (rateProfileOptBeamformer c hc hP₁ hP₂ hne)
    (rateProfileOptRate c hc hP₁ hP₂ hne)
    (fun ord _ hα ↦ isSimplifiedRateProfileOptimal_rateProfileOptBeamformer c hc hP₁ hP₂ hne ord hα)

/-! ### Compactness and Pareto non-vacuity of the uplink capacity region -/

/-- For an admissible waveguide configuration and nonnegative transmit powers `P₁, P₂`, the full
uplink capacity region `uplinkCapacityRegion c N P₁ P₂` is compact. -/
theorem isCompact_uplinkCapacityRegion (c : WaveguideConfig) (N : ℕ) (hc : c.IsAdmissible)
    {P₁ P₂ : ℝ} (hP₁ : 0 ≤ P₁) (hP₂ : 0 ≤ P₂) :
    IsCompact (uplinkCapacityRegion c N P₁ P₂) := by
  rw [uplinkCapacityRegion_def]
  set K : Set (Fin N → ℝ) := {q : Fin N → ℝ | IsFeasibleBeamformer c q}
  have hK : IsCompact K := isCompact_isFeasibleBeamformer c
  rcases K.eq_empty_or_nonempty with hK_empty | hK_ne
  · simp [hK_empty]
  · obtain ⟨q₁, _, hq₁_max⟩ := hK.exists_isMaxOn hK_ne
      (continuous_perUserRate c 0 hc.d_pos hc.σSq_pos hP₁).continuousOn
    obtain ⟨q₂, _, hq₂_max⟩ := hK.exists_isMaxOn hK_ne
      (continuous_perUserRate c 1 hc.d_pos hc.σSq_pos hP₂).continuousOn
    set M₁ : ℝ := perUserRate c P₁ q₁ 0
    set M₂ : ℝ := perUserRate c P₂ q₂ 1
    set B : Set ((Fin N → ℝ) × (ℝ × ℝ)) := K ×ˢ (Set.Icc 0 M₁ ×ˢ Set.Icc 0 M₂)
    set G : Set ((Fin N → ℝ) × (ℝ × ℝ)) :=
      {p | p.1 ∈ K ∧ p.2 ∈ uplinkSpecificCapacityRegion c P₁ P₂ p.1}
    have hB : IsCompact B := hK.prod (isCompact_Icc.prod isCompact_Icc)
    have hG_sub : G ⊆ B := by
      rintro ⟨q, r⟩ ⟨hq, hr⟩
      rw [mem_uplinkSpecificCapacityRegion_iff] at hr
      exact ⟨hq, ⟨hr.1, hr.2.2.1.trans (hq₁_max hq)⟩, ⟨hr.2.1, hr.2.2.2.1.trans (hq₂_max hq)⟩⟩
    have hG_closed : IsClosed G := by
      have h1 : IsClosed {p : (Fin N → ℝ) × (ℝ × ℝ) | p.1 ∈ K} :=
        hK.isClosed.preimage continuous_fst
      have h2 : IsClosed {p : (Fin N → ℝ) × (ℝ × ℝ) | (0 : ℝ) ≤ p.2.1} :=
        isClosed_le continuous_const (continuous_fst.comp continuous_snd)
      have h3 : IsClosed {p : (Fin N → ℝ) × (ℝ × ℝ) | (0 : ℝ) ≤ p.2.2} :=
        isClosed_le continuous_const (continuous_snd.comp continuous_snd)
      have h4 : IsClosed {p : (Fin N → ℝ) × (ℝ × ℝ) | p.2.1 ≤ perUserRate c P₁ p.1 0} :=
        isClosed_le (continuous_fst.comp continuous_snd)
          ((continuous_perUserRate c 0 hc.d_pos hc.σSq_pos hP₁).comp continuous_fst)
      have h5 : IsClosed {p : (Fin N → ℝ) × (ℝ × ℝ) | p.2.2 ≤ perUserRate c P₂ p.1 1} :=
        isClosed_le (continuous_snd.comp continuous_snd)
          ((continuous_perUserRate c 1 hc.d_pos hc.σSq_pos hP₂).comp continuous_fst)
      have h6 : IsClosed {p : (Fin N → ℝ) × (ℝ × ℝ) |
          p.2.1 + p.2.2 ≤ sumRateBound c P₁ P₂ p.1} :=
        isClosed_le ((continuous_fst.comp continuous_snd).add
          (continuous_snd.comp continuous_snd))
          ((continuous_sumRateBound c hc.d_pos hc.σSq_pos hP₁ hP₂).comp continuous_fst)
      have hG_eq : G = {p | p.1 ∈ K} ∩ {p | (0 : ℝ) ≤ p.2.1} ∩ {p | (0 : ℝ) ≤ p.2.2} ∩
          {p | p.2.1 ≤ perUserRate c P₁ p.1 0} ∩ {p | p.2.2 ≤ perUserRate c P₂ p.1 1} ∩
          {p | p.2.1 + p.2.2 ≤ sumRateBound c P₁ P₂ p.1} := by
        ext ⟨q, r⟩
        simp only [G, Set.mem_inter_iff, Set.mem_ofPred_eq, mem_uplinkSpecificCapacityRegion_iff]
        tauto
      rw [hG_eq]
      exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6
    have hG_comp : IsCompact G := hB.of_isClosed_subset hG_closed hG_sub
    have hU_eq : (⋃ q ∈ K, uplinkSpecificCapacityRegion c P₁ P₂ q) = Prod.snd '' G := by
      ext r
      constructor
      · intro hr
        simp only [Set.mem_iUnion, exists_prop] at hr
        rcases hr with ⟨q, hq, hrq⟩
        exact ⟨(q, r), ⟨hq, hrq⟩, rfl⟩
      · rintro ⟨⟨q, r'⟩, ⟨hq, hr'⟩, rfl⟩
        exact Set.mem_biUnion hq hr'
    rw [hU_eq]
    exact (hG_comp.image continuous_snd).convexHull

/-- Non-vacuity witness: on `benchConfig` with `N = 1` and `P₁ = P₂ = 1 / 100`, the uplink
capacity region admits a strictly positive Pareto-optimal rate pair. -/
theorem exists_isParetoOptimal_nonzero_benchConfig :
    ∃ r : ℝ × ℝ, 0 < r.1 ∧ 0 < r.2 ∧
      IsParetoOptimal (uplinkCapacityRegion benchConfig 1 (1 / 100) (1 / 100)) r := by
  have hc : benchConfig.IsAdmissible := benchConfig_isAdmissible
  have hP : (0 : ℝ) < 1 / 100 := by norm_num
  set C : Set (ℝ × ℝ) := uplinkCapacityRegion benchConfig 1 (1 / 100) (1 / 100)
  have hC_comp : IsCompact C := isCompact_uplinkCapacityRegion benchConfig 1 hc hP.le hP.le
  set q₀ : Fin 1 → ℝ := fun _ ↦ benchConfig.qF
  have hq₀ : IsFeasibleBeamformer benchConfig q₀ :=
    (isFeasibleBeamformer_fin_one_iff benchConfig q₀).mpr hc.qF_mem_Icc
  have hch_pos : ∀ k : Fin 2, 0 < ‖effectiveChannel benchConfig q₀ k‖ ^ 2 := by
    intro k
    rw [normSq_effectiveChannel_single hc.η_pos.le]
    exact div_pos hc.η_pos (hc.lateralDistSq_add_sq_pos k benchConfig.qF)
  set r₀ : ℝ × ℝ :=
    (sicSecondRate benchConfig q₀ .orderI (1 / 100) (1 / 100),
      sicFirstRate benchConfig q₀ .orderI (1 / 100) (1 / 100))
  have hr₀_1 : 0 < r₀.1 := by
    dsimp [r₀]
    rw [sicSecondRate_orderI]
    exact Real.logb_pos (by norm_num) (by
      linarith [div_pos (mul_pos hP (hch_pos 0)) hc.σSq_pos])
  have hr₀_2 : 0 < r₀.2 := by
    dsimp [r₀]
    rw [sicFirstRate_orderI]
    have hden : 0 < (1 / 100 : ℝ) * ‖effectiveChannel benchConfig q₀ 0‖ ^ 2 + benchConfig.σSq :=
      add_pos (mul_pos hP (hch_pos 0)) hc.σSq_pos
    exact Real.logb_pos (by norm_num) (by
      linarith [div_pos (mul_pos hP (hch_pos 1)) hden])
  have hr₀_mem : r₀ ∈ C := by
    have hbox : r₀ ∈ cornerBox benchConfig (1 / 100) (1 / 100) .orderI q₀ := by
      rw [mem_cornerBox_iff, sicUserRate_orderI_zero, sicUserRate_orderI_one]
      exact ⟨⟨hr₀_1.le, le_rfl⟩, ⟨hr₀_2.le, le_rfl⟩⟩
    have hspec : r₀ ∈ uplinkSpecificCapacityRegion benchConfig (1 / 100) (1 / 100) q₀ :=
      cornerBox_subset_uplinkSpecificCapacityRegion benchConfig hP.le hP.le hc.σSq_pos .orderI q₀
        hbox
    dsimp [C]
    rw [uplinkCapacityRegion_def]
    exact subset_convexHull ℝ _ (Set.mem_biUnion hq₀ hspec)
  set D : Set (ℝ × ℝ) := C ∩ (Set.Ici r₀.1 ×ˢ Set.Ici r₀.2)
  have hD_comp : IsCompact D :=
    hC_comp.inter_right (isClosed_Ici.prod isClosed_Ici)
  have hD_ne : D.Nonempty := ⟨r₀, hr₀_mem, ⟨le_rfl, le_rfl⟩⟩
  obtain ⟨r, hrD, hrmax⟩ :=
    hD_comp.exists_isMaxOn hD_ne (continuous_fst.add continuous_snd).continuousOn
  refine ⟨r, hr₀_1.trans_le hrD.2.1, hr₀_2.trans_le hrD.2.2, hrD.1, ?_⟩
  intro r' hr'C h1 h2
  have hr'D : r' ∈ D := ⟨hr'C, ⟨hrD.2.1.trans h1, hrD.2.2.trans h2⟩⟩
  have hsum_le : r'.1 + r'.2 ≤ r.1 + r.2 := hrmax hr'D
  exact Prod.ext (by linarith) (by linarith)

/-! ### Counterexamples to fixing full power in the rate-profile problem -/

private lemma benchConfig_lateralDistSq_zero : benchConfig.lateralDistSq 0 = 10 := by
  rw [WaveguideConfig.lateralDistSq_def, WaveguideConfig.userY_zero, benchConfig_def]
  norm_num

private lemma benchConfig_lateralDistSq_one : benchConfig.lateralDistSq 1 = 10 := by
  rw [WaveguideConfig.lateralDistSq_def, WaveguideConfig.userY_one, benchConfig_def]
  norm_num

private lemma benchConfig_normSq_zero_le (q' : Fin 1 → ℝ) :
    ‖effectiveChannel benchConfig q' 0‖ ^ 2 ≤ benchConfig.η / 10 := by
  have hq : q' = fun _ : Fin 1 ↦ q' 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  rw [hq, normSq_effectiveChannel_single benchConfig_isAdmissible.η_pos.le (q' 0) 0,
    benchConfig_lateralDistSq_zero]
  exact div_le_div_of_nonneg_left benchConfig_isAdmissible.η_pos.le (by norm_num)
    (by linarith [sq_nonneg (benchConfig.userX 0 - q' 0)])

private lemma benchConfig_normSq_one_ge {q' : Fin 1 → ℝ}
    (hq' : IsFeasibleBeamformer benchConfig q') :
    benchConfig.η / 266 ≤ ‖effectiveChannel benchConfig q' 1‖ ^ 2 := by
  have hq : q' = fun _ : Fin 1 ↦ q' 0 := funext fun i ↦ by rw [Fin.eq_zero i]
  have hq'_mem : q' 0 ∈ Set.Icc benchConfig.q₀ benchConfig.qₘₐₓ :=
    (isFeasibleBeamformer_fin_one_iff benchConfig q').mp hq'
  have hq₀ : benchConfig.q₀ = -11 := by rw [benchConfig_def]
  have hqₘ : benchConfig.qₘₐₓ = 11 := by rw [benchConfig_def]
  have hx₂ : benchConfig.userX 1 = 5 := by rw [WaveguideConfig.userX_one, benchConfig_def]
  have hlo : (-11 : ℝ) ≤ q' 0 := hq₀ ▸ hq'_mem.1
  have hhi : q' 0 ≤ (11 : ℝ) := hqₘ ▸ hq'_mem.2
  have hsq : (5 - q' 0) ^ 2 ≤ 256 := by nlinarith
  rw [hq, normSq_effectiveChannel_single benchConfig_isAdmissible.η_pos.le (q' 0) 1,
    benchConfig_lateralDistSq_one, hx₂]
  exact div_le_div_of_nonneg_left benchConfig_isAdmissible.η_pos.le (by positivity)
    (by linarith)

private lemma benchConfig_normSq_at_x₁ :
    ‖effectiveChannel benchConfig (fun _ : Fin 1 ↦ benchConfig.x₁) 0‖ ^ 2 = benchConfig.η / 10 ∧
      ‖effectiveChannel benchConfig (fun _ : Fin 1 ↦ benchConfig.x₁) 1‖ ^ 2 =
        benchConfig.η / 110 := by
  have hc := benchConfig_isAdmissible
  constructor
  · rw [normSq_effectiveChannel_single hc.η_pos.le, benchConfig_lateralDistSq_zero,
      WaveguideConfig.userX_zero]
    norm_num
  · rw [normSq_effectiveChannel_single hc.η_pos.le, benchConfig_lateralDistSq_one,
      WaveguideConfig.userX_one]
    have hx : benchConfig.x₂ - benchConfig.x₁ = 10 := by
      rw [benchConfig_def]
      norm_num
    rw [hx]
    norm_num

private lemma benchConfig_σSq_lt_inter :
    benchConfig.σSq < (1 / 10 : ℝ) * (((1 / 100 : ℝ) / 4) * (benchConfig.η / 110)) := by
  have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_pos, Real.pi_lt_four]
  have hη_eq : benchConfig.η = (3 / 280 : ℝ) ^ 2 / (16 * Real.pi ^ 2) := by rw [benchConfig_def]
  have hσ_eq : benchConfig.σSq = (1 : ℝ) / 10 ^ 12 := by rw [benchConfig_def]
  have hη : (9 : ℝ) / 20070400 < benchConfig.η := by
    rw [hη_eq, lt_div_iff₀ (by positivity)]
    nlinarith
  rw [hσ_eq]
  linarith

private lemma benchConfig_sicFirstRate_full_lt {q' : Fin 1 → ℝ}
    (hq' : IsFeasibleBeamformer benchConfig q') :
    sicFirstRate benchConfig q' .orderII (1 / 100) (1 / 100) < Real.logb 2 (1 + 27) := by
  have hc := benchConfig_isAdmissible
  have h0 := benchConfig_normSq_zero_le q'
  have h1 := benchConfig_normSq_one_ge hq'
  rw [sicFirstRate_orderII]
  have hden : 0 < (1 / 100 : ℝ) * ‖effectiveChannel benchConfig q' 1‖ ^ 2 + benchConfig.σSq :=
    add_pos_of_nonneg_of_pos (mul_nonneg (by norm_num) (sq_nonneg _)) hc.σSq_pos
  have harg_pos : 0 < 1 + ((1 / 100 : ℝ) * ‖effectiveChannel benchConfig q' 0‖ ^ 2) /
      ((1 / 100 : ℝ) * ‖effectiveChannel benchConfig q' 1‖ ^ 2 + benchConfig.σSq) := by
    have hnn : 0 ≤ (1 / 100 : ℝ) * ‖effectiveChannel benchConfig q' 0‖ ^ 2 :=
      mul_nonneg (by norm_num) (sq_nonneg _)
    linarith [div_nonneg hnn hden.le]
  apply Real.logb_lt_logb (by norm_num) harg_pos
  have hfrac : ((1 / 100 : ℝ) * ‖effectiveChannel benchConfig q' 0‖ ^ 2) /
      ((1 / 100 : ℝ) * ‖effectiveChannel benchConfig q' 1‖ ^ 2 + benchConfig.σSq) < 27 := by
    rw [div_lt_iff₀ hden]
    nlinarith [hc.η_pos, hc.σSq_pos]
  linarith

private lemma benchConfig_sicFirstRate_quarter_gt :
    Real.logb 2 (1 + 27) <
      sicFirstRate benchConfig (fun _ : Fin 1 ↦ benchConfig.x₁) .orderII (1 / 100)
        ((1 / 100) / 4) := by
  have hc := benchConfig_isAdmissible
  rw [sicFirstRate_orderII, benchConfig_normSq_at_x₁.1, benchConfig_normSq_at_x₁.2]
  have hden : 0 < ((1 / 100 : ℝ) / 4) * (benchConfig.η / 110) + benchConfig.σSq := by
    linarith [hc.η_pos, hc.σSq_pos]
  apply Real.logb_lt_logb (by norm_num) (by norm_num)
  have hfrac : (27 : ℝ) < ((1 / 100 : ℝ) * (benchConfig.η / 10)) /
      (((1 / 100 : ℝ) / 4) * (benchConfig.η / 110) + benchConfig.σSq) := by
    rw [lt_div_iff₀ hden]
    linarith [hc.η_pos, benchConfig_σSq_lt_inter]
  linarith

/-- Boundary counterexample (`α = 1`, `p₂ = 0`): for a fixed decoding order and rate-profile
factor, solving the full-power simplified rate-profile program can yield a strictly smaller sum
rate than a feasible point of the variable-power general rate-profile program. -/
theorem rateProfile_eq15_to_eq16_counterexample :
    ∃ (c : WaveguideConfig) (ord : DecodingOrder) (α P₁ P₂ : ℝ) (q : Fin 1 → ℝ) (R p₁ p₂ : ℝ)
      (qSim : Fin 1 → ℝ) (RSim : ℝ),
      c.IsAdmissible ∧ 0 < P₁ ∧ 0 < P₂ ∧ α ∈ Set.Icc (0 : ℝ) 1 ∧
        IsRateProfileFeasible c ord α P₁ P₂ q R p₁ p₂ ∧
        IsSimplifiedRateProfileOptimal c ord α P₁ P₂ qSim RSim ∧
        RSim < R ∧
        ¬ IsRateProfileOptimal c ord α P₁ P₂ qSim RSim P₁ P₂ := by
  have hc : benchConfig.IsAdmissible := benchConfig_isAdmissible
  have hP : (0 : ℝ) < 1 / 100 := by norm_num
  set P₁ : ℝ := 1 / 100
  set P₂ : ℝ := 1 / 100
  set q : Fin 1 → ℝ := fun _ ↦ benchConfig.x₁
  set R : ℝ := sicFirstRate benchConfig q .orderII P₁ 0
  have hq_feas : IsFeasibleBeamformer benchConfig q :=
    (isFeasibleBeamformer_fin_one_iff benchConfig q).mpr (hc.userX_mem_Icc 0)
  have hR_nn : 0 ≤ R := sicFirstRate_nonneg benchConfig q .orderII hP.le le_rfl hc.σSq_pos
  have hfeas : IsRateProfileFeasible benchConfig .orderII 1 P₁ P₂ q R P₁ 0 := by
    rw [isRateProfileFeasible_iff]
    refine ⟨hq_feas, hR_nn, ⟨hP.le, le_rfl⟩, ⟨le_rfl, hP.le⟩, by linarith, ?_⟩
    simpa using sicSecondRate_nonneg benchConfig q .orderII hP.le le_rfl hc.σSq_pos
  obtain ⟨qSim, RSim, hSimOpt⟩ := exists_isSimplifiedRateProfileOptimal benchConfig hc .orderII
    (α := 1) ⟨zero_le_one, le_rfl⟩ hP.le hP.le (nonempty_isFeasibleBeamformer_single hc)
  have hSim_lt : RSim < Real.logb 2 (1 + 27) := by
    have h1 : RSim ≤ sicFirstRate benchConfig qSim .orderII P₁ P₂ := by
      simpa using hSimOpt.1.2.2.1
    exact h1.trans_lt (benchConfig_sicFirstRate_full_lt hSimOpt.1.1)
  have hR_gt : Real.logb 2 (1 + 27) < R := by
    have hmono : sicFirstRate benchConfig q .orderII P₁ (P₂ / 4) ≤ R := by
      dsimp [R]
      rw [sicFirstRate_orderII, sicFirstRate_orderII, benchConfig_normSq_at_x₁.1,
        benchConfig_normSq_at_x₁.2]
      have hden : 0 < (P₂ / 4) * (benchConfig.η / 110) + benchConfig.σSq := by
        linarith [hc.η_pos, hc.σSq_pos]
      have hpos : 0 < 1 + (P₁ * (benchConfig.η / 10)) /
          ((P₂ / 4) * (benchConfig.η / 110) + benchConfig.σSq) := by
        have hnum : 0 ≤ P₁ * (benchConfig.η / 10) :=
          mul_nonneg hP.le (div_nonneg hc.η_pos.le (by norm_num))
        linarith [div_nonneg hnum hden.le]
      apply Real.logb_le_logb_of_le (by norm_num) hpos
      have hdiv : (P₁ * (benchConfig.η / 10)) /
            ((P₂ / 4) * (benchConfig.η / 110) + benchConfig.σSq) ≤
          (P₁ * (benchConfig.η / 10)) / (0 * (benchConfig.η / 110) + benchConfig.σSq) :=
        div_le_div_of_nonneg_left
          (mul_nonneg hP.le (div_nonneg hc.η_pos.le (by norm_num)))
          (by linarith [hc.σSq_pos])
          (by linarith [hc.η_pos])
      linarith
    exact benchConfig_sicFirstRate_quarter_gt.trans_le hmono
  have hlt : RSim < R := hSim_lt.trans hR_gt
  refine ⟨benchConfig, .orderII, 1, P₁, P₂, q, R, P₁, 0, qSim, RSim,
    hc, hP, hP, ⟨zero_le_one, le_rfl⟩, hfeas, hSimOpt, hlt, ?_⟩
  intro hopt
  have hle : R ≤ RSim := hopt.2 q R P₁ 0 hfeas
  linarith

/-- Interior counterexample (`α ∈ (0, 1)`, `0 < p₂ < P₂`): even with an interior rate-profile
factor and strictly positive transmit powers for both users, fixing full powers `(P₁, P₂)` in the
rate-profile program can yield a strictly smaller sum rate than the variable-power program. -/
theorem rateProfile_eq15_to_eq16_counterexample_interior :
    ∃ (c : WaveguideConfig) (ord : DecodingOrder) (α P₁ P₂ : ℝ) (q : Fin 1 → ℝ) (R p₁ p₂ : ℝ)
      (qSim : Fin 1 → ℝ) (RSim : ℝ),
      c.IsAdmissible ∧ 0 < P₁ ∧ 0 < P₂ ∧ α ∈ Set.Ioo (0 : ℝ) 1 ∧
        0 < p₁ ∧ p₁ ≤ P₁ ∧ 0 < p₂ ∧ p₂ < P₂ ∧
        IsRateProfileFeasible c ord α P₁ P₂ q R p₁ p₂ ∧
        IsSimplifiedRateProfileOptimal c ord α P₁ P₂ qSim RSim ∧
        RSim < R ∧
        ¬ IsRateProfileOptimal c ord α P₁ P₂ qSim RSim P₁ P₂ := by
  have hc : benchConfig.IsAdmissible := benchConfig_isAdmissible
  have hP : (0 : ℝ) < 1 / 100 := by norm_num
  set P₁ : ℝ := 1 / 100
  set P₂ : ℝ := 1 / 100
  set p₂ : ℝ := P₂ / 4
  set q : Fin 1 → ℝ := fun _ ↦ benchConfig.x₁
  set r₁ : ℝ := sicFirstRate benchConfig q .orderII P₁ p₂
  set r₂ : ℝ := sicSecondRate benchConfig q .orderII P₁ p₂
  set R : ℝ := r₁ + r₂
  set α : ℝ := r₁ / R
  have hp₂_pos : 0 < p₂ := by dsimp [p₂, P₂]; norm_num
  have hp₂_lt : p₂ < P₂ := by dsimp [p₂, P₂]; norm_num
  have hr₁_gt : Real.logb 2 (1 + 27) < r₁ := benchConfig_sicFirstRate_quarter_gt
  have hr₁_pos : 0 < r₁ :=
    (Real.logb_pos (by norm_num) (by norm_num)).trans hr₁_gt
  have hr₂_pos : 0 < r₂ := by
    dsimp [r₂]
    rw [sicSecondRate_orderII, benchConfig_normSq_at_x₁.2]
    have hterm : 0 < p₂ * (benchConfig.η / 110) / benchConfig.σSq :=
      div_pos (mul_pos hp₂_pos (div_pos hc.η_pos (by norm_num))) hc.σSq_pos
    exact Real.logb_pos (by norm_num) (by linarith)
  have hR_pos : 0 < R := add_pos hr₁_pos hr₂_pos
  have hα_pos : 0 < α := div_pos hr₁_pos hR_pos
  have hα_lt : α < 1 := (div_lt_one hR_pos).mpr (by dsimp [R]; linarith)
  have hα_Ioo : α ∈ Set.Ioo (0 : ℝ) 1 := ⟨hα_pos, hα_lt⟩
  have hα_Icc : α ∈ Set.Icc (0 : ℝ) 1 := ⟨hα_pos.le, hα_lt.le⟩
  have hαR : α * R = r₁ := div_mul_cancel₀ r₁ hR_pos.ne'
  have h1αR : (1 - α) * R = r₂ := by
    have hsub : (1 - α) * R = R - α * R := by ring
    rw [hsub, hαR]
    dsimp [R]
    ring
  have hq_feas : IsFeasibleBeamformer benchConfig q :=
    (isFeasibleBeamformer_fin_one_iff benchConfig q).mpr (hc.userX_mem_Icc 0)
  have hfeas : IsRateProfileFeasible benchConfig .orderII α P₁ P₂ q R P₁ p₂ := by
    rw [isRateProfileFeasible_iff]
    exact ⟨hq_feas, hR_pos.le, ⟨hP.le, le_rfl⟩, ⟨hp₂_pos.le, hp₂_lt.le⟩,
      hαR.le, h1αR.le⟩
  obtain ⟨qSim, RSim, hSimOpt⟩ := exists_isSimplifiedRateProfileOptimal benchConfig hc .orderII
    hα_Icc hP.le hP.le (nonempty_isFeasibleBeamformer_single hc)
  have hSim_lt : α * RSim < α * R := by
    have h1 : α * RSim ≤ sicFirstRate benchConfig qSim .orderII P₁ P₂ := hSimOpt.1.2.2.1
    have h2 : sicFirstRate benchConfig qSim .orderII P₁ P₂ < Real.logb 2 (1 + 27) :=
      benchConfig_sicFirstRate_full_lt hSimOpt.1.1
    rw [hαR]
    exact (h1.trans_lt h2).trans hr₁_gt
  have hlt : RSim < R := lt_of_mul_lt_mul_left hSim_lt hα_pos.le
  refine ⟨benchConfig, .orderII, α, P₁, P₂, q, R, P₁, p₂, qSim, RSim,
    hc, hP, hP, hα_Ioo, hP, le_rfl, hp₂_pos, hp₂_lt, hfeas, hSimOpt, hlt, ?_⟩
  intro hopt
  have hle : R ≤ RSim := hopt.2 q R P₁ p₂ hfeas
  linarith

end Papers.arxiv_2506_14298

end
