module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kateryna Akbash, Ivan Matsak, "On
   asymptotic behavior of almost surely extreme values of independent random variables",
   arXiv:2503.20487, https://arxiv.org/abs/2503.20487. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2503_20487/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.Independence.ZeroOne
public import PaperLib.Probability.Independence.IIDSample
public import Papers.arxiv_2503_20487.Defs
public import Papers.arxiv_2503_20487.LowerAsymptotics
public import Papers.arxiv_2503_20487.RecordHits
public import Papers.arxiv_2503_20487.UpperAsymptotics

import PaperLib.Probability.BorelCantelli.FatouSet
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Exact Lower Hits, Asymptotic Stabilization Corollaries, and Ultra-Slow Step Hazards

This module completes the core asymptotic theory for partial maxima
$\bar{\xi}_n = \max_{0 \le i < n} \xi_i$ of independent identically distributed discrete random
variables supported on $\mathbb{N}$, under standard Lean axioms.

We formalize four groups of results:

1. **Full Corollary 1 and Remark 1(b)**: combining the upper `limsup` stabilization, the lower
   `liminf = -1` stabilization, the nonnegative shift hits ($0 \le l \le m$), and the exact
   $l = -1$ recurrence $\mathbb{P}(\bar{\xi}_n = a_n - 1 \text{ i.o.}) = 1$, together with the fast
   logarithmic tail specialization $r(k) = C \log k + o(\log \log k)$ ($C > 1$).
2. **Theorem 3 (exact lower record hits)**: defining the block-minimum-index event
   $\hat{A}_{k, l} = \{\bar{\xi}_{n_k} = k - l\}$ ($n_k = \lceil \exp(R(k)) \rceil$), proving
   divergence of $\sum_k \mathbb{P}(\hat{A}_{k, l})$ under $r(n)/n \to 0$ and
   $\sum_k \exp(-\exp((l - 1) r(k))) = \infty$, establishing the pairwise quasi-independence bound
   $\mathbb{P}(\hat{A}_{j, l} \cap \hat{A}_{k, l}) \le C_0 \mathbb{P}(\hat{A}_{j, l})
   \mathbb{P}(\hat{A}_{k, l})$ for $1 \le j \le k - l$, and deducing
   $\mathbb{P}(\bar{\xi}_n = a_n - l \text{ i.o.}) = 1$ via Kochen–Stone and Hewitt–Savage.
3. **Corollary 2**: under convergence of $\sum_k \exp(-\exp(j r(k)))$ at $j = m$ and divergence at
   $j = m - 1$, proving $\liminf (\bar{\xi}_n - a_n) = -m$ almost surely, infinite recurrence of
   $\bar{\xi}_n = a_n + l$ for every $l \ge 0$, and (when $r(n)/n \to 0$) infinite recurrence of
   $\bar{\xi}_n = a_n - l$ for all $1 \le l \le m$.
4. **Theorem B(i) (ultra-slowly growing step hazards)**: when $r(n)$ is non-decreasing and
   $r(n) = \chi(n) \log \log n \to \infty$ with $\chi(n) \to 0$, deducing $r(n)/n \to 0$ and
   divergence of both $\sum_k \exp(-j r(k))$ and $\sum_k \exp(-\exp(j r(k)))$ for every
   $j \in \mathbb{N}$, yielding $\mathbb{P}(\bar{\xi}_n = a_n + m \text{ i.o.}) = 1$ for every
   $m \in \mathbb{Z}$.

## Main declarations

* `Papers.arxiv_2503_20487.corollary1`, `Papers.arxiv_2503_20487.remark1b`: full stabilization
  and exact integer shift hitting for Corollary 1 and fast logarithmic tails.
* `Papers.arxiv_2503_20487.lowerBlockHitEvent`,
  `Papers.arxiv_2503_20487.measureReal_lowerBlockHitEvent_eq`,
  `Papers.arxiv_2503_20487.lemma_theorem3_step1_divergent`,
  `Papers.arxiv_2503_20487.measureReal_lowerBlockHitEvent_inter_le_of_le_sub`,
  `Papers.arxiv_2503_20487.lemma_theorem3_step2_second_moment`,
  `Papers.arxiv_2503_20487.theorem3`: exact lower-shift hitting via block-index events.
* `Papers.arxiv_2503_20487.corollary2_part_i`,
  `Papers.arxiv_2503_20487.corollary2_part_ii`, `Papers.arxiv_2503_20487.corollary2`:
  `liminf = -m` stabilization and simultaneous two-sided exact shift hitting.
* `Papers.arxiv_2503_20487.theoremB_part_i`: ultra-slow hazard hitting for all `m : ℤ`.

## Source correspondence

* `main.tex` (`arXiv:2503.20487v1`):
  - Section 1, Remark 1(b), lines 214–225: `remark1b`.
  - Section 1, Corollary 1, lines 254–268 and 515–518:
    `corollary1`.
  - Section 1 & Section 4, Theorem 3 (`\label{t3}`, Eq.
    `\label{f4.1}`–`\label{f4.30}`), lines 303–310 and 696–928: `lowerBlockHitEvent`,
    `measureReal_lowerBlockHitEvent_eq`, `lemma_theorem3_step1_divergent`,
    `measureReal_lowerBlockHitEvent_inter_le_of_le_sub`, `lemma_theorem3_step2_second_moment`,
    `theorem3`.
  - Section 1 & Section 4, Corollary 2, lines
    312–331 and 929–937: `corollary2_part_i`, `corollary2_part_ii`, `corollary2`.
  - Section 1, Theorem B(i), lines 338–349: `theoremB_part_i`.

## Formalization Notes

None in the material formalized in this module (Theorem B(ii) counterexample and
positive-lower-bound repair live in `Papers.arxiv_2503_20487.TheoremBDichotomy`).
-/

public section

open Filter Finset MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2503_20487

/-! ### 1. Full Corollary 1 and Remark 1(b) -/

section Corollary1AndRemark1b

/-- Exact hitting at shift `l = -1` whenever `∑_k exp(-exp(r(k))) < ∞` and `r(n) → ∞`
with `Monotone (stepLogTail ν)`. -/
private lemma measure_frequently_sampleMax_eq_sub_one_of_summable {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1))))) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + (-1)} = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  let E₁ : Set Ω := {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 1}
  let E₂ : Set Ω := {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 2}
  let H : Set Ω :=
    {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + (-1)}
  have hE₁ : μ E₁ = 1 := theorem2_part_i hξ hpos htend
  have hsum2 : Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((2 - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) := by
    simpa using hsum
  have hE₂ : μ E₂ = 0 := theorem2_part_ii_convergent hξ hpos hmono htend one_lt_two hsum2
  have hE₁_meas : MeasurableSet E₁ :=
    measurableSet_frequently_sampleMax_of_measurable hξ.measurable
      (fun n m ↦ (m : ℤ) ≤ (charLevel ν n : ℤ) - 1)
  have hae₁ : ∀ᵐ ω ∂μ, ω ∈ E₁ := by
    rw [ae_iff]
    change μ E₁ᶜ = 0
    rw [prob_compl_eq_one_sub hE₁_meas, hE₁, tsub_self]
  have hae₂ : ∀ᵐ ω ∂μ, ω ∉ E₂ := by
    rw [ae_iff]
    have hEq : {ω : Ω | ¬ ω ∉ E₂} = E₂ := by ext ω; simp
    rwa [hEq]
  have hsub : E₁ ∩ E₂ᶜ ⊆ H := fun ω ⟨h1, h2⟩ ↦ by
    have h2' : ∀ᶠ n in atTop, ¬ (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - 2 :=
      not_frequently.mp h2
    refine (h1.and_eventually h2').mono fun n ⟨hn_le, hn_gt⟩ ↦ ?_
    omega
  have hae_H : ∀ᵐ ω ∂μ, ω ∈ H := (hae₁.and hae₂).mono fun ω hω ↦ hsub hω
  have hc : μ Hᶜ = 0 := ae_iff.mp hae_H
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (H ∪ Hᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ H + μ Hᶜ := measure_union_le H Hᶜ
    _ = μ H := by rw [hc, add_zero]

/-- Full Corollary 1: for `1 ≤ m`, under `Monotone (stepLogTail ν)` and `stepLogTail ν n → ∞`, if
`∑_k exp(-m * r(k + 1))` converges and `∑_k exp(-(m - 1) * r(k + 1))` diverges, then:
(i) `limsup_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = m` and
`liminf_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = -1` with probability `1`; and
(ii) for every integer `l` with `-1 ≤ l ≤ m`,
`μ {ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1`. -/
theorem corollary1 {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {m : ℕ} (hm : 1 ≤ m)
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-(m : ℝ) * stepLogTail ν (k + 1))))
    (hdiv : ¬ Summable (fun k : ℕ ↦ Real.exp (-((m - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) :
    μ {ω : Ω | Filter.limsup
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
          ((m : ℝ) : EReal)} = 1 ∧
      μ {ω : Ω | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
          ((-1 : ℝ) : EReal)} = 1 ∧
      ∀ l : ℤ, -1 ≤ l → l ≤ (m : ℤ) →
        μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1 := by
  have hsum_exp : Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1)))) :=
    summable_exp_neg_exp_stepLogTail_of_summable_exp_neg_mul htend hsum
  refine ⟨corollary1_limsup hξ hpos hmono htend hm hsum hdiv,
    (theoremA_part_ii hξ hpos hmono htend).mpr hsum_exp, fun l hl0 hlm ↦ ?_⟩
  rcases eq_or_lt_of_le hl0 with rfl | hl_pos
  · exact measure_frequently_sampleMax_eq_sub_one_of_summable hξ hpos hmono htend hsum_exp
  · exact corollary1_nonneg_hits_int hξ hpos hmono htend hdiv (by omega) hlm

/-- Full Remark 1(b): under `Monotone (stepLogTail ν)` and fast logarithmic tails
`stepLogTail ν k = C * log k + o(log (log k))` with `1 < C`, we have `stepLogTail ν k → ∞`,
convergence of `∑_k exp(-r(k + 1))` and `∑_k exp(-exp(r(k + 1)))`,
`μ {ω | limsup (sampleMax ξ n ω - charLevel ν n) = 1} = 1`,
`μ {ω | liminf (sampleMax ξ n ω - charLevel ν n) = -1} = 1`, and
`μ {ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n} = 1`. -/
theorem remark1b {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) {C : ℝ} (hC : 1 < C)
    (ho : Tendsto (fun k : ℕ ↦ (stepLogTail ν k - C * Real.log k) / Real.log (Real.log k))
      atTop (𝓝 0)) :
    Tendsto (stepLogTail ν) atTop atTop ∧
      Summable (fun k : ℕ ↦ Real.exp (-stepLogTail ν (k + 1))) ∧
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (stepLogTail ν (k + 1)))) ∧
      μ {ω : Ω | Filter.limsup
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
            ((1 : ℝ) : EReal)} = 1 ∧
      μ {ω : Ω | Filter.liminf
          (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) atTop =
            ((-1 : ℝ) : EReal)} = 1 ∧
      μ {ω : Ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n} = 1 := by
  obtain ⟨htend, hsum_r, hsum_exp, hlimsup, hhit0⟩ := remark1b_upper hξ hpos hmono hC ho
  exact ⟨htend, hsum_r, hsum_exp, hlimsup,
    (theoremA_part_ii hξ hpos hmono htend).mpr hsum_exp, hhit0⟩

end Corollary1AndRemark1b

/-! ### 2. Theorem 3: Exact Lower-Shift Hitting via Block-Minimum Events -/

section Theorem3ExactLowerHits

/-- Block-minimum-index exact lower-hit event
`\hat{A}_{k, l} = {ω | sampleMax ξ (firstIndex ν k) ω = k - l}`
associated with level block `k` and lower shift `l`. -/
def lowerBlockHitEvent {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (l k : ℕ) : Set Ω :=
  {ω : Ω | sampleMax ξ (firstIndex ν k) ω = k - l}

/-- Definitional unfolding of `lowerBlockHitEvent`. -/
lemma lowerBlockHitEvent_def {Ω : Type*} (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (l k : ℕ) :
    lowerBlockHitEvent ξ ν l k = {ω : Ω | sampleMax ξ (firstIndex ν k) ω = k - l} := by
  rfl

/-- Membership characterization for `lowerBlockHitEvent`. -/
@[simp, grind =]
theorem mem_lowerBlockHitEvent_iff {Ω : Type*} {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {l k : ℕ}
    {ω : Ω} :
    ω ∈ lowerBlockHitEvent ξ ν l k ↔ sampleMax ξ (firstIndex ν k) ω = k - l := by
  rfl

/-- Measurability of `lowerBlockHitEvent ξ ν l k` whenever each coordinate `ξ i` is measurable. -/
theorem measurableSet_lowerBlockHitEvent {Ω : Type*} [MeasurableSpace Ω] {ξ : ℕ → Ω → ℕ}
    (hξ : ∀ i : ℕ, Measurable (ξ i)) (ν : Measure ℕ) (l k : ℕ) :
    MeasurableSet (lowerBlockHitEvent ξ ν l k) := by
  have hpre : lowerBlockHitEvent ξ ν l k = sampleMax ξ (firstIndex ν k) ⁻¹' {k - l} := rfl
  rw [hpre]
  exact MeasurableSet.of_discrete.preimage (measurable_sampleMax hξ (firstIndex ν k))

/-- Exact probability formula for `lowerBlockHitEvent ξ ν l k` when `l + 1 ≤ k`, expressed both as
a difference of CDF powers and as the factored form `V₁(k) * (1 - V₂(k))`. -/
theorem measureReal_lowerBlockHitEvent_eq {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    {l k : ℕ} (hlk : l + 1 ≤ k) :
    let n := firstIndex ν k
    let V₁ := (1 - Real.exp (-cumLogTail ν (k - l + 1))) ^ n
    let V₂ := ((1 - Real.exp (-cumLogTail ν (k - l))) /
      (1 - Real.exp (-cumLogTail ν (k - l + 1)))) ^ n
    μ.real (lowerBlockHitEvent ξ ν l k) =
        (1 - Real.exp (-cumLogTail ν (k - l + 1))) ^ n -
          (1 - Real.exp (-cumLogTail ν (k - l))) ^ n ∧
      μ.real (lowerBlockHitEvent ξ ν l k) = V₁ * (1 - V₂) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  intro n V₁ V₂
  have hk_pos : 1 ≤ k - l := by omega
  have hsub_succ : k - l - 1 + 1 = k - l := by omega
  let A : Set Ω := {ω : Ω | sampleMax ξ n ω ≤ k - l}
  let B : Set Ω := {ω : Ω | sampleMax ξ n ω ≤ k - l - 1}
  have hA_meas : MeasurableSet A :=
    measurableSet_Iic.preimage (measurable_sampleMax hξ.measurable n)
  have hB_meas : MeasurableSet B :=
    measurableSet_Iic.preimage (measurable_sampleMax hξ.measurable n)
  have hBA : B ⊆ A := fun _ hω ↦ le_trans hω (Nat.sub_le _ 1)
  have hdiff : lowerBlockHitEvent ξ ν l k = A \ B := by
    ext ω
    simp only [mem_lowerBlockHitEvent_iff, Set.mem_sdiff, Set.mem_ofPred_eq, A, B]
    show sampleMax ξ (firstIndex ν k) ω = k - l ↔
      sampleMax ξ n ω ≤ k - l ∧ ¬ sampleMax ξ n ω ≤ k - l - 1
    change sampleMax ξ n ω = k - l ↔
      sampleMax ξ n ω ≤ k - l ∧ ¬ sampleMax ξ n ω ≤ k - l - 1
    omega
  have hdiff_prob : μ.real (lowerBlockHitEvent ξ ν l k) = μ.real A - μ.real B := by
    rw [hdiff]
    exact measureReal_sdiff hBA hB_meas (measure_ne_top μ _)
  have hA_val : μ.real A = (1 - Real.exp (-cumLogTail ν (k - l + 1))) ^ n := by
    rw [measureReal_sampleMax_le_of_isIIDSample hξ n (k - l), exp_neg_cumLogTail hpos]
  have hB_val : μ.real B = (1 - Real.exp (-cumLogTail ν (k - l))) ^ n := by
    rw [measureReal_sampleMax_le_of_isIIDSample hξ n (k - l - 1), hsub_succ,
      exp_neg_cumLogTail hpos]
  have hpow_diff : μ.real (lowerBlockHitEvent ξ ν l k) =
      (1 - Real.exp (-cumLogTail ν (k - l + 1))) ^ n -
        (1 - Real.exp (-cumLogTail ν (k - l))) ^ n := by
    rw [hdiff_prob, hA_val, hB_val]
  have hq1_lt : Real.exp (-cumLogTail ν (k - l + 1)) < 1 := by
    rw [exp_neg_cumLogTail hpos]; exact measureReal_Ici_lt_one hpos (by omega)
  have hden_ne : 1 - Real.exp (-cumLogTail ν (k - l + 1)) ≠ 0 := by linarith
  have hV₁_eq : V₁ * (1 - V₂) =
      (1 - Real.exp (-cumLogTail ν (k - l + 1))) ^ n -
        (1 - Real.exp (-cumLogTail ν (k - l))) ^ n := by
    dsimp only [V₁, V₂]
    rw [mul_sub, mul_one, div_pow, mul_div_cancel₀ _ (pow_ne_zero n hden_ne)]
  exact ⟨hpow_diff, hpow_diff.trans hV₁_eq.symm⟩

/-- Elementary exponential lower bound `exp(-(q / (1 - q))) ≤ 1 - q` for `q < 1`. -/
private lemma exp_neg_div_one_sub_le_one_sub {q : ℝ} (hq : q < 1) :
    Real.exp (-(q / (1 - q))) ≤ 1 - q := by
  have h1q : 0 < 1 - q := by linarith
  have h1 : 1 / (1 - q) ≤ Real.exp (q / (1 - q)) := by
    have hadd : q / (1 - q) + 1 = 1 / (1 - q) := by field_simp [h1q.ne']; ring
    linarith [Real.add_one_le_exp (q / (1 - q))]
  have h2 : 1 ≤ (1 - q) * Real.exp (q / (1 - q)) := by
    rw [mul_comm]; exact (div_le_iff₀ h1q).mp h1
  calc Real.exp (-(q / (1 - q)))
      ≤ Real.exp (-(q / (1 - q))) * ((1 - q) * Real.exp (q / (1 - q))) :=
        le_mul_of_one_le_right (Real.exp_pos _).le h2
    _ = 1 - q := by
        have hmul : Real.exp (-(q / (1 - q))) * Real.exp (q / (1 - q)) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        linear_combination (1 - q) * hmul

/-- Linear lower bound `r(1) * k ≤ R(k)` under `Monotone (stepLogTail ν)`. -/
private lemma mul_stepLogTail_one_le_cumLogTail {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hmono : Monotone (stepLogTail ν)) (k : ℕ) :
    (k : ℝ) * stepLogTail ν 1 ≤ cumLogTail ν k := by
  rw [← sum_Icc_stepLogTail_eq_cumLogTail ν k]
  calc (k : ℝ) * stepLogTail ν 1
      = ∑ _j ∈ Finset.Icc 1 k, stepLogTail ν 1 := by
          rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show k + 1 - 1 = k by omega]
    _ ≤ ∑ j ∈ Finset.Icc 1 k, stepLogTail ν j :=
          Finset.sum_le_sum fun j hj ↦ hmono (Finset.mem_Icc.mp hj).1

/-- Asymptotic vanishing of the excess exponent `R(k) - 2 * R(k - l + 1)` under
`Monotone (stepLogTail ν)` and `stepLogTail ν n / n → 0`, ensuring `V₁(k)` stays within
a constant factor `exp(-1)` of `exp(-exp((l - 1) * r(k)))`. -/
private lemma tendsto_cumLogTail_sub_two_mul_atBot {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hpos : ∀ i : ℕ, ν {i} ≠ 0) (hmono : Monotone (stepLogTail ν))
    (hlittleo : Tendsto (fun n : ℕ ↦ stepLogTail ν n / (n : ℝ)) atTop (𝓝 0))
    {l : ℕ} (hl : 1 ≤ l) :
    Tendsto (fun k : ℕ ↦ cumLogTail ν k - 2 * cumLogTail ν (k - l + 1)) atTop atBot := by
  have hr1_pos : 0 < stepLogTail ν 1 := stepLogTail_pos hpos (le_rfl : 1 ≤ 1)
  let eps : ℝ := stepLogTail ν 1 / (2 * (l : ℝ))
  have heps_pos : 0 < eps := by
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    positivity
  have hev_rk : ∀ᶠ k : ℕ in atTop,
      ((l - 1 : ℕ) : ℝ) * stepLogTail ν k ≤ (stepLogTail ν 1 / 2) * (k : ℝ) := by
    filter_upwards [eventually_ge_atTop 1,
      hlittleo.eventually (gt_mem_nhds heps_pos)] with k hk1 hk_lt
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hrk_le : stepLogTail ν k ≤ eps * (k : ℝ) := (div_lt_iff₀ hk_pos).mp hk_lt |>.le
    have hl_cast : ((l - 1 : ℕ) : ℝ) ≤ (l : ℝ) := Nat.cast_le.mpr (Nat.sub_le l 1)
    have hl_pos : (0 : ℝ) < (l : ℝ) := Nat.cast_pos.mpr hl
    calc ((l - 1 : ℕ) : ℝ) * stepLogTail ν k
        ≤ (l : ℝ) * stepLogTail ν k :=
          mul_le_mul_of_nonneg_right hl_cast (stepLogTail_nonneg hpos k)
      _ ≤ (l : ℝ) * (eps * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hrk_le hl_pos.le
      _ = (stepLogTail ν 1 / 2) * (k : ℝ) := by
          dsimp only [eps]
          field_simp [hl_pos.ne']
  have hlin_top :
      Tendsto (fun k : ℕ ↦
        stepLogTail ν 1 * (((k - l + 1 : ℕ) : ℝ) - (k : ℝ) / 2)) atTop atTop := by
    have hhalf_top : Tendsto (fun k : ℕ ↦ (k : ℝ) / 2 - ((l : ℝ) - 1)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_div_const zero_lt_two).atTop_add tendsto_const_nhds
    refine (hhalf_top.const_mul_atTop hr1_pos).congr' ?_
    filter_upwards [eventually_ge_atTop l] with k hkl
    have hcast : ((k - l + 1 : ℕ) : ℝ) = (k : ℝ) - (l : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hkl, Nat.cast_one]
    rw [hcast]
    ring
  refine tendsto_atBot_mono' atTop ?_ (tendsto_neg_atTop_atBot.comp hlin_top)
  filter_upwards [eventually_ge_atTop l, hev_rk] with k hkl hrk_le
  have hR_sub : cumLogTail ν k - cumLogTail ν (k - l + 1) ≤
      ((l - 1 : ℕ) : ℝ) * stepLogTail ν k := by
    have hbds := mul_stepLogTail_succ_le_cumLogTail_sub_and_le hmono (show k - l + 1 ≤ k by omega)
    have hcard : (k : ℝ) - ((k - l + 1 : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub hkl, Nat.cast_sub hl, Nat.cast_one]
      ring
    rw [hcard] at hbds
    exact hbds.2
  have hR_lo := mul_stepLogTail_one_le_cumLogTail hmono (k - l + 1)
  have hneg_eq :
      (Neg.neg ∘ fun k ↦ stepLogTail ν 1 * (((k - l + 1 : ℕ) : ℝ) - (k : ℝ) / 2)) k =
        -(stepLogTail ν 1 * (((k - l + 1 : ℕ) : ℝ) - (k : ℝ) / 2)) := rfl
  rw [hneg_eq]
  linarith

/-- Step 1 of Theorem 3: under `Monotone (stepLogTail ν)`, `stepLogTail ν n → ∞`, `1 ≤ l`,
`stepLogTail ν n / n → 0`, and divergence of `∑_k exp(-exp((l - 1) * r(k + 1)))`, the block-hit
probabilities `μ.real (lowerBlockHitEvent ξ ν l k)` are eventually bounded below by
`(1 / (2 * exp 1)) * exp(-exp((l - 1) * r(k)))`, and therefore fail to be summable. -/
theorem lemma_theorem3_step1_divergent {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {l : ℕ} (hl : 1 ≤ l)
    (hlittleo : Tendsto (fun n : ℕ ↦ stepLogTail ν n / (n : ℝ)) atTop (𝓝 0))
    (hdiv : ¬ Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    (∀ᶠ k in atTop,
      (1 / (2 * Real.exp 1)) *
          Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k)) ≤
        μ.real (lowerBlockHitEvent ξ ν l k)) ∧
      ¬ Summable (fun k : ℕ ↦ μ.real (lowerBlockHitEvent ξ ν l k)) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  have hexp_diff_atBot := tendsto_cumLogTail_sub_two_mul_atBot hpos hmono hlittleo hl
  have hR_sub_atTop : Tendsto (fun k : ℕ ↦ cumLogTail ν (k - l + 1)) atTop atTop :=
    (tendsto_cumLogTail_atTop hpos).comp
      (tendsto_atTop.mpr fun N ↦ eventually_ge_atTop (N + l) |>.mono fun _ hk ↦ by omega)
  have hratio_zero : Tendsto (fun k : ℕ ↦
      (firstIndex ν k : ℝ) * (Real.exp (-cumLogTail ν (k - l + 1))) ^ 2 /
        (1 - Real.exp (-cumLogTail ν (k - l + 1)))) atTop (𝓝 0) := by
    have hnum_zero : Tendsto (fun k : ℕ ↦
        (firstIndex ν k : ℝ) * (Real.exp (-cumLogTail ν (k - l + 1))) ^ 2) atTop (𝓝 0) := by
      have hceil_term : Tendsto (fun k : ℕ ↦
          (Real.exp (cumLogTail ν k) + 1) *
            (Real.exp (-cumLogTail ν (k - l + 1))) ^ 2) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k : ℕ ↦
            Real.exp (cumLogTail ν k - 2 * cumLogTail ν (k - l + 1))) atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hexp_diff_atBot
        have h2 : Tendsto (fun k : ℕ ↦ (Real.exp (-cumLogTail ν (k - l + 1))) ^ 2) atTop (𝓝 0) := by
          simpa using (Real.tendsto_exp_atBot.comp
            (tendsto_neg_atTop_atBot.comp hR_sub_atTop)).pow 2
        refine ((h1.add h2).congr' (Eventually.of_forall fun k ↦ ?_)).trans (by simp)
        rw [add_mul, one_mul]
        congr 1
        rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]
        congr 1
        exact congrArg Real.exp (by push_cast; ring)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hceil_term
        (Eventually.of_forall fun k ↦ by positivity) (Eventually.of_forall fun k ↦ ?_)
      have hceil : (firstIndex ν k : ℝ) ≤ Real.exp (cumLogTail ν k) + 1 := by
        rw [firstIndex_def]
        exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
      exact mul_le_mul_of_nonneg_right hceil (sq_nonneg _)
    have hden_one : Tendsto (fun k : ℕ ↦ 1 - Real.exp (-cumLogTail ν (k - l + 1))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub
        (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hR_sub_atTop))
    have hdiv_tend := hnum_zero.div hden_one one_ne_zero
    rw [div_one] at hdiv_tend
    exact hdiv_tend
  have hr_sub_top : Tendsto (fun k : ℕ ↦ stepLogTail ν (k - l + 1)) atTop atTop :=
    htend.comp
      (tendsto_atTop.mpr fun N ↦ eventually_ge_atTop (N + l) |>.mono fun _ hk ↦ by omega)
  have hprod_top : Tendsto (fun k : ℕ ↦
      (firstIndex ν k : ℝ) *
        ((Real.exp (-cumLogTail ν (k - l)) - Real.exp (-cumLogTail ν (k - l + 1))) /
          (1 - Real.exp (-cumLogTail ν (k - l + 1))))) atTop atTop := by
    have hexp_ge_fac : Tendsto (fun k : ℕ ↦
        Real.exp (cumLogTail ν k - cumLogTail ν (k - l)) *
          (1 - Real.exp (-stepLogTail ν (k - l + 1)))) atTop atTop := by
      have hdiff_top : Tendsto (fun k : ℕ ↦ cumLogTail ν k - cumLogTail ν (k - l)) atTop atTop := by
        refine tendsto_atTop_mono' atTop ?_ hr_sub_top
        filter_upwards [eventually_ge_atTop l] with k hkl
        have hk1 : k - l + 1 ≤ k := by omega
        have hstep : stepLogTail ν (k - l + 1) =
            cumLogTail ν (k - l + 1) - cumLogTail ν (k - l) := by
          rw [stepLogTail_succ]
        have hmono_R := (strictMono_cumLogTail hpos).monotone hk1
        linarith
      have hfac_one :
          Tendsto (fun k : ℕ ↦ 1 - Real.exp (-stepLogTail ν (k - l + 1))) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub
          (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hr_sub_top))
      exact (Real.tendsto_exp_atTop.comp hdiff_top).atTop_mul_pos zero_lt_one hfac_one
    refine tendsto_atTop_mono' atTop ?_ hexp_ge_fac
    filter_upwards [eventually_ge_atTop (l + 1)] with k hlk
    have hq1_lt1 : Real.exp (-cumLogTail ν (k - l + 1)) < 1 := by
      rw [exp_neg_cumLogTail hpos]; exact measureReal_Ici_lt_one hpos (by omega)
    have hden_le1 : 1 - Real.exp (-cumLogTail ν (k - l + 1)) ≤ 1 := by
      linarith [Real.exp_pos (-cumLogTail ν (k - l + 1))]
    have hden_pos : 0 < 1 - Real.exp (-cumLogTail ν (k - l + 1)) := by linarith
    have hnum_eq :
        Real.exp (-cumLogTail ν (k - l)) - Real.exp (-cumLogTail ν (k - l + 1)) =
          Real.exp (-cumLogTail ν (k - l)) * (1 - Real.exp (-stepLogTail ν (k - l + 1))) := by
      have hadd : -cumLogTail ν (k - l + 1) =
          -cumLogTail ν (k - l) + (-stepLogTail ν (k - l + 1)) := by
        rw [stepLogTail_succ]; ring
      rw [hadd, Real.exp_add]; ring
    have hnum_nn :
        0 ≤ Real.exp (-cumLogTail ν (k - l)) * (1 - Real.exp (-stepLogTail ν (k - l + 1))) := by
      have hr_nn := stepLogTail_nonneg hpos (k - l + 1)
      have hexp_le1 : Real.exp (-stepLogTail ν (k - l + 1)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      exact mul_nonneg (Real.exp_nonneg _) (by linarith)
    have hdiv_ge : Real.exp (-cumLogTail ν (k - l)) * (1 - Real.exp (-stepLogTail ν (k - l + 1))) ≤
        (Real.exp (-cumLogTail ν (k - l)) - Real.exp (-cumLogTail ν (k - l + 1))) /
          (1 - Real.exp (-cumLogTail ν (k - l + 1))) := by
      rw [hnum_eq]
      exact le_div_self hnum_nn hden_pos hden_le1
    have hn_ge : Real.exp (cumLogTail ν k) ≤ (firstIndex ν k : ℝ) := by
      rw [firstIndex_def]; exact Nat.le_ceil _
    have hexp_eq :
        Real.exp (cumLogTail ν k - cumLogTail ν (k - l)) *
            (1 - Real.exp (-stepLogTail ν (k - l + 1))) =
          Real.exp (cumLogTail ν k) *
            (Real.exp (-cumLogTail ν (k - l)) * (1 - Real.exp (-stepLogTail ν (k - l + 1)))) := by
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc]
    rw [hexp_eq]
    exact mul_le_mul hn_ge hdiv_ge hnum_nn (Nat.cast_nonneg _)
  have hev_bds : ∀ᶠ k in atTop,
      (1 / (2 * Real.exp 1)) *
          Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k)) ≤
        μ.real (lowerBlockHitEvent ξ ν l k) := by
    filter_upwards [eventually_ge_atTop (l + 1),
      hratio_zero.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hR_sub_atTop.eventually_ge_atTop 1,
      hprod_top.eventually_ge_atTop 1] with k hlk hrat_lt hR_ge1 hprod_ge1
    obtain ⟨_, hfact⟩ := measureReal_lowerBlockHitEvent_eq hξ hpos hlk
    set n : ℕ := firstIndex ν k
    set q : ℝ := Real.exp (-cumLogTail ν (k - l + 1))
    set q₀ : ℝ := Real.exp (-cumLogTail ν (k - l))
    set V₁ : ℝ := (1 - q) ^ n
    set V₂ : ℝ := ((1 - q₀) / (1 - q)) ^ n
    have hq_pos : 0 < q := Real.exp_pos _
    have hq_lt1 : q < 1 := by
      dsimp only [q]
      rw [exp_neg_cumLogTail hpos]; exact measureReal_Ici_lt_one hpos (by omega)
    have h1q_pos : 0 < 1 - q := by linarith
    have hV₁_ge :
        Real.exp (-1) * Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k)) ≤ V₁ := by
      have hexp_step := exp_neg_div_one_sub_le_one_sub hq_lt1
      have hpow_ge : Real.exp (-((n : ℝ) * (q / (1 - q)))) ≤ V₁ := by
        calc Real.exp (-((n : ℝ) * (q / (1 - q))))
            = (Real.exp (-(q / (1 - q)))) ^ n := by
                rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
          _ ≤ (1 - q) ^ n := pow_le_pow_left₀ (Real.exp_pos _).le hexp_step n
      have hsplit : (n : ℝ) * (q / (1 - q)) = (n : ℝ) * q + (n : ℝ) * q ^ 2 / (1 - q) := by
        field_simp [h1q_pos.ne']
        ring
      have hnq_le : (n : ℝ) * q ≤
          Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k) + 1 / 2 := by
        have hceil : (n : ℝ) ≤ Real.exp (cumLogTail ν k) + 1 := by
          dsimp only [n]; rw [firstIndex_def]; exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
        have hR_sub : cumLogTail ν k - cumLogTail ν (k - l + 1) ≤
            ((l - 1 : ℕ) : ℝ) * stepLogTail ν k := by
          have hbds := mul_stepLogTail_succ_le_cumLogTail_sub_and_le hmono
            (show k - l + 1 ≤ k by omega)
          have hcard : (k : ℝ) - ((k - l + 1 : ℕ) : ℝ) = ((l - 1 : ℕ) : ℝ) := by
            rw [Nat.cast_add, Nat.cast_sub (by omega : l ≤ k), Nat.cast_sub hl, Nat.cast_one]
            ring
          rw [hcard] at hbds
          exact hbds.2
        have hq_half : q ≤ 1 / 2 := by
          have hexp_ge2 : (2 : ℝ) ≤ Real.exp (cumLogTail ν (k - l + 1)) := by
            linarith [Real.add_one_le_exp (cumLogTail ν (k - l + 1))]
          dsimp only [q]
          rw [Real.exp_neg, one_div]
          exact (inv_le_inv₀ (Real.exp_pos _) zero_lt_two).mpr hexp_ge2
        have hexp_prod : Real.exp (cumLogTail ν k) * q =
            Real.exp (cumLogTail ν k - cumLogTail ν (k - l + 1)) := by
          dsimp only [q]; rw [← Real.exp_add]; exact congrArg Real.exp (by ring)
        calc (n : ℝ) * q
            ≤ (Real.exp (cumLogTail ν k) + 1) * q := mul_le_mul_of_nonneg_right hceil hq_pos.le
          _ = Real.exp (cumLogTail ν k - cumLogTail ν (k - l + 1)) + q := by
              rw [add_mul, one_mul, hexp_prod]
          _ ≤ Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k) + 1 / 2 :=
              add_le_add (Real.exp_le_exp.mpr hR_sub) hq_half
      have hrem_le : (n : ℝ) * q ^ 2 / (1 - q) ≤ 1 / 2 := by
        simpa [n, q] using hrat_lt.le
      have hexp_bound :
          Real.exp (-1) * Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k)) ≤
            Real.exp (-((n : ℝ) * (q / (1 - q)))) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      exact hexp_bound.trans hpow_ge
    have hV₂_le : 1 / 2 ≤ 1 - V₂ := by
      have hnum_eq : (1 - q₀) / (1 - q) = 1 - (q₀ - q) / (1 - q) := by
        field_simp [h1q_pos.ne']
        ring
      have hq₀_le1 : q₀ ≤ 1 := by
        dsimp only [q₀]
        rw [exp_neg_cumLogTail hpos]
        exact measureReal_le_one
      have hexp_le : V₂ ≤ Real.exp (-((n : ℝ) * ((q₀ - q) / (1 - q)))) := by
        calc V₂ = (1 - (q₀ - q) / (1 - q)) ^ n := by dsimp only [V₂]; rw [hnum_eq]
          _ ≤ (Real.exp (-((q₀ - q) / (1 - q)))) ^ n := by
              refine pow_le_pow_left₀ (by rw [← hnum_eq]; exact div_nonneg (by linarith) h1q_pos.le)
                ?_ n
              exact Real.one_sub_le_exp_neg ((q₀ - q) / (1 - q))
          _ = Real.exp (-((n : ℝ) * ((q₀ - q) / (1 - q)))) := by
              rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
      have hV₂_le_exp1 : V₂ ≤ Real.exp (-1) :=
        hexp_le.trans (Real.exp_le_exp.mpr (by linarith))
      have hV₂_lt_half : V₂ ≤ 1 / 2 := hV₂_le_exp1.trans Real.exp_neg_one_lt_half.le
      linarith
    rw [hfact]
    have hprod := mul_le_mul hV₁_ge hV₂_le (by positivity) (by positivity)
    have hconst_eq :
        Real.exp (-1) * Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k)) * (1 / 2 : ℝ) =
          (1 / (2 * Real.exp 1)) * Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k)) := by
      rw [Real.exp_neg]; ring
    linarith
  refine ⟨hev_bds, fun hsum ↦ hdiv ?_⟩
  obtain ⟨K₀, hK₀⟩ := hev_bds.exists_forall_of_atTop
  have hsum_tail :
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + K₀)))) := by
    have hsum_shift := ((summable_nat_add_iff K₀).mpr hsum).mul_left (2 * Real.exp 1)
    refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_) hsum_shift
    have hle := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1)
    have hcancel : (2 * Real.exp 1) * (1 / (2 * Real.exp 1)) = 1 := by
      have : (2 * Real.exp 1) ≠ 0 := by positivity
      field_simp [this]
    rwa [← mul_assoc, hcancel, one_mul] at hmul
  have hsum_k0 :
      Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν k))) :=
    (summable_nat_add_iff K₀).mp hsum_tail
  exact (summable_nat_add_iff 1).mpr hsum_k0

/-- Disjointness of `sampleMax ξ (firstIndex ν k) = k - l` and
`sampleMax ξ (firstIndex ν j) = j - l` when `firstIndex ν j = firstIndex ν k` and `j < k`. -/
private lemma lowerBlockHitEvent_inter_eq_empty_of_firstIndex_eq {Ω : Type*} (ξ : ℕ → Ω → ℕ)
    (ν : Measure ℕ) {l j k : ℕ} (hl : l ≤ j) (hjk : j < k)
    (hidx : firstIndex ν j = firstIndex ν k) :
    lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k = ∅ := by
  ext ω
  simp only [Set.mem_inter_iff, mem_lowerBlockHitEvent_iff, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro h1 h2
  rw [hidx, h2] at h1
  omega

/-- Independence splitting of `{ω | sampleMax ξ n_k ω = k - l}` against
`{ω | sampleMax ξ n_j ω = j - l}` along `[0, n_j)` and `[n_j, n_k)` whenever `j ≤ k - l` and
`1 ≤ l`. -/
private lemma measureReal_lowerBlockHitEvent_inter_mul_le_of_le_sub {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    {l j k : ℕ} (hl : 1 ≤ l) (hj1 : 1 ≤ j) (hjk : j ≤ k - l) :
    μ.real (lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k) *
        (1 - Real.exp (-cumLogTail ν (k - l + 1))) ^ (firstIndex ν j) ≤
      μ.real (lowerBlockHitEvent ξ ν l j) * μ.real (lowerBlockHitEvent ξ ν l k) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  set nj : ℕ := firstIndex ν j
  set nk : ℕ := firstIndex ν k
  have hmono_n : nj ≤ nk := monotone_firstIndex hpos (by omega)
  by_cases hneq : nj = nk
  · have hj_lt_k : j < k := by omega
    by_cases hlj : l ≤ j
    · rw [lowerBlockHitEvent_inter_eq_empty_of_firstIndex_eq ξ ν hlj hj_lt_k hneq]
      simp only [measureReal_empty, zero_mul]
      exact mul_nonneg measureReal_nonneg measureReal_nonneg
    · have hj_lt_l : j < l := Nat.lt_of_not_ge hlj
      have hkl_pos : 1 ≤ k - l := by omega
      have hinter_empty : lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k = ∅ := by
        ext ω
        simp only [Set.mem_inter_iff, mem_lowerBlockHitEvent_iff, Set.mem_empty_iff_false,
          iff_false, not_and]
        intro h1 h2
        have h10 : sampleMax ξ nj ω = 0 := by rw [h1]; omega
        rw [hneq, h2] at h10
        omega
      rw [hinter_empty, measureReal_empty, zero_mul]
      exact mul_nonneg measureReal_nonneg measureReal_nonneg
  · have hlt : nj < nk := lt_of_le_of_ne hmono_n hneq
    let B : Set Ω :=
      {ω : Ω | (Finset.Ico nj nk).sup (fun i ↦ ξ i ω) = k - l}
    let C : Set Ω := {ω : Ω | sampleMax ξ nj ω ≤ k - l}
    have hsplit : ∀ ω : Ω,
        sampleMax ξ nk ω = max (sampleMax ξ nj ω) ((Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) := by
      intro ω
      rw [sampleMax_def, sampleMax_def]
      have hunion : Finset.range nk = Finset.range nj ∪ Finset.Ico nj nk := by
        rw [Finset.range_eq_Ico, Finset.range_eq_Ico,
          Finset.Ico_union_Ico_eq_Ico (Nat.zero_le nj) hlt.le]
      rw [hunion, Finset.sup_union]
    have h_inter_eq :
        lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k =
          lowerBlockHitEvent ξ ν l j ∩ B := by
      ext ω
      simp only [Set.mem_inter_iff, mem_lowerBlockHitEvent_iff, B, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hsplit ω, h1] at h2
        have hjl_lt : j - l < k - l := by omega
        rcases max_choice (j - l) ((Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) with hm | hm
        · omega
        · linarith
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        rw [hsplit ω, h1, h2]
        exact max_eq_right (by omega)
    have h_sub : C ∩ B ⊆ lowerBlockHitEvent ξ ν l k := fun ω ⟨hC, hB⟩ ↦ by
      change sampleMax ξ nk ω = k - l
      rw [hsplit ω, show (Finset.Ico nj nk).sup (fun i ↦ ξ i ω) = k - l from hB]
      exact max_eq_right hC
    have h_meas_sup : ∀ (s : Finset ℕ) (S : Set ℕ), (↑s : Set ℕ) ⊆ S →
        Measurable[TauCeti.Probability.blockSigma ξ S]
          (fun ω ↦ s.sup (fun i ↦ ξ i ω)) := fun s S hs ↦ by
      induction s using Finset.induction with
      | empty =>
        simpa only [Finset.sup_empty] using measurable_const
      | @insert a s' ha ih =>
        have hsub' : (↑s' : Set ℕ) ⊆ S :=
          (Finset.coe_subset.mpr (Finset.subset_insert a s')).trans hs
        have haS : a ∈ S := hs (Finset.mem_coe.mpr (Finset.mem_insert_self a s'))
        have hfn : (fun ω ↦ (insert a s').sup (fun i ↦ ξ i ω)) =
            fun ω ↦ max (ξ a ω) (s'.sup (fun i ↦ ξ i ω)) := by
          ext ω; exact Finset.sup_insert
        rw [hfn]
        exact (TauCeti.Probability.measurable_blockSigma_of_mem haS).max (ih hsub')
    have hAj_block : Measurable[TauCeti.Probability.blockSigma ξ (↑(Finset.range nj) : Set ℕ)]
        (fun ω ↦ sampleMax ξ nj ω) := by
      have hfn : (fun ω ↦ sampleMax ξ nj ω) = fun ω ↦ (Finset.range nj).sup (fun i ↦ ξ i ω) := by
        ext ω; exact sampleMax_def ξ nj ω
      rw [hfn]
      exact h_meas_sup (Finset.range nj) _ Set.Subset.rfl
    have hB_block : Measurable[TauCeti.Probability.blockSigma ξ (↑(Finset.Ico nj nk) : Set ℕ)]
        (fun ω ↦ (Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) :=
      h_meas_sup (Finset.Ico nj nk) _ Set.Subset.rfl
    have hdisj : Disjoint (↑(Finset.range nj) : Set ℕ) (↑(Finset.Ico nj nk) : Set ℕ) := by
      rw [Finset.disjoint_coe, Finset.disjoint_left]
      intro i hi1 hi2
      exact absurd (Finset.mem_Ico.mp hi2).1 (not_le_of_gt (Finset.mem_range.mp hi1))
    have h_indep : ProbabilityTheory.IndepFun
        (fun ω ↦ sampleMax ξ nj ω) (fun ω ↦ (Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) μ :=
      TauCeti.Probability.indepFun_of_measurable_blockSigma
        (hξ.iIndepFun.precomp Subtype.val_injective) (fun i _ ↦ hξ.measurable i)
        hdisj hAj_block hB_block
    have hAj_set : lowerBlockHitEvent ξ ν l j =
        (fun ω ↦ sampleMax ξ nj ω) ⁻¹' {j - l} := rfl
    have hC_set : C = (fun ω ↦ sampleMax ξ nj ω) ⁻¹' Set.Iic (k - l) := rfl
    have hB_set : B = (fun ω ↦ (Finset.Ico nj nk).sup (fun i ↦ ξ i ω)) ⁻¹' {k - l} := rfl
    have hμ_AjB : μ.real (lowerBlockHitEvent ξ ν l j ∩ B) =
        μ.real (lowerBlockHitEvent ξ ν l j) * μ.real B := by
      rw [hAj_set, hB_set]
      have hmeas :=
        h_indep.measure_inter_preimage_eq_mul {j - l} {k - l}
          MeasurableSet.of_discrete MeasurableSet.of_discrete
      simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmeas
    have hμ_CB : μ.real (C ∩ B) = μ.real C * μ.real B := by
      rw [hC_set, hB_set]
      have hmeas :=
        h_indep.measure_inter_preimage_eq_mul (Set.Iic (k - l)) {k - l}
          MeasurableSet.of_discrete MeasurableSet.of_discrete
      simpa only [measureReal_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal hmeas
    have hC_val : μ.real C = (1 - Real.exp (-cumLogTail ν (k - l + 1))) ^ nj := by
      dsimp only [C]
      rw [measureReal_sampleMax_le_of_isIIDSample hξ nj (k - l), exp_neg_cumLogTail hpos]
    have hCB_le : μ.real (C ∩ B) ≤ μ.real (lowerBlockHitEvent ξ ν l k) :=
      measureReal_mono h_sub (measure_ne_top μ _)
    calc μ.real (lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k) *
            (1 - Real.exp (-cumLogTail ν (k - l + 1))) ^ nj
        = μ.real (lowerBlockHitEvent ξ ν l j ∩ B) * μ.real C := by
            rw [h_inter_eq, hC_val]
      _ = (μ.real (lowerBlockHitEvent ξ ν l j) * μ.real B) * μ.real C := by
            rw [hμ_AjB]
      _ = μ.real (lowerBlockHitEvent ξ ν l j) * (μ.real C * μ.real B) := by ring
      _ = μ.real (lowerBlockHitEvent ξ ν l j) * μ.real (C ∩ B) := by rw [hμ_CB]
      _ ≤ μ.real (lowerBlockHitEvent ξ ν l j) * μ.real (lowerBlockHitEvent ξ ν l k) :=
            mul_le_mul_of_nonneg_left hCB_le measureReal_nonneg

/-- Uniform quasi-independence constant bound for `lowerBlockHitEvent` when `1 ≤ j ≤ k - l`:
`μ.real (\hat{A}_j ∩ \hat{A}_k) ≤ C₀ * μ.real (\hat{A}_j) * μ.real (\hat{A}_k)` where
`C₀ = exp(2 / (1 - ν([1, ∞))))`. -/
theorem measureReal_lowerBlockHitEvent_inter_le_of_le_sub {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    {l j k : ℕ} (hl : 1 ≤ l) (hj1 : 1 ≤ j) (hjk : j ≤ k - l) :
    μ.real (lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k) ≤
      Real.exp (2 / (1 - ν.real (Set.Ici 1))) *
        μ.real (lowerBlockHitEvent ξ ν l j) * μ.real (lowerBlockHitEvent ξ ν l k) := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  set q : ℝ := Real.exp (-cumLogTail ν (k - l + 1))
  set q₁ : ℝ := ν.real (Set.Ici 1)
  have hq_pos : 0 < q := Real.exp_pos _
  have hq₁_lt1 : q₁ < 1 := measureReal_Ici_lt_one hpos le_rfl
  have hq_le_q₁ : q ≤ q₁ := by
    dsimp only [q, q₁]
    rw [exp_neg_cumLogTail hpos]
    exact measureReal_mono (Set.Ici_subset_Ici.mpr (by omega)) (measure_ne_top ν _)
  have h1q_pos : 0 < 1 - q := by linarith
  have h1q₁_pos : 0 < 1 - q₁ := by linarith
  have hj_le_exp : (firstIndex ν j : ℝ) * q ≤ 2 := by
    have hceil : (firstIndex ν j : ℝ) ≤ Real.exp (cumLogTail ν j) + 1 := by
      rw [firstIndex_def]
      exact (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
    have hR_le : cumLogTail ν j ≤ cumLogTail ν (k - l + 1) :=
      (strictMono_cumLogTail hpos).monotone (by omega)
    have hprod_le1 : Real.exp (cumLogTail ν j) * q ≤ 1 := by
      dsimp only [q]
      rw [← Real.exp_add, ← Real.exp_zero]
      exact Real.exp_le_exp.mpr (by linarith)
    have hq_le1 : q ≤ 1 := by
      dsimp only [q]
      rw [exp_neg_cumLogTail hpos]
      exact measureReal_le_one
    calc (firstIndex ν j : ℝ) * q
        ≤ (Real.exp (cumLogTail ν j) + 1) * q := mul_le_mul_of_nonneg_right hceil hq_pos.le
      _ = Real.exp (cumLogTail ν j) * q + q := by ring
      _ ≤ 2 := by linarith
  have hpow_ge : Real.exp (-(2 / (1 - q₁))) ≤ (1 - q) ^ (firstIndex ν j) := by
    have hexp_step := exp_neg_div_one_sub_le_one_sub (by linarith : q < 1)
    have harg_le : (firstIndex ν j : ℝ) * (q / (1 - q)) ≤ 2 / (1 - q₁) := by
      calc (firstIndex ν j : ℝ) * (q / (1 - q))
          = ((firstIndex ν j : ℝ) * q) / (1 - q) := (mul_div_assoc _ _ _).symm
        _ ≤ 2 / (1 - q) := div_le_div_of_nonneg_right hj_le_exp h1q_pos.le
        _ ≤ 2 / (1 - q₁) := div_le_div_of_nonneg_left zero_le_two h1q₁_pos (by linarith)
    calc Real.exp (-(2 / (1 - q₁)))
        ≤ Real.exp (-((firstIndex ν j : ℝ) * (q / (1 - q)))) :=
          Real.exp_le_exp.mpr (neg_le_neg harg_le)
      _ = (Real.exp (-(q / (1 - q)))) ^ (firstIndex ν j) := by
          rw [← Real.exp_nat_mul]; exact congrArg Real.exp (by ring)
      _ ≤ (1 - q) ^ (firstIndex ν j) :=
          pow_le_pow_left₀ (Real.exp_pos _).le hexp_step (firstIndex ν j)
  have hmul := measureReal_lowerBlockHitEvent_inter_mul_le_of_le_sub hξ hpos hl hj1 hjk
  have hle :
      μ.real (lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k) *
          Real.exp (-(2 / (1 - q₁))) ≤
        μ.real (lowerBlockHitEvent ξ ν l j) * μ.real (lowerBlockHitEvent ξ ν l k) :=
    (mul_le_mul_of_nonneg_left hpow_ge measureReal_nonneg).trans hmul
  calc μ.real (lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k)
      = (μ.real (lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k) *
          Real.exp (-(2 / (1 - q₁)))) * Real.exp (2 / (1 - q₁)) := by
          rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    _ ≤ (μ.real (lowerBlockHitEvent ξ ν l j) * μ.real (lowerBlockHitEvent ξ ν l k)) *
          Real.exp (2 / (1 - q₁)) :=
          mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    _ = Real.exp (2 / (1 - q₁)) *
          μ.real (lowerBlockHitEvent ξ ν l j) * μ.real (lowerBlockHitEvent ξ ν l k) := by ring

/-- Step 2 of Theorem 3: whenever `∑_k μ.real (lowerBlockHitEvent ξ ν l k) = ∞` and `1 ≤ l`, the
`EReal` `liminf` of the full pair-correlation ratio
`(∑_{1 ≤ j, k ≤ n} P(\hat{A}_j ∩ \hat{A}_k)) / (∑_{1 ≤ j ≤ n} P(\hat{A}_j))^2` is bounded above
by `2 * Real.exp (2 / (1 - ν.real (Set.Ici 1)))`. -/
theorem lemma_theorem3_step2_second_moment {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    {l : ℕ} (hl : 1 ≤ l)
    (hdiv : ¬ Summable (fun k : ℕ ↦ μ.real (lowerBlockHitEvent ξ ν l k))) :
    Filter.liminf (fun n : ℕ ↦
      (((∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.Icc 1 n,
          μ.real (lowerBlockHitEvent ξ ν l j ∩ lowerBlockHitEvent ξ ν l k)) /
        (∑ j ∈ Finset.Icc 1 n, μ.real (lowerBlockHitEvent ξ ν l j)) ^ 2 : ℝ) : EReal))
      atTop ≤ ((2 * Real.exp (2 / (1 - ν.real (Set.Ici 1))) : ℝ) : EReal) := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  let A : ℕ → Set Ω := lowerBlockHitEvent ξ ν l
  set C₀ : ℝ := Real.exp (2 / (1 - ν.real (Set.Ici 1)))
  have hC₀_pos : 0 < C₀ := Real.exp_pos _
  have hdiv1 : ¬ Summable (fun n : ℕ ↦ μ.real (A (n + 1))) := fun h ↦
    hdiv ((summable_nat_add_iff 1).mp h)
  refine liminf_doubleSum_div_sq_le_two_mul_of_limsup_pairSum_le hdiv1 ?_
  let S₁ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, μ.real (A k)
  let S₂ : ℕ → ℝ := fun n ↦ ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k)
  have hS₁_top : Tendsto S₁ atTop atTop := by
    have hEq : S₁ = fun n ↦ ∑ i ∈ Finset.range n, μ.real (A (i + 1)) :=
      funext fun n ↦ sum_Icc_one_eq_sum_range (fun j ↦ μ.real (A j)) n
    rw [hEq]
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ ↦ measureReal_nonneg).mp hdiv1
  have hbound : ∀ n : ℕ, S₂ n ≤ C₀ * (S₁ n) ^ 2 + (l : ℝ) * S₁ n := fun n ↦ by
    have hk_le : ∀ k ∈ Finset.Icc 1 n,
        ∑ j ∈ Finset.Ico 1 k, μ.real (A j ∩ A k) ≤
          (∑ j ∈ Finset.Ico 1 k, C₀ * μ.real (A j) * μ.real (A k)) +
            (l : ℝ) * μ.real (A k) := fun k _ ↦ by
      let f : ℕ → ℝ := fun j ↦ μ.real (A j ∩ A k)
      let g : ℕ → ℝ := fun j ↦ C₀ * μ.real (A j) * μ.real (A k)
      have hsplit : ∑ j ∈ Finset.Ico 1 k, f j ≤
          (∑ j ∈ Finset.Ico 1 k, if j ≤ k - l then g j else 0) +
            ∑ j ∈ Finset.Ico 1 k, if k - l < j then μ.real (A k) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j hj ↦ ?_
        obtain ⟨hj1, hjk⟩ := Finset.mem_Ico.mp hj
        by_cases hle : j ≤ k - l
        · simp only [hle, ↓reduceIte, not_lt.mpr hle, add_zero]
          exact measureReal_lowerBlockHitEvent_inter_le_of_le_sub hξ hpos hl hj1 hle
        · have hgt : k - l < j := Nat.lt_of_not_ge hle
          simp only [hle, ↓reduceIte, hgt, zero_add]
          exact measureReal_mono Set.inter_subset_right (measure_ne_top μ _)
      have h1_le : (∑ j ∈ Finset.Ico 1 k, if j ≤ k - l then g j else 0) ≤
          ∑ j ∈ Finset.Ico 1 k, g j :=
        Finset.sum_le_sum fun j _ ↦ by
          split_ifs
          · exact le_rfl
          · exact mul_nonneg (mul_nonneg hC₀_pos.le measureReal_nonneg) measureReal_nonneg
      have h2_le : (∑ j ∈ Finset.Ico 1 k, if k - l < j then μ.real (A k) else 0) ≤
          (l : ℝ) * μ.real (A k) := by
        have hsub : (Finset.Ico 1 k).filter (fun j ↦ k - l < j) ⊆ Finset.Ioc (k - l) k := by
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Ioc] at hj ⊢
          exact ⟨hj.2, hj.1.2.le⟩
        have hcard : ((Finset.Ico 1 k).filter (fun j ↦ k - l < j)).card ≤ l := by
          refine (Finset.card_le_card hsub).trans ?_
          rw [Nat.card_Ioc]
          omega
        rw [← Finset.sum_filter]
        calc ∑ _j ∈ (Finset.Ico 1 k).filter (fun j ↦ k - l < j), μ.real (A k)
            = (((Finset.Ico 1 k).filter (fun j ↦ k - l < j)).card : ℝ) * μ.real (A k) := by
                rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (l : ℝ) * μ.real (A k) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) measureReal_nonneg
      exact hsplit.trans (add_le_add h1_le h2_le)
    have htri_le :
        (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, C₀ * μ.real (A j) * μ.real (A k)) ≤
          ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, C₀ * μ.real (A j) * μ.real (A k) := by
      refine Finset.sum_le_sum fun k hk ↦ Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
      · intro j hj
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hj).1,
          (Finset.mem_Ico.mp hj).2.le.trans (Finset.mem_Icc.mp hk).2⟩
      · intro _ _ _
        exact mul_nonneg (mul_nonneg hC₀_pos.le measureReal_nonneg) measureReal_nonneg
    have hsq_eq :
        (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, C₀ * μ.real (A j) * μ.real (A k)) =
          C₀ * (S₁ n) ^ 2 := by
      have hS₁sq :
          C₀ * (S₁ n) ^ 2 =
            C₀ * ((∑ j ∈ Finset.Icc 1 n, μ.real (A j)) *
              (∑ k ∈ Finset.Icc 1 n, μ.real (A k))) := by
        dsimp only [S₁]; rw [sq]
      rw [hS₁sq, Finset.mul_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    calc S₂ n
        ≤ ∑ k ∈ Finset.Icc 1 n,
            ((∑ j ∈ Finset.Ico 1 k, C₀ * μ.real (A j) * μ.real (A k)) +
              (l : ℝ) * μ.real (A k)) := Finset.sum_le_sum hk_le
      _ = (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Ico 1 k, C₀ * μ.real (A j) * μ.real (A k)) +
            (l : ℝ) * S₁ n := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 n, C₀ * μ.real (A j) * μ.real (A k)) +
            (l : ℝ) * S₁ n := add_le_add_left htri_le _
      _ = C₀ * (S₁ n) ^ 2 + (l : ℝ) * S₁ n := by rw [hsq_eq]
  have hinv_zero : Tendsto (fun n : ℕ ↦ (l : ℝ) / S₁ n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hS₁_top
  rcases eq_or_ne (Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop) ⊥ with
      hbot | hnbot
  · rw [hbot]; exact bot_le
  rcases eq_or_ne (Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop) ⊤ with
      htop | hntop
  · exfalso
    have hev1 : ∀ᶠ n in atTop,
        ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal) ≤ ((C₀ + 1 : ℝ) : EReal) := by
      filter_upwards [hS₁_top.eventually_gt_atTop 0,
        hinv_zero.eventually (gt_mem_nhds zero_lt_one)] with n hS₁_pos hdiv_lt
      have hdiv_le : S₂ n / (S₁ n) ^ 2 ≤ C₀ + (l : ℝ) / S₁ n := by
        have hS₁_ne : S₁ n ≠ 0 := hS₁_pos.ne'
        calc S₂ n / (S₁ n) ^ 2
            ≤ (C₀ * (S₁ n) ^ 2 + (l : ℝ) * S₁ n) / (S₁ n) ^ 2 :=
              div_le_div_of_nonneg_right (hbound n) (sq_nonneg _)
          _ = C₀ + (l : ℝ) / S₁ n := by field_simp [hS₁_ne]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    have hle1 := Filter.limsup_le_of_le (h := hev1)
    rw [htop] at hle1
    exact (not_le_of_gt (EReal.coe_lt_top _)) hle1
  · have h_le_eps : ∀ r : ℕ,
        Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop ≤
          ((C₀ + 1 / ((r : ℝ) + 1) : ℝ) : EReal) := fun r ↦ by
      set eps : ℝ := 1 / ((r : ℝ) + 1)
      have heps_pos : 0 < eps := by positivity
      refine Filter.limsup_le_of_le (h := ?_)
      filter_upwards [hS₁_top.eventually_gt_atTop 0,
        hinv_zero.eventually (gt_mem_nhds heps_pos)] with n hS₁_pos hdiv_lt
      have hdiv_le : S₂ n / (S₁ n) ^ 2 ≤ C₀ + (l : ℝ) / S₁ n := by
        have hS₁_ne : S₁ n ≠ 0 := hS₁_pos.ne'
        calc S₂ n / (S₁ n) ^ 2
            ≤ (C₀ * (S₁ n) ^ 2 + (l : ℝ) * S₁ n) / (S₁ n) ^ 2 :=
              div_le_div_of_nonneg_right (hbound n) (sq_nonneg _)
          _ = C₀ + (l : ℝ) / S₁ n := by field_simp [hS₁_ne]
      exact EReal.coe_le_coe_iff.mpr (by linarith)
    set z : EReal := Filter.limsup (fun n : ℕ ↦ ((S₂ n / (S₁ n) ^ 2 : ℝ) : EReal)) atTop
    have hz : (z.toReal : EReal) = z := EReal.coe_toReal hntop hnbot
    change z ≤ (C₀ : EReal)
    rw [← hz, EReal.coe_le_coe_iff]
    have hlim : Tendsto (fun r : ℕ ↦ C₀ + 1 / ((r : ℝ) + 1)) atTop (𝓝 C₀) := by
      have h0 : Tendsto (fun r : ℕ ↦ 1 / ((r : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [add_zero] using (tendsto_const_nhds (x := C₀)).add h0
    exact ge_of_tendsto hlim (Eventually.of_forall fun r ↦
      EReal.coe_le_coe_iff.mp (hz ▸ h_le_eps r))

/-- Theorem 3: under `Monotone (stepLogTail ν)`, `stepLogTail ν n → ∞`, `1 ≤ l`,
`stepLogTail ν n / n → 0`, and divergence of `∑_k exp(-exp((l - 1) * stepLogTail ν (k + 1)))`,
the partial maximum hits `charLevel ν n - l` infinitely often with probability `1`. -/
theorem theorem3 {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {l : ℕ} (hl : 1 ≤ l)
    (hlittleo : Tendsto (fun n : ℕ ↦ stepLogTail ν n / (n : ℝ)) atTop (𝓝 0))
    (hdiv : ¬ Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (l : ℤ)} = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  let A : ℕ → Set Ω := lowerBlockHitEvent ξ ν l
  have hstep1 := (lemma_theorem3_step1_divergent hξ hpos hmono htend hl hlittleo hdiv).2
  have hdiv1 : ¬ Summable (fun n : ℕ ↦ μ.real (A (n + 1))) := fun h ↦
    hstep1 ((summable_nat_add_iff 1).mp h)
  have hK_pos : 0 < 2 * Real.exp (2 / (1 - ν.real (Set.Ici 1))) := by positivity
  have hliminf := lemma_theorem3_step2_second_moment hξ hpos hl hstep1
  have hks := lemma1_kochen_stone_lower_bound
    (fun k _ ↦ measurableSet_lowerBlockHitEvent hξ.measurable ν l k) hdiv1 hK_pos hliminf
  have hev_gap := eventually_one_le_exp_cumLogTail_succ_sub_of_tendsto_stepLogTail hpos htend
  obtain ⟨K₀, hK₀⟩ := (hev_gap.and (eventually_ge_atTop l)).exists_forall_of_atTop
  have hsub : Filter.limsup A atTop ⊆
      {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (l : ℤ)} := by
    intro ω hω
    rw [mem_limsup_iff_frequently_mem, Filter.frequently_atTop] at hω
    rw [Set.mem_ofPred_eq, Filter.frequently_atTop]
    intro N
    obtain ⟨K₁, hK₁⟩ :=
      ((tendsto_firstIndex_atTop hpos).eventually_ge_atTop N).exists_forall_of_atTop
    obtain ⟨k, hk_ge, hk_mem⟩ := hω (max K₀ K₁)
    have hk_K₀ : K₀ ≤ k := (le_max_left K₀ K₁).trans hk_ge
    have hk_K₁ : K₁ ≤ k := (le_max_right K₀ K₁).trans hk_ge
    obtain ⟨hgap, hlk⟩ := hK₀ k hk_K₀
    have hchar : charLevel ν (firstIndex ν k) = k := charLevel_firstIndex_eq hpos hgap
    refine ⟨firstIndex ν k, hK₁ k hk_K₁, ?_⟩
    have hhit : sampleMax ξ (firstIndex ν k) ω = k - l := hk_mem
    rw [hhit, hchar, Int.ofNat_sub hlk]
  have hpos_lim : 0 < μ.real (Filter.limsup A atTop) :=
    (one_div_pos.mpr hK_pos).trans_le hks
  have hpos_hit :
      0 < μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (l : ℤ)} := by
    have hpos_limsup : 0 < μ (Filter.limsup A atTop) := by
      rw [pos_iff_ne_zero]
      intro h0
      rw [measureReal_def, h0, ENNReal.toReal_zero] at hpos_lim
      exact lt_irrefl 0 hpos_lim
    exact hpos_limsup.trans_le (measure_mono hsub)
  have h01 := measure_frequently_sampleMax_sub_eq_zero_or_one hξ (-(l : ℤ))
  have h01' :
      μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (l : ℤ)} = 0 ∨
        μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) - (l : ℤ)} = 1 := by
    simpa only [sub_eq_add_neg] using h01
  exact h01'.resolve_left hpos_hit.ne'

end Theorem3ExactLowerHits

/-! ### 3. Corollary 2: Slow-Tail Stabilization (`liminf = -m`) and Exact Hitting -/

section Corollary2

/-- Pointwise characterization of `liminf (sampleMax ξ n ω - charLevel ν n) = -(m : ℝ)` in
`EReal` for `1 ≤ m`. -/
private lemma liminf_sampleMax_sub_charLevel_eq_neg_nat_iff {Ω : Type*}
    (ξ : ℕ → Ω → ℕ) (ν : Measure ℕ) (m : ℕ) (ω : Ω) :
    Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-((m : ℤ) : ℝ)) : EReal) ↔
      (¬ ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - ((m + 1 : ℕ) : ℤ)) ∧
        (∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (m : ℤ)) := by
  let u : ℕ → ℤ := fun n ↦ (sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ)
  have hfun : (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal)) =
      fun n : ℕ ↦ ((u n : ℝ) : EReal) := by
    ext n; dsimp only [u]; push_cast; rfl
  have hnegm : ((-((m : ℤ) : ℝ)) : EReal) = (((-(m : ℤ) : ℤ) : ℝ) : EReal) := by push_cast; rfl
  rw [hfun, hnegm, ereal_liminf_intCast_eq_coe_iff_le u (-(m : ℤ)), not_frequently]
  refine and_congr (eventually_congr (Eventually.of_forall fun n ↦ ?_))
    (frequently_congr (Eventually.of_forall fun n ↦ ?_))
  · dsimp only [u]; omega
  · dsimp only [u]; omega

/-- Corollary 2(i): under `Monotone (stepLogTail ν)` and `stepLogTail ν n → ∞`, if
`∑_k exp(-exp(m * r(k + 1))) < ∞` and `∑_k exp(-exp((m - 1) * r(k + 1))) = ∞` for `1 ≤ m`,
then `μ {ω | liminf_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = -m} = 1`. -/
theorem corollary2_part_i {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {m : ℕ} (hm : 1 ≤ m)
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-Real.exp ((m : ℝ) * stepLogTail ν (k + 1)))))
    (hdiv : ¬ Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((m - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    μ {ω : Ω | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-((m : ℝ)) : ℝ) : EReal)} = 1 := by
  have : IsProbabilityMeasure μ := hξ.isProbabilityMeasure_left
  let Em : Set Ω :=
    {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - (m : ℤ)}
  let Em1 : Set Ω :=
    {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) ≤ (charLevel ν n : ℤ) - ((m + 1 : ℕ) : ℤ)}
  let L : Set Ω :=
    {ω : Ω | Filter.liminf
      (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
      atTop = ((-((m : ℝ)) : ℝ) : EReal)}
  have hsum' : Summable (fun k : ℕ ↦
      Real.exp (-Real.exp ((((m + 1) - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1)))) := by
    simpa using hsum
  have hEm1_zero : μ Em1 = 0 :=
    theorem2_part_ii_convergent hξ hpos hmono htend (by omega : 1 < m + 1) hsum'
  have hEm_one : μ Em = 1 := by
    rcases eq_or_lt_of_le hm with rfl | hm1
    · exact theorem2_part_i hξ hpos htend
    · exact theorem2_part_ii_divergent hξ hpos hmono htend hm1 hdiv
  have hEm_meas : MeasurableSet Em :=
    measurableSet_frequently_sampleMax_of_measurable hξ.measurable
      (fun n v ↦ (v : ℤ) ≤ (charLevel ν n : ℤ) - (m : ℤ))
  have hae_Em : ∀ᵐ ω ∂μ, ω ∈ Em := by
    rw [ae_iff]
    change μ Emᶜ = 0
    rw [prob_compl_eq_one_sub hEm_meas, hEm_one, tsub_self]
  have hae_not_Em1 : ∀ᵐ ω ∂μ, ω ∉ Em1 := by
    rw [ae_iff]
    have hEq : {ω : Ω | ¬ ω ∉ Em1} = Em1 := by ext ω; simp
    rwa [hEq]
  have hsub : Em1ᶜ ∩ Em ⊆ L := fun ω ⟨h1, h2⟩ ↦
    (liminf_sampleMax_sub_charLevel_eq_neg_nat_iff ξ ν m ω).mpr ⟨h1, h2⟩
  have hae_L : ∀ᵐ ω ∂μ, ω ∈ L := (hae_not_Em1.and hae_Em).mono fun ω hω ↦ hsub hω
  have hc : μ Lᶜ = 0 := ae_iff.mp hae_L
  refine le_antisymm prob_le_one ?_
  calc (1 : ℝ≥0∞) = μ Set.univ := measure_univ.symm
    _ = μ (L ∪ Lᶜ) := by rw [Set.union_compl_self]
    _ ≤ μ L + μ Lᶜ := measure_union_le L Lᶜ
    _ = μ L := by rw [hc, add_zero]

/-- Divergence of `∑_k exp(-exp((m - 1) * r(k + 1)))` for `2 ≤ m` implies divergence of
`∑_k exp(-k₀ * r(k + 1))` for every `k₀ : ℕ` when `r(n) → ∞`. -/
private lemma not_summable_exp_neg_mul_of_not_summable_double_exp {r : ℕ → ℝ}
    (htend : Tendsto r atTop atTop) {m : ℕ} (hm2 : 2 ≤ m)
    (hdiv : ¬ Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((m - 1 : ℕ) : ℝ) * r (k + 1)))))
    (k₀ : ℕ) :
    ¬ Summable (fun k : ℕ ↦ Real.exp (-(k₀ : ℝ) * r (k + 1))) := by
  intro hsum
  apply hdiv
  have hm_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by
    have : 1 ≤ m - 1 := by omega
    exact Nat.cast_pos.mpr this
  have hexp_large : ∀ᶠ k in atTop,
      (k₀ : ℝ) * r (k + 1) ≤ Real.exp (((m - 1 : ℕ) : ℝ) * r (k + 1)) := by
    have ht_shift : Tendsto (fun k : ℕ ↦ r (k + 1)) atTop atTop :=
      htend.comp (tendsto_add_atTop_nat 1)
    obtain ⟨M, hM_pos, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ x : ℝ, M ≤ x →
        (k₀ : ℝ) * x ≤ Real.exp (((m - 1 : ℕ) : ℝ) * x) := by
      refine ⟨max 1 (2 * ((k₀ : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 2)), by positivity, fun x hx ↦ ?_⟩
      have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
      have hx2 : 2 * ((k₀ : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 2) ≤ x := (le_max_right _ _).trans hx
      have hsq : (((m - 1 : ℕ) : ℝ) * x) ^ 2 / 2 ≤
          Real.exp (((m - 1 : ℕ) : ℝ) * x) := by
        have hy_nn : 0 ≤ ((m - 1 : ℕ) : ℝ) * x := mul_nonneg hm_pos.le (by linarith)
        have h3 := Real.sum_le_exp_of_nonneg hy_nn 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one,
          Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, Nat.cast_ofNat,
          div_one] at h3
        linarith
      have hk_le : (k₀ : ℝ) * x ≤ (((m - 1 : ℕ) : ℝ) * x) ^ 2 / 2 := by
        have hmul := mul_le_mul_of_nonneg_left hx2
          (by positivity : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) ^ 2 * x)
        have hlhs : ((m - 1 : ℕ) : ℝ) ^ 2 * x * (2 * ((k₀ : ℝ) / ((m - 1 : ℕ) : ℝ) ^ 2)) =
            2 * ((k₀ : ℝ) * x) := by
          field_simp [hm_pos.ne']
        have hrhs : ((m - 1 : ℕ) : ℝ) ^ 2 * x * x = (((m - 1 : ℕ) : ℝ) * x) ^ 2 := by ring
        linarith
      exact hk_le.trans hsq
    filter_upwards [ht_shift.eventually_ge_atTop M] with k hk
    exact hM (r (k + 1)) hk
  obtain ⟨K₀, hK₀⟩ := hexp_large.exists_forall_of_atTop
  rw [← summable_nat_add_iff K₀]
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_)
    ((summable_nat_add_iff K₀).mpr hsum)
  exact Real.exp_le_exp.mpr (by linarith [hK₀ (k + K₀) (Nat.le_add_left K₀ k)])

/-- Monotonicity of divergence in `l ≤ m` for `∑_k exp(-exp((l - 1) * r(k + 1)))`. -/
private lemma not_summable_double_exp_of_le {r : ℕ → ℝ} (hr_nn : ∀ k, 0 ≤ r k)
    {l m : ℕ} (hlm : l ≤ m)
    (hdiv : ¬ Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((m - 1 : ℕ) : ℝ) * r (k + 1))))) :
    ¬ Summable (fun k : ℕ ↦ Real.exp (-Real.exp (((l - 1 : ℕ) : ℝ) * r (k + 1)))) := by
  intro hsum
  apply hdiv
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun k ↦ ?_) hsum
  have hcast : ((l - 1 : ℕ) : ℝ) ≤ ((m - 1 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (Nat.sub_le_sub_right hlm 1)
  have hmul : ((l - 1 : ℕ) : ℝ) * r (k + 1) ≤ ((m - 1 : ℕ) : ℝ) * r (k + 1) :=
    mul_le_mul_of_nonneg_right hcast (hr_nn (k + 1))
  exact Real.exp_le_exp.mpr (neg_le_neg (Real.exp_le_exp.mpr hmul))

/-- Corollary 2(ii) (nonnegative and negative integer shifts under `2 ≤ m` and `r(n)/n → 0`):
when `∑_k exp(-exp((m - 1) * r(k + 1))) = ∞` with `2 ≤ m`, `sampleMax ξ n ω = charLevel ν n + l`
occurs infinitely often a.s. for every `l ≥ 0`, and (when `r(n) / n → 0`) also for every
integer `-m ≤ l ≤ -1`. -/
theorem corollary2_part_ii {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {m : ℕ} (hm2 : 2 ≤ m)
    (hlittleo : Tendsto (fun n : ℕ ↦ stepLogTail ν n / (n : ℝ)) atTop (𝓝 0))
    (hdiv : ¬ Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((m - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    ∀ l : ℤ, -(m : ℤ) ≤ l →
      μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1 := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  intro l hl
  rcases le_or_gt 0 l with hl0 | hl_neg
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hl0
    have hdiv_k :
        ¬ Summable (fun j : ℕ ↦ Real.exp (-((k : ℕ) : ℝ) * stepLogTail ν (j + 1))) := by
      have hk' := not_summable_exp_neg_mul_of_not_summable_double_exp htend hm2 hdiv k
      simpa only [neg_mul] using hk'
    have hdiv_succ :
        ¬ Summable (fun j : ℕ ↦
          Real.exp (-((k + 1 - 1 : ℕ) : ℝ) * stepLogTail ν (j + 1))) := by
      have hsub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by norm_num
      refine fun h ↦ hdiv_k ?_
      simpa only [neg_mul, hsub] using h
    exact corollary1_nonneg_hits_int hξ hpos hmono htend hdiv_succ
      (Int.natCast_nonneg k) (by omega : (k : ℤ) ≤ ((k + 1 : ℕ) : ℤ))
  · have hl_pos : 1 ≤ (-l).toNat := by omega
    have hl_le : (-l).toNat ≤ m := by omega
    have hdiv_l := not_summable_double_exp_of_le (stepLogTail_nonneg hpos) hl_le hdiv
    have ht3 := theorem3 hξ hpos hmono htend hl_pos hlittleo hdiv_l
    have heq_l : -((-l).toNat : ℤ) = l := by omega
    simpa only [sub_eq_add_neg, heq_l] using ht3

/-- Full Corollary 2: for `2 ≤ m`, under `Monotone (stepLogTail ν)`, `stepLogTail ν n → ∞`,
`stepLogTail ν n / n → 0`, convergence of `∑_k exp(-exp(m * r(k + 1)))`, and divergence of
`∑_k exp(-exp((m - 1) * r(k + 1)))`, we have:
(i) `μ {ω | liminf_{n → ∞} (sampleMax ξ n ω - charLevel ν n) = -m} = 1`; and
(ii) `μ {ω | ∃ᶠ n in atTop, sampleMax ξ n ω = charLevel ν n + l} = 1` for every `l : ℤ` with
`-(m : ℤ) ≤ l` (including `l ∈ {1, ..., -m}` and every `l ≥ 0`). -/
theorem corollary2 {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {m : ℕ} (hm2 : 2 ≤ m)
    (hlittleo : Tendsto (fun n : ℕ ↦ stepLogTail ν n / (n : ℝ)) atTop (𝓝 0))
    (hsum : Summable (fun k : ℕ ↦ Real.exp (-Real.exp ((m : ℝ) * stepLogTail ν (k + 1)))))
    (hdiv : ¬ Summable (fun k : ℕ ↦
      Real.exp (-Real.exp (((m - 1 : ℕ) : ℝ) * stepLogTail ν (k + 1))))) :
    μ {ω : Ω | Filter.liminf
        (fun n : ℕ ↦ (((sampleMax ξ n ω : ℤ) - (charLevel ν n : ℤ) : ℝ) : EReal))
        atTop = ((-((m : ℝ)) : ℝ) : EReal)} = 1 ∧
      ∀ l : ℤ, -(m : ℤ) ≤ l →
        μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + l} = 1 :=
  ⟨corollary2_part_i hξ hpos hmono htend (by omega) hsum hdiv,
    corollary2_part_ii hξ hpos hmono htend hm2 hlittleo hdiv⟩

end Corollary2

/-! ### 4. Theorem B(i): Ultra-Slowly Growing Step Hazards -/

section TheoremBPartI

/-- Any sequence `r(n) = χ(n) * log (log n)` with `χ(n) → 0` satisfies both `r(n) / n → 0` and
divergence of `∑_k exp(-exp(j * r(k + 1)))` for every `j : ℕ`. -/
private lemma theoremB_part_i_series {r χ : ℕ → ℝ}
    (hχ_eq : ∀ᶠ n in atTop, r n = χ n * Real.log (Real.log (n : ℝ)))
    (hχ_zero : Tendsto χ atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦ r n / (n : ℝ)) atTop (𝓝 0) ∧
      ∀ j : ℕ, ¬ Summable (fun k : ℕ ↦ Real.exp (-Real.exp ((j : ℝ) * r (k + 1)))) := by
  have hlog_div : Tendsto (fun n : ℕ ↦ Real.log (Real.log (n : ℝ)) / (n : ℝ)) atTop (𝓝 0) := by
    have hlog_n : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ ↦ 2 / Real.sqrt x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
      · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_nonneg (Real.log_nonneg hx) (by linarith)
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
        have hle := Real.log_le_sub_one_of_pos hsx
        rw [Real.log_sqrt hx.le] at hle
        calc Real.log x / x
            ≤ (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by
              rw [Real.mul_self_sqrt hx.le]
              exact div_le_div_of_nonneg_right (by linarith) hx.le
          _ = 2 / Real.sqrt x := by field_simp [hsx.ne']
    have hnat : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      hlog_n.comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnat ?_ ?_
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have h3 : Real.exp 1 < (n : ℝ) := by
        have h1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
        exact lt_of_lt_of_le h1 (by exact_mod_cast hn)
      have hlog_gt1 : 1 < Real.log (n : ℝ) := by
        rwa [← Real.log_exp 1, Real.log_lt_log_iff (Real.exp_pos 1) (by positivity)]
      exact div_nonneg (Real.log_nonneg hlog_gt1.le) (by positivity)
    · filter_upwards [eventually_ge_atTop 3] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      exact div_le_div_of_nonneg_right (Real.log_le_self hlog_pos.le) hn_pos.le
  have hlittleo : Tendsto (fun n : ℕ ↦ r n / (n : ℝ)) atTop (𝓝 0) := by
    have hmul :
        Tendsto (fun n : ℕ ↦ χ n * (Real.log (Real.log (n : ℝ)) / (n : ℝ))) atTop (𝓝 0) := by
      simpa only [mul_zero] using hχ_zero.mul hlog_div
    refine hmul.congr' ?_
    filter_upwards [hχ_eq] with n hn
    rw [hn, mul_div_assoc]
  refine ⟨hlittleo, fun j hsum ↦ ?_⟩
  rcases eq_or_ne j 0 with rfl | hj_pos
  · have hconst : (fun k : ℕ ↦ Real.exp (-Real.exp (((0 : ℕ) : ℝ) * r (k + 1)))) =
        fun _ ↦ Real.exp (-1) := funext fun k ↦ by simp
    rw [hconst] at hsum
    have h0 := hsum.tendsto_atTop_zero
    have hne : Real.exp (-1) ≠ 0 := (Real.exp_pos (-1)).ne'
    exact hne (tendsto_nhds_unique tendsto_const_nhds h0)
  · have hj_pos' : 0 < j := Nat.pos_of_ne_zero hj_pos
    have hdiv_harmonic : ¬ Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) := by
      intro hs
      have hbase : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) := by
        rw [← summable_nat_add_iff 1]
        refine hs.congr fun k ↦ ?_
        simp only [Nat.cast_add, Nat.cast_one]
      exact Real.not_summable_one_div_natCast hbase
    apply hdiv_harmonic
    have hχ_shift : Tendsto (fun k : ℕ ↦ χ (k + 1)) atTop (𝓝 0) :=
      hχ_zero.comp (tendsto_add_atTop_nat 1)
    have hr_shift : ∀ᶠ k : ℕ in atTop,
        r (k + 1) = χ (k + 1) * Real.log (Real.log ((k + 1 : ℕ) : ℝ)) :=
      (tendsto_add_atTop_nat 1).eventually hχ_eq
    have heps : (0 : ℝ) < 1 / (j : ℝ) := by positivity
    have hev_le : ∀ᶠ k : ℕ in atTop,
        (1 : ℝ) / ((k : ℝ) + 1) ≤ Real.exp (-Real.exp ((j : ℝ) * r (k + 1))) := by
      filter_upwards [eventually_ge_atTop 3, hr_shift,
        hχ_shift.eventually (gt_mem_nhds heps)] with k hk3 hrk hχ_lt
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_cast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hlog_pos : 0 < Real.log ((k : ℝ) + 1) := by
        refine Real.log_pos ?_
        have hk3' : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
        linarith
      have hlog2_pos : 0 < Real.log (Real.log ((k : ℝ) + 1)) := by
        have h1 : Real.exp 1 < (k : ℝ) + 1 := by
          have : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          have : (4 : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast (by omega : 4 ≤ k + 1)
          linarith
        have hlog1 : 1 < Real.log ((k : ℝ) + 1) :=
          lt_of_eq_of_lt (Real.log_exp 1).symm (Real.log_lt_log (Real.exp_pos 1) h1)
        exact Real.log_pos hlog1
      have hmul_le : (j : ℝ) * r (k + 1) ≤ Real.log (Real.log ((k : ℝ) + 1)) := by
        rw [hrk, hk_cast]
        have hj_pos_r : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr hj_pos'
        calc (j : ℝ) * (χ (k + 1) * Real.log (Real.log ((k : ℝ) + 1)))
            = ((j : ℝ) * χ (k + 1)) * Real.log (Real.log ((k : ℝ) + 1)) := by ring
          _ ≤ 1 * Real.log (Real.log ((k : ℝ) + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ hlog2_pos.le
              have := mul_le_mul_of_nonneg_left hχ_lt.le hj_pos_r.le
              rwa [mul_one_div_cancel hj_pos_r.ne'] at this
          _ = Real.log (Real.log ((k : ℝ) + 1)) := one_mul _
      have hexp_le : Real.exp ((j : ℝ) * r (k + 1)) ≤ Real.log ((k : ℝ) + 1) := by
        calc Real.exp ((j : ℝ) * r (k + 1))
            ≤ Real.exp (Real.log (Real.log ((k : ℝ) + 1))) := Real.exp_le_exp.mpr hmul_le
          _ = Real.log ((k : ℝ) + 1) := Real.exp_log hlog_pos
      calc (1 : ℝ) / ((k : ℝ) + 1)
          = Real.exp (-Real.log ((k : ℝ) + 1)) := by
              rw [Real.exp_neg, Real.exp_log hk1_pos, one_div]
        _ ≤ Real.exp (-Real.exp ((j : ℝ) * r (k + 1))) :=
              Real.exp_le_exp.mpr (neg_le_neg hexp_le)
    obtain ⟨K₀, hK₀⟩ := hev_le.exists_forall_of_atTop
    rw [← summable_nat_add_iff K₀]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      ((summable_nat_add_iff K₀).mpr hsum)
    have hle_K₀ := hK₀ (k + K₀) (Nat.le_add_left K₀ k)
    simpa only [Nat.cast_add, add_assoc] using hle_K₀

/-- Theorem B(i): under `Monotone (stepLogTail ν)` and `stepLogTail ν n → ∞`, if
`stepLogTail ν n = χ(n) * log (log n)` eventually with `χ(n) → 0`, then for every integer
`m : ℤ`, `μ {ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} = 1`. -/
theorem theoremB_part_i {Ω : Type*} [MeasurableSpace Ω]
    {ξ : ℕ → Ω → ℕ} {ν : Measure ℕ} {μ : Measure Ω}
    (hξ : ProbabilityTheory.IsIIDSample ξ ν μ) (hpos : ∀ i : ℕ, ν {i} ≠ 0)
    (hmono : Monotone (stepLogTail ν)) (htend : Tendsto (stepLogTail ν) atTop atTop)
    {χ : ℕ → ℝ} (hχ_eq : ∀ᶠ n in atTop, stepLogTail ν n = χ n * Real.log (Real.log (n : ℝ)))
    (hχ_zero : Tendsto χ atTop (𝓝 0)) (m : ℤ) :
    μ {ω : Ω | ∃ᶠ n in atTop, (sampleMax ξ n ω : ℤ) = (charLevel ν n : ℤ) + m} = 1 := by
  have : IsProbabilityMeasure ν := hξ.isProbabilityMeasure_right
  obtain ⟨hlittleo, hdiv_all⟩ := theoremB_part_i_series hχ_eq hχ_zero
  rcases le_or_gt 0 m with hm0 | hm_neg
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0
    have hdiv_exp :
        ¬ Summable (fun j : ℕ ↦
          Real.exp (-Real.exp (((k + 2 - 1 : ℕ) : ℝ) * stepLogTail ν (j + 1)))) := by
      have hsub : ((k + 2 - 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) := by norm_num
      refine fun h ↦ hdiv_all (k + 1) ?_
      simpa only [hsub] using h
    have hk_div :
        ¬ Summable (fun j : ℕ ↦ Real.exp (-((k : ℝ) * stepLogTail ν (j + 1)))) := by
      simpa only [neg_mul] using
        not_summable_exp_neg_mul_of_not_summable_double_exp htend (by omega : 2 ≤ k + 2)
          hdiv_exp k
    have hdiv_succ :
        ¬ Summable (fun j : ℕ ↦
          Real.exp (-((k + 1 - 1 : ℕ) : ℝ) * stepLogTail ν (j + 1))) := by
      have hsub : ((k + 1 - 1 : ℕ) : ℝ) = (k : ℝ) := by norm_num
      refine fun h ↦ hk_div ?_
      simpa only [neg_mul, hsub] using h
    exact corollary1_nonneg_hits_int hξ hpos hmono htend hdiv_succ
      (Int.natCast_nonneg k) (by omega : (k : ℤ) ≤ ((k + 1 : ℕ) : ℤ))
  · have hl_pos : 1 ≤ (-m).toNat := by omega
    have ht3 := theorem3 hξ hpos hmono htend hl_pos hlittleo (hdiv_all ((-m).toNat - 1))
    have heq_m : -((-m).toNat : ℤ) = m := by omega
    simpa only [sub_eq_add_neg, heq_m] using ht3

end TheoremBPartI

end Papers.arxiv_2503_20487
