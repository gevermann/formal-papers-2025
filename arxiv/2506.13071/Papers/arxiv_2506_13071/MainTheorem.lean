module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adriel Barretto, Zachary Lubberts,
   "Limiting distributions of ratios of Binomial random variables", arXiv:2506.13071,
   https://arxiv.org/abs/2506.13071v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.NNReal.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.Filter.Prod
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.UnitInterval
public import Papers.arxiv_2506_13071.CounterexampleAndFilters
public import Papers.arxiv_2506_13071.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2506_13071.MatrixConcentration
import Papers.arxiv_2506_13071.TaylorHessian
import TauCeti.MeasureTheory.Function.TendstoInDistribution

/-!
# Main Asymptotic Normality Theorems for Ratios of Binomial Random Variables

Main convergence-in-probability and convergence-in-distribution theorems for the centered and
scaled ratio `binomialRatio s r X Y = X ^ s / (X + Y) ^ r` of independent Binomial random
variables across all three asymptotic parameter regimes of Barretto and Lubberts (*Limiting
distributions of ratios of Binomial random variables*, `arXiv:2506.13071`), proved in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2506_13071.binomialRatioFun_mean_eq`: centering identity
  `binomialRatioFun s r (n * p) (m * p) = (n ^ s / (n + m) ^ r) * p ^ (s - r)`.
- `Papers.arxiv_2506_13071.measureReal_abs_remainder_gt_le`: high-probability union bound on
  the scaled Taylor remainder tail via Hoeffding concentration boxes.
- `Papers.arxiv_2506_13071.tendstoInProb_scaled_remainder_i`,
  `Papers.arxiv_2506_13071.tendstoInProb_scaled_remainder_ii_iii`: convergence in probability to
  `0` of the scaled quadratic Taylor remainder in Regime (i) (`m / n → ∞`,
  `m * log m * n ^ (-3 / 2) → 0`) and Regimes (ii)--(iii) (`m / n → α` for `0 ≤ α`).
- `Papers.arxiv_2506_13071.thm_main_linear_i`,
  `Papers.arxiv_2506_13071.thm_main_linear_ii_iii`: Gaussian central limit theorems for the
  scaled first-order Taylor linearization `binomialRatioLinear`.
- `Papers.arxiv_2506_13071.thm_main_case_i`, `Papers.arxiv_2506_13071.thm_main_case_ii`,
  `Papers.arxiv_2506_13071.thm_main_case_iii`, `Papers.arxiv_2506_13071.thm_main`: asymptotic
  normality of `binomialRatio s r X Y` across general countably generated filters in all three
  regimes.
- `Papers.arxiv_2506_13071.tendstoInDistribution_binomialRatio_congr_zero`: invariance of the
  limiting distribution under arbitrary redefinition on the zero-denominator event `X + Y = 0`.
- `Papers.arxiv_2506_13071.thm_main_seq_i`, `Papers.arxiv_2506_13071.thm_main_seq_ii`,
  `Papers.arxiv_2506_13071.thm_main_seq_iii`: sequential specializations along `Filter.atTop`.
- `Papers.arxiv_2506_13071.thm_main_bivariate_i`,
  `Papers.arxiv_2506_13071.thm_main_bivariate_ii`,
  `Papers.arxiv_2506_13071.thm_main_bivariate_iii`: bivariate specializations along
  `bivariateRatioFilter_i`, `bivariateRatioFilter_ii α`, and `bivariateRatioFilter_iii`.
- `Papers.arxiv_2506_13071.thm_main_nonvacuity_witness`: explicit product-space Binomial
  witnesses establishing joint satisfiability and strictly positive variances in all three regimes.

## Source correspondence

- `main.tex`:
  - Section 2 (`\label{eq:approx}`, centering term and remainder union bound):
    `binomialRatioFun_mean_eq`, `measureReal_abs_remainder_gt_le`.
  - Section 2 (`\label{thm:main}`, proof of remainder negligibility):
    `tendstoInProb_scaled_remainder_i`, `tendstoInProb_scaled_remainder_ii_iii`.
  - Section 2 (`\label{thm:main}`, linear CLT and main theorem parts (i)--(iii)):
    `thm_main_linear_i`, `thm_main_linear_ii_iii`, `thm_main_case_i`, `thm_main_case_ii`,
    `thm_main_case_iii`, `thm_main`, `thm_main_seq_i`, `thm_main_seq_ii`, `thm_main_seq_iii`,
    `thm_main_bivariate_i`, `thm_main_bivariate_ii`, `thm_main_bivariate_iii`.

## Formalization Notes

- In `main.tex`, the displayed definition writes
  `R = X ^ r / (X + Y) ^ s` whereas the Abstract, Section 1, Section 2
  prose, Section 3, and the conclusions of `\label{thm:main}` use `R = X ^ s / (X + Y) ^ r`. The
  theorems in this module formalize the intended `R = X ^ s / (X + Y) ^ r` (`binomialRatio s r`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2506_13071

/-! ### Centering Identity and Remainder Tail Decomposition -/

/-- Factoring the centering value `binomialRatioFun s r (n * p) (m * p)` as
`(n ^ s / (n + m) ^ r) * p ^ (s - r)` for `0 < p`. -/
theorem binomialRatioFun_mean_eq (s r : ℝ) (n m : ℕ) {p : ℝ} (hp : 0 < p) :
    binomialRatioFun s r ((n : ℝ) * p) ((m : ℝ) * p) =
      ((n : ℝ) ^ s / ((n : ℝ) + m) ^ r) * p ^ (s - r) := by
  rw [binomialRatioFun_def]
  have hsum : (n : ℝ) * p + (m : ℝ) * p = ((n : ℝ) + m) * p := by ring
  rw [hsum, Real.mul_rpow (Nat.cast_nonneg n) hp.le, Real.mul_rpow (by positivity) hp.le,
    Real.rpow_sub hp s r]
  ring

/-- Union bound decomposing the tail probability of `|scale * binomialRatioRemainder s r n m p X Y|`
into the intersection with the `C * √(n * log n)` and `C * √(m * log m)` concentration boxes plus
the two `C * n ^ (-2)` and `C * m ^ (-2)` Hoeffding tail terms. -/
theorem measureReal_abs_remainder_gt_le (s r scale : ℝ) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (p : unitInterval) {C ε : ℝ} (hC : 2 ≤ C)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℕ}
    (hX : HasLaw X Bin(n, p) P) (hY : HasLaw Y Bin(m, p) P) :
    P.real {ω | ε < |scale * binomialRatioRemainder s r n m (p : ℝ) (X ω : ℝ) (Y ω : ℝ)|} ≤
      P.real ({ω | ε < |scale * binomialRatioRemainder s r n m (p : ℝ) (X ω : ℝ) (Y ω : ℝ)|} ∩
        ({ω | |(X ω : ℝ) - (n : ℝ) * (p : ℝ)| ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))} ∩
         {ω | |(Y ω : ℝ) - (m : ℝ) * (p : ℝ)| ≤ C * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))})) +
        C * (n : ℝ) ^ (-2 : ℤ) + C * (m : ℝ) ^ (-2 : ℤ) := by
  have : IsFiniteMeasure P := hX.isFiniteMeasure
  let E : Set Ω :=
    {ω | ε < |scale * binomialRatioRemainder s r n m (p : ℝ) (X ω : ℝ) (Y ω : ℝ)|}
  let Ax : Set Ω :=
    {ω | |(X ω : ℝ) - (n : ℝ) * (p : ℝ)| ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))}
  let Ay : Set Ω :=
    {ω | |(Y ω : ℝ) - (m : ℝ) * (p : ℝ)| ≤ C * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))}
  let Bx : Set Ω :=
    {ω | C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) < |(X ω : ℝ) - (n : ℝ) * (p : ℝ)|}
  let By : Set Ω :=
    {ω | C * Real.sqrt ((m : ℝ) * Real.log (m : ℝ)) < |(Y ω : ℝ) - (m : ℝ) * (p : ℝ)|}
  have hsub : E ⊆ (E ∩ (Ax ∩ Ay)) ∪ (Bx ∪ By) := by
    intro ω hω
    by_cases hx : |(X ω : ℝ) - (n : ℝ) * (p : ℝ)| ≤ C * Real.sqrt ((n : ℝ) * Real.log (n : ℝ))
    · by_cases hy : |(Y ω : ℝ) - (m : ℝ) * (p : ℝ)| ≤ C * Real.sqrt ((m : ℝ) * Real.log (m : ℝ))
      · exact Or.inl ⟨hω, hx, hy⟩
      · exact Or.inr (Or.inr (not_le.mp hy))
    · exact Or.inr (Or.inl (not_le.mp hx))
  calc P.real E
      ≤ P.real ((E ∩ (Ax ∩ Ay)) ∪ (Bx ∪ By)) := measureReal_mono hsub
    _ ≤ P.real (E ∩ (Ax ∩ Ay)) + P.real (Bx ∪ By) :=
        measureReal_union_le (E ∩ (Ax ∩ Ay)) (Bx ∪ By)
    _ ≤ P.real (E ∩ (Ax ∩ Ay)) + (P.real Bx + P.real By) :=
        add_le_add le_rfl (measureReal_union_le Bx By)
    _ ≤ P.real (E ∩ (Ax ∩ Ay)) + (C * (n : ℝ) ^ (-2 : ℤ) + C * (m : ℝ) ^ (-2 : ℤ)) :=
        add_le_add le_rfl (add_le_add
          (measureReal_abs_sub_binomial_gt_sqrt_log_le n hn p hX hC)
          (measureReal_abs_sub_binomial_gt_sqrt_log_le m hm p hY hC))
    _ = P.real (E ∩ (Ax ∩ Ay)) + C * (n : ℝ) ^ (-2 : ℤ) + C * (m : ℝ) ^ (-2 : ℤ) := by ring

/-! ### Convergence in Probability of the Scaled Remainder -/

private lemma eventually_two_mul_sqrt_mul_log_le {p : ℝ} (hp : 0 < p) :
    ∀ᶠ k : ℕ in Filter.atTop,
      2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) ≤ (k : ℝ) * p / 2 := by
  have hlog_id : Tendsto (fun x : ℝ ↦ Real.log x / x) Filter.atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have hδ : 0 < p ^ 2 / 16 := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlog_id.eventually (gt_mem_nhds hδ))
  obtain ⟨N, hN⟩ := exists_nat_ge (max M 1)
  refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
  have hkM : M ≤ (k : ℝ) := (le_max_left M 1).trans (hN.trans (Nat.cast_le.mpr hk))
  have hk1 : (1 : ℝ) ≤ k := (le_max_right M 1).trans (hN.trans (Nat.cast_le.mpr hk))
  have hk_pos : (0 : ℝ) < k := by linarith
  have hdiv : Real.log (k : ℝ) ≤ (p ^ 2 / 16) * (k : ℝ) :=
    (div_le_iff₀ hk_pos).mp (hM (k : ℝ) hkM).le
  have hsq : 4 * ((k : ℝ) * Real.log (k : ℝ)) ≤ ((k : ℝ) * p / 2) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (4 * ((k : ℝ) * Real.log (k : ℝ))) ≤ (k : ℝ) * p / 2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have h4 : Real.sqrt (4 * ((k : ℝ) * Real.log (k : ℝ))) =
      2 * Real.sqrt ((k : ℝ) * Real.log (k : ℝ)) := by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  linarith

private lemma tendsto_natCast_zpow_neg_two {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun i ↦ (n i : ℝ) ^ (-2 : ℤ)) l (𝓝 0) := by
  have hsq : Tendsto (fun i ↦ (n i : ℝ) ^ 2) l atTop :=
    (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop.comp hn)
  refine (tendsto_inv_atTop_zero.comp hsq).congr fun i ↦ ?_
  simp [zpow_neg]

private lemma ratio_rpow_sub_one_le {c q : ℝ} (hc : 0 < c) (hcq : c ≤ q) (hq1 : q ≤ 1) (r : ℝ) :
    q ^ (r - 1) ≤ max 1 (c ^ (r - 1)) := by
  have hq0 : 0 ≤ q := hc.le.trans hcq
  rcases le_total 1 r with hr1 | hr1
  · exact (Real.rpow_le_one hq0 hq1 (sub_nonneg.mpr hr1)).trans (le_max_left _ _)
  · exact (Real.rpow_le_rpow_of_nonpos hc hcq (sub_nonpos.mpr hr1)).trans (le_max_right _ _)

private lemma log_natCast_add_nonneg (n m : ℕ) : 0 ≤ Real.log ((n : ℝ) + m) := by
  rw [← Nat.cast_add]
  exact Real.log_natCast_nonneg (n + m)

private lemma tendstoInProb_scaled_remainder_of_bound {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    {l : Filter ι} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {scale : ι → ℝ} (hscale_nn : ∀ᶠ i in l, 0 ≤ scale i)
    (hscale : ∀ K > 0, Tendsto
      (fun i ↦ scale i * (K * (n i : ℝ) ^ (s - 2) * Real.log ((n i : ℝ) + m i) /
        ((n i : ℝ) + m i) ^ (r - 1))) l (𝓝 0))
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |scale i * binomialRatioRemainder s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ)|})
      l (𝓝 0) := by
  obtain ⟨K, hK, hrem⟩ :=
    abs_binomialRatioRemainder_le hs hr hp₀ hp₁ (by norm_num : (0 : ℝ) < 2)
  have hB : ∀ᶠ i in l,
      scale i * (K * (n i : ℝ) ^ (s - 2) * Real.log ((n i : ℝ) + m i) /
        ((n i : ℝ) + m i) ^ (r - 1)) < ε / 2 :=
    (hscale K hK).eventually (gt_mem_nhds (half_pos hε))
  have hn2 : ∀ᶠ i in l, 2 ≤ n i := hn.eventually (eventually_ge_atTop 2)
  have hm2 : ∀ᶠ i in l, 2 ≤ m i := hm.eventually (eventually_ge_atTop 2)
  have hdn : ∀ᶠ i in l,
      2 * Real.sqrt ((n i : ℝ) * Real.log (n i : ℝ)) ≤ (n i : ℝ) * (p : ℝ) / 2 :=
    hn.eventually (eventually_two_mul_sqrt_mul_log_le hp₀)
  have hdm : ∀ᶠ i in l,
      2 * Real.sqrt ((m i : ℝ) * Real.log (m i : ℝ)) ≤ (m i : ℝ) * (p : ℝ) / 2 :=
    hm.eventually (eventually_two_mul_sqrt_mul_log_le hp₀)
  have hupper : Tendsto (fun i ↦ 2 * (n i : ℝ) ^ (-2 : ℤ) + 2 * (m i : ℝ) ^ (-2 : ℤ)) l (𝓝 0) := by
    have h1 := (tendsto_natCast_zpow_neg_two hn).const_mul (2 : ℝ)
    have h2 := (tendsto_natCast_zpow_neg_two hm).const_mul (2 : ℝ)
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hupper
  filter_upwards [hscale_nn, hB, hn2, hm2, hdn, hdm] with i hsc hiB hn2_i hm2_i hdn_i hdm_i
  have hn1_i : 1 ≤ n i := by omega
  have hm1_i : 1 ≤ m i := by omega
  have : IsFiniteMeasure (P i) := (hX i).isFiniteMeasure
  let E_le : Set (Ω i) :=
    {ω | ε ≤ |scale i * binomialRatioRemainder s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ)|}
  let E_lt : Set (Ω i) :=
    {ω | ε / 2 <
      |scale i * binomialRatioRemainder s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ)|}
  let Ax : Set (Ω i) :=
    {ω | |(X i ω : ℝ) - (n i : ℝ) * (p : ℝ)| ≤ 2 * Real.sqrt ((n i : ℝ) * Real.log (n i : ℝ))}
  let Ay : Set (Ω i) :=
    {ω | |(Y i ω : ℝ) - (m i : ℝ) * (p : ℝ)| ≤ 2 * Real.sqrt ((m i : ℝ) * Real.log (m i : ℝ))}
  have hempty : E_lt ∩ (Ax ∩ Ay) = ∅ := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and, E_lt, Ax, Ay]
    intro hlt hx hy
    dsimp [E_lt] at hlt
    have hdet := hrem hn2_i hm2_i hdn_i hdm_i hx hy
    have habs :
        |scale i * binomialRatioRemainder s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ)| ≤
          scale i * (K * (n i : ℝ) ^ (s - 2) * Real.log ((n i : ℝ) + m i) /
            ((n i : ℝ) + m i) ^ (r - 1)) := by
      rw [abs_mul, abs_of_nonneg hsc]
      exact mul_le_mul_of_nonneg_left hdet hsc
    linarith
  have hmono : (P i).real E_le ≤ (P i).real E_lt :=
    measureReal_mono fun ω (hω : ε ≤ _) ↦ lt_of_lt_of_le (half_lt_self hε) hω
  have hub :
      (P i).real E_lt ≤ (P i).real (E_lt ∩ (Ax ∩ Ay)) +
        2 * (n i : ℝ) ^ (-2 : ℤ) + 2 * (m i : ℝ) ^ (-2 : ℤ) :=
    measureReal_abs_remainder_gt_le s r (scale i) hn1_i hm1_i p
      (by norm_num : (2 : ℝ) ≤ 2) (hX i) (hY i)
  rw [hempty, measureReal_empty, zero_add] at hub
  exact hmono.trans hub

/-- In Regime (i) (`m / n → ∞` and `m * log m * n ^ (-3 / 2) → 0`), the scaled quadratic Taylor
remainder `(m ^ r / n ^ (s - 1 / 2)) * binomialRatioRemainder s r n m p X Y` converges to `0`
in probability. -/
theorem tendstoInProb_scaled_remainder_i {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    {l : Filter ι} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l atTop)
    (hmlog : Tendsto
      (fun i ↦ (m i : ℝ) * Real.log (m i : ℝ) * (n i : ℝ) ^ (-(3 : ℝ) / 2)) l (𝓝 0))
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |((m i : ℝ) ^ r / (n i : ℝ) ^ (s - 1 / 2)) *
        binomialRatioRemainder s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ)|})
      l (𝓝 0) := by
  refine tendstoInProb_scaled_remainder_of_bound hr hs hp₀ hp₁ hn hm
    (Eventually.of_forall fun i ↦ by positivity) (fun K hK ↦ ?_) hX hY hε
  let M : ℝ := 2 * K * max 1 ((1 / 2 : ℝ) ^ (r - 1))
  have hupper : Tendsto
      (fun i ↦ M * ((m i : ℝ) * Real.log (m i : ℝ) * (n i : ℝ) ^ (-(3 : ℝ) / 2))) l (𝓝 0) := by
    simpa using hmlog.const_mul M
  have hn2 : ∀ᶠ i in l, 2 ≤ n i := hn.eventually (eventually_ge_atTop 2)
  have hm2 : ∀ᶠ i in l, 2 ≤ m i := hm.eventually (eventually_ge_atTop 2)
  have hmn1 : ∀ᶠ i in l, 1 ≤ (m i : ℝ) / (n i : ℝ) := hmn.eventually (eventually_ge_atTop 1)
  refine squeeze_zero' (Eventually.of_forall fun i ↦ ?_) ?_ hupper
  · exact mul_nonneg (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (div_nonneg (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (log_natCast_add_nonneg (n i) (m i))) (Real.rpow_nonneg (by positivity) _))
  filter_upwards [hn2, hm2, hmn1] with i hn2_i hm2_i hmn1_i
  have hn_pos : (0 : ℝ) < n i := by positivity
  have hm_pos : (0 : ℝ) < m i := by positivity
  have hnm_le : (n i : ℝ) ≤ m i := (one_le_div hn_pos).mp hmn1_i
  have hlog_le : Real.log ((n i : ℝ) + m i) ≤ 2 * Real.log (m i : ℝ) := by
    have h1 : Real.log ((n i : ℝ) + m i) ≤ Real.log (2 * (m i : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    have h2 : Real.log (2 * (m i : ℝ)) = Real.log 2 + Real.log (m i : ℝ) :=
      Real.log_mul (by norm_num) hm_pos.ne'
    have h3 : Real.log 2 ≤ Real.log (m i : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hm2_i)
    linarith
  have hm_ratio_ge : (1 / 2 : ℝ) ≤ (m i : ℝ) / ((n i : ℝ) + m i) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith
  have hm_ratio_le : (m i : ℝ) / ((n i : ℝ) + m i) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) (by positivity)
  have hrpow_m : (m i : ℝ) ^ r / ((n i : ℝ) + m i) ^ (r - 1) ≤
      (m i : ℝ) * max 1 ((1 / 2 : ℝ) ^ (r - 1)) := by
    have hdiv_rpow : ((m i : ℝ) / ((n i : ℝ) + m i)) ^ (r - 1) =
        (m i : ℝ) ^ (r - 1) / ((n i : ℝ) + m i) ^ (r - 1) :=
      Real.div_rpow hm_pos.le (by positivity : 0 ≤ (n i : ℝ) + m i) (r - 1)
    have hm_split : (m i : ℝ) ^ r = (m i : ℝ) * (m i : ℝ) ^ (r - 1) := by
      conv_lhs => rw [show r = 1 + (r - 1) by ring]
      rw [Real.rpow_add hm_pos, Real.rpow_one]
    have hq := ratio_rpow_sub_one_le (by norm_num : (0 : ℝ) < 1 / 2) hm_ratio_ge hm_ratio_le r
    rw [hm_split, mul_div_assoc, ← hdiv_rpow]
    exact mul_le_mul_of_nonneg_left hq hm_pos.le
  have hrpow_n : (n i : ℝ) ^ (s - 2) / (n i : ℝ) ^ (s - 1 / 2) = (n i : ℝ) ^ (-(3 : ℝ) / 2) := by
    rw [← Real.rpow_sub hn_pos]
    congr 1
    ring
  have hlog_nn : 0 ≤ Real.log (m i : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ m i))
  have hlog_nm_nn : 0 ≤ Real.log ((n i : ℝ) + m i) := log_natCast_add_nonneg (n i) (m i)
  calc ((m i : ℝ) ^ r / (n i : ℝ) ^ (s - 1 / 2)) *
        (K * (n i : ℝ) ^ (s - 2) * Real.log ((n i : ℝ) + m i) / ((n i : ℝ) + m i) ^ (r - 1))
      = K * ((m i : ℝ) ^ r / ((n i : ℝ) + m i) ^ (r - 1)) * Real.log ((n i : ℝ) + m i) *
          ((n i : ℝ) ^ (s - 2) / (n i : ℝ) ^ (s - 1 / 2)) := by ring
    _ ≤ K * ((m i : ℝ) * max 1 ((1 / 2 : ℝ) ^ (r - 1))) * (2 * Real.log (m i : ℝ)) *
          (n i : ℝ) ^ (-(3 : ℝ) / 2) := by
        rw [hrpow_n]
        gcongr
    _ = M * ((m i : ℝ) * Real.log (m i : ℝ) * (n i : ℝ) ^ (-(3 : ℝ) / 2)) := by
        dsimp [M]
        ring

/-- Unified remainder convergence in probability for Regimes (ii) and (iii): for any `0 ≤ α`, if
`m / n → α`, then `n ^ (r - s + 1 / 2) * binomialRatioRemainder s r n m p X Y` converges to `0`
in probability. -/
theorem tendstoInProb_scaled_remainder_ii_iii {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    {l : Filter ι} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {α : ℝ} (hα : 0 ≤ α) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 α))
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |(n i : ℝ) ^ (r - s + 1 / 2) *
        binomialRatioRemainder s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ)|})
      l (𝓝 0) := by
  refine tendstoInProb_scaled_remainder_of_bound hr hs hp₀ hp₁ hn hm
    (Eventually.of_forall fun i ↦ by positivity) (fun K hK ↦ ?_) hX hY hε
  let M : ℝ := K * max 1 ((1 / (α + 2)) ^ (r - 1))
  have hM_nn : 0 ≤ M := by positivity
  have hupper : Tendsto
      (fun i ↦ M * (Real.log (α + 2) * (n i : ℝ) ^ (-(1 : ℝ) / 2) +
        Real.log (n i : ℝ) / (n i : ℝ) ^ (1 / 2 : ℝ))) l (𝓝 0) := by
    have hn_cast : Tendsto (fun i ↦ (n i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
    have h1 : Tendsto (fun i ↦ Real.log (α + 2) * (n i : ℝ) ^ (-(1 : ℝ) / 2)) l (𝓝 0) := by
      have hpow := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hn_cast
      simpa [Function.comp_def, neg_div] using hpow.const_mul (Real.log (α + 2))
    have h2 : Tendsto (fun i ↦ Real.log (n i : ℝ) / (n i : ℝ) ^ (1 / 2 : ℝ)) l (𝓝 0) :=
      (_root_.isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
        hn_cast
    simpa using (h1.add h2).const_mul M
  have hn2 : ∀ᶠ i in l, 2 ≤ n i := hn.eventually (eventually_ge_atTop 2)
  have hmn_le : ∀ᶠ i in l, (m i : ℝ) / (n i : ℝ) ≤ α + 1 :=
    hmn.eventually (ge_mem_nhds (lt_add_one α))
  refine squeeze_zero' (Eventually.of_forall fun i ↦ ?_) ?_ hupper
  · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (div_nonneg (mul_nonneg (mul_nonneg hK.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))
        (log_natCast_add_nonneg (n i) (m i))) (Real.rpow_nonneg (by positivity) _))
  filter_upwards [hn2, hmn_le] with i hn2_i hmn_i
  have hn_pos : (0 : ℝ) < n i := by positivity
  have hm_nn : (0 : ℝ) ≤ m i := Nat.cast_nonneg (m i)
  have hm_le : (m i : ℝ) ≤ (α + 1) * (n i : ℝ) := (div_le_iff₀ hn_pos).mp hmn_i
  have hnm_le : (n i : ℝ) + m i ≤ (α + 2) * (n i : ℝ) := by linarith
  have hnm_pos : 0 < (n i : ℝ) + m i := by positivity
  have hn_ratio_ge : 1 / (α + 2) ≤ (n i : ℝ) / ((n i : ℝ) + m i) := by
    rw [div_le_div_iff₀ (by positivity) hnm_pos]
    linarith
  have hn_ratio_le : (n i : ℝ) / ((n i : ℝ) + m i) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) hnm_pos.le
  have hrpow_ratio : ((n i : ℝ) / ((n i : ℝ) + m i)) ^ (r - 1) ≤
      max 1 ((1 / (α + 2)) ^ (r - 1)) :=
    ratio_rpow_sub_one_le (by positivity : 0 < 1 / (α + 2)) hn_ratio_ge hn_ratio_le r
  have hrpow_n : (n i : ℝ) ^ (r - s + 1 / 2) * (n i : ℝ) ^ (s - 2) =
      (n i : ℝ) ^ (r - 1) * (n i : ℝ) ^ (-(1 : ℝ) / 2) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    congr 1
    ring
  have hlog_le : Real.log ((n i : ℝ) + m i) ≤ Real.log (α + 2) + Real.log (n i : ℝ) := by
    have h1 : Real.log ((n i : ℝ) + m i) ≤ Real.log ((α + 2) * (n i : ℝ)) :=
      Real.log_le_log hnm_pos hnm_le
    rw [Real.log_mul (by linarith) hn_pos.ne'] at h1
    exact h1
  have hlog_nn : 0 ≤ Real.log ((n i : ℝ) + m i) := log_natCast_add_nonneg (n i) (m i)
  have h_inv_sqrt : (n i : ℝ) ^ (-(1 : ℝ) / 2) = ((n i : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [neg_div, Real.rpow_neg hn_pos.le]
  calc (n i : ℝ) ^ (r - s + 1 / 2) *
        (K * (n i : ℝ) ^ (s - 2) * Real.log ((n i : ℝ) + m i) / ((n i : ℝ) + m i) ^ (r - 1))
      = K * ((n i : ℝ) ^ (r - s + 1 / 2) * (n i : ℝ) ^ (s - 2)) / ((n i : ℝ) + m i) ^ (r - 1) *
          Real.log ((n i : ℝ) + m i) := by ring
    _ = K * (((n i : ℝ) / ((n i : ℝ) + m i)) ^ (r - 1)) *
          (Real.log ((n i : ℝ) + m i) * (n i : ℝ) ^ (-(1 : ℝ) / 2)) := by
        rw [hrpow_n, Real.div_rpow hn_pos.le hnm_pos.le]
        ring
    _ ≤ M * ((Real.log (α + 2) + Real.log (n i : ℝ)) * (n i : ℝ) ^ (-(1 : ℝ) / 2)) := by
        have h1 : K * (((n i : ℝ) / ((n i : ℝ) + m i)) ^ (r - 1)) ≤ M := by
          dsimp [M]
          exact mul_le_mul_of_nonneg_left hrpow_ratio hK.le
        have h2 : Real.log ((n i : ℝ) + m i) * (n i : ℝ) ^ (-(1 : ℝ) / 2) ≤
            (Real.log (α + 2) + Real.log (n i : ℝ)) * (n i : ℝ) ^ (-(1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right hlog_le (Real.rpow_nonneg hn_pos.le _)
        exact mul_le_mul h1 h2 (mul_nonneg hlog_nn (Real.rpow_nonneg hn_pos.le _)) hM_nn
    _ = M * (Real.log (α + 2) * (n i : ℝ) ^ (-(1 : ℝ) / 2) +
          Real.log (n i : ℝ) / (n i : ℝ) ^ (1 / 2 : ℝ)) := by
        rw [h_inv_sqrt, div_eq_mul_inv]
        ring

/-! ### Central Limit Theorems for the Linearization and Main Ratio Theorems -/

private lemma rpow_sub_one_sq_mul {p : ℝ} (hp : 0 < p) (s r : ℝ) :
    (p ^ (s - r - 1)) ^ 2 * p = p ^ (2 * (s - r) - 1) := by
  rw [sq, ← Real.rpow_add hp]
  conv_lhs =>
    arg 2
    rw [← Real.rpow_one p]
  rw [← Real.rpow_add hp]
  congr 1
  ring

private lemma mul_rpow_neg_half_sq {x : ℝ} (hx : 0 < x) :
    x * (x ^ (-(1 : ℝ) / 2)) ^ 2 = 1 := by
  rw [sq, ← Real.rpow_add hx]
  conv_lhs =>
    arg 1
    rw [← Real.rpow_one x]
  rw [← Real.rpow_add hx]
  norm_num

private lemma tendsto_natCast_rpow_neg_half {ι : Type*} {l : Filter ι} {n : ι → ℕ}
    (hn : Tendsto n l atTop) :
    Tendsto (fun i ↦ (n i : ℝ) ^ (-(1 : ℝ) / 2)) l (𝓝 0) := by
  simpa [Function.comp_def, neg_div] using
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop.comp hn)

private lemma tendsto_natCast_mul_rpow_neg_half_sq {ι : Type*} {l : Filter ι}
    {n : ι → ℕ} {c : ι → ℝ} {L q v : ℝ} (hn : Tendsto n l atTop) (hc : Tendsto c l (𝓝 L))
    (hv : L ^ 2 * q = v) :
    Tendsto (fun i ↦ (n i : ℝ) * ((n i : ℝ) ^ (-(1 : ℝ) / 2) * c i) ^ 2 * q) l (𝓝 v) := by
  have hlim : Tendsto (fun i ↦ c i ^ 2 * q) l (𝓝 v) := by
    rw [← hv]
    exact (hc.pow 2).mul_const q
  refine hlim.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hn_i
  have hn_pos : (0 : ℝ) < n i := Nat.cast_pos.mpr hn_i
  calc c i ^ 2 * q
      = (n i : ℝ) * ((n i : ℝ) ^ (-(1 : ℝ) / 2)) ^ 2 * c i ^ 2 * q := by
        rw [mul_rpow_neg_half_sq hn_pos]
        ring
    _ = (n i : ℝ) * ((n i : ℝ) ^ (-(1 : ℝ) / 2) * c i) ^ 2 * q := by ring

private lemma linear_prefactor_eq {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {p : ℝ} (hp : 0 < p)
    (s r : ℝ) :
    ((n : ℝ) * p) ^ s / (((n : ℝ) + m) * p) ^ (r + 1) =
      p ^ (s - r - 1) * ((n : ℝ) ^ s / ((n : ℝ) + m) ^ (r + 1)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hnm_pos : (0 : ℝ) < (n : ℝ) + m := by positivity
  rw [Real.mul_rpow hn_pos.le hp.le, Real.mul_rpow hnm_pos.le hp.le]
  have hp_sub : p ^ s / p ^ (r + 1) = p ^ (s - r - 1) := by
    rw [← Real.rpow_sub hp s (r + 1)]
    congr 1
    ring
  calc (n : ℝ) ^ s * p ^ s / (((n : ℝ) + m) ^ (r + 1) * p ^ (r + 1))
      = (p ^ s / p ^ (r + 1)) * ((n : ℝ) ^ s / ((n : ℝ) + m) ^ (r + 1)) := by ring
    _ = p ^ (s - r - 1) * ((n : ℝ) ^ s / ((n : ℝ) + m) ^ (r + 1)) := by rw [hp_sub]

private lemma aemeasurable_scaled_linear {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s r : ℝ) (n m : ℕ) (p : unitInterval) (scale : ℝ) {X Y : Ω → ℕ}
    (hX : HasLaw X Bin(n, p) P) (hY : HasLaw Y Bin(m, p) P) :
    AEMeasurable
      (fun ω ↦ scale * binomialRatioLinear s r n m (p : ℝ) (X ω : ℝ) (Y ω : ℝ)) P :=
  ((measurable_binomialRatioLinear s r n m (p : ℝ)).comp_aemeasurable
    ((Measurable.of_discrete.comp_aemeasurable hX.aemeasurable).prodMk
      (Measurable.of_discrete.comp_aemeasurable hY.aemeasurable))).const_mul scale

private lemma aemeasurable_scaled_remainder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s r : ℝ) (n m : ℕ) (p : unitInterval) (scale : ℝ) {X Y : Ω → ℕ}
    (hX : HasLaw X Bin(n, p) P) (hY : HasLaw Y Bin(m, p) P) :
    AEMeasurable
      (fun ω ↦ scale * binomialRatioRemainder s r n m (p : ℝ) (X ω : ℝ) (Y ω : ℝ)) P :=
  ((measurable_binomialRatioRemainder s r n m (p : ℝ)).comp_aemeasurable
    ((Measurable.of_discrete.comp_aemeasurable hX.aemeasurable).prodMk
      (Measurable.of_discrete.comp_aemeasurable hY.aemeasurable))).const_mul scale

/-- Gaussian central limit theorem for the scaled first-order Taylor linearization
`((m ^ r / n ^ (s - 1 / 2)) * binomialRatioLinear s r n m p X Y)` in Regime (i)
(`m / n → ∞`). -/
theorem thm_main_linear_i {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    (r s : ℝ) {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l atTop)
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    (hindep : ∀ i, IndepFun (X i) (Y i) (P i))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * s ^ 2,
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (sq_nonneg s)⟩)
      P') :
    TendstoInDistribution
      (fun i ω ↦ ((m i : ℝ) ^ r / (n i : ℝ) ^ (s - 1 / 2)) *
        binomialRatioLinear s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ))
      l Z P P' := by
  let pR : ℝ := (p : ℝ)
  let u : ι → ℝ := fun i ↦ (n i : ℝ) / (m i : ℝ)
  let cx : ι → ℝ := fun i ↦
    pR ^ (s - r - 1) * (s * ((1 + u i)⁻¹) ^ r - r * ((1 + u i)⁻¹) ^ r * (u i * (1 + u i)⁻¹))
  let cy : ι → ℝ := fun i ↦
    pR ^ (s - r - 1) * (-r) * (u i ^ (1 / 2 : ℝ) * ((1 + u i)⁻¹) ^ (r + 1))
  let a : ι → ℝ := fun i ↦ (n i : ℝ) ^ (-(1 : ℝ) / 2) * cx i
  let b : ι → ℝ := fun i ↦ (m i : ℝ) ^ (-(1 : ℝ) / 2) * cy i
  have hu : Tendsto u l (𝓝 0) := by
    refine (tendsto_inv_atTop_zero.comp hmn).congr fun i ↦ ?_
    simp [u, inv_div]
  have hinv1 : Tendsto (fun i ↦ (1 + u i)⁻¹) l (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).add hu).inv₀ (by norm_num)
  have hrpow_r : Tendsto (fun i ↦ ((1 + u i)⁻¹) ^ r) l (𝓝 1) := by
    have h := (ContinuousAt.rpow continuousAt_id (continuousAt_const (y := r))
      (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).tendsto.comp hinv1
    rw [Function.comp_def, id_eq, Real.one_rpow] at h
    exact h
  have hrpow_r1 : Tendsto (fun i ↦ ((1 + u i)⁻¹) ^ (r + 1)) l (𝓝 1) := by
    have h := (ContinuousAt.rpow continuousAt_id (continuousAt_const (y := r + 1))
      (Or.inl (by norm_num : (1 : ℝ) ≠ 0))).tendsto.comp hinv1
    rw [Function.comp_def, id_eq, Real.one_rpow] at h
    exact h
  have hu_half : Tendsto (fun i ↦ u i ^ (1 / 2 : ℝ)) l (𝓝 0) := by
    have h := (continuous_id.rpow_const (p := (1 / 2 : ℝ))
      (fun _ ↦ Or.inr (by norm_num))).continuousAt.tendsto.comp hu
    rw [Function.comp_def, id_eq, Real.zero_rpow (by norm_num)] at h
    exact h
  have hcx : Tendsto cx l (𝓝 (pR ^ (s - r - 1) * s)) := by
    have hterm2 : Tendsto (fun i ↦ r * ((1 + u i)⁻¹) ^ r * (u i * (1 + u i)⁻¹)) l (𝓝 0) := by
      simpa using ((tendsto_const_nhds.mul hrpow_r).mul (hu.mul hinv1))
    have hdiff :
        Tendsto (fun i ↦ s * ((1 + u i)⁻¹) ^ r - r * ((1 + u i)⁻¹) ^ r * (u i * (1 + u i)⁻¹))
          l (𝓝 s) := by
      simpa using (tendsto_const_nhds.mul hrpow_r).sub hterm2
    exact tendsto_const_nhds.mul hdiff
  have hcy : Tendsto cy l (𝓝 0) := by
    have h := (tendsto_const_nhds (x := pR ^ (s - r - 1) * (-r))).mul (hu_half.mul hrpow_r1)
    rw [mul_one, mul_zero] at h
    exact h
  have ha0 : Tendsto a l (𝓝 0) := by
    simpa using (tendsto_natCast_rpow_neg_half hn).mul hcx
  have hb0 : Tendsto b l (𝓝 0) := by
    simpa using (tendsto_natCast_rpow_neg_half hm).mul hcy
  let v₁ : ℝ := pR ^ (2 * (s - r) - 1) * (1 - pR) * s ^ 2
  have hv₁ : 0 ≤ v₁ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le)) (sq_nonneg s)
  have hva_eq : (pR ^ (s - r - 1) * s) ^ 2 * (pR * (1 - pR)) = v₁ := by
    calc (pR ^ (s - r - 1) * s) ^ 2 * (pR * (1 - pR))
        = ((pR ^ (s - r - 1)) ^ 2 * pR) * (1 - pR) * s ^ 2 := by ring
      _ = v₁ := by rw [rpow_sub_one_sq_mul hp₀ s r]
  have hva : Tendsto (fun i ↦ (n i : ℝ) * a i ^ 2 * pR * (1 - pR)) l (𝓝 v₁) := by
    simpa [a, mul_assoc] using tendsto_natCast_mul_rpow_neg_half_sq hn hcx hva_eq
  have hvb : Tendsto (fun i ↦ (m i : ℝ) * b i ^ 2 * pR * (1 - pR)) l (𝓝 0) := by
    simpa [b, mul_assoc] using
      tendsto_natCast_mul_rpow_neg_half_sq hm hcy (by ring : (0 : ℝ) ^ 2 * (pR * (1 - pR)) = 0)
  have hZ' : HasLaw Z (gaussianReal 0 ⟨v₁ + 0, add_nonneg hv₁ le_rfl⟩) P' := by
    simpa [v₁, pR] using hZ
  have hclt := tendstoInDistribution_linear_comb_binomial ha0 hb0 hv₁ le_rfl hva hvb
    hX hY hindep hZ'
  refine hclt.congr'
    (fun i ↦ aemeasurable_scaled_linear s r (n i) (m i) p _ (hX i) (hY i))
    ?_ EventuallyEq.rfl
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop 1)] with i hn_i hm_i
  refine ae_of_all (P i) fun ω ↦ ?_
  dsimp only
  have hn_pos : (0 : ℝ) < n i := Nat.cast_pos.mpr hn_i
  have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr hm_i
  have hnm_pos : (0 : ℝ) < (n i : ℝ) + m i := by positivity
  rw [binomialRatioLinear_eq_coeffs s r hn_i hm_i hp₀.ne',
    linear_prefactor_eq hn_i hm_i hp₀ s r]
  have hu_add : 1 + u i = ((n i : ℝ) + m i) / m i := by
    dsimp [u]; field_simp [hm_pos.ne']; ring
  have hinv_eq : (1 + u i)⁻¹ = (m i : ℝ) / ((n i : ℝ) + m i) := by rw [hu_add, inv_div]
  have hrpow_u_r : ((1 + u i)⁻¹) ^ r = (m i : ℝ) ^ r / ((n i : ℝ) + m i) ^ r := by
    rw [hinv_eq, Real.div_rpow hm_pos.le hnm_pos.le]
  have hrpow_u_r1 :
      ((1 + u i)⁻¹) ^ (r + 1) = (m i : ℝ) ^ (r + 1) / ((n i : ℝ) + m i) ^ (r + 1) := by
    rw [hinv_eq, Real.div_rpow hm_pos.le hnm_pos.le]
  have hu_prod : u i * (1 + u i)⁻¹ = (n i : ℝ) / ((n i : ℝ) + m i) := by
    rw [hinv_eq]; dsimp [u]; field_simp [hm_pos.ne', hnm_pos.ne']
  have hn_split :
      (n i : ℝ) ^ s = (n i : ℝ) ^ (s - 1 / 2) * ((n i : ℝ) * (n i : ℝ) ^ (-(1 : ℝ) / 2)) := by
    conv_rhs => arg 2; arg 1; rw [← Real.rpow_one (n i : ℝ)]
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
  have ha_eq : a i = ((m i : ℝ) ^ r / (n i : ℝ) ^ (s - 1 / 2)) *
      (pR ^ (s - r - 1) * ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ (r + 1))) *
      (s * ((n i : ℝ) + m i) / n i - r) := by
    dsimp [a, cx]
    rw [hrpow_u_r, hu_prod, Real.rpow_add_one hnm_pos.ne' r, hn_split]
    field_simp [hn_pos.ne', hnm_pos.ne']
  have hb_eq : b i = ((m i : ℝ) ^ r / (n i : ℝ) ^ (s - 1 / 2)) *
      (pR ^ (s - r - 1) * ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ (r + 1))) * (-r) := by
    dsimp [b, cy]
    rw [hrpow_u_r1]
    have hu_half_eq :
        u i ^ (1 / 2 : ℝ) = (n i : ℝ) ^ (1 / 2 : ℝ) * (m i : ℝ) ^ (-(1 : ℝ) / 2) := by
      dsimp [u]
      rw [Real.div_rpow hn_pos.le hm_pos.le (1 / 2), div_eq_mul_inv, neg_div,
        Real.rpow_neg hm_pos.le]
    have hm_r : (m i : ℝ) ^ (-(1 : ℝ) / 2) * (m i : ℝ) ^ (-(1 : ℝ) / 2) * (m i : ℝ) ^ (r + 1) =
        (m i : ℝ) ^ r := by
      rw [← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      congr 1
      ring
    have hn_r : (n i : ℝ) ^ s / (n i : ℝ) ^ (s - 1 / 2) = (n i : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub hn_pos]
      congr 1
      ring
    rw [hu_half_eq]
    calc (m i : ℝ) ^ (-(1 : ℝ) / 2) *
          (pR ^ (s - r - 1) * (-r) * ((n i : ℝ) ^ (1 / 2 : ℝ) * (m i : ℝ) ^ (-(1 : ℝ) / 2) *
            ((m i : ℝ) ^ (r + 1) / ((n i : ℝ) + m i) ^ (r + 1))))
        = pR ^ (s - r - 1) * (-r) * (n i : ℝ) ^ (1 / 2 : ℝ) *
            ((m i : ℝ) ^ (-(1 : ℝ) / 2) * (m i : ℝ) ^ (-(1 : ℝ) / 2) * (m i : ℝ) ^ (r + 1)) /
            ((n i : ℝ) + m i) ^ (r + 1) := by ring
      _ = ((m i : ℝ) ^ r / (n i : ℝ) ^ (s - 1 / 2)) *
            (pR ^ (s - r - 1) * ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ (r + 1))) * (-r) := by
          rw [hm_r, ← hn_r]
          ring
  rw [ha_eq, hb_eq]
  ring

/-- Unified Gaussian central limit theorem for the scaled first-order Taylor linearization
`n ^ (r - s + 1 / 2) * binomialRatioLinear s r n m p X Y` in Regimes (ii) and (iii)
(`m / n → α` for any `0 ≤ α`). -/
theorem thm_main_linear_ii_iii {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    (r s : ℝ) {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {α : ℝ} (hα : 0 ≤ α) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 α))
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    (hindep : ∀ i, IndepFun (X i) (Y i) (P i))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
          (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))),
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hα (sq_nonneg r)))
              (Real.rpow_nonneg (by linarith) _))⟩)
      P') :
    TendstoInDistribution
      (fun i ω ↦ (n i : ℝ) ^ (r - s + 1 / 2) *
        binomialRatioLinear s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ))
      l Z P P' := by
  let pR : ℝ := (p : ℝ)
  let w : ι → ℝ := fun i ↦ (m i : ℝ) / (n i : ℝ)
  let cx : ι → ℝ := fun i ↦
    pR ^ (s - r - 1) * ((1 + w i)⁻¹) ^ (r + 1) * (s * (1 + w i) - r)
  let cy : ι → ℝ := fun i ↦
    pR ^ (s - r - 1) * ((1 + w i)⁻¹) ^ (r + 1) * (-r) * w i ^ (1 / 2 : ℝ)
  let a : ι → ℝ := fun i ↦ (n i : ℝ) ^ (-(1 : ℝ) / 2) * cx i
  let b : ι → ℝ := fun i ↦ (m i : ℝ) ^ (-(1 : ℝ) / 2) * cy i
  have h1α_pos : 0 < 1 + α := by linarith
  have hinv1 : Tendsto (fun i ↦ (1 + w i)⁻¹) l (𝓝 (1 + α)⁻¹) :=
    (tendsto_const_nhds (x := (1 : ℝ)).add hmn).inv₀ h1α_pos.ne'
  have hrpow_r1 : Tendsto (fun i ↦ ((1 + w i)⁻¹) ^ (r + 1)) l (𝓝 (((1 + α)⁻¹) ^ (r + 1))) :=
    (ContinuousAt.rpow continuousAt_id (continuousAt_const (y := r + 1))
      (Or.inl (inv_ne_zero h1α_pos.ne'))).tendsto.comp hinv1
  have hw_half : Tendsto (fun i ↦ w i ^ (1 / 2 : ℝ)) l (𝓝 (α ^ (1 / 2 : ℝ))) :=
    (continuous_id.rpow_const (p := (1 / 2 : ℝ))
      (fun _ ↦ Or.inr (by norm_num))).continuousAt.tendsto.comp hmn
  have hcx :
      Tendsto cx l (𝓝 (pR ^ (s - r - 1) * ((1 + α)⁻¹) ^ (r + 1) * (s * (1 + α) - r))) :=
    (tendsto_const_nhds.mul hrpow_r1).mul
      ((tendsto_const_nhds.mul (tendsto_const_nhds.add hmn)).sub_const r)
  have hcy :
      Tendsto cy l (𝓝 (pR ^ (s - r - 1) * ((1 + α)⁻¹) ^ (r + 1) * (-r) * α ^ (1 / 2 : ℝ))) :=
    ((tendsto_const_nhds.mul hrpow_r1).mul_const (-r)).mul hw_half
  have ha0 : Tendsto a l (𝓝 0) := by
    simpa using (tendsto_natCast_rpow_neg_half hn).mul hcx
  have hb0 : Tendsto b l (𝓝 0) := by
    simpa using (tendsto_natCast_rpow_neg_half hm).mul hcy
  have hinv_r1_sq : (((1 + α)⁻¹) ^ (r + 1)) ^ 2 = ((1 + α) ^ (2 * (r + 1)))⁻¹ := by
    rw [Real.inv_rpow h1α_pos.le, inv_pow, ← Real.rpow_natCast ((1 + α) ^ (r + 1)) 2,
      ← Real.rpow_mul h1α_pos.le]
    congr 2
    ring
  let v₁ : ℝ :=
    pR ^ (2 * (s - r) - 1) * (1 - pR) * ((s * (1 + α) - r) ^ 2 / (1 + α) ^ (2 * (r + 1)))
  let v₂ : ℝ :=
    pR ^ (2 * (s - r) - 1) * (1 - pR) * (α * r ^ 2 / (1 + α) ^ (2 * (r + 1)))
  have hv₁ : 0 ≤ v₁ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
      (div_nonneg (sq_nonneg _) (Real.rpow_nonneg h1α_pos.le _))
  have hv₂ : 0 ≤ v₂ :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
      (div_nonneg (mul_nonneg hα (sq_nonneg r)) (Real.rpow_nonneg h1α_pos.le _))
  have hva_eq :
      (pR ^ (s - r - 1) * ((1 + α)⁻¹) ^ (r + 1) * (s * (1 + α) - r)) ^ 2 *
        (pR * (1 - pR)) = v₁ := by
    calc (pR ^ (s - r - 1) * ((1 + α)⁻¹) ^ (r + 1) * (s * (1 + α) - r)) ^ 2 * (pR * (1 - pR))
        = ((pR ^ (s - r - 1)) ^ 2 * pR) * (1 - pR) *
            (((1 + α)⁻¹) ^ (r + 1)) ^ 2 * (s * (1 + α) - r) ^ 2 := by ring
      _ = v₁ := by
          rw [rpow_sub_one_sq_mul hp₀ s r, hinv_r1_sq]
          dsimp [v₁]
          ring
  have hvb_eq :
      (pR ^ (s - r - 1) * ((1 + α)⁻¹) ^ (r + 1) * (-r) * α ^ (1 / 2 : ℝ)) ^ 2 *
        (pR * (1 - pR)) = v₂ := by
    have hα_sq : (α ^ (1 / 2 : ℝ)) ^ 2 = α := by
      rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hα]
    calc (pR ^ (s - r - 1) * ((1 + α)⁻¹) ^ (r + 1) * (-r) * α ^ (1 / 2 : ℝ)) ^ 2 *
          (pR * (1 - pR))
        = ((pR ^ (s - r - 1)) ^ 2 * pR) * (1 - pR) *
            (((1 + α)⁻¹) ^ (r + 1)) ^ 2 * r ^ 2 * (α ^ (1 / 2 : ℝ)) ^ 2 := by ring
      _ = v₂ := by
          rw [rpow_sub_one_sq_mul hp₀ s r, hinv_r1_sq, hα_sq]
          dsimp [v₂]
          ring
  have hva : Tendsto (fun i ↦ (n i : ℝ) * a i ^ 2 * pR * (1 - pR)) l (𝓝 v₁) := by
    simpa [a, mul_assoc] using tendsto_natCast_mul_rpow_neg_half_sq hn hcx hva_eq
  have hvb : Tendsto (fun i ↦ (m i : ℝ) * b i ^ 2 * pR * (1 - pR)) l (𝓝 v₂) := by
    simpa [b, mul_assoc] using tendsto_natCast_mul_rpow_neg_half_sq hm hcy hvb_eq
  have hv_sum : v₁ + v₂ = pR ^ (2 * (s - r) - 1) * (1 - pR) *
      (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))) := by
    dsimp [v₁, v₂]
    ring
  have hgauss :
      (⟨v₁ + v₂, add_nonneg hv₁ hv₂⟩ : ℝ≥0) =
        ⟨pR ^ (2 * (s - r) - 1) * (1 - pR) *
          (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))),
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hα (sq_nonneg r)))
              (Real.rpow_nonneg (by linarith) _))⟩ :=
    Subtype.ext hv_sum
  have hZ' : HasLaw Z (gaussianReal 0 ⟨v₁ + v₂, add_nonneg hv₁ hv₂⟩) P' := by
    simpa only [pR, ← hgauss] using hZ
  have hclt := tendstoInDistribution_linear_comb_binomial ha0 hb0 hv₁ hv₂ hva hvb
    hX hY hindep hZ'
  refine hclt.congr'
    (fun i ↦ aemeasurable_scaled_linear s r (n i) (m i) p _ (hX i) (hY i))
    ?_ EventuallyEq.rfl
  filter_upwards [hn.eventually (eventually_ge_atTop 1),
    hm.eventually (eventually_ge_atTop 1)] with i hn_i hm_i
  refine ae_of_all (P i) fun ω ↦ ?_
  dsimp only
  have hn_pos : (0 : ℝ) < n i := Nat.cast_pos.mpr hn_i
  have hm_pos : (0 : ℝ) < m i := Nat.cast_pos.mpr hm_i
  have hnm_pos : (0 : ℝ) < (n i : ℝ) + m i := by positivity
  rw [binomialRatioLinear_eq_coeffs s r hn_i hm_i hp₀.ne',
    linear_prefactor_eq hn_i hm_i hp₀ s r]
  have hw_add : 1 + w i = ((n i : ℝ) + m i) / n i := by dsimp [w]; field_simp [hn_pos.ne']
  have hinv_eq : (1 + w i)⁻¹ = (n i : ℝ) / ((n i : ℝ) + m i) := by rw [hw_add, inv_div]
  have hrpow_w :
      ((1 + w i)⁻¹) ^ (r + 1) = (n i : ℝ) ^ (r + 1) / ((n i : ℝ) + m i) ^ (r + 1) := by
    rw [hinv_eq, Real.div_rpow hn_pos.le hnm_pos.le]
  have hn_split : (n i : ℝ) ^ (r - s + 1 / 2) * (n i : ℝ) ^ s =
      (n i : ℝ) ^ (-(1 : ℝ) / 2) * (n i : ℝ) ^ (r + 1) := by
    rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1; ring
  have ha_eq : a i = (n i : ℝ) ^ (r - s + 1 / 2) *
      (pR ^ (s - r - 1) * ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ (r + 1))) *
      (s * ((n i : ℝ) + m i) / n i - r) := by
    dsimp [a, cx]
    rw [hrpow_w, hw_add]
    calc (n i : ℝ) ^ (-(1 : ℝ) / 2) *
          (pR ^ (s - r - 1) * ((n i : ℝ) ^ (r + 1) / ((n i : ℝ) + m i) ^ (r + 1)) *
            (s * (((n i : ℝ) + m i) / n i) - r))
        = pR ^ (s - r - 1) *
            (((n i : ℝ) ^ (-(1 : ℝ) / 2) * (n i : ℝ) ^ (r + 1)) / ((n i : ℝ) + m i) ^ (r + 1)) *
            (s * ((n i : ℝ) + m i) / n i - r) := by ring
      _ = (n i : ℝ) ^ (r - s + 1 / 2) *
            (pR ^ (s - r - 1) * ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ (r + 1))) *
            (s * ((n i : ℝ) + m i) / n i - r) := by rw [← hn_split]; ring
  have hb_eq : b i = (n i : ℝ) ^ (r - s + 1 / 2) *
      (pR ^ (s - r - 1) * ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ (r + 1))) * (-r) := by
    dsimp [b, cy]
    rw [hrpow_w]
    have hw_half_eq :
        w i ^ (1 / 2 : ℝ) = (m i : ℝ) ^ (1 / 2 : ℝ) * (n i : ℝ) ^ (-(1 : ℝ) / 2) := by
      dsimp [w]
      rw [Real.div_rpow hm_pos.le hn_pos.le (1 / 2), div_eq_mul_inv, neg_div,
        Real.rpow_neg hn_pos.le]
    have hm_cancel : (m i : ℝ) ^ (-(1 : ℝ) / 2) * (m i : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hm_pos]
      norm_num
    rw [hw_half_eq]
    calc (m i : ℝ) ^ (-(1 : ℝ) / 2) *
          (pR ^ (s - r - 1) * ((n i : ℝ) ^ (r + 1) / ((n i : ℝ) + m i) ^ (r + 1)) * (-r) *
            ((m i : ℝ) ^ (1 / 2 : ℝ) * (n i : ℝ) ^ (-(1 : ℝ) / 2)))
        = ((m i : ℝ) ^ (-(1 : ℝ) / 2) * (m i : ℝ) ^ (1 / 2 : ℝ)) *
            (pR ^ (s - r - 1) *
              (((n i : ℝ) ^ (-(1 : ℝ) / 2) * (n i : ℝ) ^ (r + 1)) /
                ((n i : ℝ) + m i) ^ (r + 1)) *
              (-r)) := by ring
      _ = (n i : ℝ) ^ (r - s + 1 / 2) *
            (pR ^ (s - r - 1) * ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ (r + 1))) * (-r) := by
          rw [hm_cancel, one_mul, ← hn_split]
          ring
  rw [ha_eq, hb_eq]
  ring

private lemma slutsky_binomialRatio_of_linear {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    {r s : ℝ} {p : unitInterval} (hp₀ : 0 < (p : ℝ))
    {n m : ι → ℕ} {scale : ι → ℝ}
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    {Z : Ω' → ℝ}
    (hlin : TendstoInDistribution
      (fun i ω ↦ scale i *
        binomialRatioLinear s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ))
      l Z P P')
    (hrem : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | ε ≤
      |scale i *
        binomialRatioRemainder s r (n i) (m i) (p : ℝ) (X i ω : ℝ) (Y i ω : ℝ)|}) l (𝓝 0)) :
    TendstoInDistribution
      (fun i ω ↦ scale i * (binomialRatio s r (X i) (Y i) ω -
        ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ r) * (p : ℝ) ^ (s - r)))
      l Z P P' := by
  have hslut := slutsky_add hlin
    (fun i ↦ aemeasurable_scaled_remainder s r (n i) (m i) p (scale i) (hX i) (hY i)) hrem
  refine hslut.congr'
    (fun i ↦ ((aemeasurable_binomialRatio s r (hX i).aemeasurable
      (hY i).aemeasurable).sub_const _).const_mul (scale i))
    (Eventually.of_forall fun i ↦ ae_of_all (P i) fun ω ↦ ?_) EventuallyEq.rfl
  dsimp only
  rw [binomialRatio_def, binomialRatioFun_eq_add_linear_add_remainder s r (n i) (m i) (p : ℝ),
    binomialRatioFun_mean_eq s r (n i) (m i) hp₀]
  ring

/-- **Main Theorem, Case (i)**: if `r, s > 0`, `p ∈ (0, 1)`, `X i ~ Binomial(n i, p)` and
`Y i ~ Binomial(m i, p)` are independent along a countably generated filter `l` with `n i → ∞`,
`m i → ∞`, `m i / n i → ∞`, and `m i * log (m i) * n i ^ (-3 / 2) → 0`, then
`(m i ^ r / n i ^ (s - 1 / 2)) *`
`(X i ^ s / (X i + Y i) ^ r - (n i ^ s / (n i + m i) ^ r) * p ^ (s - r))`
converges in distribution to `N(0, p ^ (2 * (s - r) - 1) * (1 - p) * s ^ 2)`. -/
theorem thm_main_case_i {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l atTop)
    (hmlog : Tendsto
      (fun i ↦ (m i : ℝ) * Real.log (m i : ℝ) * (n i : ℝ) ^ (-(3 : ℝ) / 2)) l (𝓝 0))
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    (hindep : ∀ i, IndepFun (X i) (Y i) (P i))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * s ^ 2,
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (sq_nonneg s)⟩)
      P') :
    TendstoInDistribution
      (fun i ω ↦ ((m i : ℝ) ^ r / (n i : ℝ) ^ (s - 1 / 2)) *
        (binomialRatio s r (X i) (Y i) ω -
          ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ r) * (p : ℝ) ^ (s - r)))
      l Z P P' :=
  slutsky_binomialRatio_of_linear hp₀ hX hY
    (thm_main_linear_i r s hp₀ hp₁ hn hm hmn hX hY hindep hZ)
    (fun _ hε ↦ tendstoInProb_scaled_remainder_i hr hs hp₀ hp₁ hn hm hmn hmlog hX hY hε)

/-- **Main Theorem, Case (ii)**: if `r, s > 0`, `p ∈ (0, 1)`, `0 < α`, `X i ~ Binomial(n i, p)`
and `Y i ~ Binomial(m i, p)` are independent along a countably generated filter `l` with
`n i → ∞`, `m i → ∞`, and `m i / n i → α`, then
`n i ^ (r - s + 1 / 2) * (X i ^ s / (X i + Y i) ^ r - (n i ^ s / (n i + m i) ^ r) * p ^ (s - r))`
converges in distribution to `N(0, v)` with
`v = p ^ (2 * (s - r) - 1) * (1 - p) *`
`(((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1)))`. -/
theorem thm_main_case_ii {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {α : ℝ} (hα : 0 < α) (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 α))
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    (hindep : ∀ i, IndepFun (X i) (Y i) (P i))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
          (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))),
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hα.le (sq_nonneg r)))
              (Real.rpow_nonneg (by linarith) _))⟩)
      P') :
    TendstoInDistribution
      (fun i ω ↦ (n i : ℝ) ^ (r - s + 1 / 2) *
        (binomialRatio s r (X i) (Y i) ω -
          ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ r) * (p : ℝ) ^ (s - r)))
      l Z P P' :=
  slutsky_binomialRatio_of_linear hp₀ hX hY
    (thm_main_linear_ii_iii r s hp₀ hp₁ hn hm hα.le hmn hX hY hindep hZ)
    (fun _ hε ↦ tendstoInProb_scaled_remainder_ii_iii hr hs hp₀ hp₁ hn hm hα.le hmn hX hY hε)

/-- **Main Theorem, Case (iii)**: if `r, s > 0`, `p ∈ (0, 1)`, `X i ~ Binomial(n i, p)` and
`Y i ~ Binomial(m i, p)` are independent along a countably generated filter `l` with `n i → ∞`,
`m i → ∞`, and `m i / n i → 0`, then
`n i ^ (r - s + 1 / 2) * (X i ^ s / (X i + Y i) ^ r - (n i ^ s / (n i + m i) ^ r) * p ^ (s - r))`
converges in distribution to `N(0, p ^ (2 * (s - r) - 1) * (1 - p) * (s - r) ^ 2)`. -/
theorem thm_main_case_iii {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    (hmn : Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 0))
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    (hindep : ∀ i, IndepFun (X i) (Y i) (P i))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0
        ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * (s - r) ^ 2,
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (sq_nonneg (s - r))⟩)
      P') :
    TendstoInDistribution
      (fun i ω ↦ (n i : ℝ) ^ (r - s + 1 / 2) *
        (binomialRatio s r (X i) (Y i) ω -
          ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ r) * (p : ℝ) ^ (s - r)))
      l Z P P' := by
  have hZ' : HasLaw Z
      (gaussianReal 0
        ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
          (((s * (1 + (0 : ℝ)) - r) ^ 2 + (0 : ℝ) * r ^ 2) / (1 + (0 : ℝ)) ^ (2 * (r + 1))),
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg le_rfl (sq_nonneg r)))
              (Real.rpow_nonneg (by norm_num) _))⟩)
      P' := by
    convert hZ using 2
    ext1
    simp
  exact slutsky_binomialRatio_of_linear hp₀ hX hY
    (thm_main_linear_ii_iii r s hp₀ hp₁ hn hm le_rfl hmn hX hY hindep hZ')
    (fun _ hε ↦ tendstoInProb_scaled_remainder_ii_iii hr hs hp₀ hp₁ hn hm le_rfl hmn hX hY hε)

/-- **Main Theorem** (combined statement): for `r, s > 0`, `p ∈ (0, 1)`, and independent
`X i ~ Binomial(n i, p)` and `Y i ~ Binomial(m i, p)` along a countably generated filter `l` with
`n i → ∞` and `m i → ∞`, the centered and scaled ratio `X i ^ s / (X i + Y i) ^ r` converges in
distribution to the corresponding centered Normal law across Regimes (i), (ii), and (iii). -/
theorem thm_main {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop) (hm : Tendsto m l atTop)
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    (hindep : ∀ i, IndepFun (X i) (Y i) (P i)) :
    (Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l atTop →
      Tendsto (fun i ↦ (m i : ℝ) * Real.log (m i : ℝ) * (n i : ℝ) ^ (-(3 : ℝ) / 2)) l (𝓝 0) →
      ∀ {Z : Ω' → ℝ},
        HasLaw Z (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * s ^ 2,
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (sq_nonneg s)⟩) P' →
        TendstoInDistribution
          (fun i ω ↦ ((m i : ℝ) ^ r / (n i : ℝ) ^ (s - 1 / 2)) *
            (binomialRatio s r (X i) (Y i) ω -
              ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ r) * (p : ℝ) ^ (s - r)))
          l Z P P') ∧
    (∀ {α : ℝ} (hα : 0 < α), Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 α) →
      ∀ {Z : Ω' → ℝ},
        HasLaw Z (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
          (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))),
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hα.le (sq_nonneg r)))
              (Real.rpow_nonneg (by linarith) _))⟩) P' →
        TendstoInDistribution
          (fun i ω ↦ (n i : ℝ) ^ (r - s + 1 / 2) *
            (binomialRatio s r (X i) (Y i) ω -
              ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ r) * (p : ℝ) ^ (s - r)))
          l Z P P') ∧
    (Tendsto (fun i ↦ (m i : ℝ) / (n i : ℝ)) l (𝓝 0) →
      ∀ {Z : Ω' → ℝ},
        HasLaw Z (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * (s - r) ^ 2,
          mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
            (sq_nonneg (s - r))⟩) P' →
        TendstoInDistribution
          (fun i ω ↦ (n i : ℝ) ^ (r - s + 1 / 2) *
            (binomialRatio s r (X i) (Y i) ω -
              ((n i : ℝ) ^ s / ((n i : ℝ) + m i) ^ r) * (p : ℝ) ^ (s - r)))
          l Z P P') :=
  ⟨fun hmn hmlog _ hZ ↦ thm_main_case_i hr hs hp₀ hp₁ hn hm hmn hmlog hX hY hindep hZ,
   fun hα hmn _ hZ ↦ thm_main_case_ii hr hs hp₀ hp₁ hn hm hα hmn hX hY hindep hZ,
   fun hmn _ hZ ↦ thm_main_case_iii hr hs hp₀ hp₁ hn hm hmn hX hY hindep hZ⟩

/-! ### Zero-Denominator Congruence, Specializations, and Non-Vacuity Witness -/

/-- Any measurable random variable `R' i` agreeing with `binomialRatio s r (X i) (Y i)` on
`{ω | X i ω + Y i ω ≠ 0}` has the exact same limiting distribution under any centering and scaling
when `X i ~ Binomial(n i, p)` and `Y i ~ Binomial(m i, p)` are independent with `p ∈ (0, 1)` and
`n i → ∞`, because `(P i) {X i + Y i = 0} = (1 - p) ^ (n i + m i) → 0`. -/
theorem tendstoInDistribution_binomialRatio_congr_zero {ι Ω' : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)}
    [∀ i, IsProbabilityMeasure (P i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {l : Filter ι} [l.IsCountablyGenerated]
    {s r : ℝ} {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ι → ℕ} (hn : Tendsto n l atTop)
    {X Y : ∀ i, Ω i → ℕ} (hX : ∀ i, HasLaw (X i) Bin(n i, p) (P i))
    (hY : ∀ i, HasLaw (Y i) Bin(m i, p) (P i))
    (hindep : ∀ i, IndepFun (X i) (Y i) (P i))
    {R' : ∀ i, Ω i → ℝ} (hR'_meas : ∀ i, AEMeasurable (R' i) (P i))
    (hR'_eq : ∀ i ω, X i ω + Y i ω ≠ 0 → R' i ω = binomialRatio s r (X i) (Y i) ω)
    {scale center : ι → ℝ} {Z : Ω' → ℝ}
    (hlim : TendstoInDistribution
      (fun i ω ↦ scale i * (binomialRatio s r (X i) (Y i) ω - center i)) l Z P P') :
    TendstoInDistribution (fun i ω ↦ scale i * (R' i ω - center i)) l Z P P' := by
  let D : ∀ i, Ω i → ℝ := fun i ω ↦ scale i * (R' i ω - binomialRatio s r (X i) (Y i) ω)
  have hD_meas : ∀ i, AEMeasurable (D i) (P i) := fun i ↦
    ((hR'_meas i).sub (aemeasurable_binomialRatio s r (hX i).aemeasurable
      (hY i).aemeasurable)).const_mul (scale i)
  have hD_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ |D i ω|}) l (𝓝 0) := by
    intro ε hε
    have hpow : Tendsto (fun i ↦ (1 - (p : ℝ)) ^ (n i + m i)) l (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hp₁.le)
        (sub_lt_self 1 hp₀)).comp (tendsto_atTop_mono (fun k ↦ Nat.le_add_right (n k) (m k)) hn)
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (Eventually.of_forall fun i ↦ ?_) hpow
    have hsub : {ω | ε ≤ |D i ω|} ⊆ X i ⁻¹' {0} ∩ Y i ⁻¹' {0} := by
      intro ω hω
      have hne : D i ω ≠ 0 := by
        intro h0
        change ε ≤ |D i ω| at hω
        rw [h0, abs_zero] at hω
        linarith
      have hR_ne : R' i ω ≠ binomialRatio s r (X i) (Y i) ω := by
        intro heq
        apply hne
        simp [D, heq]
      have hsum0 : X i ω + Y i ω = 0 := by
        by_contra hsum
        exact hR_ne (hR'_eq i ω hsum)
      exact ⟨Nat.eq_zero_of_add_eq_zero_right hsum0, Nat.eq_zero_of_add_eq_zero_left hsum0⟩
    have hinter : (P i).real (X i ⁻¹' {0} ∩ Y i ⁻¹' {0}) = (1 - (p : ℝ)) ^ (n i + m i) := by
      have hind := (indepFun_iff_measure_inter_preimage_eq_mul.mp (hindep i)) {0} {0}
        (measurableSet_singleton 0) (measurableSet_singleton 0)
      have hPX : (P i).real (X i ⁻¹' {0}) = (1 - (p : ℝ)) ^ (n i) := by
        rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hX i).aemeasurable
          (measurableSet_singleton 0), (hX i).map_eq, ← measureReal_def, binomial_real_zero]
      have hPY : (P i).real (Y i ⁻¹' {0}) = (1 - (p : ℝ)) ^ (m i) := by
        rw [measureReal_def, ← Measure.map_apply_of_aemeasurable (hY i).aemeasurable
          (measurableSet_singleton 0), (hY i).map_eq, ← measureReal_def, binomial_real_zero]
      rw [measureReal_def, hind, ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
        hPX, hPY, pow_add]
    exact (measureReal_mono hsub).trans_eq hinter
  have hslut := slutsky_add hlim hD_meas hD_prob
  refine hslut.congr'
    (fun i ↦ ((hR'_meas i).sub_const (center i)).const_mul (scale i))
    (Eventually.of_forall fun i ↦ ae_of_all (P i) fun ω ↦ ?_) EventuallyEq.rfl
  dsimp [D]
  ring

/-- Sequential specialization of Case (i) along `Filter.atTop` on `ℕ`. -/
theorem thm_main_seq_i {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ℕ → ℕ} (hn : Tendsto n Filter.atTop atTop) (hm : Tendsto m Filter.atTop atTop)
    (hmn : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) Filter.atTop atTop)
    (hmlog : Tendsto
      (fun k ↦ (m k : ℝ) * Real.log (m k : ℝ) * (n k : ℝ) ^ (-(3 : ℝ) / 2))
      Filter.atTop (𝓝 0))
    {X Y : ∀ k, Ω k → ℕ} (hX : ∀ k, HasLaw (X k) Bin(n k, p) (P k))
    (hY : ∀ k, HasLaw (Y k) Bin(m k, p) (P k))
    (hindep : ∀ k, IndepFun (X k) (Y k) (P k))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * s ^ 2,
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le)) (sq_nonneg s)⟩)
      P') :
    TendstoInDistribution
      (fun k ω ↦ ((m k : ℝ) ^ r / (n k : ℝ) ^ (s - 1 / 2)) *
        (binomialRatio s r (X k) (Y k) ω -
          ((n k : ℝ) ^ s / ((n k : ℝ) + m k) ^ r) * (p : ℝ) ^ (s - r)))
      Filter.atTop Z P P' :=
  thm_main_case_i hr hs hp₀ hp₁ hn hm hmn hmlog hX hY hindep hZ

/-- Sequential specialization of Case (ii) along `Filter.atTop` on `ℕ`. -/
theorem thm_main_seq_ii {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ℕ → ℕ} (hn : Tendsto n Filter.atTop atTop) (hm : Tendsto m Filter.atTop atTop)
    {α : ℝ} (hα : 0 < α) (hmn : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) Filter.atTop (𝓝 α))
    {X Y : ∀ k, Ω k → ℕ} (hX : ∀ k, HasLaw (X k) Bin(n k, p) (P k))
    (hY : ∀ k, HasLaw (Y k) Bin(m k, p) (P k))
    (hindep : ∀ k, IndepFun (X k) (Y k) (P k))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
        (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))),
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
          (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hα.le (sq_nonneg r)))
            (Real.rpow_nonneg (by linarith) _))⟩)
      P') :
    TendstoInDistribution
      (fun k ω ↦ (n k : ℝ) ^ (r - s + 1 / 2) *
        (binomialRatio s r (X k) (Y k) ω -
          ((n k : ℝ) ^ s / ((n k : ℝ) + m k) ^ r) * (p : ℝ) ^ (s - r)))
      Filter.atTop Z P P' :=
  thm_main_case_ii hr hs hp₀ hp₁ hn hm hα hmn hX hY hindep hZ

/-- Sequential specialization of Case (iii) along `Filter.atTop` on `ℕ`. -/
theorem thm_main_seq_iii {Ω' : Type*} {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] {P : (k : ℕ) → Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (P k)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {n m : ℕ → ℕ} (hn : Tendsto n Filter.atTop atTop) (hm : Tendsto m Filter.atTop atTop)
    (hmn : Tendsto (fun k ↦ (m k : ℝ) / (n k : ℝ)) Filter.atTop (𝓝 0))
    {X Y : ∀ k, Ω k → ℕ} (hX : ∀ k, HasLaw (X k) Bin(n k, p) (P k))
    (hY : ∀ k, HasLaw (Y k) Bin(m k, p) (P k))
    (hindep : ∀ k, IndepFun (X k) (Y k) (P k))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * (s - r) ^ 2,
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
          (sq_nonneg (s - r))⟩)
      P') :
    TendstoInDistribution
      (fun k ω ↦ (n k : ℝ) ^ (r - s + 1 / 2) *
        (binomialRatio s r (X k) (Y k) ω -
          ((n k : ℝ) ^ s / ((n k : ℝ) + m k) ^ r) * (p : ℝ) ^ (s - r)))
      Filter.atTop Z P P' :=
  thm_main_case_iii hr hs hp₀ hp₁ hn hm hmn hX hY hindep hZ

/-- Bivariate specialization of Case (i) along `bivariateRatioFilter_i` on `ℕ × ℕ`. -/
theorem thm_main_bivariate_i {Ω' : Type*} {Ω : ℕ × ℕ → Type*}
    [∀ nm, MeasurableSpace (Ω nm)] {P : (nm : ℕ × ℕ) → Measure (Ω nm)}
    [∀ nm, IsProbabilityMeasure (P nm)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {X Y : ∀ nm : ℕ × ℕ, Ω nm → ℕ}
    (hX : ∀ nm, HasLaw (X nm) Bin(nm.1, p) (P nm))
    (hY : ∀ nm, HasLaw (Y nm) Bin(nm.2, p) (P nm))
    (hindep : ∀ nm, IndepFun (X nm) (Y nm) (P nm))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * s ^ 2,
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le)) (sq_nonneg s)⟩)
      P') :
    TendstoInDistribution
      (fun (nm : ℕ × ℕ) (ω : Ω nm) ↦ ((nm.2 : ℝ) ^ r / (nm.1 : ℝ) ^ (s - 1 / 2)) *
        (binomialRatio s r (X nm) (Y nm) ω -
          ((nm.1 : ℝ) ^ s / ((nm.1 : ℝ) + nm.2) ^ r) * (p : ℝ) ^ (s - r)))
      bivariateRatioFilter_i Z P P' :=
  thm_main_case_i hr hs hp₀ hp₁ tendsto_fst_bivariateRatioFilter_i
    tendsto_snd_bivariateRatioFilter_i tendsto_div_bivariateRatioFilter_i
    tendsto_log_bivariateRatioFilter_i hX hY hindep hZ

/-- Bivariate specialization of Case (ii) along `bivariateRatioFilter_ii α` on `ℕ × ℕ`. -/
theorem thm_main_bivariate_ii {Ω' : Type*} {Ω : ℕ × ℕ → Type*}
    [∀ nm, MeasurableSpace (Ω nm)] {P : (nm : ℕ × ℕ) → Measure (Ω nm)}
    [∀ nm, IsProbabilityMeasure (P nm)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {α : ℝ} (hα : 0 < α)
    {X Y : ∀ nm : ℕ × ℕ, Ω nm → ℕ}
    (hX : ∀ nm, HasLaw (X nm) Bin(nm.1, p) (P nm))
    (hY : ∀ nm, HasLaw (Y nm) Bin(nm.2, p) (P nm))
    (hindep : ∀ nm, IndepFun (X nm) (Y nm) (P nm))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
        (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))),
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
          (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hα.le (sq_nonneg r)))
            (Real.rpow_nonneg (by linarith) _))⟩)
      P') :
    TendstoInDistribution
      (fun (nm : ℕ × ℕ) (ω : Ω nm) ↦ (nm.1 : ℝ) ^ (r - s + 1 / 2) *
        (binomialRatio s r (X nm) (Y nm) ω -
          ((nm.1 : ℝ) ^ s / ((nm.1 : ℝ) + nm.2) ^ r) * (p : ℝ) ^ (s - r)))
      (bivariateRatioFilter_ii α) Z P P' :=
  thm_main_case_ii hr hs hp₀ hp₁ (tendsto_fst_bivariateRatioFilter_ii α)
    (tendsto_snd_bivariateRatioFilter_ii α) hα (tendsto_div_bivariateRatioFilter_ii α)
    hX hY hindep hZ

/-- Bivariate specialization of Case (iii) along `bivariateRatioFilter_iii` on `ℕ × ℕ`. -/
theorem thm_main_bivariate_iii {Ω' : Type*} {Ω : ℕ × ℕ → Type*}
    [∀ nm, MeasurableSpace (Ω nm)] {P : (nm : ℕ × ℕ) → Measure (Ω nm)}
    [∀ nm, IsProbabilityMeasure (P nm)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P']
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {p : unitInterval} (hp₀ : 0 < (p : ℝ)) (hp₁ : (p : ℝ) < 1)
    {X Y : ∀ nm : ℕ × ℕ, Ω nm → ℕ}
    (hX : ∀ nm, HasLaw (X nm) Bin(nm.1, p) (P nm))
    (hY : ∀ nm, HasLaw (Y nm) Bin(nm.2, p) (P nm))
    (hindep : ∀ nm, IndepFun (X nm) (Y nm) (P nm))
    {Z : Ω' → ℝ}
    (hZ : HasLaw Z
      (gaussianReal 0 ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * (s - r) ^ 2,
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) (sub_nonneg.mpr hp₁.le))
          (sq_nonneg (s - r))⟩)
      P') :
    TendstoInDistribution
      (fun (nm : ℕ × ℕ) (ω : Ω nm) ↦ (nm.1 : ℝ) ^ (r - s + 1 / 2) *
        (binomialRatio s r (X nm) (Y nm) ω -
          ((nm.1 : ℝ) ^ s / ((nm.1 : ℝ) + nm.2) ^ r) * (p : ℝ) ^ (s - r)))
      bivariateRatioFilter_iii Z P P' :=
  thm_main_case_iii hr hs hp₀ hp₁ tendsto_fst_bivariateRatioFilter_iii
    tendsto_snd_bivariateRatioFilter_iii tendsto_div_bivariateRatioFilter_iii
    hX hY hindep hZ

private lemma prod_binomial_hasLaw_indep (n m : ℕ) (p : unitInterval) :
    HasLaw (Prod.fst : ℕ × ℕ → ℕ) Bin(n, p) (Bin(n, p).prod Bin(m, p)) ∧
      HasLaw (Prod.snd : ℕ × ℕ → ℕ) Bin(m, p) (Bin(n, p).prod Bin(m, p)) ∧
      IndepFun (Prod.fst : ℕ × ℕ → ℕ) (Prod.snd : ℕ × ℕ → ℕ) (Bin(n, p).prod Bin(m, p)) :=
  ⟨⟨measurable_fst.aemeasurable, measurePreserving_fst.map_eq⟩,
   ⟨measurable_snd.aemeasurable, measurePreserving_snd.map_eq⟩,
   indepFun_prod measurable_id measurable_id⟩

/-- Non-vacuity witness for `thm_main_case_i`, `thm_main_case_ii`, `thm_main_case_iii`,
`thm_main_bivariate_i`, `thm_main_bivariate_ii`, and `thm_main_bivariate_iii`: concrete independent
product-space `Binomial(n_k, 1 / 2)` and `Binomial(m_k, 1 / 2)` variables with `r = 3 / 2`,
`s = 2`, and `α = 1` satisfy all hypotheses and conclusions of all three regimes with strictly
positive limiting variances. -/
theorem thm_main_nonvacuity_witness :
    ∃ (r s α : ℝ) (p : unitInterval) (v₁ v₂ v₃ : ℝ≥0)
      (P_biv : (nm : ℕ × ℕ) → ProbabilityMeasure (ℕ × ℕ))
      (n₁ m₁ n₂ m₂ n₃ m₃ : ℕ → ℕ)
      (P₁ P₂ P₃ : (k : ℕ) → ProbabilityMeasure (ℕ × ℕ)),
      0 < r ∧ 0 < s ∧ 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ 0 < α ∧
      0 < (v₁ : ℝ) ∧ 0 < (v₂ : ℝ) ∧ 0 < (v₃ : ℝ) ∧
      (v₁ : ℝ) = (p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * s ^ 2 ∧
      (v₂ : ℝ) = (p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
        (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))) ∧
      (v₃ : ℝ) = (p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * (s - r) ^ 2 ∧
      (∀ nm : ℕ × ℕ, HasLaw (Prod.fst : ℕ × ℕ → ℕ) Bin(nm.1, p) (P_biv nm : Measure (ℕ × ℕ))) ∧
      (∀ nm : ℕ × ℕ, HasLaw (Prod.snd : ℕ × ℕ → ℕ) Bin(nm.2, p) (P_biv nm : Measure (ℕ × ℕ))) ∧
      (∀ nm : ℕ × ℕ,
        IndepFun (Prod.fst : ℕ × ℕ → ℕ) (Prod.snd : ℕ × ℕ → ℕ) (P_biv nm : Measure (ℕ × ℕ))) ∧
      TendstoInDistribution
        (fun (nm : ℕ × ℕ) (ω : ℕ × ℕ) ↦ ((nm.2 : ℝ) ^ r / (nm.1 : ℝ) ^ (s - 1 / 2)) *
          (binomialRatio s r Prod.fst Prod.snd ω -
            ((nm.1 : ℝ) ^ s / ((nm.1 : ℝ) + nm.2) ^ r) * (p : ℝ) ^ (s - r)))
        bivariateRatioFilter_i (id : ℝ → ℝ)
        (fun nm ↦ (P_biv nm : Measure (ℕ × ℕ))) (gaussianReal 0 v₁) ∧
      TendstoInDistribution
        (fun (nm : ℕ × ℕ) (ω : ℕ × ℕ) ↦ (nm.1 : ℝ) ^ (r - s + 1 / 2) *
          (binomialRatio s r Prod.fst Prod.snd ω -
            ((nm.1 : ℝ) ^ s / ((nm.1 : ℝ) + nm.2) ^ r) * (p : ℝ) ^ (s - r)))
        (bivariateRatioFilter_ii α) (id : ℝ → ℝ)
        (fun nm ↦ (P_biv nm : Measure (ℕ × ℕ))) (gaussianReal 0 v₂) ∧
      TendstoInDistribution
        (fun (nm : ℕ × ℕ) (ω : ℕ × ℕ) ↦ (nm.1 : ℝ) ^ (r - s + 1 / 2) *
          (binomialRatio s r Prod.fst Prod.snd ω -
            ((nm.1 : ℝ) ^ s / ((nm.1 : ℝ) + nm.2) ^ r) * (p : ℝ) ^ (s - r)))
        bivariateRatioFilter_iii (id : ℝ → ℝ)
        (fun nm ↦ (P_biv nm : Measure (ℕ × ℕ))) (gaussianReal 0 v₃) ∧
      Tendsto (fun k ↦ (n₁ k, m₁ k)) Filter.atTop bivariateRatioFilter_i ∧
      Tendsto (fun k ↦ (n₂ k, m₂ k)) Filter.atTop (bivariateRatioFilter_ii α) ∧
      Tendsto (fun k ↦ (n₃ k, m₃ k)) Filter.atTop bivariateRatioFilter_iii ∧
      TendstoInDistribution
        (fun (k : ℕ) (ω : ℕ × ℕ) ↦ ((m₁ k : ℝ) ^ r / (n₁ k : ℝ) ^ (s - 1 / 2)) *
          (binomialRatio s r Prod.fst Prod.snd ω -
            ((n₁ k : ℝ) ^ s / ((n₁ k : ℝ) + m₁ k) ^ r) * (p : ℝ) ^ (s - r)))
        Filter.atTop (id : ℝ → ℝ) (fun k ↦ (P₁ k : Measure (ℕ × ℕ))) (gaussianReal 0 v₁) ∧
      TendstoInDistribution
        (fun (k : ℕ) (ω : ℕ × ℕ) ↦ (n₂ k : ℝ) ^ (r - s + 1 / 2) *
          (binomialRatio s r Prod.fst Prod.snd ω -
            ((n₂ k : ℝ) ^ s / ((n₂ k : ℝ) + m₂ k) ^ r) * (p : ℝ) ^ (s - r)))
        Filter.atTop (id : ℝ → ℝ) (fun k ↦ (P₂ k : Measure (ℕ × ℕ))) (gaussianReal 0 v₂) ∧
      TendstoInDistribution
        (fun (k : ℕ) (ω : ℕ × ℕ) ↦ (n₃ k : ℝ) ^ (r - s + 1 / 2) *
          (binomialRatio s r Prod.fst Prod.snd ω -
            ((n₃ k : ℝ) ^ s / ((n₃ k : ℝ) + m₃ k) ^ r) * (p : ℝ) ^ (s - r)))
        Filter.atTop (id : ℝ → ℝ) (fun k ↦ (P₃ k : Measure (ℕ × ℕ))) (gaussianReal 0 v₃) := by
  let p : unitInterval := ⟨1 / 2, by norm_num⟩
  let r : ℝ := 3 / 2
  let s : ℝ := 2
  let α : ℝ := 1
  have hr : 0 < r := by norm_num
  have hs : 0 < s := by norm_num
  have hp₀ : 0 < (p : ℝ) := by norm_num
  have hp₁ : (p : ℝ) < 1 := by norm_num
  have hα : 0 < α := by norm_num
  have h1p_pos : (0 : ℝ) < 1 - (p : ℝ) := sub_pos.mpr hp₁
  have h1p : (0 : ℝ) ≤ 1 - (p : ℝ) := h1p_pos.le
  let v₁ : ℝ≥0 :=
    ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * s ^ 2,
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) h1p) (sq_nonneg s)⟩
  let v₂ : ℝ≥0 :=
    ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) *
      (((s * (1 + α) - r) ^ 2 + α * r ^ 2) / (1 + α) ^ (2 * (r + 1))),
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) h1p)
        (div_nonneg (add_nonneg (sq_nonneg _) (mul_nonneg hα.le (sq_nonneg r)))
          (Real.rpow_nonneg (by linarith) _))⟩
  let v₃ : ℝ≥0 :=
    ⟨(p : ℝ) ^ (2 * (s - r) - 1) * (1 - (p : ℝ)) * (s - r) ^ 2,
      mul_nonneg (mul_nonneg (Real.rpow_nonneg hp₀.le _) h1p) (sq_nonneg (s - r))⟩
  have hv₁ : 0 < (v₁ : ℝ) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hp₀ _) h1p_pos) (sq_pos_of_pos hs)
  have hv₂ : 0 < (v₂ : ℝ) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hp₀ _) h1p_pos)
      (div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hα (sq_pos_of_pos hr)))
        (Real.rpow_pos_of_pos (by linarith) _))
  have hv₃ : 0 < (v₃ : ℝ) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hp₀ _) h1p_pos)
      (sq_pos_of_pos (by dsimp [r, s]; norm_num : 0 < s - r))
  let P_biv : (nm : ℕ × ℕ) → ProbabilityMeasure (ℕ × ℕ) :=
    fun nm ↦ (Bin(nm.1, p).prod Bin(nm.2, p)).toProbabilityMeasure
  let hX_biv :
      ∀ nm : ℕ × ℕ, HasLaw (Prod.fst : ℕ × ℕ → ℕ) Bin(nm.1, p) (P_biv nm : Measure (ℕ × ℕ)) :=
    fun nm ↦ (prod_binomial_hasLaw_indep nm.1 nm.2 p).1
  let hY_biv :
      ∀ nm : ℕ × ℕ, HasLaw (Prod.snd : ℕ × ℕ → ℕ) Bin(nm.2, p) (P_biv nm : Measure (ℕ × ℕ)) :=
    fun nm ↦ (prod_binomial_hasLaw_indep nm.1 nm.2 p).2.1
  let hXY_biv :
      ∀ nm : ℕ × ℕ,
        IndepFun (Prod.fst : ℕ × ℕ → ℕ) (Prod.snd : ℕ × ℕ → ℕ) (P_biv nm : Measure (ℕ × ℕ)) :=
    fun nm ↦ (prod_binomial_hasLaw_indep nm.1 nm.2 p).2.2
  have hbiv₁ := thm_main_bivariate_i hr hs hp₀ hp₁ hX_biv hY_biv hXY_biv
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 v₁) (gaussianReal 0 v₁))
  have hbiv₂ := thm_main_bivariate_ii hr hs hp₀ hp₁ hα hX_biv hY_biv hXY_biv
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 v₂) (gaussianReal 0 v₂))
  have hbiv₃ := thm_main_bivariate_iii hr hs hp₀ hp₁ hX_biv hY_biv hXY_biv
    (⟨aemeasurable_id, Measure.map_id⟩ :
      HasLaw (id : ℝ → ℝ) (gaussianReal 0 v₃) (gaussianReal 0 v₃))
  let n₁ : ℕ → ℕ := fun k ↦ k ^ 4 + 1
  let m₁ : ℕ → ℕ := fun k ↦ k ^ 5 + 1
  let n₂ : ℕ → ℕ := fun k ↦ k + 1
  let m₂ : ℕ → ℕ := fun k ↦ k + 1
  let n₃ : ℕ → ℕ := fun k ↦ k ^ 2 + 1
  let m₃ : ℕ → ℕ := fun k ↦ k + 1
  have hn₁_top : Tendsto n₁ Filter.atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ 1) (tendsto_pow_atTop (by norm_num))
  have hm₁_top : Tendsto m₁ Filter.atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ 1) (tendsto_pow_atTop (by norm_num))
  have hn₂_top : Tendsto n₂ Filter.atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right k 1) tendsto_id
  have hn₃_top : Tendsto n₃ Filter.atTop atTop :=
    tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ 1) (tendsto_pow_atTop (by norm_num))
  have hdiv₁ : Tendsto (fun k : ℕ ↦ (m₁ k : ℝ) / (n₁ k : ℝ)) Filter.atTop atTop := by
    refine tendsto_atTop_mono' Filter.atTop ?_
      (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (Nat.one_le_cast.mpr hk)
    dsimp [n₁, m₁]; push_cast
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pow_pos hk_pos 4]
  have hmlog₁ : Tendsto
      (fun k : ℕ ↦ (m₁ k : ℝ) * Real.log (m₁ k : ℝ) * (n₁ k : ℝ) ^ (-(3 : ℝ) / 2))
      Filter.atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun k : ℕ ↦ 20 * (2 : ℝ) ^ (21 / 20 : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 4))
        Filter.atTop (𝓝 0) := by
      have h0 := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3 / 4)).comp
        tendsto_natCast_atTop_atTop
      simpa [Function.comp_def, neg_div] using h0.const_mul (20 * (2 : ℝ) ^ (21 / 20 : ℝ))
    refine squeeze_zero' ?_ ?_ hupper
    · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hm1 : (1 : ℝ) ≤ m₁ k := by dsimp [m₁]; exact_mod_cast (by omega : 1 ≤ k ^ 5 + 1)
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hm1))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
      have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
      have hk_pos : (0 : ℝ) < k := by linarith
      have hm_pos : (0 : ℝ) < m₁ k := by dsimp [m₁]; positivity
      have hlog_le : Real.log (m₁ k : ℝ) ≤ 20 * (m₁ k : ℝ) ^ (1 / 20 : ℝ) := by
        have hsub1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm_pos (1 / 20))
        rw [Real.log_rpow hm_pos] at hsub1; linarith
      have hm_split : (m₁ k : ℝ) * (m₁ k : ℝ) ^ (1 / 20 : ℝ) = (m₁ k : ℝ) ^ (21 / 20 : ℝ) := by
        conv_lhs => arg 1; rw [← Real.rpow_one (m₁ k : ℝ)]
        rw [← Real.rpow_add hm_pos]; norm_num
      have hm_le : (m₁ k : ℝ) ≤ 2 * (k : ℝ) ^ 5 := by
        dsimp [m₁]; push_cast; linarith [one_le_pow₀ hk1 (n := 5)]
      have hn_ge : (k : ℝ) ^ 4 ≤ (n₁ k : ℝ) := by dsimp [n₁]; push_cast; linarith
      have hm_rpow : (m₁ k : ℝ) ^ (21 / 20 : ℝ) ≤
          (2 : ℝ) ^ (21 / 20 : ℝ) * (k : ℝ) ^ (21 / 4 : ℝ) := by
        calc (m₁ k : ℝ) ^ (21 / 20 : ℝ)
            ≤ (2 * (k : ℝ) ^ 5) ^ (21 / 20 : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hm_le (by norm_num)
          _ = (2 : ℝ) ^ (21 / 20 : ℝ) * ((k : ℝ) ^ 5) ^ (21 / 20 : ℝ) :=
              Real.mul_rpow (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ (21 / 20 : ℝ) * (k : ℝ) ^ (21 / 4 : ℝ) := by
              rw [← Real.rpow_natCast (k : ℝ) 5, Nat.cast_ofNat, ← Real.rpow_mul hk_pos.le]
              norm_num
      have hn_rpow : (n₁ k : ℝ) ^ (-(3 : ℝ) / 2) ≤ (k : ℝ) ^ (-6 : ℝ) := by
        calc (n₁ k : ℝ) ^ (-(3 : ℝ) / 2)
            ≤ ((k : ℝ) ^ 4) ^ (-(3 : ℝ) / 2) :=
              Real.rpow_le_rpow_of_nonpos (pow_pos hk_pos 4) hn_ge (by norm_num)
          _ = (k : ℝ) ^ (-6 : ℝ) := by
              rw [← Real.rpow_natCast (k : ℝ) 4, Nat.cast_ofNat, ← Real.rpow_mul hk_pos.le]
              norm_num
      calc (m₁ k : ℝ) * Real.log (m₁ k : ℝ) * (n₁ k : ℝ) ^ (-(3 : ℝ) / 2)
          ≤ (m₁ k : ℝ) * (20 * (m₁ k : ℝ) ^ (1 / 20 : ℝ)) * (n₁ k : ℝ) ^ (-(3 : ℝ) / 2) := by
            gcongr
        _ = 20 * ((m₁ k : ℝ) ^ (21 / 20 : ℝ) * (n₁ k : ℝ) ^ (-(3 : ℝ) / 2)) := by
            rw [← hm_split]; ring
        _ ≤ 20 * (((2 : ℝ) ^ (21 / 20 : ℝ) * (k : ℝ) ^ (21 / 4 : ℝ)) * (k : ℝ) ^ (-6 : ℝ)) := by
            gcongr
        _ = 20 * (2 : ℝ) ^ (21 / 20 : ℝ) * (k : ℝ) ^ (-(3 : ℝ) / 4) := by
            rw [mul_assoc, ← Real.rpow_add hk_pos]; norm_num; ring
  have hdiv₂ : Tendsto (fun k : ℕ ↦ (m₂ k : ℝ) / (n₂ k : ℝ)) Filter.atTop (𝓝 α) := by
    refine tendsto_const_nhds.congr' (EventuallyEq.symm (eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩))
    dsimp [n₂, m₂, α]
    exact div_self (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0)
  have hdiv₃ : Tendsto (fun k : ℕ ↦ (m₃ k : ℝ) / (n₃ k : ℝ)) Filter.atTop (𝓝 0) := by
    refine squeeze_zero'
      (Eventually.of_forall fun k ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
      (by simpa using tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
        Tendsto (fun k : ℕ ↦ (2 : ℝ) / (k : ℝ)) Filter.atTop (𝓝 0))
    refine eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
    have hk_pos : (0 : ℝ) < k := by linarith
    dsimp [n₃, m₃]; push_cast
    rw [div_le_div_iff₀ (by positivity) hk_pos]
    nlinarith
  have h_biv₁ : Tendsto (fun k ↦ (n₁ k, m₁ k)) Filter.atTop bivariateRatioFilter_i := by
    rw [bivariateRatioFilter_i_def, tendsto_inf, tendsto_inf, tendsto_prod_iff',
      tendsto_comap_iff, tendsto_comap_iff]
    exact ⟨⟨⟨hn₁_top, hm₁_top⟩, hdiv₁⟩, hmlog₁⟩
  have h_biv₂ : Tendsto (fun k ↦ (n₂ k, m₂ k)) Filter.atTop (bivariateRatioFilter_ii α) := by
    rw [bivariateRatioFilter_ii_def, tendsto_inf, tendsto_prod_iff', tendsto_comap_iff]
    exact ⟨⟨hn₂_top, hn₂_top⟩, hdiv₂⟩
  have h_biv₃ : Tendsto (fun k ↦ (n₃ k, m₃ k)) Filter.atTop bivariateRatioFilter_iii := by
    rw [bivariateRatioFilter_iii_def, tendsto_inf, tendsto_prod_iff', tendsto_comap_iff]
    exact ⟨⟨hn₃_top, hn₂_top⟩, hdiv₃⟩
  let P₁ : (k : ℕ) → ProbabilityMeasure (ℕ × ℕ) := fun k ↦ P_biv (n₁ k, m₁ k)
  let P₂ : (k : ℕ) → ProbabilityMeasure (ℕ × ℕ) := fun k ↦ P_biv (n₂ k, m₂ k)
  let P₃ : (k : ℕ) → ProbabilityMeasure (ℕ × ℕ) := fun k ↦ P_biv (n₃ k, m₃ k)
  refine ⟨r, s, α, p, v₁, v₂, v₃, P_biv, n₁, m₁, n₂, m₂, n₃, m₃, P₁, P₂, P₃,
    hr, hs, hp₀, hp₁, hα, hv₁, hv₂, hv₃, rfl, rfl, rfl,
    hX_biv, hY_biv, hXY_biv, hbiv₁, hbiv₂, hbiv₃,
    h_biv₁, h_biv₂, h_biv₃,
    hbiv₁.comp_tendsto h_biv₁, hbiv₂.comp_tendsto h_biv₂, hbiv₃.comp_tendsto h_biv₃⟩

end Papers.arxiv_2506_13071
