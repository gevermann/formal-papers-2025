module

/- Source paper attribution (adapted work):
Title: Criticality conditions in the Derrida-Retaux model with a random number of terms
Authors: Alexey Lotnikov, Anna Kotova
Source: arXiv:2502.02535 (v1), https://arxiv.org/abs/2502.02535
Journal: Zapiski Nauchnykh Seminarov POMI, 2024, Vol. 535, pp. 141-149
Copyright: Copyright (c) 2025 Alexey Lotnikov, Anna Kotova
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2502_02535.GeneratingFunctions
public import Papers.arxiv_2502_02535.LemmaTwoTree

/-!
# Supercriticality Conditions for the Derrida–Retaux Model with a Random Number of Terms

This module establishes the sufficient conditions for supercriticality ($Q > 0$) in the
Derrida–Retaux model with a random number of terms (`arXiv:2502.02535v1`, Section 2 and
Section 3.2):

1. **Convexity of $y \mapsto a m^{y/a}$ and residual term nonnegativity**:
   `Papers.arxiv_2502_02535.convexOn_mul_rpow_div`,
   `Papers.arxiv_2502_02535.not_concaveOn_mul_rpow_div`, and
   `Papers.arxiv_2502_02535.sub_mul_pow_nonneg_of_le`, proving that convexity (rather than
   concavity)
   places $a m^{y/a}$ below its secant chord $y(m - 1) + a$ on $[0, a]$.
2. **One-step discriminant lower bound and geometric amplification**:
   `Papers.arxiv_2502_02535.one_le_pgf_div_of_singleton_zero_eq_zero`,
   `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_ge_add`, and
   `Papers.arxiv_2502_02535.div_pow_mul_derridaRetauxDiscr_le`.
3. **Divergence of the discriminant sequence**:
   both the conditional finite-real formulation under $Q = 0$
   (`Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero` and
   `Papers.arxiv_2502_02535.tendsto_pgfFirstMoment_of_derridaRetauxFreeEnergy_eq_zero`) and the
   unconditional `EReal` lower-integral formulation
   (`Papers.arxiv_2502_02535.derridaRetauxDiscrEReal`
   and `Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscrEReal`) valid without exponential-moment
   or
   boundedness assumptions on $N$.
4. **Supercriticality theorems**:
   `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos` for random
   summand
   counts $N$ (without assuming $N$ is bounded), together with the deterministic-count reductions
   `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_dirac_of_derridaRetauxDiscr_pos` and
   `derridaRetauxFreeEnergy_pos_of_singleton_eq_one_of_derridaRetauxDiscr_pos`,
   and the concrete non-constant random-count witness
   `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_binaryOffspringMeasure`.

## Main declarations

- `Papers.arxiv_2502_02535.convexOn_mul_rpow_div`,
  `Papers.arxiv_2502_02535.not_concaveOn_mul_rpow_div`,
  `Papers.arxiv_2502_02535.sub_mul_pow_nonneg_of_le`: convexity vs concavity on $[0, a]$ and
  residual
  polynomial-exponential nonnegativity.
- `Papers.arxiv_2502_02535.one_le_pgf_div_of_singleton_zero_eq_zero`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_ge_add`,
  `Papers.arxiv_2502_02535.div_pow_mul_derridaRetauxDiscr_le`: one-step discriminant inequalities.
- `Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero`,
  `Papers.arxiv_2502_02535.tendsto_pgfFirstMoment_of_derridaRetauxFreeEnergy_eq_zero`: conditional
  finite-real discriminant and first-moment divergence under $Q = 0$.
- `Papers.arxiv_2502_02535.derridaRetauxDiscrPosPart`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscrNegPart`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal_eq_coe`,
  `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal_eq_top_of_not_integrable_pow`,
  `Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscrEReal`: unconditional `EReal` discriminant
  and
  divergence to `⊤`.
- `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos`,
  `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_dirac_of_derridaRetauxDiscr_pos`,
  `derridaRetauxFreeEnergy_pos_of_singleton_eq_one_of_derridaRetauxDiscr_pos`,
  `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_binaryOffspringMeasure`: supercriticality
  criteria ($Q > 0$) and intended-domain benchmark.

## Source correspondence

- `main.tex` (`arXiv:2502.02535v1`):
  - Section 2, Theorem 1(1) and Theorem 2(1) (lines 77–90, 139–148):
    `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos`,
    `derridaRetauxFreeEnergy_pos_of_singleton_eq_one_of_derridaRetauxDiscr_pos`,
    `Papers.arxiv_2502_02535.derridaRetauxFreeEnergy_pos_of_dirac_of_derridaRetauxDiscr_pos`.
  - Section 3.2, Lemma 1 (lines 124–133, 158–220):
    `Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero`,
    `Papers.arxiv_2502_02535.tendsto_pgfFirstMoment_of_derridaRetauxFreeEnergy_eq_zero`,
    `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal`,
    `Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscrEReal`.
  - Section 3.2, `\label{5}` (Eq. (5), lines 179–218):
    `Papers.arxiv_2502_02535.one_le_pgf_div_of_singleton_zero_eq_zero`,
    `Papers.arxiv_2502_02535.derridaRetauxDiscr_derridaRetauxStep_ge_add`,
    `Papers.arxiv_2502_02535.div_pow_mul_derridaRetauxDiscr_le`.
  - Section 3.2, `\label{6}` (Eq. (6), lines 183–200):
    `Papers.arxiv_2502_02535.convexOn_mul_rpow_div`,
    `Papers.arxiv_2502_02535.not_concaveOn_mul_rpow_div`,
    `Papers.arxiv_2502_02535.sub_mul_pow_nonneg_of_le`.

## Formalization Notes

- In `main.tex` (`arXiv:2502.02535v1`), Section 3.2, line 193,
  the proof of Eq. (6) remarks that $f_1(y) = a(\mathbb{E}N)^{y/a}$ is concave on $[0, a]$ to
  conclude $f_2(y) \ge f_1(y)$ for $f_2(y) = y(\mathbb{E}N - 1) + a$. For $a > 0$ and
  $\mathbb{E}N > 1$, $f_1$ is not concave on $[0, a]$
  (`Papers.arxiv_2502_02535.not_concaveOn_mul_rpow_div`), as witnessed at the midpoint $y = a /
  2$;
  rather, $f_1$ is convex (`Papers.arxiv_2502_02535.convexOn_mul_rpow_div`), and convexity places
  $f_1$
  below its secant chord $f_2$ on $[0, a]$, so Eq. (6) itself holds
  (`Papers.arxiv_2502_02535.sub_mul_pow_nonneg_of_le`).
- In `main.tex` (`arXiv:2502.02535v1`), Section 3.2, Lemma 1
  (lines 124–133, 158–220), the proof differentiates $F_{n+1}(s)$ and manipulates $G(F_n(s))$ and
  $G'(F_n(s))$ at $s \in (1, (\mathbb{E}N)^{1/a})$ without assuming $N$ has finite exponential
  moments (cf. line 83). Under $Q = 0$ (the contradiction assumption in Theorem 1(1)), finite
  moments hold at all steps via Lemma 2 and reverse integrability
  (`Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero`);
  unconditionally, formulating the discriminant in `EReal` via positive and negative parts
  (`Papers.arxiv_2502_02535.derridaRetauxDiscrEReal`, whose negative part has finite support on
  $\mathbb{N}$) avoids $\infty - \infty$ indeterminacy and yields divergence to $\top$
  (`Papers.arxiv_2502_02535.tendsto_derridaRetauxDiscrEReal`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal MeasureTheory Topology

namespace Papers.arxiv_2502_02535

open ProbabilityTheory

/-! ### 1. Convexity of $y \mapsto a m^{y/a}$ and residual term nonnegativity -/

section ConvexityBounds

/-- For $a > 0$ and $m > 1$, the scaled exponential map $y \mapsto a m^{y/a}$ is convex on
$\mathbb{R}$. -/
theorem convexOn_mul_rpow_div {a : ℕ} (ha : 0 < a) {m : ℝ} (hm : 1 < m) :
    ConvexOn ℝ Set.univ (fun y : ℝ ↦ (a : ℝ) * m ^ (y / (a : ℝ))) := by
  refine ⟨convex_univ, fun x _ y _ u v hu hv huv ↦ ?_⟩
  have hconv := (convexOn_rpow_left (zero_lt_one.trans hm)).2
    (mem_univ (x / (a : ℝ))) (mem_univ (y / (a : ℝ))) hu hv huv
  simp only [smul_eq_mul] at hconv ⊢
  have hlin : (u * x + v * y) / (a : ℝ) = u * (x / (a : ℝ)) + v * (y / (a : ℝ)) := by ring
  rw [hlin]
  calc
    (a : ℝ) * m ^ (u * (x / (a : ℝ)) + v * (y / (a : ℝ)))
        ≤ (a : ℝ) * (u * m ^ (x / (a : ℝ)) + v * m ^ (y / (a : ℝ))) :=
          mul_le_mul_of_nonneg_left hconv (Nat.cast_pos.mpr ha).le
    _ = u * ((a : ℝ) * m ^ (x / (a : ℝ))) + v * ((a : ℝ) * m ^ (y / (a : ℝ))) := by ring

/-- For $a > 0$ and $m > 1$, the map $y \mapsto a m^{y/a}$ is not concave on $[0, a]$ (witnessed
by strict midpoint convexity at $y = a / 2$). -/
theorem not_concaveOn_mul_rpow_div {a : ℕ} (ha : 0 < a) {m : ℝ} (hm : 1 < m) :
    ¬ ConcaveOn ℝ (Set.Icc 0 (a : ℝ)) (fun y : ℝ ↦ (a : ℝ) * m ^ (y / (a : ℝ))) := by
  intro hconc
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hm_pos : 0 < m := zero_lt_one.trans hm
  have hmid := hconc.2 (left_mem_Icc.mpr ha_pos.le) (right_mem_Icc.mpr ha_pos.le)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  simp only [smul_eq_mul, mul_zero, zero_div, Real.rpow_zero, mul_one, zero_add,
    div_self ha_pos.ne', Real.rpow_one] at hmid
  have hdiv : (1 / 2 : ℝ) * (a : ℝ) / (a : ℝ) = 1 / 2 :=
    mul_div_cancel_right₀ (1 / 2 : ℝ) ha_pos.ne'
  rw [hdiv] at hmid
  let u : ℝ := m ^ (1 / 2 : ℝ)
  have hu_sq : u ^ 2 = m := by
    calc
      u ^ 2 = (m ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast u 2).symm
      _ = m ^ ((1 / 2 : ℝ) * 2) := (Real.rpow_mul hm_pos.le (1 / 2) 2).symm
      _ = m := by norm_num
  have hu_ne : u - 1 ≠ 0 := by
    intro h0
    have hu1 : u = 1 := sub_eq_zero.mp h0
    rw [hu1] at hu_sq
    linarith
  have hsq_pos : 0 < (u - 1) ^ 2 := sq_pos_of_ne_zero hu_ne
  change 1 / 2 * (a : ℝ) + 1 / 2 * ((a : ℝ) * m) ≤ (a : ℝ) * u at hmid
  nlinarith

private lemma mul_rpow_div_le_mul_sub_add {a : ℕ} (ha : 0 < a) {m y : ℝ} (hm : 1 < m)
    (hy : y ∈ Set.Icc 0 (a : ℝ)) :
    (a : ℝ) * m ^ (y / (a : ℝ)) ≤ y * (m - 1) + (a : ℝ) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  let t : ℝ := y / (a : ℝ)
  have ht0 : 0 ≤ t := div_nonneg hy.1 ha_pos.le
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_one ha_pos).mpr hy.2)
  have hconv := (convexOn_mul_rpow_div ha hm).2 (mem_univ (0 : ℝ)) (mem_univ (a : ℝ))
    ht1 ht0 (sub_add_cancel 1 t)
  simp only [smul_eq_mul, mul_zero, zero_add, zero_div, Real.rpow_zero, mul_one,
    div_self ha_pos.ne', Real.rpow_one] at hconv
  have hta : t * (a : ℝ) = y := div_mul_cancel₀ y ha_pos.ne'
  rw [hta] at hconv
  calc
    (a : ℝ) * m ^ (y / (a : ℝ)) ≤ (1 - t) * (a : ℝ) + t * ((a : ℝ) * m) := hconv
    _ = (t * (a : ℝ)) * (m - 1) + (a : ℝ) := by ring
    _ = y * (m - 1) + (a : ℝ) := by rw [hta]

/-- For $a > 0$, $m > 1$, $p < a$, and $0 \le s \le m^{1/a}$, the boundary residual coefficient
$(a - p)(m - 1) + a - a s^{a - p}$ is nonnegative. -/
theorem sub_mul_pow_nonneg_of_le {a p : ℕ} (ha : 0 < a) {m s : ℝ} (hm : 1 < m) (hp : p < a)
    (hs0 : 0 ≤ s) (hs : s ≤ m ^ (1 / (a : ℝ))) :
    0 ≤ ((a - p : ℕ) : ℝ) * (m - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p) := by
  have hm_pos : 0 < m := zero_lt_one.trans hm
  let y : ℝ := (a : ℝ) - (p : ℝ)
  have hy_eq : ((a - p : ℕ) : ℝ) = y := Nat.cast_sub hp.le
  have hy_mem : y ∈ Set.Icc 0 (a : ℝ) :=
    ⟨sub_nonneg.mpr (Nat.cast_le.mpr hp.le), sub_le_self (a : ℝ) (Nat.cast_nonneg p)⟩
  have hf := mul_rpow_div_le_mul_sub_add ha hm hy_mem
  have hpow : s ^ (a - p) ≤ m ^ (y / (a : ℝ)) := by
    calc
      s ^ (a - p) = s ^ ((a - p : ℕ) : ℝ) := (Real.rpow_natCast s (a - p)).symm
      _ = s ^ y := by rw [hy_eq]
      _ ≤ (m ^ (1 / (a : ℝ))) ^ y := Real.rpow_le_rpow hs0 hs hy_mem.1
      _ = m ^ ((1 / (a : ℝ)) * y) := (Real.rpow_mul hm_pos.le _ y).symm
      _ = m ^ (y / (a : ℝ)) := by rw [one_div_mul_eq_div]
  have hmul : (a : ℝ) * s ^ (a - p) ≤ (a : ℝ) * m ^ (y / (a : ℝ)) :=
    mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg a)
  rw [hy_eq]
  linarith

end ConvexityBounds

/-! ### 2. One-step discriminant lower bound and geometric amplification -/

section OneStepDiscriminant

private lemma one_le_offspringMean_of_singleton_zero_eq_zero {ν : Measure ℕ}
    [hν : HasFiniteOffspringMean ν] (hν0 : ν {0} = 0) :
    1 ≤ offspringMean ν := by
  have hconst : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂ν := by simp
  rw [hconst, offspringMean_def]
  refine integral_mono_ae (integrable_const (1 : ℝ)) hν.integrable_natCast ?_
  filter_upwards [ae_one_le_of_singleton_zero_eq_zero hν0] with k hk
  exact_mod_cast hk

/-- For a probability measure $\nu$ on $\mathbb{N}$ with $\nu(\{0\}) = 0$ and $v \ge 1$ such that
$m \mapsto v^m$ is $\nu$-integrable, one has $1 \le G_\nu(v) / v$. -/
theorem one_le_pgf_div_of_singleton_zero_eq_zero {ν : Measure ℕ} [IsProbabilityMeasure ν]
    (hν0 : ν {0} = 0) {v : ℝ} (hv : 1 ≤ v) (hν : Integrable (fun m : ℕ ↦ v ^ m) ν) :
    1 ≤ TauCeti.Probability.pgf id ν v / v := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  rw [one_le_div hv_pos, TauCeti.Probability.pgf_def]
  simp only [id_eq]
  have hconst : v = ∫ _ : ℕ, v ∂ν := by simp
  nth_rw 1 [hconst]
  refine integral_mono_ae (integrable_const v) hν ?_
  filter_upwards [ae_one_le_of_singleton_zero_eq_zero hν0] with m hm
  simpa only [pow_one] using pow_le_pow_right₀ hv hm

/-- One-step lower bound for `Papers.arxiv_2502_02535.derridaRetauxDiscr` across
`Papers.arxiv_2502_02535.derridaRetauxStep` at $s \ge 1$, retaining the explicit boundary sum over
$0 \le p < a$. -/
theorem derridaRetauxDiscr_derridaRetauxStep_ge_add (a : ℕ) {ν μ : Measure ℕ}
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (hν0 : ν {0} = 0) {s : ℝ} (hs : 1 ≤ s)
    (hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hμ_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ)
    (hν_pow : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν)
    (hν_mul : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν) :
    (offspringMean ν * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
        (TauCeti.Probability.pgf id μ s * s ^ a)) *
        derridaRetauxDiscr a μ s (offspringMean ν) +
      ∑ p ∈ Finset.range a,
        (compoundRandomSumMeasure ν μ).real {p} *
          (((a - p : ℕ) : ℝ) * (offspringMean ν - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p)) /
          s ^ (a - p) ≤
      derridaRetauxDiscr a (derridaRetauxStep a ν μ) s (offspringMean ν) := by
  have hs_pos : 0 < s := zero_lt_one.trans_le hs
  have hv_ge : 1 ≤ TauCeti.Probability.pgf id μ s := one_le_pgf_of_one_le hs hμ_pow
  have hv_pos : 0 < TauCeti.Probability.pgf id μ s := zero_lt_one.trans_le hv_ge
  have hm_ge : 1 ≤ offspringMean ν := one_le_offspringMean_of_singleton_zero_eq_zero hν0
  have hcomp_pow := integrable_pow_compoundRandomSumMeasure hs_pos.le hμ_pow hν_pow
  have hcomp_mul := integrable_mul_pow_compoundRandomSumMeasure hs hμ_pow hμ_mul hν_mul
  have hcov : offspringMean ν * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) ≤
      pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν :=
    offspringMean_mul_pgf_le_pgfFirstMoment hv_ge hν_pow hν_mul
  have hmom_nn : 0 ≤ pgfFirstMoment s μ := pgfFirstMoment_nonneg hs_pos.le
  have hlead :
      (offspringMean ν - 1) *
          ((offspringMean ν * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
              TauCeti.Probability.pgf id μ s) * pgfFirstMoment s μ / s ^ a) ≤
        (offspringMean ν - 1) *
          ((pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν /
              TauCeti.Probability.pgf id μ s) * pgfFirstMoment s μ / s ^ a) := by
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hm_ge)
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hs_pos.le a)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hcov hv_pos.le) hmom_nn
  have hsum_eq :
      (offspringMean ν - 1) *
          (∑ p ∈ Finset.range a,
            (compoundRandomSumMeasure ν μ).real {p} * (((a : ℝ) - (p : ℝ)) / s ^ (a - p))) -
        (a : ℝ) *
          (∑ p ∈ Finset.range a,
            (compoundRandomSumMeasure ν μ).real {p} * (1 - 1 / s ^ (a - p))) =
      ∑ p ∈ Finset.range a,
        (compoundRandomSumMeasure ν μ).real {p} *
          (((a - p : ℕ) : ℝ) * (offspringMean ν - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p)) /
          s ^ (a - p) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hsp : s ^ (a - p) ≠ 0 := (pow_pos hs_pos (a - p)).ne'
    rw [Nat.cast_sub (Finset.mem_range.mp hp).le]
    field_simp [hsp]
    ring
  rw [derridaRetauxDiscr_def a (derridaRetauxStep a ν μ),
    pgfFirstMoment_derridaRetauxStep_eq a hs_pos hcomp_pow hcomp_mul,
    pgf_derridaRetauxStep_eq a hs_pos hcomp_pow,
    pgfFirstMoment_compoundRandomSumMeasure hs hμ_pow hμ_mul hν_mul,
    pgf_compoundRandomSumMeasure_of_integrable hs_pos.le hμ_pow hν_pow,
    derridaRetauxDiscr_def a μ]
  have halg_rhs :
      (offspringMean ν - 1) *
          (pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν / TauCeti.Probability.pgf id μ s *
              pgfFirstMoment s μ / s ^ a -
            (a : ℝ) * (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a) +
            ∑ p ∈ Finset.range a,
              (compoundRandomSumMeasure ν μ).real {p} * (((a : ℝ) - (p : ℝ)) / s ^ (a - p))) -
        (a : ℝ) *
          (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a +
            ∑ p ∈ Finset.range a,
              (compoundRandomSumMeasure ν μ).real {p} * (1 - 1 / s ^ (a - p))) =
      (offspringMean ν - 1) *
          ((pgfFirstMoment (TauCeti.Probability.pgf id μ s) ν /
              TauCeti.Probability.pgf id μ s) * pgfFirstMoment s μ / s ^ a) -
        offspringMean ν * (a : ℝ) *
          (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a) +
        ((offspringMean ν - 1) *
            (∑ p ∈ Finset.range a,
              (compoundRandomSumMeasure ν μ).real {p} * (((a : ℝ) - (p : ℝ)) / s ^ (a - p))) -
          (a : ℝ) *
            (∑ p ∈ Finset.range a,
              (compoundRandomSumMeasure ν μ).real {p} * (1 - 1 / s ^ (a - p)))) := by
    ring
  have halg_lhs :
      (offspringMean ν * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
          (TauCeti.Probability.pgf id μ s * s ^ a)) *
        ((offspringMean ν - 1) * pgfFirstMoment s μ -
          (a : ℝ) * TauCeti.Probability.pgf id μ s) =
      (offspringMean ν - 1) *
          ((offspringMean ν * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
              TauCeti.Probability.pgf id μ s) * pgfFirstMoment s μ / s ^ a) -
        offspringMean ν * (a : ℝ) *
          (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) / s ^ a) := by
    have hsa : s ^ a ≠ 0 := (pow_pos hs_pos a).ne'
    field_simp [hv_pos.ne', hsa]
  rw [halg_rhs, hsum_eq, halg_lhs]
  linarith

/-- For $a > 0$, $\nu(\{0\}) = 0$, $\mathbb{E}[N] > 1$, $1 \le s \le (\mathbb{E}[N])^{1/a}$, and
$D(s, \mathbb{E}[N]) \ge 0$, one Derrida–Retaux step amplifies the discriminant by at least
$\mathbb{E}[N] / s^a$. -/
theorem div_pow_mul_derridaRetauxDiscr_le {a : ℕ} (ha : 0 < a) {ν μ : Measure ℕ}
    [HasFiniteOffspringMean ν] [IsProbabilityMeasure μ] (hν0 : ν {0} = 0)
    (hm : 1 < offspringMean ν) {s : ℝ} (hs1 : 1 ≤ s)
    (hs : s ≤ (offspringMean ν) ^ (1 / (a : ℝ)))
    (hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hμ_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ)
    (hν_pow : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μ s) ^ m) ν)
    (hν_mul : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μ s) ^ m) ν)
    (hD : 0 ≤ derridaRetauxDiscr a μ s (offspringMean ν)) :
    (offspringMean ν / s ^ a) * derridaRetauxDiscr a μ s (offspringMean ν) ≤
      derridaRetauxDiscr a (derridaRetauxStep a ν μ) s (offspringMean ν) := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hv_ge : 1 ≤ TauCeti.Probability.pgf id μ s := one_le_pgf_of_one_le hs1 hμ_pow
  have hpgf_div : 1 ≤
      TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
        TauCeti.Probability.pgf id μ s :=
    one_le_pgf_div_of_singleton_zero_eq_zero hν0 hv_ge hν_pow
  have hsum_nn : 0 ≤ ∑ p ∈ Finset.range a,
      (compoundRandomSumMeasure ν μ).real {p} *
        (((a - p : ℕ) : ℝ) * (offspringMean ν - 1) + (a : ℝ) - (a : ℝ) * s ^ (a - p)) /
        s ^ (a - p) := by
    refine Finset.sum_nonneg fun p hp ↦ ?_
    have hcoeff := sub_mul_pow_nonneg_of_le ha hm (Finset.mem_range.mp hp) hs0 hs
    exact div_nonneg (mul_nonneg measureReal_nonneg hcoeff) (pow_nonneg hs0 (a - p))
  have hmain_le :
      (offspringMean ν / s ^ a) * derridaRetauxDiscr a μ s (offspringMean ν) ≤
        (offspringMean ν * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
            (TauCeti.Probability.pgf id μ s * s ^ a)) *
          derridaRetauxDiscr a μ s (offspringMean ν) := by
    refine mul_le_mul_of_nonneg_right ?_ hD
    have hfactor :
        offspringMean ν * TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
            (TauCeti.Probability.pgf id μ s * s ^ a) =
          (offspringMean ν / s ^ a) *
            (TauCeti.Probability.pgf id ν (TauCeti.Probability.pgf id μ s) /
              TauCeti.Probability.pgf id μ s) := by
      ring
    rw [hfactor]
    exact le_mul_of_one_le_right
      (div_nonneg (zero_le_one.trans hm.le) (pow_nonneg hs0 a)) hpgf_div
  have hstep := derridaRetauxDiscr_derridaRetauxStep_ge_add a hν0 hs1 hμ_pow hμ_mul hν_pow hν_mul
  linarith

end OneStepDiscriminant

/-! ### 3. Conditional finite-real and unconditional `EReal` discriminant divergence -/

section DiscriminantDivergence

private lemma one_lt_rpow_one_div_of_one_lt {a : ℕ} (ha : 0 < a) {m : ℝ} (hm : 1 < m) :
    1 < m ^ (1 / (a : ℝ)) :=
  Real.one_lt_rpow hm (one_div_pos.mpr (Nat.cast_pos.mpr ha))

private lemma tendsto_derridaRetauxDiscr_of_integrable_pow_succ {a : ℕ} (ha : 0 < a)
    {μ₀ ν : Measure ℕ} [IsProbabilityMeasure μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hm : 1 < offspringMean ν) {s s' : ℝ}
    (hs : s ∈ Set.Ioo 1 ((offspringMean ν) ^ (1 / (a : ℝ))))
    (hlt : s < s') (hD0s : 0 < derridaRetauxDiscr a μ₀ s (offspringMean ν))
    (hint : ∀ n : ℕ, Integrable (fun k : ℕ ↦ s' ^ k) (derridaRetauxLaw a μ₀ ν (n + 1))) :
    Tendsto (fun n : ℕ ↦ derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν n) s (offspringMean ν))
      atTop atTop := by
  have hs1 : 1 ≤ s := hs.1.le
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hm_pos : 0 < offspringMean ν := zero_lt_one.trans hm
  have hs_pow : s ^ a < offspringMean ν := by
    calc
      s ^ a = s ^ (a : ℝ) := (Real.rpow_natCast s a).symm
      _ < ((offspringMean ν) ^ (1 / (a : ℝ))) ^ (a : ℝ) := Real.rpow_lt_rpow hs0 hs.2 ha_pos
      _ = offspringMean ν := by
          rw [← Real.rpow_mul hm_pos.le, one_div_mul_cancel ha_pos.ne', Real.rpow_one]
  let r : ℝ := offspringMean ν / s ^ a
  have hr : 1 < r := (one_lt_div (pow_pos (zero_lt_one.trans hs.1) a)).mpr hs_pow
  have hgeom : ∀ n : ℕ,
      r ^ n * derridaRetauxDiscr a μ₀ s (offspringMean ν) ≤
        derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν n) s (offspringMean ν) := by
    intro n
    induction n with
    | zero =>
      rw [derridaRetauxLaw_zero, pow_zero, one_mul]
    | succ n ih =>
      let μn : Measure ℕ := derridaRetauxLaw a μ₀ ν n
      have hstep_s' : Integrable (fun k : ℕ ↦ s' ^ k) (derridaRetauxStep a ν μn) := by
        simpa only [derridaRetauxLaw_succ] using hint n
      have hstep_s : Integrable (fun k : ℕ ↦ s ^ k) (derridaRetauxStep a ν μn) :=
        integrable_pow_of_le hs0 hlt.le hstep_s'
      have hμ_pow : Integrable (fun k : ℕ ↦ s ^ k) μn :=
        integrable_pow_of_integrable_pow_derridaRetauxStep hν0 hs1 hstep_s
      have hμ_mul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μn :=
        integrable_mul_pow_of_lt_of_integrable_pow_derridaRetauxStep hν0 hs1 hlt hstep_s'
      have hν_pow : Integrable (fun m : ℕ ↦ (TauCeti.Probability.pgf id μn s) ^ m) ν :=
        integrable_pow_pgf_of_integrable_pow_derridaRetauxStep hν0 hs1 hstep_s
      have hν_mul : Integrable (fun m : ℕ ↦ (m : ℝ) * (TauCeti.Probability.pgf id μn s) ^ m) ν :=
        integrable_mul_pow_pgf_of_integrable_pow_derridaRetauxStep hν0 hs1 hlt hstep_s'
      have hDn_nn : 0 ≤ derridaRetauxDiscr a μn s (offspringMean ν) :=
        (mul_nonneg (pow_nonneg (zero_le_one.trans hr.le) n) hD0s.le).trans ih
      have hstep_le := div_pow_mul_derridaRetauxDiscr_le ha hν0 hm hs1 hs.2.le
        hμ_pow hμ_mul hν_pow hν_mul hDn_nn
      rw [derridaRetauxLaw_succ, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hr.le)).trans hstep_le
  have htend_geom : Tendsto
      (fun n : ℕ ↦ r ^ n * derridaRetauxDiscr a μ₀ s (offspringMean ν)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt hr).atTop_mul_const hD0s
  exact tendsto_atTop_mono hgeom htend_geom

/-- Conditional finite-real divergence of `Papers.arxiv_2502_02535.derridaRetauxDiscr`: if $a >
0$,
$\mu_0$ and $\nu$ have finite first moments, $\nu(\{0\}) = 0$, $\nu_{\mathbb{R}}((1, \infty)) > 0$,
$Q = 0$, and $D_0((\mathbb{E}[N])^{1/a}, \mathbb{E}[N]) > 0$, then there exists
$s \in (1, (\mathbb{E}[N])^{1/a})$ such that $D_n(s, \mathbb{E}[N]) \to +\infty$. -/
theorem tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero (a : ℕ) (ha : 0 < a)
    (μ₀ ν : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hQ : derridaRetauxFreeEnergy a μ₀ ν = 0)
    (hD0 : 0 < derridaRetauxDiscr a μ₀ ((offspringMean ν) ^ (1 / (a : ℝ))) (offspringMean ν)) :
    ∃ s ∈ Set.Ioo 1 ((offspringMean ν) ^ (1 / (a : ℝ))),
      Tendsto
        (fun n : ℕ ↦ derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν n) s (offspringMean ν))
        atTop atTop := by
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  let s₀ : ℝ := (offspringMean ν) ^ (1 / (a : ℝ))
  have hs0 : 1 < s₀ := one_lt_rpow_one_div_of_one_lt ha hm
  have hmul₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ₀ :=
    integrable_mul_pow_of_derridaRetauxDiscr_pos hs0.le hm hD0
  obtain ⟨s, hs, hD0s⟩ := exists_lt_pos_derridaRetauxDiscr_of_pos hs0 hmul₀ hD0
  let s' : ℝ := (s + s₀) / 2
  have hss' : s < s' := by dsimp [s']; linarith [hs.2]
  have hs'0 : s' < s₀ := by dsimp [s']; linarith [hs.2]
  have hs'1 : 1 ≤ s' := hs.1.le.trans hss'.le
  have hint : ∀ n : ℕ, Integrable (fun k : ℕ ↦ s' ^ k) (derridaRetauxLaw a μ₀ ν (n + 1)) :=
    fun n ↦ integrable_pow_of_integrable_mul_pow hs'1
      (integrable_mul_pow_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero
        a ha μ₀ ν hν0 hν1 hQ (zero_lt_one.trans_le hs'1) hs'0 (n + 1))
  exact ⟨s, hs, tendsto_derridaRetauxDiscr_of_integrable_pow_succ ha hν0 hm hs hss' hD0s hint⟩

/-- Conditional first-moment divergence under $Q = 0$: if $a > 0$, $\mu_0$ and $\nu$ have finite
first moments, $\nu(\{0\}) = 0$, $\nu_{\mathbb{R}}((1, \infty)) > 0$, $Q = 0$, and
$D_0((\mathbb{E}[N])^{1/a}, \mathbb{E}[N]) > 0$, then there exists
$s \in (1, (\mathbb{E}[N])^{1/a})$ such that $\mathbb{E}[X_n s^{X_n}] \to +\infty$. -/
theorem tendsto_pgfFirstMoment_of_derridaRetauxFreeEnergy_eq_zero (a : ℕ) (ha : 0 < a)
    (μ₀ ν : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hQ : derridaRetauxFreeEnergy a μ₀ ν = 0)
    (hD0 : 0 < derridaRetauxDiscr a μ₀ ((offspringMean ν) ^ (1 / (a : ℝ))) (offspringMean ν)) :
    ∃ s ∈ Set.Ioo 1 ((offspringMean ν) ^ (1 / (a : ℝ))),
      Tendsto (fun n : ℕ ↦ pgfFirstMoment s (derridaRetauxLaw a μ₀ ν n)) atTop atTop := by
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  have hm1_pos : 0 < offspringMean ν - 1 := sub_pos.mpr hm
  obtain ⟨s, hs, htend⟩ :=
    tendsto_derridaRetauxDiscr_of_derridaRetauxFreeEnergy_eq_zero a ha μ₀ ν hν0 hν1 hQ hD0
  refine ⟨s, hs, ?_⟩
  have hle : ∀ n : ℕ,
      derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν n) s (offspringMean ν) /
          (offspringMean ν - 1) ≤
        pgfFirstMoment s (derridaRetauxLaw a μ₀ ν n) := fun n ↦ by
    rw [div_le_iff₀' hm1_pos, derridaRetauxDiscr_def]
    have hpgf_nn : 0 ≤ TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s := by
      rw [TauCeti.Probability.pgf_def]
      exact integral_nonneg fun k ↦ pow_nonneg (zero_le_one.trans hs.1.le) (id k)
    have ha_nn : 0 ≤ (a : ℝ) * TauCeti.Probability.pgf id (derridaRetauxLaw a μ₀ ν n) s :=
      mul_nonneg (Nat.cast_nonneg a) hpgf_nn
    linarith
  exact tendsto_atTop_mono hle (htend.atTop_div_const hm1_pos)

/-- Positive part of the pointwise Derrida–Retaux discriminant integrand
$((m - 1) k s^k - a s^k)^+$ at $k \in \mathbb{N}$. -/
def derridaRetauxDiscrPosPart (a : ℕ) (s m : ℝ) (k : ℕ) : ℝ :=
  max ((m - 1) * ((k : ℝ) * s ^ k) - (a : ℝ) * s ^ k) 0

/-- Definitional unfolding of `Papers.arxiv_2502_02535.derridaRetauxDiscrPosPart`. -/
theorem derridaRetauxDiscrPosPart_def (a : ℕ) (s m : ℝ) (k : ℕ) :
    derridaRetauxDiscrPosPart a s m k =
      max ((m - 1) * ((k : ℝ) * s ^ k) - (a : ℝ) * s ^ k) 0 := rfl

@[simp, grind =]
theorem derridaRetauxDiscrPosPart_zero_right (a : ℕ) (s m : ℝ) :
    derridaRetauxDiscrPosPart a s m 0 = 0 := by
  rw [derridaRetauxDiscrPosPart_def]
  simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one, zero_sub]
  exact max_eq_right (neg_nonpos.mpr (Nat.cast_nonneg a))

/-- Negative part of the pointwise Derrida–Retaux discriminant integrand
$(a s^k - (m - 1) k s^k)^+$ at $k \in \mathbb{N}$. -/
def derridaRetauxDiscrNegPart (a : ℕ) (s m : ℝ) (k : ℕ) : ℝ :=
  max ((a : ℝ) * s ^ k - (m - 1) * ((k : ℝ) * s ^ k)) 0

/-- Definitional unfolding of `Papers.arxiv_2502_02535.derridaRetauxDiscrNegPart`. -/
theorem derridaRetauxDiscrNegPart_def (a : ℕ) (s m : ℝ) (k : ℕ) :
    derridaRetauxDiscrNegPart a s m k =
      max ((a : ℝ) * s ^ k - (m - 1) * ((k : ℝ) * s ^ k)) 0 := rfl

@[simp, grind =]
theorem derridaRetauxDiscrNegPart_zero_right (a : ℕ) (s m : ℝ) :
    derridaRetauxDiscrNegPart a s m 0 = a := by
  rw [derridaRetauxDiscrNegPart_def]
  simp only [Nat.cast_zero, mul_zero, pow_zero, mul_one, sub_zero]
  exact max_eq_left (Nat.cast_nonneg a)

/-- Extended-real Derrida–Retaux discriminant defined as the difference of lower Lebesgue integrals
of `Papers.arxiv_2502_02535.derridaRetauxDiscrPosPart` and
`Papers.arxiv_2502_02535.derridaRetauxDiscrNegPart`. -/
def derridaRetauxDiscrEReal (a : ℕ) (μ : Measure ℕ) (s m : ℝ) : EReal :=
  ((∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrPosPart a s m k) ∂μ : ℝ≥0∞) : EReal) -
    ((∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrNegPart a s m k) ∂μ : ℝ≥0∞) : EReal)

/-- Definitional unfolding of `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal`. -/
theorem derridaRetauxDiscrEReal_def (a : ℕ) (μ : Measure ℕ) (s m : ℝ) :
    derridaRetauxDiscrEReal a μ s m =
      ((∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrPosPart a s m k) ∂μ : ℝ≥0∞) : EReal) -
        ((∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrNegPart a s m k) ∂μ : ℝ≥0∞) : EReal) := rfl

@[simp, grind =]
theorem derridaRetauxDiscrEReal_zero_measure (a : ℕ) (s m : ℝ) :
    derridaRetauxDiscrEReal a 0 s m = 0 := by
  simp [derridaRetauxDiscrEReal_def]

/-- Whenever $k \mapsto s^k$ and $k \mapsto k s^k$ are $\mu$-integrable,
`Papers.arxiv_2502_02535.derridaRetauxDiscrEReal` coincides with the real coercion of
`Papers.arxiv_2502_02535.derridaRetauxDiscr`. -/
theorem derridaRetauxDiscrEReal_eq_coe (a : ℕ) {μ : Measure ℕ} {s m : ℝ}
    (hpow : Integrable (fun k : ℕ ↦ s ^ k) μ)
    (hmul : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) μ) :
    derridaRetauxDiscrEReal a μ s m = (derridaRetauxDiscr a μ s m : EReal) := by
  let f : ℕ → ℝ := fun k ↦ (m - 1) * ((k : ℝ) * s ^ k) - (a : ℝ) * s ^ k
  have hf : Integrable f μ := (hmul.const_mul (m - 1)).sub (hpow.const_mul (a : ℝ))
  have hpos_ofReal : ∀ k : ℕ,
      ENNReal.ofReal (derridaRetauxDiscrPosPart a s m k) = ENNReal.ofReal (f k) := fun k ↦ by
    rw [derridaRetauxDiscrPosPart_def]
    rcases le_total 0 (f k) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h]
  have hneg_ofReal : ∀ k : ℕ,
      ENNReal.ofReal (derridaRetauxDiscrNegPart a s m k) = ENNReal.ofReal (-f k) := fun k ↦ by
    rw [derridaRetauxDiscrNegPart_def]
    have hneg : (a : ℝ) * s ^ k - (m - 1) * ((k : ℝ) * s ^ k) = -f k := by dsimp [f]; ring
    rw [hneg]
    rcases le_total 0 (-f k) with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_eq_zero.mpr h]
  have hfi : ∫⁻ k : ℕ, ‖f k‖ₑ ∂μ < ⊤ := hasFiniteIntegral_iff_eNorm.mp hf.hasFiniteIntegral
  have hpos_lt : ∫⁻ k : ℕ, ENNReal.ofReal (f k) ∂μ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun k ↦ ?_) hfi
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (le_abs_self (f k))
  have hneg_lt : ∫⁻ k : ℕ, ENNReal.ofReal (-f k) ∂μ < ⊤ := by
    refine lt_of_le_of_lt (lintegral_mono fun k ↦ ?_) hfi
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (neg_le_abs (f k))
  have hint_eq : ∫ k : ℕ, f k ∂μ = derridaRetauxDiscr a μ s m := by
    dsimp [f]
    rw [integral_sub (hmul.const_mul (m - 1)) (hpow.const_mul (a : ℝ)),
      integral_const_mul, integral_const_mul, ← pgfFirstMoment_def,
      derridaRetauxDiscr_def, TauCeti.Probability.pgf_def]
    simp only [id_eq]
  rw [derridaRetauxDiscrEReal_def]
  simp_rw [hpos_ofReal, hneg_ofReal]
  rw [← EReal.coe_ennreal_toReal hpos_lt.ne, ← EReal.coe_ennreal_toReal hneg_lt.ne,
    ← EReal.coe_sub, ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, hint_eq]

/-- For a finite measure $\mu$ on $\mathbb{N}$ with $s > 1$ and $m > 1$, if $k \mapsto s^k$ is not
$\mu$-integrable, then `Papers.arxiv_2502_02535.derridaRetauxDiscrEReal` equals $\top$. -/
theorem derridaRetauxDiscrEReal_eq_top_of_not_integrable_pow (a : ℕ) {μ : Measure ℕ}
    [IsFiniteMeasure μ] {s m : ℝ} (hs : 1 < s) (hm : 1 < m)
    (hnot : ¬ Integrable (fun k : ℕ ↦ s ^ k) μ) :
    derridaRetauxDiscrEReal a μ s m = ⊤ := by
  have hs0 : 0 ≤ s := zero_le_one.trans hs.le
  have hm1_pos : 0 < m - 1 := sub_pos.mpr hm
  let K : ℕ := Nat.floor ((a : ℝ) / (m - 1)) + 1
  have hneg_bound : ∀ k : ℕ, derridaRetauxDiscrNegPart a s m k ≤ (a : ℝ) * s ^ K := fun k ↦ by
    rw [derridaRetauxDiscrNegPart_def]
    refine max_le ?_ (mul_nonneg (Nat.cast_nonneg a) (pow_nonneg hs0 K))
    rcases le_or_gt K k with hKk | hkK
    · have hdiv_lt : (a : ℝ) / (m - 1) < (k : ℝ) :=
        (Nat.lt_floor_add_one ((a : ℝ) / (m - 1))).trans_le (by exact_mod_cast hKk)
      have ha_lt : (a : ℝ) < (m - 1) * (k : ℝ) := (div_lt_iff₀' hm1_pos).mp hdiv_lt
      have hmul_le : (a : ℝ) * s ^ k ≤ (m - 1) * ((k : ℝ) * s ^ k) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right ha_lt.le (pow_nonneg hs0 k)
      linarith [mul_nonneg (Nat.cast_nonneg a) (pow_nonneg hs0 K)]
    · have hpow_le : (a : ℝ) * s ^ k ≤ (a : ℝ) * s ^ K :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.le hkK.le) (Nat.cast_nonneg a)
      have hsub_nn : 0 ≤ (m - 1) * ((k : ℝ) * s ^ k) :=
        mul_nonneg hm1_pos.le (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hs0 k))
      linarith
  have hneg_lt_top :
      ∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrNegPart a s m k) ∂μ < ⊤ := by
    calc
      ∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrNegPart a s m k) ∂μ
          ≤ ∫⁻ _ : ℕ, ENNReal.ofReal ((a : ℝ) * s ^ K) ∂μ :=
            lintegral_mono fun k ↦ ENNReal.ofReal_le_ofReal (hneg_bound k)
      _ = ENNReal.ofReal ((a : ℝ) * s ^ K) * μ Set.univ := lintegral_const _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ)
  have hpos_eq_top :
      ∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrPosPart a s m k) ∂μ = ⊤ := by
    by_contra hne_top
    have hpos_lt : ∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrPosPart a s m k) ∂μ < ⊤ :=
      lt_top_iff_ne_top.mpr hne_top
    let L : ℕ := Nat.floor (((a : ℝ) + 1) / (m - 1)) + 1
    have hpow_le : ∀ k : ℕ, s ^ k ≤ s ^ L + derridaRetauxDiscrPosPart a s m k := fun k ↦ by
      rcases le_or_gt L k with hLk | hkL
      · have hdiv_lt : ((a : ℝ) + 1) / (m - 1) < (k : ℝ) :=
          (Nat.lt_floor_add_one (((a : ℝ) + 1) / (m - 1))).trans_le
            ((Nat.cast_add_one _).symm.trans_le (Nat.cast_le.mpr hLk))
        have ha1_lt : (a : ℝ) + 1 < (m - 1) * (k : ℝ) := (div_lt_iff₀' hm1_pos).mp hdiv_lt
        have h1_le : 1 ≤ (m - 1) * (k : ℝ) - (a : ℝ) := by linarith
        have hsk_le : s ^ k ≤ (m - 1) * ((k : ℝ) * s ^ k) - (a : ℝ) * s ^ k := by
          calc
            s ^ k = 1 * s ^ k := (one_mul _).symm
            _ ≤ ((m - 1) * (k : ℝ) - (a : ℝ)) * s ^ k :=
                mul_le_mul_of_nonneg_right h1_le (pow_nonneg hs0 k)
            _ = (m - 1) * ((k : ℝ) * s ^ k) - (a : ℝ) * s ^ k := by ring
        rw [derridaRetauxDiscrPosPart_def]
        exact le_add_of_nonneg_of_le (pow_nonneg hs0 L) (hsk_le.trans (le_max_left _ 0))
      · have hpos_nn : 0 ≤ derridaRetauxDiscrPosPart a s m k := by
          rw [derridaRetauxDiscrPosPart_def]
          exact le_max_right _ 0
        exact le_add_of_le_of_nonneg (pow_le_pow_right₀ hs.le hkL.le) hpos_nn
    have hint : Integrable (fun k : ℕ ↦ s ^ k) μ := by
      refine ⟨(measurable_of_countable _).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have heq : ∀ k : ℕ, ‖s ^ k‖ₑ = ENNReal.ofReal (s ^ k) := fun k ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (pow_nonneg hs0 k)]
      simp_rw [heq]
      have hpos_nn : ∀ k : ℕ, 0 ≤ derridaRetauxDiscrPosPart a s m k := fun k ↦ by
        rw [derridaRetauxDiscrPosPart_def]
        exact le_max_right _ 0
      calc
        ∫⁻ k : ℕ, ENNReal.ofReal (s ^ k) ∂μ
            ≤ ∫⁻ k : ℕ, (ENNReal.ofReal (s ^ L) +
                ENNReal.ofReal (derridaRetauxDiscrPosPart a s m k)) ∂μ := by
              refine lintegral_mono fun k ↦ ?_
              rw [← ENNReal.ofReal_add (pow_nonneg hs0 L) (hpos_nn k)]
              exact ENNReal.ofReal_le_ofReal (hpow_le k)
        _ = (∫⁻ _ : ℕ, ENNReal.ofReal (s ^ L) ∂μ) +
              ∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrPosPart a s m k) ∂μ :=
              lintegral_add_left measurable_const _
        _ = ENNReal.ofReal (s ^ L) * μ Set.univ +
              ∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrPosPart a s m k) ∂μ := by
              rw [lintegral_const]
        _ < ⊤ := ENNReal.add_lt_top.mpr
              ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ Set.univ), hpos_lt⟩
    exact hnot hint
  have hneg_ne_top :
      (((∫⁻ k : ℕ, ENNReal.ofReal (derridaRetauxDiscrNegPart a s m k) ∂μ : ℝ≥0∞) : EReal)) ≠ ⊤ := by
    rw [← EReal.coe_ennreal_toReal hneg_lt_top.ne]
    exact EReal.coe_ne_top _
  rw [derridaRetauxDiscrEReal_def, hpos_eq_top, EReal.coe_ennreal_top, EReal.top_sub hneg_ne_top]

/-- Unconditional extended-real discriminant divergence: if $a > 0$, $\mu_0$ and $\nu$ have finite
first moments, $\nu(\{0\}) = 0$, $\nu_{\mathbb{R}}((1, \infty)) > 0$, and
$D_0((\mathbb{E}[N])^{1/a}, \mathbb{E}[N]) > 0$ (without assuming $N$ is bounded or $Q = 0$),
there exists $s \in (1, (\mathbb{E}[N])^{1/a})$ such that
`Papers.arxiv_2502_02535.derridaRetauxDiscrEReal` at step $n$ tends to $\top$. -/
theorem tendsto_derridaRetauxDiscrEReal (a : ℕ) (ha : 0 < a) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hD0 : 0 < derridaRetauxDiscr a μ₀ ((offspringMean ν) ^ (1 / (a : ℝ))) (offspringMean ν)) :
    ∃ s ∈ Set.Ioo 1 ((offspringMean ν) ^ (1 / (a : ℝ))),
      Tendsto
        (fun n : ℕ ↦ derridaRetauxDiscrEReal a (derridaRetauxLaw a μ₀ ν n) s (offspringMean ν))
        atTop (𝓝 ⊤) := by
  have hm : 1 < offspringMean ν := one_lt_offspringMean_of_singleton_zero_eq_zero hν0 hν1
  let s₀ : ℝ := (offspringMean ν) ^ (1 / (a : ℝ))
  have hs0 : 1 < s₀ := one_lt_rpow_one_div_of_one_lt ha hm
  have hmul₀ : Integrable (fun k : ℕ ↦ (k : ℝ) * s₀ ^ k) μ₀ :=
    integrable_mul_pow_of_derridaRetauxDiscr_pos hs0.le hm hD0
  obtain ⟨s, hs, hD0s⟩ := exists_lt_pos_derridaRetauxDiscr_of_pos hs0 hmul₀ hD0
  let s' : ℝ := (s + s₀) / 2
  have hss' : s < s' := by dsimp [s']; linarith [hs.2]
  have hs'0 : s' < s₀ := by dsimp [s']; linarith [hs.2]
  have hs'_mem : s' ∈ Set.Ioo 1 s₀ := ⟨hs.1.trans hss', hs'0⟩
  by_cases hall : ∀ n : ℕ, Integrable (fun k : ℕ ↦ s' ^ k) (derridaRetauxLaw a μ₀ ν n)
  · refine ⟨s, hs, ?_⟩
    have htend_real := tendsto_derridaRetauxDiscr_of_integrable_pow_succ ha hν0 hm hs hss' hD0s
      fun n ↦ hall (n + 1)
    have hcoe_eq : (fun n : ℕ ↦
          derridaRetauxDiscrEReal a (derridaRetauxLaw a μ₀ ν n) s (offspringMean ν)) =
        fun n : ℕ ↦
          (derridaRetauxDiscr a (derridaRetauxLaw a μ₀ ν n) s (offspringMean ν) : EReal) := by
      funext n
      have hpow_n : Integrable (fun k : ℕ ↦ s ^ k) (derridaRetauxLaw a μ₀ ν n) :=
        integrable_pow_of_le (zero_le_one.trans hs.1.le) hss'.le (hall n)
      have hmul_n : Integrable (fun k : ℕ ↦ (k : ℝ) * s ^ k) (derridaRetauxLaw a μ₀ ν n) :=
        integrable_mul_pow_of_lt_of_integrable_pow (zero_le_one.trans hs.1.le) hss' (hall n)
      exact derridaRetauxDiscrEReal_eq_coe a hpow_n hmul_n
    rw [hcoe_eq]
    exact EReal.tendsto_coe_atTop.comp htend_real
  · push Not at hall
    obtain ⟨n₁, hn₁⟩ := hall
    refine ⟨s', hs'_mem, ?_⟩
    have hnot_ge : ∀ k : ℕ,
        ¬ Integrable (fun j : ℕ ↦ s' ^ j) (derridaRetauxLaw a μ₀ ν (n₁ + k)) := by
      intro k
      induction k with
      | zero => simpa using hn₁
      | succ k ih =>
        intro hsucc
        rw [Nat.add_succ, derridaRetauxLaw_succ] at hsucc
        exact ih (integrable_pow_of_integrable_pow_derridaRetauxStep hν0 hs'_mem.1.le hsucc)
    have hev : (fun _ : ℕ ↦ (⊤ : EReal)) =ᶠ[atTop]
        fun n : ℕ ↦ derridaRetauxDiscrEReal a (derridaRetauxLaw a μ₀ ν n) s' (offspringMean ν) := by
      filter_upwards [eventually_ge_atTop n₁] with n hn
      have hnot_n : ¬ Integrable (fun j : ℕ ↦ s' ^ j) (derridaRetauxLaw a μ₀ ν n) := by
        have hk := hnot_ge (n - n₁)
        rwa [Nat.add_sub_of_le hn] at hk
      exact (derridaRetauxDiscrEReal_eq_top_of_not_integrable_pow a hs'_mem.1 hm hnot_n).symm
    exact tendsto_const_nhds.congr' hev

end DiscriminantDivergence

/-! ### 4. Supercriticality main theorems and intended-domain benchmark -/

section MainTheorems

/-- Supercriticality criterion for the Derrida–Retaux model with a random number of terms: if
$a > 0$, $\mu_0$ and $\nu$ have finite first moments, $\nu(\{0\}) = 0$,
$\nu_{\mathbb{R}}((1, \infty)) > 0$, and $D_0((\mathbb{E}[N])^{1/a}, \mathbb{E}[N]) > 0$, then
the free energy satisfies $Q > 0$. -/
theorem derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos (a : ℕ) (ha : 0 < a)
    (μ₀ ν : Measure ℕ) [HasFiniteOffspringMean μ₀] [HasFiniteOffspringMean ν]
    (hν0 : ν {0} = 0) (hν1 : 0 < ν.real (Set.Ioi 1))
    (hD0 : 0 < derridaRetauxDiscr a μ₀ ((offspringMean ν) ^ (1 / (a : ℝ))) (offspringMean ν)) :
    0 < derridaRetauxFreeEnergy a μ₀ ν := by
  by_contra hnot
  have hQ : derridaRetauxFreeEnergy a μ₀ ν = 0 :=
    le_antisymm (not_lt.mp hnot) (derridaRetauxFreeEnergy_nonneg a μ₀ ν)
  obtain ⟨s, hs, htend⟩ :=
    tendsto_pgfFirstMoment_of_derridaRetauxFreeEnergy_eq_zero a ha μ₀ ν hν0 hν1 hQ hD0
  obtain ⟨C, hC⟩ :=
    bddAbove_pgfFirstMoment_derridaRetauxLaw_of_derridaRetauxFreeEnergy_eq_zero
      a ha μ₀ ν hν0 hν1 hQ (zero_lt_one.trans hs.1) hs.2
  obtain ⟨n, hn⟩ := (tendsto_atTop.mp htend (C + 1)).exists
  have hle : pgfFirstMoment s (derridaRetauxLaw a μ₀ ν n) ≤ C := hC ⟨n, rfl⟩
  linarith

/-- Supercriticality criterion for a deterministic summand count $\nu = \delta_{m_0}$ with
$m_0 > 1$ and $a > 0$: if $D_0(m_0^{1/a}, m_0) > 0$, then $Q > 0$. -/
theorem derridaRetauxFreeEnergy_pos_of_dirac_of_derridaRetauxDiscr_pos (a m₀ : ℕ) (ha : 0 < a)
    (hm0 : 1 < m₀) (μ₀ : Measure ℕ) [HasFiniteOffspringMean μ₀]
    (hD0 : 0 < derridaRetauxDiscr a μ₀ ((m₀ : ℝ) ^ (1 / (a : ℝ))) (m₀ : ℝ)) :
    0 < derridaRetauxFreeEnergy a μ₀ (Measure.dirac m₀) := by
  have hdirac0 : (Measure.dirac m₀) {0} = 0 := by
    have hne : m₀ ≠ 0 := (zero_lt_one.trans hm0).ne'
    simp [Measure.dirac_apply' _ (measurableSet_singleton 0), hne]
  have hdirac1 : 0 < (Measure.dirac m₀).real (Set.Ioi 1) := by
    have hmem : m₀ ∈ Set.Ioi 1 := hm0
    simp [Measure.real, Measure.dirac_apply' _ measurableSet_Ioi, hmem]
  have hD0' : 0 < derridaRetauxDiscr a μ₀
      ((offspringMean (Measure.dirac m₀)) ^ (1 / (a : ℝ)))
      (offspringMean (Measure.dirac m₀)) := by
    rwa [offspringMean_dirac]
  exact derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos a ha μ₀ (Measure.dirac m₀)
    hdirac0 hdirac1 hD0'

/-- Supercriticality criterion for any probability law $\nu$ concentrated on a fixed count
$m_0 > 1$ ($\nu(\{m_0\}) = 1$) with $a > 0$: if $D_0(m_0^{1/a}, m_0) > 0$, then $Q > 0$. -/
theorem derridaRetauxFreeEnergy_pos_of_singleton_eq_one_of_derridaRetauxDiscr_pos
    (a m₀ : ℕ) (ha : 0 < a) (hm0 : 1 < m₀) (μ₀ ν : Measure ℕ)
    [HasFiniteOffspringMean μ₀] [IsProbabilityMeasure ν] (hν : ν {m₀} = 1)
    (hD0 : 0 < derridaRetauxDiscr a μ₀ ((m₀ : ℝ) ^ (1 / (a : ℝ))) (m₀ : ℝ)) :
    0 < derridaRetauxFreeEnergy a μ₀ ν := by
  have hcompl : ν ({m₀} : Set ℕ)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton m₀)).mpr hν
  have hdirac : ν = Measure.dirac m₀ := by
    rw [Measure.ext_iff_singleton]
    intro k
    by_cases hk : k = m₀
    · subst hk
      simp [hν]
    · have hk0 : ν {k} = 0 := measure_mono_null (Set.singleton_subset_iff.mpr hk) hcompl
      simp [hk0, hk]
  rw [hdirac]
  exact derridaRetauxFreeEnergy_pos_of_dirac_of_derridaRetauxDiscr_pos a m₀ ha hm0 μ₀ hD0

/-- Concrete intended-domain supercriticality witness: for tax $a = 1$, non-constant initial law
$\mu_0 = \frac{1}{8}\delta_0 + \frac{7}{8}\delta_2$, and genuinely random summand count law
$\nu = \frac{1}{4}\delta_1 + \frac{3}{4}\delta_2$ ($\mathbb{E}[N] = 7/4$), the free energy is
strictly positive ($Q > 0$). -/
theorem derridaRetauxFreeEnergy_pos_binaryOffspringMeasure :
    0 < derridaRetauxFreeEnergy 1
      (binaryOffspringMeasure (1 / 8) 0 (7 / 8))
      (binaryOffspringMeasure 0 (1 / 4) (3 / 4)) := by
  let μ₀ : Measure ℕ := binaryOffspringMeasure (1 / 8) 0 (7 / 8)
  let ν : Measure ℕ := binaryOffspringMeasure 0 (1 / 4) (3 / 4)
  have hμ₀ : HasFiniteOffspringMean μ₀ :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hν : HasFiniteOffspringMean ν :=
    hasFiniteOffspringMean_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)
      (by norm_num)
  have hν0 : ν {0} = 0 := by
    simp [ν]
  have hν1 : 0 < ν.real (Set.Ioi 1) := by
    have h2 : ({2} : Set ℕ) ⊆ Set.Ioi 1 := Set.singleton_subset_iff.mpr (by decide)
    have hsing : ν.real {2} = 3 / 4 := by
      simp [ν, Measure.real, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    have hle : ν.real {2} ≤ ν.real (Set.Ioi 1) :=
      measureReal_mono h2 (measure_ne_top ν (Set.Ioi 1))
    linarith
  have hm_eq : offspringMean ν = 7 / 4 := by
    rw [offspringMean_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  have hmom_eq : pgfFirstMoment (7 / 4 : ℝ) μ₀ = (7 / 8 : ℝ) * (2 * (7 / 4 : ℝ) ^ 2) := by
    rw [pgfFirstMoment_def]
    dsimp only [μ₀]
    rw [binaryOffspringMeasure_def]
    have hi0 : Integrable (fun k : ℕ ↦ (k : ℝ) * (7 / 4 : ℝ) ^ k)
        (ENNReal.ofReal (1 / 8) • Measure.dirac 0) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hi1 : Integrable (fun k : ℕ ↦ (k : ℝ) * (7 / 4 : ℝ) ^ k)
        (ENNReal.ofReal 0 • Measure.dirac 1) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    have hi2 : Integrable (fun k : ℕ ↦ (k : ℝ) * (7 / 4 : ℝ) ^ k)
        (ENNReal.ofReal (7 / 8) • Measure.dirac 2) :=
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    rw [integral_add_measure (hi0.add_measure hi1) hi2, integral_add_measure hi0 hi1]
    simp [integral_smul_measure, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 7 / 8)]
  have hD0 :
      0 < derridaRetauxDiscr 1 μ₀ ((offspringMean ν) ^ (1 / ((1 : ℕ) : ℝ))) (offspringMean ν) := by
    rw [hm_eq]
    have hrpow : (7 / 4 : ℝ) ^ (1 / ((1 : ℕ) : ℝ)) = 7 / 4 := by simp
    rw [hrpow, derridaRetauxDiscr_def, hmom_eq]
    dsimp only [μ₀]
    rw [pgf_binaryOffspringMeasure (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  exact derridaRetauxFreeEnergy_pos_of_derridaRetauxDiscr_pos 1 Nat.one_pos μ₀ ν hν0 hν1 hD0

end MainTheorems

end Papers.arxiv_2502_02535
