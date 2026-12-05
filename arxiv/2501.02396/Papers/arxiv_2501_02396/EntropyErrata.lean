module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Kabanov, Mikhail A. Sonin, "On the
   entropy minimal martingale measure in the exponential Ornstein-Uhlenbeck stochastic
   volatility model", arXiv:2501.02396, https://arxiv.org/abs/2501.02396. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_02396.Defs
public import Papers.arxiv_2501_02396.EntropyBasics
public import Papers.arxiv_2501_02396.GeneralEntropy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Section 4 Errata Counterexamples for `arXiv:2501.02396v1`

This module formalizes standard-Lean-axiom counterexamples for two unconditioned claims in Section 4
of Yuri Kabanov and Mikhail A. Sonin, *"On the entropy-minimal martingale measure in the
exponential Ornstein--Uhlenbeck stochastic volatility model"* (`arXiv:2501.02396v1`,
`Sonin_03.01.2025.tex`):

1. **Line 295 & Lemma 4.1 (`lemma_4_1_log_integrability_counterexample`)**:
   Line 295 claims that for $Z, \tilde{Z} \in \mathcal{Z}_\varphi$, $Z \ln \tilde{Z}$ is integrable,
   and Lemma 4.1 concludes $F'_0 = \mathbb{E}[Z \ln \tilde{Z}] - \mathbb{E}[\varphi(\tilde{Z})]$.
   On $\Omega = \mathbb{N}$ with $P(\{n\}) = 2^{-(n+1)}$, $Z \equiv 1$, and
   $\tilde{Z}(n) = e^{-2^{n+1}}$ for $n \ge 1$ (normalized at $n = 0$), both $Z$ and $\tilde{Z}$ lie
   in $\mathcal{Z}^e \cap \mathcal{Z}_\varphi$, yet $Z \ln \tilde{Z}$ is not $P$-integrable and
   $t \mapsto \mathbb{E}[\varphi(t Z + (1 - t)\tilde{Z})]$ has no finite right-hand derivative at
   $t = 0$.
2. **Lemma 4.4 (`lemma_4_4_equiv_infimum_counterexample`)**:
   Line 345 states that if $\mathcal{Z}$ is closed in $L^0$ and $\widehat{J}^o < \infty$, there
   exists $Z^o \in \mathcal{Z}$ with $J^o = \mathbb{E}[\varphi(Z^o)]$, omitting the condition
   $\mathcal{Z}^e \cap \mathcal{Z}_\varphi \ne \emptyset$. On uniform `Bool` with
   $\mathcal{Z} = \{Z\}$ where $Z(\mathrm{true}) = 2$, $Z(\mathrm{false}) = 0$, $\mathcal{Z}$ is
   closed in convergence in measure and $\mathcal{Z}_\varphi$ is nonempty, yet
   $\mathcal{Z}^e \cap \mathcal{Z}_\varphi = \emptyset$ and $J^o \ne \mathbb{E}[\varphi(Z)]$.

## Main declarations

* `Papers.«arxiv-2501.02396».lemma_4_1_log_integrability_counterexample`
* `Papers.«arxiv-2501.02396».lemma_4_4_equiv_infimum_counterexample`
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2501_02396

/-! ### 1. Section 4 (`Sonin_03.01.2025.tex:295` & Lemma 4.1): Unbounded `Z log Z_tilde` -/

private def geomDiracComponent (n : ℕ) : Measure ℕ :=
  ((1 / 2 : ℝ≥0∞) ^ (n + 1)) • Measure.dirac n

private def geomDiracMeasure : Measure ℕ :=
  Measure.sum geomDiracComponent

private lemma geomDiracMeasure_univ : geomDiracMeasure Set.univ = 1 := by
  have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have heq : (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) = fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n := by
    ext n; ring
  have hhas : HasSum (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) 1 := by
    rw [heq]
    convert h0.mul_left (1 / 2 : ℝ)
    norm_num
  have htsum : (∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1)) = 1 := by
    have h1 : (fun n : ℕ ↦ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1))) =
        fun n : ℕ ↦ (1 / 2 : ℝ≥0∞) ^ (n + 1) := by
      ext n
      rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
    rw [← h1, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hhas.summable, hhas.tsum_eq,
      ENNReal.ofReal_one]
  simp only [geomDiracMeasure, Measure.sum_apply _ MeasurableSet.univ, geomDiracComponent,
    smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact htsum

private lemma integrable_geomDiracComponent (f : ℕ → ℝ) (n : ℕ) :
    Integrable f (geomDiracComponent n) := by
  have hc : ((1 / 2 : ℝ≥0∞) ^ (n + 1)) ≠ ⊤ :=
    (ENNReal.pow_lt_top (by simp)).ne
  exact (integrable_dirac (a := n) eNorm_lt_top).smul_measure hc

private lemma integral_geomDiracComponent (f : ℕ → ℝ) (n : ℕ) :
    ∫ x, f x ∂(geomDiracComponent n) = (1 / 2 : ℝ) ^ (n + 1) * f n := by
  have htoReal : ((1 / 2 : ℝ≥0∞) ^ (n + 1)).toReal = (1 / 2 : ℝ) ^ (n + 1) := by
    simp [ENNReal.toReal_pow]
  rw [geomDiracComponent, integral_smul_measure, integral_dirac, smul_eq_mul, htoReal]

private lemma integrable_of_summable_geomDirac {f : ℕ → ℝ}
    (hf : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * |f n|)) :
    Integrable f geomDiracMeasure := by
  refine integrable_sum_measure (fun n ↦ integrable_geomDiracComponent f n) ?_
  simpa [integral_geomDiracComponent, Real.norm_eq_abs] using hf

private lemma integral_eq_tsum_geomDirac {f : ℕ → ℝ} (hf : Integrable f geomDiracMeasure) :
    ∫ n, f n ∂geomDiracMeasure = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * f n := by
  rw [geomDiracMeasure, integral_sum_measure hf]
  simp_rw [integral_geomDiracComponent]

private lemma sum_weighted_le_integral_of_nonneg (s : Finset ℕ) {f : ℕ → ℝ}
    (hf_nn : ∀ n, 0 ≤ f n) (hf_int : Integrable f geomDiracMeasure) :
    ∑ n ∈ s, (1 / 2 : ℝ) ^ (n + 1) * f n ≤ ∫ n, f n ∂geomDiracMeasure := by
  let g : ℕ → ℝ := (s : Set ℕ).indicator f
  have hg_int : Integrable g geomDiracMeasure := hf_int.indicator s.measurableSet
  have hg_eq : ∫ n, g n ∂geomDiracMeasure = ∑ n ∈ s, (1 / 2 : ℝ) ^ (n + 1) * f n := by
    rw [integral_eq_tsum_geomDirac hg_int, tsum_eq_sum (s := s)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [g, hn]
    · intro n hn
      simp [g, hn]
  rw [← hg_eq]
  refine integral_mono hg_int hf_int fun n ↦ ?_
  by_cases hn : n ∈ s
  · simp [g, hn]
  · simp [g, hn, hf_nn n]

private lemma tendsto_sum_range {f : ℕ → ℕ → ℝ} {l : ℕ → ℝ}
    (hf : ∀ k, Tendsto (fun m ↦ f m k) atTop (𝓝 (l k))) (N : ℕ) :
    Tendsto (fun m ↦ ∑ k ∈ Finset.range N, f m k) atTop (𝓝 (∑ k ∈ Finset.range N, l k)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    exact ih.add (hf N)

private noncomputable def ce1ZTilde (n : ℕ) : ℝ :=
  if n = 0 then 2 * (1 - ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)))
  else Real.exp (-(2 : ℝ) ^ (n + 1))

private lemma ce1Tail_summable :
    Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2))) := by
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) := by
    have h0 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2)) = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 := by
      ext k; rw [pow_add]
    rw [heq]
    exact h0.mul_right ((1 / 2 : ℝ) ^ 2)
  refine hgeom.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have hexp : Real.exp (-(2 : ℝ) ^ (k + 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact neg_nonpos.mpr (by positivity)
  exact mul_le_of_le_one_right (by positivity) hexp

private lemma ce1Tail_bounds :
    0 < ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) ∧
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) < 1 / 2 := by
  let a : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2))
  let b : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ (k + 2)
  have hb_sum : Summable b := by
    have h0 := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : b = fun k ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 := by ext k; simp [b, pow_add]
    rw [heq]
    exact h0.mul_right ((1 / 2 : ℝ) ^ 2)
  have hb_val : ∑' k : ℕ, b k = 1 / 2 := by
    have h0 := tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    have heq : b = fun k : ℕ ↦ (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) ^ 2 := by ext k; simp [b, pow_add]
    rw [heq, tsum_mul_right, h0]
    norm_num
  have ha0 : 0 < a 0 := by change 0 < (1 / 2 : ℝ) ^ 2 * Real.exp (-(2 : ℝ) ^ 2); positivity
  have ha_pos : 0 < ∑' k : ℕ, a k := lt_of_lt_of_le ha0 (ce1Tail_summable.le_tsum 0 fun _ _ ↦ by
    change 0 ≤ (1 / 2 : ℝ) ^ _ * Real.exp _; positivity)
  have ha_lt0 : a 0 < b 0 := by
    dsimp only [a, b]
    have hexp : Real.exp (-(2 : ℝ) ^ (0 + 2)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hexp (by positivity)
  have ha_le : ∀ k : ℕ, a (k + 1) ≤ b (k + 1) := fun k ↦ by
    change (1 / 2 : ℝ) ^ (k + 3) * Real.exp (-(2 : ℝ) ^ (k + 3)) ≤ (1 / 2 : ℝ) ^ (k + 3)
    have hexp : Real.exp (-(2 : ℝ) ^ (k + 3)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; exact neg_nonpos.mpr (by positivity)
    exact mul_le_of_le_one_right (by positivity) hexp
  have ha_tail_le : ∑' k : ℕ, a (k + 1) ≤ ∑' k : ℕ, b (k + 1) :=
    (ce1Tail_summable.comp_injective Nat.succ_injective).tsum_le_tsum ha_le
      (hb_sum.comp_injective Nat.succ_injective)
  have ha_lt_hb : ∑' k : ℕ, a k < ∑' k : ℕ, b k := by
    rw [ce1Tail_summable.tsum_eq_zero_add, hb_sum.tsum_eq_zero_add]
    exact add_lt_add_of_lt_of_le ha_lt0 ha_tail_le
  exact ⟨ha_pos, ha_lt_hb.trans_eq hb_val⟩

private lemma ce1ZTilde_pos (n : ℕ) : 0 < ce1ZTilde n := by
  cases n with
  | zero =>
    simp only [ce1ZTilde, ↓reduceIte]
    linarith [ce1Tail_bounds.2]
  | succ k =>
    simp only [ce1ZTilde, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    exact Real.exp_pos _

private lemma add_two_le_two_pow (k : ℕ) : (k : ℝ) + 2 ≤ (2 : ℝ) ^ (k + 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ, pow_succ]
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith

private lemma ce1ZTilde_integrable : Integrable ce1ZTilde geomDiracMeasure := by
  refine integrable_of_summable_geomDirac ?_
  rw [← summable_nat_add_iff 1]
  have heq : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1 + 1) * |ce1ZTilde (k + 1)|) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) := by
    ext k
    simp only [ce1ZTilde, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      abs_of_pos (Real.exp_pos _)]
  rw [heq]
  exact ce1Tail_summable

private lemma ce1ZTilde_integral_eq_one : ∫ n, ce1ZTilde n ∂geomDiracMeasure = 1 := by
  rw [integral_eq_tsum_geomDirac ce1ZTilde_integrable]
  have hsum : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * ce1ZTilde n) := by
    refine Summable.of_norm ?_
    rw [← summable_nat_add_iff 1]
    have heq : (fun k : ℕ ↦ ‖(1 / 2 : ℝ) ^ (k + 1 + 1) * ce1ZTilde (k + 1)‖) =
        fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) := by
      ext k
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (1 / 2) ^ _),
        ce1ZTilde, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        abs_of_pos (Real.exp_pos _)]
    rw [heq]
    exact ce1Tail_summable
  rw [hsum.tsum_eq_zero_add]
  have h0 : (1 / 2 : ℝ) ^ (0 + 1) * ce1ZTilde 0 =
      1 - ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) := by
    simp only [ce1ZTilde, ↓reduceIte, zero_add, pow_one]
    ring
  have htail : (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 1 + 1) * ce1ZTilde (k + 1)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) := by
    ext k
    simp [ce1ZTilde]
  rw [h0, htail]
  ring

private lemma ce1ZTilde_entropy_integrable :
    Integrable (fun n ↦ entropyPhi (ce1ZTilde n)) geomDiracMeasure := by
  refine integrable_of_summable_geomDirac ?_
  rw [← summable_nat_add_iff 1]
  have hgeom : Summable (fun k : ℕ ↦ (Real.exp (-1)) ^ (k + 2)) := by
    have h0 := summable_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))
    have heq : (fun k : ℕ ↦ (Real.exp (-1)) ^ (k + 2)) =
        fun k ↦ (Real.exp (-1)) ^ k * (Real.exp (-1)) ^ 2 := by
      ext k; rw [pow_add]
    rw [heq]
    exact h0.mul_right (Real.exp (-1) ^ 2)
  refine hgeom.of_nonneg_of_le (fun k ↦ by positivity) fun k ↦ ?_
  have hval : (1 / 2 : ℝ) ^ (k + 1 + 1) * |entropyPhi (ce1ZTilde (k + 1))| =
      Real.exp (-(2 : ℝ) ^ (k + 2)) := by
    have hzt : ce1ZTilde (k + 1) = Real.exp (-(2 : ℝ) ^ (k + 2)) := by simp [ce1ZTilde]
    rw [hzt, entropyPhi_apply, Real.log_exp, abs_mul, abs_neg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2)),
      abs_of_pos (Real.exp_pos _)]
    have hpow : (1 / 2 : ℝ) ^ (k + 1 + 1) * (2 : ℝ) ^ (k + 2) = 1 := by
      rw [show k + 1 + 1 = k + 2 by ring, ← mul_pow]; norm_num
    calc (1 / 2 : ℝ) ^ (k + 1 + 1) * (Real.exp (-(2 : ℝ) ^ (k + 2)) * (2 : ℝ) ^ (k + 2))
        = ((1 / 2 : ℝ) ^ (k + 1 + 1) * (2 : ℝ) ^ (k + 2)) * Real.exp (-(2 : ℝ) ^ (k + 2)) := by
          ring
      _ = Real.exp (-(2 : ℝ) ^ (k + 2)) := by rw [hpow, one_mul]
  rw [hval]
  have hle : -(2 : ℝ) ^ (k + 2) ≤ (k + 2 : ℕ) * (-1 : ℝ) := by
    have h1 := add_two_le_two_pow k
    push_cast
    linarith
  calc Real.exp (-(2 : ℝ) ^ (k + 2))
      ≤ Real.exp ((k + 2 : ℕ) * (-1 : ℝ)) := Real.exp_le_exp.mpr hle
    _ = (Real.exp (-1)) ^ (k + 2) := Real.exp_nat_mul (-1) (k + 2)

private lemma ce1_not_integrable_log :
    ¬ Integrable (fun n ↦ (1 : ℝ) * Real.log (ce1ZTilde n)) geomDiracMeasure := by
  intro hint
  have hfin := hint.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_eNorm] at hfin
  have hsum_eq : ∫⁻ n, ‖(1 : ℝ) * Real.log (ce1ZTilde n)‖ₑ ∂geomDiracMeasure =
      ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) * ‖(1 : ℝ) * Real.log (ce1ZTilde n)‖ₑ := by
    rw [geomDiracMeasure, lintegral_sum_measure]
    congr 1 with n
    simp only [geomDiracComponent, lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rw [hsum_eq] at hfin
  obtain ⟨N, hN⟩ := exists_nat_gt (∑' n : ℕ,
    (1 / 2 : ℝ≥0∞) ^ (n + 1) * ‖(1 : ℝ) * Real.log (ce1ZTilde n)‖ₑ).toReal
  have hle : (N : ℝ≥0∞) ≤
      ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) * ‖(1 : ℝ) * Real.log (ce1ZTilde n)‖ₑ := by
    have hterm : ∀ k : ℕ, (1 : ℝ≥0∞) =
        (1 / 2 : ℝ≥0∞) ^ (k + 1 + 1) * ‖(1 : ℝ) * Real.log (ce1ZTilde (k + 1))‖ₑ := fun k ↦ by
      have hzt : ce1ZTilde (k + 1) = Real.exp (-(2 : ℝ) ^ (k + 2)) := by simp [ce1ZTilde]
      rw [hzt, one_mul, Real.log_exp, Real.eNorm_eq_ofReal_abs, abs_neg,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 2))]
      have hpow : ENNReal.ofReal ((2 : ℝ) ^ (k + 2)) = (2 : ℝ≥0∞) ^ (k + 2) := by
        rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
      rw [hpow, show k + 1 + 1 = k + 2 by ring, ← mul_pow, one_div, ENNReal.inv_mul_cancel] <;>
        simp
    calc (N : ℝ≥0∞) = ∑ k ∈ Finset.range N, (1 : ℝ≥0∞) := by simp
      _ = ∑ k ∈ Finset.range N,
            (1 / 2 : ℝ≥0∞) ^ (k + 1 + 1) * ‖(1 : ℝ) * Real.log (ce1ZTilde (k + 1))‖ₑ :=
          Finset.sum_congr rfl fun k _ ↦ hterm k
      _ ≤ ∑ n ∈ Finset.range (N + 1),
            (1 / 2 : ℝ≥0∞) ^ (n + 1) * ‖(1 : ℝ) * Real.log (ce1ZTilde n)‖ₑ := by
          rw [Finset.sum_range_succ']
          exact le_self_add
      _ ≤ ∑' n : ℕ, (1 / 2 : ℝ≥0∞) ^ (n + 1) * ‖(1 : ℝ) * Real.log (ce1ZTilde n)‖ₑ :=
          sum_le_tsum _
  have hN' := ENNReal.toReal_mono hfin.ne hle
  rw [ENNReal.toReal_natCast] at hN'
  linarith

private lemma ce1_not_hasDerivWithinAt
    (Zset : Set (ℕ → ℝ))
    (hZset : IsProbDensitySet geomDiracMeasure Zset)
    (hZ : (fun _ : ℕ ↦ (1 : ℝ)) ∈ finiteEntropyDensitySet geomDiracMeasure Zset)
    (hZt : ce1ZTilde ∈ finiteEntropyDensitySet geomDiracMeasure Zset)
    (L : ℝ) :
    ¬ HasDerivWithinAt
      (fun t : ℝ ↦ ∫ n, entropyPhi (t * (1 : ℝ) + (1 - t) * ce1ZTilde n) ∂geomDiracMeasure)
      L (Set.Ici 0) 0 := by
  have : IsProbabilityMeasure geomDiracMeasure := ⟨geomDiracMeasure_univ⟩
  intro hder
  let F : ℝ → ℝ := fun t ↦
    ∫ n, entropyPhi (t * (1 : ℝ) + (1 - t) * ce1ZTilde n) ∂geomDiracMeasure
  let t : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have ht_pos : ∀ m, 0 < t m := fun m ↦ by positivity
  have ht_lt1 : ∀ m, t m < 1 := fun m ↦ by
    dsimp [t]; rw [div_lt_one (by positivity)]
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith
  have ht_lim : Tendsto t atTop (𝓝 0) := by
    convert (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1) using 2
    funext m; simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  have ht_within : Tendsto t atTop (𝓝[Ici (0 : ℝ) \ {0}] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_lim
      (Eventually.of_forall fun m ↦ ⟨(ht_pos m).le, (ht_pos m).ne'⟩)
  have hslope_lim : Tendsto (fun m ↦ slope F 0 (t m)) atTop (𝓝 L) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hder).comp ht_within
  let u : ℕ → ℝ := fun n ↦ entropyPhi 1 - entropyPhi (ce1ZTilde n)
  let g : ℕ → ℕ → ℝ := fun m n ↦
    (entropyPhi (t m * 1 + (1 - t m) * ce1ZTilde n) - entropyPhi (ce1ZTilde n)) / t m
  let w : ℕ → ℕ → ℝ := fun m n ↦ u n - g m n
  have hw_nn : ∀ m n, 0 ≤ w m n := fun m n ↦ by
    have hintp := entropyPhi_interp_le (by norm_num : (0 : ℝ) ≤ 1) (ce1ZTilde_pos n).le
      (ht_pos m).le (ht_lt1 m).le
    have hdiv : g m n ≤ u n := by
      dsimp only [g, u]
      rw [div_le_iff₀ (ht_pos m)]
      linarith
    exact sub_nonneg.mpr hdiv
  have hw_int : ∀ m, Integrable (w m) geomDiracMeasure := fun m ↦ by
    have hm := integrable_entropyPhi_interp hZset hZ hZt (ht_pos m).le (ht_lt1 m).le
    exact (hZ.2.sub hZt.2).sub ((hm.sub hZt.2).div_const (t m))
  have hw_integral : ∀ m, ∫ n, w m n ∂geomDiracMeasure = (F 1 - F 0) - slope F 0 (t m) := by
    intro m
    have hm := integrable_entropyPhi_interp hZset hZ hZt (ht_pos m).le (ht_lt1 m).le
    have hZ_int : Integrable (fun _ : ℕ ↦ entropyPhi 1) geomDiracMeasure := hZ.2
    have hZt_int : Integrable (fun n ↦ entropyPhi (ce1ZTilde n)) geomDiracMeasure := hZt.2
    have hu_int : Integrable u geomDiracMeasure := hZ_int.sub hZt_int
    have hg_int : Integrable (g m) geomDiracMeasure := (hm.sub hZt_int).div_const (t m)
    have hF1 : F 1 = ∫ n, entropyPhi 1 ∂geomDiracMeasure := by simp [F]
    have hF0 : F 0 = ∫ n, entropyPhi (ce1ZTilde n) ∂geomDiracMeasure := by simp [F]
    rw [show w m = fun n ↦ u n - g m n from rfl, integral_sub hu_int hg_int,
      show u = fun n ↦ entropyPhi 1 - entropyPhi (ce1ZTilde n) from rfl,
      integral_sub hZ_int hZt_int,
      show g m = fun n ↦ (entropyPhi (t m * 1 + (1 - t m) * ce1ZTilde n) -
        entropyPhi (ce1ZTilde n)) / t m from rfl,
      integral_div, integral_sub hm hZt_int, ← hF1, ← hF0]
    simp [slope_def_field, F]
  have hw_lim : Tendsto (fun m ↦ ∫ n, w m n ∂geomDiracMeasure) atTop (𝓝 ((F 1 - F 0) - L)) := by
    simp_rw [hw_integral]
    exact tendsto_const_nhds.sub hslope_lim
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * ((F 1 - F 0) - L))
  let limVal : ℕ → ℝ := fun k ↦
    (1 / 2 : ℝ) ^ (k + 2) * ((2 : ℝ) ^ (k + 2) + Real.exp (-(2 : ℝ) ^ (k + 2)) - 1)
  have hsum_lim : Tendsto (fun m ↦ ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) * w m (k + 1))
      atTop (𝓝 (∑ k ∈ Finset.range N, limVal k)) := by
    refine tendsto_sum_range (fun k ↦ Tendsto.const_mul _ ?_) N
    have hgl := tendsto_slope_entropyPhi_interp (a := (1 : ℝ)) (ce1ZTilde_pos (k + 1))
      ht_pos ht_lim
    have hlim_eq : u (k + 1) - (1 - ce1ZTilde (k + 1) + 1 * Real.log (ce1ZTilde (k + 1)) -
        entropyPhi (ce1ZTilde (k + 1))) =
        (2 : ℝ) ^ (k + 2) + Real.exp (-(2 : ℝ) ^ (k + 2)) - 1 := by
      have hzt : ce1ZTilde (k + 1) = Real.exp (-(2 : ℝ) ^ (k + 2)) := by simp [ce1ZTilde]
      dsimp only [u]
      rw [entropyPhi_one, hzt, Real.log_exp]
      ring
    rw [← hlim_eq]
    exact tendsto_const_nhds.sub hgl
  have hbound_all : ∀ m : ℕ,
      ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) * w m (k + 1) ≤
        ∫ n, w m n ∂geomDiracMeasure := fun m ↦ by
    calc ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) * w m (k + 1)
        ≤ (1 / 2 : ℝ) ^ (0 + 1) * w m 0 +
            ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 2) * w m (k + 1) :=
          le_add_of_nonneg_left (mul_nonneg (by positivity) (hw_nn m 0))
      _ = ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) ^ (n + 1) * w m n := by
          rw [Finset.sum_range_succ']
          ring
      _ ≤ ∫ n, w m n ∂geomDiracMeasure :=
          sum_weighted_le_integral_of_nonneg (Finset.range (N + 1)) (hw_nn m) (hw_int m)
  have hlim_le : ∑ k ∈ Finset.range N, limVal k ≤ (F 1 - F 0) - L :=
    le_of_tendsto_of_tendsto hsum_lim hw_lim (Eventually.of_forall hbound_all)
  have hlim_ge : (N : ℝ) * (1 / 2 : ℝ) ≤ ∑ k ∈ Finset.range N, limVal k := by
    have hterm_ge : ∀ k : ℕ, (1 / 2 : ℝ) ≤ limVal k := fun k ↦ by
      dsimp only [limVal]
      have hmul : (1 / 2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) = 1 := by
        rw [← mul_pow]; norm_num
      have hpow_le : (1 / 2 : ℝ) ^ (k + 2) ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ (k + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      have hexp_nn : 0 ≤ (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) := by positivity
      calc (1 / 2 : ℝ) ≤ 1 - 1 / 4 := by norm_num
        _ ≤ 1 - (1 / 2 : ℝ) ^ (k + 2) + (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) := by
            linarith
        _ = (1 / 2 : ℝ) ^ (k + 2) *
              ((2 : ℝ) ^ (k + 2) + Real.exp (-(2 : ℝ) ^ (k + 2)) - 1) := by
            linarith [show (1 / 2 : ℝ) ^ (k + 2) *
                ((2 : ℝ) ^ (k + 2) + Real.exp (-(2 : ℝ) ^ (k + 2)) - 1) =
              (1 / 2 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (k + 2) +
                (1 / 2 : ℝ) ^ (k + 2) * Real.exp (-(2 : ℝ) ^ (k + 2)) -
                (1 / 2 : ℝ) ^ (k + 2) by ring]
    calc (N : ℝ) * (1 / 2 : ℝ) = ∑ _ ∈ Finset.range N, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ k ∈ Finset.range N, limVal k := Finset.sum_le_sum fun k _ ↦ hterm_ge k
  linarith

/-- Counterexample to the unconditioned log-integrability claim (`Sonin_03.01.2025.tex:295`) and
Lemma 4.1 (`Sonin_03.01.2025.tex:297`): on $\Omega = \mathbb{N}$ with $P(\{n\}) = 2^{-(n+1)}$,
$Z \equiv 1$, and $\tilde{Z}(n) = e^{-2^{n+1}}$ for $n \ge 1$ (normalized at $n = 0$), both $Z$ and
$\tilde{Z}$ belong to $\mathcal{Z}^e \cap \mathcal{Z}_\varphi$, yet $Z \ln \tilde{Z}$ is not
$P$-integrable and $t \mapsto \mathbb{E}[\varphi(t Z + (1 - t)\tilde{Z})]$ admits no finite
right-hand derivative at $t = 0$. -/
theorem lemma_4_1_log_integrability_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Zset : Set (Ω → ℝ)) (Z Z_tilde : Ω → ℝ),
      IsProbDensitySet P Zset ∧
      Z ∈ equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset ∧
      Z_tilde ∈ equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset ∧
      ¬ Integrable (fun ω ↦ Z ω * Real.log (Z_tilde ω)) P ∧
      ∀ L : ℝ, ¬ HasDerivWithinAt
        (fun t : ℝ ↦ ∫ ω, entropyPhi (t * Z ω + (1 - t) * Z_tilde ω) ∂P)
        L (Set.Ici 0) 0 := by
  have hP_prob : IsProbabilityMeasure geomDiracMeasure := ⟨geomDiracMeasure_univ⟩
  let Z : ℕ → ℝ := fun _ ↦ 1
  let Zset : Set (ℕ → ℝ) :=
    {f : ℕ → ℝ | (∀ n, 0 ≤ f n) ∧ Integrable f geomDiracMeasure ∧ ∫ n, f n ∂geomDiracMeasure = 1}
  have hZ_mem : Z ∈ Zset := by
    refine ⟨fun _ ↦ zero_le_one, integrable_const (1 : ℝ), ?_⟩
    rw [integral_const, smul_eq_mul, probReal_univ, mul_one]
  have hZset_conv : Convex ℝ Zset := by
    rintro f ⟨hf0, hf_int, hf1⟩ g ⟨hg0, hg_int, hg1⟩ a b ha hb hab
    refine ⟨fun n ↦ add_nonneg (mul_nonneg ha (hf0 n)) (mul_nonneg hb (hg0 n)),
      (hf_int.smul a).add (hg_int.smul b), ?_⟩
    change ∫ n, (a * f n + b * g n) ∂geomDiracMeasure = 1
    rw [integral_add (hf_int.const_mul a) (hg_int.const_mul b),
      integral_const_mul, integral_const_mul, hf1, hg1]
    linarith
  have hZset : IsProbDensitySet geomDiracMeasure Zset := by
    refine ⟨⟨Z, hZ_mem⟩, hZset_conv, fun f ⟨hf0, hf_int, hf1⟩ ↦ ?_⟩
    exact ⟨hf_int.aestronglyMeasurable, .of_forall hf0, hf1⟩
  have hZ_fin : Z ∈ finiteEntropyDensitySet geomDiracMeasure Zset := by
    refine ⟨hZ_mem, ?_⟩
    simp only [Z, entropyPhi_one]
    exact integrable_const (0 : ℝ)
  have hZ_eq :
      Z ∈ equivDensitySet geomDiracMeasure Zset ∩ finiteEntropyDensitySet geomDiracMeasure Zset :=
    ⟨⟨hZ_mem, .of_forall fun _ ↦ zero_lt_one⟩, hZ_fin⟩
  have hZt_mem : ce1ZTilde ∈ Zset :=
    ⟨fun n ↦ (ce1ZTilde_pos n).le, ce1ZTilde_integrable, ce1ZTilde_integral_eq_one⟩
  have hZt_fin : ce1ZTilde ∈ finiteEntropyDensitySet geomDiracMeasure Zset :=
    ⟨hZt_mem, ce1ZTilde_entropy_integrable⟩
  have hZt_eq : ce1ZTilde ∈
      equivDensitySet geomDiracMeasure Zset ∩ finiteEntropyDensitySet geomDiracMeasure Zset :=
    ⟨⟨hZt_mem, .of_forall ce1ZTilde_pos⟩, hZt_fin⟩
  refine ⟨ℕ, inferInstance, geomDiracMeasure, hP_prob, Zset, Z, ce1ZTilde,
    hZset, hZ_eq, hZt_eq, ce1_not_integrable_log, ?_⟩
  exact fun L ↦ ce1_not_hasDerivWithinAt Zset hZset hZ_fin hZt_fin L

/-! ### 2. Section 4 (`Sonin_03.01.2025.tex:345`): Lemma 4.4 Requires `Z^e ∩ Z_φ ≠ ∅` -/

/-- Counterexample showing Lemma 4.4 (`Sonin_03.01.2025.tex:345`) requires
$\mathcal{Z}^e \cap \mathcal{Z}_\varphi \ne \emptyset$: on uniform `Bool` with
$\mathcal{Z} = \{Z\}$ for $Z(\mathrm{true}) = 2$, $Z(\mathrm{false}) = 0$, $\mathcal{Z}$ is a
convex probability density family closed in convergence in measure and $\mathcal{Z}_\varphi$ is
nonempty, yet $\mathcal{Z}^e \cap \mathcal{Z}_\varphi = \emptyset$ and
$J^o \ne \mathbb{E}[\varphi(Z_0)]$ for every $Z_0 \in \mathcal{Z}$. -/
theorem lemma_4_4_equiv_infimum_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Zset : Set (Ω → ℝ)),
      IsProbDensitySet P Zset ∧
      (finiteEntropyDensitySet P Zset).Nonempty ∧
      equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset = ∅ ∧
      (∀ (u : ℕ → Ω → ℝ) (Z' : Ω → ℝ),
        (∀ n, u n ∈ Zset) → TendstoInMeasure P u atTop Z' →
          AEStronglyMeasurable Z' P → Z' ∈ Zset) ∧
      ∀ Z₀ ∈ Zset, minEntropyOverEquiv P Zset ≠ ∫ ω, entropyPhi (Z₀ ω) ∂P := by
  let P : Measure Bool := Measure.sum fun b : Bool ↦ (1 / 2 : ℝ≥0∞) • Measure.dirac b
  have hP_univ : P Set.univ = 1 := by
    simp only [P, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one, tsum_fintype, Fintype.sum_bool]
    exact ENNReal.add_halves 1
  have hP_prob : IsProbabilityMeasure P := ⟨hP_univ⟩
  have hP_singleton : ∀ b : Bool, P {b} = 1 / 2 := fun b ↦ by
    cases b <;>
    · simp only [P, Measure.sum_apply _ (measurableSet_singleton _), smul_apply,
        Measure.dirac_apply' _ (measurableSet_singleton _), Set.indicator_singleton, smul_eq_mul,
        tsum_fintype, Fintype.sum_bool]
      norm_num
  have hsum_eval : ∀ (g : Bool → ℝ) (hg : Integrable g P),
      ∫ b, g b ∂P = (1 / 2 : ℝ) * g true + (1 / 2 : ℝ) * g false := fun g hg ↦ by
    simp only [P, integral_sum_measure hg, tsum_fintype, Fintype.sum_bool,
      integral_smul_measure, integral_dirac, smul_eq_mul, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
  let Z : Bool → ℝ := fun b ↦ if b then (2 : ℝ) else 0
  let Zset : Set (Bool → ℝ) := {Z}
  have hZ_sum : ∫ b, Z b ∂P = 1 := by
    rw [hsum_eval Z Integrable.of_finite]
    norm_num [Z]
  have hZset : IsProbDensitySet P Zset := by
    refine ⟨⟨Z, rfl⟩, convex_singleton Z, ?_⟩
    rintro f rfl
    exact ⟨Measurable.aestronglyMeasurable (by fun_prop),
      .of_forall fun b ↦ by cases b <;> norm_num [Z], hZ_sum⟩
  have hfin_ne : (finiteEntropyDensitySet P Zset).Nonempty := ⟨Z, rfl, Integrable.of_finite⟩
  have heq_empty : equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro f ⟨⟨hf_mem, hf_pos⟩, _⟩
    have hfZ : f = Z := hf_mem
    subst hfZ
    have hzero : P {b | ¬ (0 < Z b)} = 0 := ae_iff.mp hf_pos
    have hsub : ({false} : Set Bool) ⊆ {b | ¬ (0 < Z b)} := by
      intro b hb
      rw [Set.mem_singleton_iff] at hb
      subst hb
      norm_num [Z]
    have hle : P {false} ≤ 0 := (measure_mono hsub).trans_eq hzero
    rw [hP_singleton false] at hle
    norm_num at hle
  have hclosed : ∀ (u : ℕ → Bool → ℝ) (Z' : Bool → ℝ),
      (∀ n, u n ∈ Zset) → TendstoInMeasure P u atTop Z' →
        AEStronglyMeasurable Z' P → Z' ∈ Zset := by
    intro u Z' hu hlim _
    have heq : Z' = Z := by
      ext b
      by_contra hne
      let ε : ℝ≥0∞ := edist (Z b) (Z' b)
      have hε : 0 < ε := edist_pos.mpr (Ne.symm hne)
      have hconst : (fun _ : ℕ ↦ P {x | ε ≤ edist (Z x) (Z' x)}) =
          fun n : ℕ ↦ P {x | ε ≤ edist (u n x) (Z' x)} := by
        ext n
        have hun : u n = Z := hu n
        rw [hun]
      have htend := hlim ε hε
      rw [← hconst, tendsto_const_nhds_iff] at htend
      have hsub : ({b} : Set Bool) ⊆ {x | ε ≤ edist (Z x) (Z' x)} := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [Set.mem_ofPred_eq, hx]
      have hle : P {b} ≤ 0 := (measure_mono hsub).trans_eq htend
      rw [hP_singleton b] at hle
      norm_num at hle
    exact heq
  have hne : ∀ Z₀ ∈ Zset, minEntropyOverEquiv P Zset ≠ ∫ b, entropyPhi (Z₀ b) ∂P := by
    intro Z₀ hZ₀
    have hZ₀_eq : Z₀ = Z := hZ₀
    subst hZ₀_eq
    have hdef : minEntropyOverEquiv P Zset = sInf ((fun f ↦ ∫ b, entropyPhi (f b) ∂P) ''
        (equivDensitySet P Zset ∩ finiteEntropyDensitySet P Zset)) := rfl
    have hmin_eq : minEntropyOverEquiv P Zset = 0 := by
      rw [hdef, heq_empty, Set.image_empty, Real.sInf_empty]
    have hint_eq : ∫ b, entropyPhi (Z b) ∂P = Real.log 2 := by
      rw [hsum_eval _ Integrable.of_finite]
      simp [Z, entropyPhi_apply]
    rw [hmin_eq, hint_eq]
    exact (Real.log_pos one_lt_two).ne
  exact ⟨Bool, inferInstance, P, hP_prob, Zset, hZset, hfin_ne, heq_empty, hclosed, hne⟩

end Papers.arxiv_2501_02396

end
