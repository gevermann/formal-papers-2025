module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Leblanc, Pascal Germain, "A
   Framework for Bounding Deterministic Risk with PAC-Bayes: Applications to Majority Votes",
   arXiv:2510.25569, https://arxiv.org/abs/2510.25569. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.BinaryKL
public import Papers.arxiv_2510_25569.Defs
import CslibFrontier.Probability.BernoulliComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maurer's Comparison Lemma and `2√m` Exponential Moment Bound

This module formalizes Lemma 1 (`lem:exp_to_sum`, `main.tex:846-851`, citing Maurer 2004) and
proves Maurer's sharp `2√m` exponential-moment inequality
`𝔼_{S ∼ D^m}[exp(m · kl(L_S(h) ‖ L_D(h)))] ≤ 2√m` for all `m ≥ 1` under standard Lean axioms
(`main.tex:888`), together with an almost-everywhere boundary version of Jensen's inequality for
`Cslib.Probability.binaryKL` supporting arbitrary (uncountable) measurable hypothesis spaces.

## Main results

* `lintegral_convex_empiricalRisk_le_binomial_sum`, `integral_convex_empiricalRisk_le_binomial_sum`:
  Lemma 1 (`lem:exp_to_sum`, `main.tex:846-851`), reusing
  `Cslib.Probability.lintegral_ofReal_comp_sum_div_le` and
  `Cslib.Probability.map_sum_div_card_le_of_convexOn`.
* `sum_choose_mul_pow_le_two_sqrt`: `∑_{k=0}^m C(m, k) (k/m)^k (1 - k/m)^{m-k} ≤ 2√m` for all
  `m ≥ 1`, proved via Stirling's approximation and the mean value theorem on `2 arcsin √t` for
  `m ≥ 8`, and exact rational arithmetic for `1 ≤ m ≤ 7`.
* `lintegral_exp_mul_binaryKL_sum_div_le_two_sqrt`: Maurer's exponential moment bound
  `𝔼[exp(m · binaryKL (mean ‖ p))] ≤ 2√m` for all `m ≥ 1`.
* `binaryKL_integral_le_integral_ae`: Jensen's inequality for `binaryKL` under `μ`-a.e. boundary
  compatibility (`p = 0 → q = 0` and `p = 1 → q = 1` `μ`-a.e.).
-/

public section

open MeasureTheory ProbabilityTheory Finset Set Real Filter
open scoped ENNReal BigOperators Topology

namespace Papers.arxiv_2510_25569

section LemmaOne

variable {H Z : Type*} [MeasurableSpace Z]

/-- **Lemma 1 (Maurer's comparison, `lem:exp_to_sum`, `main.tex:846-851`, `lintegral` form)**:
for a nonnegative convex function `κ` on `[0, 1]` and a `[0, 1]`-valued measurable loss,
`𝔼_{S ∼ D^m}[κ(L_S(h))] ≤ ∑_{i=0}^m C(m, i) L_D(h)^i (1 - L_D(h))^{m-i} κ(i / m)`. -/
theorem lintegral_convex_empiricalRisk_le_binomial_sum {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} {h : H} (hℓ : Measurable (ℓ h))
    (hℓ01 : ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1) {κ : ℝ → ℝ} (hκ : ConvexOn ℝ (Icc 0 1) κ)
    (hκ0 : ∀ y, 0 ≤ κ y) (m : ℕ) :
    ∫⁻ S, ENNReal.ofReal (κ (empiricalRisk ℓ S h)) ∂Measure.pi (fun _ : Fin m => D) ≤
      ENNReal.ofReal (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (deterministicRisk ℓ D h ^ i * (1 - deterministicRisk ℓ D h) ^ (m - i) *
          κ (i / m))) := by
  have hmain := Cslib.Probability.lintegral_ofReal_comp_sum_div_le (ι := Fin m) (μ := D)
    hκ hκ0 hℓ hℓ01
  simp only [Fintype.card_fin] at hmain
  simpa only [empiricalRisk_eq_sum_div, deterministicRisk_eq_integral] using hmain

/-- **Lemma 1 (Maurer's comparison, `lem:exp_to_sum`, `main.tex:846-851`, Bochner integral form)**:
holds for any convex `κ : ℝ → ℝ` on `[0, 1]` (without assuming `κ ≥ 0`) whenever
`S ↦ κ(L_S(h))` is integrable. -/
theorem integral_convex_empiricalRisk_le_binomial_sum {D : Measure Z} [IsProbabilityMeasure D]
    {ℓ : H → Z → ℝ} {h : H} (hℓ : Measurable (ℓ h))
    (hℓ01 : ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1) {κ : ℝ → ℝ} (hκ : ConvexOn ℝ (Icc 0 1) κ) (m : ℕ)
    (hint : Integrable (fun S : Fin m → Z => κ (empiricalRisk ℓ S h))
      (Measure.pi fun _ : Fin m => D)) :
    ∫ S, κ (empiricalRisk ℓ S h) ∂Measure.pi (fun _ : Fin m => D) ≤
      ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
        (deterministicRisk ℓ D h ^ i * (1 - deterministicRisk ℓ D h) ^ (m - i) *
          κ (i / m)) := by
  classical
  have hXi : Integrable (ℓ h) D :=
    Integrable.of_mem_Icc 0 1 hℓ.aemeasurable (ae_of_all _ hℓ01)
  set w : Finset (Fin m) → (Fin m → Z) → ℝ :=
    fun T S => ∏ j : Fin m, if j ∈ T then ℓ h (S j) else 1 - ℓ h (S j)
  have hw0 (T : Finset (Fin m)) (S : Fin m → Z) : 0 ≤ w T S :=
    Finset.prod_nonneg fun j _ => by
      split_ifs; exacts [(hℓ01 _).1, sub_nonneg.2 (hℓ01 _).2]
  have hw1 (T : Finset (Fin m)) (S : Fin m → Z) : w T S ≤ 1 :=
    Finset.prod_le_one₀
      (fun j _ => by split_ifs; exacts [(hℓ01 _).1, sub_nonneg.2 (hℓ01 _).2])
      (fun j _ => by split_ifs; exacts [(hℓ01 _).2, sub_le_self _ (hℓ01 _).1])
  have hwm (T : Finset (Fin m)) : Measurable (w T) :=
    Finset.measurable_prod _ fun j _ => by
      split_ifs
      · exact hℓ.comp (measurable_pi_apply j)
      · exact measurable_const.sub (hℓ.comp (measurable_pi_apply j))
  have hwi (T : Finset (Fin m)) :
      Integrable (fun S : Fin m → Z => w T S * κ (#T / m)) (Measure.pi fun _ : Fin m => D) :=
    (Integrable.of_mem_Icc 0 1 (hwm T).aemeasurable
      (ae_of_all _ fun S => ⟨hw0 T S, hw1 T S⟩)).mul_const _
  have hpt : ∀ S : Fin m → Z,
      κ (empiricalRisk ℓ S h) ≤ ∑ T : Finset (Fin m), w T S * κ (#T / m) := by
    intro S
    have hcomp := Cslib.Probability.map_sum_div_card_le_of_convexOn (ι := Fin m) hκ
      (fun j => hℓ01 (S j))
    simp only [Fintype.card_fin] at hcomp
    simpa only [empiricalRisk_eq_sum_div, w] using hcomp
  have hwint : ∀ T : Finset (Fin m),
      ∫ S, w T S ∂Measure.pi (fun _ : Fin m => D) =
        deterministicRisk ℓ D h ^ #T * (1 - deterministicRisk ℓ D h) ^ (m - #T) := by
    intro T
    rw [show (fun S : Fin m → Z => w T S) =
        fun S : Fin m → Z => ∏ j : Fin m, (fun z => if j ∈ T then ℓ h z else 1 - ℓ h z) (S j)
        from rfl,
      integral_fintype_prod_eq_prod (fun j (z : Z) => if j ∈ T then ℓ h z else 1 - ℓ h z)]
    have h1 (j : Fin m) :
        ∫ z, (if j ∈ T then ℓ h z else 1 - ℓ h z) ∂D =
          if j ∈ T then deterministicRisk ℓ D h else 1 - deterministicRisk ℓ D h := by
      split_ifs
      · rw [deterministicRisk_eq_integral]
      · rw [integral_sub (integrable_const 1) hXi, deterministicRisk_eq_integral]
        simp
    simp_rw [h1]
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
      Finset.univ_inter]
    congr 2
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_sdiff,
      Finset.card_univ, Fintype.card_fin]
    simp
  calc ∫ S, κ (empiricalRisk ℓ S h) ∂Measure.pi (fun _ : Fin m => D)
      ≤ ∫ S, ∑ T : Finset (Fin m), w T S * κ (#T / m) ∂Measure.pi (fun _ : Fin m => D) :=
        integral_mono hint (integrable_finsetSum _ fun T _ => hwi T) hpt
    _ = ∑ T : Finset (Fin m), (∫ S, w T S ∂Measure.pi (fun _ : Fin m => D)) * κ (#T / m) := by
        rw [integral_finsetSum _ fun T _ => hwi T]
        exact Finset.sum_congr rfl fun T _ => integral_mul_const _ _
    _ = ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
          (deterministicRisk ℓ D h ^ i * (1 - deterministicRisk ℓ D h) ^ (m - i) *
            κ (i / m)) := by
        simp_rw [hwint]
        rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card
          (f := fun i => deterministicRisk ℓ D h ^ i * (1 - deterministicRisk ℓ D h) ^ (m - i) *
            κ (i / m)), Finset.card_univ, Fintype.card_fin]
        simp_rw [nsmul_eq_mul]

end LemmaOne

section MaurerTwoSqrt

/-! ### Stirling upper bound and `2√m` binomial sum bound -/

/-- Upper Stirling bound: `n! ≤ √(2 π n) (n / e)^n exp(1 / (12 n))` for every `n ≥ 1`. -/
private theorem factorial_le_stirling_mul_exp {n : ℕ} (hn : 0 < n) :
    (n.factorial : ℝ) ≤
      √(2 * π * n) * (n / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by
  have hn0 : n ≠ 0 := hn.ne'
  have hdiff : ∀ k : ℕ,
      Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + k)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + k : ℕ) : ℝ)) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + k)
      have hnk_pos : (0 : ℝ) < (n + k : ℕ) := Nat.cast_pos.2 (by omega)
      have hnk1_pos : (0 : ℝ) < (n + k + 1 : ℕ) := Nat.cast_pos.2 (by omega)
      have hfrac : (1 : ℝ) / (12 * ((n + k : ℕ) : ℝ) * (((n + k : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + k : ℕ) : ℝ)) - 1 / (12 * ((n + k + 1 : ℕ) : ℝ)) := by
        push_cast
        field_simp
        ring
      rw [show n + (k + 1) = (n + k) + 1 from by omega]
      linarith
  have hlog_le : Real.log (Stirling.stirlingSeq n) - Real.log (√π) ≤ 1 / (12 * (n : ℝ)) := by
    have htend : Tendsto (fun k : ℕ =>
        Real.log (Stirling.stirlingSeq n) - Real.log (Stirling.stirlingSeq (n + k)))
        atTop (𝓝 (Real.log (Stirling.stirlingSeq n) - Real.log (√π))) := by
      refine tendsto_const_nhds.sub ?_
      have hst : Tendsto (fun k : ℕ => Stirling.stirlingSeq (n + k)) atTop (𝓝 (√π)) := by
        have hcomp := Stirling.tendsto_stirlingSeq_sqrt_pi.comp (tendsto_add_atTop_nat n)
        simpa only [Function.comp_def, add_comm n] using hcomp
      exact (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp hst
    refine le_of_tendsto htend (Eventually.of_forall fun k => ?_)
    have hnonneg : (0 : ℝ) ≤ 1 / (12 * ((n + k : ℕ) : ℝ)) := by positivity
    linarith [hdiff k]
  have hspos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact Stirling.stirlingSeq'_pos m
  have hseq_le : Stirling.stirlingSeq n ≤ √π * Real.exp (1 / (12 * (n : ℝ))) := by
    have hlog2 : Real.log (Stirling.stirlingSeq n) ≤ Real.log (√π) + 1 / (12 * (n : ℝ)) := by
      linarith
    have hexp := Real.exp_le_exp.2 hlog2
    rwa [Real.exp_log hspos, Real.exp_add, Real.exp_log (Real.sqrt_pos.2 Real.pi_pos)] at hexp
  have hden_pos : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n := by positivity
  have hfact_eq : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := by
    rw [Stirling.stirlingSeq]
    field_simp [hden_pos.ne']
  have hsqrt : √π * √(2 * (n : ℝ)) = √(2 * π * (n : ℝ)) := by
    rw [← Real.sqrt_mul Real.pi_pos.le]
    congr 1
    ring
  calc (n.factorial : ℝ)
      = Stirling.stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) := hfact_eq
    _ ≤ (√π * Real.exp (1 / (12 * (n : ℝ)))) *
          (√(2 * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n) :=
        mul_le_mul_of_nonneg_right hseq_le hden_pos.le
    _ = √(2 * π * (n : ℝ)) * ((n : ℝ) / Real.exp 1) ^ n * Real.exp (1 / (12 * (n : ℝ))) := by
        rw [← hsqrt]; ring

/-- Derivative of `t ↦ 2 * arcsin √t` on `(0, 1)` is `1 / √(t * (1 - t))`. -/
private theorem hasDerivAt_two_mul_arcsin_sqrt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x => 2 * Real.arcsin (√x)) (1 / √(t * (1 - t))) t := by
  have hsqrt_lt : √t < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using ht1
  have hsqrt_gt : -1 < √t := lt_of_lt_of_le (by norm_num) (Real.sqrt_nonneg t)
  have h1 : HasDerivAt (fun x => √x) (1 / (2 * √t)) t :=
    Real.hasDerivAt_sqrt ht0.ne'
  have h2 : HasDerivAt Real.arcsin (1 / √(1 - (√t) ^ 2)) (√t) := by
    simpa [one_div] using Real.hasDerivAt_arcsin hsqrt_gt.ne' hsqrt_lt.ne
  have hcomp := (h2.comp t h1).const_mul 2
  refine hcomp.congr_deriv ?_
  rw [Real.sq_sqrt ht0.le, Real.sqrt_mul ht0.le]
  have hst : √t ≠ 0 := (Real.sqrt_pos.2 ht0).ne'
  have hst1 : √(1 - t) ≠ 0 := (Real.sqrt_pos.2 (sub_pos.2 ht1)).ne'
  field_simp [hst, hst1]

/-- MVT lower bound on `2 * arcsin √b - 2 * arcsin √a` when `f(t) = 1 / √(t(1-t))` is bounded
below by `M` on `(a, b) ⊆ (0, 1)`. -/
private theorem two_mul_arcsin_sqrt_sub_ge {a b M : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (hM : ∀ c ∈ Ioo a b, M ≤ 1 / √(c * (1 - c))) :
    M * (b - a) ≤ 2 * Real.arcsin (√b) - 2 * Real.arcsin (√a) := by
  have hcont : ContinuousOn (fun x => 2 * Real.arcsin (√x)) (Icc a b) :=
    (by fun_prop : Continuous fun x => 2 * Real.arcsin (√x)).continuousOn
  have hdiff : ∀ c ∈ Ioo a b,
      HasDerivAt (fun x => 2 * Real.arcsin (√x)) (1 / √(c * (1 - c))) c :=
    fun c hc => hasDerivAt_two_mul_arcsin_sqrt (lt_of_le_of_lt ha hc.1) (lt_of_lt_of_le hc.2 hb)
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x => 2 * Real.arcsin (√x))
    (fun x => 1 / √(x * (1 - x))) hab hcont hdiff
  have hba : 0 < b - a := sub_pos.2 hab
  rw [eq_div_iff hba.ne'] at hslope
  have hle := mul_le_mul_of_nonneg_right (hM c hc) hba.le
  linarith

/-- Riemann-sum integral bound: `∑_{k=1}^{m-1} 1 / √(k * (m - k)) ≤ π` for all `m ≥ 2`. -/
private theorem sum_inv_sqrt_mul_sub_le_pi {m : ℕ} (hm : 2 ≤ m) :
    ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k)) ≤ π := by
  let F : ℝ → ℝ := fun x => 2 * Real.arcsin (√x)
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hF0 : F 0 = 0 := by simp [F]
  have hF1 : F 1 = π := by simp [F, Real.arcsin_one]; ring
  have hFmono : MonotoneOn F (Icc 0 1) := by
    intro x hx y hy hxy
    exact mul_le_mul_of_nonneg_left (Real.arcsin_le_arcsin (Real.sqrt_le_sqrt hxy)) (by norm_num)
  have hterm_eq : ∀ k ∈ Finset.Ico 1 m,
      (1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k)) =
        (1 / √(((k : ℝ) / m) * (1 - (k : ℝ) / m))) * (1 / (m : ℝ)) := by
    intro k hk
    have hk1 : (0 : ℝ) < k := Nat.cast_pos.2 (Finset.mem_Ico.1 hk).1
    have hkm : (0 : ℝ) < (m : ℝ) - k := sub_pos.2 (Nat.cast_lt.2 (Finset.mem_Ico.1 hk).2)
    have hmul : ((k : ℝ) / m) * (1 - (k : ℝ) / m) = (k : ℝ) * ((m : ℝ) - k) / (m : ℝ) ^ 2 := by
      field_simp [hmR.ne']
    rw [hmul, Real.sqrt_div (mul_nonneg hk1.le hkm.le), Real.sqrt_sq hmR.le]
    field_simp [hmR.ne', (Real.sqrt_pos.2 (mul_pos hk1 hkm)).ne']
  have hleft : ∀ k : ℕ, 1 ≤ k → 2 * k ≤ m →
      (1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k)) ≤ F ((k : ℝ) / m) - F (((k - 1 : ℕ) : ℝ) / m) := by
    intro k hk1 h2k
    have hkm : k < m := by omega
    rw [hterm_eq k (Finset.mem_Ico.2 ⟨hk1, hkm⟩)]
    have hsub : (k : ℝ) / m - ((k - 1 : ℕ) : ℝ) / m = 1 / m := by
      rw [Nat.cast_sub hk1]; push_cast; ring
    rw [← hsub]
    refine two_mul_arcsin_sqrt_sub_ge (by positivity)
      (by rw [Nat.cast_sub hk1]; push_cast; apply div_lt_div_of_pos_right _ hmR; linarith)
      (div_le_one_of_le₀ (Nat.cast_le.2 hkm.le) hmR.le) fun c hc => ?_
    have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc.1
    have hk_le_half : (k : ℝ) / m ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hmR two_pos]; exact_mod_cast (by omega : k * 2 ≤ 1 * m)
    have hprod : c * (1 - c) ≤ ((k : ℝ) / m) * (1 - (k : ℝ) / m) := by
      nlinarith [hc.2, hk_le_half]
    have hc1 : c < 1 := lt_of_lt_of_le hc.2 (div_le_one_of_le₀ (Nat.cast_le.2 hkm.le) hmR.le)
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (mul_pos hc0 (sub_pos.2 hc1)))
      (Real.sqrt_le_sqrt hprod)
  have hright : ∀ k : ℕ, m ≤ 2 * k → k < m →
      (1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k)) ≤ F (((k + 1 : ℕ) : ℝ) / m) - F ((k : ℝ) / m) := by
    intro k h2k hkm
    have hk1 : 1 ≤ k := by omega
    rw [hterm_eq k (Finset.mem_Ico.2 ⟨hk1, hkm⟩)]
    have hsub : ((k + 1 : ℕ) : ℝ) / m - (k : ℝ) / m = 1 / m := by push_cast; ring
    rw [← hsub]
    refine two_mul_arcsin_sqrt_sub_ge (by positivity)
      (by push_cast; apply div_lt_div_of_pos_right _ hmR; linarith)
      (div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) hmR.le) fun c hc => ?_
    have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc.1
    have hc1 : c < 1 := lt_of_lt_of_le hc.2
      (div_le_one_of_le₀ (Nat.cast_le.2 (by omega)) hmR.le)
    have hk_ge_half : (1 / 2 : ℝ) ≤ (k : ℝ) / m := by
      rw [div_le_div_iff₀ two_pos hmR]; exact_mod_cast (by omega : 1 * m ≤ k * 2)
    have hprod : c * (1 - c) ≤ ((k : ℝ) / m) * (1 - (k : ℝ) / m) := by
      nlinarith [hc.1, hk_ge_half]
    exact one_div_le_one_div_of_le (Real.sqrt_pos.2 (mul_pos hc0 (sub_pos.2 hc1)))
      (Real.sqrt_le_sqrt hprod)
  -- Split `Ico 1 m` at `r = m / 2` (handling even and odd `m` cleanly).
  have htelesc_left : ∀ r : ℕ, 2 * r ≤ m →
      ∑ k ∈ Finset.Ico 1 (r + 1), (1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k)) ≤ F ((r : ℝ) / m) := by
    intro r hr
    induction r with
    | zero => simp [hF0]
    | succ r ih =>
      have hsplit : Finset.Ico 1 (r + 1 + 1) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have h1 := ih (by omega)
      have h2 := hleft (r + 1) (by omega) hr
      simp only [Nat.add_sub_cancel] at h2
      linarith
  have htelesc_right : ∀ a : ℕ, m ≤ 2 * a → a ≤ m →
      ∑ k ∈ Finset.Ico a m, (1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k)) ≤ π - F ((a : ℝ) / m) := by
    intro a ha ham
    have hdesc : ∀ d : ℕ, a + d = m →
        ∑ k ∈ Finset.Ico a m, (1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k)) ≤ π - F ((a : ℝ) / m) := by
      intro d
      induction d generalizing a with
      | zero =>
        intro hd
        have ha_eq : a = m := by omega
        subst ha_eq
        simp [div_self hmR.ne', hF1]
      | succ d ih =>
        intro hd
        have ham' : a < m := by omega
        have hsplit : Finset.Ico a m = insert a (Finset.Ico (a + 1) m) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have h1 := ih (a + 1) (by omega) (by omega) (by omega)
        have h2 := hright a ha ham'
        linarith
    exact hdesc (m - a) (by omega)
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · -- Even case `m = 2 * r` (`r ≥ 1`).
    have hr1 : 1 ≤ r := by omega
    have hpart : Finset.Ico 1 (2 * r) =
        Finset.Ico 1 r ∪ ({r} ∪ Finset.Ico (r + 1) (2 * r)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [hpart, Finset.sum_union (by simp [Finset.disjoint_left]; omega),
      Finset.sum_union (by simp), Finset.sum_singleton]
    have hL : ∑ k ∈ Finset.Ico 1 r, (1 : ℝ) / √((k : ℝ) * (((2 * r : ℕ) : ℝ) - k)) ≤
        F (((r - 1 : ℕ) : ℝ) / (2 * r : ℕ)) := by
      have h := htelesc_left (r - 1) (by omega)
      rwa [Nat.sub_add_cancel hr1] at h
    have hR : ∑ k ∈ Finset.Ico (r + 1) (2 * r),
        (1 : ℝ) / √((k : ℝ) * (((2 * r : ℕ) : ℝ) - k)) ≤
        π - F (((r + 1 : ℕ) : ℝ) / (2 * r : ℕ)) :=
      htelesc_right (r + 1) (by omega) (by omega)
    have hmid : (1 : ℝ) / √((r : ℝ) * (((2 * r : ℕ) : ℝ) - r)) ≤
        F (((r + 1 : ℕ) : ℝ) / (2 * r : ℕ)) - F (((r - 1 : ℕ) : ℝ) / (2 * r : ℕ)) := by
      have hval : (1 : ℝ) / √((r : ℝ) * (((2 * r : ℕ) : ℝ) - r)) = 1 / (r : ℝ) := by
        have hrR : (0 : ℝ) < r := Nat.cast_pos.2 hr1
        have hsq : (r : ℝ) * (((2 * r : ℕ) : ℝ) - r) = (r : ℝ) ^ 2 := by push_cast; ring
        rw [hsq, Real.sqrt_sq hrR.le]
      have hdiff_eq : ((r + 1 : ℕ) : ℝ) / (2 * r : ℕ) - ((r - 1 : ℕ) : ℝ) / (2 * r : ℕ) =
          1 / (r : ℝ) := by
        have hrR : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr1).ne'
        rw [Nat.cast_sub hr1]; push_cast; field_simp [hrR]; ring
      have h2ge := two_mul_arcsin_sqrt_sub_ge (a := ((r - 1 : ℕ) : ℝ) / (2 * r : ℕ))
        (b := ((r + 1 : ℕ) : ℝ) / (2 * r : ℕ)) (M := 2) (by positivity)
        (by
          rw [Nat.cast_sub hr1]; push_cast
          apply div_lt_div_of_pos_right _ (by positivity : (0 : ℝ) < 2 * (r : ℝ))
          linarith)
        (div_le_one_of_le₀ (by exact_mod_cast (by omega : r + 1 ≤ 2 * r)) (by positivity))
        fun c hc => by
          have hc0 : 0 < c := lt_of_le_of_lt (by positivity) hc.1
          have hc1 : c < 1 := lt_of_lt_of_le hc.2
            (div_le_one_of_le₀ (by exact_mod_cast (by omega : r + 1 ≤ 2 * r)) (by positivity))
          have hquarter : c * (1 - c) ≤ 1 / 4 := by nlinarith [sq_nonneg (c - 1 / 2)]
          have hsq : √(c * (1 - c)) ≤ 1 / 2 := by
            calc √(c * (1 - c)) ≤ √((1 / 2 : ℝ) ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith)
              _ = 1 / 2 := Real.sqrt_sq (by norm_num)
          rw [le_div_iff₀ (Real.sqrt_pos.2 (mul_pos hc0 (sub_pos.2 hc1)))]
          linarith
      rw [hdiff_eq] at h2ge
      have hrpos : (0 : ℝ) < 1 / (r : ℝ) := by positivity
      linarith
    linarith
  · -- Odd case `m = 2 * r + 1` (`r ≥ 1`).
    have hpart : Finset.Ico 1 (2 * r + 1) =
        Finset.Ico 1 (r + 1) ∪ Finset.Ico (r + 1) (2 * r + 1) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
    rw [hpart, Finset.sum_union (by simp [Finset.disjoint_left]; omega)]
    have hL := htelesc_left r (by omega)
    have hR := htelesc_right (r + 1) (by omega) (by omega)
    have hgap : F ((r : ℝ) / (2 * r + 1 : ℕ)) ≤ F (((r + 1 : ℕ) : ℝ) / (2 * r + 1 : ℕ)) :=
      hFmono ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : r ≤ 2 * r + 1))
        (by positivity)⟩
        ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast (by omega : r + 1 ≤ 2 * r + 1))
        (by positivity)⟩
        (div_le_div_of_nonneg_right (by exact_mod_cast (by omega : r ≤ r + 1)) (by positivity))
    linarith

/-- Pointwise Stirling upper bound on each interior term `1 ≤ k < m` of Maurer's sum. -/
private theorem choose_mul_pow_le_stirling {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k < m) :
    (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k) ≤
      Real.exp (1 / (12 * (m : ℝ))) / √(2 * π) * √m *
        ((1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k))) := by
  have hm : 0 < m := by omega
  have hmk : 0 < m - k := by omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hkR : (0 : ℝ) < k := Nat.cast_pos.2 hk1
  have hmkR : (0 : ℝ) < (m - k : ℕ) := Nat.cast_pos.2 hmk
  have hsub : (1 : ℝ) - (k : ℝ) / m = ((m - k : ℕ) : ℝ) / m := by
    rw [Nat.cast_sub hkm.le]; field_simp [hmR.ne']
  have hchoose : (m.choose k : ℝ) =
      (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) := by
    have h := Nat.choose_mul_factorial_mul_factorial hkm.le
    have hR : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast h
    have hden : (k.factorial : ℝ) * ((m - k).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hden]
    linarith
  have hm_up := factorial_le_stirling_mul_exp hm
  have hk_lo := Stirling.le_factorial_stirling k
  have hmk_lo := Stirling.le_factorial_stirling (m - k)
  have hden_lo : 0 < (√(2 * π * k) * (k / Real.exp 1) ^ k) *
      (√(2 * π * (m - k : ℕ)) * ((m - k : ℕ) / Real.exp 1) ^ (m - k)) := by positivity
  have hratio : (m.factorial : ℝ) / ((k.factorial : ℝ) * ((m - k).factorial : ℝ)) ≤
      (√(2 * π * m) * (m / Real.exp 1) ^ m * Real.exp (1 / (12 * (m : ℝ)))) /
      ((√(2 * π * k) * (k / Real.exp 1) ^ k) *
        (√(2 * π * (m - k : ℕ)) * ((m - k : ℕ) / Real.exp 1) ^ (m - k))) :=
    div_le_div₀ (by positivity) hm_up hden_lo
      (mul_le_mul hk_lo hmk_lo (by positivity) (by positivity))
  have hpow_nonneg : 0 ≤ ((k : ℝ) / m) ^ k * (((m - k : ℕ) : ℝ) / m) ^ (m - k) := by positivity
  rw [hsub, hchoose, mul_assoc]
  refine (mul_le_mul_of_nonneg_right hratio hpow_nonneg).trans_eq ?_
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hpow_m : (m : ℝ) ^ m = (m : ℝ) ^ k * (m : ℝ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkm.le]
  have hpow_e : (Real.exp 1) ^ m = (Real.exp 1) ^ k * (Real.exp 1) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkm.le]
  have hsq1 : √(2 * π * (m : ℝ)) = √(2 * π) * √m := Real.sqrt_mul (by positivity) _
  have hsq2 : √(2 * π * (k : ℝ)) = √(2 * π) * √k := Real.sqrt_mul (by positivity) _
  have hsq3 : √(2 * π * ((m - k : ℕ) : ℝ)) = √(2 * π) * √((m - k : ℕ) : ℝ) :=
    Real.sqrt_mul (by positivity) _
  have hsq4 : √((k : ℝ) * ((m : ℝ) - k)) = √k * √((m - k : ℕ) : ℝ) := by
    rw [← Nat.cast_sub hkm.le, Real.sqrt_mul hkR.le]
  rw [div_pow, div_pow, div_pow, div_pow, div_pow, hpow_m, hpow_e, hsq1, hsq2, hsq3, hsq4]
  have h2pi : √(2 * π) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  have hsk : √k ≠ 0 := (Real.sqrt_pos.2 hkR).ne'
  have hsmk : √((m - k : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.2 hmkR).ne'
  have hkm_pow : ((m - k : ℕ) : ℝ) ^ (m - k) ≠ 0 := (pow_pos hmkR _).ne'
  have hk_pow : (k : ℝ) ^ k ≠ 0 := (pow_pos hkR _).ne'
  have hm_pow1 : (m : ℝ) ^ k ≠ 0 := (pow_pos hmR _).ne'
  have hm_pow2 : (m : ℝ) ^ (m - k) ≠ 0 := (pow_pos hmR _).ne'
  have he1 : (Real.exp 1) ^ k ≠ 0 := pow_ne_zero _ he
  have he2 : (Real.exp 1) ^ (m - k) ≠ 0 := pow_ne_zero _ he
  field_simp [h2pi, hsk, hsmk, hkm_pow, hk_pow, hm_pow1, hm_pow2, he1, he2]

/-- **Maurer's sharp combinatorial bound (`main.tex:888`, Maurer 2004 Theorem 1 extended to all
`m ≥ 1`)**: `∑_{k=0}^m C(m, k) (k/m)^k (1 - k/m)^{m-k} ≤ 2√m` for every `m ≥ 1`. -/
theorem sum_choose_mul_pow_le_two_sqrt {m : ℕ} (hm : 0 < m) :
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k) ≤ 2 * √m := by
  by_cases hm8 : 8 ≤ m
  · -- Analytic proof for `m ≥ 8`: endpoints give `2`, interior gives `≤ exp(1/(12m)) √(πm/2)`.
    have hsplit : Finset.range (m + 1) = insert 0 (insert m (Finset.Ico 1 m)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have h0mem : (0 : ℕ) ∉ insert m (Finset.Ico 1 m) := by simp; omega
    have hmmem : m ∉ Finset.Ico 1 m := by simp
    rw [hsplit, Finset.sum_insert h0mem, Finset.sum_insert hmmem]
    have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hterm0 : (m.choose 0 : ℝ) * (((0 : ℕ) : ℝ) / m) ^ 0 *
        (1 - ((0 : ℕ) : ℝ) / m) ^ (m - 0) = 1 := by
      simp
    have htermm : (m.choose m : ℝ) * ((m : ℝ) / m) ^ m * (1 - (m : ℝ) / m) ^ (m - m) = 1 := by
      simp [div_self hmR.ne']
    rw [hterm0, htermm]
    have hint_le : ∑ k ∈ Finset.Ico 1 m,
        (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k) ≤
        Real.exp (1 / (12 * (m : ℝ))) * √(π * m / 2) := by
      calc ∑ k ∈ Finset.Ico 1 m,
            (m.choose k : ℝ) * ((k : ℝ) / m) ^ k * (1 - (k : ℝ) / m) ^ (m - k)
          ≤ ∑ k ∈ Finset.Ico 1 m,
              (Real.exp (1 / (12 * (m : ℝ))) / √(2 * π) * √m) *
                ((1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k))) :=
            Finset.sum_le_sum fun k hk =>
              choose_mul_pow_le_stirling (Finset.mem_Ico.1 hk).1 (Finset.mem_Ico.1 hk).2
        _ = (Real.exp (1 / (12 * (m : ℝ))) / √(2 * π) * √m) *
              ∑ k ∈ Finset.Ico 1 m, (1 : ℝ) / √((k : ℝ) * ((m : ℝ) - k)) := by
            rw [← Finset.mul_sum]
        _ ≤ (Real.exp (1 / (12 * (m : ℝ))) / √(2 * π) * √m) * π :=
            mul_le_mul_of_nonneg_left (sum_inv_sqrt_mul_sub_le_pi (by omega)) (by positivity)
        _ = Real.exp (1 / (12 * (m : ℝ))) * √(π * m / 2) := by
            have hpi_eq : π / √(2 * π) * √m = √(π * m / 2) := by
              rw [show π * (m : ℝ) / 2 = (π / 2) * (m : ℝ) from by ring,
                Real.sqrt_mul (by positivity : (0 : ℝ) ≤ π / 2), Real.sqrt_div Real.pi_pos.le,
                Real.sqrt_mul zero_le_two]
              have hsp : √π ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
              have hs2 : √2 ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
              have hpi_sq : √π ^ 2 = π := Real.sq_sqrt Real.pi_pos.le
              field_simp [hsp, hs2]
              rw [hpi_sq]
            calc Real.exp (1 / (12 * (m : ℝ))) / √(2 * π) * √m * π
                = Real.exp (1 / (12 * (m : ℝ))) * (π / √(2 * π) * √m) := by ring
              _ = Real.exp (1 / (12 * (m : ℝ))) * √(π * m / 2) := by rw [hpi_eq]
    have hm8R : (8 : ℝ) ≤ m := by exact_mod_cast hm8
    have hexp_bound : Real.exp (1 / (12 * (m : ℝ))) ≤ 96 / 95 := by
      have hle : 1 / (12 * (m : ℝ)) ≤ 1 / 96 := by
        rw [one_div_le_one_div (by positivity) (by positivity)]; linarith
      have hneg := Real.add_one_le_exp (-(1 / 96 : ℝ))
      have h95 : (95 / 96 : ℝ) ≤ (Real.exp (1 / 96))⁻¹ := by
        rw [← Real.exp_neg]; linarith
      have h96 : Real.exp (1 / 96) ≤ 96 / 95 := by
        have hpos : (0 : ℝ) < Real.exp (1 / 96) := Real.exp_pos _
        rw [le_inv_comm₀ (by positivity) hpos] at h95
        linarith
      exact (Real.exp_le_exp.2 hle).trans h96
    have hsqrt_pi : √(π / 2) ≤ 126 / 100 := by
      have hpi : π < 3.15 := Real.pi_lt_d2
      rw [Real.sqrt_le_left (by norm_num)]
      linarith
    have hsqrt_m_ge : (28 / 10 : ℝ) ≤ √m := by
      rw [Real.le_sqrt (by norm_num) hmR.le]
      linarith
    have hsqrt_split : √(π * m / 2) = √(π / 2) * √m := by
      rw [show π * (m : ℝ) / 2 = (π / 2) * (m : ℝ) from by ring, Real.sqrt_mul (by positivity)]
    have hterm_le : Real.exp (1 / (12 * (m : ℝ))) * √(π * m / 2) ≤
        (96 / 95 : ℝ) * (126 / 100) * √m := by
      rw [hsqrt_split, mul_assoc]
      have h1 := mul_le_mul hexp_bound hsqrt_pi (Real.sqrt_nonneg _) (by positivity)
      nlinarith [Real.sqrt_nonneg (m : ℝ)]
    linarith
  · -- Exact finite verification for `1 ≤ m ≤ 7`.
    have hm_lt : m < 8 := Nat.lt_of_not_ge hm8
    interval_cases m <;>
    · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]
      refine Real.le_sqrt_of_sq_le ?_
      norm_num [Finset.sum_range_succ, Nat.choose]

/-- For `p ∈ [0, 1]` and `m ≥ 1`, the binomial-weighted exponential of `m · binaryKL(k/m, p)` is
bounded by `2√m` (`main.tex:887-888`). -/
theorem sum_choose_mul_exp_binaryKL_le_two_sqrt {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) {m : ℕ}
    (hm : 0 < m) :
    ∑ k ∈ Finset.range (m + 1), (m.choose k : ℝ) *
        (p ^ k * (1 - p) ^ (m - k) * Real.exp (m * Cslib.Probability.binaryKL (k / m) p)) ≤
      2 * √m := by
  have h1le : (1 : ℝ) ≤ 2 * √m := by
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
    have hsq : (1 : ℝ) ≤ √m := by rw [Real.le_sqrt zero_le_one (by linarith)]; linarith
    linarith
  rcases hp.1.eq_or_lt with rfl | hp0
  · have hzero : ∀ k ∈ Finset.range (m + 1), k ≠ 0 →
        (m.choose k : ℝ) * ((0 : ℝ) ^ k * (1 - 0) ^ (m - k) *
          Real.exp (m * Cslib.Probability.binaryKL (k / m) 0)) = 0 := by
      intro k _ hk0
      simp [zero_pow hk0]
    rw [Finset.sum_eq_single 0 hzero (by simp)]
    simp [h1le]
  rcases hp.2.eq_or_lt with rfl | hp1
  · have hzero : ∀ k ∈ Finset.range (m + 1), k ≠ m →
        (m.choose k : ℝ) * ((1 : ℝ) ^ k * (1 - 1) ^ (m - k) *
          Real.exp (m * Cslib.Probability.binaryKL (k / m) 1)) = 0 := by
      intro k hk hkm
      have hlt : k < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) hkm
      simp [zero_pow (Nat.sub_pos_of_lt hlt).ne']
    rw [Finset.sum_eq_single m hzero (by simp)]
    have hmne : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
    simp [div_self hmne, h1le]
  · refine (le_of_eq (Finset.sum_congr rfl fun k hk => ?_)).trans
      (sum_choose_mul_pow_le_two_sqrt hm)
    have hkle : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    set q : ℝ := (k : ℝ) / m
    have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have hmq : (m : ℝ) * q = k := mul_div_cancel₀ _ hmR.ne'
    have hmq' : (m : ℝ) * (1 - q) = ((m - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hkle, mul_one_sub, hmq]
    have hexp_pow : ∀ {y : ℝ} {n : ℕ}, (0 < y ∨ n = 0) → Real.exp (n * Real.log y) = y ^ n := by
      intro y n h
      rcases h with h | rfl
      · rw [← Real.log_pow, Real.exp_log (pow_pos h n)]
      · simp
    have hexp : Real.exp (m * Cslib.Probability.binaryKL q p) =
        (q / p) ^ k * ((1 - q) / (1 - p)) ^ (m - k) := by
      rw [Cslib.Probability.binaryKL_eq_mul_log hp0 hp1, mul_add, ← mul_assoc, ← mul_assoc,
        hmq, hmq', Real.exp_add, hexp_pow, hexp_pow]
      · exact (Nat.eq_zero_or_pos (m - k)).symm.imp (fun h => div_pos
          (pos_of_mul_pos_right (hmq'.symm ▸ Nat.cast_pos.2 h) hmR.le) (sub_pos.2 hp1)) id
      · exact (Nat.eq_zero_or_pos k).symm.imp (fun h => div_pos
          (pos_of_mul_pos_right (hmq.symm ▸ Nat.cast_pos.2 h) hmR.le) hp0) id
    rw [hexp]
    calc (m.choose k : ℝ) * (p ^ k * (1 - p) ^ (m - k) *
            ((q / p) ^ k * ((1 - q) / (1 - p)) ^ (m - k)))
        = (m.choose k : ℝ) * (p * (q / p)) ^ k * ((1 - p) * ((1 - q) / (1 - p))) ^ (m - k) := by
          rw [mul_pow, mul_pow]; ring
      _ = (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) := by
          rw [mul_div_cancel₀ _ hp0.ne', mul_div_cancel₀ _ (sub_pos.2 hp1).ne']

/-- **Maurer's `2√m` exponential-moment inequality (`main.tex:887-888`)**: for i.i.d.
`[0, 1]`-valued random variables `X (ω i)` indexed by a nonempty finite type `ι` of cardinality
`m = card ι ≥ 1`, `𝔼[exp(m · binaryKL (mean ‖ 𝔼 X))] ≤ 2√m`. -/
theorem lintegral_exp_mul_binaryKL_sum_div_le_two_sqrt {ι Ω : Type*} [Fintype ι]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hcard : 0 < Fintype.card ι) (hXm : Measurable X) (hX : ∀ ω, X ω ∈ Icc (0 : ℝ) 1) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (Fintype.card ι *
        Cslib.Probability.binaryKL ((∑ i, X (ω i)) / Fintype.card ι) (∫ ω, X ω ∂μ)))
      ∂Measure.pi (fun _ : ι => μ) ≤ ENNReal.ofReal (2 * √(Fintype.card ι)) := by
  have hXi : Integrable X μ := Integrable.of_mem_Icc 0 1 hXm.aemeasurable (ae_of_all _ hX)
  have hp : (∫ ω, X ω ∂μ) ∈ Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun ω => (hX ω).1, by
      simpa using integral_mono hXi (integrable_const 1) fun ω => (hX ω).2⟩
  refine (Cslib.Probability.lintegral_ofReal_comp_sum_div_le
    (Cslib.Probability.convexOn_exp_mul_binaryKL hp (Nat.cast_nonneg _))
    (fun _ => (Real.exp_pos _).le) hXm hX).trans (ENNReal.ofReal_le_ofReal ?_)
  exact sum_choose_mul_exp_binaryKL_le_two_sqrt hp hcard

end MaurerTwoSqrt

section BinaryKLJensenAE

/-- Almost-everywhere boundary version of Jensen's inequality for `binaryKL`: extends
`Cslib.Probability.binaryKL_integral_le_integral` to allow `p x = 0 → q x = 0` and
`p x = 1 → q x = 1` to hold `μ`-almost everywhere (essential for uncountable hypothesis spaces). -/
theorem binaryKL_integral_le_integral_ae {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {q p : α → ℝ}
    (hq : ∀ x, q x ∈ Icc (0 : ℝ) 1) (hp : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (h0 : ∀ᵐ x ∂μ, p x = 0 → q x = 0) (h1 : ∀ᵐ x ∂μ, p x = 1 → q x = 1)
    (hqm : AEMeasurable q μ) (hpm : AEMeasurable p μ)
    (hkl : Integrable (fun x => Cslib.Probability.binaryKL (q x) (p x)) μ) :
    Cslib.Probability.binaryKL (∫ x, q x ∂μ) (∫ x, p x ∂μ) ≤
      ∫ x, Cslib.Probability.binaryKL (q x) (p x) ∂μ := by
  classical
  let q' : α → ℝ := fun x => if p x = 0 ∨ p x = 1 then p x else q x
  have hae : q' =ᵐ[μ] q := by
    filter_upwards [h0, h1] with x hx0 hx1
    simp only [q']
    split_ifs with h
    · rcases h with h | h
      · rw [h, hx0 h]
      · rw [h, hx1 h]
    · rfl
  have hq' : ∀ x, q' x ∈ Icc (0 : ℝ) 1 := by
    intro x; simp only [q']; split_ifs; exacts [hp x, hq x]
  have h0' : ∀ x, p x = 0 → q' x = 0 := by
    intro x hx; simp [q', hx]
  have h1' : ∀ x, p x = 1 → q' x = 1 := by
    intro x hx; simp [q', hx]
  have hkl_ae : (fun x => Cslib.Probability.binaryKL (q' x) (p x)) =ᵐ[μ]
      fun x => Cslib.Probability.binaryKL (q x) (p x) :=
    hae.mono fun x hx => by simp [hx]
  have hmain := Cslib.Probability.binaryKL_integral_le_integral hq' hp h0' h1'
    (hqm.congr hae.symm) hpm (hkl.congr hkl_ae.symm)
  rwa [integral_congr_ae hae, integral_congr_ae hkl_ae] at hmain

end BinaryKLJensenAE

end Papers.arxiv_2510_25569
