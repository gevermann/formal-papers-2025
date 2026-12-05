module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farshid Jafarpour, "Exactly Solvable
   Population Model with Square-Root Growth Noise and Cell-Size Regulation", arXiv:2512.05190
   (v2), https://arxiv.org/abs/2512.05190, DOI: https://doi.org/10.1103/tld7-xr8p. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2512_05190.BellmanHarris

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
import PaperLib.InformationTheory.Entropy.Gamma
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Real

/-!
# Conditioned Generation-Time Asymptotics and Growth-Rate Variability

Small-noise asymptotics for the conditioned generation-time mean and variance (Section 3.2) and
growth-rate variability limit (Section 6) of Farshid Jafarpour, "Exactly Solvable Population Model
with Square-Root Growth Noise and Cell-Size Regulation" (`arXiv:2512.05190v2`), proved under
standard Lean axioms.

## Main declarations

- `genTimeMean` & `genTimeVar`: conditioned generation-time mean and variance for dividing cells.
- `genTimeMean_asymptotic`: small-`σ` expansion `ln 2 + σ² / 2 + (3 / 4) * σ⁴ + O(σ⁶)`.
- `genTimeVar_asymptotic`: small-`σ` expansion `σ² + 3 * σ⁴ + O(σ⁶)`.
- `tendsto_genTimeCV_div_sigma` & `tendsto_genTimeCV_div_sigma'`: leading-order variability
  approximation `(√Var(T) / ⟨T⟩) / σ → 1 / ln 2`.

## Source correspondence

- `main.tex`, Section 3.2 (`\label{eq:gen_time_mean_var}`, Eq. 19,
  `main.tex:198-201`) and Section 6 (`main.tex:419-427`, Eqs. 55–56).
-/

namespace Papers.arxiv_2512_05190

open Asymptotics Filter MeasureTheory Real Set Topology
open scoped Interval

public section

/-- Conditioned generation-time mean for cells that divide. -/
noncomputable def genTimeMean (σ : ℝ) : ℝ :=
  deriv (fun p ↦ genTimeLaplace σ 1 2 (-p) / divProb σ) 0

@[simp] lemma genTimeMean_apply (σ : ℝ) :
    genTimeMean σ = deriv (fun p ↦ genTimeLaplace σ 1 2 (-p) / divProb σ) 0 := by
  unfold genTimeMean; rfl

/-- Conditioned generation-time variance for cells that divide. -/
noncomputable def genTimeVar (σ : ℝ) : ℝ :=
  deriv (deriv (fun p ↦ genTimeLaplace σ 1 2 (-p) / divProb σ)) 0 - (genTimeMean σ) ^ 2

@[simp] lemma genTimeVar_apply (σ : ℝ) :
    genTimeVar σ = deriv (deriv (fun p ↦ genTimeLaplace σ 1 2 (-p) / divProb σ)) 0 -
      (genTimeMean σ) ^ 2 := by
  unfold genTimeVar; rfl

/-! ### Euler Integral Representation and Parameter Derivatives -/

private noncomputable def eulerGenKernel (x p : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, exp (-x * t) * t ^ p * (1 - t) ^ (-p)
private noncomputable def eulerDomBound (t : ℝ) : ℝ :=
  4096 * (t ^ ((1 / 8 : ℝ) - 1) * (1 - t) ^ ((1 / 8 : ℝ) - 1))
private lemma zero_mem_half_Ioo : (0 : ℝ) ∈ Ioo (-1 / 2 : ℝ) (1 / 2) := ⟨by norm_num, by norm_num⟩
private lemma rpow_neg_eighth_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1 / 8 : ℝ))) ^ 2 = x ^ (-(1 / 4 : ℝ)) := by
  rw [← rpow_natCast, ← rpow_mul hx]; norm_num
private lemma neg_log_le_eight {t : ℝ} (ht : 0 < t) : -log t ≤ 8 * t ^ (-(1 / 8 : ℝ)) := by
  have h := log_le_sub_one_of_pos (rpow_pos_of_pos ht (-(1 / 8 : ℝ)))
  rw [log_rpow ht] at h; linarith
private lemma abs_log_div_one_sub_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |log (t / (1 - t))| ≤ 8 * (t ^ (-(1 / 8 : ℝ)) + (1 - t) ^ (-(1 / 8 : ℝ))) := by
  have hb : ∀ {x : ℝ}, 0 < x → x < 1 → |log x| ≤ 8 * x ^ (-(1 / 8 : ℝ)) := fun hx0 hx1 ↦ by
    rw [abs_of_neg (log_neg hx0 hx1)]; exact neg_log_le_eight hx0
  rw [log_div ht.1.ne' (sub_pos.mpr ht.2).ne']
  linarith [abs_sub (log t) (log (1 - t)), hb ht.1 ht.2,
    hb (sub_pos.mpr ht.2) (by linarith [ht.1])]
private lemma abs_log_div_one_sub_sq_le {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    (log (t / (1 - t))) ^ 2 ≤ 128 * (t ^ (-(1 / 4 : ℝ)) + (1 - t) ^ (-(1 / 4 : ℝ))) := by
  have := sq_abs (log (t / (1 - t))) ▸ pow_le_pow_left₀ (abs_nonneg _)
    (abs_log_div_one_sub_le ht) 2
  rw [← rpow_neg_eighth_sq ht.1.le, ← rpow_neg_eighth_sq (sub_pos.mpr ht.2).le]
  nlinarith [sq_nonneg (t ^ (-(1 / 8 : ℝ)) - (1 - t) ^ (-(1 / 8 : ℝ)))]
private lemma integrable_eulerGenKernel_bound : IntervalIntegrable eulerDomBound volume 0 1 :=
  (TauCeti.intervalIntegrable_rpow_mul_one_sub_rpow (a := 1 / 8) (b := 1 / 8)
    (by norm_num) (by norm_num) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩).const_mul 4096
private lemma one_le_c_rpow_sum {c a : ℝ} (hc : 1 ≤ c) (ha : a ≤ 0) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : 1 ≤ c * (t ^ a + (1 - t) ^ a) := by
  have := one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2.le ha
  have := rpow_nonneg (sub_pos.mpr ht.2).le a; nlinarith
private lemma rpow_euler_dom_le {t p : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) {A B : ℝ}
    (hA : A ≤ 128 * (t ^ (-(1 / 4 : ℝ)) + (1 - t) ^ (-(1 / 4 : ℝ))))
    (hB : B ≤ 8 * (t ^ (-(1 / 8 : ℝ)) + (1 - t) ^ (-(1 / 8 : ℝ)))) (hB_nn : 0 ≤ B) :
    A * B * t ^ p * (1 - t) ^ (-p) ≤ eulerDomBound t := by
  have ht0 := ht.1; have ht1 := ht.2; have h1t := sub_pos.mpr ht1
  have hs : ∀ {r : ℝ}, r ≤ 0 → t ^ r + (1 - t) ^ r ≤ 2 * (t ^ r * (1 - t) ^ r) := fun hr ↦ by
    have := one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1.le hr
    have := one_le_rpow_of_pos_of_le_one_of_nonpos h1t (by linarith) hr; nlinarith
  have hr : ∀ {x : ℝ}, 0 < x →
      x ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 8 : ℝ)) * x ^ (-1 / 2 : ℝ) = x ^ ((1 / 8 : ℝ) - 1) :=
    fun hx ↦ by rw [← rpow_add hx, ← rpow_add hx]; congr 1; norm_num
  have hM := mul_le_mul (mul_le_mul
      (hA.trans <| mul_le_mul_of_nonneg_left (hs (by norm_num)) (by norm_num))
      (hB.trans <| mul_le_mul_of_nonneg_left (hs (by norm_num)) (by norm_num))
      hB_nn (by positivity))
    (mul_le_mul (rpow_le_rpow_of_exponent_ge ht0 ht1.le (hp.1.le : (-1 / 2 : ℝ) ≤ p))
      (rpow_le_rpow_of_exponent_ge h1t (by linarith) (by linarith [hp.2] : (-1 / 2 : ℝ) ≤ -p))
      (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [mul_assoc (A * B)]
  exact hM.trans_eq (by dsimp [eulerDomBound]; rw [← hr ht0, ← hr h1t]; ring)
private lemma ae_Ioo_of_Ioc : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_iff.mpr <| measure_mono_null
    (s := {t : ℝ | ¬ t ≠ 1}) (fun _ h ↦ by simpa using h) (measure_singleton (1 : ℝ))]
    with t h h1; exact ⟨h.1, lt_of_le_of_ne h.2 h1⟩
private lemma ae_uIoc_Ioo : ∀ᵐ t ∂volume.restrict (Ι (0 : ℝ) 1), t ∈ Ioo (0 : ℝ) 1 :=
  (Set.uIoc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).symm ▸ ae_Ioo_of_Ioc
private lemma abs_exp_neg_mul_le_one {y t : ℝ} (hy : 0 ≤ y) (ht : 0 ≤ t) :
    |exp (-y * t)| ≤ 1 := by rw [abs_of_pos (exp_pos _), exp_le_one_iff]; nlinarith
private lemma abs_exp_neg_mul_log_le {y t : ℝ} (hy : 0 ≤ y) (ht : t ∈ Ioo (0 : ℝ) 1) :
    |exp (-y * t) * log (t / (1 - t))| ≤
      128 * (t ^ (-(1 / 4 : ℝ)) + (1 - t) ^ (-(1 / 4 : ℝ))) := by
  have := abs_exp_neg_mul_le_one hy ht.1.le; have := abs_log_div_one_sub_le ht
  have hp : ∀ {x : ℝ}, 0 < x → x ≤ 1 → x ^ (-(1 / 8 : ℝ)) ≤ x ^ (-(1 / 4 : ℝ)) :=
    fun hx hx1 ↦ rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num)
  have := hp ht.1 ht.2.le; have := hp (sub_pos.mpr ht.2) (by linarith [ht.1])
  rw [abs_mul]; nlinarith [abs_nonneg (log (t / (1 - t)))]
private lemma eulerWeighted_integrable {g : ℝ → ℝ} (hg : Measurable g)
    (hb : ∀ t ∈ Ioo (0 : ℝ) 1, |g t| ≤ 128 * (t ^ (-(1 / 4 : ℝ)) + (1 - t) ^ (-(1 / 4 : ℝ))))
    {p : ℝ} (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    IntegrableOn (fun t : ℝ ↦ g t * t ^ p * (1 - t) ^ (-p)) (Ioc 0 1) volume := by
  refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    integrable_eulerGenKernel_bound).mono' (by fun_prop) ?_
  filter_upwards [ae_Ioo_of_Ioc] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos ht.1 _),
    abs_of_pos (rpow_pos_of_pos (sub_pos.mpr ht.2) _)]
  simpa only [mul_one] using rpow_euler_dom_le ht hp (hb t ht)
    (one_le_c_rpow_sum (c := 8) (a := -(1 / 8)) (by norm_num) (by norm_num) ht) zero_le_one
private lemma hasDerivAt_eulerWeighted_Ioo {g : ℝ → ℝ} (hg_m : Measurable g)
    (hg_b : ∀ t ∈ Ioo (0 : ℝ) 1, |g t| ≤ 128 * (t ^ (-(1 / 4 : ℝ)) + (1 - t) ^ (-(1 / 4 : ℝ)))) :
    ∀ p ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun q : ℝ ↦ ∫ t in (0 : ℝ)..1, g t * t ^ q * (1 - t) ^ (-q))
        (∫ t in (0 : ℝ)..1, g t * log (t / (1 - t)) * t ^ p * (1 - t) ^ (-p)) p := fun p₀ hp₀ ↦ by
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (x₀ := p₀)
    (F := fun p t ↦ g t * t ^ p * (1 - t) ^ (-p))
    (F' := fun p t ↦ g t * log (t / (1 - t)) * t ^ p * (1 - t) ^ (-p))
    (s := Ioo (-1 / 2 : ℝ) (1 / 2)) (bound := eulerDomBound) (isOpen_Ioo.mem_nhds hp₀)
    (Eventually.of_forall fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
    (eulerWeighted_integrable hg_m hg_b hp₀) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      integrable_eulerGenKernel_bound) ?_
  · simpa only [← intervalIntegral.integral_of_le zero_le_one] using hd.2
  · filter_upwards [ae_Ioo_of_Ioc] with t ht p hp
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (rpow_pos_of_pos ht.1 _),
      abs_of_pos (rpow_pos_of_pos (sub_pos.mpr ht.2) _)]
    exact rpow_euler_dom_le ht hp (hg_b t ht) (abs_log_div_one_sub_le ht) (abs_nonneg _)
  · filter_upwards [ae_Ioo_of_Ioc] with t ht p _
    refine ((((hasDerivAt_id p).const_rpow ht.1).const_mul (g t)).mul
      ((hasDerivAt_id p).neg.const_rpow (sub_pos.mpr ht.2))).congr_deriv ?_
    rw [log_div ht.1.ne' (sub_pos.mpr ht.2).ne']; simp only [id_eq, Pi.neg_apply]; ring
private lemma hasDerivAt_eulerGenKernel {y : ℝ} (hy : 0 ≤ y) {p : ℝ}
    (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : HasDerivAt (eulerGenKernel y)
      (∫ t in (0 : ℝ)..1, exp (-y * t) * log (t / (1 - t)) * t ^ p * (1 - t) ^ (-p)) p :=
  hasDerivAt_eulerWeighted_Ioo (g := fun t ↦ exp (-y * t)) (by fun_prop)
    (fun t ht ↦ (abs_exp_neg_mul_le_one hy ht.1.le).trans
      (one_le_c_rpow_sum (c := 128) (a := -(1 / 4)) (by norm_num) (by norm_num) ht)) p hp
private lemma hasDerivAt_deriv_eulerGenKernel {y : ℝ} (hy : 0 ≤ y) {p : ℝ}
    (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) : HasDerivAt (deriv (eulerGenKernel y))
      (∫ t in (0 : ℝ)..1, exp (-y * t) * (log (t / (1 - t))) ^ 2 * t ^ p * (1 - t) ^ (-p)) p :=
  ((hasDerivAt_eulerWeighted_Ioo (g := fun t ↦ exp (-y * t) * log (t / (1 - t))) (by fun_prop)
      (fun _ ht ↦ abs_exp_neg_mul_log_le hy ht) p hp).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds hp) fun _ hq ↦ (hasDerivAt_eulerGenKernel hy hq).deriv)
    ).congr_deriv (intervalIntegral.integral_congr fun _ _ ↦ by ring)
private lemma kummerM_eq_gamma_mul_euler {p y : ℝ} (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    kummerM (1 + p) 2 (-y) =
      (Gamma 2 / (Gamma (1 + p) * Gamma (2 - (1 + p)))) * eulerGenKernel y p ∧
      0 < Gamma 2 / (Gamma (1 + p) * Gamma (2 - (1 + p))) :=
  ⟨(kummerM_eq_euler_integral (by linarith [hp.1]) (by linarith [hp.2]) (-y)).trans
      (congr_arg _ (intervalIntegral.integral_congr fun _ _ ↦ by ring_nf)),
    div_pos (Gamma_pos_of_pos two_pos)
      (mul_pos (Gamma_pos_of_pos (by linarith [hp.1])) (Gamma_pos_of_pos (by linarith [hp.2])))⟩
private lemma eulerGenKernel_pos {y p : ℝ} (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    0 < eulerGenKernel y p :=
  have ⟨heq, hG⟩ := kummerM_eq_gamma_mul_euler (y := y) hp
  (mul_pos_iff_of_pos_left hG).mp <|
    heq ▸ kummerM_pos (a := 1 + p) (b := 2) (by linarith [hp.1]) (by linarith [hp.2]) (-y)
private lemma genTimeLaplace_div_divProb_eq_euler {σ p : ℝ} (hp : p ∈ Ioo (-1 / 2 : ℝ) (1 / 2)) :
    genTimeLaplace σ 1 2 (-p) / divProb σ =
      (eulerGenKernel (2 / σ ^ 2) 0 / eulerGenKernel (1 / σ ^ 2) 0) *
        (eulerGenKernel (1 / σ ^ 2) p / eulerGenKernel (2 / σ ^ 2) p) := by
  have hratio : ∀ q ∈ Ioo (-1 / 2 : ℝ) (1 / 2), genTimeLaplace σ 1 2 (-q) =
      (1 / 2) * (eulerGenKernel (1 / σ ^ 2) q / eulerGenKernel (2 / σ ^ 2) q) := fun q hq ↦ by
    obtain ⟨h1, hG⟩ := kummerM_eq_gamma_mul_euler (y := 1 / σ ^ 2) hq
    obtain ⟨h2, _⟩ := kummerM_eq_gamma_mul_euler (y := 2 / σ ^ 2) hq
    simp only [genTimeLaplace_apply, sub_neg_eq_add, neg_div, h1, h2, mul_div_assoc,
      mul_div_mul_left _ _ hG.ne']
  rw [hratio p hp, show divProb σ = (1 / 2) * (eulerGenKernel (1 / σ ^ 2) 0 /
    eulerGenKernel (2 / σ ^ 2) 0) by simpa [divProb_apply] using hratio 0 zero_mem_half_Ioo]
  field_simp [(eulerGenKernel_pos zero_mem_half_Ioo).ne', (eulerGenKernel_pos hp).ne']
private lemma genTimeMean_var_eq_euler (σ : ℝ) :
    genTimeMean σ = deriv (eulerGenKernel (1 / σ ^ 2)) 0 / eulerGenKernel (1 / σ ^ 2) 0 -
        deriv (eulerGenKernel (2 / σ ^ 2)) 0 / eulerGenKernel (2 / σ ^ 2) 0 ∧
    genTimeVar σ =
      (deriv (deriv (eulerGenKernel (1 / σ ^ 2))) 0 / eulerGenKernel (1 / σ ^ 2) 0 -
        (deriv (eulerGenKernel (1 / σ ^ 2)) 0 / eulerGenKernel (1 / σ ^ 2) 0) ^ 2) -
      (deriv (deriv (eulerGenKernel (2 / σ ^ 2))) 0 / eulerGenKernel (2 / σ ^ 2) 0 -
        (deriv (eulerGenKernel (2 / σ ^ 2)) 0 / eulerGenKernel (2 / σ ^ 2) 0) ^ 2) := by
  let f := eulerGenKernel (1 / σ ^ 2); let g := eulerGenKernel (2 / σ ^ 2)
  have h0 := zero_mem_half_Ioo
  have hk : ∀ {y p : ℝ}, 0 ≤ y → p ∈ Ioo (-1 / 2 : ℝ) (1 / 2) →
      HasDerivAt (eulerGenKernel y) (deriv (eulerGenKernel y) p) p :=
    fun hy hp ↦ (hasDerivAt_eulerGenKernel hy hp).differentiableAt.hasDerivAt
  have hd_at : ∀ p ∈ Ioo (-1 / 2 : ℝ) (1 / 2),
      HasDerivAt (fun q ↦ genTimeLaplace σ 1 2 (-q) / divProb σ)
        ((g 0 / f 0) * ((deriv f p * g p - f p * deriv g p) / g p ^ 2)) p := fun p hp ↦
    (((hk (by positivity) hp).div (hk (by positivity) hp) (eulerGenKernel_pos hp).ne').const_mul
      (g 0 / f 0)).congr_of_eventuallyEq (Eventually.mono (isOpen_Ioo.mem_nhds hp)
        fun _ hq ↦ genTimeLaplace_div_divProb_eq_euler (σ := σ) hq)
  have hmean : genTimeMean σ = deriv f 0 / f 0 - deriv g 0 / g 0 := by
    rw [genTimeMean_apply, (hd_at 0 h0).deriv]; dsimp only [f, g]
    field_simp [(eulerGenKernel_pos h0).ne']
  have hdf : HasDerivAt f (deriv f 0) 0 := hk (by positivity) h0
  have hdg : HasDerivAt g (deriv g 0) 0 := hk (by positivity) h0
  have hk2 : ∀ {y : ℝ}, 0 ≤ y →
      HasDerivAt (deriv (eulerGenKernel y)) (deriv (deriv (eulerGenKernel y)) 0) 0 :=
    fun hy ↦ (hasDerivAt_deriv_eulerGenKernel hy h0).differentiableAt.hasDerivAt
  have hdf2 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := hk2 (by positivity)
  have hdg2 : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hk2 (by positivity)
  have hdg_sq : HasDerivAt (fun q ↦ g q ^ 2) (2 * g 0 * deriv g 0) 0 :=
    (hdg.pow 2).congr_deriv (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
  have hd2 := (((((hdf2.mul hdg).sub (hdf.mul hdg2)).div hdg_sq
      (pow_ne_zero 2 (eulerGenKernel_pos h0).ne')).const_mul (g 0 / f 0))).congr_of_eventuallyEq
    (Eventually.mono (isOpen_Ioo.mem_nhds h0) fun p hp ↦ (hd_at p hp).deriv)
  refine ⟨hmean, ?_⟩; rw [genTimeVar_apply, hd2.deriv, hmean]
  dsimp only [f, g, Pi.sub_apply, Pi.mul_apply]; field_simp [(eulerGenKernel_pos h0).ne']; ring

/-! ### Logarithmic Substitution and Moment Reduction -/

private noncomputable def kernelJ0 (y : ℝ) : ℝ := y * eulerGenKernel y 0
private noncomputable def kernelM (k : ℕ) (y : ℝ) : ℝ :=
  y * ∫ t in (0 : ℝ)..1, exp (-y * t) * (log (y * t) - log (1 - t)) ^ k
private lemma log_mul_sub_log_one_sub {y t : ℝ} (hy : 0 < y) (ht : t ∈ Ioo (0 : ℝ) 1) :
    log (y * t) - log (1 - t) = log y + log (t / (1 - t)) := by
  rw [log_mul hy.ne' ht.1.ne', log_div ht.1.ne' (sub_pos.mpr ht.2).ne']; ring
private lemma kernelJ0_eq {y : ℝ} (hy : 0 < y) : kernelJ0 y = 1 - exp (-y) := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ -exp (-y * s) / y) (exp (-y * t)) t := fun t _ ↦
    ((((hasDerivAt_id' t).const_mul (-y)).exp).neg.div_const y).congr_deriv
      (by field_simp [hy.ne'])
  rw [kernelJ0, show eulerGenKernel y 0 = ∫ t in (0 : ℝ)..1, exp (-y * t) from
      intervalIntegral.integral_congr fun _ _ ↦ by simp [rpow_zero],
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1)]
  simp only [mul_one, mul_zero, exp_zero]; field_simp [hy.ne']; ring
private lemma intervalIntegrable_exp_mul_log_pow {y : ℝ} (hy : 0 ≤ y) :
    IntervalIntegrable (fun t : ℝ ↦ exp (-y * t)) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ ↦ exp (-y * t) * log (t / (1 - t))) volume 0 1 ∧
      IntervalIntegrable (fun t : ℝ ↦ exp (-y * t) * (log (t / (1 - t))) ^ 2) volume 0 1 := by
  have hi : ∀ {g : ℝ → ℝ}, Measurable g →
      (∀ t ∈ Ioo (0 : ℝ) 1, |g t| ≤ 128 * (t ^ (-(1 / 4 : ℝ)) + (1 - t) ^ (-(1 / 4 : ℝ)))) →
      IntervalIntegrable g volume 0 1 := fun hm hb ↦
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((eulerWeighted_integrable hm hb zero_mem_half_Ioo).congr_fun
        (fun _ _ ↦ by simp only [rpow_zero, neg_zero, mul_one]) measurableSet_Ioc)
  refine ⟨(continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 1,
    hi (by fun_prop) fun _ ht ↦ abs_exp_neg_mul_log_le hy ht, hi (by fun_prop) fun t ht ↦ ?_⟩
  rw [abs_mul, abs_of_nonneg (sq_nonneg (log (t / (1 - t))))]
  exact (mul_le_of_le_one_left (sq_nonneg _) (abs_exp_neg_mul_le_one hy ht.1.le)).trans
    (abs_log_div_one_sub_sq_le ht)
private lemma intervalIntegrable_shifted_logs {y : ℝ} (hy : 0 < y) {k : ℕ}
    (hk : k = 1 ∨ k = 2) : IntervalIntegrable
      (fun t : ℝ ↦ exp (-y * t) * (log (y * t) - log (1 - t)) ^ k) volume 0 1 := by
  obtain ⟨hi1, hi2, hi3⟩ := intervalIntegrable_exp_mul_log_pow hy.le
  rcases hk with rfl | rfl
  · exact ((hi1.const_mul (log y)).add hi2).congr_ae <|
      ae_uIoc_Ioo.mono fun _ ht ↦ by dsimp; rw [log_mul_sub_log_one_sub hy ht]; ring
  · exact (((hi1.const_mul ((log y) ^ 2)).add (hi2.const_mul (2 * log y))).add hi3).congr_ae <|
      ae_uIoc_Ioo.mono fun _ ht ↦ by dsimp; rw [log_mul_sub_log_one_sub hy ht]; ring
private lemma kernel_ratios_eq_shifted {y : ℝ} (hy : 0 < y) :
    deriv (eulerGenKernel y) 0 / eulerGenKernel y 0 = -log y + kernelM 1 y / kernelJ0 y ∧
      deriv (deriv (eulerGenKernel y)) 0 / eulerGenKernel y 0 -
          (deriv (eulerGenKernel y) 0 / eulerGenKernel y 0) ^ 2 =
        kernelM 2 y / kernelJ0 y - (kernelM 1 y / kernelJ0 y) ^ 2 := by
  have hK0 : eulerGenKernel y 0 ≠ 0 := (eulerGenKernel_pos zero_mem_half_Ioo).ne'
  obtain ⟨hi1, hi2, hi3⟩ := intervalIntegrable_exp_mul_log_pow hy.le
  have h0t : ∀ g : ℝ → ℝ, (∫ t in (0 : ℝ)..1, g t * t ^ (0 : ℝ) * (1 - t) ^ (-(0 : ℝ))) =
      ∫ t in (0 : ℝ)..1, g t := fun _ ↦ intervalIntegral.integral_congr fun _ _ ↦ by simp
  have hK0_eq : eulerGenKernel y 0 = ∫ t in (0 : ℝ)..1, exp (-y * t) := h0t _
  have hd1 := (hasDerivAt_eulerGenKernel hy.le zero_mem_half_Ioo).deriv.trans (h0t _)
  have hd2 := (hasDerivAt_deriv_eulerGenKernel hy.le zero_mem_half_Ioo).deriv.trans (h0t _)
  have hae : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
      log (y * t) - log (1 - t) = log y + log (t / (1 - t)) :=
    ((ae_restrict_iff' measurableSet_uIoc).mp ae_uIoc_Ioo).mono
      fun _ h hm ↦ log_mul_sub_log_one_sub hy (h hm)
  have hM1 : kernelM 1 y / y = log y * eulerGenKernel y 0 + deriv (eulerGenKernel y) 0 := by
    rw [kernelM, mul_div_cancel_left₀ _ hy.ne', hd1, hK0_eq]
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_add (hi1.const_mul _) hi2]
    exact intervalIntegral.integral_congr_ae (hae.mono fun t ht h ↦ by rw [pow_one, ht h]; ring)
  have hM2 : kernelM 2 y / y = (log y) ^ 2 * eulerGenKernel y 0 +
      2 * log y * deriv (eulerGenKernel y) 0 + deriv (deriv (eulerGenKernel y)) 0 := by
    rw [kernelM, mul_div_cancel_left₀ _ hy.ne', hd2, hd1, hK0_eq,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
      ← intervalIntegral.integral_add ((hi1.const_mul _).add (hi2.const_mul _)) hi3]
    exact intervalIntegral.integral_congr_ae (hae.mono fun t ht h ↦ by rw [ht h]; ring)
  rw [show deriv (eulerGenKernel y) 0 = kernelM 1 y / y - log y * eulerGenKernel y 0 by linarith,
    show deriv (deriv (eulerGenKernel y)) 0 = kernelM 2 y / y - 2 * log y * (kernelM 1 y / y) +
      (log y) ^ 2 * eulerGenKernel y 0 by linear_combination -hM2 + 2 * log y * hM1, kernelJ0]
  constructor <;> · field_simp [hy.ne', hK0]; ring

/-! ### Half-Line Gamma Integrals and Tail Estimates -/

private noncomputable def gammaLog2 : ℝ := ∫ u in Ioi (0 : ℝ), exp (-u) * (log u) ^ 2
private lemma abs_log_le_eight_rpow_add {u : ℝ} (hu : 0 < u) :
    |log u| ≤ 8 * u ^ (-(1 / 8 : ℝ)) + u := by
  rcases le_or_gt u 1 with h | h
  · rw [abs_of_nonpos (log_nonpos hu.le h)]; linarith [neg_log_le_eight hu]
  · rw [abs_of_pos (log_pos h)]
    linarith [log_le_sub_one_of_pos hu, rpow_nonneg hu.le (-(1 / 8 : ℝ))]
private lemma integrableOn_exp_neg_mul_rpow {s : ℝ} (hs : -1 < s) :
    IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ s) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_rpow hs one_pos).congr_fun
    (fun _ _ ↦ by simp only [rpow_one, mul_comm]) measurableSet_Ioi
private lemma integrableOn_exp_neg_mul_pow (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ k) (Ioi 0) :=
  (integrableOn_exp_neg_mul_rpow (by linarith [Nat.cast_nonneg (α := ℝ) k])).congr_fun
    (fun _ _ ↦ by dsimp only; rw [rpow_natCast]) measurableSet_Ioi
private lemma integral_exp_neg_mul_pow_eq (k : ℕ) :
    ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ k = (k.factorial : ℝ) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi (a := (k : ℝ) + 1) (r := 1) (by positivity) one_pos
  rw [div_one, one_rpow, one_mul, Gamma_nat_eq_factorial] at h; rw [← h]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
    rw [add_sub_cancel_right, rpow_natCast, one_mul, mul_comm]
private lemma integrableOn_exp_neg_mul_pow_mul_log (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ k * log u) (Ioi 0) :=
  (integrableOn_rpow_mul_log_mul_exp_neg_Ioi (a := (k : ℝ) + 1) (by positivity)).congr_fun
    (fun _ _ ↦ by dsimp only; rw [add_sub_cancel_right, rpow_natCast]; ring) measurableSet_Ioi
private lemma integral_exp_neg_mul_log_values :
    (∫ u in Ioi (0 : ℝ), exp (-u) * log u = -eulerMascheroniConstant) ∧
      (∫ u in Ioi (0 : ℝ), exp (-u) * u * log u = -eulerMascheroniConstant + 1) ∧
      (∫ u in Ioi (0 : ℝ), exp (-u) * u ^ 2 * log u = 2 * (-eulerMascheroniConstant) + 3) := by
  have heq : ∀ k : ℕ, ∫ u in Ioi (0 : ℝ), exp (-u) * u ^ k * log u =
      Gamma ((k : ℝ) + 1) * digamma ((k : ℝ) + 1) := fun k ↦
    (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [add_sub_cancel_right, rpow_natCast]; ring).trans
      (integral_rpow_mul_log_mul_exp_neg_Ioi (a := (k : ℝ) + 1) (by positivity))
  have hd : ∀ {x : ℝ}, 0 < x → digamma (x + 1) = digamma x + 1 / x := fun _ ↦
    digamma_apply_add_one fun m ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hd2 : digamma (1 + 1 : ℝ) = -eulerMascheroniConstant + 1 := by
    rw [hd one_pos, digamma_one, div_one]
  refine ⟨by simpa [digamma_one] using heq 0,
    by simpa [Gamma_add_one one_ne_zero, hd2] using heq 1, ?_⟩
  have h := heq 2; rw [Gamma_nat_eq_factorial, Nat.cast_ofNat, hd two_pos,
    show (2 : ℝ) = 1 + 1 by norm_num, hd2] at h; norm_num at h; linarith
private lemma integrableOn_exp_neg_mul_log_sq :
    IntegrableOn (fun u : ℝ ↦ exp (-u) * (log u) ^ 2) (Ioi 0) := by
  refine (((integrableOn_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < -(1 / 4))).const_mul 128).add
    ((integrableOn_exp_neg_mul_pow 2).const_mul 2)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hsq := sq_abs (log u) ▸ pow_le_pow_left₀ (abs_nonneg _) (abs_log_le_eight_rpow_add hu) 2
  have h1 : (8 * u ^ (-(1 / 8 : ℝ))) ^ 2 = 64 * u ^ (-(1 / 4 : ℝ)) := by
    rw [mul_pow, rpow_neg_eighth_sq hu.le]; norm_num
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (8 * u ^ (-(1 / 8 : ℝ)) - u)] :
    (log u) ^ 2 ≤ 128 * u ^ (-(1 / 4 : ℝ)) + 2 * u ^ 2) (exp_pos _).le).trans_eq (by dsimp; ring)
private lemma integrableOn_exp_neg_mul_cube_abs_log :
    IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ 3 * |log u|) (Ioi 0) := by
  refine (((integrableOn_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 23 / 8)).const_mul 8).add
    (integrableOn_exp_neg_mul_pow 4)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (abs_log_le_eight_rpow_add hu) (by positivity)).trans_eq
    (by dsimp; rw [← (by rw [← rpow_natCast, ← rpow_add hu]; norm_num :
      u ^ (3 : ℕ) * u ^ (-(1 / 8 : ℝ)) = u ^ (23 / 8 : ℝ))]; ring)
private lemma rpow_mul_exp_neg_mul_isBigO (s : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun y : ℝ ↦ y ^ s * exp (-b * y)) =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹ :=
  ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s + 3) b hb).isBigO_one ℝ |>.mul
    (isBigO_refl _ atTop)).congr' ((eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ by
      dsimp only; rw [mul_right_comm, show y ^ (s + 3) * (y ^ 3)⁻¹ = y ^ s by
        rw [rpow_add hy, rpow_ofNat]; field_simp [pow_ne_zero 3 hy.ne'] ])
    (Eventually.of_forall fun _ ↦ one_mul _)
private lemma inv_pow_isBigO_one (k : ℕ) : (fun y : ℝ ↦ (y ^ k)⁻¹) =O[atTop] (1 : ℝ → ℝ) := by
  by_cases hk : k = 0
  · subst hk; simp only [pow_zero, inv_one]
    exact (tendsto_const_nhds (x := (1 : ℝ))).isBigO_one ℝ
  · exact (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)).isBigO_one ℝ
private lemma polyInv2_isBigO_one (a b c : ℝ) :
    (fun y : ℝ ↦ a + b * y⁻¹ + c * (y ^ 2)⁻¹) =O[atTop] (1 : ℝ → ℝ) :=
  (((tendsto_const_nhds (x := a)).isBigO_one ℝ).add
    ((tendsto_inv_atTop_zero.isBigO_one ℝ).const_mul_left b)).add
    ((inv_pow_isBigO_one 2).const_mul_left c)
private lemma tail_integral_const_inv_pow_isBigO {g : ℝ → ℝ} (c I : ℝ) (k : ℕ)
    (hg_int : IntegrableOn (fun u : ℝ ↦ exp (-u) * g u) (Ioi 0))
    (hval : ∫ u in Ioi (0 : ℝ), exp (-u) * g u = I)
    (hg_bound : ∀ u : ℝ, 1 ≤ u → |g u| ≤ 2 * (1 + u ^ 3)) :
    (fun y : ℝ ↦ c * (y ^ k)⁻¹ * (∫ u in (0 : ℝ)..(y / 2), exp (-u) * g u) -
      c * I * (y ^ k)⁻¹) =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹ := by
  have hdom : IntegrableOn (fun u : ℝ ↦ exp (-(1 / 2 : ℝ) * u) * (2 * (1 + u ^ 3))) (Ioi 0) :=
    IntegrableOn.congr_fun
      (((integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (p := 1) (b := 1 / 2)
        (by norm_num) one_pos (by norm_num)).add (integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3)
        (p := 1) (b := 1 / 2) (by norm_num) one_pos (by norm_num))).const_mul 2)
      (fun _ _ ↦ by dsimp; simp [rpow_ofNat]; ring) measurableSet_Ioi
  let C : ℝ := ∫ u in Ioi (0 : ℝ), exp (-(1 / 2 : ℝ) * u) * (2 * (1 + u ^ 3))
  have htail : (fun y ↦ (∫ u in (0 : ℝ)..(y / 2), exp (-u) * g u) - I) =O[atTop]
      fun y ↦ (y ^ 3)⁻¹ := by
    rw [← hval]
    refine (IsBigO.of_bound C ?_).trans (rpow_mul_exp_neg_mul_isBigO 0 (b := 1 / 4) (by norm_num))
    filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
    have hsub : Ioi (y / 2) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith)
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hg_int (by linarith : (0 : ℝ) ≤ y / 2),
      sub_sub_cancel_left, norm_neg, rpow_zero, one_mul, Real.norm_of_nonneg (exp_pos _).le]
    refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
      (hg_int.mono_set hsub).norm ((hdom.mono_set hsub).const_mul (exp (-(1 / 4 : ℝ) * y)))
      measurableSet_Ioi fun u hu ↦ ?_).trans ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      have hexp_le : exp (-u) ≤ exp (-(1 / 4 : ℝ) * y) * exp (-(1 / 2 : ℝ) * u) :=
        (exp_le_exp.mpr (by linarith [show y / 2 < u from hu] :
          -u ≤ -(1 / 4 : ℝ) * y + -(1 / 2 : ℝ) * u)).trans_eq (exp_add _ _)
      exact (mul_le_mul hexp_le (hg_bound u (by linarith [show y / 2 < u from hu]))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · rw [integral_const_mul, mul_comm C]
      exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hdom (Eventually.mono
        (ae_restrict_mem measurableSet_Ioi) fun _ (hu : 0 < _) ↦ by positivity)
        hsub.eventuallySubset) (exp_pos _).le
  exact (((inv_pow_isBigO_one k).const_mul_left c).mul htail).congr'
    (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ one_mul _)
private lemma ii_half {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) {y : ℝ} (hy : 0 < y) :
    IntervalIntegrable f volume 0 (y / 2) :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).mpr
    (hf.mono_set Ioc_subset_Ioi_self)
private lemma integral_zero_half_isBigO_inv_cube {g : ℝ → ℝ → ℝ} {B : ℝ → ℝ}
    (hB_int : IntegrableOn (fun u : ℝ ↦ exp (-u) * B u) (Ioi 0))
    (hB_nn : ∀ u : ℝ, 0 ≤ u → 0 ≤ B u) (hg_meas : ∀ y : ℝ, 0 < y → Measurable (g y))
    (hg_bd : ∀ y u : ℝ, 0 < y → 0 ≤ u → u ≤ y / 2 → ‖g y u‖ ≤ (y ^ 3)⁻¹ * (exp (-u) * B u)) :
    (fun y : ℝ ↦ ∫ u in (0 : ℝ)..(y / 2), g y u) =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹ := by
  let C : ℝ := ∫ u in Ioi (0 : ℝ), exp (-u) * B u
  refine IsBigO.of_bound C <| (eventually_gt_atTop (0 : ℝ)).mono fun y hy ↦ ?_
  have hdom := (ii_half hB_int hy).const_mul (y ^ 3)⁻¹
  have hint : IntervalIntegrable (g y) volume 0 (y / 2) := hdom.mono_fun'
    (hg_meas y hy).aestronglyMeasurable (by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le (by positivity)]
      exact Eventually.of_forall fun u hu ↦ hg_bd y u hy hu.1.le hu.2)
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hy.le 3))]
  refine (intervalIntegral.norm_integral_le_integral_norm (by positivity)).trans
    ((intervalIntegral.integral_mono_on (by positivity) hint.norm hdom
      fun u hu ↦ hg_bd y u hy hu.1 hu.2).trans ?_)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by positivity),
    mul_comm C]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set hB_int (Eventually.mono
    (ae_restrict_mem measurableSet_Ioi) fun u hu ↦ mul_nonneg (exp_pos _).le (hB_nn u hu.le))
    Ioc_subset_Ioi_self.eventuallySubset) (by positivity)

/-! ### Small-Parameter Expansions for `kernelM` and `kernelJ0` -/

private lemma neg_log_one_sub_err_bounds {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / 2) :
    |-log (1 - s) - (s + s ^ 2 / 2)| ≤ 2 * s ^ 3 ∧ |(-log (1 - s)) ^ 2 - s ^ 2| ≤ 6 * s ^ 3 := by
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos; · simp
  let f : ℝ → ℝ := fun t ↦ -log (1 - t) - (t + t ^ 2 / 2)
  have hd : ∀ u ∈ Ioo (0 : ℝ) s, HasDerivAt f (u ^ 2 / (1 - u)) u := fun u hu ↦ by
    have h1u : 1 - u ≠ 0 := ne_of_gt (by linarith [hu.2, hs1])
    refine ((((hasDerivAt_const u 1).sub (hasDerivAt_id u)).log h1u).neg.sub
      ((hasDerivAt_id u).add ((hasDerivAt_pow 2 u).div_const 2))).congr_deriv ?_
    simp only [Pi.sub_apply, id_eq]; field_simp [h1u]; ring
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f _ hs_pos ((Real.continuousOn_log.comp
    (by fun_prop) fun _ ht ↦ ne_of_gt (by linarith [ht.2])).neg.sub (by fun_prop)) hd
  have h_eq : f s = c ^ 2 / (1 - c) * s :=
    (div_eq_iff hs_pos.ne').mp (by simpa [f] using hmv.symm)
  have hlo : 0 ≤ f s := h_eq ▸ mul_nonneg (div_nonneg (sq_nonneg c) (by linarith [hc.2, hs1]))
    hs_pos.le
  have hc_le : c ^ 2 / (1 - c) ≤ 2 * s ^ 2 :=
    (div_le_div₀ (sq_nonneg s) (pow_le_pow_left₀ hc.1.le hc.2.le 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by linarith [hc.2, hs1])).trans_eq (by ring)
  have hhi : f s ≤ 2 * s ^ 3 :=
    h_eq ▸ (mul_le_mul_of_nonneg_right hc_le hs_pos.le).trans_eq (by ring)
  dsimp only [f] at hlo hhi; refine ⟨(abs_of_nonneg hlo).symm ▸ hhi, ?_⟩
  rw [sq_sub_sq, abs_of_nonneg
    (mul_nonneg (by linarith [sq_nonneg s]) (by linarith [sq_nonneg s]))]
  exact (mul_le_mul (by nlinarith [sq_nonneg s] : -log (1 - s) + s ≤ 3 * s)
    (by nlinarith [sq_nonneg s] : -log (1 - s) - s ≤ 2 * s ^ 2)
    (by linarith [sq_nonneg s]) (by positivity)).trans_eq (by ring)
private lemma tail_half_isBigO (k : ℕ) (hk : k = 1 ∨ k = 2) :
    (fun y : ℝ ↦ y * ∫ t in (1 / 2 : ℝ)..1,
        exp (-y * t) * (log (y * t) - log (1 - t)) ^ k) =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹ := by
  let B₀ : ℝ := ∫ t in (1 / 2 : ℝ)..1, eulerDomBound t
  have hsub : Set.uIcc (1 / 2 : ℝ) 1 ⊆ Set.uIcc (0 : ℝ) 1 :=
    uIcc_subset_uIcc ⟨by norm_num, by norm_num⟩ right_mem_uIcc
  have hB := integrable_eulerGenKernel_bound.mono_set hsub
  have hBnn : ∀ {t : ℝ}, 0 ≤ t → t ≤ 1 → 0 ≤ eulerDomBound t := fun h0 h1 ↦
    mul_nonneg (by norm_num) (mul_nonneg (rpow_nonneg h0 _) (rpow_nonneg (sub_nonneg.mpr h1) _))
  have hB₀ : 0 ≤ B₀ :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ ht ↦ hBnn (by linarith [ht.1]) ht.2
  refine (IsBigO.of_bound (3 + 2 * B₀) ?_).trans
    (rpow_mul_exp_neg_mul_isBigO 3 (b := 1 / 2) (by norm_num))
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have h1y : 0 < y := by linarith
  have hint : ∫ t in (1 / 2 : ℝ)..1,
      exp (-(1 / 2 : ℝ) * y) * (3 * y ^ 2 + 2 * eulerDomBound t) ≤
      exp (-(1 / 2 : ℝ) * y) * ((3 + 2 * B₀) * y ^ 2) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      intervalIntegrable_const (hB.const_mul 2), intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (by nlinarith [one_le_pow₀ hy (n := 2), sq_nonneg y])
      (exp_pos _).le
  have hmono := (intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      ((intervalIntegrable_shifted_logs h1y hk).mono_set hsub).norm
      ((intervalIntegrable_const.add (hB.const_mul 2)).const_mul _) fun t ht ↦ ?_).trans hint
  · rw [norm_mul, Real.norm_of_nonneg h1y.le, rpow_ofNat,
      Real.norm_of_nonneg (mul_nonneg (pow_nonneg h1y.le 3) (exp_pos _).le)]
    exact (mul_le_mul_of_nonneg_left ((intervalIntegral.norm_integral_le_integral_norm
      (by norm_num)).trans hmono) h1y.le).trans_eq (by ring)
  · have hto : t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
    have h2 : (log y) ^ 2 ≤ y ^ 2 :=
      pow_le_pow_left₀ (log_nonneg hy) (by linarith [log_le_sub_one_of_pos h1y]) 2
    have hsq : (log (t / (1 - t))) ^ 2 ≤ eulerDomBound t := by
      simpa [rpow_zero] using rpow_euler_dom_le hto zero_mem_half_Ioo
        (abs_log_div_one_sub_sq_le hto)
        (one_le_c_rpow_sum (c := 8) (a := -(1 / 8)) (by norm_num) (by norm_num) hto) zero_le_one
    have hsq_bd : (log (y * t) - log (1 - t)) ^ 2 ≤ 2 * y ^ 2 + 2 * eulerDomBound t := by
      rw [log_mul_sub_log_one_sub h1y hto]; nlinarith [sq_nonneg (log y - log (t / (1 - t)))]
    have := hBnn hto.1.le hto.2.le; have := one_le_pow₀ hy (n := 2)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by nlinarith [ht.1])) (by positivity))
    rcases hk with rfl | rfl
    · rw [pow_one]; nlinarith [sq_abs (log (y * t) - log (1 - t)),
        sq_nonneg (|log (y * t) - log (1 - t)| - 1)]
    · rw [abs_of_nonneg (sq_nonneg _)]; linarith
private lemma monom_log_bound {k j : ℕ} (hkj : k + j ≤ 3) {u : ℝ} (hu : 1 ≤ u) :
    |u ^ k * (log u) ^ j| ≤ 1 + u ^ 3 := by
  have hl : 0 ≤ log u ∧ log u ≤ u :=
    ⟨log_nonneg hu, (log_le_sub_one_of_pos (by linarith)).trans (by linarith)⟩
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hl.1 _))]
  linarith [(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl.1 hl.2 j)
    (pow_nonneg (by linarith) _)).trans ((pow_add u k j) ▸ pow_le_pow_right₀ hu hkj)]
private lemma kernelM_asymptotic_3 {k : ℕ} (hk : k = 1 ∨ k = 2) (c₁ c₂ I₀ I₁ I₂ : ℝ)
    (g₀ g₁ g₂ B : ℝ → ℝ) (hg_m : Measurable g₀ ∧ Measurable g₁ ∧ Measurable g₂)
    (h0 : IntegrableOn (fun u : ℝ ↦ exp (-u) * g₀ u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), exp (-u) * g₀ u = I₀ ∧ ∀ u : ℝ, 1 ≤ u → |g₀ u| ≤ 1 + u ^ 3)
    (h1 : IntegrableOn (fun u : ℝ ↦ exp (-u) * g₁ u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), exp (-u) * g₁ u = I₁ ∧ ∀ u : ℝ, 1 ≤ u → |g₁ u| ≤ 1 + u ^ 3)
    (h2 : IntegrableOn (fun u : ℝ ↦ exp (-u) * g₂ u) (Ioi 0) ∧
      ∫ u in Ioi (0 : ℝ), exp (-u) * g₂ u = I₂ ∧ ∀ u : ℝ, 1 ≤ u → |g₂ u| ≤ 2 * (1 + u ^ 3))
    (hB : IntegrableOn (fun u : ℝ ↦ exp (-u) * B u) (Ioi 0) ∧ ∀ u : ℝ, 0 ≤ u → 0 ≤ B u)
    (hmB : ∀ y u : ℝ, 0 < y → 0 ≤ u → u ≤ y / 2 →
      |exp (-u) * ((log u - log (1 - u / y)) ^ k -
        (g₀ u + c₁ * y⁻¹ * g₁ u + c₂ * (y ^ 2)⁻¹ * g₂ u))| ≤
        (y ^ 3)⁻¹ * (exp (-u) * B u)) :
    (fun y : ℝ ↦ kernelM k y - (I₀ + c₁ * I₁ * y⁻¹ + c₂ * I₂ * (y ^ 2)⁻¹)) =O[atTop]
      fun y : ℝ ↦ (y ^ 3)⁻¹ := by
  let P : ℝ → ℝ → ℝ := fun y u ↦
    exp (-u) * g₀ u + c₁ * y⁻¹ * (exp (-u) * g₁ u) + c₂ * (y ^ 2)⁻¹ * (exp (-u) * g₂ u)
  have herr : (fun y ↦ ∫ u in (0 : ℝ)..(y / 2), exp (-u) * (log u - log (1 - u / y)) ^ k - P y u)
      =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹ :=
    integral_zero_half_isBigO_inv_cube hB.1 hB.2
      (fun _ _ ↦ by have := hg_m.1; have := hg_m.2.1; have := hg_m.2.2; fun_prop)
      fun y u hy hu0 hu2 ↦ by
        rw [Real.norm_eq_abs, show exp (-u) * (log u - log (1 - u / y)) ^ k - P y u = exp (-u) *
            ((log u - log (1 - u / y)) ^ k - (g₀ u + c₁ * y⁻¹ * g₁ u + c₂ * (y ^ 2)⁻¹ * g₂ u)) by
            dsimp [P]; ring]
        exact hmB y u hy hu0 hu2
  have ht0 := tail_integral_const_inv_pow_isBigO 1 I₀ 0 h0.1 h0.2.1 fun u hu ↦ by
    linarith [h0.2.2 u hu, abs_nonneg (g₀ u)]
  have ht1 := tail_integral_const_inv_pow_isBigO c₁ I₁ 1 h1.1 h1.2.1 fun u hu ↦ by
    linarith [h1.2.2 u hu, abs_nonneg (g₁ u)]
  have ht2 := tail_integral_const_inv_pow_isBigO c₂ I₂ 2 h2.1 h2.2.1 h2.2.2
  simp only [pow_zero, inv_one, one_mul, mul_one, pow_one] at ht0 ht1
  refine (((herr.add (tail_half_isBigO k hk)).add ht0).add (ht1.add ht2)).congr' ?_ .rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hi := intervalIntegrable_shifted_logs hy hk
  have hmem : (1 / 2 : ℝ) ∈ Set.uIcc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hi0 := hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hmem)
  let F : ℝ → ℝ := fun u ↦ exp (-u) * (log u - log (1 - u / y)) ^ k
  have hfun : (fun t : ℝ ↦ exp (-y * t) * (log (y * t) - log (1 - t)) ^ k) =
      fun t ↦ F (y * t) :=
    funext fun t ↦ by dsimp [F]; rw [mul_div_cancel_left₀ t hy.ne', neg_mul]
  have hiff := IntervalIntegrable.comp_mul_left_iff (f := F) (a := 0) (b := y / 2) hy.ne'
    (by finiteness) (by finiteness)
  rw [zero_div, show (y / 2) / y = 1 / 2 by field_simp [hy.ne'] ] at hiff
  have hy_sub : y * ∫ t in (0 : ℝ)..(1 / 2 : ℝ), exp (-y * t) * (log (y * t) - log (1 - t)) ^ k =
      ∫ u in (0 : ℝ)..(y / 2), F u := by
    rw [hfun, intervalIntegral.integral_comp_mul_left F (a := 0) (b := 1 / 2) hy.ne',
      mul_zero, show y * (1 / 2 : ℝ) = y / 2 by ring, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ hy.ne', one_mul]
  have h0' := ii_half h0.1 hy; have h1' := (ii_half h1.1 hy).const_mul (c₁ * y⁻¹)
  have h2' := (ii_half h2.1 hy).const_mul (c₂ * (y ^ 2)⁻¹)
  have hsub := intervalIntegral.integral_sub (hiff.mp (hfun ▸ hi0)) ((h0'.add h1').add h2')
  rw [intervalIntegral.integral_add (h0'.add h1') h2', intervalIntegral.integral_add h0' h1',
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hsub
  rw [kernelM, ← intervalIntegral.integral_add_adjacent_intervals hi0
      (hi.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)), mul_add, hy_sub]
  linarith [hsub]
private lemma kernelM1_asymptotic :
    (fun y : ℝ ↦ kernelM 1 y - (-eulerMascheroniConstant + y⁻¹ + (y ^ 2)⁻¹)) =O[atTop]
      fun y : ℝ ↦ (y ^ 3)⁻¹ := by
  refine (kernelM_asymptotic_3 (.inl rfl) 1 (1 / 2) (-eulerMascheroniConstant) 1 2
    log (fun u ↦ u) (fun u ↦ u ^ 2) (fun u ↦ 2 * u ^ 3) ⟨by fun_prop, by fun_prop, by fun_prop⟩
    ⟨by simpa using integrableOn_exp_neg_mul_pow_mul_log 0, integral_exp_neg_mul_log_values.1,
      fun _ hu ↦ by simpa using monom_log_bound (k := 0) (j := 1) (by decide) hu⟩
    ⟨by simpa using integrableOn_exp_neg_mul_pow 1, by simpa using integral_exp_neg_mul_pow_eq 1,
      fun _ hu ↦ by simpa using monom_log_bound (k := 1) (j := 0) (by decide) hu⟩
    ⟨integrableOn_exp_neg_mul_pow 2, by simpa using integral_exp_neg_mul_pow_eq 2, fun u hu ↦ by
      linarith [abs_nonneg (u ^ 2), show |u ^ 2| ≤ 1 + u ^ 3 by
        simpa using monom_log_bound (k := 2) (j := 0) (by decide) hu]⟩
    ⟨IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_pow 3).const_mul 2)
      (fun _ _ ↦ by ring) measurableSet_Ioi, fun _ _ ↦ by positivity⟩
    fun y u hy hu0 hu2 ↦ ?_).congr_left fun _ ↦ by ring
  have hb := (neg_log_one_sub_err_bounds (div_nonneg hu0 hy.le)
    ((div_le_iff₀ hy).mpr (by linarith))).1
  rw [show exp (-u) * ((log u - log (1 - u / y)) ^ 1 -
      (log u + 1 * y⁻¹ * u + 1 / 2 * (y ^ 2)⁻¹ * u ^ 2)) =
      exp (-u) * (-log (1 - u / y) - (u / y + (u / y) ^ 2 / 2)) by ring,
    abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left hb (exp_pos _).le).trans_eq (by rw [div_pow]; ring)
private lemma kernelM2_asymptotic :
    (fun y : ℝ ↦ kernelM 2 y - (gammaLog2 + (2 * (-eulerMascheroniConstant) + 2) * y⁻¹ +
        (2 * (-eulerMascheroniConstant) + 5) * (y ^ 2)⁻¹)) =O[atTop]
      fun y : ℝ ↦ (y ^ 3)⁻¹ := by
  refine (kernelM_asymptotic_3 (.inr rfl) 2 1 gammaLog2 (-eulerMascheroniConstant + 1)
      (2 * (-eulerMascheroniConstant) + 5) (fun u ↦ (log u) ^ 2) (fun u ↦ u * log u)
      (fun u ↦ u ^ 2 * log u + u ^ 2) (fun u ↦ 4 * u ^ 3 * |log u| + 6 * u ^ 3)
      ⟨by fun_prop, by fun_prop, by fun_prop⟩
    ⟨integrableOn_exp_neg_mul_log_sq, rfl,
      fun _ hu ↦ by simpa using monom_log_bound (k := 0) (j := 2) (by decide) hu⟩
    ⟨by simpa [mul_assoc] using integrableOn_exp_neg_mul_pow_mul_log 1,
      by simpa [mul_assoc] using integral_exp_neg_mul_log_values.2.1,
      fun _ hu ↦ by simpa using monom_log_bound (k := 1) (j := 1) (by decide) hu⟩
    ⟨IntegrableOn.congr_fun
        ((integrableOn_exp_neg_mul_pow_mul_log 2).add (integrableOn_exp_neg_mul_pow 2))
        (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi,
      (setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring).trans
        ((integral_add (integrableOn_exp_neg_mul_pow_mul_log 2)
          (integrableOn_exp_neg_mul_pow 2)).trans (by
          rw [integral_exp_neg_mul_log_values.2.2, integral_exp_neg_mul_pow_eq 2]
          norm_num; ring)),
      fun u hu ↦ (abs_add_le _ _).trans <| (add_le_add
        (by simpa using monom_log_bound (k := 2) (j := 1) (by decide) hu)
        (by simpa using monom_log_bound (k := 2) (j := 0) (by decide) hu)).trans_eq (by ring)⟩
    ⟨IntegrableOn.congr_fun ((integrableOn_exp_neg_mul_cube_abs_log.const_mul 4).add
      ((integrableOn_exp_neg_mul_pow 3).const_mul 6)) (fun _ _ ↦ by dsimp [Pi.add_apply]; ring)
      measurableSet_Ioi, fun _ _ ↦ by positivity⟩
    fun y u hy hu0 hu2 ↦ ?_).congr_left fun _ ↦ by ring
  obtain ⟨hb1, hb2⟩ := neg_log_one_sub_err_bounds (div_nonneg hu0 hy.le)
    ((div_le_iff₀ hy).mpr (by linarith))
  rw [show exp (-u) * ((log u - log (1 - u / y)) ^ 2 - ((log u) ^ 2 +
      2 * y⁻¹ * (u * log u) + 1 * (y ^ 2)⁻¹ * (u ^ 2 * log u + u ^ 2))) =
      exp (-u) * (2 * log u * (-log (1 - u / y) - (u / y + (u / y) ^ 2 / 2)) +
        ((-log (1 - u / y)) ^ 2 - (u / y) ^ 2)) by ring, abs_mul, abs_of_pos (exp_pos _)]
  have h1 : |2 * log u * (-log (1 - u / y) - (u / y + (u / y) ^ 2 / 2))| ≤
      2 * |log u| * (2 * (u / y) ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos two_pos]
    exact mul_le_mul_of_nonneg_left hb1 (by positivity)
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 hb2))
    (exp_pos _).le).trans_eq (by rw [div_pow]; ring)
private lemma kernelJ0_inv_sub_one_isBigO :
    (fun y : ℝ ↦ (kernelJ0 y)⁻¹ - 1) =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹ := by
  refine (IsBigO.of_bound 2 ?_).trans (rpow_mul_exp_neg_mul_isBigO 0 one_pos)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
  have hexp1 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
  have hexp : exp (-y) ≤ 1 / 2 := ((exp_le_exp.mpr (by linarith : -y ≤ -1)).trans_eq
    (exp_neg 1)).trans (by simpa only [one_div] using inv_anti₀ (by norm_num) hexp1)
  rw [kernelJ0_eq (by linarith), show (1 - exp (-y))⁻¹ - 1 = exp (-y) / (1 - exp (-y)) by
      field_simp [(by linarith : 1 - exp (-y) ≠ 0)]; ring,
    Real.norm_of_nonneg (div_nonneg (exp_pos (-y)).le (by linarith)),
    rpow_zero, one_mul, neg_one_mul, Real.norm_of_nonneg (exp_pos (-y)).le]
  exact (div_le_div_of_nonneg_left (exp_pos _).le (by norm_num)
    (by linarith : 1 / 2 ≤ 1 - exp (-y))).trans_eq (by ring)
private lemma div_kernelJ0_isBigO {M p : ℝ → ℝ}
    (hM : (fun y : ℝ ↦ M y - p y) =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹)
    (hp : p =O[atTop] (1 : ℝ → ℝ)) :
    (fun y : ℝ ↦ M y / kernelJ0 y - p y) =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹ := by
  have hM_bd : M =O[atTop] (1 : ℝ → ℝ) :=
    ((hM.trans (inv_pow_isBigO_one 3)).add hp).congr_left fun _ ↦ by ring
  exact (((hM_bd.mul kernelJ0_inv_sub_one_isBigO).congr_right fun _ ↦ by
    simp only [Pi.one_apply, one_mul]).add hM).congr_left fun _ ↦ by
      rw [div_eq_mul_inv]; ring
private lemma mean_var_kernel_asymptotics :
    (fun y : ℝ ↦ kernelM 1 y / kernelJ0 y - (-eulerMascheroniConstant + y⁻¹ + (y ^ 2)⁻¹))
      =O[atTop] (fun y : ℝ ↦ (y ^ 3)⁻¹) ∧
    (fun y : ℝ ↦ (kernelM 2 y / kernelJ0 y - (kernelM 1 y / kernelJ0 y) ^ 2) -
        ((gammaLog2 - (-eulerMascheroniConstant) ^ 2) + 2 * y⁻¹ + 4 * (y ^ 2)⁻¹))
      =O[atTop] (fun y : ℝ ↦ (y ^ 3)⁻¹) := by
  let I₀ := -eulerMascheroniConstant; let p₁ : ℝ → ℝ := fun y ↦ I₀ + y⁻¹ + (y ^ 2)⁻¹
  have hp1_bd : p₁ =O[atTop] (1 : ℝ → ℝ) :=
    (polyInv2_isBigO_one I₀ 1 1).congr_left fun _ ↦ by dsimp only [p₁]; ring
  have hdiv1 := div_kernelJ0_isBigO kernelM1_asymptotic hp1_bd
  have hdiv2 := div_kernelJ0_isBigO kernelM2_asymptotic
    (polyInv2_isBigO_one gammaLog2 (2 * I₀ + 2) (2 * I₀ + 5))
  have he1_bd : (fun y : ℝ ↦ kernelM 1 y / kernelJ0 y + p₁ y) =O[atTop] (1 : ℝ → ℝ) :=
    (((hdiv1.trans (inv_pow_isBigO_one 3)).add hp1_bd).add hp1_bd).congr_left fun _ ↦ by ring
  have hdiff_sq : (fun y : ℝ ↦ (kernelM 1 y / kernelJ0 y) ^ 2 - (p₁ y) ^ 2) =O[atTop]
      fun y : ℝ ↦ (y ^ 3)⁻¹ :=
    (hdiv1.mul he1_bd).congr' (Eventually.of_forall fun _ ↦ by dsimp only [p₁]; ring)
      (Eventually.of_forall fun _ ↦ mul_one _)
  have hp1_sq : (fun y : ℝ ↦ (p₁ y) ^ 2 - (I₀ ^ 2 + 2 * I₀ * y⁻¹ + (2 * I₀ + 1) * (y ^ 2)⁻¹))
      =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹ := by
    refine (((tendsto_const_nhds (x := (2 : ℝ)).isBigO_one ℝ).add
        (tendsto_inv_atTop_zero.isBigO_one ℝ)).mul
      (isBigO_refl (fun y : ℝ ↦ (y ^ 3)⁻¹) atTop)).congr' ?_
        (Eventually.of_forall fun _ ↦ one_mul _)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    dsimp only [p₁]; field_simp [hy.ne']; ring
  exact ⟨hdiv1, (hdiv2.sub (hdiff_sq.add hp1_sq)).congr_left fun _ ↦ by ring⟩

/-! ### Main Asymptotic Theorems -/

private lemma bigO_comp_inv_sq {f : ℝ → ℝ} (hf : f =O[atTop] fun y : ℝ ↦ (y ^ 3)⁻¹) :
    (fun σ : ℝ ↦ f (1 / σ ^ 2)) =O[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 6) ∧
      (fun σ : ℝ ↦ f (2 / σ ^ 2)) =O[𝓝[>] 0] (fun σ : ℝ ↦ σ ^ 6) := by
  have h : ∀ {c : ℝ}, 0 < c → (fun σ : ℝ ↦ f (c / σ ^ 2)) =O[𝓝[>] 0] fun σ : ℝ ↦ σ ^ 6 :=
    fun {c} hc ↦ (hf.comp_tendsto (((tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨((continuous_pow 2).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by norm_num),
        eventually_nhdsWithin_of_forall fun _ (hσ : 0 < _) ↦ sq_pos_of_pos hσ⟩)).const_mul_atTop
      hc).congr fun _ ↦ by dsimp only [Function.comp_apply]; ring)).trans <|
      IsBigO.of_bound (c ^ 3)⁻¹ <| eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ by
        rw [Function.comp_apply, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity),
          show ((c / σ ^ 2) ^ 3)⁻¹ = (c ^ 3)⁻¹ * σ ^ 6 by field_simp [hσ.ne', hc.ne'] ]
  exact ⟨h zero_lt_one, h zero_lt_two⟩

/-- Small-`σ` asymptotic expansion of the conditioned generation-time mean. -/
theorem genTimeMean_asymptotic :
    (fun σ : ℝ ↦ genTimeMean σ - (Real.log 2 + (1 / 2) * σ ^ 2 + (3 / 4) * σ ^ 4)) =O[𝓝[>] 0]
      fun σ : ℝ ↦ σ ^ 6 := by
  obtain ⟨hc1, hc2⟩ := bigO_comp_inv_sq mean_var_kernel_asymptotics.1
  refine (hc1.sub hc2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [(genTimeMean_var_eq_euler σ).1, (kernel_ratios_eq_shifted (by positivity)).1,
    (kernel_ratios_eq_shifted (by positivity)).1, log_div one_ne_zero (pow_ne_zero 2 hσ.ne'),
    log_div two_ne_zero (pow_ne_zero 2 hσ.ne'), log_one]
  linarith [show (1 / σ ^ 2)⁻¹ + ((1 / σ ^ 2) ^ 2)⁻¹ - ((2 / σ ^ 2)⁻¹ + ((2 / σ ^ 2) ^ 2)⁻¹) =
    (1 / 2) * σ ^ 2 + (3 / 4) * σ ^ 4 by field_simp [hσ.ne']; ring]

/-- Small-`σ` asymptotic expansion of the conditioned generation-time variance. -/
theorem genTimeVar_asymptotic :
    (fun σ : ℝ ↦ genTimeVar σ - (σ ^ 2 + 3 * σ ^ 4)) =O[𝓝[>] 0] fun σ : ℝ ↦ σ ^ 6 := by
  obtain ⟨hc1, hc2⟩ := bigO_comp_inv_sq mean_var_kernel_asymptotics.2
  refine (hc1.sub hc2).congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 0 < σ)
  rw [(genTimeMean_var_eq_euler σ).2, (kernel_ratios_eq_shifted (by positivity)).2,
    (kernel_ratios_eq_shifted (by positivity)).2]
  linarith [show 2 * (1 / σ ^ 2)⁻¹ + 4 * ((1 / σ ^ 2) ^ 2)⁻¹ -
    (2 * (2 / σ ^ 2)⁻¹ + 4 * ((2 / σ ^ 2) ^ 2)⁻¹) = σ ^ 2 + 3 * σ ^ 4 by
      field_simp [hσ.ne']; ring]

/-- Convergence of the normalized generation-time coefficient of variation to `(ln 2)⁻¹`. -/
theorem tendsto_genTimeCV_div_sigma :
    Tendsto (fun σ : ℝ ↦ Real.sqrt (genTimeVar σ) / (σ * genTimeMean σ)) (𝓝[>] 0)
      (𝓝 (Real.log 2)⁻¹) := by
  have hpow0 : ∀ n : ℕ, n ≠ 0 → Tendsto (fun σ : ℝ ↦ σ ^ n) (𝓝[>] 0) (𝓝 0) := fun n hn ↦
    (((continuous_pow n).tendsto 0).mono_left nhdsWithin_le_nhds).trans_eq (by rw [zero_pow hn])
  have hmean : Tendsto genTimeMean (𝓝[>] 0) (𝓝 (log 2)) := by
    simpa only [zero_add, add_zero, mul_zero] using
      ((genTimeMean_asymptotic.trans_tendsto (hpow0 6 (by norm_num))).add
        (((tendsto_const_nhds (x := log 2)).add ((hpow0 2 (by norm_num)).const_mul (1 / 2))).add
          ((hpow0 4 (by norm_num)).const_mul (3 / 4)))).congr fun _ ↦ sub_add_cancel _ _
  have hvar : Tendsto (fun σ : ℝ ↦ genTimeVar σ / σ ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hrem : Tendsto (fun σ : ℝ ↦ genTimeVar σ / σ ^ 2 - (1 + 3 * σ ^ 2)) (𝓝[>] 0) (𝓝 0) :=
      ((genTimeVar_asymptotic.mul (isBigO_refl (fun σ : ℝ ↦ (σ ^ 2)⁻¹) (𝓝[>] 0))).trans_tendsto
        ((hpow0 4 (by norm_num)).congr'
          (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ by field_simp [hσ.ne']))).congr'
        (eventually_nhdsWithin_of_forall fun σ (hσ : 0 < σ) ↦ by
          dsimp only [Pi.mul_apply]; field_simp [hσ.ne'])
    simpa only [Pi.add_apply, sub_add_cancel, zero_add, add_zero, mul_zero] using
      hrem.add ((tendsto_const_nhds (x := (1 : ℝ))).add ((hpow0 2 (by norm_num)).const_mul 3))
  have hsqrt : Tendsto (fun σ : ℝ ↦ sqrt (genTimeVar σ / σ ^ 2)) (𝓝[>] 0) (𝓝 1) := by
    simpa only [Function.comp_def, sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hvar
  refine Tendsto.congr' ?_
    ((hsqrt.div hmean (log_pos one_lt_two).ne').trans_eq (by rw [one_div]))
  filter_upwards [self_mem_nhdsWithin, hvar.eventually (Ioi_mem_nhds zero_lt_one)]
    with σ (hσ : 0 < σ) hpos
  rw [Pi.div_apply,
    sqrt_div (div_mul_cancel₀ _ (sq_pos_of_pos hσ).ne' ▸ mul_pos hpos (sq_pos_of_pos hσ)).le,
    sqrt_sq hσ.le]; ring

/-- Variant of `tendsto_genTimeCV_div_sigma` written as nested division. -/
theorem tendsto_genTimeCV_div_sigma' :
    Tendsto (fun σ : ℝ ↦ Real.sqrt (genTimeVar σ) / genTimeMean σ / σ) (𝓝[>] 0)
      (𝓝 (Real.log 2)⁻¹) :=
  tendsto_genTimeCV_div_sigma.congr fun σ ↦ by rw [div_div, mul_comm (genTimeMean σ) σ]

end

end Papers.arxiv_2512_05190
