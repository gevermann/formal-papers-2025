module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Menezes, Barbara Su, Xinze Feng,
   Yehya Farhat, Hamza Shili, Anastasios Kyrillidis, "TwIST: Rigging the Lottery in Transformers
   with Independent Subnetwork Training", arXiv:2511.03983 (v1),
   https://arxiv.org/abs/2511.03983. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03983.AttentionScaling

import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Symmetry
import Mathlib.Probability.IdentDistribIndep
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Counterexample for Multi-Head Attention Variance (`arXiv:2511.03983v1`)

This module proves the exact refutation of `lma:attn_variance` from Appendix A of
`arXiv:2511.03983v1` on the canonical product Gaussian probability space `AttnSample` under all
standing and local hypotheses (`IsGaussianEntries`, `IsMHAHeInit`, and weight-input independence),
together with shared two-token and Gaussian tail bounds used by
`Papers.arxiv_2511_03983.AttentionNormCounterexample`.

## Main declarations

- `Papers.arxiv_2511_03983.attn_variance_exact_gap_N2`: for `N = 2` and every `H ≥ 1`,
  `d_head ≥ 1`, `d_model ≥ 1`, `Var([Y_attn]_{ij}) ≥ 1 / 2 + 1 / 4000000` on `AttnSample`.
- `Papers.arxiv_2511_03983.not_lma_attn_variance_forall_heads` and
  `Papers.arxiv_2511_03983.not_lma_attn_variance`: formal refutation of `lma:attn_variance`
  (`submission.tex:913-929`) under all standing and local hypotheses.

## Source correspondence

- `submission.tex`: `lma:attn_variance` (lines 913–929),
  `arXiv:2511.03983v1`.

## Formalization notes

- `lma:attn_variance` (`submission.tex:913-929`) is false for `N = 2` (and every `H ≥ 1`,
  `d_head ≥ 1`, `d_model ≥ 1`): `attn_variance_exact_gap_N2` and `not_lma_attn_variance` prove a
  uniform positive excess above `1 / 2` because scaled dot-product attention weights are random
  and non-uniform even as `d_model → ∞`. See `Papers/arxiv-2511.03983/README.md`.
-/

public section

namespace Papers.arxiv_2511_03983

open MeasureTheory ProbabilityTheory NeuralNetwork
open scoped NNReal ENNReal

/-! ### Shared Gaussian Norm and Product Measure Helpers -/

section Helpers

private lemma iIndepFun_gaussian_sum_sq_ge_half_prob {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d : ℕ} (hd : 0 < d) {G : Ω → Fin d → ℝ}
    {v : ℝ≥0} (hv : 0 < (v : ℝ)) (hG_indep : iIndepFun (fun k ω ↦ G ω k) P)
    (hG_law : ∀ k, HasLaw (fun ω ↦ G ω k) (gaussianReal 0 v) P) :
    (1 / 12 : ℝ) ≤ P.real {ω | (d : ℝ) * (v : ℝ) / 2 ≤ ∑ k : Fin d, G ω k ^ 2} := by
  let denom : ℝ := (d : ℝ) * (v : ℝ)
  have hdenom_pos : 0 < denom := mul_pos (Nat.cast_pos.mpr hd) hv
  let Y : Ω → ℝ := fun ω ↦ (∑ k : Fin d, G ω k ^ 2) / denom
  have hG4 : ∀ k : Fin d, MemLp (fun ω ↦ G ω k) 4 P :=
    fun k ↦ memLp_of_hasLaw_gaussianReal (hG_law k) 4 (by simp)
  have hG2 : ∀ k : Fin d, MemLp (fun ω ↦ G ω k ^ 2) 2 P := by
    intro k
    have hm : AEStronglyMeasurable (fun ω ↦ G ω k ^ 2) P :=
      ((hG_law k).aemeasurable.pow_const 2).aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq hm]
    have h4 : Integrable (fun ω ↦ ‖G ω k‖ ^ (4 : ℝ)) P :=
      (hG4 k).integrable_norm_rpow (by norm_num) (by simp)
    refine h4.congr (Filter.Eventually.of_forall fun ω ↦ ?_)
    dsimp only; rw [Real.rpow_ofNat, Real.norm_eq_abs, ← sq_abs (G ω k)]; ring
  have hY_mem : MemLp Y 2 P := by
    have hsum := memLp_finsetSum Finset.univ fun k _ ↦ hG2 k
    have heq : (fun ω ↦ denom⁻¹ * ∑ k : Fin d, G ω k ^ 2) = Y := by
      ext ω; simp only [Y, div_eq_inv_mul]
    rw [← heq]
    exact hsum.const_mul denom⁻¹
  have hG_sq : ∀ k : Fin d, ∫ ω, G ω k ^ 2 ∂P = (v : ℝ) := fun k ↦ by
    have hcomp := (hG_law k).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
    rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero] at hcomp
    exact hcomp
  have hG_pow4 : ∀ k : Fin d, ∫ ω, G ω k ^ 4 ∂P = 3 * (v : ℝ) ^ 2 := fun k ↦ by
    have hcomp := (hG_law k).integral_comp (f := fun t : ℝ ↦ t ^ 4) (by fun_prop)
    have htau : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
      simpa only [sub_zero] using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 v
    exact hcomp.trans htau
  have hY_int : ∫ ω, Y ω ∂P = 1 := by
    simp only [Y, integral_div]
    rw [integral_finsetSum _ fun k _ ↦ (hG2 k).integrable one_le_two]
    simp only [hG_sq, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, denom]
    exact div_self hdenom_pos.ne'
  have hY_sq : ∫ ω, Y ω ^ 2 ∂P ≤ 3 := by
    have hexp : (fun ω ↦ Y ω ^ 2) =
        fun ω ↦ (∑ k : Fin d, ∑ j : Fin d, G ω k ^ 2 * G ω j ^ 2) / denom ^ 2 := by
      ext ω; dsimp only [Y]; rw [div_pow, sq, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
    have hterm_int : ∀ k j : Fin d, Integrable (fun ω ↦ G ω k ^ 2 * G ω j ^ 2) P :=
      fun k j ↦ (hG2 k).integrable_mul (hG2 j)
    rw [hexp, integral_div, integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun j _ ↦ hterm_int k j]
    have hinner : ∀ k : Fin d, ∫ ω, (∑ j : Fin d, G ω k ^ 2 * G ω j ^ 2) ∂P =
        ∑ j : Fin d, ∫ ω, G ω k ^ 2 * G ω j ^ 2 ∂P :=
      fun k ↦ integral_finsetSum _ fun j _ ↦ hterm_int k j
    simp_rw [hinner]
    have hterm_val : ∀ k j : Fin d,
        ∫ ω, G ω k ^ 2 * G ω j ^ 2 ∂P = if k = j then 3 * (v : ℝ) ^ 2 else (v : ℝ) ^ 2 := by
      intro k j
      split_ifs with hkj
      · subst hkj
        rw [show (fun ω ↦ G ω k ^ 2 * G ω k ^ 2) = fun ω ↦ G ω k ^ 4 from funext fun _ ↦ by ring,
          hG_pow4 k]
      · have hind_sq : IndepFun (fun ω ↦ G ω k ^ 2) (fun ω ↦ G ω j ^ 2) P :=
          (hG_indep.indepFun hkj).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
        rw [hind_sq.integral_fun_mul_eq_mul_integral
          (hG2 k).aestronglyMeasurable (hG2 j).aestronglyMeasurable, hG_sq k, hG_sq j, sq]
    rw [Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ hterm_val k j]
    have hsum_eq : (∑ k : Fin d, ∑ j : Fin d,
        if k = j then 3 * (v : ℝ) ^ 2 else (v : ℝ) ^ 2) =
        ((d : ℝ) ^ 2 + 2 * (d : ℝ)) * (v : ℝ) ^ 2 := by
      have hsplit : ∀ k : Fin d,
          (∑ j : Fin d, if k = j then 3 * (v : ℝ) ^ 2 else (v : ℝ) ^ 2) =
            ((d : ℝ) + 2) * (v : ℝ) ^ 2 := fun k ↦ by
        have hrew : (fun j : Fin d ↦ if k = j then 3 * (v : ℝ) ^ 2 else (v : ℝ) ^ 2) =
            fun j : Fin d ↦ (v : ℝ) ^ 2 + if k = j then 2 * (v : ℝ) ^ 2 else 0 := by
          ext j; split_ifs <;> ring
        rw [hrew, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
          Finset.sum_ite_eq]
        simp only [Finset.mem_univ, ↓reduceIte]; ring
      simp_rw [hsplit, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
    rw [hsum_eq, show denom ^ 2 = (d : ℝ) ^ 2 * (v : ℝ) ^ 2 by simp [denom, mul_pow],
      div_le_iff₀ (mul_pos (pow_pos (Nat.cast_pos.mpr hd) 2) (pow_pos hv 2))]
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have hdiff_d : 0 ≤ (d : ℝ) ^ 2 - (d : ℝ) := by nlinarith
    nlinarith [mul_nonneg hdiff_d (sq_nonneg (v : ℝ))]
  have hpz := paleyZygmund_sq_half
    (fun ω ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hdenom_pos.le)
    hY_mem hY_int hY_sq
  have hset : {ω | (1 / 2 : ℝ) ≤ Y ω} = {ω | (d : ℝ) * (v : ℝ) / 2 ≤ ∑ k : Fin d, G ω k ^ 2} := by
    ext ω; simp only [Set.mem_ofPred_eq, Y, le_div_iff₀ hdenom_pos]
    constructor <;> intro h <;> linarith
  rwa [hset] at hpz

private lemma gaussianPi_norm_sq_ge_half_prob {d : ℕ} (hd : 0 < d) :
    (1 / 12 : ℝ) ≤ (gaussianPi (Fin d) 1).real {x : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ k, x k ^ 2} := by
  have hG_indep : iIndepFun (fun k (x : Fin d → ℝ) ↦ x k) (gaussianPi (Fin d) 1) := by
    rw [gaussianPi_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hG_law : ∀ k : Fin d,
      HasLaw (fun x : Fin d → ℝ ↦ x k) (gaussianReal 0 1) (gaussianPi (Fin d) 1) := fun k ↦ by
    rw [gaussianPi_def]
    exact (measurePreserving_eval_infinitePi (fun _ : Fin d ↦ gaussianReal 0 1) k).hasLaw
  have h := iIndepFun_gaussian_sum_sq_ge_half_prob hd zero_lt_one hG_indep hG_law
  simpa only [NNReal.coe_one, mul_one] using h

/-- Lower bound `1 / 48 ≤ P(d / 2 ≤ ‖x‖² ≤ 16 * d)` for `x ∼ N(0, I_d)`. -/
lemma gaussianPi_norm_sq_le_16_and_ge_half_prob {d : ℕ} (hd : 0 < d) :
    (1 / 48 : ℝ) ≤ (gaussianPi (Fin d) 1).real
      {x : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ k, x k ^ 2 ∧ ∑ k, x k ^ 2 ≤ 16 * (d : ℝ)} := by
  let μ := gaussianPi (Fin d) 1
  have hG_law : ∀ k : Fin d, HasLaw (fun x : Fin d → ℝ ↦ x k) (gaussianReal 0 1) μ := fun k ↦ by
    dsimp only [μ]; rw [gaussianPi_def]
    exact (measurePreserving_eval_infinitePi (fun _ : Fin d ↦ gaussianReal 0 1) k).hasLaw
  have hG2_int : ∀ k : Fin d, Integrable (fun x : Fin d → ℝ ↦ x k ^ 2) μ := fun k ↦
    (memLp_of_hasLaw_gaussianReal (hG_law k) 2 (by simp)).integrable_sq
  have hint_sum : ∫ x : Fin d → ℝ, (∑ k : Fin d, x k ^ 2) ∂μ = (d : ℝ) := by
    rw [integral_finsetSum _ fun k _ ↦ hG2_int k]
    have h1 : ∀ k : Fin d, ∫ x : Fin d → ℝ, x k ^ 2 ∂μ = 1 := fun k ↦ by
      have hc := (hG_law k).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
      rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero] at hc
      simpa only [Function.comp_def, NNReal.coe_one] using hc
    simp [h1]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (f := fun x : Fin d → ℝ ↦ ∑ k : Fin d, x k ^ 2)
    (Filter.Eventually.of_forall fun x : Fin d → ℝ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    (integrable_finsetSum Finset.univ fun k _ ↦ hG2_int k) (16 * (d : ℝ))
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hgt_le : μ.real {x : Fin d → ℝ | 16 * (d : ℝ) < ∑ k, x k ^ 2} ≤ 1 / 16 := by
    have hsub : {x : Fin d → ℝ | 16 * (d : ℝ) < ∑ k, x k ^ 2} ⊆
        {x : Fin d → ℝ | 16 * (d : ℝ) ≤ ∑ k, x k ^ 2} := fun x hx ↦ by
      change (16 : ℝ) * d < ∑ k, x k ^ 2 at hx
      change (16 : ℝ) * d ≤ ∑ k, x k ^ 2
      exact le_of_lt hx
    have hm : μ.real {x : Fin d → ℝ | 16 * (d : ℝ) < ∑ k, x k ^ 2} ≤
        μ.real {x : Fin d → ℝ | 16 * (d : ℝ) ≤ ∑ k, x k ^ 2} :=
      measureReal_mono hsub (measure_ne_top μ _)
    have hle16 : μ.real {x : Fin d → ℝ | 16 * (d : ℝ) ≤ ∑ k, x k ^ 2} ≤ 1 / 16 := by
      rw [hint_sum] at hmarkov
      have : (16 * μ.real {x : Fin d → ℝ | 16 * (d : ℝ) ≤ ∑ k, x k ^ 2} - 1) * (d : ℝ) ≤ 0 := by
        linarith
      nlinarith
    exact hm.trans hle16
  let A : Set (Fin d → ℝ) := {x | (d : ℝ) / 2 ≤ ∑ k, x k ^ 2}
  let B : Set (Fin d → ℝ) := {x | 16 * (d : ℝ) < ∑ k, x k ^ 2}
  have huniv : A ⊆ {x : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ k, x k ^ 2 ∧
      ∑ k, x k ^ 2 ≤ 16 * (d : ℝ)} ∪ B := by
    intro x hx
    rcases le_or_gt (∑ k : Fin d, x k ^ 2) (16 * (d : ℝ)) with hle | hgt
    · exact Or.inl ⟨hx, hle⟩
    · exact Or.inr hgt
  have hmono := measureReal_mono huniv (measure_ne_top μ _)
  have hule := measureReal_union_le (μ := μ)
    {x : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ k, x k ^ 2 ∧ ∑ k, x k ^ 2 ≤ 16 * (d : ℝ)} B
  have hA := gaussianPi_norm_sq_ge_half_prob hd
  linarith

private lemma measurePreserving_mul_sign_gaussianPi {ι : Type*} (v : ℝ≥0) (η : ι → ℝ)
    (hη : ∀ i, |η i| = 1) :
    MeasurePreserving (fun (g : ι → ℝ) i ↦ η i * g i) (gaussianPi ι v) (gaussianPi ι v) := by
  refine ⟨Measurable.of_eval fun i ↦ measurable_const.mul (measurable_pi_apply i), ?_⟩
  rw [gaussianPi_def,
    Measure.infinitePi_map_pi (f := fun i (t : ℝ) ↦ η i * t) (fun _ : ι ↦ gaussianReal 0 v)
      fun _ ↦ by fun_prop]
  congrm Measure.infinitePi fun i ↦ ?_
  have hid_law : HasLaw (id : ℝ → ℝ) (gaussianReal 0 v) (gaussianReal 0 v) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  exact (HasLaw.gaussianReal_const_mul_of_abs_eq_one hid_law (hη i)).map_eq

private lemma dotProduct_nonpos_prob_ge_half {d : ℕ} (x₀ : Fin d → ℝ) :
    (1 / 2 : ℝ) ≤ (gaussianPi (Fin d) 1).real {x₁ : Fin d → ℝ | ∑ k, x₀ k * x₁ k ≤ 0} := by
  let μ := gaussianPi (Fin d) 1
  have hmp := measurePreserving_mul_sign_gaussianPi 1 (fun _ : Fin d ↦ (-1 : ℝ))
    (fun _ ↦ by norm_num)
  have hset : MeasurableSet {x₁ : Fin d → ℝ | ∑ k, x₀ k * x₁ k ≤ 0} :=
    measurableSet_le
      (Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k))
      measurable_const
  have hpre : (fun (x₁ : Fin d → ℝ) k ↦ (-1 : ℝ) * x₁ k) ⁻¹' {x₁ | ∑ k, x₀ k * x₁ k ≤ 0} =
      {x₁ | 0 ≤ ∑ k, x₀ k * x₁ k} := by
    ext x₁
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, neg_one_mul]
    constructor <;> intro h
    · have : -(∑ k : Fin d, x₀ k * x₁ k) ≤ 0 := by
        simpa only [mul_neg, Finset.sum_neg_distrib] using h
      linarith
    · have : -(∑ k : Fin d, x₀ k * x₁ k) ≤ 0 := by linarith
      simpa only [mul_neg, Finset.sum_neg_distrib] using this
  have heq : μ.real {x₁ : Fin d → ℝ | ∑ k, x₀ k * x₁ k ≤ 0} =
      μ.real {x₁ : Fin d → ℝ | 0 ≤ ∑ k, x₀ k * x₁ k} := by
    rw [← hpre]; exact (hmp.measureReal_preimage hset.nullMeasurableSet).symm
  have huniv : {x₁ : Fin d → ℝ | ∑ k, x₀ k * x₁ k ≤ 0} ∪
      {x₁ : Fin d → ℝ | 0 ≤ ∑ k, x₀ k * x₁ k} = Set.univ := by
    ext x₁; exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ le_total (∑ k, x₀ k * x₁ k) 0⟩
  have h1 : μ.real Set.univ = 1 := by simp [measureReal_def, measure_univ]
  have hle := measureReal_union_le (μ := μ) {x₁ : Fin d → ℝ | ∑ k, x₀ k * x₁ k ≤ 0}
    {x₁ : Fin d → ℝ | 0 ≤ ∑ k, x₀ k * x₁ k}
  rw [huniv, h1] at hle
  linarith

/-- Lower bound `1 / 96 ≤ P(d / 2 ≤ ‖x₁‖² ≤ 16 * d ∧ 0 ≤ ⟨x₀, x₁⟩)` for `x₁ ∼ N(0, I_d)`. -/
lemma dotProduct_nonneg_and_norm_prob_ge {d : ℕ} (hd : 0 < d) (x₀ : Fin d → ℝ) :
    (1 / 96 : ℝ) ≤ (gaussianPi (Fin d) 1).real
      {x₁ : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ k, x₁ k ^ 2 ∧ ∑ k, x₁ k ^ 2 ≤ 16 * (d : ℝ) ∧
        0 ≤ ∑ k, x₀ k * x₁ k} := by
  let μ := gaussianPi (Fin d) 1
  let B : Set (Fin d → ℝ) :=
    {x₁ | (d : ℝ) / 2 ≤ ∑ k, x₁ k ^ 2 ∧ ∑ k, x₁ k ^ 2 ≤ 16 * (d : ℝ)}
  let Bpos : Set (Fin d → ℝ) := {x₁ ∈ B | 0 ≤ ∑ k, x₀ k * x₁ k}
  let Bneg : Set (Fin d → ℝ) := {x₁ ∈ B | ∑ k, x₀ k * x₁ k ≤ 0}
  have hmp := measurePreserving_mul_sign_gaussianPi 1 (fun _ : Fin d ↦ (-1 : ℝ))
    (fun _ ↦ by norm_num)
  have hB_meas : MeasurableSet B :=
    (measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ ↦
      (measurable_pi_apply k).pow_const 2)).inter
      (measurableSet_le (Finset.measurable_sum _ fun k _ ↦
        (measurable_pi_apply k).pow_const 2) measurable_const)
  have hBpos_meas : MeasurableSet Bpos := hB_meas.inter
    (measurableSet_le measurable_const (Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k)))
  have hpre : (fun (x₁ : Fin d → ℝ) k ↦ (-1 : ℝ) * x₁ k) ⁻¹' Bpos = Bneg := by
    ext x₁
    simp only [Set.mem_preimage, Bpos, Bneg, B, Set.mem_ofPred_eq,
      neg_one_mul, neg_sq, mul_neg, Finset.sum_neg_distrib, neg_nonneg]
  have heq : μ.real Bpos = μ.real Bneg := by
    rw [← hpre]; exact (hmp.measureReal_preimage hBpos_meas.nullMeasurableSet).symm
  have hunion : B ⊆ Bpos ∪ Bneg := fun x₁ hx ↦ by
    rcases le_total 0 (∑ k, x₀ k * x₁ k) with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩
  have hmono := measureReal_mono hunion (measure_ne_top μ _)
  have hule := measureReal_union_le (μ := μ) Bpos Bneg
  have hB := gaussianPi_norm_sq_le_16_and_ge_half_prob hd
  have hset_eq : {x₁ : Fin d → ℝ | (d : ℝ) / 2 ≤ ∑ k, x₁ k ^ 2 ∧ ∑ k, x₁ k ^ 2 ≤ 16 * (d : ℝ) ∧
      0 ≤ ∑ k, x₀ k * x₁ k} = Bpos := by
    ext x₁; simp only [Bpos, B, Set.mem_ofPred_eq, and_assoc]
  rw [hset_eq]
  linarith

/-- Any index `i : Fin 2` differs from its opposite token index `if i = 0 then 1 else 0`. -/
lemma other_fin2_ne (i : Fin 2) : i ≠ (if i = 0 then 1 else 0) := by
  fin_cases i <;> decide

/-- Split a sum over `Fin 2` into the term at `i` and the term at `if i = 0 then 1 else 0`. -/
lemma sum_fin2_eq_add_other (i : Fin 2) (f : Fin 2 → ℝ) :
    ∑ r : Fin 2, f r = f i + f (if i = 0 then 1 else 0) := by
  fin_cases i <;> simp [Fin.sum_univ_two, add_comm]

/-- Lower bound `c * μ.real s ≤ ∫ f` for nonnegative integrable `f` bounded below by `c` on `s`. -/
lemma setIntegral_const_mul_ge {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {s : Set α} (hs : MeasurableSet s) {f : α → ℝ}
    (hf : Integrable f μ) (hf_nonneg : ∀ x, 0 ≤ f x) {c : ℝ} (hc_ge : ∀ x ∈ s, c ≤ f x) :
    c * μ.real s ≤ ∫ x, f x ∂μ := by
  have hsplit := (integral_add_compl hs hf).symm
  have hcompl : 0 ≤ ∫ x in sᶜ, f x ∂μ := setIntegral_nonneg hs.compl fun x _ ↦ hf_nonneg x
  have hmono := setIntegral_mono_on integrableOn_const hf.integrableOn hs hc_ge
  simp only [setIntegral_const, smul_eq_mul, mul_comm (μ.real s) c] at hmono
  linarith

/-- Product-measure probability lower bound by slicing over a measurable base event `A`. -/
lemma prod_event_prob_ge {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (α × β)} (hE : MeasurableSet E) {A : Set α} (hA : MeasurableSet A)
    {p q : ℝ} (_hp : 0 ≤ p) (hq : 0 ≤ q) (hAp : p ≤ μ.real A)
    (hslice : ∀ x ∈ A, q ≤ ν.real {y | (x, y) ∈ E}) :
    p * q ≤ (μ.prod ν).real E := by
  have hind : Integrable (E.indicator fun _ ↦ (1 : ℝ)) (μ.prod ν) :=
    (integrable_const (1 : ℝ)).indicator hE
  have hint_prod : (μ.prod ν).real E =
      ∫ x, (∫ y, (E.indicator fun _ ↦ (1 : ℝ)) (x, y) ∂ν) ∂μ := by
    rw [← integral_prod _ hind, integral_indicator hE]; simp [smul_eq_mul]
  have hslice_eq : ∀ x, (∫ y, (E.indicator fun _ ↦ (1 : ℝ)) (x, y) ∂ν) =
      ν.real {y | (x, y) ∈ E} := fun x ↦ by
    have hs : MeasurableSet {y | (x, y) ∈ E} := hE.preimage (measurable_const.prodMk measurable_id)
    have hind_x : (fun y ↦ (E.indicator fun _ ↦ (1 : ℝ)) (x, y)) =
        {y | (x, y) ∈ E}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext y; by_cases hy : (x, y) ∈ E <;> simp [hy]
    rw [hind_x, integral_indicator hs]; simp [smul_eq_mul]
  let f : α → ℝ := fun x ↦ ν.real {y | (x, y) ∈ E}
  have hf_int : Integrable f μ := hind.integral_prod_left.congr
    (Filter.Eventually.of_forall hslice_eq)
  have hmain := setIntegral_const_mul_ge hA hf_int (fun _ ↦ measureReal_nonneg) hslice
  have hmul : p * q ≤ q * μ.real A := by nlinarith
  rw [hint_prod]; simp_rw [hslice_eq]; exact hmul.trans hmain

end Helpers

/-! ### Disproof of `lma:attn_variance` (`submission.tex:913-929`) -/

section AttnVarianceCounterexample

private noncomputable def attnQKVVar (d_model : ℕ) : ℝ≥0 :=
  ⟨1 / (d_model : ℝ), by positivity⟩

/-- Softmax attention weight assigned by token `i` to token `r` in a 2-token sequence. -/
noncomputable def mhaTwoTokenWeight {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H)
    (X : Fin 2 → Fin d_model → ℝ) (i r : Fin 2) : ℝ :=
  attentionWeights (fullMask 2 2)
    (fun s ↦ (M.heads h).wq.eval (X s)) (fun s ↦ (M.heads h).wk.eval (X s)) i r

lemma mhaTwoTokenWeight_def {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H)
    (X : Fin 2 → Fin d_model → ℝ) (i r : Fin 2) :
    mhaTwoTokenWeight M h X i r = attentionWeights (fullMask 2 2)
      (fun s ↦ (M.heads h).wq.eval (X s)) (fun s ↦ (M.heads h).wk.eval (X s)) i r := by
  rfl

/-- Two-token attention weights are nonnegative. -/
lemma mhaTwoTokenWeight_nonneg {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H)
    (X : Fin 2 → Fin d_model → ℝ) (i r : Fin 2) :
    0 ≤ mhaTwoTokenWeight M h X i r :=
  attentionWeights_nonneg _ _ _ i r

/-- Two-token attention weights at query `i` sum to `1`. -/
lemma mhaTwoTokenWeight_sum {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H)
    (X : Fin 2 → Fin d_model → ℝ) (i : Fin 2) :
    mhaTwoTokenWeight M h X i i + mhaTwoTokenWeight M h X i (if i = 0 then 1 else 0) = 1 := by
  rw [← sum_fin2_eq_add_other i (fun r ↦ mhaTwoTokenWeight M h X i r)]
  exact sum_univ_attentionWeights_eq_one _ _ (fullMask_nonempty (by decide : 0 < 2) i)

private lemma mhaTwoTokenWeight_flipWQ {H d_model d_head : ℕ} (hH : 0 < H)
    (ω : AttnSample H 2 d_model d_head) (i : Fin 2) :
    let h₀ : Fin H := ⟨0, hH⟩
    let i' : Fin 2 := if i = 0 then 1 else 0
    let ω' : AttnSample H 2 d_model d_head :=
      (ω.1, fun idx ↦ if idx.2.1 = 0 then -ω.2.1 idx else ω.2.1 idx, ω.2.2)
    mhaTwoTokenWeight (attnSampleM H 2 d_model d_head ω') h₀ (attnSampleX ω') i i =
      mhaTwoTokenWeight (attnSampleM H 2 d_model d_head ω) h₀ (attnSampleX ω) i i' ∧
    mhaTwoTokenWeight (attnSampleM H 2 d_model d_head ω') h₀ (attnSampleX ω') i i' =
      mhaTwoTokenWeight (attnSampleM H 2 d_model d_head ω) h₀ (attnSampleX ω) i i := by
  intro h₀ i' ω'
  let M := attnSampleM H 2 d_model d_head ω
  let M' := attnSampleM H 2 d_model d_head ω'
  let X := attnSampleX ω
  have hX' : attnSampleX ω' = X := by ext r k; simp [X, ω', attnSampleX_apply]
  have hM_zero := ((isZeroBiasMHA_iff _).mp
    (((isMHAHeInit_iff _ _).mp (isMHAHeInit_attnSampleM H 2 d_model d_head)).1 ω)).2 h₀
  have hM'_zero := ((isZeroBiasMHA_iff _).mp
    (((isMHAHeInit_iff _ _).mp (isMHAHeInit_attnSampleM H 2 d_model d_head)).1 ω')).2 h₀
  have hscore : ∀ r : Fin 2,
      attentionScore d_head ((M'.heads h₀).wq.eval (X i)) ((M'.heads h₀).wk.eval (X r)) =
        - attentionScore d_head ((M.heads h₀).wq.eval (X i)) ((M.heads h₀).wk.eval (X r)) := by
    intro r
    have hwq : (M'.heads h₀).wq.eval (X i) = - (M.heads h₀).wq.eval (X i) := by
      ext m
      simp only [M', M, ω', AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        attnSampleM_wq_weight, hM'_zero.1, hM_zero.1, Pi.zero_apply, add_zero,
        Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, ↓reduceIte]
    have hwk : (M'.heads h₀).wk.eval (X r) = (M.heads h₀).wk.eval (X r) := by
      ext m
      simp only [M', M, ω', AffineLayer.eval_apply, Matrix.mulVec, dotProduct,
        attnSampleM_wk_weight, hM'_zero.2.1, hM_zero.2.1, Pi.zero_apply, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hne : (1 : Fin 3) ≠ 0 := by decide
      simp [hne]
    rw [hwq, hwk, show -(M.heads h₀).wq.eval (X i) = (-1 : ℝ) • (M.heads h₀).wq.eval (X i)
      from by ext; simp, attentionScore_smul_left]
    ring
  let s0 := attentionScore d_head ((M.heads h₀).wq.eval (X i)) ((M.heads h₀).wk.eval (X i))
  let s1 := attentionScore d_head ((M.heads h₀).wq.eval (X i)) ((M.heads h₀).wk.eval (X i'))
  have hsum_exp : ∀ f : Fin 2 → ℝ, ∑ r ∈ fullMask 2 2 i, Real.exp (f r) =
      Real.exp (f i) + Real.exp (f i') := fun f ↦ by
    rw [fullMask_def]; exact sum_fin2_eq_add_other i (fun r ↦ Real.exp (f r))
  have hsoftmax : ∀ r : Fin 2,
      mhaTwoTokenWeight M' h₀ X i r =
        Real.exp (- attentionScore d_head ((M.heads h₀).wq.eval (X i))
          ((M.heads h₀).wk.eval (X r))) / (Real.exp (-s0) + Real.exp (-s1)) := fun r ↦ by
    simp only [mhaTwoTokenWeight, attentionWeights_of_mem _ _ _ _ (mem_fullMask i r),
      Finset.softmax_apply, hscore, hsum_exp, s0, s1]
  have hswap : ∀ a b : ℝ,
      Real.exp (-a) / (Real.exp (-a) + Real.exp (-b)) =
        Real.exp b / (Real.exp b + Real.exp a) := fun a b ↦ by
    have hmul : Real.exp (a + b) ≠ 0 := (Real.exp_pos _).ne'
    have h1 : Real.exp (-a) * Real.exp (a + b) = Real.exp b := by
      rw [← Real.exp_add, show -a + (a + b) = b by ring]
    have h2 : Real.exp (-b) * Real.exp (a + b) = Real.exp a := by
      rw [← Real.exp_add, show -b + (a + b) = a by ring]
    calc
      Real.exp (-a) / (Real.exp (-a) + Real.exp (-b)) =
          (Real.exp (-a) * Real.exp (a + b)) /
            ((Real.exp (-a) + Real.exp (-b)) * Real.exp (a + b)) := by
          rw [mul_div_mul_right _ _ hmul]
      _ = Real.exp b / (Real.exp b + Real.exp a) := by rw [add_mul, h1, h2]
  have hm0 : mhaTwoTokenWeight M h₀ X i i = Real.exp s0 / (Real.exp s0 + Real.exp s1) := by
    simp only [mhaTwoTokenWeight, attentionWeights_of_mem _ _ _ _ (mem_fullMask i i),
      Finset.softmax_apply, hsum_exp, s0, s1]
  have hm1 : mhaTwoTokenWeight M h₀ X i i' = Real.exp s1 / (Real.exp s0 + Real.exp s1) := by
    simp only [mhaTwoTokenWeight, attentionWeights_of_mem _ _ _ _ (mem_fullMask i i'),
      Finset.softmax_apply, hsum_exp, s0, s1]
  rw [hX']
  refine ⟨?_, ?_⟩
  · rw [hsoftmax i, hswap s0 s1, add_comm (Real.exp s1), hm1]
  · rw [hsoftmax i', add_comm (Real.exp (-s0)), hswap s1 s0, hm0]

private lemma measurePreserving_flipWQ (H N d_model d_head : ℕ) :
    MeasurePreserving
      (fun ω : AttnSample H N d_model d_head ↦
        (ω.1, fun idx ↦ if idx.2.1 = 0 then -ω.2.1 idx else ω.2.1 idx, ω.2.2))
      (attnInitMeasure H N d_model d_head) (attnInitMeasure H N d_model d_head) := by
  have := isProbabilityMeasure_gaussianPi (Fin N × Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model)
    ⟨1 / (d_model : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin d_model × Fin (H * d_head))
    ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩
  have hqkv : MeasurePreserving
      (fun (g : Fin H × Fin 3 × Fin d_head × Fin d_model → ℝ) idx ↦
        if idx.2.1 = 0 then -g idx else g idx)
      (gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model) (attnQKVVar d_model))
      (gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model) (attnQKVVar d_model)) := by
    have hmp := measurePreserving_mul_sign_gaussianPi
      (ι := Fin H × Fin 3 × Fin d_head × Fin d_model)
      (attnQKVVar d_model) (fun idx ↦ if idx.2.1 = 0 then (-1 : ℝ) else 1)
      (fun idx ↦ by split_ifs <;> norm_num)
    simpa only [ite_mul, neg_one_mul, one_mul] using hmp
  rw [attnInitMeasure_def]
  exact (MeasurePreserving.id _).prod (hqkv.prod (MeasurePreserving.id _))

private lemma abs_weight_diff_ge_of_score_diff {H d_model d_head : ℕ}
    (M : MultiHeadAttention H d_model d_head d_head) (h : Fin H)
    (X : Fin 2 → Fin d_model → ℝ) (i : Fin 2)
    (hdiff : (1 / 8 : ℝ) ≤ |attentionScore d_head ((M.heads h).wq.eval (X i))
        ((M.heads h).wk.eval (X i)) -
      attentionScore d_head ((M.heads h).wq.eval (X i))
        ((M.heads h).wk.eval (X (if i = 0 then 1 else 0)))|) :
    (1 / 17 : ℝ) ≤ |mhaTwoTokenWeight M h X i i -
      mhaTwoTokenWeight M h X i (if i = 0 then 1 else 0)| := by
  let i' : Fin 2 := if i = 0 then 1 else 0
  let s0 := attentionScore d_head ((M.heads h).wq.eval (X i)) ((M.heads h).wk.eval (X i))
  let s1 := attentionScore d_head ((M.heads h).wq.eval (X i)) ((M.heads h).wk.eval (X i'))
  have hsum_exp : ∀ f : Fin 2 → ℝ, ∑ r ∈ fullMask 2 2 i, Real.exp (f r) =
      Real.exp (f i) + Real.exp (f i') := fun f ↦ by
    rw [fullMask_def]; exact sum_fin2_eq_add_other i (fun r ↦ Real.exp (f r))
  have hw0 : mhaTwoTokenWeight M h X i i = Real.exp s0 / (Real.exp s0 + Real.exp s1) := by
    simp only [mhaTwoTokenWeight, attentionWeights_of_mem _ _ _ _ (mem_fullMask i i),
      Finset.softmax_apply, hsum_exp, s0, s1]
  have hw1 : mhaTwoTokenWeight M h X i i' = Real.exp s1 / (Real.exp s0 + Real.exp s1) := by
    simp only [mhaTwoTokenWeight, attentionWeights_of_mem _ _ _ _ (mem_fullMask i i'),
      Finset.softmax_apply, hsum_exp, s0, s1]
  have hden : 0 < Real.exp s0 + Real.exp s1 := add_pos (Real.exp_pos s0) (Real.exp_pos s1)
  have hdiff_eq : |mhaTwoTokenWeight M h X i i - mhaTwoTokenWeight M h X i i'| =
      |Real.exp s0 - Real.exp s1| / (Real.exp s0 + Real.exp s1) := by
    rw [hw0, hw1, ← sub_div, abs_div, abs_of_pos hden]
  have hbound : ∀ a b : ℝ, (1 / 8 : ℝ) ≤ a - b →
      (1 / 17 : ℝ) ≤ (Real.exp a - Real.exp b) / (Real.exp a + Real.exp b) := by
    intro a b hab
    have hexp_ge : (9 / 8 : ℝ) ≤ Real.exp (a - b) := by
      have := Real.add_one_le_exp (a - b); linarith
    have hea : Real.exp a = Real.exp (a - b) * Real.exp b := by
      rw [← Real.exp_add, sub_add_cancel]
    have hpos : 0 < Real.exp a + Real.exp b := add_pos (Real.exp_pos a) (Real.exp_pos b)
    rw [le_div_iff₀ hpos, hea]
    have hb_pos : 0 < Real.exp b := Real.exp_pos b
    nlinarith
  rw [hdiff_eq]
  rcases le_abs.mp hdiff with hpos | hneg
  · have hge := hbound s0 s1 hpos
    have hnn : 0 ≤ Real.exp s0 - Real.exp s1 := by
      have : 0 < Real.exp s0 + Real.exp s1 := hden
      have := (le_div_iff₀ hden).mp hge; linarith
    rwa [abs_of_nonneg hnn]
  · have hpos : (1 / 8 : ℝ) ≤ s1 - s0 := by linarith
    have hge := hbound s1 s0 hpos
    have hnn : 0 ≤ Real.exp s1 - Real.exp s0 := by
      have : 0 < Real.exp s1 + Real.exp s0 := add_pos (Real.exp_pos s1) (Real.exp_pos s0)
      have := (le_div_iff₀ this).mp hge; linarith
    rw [abs_sub_comm, abs_of_nonneg hnn, add_comm (Real.exp s0)]
    exact hge

private lemma measurePreserving_x01_wq_wk {H d_model d_head : ℕ} (hH : 0 < H) (i : Fin 2) :
    let i' : Fin 2 := if i = 0 then 1 else 0
    let h₀ : Fin H := ⟨0, hH⟩
    let μX : Measure (Fin d_model → ℝ) := gaussianPi (Fin d_model) 1
    let μQK : Measure (Fin d_head × Fin d_model → ℝ) :=
      gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)
    MeasurePreserving
      (fun ω : AttnSample H 2 d_model d_head ↦
        (fun k ↦ ω.1 (i, k), fun k ↦ ω.1 (i', k),
          fun p ↦ ω.2.1 (h₀, 0, p.1, p.2), fun p ↦ ω.2.1 (h₀, 1, p.1, p.2)))
      (attnInitMeasure H 2 d_model d_head) (μX.prod (μX.prod (μQK.prod μQK))) := by
  intro i' h₀ μX μQK
  have := isProbabilityMeasure_gaussianPi (Fin 2 × Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model)
    ⟨1 / (d_model : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin d_model × Fin (H * d_head))
    ⟨1 / ((H * d_head : ℕ) : ℝ), by positivity⟩
  have := isProbabilityMeasure_gaussianPi (Fin d_model) 1
  have := isProbabilityMeasure_gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)
  have hmpX : MeasurePreserving
      (fun (x : Fin 2 × Fin d_model → ℝ) ↦ (fun k ↦ x (i, k), fun k ↦ x (i', k)))
      (gaussianPi (Fin 2 × Fin d_model) 1) (μX.prod μX) := by
    have he_inj : Function.Injective (fun k : Fin d_model ↦ (i, k)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hg_inj : Function.Injective (fun k : Fin d_model ↦ (i', k)) :=
      fun _ _ h ↦ (Prod.ext_iff.mp h).2
    have hdisj : Disjoint (Set.range fun k : Fin d_model ↦ (i, k))
        (Set.range fun k : Fin d_model ↦ (i', k)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨k₁, rfl⟩ ⟨k₂, hk₂⟩
      exact other_fin2_ne i (Prod.ext_iff.mp hk₂).1.symm
    refine ⟨(Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _), ?_⟩
    rw [gaussianPi_def, TauCeti.Probability.infinitePi_map_pair_comp _ hg_inj hdisj,
      Measure.map_infinitePi_infinitePi_of_inj he_inj]
    simp only [μX, gaussianPi_def]
  have hmpQK : MeasurePreserving
      (fun (w : Fin H × Fin 3 × Fin d_head × Fin d_model → ℝ) ↦
        (fun p ↦ w (h₀, 0, p.1, p.2), fun p ↦ w (h₀, 1, p.1, p.2)))
      (gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model) (attnQKVVar d_model))
      (μQK.prod μQK) := by
    let e : Fin d_head × Fin d_model → Fin H × Fin 3 × Fin d_head × Fin d_model :=
      fun p ↦ (h₀, 0, p.1, p.2)
    let g : Fin d_head × Fin d_model → Fin H × Fin 3 × Fin d_head × Fin d_model :=
      fun p ↦ (h₀, 1, p.1, p.2)
    have he_inj : Function.Injective e := fun p₁ p₂ h ↦ by
      have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
      exact Prod.ext (Prod.ext_iff.mp h2).1 (Prod.ext_iff.mp h2).2
    have hg_inj : Function.Injective g := fun p₁ p₂ h ↦ by
      have h2 := (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
      exact Prod.ext (Prod.ext_iff.mp h2).1 (Prod.ext_iff.mp h2).2
    have hdisj : Disjoint (Set.range e) (Set.range g) := by
      rw [Set.disjoint_left]
      rintro _ ⟨p₁, rfl⟩ ⟨p₂, hp⟩
      have h01 : (0 : Fin 3) = 1 := (Prod.ext_iff.mp (Prod.ext_iff.mp hp).2).1.symm
      exact absurd h01 (by decide)
    refine ⟨(Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk
      (Measurable.of_eval fun _ ↦ measurable_pi_apply _), ?_⟩
    rw [gaussianPi_def, TauCeti.Probability.infinitePi_map_pair_comp _ hg_inj hdisj,
      Measure.map_infinitePi_infinitePi_of_inj he_inj]
    simp only [μQK, gaussianPi_def]
  have hmp_top : MeasurePreserving
      (fun ω : AttnSample H 2 d_model d_head ↦ (ω.1, ω.2.1))
      (attnInitMeasure H 2 d_model d_head)
      ((gaussianPi (Fin 2 × Fin d_model) 1).prod
        (gaussianPi (Fin H × Fin 3 × Fin d_head × Fin d_model) (attnQKVVar d_model))) := by
    rw [attnInitMeasure_def]
    exact (MeasurePreserving.id _).prod measurePreserving_fst
  exact (measurePreserving_prodAssoc μX μX (μQK.prod μQK)).comp ((hmpX.prod hmpQK).comp hmp_top)

/-- Measurability of two-token softmax weights in `(X, W_Q, W_K)`. -/
lemma mhaTwoTokenWeight_measurable {d_model d_head : ℕ} (i r : Fin 2) :
    Measurable (fun p : (Fin 2 × Fin d_model → ℝ) ×
        ((Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ)) ↦
      attentionWeights (fullMask 2 2)
        (fun s a ↦ ∑ k : Fin d_model, p.2.1 a k * p.1 (s, k))
        (fun s a ↦ ∑ k : Fin d_model, p.2.2 a k * p.1 (s, k)) i r) := by
  let score : (Fin 2 × Fin d_model → ℝ) ×
      ((Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ)) → Fin 2 → ℝ :=
    fun p s ↦ attentionScore d_head (fun a ↦ ∑ k : Fin d_model, p.2.1 a k * p.1 (i, k))
      (fun a ↦ ∑ k : Fin d_model, p.2.2 a k * p.1 (s, k))
  have hscore : ∀ s : Fin 2, Measurable (fun p ↦ score p s) := fun s ↦ by
    simp only [score, attentionScore_def]
    refine (Finset.measurable_sum _ fun a _ ↦ ?_).div_const _
    exact (Finset.measurable_sum _ fun k _ ↦ by fun_prop).mul
      (Finset.measurable_sum _ fun k _ ↦ by fun_prop)
  have hrew : (fun p : (Fin 2 × Fin d_model → ℝ) ×
        ((Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ)) ↦
      attentionWeights (fullMask 2 2)
        (fun s a ↦ ∑ k : Fin d_model, p.2.1 a k * p.1 (s, k))
        (fun s a ↦ ∑ k : Fin d_model, p.2.2 a k * p.1 (s, k)) i r) =
      fun p ↦ Real.exp (score p r) /
        (Real.exp (score p i) + Real.exp (score p (if i = 0 then 1 else 0))) := by
    ext p
    rw [attentionWeights_of_mem _ _ _ _ (mem_fullMask i r), Finset.softmax_apply, fullMask_def,
      sum_fin2_eq_add_other i (fun s ↦ Real.exp (score p s))]
  rw [hrew]
  exact (hscore r).exp.div ((hscore i).exp.add (hscore _).exp)

/-- Exact two-token expansion of a zero-bias attention head in terms of `mhaTwoTokenWeight`. -/
lemma evalZeroBiasHead_twoTokens {H d_model d_head : ℕ}
    {M : MultiHeadAttention H d_model d_head d_head} (hzero : IsZeroBiasMHA M) (h : Fin H)
    (X : Fin 2 → Fin d_model → ℝ) (i : Fin 2) (a : Fin d_head) :
    evalZeroBiasHead (mhaHeadWeights M h) X i a =
      ∑ k : Fin d_model, (M.heads h).wv.weight a k *
        (mhaTwoTokenWeight M h X i i * X i k +
          mhaTwoTokenWeight M h X i (if i = 0 then 1 else 0) *
            X (if i = 0 then 1 else 0) k) := by
  have hhead := congrFun (congrFun (evalZeroBiasHead_eq_head_eval M hzero X h) i) a
  have hwvb : (M.heads h).wv.bias = 0 := (((isZeroBiasMHA_iff M).mp hzero).2 h).2.2
  rw [hhead, AttentionHead.eval_apply, scaledDotProductAttention_apply, fullMask_def,
    sum_fin2_eq_add_other i]
  simp only [mhaTwoTokenWeight, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hwvb,
    Pi.zero_apply, add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private lemma integral_evalZeroBiasHead_twoTokens_sq {H d_model d_head : ℕ}
    (hH : 0 < H) (i : Fin 2) (a : Fin d_head) :
    let P := attnInitMeasure H 2 d_model d_head
    let M := attnSampleM H 2 d_model d_head
    let h₀ : Fin H := ⟨0, hH⟩
    let i' : Fin 2 := if i = 0 then 1 else 0
    ∫ ω, evalZeroBiasHead (mhaHeadWeights (M ω) h₀) (attnSampleX ω) i a ^ 2 ∂P =
      (1 / (d_model : ℝ)) * ∑ k : Fin d_model,
        ∫ ω, (mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i * attnSampleX ω i k +
          mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i' * attnSampleX ω i' k) ^ 2 ∂P := by
  intro P M h₀ i'
  have hM := isMHAHeInit_attnSampleM H 2 d_model d_head
  have hM' := (isMHAHeInit_iff P M).mp hM
  have hzero : ∀ ω, IsZeroBiasMHA (M ω) := hM'.1
  have hproj := hM'.2.2.1 h₀
  have hX := isGaussianEntries_attnSampleX H 2 d_model d_head
  let Wv : AttnSample H 2 d_model d_head → Fin d_model → ℝ :=
    fun ω k ↦ ((M ω).heads h₀).wv.weight a k
  let Z : AttnSample H 2 d_model d_head → Fin d_model → ℝ := fun ω k ↦
    mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i * attnSampleX ω i k +
      mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i' * attnSampleX ω i' k
  have hWv_gauss : IsGaussianEntries P (fun ω (_ : Fin 1) k ↦ Wv ω k) (attnQKVVar d_model) := by
    have h2 := (isGaussianEntries_iff P _ _).mp (hproj.2 2)
    refine (isGaussianEntries_iff P _ _).mpr ⟨?_, fun _ k ↦ ?_⟩
    · have heq : (fun (p : Fin 1 × Fin d_model) ω ↦ Wv ω p.2) =
          fun p ω ↦ mhaHeadProj (M ω) h₀ 2 a p.2 := by
        ext p ω; simp [Wv, mhaHeadProj_two, mhaHeadWeights_def]
      rw [heq]
      exact h2.1.precomp (g := fun p : Fin 1 × Fin d_model ↦ (a, p.2))
        fun _ _ h ↦ Prod.ext (Subsingleton.elim _ _) (Prod.ext_iff.mp h).2
    · rw [show (fun ω ↦ Wv ω k) = fun ω ↦ mhaHeadProj (M ω) h₀ 2 a k from
        funext fun ω ↦ by simp [Wv, mhaHeadProj_two, mhaHeadWeights_def]]
      exact h2.2 a k
  have hWv_indep : iIndepFun (fun k ω ↦ Wv ω k) P :=
    ((isGaussianEntries_iff P _ _).mp hWv_gauss).1.precomp
      (g := fun k : Fin d_model ↦ ((0 : Fin 1), k)) fun _ _ h ↦ (Prod.ext_iff.mp h).2
  have hWv_law : ∀ k, HasLaw (fun ω ↦ Wv ω k) (gaussianReal 0 (attnQKVVar d_model)) P :=
    fun k ↦ ((isGaussianEntries_iff P _ _).mp hWv_gauss).2 0 k
  have hC_meas : AEMeasurable (fun ω : AttnSample H 2 d_model d_head ↦ ω.1) P :=
    measurable_fst.aemeasurable
  have hQ_meas : AEMeasurable (fun ω ↦ mhaHeadProj (M ω) h₀ 0) P :=
    aemeasurable_of_isGaussianEntries (hproj.2 0)
  have hK_meas : AEMeasurable (fun ω ↦ mhaHeadProj (M ω) h₀ 1) P :=
    aemeasurable_of_isGaussianEntries (hproj.2 1)
  have hV_meas : AEMeasurable (fun ω ↦ mhaHeadProj (M ω) h₀ 2) P :=
    aemeasurable_of_isGaussianEntries (hproj.2 2)
  have hB_meas : AEMeasurable
      (fun ω ↦ (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1)) P := hQ_meas.prodMk hK_meas
  have hCBA : IndepFun (fun ω : AttnSample H 2 d_model d_head ↦ ω.1)
      (fun ω ↦ ((mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1),
        mhaHeadProj (M ω) h₀ 2)) P := by
    have hind := (indepFun_attnSampleM_x H 2 d_model d_head).symm
    have hψ : Measurable (fun p :
        (Fin H → (Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ) ×
          (Fin d_head → Fin d_model → ℝ)) × (Fin d_model → Fin (H * d_head) → ℝ) ↦
        (((p.1 h₀).1, (p.1 h₀).2.1), (p.1 h₀).2.2)) := by fun_prop
    have hφ : Measurable (fun X' : Fin 2 → Fin d_model → ℝ ↦
        fun p : Fin 2 × Fin d_model ↦ X' p.1 p.2) := by fun_prop
    have heq1 : (fun ω : AttnSample H 2 d_model d_head ↦ fun p : Fin 2 × Fin d_model ↦
        attnSampleX ω p.1 p.2) = fun ω ↦ ω.1 := by
      ext ω p; simp [attnSampleX_apply]
    have hcomp := hind.comp hφ hψ
    simpa only [Function.comp_def, heq1, mhaWeightPair_def, mhaHeadProj_zero, mhaHeadProj_one,
      mhaHeadProj_two] using hcomp
  have hBA : IndepFun (fun ω ↦ (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1))
      (fun ω ↦ mhaHeadProj (M ω) h₀ 2) P := by
    have hdisj : Disjoint ({0, 1} : Finset (Fin 3)) {2} := by decide
    have hfin := hproj.1.indepFun_finset₀ {0, 1} {2} hdisj
      fun c ↦ aemeasurable_of_isGaussianEntries (hproj.2 c)
    have hφ : Measurable (fun g : ↥({0, 1} : Finset (Fin 3)) → Fin d_head → Fin d_model → ℝ ↦
        (g ⟨0, by decide⟩, g ⟨1, by decide⟩)) := by fun_prop
    have hψ : Measurable (fun g : ↥({2} : Finset (Fin 3)) → Fin d_head → Fin d_model → ℝ ↦
        g ⟨2, by decide⟩) := by fun_prop
    simpa only [Function.comp_def] using hfin.comp hφ hψ
  have hInd_full : IndepFun (fun ω ↦ (ω.1, (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1)))
      (fun ω ↦ mhaHeadProj (M ω) h₀ 2) P :=
    indepFun_prod_left_of_indepFun_prod_right hC_meas hB_meas hV_meas hCBA hBA
  let zMap : (Fin 2 × Fin d_model → ℝ) ×
      ((Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ)) →
      Fin d_model → ℝ := fun q k ↦
    attentionWeights (fullMask 2 2)
      (fun s a' ↦ ∑ r : Fin d_model, q.2.1 a' r * q.1 (s, r))
      (fun s a' ↦ ∑ r : Fin d_model, q.2.2 a' r * q.1 (s, r)) i i * q.1 (i, k) +
    attentionWeights (fullMask 2 2)
      (fun s a' ↦ ∑ r : Fin d_model, q.2.1 a' r * q.1 (s, r))
      (fun s a' ↦ ∑ r : Fin d_model, q.2.2 a' r * q.1 (s, r)) i i' * q.1 (i', k)
  have hZ_meas : Measurable zMap := by
    refine measurable_pi_iff.mpr fun k ↦ ?_
    exact ((mhaTwoTokenWeight_measurable i i).mul
      ((measurable_pi_apply (i, k)).comp measurable_fst)).add
      ((mhaTwoTokenWeight_measurable i i').mul
      ((measurable_pi_apply (i', k)).comp measurable_fst))
  have hZ_eval : ∀ ω k, zMap (ω.1, (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1)) k =
      Z ω k := fun ω k ↦ by
    have hb := ((isZeroBiasMHA_iff _).mp (hzero ω)).2 h₀
    have hwq_eq : (fun s ↦ ((M ω).heads h₀).wq.eval (attnSampleX ω s)) =
        fun s a' ↦ ∑ r : Fin d_model, mhaHeadProj (M ω) h₀ 0 a' r * ω.1 (s, r) := by
      ext s a'
      simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hb.1, Pi.zero_apply,
        add_zero, mhaHeadProj_zero, mhaHeadWeights_def, attnSampleX_apply]
    have hwk_eq : (fun s ↦ ((M ω).heads h₀).wk.eval (attnSampleX ω s)) =
        fun s a' ↦ ∑ r : Fin d_model, mhaHeadProj (M ω) h₀ 1 a' r * ω.1 (s, r) := by
      ext s a'
      simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hb.2.1, Pi.zero_apply,
        add_zero, mhaHeadProj_one, mhaHeadWeights_def, attnSampleX_apply]
    dsimp only [zMap, Z, mhaTwoTokenWeight]
    rw [hwq_eq, hwk_eq, attnSampleX_apply, attnSampleX_apply]
  have hWv_Z : IndepFun Wv Z P := by
    have hφ : Measurable (fun g : Fin d_head → Fin d_model → ℝ ↦ g a) := measurable_pi_apply a
    have hcomp := hInd_full.symm.comp hφ hZ_meas
    have hZ_eq : (zMap ∘ fun ω ↦ (ω.1, (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1))) = Z :=
      funext fun ω ↦ funext fun k ↦ hZ_eval ω k
    have hW_eq : ((fun g : Fin d_head → Fin d_model → ℝ ↦ g a) ∘
        fun ω ↦ mhaHeadProj (M ω) h₀ 2) = Wv := by
      ext ω k; simp [Wv, mhaHeadProj_two, mhaHeadWeights_def]
    rwa [hW_eq, hZ_eq] at hcomp
  have hZ_mem : ∀ k : Fin d_model, MemLp (fun ω ↦ Z ω k) 2 P := by
    intro k
    have hZ_aemeas : AEStronglyMeasurable (fun ω ↦ Z ω k) P := by
      have hm := (measurable_pi_apply k).comp hZ_meas
      have harg : AEMeasurable (fun ω : AttnSample H 2 d_model d_head ↦
          (ω.1, (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1))) P :=
        hC_meas.prodMk hB_meas
      exact (hm.comp_aemeasurable harg).aestronglyMeasurable.congr
        (Filter.Eventually.of_forall fun ω ↦ hZ_eval ω k)
    have hx_i : MemLp (fun ω ↦ attnSampleX ω i k) 2 P := memLp_gaussian_entry hX i k 2 (by simp)
    have hx_i' : MemLp (fun ω ↦ attnSampleX ω i' k) 2 P := memLp_gaussian_entry hX i' k 2 (by simp)
    have hbd : MemLp (fun ω ↦ |attnSampleX ω i k| + |attnSampleX ω i' k|) 2 P :=
      hx_i.abs.add hx_i'.abs
    refine hbd.of_le hZ_aemeas (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hw0_nn := mhaTwoTokenWeight_nonneg (M ω) h₀ (attnSampleX ω) i i
    have hw1_nn := mhaTwoTokenWeight_nonneg (M ω) h₀ (attnSampleX ω) i i'
    have hw0_le : mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i ≤ 1 :=
      attentionWeights_le_one _ _ _ i i
    have hw1_le : mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i' ≤ 1 :=
      attentionWeights_le_one _ _ _ i i'
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ |attnSampleX ω i k| + |attnSampleX ω i' k|)]
    calc
      |Z ω k| ≤ |mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i * attnSampleX ω i k| +
          |mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i' * attnSampleX ω i' k| := abs_add_le _ _
      _ = mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i * |attnSampleX ω i k| +
          mhaTwoTokenWeight (M ω) h₀ (attnSampleX ω) i i' * |attnSampleX ω i' k| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw0_nn, abs_of_nonneg hw1_nn]
      _ ≤ 1 * |attnSampleX ω i k| + 1 * |attnSampleX ω i' k| := by gcongr
      _ = |attnSampleX ω i k| + |attnSampleX ω i' k| := by ring
  have heq_sq : (fun ω ↦ evalZeroBiasHead (mhaHeadWeights (M ω) h₀) (attnSampleX ω) i a ^ 2) =
      fun ω ↦ (∑ k : Fin d_model, Wv ω k * Z ω k) ^ 2 := by
    ext ω; exact congrArg (· ^ 2) (evalZeroBiasHead_twoTokens (hzero ω) h₀ (attnSampleX ω) i a)
  rw [heq_sq, integral_sum_mul_sq_eq hWv_indep hWv_law hZ_mem hWv_Z]
  rfl

private lemma attnQKV_q_prob_ge {d_model d_head : ℕ} (hd_m : 0 < d_model) (hd_h : 0 < d_head)
    (x₀ : Fin d_model → ℝ) (hx₀ : (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, x₀ k ^ 2) :
    (1 / 12 : ℝ) ≤ (gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)).real
      {w_Q | (d_head : ℝ) / 4 ≤ ∑ a : Fin d_head, (∑ k : Fin d_model, w_Q (a, k) * x₀ k) ^ 2} := by
  let μQK := gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)
  have := isProbabilityMeasure_gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)
  let q : (Fin d_head × Fin d_model → ℝ) → Fin d_head → ℝ :=
    fun w a ↦ ∑ k : Fin d_model, w (a, k) * x₀ k
  let e := MeasurableEquiv.curry (Fin d_head) (Fin d_model) ℝ
  have hmp_curry : MeasurePreserving e μQK
      (Measure.infinitePi fun _ : Fin d_head ↦
        Measure.infinitePi fun _ : Fin d_model ↦ gaussianReal 0 (attnQKVVar d_model)) :=
    ⟨e.measurable, by
      dsimp only [μQK]; rw [gaussianPi_def]
      exact Measure.infinitePi_map_curry
        (fun (_ : Fin d_head) (_ : Fin d_model) ↦ gaussianReal 0 (attnQKVVar d_model))⟩
  have hq_iIndep : iIndepFun (fun a w ↦ q w a) μQK := by
    have hi : iIndepFun (fun (a : Fin d_head) (w : Fin d_head × Fin d_model → ℝ) ↦
        (fun row : Fin d_model → ℝ ↦ ∑ k : Fin d_model, row k * x₀ k) (e w a)) μQK := by
      refine (iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun a w ↦
          ∑ k : Fin d_model, e w a k * x₀ k) fun _ ↦ by fun_prop).mpr ?_
      have hmap : μQK.map (fun (w : Fin d_head × Fin d_model → ℝ) (a : Fin d_head) ↦
            ∑ k : Fin d_model, e w a k * x₀ k) =
          Measure.infinitePi fun a ↦ μQK.map fun w ↦ ∑ k : Fin d_model, e w a k * x₀ k := by
        let φ : (Fin d_model → ℝ) → ℝ := fun row ↦ ∑ k : Fin d_model, row k * x₀ k
        have hφ : Measurable φ := Finset.measurable_sum _ fun k _ ↦
          (measurable_pi_apply k).mul measurable_const
        have h1 : (fun (w : Fin d_head × Fin d_model → ℝ) (a : Fin d_head) ↦
            ∑ k : Fin d_model, e w a k * x₀ k) = (fun u a ↦ φ (u a)) ∘ e := rfl
        rw [h1, ← Measure.map_map (by fun_prop) e.measurable, hmp_curry.map_eq,
          Measure.infinitePi_map_pi (fun (_ : Fin d_head) ↦
            Measure.infinitePi fun _ : Fin d_model ↦ gaussianReal 0 (attnQKVVar d_model))
            (fun _ ↦ hφ)]
        congrm Measure.infinitePi fun a ↦ ?_
        have h2 : (fun (w : Fin d_head × Fin d_model → ℝ) ↦ φ (e w a)) =
            φ ∘ (fun u : Fin d_head → Fin d_model → ℝ ↦ u a) ∘ e := rfl
        rw [h2, ← Measure.map_map hφ ((measurable_pi_apply a).comp e.measurable),
          ← Measure.map_map (measurable_pi_apply a) e.measurable, hmp_curry.map_eq,
          Measure.infinitePi_map_eval]
      exact hmap
    exact hi
  have hQK_indep : iIndepFun (fun idx (w : Fin d_head × Fin d_model → ℝ) ↦ w idx) μQK := by
    dsimp only [μQK]; rw [gaussianPi_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Fin d_head × Fin d_model ↦ gaussianReal 0 (attnQKVVar d_model))
  have hQK_law : ∀ idx, HasLaw (fun w : Fin d_head × Fin d_model → ℝ ↦ w idx)
      (gaussianReal 0 (attnQKVVar d_model)) μQK := fun idx ↦ by
    dsimp only [μQK]; rw [gaussianPi_def]
    exact (measurePreserving_eval_infinitePi
      (fun _ : Fin d_head × Fin d_model ↦ gaussianReal 0 (attnQKVVar d_model)) idx).hasLaw
  let v_q : ℝ≥0 := ⟨(attnQKVVar d_model : ℝ) * ∑ k : Fin d_model, x₀ k ^ 2, by positivity⟩
  have hv_q_ge : (1 / 2 : ℝ) ≤ (v_q : ℝ) := by
    change (1 / 2 : ℝ) ≤ (1 / (d_model : ℝ)) * ∑ k : Fin d_model, x₀ k ^ 2
    have hdm : (0 : ℝ) < d_model := Nat.cast_pos.mpr hd_m
    rw [one_div_mul_eq_div, le_div_iff₀ hdm]
    linarith
  have hq_law : ∀ a : Fin d_head, HasLaw (fun w ↦ q w a) (gaussianReal 0 v_q) μQK := fun a ↦
    hasLaw_sum_mul_const_gaussianReal
      (hQK_indep.precomp (g := fun k ↦ (a, k)) fun _ _ h ↦ (Prod.ext_iff.mp h).2)
      (fun k ↦ hQK_law (a, k)) x₀
  have hpz := iIndepFun_gaussian_sum_sq_ge_half_prob hd_h (lt_of_lt_of_le (by norm_num) hv_q_ge)
    hq_iIndep hq_law
  have hsub : {w | (d_head : ℝ) * (v_q : ℝ) / 2 ≤ ∑ a : Fin d_head, q w a ^ 2} ⊆
      {w | (d_head : ℝ) / 4 ≤ ∑ a : Fin d_head, q w a ^ 2} := fun w hw ↦ by
    change (d_head : ℝ) * (v_q : ℝ) / 2 ≤ ∑ a : Fin d_head, q w a ^ 2 at hw
    change (d_head : ℝ) / 4 ≤ ∑ a : Fin d_head, q w a ^ 2
    have hdh : (0 : ℝ) ≤ d_head := Nat.cast_nonneg _
    nlinarith
  exact hpz.trans (measureReal_mono hsub (measure_ne_top μQK _))

private lemma attnQKV_k_prob_ge {d_model d_head : ℕ} (hd_m : 0 < d_model) (hd_h : 0 < d_head)
    {x₀ x₁ : Fin d_model → ℝ} {w_Q : Fin d_head × Fin d_model → ℝ}
    (hx_diff : (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, (x₀ k - x₁ k) ^ 2)
    (hwQ : (d_head : ℝ) / 4 ≤ ∑ a : Fin d_head, (∑ k : Fin d_model, w_Q (a, k) * x₀ k) ^ 2) :
    (3 / 16 : ℝ) ≤ (gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)).real
      {w_K | (1 / 8 : ℝ) ≤ |attentionScore d_head (fun a ↦ ∑ k, w_Q (a, k) * x₀ k)
          (fun a ↦ ∑ k, w_K (a, k) * x₀ k) -
        attentionScore d_head (fun a ↦ ∑ k, w_Q (a, k) * x₀ k)
          (fun a ↦ ∑ k, w_K (a, k) * x₁ k)|} := by
  let μQK := gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)
  have := isProbabilityMeasure_gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)
  let q : Fin d_head → ℝ := fun a ↦ ∑ k : Fin d_model, w_Q (a, k) * x₀ k
  let c : Fin (d_head * d_model) → ℝ := fun p ↦
    let ak := finProdFinEquiv.symm p
    q ak.1 * (x₀ ak.2 - x₁ ak.2) / Real.sqrt d_head
  have hQK_indep : iIndepFun (fun idx (w : Fin d_head × Fin d_model → ℝ) ↦ w idx) μQK := by
    dsimp only [μQK]; rw [gaussianPi_def]
    exact TauCeti.Probability.iIndepFun_eval_infinitePi
      (fun _ : Fin d_head × Fin d_model ↦ gaussianReal 0 (attnQKVVar d_model))
  have hQK_law : ∀ idx, HasLaw (fun w : Fin d_head × Fin d_model → ℝ ↦ w idx)
      (gaussianReal 0 (attnQKVVar d_model)) μQK := fun idx ↦ by
    dsimp only [μQK]; rw [gaussianPi_def]
    exact (measurePreserving_eval_infinitePi
      (fun _ : Fin d_head × Fin d_model ↦ gaussianReal 0 (attnQKVVar d_model)) idx).hasLaw
  have hsdiff_eq : (fun w_K : Fin d_head × Fin d_model → ℝ ↦
      attentionScore d_head q (fun a ↦ ∑ k, w_K (a, k) * x₀ k) -
        attentionScore d_head q (fun a ↦ ∑ k, w_K (a, k) * x₁ k)) =
      fun w_K ↦ ∑ p : Fin (d_head * d_model), w_K (finProdFinEquiv.symm p) * c p := by
    ext w_K
    rw [attentionScore_def, attentionScore_def, ← sub_div, ← Finset.sum_sub_distrib,
      Finset.sum_div, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, Equiv.symm_apply_apply]
    ring
  let v_s : ℝ≥0 := ⟨(attnQKVVar d_model : ℝ) * ∑ p : Fin (d_head * d_model), c p ^ 2, by positivity⟩
  have hv_s_val : (v_s : ℝ) = ((1 / (d_head : ℝ)) * ∑ a : Fin d_head, q a ^ 2) *
      ((1 / (d_model : ℝ)) * ∑ k : Fin d_model, (x₀ k - x₁ k) ^ 2) := by
    change (1 / (d_model : ℝ)) * ∑ p : Fin (d_head * d_model), c p ^ 2 = _
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    have hsum : (∑ a : Fin d_head, ∑ k : Fin d_model,
        c (finProdFinEquiv (a, k)) ^ 2) =
        (1 / (d_head : ℝ)) * (∑ a : Fin d_head, q a ^ 2) *
          ∑ k : Fin d_model, (x₀ k - x₁ k) ^ 2 := by
      have hterm : ∀ a : Fin d_head, ∀ k : Fin d_model,
          c (finProdFinEquiv (a, k)) ^ 2 =
            (1 / (d_head : ℝ)) * (q a ^ 2 * (x₀ k - x₁ k) ^ 2) := fun a k ↦ by
        simp only [c, Equiv.symm_apply_apply, div_pow, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d_head)]
        ring
      simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    rw [hsum]; ring
  have hv_s_ge : (1 / 8 : ℝ) ≤ (v_s : ℝ) := by
    have hdh : (0 : ℝ) < d_head := Nat.cast_pos.mpr hd_h
    have hdm : (0 : ℝ) < d_model := Nat.cast_pos.mpr hd_m
    have hq_ge : (1 / 4 : ℝ) ≤ (1 / (d_head : ℝ)) * ∑ a : Fin d_head, q a ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hdh]; linarith
    have hx_ge : (1 / 2 : ℝ) ≤ (1 / (d_model : ℝ)) * ∑ k : Fin d_model, (x₀ k - x₁ k) ^ 2 := by
      rw [one_div_mul_eq_div, le_div_iff₀ hdm]; linarith
    rw [hv_s_val]; nlinarith
  have hv_s_pos : (0 : ℝ) < (v_s : ℝ) := lt_of_lt_of_le (by norm_num) hv_s_ge
  have hs_law : HasLaw (fun w_K : Fin d_head × Fin d_model → ℝ ↦
      ∑ p : Fin (d_head * d_model), w_K (finProdFinEquiv.symm p) * c p)
      (gaussianReal 0 v_s) μQK :=
    hasLaw_sum_mul_const_gaussianReal (hQK_indep.precomp finProdFinEquiv.symm.injective)
      (fun p ↦ hQK_law _) c
  let G : (Fin d_head × Fin d_model → ℝ) → ℝ := fun w_K ↦
    (Real.sqrt (v_s : ℝ))⁻¹ * ∑ p : Fin (d_head * d_model), w_K (finProdFinEquiv.symm p) * c p
  have hG_law : HasLaw G (gaussianReal 0 1) μQK := by
    have hmul := gaussianReal_mul_const hs_law (Real.sqrt (v_s : ℝ))⁻¹
    have hvar : NNReal.mk (((Real.sqrt (v_s : ℝ))⁻¹) ^ 2) (sq_nonneg _) * v_s = 1 := by
      ext
      change ((Real.sqrt (v_s : ℝ))⁻¹) ^ 2 * (v_s : ℝ) = 1
      rw [inv_pow, Real.sq_sqrt hv_s_pos.le, inv_mul_cancel₀ hv_s_pos.ne']
    have hfn : (fun w_K ↦ (∑ p, w_K (finProdFinEquiv.symm p) * c p) *
        (Real.sqrt (v_s : ℝ))⁻¹) = G := by ext w_K; dsimp only [G]; ring
    simpa only [mul_zero, hvar, hfn] using hmul
  have htail := gaussianReal_abs_ge_half hG_law
  have hsub : {w_K | (1 / 2 : ℝ) ≤ |G w_K|} ⊆
      {w_K | (1 / 8 : ℝ) ≤ |attentionScore d_head q (fun a ↦ ∑ k, w_K (a, k) * x₀ k) -
        attentionScore d_head q (fun a ↦ ∑ k, w_K (a, k) * x₁ k)|} := by
    intro w_K hw_K
    change (1 / 2 : ℝ) ≤ |G w_K| at hw_K
    change (1 / 8 : ℝ) ≤ |attentionScore d_head q (fun a ↦ ∑ k, w_K (a, k) * x₀ k) -
      attentionScore d_head q (fun a ↦ ∑ k, w_K (a, k) * x₁ k)|
    rw [congrFun hsdiff_eq w_K]
    have hsqrt_pos : 0 < Real.sqrt (v_s : ℝ) := Real.sqrt_pos.mpr hv_s_pos
    have hsqrt_ge : (1 / 3 : ℝ) ≤ Real.sqrt (v_s : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hG_eq : |∑ p : Fin (d_head * d_model), w_K (finProdFinEquiv.symm p) * c p| =
        Real.sqrt (v_s : ℝ) * |G w_K| := by
      rw [show ∑ p, w_K (finProdFinEquiv.symm p) * c p = Real.sqrt (v_s : ℝ) * G w_K by
        dsimp only [G]; rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul],
        abs_mul, abs_of_pos hsqrt_pos]
    rw [hG_eq]
    nlinarith
  exact htail.trans (measureReal_mono hsub (measure_ne_top μQK _))

/-- Quantitative counterexample to `lma:attn_variance` (`submission.tex:913-929`) at `N = 2`
for every `H ≥ 1`, `d_head ≥ 1`, and `d_model ≥ 1`:
`Var([Y_attn]_{ij}) ≥ 1 / 2 + 1 / 4000000` on `AttnSample`. -/
theorem attn_variance_exact_gap_N2 {H d_model d_head : ℕ}
    (hH : 0 < H) (hd_m : 0 < d_model) (hd_h : 0 < d_head) (i : Fin 2) (j : Fin d_model) :
    (1 / 2 + 1 / 4000000 : ℝ) ≤
      variance (fun ω ↦ (attnSampleM H 2 d_model d_head ω).eval (fullMask 2 2)
        (attnSampleX ω) (attnSampleX ω) i j) (attnInitMeasure H 2 d_model d_head) := by
  let P := attnInitMeasure H 2 d_model d_head
  let M := attnSampleM H 2 d_model d_head
  let X := attnSampleX (H := H) (N := 2) (d_model := d_model) (d_head := d_head)
  let h₀ : Fin H := ⟨0, hH⟩
  let i' : Fin 2 := if i = 0 then 1 else 0
  have hN2 : (0 : ℕ) < 2 := by decide
  have hM := isMHAHeInit_attnSampleM H 2 d_model d_head
  have hX := isGaussianEntries_attnSampleX H 2 d_model d_head
  have hx_mem : ∀ r k, MemLp (fun ω ↦ X ω r k) 2 P :=
    fun r k ↦ memLp_gaussian_entry hX r k 2 (by simp)
  have hvar := mhaSubnet_component_variance hH hN2 hx_mem hM
    (indepFun_attnSampleM_x H 2 d_model d_head) (Equiv.refl (Fin H)).toEmbedding i j
  have hM_id : (fun ω ↦ (mhaSubnet (M ω) (Equiv.refl (Fin H)).toEmbedding).eval
      (fullMask 2 2) (X ω) (X ω) i j) =
      fun ω ↦ (M ω).eval (fullMask 2 2) (X ω) (X ω) i j := by
    ext ω
    rw [show mhaSubnet (M ω) (Equiv.refl (Fin H)).toEmbedding = M ω from
      by ext <;> simp only [mhaSubnet_heads, mhaSubnet_wo_weight, mhaSubnet_wo_bias,
        Equiv.coe_toEmbedding, Equiv.refl_apply, Prod.mk.eta, Equiv.apply_symm_apply]]
  rw [hM_id] at hvar
  have hint_a : (∑ a : Fin d_head,
        ∫ ω, evalZeroBiasHead (mhaHeadWeights (M ω) ⟨0, hH⟩) (X ω) i a ^ 2 ∂P) =
      (d_head : ℝ) * ((1 / (d_model : ℝ)) * ∑ k : Fin d_model,
        ∫ ω, (mhaTwoTokenWeight (M ω) h₀ (X ω) i i * X ω i k +
          mhaTwoTokenWeight (M ω) h₀ (X ω) i i' * X ω i' k) ^ 2 ∂P) := by
    rw [Finset.sum_congr rfl fun a _ ↦ integral_evalZeroBiasHead_twoTokens_sq hH i a,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [hint_a] at hvar
  have hdh_ne : (d_head : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_h.ne'
  have hH_ne : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hH.ne'
  have hsimp : ((H : ℝ) / ((H * d_head : ℕ) : ℝ)) * ((d_head : ℝ) * ((1 / (d_model : ℝ)) *
      ∑ k : Fin d_model, ∫ ω, (mhaTwoTokenWeight (M ω) h₀ (X ω) i i * X ω i k +
        mhaTwoTokenWeight (M ω) h₀ (X ω) i i' * X ω i' k) ^ 2 ∂P)) =
      (1 / (d_model : ℝ)) * ∑ k : Fin d_model,
        ∫ ω, (mhaTwoTokenWeight (M ω) h₀ (X ω) i i * X ω i k +
          mhaTwoTokenWeight (M ω) h₀ (X ω) i i' * X ω i' k) ^ 2 ∂P := by
    push_cast; field_simp [hH_ne, hdh_ne]
  rw [hsimp] at hvar
  let w₀ : AttnSample H 2 d_model d_head → ℝ := fun ω ↦ mhaTwoTokenWeight (M ω) h₀ (X ω) i i
  let w₁ : AttnSample H 2 d_model d_head → ℝ := fun ω ↦ mhaTwoTokenWeight (M ω) h₀ (X ω) i i'
  let T1 : AttnSample H 2 d_model d_head → ℝ :=
    fun ω ↦ (∑ k : Fin d_model, (X ω i k + X ω i' k) ^ 2) / 4
  let T2 : AttnSample H 2 d_model d_head → ℝ :=
    fun ω ↦ (w₀ ω - w₁ ω) * (∑ k : Fin d_model, (X ω i k ^ 2 - X ω i' k ^ 2)) / 2
  let T3 : AttnSample H 2 d_model d_head → ℝ :=
    fun ω ↦ (w₀ ω - w₁ ω) ^ 2 * (∑ k : Fin d_model, (X ω i k - X ω i' k) ^ 2) / 4
  have hX4 : ∀ (r : Fin 2) (k : Fin d_model), MemLp (fun ω ↦ X ω r k) 4 P :=
    fun r k ↦ memLp_gaussian_entry hX r k 4 (by simp)
  have hXsq_int : ∀ (r : Fin 2) (k : Fin d_model), Integrable (fun ω ↦ X ω r k ^ 2) P :=
    fun r k ↦ (hx_mem r k).integrable_sq
  have hXprod_int : ∀ k : Fin d_model, Integrable (fun ω ↦ X ω i k * X ω i' k) P :=
    fun k ↦ (hx_mem i k).integrable_mul (hx_mem i' k)
  have hM' := (isMHAHeInit_iff P M).mp hM
  have hx_meas : ∀ (r : Fin 2) (k : Fin d_model),
      Measurable (fun ω : AttnSample H 2 d_model d_head ↦ X ω r k) := fun r k ↦ by
    have heq : (fun ω : AttnSample H 2 d_model d_head ↦ X ω r k) = fun ω ↦ ω.1 (r, k) :=
      funext fun ω ↦ attnSampleX_apply ω r k
    rw [heq]; exact (measurable_pi_apply (r, k)).comp measurable_fst
  have harg_meas : Measurable (fun ω : AttnSample H 2 d_model d_head ↦
      (ω.1, (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1))) := by
    have heq : (fun ω : AttnSample H 2 d_model d_head ↦
        (ω.1, (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1))) =
        fun ω ↦ (ω.1, (fun a' r ↦ ω.2.1 (h₀, 0, a', r), fun a' r ↦ ω.2.1 (h₀, 1, a', r))) := by
      funext ω
      simp only [M, mhaHeadProj_zero, mhaHeadProj_one, mhaHeadWeights_def,
        attnSampleM_wq_weight, attnSampleM_wk_weight]
    rw [heq]; fun_prop
  have hw_meas : ∀ r : Fin 2,
      Measurable (fun ω : AttnSample H 2 d_model d_head ↦ mhaTwoTokenWeight (M ω) h₀ (X ω) i r) :=
    fun r ↦ by
      have heq : (fun ω : AttnSample H 2 d_model d_head ↦ mhaTwoTokenWeight (M ω) h₀ (X ω) i r) =
          (fun p : (Fin 2 × Fin d_model → ℝ) ×
              ((Fin d_head → Fin d_model → ℝ) × (Fin d_head → Fin d_model → ℝ)) ↦
            attentionWeights (fullMask 2 2)
              (fun s a' ↦ ∑ k' : Fin d_model, p.2.1 a' k' * p.1 (s, k'))
              (fun s a' ↦ ∑ k' : Fin d_model, p.2.2 a' k' * p.1 (s, k')) i r) ∘
            fun ω ↦ (ω.1, (mhaHeadProj (M ω) h₀ 0, mhaHeadProj (M ω) h₀ 1)) := by
        ext ω
        have hb := ((isZeroBiasMHA_iff _).mp (hM'.1 ω)).2 h₀
        have hwq_eq : (fun s ↦ ((M ω).heads h₀).wq.eval (X ω s)) =
            fun s a' ↦ ∑ k' : Fin d_model, mhaHeadProj (M ω) h₀ 0 a' k' * ω.1 (s, k') := by
          ext s a'
          simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hb.1, Pi.zero_apply,
            add_zero, mhaHeadProj_zero, mhaHeadWeights_def, X, attnSampleX_apply]
        have hwk_eq : (fun s ↦ ((M ω).heads h₀).wk.eval (X ω s)) =
            fun s a' ↦ ∑ k' : Fin d_model, mhaHeadProj (M ω) h₀ 1 a' k' * ω.1 (s, k') := by
          ext s a'
          simp only [AffineLayer.eval_apply, Matrix.mulVec, dotProduct, hb.2.1, Pi.zero_apply,
            add_zero, mhaHeadProj_one, mhaHeadWeights_def, X, attnSampleX_apply]
        dsimp only [Function.comp_def, mhaTwoTokenWeight]
        rw [hwq_eq, hwk_eq]
      rw [heq]
      exact (mhaTwoTokenWeight_measurable i r).comp harg_meas
  have hterm_int : ∀ k : Fin d_model,
      Integrable (fun ω ↦ (w₀ ω * X ω i k + w₁ ω * X ω i' k) ^ 2) P := fun k ↦ by
    have hae : AEStronglyMeasurable (fun ω ↦ (w₀ ω * X ω i k + w₁ ω * X ω i' k) ^ 2) P :=
      ((((hw_meas i).mul (hx_meas i k)).add
        ((hw_meas i').mul (hx_meas i' k))).pow_const 2).aestronglyMeasurable
    refine ((hXsq_int i k).add (hXsq_int i' k)).const_mul 2 |>.mono' hae
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hw0_nn := mhaTwoTokenWeight_nonneg (M ω) h₀ (X ω) i i
    have hw1_nn := mhaTwoTokenWeight_nonneg (M ω) h₀ (X ω) i i'
    have hw_sum : w₀ ω + w₁ ω = 1 := mhaTwoTokenWeight_sum (M ω) h₀ (X ω) i
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (w₀ ω * X ω i k + w₁ ω * X ω i' k) ^ 2 ≤ 2 * (X ω i k ^ 2 + X ω i' k ^ 2)
    have h1 : |w₀ ω * X ω i k + w₁ ω * X ω i' k| ≤ |X ω i k| + |X ω i' k| := by
      calc
        |w₀ ω * X ω i k + w₁ ω * X ω i' k| ≤ |w₀ ω * X ω i k| + |w₁ ω * X ω i' k| :=
          abs_add_le _ _
        _ = w₀ ω * |X ω i k| + w₁ ω * |X ω i' k| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hw0_nn, abs_of_nonneg hw1_nn]
        _ ≤ 1 * |X ω i k| + 1 * |X ω i' k| := by gcongr <;> linarith
        _ = |X ω i k| + |X ω i' k| := by ring
    have h2 : (w₀ ω * X ω i k + w₁ ω * X ω i' k) ^ 2 ≤ (|X ω i k| + |X ω i' k|) ^ 2 := by
      rw [← sq_abs (w₀ ω * X ω i k + w₁ ω * X ω i' k)]
      nlinarith [abs_nonneg (w₀ ω * X ω i k + w₁ ω * X ω i' k),
        abs_nonneg (X ω i k), abs_nonneg (X ω i' k)]
    nlinarith [sq_abs (X ω i k), sq_abs (X ω i' k), sq_nonneg (|X ω i k| - |X ω i' k|)]
  have hT1_int : Integrable T1 P := by
    have hsum : Integrable (fun ω ↦ ∑ k : Fin d_model, (X ω i k + X ω i' k) ^ 2) P :=
      integrable_finsetSum _ fun k _ ↦ ((hx_mem i k).add (hx_mem i' k)).integrable_sq
    exact hsum.div_const 4
  have hT2_int : Integrable T2 P := by
    have hae : AEStronglyMeasurable T2 P :=
      (((hw_meas i).sub (hw_meas i')).mul (Finset.measurable_sum _ fun k _ ↦
        ((hx_meas i k).pow_const 2).sub ((hx_meas i' k).pow_const 2))).div_const 2
        |>.aestronglyMeasurable
    have hbd : Integrable (fun ω ↦ ∑ k : Fin d_model, (X ω i k ^ 2 + X ω i' k ^ 2)) P :=
      integrable_finsetSum _ fun k _ ↦ (hXsq_int i k).add (hXsq_int i' k)
    refine (hbd.div_const 2).mono' hae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hw0_nn := mhaTwoTokenWeight_nonneg (M ω) h₀ (X ω) i i
    have hw1_nn := mhaTwoTokenWeight_nonneg (M ω) h₀ (X ω) i i'
    have hw_sum : w₀ ω + w₁ ω = 1 := mhaTwoTokenWeight_sum (M ω) h₀ (X ω) i
    have hδ : |w₀ ω - w₁ ω| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      |w₀ ω - w₁ ω| * |∑ k : Fin d_model, (X ω i k ^ 2 - X ω i' k ^ 2)| / 2
        ≤ 1 * (∑ k : Fin d_model, |X ω i k ^ 2 - X ω i' k ^ 2|) / 2 := by
          gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ (∑ k : Fin d_model, (X ω i k ^ 2 + X ω i' k ^ 2)) / 2 := by
          rw [one_mul]
          refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ ↦ ?_) (by norm_num)
          exact (abs_sub (X ω i k ^ 2) (X ω i' k ^ 2)).trans_eq (by
            rw [abs_of_nonneg (sq_nonneg (X ω i k)), abs_of_nonneg (sq_nonneg (X ω i' k))])
  have hT3_int : Integrable T3 P := by
    have hae : AEStronglyMeasurable T3 P :=
      ((((hw_meas i).sub (hw_meas i')).pow_const 2).mul (Finset.measurable_sum _ fun k _ ↦
        ((hx_meas i k).sub (hx_meas i' k)).pow_const 2)).div_const 4
        |>.aestronglyMeasurable
    have hbd : Integrable (fun ω ↦ ∑ k : Fin d_model, (X ω i k - X ω i' k) ^ 2) P :=
      integrable_finsetSum _ fun k _ ↦ ((hx_mem i k).sub (hx_mem i' k)).integrable_sq
    refine (hbd.div_const 4).mono' hae (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hw0_nn := mhaTwoTokenWeight_nonneg (M ω) h₀ (X ω) i i
    have hw1_nn := mhaTwoTokenWeight_nonneg (M ω) h₀ (X ω) i i'
    have hw_sum : w₀ ω + w₁ ω = 1 := mhaTwoTokenWeight_sum (M ω) h₀ (X ω) i
    have hδ2 : (w₀ ω - w₁ ω) ^ 2 ≤ 1 := by nlinarith
    have hsum_nn : 0 ≤ ∑ k : Fin d_model, (X ω i k - X ω i' k) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    rw [Real.norm_of_nonneg (div_nonneg (mul_nonneg (sq_nonneg _) hsum_nn) (by norm_num))]
    change (w₀ ω - w₁ ω) ^ 2 * (∑ k : Fin d_model, (X ω i k - X ω i' k) ^ 2) / 4 ≤
      (∑ k : Fin d_model, (X ω i k - X ω i' k) ^ 2) / 4
    nlinarith
  have hsplit_eq : (∑ k : Fin d_model,
      ∫ ω, (w₀ ω * X ω i k + w₁ ω * X ω i' k) ^ 2 ∂P) =
      (∫ ω, T1 ω ∂P) + (∫ ω, T2 ω ∂P) + ∫ ω, T3 ω ∂P := by
    rw [← integral_finsetSum _ fun k _ ↦ hterm_int k]
    have hpt : (fun ω ↦ ∑ k : Fin d_model, (w₀ ω * X ω i k + w₁ ω * X ω i' k) ^ 2) =
        fun ω ↦ T1 ω + T2 ω + T3 ω := by
      ext ω
      have hw_sum : w₀ ω + w₁ ω = 1 := mhaTwoTokenWeight_sum (M ω) h₀ (X ω) i
      have hw1 : w₁ ω = 1 - w₀ ω := by linarith
      have hk_eq : ∀ k : Fin d_model, (w₀ ω * X ω i k + w₁ ω * X ω i' k) ^ 2 =
          (X ω i k + X ω i' k) ^ 2 / 4 +
            (w₀ ω - w₁ ω) * (X ω i k ^ 2 - X ω i' k ^ 2) / 2 +
            (w₀ ω - w₁ ω) ^ 2 * (X ω i k - X ω i' k) ^ 2 / 4 := fun k ↦ by
        rw [hw1]; ring
      simp_rw [hk_eq, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum, T1, T2, T3]
    rw [hpt]
    exact (integral_add (hT1_int.add hT2_int) hT3_int).trans
      (congrArg (· + _) (integral_add hT1_int hT2_int))
  have hT1_val : ∫ ω, T1 ω ∂P = (d_model : ℝ) / 2 := by
    have hX_norm := (isGaussianEntries_iff P (fun ω r k ↦ X ω r k) 1).mp hX
    have hsq1 : ∀ (r : Fin 2) (k : Fin d_model), ∫ ω, X ω r k ^ 2 ∂P = 1 := fun r k ↦ by
      have hc := (hX_norm.2 r k).integral_comp (f := fun t : ℝ ↦ t ^ 2) (by fun_prop)
      rw [TauCeti.Probability.integral_sq_gaussianReal, zero_pow two_ne_zero, add_zero] at hc
      simpa only [Function.comp_def, NNReal.coe_one] using hc
    have hprod0 : ∀ k : Fin d_model, ∫ ω, X ω i k * X ω i' k ∂P = 0 := fun k ↦ by
      have hne : (i, k) ≠ (i', k) := fun h ↦ other_fin2_ne i (Prod.ext_iff.mp h).1
      have hind := hX_norm.1.indepFun hne
      rw [hind.integral_fun_mul_eq_mul_integral
          (hX_norm.2 i k).aemeasurable.aestronglyMeasurable
          (hX_norm.2 i' k).aemeasurable.aestronglyMeasurable,
        (hX_norm.2 i k).integral_eq, integral_id_gaussianReal, zero_mul]
    have hk_val : ∀ k : Fin d_model, ∫ ω, (X ω i k + X ω i' k) ^ 2 ∂P = 2 := fun k ↦ by
      have hexp : (fun ω ↦ (X ω i k + X ω i' k) ^ 2) =
          fun ω ↦ X ω i k ^ 2 + 2 * (X ω i k * X ω i' k) + X ω i' k ^ 2 := by ext ω; ring
      rw [hexp]
      exact (integral_add ((hXsq_int i k).add ((hXprod_int k).const_mul 2))
        (hXsq_int i' k)).trans (by
          dsimp only [Pi.add_apply]
          rw [integral_add (hXsq_int i k) ((hXprod_int k).const_mul 2), integral_const_mul,
            hsq1 i k, hsq1 i' k, hprod0 k]
          ring)
    have hint_k : ∀ k : Fin d_model, Integrable (fun ω ↦ (X ω i k + X ω i' k) ^ 2) P := fun k ↦ by
      simpa only [Pi.add_apply] using ((hx_mem i k).add (hx_mem i' k)).integrable_sq
    simp only [T1, integral_div]
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    simp_rw [hk_val, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hT2_val : ∫ ω, T2 ω ∂P = 0 := by
    let flip : AttnSample H 2 d_model d_head → AttnSample H 2 d_model d_head :=
      fun ω ↦ (ω.1, fun idx ↦ if idx.2.1 = 0 then -ω.2.1 idx else ω.2.1 idx, ω.2.2)
    have hmp_flip := measurePreserving_flipWQ H 2 d_model d_head
    have hae_T2 : AEStronglyMeasurable T2 P := hT2_int.aestronglyMeasurable
    have hflip_int : ∫ ω, T2 (flip ω) ∂P = ∫ ω, T2 ω ∂P := by
      have hae_map : AEStronglyMeasurable T2 (P.map flip) := hmp_flip.map_eq.symm ▸ hae_T2
      rw [← integral_map hmp_flip.measurable.aemeasurable hae_map, hmp_flip.map_eq]
    have hneg : (fun ω ↦ T2 (flip ω)) = fun ω ↦ -T2 ω := by
      ext ω
      have hsw := mhaTwoTokenWeight_flipWQ hH ω i
      dsimp only [T2, w₀, w₁, flip]
      rw [hsw.1, hsw.2]
      have hX_fl : X (ω.1, fun idx ↦ if idx.2.1 = 0 then -ω.2.1 idx else ω.2.1 idx, ω.2.2) =
          X ω := by
        ext r k; simp [X, attnSampleX_apply]
      rw [hX_fl]; ring
    rw [hneg, integral_neg] at hflip_int
    linarith
  have hT3_val : (d_model : ℝ) / 4000000 ≤ ∫ ω, T3 ω ∂P := by
    let μX : Measure (Fin d_model → ℝ) := gaussianPi (Fin d_model) 1
    let μQK : Measure (Fin d_head × Fin d_model → ℝ) :=
      gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)
    have := isProbabilityMeasure_gaussianPi (Fin d_model) 1
    have := isProbabilityMeasure_gaussianPi (Fin d_head × Fin d_model) (attnQKVVar d_model)
    let fProj : AttnSample H 2 d_model d_head →
        (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
          (Fin d_head × Fin d_model → ℝ) × (Fin d_head × Fin d_model → ℝ) :=
      fun ω ↦ (fun k ↦ ω.1 (i, k), fun k ↦ ω.1 (i', k),
        fun p ↦ ω.2.1 (h₀, 0, p.1, p.2), fun p ↦ ω.2.1 (h₀, 1, p.1, p.2))
    have hmp_proj := measurePreserving_x01_wq_wk (d_model := d_model) (d_head := d_head) hH i
    let E_X0 : Set (Fin d_model → ℝ) := {x₀ | (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, x₀ k ^ 2}
    let qOf : (Fin d_head × Fin d_model → ℝ) → (Fin d_model → ℝ) → Fin d_head → ℝ :=
      fun w_Q x a ↦ ∑ k : Fin d_model, w_Q (a, k) * x k
    let sOf : (Fin d_head × Fin d_model → ℝ) → (Fin d_head × Fin d_model → ℝ) →
        (Fin d_model → ℝ) → (Fin d_model → ℝ) → ℝ :=
      fun w_Q w_K x y ↦ attentionScore d_head (qOf w_Q x) (fun a ↦ ∑ k, w_K (a, k) * y k)
    let E : Set ((Fin d_model → ℝ) × (Fin d_model → ℝ) ×
        (Fin d_head × Fin d_model → ℝ) × (Fin d_head × Fin d_model → ℝ)) :=
      {z | (d_model : ℝ) / 2 ≤ ∑ k, z.1 k ^ 2 ∧
        ∑ k, z.1 k * z.2.1 k ≤ 0 ∧
        (d_head : ℝ) / 4 ≤ ∑ a : Fin d_head, (qOf z.2.2.1 z.1 a) ^ 2 ∧
        (1 / 8 : ℝ) ≤ |sOf z.2.2.1 z.2.2.2 z.1 z.1 - sOf z.2.2.1 z.2.2.2 z.1 z.2.1|}
    have hE_X0_meas : MeasurableSet E_X0 :=
      measurableSet_le measurable_const
        (Finset.measurable_sum _ fun k _ ↦ (measurable_pi_apply k).pow_const 2)
    have hE_meas : MeasurableSet E := by
      have hm1 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
          (Fin d_head × Fin d_model → ℝ) × (Fin d_head × Fin d_model → ℝ) ↦
          ∑ k : Fin d_model, z.1 k ^ 2) :=
        Finset.measurable_sum _ fun k _ ↦ ((measurable_pi_apply k).comp measurable_fst).pow_const 2
      have hm2 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
          (Fin d_head × Fin d_model → ℝ) × (Fin d_head × Fin d_model → ℝ) ↦
          ∑ k : Fin d_model, z.1 k * z.2.1 k) :=
        Finset.measurable_sum _ fun k _ ↦
          ((measurable_pi_apply k).comp measurable_fst).mul
            ((measurable_pi_apply k).comp (measurable_fst.comp measurable_snd))
      have hm3 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
          (Fin d_head × Fin d_model → ℝ) × (Fin d_head × Fin d_model → ℝ) ↦
          ∑ a : Fin d_head, (qOf z.2.2.1 z.1 a) ^ 2) :=
        Finset.measurable_sum _ fun a _ ↦
          (Finset.measurable_sum _ fun k _ ↦
            ((measurable_pi_apply (a, k)).comp (measurable_fst.comp
              (measurable_snd.comp measurable_snd))).mul
              ((measurable_pi_apply k).comp measurable_fst)).pow_const 2
      have hms : ∀ y : ((Fin d_model → ℝ) × (Fin d_model → ℝ) ×
          (Fin d_head × Fin d_model → ℝ) × (Fin d_head × Fin d_model → ℝ)) → Fin d_model → ℝ,
          Measurable (fun z k ↦ y z k) →
          Measurable (fun z ↦ sOf z.2.2.1 z.2.2.2 z.1 (y z)) := fun y hy ↦ by
        simp only [sOf, attentionScore_def]
        refine (Finset.measurable_sum _ fun a _ ↦ ?_).div_const _
        exact (Finset.measurable_sum _ fun k _ ↦
          ((measurable_pi_apply (a, k)).comp (measurable_fst.comp
            (measurable_snd.comp measurable_snd))).mul
            ((measurable_pi_apply k).comp measurable_fst)).mul
          (Finset.measurable_sum _ fun k _ ↦
            ((measurable_pi_apply (a, k)).comp (measurable_snd.comp
              (measurable_snd.comp measurable_snd))).mul ((measurable_pi_apply k).comp hy))
      have hm4 : Measurable (fun z : (Fin d_model → ℝ) × (Fin d_model → ℝ) ×
          (Fin d_head × Fin d_model → ℝ) × (Fin d_head × Fin d_model → ℝ) ↦
          |sOf z.2.2.1 z.2.2.2 z.1 z.1 - sOf z.2.2.1 z.2.2.2 z.1 z.2.1|) :=
        continuous_abs.measurable.comp
          ((hms _ measurable_fst).sub (hms _ (measurable_fst.comp measurable_snd)))
      exact (measurableSet_le measurable_const hm1).inter
        ((measurableSet_le hm2 measurable_const).inter
          ((measurableSet_le measurable_const hm3).inter
            (measurableSet_le measurable_const hm4)))
    have hE_prob : (1 / 1536 : ℝ) ≤ (μX.prod (μX.prod (μQK.prod μQK))).real E := by
      have h1 : (1 / 12 : ℝ) ≤ μX.real E_X0 := gaussianPi_norm_sq_ge_half_prob hd_m
      have hslice1 : ∀ x₀ ∈ E_X0, (1 / 2 : ℝ) * ((1 / 12 : ℝ) * (3 / 16 : ℝ)) ≤
          (μX.prod (μQK.prod μQK)).real {y | (x₀, y) ∈ E} := by
        intro x₀ hx₀
        let E_X1 : Set (Fin d_model → ℝ) := {x₁ | ∑ k : Fin d_model, x₀ k * x₁ k ≤ 0}
        have hE_X1_meas : MeasurableSet E_X1 :=
          measurableSet_le (Finset.measurable_sum _ fun k _ ↦
            measurable_const.mul (measurable_pi_apply k)) measurable_const
        have hE1_meas : MeasurableSet {y : (Fin d_model → ℝ) ×
            (Fin d_head × Fin d_model → ℝ) × (Fin d_head × Fin d_model → ℝ) | (x₀, y) ∈ E} :=
          hE_meas.preimage (measurable_const.prodMk measurable_id)
        have h2 := dotProduct_nonpos_prob_ge_half x₀
        refine prod_event_prob_ge hE1_meas hE_X1_meas (by norm_num) (by norm_num) h2 ?_
        intro x₁ hx₁
        have hdiff_ge : (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, (x₀ k - x₁ k) ^ 2 := by
          have hexp : ∑ k : Fin d_model, (x₀ k - x₁ k) ^ 2 =
              ∑ k : Fin d_model, x₀ k ^ 2 - 2 * ∑ k : Fin d_model, x₀ k * x₁ k +
                ∑ k : Fin d_model, x₁ k ^ 2 := by
            have hk : ∀ k : Fin d_model, (x₀ k - x₁ k) ^ 2 =
                x₀ k ^ 2 - 2 * (x₀ k * x₁ k) + x₁ k ^ 2 := fun k ↦ by ring
            simp_rw [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hnn : 0 ≤ ∑ k : Fin d_model, x₁ k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          change (d_model : ℝ) / 2 ≤ ∑ k, x₀ k ^ 2 at hx₀
          change ∑ k, x₀ k * x₁ k ≤ 0 at hx₁
          linarith
        let E_Q : Set (Fin d_head × Fin d_model → ℝ) :=
          {w_Q | (d_head : ℝ) / 4 ≤ ∑ a : Fin d_head, (qOf w_Q x₀ a) ^ 2}
        have hE_Q_meas : MeasurableSet E_Q :=
          measurableSet_le measurable_const (Finset.measurable_sum _ fun a _ ↦
            (Finset.measurable_sum _ fun k _ ↦
              (measurable_pi_apply (a, k)).mul measurable_const).pow_const 2)
        have hE2_meas : MeasurableSet {p : (Fin d_head × Fin d_model → ℝ) ×
            (Fin d_head × Fin d_model → ℝ) | (x₀, x₁, p) ∈ E} :=
          hE1_meas.preimage (measurable_const.prodMk measurable_id)
        have h3 := attnQKV_q_prob_ge hd_m hd_h x₀ hx₀
        refine prod_event_prob_ge hE2_meas hE_Q_meas (by norm_num) (by norm_num) h3 ?_
        intro w_Q hwQ
        have h4 := attnQKV_k_prob_ge hd_m hd_h hdiff_ge hwQ
        have hsub : {w_K | (1 / 8 : ℝ) ≤ |attentionScore d_head (fun a ↦ ∑ k, w_Q (a, k) * x₀ k)
              (fun a ↦ ∑ k, w_K (a, k) * x₀ k) -
            attentionScore d_head (fun a ↦ ∑ k, w_Q (a, k) * x₀ k)
              (fun a ↦ ∑ k, w_K (a, k) * x₁ k)|} ⊆
            {w_K | (x₀, x₁, w_Q, w_K) ∈ E} := fun w_K hwK ↦ by
          exact ⟨hx₀, hx₁, hwQ, hwK⟩
        exact h4.trans (measureReal_mono hsub (measure_ne_top μQK _))
      have htot := prod_event_prob_ge hE_meas hE_X0_meas (by norm_num) (by norm_num) h1 hslice1
      linarith
    let E_P : Set (AttnSample H 2 d_model d_head) := fProj ⁻¹' E
    have hEP_meas : MeasurableSet E_P := hE_meas.preimage hmp_proj.measurable
    have hEP_prob : (1 / 1536 : ℝ) ≤ P.real E_P := by
      have hpre := hmp_proj.measureReal_preimage hE_meas.nullMeasurableSet
      dsimp only [E_P, fProj] at hpre ⊢
      linarith
    have hT3_ge_on : ∀ ω ∈ E_P, (d_model : ℝ) / 2312 ≤ T3 ω := by
      rintro ω ⟨hx₀, hx₁, _, hwK⟩
      dsimp only [fProj, sOf, qOf] at hx₀ hx₁ hwK
      have hdiff_ge : (d_model : ℝ) / 2 ≤ ∑ k : Fin d_model, (X ω i k - X ω i' k) ^ 2 := by
        have hexp : ∑ k : Fin d_model, (X ω i k - X ω i' k) ^ 2 =
            ∑ k : Fin d_model, X ω i k ^ 2 - 2 * ∑ k : Fin d_model, X ω i k * X ω i' k +
              ∑ k : Fin d_model, X ω i' k ^ 2 := by
          have hk : ∀ k : Fin d_model, (X ω i k - X ω i' k) ^ 2 =
              X ω i k ^ 2 - 2 * (X ω i k * X ω i' k) + X ω i' k ^ 2 := fun k ↦ by ring
          simp_rw [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        have hnn : 0 ≤ ∑ k : Fin d_model, X ω i' k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        simp_rw [X, attnSampleX_apply] at hexp hnn ⊢
        linarith
      have hδ_ge : (1 / 17 : ℝ) ≤ |w₀ ω - w₁ ω| := by
        have hM_zero := ((isZeroBiasMHA_iff _).mp (hM'.1 ω)).2 h₀
        refine abs_weight_diff_ge_of_score_diff (M ω) h₀ (X ω) i ?_
        have hwq_eq : ((M ω).heads h₀).wq.eval (X ω i) =
            fun a ↦ ∑ k : Fin d_model, ω.2.1 (h₀, 0, a, k) * ω.1 (i, k) := by
          ext a
          simp only [M, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, attnSampleM_wq_weight,
            hM_zero.1, Pi.zero_apply, add_zero, X, attnSampleX_apply]
        have hwk_eq : ∀ r : Fin 2, ((M ω).heads h₀).wk.eval (X ω r) =
            fun a ↦ ∑ k : Fin d_model, ω.2.1 (h₀, 1, a, k) * ω.1 (r, k) := fun r ↦ by
          ext a
          simp only [M, AffineLayer.eval_apply, Matrix.mulVec, dotProduct, attnSampleM_wk_weight,
            hM_zero.2.1, Pi.zero_apply, add_zero, X, attnSampleX_apply]
        rw [hwq_eq, hwk_eq i, hwk_eq i']
        exact hwK
      have hδ_sq : (1 / 289 : ℝ) ≤ (w₀ ω - w₁ ω) ^ 2 := by
        rw [← sq_abs (w₀ ω - w₁ ω)]
        nlinarith [abs_nonneg (w₀ ω - w₁ ω)]
      have hdm_nn : (0 : ℝ) ≤ d_model := Nat.cast_nonneg _
      have hT3_eq : T3 ω = (w₀ ω - w₁ ω) ^ 2 * (∑ k : Fin d_model, (X ω i k - X ω i' k) ^ 2) / 4 :=
        rfl
      rw [hT3_eq]
      nlinarith
    have hT3_nonneg : ∀ ω, 0 ≤ T3 ω := fun ω ↦
      div_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) (by norm_num)
    have hint_ge := setIntegral_const_mul_ge hEP_meas hT3_int hT3_nonneg hT3_ge_on
    have hdm_nn : (0 : ℝ) ≤ d_model := Nat.cast_nonneg _
    nlinarith
  have hdm_pos : (0 : ℝ) < d_model := Nat.cast_pos.mpr hd_m
  rw [hvar, hsplit_eq, hT1_val, hT2_val, add_zero, one_div_mul_eq_div, le_div_iff₀ hdm_pos]
  nlinarith

/-- Disproof of `lma:attn_variance` (`submission.tex:913-929`) at `N = 2` for every fixed
`(H, d_head)` with `H ≥ 1`, `d_head ≥ 1`: no threshold `D` makes `Var([Y_attn]_{ij}) = 1 / 2`
for all `d_model ≥ D`. -/
theorem not_lma_attn_variance_forall_heads {H d_head : ℕ} (hH : 0 < H) (hd_h : 0 < d_head) :
    ¬ (∃ D : ℕ, ∀ (d_model : ℕ), D ≤ d_model → 0 < d_model →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Fin 2 → Fin d_model → ℝ) (M : Ω → MultiHeadAttention H d_model d_head d_head),
        IsGaussianEntries P (fun ω j r ↦ X ω j r) 1 → IsMHAHeInit P M →
        IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P →
        ∀ (i : Fin 2) (j : Fin d_model),
          variance (fun ω ↦ (M ω).eval (fullMask 2 2) (X ω) (X ω) i j) P = 1 / (2 : ℝ)) := by
  rintro ⟨D, hclaim⟩
  let d_model := max D 1
  have hd_D : D ≤ d_model := le_max_left D 1
  have hd_pos : 0 < d_model := lt_of_lt_of_le Nat.zero_lt_one (le_max_right D 1)
  have heq := hclaim d_model hd_D hd_pos (attnInitMeasure H 2 d_model d_head) attnSampleX
    (attnSampleM H 2 d_model d_head) (isGaussianEntries_attnSampleX H 2 d_model d_head)
    (isMHAHeInit_attnSampleM H 2 d_model d_head) (indepFun_attnSampleM_x H 2 d_model d_head)
    0 ⟨0, hd_pos⟩
  have hgap := attn_variance_exact_gap_N2 hH hd_pos hd_h (0 : Fin 2) ⟨0, hd_pos⟩
  linarith

/-- Formal refutation of `lma:attn_variance` (`submission.tex:913-929`) under all standing
and local hypotheses. -/
theorem not_lma_attn_variance :
    ¬ (∃ D : ℕ, ∀ (H N d_model d_head : ℕ), 0 < H → 0 < N → D ≤ d_model → 0 < d_model →
      0 < d_head →
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Fin N → Fin d_model → ℝ) (M : Ω → MultiHeadAttention H d_model d_head d_head),
        IsGaussianEntries P (fun ω j r ↦ X ω j r) 1 → IsMHAHeInit P M →
        IndepFun (fun ω ↦ mhaWeightPair (M ω)) X P →
        ∀ (i : Fin N) (j : Fin d_model),
          variance (fun ω ↦ (M ω).eval (fullMask N N) (X ω) (X ω) i j) P = 1 / (N : ℝ)) := by
  rintro ⟨D, hclaim⟩
  refine not_lma_attn_variance_forall_heads (H := 1) (d_head := 1) Nat.zero_lt_one
    Nat.zero_lt_one ⟨D, fun d_model hd_D hd_pos Ω _ P _ X M hX hM hind i j ↦ ?_⟩
  simpa using hclaim 1 2 d_model 1 Nat.zero_lt_one (by decide) hd_D hd_pos Nat.zero_lt_one
    P X M hX hM hind i j

end AttnVarianceCounterexample

end Papers.arxiv_2511_03983
