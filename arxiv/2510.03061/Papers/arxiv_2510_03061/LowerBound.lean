module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pravesh K. Kothari, Jeff Xu, "Smooth
   Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices", arXiv:2510.03061,
   https://arxiv.org/abs/2510.03061. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2510_03061.Defs
public import Papers.arxiv_2510_03061.Spectral
public import Papers.arxiv_2510_03061.EvenWalks
public import Papers.arxiv_2510_03061.HighTraceLower
public import Papers.arxiv_2510_03061.VarianceBound
public import Papers.arxiv_2510_03061.TalagrandHypercube

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Trace.Pow
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Matching Spectral Norm Lower Bound for Even-`r` Rademacher Kikuchi Matrices

This module proves the matching spectral norm lower bound (`Corollary`,
`main.tex:439-443, 873-881`) by combining `lem_high_trace_lower_bound`,
`kikuchiEven_spectralNorm_lipschitz`, and Talagrand's convex-distance concentration
inequality (`talagrand_convex_lipschitz_bernoulli01_median`).

## Main results

* `corollary_rademacher_lower_bound`: high-probability and expectation lower bounds
  `‖M_ℓ(G)‖_{sp} ≥ Ω_r((√(n · ℓ))^{r/2} · √ℓ)` for even `r ≥ 4` and `r ≤ ℓ ≤ κ_r n`.
-/

public section

namespace Papers.arxiv_2510_03061

open MeasureTheory ProbabilityTheory
open scoped symmDiff ENNReal

section MatchingLowerBound

/-- Bernoulli(`1/2`) measure on `{0, 1} ⊆ ℝ` (pushforward of `rademacherMeasure` by
`x ↦ (x + 1) / 2`). -/
private noncomputable def bernoulli01Measure : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1

private instance instIsProbabilityMeasureBernoulli01 : IsProbabilityMeasure bernoulli01Measure := by
  refine ⟨?_⟩
  simp [bernoulli01Measure, ENNReal.inv_two_add_inv_two]

private theorem subgaussian_moment_le_of_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {X : α → ℝ} (hX_meas : Measurable X)
    {M L R : ℝ} (hL_pos : 0 < L) {q : ℕ} (hq1 : 1 ≤ q)
    (htal_X : ∀ s : ℝ, 0 ≤ s → μ.real {G | s ≤ |X G - M|} ≤ 4 * Real.exp (-(s ^ 2) / (4 * L ^ 2)))
    (hX_ae_le : ∀ᵐ G ∂μ, |X G - M| ≤ R) :
    Integrable (fun G ↦ |X G - M| ^ (2 * q)) μ ∧
      ∫ G, |X G - M| ^ (2 * q) ∂μ ≤ (16 * L * Real.sqrt (q : ℝ)) ^ (2 * q) := by
  let s₀ : ℝ := 8 * L * Real.sqrt (q : ℝ)
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  let Nslice : ℕ := Nat.ceil (R / s₀) + 1
  have hNslice_bound : ∀ᵐ G ∂μ, |X G - M| ≤ (Nslice : ℝ) * s₀ := by
    filter_upwards [hX_ae_le] with G hG
    have h1 : R / s₀ ≤ (Nslice : ℝ) := by
      have ha : R / s₀ ≤ (Nat.ceil (R / s₀) : ℝ) := Nat.le_ceil _
      have hb : (Nat.ceil (R / s₀) : ℝ) ≤ (Nslice : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith
    exact hG.trans ((div_le_iff₀ hs₀_pos).mp h1)
  have hXM_int : Integrable (fun G ↦ |X G - M| ^ (2 * q)) μ := by
    refine Integrable.of_bound
      ((continuous_abs.measurable.comp (hX_meas.sub measurable_const)).pow_const
        (2 * q)).aestronglyMeasurable
      (((Nslice : ℝ) * s₀) ^ (2 * q)) ?_
    filter_upwards [hNslice_bound] with G hG
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) hG (2 * q)
  refine ⟨hXM_int, ?_⟩
  let slice (k : ℕ) : Set α := {G | (k : ℝ) * s₀ ≤ |X G - M| ∧ |X G - M| < ((k + 1 : ℕ) : ℝ) * s₀}
  have hslice_meas : ∀ k, MeasurableSet (slice k) := fun k ↦
    (measurableSet_le measurable_const
      (continuous_abs.measurable.comp (hX_meas.sub measurable_const))).inter
      (measurableSet_lt (continuous_abs.measurable.comp (hX_meas.sub measurable_const))
        measurable_const)
  have hslice_disj : Pairwise (Function.onFun Disjoint slice) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro G hi hj
    simp only [slice, Set.mem_ofPred_eq] at hi hj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have hle : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right hle hs₀_pos.le
      linarith [hi.2, hj.1]
    · have hle : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := by exact_mod_cast hgt
      have := mul_le_mul_of_nonneg_right hle hs₀_pos.le
      linarith [hj.2, hi.1]
  have hcover : ∀ᵐ G ∂μ, G ∈ ⋃ k ∈ Finset.range (Nslice + 1), slice k := by
    filter_upwards [hNslice_bound] with G hG
    let k := Nat.floor (|X G - M| / s₀)
    have hk_le : (k : ℝ) ≤ |X G - M| / s₀ := Nat.floor_le (by positivity)
    have hk_lt : |X G - M| / s₀ < ((k + 1 : ℕ) : ℝ) := by
      simpa using Nat.lt_floor_add_one (|X G - M| / s₀)
    have hk_bound : k < Nslice + 1 := by
      have h1 : (k : ℝ) ≤ (Nslice : ℝ) := hk_le.trans ((div_le_iff₀ hs₀_pos).mpr hG)
      have h2 : k ≤ Nslice := by exact_mod_cast h1
      omega
    simp only [Set.mem_iUnion, Finset.mem_range]
    exact ⟨k, hk_bound, (le_div_iff₀ hs₀_pos).mp hk_le, (div_lt_iff₀ hs₀_pos).mp hk_lt⟩
  have hsum_eq : ∫ G, |X G - M| ^ (2 * q) ∂μ =
      ∑ k ∈ Finset.range (Nslice + 1), ∫ G in slice k, |X G - M| ^ (2 * q) ∂μ := by
    have h1 : ∫ G, |X G - M| ^ (2 * q) ∂μ =
        ∫ G in ⋃ k ∈ Finset.range (Nslice + 1), slice k, |X G - M| ^ (2 * q) ∂μ := by
      rw [← MeasureTheory.setIntegral_univ (μ := μ)]
      exact (MeasureTheory.setIntegral_congr_set (MeasureTheory.ae_eq_univ.mpr hcover)).symm
    rw [h1, MeasureTheory.integral_biUnion_finset _ (fun k _ ↦ hslice_meas k)
      (fun i _ j _ hij ↦ hslice_disj hij) (fun k _ ↦ hXM_int.integrableOn)]
  have hslice_le : ∀ k : ℕ, ∫ G in slice k, |X G - M| ^ (2 * q) ∂μ ≤
      (((k + 1 : ℕ) : ℝ) * s₀) ^ (2 * q) * μ.real (slice k) := by
    intro k
    calc ∫ G in slice k, |X G - M| ^ (2 * q) ∂μ
        ≤ ∫ G in slice k, (((k + 1 : ℕ) : ℝ) * s₀) ^ (2 * q) ∂μ := by
          refine MeasureTheory.setIntegral_mono_on hXM_int.integrableOn
            (integrable_const _) (hslice_meas k) fun G hG ↦ ?_
          exact pow_le_pow_left₀ (abs_nonneg _) hG.2.le (2 * q)
      _ = (((k + 1 : ℕ) : ℝ) * s₀) ^ (2 * q) * μ.real (slice k) := by
          rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm]
  have htail_k : ∀ k : ℕ, 1 ≤ k →
      (((k + 1 : ℕ) : ℝ) * s₀) ^ (2 * q) * μ.real (slice k) ≤
        s₀ ^ (2 * q) * ((1 / 2 : ℝ) ^ k) := by
    intro k hk1
    have hμ_le : μ.real (slice k) ≤ 4 * Real.exp (-((k : ℝ) * s₀) ^ 2 / (4 * L ^ 2)) := by
      have hsub : slice k ⊆ {G | (k : ℝ) * s₀ ≤ |X G - M|} := fun _ hG ↦ hG.1
      exact (measureReal_mono hsub).trans (htal_X ((k : ℝ) * s₀) (by positivity))
    have hexp_simp : -((k : ℝ) * s₀) ^ 2 / (4 * L ^ 2) = -(16 * (q : ℝ) * (k : ℝ) ^ 2) := by
      dsimp only [s₀]
      have hsq : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
      field_simp [hL_pos.ne']
      rw [hsq]; ring
    have h2k_le : ((k + 1 : ℕ) : ℝ) ≤ Real.exp (2 * (k : ℝ)) := by
      have h1 := Real.add_one_le_exp (k : ℝ)
      have h2 : (1 : ℝ) ≤ Real.exp (k : ℝ) := Real.one_le_exp (by positivity)
      have h3 : Real.exp (2 * (k : ℝ)) = Real.exp (k : ℝ) * Real.exp (k : ℝ) := by
        rw [← Real.exp_add]; ring_nf
      rw [h3]; push_cast; nlinarith
    have hpow_le : (((k + 1 : ℕ) : ℝ)) ^ (2 * q) ≤ Real.exp (4 * (q : ℝ) * (k : ℝ)) := by
      calc (((k + 1 : ℕ) : ℝ)) ^ (2 * q)
          ≤ (Real.exp (2 * (k : ℝ))) ^ (2 * q) :=
            pow_le_pow_left₀ (by positivity) h2k_le (2 * q)
        _ = Real.exp (((2 * q : ℕ) : ℝ) * (2 * (k : ℝ))) := (Real.exp_nat_mul _ _).symm
        _ = Real.exp (4 * (q : ℝ) * (k : ℝ)) := by push_cast; ring_nf
    have hcomb_exp : 4 * Real.exp (4 * (q : ℝ) * (k : ℝ)) *
        Real.exp (-(16 * (q : ℝ) * (k : ℝ) ^ 2)) ≤ (1 / 2 : ℝ) ^ k := by
      rw [mul_assoc, ← Real.exp_add]
      have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      have hqR : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
      have hdiff : 4 * (q : ℝ) * (k : ℝ) + -(16 * (q : ℝ) * (k : ℝ) ^ 2) ≤ -(3 * (k : ℝ) + 3) := by
        have hk2 : (k : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
        nlinarith
      have he3 : (8 : ℝ) ≤ Real.exp 3 := by
        have h1 := Real.add_one_le_exp (1 : ℝ)
        have h3 : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add, ← Real.exp_add]; norm_num
        rw [h3]; nlinarith [Real.exp_pos (1 : ℝ)]
      have hexp_neg3 : Real.exp (-3) ≤ 1 / 8 := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by norm_num) he3
      have hpow_neg3 : Real.exp (-(3 * (k : ℝ))) ≤ (1 / 2 : ℝ) ^ k := by
        have h1 : Real.exp (-(3 * (k : ℝ))) = (Real.exp (-3)) ^ k := by
          rw [← Real.exp_nat_mul]; congr 1; ring
        rw [h1]
        exact pow_le_pow_left₀ (Real.exp_pos _).le (hexp_neg3.trans (by norm_num)) k
      calc 4 * Real.exp (4 * (q : ℝ) * (k : ℝ) + -(16 * (q : ℝ) * (k : ℝ) ^ 2))
          ≤ 4 * Real.exp (-(3 * (k : ℝ) + 3)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hdiff) (by norm_num)
        _ = (4 * Real.exp (-3)) * Real.exp (-(3 * (k : ℝ))) := by
            rw [neg_add, Real.exp_add]; ring
        _ ≤ 1 * (1 / 2 : ℝ) ^ k := by
            refine mul_le_mul (by linarith) hpow_neg3 (Real.exp_pos _).le (by norm_num)
        _ = (1 / 2 : ℝ) ^ k := one_mul _
    calc (((k + 1 : ℕ) : ℝ) * s₀) ^ (2 * q) * μ.real (slice k)
        ≤ ((((k + 1 : ℕ) : ℝ)) ^ (2 * q) * s₀ ^ (2 * q)) *
            (4 * Real.exp (-((k : ℝ) * s₀) ^ 2 / (4 * L ^ 2))) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_left hμ_le (by positivity)
      _ = s₀ ^ (2 * q) *
            (4 * (((k + 1 : ℕ) : ℝ)) ^ (2 * q) * Real.exp (-(16 * (q : ℝ) * (k : ℝ) ^ 2))) := by
          rw [hexp_simp]; ring
      _ ≤ s₀ ^ (2 * q) *
            (4 * Real.exp (4 * (q : ℝ) * (k : ℝ)) * Real.exp (-(16 * (q : ℝ) * (k : ℝ) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_le (by norm_num : (0 : ℝ) ≤ 4))
            (Real.exp_pos _).le
      _ ≤ s₀ ^ (2 * q) * ((1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hcomb_exp (by positivity)
  have hgeom : ∑ k ∈ Finset.range (Nslice + 1),
      (if k = 0 then s₀ ^ (2 * q) else s₀ ^ (2 * q) * (1 / 2 : ℝ) ^ k) ≤ 2 * s₀ ^ (2 * q) := by
    rw [Finset.sum_range_succ']
    simp only [↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ← Finset.mul_sum]
    have hsum_half : ∑ x ∈ Finset.range Nslice, (1 / 2 : ℝ) ^ (x + 1) ≤ 1 := by
      have h1 : ∑ x ∈ Finset.range Nslice, (1 / 2 : ℝ) ^ (x + 1) =
          (1 / 2 : ℝ) * ∑ x ∈ Finset.range Nslice, (1 / 2 : ℝ) ^ x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ by rw [pow_succ']
      rw [h1, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
      have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ Nslice := by positivity
      have hrew : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ Nslice - 1) / (1 / 2 - 1)) =
          1 - (1 / 2 : ℝ) ^ Nslice := by ring
      linarith
    have := mul_le_mul_of_nonneg_left hsum_half (show (0 : ℝ) ≤ s₀ ^ (2 * q) by positivity)
    linarith
  have hsum_le : ∑ k ∈ Finset.range (Nslice + 1), ∫ G in slice k, |X G - M| ^ (2 * q) ∂μ ≤
      2 * s₀ ^ (2 * q) := by
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hgeom
    by_cases hk0 : k = 0
    · subst hk0; simp only [↓reduceIte]
      calc ∫ G in slice 0, |X G - M| ^ (2 * q) ∂μ
          ≤ (((0 + 1 : ℕ) : ℝ) * s₀) ^ (2 * q) * μ.real (slice 0) := hslice_le 0
        _ ≤ s₀ ^ (2 * q) * 1 := by
            simp only [zero_add, Nat.cast_one, one_mul]
            exact mul_le_mul_of_nonneg_left measureReal_le_one (by positivity)
        _ = s₀ ^ (2 * q) := mul_one _
    · rw [ite_eq_right hk0]
      exact (hslice_le k).trans (htail_k k (Nat.pos_of_ne_zero hk0))
  rw [hsum_eq]
  have h2_le_pow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * q) := by
    have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (2 * q) := pow_le_pow_right₀ (by norm_num) (by omega)
    simpa using h1
  calc ∑ k ∈ Finset.range (Nslice + 1), ∫ G in slice k, |X G - M| ^ (2 * q) ∂μ
      ≤ 2 * s₀ ^ (2 * q) := hsum_le
    _ ≤ (2 : ℝ) ^ (2 * q) * s₀ ^ (2 * q) := mul_le_mul_of_nonneg_right h2_le_pow (by positivity)
    _ = (16 * L * Real.sqrt (q : ℝ)) ^ (2 * q) := by rw [← mul_pow]; dsimp only [s₀]; ring_nf

private theorem rademacher_lower_bound_prob {r : ℕ} (hr : Even r) (hr4 : 4 ≤ r)
    {c₀ : ℝ} (hc₀_pos : 0 < c₀)
    (htrace : ∀ {n ℓ q : ℕ}, r ≤ ℓ → 4 * ℓ ≤ n → 2 * ℓ / r ≤ q →
      (n.choose ℓ : ℝ) * (c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ)) ^
          (2 * q) ≤
        ∫ G : SymTensor n r, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace
          ∂(rademacherTensorMeasure n r))
    {n ℓ : ℕ} (hℓr : r ≤ ℓ)
    (hℓn : (ℓ : ℝ) ≤
      min (1 / 4 : ℝ) (1 / (max 1 (128 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) / c₀) + 4) ^ 2) * (n : ℝ)) :
    (rademacherTensorMeasure n r).real
      {G | (c₀ / 8) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ) ≤
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≥
      1 - 4 * Real.exp (-((ℓ : ℝ) / 4)) := by
  classical
  let h := r / 2
  have hh : 2 ≤ h := by omega
  have hr2 : 2 * h = r := by rcases hr with ⟨k, rfl⟩; omega
  let K_r : ℝ := max 1 (128 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) / c₀)
  let A_r : ℝ := K_r + 4
  have hK_ge1 : (1 : ℝ) ≤ K_r := le_max_left _ _
  have hA_pos : 0 < A_r := by dsimp only [A_r]; linarith
  let κ : ℝ := min (1 / 4) (1 / (A_r ^ 2))
  have hκ_le4 : κ ≤ 1 / 4 := min_le_left _ _
  let c : ℝ := c₀ / 8
  have hn4ℓ : 4 * ℓ ≤ n := by
    have h1 : (ℓ : ℝ) ≤ (1 / 4 : ℝ) * (n : ℝ) :=
      hℓn.trans (mul_le_mul_of_nonneg_right hκ_le4 (Nat.cast_nonneg _))
    have h2 : (4 * ℓ : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast h2
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show 0 < ℓ by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr_ge1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (show 1 ≤ r by omega)
  let μ01 : SubsetIdx n r → Measure ℝ := fun _ ↦ bernoulli01Measure
  let shift : SymTensor n r → SymTensor n r := fun y S ↦ 2 * y S - 1
  have hshift_mp : MeasurePreserving shift (Measure.pi μ01) (rademacherTensorMeasure n r) := by
    dsimp only [shift]; rw [rademacherTensorMeasure_eq_pi]
    refine MeasureTheory.measurePreserving_pi μ01
      (fun _ ↦ TauCeti.Probability.rademacherMeasure) (f := fun _ y ↦ 2 * y - 1) fun _ ↦ ?_
    refine ⟨by fun_prop, ?_⟩
    have hrad_eq : TauCeti.Probability.rademacherMeasure =
        (1 / 2 : ℝ≥0∞) • Measure.dirac (-1 : ℝ) + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 := by
      rw [TauCeti.Probability.rademacherMeasure_eq]
      ext s
      simp [ENNReal.smul_def]
    have hf_m : Measurable (fun y : ℝ ↦ 2 * y - 1) := by fun_prop
    rw [hrad_eq]
    simp only [μ01, bernoulli01Measure]
    ext s hs
    rw [Measure.map_apply hf_m hs]
    simp only [add_apply, smul_apply, Measure.dirac_apply' _ (hf_m hs),
      Measure.dirac_apply' _ hs, Set.indicator_apply, Set.mem_preimage, Pi.one_apply,
      show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num]
  let f : SymTensor n r → ℝ := fun y ↦ matrixSpectralNorm (kikuchiMatrixEven n r ℓ (shift y))
  have hf_meas : Measurable f := by
    refine measurable_matrixSpectralNorm_comp fun I J ↦ ?_
    simp only [kikuchiMatrixEven_apply]
    split_ifs
    · exact (continuous_const.mul (continuous_apply _)).sub continuous_const
    · exact continuous_const
  have hf_conv : ConvexOn ℝ (Set.univ.pi fun _ : SubsetIdx n r ↦ Set.Icc (0 : ℝ) 1) f := by
    refine ⟨convex_pi fun _ _ ↦ convex_Icc 0 1, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have haff : kikuchiMatrixEven n r ℓ (shift (a • x + b • y)) =
        a • kikuchiMatrixEven n r ℓ (shift x) + b • kikuchiMatrixEven n r ℓ (shift y) := by
      ext I J
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, kikuchiMatrixEven_apply]
      split_ifs with hc
      · dsimp only [shift, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc 2 * (a * x ⟨I.1 ∆ J.1, hc⟩ + b * y ⟨I.1 ∆ J.1, hc⟩) - 1
            = 2 * (a * x _ + b * y _) - (a + b) := by rw [hab]
          _ = a * (2 * x ⟨I.1 ∆ J.1, hc⟩ - 1) + b * (2 * y ⟨I.1 ∆ J.1, hc⟩ - 1) := by ring
      · ring
    dsimp only [f]
    rw [haff]
    refine (matrixSpectralNorm_add_le _ _).trans ?_
    rw [matrixSpectralNorm_smul, matrixSpectralNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
    simp only [smul_eq_mul]; exact le_rfl
  let L₀ : ℝ := Real.sqrt (r.choose h : ℝ) * (ℓ.choose h : ℝ)
  let L : ℝ := 2 * L₀
  have hL_pos : 0 < L := by
    have h1 : 0 < r.choose h := Nat.choose_pos (by omega)
    have h2 : 0 < ℓ.choose h := Nat.choose_pos (by omega)
    dsimp only [L, L₀]; positivity
  have hf_lip : ∀ x ∈ Set.univ.pi (fun _ : SubsetIdx n r ↦ Set.Icc (0 : ℝ) 1),
      ∀ y ∈ Set.univ.pi (fun _ : SubsetIdx n r ↦ Set.Icc (0 : ℝ) 1),
        |f x - f y| ≤ L * Real.sqrt (∑ S : SubsetIdx n r, (x S - y S) ^ 2) := by
    intro x _ y _
    have hlip := kikuchiEven_spectralNorm_lipschitz (n := n) (r := r) (ℓ := ℓ) hr
      (shift x) (shift y)
    have hsq : ∑ S : SubsetIdx n r, (shift x S - shift y S) ^ 2 =
        4 * ∑ S : SubsetIdx n r, (x S - y S) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [shift]; ring
    rw [hsq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      at hlip
    simpa [f, L, L₀, mul_assoc, mul_left_comm, mul_comm] using hlip
  have hsupp_pi : ∀ᵐ x : SymTensor n r ∂Measure.pi μ01,
      ∀ S : SubsetIdx n r, x S = 0 ∨ x S = 1 := by
    rw [ae_all_iff]; intro S
    have h1 : ∀ᵐ y : ℝ ∂μ01 S, y = 0 ∨ y = 1 := by
      rw [ae_iff]; simp [μ01, bernoulli01Measure]
    exact (MeasureTheory.measurePreserving_eval μ01 S).quasiMeasurePreserving.ae h1
  let toPoint (b : SubsetIdx n r → Bool) : SymTensor n r := fun S ↦ if b S then 1 else 0
  let vals : Finset ℝ := Finset.univ.image (fun b : SubsetIdx n r → Bool ↦ f (toPoint b))
  have hvals_ne : vals.Nonempty := Finset.univ_nonempty.image _
  let geVals : Finset ℝ := vals.filter fun m ↦ 1 / 2 ≤ (Measure.pi μ01).real {x | f x ≤ m}
  have hge_ne : geVals.Nonempty := by
    refine ⟨vals.max' hvals_ne, Finset.mem_filter.mpr ⟨Finset.max'_mem vals hvals_ne, ?_⟩⟩
    have hae : ∀ᵐ x ∂Measure.pi μ01, f x ≤ vals.max' hvals_ne := by
      filter_upwards [hsupp_pi] with x hx
      let bx : SubsetIdx n r → Bool := fun S ↦ decide (x S = 1)
      have hxb : x = toPoint bx := by
        ext S; rcases hx S with h | h <;> simp [toPoint, bx, h]
      rw [hxb]
      exact Finset.le_max' vals _ (Finset.mem_image_of_mem _ (Finset.mem_univ bx))
    have h1 : (Measure.pi μ01).real {x | f x ≤ vals.max' hvals_ne} = 1 := by
      rw [measureReal_def, MeasureTheory.measure_congr (show ({x | f x ≤ vals.max' hvals_ne} :
        Set (SymTensor n r)) =ᵐ[Measure.pi μ01] Set.univ from by
          filter_upwards [hae] with x hx; simp [hx])]
      simp
    linarith
  let M : ℝ := geVals.min' hge_ne
  have hM_le : 1 / 2 ≤ (Measure.pi μ01).real {x | f x ≤ M} :=
    (Finset.mem_filter.mp (Finset.min'_mem geVals hge_ne)).2
  have hM_ge : 1 / 2 ≤ (Measure.pi μ01).real {x | M ≤ f x} := by
    let ltVals := vals.filter fun m ↦ m < M
    by_cases hlt_ne : ltVals.Nonempty
    · let M' := ltVals.max' hlt_ne
      have hM'_mem : M' ∈ ltVals := Finset.max'_mem ltVals hlt_ne
      have hM'_lt : M' < M := (Finset.mem_filter.mp hM'_mem).2
      have hM'_prob : (Measure.pi μ01).real {x | f x ≤ M'} < 1 / 2 := by
        by_contra hc; push Not at hc
        have hmem_ge : M' ∈ geVals :=
          Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hM'_mem).1, hc⟩
        exact not_lt_of_ge (Finset.min'_le geVals M' hmem_ge) hM'_lt
      have hlt_eq : ({x | f x < M} : Set (SymTensor n r)) =ᵐ[Measure.pi μ01] {x | f x ≤ M'} := by
        filter_upwards [hsupp_pi] with x hx
        let bx : SubsetIdx n r → Bool := fun S ↦ decide (x S = 1)
        have hxb : x = toPoint bx := by ext S; rcases hx S with h | h <;> simp [toPoint, bx, h]
        have hfx_mem : f x ∈ vals := by
          rw [hxb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ bx)
        exact ⟨fun hlt ↦ Finset.le_max' ltVals _ (Finset.mem_filter.mpr ⟨hfx_mem, hlt⟩),
          fun hle ↦ lt_of_le_of_lt hle hM'_lt⟩
      have hcompl : (Measure.pi μ01).real {x | M ≤ f x} =
          1 - (Measure.pi μ01).real {x | f x < M} := by
        have hset : {x : SymTensor n r | M ≤ f x} = {x : SymTensor n r | f x < M}ᶜ := by
          ext x; simp [not_lt]
        rw [hset, measureReal_compl (measurableSet_lt hf_meas measurable_const), probReal_univ]
      rw [hcompl, measureReal_def, MeasureTheory.measure_congr hlt_eq, ← measureReal_def]
      linarith
    · have hae : ∀ᵐ x ∂Measure.pi μ01, M ≤ f x := by
        filter_upwards [hsupp_pi] with x hx
        by_contra hlt; push Not at hlt
        let bx : SubsetIdx n r → Bool := fun S ↦ decide (x S = 1)
        have hxb : x = toPoint bx := by ext S; rcases hx S with h | h <;> simp [toPoint, bx, h]
        have hfx_mem : f x ∈ vals := by
          rw [hxb]; exact Finset.mem_image_of_mem _ (Finset.mem_univ bx)
        exact hlt_ne ⟨f x, Finset.mem_filter.mpr ⟨hfx_mem, hlt⟩⟩
      have h1 : (Measure.pi μ01).real {x | M ≤ f x} = 1 := by
        rw [measureReal_def, MeasureTheory.measure_congr (show ({x | M ≤ f x} :
          Set (SymTensor n r)) =ᵐ[Measure.pi μ01] Set.univ from by
            filter_upwards [hae] with x hx; simp [hx])]
        simp
      linarith
  have htal := talagrand_convex_lipschitz_bernoulli01_median (fun _ ↦ rfl)
    hf_meas hf_conv hL_pos hf_lip hM_le hM_ge
  let X : SymTensor n r → ℝ := fun G ↦ matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)
  have hX_meas : Measurable X := by
    refine measurable_matrixSpectralNorm_comp fun I J ↦ ?_
    simp only [kikuchiMatrixEven_apply]
    split_ifs <;> [exact continuous_apply _; exact continuous_const]
  have htal_X : ∀ s : ℝ, 0 ≤ s →
      (rademacherTensorMeasure n r).real {G | s ≤ |X G - M|} ≤
        4 * Real.exp (-(s ^ 2) / (4 * L ^ 2)) := by
    intro s hs
    have hset : shift ⁻¹' {G | s ≤ |X G - M|} = {y | s ≤ |f y - M|} := rfl
    have hmeas_set : MeasurableSet {G : SymTensor n r | s ≤ |X G - M|} :=
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp (hX_meas.sub measurable_const))
    have hmap : (rademacherTensorMeasure n r).real {G | s ≤ |X G - M|} =
        (Measure.pi μ01).real {y | s ≤ |f y - M|} := by
      rw [← hshift_mp.map_eq, measureReal_def, Measure.map_apply hshift_mp.measurable hmeas_set,
        hset, ← measureReal_def]
    rw [hmap]
    exact htal s hs
  let q : ℕ := ℓ / h
  have hq_ge : 2 * ℓ / r ≤ q := by
    rw [← hr2, Nat.mul_div_mul_left ℓ h (by omega)]
  have hq1 : 1 ≤ q := by
    have : 2 * h ≤ ℓ := by omega
    have h2 : 2 ≤ q := (Nat.le_div_iff_mul_le (by omega)).mpr this
    omega
  have hq_le_ℓ : (q : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast Nat.div_le_self ℓ h
  let s₀ : ℝ := 8 * L * Real.sqrt (q : ℝ)
  have hs₀_pos : 0 < s₀ := by dsimp only [s₀]; positivity
  have hM_nn : 0 ≤ M := by
    have h1 : M ∈ vals := (Finset.mem_filter.mp (Finset.min'_mem geVals hge_ne)).1
    rcases Finset.mem_image.mp h1 with ⟨b, _, hb⟩
    rw [← hb]
    exact matrixSpectralNorm_nonneg _
  have hsupp : ∀ᵐ G ∂(rademacherTensorMeasure n r), ∀ S : SubsetIdx n r, G S = 1 ∨ G S = -1 := by
    rw [ae_all_iff]; intro S
    have h1' : ∀ᵐ y : ℝ ∂TauCeti.Probability.rademacherMeasure, y = 1 ∨ y = -1 := by
      rw [ae_iff, show {y : ℝ | ¬(y = 1 ∨ y = -1)} = ({(-1 : ℝ), 1} : Set ℝ)ᶜ by
        ext y; simp [or_comm], TauCeti.Probability.rademacherMeasure_eq]
      simp
    exact (MeasureTheory.measurePreserving_eval (fun _ : SubsetIdx n r ↦
      TauCeti.Probability.rademacherMeasure) S).quasiMeasurePreserving.ae h1'
  have hX_ae_le : ∀ᵐ G ∂(rademacherTensorMeasure n r), |X G - M| ≤
      max M (L₀ * Real.sqrt (n.choose r : ℝ)) := by
    filter_upwards [hsupp] with G hG
    have h0 := kikuchiEven_spectralNorm_lipschitz (n := n) (r := r) (ℓ := ℓ) hr G 0
    have hzero : kikuchiMatrixEven n r ℓ 0 = 0 := by ext I J; simp [kikuchiMatrixEven_apply]
    rw [hzero, matrixSpectralNorm_zero, sub_zero, abs_of_nonneg (matrixSpectralNorm_nonneg _)] at h0
    have hsum : ∑ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = (n.choose r : ℝ) := by
      have hsq1 : ∀ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = 1 := fun S ↦ by
        rcases hG S with h' | h' <;> simp [h']
      simp_rw [hsq1]
      rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul, mul_one]
    rw [hsum] at h0
    have hXnn : 0 ≤ X G := matrixSpectralNorm_nonneg _
    rw [abs_le]
    exact ⟨by linarith [le_max_left M (L₀ * Real.sqrt (n.choose r : ℝ))],
      by linarith [le_max_right M (L₀ * Real.sqrt (n.choose r : ℝ))]⟩
  let B : ℝ := c₀ * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)
  have hB_pos : 0 < B := by dsimp only [B]; positivity
  have h32r_le : 32 * (r : ℝ) * L * Real.sqrt (q : ℝ) ≤ B / 2 := by
    have hL_le : L ≤ 2 * ((2 ^ r : ℕ) : ℝ) * (ℓ : ℝ) ^ h := by
      have hch1 : (r.choose h : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
        have : r.choose h ≤ 2 ^ r := by
          have := Nat.sum_range_choose r
          have hlt : h < r + 1 := by omega
          exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr hlt)).trans_eq this
        exact_mod_cast this
      have hsq1 : Real.sqrt (r.choose h : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((2 ^ r : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow r 2 (by norm_num)
        calc Real.sqrt (r.choose h : ℝ) ≤ Real.sqrt (((2 ^ r : ℕ) : ℝ) ^ 2) :=
              Real.sqrt_le_sqrt (hch1.trans (by nlinarith))
          _ = ((2 ^ r : ℕ) : ℝ) := Real.sqrt_sq (by positivity)
      have hch2 : (ℓ.choose h : ℝ) ≤ (ℓ : ℝ) ^ h := by exact_mod_cast Nat.choose_le_pow ℓ h
      dsimp only [L, L₀]
      have := mul_le_mul hsq1 hch2 (by positivity) (by positivity)
      linarith
    have hsq_q : Real.sqrt (q : ℝ) ≤ Real.sqrt (ℓ : ℝ) := Real.sqrt_le_sqrt hq_le_ℓ
    have hLHS : 32 * (r : ℝ) * L * Real.sqrt (q : ℝ) ≤
        64 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) * (ℓ : ℝ) ^ h * Real.sqrt (ℓ : ℝ) := by
      have h1 := mul_le_mul hL_le hsq_q (by positivity) (by positivity)
      nlinarith [show (0 : ℝ) ≤ 32 * (r : ℝ) by positivity]
    have hratio : Real.sqrt (ℓ : ℝ) * A_r ≤ Real.sqrt (n : ℝ) := by
      have h1 : (ℓ : ℝ) * A_r ^ 2 ≤ (n : ℝ) := by
        have hκ2 : κ ≤ 1 / (A_r ^ 2) := min_le_right _ _
        have h2 : (ℓ : ℝ) ≤ (1 / (A_r ^ 2)) * (n : ℝ) :=
          hℓn.trans (mul_le_mul_of_nonneg_right hκ2 hn_pos.le)
        have hA2 : 0 < A_r ^ 2 := sq_pos_of_pos hA_pos
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hA2] at h2
        exact h2
      have hsq := Real.sqrt_le_sqrt h1
      rwa [Real.sqrt_mul hℓ_pos.le, Real.sqrt_sq hA_pos.le] at hsq
    have hpow_n : K_r * (ℓ : ℝ) ^ h ≤ (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h := by
      have h1 : Real.sqrt (ℓ : ℝ) * K_r ≤ Real.sqrt (n : ℝ) := by
        have hK_leA : K_r ≤ A_r := by dsimp only [A_r]; linarith
        nlinarith [Real.sqrt_nonneg (ℓ : ℝ)]
      have h2 : (Real.sqrt (ℓ : ℝ) * K_r) ^ h ≤ (Real.sqrt (n : ℝ)) ^ h :=
        pow_le_pow_left₀ (by positivity) h1 h
      have h3 : K_r * (Real.sqrt (ℓ : ℝ)) ^ h ≤ (Real.sqrt (n : ℝ)) ^ h := by
        have hKh : K_r ≤ K_r ^ h := le_self_pow₀ hK_ge1 (by omega)
        rw [mul_pow] at h2
        calc K_r * (Real.sqrt (ℓ : ℝ)) ^ h ≤ K_r ^ h * (Real.sqrt (ℓ : ℝ)) ^ h :=
              mul_le_mul_of_nonneg_right hKh (by positivity)
          _ = (Real.sqrt (ℓ : ℝ)) ^ h * K_r ^ h := mul_comm _ _
          _ ≤ (Real.sqrt (n : ℝ)) ^ h := h2
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ (Real.sqrt (ℓ : ℝ)) ^ h by positivity)
      have hℓh : (Real.sqrt (ℓ : ℝ)) ^ h * (Real.sqrt (ℓ : ℝ)) ^ h = (ℓ : ℝ) ^ h := by
        rw [← mul_pow, Real.mul_self_sqrt hℓ_pos.le]
      have hnlh : (Real.sqrt (n : ℝ)) ^ h * (Real.sqrt (ℓ : ℝ)) ^ h =
          (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h := by
        rw [← mul_pow, ← Real.sqrt_mul hn_pos.le]
      rw [mul_assoc, hℓh, hnlh] at h4
      exact h4
    have hKr_ge : 128 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) / c₀ ≤ K_r := le_max_right _ _
    have h64 : 64 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) * (ℓ : ℝ) ^ h ≤
        (c₀ / 2) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h := by
      have h1 : (128 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) / c₀) * (ℓ : ℝ) ^ h ≤
          (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h :=
        (mul_le_mul_of_nonneg_right hKr_ge (by positivity)).trans hpow_n
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c₀ / 2 by positivity)
      have hcan : (c₀ / 2) * (128 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) / c₀ * (ℓ : ℝ) ^ h) =
          64 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) * (ℓ : ℝ) ^ h := by
        field_simp [hc₀_pos.ne']; ring
      linarith
    calc 32 * (r : ℝ) * L * Real.sqrt (q : ℝ)
        ≤ 64 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) * (ℓ : ℝ) ^ h * Real.sqrt (ℓ : ℝ) := hLHS
      _ ≤ ((c₀ / 2) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h) * Real.sqrt (ℓ : ℝ) :=
          mul_le_mul_of_nonneg_right h64 (Real.sqrt_nonneg _)
      _ = B / 2 := by dsimp only [B]; ring
  have h32_le : 32 * L * Real.sqrt (q : ℝ) ≤ B / 2 := by
    have h1 : 32 * L * Real.sqrt (q : ℝ) ≤ 32 * (r : ℝ) * L * Real.sqrt (q : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ L * Real.sqrt (q : ℝ) by positivity]
    exact h1.trans h32r_le
  have hX_int_pow : Integrable (fun G : SymTensor n r ↦ (X G) ^ (2 * q))
      (rademacherTensorMeasure n r) := by
    refine Integrable.of_bound (hX_meas.pow_const (2 * q)).aestronglyMeasurable
      ((L₀ * Real.sqrt (n.choose r : ℝ)) ^ (2 * q)) ?_
    filter_upwards [hsupp] with G hG
    have h0 := kikuchiEven_spectralNorm_lipschitz (n := n) (r := r) (ℓ := ℓ) hr G 0
    have hzero : kikuchiMatrixEven n r ℓ 0 = 0 := by ext I J; simp [kikuchiMatrixEven_apply]
    rw [hzero, matrixSpectralNorm_zero, sub_zero, abs_of_nonneg (matrixSpectralNorm_nonneg _)] at h0
    have hsum : ∑ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = (n.choose r : ℝ) := by
      have hsq1 : ∀ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = 1 := fun S ↦ by
        rcases hG S with h' | h' <;> simp [h']
      simp_rw [hsq1]
      rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul, mul_one]
    rw [hsum] at h0
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (matrixSpectralNorm_nonneg _) _)]
    exact pow_le_pow_left₀ (matrixSpectralNorm_nonneg _) h0 (2 * q)
  have hmom_res := subgaussian_moment_le_of_tail (rademacherTensorMeasure n r) hX_meas hL_pos hq1
    htal_X hX_ae_le
  have hXM_int := hmom_res.1
  have hmom_XM := hmom_res.2
  have hB4_le_M : B / 4 ≤ M := by
    have htr_ge := htrace hℓr hn4ℓ hq_ge
    have htr_le : (∫ G, (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace
          ∂(rademacherTensorMeasure n r)) ≤
        (n.choose ℓ : ℝ) * ∫ G, (X G) ^ (2 * q) ∂(rademacherTensorMeasure n r) := by
      rw [← MeasureTheory.integral_const_mul]
      refine MeasureTheory.integral_mono ?_ (hX_int_pow.const_mul _) fun G ↦ ?_
      · have htr_meas : Measurable (fun G : SymTensor n r ↦
            (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace) := by
          have h2q : 2 * q ≠ 0 := by omega
          simp_rw [Matrix.trace_pow_eq_sum_prod _ h2q]
          refine Finset.measurable_sum _ fun w _ ↦ Finset.measurable_prod _ fun t _ ↦ ?_
          simp only [kikuchiMatrixEven_apply]
          split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
        refine Integrable.of_bound htr_meas.aestronglyMeasurable
          ((n.choose ℓ : ℝ) * (L₀ * Real.sqrt (n.choose r : ℝ)) ^ (2 * q)) ?_
        filter_upwards [hsupp] with G hG
        have h0 := kikuchiEven_spectralNorm_lipschitz (n := n) (r := r) (ℓ := ℓ) hr G 0
        have hzero : kikuchiMatrixEven n r ℓ 0 = 0 := by ext I J; simp [kikuchiMatrixEven_apply]
        rw [hzero, matrixSpectralNorm_zero, sub_zero, abs_of_nonneg (matrixSpectralNorm_nonneg _)]
          at h0
        have hsum : ∑ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = (n.choose r : ℝ) := by
          have hsq1 : ∀ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = 1 := fun S ↦ by
            rcases hG S with h' | h' <;> simp [h']
          simp_rw [hsq1]
          rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul, mul_one]
        rw [hsum] at h0
        have htr_nn : 0 ≤ (kikuchiMatrixEven n r ℓ G ^ (2 * q)).trace := by
          have h1 := matrixSpectralNorm_pow_two_mul_le_trace_pow
            (kikuchiMatrixEven_isHermitian n r ℓ G) hq1
          exact le_trans (pow_nonneg (matrixSpectralNorm_nonneg _) _) h1
        have htr_ub := trace_pow_two_mul_le_card_mul_matrixSpectralNorm_pow
          (kikuchiMatrixEven_isHermitian n r ℓ G) q
        rw [card_subsetIdx] at htr_ub
        rw [Real.norm_eq_abs, abs_of_nonneg htr_nn]
        exact htr_ub.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (matrixSpectralNorm_nonneg _) h0 (2 * q)) (by positivity))
      · have htr_ub := trace_pow_two_mul_le_card_mul_matrixSpectralNorm_pow
          (kikuchiMatrixEven_isHermitian n r ℓ G) q
        rwa [card_subsetIdx] at htr_ub
    have hch_pos : (0 : ℝ) < (n.choose ℓ : ℝ) := by
      exact_mod_cast Nat.choose_pos (show ℓ ≤ n by omega)
    have hEX_ge : B ^ (2 * q) ≤ ∫ G, (X G) ^ (2 * q) ∂(rademacherTensorMeasure n r) := by
      have h1 : (n.choose ℓ : ℝ) * B ^ (2 * q) ≤
          (n.choose ℓ : ℝ) * ∫ G, (X G) ^ (2 * q) ∂(rademacherTensorMeasure n r) := by
        simpa [B, h] using htr_ge.trans htr_le
      exact le_of_mul_le_mul_left h1 hch_pos
    have hEX_le : ∫ G, (X G) ^ (2 * q) ∂(rademacherTensorMeasure n r) ≤
        (2 * M) ^ (2 * q) + (32 * L * Real.sqrt (q : ℝ)) ^ (2 * q) := by
      have hpt : ∀ G, (X G) ^ (2 * q) ≤ (2 * M) ^ (2 * q) + (2 * |X G - M|) ^ (2 * q) := by
        intro G
        have htri : X G ≤ M + |X G - M| := by
          have := neg_le_abs (M - X G)
          rw [abs_sub_comm] at this; linarith
        rcases le_or_gt M |X G - M| with hle | hgt
        · have h1 : X G ≤ 2 * |X G - M| := by linarith
          calc (X G) ^ (2 * q) ≤ (2 * |X G - M|) ^ (2 * q) :=
                pow_le_pow_left₀ (matrixSpectralNorm_nonneg _) h1 (2 * q)
            _ ≤ (2 * M) ^ (2 * q) + (2 * |X G - M|) ^ (2 * q) := by
                linarith [pow_nonneg (show 0 ≤ 2 * M by positivity) (2 * q)]
        · have h1 : X G ≤ 2 * M := by linarith
          calc (X G) ^ (2 * q) ≤ (2 * M) ^ (2 * q) :=
                pow_le_pow_left₀ (matrixSpectralNorm_nonneg _) h1 (2 * q)
            _ ≤ (2 * M) ^ (2 * q) + (2 * |X G - M|) ^ (2 * q) := by
                linarith [pow_nonneg (show 0 ≤ 2 * |X G - M| by positivity) (2 * q)]
      calc ∫ G, (X G) ^ (2 * q) ∂(rademacherTensorMeasure n r)
          ≤ ∫ G, ((2 * M) ^ (2 * q) + (2 * |X G - M|) ^ (2 * q))
              ∂(rademacherTensorMeasure n r) :=
            MeasureTheory.integral_mono hX_int_pow
              ((integrable_const _).add (by
                simp_rw [mul_pow]; exact hXM_int.const_mul _)) hpt
        _ = (2 * M) ^ (2 * q) + (2 : ℝ) ^ (2 * q) *
              ∫ G, |X G - M| ^ (2 * q) ∂(rademacherTensorMeasure n r) := by
            rw [MeasureTheory.integral_add (integrable_const _) (by
              simp_rw [mul_pow]; exact hXM_int.const_mul _),
              MeasureTheory.integral_const, probReal_univ, one_smul]
            congr 1; simp_rw [mul_pow]; rw [MeasureTheory.integral_const_mul]
        _ ≤ (2 * M) ^ (2 * q) + (2 : ℝ) ^ (2 * q) * (16 * L * Real.sqrt (q : ℝ)) ^ (2 * q) := by
            gcongr
        _ = (2 * M) ^ (2 * q) + (32 * L * Real.sqrt (q : ℝ)) ^ (2 * q) := by
            rw [← mul_pow]; ring_nf
    have hhalf_B : (32 * L * Real.sqrt (q : ℝ)) ^ (2 * q) ≤ (1 / 2 : ℝ) * B ^ (2 * q) := by
      have h1 : (32 * L * Real.sqrt (q : ℝ)) ^ (2 * q) ≤ (B / 2) ^ (2 * q) :=
        pow_le_pow_left₀ (by positivity) h32_le (2 * q)
      have h2 : (1 / 2 : ℝ) ^ (2 * q) ≤ 1 / 2 := by
        have : (1 / 2 : ℝ) ^ (2 * q) ≤ (1 / 2 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        simpa using this
      calc (32 * L * Real.sqrt (q : ℝ)) ^ (2 * q)
          ≤ (B / 2) ^ (2 * q) := h1
        _ = (1 / 2 : ℝ) ^ (2 * q) * B ^ (2 * q) := by
          rw [div_eq_mul_inv, mul_pow, mul_comm]; ring_nf
        _ ≤ (1 / 2 : ℝ) * B ^ (2 * q) := mul_le_mul_of_nonneg_right h2 (by positivity)
    have hpow_M : (B / 2) ^ (2 * q) ≤ (2 * M) ^ (2 * q) := by
      have h1 : (B / 2) ^ (2 * q) ≤ (1 / 2 : ℝ) * B ^ (2 * q) := by
        have h2 : (1 / 2 : ℝ) ^ (2 * q) ≤ 1 / 2 := by
          have : (1 / 2 : ℝ) ^ (2 * q) ≤ (1 / 2 : ℝ) ^ 1 :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          simpa using this
        rw [div_eq_mul_inv, mul_pow, mul_comm]
        simpa [one_div] using mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ B ^ (2 * q))
      linarith
    by_contra hlt; push Not at hlt
    have hlt2 : 2 * M < B / 2 := by linarith
    have hpow_lt : (2 * M) ^ (2 * q) < (B / 2) ^ (2 * q) :=
      pow_lt_pow_left₀ hlt2 (by positivity) (by omega)
    linarith
  have hM2_ge : c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) ≤ M / 2 := by
    dsimp only [c, B] at hB4_le_M ⊢; linarith
  have hM2_exp : (ℓ : ℝ) / 4 ≤ (M / 2) ^ 2 / (4 * L ^ 2) := by
    have h8r : 8 * (r : ℝ) * L * Real.sqrt (q : ℝ) ≤ M / 2 := by linarith
    have hsq : (8 * (r : ℝ) * L * Real.sqrt (q : ℝ)) ^ 2 ≤ (M / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h8r 2
    have hrq_ge_ℓ : (ℓ : ℝ) ≤ (r : ℝ) * (q : ℝ) := by
      have h1 : ℓ ≤ 2 * h * (ℓ / h) := by
        have hlt := Nat.lt_mul_div_succ ℓ (show 0 < h by omega)
        have hm : 1 ≤ ℓ / h := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have h2 : h * (ℓ / h + 1) ≤ 2 * h * (ℓ / h) := by
          calc h * (ℓ / h + 1) = h * (ℓ / h) + h * 1 := by ring
            _ ≤ h * (ℓ / h) + h * (ℓ / h) := Nat.add_le_add_left (Nat.mul_le_mul_left h hm) _
            _ = 2 * h * (ℓ / h) := by ring
        omega
      rw [← hr2]; exact_mod_cast h1
    have hlhs : 16 * (r : ℝ) ^ 2 * (q : ℝ) ≤ (M / 2) ^ 2 / (4 * L ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq_q : Real.sqrt (q : ℝ) ^ 2 = (q : ℝ) := Real.sq_sqrt (by positivity)
      have hrew : (8 * (r : ℝ) * L * Real.sqrt (q : ℝ)) ^ 2 =
          16 * (r : ℝ) ^ 2 * (q : ℝ) * (4 * L ^ 2) := by
        rw [mul_pow, mul_pow, mul_pow, hsq_q]; ring
      linarith
    have hr2q : (ℓ : ℝ) / 4 ≤ 16 * (r : ℝ) ^ 2 * (q : ℝ) := by
      have hrq2 : (r : ℝ) * (q : ℝ) ≤ (r : ℝ) ^ 2 * (q : ℝ) := by
        have := mul_le_mul_of_nonneg_right hr_ge1 (show (0 : ℝ) ≤ (r : ℝ) * (q : ℝ) by positivity)
        linarith
      linarith
    exact hr2q.trans hlhs
  have hlow_tail : (rademacherTensorMeasure n r).real
      {G | X G < c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)} ≤
      4 * Real.exp (-((ℓ : ℝ) / 4)) := by
    have hsub : {G : SymTensor n r |
          X G < c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)} ⊆
        {G | M / 2 ≤ |X G - M|} := by
      intro G hG
      have hlt : X G < M / 2 := lt_of_lt_of_le hG hM2_ge
      have : M / 2 ≤ M - X G := by linarith
      exact this.trans (by rw [abs_sub_comm]; exact le_abs_self _)
    calc (rademacherTensorMeasure n r).real
          {G | X G < c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)}
        ≤ (rademacherTensorMeasure n r).real {G | M / 2 ≤ |X G - M|} := measureReal_mono hsub
      _ ≤ 4 * Real.exp (-((M / 2) ^ 2) / (4 * L ^ 2)) := htal_X (M / 2) (by positivity)
      _ ≤ 4 * Real.exp (-((ℓ : ℝ) / 4)) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
          have : -((M / 2) ^ 2) / (4 * L ^ 2) = -((M / 2) ^ 2 / (4 * L ^ 2)) := by ring
          rw [this]; linarith
  have hcompl : (rademacherTensorMeasure n r).real
      {G | c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) ≤ X G} =
      1 - (rademacherTensorMeasure n r).real
        {G | X G < c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)} := by
    have hset : {G : SymTensor n r |
          c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) ≤ X G} =
        {G : SymTensor n r |
          X G < c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)}ᶜ := by
      ext G; simp [not_lt]
    rw [hset, measureReal_compl (measurableSet_lt hX_meas measurable_const), probReal_univ]
  linarith

/-- **Corollary (`main.tex:439-443, 873-881`) — Matching Spectral Norm Lower Bound for Even-`r`
Rademacher Kikuchi Matrices**:
for every even `r ≥ 4`, there exist positive constants `c_r, κ_r > 0` such that for all
`r ≤ ℓ ≤ κ_r · n`, the level-`ℓ` Kikuchi matrix `M_ℓ(G)` of an i.i.d. Rademacher tensor `G`
satisfies BOTH:
1. **High-probability lower bound**: for any `ε > 0`, for all sufficiently large `ℓ` (or `n`)
   with `r ≤ ℓ ≤ κ_r · n`,
   `P[‖M_ℓ(G)‖_{sp} ≥ c_r · (√(n · ℓ))^{r/2} · √ℓ] ≥ 1 - ε`;
2. **Expectation lower bound**: `E[‖M_ℓ(G)‖_{sp}] ≥ (c_r / 2) · (√(n · ℓ))^{r/2} · √ℓ`. -/
theorem corollary_rademacher_lower_bound {r : ℕ} (hr : Even r) (hr4 : 4 ≤ r) :
    ∃ (c κ : ℝ), 0 < c ∧ 0 < κ ∧
      (∀ {n ℓ : ℕ}, r ≤ ℓ → (ℓ : ℝ) ≤ κ * (n : ℝ) →
        (rademacherTensorMeasure n r).real
          {G | c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ) ≤
            matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≥
          1 - 4 * Real.exp (-((ℓ : ℝ) / 4))) ∧
      (∀ {n ℓ : ℕ}, r ≤ ℓ → (ℓ : ℝ) ≤ κ * (n : ℝ) → 16 ≤ ℓ →
        (c / 2) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ (r / 2) * Real.sqrt (ℓ : ℝ) ≤
          ∫ G : SymTensor n r, matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)
            ∂(rademacherTensorMeasure n r)) := by
  classical
  let h := r / 2
  obtain ⟨c₀, hc₀_pos, htrace⟩ := lem_high_trace_lower_bound hr hr4
  let K_r : ℝ := max 1 (128 * (r : ℝ) * ((2 ^ r : ℕ) : ℝ) / c₀)
  let A_r : ℝ := K_r + 4
  have hK_ge1 : (1 : ℝ) ≤ K_r := le_max_left _ _
  have hA_pos : 0 < A_r := by dsimp only [A_r]; linarith
  let κ : ℝ := min (1 / 4) (1 / (A_r ^ 2))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (by positivity)
  let c : ℝ := c₀ / 8
  have hc_pos : 0 < c := by positivity
  have hprob : ∀ {n ℓ : ℕ}, r ≤ ℓ → (ℓ : ℝ) ≤ κ * (n : ℝ) →
      (rademacherTensorMeasure n r).real
        {G | c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) ≤
          matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} ≥
        1 - 4 * Real.exp (-((ℓ : ℝ) / 4)) := fun hℓr hℓn ↦
    rademacher_lower_bound_prob hr hr4 hc₀_pos (fun h1 h2 h3 ↦ (htrace h1 h2 h3).1) hℓr hℓn
  refine ⟨c, κ, hc_pos, hκ_pos, fun hℓr hℓn ↦ hprob hℓr hℓn, fun {n ℓ} hℓr hℓn hℓ16 ↦ ?_⟩
  have h1 := hprob hℓr hℓn
  have htail : 4 * Real.exp (-((ℓ : ℝ) / 4)) ≤ 1 / 2 := by
    have hℓ4 : (4 : ℝ) ≤ (ℓ : ℝ) / 4 := by
      have : (16 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ16
      linarith
    have hexp : Real.exp (-((ℓ : ℝ) / 4)) ≤ Real.exp (-4) := Real.exp_le_exp.mpr (by linarith)
    have he4 : (8 : ℝ) ≤ Real.exp 4 := by
      have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      have h4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
      calc (8 : ℝ) ≤ 3 * 3 := by norm_num
        _ ≤ Real.exp 2 * Real.exp 2 := mul_le_mul h3 h3 (by norm_num) (Real.exp_pos _).le
        _ = Real.exp 4 := h4.symm
    have hexp_inv : Real.exp (-4) ≤ 1 / 8 := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) he4
    linarith
  have hp_half : (1 / 2 : ℝ) ≤ (rademacherTensorMeasure n r).real
      {G | c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) ≤
        matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} := by linarith
  -- By `mul_meas_ge_le_integral_of_nonneg`:
  have hmeas : Measurable (fun G : SymTensor n r ↦ matrixSpectralNorm (kikuchiMatrixEven n r ℓ G))
    := by
    refine measurable_matrixSpectralNorm_comp fun I J ↦ ?_
    simp only [kikuchiMatrixEven_apply]
    split_ifs <;> [exact continuous_apply _; exact continuous_const]
  have hint : Integrable (fun G : SymTensor n r ↦ matrixSpectralNorm (kikuchiMatrixEven n r ℓ G))
      (rademacherTensorMeasure n r) := by
    have hsupp : ∀ᵐ G ∂(rademacherTensorMeasure n r), ∀ S : SubsetIdx n r, G S = 1 ∨ G S = -1 := by
      rw [ae_all_iff]; intro S
      have h1' : ∀ᵐ y : ℝ ∂TauCeti.Probability.rademacherMeasure, y = 1 ∨ y = -1 := by
        rw [ae_iff, show {y : ℝ | ¬(y = 1 ∨ y = -1)} = ({(-1 : ℝ), 1} : Set ℝ)ᶜ by
          ext y; simp [or_comm], TauCeti.Probability.rademacherMeasure_eq]
        simp
      exact (MeasureTheory.measurePreserving_eval (fun _ : SubsetIdx n r ↦
        TauCeti.Probability.rademacherMeasure) S).quasiMeasurePreserving.ae h1'
    refine Integrable.of_bound hmeas.aestronglyMeasurable
      (Real.sqrt (r.choose h : ℝ) * (ℓ.choose h : ℝ) * Real.sqrt (n.choose r : ℝ)) ?_
    filter_upwards [hsupp] with G hG
    have h0 := kikuchiEven_spectralNorm_lipschitz (n := n) (r := r) (ℓ := ℓ) hr G 0
    have hzero : kikuchiMatrixEven n r ℓ 0 = 0 := by ext I J; simp [kikuchiMatrixEven_apply]
    rw [hzero, matrixSpectralNorm_zero, sub_zero, abs_of_nonneg (matrixSpectralNorm_nonneg _)] at h0
    rw [Real.norm_eq_abs, abs_of_nonneg (matrixSpectralNorm_nonneg _)]
    refine h0.trans ?_; gcongr
    have hsum : ∑ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = (n.choose r : ℝ) := by
      have hsq1 : ∀ S : SubsetIdx n r, (G S - (0 : SymTensor n r) S) ^ 2 = 1 := fun S ↦ by
        rcases hG S with h' | h' <;> simp [h']
      simp_rw [hsq1]
      rw [Finset.sum_const, Finset.card_univ, card_subsetIdx, nsmul_eq_mul, mul_one]
    rw [hsum]
  have hmark := MeasureTheory.mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun G ↦ matrixSpectralNorm_nonneg (kikuchiMatrixEven n r ℓ G))
    hint (c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ))
  have hpos_rhs : 0 ≤ c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) := by positivity
  calc (c / 2) * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)
      = (c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) * (1 / 2) := by ring
    _ ≤ (c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ)) *
          (rademacherTensorMeasure n r).real
            {G | c * (Real.sqrt ((n : ℝ) * (ℓ : ℝ))) ^ h * Real.sqrt (ℓ : ℝ) ≤
              matrixSpectralNorm (kikuchiMatrixEven n r ℓ G)} :=
        mul_le_mul_of_nonneg_left hp_half hpos_rhs
    _ ≤ ∫ G, matrixSpectralNorm (kikuchiMatrixEven n r ℓ G) ∂(rademacherTensorMeasure n r) :=
        hmark

end MatchingLowerBound

end Papers.arxiv_2510_03061
