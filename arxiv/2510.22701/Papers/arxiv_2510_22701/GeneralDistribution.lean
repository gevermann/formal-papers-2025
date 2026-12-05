module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ahlberg, Maria Deijfen, Tiffany Y.
   Y. Lo, "Gaussian and non-Gaussian fluctuations in mean field stable matchings",
   arXiv:2510.22701v2, https://arxiv.org/abs/2510.22701. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.QuantileCoupling
public import Papers.arxiv_2510_22701.StableMatching

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import PaperLib.Statistics.Dependence.Correlation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Papers.arxiv_2510_22701.CouplingConcentration
import Papers.arxiv_2510_22701.CouplingMomentBounds
import Papers.arxiv_2510_22701.IncompleteBeta
import Papers.arxiv_2510_22701.WeibullLimitTheorems
import Papers.arxiv_2510_22701.WeibullTailVariance
import Papers.arxiv_2510_22701.WeibullTypicalMoments
import Papers.arxiv_2510_22701.WeibullVariance

/-!
# General Edge-Cost Distribution: Mean, LLN, Variance, and CLT

Transfer of the Weibull$(d)$ mean, law of large numbers, variance asymptotics, and central limit
theorem to general non-negative probability densities $\rho$ via the quantile coupling from
Section 6 of `arXiv:2510.22701v2`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_22701.tendsto_integral_abs_sub_coupledTotalCost_div`,
  `Papers.arxiv_2510_22701.tendsto_integral_totalMatchingCost_density`,
  `Papers.arxiv_2510_22701.tendstoInProb_totalMatchingCost_density`: Theorem 1.2.
* `Papers.arxiv_2510_22701.tendsto_integral_abs_sub_coupledTotalCost_clt_div`,
  `Papers.arxiv_2510_22701.tendsto_variance_sub_coupledTotalCost_div`,
  `Papers.arxiv_2510_22701.tendsto_abs_variance_sub_coupledTotalCost_div`:
  Lemma 6.2.
* `Papers.arxiv_2510_22701.tendsto_variance_totalMatchingCost_density_div`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_totalMatchingCost_density`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_totalMatchingCost_density_gaussianReal`:
  Theorem 1.3.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 1 (Theorems 1.2–1.3: `\label{TCg}`) and Section 6 (`\label{Sgen}`, lines 1155–1245:
`\label{CC}`, Lemma 6.2 `\label{Ltran}`).
-/

public section

open Asymptotics Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Auxiliary Harmonic, Tail-Cutoff, and Moment Helpers -/

private lemma sum_Icc_one_rpow_neg_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-q) ≤ (1 / (1 - q)) * (m : ℝ) ^ (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  induction m with
  | zero => simp [Real.zero_rpow h1q.ne']
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using (le_div_iff₀ h1q).mpr (by linarith : 1 * (1 - q) ≤ 1)
    · rw [Finset.sum_Icc_succ_top (by omega)]
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ ↦ u ^ (1 - q)) _
        (by exact_mod_cast Nat.lt_succ_self m : (m : ℝ) < ((m + 1 : ℕ) : ℝ))
        (fun x hx ↦ (Real.continuousAt_rpow_const x (1 - q)
          (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')).continuousWithinAt)
        (fun x hx ↦ Real.hasDerivAt_rpow_const (Or.inl (lt_trans hm_pos hx.1).ne'))
      rw [show ((m + 1 : ℕ) : ℝ) - (m : ℝ) = 1 by push_cast; ring, div_one,
        show 1 - q - 1 = -q by ring] at hslope
      have hstep : ((m + 1 : ℕ) : ℝ) ^ (-q) ≤
          (1 / (1 - q)) * (((m + 1 : ℕ) : ℝ) ^ (1 - q) - (m : ℝ) ^ (1 - q)) :=
        (Real.rpow_le_rpow_of_nonpos (lt_trans hm_pos hc.1) hc.2.le
          (neg_nonpos.mpr hq0.le)).trans_eq (by rw [← hslope]; field_simp [h1q.ne'])
      linarith

private lemma sum_Icc_bulk_div_rpow_le {θ q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hqθ : q ≤ θ)
    {n κ : ℕ} (hκ : 1 ≤ κ) :
    ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ), (1 : ℝ) / ((n - k : ℕ) : ℝ) ^ θ ≤
      (1 / (1 - q)) * (n : ℝ) ^ (1 - q) := by
  have h1q : 0 < 1 - q := sub_pos.mpr hq1; rw [bulkCutoff_def]
  rcases lt_or_ge (n - κ) 1 with hlt | hge
  · rw [Finset.Icc_eq_empty_of_lt hlt, Finset.sum_empty]; positivity
  · have h1 : ∑ k ∈ Finset.Icc 1 (n - κ), (1 : ℝ) / ((n - k : ℕ) : ℝ) ^ θ ≤
        ∑ k ∈ Finset.Icc 1 (n - κ), ((n - k : ℕ) : ℝ) ^ (-q) :=
      Finset.sum_le_sum fun k hk ↦ by
        rw [Finset.mem_Icc] at hk
        have hnk1 : (1 : ℝ) ≤ ((n - k : ℕ) : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr (by omega)
        rw [one_div, ← Real.rpow_neg (by linarith)]
        exact Real.rpow_le_rpow_of_exponent_le hnk1 (neg_le_neg hqθ)
    have h2 : ∑ k ∈ Finset.Icc 1 (n - κ), ((n - k : ℕ) : ℝ) ^ (-q) =
        ∑ j ∈ Finset.Icc κ (n - 1), (j : ℝ) ^ (-q) :=
      Finset.sum_bij (fun k _ ↦ n - k)
        (fun _ hk ↦ Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hk; omega))
        (fun _ h₁ _ h₂ _ ↦ by rw [Finset.mem_Icc] at h₁ h₂; omega)
        (fun j hj ↦ ⟨n - j, Finset.mem_Icc.mpr (by rw [Finset.mem_Icc] at hj; omega),
          by rw [Finset.mem_Icc] at hj; omega⟩) fun _ _ ↦ rfl
    exact (h1.trans_eq h2).trans ((Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc hκ (Nat.sub_le n 1))
      fun j _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg j) _).trans (sum_Icc_one_rpow_neg_le hq0 hq1 n))

private noncomputable def tailLevel (e : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ e * (max 1 (kappaCoupling n : ℝ)) ^ (-2 : ℝ)

private lemma tailLevel_pos (e : ℝ) (n : ℕ) : 0 < tailLevel e n :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) e)
    (Real.rpow_pos_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (-2 : ℝ))

private lemma tendsto_rpow_div_tailLevel {e r : ℝ} (hr : 0 < r) (he : 2 / r < e) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((2 : ℝ) / r) / tailLevel e n) atTop (𝓝 0) := by
  have he_pos : 0 < e := lt_trans (div_pos two_pos hr) he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_def, mul_zero] using (((isLittleO_log_rpow_rpow_atTop (14 : ℝ)
      (sub_pos.mpr he)).tendsto_div_nhds_zero).comp tendsto_natCast_atTop_atTop).const_mul (4 : ℝ))
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _) (tailLevel_pos e n).le) ?_
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hn1 hlog1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hlog7 : (1 : ℝ) ≤ (Real.log (n : ℝ)) ^ 7 := by
    simpa using pow_le_pow_left₀ zero_le_one hlog1 7
  have hmax_pos : (0 : ℝ) < max 1 (kappaCoupling n : ℝ) := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hmax_le : max (1 : ℝ) (kappaCoupling n : ℝ) ≤ 2 * (Real.log (n : ℝ)) ^ 7 :=
    max_le (by linarith) (by
      rw [kappaCoupling_def]
      linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (Real.log (n : ℝ)) ^ 7)])
  have hmax_sq : (max (1 : ℝ) (kappaCoupling n : ℝ)) ^ (2 : ℝ) ≤
      4 * (Real.log (n : ℝ)) ^ (14 : ℝ) :=
    (Real.rpow_le_rpow hmax_pos.le hmax_le (by norm_num)).trans_eq (by
      rw [Real.rpow_two, mul_pow, ← pow_mul, ← Real.rpow_natCast]; norm_num)
  have hn_le : (n : ℝ) ^ e ≤ ((n : ℝ) + 1) ^ e :=
    Real.rpow_le_rpow hn_pos.le (by linarith) he_pos.le
  calc (n : ℝ) ^ ((2 : ℝ) / r) / tailLevel e n
      = ((n : ℝ) ^ ((2 : ℝ) / r) / ((n : ℝ) + 1) ^ e) *
          (max (1 : ℝ) (kappaCoupling n : ℝ)) ^ (2 : ℝ) := by
        dsimp [tailLevel]; rw [Real.rpow_neg hmax_pos.le, div_mul_eq_div_div, div_inv_eq_mul]
    _ ≤ ((n : ℝ) ^ ((2 : ℝ) / r) / (n : ℝ) ^ e) * (4 * (Real.log (n : ℝ)) ^ (14 : ℝ)) := by gcongr
    _ = 4 * ((Real.log (n : ℝ)) ^ (14 : ℝ) / (n : ℝ) ^ (e - 2 / r)) := by
        rw [Real.rpow_sub hn_pos]; field_simp [(Real.rpow_pos_of_pos hn_pos _).ne']

private lemma tendsto_const_mul_kappa_tailLevel_div {e : ℝ} (he : 0 ≤ e) (C : ℝ) :
    Tendsto (fun n : ℕ ↦ C * ((kappaCoupling n : ℝ) * tailLevel e n / (n : ℝ) ^ e))
      atTop (𝓝 0) := by
  suffices h : Tendsto (fun n : ℕ ↦ (kappaCoupling n : ℝ) * tailLevel e n / (n : ℝ) ^ e)
      atTop (𝓝 0) by simpa only [mul_zero] using h.const_mul C
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [mul_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp tendsto_kappaCoupling_atTop)).const_mul ((2 : ℝ) ^ e))
    (Filter.Eventually.of_forall fun n ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (tailLevel_pos e n).le) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_kappaCoupling_atTop.eventually_ge_atTop 1] with
    n hn1 hκ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hκ_ge1 : (1 : ℝ) ≤ (kappaCoupling n : ℝ) := (Nat.one_le_cast (α := ℝ)).mpr hκ1
  have hκ_pos : (0 : ℝ) < (kappaCoupling n : ℝ) := by linarith
  have hn1_le : ((n : ℝ) + 1) ^ e ≤ (2 : ℝ) ^ e * (n : ℝ) ^ e :=
    (Real.rpow_le_rpow (by positivity)
      (by linarith [(Nat.one_le_cast (α := ℝ)).mpr hn1]) he).trans_eq
      (Real.mul_rpow (by norm_num) hn_pos.le)
  dsimp [tailLevel]; rw [max_eq_right hκ_ge1, show (kappaCoupling n : ℝ) * (((n : ℝ) + 1) ^ e *
      (kappaCoupling n : ℝ) ^ (-2 : ℝ)) = ((n : ℝ) + 1) ^ e * (kappaCoupling n : ℝ)⁻¹ by
      rw [Real.rpow_neg hκ_pos.le, Real.rpow_two]; field_simp [hκ_pos.ne']]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn1_le (by positivity))
    (Real.rpow_nonneg hn_pos.le _)).trans_eq (by field_simp [(Real.rpow_pos_of_pos hn_pos e).ne'])

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] (s : Finset ι)
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ u, (∑ i ∈ s, f i u) ∂μ = ∑ i ∈ s, ∫ u, f i u ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s _ ih =>
    simp_rw [Finset.sum_cons]
    rw [integral_add (hf a (Finset.mem_cons_self a s))
      (integrable_finsetSum s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

private lemma sum_Icc_split (f : ℕ → ℝ) (n κ : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, f k =
      ∑ k ∈ Finset.Icc 1 (bulkCutoff n κ), f k +
        ∑ k ∈ Finset.Icc (bulkCutoff n κ + 1) n, f k := by
  rw [bulkCutoff_def]
  rcases Nat.eq_zero_or_pos (n - κ) with h0 | hpos
  · rw [h0, Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty, zero_add]
  · rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
        rw [Finset.mem_Icc] at h1 h2; omega)]
    congr 1; ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega

private lemma sum_tail_const_le {f : ℕ → ℝ} {n κ : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ k ∈ Finset.Icc (bulkCutoff n κ + 1) n, f k ≤ B) :
    ∑ k ∈ Finset.Icc (bulkCutoff n κ + 1) n, f k ≤ (κ : ℝ) * B := by
  refine (Finset.sum_le_sum hf).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, bulkCutoff_def, Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : n + 1 - (n - κ + 1) ≤ κ)) hB

private lemma memLp_two_weibullCoupledTotalCost {d : ℝ} (hd : 0 < d) (n : ℕ) :
    MemLp (weibullCoupledTotalCost d (n := n)) 2 (quantileCouplingMeasure n) :=
  (identDistrib_weibullCoupledTotalCost_expResample hd n).memLp_iff.mpr
    (memLp_finsetSum _ fun k _ ↦ memLp_weibullMatchedCost hd n k 2 (by simp))

private lemma coupledTotalCost_sub_eq_sum (ρ : ℝ → ℝ) (d : ℝ) {n : ℕ} (u : Fin n × Fin n → ℝ) :
    weibullCoupledTotalCost d u - densityCoupledTotalCost ρ u =
      ∑ k ∈ Finset.Icc 1 n, (weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u) := by
  rw [weibullCoupledTotalCost_def, densityCoupledTotalCost_def, totalMatchingCost_def,
    totalMatchingCost_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [weibullCoupledSortedCost_def, densityCoupledSortedCost_def]

private lemma integrable_abs_sub_coupledTotalCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d r : ℝ} (hd : 0 < d) (hr : 1 < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n : ℕ) :
    Integrable (fun u ↦ |weibullCoupledTotalCost d u - densityCoupledTotalCost ρ u|)
      (quantileCouplingMeasure n) :=
  (((memLp_two_weibullCoupledTotalCost hd n).integrable one_le_two).sub
    (integrable_densityCoupledTotalCost hρ hr hmom n)).abs

private lemma integral_abs_sub_coupledTotalCost_le_split {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d r : ℝ} (hd : 0 < d) (hr : 1 < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) (n κ : ℕ) :
    ∫ u, |weibullCoupledTotalCost d u - densityCoupledTotalCost ρ u| ∂quantileCouplingMeasure n ≤
      (∑ k ∈ Finset.Icc 1 (bulkCutoff n κ),
        ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u|
          ∂quantileCouplingMeasure n) +
      (∑ k ∈ Finset.Icc (bulkCutoff n κ + 1) n,
        ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u|
          ∂quantileCouplingMeasure n) := by
  have hint_k : ∀ k : ℕ, Integrable
      (fun u ↦ |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u|)
      (quantileCouplingMeasure n) := fun k ↦
    (integrable_sub_coupledSortedCost_rpow hρ hd one_pos hr hmom n k).congr
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_one _)
  rw [← sum_Icc_split _ n κ, ← integral_finset_sum_fun _ fun k _ ↦ hint_k k]
  exact integral_mono (integrable_abs_sub_coupledTotalCost hρ hd hr hmom n)
    (integrable_finsetSum _ fun k _ ↦ hint_k k) fun u ↦ by
      rw [coupledTotalCost_sub_eq_sum]; exact Finset.abs_sum_le_sum_abs _ _

private lemma measureReal_ge_le_integral_div {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : 0 ≤ᵐ[μ] f) (hfi : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε ≤ f ω} ≤ (∫ ω, f ω ∂μ) / ε := by
  rw [le_div_iff₀ hε, Measure.real, mul_comm]; exact mul_meas_ge_le_integral_of_nonneg hf hfi ε

private lemma measureReal_ge_eq_of_identDistrib {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁]
    [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} {X : Ω₁ → ℝ} {Y : Ω₂ → ℝ}
    (hid : IdentDistrib X Y μ₁ μ₂) {g : ℝ → ℝ} (hg : Measurable g) (ε : ℝ) :
    μ₁.real {ω | ε ≤ g (X ω)} = μ₂.real {ω | ε ≤ g (Y ω)} := by
  have hid' := hid.comp hg
  have heq : μ₁ {ω | ε ≤ g (X ω)} = μ₂ {ω | ε ≤ g (Y ω)} := by
    change μ₁ ((g ∘ X) ⁻¹' Ici ε) = μ₂ ((g ∘ Y) ⁻¹' Ici ε)
    rw [← Measure.map_apply₀ hid'.aemeasurable_fst measurableSet_Ici.nullMeasurableSet,
      ← Measure.map_apply₀ hid'.aemeasurable_snd measurableSet_Ici.nullMeasurableSet, hid'.map_eq]
  simp only [Measure.real, heq]

private lemma integral_mul_le_sqrt_mul_sqrt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : MemLp a 2 μ) (hb : MemLp b 2 μ) :
    ∫ u, a u * b u ∂μ ≤ Real.sqrt (∫ u, (a u) ^ 2 ∂μ) * Real.sqrt (∫ u, (b u) ^ 2 ∂μ) := by
  have ha2 : Integrable (fun u ↦ (a u) ^ 2) μ := ha.integrable_sq
  have hb2 : Integrable (fun u ↦ (b u) ^ 2) μ := hb.integrable_sq
  have hab : Integrable (fun u ↦ a u * b u) μ := ha.integrable_mul hb
  have hquad : ∀ t : ℝ, 0 ≤ (∫ u, (a u) ^ 2 ∂μ) * (t * t) +
      (-2 * ∫ u, a u * b u ∂μ) * t + ∫ u, (b u) ^ 2 ∂μ := fun t ↦ by
    have h1 : Integrable (fun u ↦ t ^ 2 * (a u) ^ 2 - 2 * t * (a u * b u)) μ :=
      (ha2.const_mul _).sub (hab.const_mul _)
    have h0 : (0 : ℝ) ≤ ∫ u, (t ^ 2 * (a u) ^ 2 - 2 * t * (a u * b u) + (b u) ^ 2) ∂μ :=
      integral_nonneg fun u ↦ by dsimp only [Pi.zero_apply]; nlinarith [sq_nonneg (t * a u - b u)]
    rw [integral_add h1 hb2, integral_sub (ha2.const_mul _) (hab.const_mul _),
      integral_const_mul, integral_const_mul] at h0; linarith
  have hdisc := discrim_le_zero hquad; rw [discrim] at hdisc
  rw [← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (by linarith)

private lemma integral_sq_sum_le_sq_sum_sqrt {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ k ∈ s, MemLp (f k) 2 μ) :
    ∫ u, (∑ k ∈ s, f k u) ^ 2 ∂μ ≤ (∑ k ∈ s, Real.sqrt (∫ u, (f k u) ^ 2 ∂μ)) ^ 2 := by
  have hprod : ∀ j ∈ s, ∀ k ∈ s, Integrable (fun u ↦ f j u * f k u) μ := fun j hj k hk ↦
    (hf j hj).integrable_mul (hf k hk)
  have hsq : ∀ u, (∑ k ∈ s, f k u) ^ 2 = ∑ j ∈ s, ∑ k ∈ s, f j u * f k u := fun _ ↦ by
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hsq]; rw [sq, Finset.sum_mul_sum,
    integral_finset_sum_fun s fun j hj ↦ integrable_finsetSum s fun k hk ↦ hprod j hj k hk]
  exact Finset.sum_le_sum fun j hj ↦ by
    rw [integral_finset_sum_fun s fun k hk ↦ hprod j hj k hk]
    exact Finset.sum_le_sum fun k hk ↦ integral_mul_le_sqrt_mul_sqrt (hf j hj) (hf k hk)

/-! ### Theorem 1.2: Mean and Law of Large Numbers for General Densities -/

/-- Coupling $L_1$ convergence: under `IsNonnegProbDensity ρ`, `HasPseudoDim ρ d`
with $d > 1$, and finite $r$-th moment for $r > 2d / (d - 1)$,
$n^{-(1 - 1/d)} \mathbb{E}|C_{n,n}^{\mathrm{Wei}} - C_{n,n}^\rho| \to 0$. -/
theorem tendsto_integral_abs_sub_coupledTotalCost_div {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d r : ℝ} (hpd : HasPseudoDim ρ d) (hd : 1 < d) (hr : 2 * d / (d - 1) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦
        (∫ u, |weibullCoupledTotalCost d u - densityCoupledTotalCost ρ u|
          ∂quantileCouplingMeasure n) / (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 0) := by
  have hd0 : 0 < d := zero_lt_one.trans hd; have hd1 : 0 < d - 1 := sub_pos.mpr hd
  have hr2 : 2 < r := ((lt_div_iff₀ hd1).mpr (by linarith)).trans hr
  have hr1 : 1 < r := by linarith
  have h1d_pos : 0 < 1 - 1 / d := by linarith [(div_lt_one hd0).mpr hd]
  have h2r_lt : 2 / r < 1 - 1 / d := by
    have hmul : 2 * d < r * (d - 1) := (div_lt_iff₀ hd1).mp hr
    rw [show 1 - 1 / d = (d - 1) / d by field_simp [hd0.ne'],
      div_lt_div_iff₀ (by linarith) hd0]; linarith
  obtain ⟨ε, hε_tend, hbulk⟩ := integral_sub_coupledSortedCost_rpow_bulk_le hρ hpd one_pos
    (by linarith : (1 : ℝ) < r / 2) hmom
  obtain ⟨C, hC, htail⟩ := integral_sub_coupledSortedCost_rpow_tail_le hρ one_pos hd hr1 hmom
    (tailLevel_pos (1 - 1 / d)) (tendsto_rpow_div_tailLevel (by linarith) h2r_lt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [max_self, zero_div, add_zero] using
      ((((tendsto_const_nhds (x := (0 : ℝ))).max hε_tend).div_const (1 - 1 / d)).add
        (tendsto_const_mul_kappa_tailLevel_div h1d_pos.le C)))
    (Filter.Eventually.of_forall fun n ↦ div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_kappaCoupling_atTop.eventually_ge_atTop 1,
    hbulk, htail] with n hn1 hκ1 hbulk_n htail_n
  have hn_pow_pos : 0 < (n : ℝ) ^ (1 - 1 / d) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  have hR1 : ∑ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u|
          ∂quantileCouplingMeasure n ≤
      max 0 (ε n) * ((1 / (1 - 1 / d)) * (n : ℝ) ^ (1 - 1 / d)) := by
    have hstep := Finset.sum_le_sum (s := Finset.Icc 1 (bulkCutoff n (kappaCoupling n)))
      fun k hk ↦ by
        have h1 := (hbulk_n k hk).1; simp only [Real.rpow_one] at h1
        exact h1.trans ((div_le_div_of_nonneg_right (le_max_right 0 (ε n))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_eq (mul_one_div _ _).symm)
    rw [← Finset.mul_sum] at hstep
    exact hstep.trans (mul_le_mul_of_nonneg_left (sum_Icc_bulk_div_rpow_le (one_div_pos.mpr hd0)
      ((div_lt_one hd0).mpr hd) le_rfl hκ1) (le_max_left _ _))
  have hR2 := sum_tail_const_le (mul_nonneg hC.le (tailLevel_pos (1 - 1 / d) n).le)
    fun k hk ↦ by simpa only [Real.rpow_one] using (htail_n k hk).1
  refine (div_le_div_of_nonneg_right ((integral_abs_sub_coupledTotalCost_le_split hρ hd0 hr1 hmom n
    (kappaCoupling n)).trans (add_le_add hR1 hR2)) hn_pow_pos.le).trans_eq ?_
  rw [add_div]; congr 1
  · field_simp [hn_pow_pos.ne', h1d_pos.ne']
  · ring

/-- **Theorem 1.2** (`\label{TCg}`, equation `\label{ecg}`): under `IsNonnegProbDensity ρ`,
`HasPseudoDim ρ d` with $d > 1$, and finite $r$-th moment for $r > 2d / (d - 1)$,
$n^{-(1 - 1/d)} \mathbb{E}[C_{n,n}^\rho] \to \frac{\pi}{d \sin(\pi / d)}$. -/
theorem tendsto_integral_totalMatchingCost_density {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d r : ℝ} (hpd : HasPseudoDim ρ d) (hd : 1 < d) (hr : 2 * d / (d - 1) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦
        (∫ ω, totalMatchingCost ω ∂bipartiteCostMeasure (costMeasure ρ) n) /
          (n : ℝ) ^ (1 - 1 / d))
      atTop (𝓝 (Real.pi / (d * Real.sin (Real.pi / d)))) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hr1 : 1 < r := by
    linarith [(lt_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith : 2 * (d - 1) < 2 * d)]
  have hdiff : Tendsto (fun n : ℕ ↦
      (∫ ω, totalMatchingCost ω ∂bipartiteCostMeasure (costMeasure ρ) n) / (n : ℝ) ^ (1 - 1 / d) -
        (∫ ω, totalMatchingCost ω
          ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n) /
          (n : ℝ) ^ (1 - 1 / d)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (tendsto_integral_abs_sub_coupledTotalCost_div hρ hpd hd hr hmom)
    rw [Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      ← (identDistrib_densityCoupledTotalCost hρ n).integral_eq,
      ← (identDistrib_weibullCoupledTotalCost hd0 n).integral_eq, abs_sub_comm,
      ← integral_sub ((memLp_two_weibullCoupledTotalCost hd0 n).integrable one_le_two)
        (integrable_densityCoupledTotalCost hρ hr1 hmom n)]
    exact div_le_div_of_nonneg_right abs_integral_le_integral_abs
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  simpa using hdiff.add (tendsto_integral_totalMatchingCost_weibull hd)

/-- **Theorem 1.2** (`\label{TCg}`, equation `\label{cp}`): under `IsNonnegProbDensity ρ`,
`HasPseudoDim ρ d` with $d > 1$, and finite $r$-th moment for $r > 2d / (d - 1)$,
$C_{n,n}^\rho / n^{1 - 1/d} \stackrel{\mathbb{P}}{\to} \frac{\pi}{d \sin(\pi / d)}$. -/
theorem tendstoInProb_totalMatchingCost_density {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d r : ℝ} (hpd : HasPseudoDim ρ d) (hd : 1 < d) (hr : 2 * d / (d - 1) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    ∀ ε > 0, Tendsto (fun n : ℕ ↦
      (bipartiteCostMeasure (costMeasure ρ) n).real {ω | ε ≤
        |totalMatchingCost ω / (n : ℝ) ^ (1 - 1 / d) -
          Real.pi / (d * Real.sin (Real.pi / d))|}) atTop (𝓝 0) := by
  have hd0 : 0 < d := zero_lt_one.trans hd
  have hr1 : 1 < r := by
    linarith [(lt_div_iff₀ (sub_pos.mpr hd)).mpr (by linarith : 2 * (d - 1) < 2 * d)]
  intro ε hε; have hε2 : 0 < ε / 2 := half_pos hε
  let c : ℝ := Real.pi / (d * Real.sin (Real.pi / d))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_div, add_zero] using
      ((tendstoInProb_totalMatchingCost_weibull hd (ε / 2) hε2).add
        ((tendsto_integral_abs_sub_coupledTotalCost_div hρ hpd hd hr hmom).div_const (ε / 2))))
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have ha : 0 < (n : ℝ) ^ (1 - 1 / d) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  let g : ℝ → ℝ := fun x ↦ |x / (n : ℝ) ^ (1 - 1 / d) - c|
  have hg : Measurable g := ((measurable_id.div_const _).sub measurable_const).norm
  rw [← measureReal_ge_eq_of_identDistrib (identDistrib_densityCoupledTotalCost hρ n) hg ε,
    ← measureReal_ge_eq_of_identDistrib (identDistrib_weibullCoupledTotalCost hd0 n) hg (ε / 2)]
  have hsub : {u : Fin n × Fin n → ℝ | ε ≤ g (densityCoupledTotalCost ρ u)} ⊆
      {u | ε / 2 ≤ g (weibullCoupledTotalCost d u)} ∪
        {u | (ε / 2) * (n : ℝ) ^ (1 - 1 / d) ≤
          |weibullCoupledTotalCost d u - densityCoupledTotalCost ρ u|} := by
    intro u hu; simp only [mem_ofPred_eq, mem_union, g] at hu ⊢; by_contra! hboth
    have h1 := abs_sub_le (densityCoupledTotalCost ρ u / (n : ℝ) ^ (1 - 1 / d))
      (weibullCoupledTotalCost d u / (n : ℝ) ^ (1 - 1 / d)) c
    rw [← sub_div, abs_div, abs_of_pos ha,
      abs_sub_comm (densityCoupledTotalCost ρ u) (weibullCoupledTotalCost d u)] at h1
    linarith [(div_lt_iff₀ ha).mpr hboth.2]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add_right
    ((measureReal_ge_le_integral_div (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_abs_sub_coupledTotalCost hρ hd0 hr1 hmom n) (mul_pos hε2 ha)).trans_eq
      (by rw [mul_comm (ε / 2), ← div_div])) _)

/-! ### Lemma 6.2: Coupling $L_1$ and Variance Transfer -/

private lemma clt_param_bounds {d ζ r : ℝ} (hd : 2 < d) (hζ : d / 2 < ζ)
    (hr : 4 * d / (d - 2) < r) :
    0 < d ∧ 0 < ζ ∧ 4 < r ∧ 0 < 1 / 2 - 1 / d ∧ 2 / r < 1 / 2 - 1 / d := by
  have hd0 : 0 < d := by linarith
  have hd2 : 0 < d - 2 := sub_pos.mpr hd
  have hr4 : 4 < r := ((lt_div_iff₀ hd2).mpr (by linarith)).trans hr
  have h2r : 2 / r < 1 / 2 - 1 / d := by
    have hmul : 4 * d < r * (d - 2) := (div_lt_iff₀ hd2).mp hr
    rw [show 1 / 2 - 1 / d = (d - 2) / (2 * d) by field_simp [hd0.ne'],
      div_lt_div_iff₀ (by linarith) (by positivity)]; linarith
  exact ⟨hd0, by linarith, hr4, by linarith [one_div_lt_one_div_of_lt two_pos hd], h2r⟩

private lemma tendsto_bulk_rate_sum_div {d ζ : ℝ} (hd : 2 < d) (hζ : d / 2 < ζ) {C : ℝ}
    (hC : 0 ≤ C) :
    Tendsto (fun n : ℕ ↦
        (∑ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
          C / ((n - k : ℕ) : ℝ) ^ (1 / d + min 1 (ζ / d))) / (n : ℝ) ^ (1 / 2 - 1 / d))
      atTop (𝓝 0) := by
  have hd0 : 0 < d := by linarith
  let θ : ℝ := 1 / d + min 1 (ζ / d); let q : ℝ := (1 / 2 + 1 / d + min 1 θ) / 2
  have h1d_lt : 1 / d < 1 / 2 := one_div_lt_one_div_of_lt two_pos hd
  have hhalf_lt : (1 : ℝ) / 2 < ζ / d := (lt_div_iff₀ hd0).mpr (by linarith)
  have hminθ : 1 / 2 + 1 / d < min 1 θ :=
    lt_min (by linarith) (by dsimp [θ]; linarith [lt_min (by norm_num : (1 : ℝ) / 2 < 1) hhalf_lt])
  have hq0 : 0 < q := by dsimp [q]; linarith [one_div_pos.mpr hd0]
  have hq1 : q < 1 := lt_of_lt_of_le (by dsimp [q]; linarith) (min_le_left 1 θ)
  have hqθ : q ≤ θ := (lt_of_lt_of_le (by dsimp [q]; linarith) (min_le_right 1 θ)).le
  have hexp : 0 < (1 / 2 - 1 / d) - (1 - q) := by dsimp [q]; linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_def, mul_zero] using ((tendsto_rpow_neg_atTop hexp).comp
      tendsto_natCast_atTop_atTop).const_mul (C / (1 - q)))
    (Filter.Eventually.of_forall fun n ↦ div_nonneg (Finset.sum_nonneg fun _ _ ↦
      div_nonneg hC (Real.rpow_nonneg (Nat.cast_nonneg _) _))
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_ge_atTop 1, tendsto_kappaCoupling_atTop.eventually_ge_atTop 1] with
    n hn1 hκ1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hsum : ∑ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)), C / ((n - k : ℕ) : ℝ) ^ θ ≤
      C * ((1 / (1 - q)) * (n : ℝ) ^ (1 - q)) := by
    rw [show ∑ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)), C / ((n - k : ℕ) : ℝ) ^ θ =
        C * ∑ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
          (1 : ℝ) / ((n - k : ℕ) : ℝ) ^ θ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ (mul_one_div _ _).symm]
    exact mul_le_mul_of_nonneg_left (sum_Icc_bulk_div_rpow_le hq0 hq1 hqθ hκ1) hC
  refine (div_le_div_of_nonneg_right hsum (Real.rpow_pos_of_pos hn_pos _).le).trans_eq ?_
  rw [show C * ((1 / (1 - q)) * (n : ℝ) ^ (1 - q)) / (n : ℝ) ^ (1 / 2 - 1 / d) =
      (C / (1 - q)) * ((n : ℝ) ^ (1 - q) / (n : ℝ) ^ (1 / 2 - 1 / d)) by ring,
    ← Real.rpow_sub hn_pos]; congr 2; ring

/-- **Lemma 6.2**, equation `\label{ecc}`: under the hypotheses of Theorem 1.3 ($d > 2$,
$\zeta > d / 2$, `HasCdfRate ρ d ζ`, $r > 4d / (d - 2)$),
$n^{-(1/2 - 1/d)} \mathbb{E}|C_{n,n}^{\mathrm{Wei}} - C_{n,n}^\rho| \to 0$. -/
theorem tendsto_integral_abs_sub_coupledTotalCost_clt_div {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {d ζ r : ℝ} (hd : 2 < d) (hζ : d / 2 < ζ)
    (hcdf : HasCdfRate ρ d ζ) (hr : 4 * d / (d - 2) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦
        (∫ u, |weibullCoupledTotalCost d u - densityCoupledTotalCost ρ u|
          ∂quantileCouplingMeasure n) / (n : ℝ) ^ (1 / 2 - 1 / d))
      atTop (𝓝 0) := by
  obtain ⟨hd0, hζ0, hr4, he_pos, h2r_lt⟩ := clt_param_bounds hd hζ hr
  obtain ⟨Cb, hCb, hbulk⟩ :=
    integral_sub_coupledSortedCost_rpow_bulk_rate_le_of_hasCdfRate hρ hd0 hζ0 hcdf one_pos
      (by linarith : (1 : ℝ) < r / 2) hmom
  obtain ⟨Ct, hCt, htail⟩ := integral_sub_coupledSortedCost_rpow_tail_le hρ one_pos
    (by linarith : (1 : ℝ) < d) (by linarith : (1 : ℝ) < r) hmom (tailLevel_pos (1 / 2 - 1 / d))
    (tendsto_rpow_div_tailLevel (by linarith) h2r_lt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero] using ((tendsto_bulk_rate_sum_div hd hζ hCb.le).add
      (tendsto_const_mul_kappa_tailLevel_div he_pos.le Ct)))
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (integral_nonneg fun _ ↦ abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_ge_atTop 1, hbulk, htail] with n hn1 hbulk_n htail_n
  have hR1 := Finset.sum_le_sum (s := Finset.Icc 1 (bulkCutoff n (kappaCoupling n))) fun k hk ↦ by
    simpa only [Real.rpow_one, one_mul] using hbulk_n k hk
  have hR2 := sum_tail_const_le (mul_nonneg hCt.le (tailLevel_pos (1 / 2 - 1 / d) n).le)
    fun k hk ↦ by simpa only [Real.rpow_one] using (htail_n k hk).1
  refine (div_le_div_of_nonneg_right ((integral_abs_sub_coupledTotalCost_le_split hρ hd0
    (by linarith) hmom n (kappaCoupling n)).trans (add_le_add hR1 hR2))
    (Real.rpow_nonneg (Nat.cast_nonneg n) _)).trans_eq (by rw [add_div]; ring)

/-- **Lemma 6.2**, equation `\label{vcc0}`: under the hypotheses of Theorem 1.3 ($d > 2$,
$\zeta > d / 2$, `HasCdfRate ρ d ζ`, $r > 4d / (d - 2)$),
$n^{-(1 - 2/d)} \mathrm{Var}(C_{n,n}^{\mathrm{Wei}} - C_{n,n}^\rho) \to 0$. -/
theorem tendsto_variance_sub_coupledTotalCost_div {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d ζ r : ℝ} (hd : 2 < d) (hζ : d / 2 < ζ) (hcdf : HasCdfRate ρ d ζ)
    (hr : 4 * d / (d - 2) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦
        Var[weibullCoupledTotalCost d (n := n) - densityCoupledTotalCost ρ (n := n);
          quantileCouplingMeasure n] / (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 0) := by
  obtain ⟨hd0, hζ0, hr4, he_pos, h2r_lt⟩ := clt_param_bounds hd hζ hr
  have hr2 : 2 < r := by linarith
  obtain ⟨Cb, hCb, hbulk⟩ :=
    integral_sub_coupledSortedCost_rpow_bulk_rate_le_of_hasCdfRate hρ hd0 hζ0 hcdf two_pos
      (by linarith : (2 : ℝ) < r / 2) hmom
  obtain ⟨Ct, hCt, htail⟩ := integral_sub_coupledSortedCost_rpow_tail_le hρ two_pos hd hr2 hmom
    (tailLevel_pos (1 / 2 - 1 / d)) (tendsto_rpow_div_tailLevel (by linarith) h2r_lt)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero, zero_pow two_ne_zero] using
      ((tendsto_bulk_rate_sum_div hd hζ (Real.sqrt_nonneg Cb)).add
        (tendsto_const_mul_kappa_tailLevel_div he_pos.le (Real.sqrt Ct))).pow 2)
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (variance_nonneg _ _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_ge_atTop 1, hbulk, htail] with n hn1 hbulk_n htail_n
  let μ := quantileCouplingMeasure n
  let Δ : ℕ → (Fin n × Fin n → ℝ) → ℝ := fun k u ↦
    weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hn_half_pos : 0 < (n : ℝ) ^ (1 / 2 - 1 / d) := Real.rpow_pos_of_pos hn_pos _
  have hsq_rw : ∀ k u, (Δ k u) ^ 2 = |Δ k u| ^ (2 : ℝ) := fun _ _ ↦ by rw [Real.rpow_two, sq_abs]
  have hvar_le : Var[weibullCoupledTotalCost d (n := n) - densityCoupledTotalCost ρ (n := n); μ] ≤
      (∑ k ∈ Finset.Icc 1 n, √(∫ u, (Δ k u) ^ 2 ∂μ)) ^ 2 := by
    have hv1 : Var[weibullCoupledTotalCost d (n := n) - densityCoupledTotalCost ρ (n := n); μ] ≤
        ∫ u, (weibullCoupledTotalCost d u - densityCoupledTotalCost ρ u) ^ 2 ∂μ := by
      rw [variance_eq_sub ((memLp_two_weibullCoupledTotalCost hd0 n).sub
        (memLp_two_densityCoupledTotalCost hρ hr2 hmom n))]; simp only [Pi.pow_apply, Pi.sub_apply]
      linarith [sq_nonneg (∫ u, (weibullCoupledTotalCost d u - densityCoupledTotalCost ρ u) ∂μ)]
    refine hv1.trans ?_; simp_rw [coupledTotalCost_sub_eq_sum]
    refine integral_sq_sum_le_sq_sum_sqrt (Finset.Icc 1 n) fun k _ ↦ ?_
    rw [memLp_two_iff_integrable_sq (f := Δ k) ((measurable_weibullCoupledSortedCost d k).sub
      (measurable_densityCoupledSortedCost ρ k)).aestronglyMeasurable]
    exact (integrable_sub_coupledSortedCost_rpow hρ hd0 two_pos hr2 hmom n k).congr
      (Filter.Eventually.of_forall fun _ ↦ (hsq_rw k _).symm)
  have hsum_split : ∑ k ∈ Finset.Icc 1 n, √(∫ u, (Δ k u) ^ 2 ∂μ) ≤
      (∑ k ∈ Finset.Icc 1 (bulkCutoff n (kappaCoupling n)),
        √Cb / ((n - k : ℕ) : ℝ) ^ (1 / d + min 1 (ζ / d))) +
      (kappaCoupling n : ℝ) * (√Ct * tailLevel (1 / 2 - 1 / d) n) := by
    rw [sum_Icc_split _ n (kappaCoupling n)]
    refine add_le_add (Finset.sum_le_sum fun k hk ↦ ?_)
      (sum_tail_const_le (mul_nonneg (Real.sqrt_nonneg _) (tailLevel_pos _ _).le) fun k hk ↦ ?_)
    · have hnk_nn : (0 : ℝ) ≤ ((n - k : ℕ) : ℝ) := Nat.cast_nonneg _
      simp_rw [hsq_rw]; refine (Real.sqrt_le_sqrt (hbulk_n k hk)).trans_eq ?_
      rw [Real.sqrt_div hCb.le, show ((n - k : ℕ) : ℝ) ^ (2 * (1 / d + min 1 (ζ / d))) =
          (((n - k : ℕ) : ℝ) ^ (1 / d + min 1 (ζ / d))) ^ 2 by
          rw [← Real.rpow_two, ← Real.rpow_mul hnk_nn]; congr 1; ring,
        Real.sqrt_sq (Real.rpow_nonneg hnk_nn _)]
    · simp_rw [hsq_rw]; exact (Real.sqrt_le_sqrt (htail_n k hk).1).trans_eq
        (by rw [Real.rpow_two, Real.sqrt_mul hCt.le, Real.sqrt_sq (tailLevel_pos _ _).le])
  have h1 : Var[weibullCoupledTotalCost d (n := n) - densityCoupledTotalCost ρ (n := n); μ] /
      (n : ℝ) ^ (1 - 2 / d) ≤
      ((∑ k ∈ Finset.Icc 1 n, √(∫ u, (Δ k u) ^ 2 ∂μ)) / (n : ℝ) ^ (1 / 2 - 1 / d)) ^ 2 := by
    rw [div_pow, show ((n : ℝ) ^ (1 / 2 - 1 / d)) ^ 2 = (n : ℝ) ^ (1 - 2 / d) by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring]
    exact div_le_div_of_nonneg_right hvar_le (Real.rpow_nonneg hn_pos.le _)
  exact h1.trans (pow_le_pow_left₀
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _) hn_half_pos.le)
    ((div_le_div_of_nonneg_right hsum_split hn_half_pos.le).trans_eq (by rw [add_div]; ring)) 2)

/-- **Lemma 6.2**, equation `\label{vcc}`: under the hypotheses of Theorem 1.3 ($d > 2$,
$\zeta > d / 2$, `HasCdfRate ρ d ζ`, $r > 4d / (d - 2)$),
$n^{-(1 - 2/d)} |\mathrm{Var}(C_{n,n}^{\mathrm{Wei}}) - \mathrm{Var}(C_{n,n}^\rho)| \to 0$. -/
theorem tendsto_abs_variance_sub_coupledTotalCost_div {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d ζ r : ℝ} (hd : 2 < d) (hζ : d / 2 < ζ) (hcdf : HasCdfRate ρ d ζ)
    (hr : 4 * d / (d - 2) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦
        |Var[weibullCoupledTotalCost d (n := n); quantileCouplingMeasure n] -
            Var[densityCoupledTotalCost ρ (n := n); quantileCouplingMeasure n]| /
          (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 0) := by
  obtain ⟨hd0, _, hr4, _, _⟩ := clt_param_bounds hd hζ hr
  have hvarW : Tendsto (fun n : ℕ ↦
      Var[weibullCoupledTotalCost d (n := n); quantileCouplingMeasure n] /
        (n : ℝ) ^ (1 - 2 / d)) atTop (𝓝 (gammaConst d)) :=
    (tendsto_variance_totalMatchingCost_weibull_div hd).congr fun n ↦ by
      rw [(identDistrib_weibullCoupledTotalCost hd0 n).variance_eq]
  have hvcc0 := tendsto_variance_sub_coupledTotalCost_div hρ hd hζ hcdf hr hmom
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [Function.comp_def, Real.sqrt_zero, mul_zero, add_zero] using (hvcc0.add
      (((Real.continuous_sqrt.continuousAt.tendsto.comp hvarW).const_mul 2).mul
        (Real.continuous_sqrt.continuousAt.tendsto.comp hvcc0))))
    (Filter.Eventually.of_forall fun n ↦
      div_nonneg (abs_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg n) _)) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pow_pos : 0 < (n : ℝ) ^ (1 - 2 / d) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _
  let W := weibullCoupledTotalCost d (n := n); let D := densityCoupledTotalCost ρ (n := n)
  let μ := quantileCouplingMeasure n
  have hW : MemLp W 2 μ := memLp_two_weibullCoupledTotalCost hd0 n
  have hDW : MemLp (D - W) 2 μ := (memLp_two_densityCoupledTotalCost hρ (by linarith) hmom n).sub hW
  have hv_add : Var[D; μ] = Var[W; μ] + 2 * cov[W, D - W; μ] + Var[D - W; μ] := by
    conv_lhs => rw [show D = W + (D - W) by ext u; simp]
    exact variance_add hW hDW
  have hv_neg : Var[D - W; μ] = Var[W - D; μ] := by
    rw [show D - W = -(W - D) by ext u; simp, variance_neg]
  have hvv : |Var[W; μ] - Var[D; μ]| ≤ Var[W - D; μ] + 2 * √Var[W; μ] * √Var[W - D; μ] := by
    rw [abs_sub_comm, show Var[D; μ] - Var[W; μ] = Var[D - W; μ] + 2 * cov[W, D - W; μ] by
      linarith, hv_neg]
    have htri := abs_add_le Var[D - W; μ] (2 * cov[W, D - W; μ])
    rw [abs_of_nonneg (variance_nonneg _ _), abs_mul, abs_two, hv_neg] at htri
    have hcs := abs_covariance_le_sqrt_variance_mul hW hDW; rw [hv_neg] at hcs; linarith
  refine (div_le_div_of_nonneg_right hvv hn_pow_pos.le).trans_eq ?_
  rw [add_div, Real.sqrt_div (variance_nonneg _ _), Real.sqrt_div (variance_nonneg _ _),
    show 2 * (√Var[W; μ] / √((n : ℝ) ^ (1 - 2 / d))) *
        (√Var[W - D; μ] / √((n : ℝ) ^ (1 - 2 / d))) =
      2 * √Var[W; μ] * √Var[W - D; μ] / (√((n : ℝ) ^ (1 - 2 / d))) ^ 2 by ring,
    Real.sq_sqrt hn_pow_pos.le]

/-! ### Theorem 1.3: Variance Asymptotics and Central Limit Theorem -/

/-- **Theorem 1.3**, equation `\label{vg}`: under `IsNonnegProbDensity ρ`, $d > 2$,
$\zeta > d / 2$, `HasCdfRate ρ d ζ`, and finite $r$-th moment for $r > 4d / (d - 2)$,
$n^{-(1 - 2/d)} \mathrm{Var}(C_{n,n}^\rho) \to \gamma(d)$. -/
theorem tendsto_variance_totalMatchingCost_density_div {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d ζ r : ℝ} (hd : 2 < d) (hζ : d / 2 < ζ) (hcdf : HasCdfRate ρ d ζ)
    (hr : 4 * d / (d - 2) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦
        Var[totalMatchingCost; bipartiteCostMeasure (costMeasure ρ) n] /
          (n : ℝ) ^ (1 - 2 / d))
      atTop (𝓝 (gammaConst d)) := by
  have hd0 : 0 < d := by linarith
  have hdiff : Tendsto (fun n : ℕ ↦
      Var[totalMatchingCost; bipartiteCostMeasure (costMeasure ρ) n] / (n : ℝ) ^ (1 - 2 / d) -
        Var[totalMatchingCost; bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) n] /
          (n : ℝ) ^ (1 - 2 / d)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (tendsto_abs_variance_sub_coupledTotalCost_div hρ hd hζ hcdf hr hmom)
    rw [Real.norm_eq_abs, ← sub_div, abs_div,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
      ← (identDistrib_densityCoupledTotalCost hρ n).variance_eq,
      ← (identDistrib_weibullCoupledTotalCost hd0 n).variance_eq, abs_sub_comm]
  simpa using hdiff.add (tendsto_variance_totalMatchingCost_weibull_div hd)

private lemma tendsto_sqrt_div_half {d : ℝ} {v : ℕ → ℝ} (hv_nn : ∀ n, 0 ≤ v n) {c : ℝ}
    (hv : Tendsto (fun n : ℕ ↦ v n / (n : ℝ) ^ (1 - 2 / d)) atTop (𝓝 c)) :
    Tendsto (fun n : ℕ ↦ Real.sqrt (v n) / (n : ℝ) ^ (1 / 2 - 1 / d)) atTop (𝓝 (Real.sqrt c)) := by
  refine (Real.continuous_sqrt.continuousAt.tendsto.comp hv).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  dsimp only [Function.comp_apply]
  rw [Real.sqrt_div (hv_nn n), show (n : ℝ) ^ (1 - 2 / d) = ((n : ℝ) ^ (1 / 2 - 1 / d)) ^ 2 by
      rw [← Real.rpow_two, ← Real.rpow_mul hn_pos.le]; congr 1; ring,
    Real.sqrt_sq (Real.rpow_nonneg hn_pos.le _)]

private lemma tendsto_div_of_div_rpow {e L₁ L₂ : ℝ} {a b : ℕ → ℝ} (hL₂ : L₂ ≠ 0)
    (ha : Tendsto (fun n : ℕ ↦ a n / (n : ℝ) ^ e) atTop (𝓝 L₁))
    (hb : Tendsto (fun n : ℕ ↦ b n / (n : ℝ) ^ e) atTop (𝓝 L₂)) :
    Tendsto (fun n : ℕ ↦ a n / b n) atTop (𝓝 (L₁ / L₂)) :=
  (ha.div hb hL₂).congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ by
    dsimp only [Pi.div_apply]
    exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _).ne' _ _)

private lemma tendstoInDistribution_std_of_identDistrib {Ω₁ Ω₂ : ℕ → Type*} {Ω' : Type*}
    [∀ n, MeasurableSpace (Ω₁ n)] [∀ n, MeasurableSpace (Ω₂ n)] [MeasurableSpace Ω']
    {P₁ : (n : ℕ) → Measure (Ω₁ n)} {P₂ : (n : ℕ) → Measure (Ω₂ n)} {P' : Measure Ω'}
    [∀ n, IsProbabilityMeasure (P₁ n)] [∀ n, IsProbabilityMeasure (P₂ n)] [IsProbabilityMeasure P']
    {X₁ : (n : ℕ) → Ω₁ n → ℝ} {X₂ : (n : ℕ) → Ω₂ n → ℝ} {Z : Ω' → ℝ}
    (hid : ∀ n, IdentDistrib (X₁ n) (X₂ n) (P₁ n) (P₂ n))
    (hclt : TendstoInDistribution
      (fun n ω ↦ (X₂ n ω - ∫ ω', X₂ n ω' ∂P₂ n) / Real.sqrt Var[X₂ n; P₂ n]) atTop Z P₂ P') :
    TendstoInDistribution
      (fun n ω ↦ (X₁ n ω - ∫ ω', X₁ n ω' ∂P₁ n) / Real.sqrt Var[X₁ n; P₁ n]) atTop Z P₁ P' := by
  have hid' : ∀ n, IdentDistrib
      (fun ω ↦ (X₁ n ω - ∫ ω', X₁ n ω' ∂P₁ n) / Real.sqrt Var[X₁ n; P₁ n])
      (fun ω ↦ (X₂ n ω - ∫ ω', X₂ n ω' ∂P₂ n) / Real.sqrt Var[X₂ n; P₂ n]) (P₁ n) (P₂ n) :=
    fun n ↦ by
      rw [(hid n).integral_eq, (hid n).variance_eq]
      exact (hid n).comp ((measurable_id.sub measurable_const).div_const _)
  exact ⟨fun n ↦ (hid' n).aemeasurable_fst, hclt.aemeasurable_limit,
    hclt.tendsto.congr fun n ↦ Subtype.ext ((hid' n).map_eq).symm⟩

/-- **Theorem 1.3** (`\label{Tclt2}`, General CLT): under `IsNonnegProbDensity ρ`, $d > 2$,
$\zeta > d / 2$, `HasCdfRate ρ d ζ`, and finite $r$-th moment for $r > 4d / (d - 2)$, for any
standard normal random variable `Z` (`HasLaw Z (gaussianReal 0 1) P'`),
$(C_{n,n}^\rho - \mathbb{E}[C_{n,n}^\rho]) / \sqrt{\mathrm{Var}(C_{n,n}^\rho)}
\stackrel{d}{\to} Z$. -/
theorem tendstoInDistribution_totalMatchingCost_density {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d ζ r : ℝ} (hd : 2 < d) (hζ : d / 2 < ζ) (hcdf : HasCdfRate ρ d ζ)
    (hr : 4 * d / (d - 2) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ))
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (costMeasure ρ) n) := fun _ ↦
      have := isProbabilityMeasure_costMeasure hρ; inferInstance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω' ∂bipartiteCostMeasure (costMeasure ρ) n) /
          Real.sqrt (Var[totalMatchingCost; bipartiteCostMeasure (costMeasure ρ) n]))
      atTop Z (fun n ↦ bipartiteCostMeasure (costMeasure ρ) n) P' := by
  intro _
  obtain ⟨hd0, _, hr4, _, _⟩ := clt_param_bounds hd hζ hr; have hr1 : 1 < r := by linarith
  let P := quantileCouplingMeasure
  let W : (n : ℕ) → (Fin n × Fin n → ℝ) → ℝ := fun n ↦ weibullCoupledTotalCost d (n := n)
  let D : (n : ℕ) → (Fin n × Fin n → ℝ) → ℝ := fun n ↦ densityCoupledTotalCost ρ (n := n)
  let mW : ℕ → ℝ := fun n ↦ ∫ u, W n u ∂P n; let mD : ℕ → ℝ := fun n ↦ ∫ u, D n u ∂P n
  let sW : ℕ → ℝ := fun n ↦ √Var[W n; P n]; let sD : ℕ → ℝ := fun n ↦ √Var[D n; P n]
  let X : (n : ℕ) → (Fin n × Fin n → ℝ) → ℝ := fun n u ↦ (W n u - mW n) / sW n
  let X' : (n : ℕ) → (Fin n × Fin n → ℝ) → ℝ := fun n u ↦ (D n u - mD n) / sW n
  let Y : (n : ℕ) → (Fin n × Fin n → ℝ) → ℝ := fun n u ↦ (D n u - mD n) / sD n
  have hX_clt : TendstoInDistribution X atTop Z P P' :=
    tendstoInDistribution_std_of_identDistrib (identDistrib_weibullCoupledTotalCost_expResample hd0)
      (tendstoInDistribution_sum_weibullMatchedCost hd hZ)
  have hsgam : 0 < Real.sqrt (gammaConst d) := Real.sqrt_pos.mpr (gammaConst_pos hd)
  have hsW_div := tendsto_sqrt_div_half (fun _ ↦ variance_nonneg _ _)
    ((tendsto_variance_totalMatchingCost_weibull_div hd).congr fun n ↦ by
      rw [(identDistrib_weibullCoupledTotalCost hd0 n).variance_eq])
  have hsD_div := tendsto_sqrt_div_half (fun _ ↦ variance_nonneg _ _)
    ((tendsto_variance_totalMatchingCost_density_div hρ hd hζ hcdf hr hmom).congr fun n ↦ by
      rw [(identDistrib_densityCoupledTotalCost hρ n).variance_eq])
  have hsW_pos_ev : ∀ᶠ n : ℕ in atTop, 0 < sW n := by
    filter_upwards [eventually_ge_atTop 1, hsW_div.eventually (lt_mem_nhds hsgam)] with n hn1 hpos
    exact (div_pos_iff_of_pos_right (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn1) _)).mp hpos
  have hs_ratio : Tendsto (fun n : ℕ ↦ sW n / sD n) atTop (𝓝 1) := by
    simpa only [div_self hsgam.ne'] using tendsto_div_of_div_rpow hsgam.ne' hsW_div hsD_div
  have hecc_sW : Tendsto (fun n : ℕ ↦ (∫ u, |W n u - D n u| ∂P n) / sW n) atTop (𝓝 0) := by
    simpa only [zero_div] using tendsto_div_of_div_rpow hsgam.ne'
      (tendsto_integral_abs_sub_coupledTotalCost_clt_div hρ hd hζ hcdf hr hmom) hsW_div
  have hD_meas : ∀ n (c : ℝ), AEMeasurable (fun u ↦ (D n u - mD n) / c) (P n) := fun n _ ↦
    (((measurable_densityCoupledTotalCost ρ n).sub measurable_const).div_const _).aemeasurable
  have hX'_clt : TendstoInDistribution X' atTop Z P P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge hX_clt (fun n ↦ hD_meas n _)
      fun ε hε ↦ ?_
    have hε2 : 0 < ε / 2 := half_pos hε
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [zero_div] using hecc_sW.div_const (ε / 2))
      (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hsW_pos_ev, hecc_sW.eventually (Iio_mem_nhds hε2)] with n hsW_pos hmean_lt
    have hmean_sub : |mW n - mD n| / sW n < ε / 2 := lt_of_le_of_lt (div_le_div_of_nonneg_right
      (by dsimp only [mW, mD]; rw [← integral_sub
            ((memLp_two_weibullCoupledTotalCost hd0 n).integrable one_le_two)
            (integrable_densityCoupledTotalCost hρ hr1 hmom n)]
          exact abs_integral_le_integral_abs) hsW_pos.le) hmean_lt
    have hsub : {u | ε ≤ dist (X' n u) (X n u)} ⊆ {u | (ε / 2) * sW n ≤ |W n u - D n u|} := by
      intro u hu; simp only [mem_ofPred_eq] at hu ⊢; rw [Real.dist_eq] at hu
      have htri : |X' n u - X n u| ≤ |W n u - D n u| / sW n + |mW n - mD n| / sW n := by
        dsimp only [X', X]
        rw [show (D n u - mD n) / sW n - (W n u - mW n) / sW n =
            ((D n u - W n u) + (mW n - mD n)) / sW n by ring,
          abs_div, abs_of_pos hsW_pos, ← add_div]
        exact div_le_div_of_nonneg_right
          (by rw [abs_sub_comm (W n u) (D n u)]; exact abs_add_le _ _) hsW_pos.le
      exact (le_div_iff₀ hsW_pos).mp (by linarith)
    exact ((measureReal_mono hsub).trans (measureReal_ge_le_integral_div
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (integrable_abs_sub_coupledTotalCost hρ hd0 hr1 hmom n)
      (mul_pos hε2 hsW_pos))).trans_eq (by rw [mul_comm (ε / 2), ← div_div])
  have hscaled := hX'_clt.continuous_comp_prodMk_of_tendsto_measure_dist_ge
    (W := fun n (_ : Fin n × Fin n → ℝ) ↦ sW n / sD n) (c := (1 : ℝ))
    (g := fun p : ℝ × ℝ ↦ p.1 * p.2) (continuous_fst.mul continuous_snd)
    (fun _ ↦ aemeasurable_const) fun ε hε ↦
      tendsto_const_nhds.congr' ((hs_ratio.eventually (Metric.ball_mem_nhds 1 hε)).mono fun n hn ↦
        by simp [show {u : Fin n × Fin n → ℝ | ε ≤ dist (sW n / sD n) 1} = ∅ from
            Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ not_le_of_gt hn h])
  rw [show (fun ω' ↦ Z ω' * 1) = Z from funext fun _ ↦ mul_one _] at hscaled
  exact tendstoInDistribution_std_of_identDistrib
    (fun n ↦ (identDistrib_densityCoupledTotalCost hρ n).symm)
    ⟨fun n ↦ hD_meas n _, hZ.aemeasurable, hscaled.tendsto.congr' (hsW_pos_ev.mono fun n hsW_pos ↦
      Subtype.ext (by
        dsimp only; congr 1; ext u; dsimp only [X', Y, D, mD, sD, P]; field_simp [hsW_pos.ne']))⟩

/-- Canonical `gaussianReal 0 1` specialization of
`tendstoInDistribution_totalMatchingCost_density` (**Theorem 1.3**). -/
theorem tendstoInDistribution_totalMatchingCost_density_gaussianReal {ρ : ℝ → ℝ}
    (hρ : IsNonnegProbDensity ρ) {d ζ r : ℝ} (hd : 2 < d) (hζ : d / 2 < ζ)
    (hcdf : HasCdfRate ρ d ζ) (hr : 4 * d / (d - 2) < r)
    (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (costMeasure ρ) n) := fun _ ↦
      have := isProbabilityMeasure_costMeasure hρ; inferInstance
    TendstoInDistribution
      (fun n ω ↦
        (totalMatchingCost ω -
            ∫ ω', totalMatchingCost ω' ∂bipartiteCostMeasure (costMeasure ρ) n) /
          Real.sqrt (Var[totalMatchingCost; bipartiteCostMeasure (costMeasure ρ) n]))
      atTop (id : ℝ → ℝ) (fun n ↦ bipartiteCostMeasure (costMeasure ρ) n) (gaussianReal 0 1) :=
  tendstoInDistribution_totalMatchingCost_density hρ hd hζ hcdf hr hmom
    (HasLaw.id (μ := gaussianReal 0 1))

end Papers.arxiv_2510_22701
