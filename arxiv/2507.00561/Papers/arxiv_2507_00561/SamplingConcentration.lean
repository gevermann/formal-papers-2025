module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eyal Neuman, Sturmius Tuschmann,
   "Stochastic Graphon Games with Interventions", arXiv:2507.00561,
   https://arxiv.org/abs/2507.00561. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Mathlib.Data.Finset.Sym
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2507_00561.CoreKernelOp
public import TauCeti.Data.Fin.Tuple.OrderStatistic
public import TauCeti.MeasureTheory.Constructions.UnitInterval

import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Probability.Independence.Basic

/-!
# Graphon Sampling Concentration Bounds

This module establishes the probabilistic and deterministic concentration bounds underlying
Avella-Medina et al. (2018) Theorem 1 (`lemma:avella`) and eigenvalue perturbation estimates
(`lemma:aux-eigenvalues`) in Neuman and Tuschmann, *Stochastic Graphon Games with Interventions*
(`arXiv:2507.00561`), completely under standard Lean axioms:

1. **Uniform order-statistic concentration**: `avellaDN` and
   `probReal_orderStatistic_uniform_dev_le` via Hoeffding sub-Gaussian tail bounds on the
   coordinate indicators.
2. **Deterministic blockwise-Lipschitz graphon approximation**: `avellaRho` and
   `norm_kernelIntegralCLM_sub_weightedSample_le` bounding the Hilbert–Schmidt and operator norm
   error between a blockwise-Lipschitz graphon and its weighted step-matrix approximation.
3. **Simple-graph Matrix Bernstein concentration**: `probReal_simpleGraph_sub_weighted_l2OpNorm_le`,
   its `Sym2 (Fin N)` counterpart, and Fubini/Tonelli product-measure versions integrating over the
   ordered vertex sample points via `Matrix.intrinsic_matrix_bernstein_norm`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Set TauCeti.DenseGraphLimits
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator unitInterval

namespace Papers.arxiv_2507_00561

/-! ### 1. Uniform order-statistic concentration -/

/-- Order-statistic deviation bound
$d_N(\delta) = N^{-1} + \sqrt{8 \log(N / \delta) / (N + 1)}$. -/
def avellaDN (N : ℕ) (δ : ℝ) : ℝ :=
  (N : ℝ)⁻¹ + Real.sqrt (8 * Real.log ((N : ℝ) / δ) / ((N : ℝ) + 1))

/-- Definitional formula for `avellaDN`. -/
theorem avellaDN_def (N : ℕ) (δ : ℝ) :
    avellaDN N δ = (N : ℝ)⁻¹ + Real.sqrt (8 * Real.log ((N : ℝ) / δ) / ((N : ℝ) + 1)) := by rfl

/-- `avellaDN N δ` is always nonnegative. -/
theorem avellaDN_nonneg (N : ℕ) (δ : ℝ) : 0 ≤ avellaDN N δ := by
  rw [avellaDN_def]; exact add_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Real.sqrt_nonneg _)

section OrderStatConcentration

private lemma integral_pi_eval {ι : Type*} [Fintype ι] (k : ι)
    {f : unitInterval → ℝ} (hf : Measurable f) :
    ∫ u : ι → unitInterval, f (u k)
        ∂(Measure.pi fun _ : ι ↦ (volume : Measure unitInterval)) =
      ∫ v : unitInterval, f v ∂(volume : Measure unitInterval) := by
  have hmp := measurePreserving_eval (fun _ : ι ↦ (volume : Measure unitInterval)) k
  exact (integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable).symm.trans
    (by rw [hmp.map_eq])

private lemma integral_unitInterval_indicator_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u : unitInterval, (if (u : ℝ) ≤ t then (1 : ℝ) else 0) ∂(volume : Measure unitInterval) =
      t := by
  have hfun : (fun u : unitInterval ↦ if (u : ℝ) ≤ t then (1 : ℝ) else 0) =
      Set.indicator (Set.Iic (⟨t, ht⟩ : unitInterval)) (fun _ ↦ (1 : ℝ)) := by ext u; rfl
  rw [hfun, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, unitInterval.volume_Iic, ENNReal.toReal_ofReal ht.1]

private lemma integral_unitInterval_indicator_lt {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u : unitInterval, (if (u : ℝ) < t then (1 : ℝ) else 0) ∂(volume : Measure unitInterval) =
      t := by
  have hfun : (fun u : unitInterval ↦ if (u : ℝ) < t then (1 : ℝ) else 0) =
      Set.indicator (Set.Iio (⟨t, ht⟩ : unitInterval)) (fun _ ↦ (1 : ℝ)) := by ext u; rfl
  rw [hfun, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real, unitInterval.volume_Iio, ENNReal.toReal_ofReal ht.1]

private lemma probReal_sum_unitInterval_hoeffding {N : ℕ} [NeZero N]
    {f : unitInterval → ℝ} (hf_meas : Measurable f) (hf01 : ∀ v, f v ∈ Set.Icc (0 : ℝ) 1)
    {s : ℝ} (hs : s = 1 ∨ s = -1) {ε : ℝ} (hε : 0 ≤ ε) :
    let μ : Measure (Fin N → unitInterval) :=
      Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)
    let m : ℝ := ∫ v : unitInterval, f v ∂(volume : Measure unitInterval)
    μ.real {u : Fin N → unitInterval | (N : ℝ) * ε ≤ ∑ k : Fin N, s * (f (u k) - m)} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  intro μ m
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let Y : Fin N → (Fin N → unitInterval) → ℝ := fun k u ↦ s * (f (u k) - m)
  have hY_indep : iIndepFun Y μ :=
    (iIndepFun_pi fun _ ↦ measurable_id.aemeasurable).comp (fun _ v ↦ s * (f v - m))
      fun _ ↦ measurable_const.mul (hf_meas.sub measurable_const)
  have hY_subG : ∀ k ∈ (Finset.univ : Finset (Fin N)),
      HasSubgaussianMGF (Y k) ((‖(1 : ℝ) - 0‖₊ / 2) ^ 2) μ := fun k _ ↦ by
    have hX := hasSubgaussianMGF_of_mem_Icc (μ := μ)
      (hf_meas.comp (measurable_pi_apply k)).aemeasurable (.of_forall fun u ↦ hf01 (u k))
    have hint : ∫ x : Fin N → unitInterval, (f ∘ fun u ↦ u k) x ∂μ = m := integral_pi_eval k hf_meas
    rw [hint] at hX
    rcases hs with rfl | rfl
    · exact hX.congr (.of_forall fun u ↦ by simp [Y])
    · exact hX.neg.congr (.of_forall fun u ↦ by simp [Y])
  refine (HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hY_indep hY_subG
    (mul_nonneg (Nat.cast_nonneg N) hε)).trans_eq ?_
  congr 1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, NNReal.coe_mul,
    NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat, sub_zero, nnNorm_one,
    NNReal.coe_one]
  field_simp [hNpos.ne']

private lemma probReal_orderStatistic_upper_tail_le {N : ℕ} [NeZero N] (i : Fin N)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).real
      {u : Fin N → unitInterval |
        ((i : ℝ) + 1) / (N : ℝ) + ε < ((TauCeti.orderStatistic i u : unitInterval) : ℝ)} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  set t : ℝ := ((i : ℝ) + 1) / (N : ℝ) + ε
  by_cases ht1 : 1 ≤ t
  · have hemp : {u : Fin N → unitInterval |
        t < ((TauCeti.orderStatistic i u : unitInterval) : ℝ)} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (TauCeti.orderStatistic i u).2.2.trans ht1
    rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  · push Not at ht1
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, ht1.le⟩
    let f : unitInterval → ℝ := fun v ↦ if (v : ℝ) ≤ t then (1 : ℝ) else 0
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_le continuous_subtype_val.measurable measurable_const)
        measurable_const measurable_const
    have hsub : {u : Fin N → unitInterval |
          t < ((TauCeti.orderStatistic i u : unitInterval) : ℝ)} ⊆
        {u : Fin N → unitInterval | (N : ℝ) * ε ≤ ∑ k : Fin N, (-1 : ℝ) * (f (u k) - t)} := by
      intro u hu
      have hnotle : ¬ (TauCeti.orderStatistic i u ≤ (⟨t, htIcc⟩ : unitInterval)) :=
        fun hle ↦ not_lt_of_ge (show ((TauCeti.orderStatistic i u : unitInterval) : ℝ) ≤ t from hle)
          hu
      rw [TauCeti.orderStatistic_le_iff] at hnotle
      have hcardR : (#{k : Fin N | (u k : ℝ) ≤ t} : ℝ) ≤ (i : ℝ) := by
        exact_mod_cast (not_lt.mp hnotle : #{k : Fin N | u k ≤ (⟨t, htIcc⟩ : unitInterval)} ≤ i)
      have hsum : ∑ k : Fin N, (-1 : ℝ) * (f (u k) - t) =
          (N : ℝ) * t - (#{k : Fin N | (u k : ℝ) ≤ t} : ℝ) := by
        simp [f, Finset.sum_sub_distrib, Finset.sum_boole]
      have hNt : (N : ℝ) * t = (i : ℝ) + 1 + (N : ℝ) * ε := by
        dsimp only [t]; field_simp [hNpos.ne']
      change (N : ℝ) * ε ≤ _; rw [hsum]; linarith
    have hhoeff := probReal_sum_unitInterval_hoeffding (N := N) hf_meas
      (fun v ↦ by dsimp only [f]; split_ifs <;> simp) (Or.inr rfl) hε.le
    rw [integral_unitInterval_indicator_le htIcc] at hhoeff
    exact (measureReal_mono hsub).trans hhoeff

private lemma probReal_orderStatistic_lower_tail_le {N : ℕ} [NeZero N] (i : Fin N)
    {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).real
      {u : Fin N → unitInterval |
        ((TauCeti.orderStatistic i u : unitInterval) : ℝ) < ((i : ℝ) + 1) / (N : ℝ) - ε} ≤
      Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
  set t : ℝ := ((i : ℝ) + 1) / (N : ℝ) - ε
  by_cases ht0 : t ≤ 0
  · have hemp : {u : Fin N → unitInterval |
        ((TauCeti.orderStatistic i u : unitInterval) : ℝ) < t} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact ht0.trans (TauCeti.orderStatistic i u).2.1
    rw [hemp, measureReal_empty]; exact (Real.exp_pos _).le
  · push Not at ht0
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have ht1 : t ≤ 1 := by
      have hiN : ((i : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast i.isLt
      linarith [(div_le_one hNpos).mpr hiN]
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht0.le, ht1⟩
    let f : unitInterval → ℝ := fun v ↦ if (v : ℝ) < t then (1 : ℝ) else 0
    have hf_meas : Measurable f :=
      Measurable.ite (measurableSet_lt continuous_subtype_val.measurable measurable_const)
        measurable_const measurable_const
    have hsub : {u : Fin N → unitInterval |
          ((TauCeti.orderStatistic i u : unitInterval) : ℝ) < t} ⊆
        {u : Fin N → unitInterval | (N : ℝ) * ε ≤ ∑ k : Fin N, (1 : ℝ) * (f (u k) - t)} := by
      intro u hu
      have hlt : TauCeti.orderStatistic i u < (⟨t, htIcc⟩ : unitInterval) := hu
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      have hcardR : (i : ℝ) + 1 ≤ (#{k : Fin N | (u k : ℝ) < t} : ℝ) := by exact_mod_cast hlt
      have hsum : ∑ k : Fin N, (1 : ℝ) * (f (u k) - t) =
          (#{k : Fin N | (u k : ℝ) < t} : ℝ) - (N : ℝ) * t := by
        simp [f, Finset.sum_sub_distrib, Finset.sum_boole]
      have hNt : (N : ℝ) * t = (i : ℝ) + 1 - (N : ℝ) * ε := by
        dsimp only [t]; field_simp [hNpos.ne']
      change (N : ℝ) * ε ≤ _; rw [hsum]; linarith
    have hhoeff := probReal_sum_unitInterval_hoeffding (N := N) hf_meas
      (fun v ↦ by dsimp only [f]; split_ifs <;> simp) (Or.inl rfl) hε.le
    rw [integral_unitInterval_indicator_lt htIcc] at hhoeff
    exact (measureReal_mono hsub).trans hhoeff

/-- Uniform concentration bound for the empirical order statistics of $N$ i.i.d.
$\mathrm{Uniform}([0, 1])$ random variables: with probability at least $1 - \delta$, every
$x \in [0, 1]$ lies within `avellaDN N δ` of the ordered sample point in its $N$-cell. -/
theorem probReal_orderStatistic_uniform_dev_le {N : ℕ} [NeZero N] {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) :
    (Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).real
      {u : Fin N → unitInterval |
        ∃ x : unitInterval,
          avellaDN N δ <
            |(x : ℝ) -
              ((TauCeti.orderStatistic (TauCeti.unitInterval.cellFin N x) u : unitInterval) :
                ℝ)|} ≤ δ := by
  set μ : Measure (Fin N → unitInterval) :=
    Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos N)
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlog1 : 1 < Real.log ((N : ℝ) / δ) := by
    rw [← Real.log_exp 1]
    refine Real.log_lt_log (Real.exp_pos 1) ((lt_div_iff₀ hδ0).mpr ?_)
    have h1 := mul_lt_mul_of_pos_left hδ1 (Real.exp_pos 1)
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1; linarith
  set ε : ℝ := Real.sqrt (8 * Real.log ((N : ℝ) / δ) / ((N : ℝ) + 1))
  have hε_sq : ε ^ 2 = 8 * Real.log ((N : ℝ) / δ) / ((N : ℝ) + 1) := Real.sq_sqrt (by positivity)
  have hε_pos : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  let U : Fin N → Set (Fin N → unitInterval) := fun i ↦
    {u | ((i : ℝ) + 1) / (N : ℝ) + ε < ((TauCeti.orderStatistic i u : unitInterval) : ℝ)}
  let L : Fin N → Set (Fin N → unitInterval) := fun i ↦
    {u | ((TauCeti.orderStatistic i u : unitInterval) : ℝ) < ((i : ℝ) + 1) / (N : ℝ) - ε}
  have hsub : {u : Fin N → unitInterval | ∃ x : unitInterval, avellaDN N δ <
        |(x : ℝ) - ((TauCeti.orderStatistic (TauCeti.unitInterval.cellFin N x) u :
          unitInterval) : ℝ)|} ⊆ ⋃ i : Fin N, (U i ∪ L i) := by
    intro u ⟨x, hx⟩
    rw [Set.mem_iUnion]; set i := TauCeti.unitInterval.cellFin N x; refine ⟨i, ?_⟩
    have hlow : (i : ℝ) / (N : ℝ) ≤ (x : ℝ) := by
      simpa [i, TauCeti.unitInterval.coe_cellFin] using TauCeti.unitInterval.cellIdx_div_le N x
    have hhi : (x : ℝ) ≤ ((i : ℝ) + 1) / (N : ℝ) := by
      simpa [i, TauCeti.unitInterval.coe_cellFin] using
        TauCeti.unitInterval.le_cellIdx_add_one_div (NeZero.pos N) x
    have hcell : |(x : ℝ) - ((i : ℝ) + 1) / (N : ℝ)| ≤ (N : ℝ)⁻¹ := by
      rw [abs_of_nonpos (sub_nonpos.mpr hhi)]
      have hdiff : ((i : ℝ) + 1) / (N : ℝ) - (i : ℝ) / (N : ℝ) = (N : ℝ)⁻¹ := by
        field_simp [hNpos.ne']; ring
      linarith
    have htri := abs_sub_le (x : ℝ) (((i : ℝ) + 1) / (N : ℝ))
      ((TauCeti.orderStatistic i u : unitInterval) : ℝ)
    rw [abs_sub_comm (((i : ℝ) + 1) / (N : ℝ))] at htri
    rw [avellaDN_def] at hx
    rcases lt_abs.mp (by linarith : ε < |((TauCeti.orderStatistic i u : unitInterval) : ℝ) -
        ((i : ℝ) + 1) / (N : ℝ)|) with hpos | hneg
    · exact Or.inl (show ((i : ℝ) + 1) / (N : ℝ) + ε < _ by linarith)
    · exact Or.inr (show _ < ((i : ℝ) + 1) / (N : ℝ) - ε by linarith)
  have hunion : μ.real _ ≤ 2 * (N : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2) :=
    calc μ.real _
        ≤ μ.real (⋃ i : Fin N, (U i ∪ L i)) := measureReal_mono hsub
      _ ≤ ∑ i : Fin N, μ.real (U i ∪ L i) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ i : Fin N, (μ.real (U i) + μ.real (L i)) :=
          Finset.sum_le_sum fun i _ ↦ measureReal_union_le _ _
      _ ≤ ∑ _i : Fin N, (Real.exp (-2 * (N : ℝ) * ε ^ 2) + Real.exp (-2 * (N : ℝ) * ε ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ add_le_add
            (probReal_orderStatistic_upper_tail_le i hε_pos)
            (probReal_orderStatistic_lower_tail_le i hε_pos)
      _ = 2 * (N : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  refine hunion.trans ?_
  have hlog2 : Real.log 2 ≤ 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log two_pos (by linarith [Real.add_one_lt_exp one_ne_zero])
  have hfrac : 8 ≤ 16 * (N : ℝ) / ((N : ℝ) + 1) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hexp_bound : Real.log (2 * (N : ℝ) / δ) ≤ 2 * (N : ℝ) * ε ^ 2 := by
    rw [mul_div_assoc, Real.log_mul two_ne_zero (div_pos hNpos hδ0).ne',
      show 2 * (N : ℝ) * ε ^ 2 = (16 * (N : ℝ) / ((N : ℝ) + 1)) * Real.log ((N : ℝ) / δ) by
        rw [hε_sq]; ring]
    nlinarith
  have hle_div : Real.exp (-2 * (N : ℝ) * ε ^ 2) ≤ δ / (2 * (N : ℝ)) := by
    rw [show -2 * (N : ℝ) * ε ^ 2 = -(2 * (N : ℝ) * ε ^ 2) by ring, Real.exp_neg]
    calc (Real.exp (2 * (N : ℝ) * ε ^ 2))⁻¹
        ≤ (Real.exp (Real.log (2 * (N : ℝ) / δ)))⁻¹ :=
          inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr hexp_bound)
      _ = δ / (2 * (N : ℝ)) := by rw [Real.exp_log (by positivity), inv_div]
  calc 2 * (N : ℝ) * Real.exp (-2 * (N : ℝ) * ε ^ 2)
      ≤ 2 * (N : ℝ) * (δ / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_left hle_div (by positivity)
    _ = δ := by field_simp [hNpos.ne']

end OrderStatConcentration

/-! ### 2. Deterministic blockwise-Lipschitz graphon approximation -/

/-- Deterministic graphon-to-weighted-sample $L^2$ error rate $\rho(N)$ (`eq:rho(N)`). -/
def avellaRho (L : ℝ) (K N : ℕ) (δ : ℝ) : ℝ :=
  2 * Real.sqrt ((L ^ 2 - (K : ℝ) ^ 2) * (avellaDN N δ) ^ 2 + (K : ℝ) * avellaDN N δ)

/-- Definitional formula for `avellaRho`. -/
theorem avellaRho_def (L : ℝ) (K N : ℕ) (δ : ℝ) :
    avellaRho L K N δ =
      2 * Real.sqrt ((L ^ 2 - (K : ℝ) ^ 2) * (avellaDN N δ) ^ 2 + (K : ℝ) * avellaDN N δ) := by
  rfl

section BlockwiseLipschitz

private lemma lt_of_ordConnected_disjoint {A B : Set unitInterval}
    (hA : Set.OrdConnected A) (hB : Set.OrdConnected B) (hAB : Disjoint A B)
    {x₀ y₀ : unitInterval} (hx₀ : x₀ ∈ A) (hy₀ : y₀ ∈ B) (hxy : x₀ < y₀) :
    ∀ x ∈ A, ∀ y ∈ B, x < y := by
  intro x hx y hy; by_contra h; push Not at h
  rcases le_or_gt x₀ y with h1 | h1
  · exact Set.disjoint_left.mp hAB (hA.out hx₀ hx ⟨h1, h⟩) hy
  · exact Set.disjoint_left.mp hAB hx₀ (hB.out hy hy₀ ⟨h1.le, hxy.le⟩)

private lemma volume_real_abs_sub_le (c : ℝ) {d : ℝ} (hd : 0 ≤ d) :
    (volume : Measure unitInterval).real {x : unitInterval | |(x : ℝ) - c| ≤ d} ≤ 2 * d := by
  by_cases hne : ({x : unitInterval | |(x : ℝ) - c| ≤ d}).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    have hx₀' : |(x₀ : ℝ) - c| ≤ d := hx₀
    let a : unitInterval := ⟨max 0 (c - d), le_max_left _ _,
      max_le zero_le_one ((by linarith [(abs_le.mp hx₀').1] : c - d ≤ (x₀ : ℝ)).trans x₀.2.2)⟩
    let b : unitInterval := ⟨min 1 (c + d),
      le_min zero_le_one (x₀.2.1.trans (by linarith [(abs_le.mp hx₀').2] : (x₀ : ℝ) ≤ c + d)),
      min_le_left _ _⟩
    have hset : {x : unitInterval | |(x : ℝ) - c| ≤ d} = Set.Icc a b := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
      change -d ≤ (x : ℝ) - c ∧ (x : ℝ) - c ≤ d ↔ (a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ)
      dsimp only [a, b]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨max_le x.2.1 (by linarith), le_min x.2.2 (by linarith)⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by linarith [le_trans (le_max_right 0 (c - d)) h1],
          by linarith [le_trans h2 (min_le_right 1 (c + d))]⟩⟩
    rw [hset, Measure.real, unitInterval.volume_Icc]
    have hsub : (b : ℝ) - (a : ℝ) ≤ 2 * d := by
      linarith [min_le_right (1 : ℝ) (c + d), le_max_right (0 : ℝ) (c - d)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (ENNReal.ofReal_le_ofReal hsub)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measureReal_empty]; positivity

private lemma exists_boundary_finset_cover {K N : ℕ} [NeZero N] {d : ℝ}
    (P : Fin (K + 1) → Set unitInterval)
    (hP_ord : ∀ k, Set.OrdConnected (P k)) (hP_union : ⋃ k, P k = Set.univ)
    (hP_disj : Pairwise (Function.onFun Disjoint P)) (v : Fin N → unitInterval)
    (hv : ∀ x : unitInterval, |(x : ℝ) - (v (TauCeti.unitInterval.cellFin N x) : ℝ)| ≤ d) :
    ∃ S : Finset ℝ, S.card ≤ K ∧
      ∀ x : unitInterval, ∀ k : Fin (K + 1),
        x ∈ P k → v (TauCeti.unitInterval.cellFin N x) ∉ P k →
          ∃ c ∈ S, |(x : ℝ) - c| ≤ d := by
  classical
  obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ Set.mem_univ (0 : unitInterval))
  let nonemptyIdx : Finset (Fin (K + 1)) := Finset.univ.filter fun k ↦ (P k).Nonempty
  have hk₀_mem : k₀ ∈ nonemptyIdx :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ k₀, ⟨(0 : unitInterval), hk₀⟩⟩
  let a : Fin (K + 1) → ℝ := fun k ↦ sInf (Subtype.val '' P k)
  let S : Finset ℝ := (nonemptyIdx.erase k₀).image a
  refine ⟨S, ?_, ?_⟩
  · calc S.card ≤ (nonemptyIdx.erase k₀).card := Finset.card_image_le
      _ = nonemptyIdx.card - 1 := Finset.card_erase_of_mem hk₀_mem
      _ ≤ (Finset.univ : Finset (Fin (K + 1))).card - 1 :=
          Nat.sub_le_sub_right (Finset.card_le_card (Finset.filter_subset _ _)) 1
      _ = K := by simp
  · intro x k hx hvk
    set v' : unitInterval := v (TauCeti.unitInterval.cellFin N x)
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ Set.mem_univ v')
    have hjk : j ≠ k := fun h ↦ hvk (h ▸ hj)
    have hbdd : ∀ m, BddBelow (Subtype.val '' P m) :=
      fun m ↦ ⟨0, by rintro _ ⟨z, _, rfl⟩; exact z.2.1⟩
    rcases lt_or_gt_of_ne (fun h : x = v' ↦ hvk (h ▸ hx)) with hlt | hgt
    · have hall := lt_of_ordConnected_disjoint (hP_ord k) (hP_ord j) (hP_disj hjk.symm) hx hj hlt
      have hj_ne : j ≠ k₀ := fun heq ↦ not_lt_of_ge x.2.1 (hall x hx 0 (heq ▸ hk₀))
      have hj_mem : j ∈ nonemptyIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨v', hj⟩⟩
      have hxa : (x : ℝ) ≤ a j := le_csInf ⟨(v' : ℝ), ⟨v', hj, rfl⟩⟩ fun r ⟨w, hw, hr⟩ ↦ by
        rw [← hr]; exact (hall x hx w hw).le
      have hav' : a j ≤ (v' : ℝ) := csInf_le (hbdd j) ⟨v', hj, rfl⟩
      refine ⟨a j, Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj_ne, hj_mem⟩, rfl⟩, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hxa)]
      have := hv x
      have hltR : (x : ℝ) ≤ (v' : ℝ) := hlt.le
      rw [abs_of_nonpos (sub_nonpos.mpr hltR)] at this; linarith
    · have hall := lt_of_ordConnected_disjoint (hP_ord j) (hP_ord k) (hP_disj hjk) hj hx hgt
      have hk_ne : k ≠ k₀ := fun heq ↦ not_lt_of_ge v'.2.1 (hall v' hj 0 (heq ▸ hk₀))
      have hk_mem : k ∈ nonemptyIdx := Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨x, hx⟩⟩
      have hv'a : (v' : ℝ) ≤ a k := le_csInf ⟨(x : ℝ), ⟨x, hx, rfl⟩⟩ fun r ⟨z, hz, hr⟩ ↦ by
        rw [← hr]; exact (hall v' hj z hz).le
      have hax : a k ≤ (x : ℝ) := csInf_le (hbdd k) ⟨x, hx, rfl⟩
      refine ⟨a k, Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hk_ne, hk_mem⟩, rfl⟩, ?_⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hax)]
      have := hv x
      have hgtR : (v' : ℝ) ≤ (x : ℝ) := hgt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hgtR)] at this; linarith

private lemma nonneg_of_blockwiseLipschitz {K : ℕ} {L : ℝ}
    {W : unitInterval → unitInterval → ℝ}
    {P : Fin (K + 1) → Set unitInterval} (hP_union : ⋃ k, P k = Set.univ)
    (hW_lip : ∀ k l, ∀ x ∈ P k, ∀ x' ∈ P k, ∀ y ∈ P l, ∀ y' ∈ P l,
      |W x y - W x' y'| ≤ L * (|(x : ℝ) - (x' : ℝ)| + |(y : ℝ) - (y' : ℝ)|)) : 0 ≤ L := by
  have hKpos : (0 : ℝ) < (K + 1 : ℝ) := by positivity
  let pt : Fin (K + 2) → unitInterval := fun i ↦
    ⟨(i : ℝ) / (K + 1 : ℝ), by
      refine ⟨by positivity, (div_le_one hKpos).mpr ?_⟩
      exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
  have hpt_inj : Function.Injective pt := fun i j hij ↦ by
    have hval : (i : ℝ) / (K + 1 : ℝ) = (j : ℝ) / (K + 1 : ℝ) := congrArg Subtype.val hij
    have hnat : (i : ℝ) = (j : ℝ) := by
      have := congrArg (fun r ↦ r * (K + 1 : ℝ)) hval
      simpa [div_mul_cancel₀ _ hKpos.ne'] using this
    exact Fin.ext (by exact_mod_cast hnat)
  have hex : ∀ i : Fin (K + 2), ∃ k : Fin (K + 1), pt i ∈ P k := fun i ↦
    Set.mem_iUnion.mp (hP_union.symm ▸ Set.mem_univ (pt i))
  choose f hf using hex
  have hcard : Fintype.card (Fin (K + 1)) < Fintype.card (Fin (K + 2)) := by simp
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne : pt i ≠ pt j := fun h ↦ hij (hpt_inj h)
  have hdist : 0 < |(pt i : ℝ) - (pt j : ℝ)| :=
    abs_pos.mpr (sub_ne_zero.mpr (Subtype.coe_ne_coe.mpr hne))
  have hle := hW_lip (f i) (f i) (pt i) (hf i) (pt j) (hfeq ▸ hf j) (pt i) (hf i) (pt i) (hf i)
  simp only [sub_self, abs_zero, add_zero] at hle
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans hle) hdist

/-- Deterministic Hilbert–Schmidt and operator-norm error bound between a blockwise $L$-Lipschitz
graphon $W$ on a $(K + 1)$-piece interval partition of $[0, 1]$ and its weighted step-matrix
approximation evaluated at `v : Fin N → unitInterval` (`eq:rho(N)`). -/
theorem norm_kernelIntegralCLM_sub_weightedSample_le
    (W : TauCeti.DenseGraphLimits.Graphon unitInterval (volume : Measure unitInterval))
    {L d : ℝ} {K N : ℕ} [NeZero N] (hd : 0 ≤ d) (hKd : 2 * (K : ℝ) * d ≤ 1)
    (P : Fin (K + 1) → Set unitInterval)
    (hP_ord : ∀ k, Set.OrdConnected (P k))
    (hP_union : ⋃ k, P k = Set.univ)
    (hP_disj : Pairwise (Function.onFun Disjoint P))
    (hW_lip : ∀ k l, ∀ x ∈ P k, ∀ x' ∈ P k, ∀ y ∈ P l, ∀ y' ∈ P l,
      |W x y - W x' y'| ≤ L * (|(x : ℝ) - (x' : ℝ)| + |(y : ℝ) - (y' : ℝ)|))
    (v : Fin N → unitInterval)
    (hv : ∀ x : unitInterval, |(x : ℝ) - (v (TauCeti.unitInterval.cellFin N x) : ℝ)| ≤ d) :
    ‖kernelIntegralCLM (W.toSymmKernel -
      symmKernelOfSymmMatrix (Matrix.of fun i j ↦ W (v i) (v j))
        (by ext i j; exact W.symm _ _))‖ ≤
      2 * Real.sqrt ((L ^ 2 - (K : ℝ) ^ 2) * d ^ 2 + (K : ℝ) * d) := by
  have hL : 0 ≤ L := nonneg_of_blockwiseLipschitz hP_union hW_lip
  have hWsymm : (Matrix.of fun i j ↦ W (v i) (v j)).IsSymm := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; exact W.symm _ _
  set D : SymmKernel unitInterval (volume : Measure unitInterval) :=
    W.toSymmKernel - symmKernelOfSymmMatrix (Matrix.of fun i j ↦ W (v i) (v j)) hWsymm
  have hD_apply : ∀ x y : unitInterval,
      D x y = W x y - W (v (TauCeti.unitInterval.cellFin N x))
        (v (TauCeti.unitInterval.cellFin N y)) := fun x y ↦ by
    dsimp only [D]
    rw [SymmKernel.coe_sub, Pi.sub_apply, Pi.sub_apply, symmKernelOfSymmMatrix_apply,
      Matrix.of_apply]; rfl
  obtain ⟨S, hScard, hScover⟩ := exists_boundary_finset_cover P hP_ord hP_union hP_disj v hv
  let E : Set unitInterval := ⋃ c ∈ S, {x : unitInterval | |(x : ℝ) - c| ≤ d}
  have hE_meas : MeasurableSet E := Finset.measurableSet_biUnion S fun c _ ↦
    measurableSet_le (continuous_subtype_val.sub continuous_const).abs.measurable measurable_const
  have hE_vol : (volume : Measure unitInterval).real E ≤ 2 * (K : ℝ) * d :=
    calc (volume : Measure unitInterval).real E
        ≤ ∑ c ∈ S, (volume : Measure unitInterval).real {x : unitInterval | |(x : ℝ) - c| ≤ d} :=
          measureReal_biUnion_finset_le S _
      _ ≤ ∑ _c ∈ S, (2 * d) := Finset.sum_le_sum fun c _ ↦ volume_real_abs_sub_le c hd
      _ = (S.card : ℝ) * (2 * d) := by simp
      _ ≤ (K : ℝ) * (2 * d) := mul_le_mul_of_nonneg_right (by exact_mod_cast hScard) (by positivity)
      _ = 2 * (K : ℝ) * d := by ring
  set p : ℝ := (volume : Measure unitInterval).real E
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := hE_vol.trans hKd
  let G : Set (unitInterval × unitInterval) := Eᶜ ×ˢ Eᶜ
  have hG_meas : MeasurableSet G := hE_meas.compl.prod hE_meas.compl
  set μ2 : Measure (unitInterval × unitInterval) :=
    (volume : Measure unitInterval).prod (volume : Measure unitInterval)
  have hG_vol : μ2.real G = (1 - p) ^ 2 := by
    rw [Measure.real, Measure.prod_prod, ENNReal.toReal_mul, ← Measure.real,
      probReal_compl_eq_one_sub hE_meas, sq]
  have hGc_vol : μ2.real Gᶜ = 2 * p - p ^ 2 := by
    rw [probReal_compl_eq_one_sub hG_meas, hG_vol]; ring
  have hD_good : ∀ q ∈ G, D q.1 q.2 ^ 2 ≤ 4 * L ^ 2 * d ^ 2 := by
    rintro ⟨x, y⟩ ⟨hxE, hyE⟩
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ Set.mem_univ x)
    obtain ⟨l, hyl⟩ := Set.mem_iUnion.mp (hP_union.symm ▸ Set.mem_univ y)
    have hvx : v (TauCeti.unitInterval.cellFin N x) ∈ P k := by
      by_contra hnot; obtain ⟨c, hcS, hxc⟩ := hScover x k hxk hnot
      exact hxE (Set.mem_iUnion₂.mpr ⟨c, hcS, hxc⟩)
    have hvy : v (TauCeti.unitInterval.cellFin N y) ∈ P l := by
      by_contra hnot; obtain ⟨c, hcS, hyc⟩ := hScover y l hyl hnot
      exact hyE (Set.mem_iUnion₂.mpr ⟨c, hcS, hyc⟩)
    have habs : |D x y| ≤ 2 * L * d := by
      rw [hD_apply]
      have hxy : |(x : ℝ) - (v (TauCeti.unitInterval.cellFin N x) : ℝ)| +
          |(y : ℝ) - (v (TauCeti.unitInterval.cellFin N y) : ℝ)| ≤ 2 * d := by linarith [hv x, hv y]
      exact (hW_lip k l x hxk _ hvx y hyl _ hvy).trans
        ((mul_le_mul_of_nonneg_left hxy hL).trans_eq (by ring))
    rw [← sq_abs (D x y)]
    exact (pow_le_pow_left₀ (abs_nonneg _) habs 2).trans_eq (by ring)
  have hD_bdd : ∀ q : unitInterval × unitInterval, D q.1 q.2 ^ 2 ≤ 1 := fun q ↦ by
    have h1 := W.mem_Icc q.1 q.2
    have h2 := W.mem_Icc (v (TauCeti.unitInterval.cellFin N q.1))
      (v (TauCeti.unitInterval.cellFin N q.2))
    have habs : |D q.1 q.2| ≤ 1 := by
      rw [hD_apply, abs_le]; exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
    rw [← sq_abs (D q.1 q.2)]; simpa using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hInt : Integrable (fun q : unitInterval × unitInterval ↦ D q.1 q.2 ^ 2) μ2 :=
    Integrable.of_bound (D.measurable.pow_const 2).aestronglyMeasurable 1
      (.of_forall fun q ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hD_bdd q)
  have hl2 : l2sq (volume : Measure unitInterval) D ≤
      4 * ((L ^ 2 - (K : ℝ) ^ 2) * d ^ 2 + (K : ℝ) * d) := by
    rw [l2sq_def, ← integral_add_compl hG_meas hInt]
    have hI1 : ∫ q in G, D q.1 q.2 ^ 2 ∂μ2 ≤ (4 * L ^ 2 * d ^ 2) * (1 - p) ^ 2 :=
      (setIntegral_mono_on hInt.integrableOn (integrable_const _).integrableOn hG_meas
        hD_good).trans_eq (by rw [setIntegral_const, smul_eq_mul, hG_vol, mul_comm])
    have hI2 : ∫ q in Gᶜ, D q.1 q.2 ^ 2 ∂μ2 ≤ 2 * p - p ^ 2 :=
      (setIntegral_mono_on hInt.integrableOn (integrable_const _).integrableOn hG_meas.compl
        fun q _ ↦ hD_bdd q).trans_eq (by rw [setIntegral_const, smul_eq_mul, mul_one, hGc_vol])
    have hterm1 : (4 * L ^ 2 * d ^ 2) * (1 - p) ^ 2 ≤ 4 * L ^ 2 * d ^ 2 :=
      (mul_le_mul_of_nonneg_left (by nlinarith : (1 - p) ^ 2 ≤ 1) (by positivity)).trans_eq
        (mul_one _)
    have hterm2 : 2 * p - p ^ 2 ≤ 4 * (K : ℝ) * d - 4 * (K : ℝ) ^ 2 * d ^ 2 := by
      have hdiff : (4 * (K : ℝ) * d - 4 * (K : ℝ) ^ 2 * d ^ 2) - (2 * p - p ^ 2) =
          (2 * (K : ℝ) * d - p) * (2 - 2 * (K : ℝ) * d - p) := by ring
      nlinarith
    linarith
  calc ‖kernelIntegralCLM D‖
      ≤ Real.sqrt (l2sq (volume : Measure unitInterval) D) := norm_kernelIntegralCLM_le_sqrt_l2sq D
    _ ≤ Real.sqrt (4 * ((L ^ 2 - (K : ℝ) ^ 2) * d ^ 2 + (K : ℝ) * d)) := Real.sqrt_le_sqrt hl2
    _ = 2 * Real.sqrt ((L ^ 2 - (K : ℝ) ^ 2) * d ^ 2 + (K : ℝ) * d) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

/-- Strict positivity of the $L^2$ operator norm between the half-block graphon
$\mathbf{1}_{[0, 1/2)^2}$ and any $25 \times 25$ symmetric step kernel, since $1/2$ splits cell
$12 = [12/25, 13/25)$ into two equal-measure halves. -/
theorem norm_kernelIntegralCLM_halfBlock_sub_step25_pos
    (W : TauCeti.DenseGraphLimits.Graphon unitInterval (volume : Measure unitInterval))
    (hW : ∀ x y : unitInterval,
      W x y = if (x : ℝ) < 1 / 2 ∧ (y : ℝ) < 1 / 2 then (1 : ℝ) else 0)
    (G : Matrix (Fin 25) (Fin 25) ℝ) (hG : G.IsSymm) :
    0 < ‖kernelIntegralCLM (W.toSymmKernel - symmKernelOfSymmMatrix G hG)‖ := by
  by_contra hnot
  have hnorm0 : ‖kernelIntegralCLM (W.toSymmKernel - symmKernelOfSymmMatrix G hG)‖ = 0 :=
    le_antisymm (not_lt.mp hnot) (norm_nonneg _)
  have hop0 : kernelIntegralCLM (W.toSymmKernel - symmKernelOfSymmMatrix G hG) = 0 :=
    norm_eq_zero.mp hnorm0
  let f : Lp ℝ 2 (volume : Measure unitInterval) := Lp.const 2 (volume : Measure unitInterval) 1
  have hzero : kernelIntegralCLM (W.toSymmKernel - symmKernelOfSymmMatrix G hG) f = 0 := by
    simp [hop0]
  have hae : ∀ᵐ x ∂(volume : Measure unitInterval),
      ∫ y : unitInterval, (W x y - symmKernelOfSymmMatrix G hG x y) * 1
        ∂(volume : Measure unitInterval) = 0 := by
    have h1 := coeFn_kernelIntegralCLM (W.toSymmKernel - symmKernelOfSymmMatrix G hG) f
    have h2 : ((kernelIntegralCLM (W.toSymmKernel - symmKernelOfSymmMatrix G hG) f :
        Lp ℝ 2 (volume : Measure unitInterval)) : unitInterval → ℝ) =ᵐ[volume] 0 := by
      rw [hzero]; exact Lp.coeFn_zero ℝ 2 (volume : Measure unitInterval)
    have hf1 : (f : unitInterval → ℝ) =ᵐ[volume] fun _ ↦ (1 : ℝ) :=
      Lp.coeFn_const 2 (volume : Measure unitInterval) (1 : ℝ)
    filter_upwards [h1, h2] with x hx1 hx2
    have hcongr : ∫ y : unitInterval, (W.toSymmKernel - symmKernelOfSymmMatrix G hG) x y * f y
        ∂(volume : Measure unitInterval) =
        ∫ y : unitInterval, (W x y - symmKernelOfSymmMatrix G hG x y) * 1
          ∂(volume : Measure unitInterval) := by
      refine integral_congr_ae ?_
      filter_upwards [hf1] with y hy
      rw [hy]; rfl
    rw [← hcongr, ← hx1, hx2]; rfl
  let a : unitInterval := ⟨12 / 25, by norm_num, by norm_num⟩
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let b : unitInterval := ⟨13 / 25, by norm_num, by norm_num⟩
  have hvol1 : (volume : Measure unitInterval) (Set.Ico a m) ≠ 0 := by
    rw [unitInterval.volume_Ico]
    have hsub : (0 : ℝ) < (m : ℝ) - (a : ℝ) := by dsimp [a, m]; norm_num
    exact (ENNReal.ofReal_pos.mpr hsub).ne'
  have hvol2 : (volume : Measure unitInterval) (Set.Ico m b) ≠ 0 := by
    rw [unitInterval.volume_Ico]
    have hsub : (0 : ℝ) < (b : ℝ) - (m : ℝ) := by dsimp [m, b]; norm_num
    exact (ENNReal.ofReal_pos.mpr hsub).ne'
  obtain ⟨x₁, hx₁_mem, hx₁_eq⟩ : ∃ x₁ ∈ Set.Ico a m,
      ∫ y : unitInterval, (W x₁ y - symmKernelOfSymmMatrix G hG x₁ y) * 1
        ∂(volume : Measure unitInterval) = 0 := by
    by_contra hall; push Not at hall
    have hsub : Set.Ico a m ⊆ {x | ∫ y : unitInterval,
        (W x y - symmKernelOfSymmMatrix G hG x y) * 1 ∂(volume : Measure unitInterval) ≠ 0} :=
      fun x hx ↦ hall x hx
    exact hvol1 (measure_mono_null hsub (ae_iff.mp hae))
  obtain ⟨x₂, hx₂_mem, hx₂_eq⟩ : ∃ x₂ ∈ Set.Ico m b,
      ∫ y : unitInterval, (W x₂ y - symmKernelOfSymmMatrix G hG x₂ y) * 1
        ∂(volume : Measure unitInterval) = 0 := by
    by_contra hall; push Not at hall
    have hsub : Set.Ico m b ⊆ {x | ∫ y : unitInterval,
        (W x y - symmKernelOfSymmMatrix G hG x y) * 1 ∂(volume : Measure unitInterval) ≠ 0} :=
      fun x hx ↦ hall x hx
    exact hvol2 (measure_mono_null hsub (ae_iff.mp hae))
  have hx₁_ge : (12 : ℝ) / 25 ≤ (x₁ : ℝ) := hx₁_mem.1
  have hx₁_lt : (x₁ : ℝ) < 1 / 2 := hx₁_mem.2
  have hx₂_ge : (1 / 2 : ℝ) ≤ (x₂ : ℝ) := hx₂_mem.1
  have hx₂_lt : (x₂ : ℝ) < 13 / 25 := hx₂_mem.2
  have hcell1 : TauCeti.unitInterval.cellFin 25 x₁ = ⟨12, by decide⟩ := by
    apply Fin.ext
    rw [TauCeti.unitInterval.coe_cellFin,
      TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by decide)]
    exact ⟨by norm_num; exact hx₁_ge, by linarith⟩
  have hcell2 : TauCeti.unitInterval.cellFin 25 x₂ = ⟨12, by decide⟩ := by
    apply Fin.ext
    rw [TauCeti.unitInterval.coe_cellFin,
      TauCeti.unitInterval.cellIdx_eq_iff_of_succ_lt (by decide)]
    exact ⟨by linarith, by linarith⟩
  have hS_eq : ∀ y : unitInterval,
      symmKernelOfSymmMatrix G hG x₁ y = symmKernelOfSymmMatrix G hG x₂ y := fun y ↦ by
    simp only [symmKernelOfSymmMatrix_apply, hcell1, hcell2]
  have hW_int : ∀ x : unitInterval, Integrable (fun y : unitInterval ↦ W x y)
      (volume : Measure unitInterval) := fun x ↦
    Integrable.of_bound
      ((W.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) 1
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (W.mem_Icc x y).1]; exact (W.mem_Icc x y).2)
  have hS_int : ∀ x : unitInterval, Integrable (fun y : unitInterval ↦
      symmKernelOfSymmMatrix G hG x y) (volume : Measure unitInterval) := fun x ↦
    Integrable.of_bound
      (((symmKernelOfSymmMatrix G hG).measurable.comp
        (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
      (∑ i : Fin 25, ∑ j : Fin 25, |G i j|)
      (.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, symmKernelOfSymmMatrix_apply]
        have h1 : |G (TauCeti.unitInterval.cellFin 25 x) (TauCeti.unitInterval.cellFin 25 y)| ≤
            ∑ j : Fin 25, |G (TauCeti.unitInterval.cellFin 25 x) j| :=
          Finset.single_le_sum (f := fun j : Fin 25 ↦ |G (TauCeti.unitInterval.cellFin 25 x) j|)
            (fun j _ ↦ abs_nonneg _) (Finset.mem_univ _)
        have h2 : ∑ j : Fin 25, |G (TauCeti.unitInterval.cellFin 25 x) j| ≤
            ∑ i : Fin 25, ∑ j : Fin 25, |G i j| :=
          Finset.single_le_sum (f := fun i : Fin 25 ↦ ∑ j : Fin 25, |G i j|)
            (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ _)
        exact h1.trans h2)
  simp only [mul_one] at hx₁_eq hx₂_eq
  rw [integral_sub (hW_int x₁) (hS_int x₁), sub_eq_zero] at hx₁_eq
  rw [integral_sub (hW_int x₂) (hS_int x₂), sub_eq_zero] at hx₂_eq
  have hW1 : ∫ y : unitInterval, W x₁ y ∂(volume : Measure unitInterval) = 1 / 2 := by
    have hfun : (fun y : unitInterval ↦ W x₁ y) =
        fun y : unitInterval ↦ if (y : ℝ) < 1 / 2 then (1 : ℝ) else 0 := by
      ext y; rw [hW x₁ y, if_congr (and_iff_right hx₁_lt) rfl rfl]
    rw [hfun, integral_unitInterval_indicator_lt (by norm_num)]
  have hW2 : ∫ y : unitInterval, W x₂ y ∂(volume : Measure unitInterval) = 0 := by
    have hfun : (fun y : unitInterval ↦ W x₂ y) = fun _ ↦ (0 : ℝ) := by
      ext y; rw [hW x₂ y, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_lt.mpr hx₂_ge)]
    rw [hfun, integral_zero]
  have hS_int_eq : ∫ y : unitInterval, symmKernelOfSymmMatrix G hG x₁ y
      ∂(volume : Measure unitInterval) =
      ∫ y : unitInterval, symmKernelOfSymmMatrix G hG x₂ y ∂(volume : Measure unitInterval) :=
    integral_congr_ae (.of_forall hS_eq)
  linarith

end BlockwiseLipschitz

/-! ### 3. Simple-graph Matrix Bernstein concentration -/

section SimpleGraphMatrixBernstein

private abbrev symEdgeMat {N : ℕ} (i j : Fin N) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)

private lemma symEdgeMat_isSymm {N : ℕ} (i j : Fin N) : (symEdgeMat i j).IsSymm := by
  ext a b
  simp only [symEdgeMat, Matrix.transpose_apply, Matrix.add_apply, Matrix.single_apply]
  rw [add_comm]
  congr 1 <;> simp only [and_comm]

private lemma symEdgeMat_sq {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    (symEdgeMat i j) ^ 2 = Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ) := by
  rw [sq]; ext a b
  simp only [symEdgeMat, Matrix.mul_apply, Matrix.add_apply, Matrix.single_apply]
  by_cases ha : a = i
  · subst a
    by_cases hb : b = i
    · subst b; simp [hij.symm]
    · simp [hij, hij.symm]
  · by_cases ha' : a = j
    · subst a
      by_cases hb : b = j
      · subst b; simp [hij]
      · simp [hij, hij.symm]
    · simp [Ne.symm ha, Ne.symm ha']

private lemma norm_symEdgeMat_le_one {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    ‖symEdgeMat i j‖ ≤ 1 := by
  have : Nonempty (Fin N) := ⟨i⟩
  rw [(symEdgeMat_isSymm i j).norm_le_iff_lambdaMax_le 1]
  have hpsd_sub : ∀ s : ℝ, s = 1 ∨ s = -1 → (1 - s • symEdgeMat i j).PosSemidef := fun s hs ↦ by
    have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
               exact Matrix.isSymm_one.sub ((symEdgeMat_isSymm i j).smul s), fun x ↦ ?_⟩
    have h1 : x ⬝ᵥ x = ∑ k : Fin N, x k ^ 2 := by simp [dotProduct, sq]
    have hrow : ∀ a : Fin N, (symEdgeMat i j).mulVec x a =
        (if i = a then x j else 0) + (if j = a then x i else 0) := fun a ↦ by
      simp only [symEdgeMat, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.single_apply,
        add_mul, Finset.sum_add_distrib, ite_and, ite_mul, one_mul, zero_mul]
      by_cases hai : i = a <;> by_cases haj : j = a <;>
        simp [hai, haj, Finset.sum_ite_eq, Finset.mem_univ]
    have h2 : x ⬝ᵥ (symEdgeMat i j).mulVec x = 2 * x i * x j := by
      simp only [dotProduct, hrow, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      ring
    have hquad : star x ⬝ᵥ (1 - s • symEdgeMat i j).mulVec x =
        (∑ k : Fin N, x k ^ 2) - 2 * s * x i * x j := by
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, h1, h2]; ring
    rw [hquad]
    have hpair : x i ^ 2 + x j ^ 2 ≤ ∑ k : Fin N, x k ^ 2 := by
      simpa [Finset.sum_pair hij] using Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ ({i, j} : Finset (Fin N))) fun k _ _ ↦ sq_nonneg (x k)
    nlinarith [sq_nonneg (x i - s * x j)]
  have h1 : symEdgeMat i j ≤ (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [one_smul, Matrix.le_iff]; simpa only [one_smul] using hpsd_sub 1 (Or.inl rfl)
  have h2 : -symEdgeMat i j ≤ (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [one_smul, Matrix.le_iff, sub_neg_eq_add]
    simpa only [neg_smul, one_smul, sub_neg_eq_add] using hpsd_sub (-1) (Or.inr rfl)
  exact ⟨(symEdgeMat_isSymm i j).lambdaMax_le_iff_le_smul_one 1 |>.mpr h1,
    (symEdgeMat_isSymm i j).neg.lambdaMax_le_iff_le_smul_one 1 |>.mpr h2⟩

private lemma norm_diagonal_le_one {N : ℕ} [NeZero N] {d : Fin N → ℝ}
    (hd : ∀ i, d i ∈ Set.Icc (0 : ℝ) 1) : ‖Matrix.diagonal d‖ ≤ 1 := by
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  have hsymm : (Matrix.diagonal d).IsSymm := Matrix.isSymm_diagonal d
  rw [hsymm.norm_le_iff_lambdaMax_le 1]
  have h1 : Matrix.diagonal d ≤ (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [one_smul, Matrix.le_iff,
      show (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 - d i) by
        ext a b; simp only [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
        split_ifs <;> ring]
    exact Matrix.PosSemidef.diagonal fun i ↦ sub_nonneg.mpr (hd i).2
  have h2 : -Matrix.diagonal d ≤ (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
    rw [one_smul, Matrix.le_iff, sub_neg_eq_add,
      show (1 : Matrix (Fin N) (Fin N) ℝ) + Matrix.diagonal d = Matrix.diagonal (fun i ↦ 1 + d i) by
        ext a b; simp only [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
        split_ifs <;> ring]
    exact Matrix.PosSemidef.diagonal fun i ↦ add_nonneg zero_le_one (hd i).1
  exact ⟨hsymm.lambdaMax_le_iff_le_smul_one 1 |>.mpr h1,
    hsymm.neg.lambdaMax_le_iff_le_smul_one 1 |>.mpr h2⟩

private lemma integral_bernoulli_centered_sq {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u : unitInterval, ((if (u : ℝ) < c then (1 : ℝ) else 0) - c) ^ 2
      ∂(volume : Measure unitInterval) = c * (1 - c) := by
  have hfun : (fun u : unitInterval ↦ ((if (u : ℝ) < c then (1 : ℝ) else 0) - c) ^ 2) =
      fun u : unitInterval ↦ (1 - 2 * c) * (if (u : ℝ) < c then (1 : ℝ) else 0) + c ^ 2 := by
    ext u; split_ifs <;> ring
  rw [hfun]
  have hmeas : Measurable (fun u : unitInterval ↦ if (u : ℝ) < c then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt continuous_subtype_val.measurable measurable_const)
      measurable_const measurable_const
  have hint : Integrable (fun u : unitInterval ↦ if (u : ℝ) < c then (1 : ℝ) else 0)
      (volume : Measure unitInterval) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun u ↦ by split_ifs <;> simp)
  rw [integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    integral_unitInterval_indicator_lt hc, integral_const, probReal_univ, one_smul]
  ring

private lemma variance_sum_le_smul_one {N : ℕ} {κ : ℝ} (hκ0 : 0 < κ)
    {c : {p : Fin N × Fin N // p.1 < p.2} → ℝ} (hc0 : ∀ p, 0 ≤ c p) (hcκ : ∀ p, c p ≤ κ) :
    ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        (c p * (1 - c p)) •
          (Matrix.single p.1.1 p.1.1 (1 : ℝ) + Matrix.single p.1.2 p.1.2 (1 : ℝ)) ≤
      (κ * (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  let ι := {p : Fin N × Fin N // p.1 < p.2}
  let d : Fin N → ℝ := fun k ↦
    ∑ p : ι, c p * (1 - c p) * ((if p.1.1 = k then (1 : ℝ) else 0) +
      (if p.1.2 = k then (1 : ℝ) else 0))
  have hsum_eq : ∑ p : ι, (c p * (1 - c p)) •
      (Matrix.single p.1.1 p.1.1 (1 : ℝ) + Matrix.single p.1.2 p.1.2 (1 : ℝ)) =
      Matrix.diagonal d := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.single_apply,
      Matrix.diagonal_apply, smul_eq_mul, d]
    by_cases hab : a = b
    · subst a; simp only [↓reduceIte, and_self]
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have h1 : ¬ (p.1.1 = a ∧ p.1.1 = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
      have h2 : ¬ (p.1.2 = a ∧ p.1.2 = b) := fun ⟨h1, h2⟩ ↦ hab (h1.symm.trans h2)
      simp [h1, h2]
  rw [hsum_eq, Matrix.le_iff,
    show (κ * (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) - Matrix.diagonal d =
        Matrix.diagonal (fun k ↦ κ * (N : ℝ) - d k) by
      ext a b; simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
        Matrix.diagonal_apply, smul_eq_mul]; split_ifs <;> ring]
  refine Matrix.PosSemidef.diagonal fun k ↦ sub_nonneg.mpr ?_
  have hterm_le : ∀ p : ι, c p * (1 - c p) * ((if p.1.1 = k then (1 : ℝ) else 0) +
      (if p.1.2 = k then (1 : ℝ) else 0)) ≤
      κ * (if p.1.1 = k ∨ p.1.2 = k then (1 : ℝ) else 0) := fun p ↦ by
    have hc_le : c p * (1 - c p) ≤ κ := by nlinarith [hc0 p, hcκ p]
    by_cases h1 : p.1.1 = k
    · have h2 : p.1.2 ≠ k := fun h ↦ p.2.ne (h1.trans h.symm)
      simp [h1, h2, hc_le]
    · by_cases h2 : p.1.2 = k <;> simp [h1, h2, hc_le]
  calc d k
      ≤ ∑ p : ι, κ * (if p.1.1 = k ∨ p.1.2 = k then (1 : ℝ) else 0) :=
        Finset.sum_le_sum fun p _ ↦ hterm_le p
    _ = κ * (#(Finset.univ.filter fun p : ι ↦ p.1.1 = k ∨ p.1.2 = k) : ℝ) := by
        rw [← Finset.mul_sum, Finset.sum_boole]
    _ ≤ κ * (N : ℝ) := by
        refine mul_le_mul_of_nonneg_left ?_ hκ0.le
        let f : ι → Fin N := fun p ↦ if p.1.1 = k then p.1.2 else p.1.1
        have hinj : Set.InjOn f (Finset.univ.filter fun p : ι ↦ p.1.1 = k ∨ p.1.2 = k) := by
          rintro p hp q hq hpq
          simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
          dsimp only [f] at hpq
          rcases hp with hp1 | hp2 <;> rcases hq with hq1 | hq2
          · exact Subtype.ext (Prod.ext (hp1.trans hq1.symm) (by simpa [hp1, hq1] using hpq))
          · have hq1' : q.1.1 ≠ k := fun h ↦ q.2.ne (h.trans hq2.symm)
            have : p.1.2 = q.1.1 := by simpa [hp1, hq1'] using hpq
            exact absurd (lt_trans (hp1 ▸ p.2) (this ▸ hq2 ▸ q.2)) (lt_irrefl k)
          · have hp1' : p.1.1 ≠ k := fun h ↦ p.2.ne (h.trans hp2.symm)
            have : p.1.1 = q.1.2 := by simpa [hp1', hq1] using hpq
            exact absurd (lt_trans (hq1 ▸ q.2) (this.symm ▸ hp2 ▸ p.2)) (lt_irrefl k)
          · have hp1' : p.1.1 ≠ k := fun h ↦ p.2.ne (h.trans hp2.symm)
            have hq1' : q.1.1 ≠ k := fun h ↦ q.2.ne (h.trans hq2.symm)
            exact Subtype.ext (Prod.ext (by simpa [hp1', hq1'] using hpq) (hp2.trans hq2.symm))
        have hcard : #(Finset.univ.filter fun p : ι ↦ p.1.1 = k ∨ p.1.2 = k) ≤ N := by
          rw [← Finset.card_image_of_injOn hinj]
          exact (Finset.card_le_card (Finset.subset_univ _)).trans_eq (Fintype.card_fin N)
        exact_mod_cast hcard

private lemma simpleGraph_matrix_decomp {N : ℕ} {E : Type*} (pair : Fin N → Fin N → E)
    (hpair_symm : ∀ i j, pair i j = pair j i) {κ : ℝ} (hκ0 : 0 < κ)
    (Wmat : Matrix (Fin N) (Fin N) ℝ) (hWsymm : Wmat.IsSymm) (ωE : E → unitInterval) :
    κ⁻¹ • (Matrix.of fun i j : Fin N ↦
        if i ≠ j ∧ (ωE (pair i j) : ℝ) < κ * Wmat i j then (1 : ℝ) else 0) - Wmat =
      κ⁻¹ • (∑ p : {p : Fin N × Fin N // p.1 < p.2},
        ((if (ωE (pair p.1.1 p.1.2) : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
          κ * Wmat p.1.1 p.1.2) • symEdgeMat p.1.1 p.1.2) -
        Matrix.diagonal (fun i ↦ Wmat i i) := by
  ext a b
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.sum_apply,
    Matrix.diagonal_apply, smul_eq_mul, symEdgeMat, Matrix.add_apply, Matrix.single_apply]
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Finset.sum_eq_single ⟨(a, b), hab⟩]
    · simp only [hab.ne, ↓reduceIte, and_self, and_false, add_zero, mul_one, ne_eq,
        not_false_eq_true, true_and, sub_zero]
      field_simp [hκ0.ne']
    · intro p _ hp
      have h1 : ¬ (p.1.1 = a ∧ p.1.2 = b) := fun ⟨h1, h2⟩ ↦ hp (Subtype.ext (Prod.ext h1 h2))
      have h2 : ¬ (p.1.2 = a ∧ p.1.1 = b) := fun ⟨h1, h2⟩ ↦ not_lt_of_gt hab (h1 ▸ h2 ▸ p.2)
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hsum : ∑ p : {p : Fin N × Fin N // p.1 < p.2},
        ((if (ωE (pair p.1.1 p.1.2) : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
          κ * Wmat p.1.1 p.1.2) *
          ((if p.1.1 = a ∧ p.1.2 = a then (1 : ℝ) else 0) +
            (if p.1.2 = a ∧ p.1.1 = a then (1 : ℝ) else 0)) = 0 :=
      Finset.sum_eq_zero fun p _ ↦ by
        have h1 : ¬ (p.1.1 = a ∧ p.1.2 = a) := fun ⟨h1, h2⟩ ↦ p.2.ne (h1.trans h2.symm)
        have h2 : ¬ (p.1.2 = a ∧ p.1.1 = a) := fun ⟨h1, h2⟩ ↦ p.2.ne (h2.trans h1.symm)
        simp [h1, h2]
    rw [hsum]; simp
  · rw [Finset.sum_eq_single ⟨(b, a), hba⟩]
    · rw [Matrix.IsSymm.apply hWsymm a b, hpair_symm b a]
      simp only [hba.ne', ↓reduceIte, and_self, and_false, zero_add, mul_one, ne_eq,
        not_false_eq_true, true_and, sub_zero]
      field_simp [hκ0.ne']
    · intro p _ hp
      have h1 : ¬ (p.1.1 = a ∧ p.1.2 = b) := fun ⟨h1, h2⟩ ↦ not_lt_of_gt hba (h1 ▸ h2 ▸ p.2)
      have h2 : ¬ (p.1.2 = a ∧ p.1.1 = b) := fun ⟨h1, h2⟩ ↦ hp (Subtype.ext (Prod.ext h2 h1))
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h

private lemma integral_bernoulli_centered_zero {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ u : unitInterval, ((if (u : ℝ) < c then (1 : ℝ) else 0) - c)
      ∂(volume : Measure unitInterval) = 0 := by
  have hmeas : Measurable (fun u : unitInterval ↦ if (u : ℝ) < c then (1 : ℝ) else 0) :=
    Measurable.ite (measurableSet_lt continuous_subtype_val.measurable measurable_const)
      measurable_const measurable_const
  have hi : Integrable (fun u : unitInterval ↦ if (u : ℝ) < c then (1 : ℝ) else 0)
      (volume : Measure unitInterval) :=
    Integrable.of_bound hmeas.aestronglyMeasurable 1 (.of_forall fun u ↦ by split_ifs <;> simp)
  rw [integral_sub hi (integrable_const _), integral_unitInterval_indicator_lt hc,
    integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]

private lemma edgeTerm_integral_zero {N : ℕ} {E : Type*} [Fintype E] (e : E) (i j : Fin N)
    {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ωE : E → unitInterval,
      (((if (ωE e : ℝ) < c then (1 : ℝ) else 0) - c) • symEdgeMat i j)
      ∂(Measure.pi fun _ : E ↦ (volume : Measure unitInterval)) = 0 := by
  have hξ_meas : Measurable (fun u : unitInterval ↦ (if (u : ℝ) < c then (1 : ℝ) else 0) - c) :=
    (Measurable.ite (measurableSet_lt continuous_subtype_val.measurable measurable_const)
      measurable_const measurable_const).sub measurable_const
  rw [integral_smul_const, integral_pi_eval e hξ_meas, integral_bernoulli_centered_zero hc,
    zero_smul]

private lemma edgeTerm_sq_integral {N : ℕ} {E : Type*} [Fintype E] (e : E) {i j : Fin N}
    (hij : i ≠ j) {c : ℝ} (hc : c ∈ Set.Icc (0 : ℝ) 1) :
    ∫ ωE : E → unitInterval,
      (((if (ωE e : ℝ) < c then (1 : ℝ) else 0) - c) • symEdgeMat i j) ^ 2
      ∂(Measure.pi fun _ : E ↦ (volume : Measure unitInterval)) =
      (c * (1 - c)) • (Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ)) := by
  have hξ_meas : Measurable (fun u : unitInterval ↦ (if (u : ℝ) < c then (1 : ℝ) else 0) - c) :=
    (Measurable.ite (measurableSet_lt continuous_subtype_val.measurable measurable_const)
      measurable_const measurable_const).sub measurable_const
  have hsq : ∀ ωE : E → unitInterval,
      (((if (ωE e : ℝ) < c then (1 : ℝ) else 0) - c) • symEdgeMat i j) ^ 2 =
      (((if (ωE e : ℝ) < c then (1 : ℝ) else 0) - c) ^ 2) •
        (Matrix.single i i (1 : ℝ) + Matrix.single j j (1 : ℝ)) := fun ωE ↦ by
    rw [sq, smul_mul_smul_comm, ← sq, ← sq, symEdgeMat_sq hij]
  simp_rw [hsq]
  rw [integral_smul_const, integral_pi_eval e (hξ_meas.pow_const 2),
    integral_bernoulli_centered_sq hc]

private lemma simpleGraph_bernstein_V_props {N : ℕ} [NeZero N] {κ : ℝ} (hκ0 : 0 < κ) :
    let V : Matrix (Fin N) (Fin N) ℝ := (κ * (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ)
    V.PosSemidef ∧ V ≠ 0 ∧ ‖V‖ = κ * (N : ℝ) ∧ V.intrinsicDim = (N : ℝ) := by
  have : Nonempty (Fin N) := ⟨⟨0, NeZero.pos N⟩⟩
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hκN : 0 < κ * (N : ℝ) := mul_pos hκ0 hNpos
  intro V
  have hV_psd : V.PosSemidef := Matrix.PosSemidef.one.smul hκN.le
  have hV_ne : V ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦
      M ⟨0, NeZero.pos N⟩ ⟨0, NeZero.pos N⟩) h0
    simp only [V, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.zero_apply] at h00
    linarith
  have hV_norm : ‖V‖ = κ * (N : ℝ) := by
    rw [← hV_psd.lambdaMax_eq_norm, Matrix.isSymm_one.lambdaMax_smul hκN.le,
      Matrix.lambdaMax_one, mul_one]
  have hV_idim : V.intrinsicDim = (N : ℝ) := by
    rw [Matrix.intrinsicDim_smul_of_pos _ hκN, Matrix.intrinsicDim_one, Fintype.card_fin]
  exact ⟨hV_psd, hV_ne, hV_norm, hV_idim⟩

private def simpleGraphEdgeTerm {N : ℕ} {E : Type*} (pair : Fin N → Fin N → E)
    (κ : ℝ) (Wmat : Matrix (Fin N) (Fin N) ℝ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) (ωE : E → unitInterval) : Matrix (Fin N) (Fin N) ℝ :=
  ((if (ωE (pair p.1.1 p.1.2) : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
    κ * Wmat p.1.1 p.1.2) • symEdgeMat p.1.1 p.1.2

private lemma simpleGraphEdgeTerm_aemeasurable {N : ℕ} {E : Type*} [Fintype E]
    (pair : Fin N → Fin N → E) (κ : ℝ) (Wmat : Matrix (Fin N) (Fin N) ℝ)
    (p : {p : Fin N × Fin N // p.1 < p.2}) :
    AEMeasurable (simpleGraphEdgeTerm pair κ Wmat p)
      (Measure.pi fun _ : E ↦ (volume : Measure unitInterval)) := by
  have hξ : Measurable (fun u : unitInterval ↦
      (if (u : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) - κ * Wmat p.1.1 p.1.2) :=
    (Measurable.ite (measurableSet_lt continuous_subtype_val.measurable measurable_const)
      measurable_const measurable_const).sub measurable_const
  exact ((hξ.comp (measurable_pi_apply (pair p.1.1 p.1.2))).smul_const
    (symEdgeMat p.1.1 p.1.2)).aemeasurable

private lemma simpleGraphEdgeTerm_iIndepFun {N : ℕ} {E : Type*} [Fintype E]
    (pair : Fin N → Fin N → E)
    (hpair_inj : Set.InjOn (fun p : Fin N × Fin N ↦ pair p.1 p.2) {p | p.1 < p.2})
    (κ : ℝ) (Wmat : Matrix (Fin N) (Fin N) ℝ) :
    iIndepFun (simpleGraphEdgeTerm pair κ Wmat)
      (Measure.pi fun _ : E ↦ (volume : Measure unitInterval)) := by
  have hembed : Function.Injective (fun p : {p : Fin N × Fin N // p.1 < p.2} ↦ pair p.1.1 p.1.2) :=
    fun p q hpq ↦ Subtype.ext (hpair_inj p.2 q.2 hpq)
  have hmeas : ∀ p : {p : Fin N × Fin N // p.1 < p.2},
      Measurable (fun u : unitInterval ↦
        ((if (u : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) - κ * Wmat p.1.1 p.1.2) •
          symEdgeMat p.1.1 p.1.2) := fun p ↦
    ((Measurable.ite (measurableSet_lt continuous_subtype_val.measurable measurable_const)
      measurable_const measurable_const).sub measurable_const).smul_const _
  have hpi : iIndepFun (fun (e : E) (ωE : E → unitInterval) ↦ ωE e)
      (Measure.pi fun _ : E ↦ (volume : Measure unitInterval)) :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  exact (hpi.precomp hembed).comp
    (fun p (u : unitInterval) ↦ ((if (u : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
      κ * Wmat p.1.1 p.1.2) • symEdgeMat p.1.1 p.1.2) hmeas

private lemma simpleGraphEdgeTerm_norm_le {N : ℕ} {E : Type*}
    (pair : Fin N → Fin N → E) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (Wmat : Matrix (Fin N) (Fin N) ℝ) (hW01 : ∀ i j, Wmat i j ∈ Set.Icc (0 : ℝ) 1)
    (p : {p : Fin N × Fin N // p.1 < p.2}) (ωE : E → unitInterval) :
    ‖simpleGraphEdgeTerm pair κ Wmat p ωE‖ ≤ 1 := by
  unfold simpleGraphEdgeTerm
  rw [norm_smul, Real.norm_eq_abs]
  have hc0 : 0 ≤ κ * Wmat p.1.1 p.1.2 := mul_nonneg hκ0.le (hW01 _ _).1
  have hc1 : κ * Wmat p.1.1 p.1.2 ≤ 1 :=
    (mul_le_mul_of_nonneg_left (hW01 _ _).2 hκ0.le).trans (by linarith)
  have hξ_le : |(if (ωE (pair p.1.1 p.1.2) : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
      κ * Wmat p.1.1 p.1.2| ≤ 1 := by
    split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  exact (mul_le_mul hξ_le (norm_symEdgeMat_le_one p.2.ne) (norm_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

private lemma simpleGraphEdgeTerm_var_le {N : ℕ} {E : Type*} [Fintype E]
    (pair : Fin N → Fin N → E) {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (Wmat : Matrix (Fin N) (Fin N) ℝ) (hW01 : ∀ i j, Wmat i j ∈ Set.Icc (0 : ℝ) 1) :
    ∑ p ∈ (Finset.univ : Finset {p : Fin N × Fin N // p.1 < p.2}),
        ∫ ωE, (simpleGraphEdgeTerm pair κ Wmat p ωE) ^ 2
          ∂(Measure.pi fun _ : E ↦ (volume : Measure unitInterval)) ≤
      (κ * (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ) := by
  have hc01 : ∀ p : {p : Fin N × Fin N // p.1 < p.2}, κ * Wmat p.1.1 p.1.2 ∈ Set.Icc (0 : ℝ) 1 :=
    fun p ↦ ⟨mul_nonneg hκ0.le (hW01 _ _).1,
      (mul_le_mul_of_nonneg_left (hW01 _ _).2 hκ0.le).trans (by linarith)⟩
  have hsum_eq :
      ∑ p ∈ (Finset.univ : Finset {p : Fin N × Fin N // p.1 < p.2}),
          ∫ ωE, (simpleGraphEdgeTerm pair κ Wmat p ωE) ^ 2
            ∂(Measure.pi fun _ : E ↦ (volume : Measure unitInterval)) =
        ∑ p : {p : Fin N × Fin N // p.1 < p.2},
          (κ * Wmat p.1.1 p.1.2 * (1 - κ * Wmat p.1.1 p.1.2)) •
            (Matrix.single p.1.1 p.1.1 (1 : ℝ) + Matrix.single p.1.2 p.1.2 (1 : ℝ)) :=
    Finset.sum_congr rfl fun p _ ↦
      edgeTerm_sq_integral (pair p.1.1 p.1.2) p.2.ne (hc01 p)
  rw [hsum_eq]
  exact variance_sum_le_smul_one hκ0 (fun p ↦ (hc01 p).1)
    (fun p ↦ by nlinarith [(hW01 p.1.1 p.1.2).2])

private lemma simpleGraph_bernstein_tail_le {N : ℕ} [NeZero N] {E : Type*} [Fintype E]
    (pair : Fin N → Fin N → E)
    (hpair_inj : Set.InjOn (fun p : Fin N × Fin N ↦ pair p.1 p.2) {p | p.1 < p.2})
    {κ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (Wmat : Matrix (Fin N) (Fin N) ℝ) (hW01 : ∀ i j, Wmat i j ∈ Set.Icc (0 : ℝ) 1)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : E ↦ (volume : Measure unitInterval)).real
      {ωE | t ≤ ‖∑ p : {p : Fin N × Fin N // p.1 < p.2},
        ((if (ωE (pair p.1.1 p.1.2) : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
          κ * Wmat p.1.1 p.1.2) • symEdgeMat p.1.1 p.1.2‖} ≤
      4 * (N : ℝ) * Real.exp (-(t ^ 2 / 2) / (κ * (N : ℝ) + t / 3)) := by
  have hc01 : ∀ p : {p : Fin N × Fin N // p.1 < p.2}, κ * Wmat p.1.1 p.1.2 ∈ Set.Icc (0 : ℝ) 1 :=
    fun p ↦ ⟨mul_nonneg hκ0.le (hW01 _ _).1,
      (mul_le_mul_of_nonneg_left (hW01 _ _).2 hκ0.le).trans (by linarith)⟩
  obtain ⟨hV_psd, hV_ne, hV_norm, hV_idim⟩ := simpleGraph_bernstein_V_props (N := N) hκ0
  have hbern := Matrix.intrinsic_matrix_bernstein_norm
    (Z := simpleGraphEdgeTerm pair κ Wmat)
    (s_idx := (Finset.univ : Finset {p : Fin N × Fin N // p.1 < p.2}))
    (b := (1 : ℝ))
    (V := (κ * (N : ℝ)) • (1 : Matrix (Fin N) (Fin N) ℝ))
    (s := t)
    (simpleGraphEdgeTerm_iIndepFun pair hpair_inj κ Wmat)
    (simpleGraphEdgeTerm_aemeasurable pair κ Wmat)
    zero_le_one
    (fun p _ ↦ .of_forall fun _ ↦ (symEdgeMat_isSymm p.1.1 p.1.2).smul _)
    (fun p _ ↦ edgeTerm_integral_zero (pair p.1.1 p.1.2) p.1.1 p.1.2 (hc01 p))
    (fun p _ ↦ .of_forall fun ωE ↦ simpleGraphEdgeTerm_norm_le pair hκ0 hκ1 Wmat hW01 p ωE)
    hV_psd
    (simpleGraphEdgeTerm_var_le pair hκ0 hκ1 Wmat hW01)
    ht
    (Or.inr hV_ne)
  rw [hV_norm, hV_idim, one_mul] at hbern
  exact hbern

private lemma simpleGraph_bernstein_arith {N : ℕ} {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hN : 2 ≤ N)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64) :
    let L₀ : ℝ := Real.log (2 * (N : ℝ) / δ)
    let t : ℝ := Real.sqrt ((7 / 2) * κ * (N : ℝ) * L₀)
    (0 ≤ t) ∧
      ((κ * (N : ℝ))⁻¹ * t + (N : ℝ)⁻¹ ≤ Real.sqrt (4 * κ⁻¹ * L₀ / (N : ℝ))) ∧
      (4 * (N : ℝ) * Real.exp (-(t ^ 2 / 2) / (κ * (N : ℝ) + t / 3)) ≤ δ) := by
  intro L₀ t
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h4e : 4 * Real.exp 1 < 2 * (N : ℝ) / δ := by
    rw [lt_div_iff₀ hδ0]
    have h1 := mul_lt_mul_of_pos_left hδ1 (show (0 : ℝ) < 4 * Real.exp 1 by positivity)
    have h2 : 4 * Real.exp 1 * Real.exp (-1) = 4 := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    linarith
  have hL0_gt1 : 1 < L₀ := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1])
  have hL0_gt_log4 : Real.log 4 < L₀ :=
    Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp one_ne_zero])
  have ht_sq : t ^ 2 = (7 / 2) * κ * (N : ℝ) * L₀ := Real.sq_sqrt (by positivity)
  have h64 : 64 * L₀ ≤ κ * (N : ℝ) := by
    have := (div_le_iff₀ (mul_pos hκ0 hNpos)).mp hsmall; linarith
  refine ⟨Real.sqrt_nonneg _, ?_, ?_⟩
  · have hdiag : (N : ℝ)⁻¹ ≤ (1 / 8) * Real.sqrt (κ⁻¹ * L₀ / (N : ℝ)) := by
      have hsq : ((N : ℝ)⁻¹) ^ 2 ≤ ((1 / 8) * Real.sqrt (κ⁻¹ * L₀ / (N : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), inv_pow]
        have h64κ : 64 * κ ≤ (N : ℝ) * L₀ := by nlinarith
        have hL : ((N : ℝ) ^ 2)⁻¹ = 1 / ((N : ℝ) * (N : ℝ)) := by ring
        have hR : (1 / 8 : ℝ) ^ 2 * (κ⁻¹ * L₀ / (N : ℝ)) = L₀ / (64 * κ * (N : ℝ)) := by
          field_simp [hκ0.ne', hNpos.ne']; ring
        rw [hL, hR, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      exact le_of_sq_le_sq hsq (by positivity)
    have hterm1 : (κ * (N : ℝ))⁻¹ * t =
        Real.sqrt (7 / 2) * Real.sqrt (κ⁻¹ * L₀ / (N : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 7 / 2),
        ← Real.sqrt_sq (inv_nonneg.mpr (mul_nonneg hκ0.le hNpos.le)),
        ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hκ0.ne', hNpos.ne']
    have h15 : Real.sqrt (7 / 2) ≤ 15 / 8 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have h4 : Real.sqrt (4 * κ⁻¹ * L₀ / (N : ℝ)) = 2 * Real.sqrt (κ⁻¹ * L₀ / (N : ℝ)) := by
      rw [show 4 * κ⁻¹ * L₀ / (N : ℝ) = 4 * (κ⁻¹ * L₀ / (N : ℝ)) by ring,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [hterm1, h4]; nlinarith [Real.sqrt_nonneg (κ⁻¹ * L₀ / (N : ℝ))]
  · have ht3 : t / 3 ≤ (1 / 10) * (κ * (N : ℝ)) := by
      have hsq : (t / 3) ^ 2 ≤ ((1 / 10) * (κ * (N : ℝ))) ^ 2 := by
        rw [div_pow, ht_sq]; nlinarith [mul_pos hκ0 hNpos]
      exact le_of_sq_le_sq hsq (by positivity)
    have hexp_ge : (3 / 2) * L₀ ≤ (t ^ 2 / 2) / (κ * (N : ℝ) + t / 3) := by
      rw [ht_sq, le_div_iff₀ (by positivity)]; nlinarith [mul_pos hκ0 hNpos]
    have hlog4N : Real.log (4 * (N : ℝ) / δ) ≤ (3 / 2) * L₀ := by
      have hsplit : Real.log (4 * (N : ℝ) / δ) = Real.log 2 + L₀ := by
        rw [show 4 * (N : ℝ) / δ = 2 * (2 * (N : ℝ) / δ) by ring,
          Real.log_mul two_ne_zero (by positivity)]
      have h2log2 : 2 * Real.log 2 = Real.log 4 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hexp_le : Real.exp (-(t ^ 2 / 2) / (κ * (N : ℝ) + t / 3)) ≤ δ / (4 * (N : ℝ)) := by
      rw [show -(t ^ 2 / 2) / (κ * (N : ℝ) + t / 3) = -((t ^ 2 / 2) / (κ * (N : ℝ) + t / 3)) by
        ring, Real.exp_neg]
      calc (Real.exp ((t ^ 2 / 2) / (κ * (N : ℝ) + t / 3)))⁻¹
          ≤ (Real.exp (Real.log (4 * (N : ℝ) / δ)))⁻¹ :=
            inv_anti₀ (Real.exp_pos _) (Real.exp_le_exp.mpr (hlog4N.trans hexp_ge))
        _ = δ / (4 * (N : ℝ)) := by rw [Real.exp_log (by positivity), inv_div]
    calc 4 * (N : ℝ) * Real.exp (-(t ^ 2 / 2) / (κ * (N : ℝ) + t / 3))
        ≤ 4 * (N : ℝ) * (δ / (4 * (N : ℝ))) := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = δ := by field_simp [hNpos.ne']

private lemma probReal_simpleGraph_sub_weighted_l2OpNorm_le_aux
    {N : ℕ} [NeZero N] {E : Type*} [Fintype E]
    (pair : Fin N → Fin N → E) (hpair_symm : ∀ i j, pair i j = pair j i)
    (hpair_inj : Set.InjOn (fun p : Fin N × Fin N ↦ pair p.1 p.2) {p | p.1 < p.2})
    {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1))
    (hN : 2 ≤ N) (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64)
    (Wmat : Matrix (Fin N) (Fin N) ℝ) (hWsymm : Wmat.IsSymm)
    (hW01 : ∀ i j, Wmat i j ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : E ↦ (volume : Measure unitInterval)).real
      {ωE | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • (Matrix.of fun i j : Fin N ↦
          if i ≠ j ∧ (ωE (pair i j) : ℝ) < κ * Wmat i j then (1 : ℝ) else 0) - Wmat‖} ≤ δ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  obtain ⟨ht0, hcomb, htail_le⟩ := simpleGraph_bernstein_arith hκ0 hκ1 hδ0 hδ1 hN hsmall
  set t : ℝ := Real.sqrt ((7 / 2) * κ * (N : ℝ) * Real.log (2 * (N : ℝ) / δ))
  have hsub : {ωE : E → unitInterval |
        Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
          (N : ℝ)⁻¹ * ‖κ⁻¹ • (Matrix.of fun i j : Fin N ↦
            if i ≠ j ∧ (ωE (pair i j) : ℝ) < κ * Wmat i j then (1 : ℝ) else 0) - Wmat‖} ⊆
      {ωE | t ≤ ‖∑ p : {p : Fin N × Fin N // p.1 < p.2},
        ((if (ωE (pair p.1.1 p.1.2) : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
          κ * Wmat p.1.1 p.1.2) • symEdgeMat p.1.1 p.1.2‖} := by
    intro ωE hωE
    change Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) < _ at hωE
    change t ≤ _
    by_contra hlt; push Not at hlt
    rw [simpleGraph_matrix_decomp pair hpair_symm hκ0 Wmat hWsymm ωE] at hωE
    have hnorm : ‖κ⁻¹ • (∑ p : {p : Fin N × Fin N // p.1 < p.2},
        ((if (ωE (pair p.1.1 p.1.2) : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
          κ * Wmat p.1.1 p.1.2) • symEdgeMat p.1.1 p.1.2) -
        Matrix.diagonal (fun i ↦ Wmat i i)‖ ≤ κ⁻¹ * t + 1 := by
      have h1 := norm_sub_le (κ⁻¹ • (∑ p : {p : Fin N × Fin N // p.1 < p.2},
        ((if (ωE (pair p.1.1 p.1.2) : ℝ) < κ * Wmat p.1.1 p.1.2 then (1 : ℝ) else 0) -
          κ * Wmat p.1.1 p.1.2) • symEdgeMat p.1.1 p.1.2))
        (Matrix.diagonal fun i ↦ Wmat i i)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hκ0)] at h1
      have h2 := mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hκ0.le)
      have h3 := norm_diagonal_le_one fun i ↦ hW01 i i
      linarith
    have hscaled := (mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hNpos.le)).trans_eq
      (by rw [mul_inv]; ring : (N : ℝ)⁻¹ * (κ⁻¹ * t + 1) = (κ * (N : ℝ))⁻¹ * t + (N : ℝ)⁻¹)
    linarith
  exact (measureReal_mono hsub).trans
    ((simpleGraph_bernstein_tail_le pair hpair_inj hκ0 hκ1 Wmat hW01 ht0).trans htail_le)

private lemma injOn_minMax {N : ℕ} :
    Set.InjOn (fun p : Fin N × Fin N ↦ (min p.1 p.2, max p.1 p.2)) {p | p.1 < p.2} := by
  intro p hp q hq hpq
  have hp' : p.1 < p.2 := hp; have hq' : q.1 < q.2 := hq
  exact (Prod.ext (min_eq_left hp'.le) (max_eq_right hp'.le)).symm.trans
    (hpq.trans (Prod.ext (min_eq_left hq'.le) (max_eq_right hq'.le)))

private lemma injOn_sym2Mk {N : ℕ} :
    Set.InjOn (fun p : Fin N × Fin N ↦ s(p.1, p.2)) {p | p.1 < p.2} := by
  intro p hp q hq hpq
  have hp' : p.1 < p.2 := hp; have hq' : q.1 < q.2 := hq
  rcases Sym2.eq_iff.mp hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Prod.ext h1 h2
  · exact absurd (lt_trans hp' (h2 ▸ h1 ▸ hq')) (lt_irrefl _)

/-- Conditional Matrix Bernstein concentration bound for the scaled adjacency matrix of a sampled
simple graph relative to its deterministic probability matrix `Wmat`, indexed on
`Fin N × Fin N → unitInterval` (`lemma:avella`, `eq:rho'(N)`). -/
theorem probReal_simpleGraph_sub_weighted_l2OpNorm_le
    {N : ℕ} [NeZero N] {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hN : 2 ≤ N)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64)
    (Wmat : Matrix (Fin N) (Fin N) ℝ) (hWsymm : Wmat.IsSymm)
    (hW01 : ∀ i j, Wmat i j ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Fin N × Fin N ↦ (volume : Measure unitInterval)).real
      {ωE | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • (Matrix.of fun i j : Fin N ↦
          if i ≠ j ∧ (ωE (min i j, max i j) : ℝ) < κ * Wmat i j then (1 : ℝ) else 0) - Wmat‖} ≤
      δ :=
  probReal_simpleGraph_sub_weighted_l2OpNorm_le_aux (fun i j ↦ (min i j, max i j))
    (fun i j ↦ by simp [min_comm, max_comm]) injOn_minMax hκ0 hκ1 hδ0 hδ1 hN hsmall Wmat hWsymm
    hW01

/-- Conditional Matrix Bernstein concentration bound for the scaled adjacency matrix of a sampled
simple graph relative to its deterministic probability matrix `Wmat`, indexed on
`Sym2 (Fin N) → unitInterval` (matching `Defs_Sampling.lean`). -/
theorem probReal_simpleGraph_sub_weighted_l2OpNorm_sym2_le
    {N : ℕ} [NeZero N] {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hN : 2 ≤ N)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64)
    (Wmat : Matrix (Fin N) (Fin N) ℝ) (hWsymm : Wmat.IsSymm)
    (hW01 : ∀ i j, Wmat i j ∈ Set.Icc (0 : ℝ) 1) :
    (Measure.pi fun _ : Sym2 (Fin N) ↦ (volume : Measure unitInterval)).real
      {ωE | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • (Matrix.of fun i j : Fin N ↦
          if i ≠ j ∧ (ωE s(i, j) : ℝ) < κ * Wmat i j then (1 : ℝ) else 0) - Wmat‖} ≤ δ :=
  probReal_simpleGraph_sub_weighted_l2OpNorm_le_aux (fun i j ↦ s(i, j))
    (fun _ _ ↦ Sym2.eq_swap) injOn_sym2Mk hκ0 hκ1 hδ0 hδ1 hN hsmall Wmat hWsymm hW01

private lemma probReal_prod_simpleGraph_sub_weighted_l2OpNorm_le_aux
    (W : TauCeti.DenseGraphLimits.Graphon unitInterval (volume : Measure unitInterval))
    {N : ℕ} [NeZero N] {E : Type*} [Fintype E]
    (pair : Fin N → Fin N → E) (hpair_symm : ∀ i j, pair i j = pair j i)
    (hpair_inj : Set.InjOn (fun p : Fin N × Fin N ↦ pair p.1 p.2) {p | p.1 < p.2})
    {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1) (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1))
    (hN : 2 ≤ N) (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64) :
    ((Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : E ↦ (volume : Measure unitInterval))).real
      {ω | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • (Matrix.of fun i j : Fin N ↦
          if i ≠ j ∧ (ω.2 (pair i j) : ℝ) <
              κ * W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)
            then (1 : ℝ) else 0) -
          (Matrix.of fun i j : Fin N ↦
            W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1))‖} ≤ δ := by
  set μV : Measure (Fin N → unitInterval) :=
    Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)
  set μE : Measure (E → unitInterval) := Measure.pi fun _ : E ↦ (volume : Measure unitInterval)
  let W_u : (Fin N → unitInterval) × (E → unitInterval) → Matrix (Fin N) (Fin N) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦ W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)
  let A_u : (Fin N → unitInterval) × (E → unitInterval) → Matrix (Fin N) (Fin N) ℝ :=
    fun ω ↦ Matrix.of fun i j ↦
      if i ≠ j ∧ (ω.2 (pair i j) : ℝ) <
          κ * W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)
        then (1 : ℝ) else 0
  have hW_entry : ∀ i j : Fin N, Measurable (fun ω : (Fin N → unitInterval) × (E → unitInterval) ↦
      W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)) := fun i j ↦
    W.measurable.comp (((TauCeti.measurable_orderStatistic i).comp measurable_fst).prodMk
      ((TauCeti.measurable_orderStatistic j).comp measurable_fst))
  have hW_meas : Measurable W_u :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ hW_entry i j
  have hA_meas : Measurable A_u :=
    measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ by
      by_cases hij : i = j
      · simp [A_u, hij]
      · have hcoin : Measurable (fun ω : (Fin N → unitInterval) × (E → unitInterval) ↦
            (ω.2 (pair i j) : ℝ)) :=
          continuous_subtype_val.measurable.comp
            ((measurable_pi_apply (pair i j)).comp measurable_snd)
        have hset : MeasurableSet {ω : (Fin N → unitInterval) × (E → unitInterval) |
            i ≠ j ∧ (ω.2 (pair i j) : ℝ) <
              κ * W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)} := by
          simpa [hij] using measurableSet_lt hcoin (measurable_const.mul (hW_entry i j))
        exact Measurable.ite hset measurable_const measurable_const
  let S : Set ((Fin N → unitInterval) × (E → unitInterval)) :=
    {ω | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
      (N : ℝ)⁻¹ * ‖κ⁻¹ • A_u ω - W_u ω‖}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_const.mul (continuous_norm.measurable.comp ((hA_meas.const_smul κ⁻¹).sub hW_meas)))
  rw [Measure.real, Measure.prod_apply hS_meas]
  have hslice : ∀ u : Fin N → unitInterval, μE (Prod.mk u ⁻¹' S) ≤ ENNReal.ofReal δ := fun u ↦ by
    have hcond := probReal_simpleGraph_sub_weighted_l2OpNorm_le_aux pair hpair_symm hpair_inj
      hκ0 hκ1 hδ0 hδ1 hN hsmall
      (Matrix.of fun i j ↦ W (TauCeti.orderStatistic i u) (TauCeti.orderStatistic j u))
      (by ext i j; exact W.symm _ _) (fun i j ↦ W.mem_Icc _ _)
    rw [Measure.real] at hcond
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top μE _) hδ0.le).mpr hcond
  have hlint : ∫⁻ u, μE (Prod.mk u ⁻¹' S) ∂μV ≤ ENNReal.ofReal δ :=
    (lintegral_mono hslice).trans_eq (by rw [lintegral_const, measure_univ, mul_one])
  exact ENNReal.toReal_le_of_le_ofReal hδ0.le hlint

/-- Product-measure Matrix Bernstein concentration bound integrating over the ordered vertex
locations on `(Fin N → unitInterval) × (Fin N × Fin N → unitInterval)`. -/
theorem probReal_prod_simpleGraph_sub_weighted_l2OpNorm_le
    (W : TauCeti.DenseGraphLimits.Graphon unitInterval (volume : Measure unitInterval))
    {N : ℕ} [NeZero N] {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hN : 2 ≤ N)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64) :
    ((Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : Fin N × Fin N ↦ (volume : Measure unitInterval))).real
      {ω | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • (Matrix.of fun i j : Fin N ↦
          if i ≠ j ∧ (ω.2 (min i j, max i j) : ℝ) <
              κ * W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)
            then (1 : ℝ) else 0) -
          (Matrix.of fun i j : Fin N ↦
            W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1))‖} ≤ δ :=
  probReal_prod_simpleGraph_sub_weighted_l2OpNorm_le_aux W (fun i j ↦ (min i j, max i j))
    (fun i j ↦ by simp [min_comm, max_comm]) injOn_minMax hκ0 hκ1 hδ0 hδ1 hN hsmall

/-- Product-measure Matrix Bernstein concentration bound integrating over the ordered vertex
locations on `(Fin N → unitInterval) × (Sym2 (Fin N) → unitInterval)` (matching
`Defs_Sampling.lean`'s `sampleMeasure N`). -/
theorem probReal_prod_simpleGraph_sub_weighted_l2OpNorm_sym2_le
    (W : TauCeti.DenseGraphLimits.Graphon unitInterval (volume : Measure unitInterval))
    {N : ℕ} [NeZero N] {κ δ : ℝ} (hκ0 : 0 < κ) (hκ1 : κ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ < Real.exp (-1)) (hN : 2 ≤ N)
    (hsmall : Real.log (2 * (N : ℝ) / δ) / (κ * (N : ℝ)) ≤ 1 / 64) :
    ((Measure.pi fun _ : Fin N ↦ (volume : Measure unitInterval)).prod
        (Measure.pi fun _ : Sym2 (Fin N) ↦ (volume : Measure unitInterval))).real
      {ω | Real.sqrt (4 * κ⁻¹ * Real.log (2 * (N : ℝ) / δ) / (N : ℝ)) <
        (N : ℝ)⁻¹ * ‖κ⁻¹ • (Matrix.of fun i j : Fin N ↦
          if i ≠ j ∧ (ω.2 s(i, j) : ℝ) <
              κ * W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1)
            then (1 : ℝ) else 0) -
          (Matrix.of fun i j : Fin N ↦
            W (TauCeti.orderStatistic i ω.1) (TauCeti.orderStatistic j ω.1))‖} ≤ δ :=
  probReal_prod_simpleGraph_sub_weighted_l2OpNorm_le_aux W (fun i j ↦ s(i, j))
    (fun _ _ ↦ Sym2.eq_swap) injOn_sym2Mk hκ0 hκ1 hδ0 hδ1 hN hsmall

end SimpleGraphMatrixBernstein

end Papers.arxiv_2507_00561

end
