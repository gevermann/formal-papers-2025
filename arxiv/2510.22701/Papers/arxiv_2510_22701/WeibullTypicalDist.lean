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
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2510_22701.Defs
public import Papers.arxiv_2510_22701.ExpConcentration
public import Papers.arxiv_2510_22701.StableMatching
public import Papers.arxiv_2510_22701.WeibullGreedyLaw

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2510_22701.IncompleteBeta
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Typical Matching Cost Distributional Convergence for Exponential and Weibull$(d)$ Models

Unconditional formalization of the uniform-index greedy resampling coupling
$c(v) \stackrel{d}{=} \widetilde{Y}_{\lfloor (n + 1) U \rfloor + 1}$, the exponential typical
matching cost limit (`[ADS24, Theorem 1.2]`), and the distributional convergence part of Theorem
2.1 in $K_{n+1, n+1}^{\mathrm{Wei}}$ under standard Lean axioms
(`arXiv:2510.22701v2`).

## Main declarations

* `Papers.arxiv_2510_22701.coupledTypicalWeibull`,
  `Papers.arxiv_2510_22701.limitTypicalVar`,
  `Papers.arxiv_2510_22701.measurable_coupledTypicalWeibull`,
  `Papers.arxiv_2510_22701.measurable_limitTypicalVar`,
  `Papers.arxiv_2510_22701.hasTypicalLimitLaw_limitTypicalVar`,
  `Papers.arxiv_2510_22701.integrable_and_integral_floor_prod`,
  `Papers.arxiv_2510_22701.identDistrib_matchingCost_coupledTypicalWeibull`: uniform-index
  coupling realizing $c(v) \stackrel{d}{=} \widetilde{Y}_U$ and $W = U / (1 - U)$.
* `Papers.arxiv_2510_22701.tendsto_measureReal_coupledTypicalWeibull_sub`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_weibull_matchingCost`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_weibull_matchingCost_typicalLimitMeasure`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_exp_typical_resample`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_exp_matchingCost`,
  `Papers.arxiv_2510_22701.tendstoInDistribution_exp_matchingCost_typicalLimitMeasure`:
  convergence in probability on the coupled space and distributional convergence in Theorem 2.1
  and `[ADS24, Theorem 1.2]`.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Section 2: Theorem 2.1 distributional convergence,
and `[ADS24, Theorem 1.2]`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Uniform-Index Coupling and Distributional Convergence -/

/-- Uniform-index coupled typical Weibull$(d)$ matched edge cost
$\widetilde{Y}_{\lfloor (n + 1) U \rfloor + 1}$ on $(0, 1) \times \Omega_{n+1}$. -/
noncomputable def coupledTypicalWeibull (d : ℝ) (n : ℕ)
    (z : ℝ × ExpResampleSample (n + 1)) : ℝ :=
  weibullMatchedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2

theorem coupledTypicalWeibull_def (d : ℝ) (n : ℕ) :
    coupledTypicalWeibull d n =
      fun z ↦ weibullMatchedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by rfl

@[simp]
theorem coupledTypicalWeibull_apply (d : ℝ) (n : ℕ)
    (z : ℝ × ExpResampleSample (n + 1)) :
    coupledTypicalWeibull d n z =
      weibullMatchedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by rfl

/-- Limiting typical cost random variable $W^{1/d} = (U / (1 - U))^{1/d}$ for
$U \sim \mathrm{Unif}(0, 1)$. -/
noncomputable def limitTypicalVar (d : ℝ) (z : ℝ) : ℝ :=
  (z / (1 - z)) ^ (1 / d)

theorem limitTypicalVar_def (d : ℝ) :
    limitTypicalVar d = fun z ↦ (z / (1 - z)) ^ (1 / d) := by rfl

@[simp]
theorem limitTypicalVar_apply (d : ℝ) (z : ℝ) :
    limitTypicalVar d z = (z / (1 - z)) ^ (1 / d) := by rfl

/-- Measurability of the coupled typical Weibull$(d)$ matched edge cost
`coupledTypicalWeibull d n`. -/
theorem measurable_coupledTypicalWeibull (d : ℝ) (n : ℕ) :
    Measurable (coupledTypicalWeibull d n) :=
  (measurable_from_prod_countable_right
    (f := fun p : ℕ × ExpResampleSample (n + 1) ↦ weibullMatchedCost d p.1 p.2)
    fun k ↦ measurable_weibullMatchedCost d k).comp
    ((((measurable_const.mul measurable_fst).nat_floor).add measurable_const).prodMk
      measurable_snd)

/-- Measurability of the limiting typical cost variable `limitTypicalVar d`. -/
theorem measurable_limitTypicalVar (d : ℝ) : Measurable (limitTypicalVar d) :=
  (measurable_id.div (measurable_const.sub measurable_id)).pow_const (1 / d)

/-- The random variable $U / (1 - U)$ (`limitTypicalVar 1`) on `uniformIooMeasure` satisfies
`HasTypicalLimitLaw`. -/
theorem hasTypicalLimitLaw_limitTypicalVar :
    HasTypicalLimitLaw (limitTypicalVar 1) uniformIooMeasure := by
  rw [hasTypicalLimitLaw_iff]
  refine ⟨(measurable_limitTypicalVar 1).aemeasurable, ?_, fun x hx ↦ ?_⟩
  · rw [uniformIooMeasure_def]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u ⟨hu0, hu1⟩
    simp only [limitTypicalVar_apply, div_one, Real.rpow_one]
    exact div_nonneg hu0.le (sub_nonneg.mpr hu1.le)
  · have hpos : 0 < 1 + x := by linarith
    have hset : {u : ℝ | x ≤ limitTypicalVar 1 u} ∩ Ioo (0 : ℝ) 1 =
        if x = 0 then Ioo (0 : ℝ) 1 else Ico (x / (1 + x)) 1 := by
      ext u
      simp only [mem_inter_iff, mem_ofPred, limitTypicalVar_apply, div_one, Real.rpow_one, mem_Ioo]
      split_ifs with hx0
      · subst hx0
        exact ⟨fun h ↦ h.2, fun ⟨hu0, hu1⟩ ↦ ⟨div_nonneg hu0.le (by linarith), hu0, hu1⟩⟩
      · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        simp only [mem_Ico]
        refine ⟨fun ⟨hle, _, hu1⟩ ↦ ⟨(div_le_iff₀ hpos).mpr
            (by linarith [(le_div_iff₀ (sub_pos.mpr hu1)).mp hle]), hu1⟩,
          fun ⟨hle, hu1⟩ ↦ ?_⟩
        have hu0 : 0 < u := (div_pos hx_pos hpos).trans_le hle
        exact ⟨(le_div_iff₀ (sub_pos.mpr hu1)).mpr
          (by linarith [(div_le_iff₀ hpos).mp hle]), hu0, hu1⟩
    rw [Measure.real, uniformIooMeasure_def, Measure.restrict_apply' measurableSet_Ioo, hset]
    split_ifs with hx0
    · subst hx0; simp [Real.volume_Ioo]
    · rw [Real.volume_Ico, show 1 - x / (1 + x) = 1 / (1 + x) by field_simp; ring,
        ENNReal.toReal_ofReal (by positivity)]

private def floorCell (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  {u ∈ Ioo (0 : ℝ) 1 | Nat.floor (((n + 1 : ℕ) : ℝ) * u) = i.1}

private lemma measurableSet_floorCell (n : ℕ) (i : Fin (n + 1)) :
    MeasurableSet (floorCell n i) :=
  measurableSet_Ioo.inter
    ((measurableSet_singleton i.1).preimage (measurable_const.mul measurable_id).nat_floor)

private lemma uniformIooMeasure_floorCell (n : ℕ) (i : Fin (n + 1)) :
    uniformIooMeasure.real (floorCell n i) = 1 / ((n + 1 : ℕ) : ℝ) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ)
  have hm : 0 < m := by positivity
  have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have him : (i.1 : ℝ) + 1 ≤ m := by
    dsimp [m]; exact_mod_cast (i.2 : i.1 + 1 ≤ n + 1)
  rw [Measure.real, uniformIooMeasure_def, Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_left.mpr fun _ (h : _ ∈ floorCell n i) ↦ h.1]
  by_cases hi0 : i.1 = 0
  · have heq : floorCell n i = Ioo (0 : ℝ) (1 / m) := by
      ext u; simp only [floorCell, hi0, mem_ofPred, mem_Ioo, Nat.floor_eq_zero]
      exact ⟨fun ⟨⟨hu0, _⟩, hlt⟩ ↦ ⟨hu0, (lt_div_iff₀' hm).mpr hlt⟩,
        fun ⟨hu0, hum⟩ ↦ ⟨⟨hu0, hum.trans_le (div_le_one_of_le₀ hm1 hm.le)⟩,
          (lt_div_iff₀' hm).mp hum⟩⟩
    rw [heq, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal (by positivity)]
  · have hi_pos : 0 < (i.1 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hi0)
    have heq : floorCell n i = Ico ((i.1 : ℝ) / m) (((i.1 : ℝ) + 1) / m) := by
      ext u; simp only [floorCell, mem_ofPred, mem_Ioo, mem_Ico]
      refine ⟨fun ⟨⟨hu0, _⟩, hfl⟩ ↦
          let ⟨h1, h2⟩ := (Nat.floor_eq_iff (mul_nonneg hm.le hu0.le)).mp hfl
          ⟨(div_le_iff₀' hm).mpr h1, (lt_div_iff₀' hm).mpr h2⟩,
        fun ⟨h1, h2⟩ ↦ ?_⟩
      have hu0 : 0 < u := (div_pos hi_pos hm).trans_le h1
      exact ⟨⟨hu0, h2.trans_le ((div_le_one hm).mpr him)⟩,
        (Nat.floor_eq_iff (mul_nonneg hm.le hu0.le)).mpr
          ⟨(div_le_iff₀' hm).mp h1, (lt_div_iff₀' hm).mp h2⟩⟩
    rw [heq, Real.volume_Ico, show ((i.1 : ℝ) + 1) / m - (i.1 : ℝ) / m = 1 / m by ring,
      ENNReal.toReal_ofReal (by positivity)]

/-- Integrability and Fubini identity for evaluating an integrable family `F k` at the random
uniform index $\lfloor (n + 1) U \rfloor + 1$ over
`uniformIooMeasure.prod (expResampleMeasure (n + 1))`. -/
theorem integrable_and_integral_floor_prod {n : ℕ}
    {F : ℕ → ExpResampleSample (n + 1) → ℝ}
    (hF : ∀ k ∈ Finset.Icc 1 (n + 1), Integrable (F k) (expResampleMeasure (n + 1))) :
    Integrable (fun z : ℝ × ExpResampleSample (n + 1) ↦
        F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2)
      (uniformIooMeasure.prod (expResampleMeasure (n + 1))) ∧
    ∫ z, F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2
        ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))) =
      (1 / ((n + 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.Icc 1 (n + 1), ∫ ω', F k ω' ∂expResampleMeasure (n + 1) := by
  let P₂ := uniformIooMeasure.prod (expResampleMeasure (n + 1))
  let H : ℝ × ExpResampleSample (n + 1) → ℝ := fun z ↦
    ∑ i : Fin (n + 1), (floorCell n i).indicator (1 : ℝ → ℝ) z.1 * F (i.1 + 1) z.2
  have hind_int : ∀ i : Fin (n + 1),
      Integrable ((floorCell n i).indicator (1 : ℝ → ℝ)) uniformIooMeasure := fun i ↦
    (integrable_const (1 : ℝ)).indicator (measurableSet_floorCell n i)
  have hF_fin : ∀ i : Fin (n + 1), Integrable (F (i.1 + 1)) (expResampleMeasure (n + 1)) :=
    fun i ↦ hF (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have hH_int : Integrable H P₂ :=
    integrable_finsetSum _ fun i _ ↦ (hind_int i).mul_prod (hF_fin i)
  have hae_u : ∀ᵐ z ∂P₂, z.1 ∈ Ioo (0 : ℝ) 1 :=
    (measurePreserving_fst (μ := uniformIooMeasure)
      (ν := expResampleMeasure (n + 1))).quasiMeasurePreserving.ae
      (by rw [uniformIooMeasure_def]; exact ae_restrict_mem measurableSet_Ioo)
  have hae_eq : H =ᵐ[P₂] fun z ↦ F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by
    filter_upwards [hae_u] with z hz
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    let i₀ : Fin (n + 1) := ⟨Nat.floor (((n + 1 : ℕ) : ℝ) * z.1),
      (Nat.floor_lt (mul_nonneg hm_pos.le hz.1.le)).mpr (by nlinarith [hz.2])⟩
    rw [show H z = ∑ i : Fin (n + 1),
        (floorCell n i).indicator (1 : ℝ → ℝ) z.1 * F (i.1 + 1) z.2 from rfl,
      Finset.sum_eq_single i₀]
    · rw [Set.indicator_of_mem (⟨hz, rfl⟩ : z.1 ∈ floorCell n i₀), Pi.one_apply, one_mul]
    · intro i _ hne
      rw [Set.indicator_of_notMem
        (fun h : z.1 ∈ floorCell n i ↦ hne (Fin.ext h.2.symm)), zero_mul]
    · intro h; exact False.elim (h (Finset.mem_univ i₀))
  refine ⟨hH_int.congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq,
    show H = fun z ↦ ∑ i : Fin (n + 1),
      (floorCell n i).indicator (1 : ℝ → ℝ) z.1 * F (i.1 + 1) z.2 from rfl,
    integral_finsetSum _ fun i _ ↦ (hind_int i).mul_prod (hF_fin i),
    sum_Icc_one_eq_sum_fin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_prod_mul, integral_indicator_one (measurableSet_floorCell n i),
    uniformIooMeasure_floorCell n i]

/-- For $d > 0$ and any vertex $v \in V_{n+1}$, the matching cost $c(v)$ under
`bipartiteCostMeasure (weibullMeasure d 1) (n + 1)` has the same distribution as
`coupledTypicalWeibull d n` under `uniformIooMeasure.prod (expResampleMeasure (n + 1))`. -/
theorem identDistrib_matchingCost_coupledTypicalWeibull {d : ℝ} (hd : 0 < d) {n : ℕ}
    (v : Fin (n + 1)) :
    IdentDistrib (fun ω ↦ matchingCost ω v) (coupledTypicalWeibull d n)
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1))
      (uniformIooMeasure.prod (expResampleMeasure (n + 1))) := by
  have hwei : IsProbabilityMeasure (TauCeti.Probability.weibullMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos
  have hns : NullSingletonClass (TauCeti.Probability.weibullMeasure d 1) :=
    nullSingletonClass_weibullMeasure d 1
  let P₁ := bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)
  let P₂ := uniformIooMeasure.prod (expResampleMeasure (n + 1))
  refine ⟨(measurable_matchingCost v).aemeasurable,
    (measurable_coupledTypicalWeibull d n).aemeasurable, ?_⟩
  ext B hB
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P₁.map _) B),
    ← ENNReal.ofReal_toReal (measure_ne_top (P₂.map _) B)]
  congr 1
  change (P₁.map (fun ω ↦ matchingCost ω v)).real B =
    (P₂.map (coupledTypicalWeibull d n)).real B
  rw [map_measureReal_apply (measurable_matchingCost v) hB,
    map_measureReal_apply (measurable_coupledTypicalWeibull d n) hB]
  have hlhs := mul_measureReal_matchingCost_mem_eq_sum
    (TauCeti.Probability.weibullMeasure d 1) v hB
  let F : ℕ → ExpResampleSample (n + 1) → ℝ :=
    fun k ω' ↦ (weibullMatchedCost d k ⁻¹' B).indicator 1 ω'
  have hrhs := (integrable_and_integral_floor_prod (n := n) (F := F) fun k _ ↦
    (integrable_const (1 : ℝ)).indicator (hB.preimage (measurable_weibullMatchedCost d k))).2
  have hrhs_ind : ∫ z, F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 ∂P₂ =
      P₂.real (coupledTypicalWeibull d n ⁻¹' B) := by
    rw [show (fun z : ℝ × ExpResampleSample (n + 1) ↦
        F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2) =
      (coupledTypicalWeibull d n ⁻¹' B).indicator 1 by
        ext z
        by_cases hz : coupledTypicalWeibull d n z ∈ B
        · rw [show F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 =
              (weibullMatchedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) ⁻¹' B).indicator
                1 z.2 from rfl,
            Set.indicator_of_mem (hz : z.2 ∈ _), Set.indicator_of_mem (hz : z ∈ _),
            Pi.one_apply, Pi.one_apply]
        · rw [show F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 =
              (weibullMatchedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) ⁻¹' B).indicator
                1 z.2 from rfl,
            Set.indicator_of_notMem (hz : z.2 ∉ _), Set.indicator_of_notMem (hz : z ∉ _)],
      integral_indicator_one (hB.preimage (measurable_coupledTypicalWeibull d n))]
  have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
      P₁.real {ω | sortedMatchedCost ω k ∈ B} =
        ∫ ω', F k ω' ∂expResampleMeasure (n + 1) := fun k hk ↦ by
    rw [Finset.mem_Icc] at hk
    let i : Fin (n + 1) := ⟨k - 1, by omega⟩
    have hik : i.1 + 1 = k := by dsimp [i]; omega
    have hmap := congrArg (fun ν : Measure (Fin (n + 1) → ℝ) ↦
      (ν.map (fun y : Fin (n + 1) → ℝ ↦ y i)).real B)
      (map_sortedMatchedCost_weibullMeasure_eq hd (n + 1))
    rw [Measure.map_map (measurable_pi_apply i)
          (Measurable.of_eval fun j ↦ measurable_sortedMatchedCost (j.1 + 1)),
        Measure.map_map (measurable_pi_apply i)
          (Measurable.of_eval fun j ↦ measurable_weibullMatchedCost d (j.1 + 1))] at hmap
    change (P₁.map (fun ω ↦ sortedMatchedCost ω (i.1 + 1))).real B =
      ((expResampleMeasure (n + 1)).map (fun ω' ↦ weibullMatchedCost d (i.1 + 1) ω')).real B at hmap
    rw [map_measureReal_apply (measurable_sortedMatchedCost (i.1 + 1)) hB,
      map_measureReal_apply (measurable_weibullMatchedCost d (i.1 + 1)) hB, hik] at hmap
    rw [show F k = (weibullMatchedCost d k ⁻¹' B).indicator 1 from rfl,
      integral_indicator_one (hB.preimage (measurable_weibullMatchedCost d k))]
    exact hmap
  have hm_ne : (((n + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
  rw [hrhs_ind] at hrhs
  rw [hrhs, ← Finset.sum_congr rfl hterm, ← hlhs]
  change P₁.real {ω | matchingCost ω v ∈ B} =
    1 / ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * P₁.real {ω | matchingCost ω v ∈ B})
  field_simp [hm_ne]

private lemma integral_sub_expMean_sq_le {m k : ℕ} (hk1 : 1 ≤ k) (hkm : k ≤ m) :
    Integrable (fun ω' ↦ (expMatchedCost k ω' - expMean m k) ^ 2) (expResampleMeasure m) ∧
      ∫ ω', (expMatchedCost k ω' - expMean m k) ^ 2 ∂expResampleMeasure m ≤
        (m : ℝ) / ((m - k + 1 : ℕ) : ℝ) ^ 4 := by
  let P := expResampleMeasure m
  let Δ : ℕ → ExpResampleSample m → ℝ := fun i ω' ↦ expStep i ω' - expStepMean m i
  have hΔ_meas : ∀ i, Measurable (Δ i) := fun i ↦ (measurable_expStep i).sub measurable_const
  have hΔ_zero : ∀ i, ∫ ω', Δ i ω' ∂P = 0 := fun i ↦ by
    rw [integral_sub (integrable_expStep m i) (integrable_const _), integral_expStep,
      integral_const, probReal_univ, one_smul, sub_self]
  have hΔ_sq_int : ∀ i, Integrable (fun ω' ↦ (Δ i ω') ^ 2) P := fun i ↦ by
    rw [show (fun ω' ↦ (Δ i ω') ^ 2) = fun ω' ↦
      (expStep i ω') ^ 2 - 2 * expStepMean m i * expStep i ω' + (expStepMean m i) ^ 2 by
        ext ω'; dsimp [Δ]; ring]
    exact (((integrable_pow_expStep m i 2).sub
      ((integrable_expStep m i).const_mul _)).add (integrable_const _))
  have hmul_int : ∀ i j, Integrable (fun ω' ↦ Δ i ω' * Δ j ω') P := fun i j ↦
    Integrable.mono ((hΔ_sq_int i).add (hΔ_sq_int j))
      ((hΔ_meas i).mul (hΔ_meas j)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω' ↦ by
        simp only [Real.norm_eq_abs, Pi.add_apply]
        rw [abs_mul, abs_of_nonneg (add_nonneg (sq_nonneg (Δ i ω')) (sq_nonneg (Δ j ω')))]
        nlinarith [sq_nonneg (|Δ i ω'| - |Δ j ω'|), sq_abs (Δ i ω'), sq_abs (Δ j ω')])
  have hsum_eq : (fun ω' ↦ (expMatchedCost k ω' - expMean m k) ^ 2) =
      fun ω' ↦ ∑ i ∈ Finset.Icc 1 k, ∑ j ∈ Finset.Icc 1 k, Δ i ω' * Δ j ω' := by
    ext ω'; rw [expMatchedCost_def, expMean_def, ← Finset.sum_sub_distrib, sq, Finset.sum_mul_sum]
  refine ⟨hsum_eq ▸ integrable_finsetSum _ fun i _ ↦
      integrable_finsetSum _ fun j _ ↦ hmul_int i j, ?_⟩
  rw [hsum_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hmul_int i j]
  have hstep : ∀ i ∈ Finset.Icc 1 k,
      (∫ ω', (∑ j ∈ Finset.Icc 1 k, Δ i ω' * Δ j ω') ∂P) =
        (((m - i + 1 : ℕ) : ℝ) ^ 4)⁻¹ := fun i hi ↦ by
    rw [Finset.mem_Icc] at hi
    rw [integral_finsetSum _ fun j _ ↦ hmul_int i j, Finset.sum_eq_single i]
    · simpa [sq, Δ] using integral_sub_mean_sq_expStep (n := m) hi.1 (hi.2.trans hkm)
    · intro j hj hne
      rw [Finset.mem_Icc] at hj
      let fi : Fin m := ⟨i - 1, by omega⟩
      let fj : Fin m := ⟨j - 1, by omega⟩
      have hne_fin : fi ≠ fj := fun h ↦
        hne (by have := congrArg Fin.val h; dsimp [fi, fj] at this; omega)
      have hind := (iIndepFun_expStep m).indepFun hne_fin
      rw [show fi.1 + 1 = i by dsimp [fi]; omega, show fj.1 + 1 = j by dsimp [fj]; omega] at hind
      have hind_Δ : IndepFun (Δ i) (Δ j) P :=
        hind.comp (φ := fun y ↦ y - expStepMean m i) (ψ := fun y ↦ y - expStepMean m j)
          (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
      rw [hind_Δ.integral_fun_mul_eq_mul_integral (hΔ_meas i).aestronglyMeasurable
        (hΔ_meas j).aestronglyMeasurable, hΔ_zero i, zero_mul]
    · intro h; exact False.elim (h (Finset.mem_Icc.mpr hi))
  rw [Finset.sum_congr rfl hstep]
  calc ∑ i ∈ Finset.Icc 1 k, (((m - i + 1 : ℕ) : ℝ) ^ 4)⁻¹
      ≤ ∑ _i ∈ Finset.Icc 1 k, (((m - k + 1 : ℕ) : ℝ) ^ 4)⁻¹ :=
        Finset.sum_le_sum fun i hi ↦ by
          rw [Finset.mem_Icc] at hi
          have hpos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) ^ 4 := by
            have : 1 ≤ m - k + 1 := by omega
            positivity
          exact inv_anti₀ hpos (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega)) 4)
    _ = (k : ℝ) / ((m - k + 1 : ℕ) : ℝ) ^ 4 := by
        rw [Finset.sum_const, Nat.card_Icc, show k + 1 - 1 = k by omega, nsmul_eq_mul,
          div_eq_mul_inv]
    _ ≤ (m : ℝ) / ((m - k + 1 : ℕ) : ℝ) ^ 4 :=
        div_le_div_of_nonneg_right (by exact_mod_cast hkm) (by positivity)

private lemma tendsto_one_div_succ_nat :
    Tendsto (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
  simpa [Nat.cast_add, Nat.cast_one] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma tendsto_fiber_expMean {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        expMean (n + 1) (Nat.floor (((n + 1 : ℕ) : ℝ) * u) + 1))
      atTop (𝓝 (u / (1 - u))) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hlow_lim : Tendsto (fun n : ℕ ↦ 1 / ((1 - u) + 1 / ((n + 1 : ℕ) : ℝ)) - 1)
      atTop (𝓝 (u / (1 - u))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := 1 - u)).add tendsto_one_div_succ_nat)
      (by linarith : (1 - u) + 0 ≠ 0)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) / ((1 - u) + 0) - 1 = u / (1 - u) by field_simp; ring] at h
  have hupp_lim : Tendsto (fun n : ℕ ↦ 1 / ((1 - u) - 1 / ((n + 1 : ℕ) : ℝ)) - 1)
      atTop (𝓝 (u / (1 - u))) := by
    have h := ((tendsto_const_nhds (x := (1 : ℝ))).div
      ((tendsto_const_nhds (x := 1 - u)).sub tendsto_one_div_succ_nat)
      (by linarith : (1 - u) - 0 ≠ 0)).sub (tendsto_const_nhds (x := (1 : ℝ)))
    rwa [show (1 : ℝ) / ((1 - u) - 0) - 1 = u / (1 - u) by field_simp; ring] at h
  have hev := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_gt_atTop (2 / (1 - u)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim hupp_lim
    (hev.mono fun n hn ↦ ?_) (hev.mono fun n hn ↦ ?_)
  · set m : ℕ := n + 1; set k : ℕ := Nat.floor ((m : ℝ) * u) + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmu : (m : ℝ) * (1 - u) > 2 := (div_lt_iff₀ h1u).mp
      (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
    have hk_le : (k : ℝ) ≤ (m : ℝ) * u + 1 := by
      dsimp [k]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le hu.1.le)]
    have hk_gt : (m : ℝ) * u < (k : ℝ) := by
      dsimp [k]; exact_mod_cast Nat.lt_floor_add_one ((m : ℝ) * u)
    have hk_lt : k < m := by exact_mod_cast (by linarith : (k : ℝ) < (m : ℝ))
    have hlb := expMean_lower_bound (Nat.succ_le_succ (Nat.zero_le _)) hk_lt
    have hden_pos : (0 : ℝ) < ((m - k + 1 : ℕ) : ℝ) := by
      have : 1 ≤ m - k + 1 := by omega
      positivity
    have hden_le : ((m - k + 1 : ℕ) : ℝ) ≤ (m : ℝ) * (1 - u) + 1 := by
      have : ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hk_lt.le, Nat.cast_one]
      linarith
    calc 1 / ((1 - u) + 1 / (m : ℝ)) - 1
        = (m : ℝ) / ((m : ℝ) * (1 - u) + 1) - 1 := by field_simp [hm_pos.ne']
      _ ≤ (m : ℝ) / ((m - k + 1 : ℕ) : ℝ) - 1 := by
          linarith [div_le_div_of_nonneg_left hm_pos.le hden_pos hden_le]
      _ = (m : ℝ) * (1 / ((m - k + 1 : ℕ) : ℝ) - 1 / (m : ℝ)) := by field_simp [hm_pos.ne']
      _ ≤ (m : ℝ) * expMean m k := mul_le_mul_of_nonneg_left hlb hm_pos.le
  · set m : ℕ := n + 1; set k : ℕ := Nat.floor ((m : ℝ) * u) + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hmu : (m : ℝ) * (1 - u) > 2 := (div_lt_iff₀ h1u).mp
      (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
    have hk_le : (k : ℝ) ≤ (m : ℝ) * u + 1 := by
      dsimp [k]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le hu.1.le)]
    have hk_lt : k < m := by exact_mod_cast (by linarith : (k : ℝ) < (m : ℝ))
    have hub := expMean_upper_bound (Nat.succ_le_succ (Nat.zero_le _)) hk_lt
    have hden_ge : (m : ℝ) * (1 - u) - 1 ≤ ((m - k : ℕ) : ℝ) := by
      have : ((m - k : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) := Nat.cast_sub hk_lt.le
      linarith
    calc (m : ℝ) * expMean m k
        ≤ (m : ℝ) * (1 / ((m - k : ℕ) : ℝ) - 1 / (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hub hm_pos.le
      _ = (m : ℝ) / ((m - k : ℕ) : ℝ) - 1 := by field_simp [hm_pos.ne']
      _ ≤ (m : ℝ) / ((m : ℝ) * (1 - u) - 1) - 1 := by
          linarith [div_le_div_of_nonneg_left hm_pos.le (by linarith) hden_ge]
      _ = 1 / ((1 - u) - 1 / (m : ℝ)) - 1 := by field_simp [hm_pos.ne']

private lemma tendsto_fiber_expMatchedCost_sub {u δ : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (expResampleMeasure (n + 1)).real
        {ω' | δ ≤ |((n + 1 : ℕ) : ℝ) *
          expMatchedCost (Nat.floor (((n + 1 : ℕ) : ℝ) * u) + 1) ω' - u / (1 - u)|})
      atTop (𝓝 0) := by
  have h1u : 0 < 1 - u := sub_pos.mpr hu.2
  have hinv : Tendsto (fun n : ℕ ↦ (2 / δ) ^ 2 / ((1 - u) ^ 4 * ((n + 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2 / δ) ^ 2 / (1 - u) ^ 4)).mul tendsto_one_div_succ_nat
    rw [mul_zero] at h
    exact h.congr fun n ↦ by rw [mul_one_div, div_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [Metric.tendsto_nhds.mp (tendsto_fiber_expMean hu) (δ / 2) (half_pos hδ),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_gt_atTop (2 / (1 - u)))] with n hmn hn
  set m : ℕ := n + 1; set k : ℕ := Nat.floor ((m : ℝ) * u) + 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hmu : (m : ℝ) * (1 - u) > 2 := (div_lt_iff₀ h1u).mp
    (hn.trans (by exact_mod_cast Nat.lt_succ_self n))
  have hk_le : (k : ℝ) ≤ (m : ℝ) * u + 1 := by
    dsimp [k]; push_cast; linarith [Nat.floor_le (mul_nonneg hm_pos.le hu.1.le)]
  have hkm : k ≤ m := by exact_mod_cast (by linarith : (k : ℝ) ≤ (m : ℝ))
  rw [Real.dist_eq] at hmn
  have hsub_set : {ω' : ExpResampleSample m |
        δ ≤ |(m : ℝ) * expMatchedCost k ω' - u / (1 - u)|} ⊆
      {ω' : ExpResampleSample m |
        (δ / (2 * (m : ℝ))) ^ 2 ≤ (expMatchedCost k ω' - expMean m k) ^ 2} := fun ω' hω' ↦ by
    change δ ≤ _ at hω'; change _ ≤ _
    have htri : δ / 2 ≤ |(m : ℝ) * (expMatchedCost k ω' - expMean m k)| := by
      have := abs_sub_abs_le_abs_sub ((m : ℝ) * expMatchedCost k ω' - u / (1 - u))
        ((m : ℝ) * expMean m k - u / (1 - u))
      rw [show ((m : ℝ) * expMatchedCost k ω' - u / (1 - u)) -
        ((m : ℝ) * expMean m k - u / (1 - u)) =
        (m : ℝ) * (expMatchedCost k ω' - expMean m k) by ring] at this
      linarith
    rw [abs_mul, abs_of_pos hm_pos] at htri
    have hdiv : δ / (2 * (m : ℝ)) ≤ |expMatchedCost k ω' - expMean m k| := by
      rw [div_mul_eq_div_div]; exact (div_le_iff₀ hm_pos).mpr (by linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) hdiv 2
  obtain ⟨hint_sq, hvar_le⟩ := integral_sub_expMean_sq_le (Nat.succ_le_succ (Nat.zero_le _)) hkm
  have hmarkov := mul_meas_ge_le_integral_of_nonneg (μ := expResampleMeasure m)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hint_sq ((δ / (2 * (m : ℝ))) ^ 2)
  have hden_ge : (m : ℝ) * (1 - u) ≤ ((m - k + 1 : ℕ) : ℝ) := by
    have : ((m - k + 1 : ℕ) : ℝ) = (m : ℝ) - (k : ℝ) + 1 := by
      rw [Nat.cast_add, Nat.cast_sub hkm, Nat.cast_one]
    linarith
  have hvar_bound : (m : ℝ) / ((m - k + 1 : ℕ) : ℝ) ^ 4 ≤ (m : ℝ) / ((m : ℝ) * (1 - u)) ^ 4 :=
    div_le_div_of_nonneg_left hm_pos.le (by positivity)
      (pow_le_pow_left₀ (by positivity) hden_ge 4)
  calc (expResampleMeasure m).real
        {ω' | δ ≤ |(m : ℝ) * expMatchedCost k ω' - u / (1 - u)|}
      ≤ (expResampleMeasure m).real
          {ω' | (δ / (2 * (m : ℝ))) ^ 2 ≤ (expMatchedCost k ω' - expMean m k) ^ 2} :=
        measureReal_mono (μ := expResampleMeasure m) hsub_set
    _ ≤ ((m : ℝ) / ((m : ℝ) * (1 - u)) ^ 4) / (δ / (2 * (m : ℝ))) ^ 2 :=
        (le_div_iff₀' (by positivity)).mpr (hmarkov.trans (hvar_le.trans hvar_bound))
    _ = (2 / δ) ^ 2 / ((1 - u) ^ 4 * (m : ℝ)) := by field_simp [hm_pos.ne', hδ.ne']

/-- Convergence in probability on the uniform-index coupled space:
$(n + 1)^{1/d} \widetilde{Y}_{\lfloor (n + 1) U \rfloor + 1} \to (U / (1 - U))^{1/d}$
under `uniformIooMeasure.prod (expResampleMeasure (n + 1))`. -/
theorem tendsto_measureReal_coupledTypicalWeibull_sub (d : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ ↦ (uniformIooMeasure.prod (expResampleMeasure (n + 1))).real
        {z | ε ≤ |((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z -
          limitTypicalVar d z.1|})
      atTop (𝓝 0) := by
  let f : ℕ → ℝ → ℝ := fun n u ↦ (expResampleMeasure (n + 1)).real
    {ω' | ε ≤ |((n + 1 : ℕ) : ℝ) ^ (1 / d) *
      weibullMatchedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * u) + 1) ω' - limitTypicalVar d u|}
  have hf_meas : ∀ n, Measurable (f n) := fun n ↦
    ENNReal.measurable_toReal.comp (measurable_measure_prodMk_left
      (measurableSet_le measurable_const
        (((measurable_const.mul (measurable_coupledTypicalWeibull d n)).sub
          ((measurable_limitTypicalVar d).comp measurable_fst)).norm)))
  have hf_eq : ∀ n, (uniformIooMeasure.prod (expResampleMeasure (n + 1))).real
      {z | ε ≤ |((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z -
        limitTypicalVar d z.1|} = ∫ u, f n u ∂uniformIooMeasure := fun n ↦ by
    let E : Set (ℝ × ExpResampleSample (n + 1)) :=
      {z | ε ≤ |((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z - limitTypicalVar d z.1|}
    have hE : MeasurableSet E := measurableSet_le measurable_const
      (((measurable_const.mul (measurable_coupledTypicalWeibull d n)).sub
        ((measurable_limitTypicalVar d).comp measurable_fst)).norm)
    rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
      (hf_meas n).aestronglyMeasurable, Measure.real, Measure.prod_apply hE]
    congr 1; exact lintegral_congr fun _ ↦ (ENNReal.ofReal_toReal (measure_ne_top _ _)).symm
  simp_rw [hf_eq]
  simpa using tendsto_integral_of_dominated_convergence (μ := uniformIooMeasure)
    (f := fun _ : ℝ ↦ (0 : ℝ)) (fun _ : ℝ ↦ (1 : ℝ))
    (fun n ↦ (hf_meas n).aestronglyMeasurable) (integrable_const 1)
    (fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by
      rw [Real.norm_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    (by
      rw [uniformIooMeasure_def]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hx0 : 0 < u / (1 - u) := div_pos hu.1 (sub_pos.mpr hu.2)
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp
        (Real.continuousAt_rpow_const (u / (1 - u)) (1 / d) (Or.inl hx0.ne')) ε hε
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_fiber_expMatchedCost_sub hu hδ)
        (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg)
        (Filter.Eventually.of_forall fun n ↦ ?_)
      set k : ℕ := Nat.floor (((n + 1 : ℕ) : ℝ) * u) + 1
      have hnull : (expResampleMeasure (n + 1)) {ω' | ¬ 0 ≤ expMatchedCost k ω'} = 0 :=
        ae_iff.mp (ae_nonneg_expMatchedCost (n := n + 1) k)
      have hsub : {ω' : ExpResampleSample (n + 1) |
            ε ≤ |((n + 1 : ℕ) : ℝ) ^ (1 / d) * weibullMatchedCost d k ω' - limitTypicalVar d u|} ⊆
          {ω' | δ ≤ |((n + 1 : ℕ) : ℝ) * expMatchedCost k ω' - u / (1 - u)|} ∪
            {ω' | ¬ 0 ≤ expMatchedCost k ω'} := fun ω' hge ↦ by
        by_cases hnn : 0 ≤ expMatchedCost k ω'
        · left
          change ε ≤ _ at hge; change δ ≤ _
          by_contra hlt; push Not at hlt
          have hlt_eps := hclose (by rwa [Real.dist_eq])
          rw [Real.dist_eq, Real.mul_rpow (by positivity) hnn,
            ← weibullMatchedCost_def, ← limitTypicalVar_apply] at hlt_eps
          linarith
        · right; exact hnn
      refine ENNReal.toReal_mono (measure_ne_top _ _)
        ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq ?_))
      rw [hnull, add_zero])

private lemma identDistrib_limitTypicalVar {Ω' : Type*} [MeasurableSpace Ω'] {W : Ω' → ℝ}
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P') (d : ℝ) (n : ℕ) :
    IdentDistrib (fun z : ℝ × ExpResampleSample (n + 1) ↦ limitTypicalVar d z.1)
      (fun ω' ↦ (W ω') ^ (1 / d))
      (uniformIooMeasure.prod (expResampleMeasure (n + 1))) P' := by
  have hm_pow : Measurable (fun y : ℝ ↦ y ^ (1 / d)) := measurable_id.pow_const (1 / d)
  have hW_meas : AEMeasurable W P' := (hasTypicalLimitLaw_iff.mp hW).1
  refine ⟨((measurable_limitTypicalVar d).comp measurable_fst).aemeasurable,
    hm_pow.comp_aemeasurable hW_meas, ?_⟩
  have hcomp_u : limitTypicalVar d = (fun y : ℝ ↦ y ^ (1 / d)) ∘ limitTypicalVar 1 := by
    funext u; simp [limitTypicalVar_apply]
  rw [show (fun z : ℝ × ExpResampleSample (n + 1) ↦ limitTypicalVar d z.1) =
        limitTypicalVar d ∘ Prod.fst from rfl,
    ← Measure.map_map (measurable_limitTypicalVar d) measurable_fst,
    (measurePreserving_fst (μ := uniformIooMeasure)
      (ν := expResampleMeasure (n + 1))).map_eq,
    hcomp_u, ← Measure.map_map hm_pow (measurable_limitTypicalVar 1),
    hasTypicalLimitLaw_limitTypicalVar.map_eq, ← hW.map_eq,
    AEMeasurable.map_map_of_aemeasurable hm_pow.aemeasurable hW_meas]
  rfl

private lemma tendstoInDistribution_weibull_coupled {Ω' : Type*} [MeasurableSpace Ω']
    {W : Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P')
    (d : ℝ) :
    TendstoInDistribution
      (fun n (z : ℝ × ExpResampleSample (n + 1)) ↦
        ((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibull d n z)
      atTop (fun ω' ↦ (W ω') ^ (1 / d))
      (fun n ↦ uniformIooMeasure.prod (expResampleMeasure (n + 1))) P' := by
  have hid := identDistrib_limitTypicalVar hW d
  refine tendstoInDistribution_of_tendsto_measure_dist_ge
    (tendstoInDistribution_of_identDistrib 0 (fun n ↦ (hid 0).trans (hid n).symm) (hid 0))
    (fun n ↦ (measurable_const.mul (measurable_coupledTypicalWeibull d n)).aemeasurable)
    fun ε hε ↦ by
      simpa only [Real.dist_eq] using tendsto_measureReal_coupledTypicalWeibull_sub d hε

/-- **Theorem 2.1 (distributional part)**: for $d > 0$, any vertex sequence
$v_n \in V_{n+1}$, and any $W$ satisfying `HasTypicalLimitLaw W P'`,
$(n + 1)^{1/d} c(v_n) \xrightarrow{d} W^{1/d}$ in $K_{n+1, n+1}^{\mathrm{Wei}}$. -/
theorem tendstoInDistribution_weibull_matchingCost {Ω' : Type*} [MeasurableSpace Ω']
    {W : Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P')
    {d : ℝ} (hd : 0 < d) (v : ∀ n : ℕ, Fin (n + 1)) :
    have : ∀ n, IsProbabilityMeasure
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos; infer_instance
    TendstoInDistribution
      (fun n ω ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n))
      atTop (fun ω' ↦ (W ω') ^ (1 / d))
      (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)) P' := by
  intro _
  have hcoup := tendstoInDistribution_weibull_coupled hW d
  refine ⟨fun n ↦ (measurable_const.mul (measurable_matchingCost (v n))).aemeasurable,
    hcoup.aemeasurable_limit, hcoup.tendsto.congr fun n ↦ ?_⟩
  ext S hS
  have hid := (identDistrib_matchingCost_coupledTypicalWeibull hd (v n)).comp
    (measurable_const.mul measurable_id :
      Measurable fun y : ℝ ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * y)
  simpa [Function.comp_def] using congrArg (fun ν : Measure ℝ ↦ ν S) hid.map_eq.symm

/-- Canonical `typicalLimitMeasure` specialization of `tendstoInDistribution_weibull_matchingCost`
(`Theorem 2.1`). -/
theorem tendstoInDistribution_weibull_matchingCost_typicalLimitMeasure {d : ℝ} (hd : 0 < d)
    (v : ∀ n : ℕ, Fin (n + 1)) :
    have : ∀ n, IsProbabilityMeasure
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)) := fun n ↦ by
      have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos; infer_instance
    TendstoInDistribution
      (fun n ω ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n))
      atTop (fun x : ℝ ↦ x ^ (1 / d))
      (fun n ↦ bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1))
      typicalLimitMeasure :=
  tendstoInDistribution_weibull_matchingCost hasTypicalLimitLaw_id hd v

/-- Unconditional exponential typical matched-cost convergence on the uniform-index resample space
(`(n + 1) Y_{\lfloor (n + 1) U \rfloor + 1} \xrightarrow{d} W`). -/
theorem tendstoInDistribution_exp_typical_resample {Ω' : Type*} [MeasurableSpace Ω']
    {W : Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P') :
    TendstoInDistribution
      (fun n (z : ℝ × ExpResampleSample (n + 1)) ↦
        ((n + 1 : ℕ) : ℝ) * coupledTypicalWeibull 1 n z)
      atTop W
      (fun n ↦ uniformIooMeasure.prod (expResampleMeasure (n + 1))) P' := by
  simpa [div_one, Real.rpow_one] using tendstoInDistribution_weibull_coupled hW 1

/-- **Unconditional `[ADS24, Theorem 1.2]`**: in $K_{n+1, n+1}^{\mathrm{Exp}}$ with i.i.d.\
$\mathrm{Exp}(1)$ edge costs, $(n + 1) c(v_n) \xrightarrow{d} W$ for any vertex sequence $v_n$
and any $W$ satisfying `HasTypicalLimitLaw W P'`. -/
theorem tendstoInDistribution_exp_matchingCost {Ω' : Type*} [MeasurableSpace Ω']
    {W : Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P')
    (v : ∀ n : ℕ, Fin (n + 1)) :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (expMeasure 1) (n + 1)) := fun n ↦ by
      have := isProbabilityMeasure_expMeasure one_pos; infer_instance
    TendstoInDistribution
      (fun n ω ↦ ((n + 1 : ℕ) : ℝ) * matchingCost ω (v n))
      atTop W
      (fun n ↦ bipartiteCostMeasure (expMeasure 1) (n + 1)) P' := by
  have heq : TauCeti.Probability.weibullMeasure 1 1 = expMeasure 1 := by
    simp [TauCeti.Probability.weibullMeasure_one_eq_expMeasure]
  have h := tendstoInDistribution_weibull_matchingCost hW one_pos v
  intro _
  simpa [heq, div_one, Real.rpow_one] using h

/-- Canonical `typicalLimitMeasure` specialization of `tendstoInDistribution_exp_matchingCost`
(`[ADS24, Theorem 1.2]`). -/
theorem tendstoInDistribution_exp_matchingCost_typicalLimitMeasure
    (v : ∀ n : ℕ, Fin (n + 1)) :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (expMeasure 1) (n + 1)) := fun n ↦ by
      have := isProbabilityMeasure_expMeasure one_pos; infer_instance
    TendstoInDistribution
      (fun n ω ↦ ((n + 1 : ℕ) : ℝ) * matchingCost ω (v n))
      atTop (id : ℝ → ℝ)
      (fun n ↦ bipartiteCostMeasure (expMeasure 1) (n + 1)) typicalLimitMeasure :=
  tendstoInDistribution_exp_matchingCost hasTypicalLimitLaw_id v

end Papers.arxiv_2510_22701
