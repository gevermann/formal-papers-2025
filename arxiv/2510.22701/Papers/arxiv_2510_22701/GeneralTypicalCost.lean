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
public import Papers.arxiv_2510_22701.QuantileCoupling
public import Papers.arxiv_2510_22701.StableMatching
public import Papers.arxiv_2510_22701.WeibullTypicalDist

import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2510_22701.CouplingConcentration
import Papers.arxiv_2510_22701.CouplingMomentBounds
import Papers.arxiv_2510_22701.WeibullGreedyLaw
import Papers.arxiv_2510_22701.WeibullTypicalMoments
import TauCeti.Probability.Distributions.Weibull.Basic

/-!
# Typical Matching Cost for General Edge-Cost Distributions

Unconditional formalization of Theorem 1.1 for general edge-cost
densities $\rho$ with pseudo-dimension $d > 0$ under standard Lean axioms (`arXiv:2510.22701v2`).

## Main declarations

* `coupledTypicalDensity`, `coupledTypicalWeibullQ`,
  `identDistrib_matchingCost_coupledTypicalDensity`, `identDistrib_pair_coupledTypicalWeibullQ`:
  uniform-index quantile coupling realizing $c(v)$ and matching the Weibull$(d)$ coupling.
* `tendstoInDistribution_density_matchingCost`,
  `tendstoInDistribution_density_matchingCost_typicalLimitMeasure`: distributional convergence.
* `tendsto_Lp_density_coupled`, `tendsto_rpow_density_matchingCost`: $L^p$ and moment limits.

## Source correspondence

Corresponds to `matching_rev_11092026.tex` (`arXiv:2510.22701v2`),
Subsection 1.1 and Section 6.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_22701
open scoped Papers.arxiv_2510_22701

/-! ### Section 1: Uniform-Index Coupled Typical Costs -/

/-- Uniform-index quantile-coupled typical $\rho$-distributed matched edge cost. -/
noncomputable def coupledTypicalDensity (ρ : ℝ → ℝ) (n : ℕ)
    (z : ℝ × (Fin (n + 1) × Fin (n + 1) → ℝ)) : ℝ :=
  densityCoupledSortedCost ρ (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2

theorem coupledTypicalDensity_def (ρ : ℝ → ℝ) (n : ℕ) : coupledTypicalDensity ρ n =
    fun z ↦ densityCoupledSortedCost ρ (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by rfl

@[simp]
theorem coupledTypicalDensity_apply (ρ : ℝ → ℝ) (n : ℕ) (z) : coupledTypicalDensity ρ n z =
    densityCoupledSortedCost ρ (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by rfl

/-- Measurability of `coupledTypicalDensity ρ n`. -/
theorem measurable_coupledTypicalDensity (ρ : ℝ → ℝ) (n : ℕ) :
    Measurable (coupledTypicalDensity ρ n) :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × (Fin (n + 1) × Fin (n + 1) → ℝ) ↦
    densityCoupledSortedCost ρ p.1 p.2) (measurable_densityCoupledSortedCost ρ)).comp
    ((((measurable_const.mul measurable_fst).nat_floor).add measurable_const).prodMk measurable_snd)

/-- Uniform-index quantile-coupled typical Weibull$(d)$ matched edge cost. -/
noncomputable def coupledTypicalWeibullQ (d : ℝ) (n : ℕ)
    (z : ℝ × (Fin (n + 1) × Fin (n + 1) → ℝ)) : ℝ :=
  weibullCoupledSortedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2

theorem coupledTypicalWeibullQ_def (d : ℝ) (n : ℕ) : coupledTypicalWeibullQ d n =
    fun z ↦ weibullCoupledSortedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by rfl

@[simp]
theorem coupledTypicalWeibullQ_apply (d : ℝ) (n : ℕ) (z) : coupledTypicalWeibullQ d n z =
    weibullCoupledSortedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by rfl

/-- Measurability of `coupledTypicalWeibullQ d n`. -/
theorem measurable_coupledTypicalWeibullQ (d : ℝ) (n : ℕ) :
    Measurable (coupledTypicalWeibullQ d n) :=
  (measurable_from_prod_countable_right (f := fun p : ℕ × (Fin (n + 1) × Fin (n + 1) → ℝ) ↦
    weibullCoupledSortedCost d p.1 p.2) (measurable_weibullCoupledSortedCost d)).comp
    ((((measurable_const.mul measurable_fst).nat_floor).add measurable_const).prodMk measurable_snd)

private def floorCellGen (n : ℕ) (i : Fin (n + 1)) : Set ℝ :=
  {u ∈ Ioo (0 : ℝ) 1 | Nat.floor (((n + 1 : ℕ) : ℝ) * u) = i.1}

private lemma measurableSet_floorCellGen (n : ℕ) (i : Fin (n + 1)) :
    MeasurableSet (floorCellGen n i) := measurableSet_Ioo.inter
  ((measurableSet_singleton i.1).preimage (measurable_const.mul measurable_id).nat_floor)

private lemma uniformIooMeasure_floorCellGen (n : ℕ) (i : Fin (n + 1)) :
    uniformIooMeasure.real (floorCellGen n i) = 1 / ((n + 1 : ℕ) : ℝ) := by
  let m : ℝ := ((n + 1 : ℕ) : ℝ); have hm : 0 < m := by positivity
  have him : (i.1 : ℝ) + 1 ≤ m := by dsimp [m]; exact_mod_cast (i.2 : i.1 + 1 ≤ n + 1)
  have hlo : Ioo ((i.1 : ℝ) / m) (((i.1 : ℝ) + 1) / m) ⊆ floorCellGen n i := fun u ⟨h1, h2⟩ ↦ by
    have hu0 : 0 < u := (div_nonneg (Nat.cast_nonneg _) hm.le).trans_lt h1
    exact ⟨⟨hu0, h2.trans_le ((div_le_one hm).mpr him)⟩, (Nat.floor_eq_iff
      (mul_nonneg hm.le hu0.le)).mpr ⟨((div_lt_iff₀' hm).mp h1).le, (lt_div_iff₀' hm).mp h2⟩⟩
  have hhi : floorCellGen n i ⊆ Ico ((i.1 : ℝ) / m) (((i.1 : ℝ) + 1) / m) := fun u ⟨⟨hu0, _⟩, h⟩ ↦
    let ⟨h1, h2⟩ := (Nat.floor_eq_iff (mul_nonneg hm.le hu0.le)).mp h
    ⟨(div_le_iff₀' hm).mpr h1, (lt_div_iff₀' hm).mpr h2⟩
  have hdiff : ((i.1 : ℝ) + 1) / m - (i.1 : ℝ) / m = 1 / m := by ring
  have hvol : volume (floorCellGen n i) = ENNReal.ofReal (1 / m) := le_antisymm
    ((measure_mono hhi).trans_eq (by rw [Real.volume_Ico, hdiff]))
    ((by rw [Real.volume_Ioo, hdiff] : ENNReal.ofReal (1 / m) = _).trans_le (measure_mono hlo))
  rw [Measure.real, uniformIooMeasure_def, Measure.restrict_apply' measurableSet_Ioo,
    inter_eq_left.mpr fun _ (h : _ ∈ floorCellGen n i) ↦ h.1, hvol,
    ENNReal.toReal_ofReal (by positivity)]

private lemma ae_fst_mem_Ioo_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] : ∀ᵐ z ∂(uniformIooMeasure.prod μ), z.1 ∈ Ioo (0 : ℝ) 1 :=
  (measurePreserving_fst (μ := uniformIooMeasure) (ν := μ)).quasiMeasurePreserving.ae
    (by rw [uniformIooMeasure_def]; exact ae_restrict_mem measurableSet_Ioo)

private lemma measureReal_preimage_fst_prod {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {s : Set ℝ} (hs : MeasurableSet s) :
    (uniformIooMeasure.prod μ).real (Prod.fst ⁻¹' s) = uniformIooMeasure.real s := by
  rw [Measure.real, ← Measure.map_apply measurable_fst hs,
    (measurePreserving_fst (μ := uniformIooMeasure) (ν := μ)).map_eq, Measure.real]

private lemma integrable_and_integral_floor_prod_measure {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {F : ℕ → Ω → ℝ}
    (hF : ∀ k ∈ Finset.Icc 1 (n + 1), Integrable (F k) μ) :
    Integrable (fun z : ℝ × Ω ↦ F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2)
      (uniformIooMeasure.prod μ) ∧
    ∫ z, F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 ∂(uniformIooMeasure.prod μ) =
      (1 / ((n + 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.Icc 1 (n + 1), ∫ ω', F k ω' ∂μ := by
  let g : Fin (n + 1) → ℝ × Ω → ℝ := fun i z ↦
    (floorCellGen n i).indicator (1 : ℝ → ℝ) z.1 * F (i.1 + 1) z.2
  have hterm : ∀ i : Fin (n + 1), Integrable (g i) (uniformIooMeasure.prod μ) := fun i ↦
    ((integrable_const (1 : ℝ)).indicator (measurableSet_floorCellGen n i)).mul_prod
      (hF (i.1 + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
  have hae_eq : (fun z ↦ ∑ i : Fin (n + 1), g i z) =ᵐ[uniformIooMeasure.prod μ]
      fun z ↦ F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 := by
    filter_upwards [ae_fst_mem_Ioo_prod μ] with z hz
    let i₀ : Fin (n + 1) := ⟨Nat.floor (((n + 1 : ℕ) : ℝ) * z.1),
      (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hz.1.le)).mpr
        (mul_lt_of_lt_one_right (by positivity) hz.2)⟩
    rw [Finset.sum_eq_single i₀ (fun i _ hne ↦ by
        dsimp only [g]; rw [Set.indicator_of_notMem (fun h : z.1 ∈ floorCellGen n i ↦
          hne (Fin.ext h.2.symm)), zero_mul]) (fun h ↦ (h (Finset.mem_univ i₀)).elim)]
    dsimp only [g]
    rw [Set.indicator_of_mem (⟨hz, rfl⟩ : z.1 ∈ floorCellGen n i₀), Pi.one_apply, one_mul]
  refine ⟨(integrable_finsetSum _ fun i _ ↦ hterm i).congr hae_eq, ?_⟩
  rw [← integral_congr_ae hae_eq, integral_finsetSum _ fun i _ ↦ hterm i,
    sum_Icc_one_eq_sum_fin, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [show g i = fun z ↦ (floorCellGen n i).indicator (1 : ℝ → ℝ) z.1 * F (i.1 + 1) z.2 from rfl,
      integral_prod_mul, integral_indicator_one (measurableSet_floorCellGen n i),
      uniformIooMeasure_floorCellGen n i]

/-- For a nonnegative probability density $\rho$ and any vertex $v \in V_{n+1}$, the matching
cost $c(v)$ under `bipartiteCostMeasure (costMeasure ρ) (n + 1)` has the same distribution as
`coupledTypicalDensity ρ n` under `uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))`. -/
theorem identDistrib_matchingCost_coupledTypicalDensity {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {n : ℕ} (v : Fin (n + 1)) :
    IdentDistrib (fun ω ↦ matchingCost ω v) (coupledTypicalDensity ρ n)
      (bipartiteCostMeasure (costMeasure ρ) (n + 1))
      (uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))) := by
  have : IsProbabilityMeasure (costMeasure ρ) := isProbabilityMeasure_costMeasure hρ
  have : NullSingletonClass (costMeasure ρ) := nullSingletonClass_costMeasure ρ
  let P₁ := bipartiteCostMeasure (costMeasure ρ) (n + 1)
  let P₂ := uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))
  refine ⟨(measurable_matchingCost v).aemeasurable,
    (measurable_coupledTypicalDensity ρ n).aemeasurable, ?_⟩
  ext B hB
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P₁.map _) B),
    ← ENNReal.ofReal_toReal (measure_ne_top (P₂.map _) B)]; congr 1
  change (P₁.map (fun ω ↦ matchingCost ω v)).real B = (P₂.map (coupledTypicalDensity ρ n)).real B
  rw [map_measureReal_apply (measurable_matchingCost v) hB,
    map_measureReal_apply (measurable_coupledTypicalDensity ρ n) hB]
  let F : ℕ → (Fin (n + 1) × Fin (n + 1) → ℝ) → ℝ :=
    fun k u ↦ (densityCoupledSortedCost ρ k ⁻¹' B).indicator 1 u
  have hrhs := (integrable_and_integral_floor_prod_measure (μ := quantileCouplingMeasure (n + 1))
    (n := n) (F := F) fun k _ ↦ (integrable_const (1 : ℝ)).indicator
      (hB.preimage (measurable_densityCoupledSortedCost ρ k))).2
  rw [show (fun z : ℝ × (Fin (n + 1) × Fin (n + 1) → ℝ) ↦
        F (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2) =
        (coupledTypicalDensity ρ n ⁻¹' B).indicator 1 by
        ext z; simp only [F, coupledTypicalDensity_apply, Set.indicator, Set.mem_preimage]; rfl,
    integral_indicator_one (hB.preimage (measurable_coupledTypicalDensity ρ n))] at hrhs
  have hterm : ∀ k ∈ Finset.Icc 1 (n + 1),
      P₁.real {ω | sortedMatchedCost ω k ∈ B} = ∫ u, F k u ∂quantileCouplingMeasure (n + 1) :=
    fun k _ ↦ by
      have hmap := congrArg (fun ν : Measure ℝ ↦ ν.real B)
        (identDistrib_densityCoupledSortedCost hρ (n := n + 1) k).map_eq.symm
      rw [map_measureReal_apply (measurable_sortedMatchedCost k) hB,
        map_measureReal_apply (measurable_densityCoupledSortedCost ρ k) hB] at hmap
      rwa [show F k = (densityCoupledSortedCost ρ k ⁻¹' B).indicator 1 from rfl,
        integral_indicator_one (hB.preimage (measurable_densityCoupledSortedCost ρ k))]
  rw [hrhs, ← Finset.sum_congr rfl hterm,
    ← mul_measureReal_matchingCost_mem_eq_sum (costMeasure ρ) v hB]
  change P₁.real {ω | matchingCost ω v ∈ B} =
    1 / ((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) * P₁.real {ω | matchingCost ω v ∈ B})
  rw [← mul_assoc, one_div_mul_cancel (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0), one_mul]

/-- The joint pair $(U, \widetilde{Y}_{\lfloor (n + 1) U \rfloor + 1})$ on the quantile-coupling
space has the same law as on the exponential resampling space. -/
theorem identDistrib_pair_coupledTypicalWeibullQ {d : ℝ} (hd : 0 < d) (n : ℕ) :
    IdentDistrib (fun z ↦ (z.1, coupledTypicalWeibullQ d n z))
      (fun z ↦ (z.1, coupledTypicalWeibull d n z))
      (uniformIooMeasure.prod (quantileCouplingMeasure (n + 1)))
      (uniformIooMeasure.prod (expResampleMeasure (n + 1))) := by
  let vecQ : (Fin (n + 1) × Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ :=
    fun u k ↦ weibullCoupledSortedCost d (k.1 + 1) u
  let vecE : ExpResampleSample (n + 1) → Fin (n + 1) → ℝ :=
    fun ω' k ↦ weibullMatchedCost d (k.1 + 1) ω'
  have hvecQ : Measurable vecQ :=
    Measurable.of_eval fun k ↦ measurable_weibullCoupledSortedCost d (k.1 + 1)
  have hvecE : Measurable vecE :=
    Measurable.of_eval fun k ↦ measurable_weibullMatchedCost d (k.1 + 1)
  let G : ℝ × (Fin (n + 1) → ℝ) → ℝ × ℝ := fun p ↦ (p.1, if h : Nat.floor (((n + 1 : ℕ) : ℝ) * p.1)
    < n + 1 then p.2 ⟨Nat.floor (((n + 1 : ℕ) : ℝ) * p.1), h⟩ else 0)
  have hG : Measurable G := measurable_fst.prodMk <| (measurable_from_prod_countable_right
    (f := fun q : ℕ × (Fin (n + 1) → ℝ) ↦ if h : q.1 < n + 1 then q.2 ⟨q.1, h⟩ else 0) fun k ↦ by
      by_cases hk : k < n + 1
      · simpa [hk] using measurable_pi_apply (⟨k, hk⟩ : Fin (n + 1))
      · simp [hk]).comp (((measurable_const.mul measurable_fst).nat_floor).prodMk measurable_snd)
  have hprod_eq : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (f : Ω → Fin (n + 1) → ℝ) (hf : Measurable f),
      (uniformIooMeasure.prod μ).map (Prod.map id f) = uniformIooMeasure.prod (μ.map f) :=
    fun {_} _ μ _ f hf ↦ (Measure.prod_eq fun s t hs ht ↦ by
      rw [Measure.map_apply (measurable_id.prodMap hf) (hs.prod ht),
        show Prod.map id f ⁻¹' (s ×ˢ t) = s ×ˢ (f ⁻¹' t) by ext ⟨a, b⟩; simp,
        Measure.prod_prod, Measure.map_apply hf ht]).symm
  have hae : ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (h : ℕ → Ω → ℝ),
      (fun z : ℝ × Ω ↦ (z.1, h (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2)) =ᵐ[
        uniformIooMeasure.prod μ] G ∘ Prod.map id (fun w (k : Fin (n + 1)) ↦ h (k.1 + 1) w) :=
    fun {_} _ μ _ h ↦ (ae_fst_mem_Ioo_prod μ).mono fun ⟨u, w⟩ hz ↦ by
      have hlt : Nat.floor (((n + 1 : ℕ) : ℝ) * u) < n + 1 :=
        (Nat.floor_lt (mul_nonneg (Nat.cast_nonneg _) hz.1.le)).mpr
          (mul_lt_of_lt_one_right (by positivity) hz.2)
      simp only [Function.comp_apply, Prod.map_apply, id_eq, G]; split_ifs; rfl
  refine ⟨(measurable_fst.prodMk (measurable_coupledTypicalWeibullQ d n)).aemeasurable,
    (measurable_fst.prodMk (measurable_coupledTypicalWeibull d n)).aemeasurable, ?_⟩
  simp only [coupledTypicalWeibullQ_apply, coupledTypicalWeibull_apply]
  rw [Measure.map_congr (hae (quantileCouplingMeasure (n + 1)) (weibullCoupledSortedCost d)),
    Measure.map_congr (hae (expResampleMeasure (n + 1)) (weibullMatchedCost d)),
    ← Measure.map_map hG (measurable_id.prodMap hvecQ),
    ← Measure.map_map hG (measurable_id.prodMap hvecE),
    hprod_eq (quantileCouplingMeasure (n + 1)) vecQ hvecQ,
    hprod_eq (expResampleMeasure (n + 1)) vecE hvecE,
    map_weibullCoupledSortedCost_vec_eq hd (n + 1)]

/-! ### Section 2: Asymptotic Helpers and Distributional Convergence -/

private lemma tendsto_kappaCoupling_div_rpow {α : ℝ} (hα : 0 < α) :
    Tendsto (fun m : ℕ ↦ (kappaCoupling m : ℝ) / (m : ℝ) ^ α) atTop (𝓝 0) := by
  have hlog7 : Tendsto (fun m : ℕ ↦ (Real.log (m : ℝ)) ^ 7 / (m : ℝ) ^ α) atTop (𝓝 0) :=
    (by simpa using (((isLittleO_log_rpow_atTop (by positivity : 0 < α / 7)).tendsto_div_nhds_zero
        |>.comp tendsto_natCast_atTop_atTop).pow 7) :
        Tendsto (fun m : ℕ ↦ (Real.log (m : ℝ) / (m : ℝ) ^ (α / 7)) ^ 7) atTop (𝓝 0)).congr' <|
      (eventually_ge_atTop 1).mono fun m _ ↦ by
        rw [div_pow, ← Real.rpow_natCast ((m : ℝ) ^ (α / 7)) 7,
          ← Real.rpow_mul (Nat.cast_nonneg m)]; congr 2; ring
  have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ) ^ α) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop hα).comp tendsto_natCast_atTop_atTop).congr' <|
      (eventually_ge_atTop 1).mono fun m _ ↦ by simp [Real.rpow_neg (Nat.cast_nonneg m), one_div]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hlog7.add hinv)
    (Filter.Eventually.of_forall fun _ ↦
      div_nonneg (Nat.cast_nonneg _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [← one_div, ← add_div, kappaCoupling_def]
  exact div_le_div_of_nonneg_right
    (Nat.ceil_lt_add_one (pow_nonneg (Real.log_nonneg (by exact_mod_cast hm)) 7)).le
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma tendsto_measureReal_compl_couplingConcEvent {d : ℝ} (hd : 0 < d) :
    Tendsto (fun m ↦ (quantileCouplingMeasure m).real (couplingConcEvent d m)ᶜ) atTop (𝓝 0) := by
  obtain ⟨C, hC, hbd⟩ := measureReal_compl_couplingConcEvent_le hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Function.comp_def] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).const_mul C)
    (Filter.Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with m hm hlm
  dsimp only [Function.comp_apply] at hlm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hexp : Real.exp (-(3 / 2 : ℝ) * (Real.log (m : ℝ)) ^ 2) ≤ (m : ℝ) ^ (-(3 : ℝ)) := by
    rw [Real.rpow_def_of_pos hm_pos, mul_comm]; exact Real.exp_le_exp.mpr (by nlinarith)
  exact ((hbd m hm).trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq (by
    rw [mul_assoc, ← Real.rpow_one_add' hm_pos.le (by norm_num : (1 : ℝ) + (-3) ≠ 0)]; norm_num)

private lemma tendsto_measureReal_coupledTypical_sub {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d : ℝ} (hpd : HasPseudoDim ρ d) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ ↦ (uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))).real
        {z | δ ≤ |((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalDensity ρ n z -
          ((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibullQ d n z|}) atTop (𝓝 0) := by
  have hd : 0 < d := (hasPseudoDim_iff.mp hpd).1
  obtain ⟨C, hC, ε, hε_tend, hε_nn, hbulk⟩ := coupling_bounds_on_couplingConcEvent hρ hpd
  let a : ℕ → ℝ := fun m ↦ C * ((2 : ℝ) ^ d * (kappaCoupling m : ℝ)⁻¹ + ε m)
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    simpa [a] using ((((tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      tendsto_kappaCoupling_atTop)).const_mul ((2 : ℝ) ^ d)).add hε_tend).const_mul C)
  rw [Metric.tendsto_atTop]; intro η hη
  let M : ℝ := (4 / η) ^ (1 / d) + 1
  have hM1 : 1 < M := by linarith [Real.rpow_pos_of_pos (by positivity : 0 < 4 / η) (1 / d)]
  have hM_sub : (M - 1) ^ d = 4 / η := by
    dsimp [M]; rw [add_sub_cancel_right, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hd.ne', Real.rpow_one]
  have hkap_div : Tendsto (fun m : ℕ ↦ (kappaCoupling m : ℝ) / (m : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_kappaCoupling_div_rpow one_pos
  have hev : ∀ᶠ n : ℕ in atTop,
      (uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))).real
        {z | δ ≤ |((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalDensity ρ n z -
          ((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalWeibullQ d n z|} < η := by
    filter_upwards [(ha_tend.comp (tendsto_add_atTop_nat 1)).eventually
          (Iio_mem_nhds (by positivity : 0 < δ / M)),
        (tendsto_measureReal_coupledTypicalWeibull_sub d one_pos).eventually
          (Iio_mem_nhds (by positivity : 0 < η / 4)),
        ((tendsto_measureReal_compl_couplingConcEvent hd).comp (tendsto_add_atTop_nat 1)).eventually
          (Iio_mem_nhds (by positivity : 0 < η / 4)),
        (hkap_div.comp (tendsto_add_atTop_nat 1)).eventually
          (Iio_mem_nhds (by positivity : 0 < min (η / 4) 1)),
        (tendsto_add_atTop_nat 1).eventually hbulk] with n ha_le hw_lt hc_lt hκ_lt hb
    let X := ℝ × (Fin (n + 1) × Fin (n + 1) → ℝ)
    let Q := quantileCouplingMeasure (n + 1); let Pq := uniformIooMeasure.prod Q
    let c : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / d)
    have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hκ_le : kappaCoupling (n + 1) ≤ n + 1 := by
      exact_mod_cast ((div_lt_one hm_pos).mp (lt_of_lt_of_le hκ_lt (min_le_right _ _))).le
    let S : Set X := {z | δ ≤ |c * coupledTypicalDensity ρ n z - c * coupledTypicalWeibullQ d n z|}
    let E₁ : Set X := {z | 1 ≤ |c * coupledTypicalWeibullQ d n z - limitTypicalVar d z.1|}
    let E₂ : Set X := Prod.fst ⁻¹' {u : ℝ | (M - 1) ^ d ≤ limitTypicalVar 1 u}
    let E₃ : Set X := Prod.snd ⁻¹' (couplingConcEvent d (n + 1))ᶜ
    let E₄ : Set X := Prod.fst ⁻¹' Ico (1 - (kappaCoupling (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ)) 1
    let N₀ : Set X :=
      {z | z.1 ∉ Ioo (0 : ℝ) 1} ∪ {z | ¬ ∀ e : Fin (n + 1) × Fin (n + 1), z.2 e ∈ Ioo (0 : ℝ) 1}
    have hN₀_zero : Pq.real N₀ = 0 := by
      have h0 : Pq N₀ = 0 := nonpos_iff_eq_zero.mp <| (measure_union_le _ _).trans <| by
        rw [ae_iff.mp (ae_fst_mem_Ioo_prod Q), ae_iff.mp ((measurePreserving_snd
          (μ := uniformIooMeasure) (ν := Q)).quasiMeasurePreserving.ae
            (ae_mem_Ioo_quantileCouplingMeasure (n + 1))), add_zero]
      simp [Measure.real, h0]
    have hsub : S ⊆ E₁ ∪ E₂ ∪ E₃ ∪ E₄ ∪ N₀ := fun z hz ↦ by
      by_cases hu : z.1 ∈ Ioo (0 : ℝ) 1; swap; · exact Or.inr (Or.inl hu)
      by_cases hw : ∀ e : Fin (n + 1) × Fin (n + 1), z.2 e ∈ Ioo (0 : ℝ) 1
      swap; · exact Or.inr (Or.inr hw)
      by_cases hA : z.2 ∈ couplingConcEvent d (n + 1); swap; · exact Or.inl (Or.inl (Or.inr hA))
      set k : ℕ := Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1
      by_cases hk : k ≤ bulkCutoff (n + 1) (kappaCoupling (n + 1))
      · have hdiff_le : |c * coupledTypicalDensity ρ n z - c * coupledTypicalWeibullQ d n z| ≤
            a (n + 1) * (c * coupledTypicalWeibullQ d n z) := by
          rw [← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hm_pos _), abs_sub_comm]
          exact (mul_le_mul_of_nonneg_left
            (hb z.2 hA hw k (Finset.mem_Icc.mpr ⟨by omega, hk⟩)).2.2.2.2.2.1 (by positivity)
            |>.trans_eq (by dsimp [a]; rw [coupledTypicalWeibullQ_apply]; ring))
        have hM_le : M ≤ c * coupledTypicalWeibullQ d n z := by
          have ha_nn : 0 ≤ a (n + 1) := mul_nonneg hC.le (add_nonneg (by positivity) (hε_nn _))
          have h2 : a (n + 1) * M ≤ δ := (le_div_iff₀ (by linarith)).mp ha_le.le
          rcases ha_nn.eq_or_lt with h0 | hpos
          · exfalso; rw [← h0, zero_mul] at hdiff_le; linarith [le_trans hz hdiff_le]
          · nlinarith [le_trans hz hdiff_le]
        by_cases h1 : 1 ≤ |c * coupledTypicalWeibullQ d n z - limitTypicalVar d z.1|
        · exact Or.inl (Or.inl (Or.inl (Or.inl h1)))
        · push Not at h1
          have hlim : M - 1 ≤ limitTypicalVar d z.1 := by linarith [(abs_sub_le_iff.mp h1.le).1]
          have hnn : 0 ≤ z.1 / (1 - z.1) := div_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
          exact Or.inl (Or.inl (Or.inl (Or.inr <| (Real.rpow_le_rpow (by linarith) hlim hd.le
            |>.trans_eq (by rw [limitTypicalVar_apply, limitTypicalVar_apply, ← Real.rpow_mul hnn,
              one_div_mul_cancel hd.ne', div_one])))))
      · push Not at hk; rw [bulkCutoff_def] at hk
        have hreal := (Nat.cast_le (α := ℝ).mpr (show n + 1 - kappaCoupling (n + 1) ≤ _ by omega)
          ).trans (Nat.floor_le (mul_nonneg hm_pos.le hu.1.le))
        rw [Nat.cast_sub hκ_le] at hreal
        exact Or.inl (Or.inr ⟨le_of_mul_le_mul_left (by
          rw [mul_sub, mul_one, mul_div_cancel₀ _ hm_pos.ne']; exact hreal) hm_pos, hu.2⟩)
    have hE₁ : Pq.real E₁ < η / 4 := by
      let g : ℝ × ℝ → ℝ := fun p ↦ |c * p.2 - limitTypicalVar d p.1|
      have hg : Measurable g := ((measurable_const.mul measurable_snd).sub
        ((measurable_limitTypicalVar d).comp measurable_fst)).norm
      have hmeas := congrArg (fun ν : Measure ℝ ↦ ν.real (Ici (1 : ℝ)))
        ((identDistrib_pair_coupledTypicalWeibullQ hd n).comp hg).map_eq
      rw [map_measureReal_apply (hg.comp (measurable_fst.prodMk
            (measurable_coupledTypicalWeibullQ d n))) measurableSet_Ici,
        map_measureReal_apply (hg.comp (measurable_fst.prodMk
            (measurable_coupledTypicalWeibull d n))) measurableSet_Ici] at hmeas
      exact hmeas.trans_lt hw_lt
    have hE₂ : Pq.real E₂ < η / 4 := by
      dsimp only [Pq, E₂]
      rw [measureReal_preimage_fst_prod Q (measurableSet_le measurable_const
          (measurable_limitTypicalVar 1)), (hasTypicalLimitLaw_iff.mp
          hasTypicalLimitLaw_limitTypicalVar).2.2 ((M - 1) ^ d) (Real.rpow_nonneg (by linarith) _),
        hM_sub, div_lt_div_iff₀ (by positivity : 0 < 1 + 4 / η) (by norm_num)]
      have : 4 < η * (1 + 4 / η) := by field_simp [hη.ne']; linarith
      linarith
    have hE₃ : Pq.real E₃ < η / 4 := by
      dsimp only [Pq, E₃]
      rwa [Measure.real, ← Measure.map_apply measurable_snd
        (measurableSet_couplingConcEvent d (n + 1)).compl,
        (measurePreserving_snd (μ := uniformIooMeasure) (ν := Q)).map_eq]
    have hE₄ : Pq.real E₄ < η / 4 := by
      dsimp only [Pq, E₄]
      rw [measureReal_preimage_fst_prod Q measurableSet_Ico, Measure.real,
        uniformIooMeasure_def, Measure.restrict_apply' measurableSet_Ioo]
      refine (ENNReal.toReal_mono (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
        (measure_mono inter_subset_left)).trans_lt ?_
      rw [Real.volume_Ico, sub_sub_cancel, ENNReal.toReal_ofReal (by positivity)]
      exact lt_of_lt_of_le hκ_lt (min_le_left _ _)
    have h0 := (measureReal_mono (μ := Pq) hsub).trans (measureReal_union_le _ _)
    rw [hN₀_zero, add_zero] at h0
    linarith [measureReal_union_le (μ := Pq) (E₁ ∪ E₂ ∪ E₃) E₄,
      measureReal_union_le (μ := Pq) (E₁ ∪ E₂) E₃, measureReal_union_le (μ := Pq) E₁ E₂]
  exact (eventually_atTop.mp hev).imp fun N hN n hn ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]; exact hN n hn

/-- **Theorem 1.1 (distributional part)**: for any density $\rho$ satisfying
`IsNonnegProbDensity ρ` and `HasPseudoDim ρ d`, any vertex sequence $v_n \in V_{n+1}$, and any
$W$ satisfying `HasTypicalLimitLaw W P'`, $(n + 1)^{1/d} c(v_n) \xrightarrow{d} W^{1/d}$ in
$K_{n+1, n+1}^\rho$. -/
theorem tendstoInDistribution_density_matchingCost {Ω' : Type*} [MeasurableSpace Ω']
    {W : Ω' → ℝ} {P' : Measure Ω'} [IsProbabilityMeasure P'] (hW : HasTypicalLimitLaw W P')
    {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ} (hpd : HasPseudoDim ρ d)
    (v : ∀ n : ℕ, Fin (n + 1)) :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (costMeasure ρ) (n + 1)) := fun _ ↦
      have := isProbabilityMeasure_costMeasure hρ; inferInstance
    TendstoInDistribution (fun n ω ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n))
      atTop (fun ω' ↦ (W ω') ^ (1 / d))
      (fun n ↦ bipartiteCostMeasure (costMeasure ρ) (n + 1)) P' := by
  intro _
  have hd : 0 < d := (hasPseudoDim_iff.mp hpd).1
  have : ∀ n, IsProbabilityMeasure
      (bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)) := fun _ ↦
    have := TauCeti.Probability.isProbabilityMeasure_weibullMeasure hd one_pos; inferInstance
  let sc : ℕ → ℝ → ℝ := fun n y ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * y
  have hsc : ∀ n, Measurable (sc n) := fun _ ↦ measurable_const.mul measurable_id
  have hwei_dist : TendstoInDistribution (fun n z ↦ sc n (coupledTypicalWeibullQ d n z))
      atTop (fun ω' ↦ (W ω') ^ (1 / d))
      (fun n ↦ uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))) P' := by
    have hw := tendstoInDistribution_weibull_matchingCost hW hd v
    refine ⟨fun n ↦ ((hsc n).comp (measurable_coupledTypicalWeibullQ d n)).aemeasurable,
      hw.aemeasurable_limit, hw.tendsto.congr fun n ↦ ?_⟩
    ext S _
    simpa [Function.comp_def, sc] using congrArg (fun ν : Measure ℝ ↦ ν S) <|
      ((identDistrib_matchingCost_coupledTypicalWeibull hd (v n)).comp (hsc n)).map_eq.trans
        ((identDistrib_pair_coupledTypicalWeibullQ hd n).comp
          ((hsc n).comp measurable_snd)).map_eq.symm
  have hdens_dist := tendstoInDistribution_of_tendsto_measure_dist_ge hwei_dist
    (fun n ↦ ((hsc n).comp (measurable_coupledTypicalDensity ρ n)).aemeasurable) fun δ hδ ↦ by
      simpa only [Real.dist_eq, Function.comp_def, sc] using
        tendsto_measureReal_coupledTypical_sub hρ hpd hδ
  refine ⟨fun n ↦ ((hsc n).comp (measurable_matchingCost (v n))).aemeasurable,
    hdens_dist.aemeasurable_limit, hdens_dist.tendsto.congr fun n ↦ ?_⟩
  ext S _
  simpa [Function.comp_def, sc] using congrArg (fun ν : Measure ℝ ↦ ν S)
    ((identDistrib_matchingCost_coupledTypicalDensity hρ (v n)).comp (hsc n)).map_eq.symm

/-- Canonical `typicalLimitMeasure` specialization of
`tendstoInDistribution_density_matchingCost` (Theorem 1.1). -/
theorem tendstoInDistribution_density_matchingCost_typicalLimitMeasure
    {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d : ℝ} (hpd : HasPseudoDim ρ d)
    (v : ∀ n : ℕ, Fin (n + 1)) :
    have : ∀ n, IsProbabilityMeasure (bipartiteCostMeasure (costMeasure ρ) (n + 1)) := fun _ ↦
      have := isProbabilityMeasure_costMeasure hρ; inferInstance
    TendstoInDistribution (fun n ω ↦ ((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n))
      atTop (fun x : ℝ ↦ x ^ (1 / d))
      (fun n ↦ bipartiteCostMeasure (costMeasure ρ) (n + 1)) typicalLimitMeasure :=
  tendstoInDistribution_density_matchingCost hasTypicalLimitLaw_id hρ hpd v

/-! ### Section 3: $L^p$ and Moment Convergence -/

private lemma sum_Icc_rpow_neg_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) :
    ∑ j ∈ Finset.Icc 1 m, (j : ℝ) ^ (-q) ≤ (m : ℝ) ^ (1 - q) / (1 - q) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ ↦ t ^ (-q)) volume a b := fun _ _ ↦
    intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -q)
  have hind : ∀ k : ℕ,
      ∑ j ∈ Finset.Icc 1 k, (j : ℝ) ^ (-q) ≤ ∫ t in (0 : ℝ)..(k : ℝ), t ^ (-q) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : (k : ℝ) ≤ (k + 1 : ℝ) := by linarith
      have hstep : (k + 1 : ℝ) ^ (-q) ≤ ∫ t in (k : ℝ)..(k + 1 : ℝ), t ^ (-q) :=
        ((by rw [setIntegral_const, Real.volume_real_Ioc_of_le hk_le]; simp [sub_eq_add_neg] :
            (k + 1 : ℝ) ^ (-q) = ∫ _ in Ioc (k : ℝ) (k + 1 : ℝ), (k + 1 : ℝ) ^ (-q)).trans_le
          (setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (hint _ _).1
            measurableSet_Ioc fun t ht ↦ Real.rpow_le_rpow_of_nonpos
              (lt_of_le_of_lt (Nat.cast_nonneg k) ht.1) ht.2 (by linarith))).trans_eq
          (intervalIntegral.integral_of_le hk_le).symm
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      have := intervalIntegral.integral_add_adjacent_intervals (hint 0 k) (hint k (k + 1))
      push_cast at this ⊢; linarith
  exact (hind m).trans_eq <| by
    rw [integral_rpow (Or.inl (by linarith : -1 < -q)), Real.zero_rpow (by linarith : -q + 1 ≠ 0),
      sub_zero, show -q + 1 = 1 - q by ring]

private lemma tendsto_avg_sub_coupledSortedCost_rpow {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ)
    {d r p : ℝ} (hpd : HasPseudoDim ρ d) (hp : 0 < p) (hpd_lt : p < d)
    (hr : 2 * d * p / (d - p) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p / d - 1) * ∑ k ∈ Finset.Icc 1 (n + 1),
      ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
        ∂quantileCouplingMeasure (n + 1)) atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (p / d - 1) * ∑ k ∈ Finset.Icc 1 (n + 1),
      ∫ u, |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|
        ∂quantileCouplingMeasure (n + 1)) atTop (𝓝 0) := by
  have hd : 0 < d := hp.trans hpd_lt
  have hdp : 0 < d - p := sub_pos.mpr hpd_lt
  have hpr2 : p < r / 2 := by
    have : 2 * p < 2 * d * p / (d - p) := by rw [lt_div_iff₀ hdp]; nlinarith
    linarith
  have h2r_lt : 2 / r < (1 - p / d) / p := by
    rw [show (1 - p / d) / p = (d - p) / (d * p) by field_simp [hd.ne', hp.ne'],
      div_lt_div_iff₀ (by linarith) (mul_pos hd hp)]
    linarith [(div_lt_iff₀ hdp).mp hr]
  let γ : ℝ := (2 / r + (1 - p / d) / p) / 2
  have hγ_lo : 2 / r < γ := by dsimp [γ]; linarith
  have hγ_hi : γ < (1 - p / d) / p := by dsimp [γ]; linarith
  let z : ℕ → ℝ := fun m ↦ if m = 0 then 1 else (m : ℝ) ^ γ
  have hz_pos : ∀ m, 0 < z m := fun m ↦ by
    dsimp [z]; split_ifs with hm; · exact one_pos
    exact Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)) γ
  have hz_omega : Tendsto (fun m : ℕ ↦ (m : ℝ) ^ ((2 : ℝ) / r) / z m) atTop (𝓝 0) :=
    ((tendsto_rpow_neg_atTop (sub_pos.mpr hγ_lo)).comp tendsto_natCast_atTop_atTop).congr' <|
      (eventually_ge_atTop 1).mono fun m hm ↦ by
        simp only [Function.comp_def, z, show m ≠ 0 by omega, ↓reduceIte]
        rw [← Real.rpow_sub (Nat.cast_pos.mpr (by omega))]; congr 1; ring
  obtain ⟨ε, hε_tend, hbulk⟩ :=
    integral_sub_coupledSortedCost_rpow_bulk_le hρ hpd hp hpr2 hmom
  obtain ⟨C, hC, htail⟩ :=
    integral_sub_coupledSortedCost_rpow_tail_le hρ hp hpd_lt (by linarith) hmom hz_pos hz_omega
  let α : ℝ := (1 - p / d) - γ * p
  have hα : 0 < α := by dsimp [α]; linarith [(lt_div_iff₀ hp).mp hγ_hi]
  let B : ℕ → ℝ := fun m ↦ |ε m| / (1 - p / d) + C * ((kappaCoupling m : ℝ) / (m : ℝ) ^ α)
  have hdom : Tendsto B atTop (𝓝 0) := by
    simpa [B] using ((hε_tend.abs).div_const (1 - p / d)).add
      ((tendsto_kappaCoupling_div_rpow hα).const_mul C)
  have hkap_lt : ∀ᶠ m : ℕ in atTop, kappaCoupling m < m := by
    filter_upwards [eventually_ge_atTop 1, (by simpa using tendsto_kappaCoupling_div_rpow one_pos :
      Tendsto (fun m : ℕ ↦ (kappaCoupling m : ℝ) / (m : ℝ)) atTop (𝓝 0)).eventually
        (Iio_mem_nhds one_pos)] with m hm hlt
    exact_mod_cast (div_lt_one (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < m)).mp hlt
  have hbound_both : ∀ᶠ m : ℕ in atTop,
      ((m : ℝ) ^ (p / d - 1) * ∑ k ∈ Finset.Icc 1 m,
          ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
            ∂quantileCouplingMeasure m ≤ B m) ∧
      ((m : ℝ) ^ (p / d - 1) * ∑ k ∈ Finset.Icc 1 m,
          ∫ u, |(weibullCoupledSortedCost d k u) ^ p - (densityCoupledSortedCost ρ k u) ^ p|
            ∂quantileCouplingMeasure m ≤ B m) := by
    filter_upwards [eventually_ge_atTop 1, tendsto_kappaCoupling_atTop.eventually_ge_atTop 1,
      hkap_lt, hbulk, htail] with m hm hκ1 hκ hb ht
    set m₀ : ℕ := bulkCutoff m (kappaCoupling m)
    have hm₀_eq : m₀ = m - kappaCoupling m := bulkCutoff_def m (kappaCoupling m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hbulk_sum : ∑ k ∈ Finset.Icc 1 m₀, (1 : ℝ) / ((m - k : ℕ) : ℝ) ^ (p / d) ≤
        (m : ℝ) ^ (1 - p / d) / (1 - p / d) := by
      rw [show ∑ k ∈ Finset.Icc 1 m₀, (1 : ℝ) / ((m - k : ℕ) : ℝ) ^ (p / d) =
          ∑ j ∈ Finset.Icc (m - m₀) (m - 1), (j : ℝ) ^ (-(p / d)) from
        Finset.sum_nbij (fun k ↦ m - k)
          (fun _ hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          (fun _ h1 _ h2 h ↦ by
            simp only [Finset.mem_coe, Finset.mem_Icc] at h1 h2; dsimp only at h; omega)
          (fun j hj ↦ by
            simp only [Finset.mem_coe, Finset.mem_Icc] at hj
            exact ⟨m - j, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
              by dsimp only; omega⟩)
          (fun _ _ ↦ by rw [Real.rpow_neg (Nat.cast_nonneg _), one_div])]
      exact (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
        (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans
        (sum_Icc_rpow_neg_le (div_pos hp hd) ((div_lt_one hd).mpr hpd_lt) m)
    have hcomb : ∀ f : ℕ → ℝ, (∀ k ∈ Finset.Icc 1 m₀, f k ≤ ε m / ((m - k : ℕ) : ℝ) ^ (p / d)) →
        (∀ k ∈ Finset.Icc (m₀ + 1) m, f k ≤ C * (z m) ^ p) →
        (m : ℝ) ^ (p / d - 1) * ∑ k ∈ Finset.Icc 1 m, f k ≤ B m := fun f hfb hft ↦ by
      have hsplit : ∑ k ∈ Finset.Icc 1 m, f k =
          ∑ k ∈ Finset.Icc 1 m₀, f k + ∑ k ∈ Finset.Icc (m₀ + 1) m, f k := by
        rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          rw [Finset.mem_Icc] at h1 h2; omega)]
        congr 1; ext; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hs1 : ∑ k ∈ Finset.Icc 1 m₀, f k ≤ |ε m| * ((m : ℝ) ^ (1 - p / d) / (1 - p / d)) :=
        (Finset.sum_le_sum fun k hk ↦ (hfb k hk).trans ((div_le_div_of_nonneg_right (le_abs_self _)
          (by positivity)).trans_eq (mul_one_div _ _).symm)).trans
          (by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hbulk_sum (abs_nonneg _))
      have hs2 : ∑ k ∈ Finset.Icc (m₀ + 1) m, f k ≤
          C * (kappaCoupling m : ℝ) * (m : ℝ) ^ (γ * p) :=
        (Finset.sum_le_sum hft).trans_eq (by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc,
            show m + 1 - (m₀ + 1) = kappaCoupling m by omega]
          simp only [z, show m ≠ 0 by omega, ↓reduceIte, ← Real.rpow_mul hm_pos.le]; ring)
      refine (hsplit ▸ mul_le_mul_of_nonneg_left (add_le_add hs1 hs2)
        (Real.rpow_nonneg hm_pos.le _)).trans_eq ?_
      have h1 : (m : ℝ) ^ (p / d - 1) * (m : ℝ) ^ (1 - p / d) = 1 := by
        rw [← Real.rpow_add hm_pos, show p / d - 1 + (1 - p / d) = 0 by ring, Real.rpow_zero]
      have h2 : (m : ℝ) ^ (p / d - 1) * (m : ℝ) ^ (γ * p) = ((m : ℝ) ^ α)⁻¹ := by
        rw [← Real.rpow_add hm_pos, show p / d - 1 + γ * p = -α by dsimp [α]; ring,
          Real.rpow_neg hm_pos.le]
      dsimp [B]; rw [div_eq_mul_inv (kappaCoupling m : ℝ), ← h2]; linear_combination
        (|ε m| / (1 - p / d)) * h1
    exact ⟨hcomb _ (fun k hk ↦ (hb k hk).1) (fun k hk ↦ (ht k hk).1),
      hcomb _ (fun k hk ↦ (hb k hk).2) (fun k hk ↦ (ht k hk).2)⟩
  have hds := hdom.comp (tendsto_add_atTop_nat 1)
  have hbs := (tendsto_add_atTop_nat 1).eventually hbound_both
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hds
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
      (hbs.mono fun _ h ↦ h.1),
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hds
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _))
      (hbs.mono fun _ h ↦ h.2)⟩

private lemma abs_add_rpow_le {a b p : ℝ} (hp : 0 < p) :
    |a + b| ^ p ≤ (2 : ℝ) ^ p * (|a| ^ p + |b| ^ p) := by
  refine (Real.rpow_le_rpow (abs_nonneg _) ((abs_add_le a b).trans
    (by linarith [le_max_left |a| |b|, le_max_right |a| |b|] : |a| + |b| ≤ 2 * max |a| |b|))
      hp.le).trans ?_
  rw [Real.mul_rpow (by norm_num) (le_max_of_le_left (abs_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rcases le_total |a| |b| with h | h
  · rw [max_eq_right h]; linarith [Real.rpow_nonneg (abs_nonneg a) p]
  · rw [max_eq_left h]; linarith [Real.rpow_nonneg (abs_nonneg b) p]

private lemma integrable_and_integral_scaled_floor_rpow {n : ℕ} {d p : ℝ}
    {X : ℕ → (Fin (n + 1) × Fin (n + 1) → ℝ) → ℝ}
    (hnn : ∀ k ∈ Finset.Icc 1 (n + 1), ∀ᵐ u ∂quantileCouplingMeasure (n + 1), 0 ≤ X k u)
    (hint : ∀ k ∈ Finset.Icc 1 (n + 1),
      Integrable (fun u ↦ (X k u) ^ p) (quantileCouplingMeasure (n + 1))) :
    Integrable (fun z ↦ |((n + 1 : ℕ) : ℝ) ^ (1 / d) *
        X (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2| ^ p)
      (uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))) ∧
    ∫ z, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * X (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2) ^ p
      ∂(uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))) =
      ((n + 1 : ℕ) : ℝ) ^ (p / d - 1) *
        ∑ k ∈ Finset.Icc 1 (n + 1), ∫ u, (X k u) ^ p ∂quantileCouplingMeasure (n + 1) := by
  let Q := quantileCouplingMeasure (n + 1); let Pq := uniformIooMeasure.prod Q
  let c : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / d)
  let g : ℝ × (Fin (n + 1) × Fin (n + 1) → ℝ) → ℝ :=
    fun z ↦ X (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2
  have hm_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hm_pos _
  have hcp : c ^ p = ((n + 1 : ℕ) : ℝ) ^ (p / d) := by
    dsimp [c]; rw [← Real.rpow_mul hm_pos.le]; congr 1; ring
  obtain ⟨hi, he⟩ := integrable_and_integral_floor_prod_measure (μ := Q) (n := n)
    (F := fun k u ↦ (X k u) ^ p) hint
  have h2 : ∀ᵐ z ∂Pq, ∀ k ∈ Finset.Icc 1 (n + 1), 0 ≤ X k z.2 :=
    (measurePreserving_snd (μ := uniformIooMeasure) (ν := Q)).quasiMeasurePreserving.ae
      ((ae_ball_iff (Finset.countable_toSet _)).mpr hnn)
  have hg_nn : ∀ᵐ z ∂Pq, 0 ≤ g z := by
    filter_upwards [ae_fst_mem_Ioo_prod Q, h2] with z hz1 hz2
    have hlt : Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) < n + 1 :=
      (Nat.floor_lt (mul_nonneg hm_pos.le hz1.1.le)).mpr (mul_lt_of_lt_one_right hm_pos hz1.2)
    exact hz2 _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h1 : (fun z ↦ ((n + 1 : ℕ) : ℝ) ^ (p / d) * (g z) ^ p) =ᵐ[Pq] fun z ↦ (c * g z) ^ p :=
    hg_nn.mono fun z h0 ↦ by dsimp only; rw [Real.mul_rpow hc_pos.le h0, hcp]
  refine ⟨(hi.const_mul _).congr (hg_nn.mono fun z h0 ↦ by
      dsimp only; rw [abs_of_nonneg (mul_nonneg hc_pos.le h0), Real.mul_rpow hc_pos.le h0, hcp]),
    (integral_congr_ae h1.symm).trans ?_⟩
  rw [integral_const_mul, he, ← mul_assoc, mul_one_div, ← Real.rpow_sub_one hm_pos.ne']

/-- **Theorem 1.1 (coupled $L^p$ convergence)**: for $0 < p < d$,
`HasPseudoDim ρ d`, and finite $r$-th moment ($r > 2 d p / (d - p)$), coupled $L^p$ convergence. -/
theorem tendsto_Lp_density_coupled {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d r p : ℝ}
    (hpd : HasPseudoDim ρ d) (hp : 0 < p) (hpd_lt : p < d)
    (hr : 2 * d * p / (d - p) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ)) :
    Tendsto (fun n : ℕ ↦ ∫ z, |((n + 1 : ℕ) : ℝ) ^ (1 / d) * coupledTypicalDensity ρ n z -
        limitTypicalVar d z.1| ^ p
          ∂(uniformIooMeasure.prod (quantileCouplingMeasure (n + 1)))) atTop (𝓝 0) := by
  have hd : 0 < d := hp.trans hpd_lt
  have hpr : p < r := by
    linarith [(lt_div_iff₀ (sub_pos.mpr hpd_lt)).mpr (by nlinarith : 2 * p * (d - p) < 2 * d * p)]
  have h1 := (tendsto_avg_sub_coupledSortedCost_rpow hρ hpd hp hpd_lt hr hmom).1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [mul_zero, add_zero] using
      (h1.add (tendsto_Lp_weibull_coupled (d := d) (p := p) hp hpd_lt)).const_mul ((2 : ℝ) ^ p))
    (fun _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun n ↦ ?_
  let Pq := uniformIooMeasure.prod (quantileCouplingMeasure (n + 1))
  let c : ℝ := ((n + 1 : ℕ) : ℝ) ^ (1 / d)
  let fD := fun z ↦ c * coupledTypicalDensity ρ n z
  let fW := fun z ↦ c * coupledTypicalWeibullQ d n z
  let fL : ℝ × (Fin (n + 1) × Fin (n + 1) → ℝ) → ℝ := fun z ↦ limitTypicalVar d z.1
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  have hsub_int : Integrable (fun z ↦ |fW z - fD z| ^ p) Pq ∧
      ∫ z, |fW z - fD z| ^ p ∂Pq = ((n + 1 : ℕ) : ℝ) ^ (p / d - 1) * ∑ k ∈ Finset.Icc 1 (n + 1),
        ∫ u, |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u| ^ p
          ∂quantileCouplingMeasure (n + 1) := by
    have hsf := integrable_and_integral_scaled_floor_rpow (n := n) (d := d)
      (X := fun k u ↦ |weibullCoupledSortedCost d k u - densityCoupledSortedCost ρ k u|)
      (fun _ _ ↦ Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (fun k _ ↦ integrable_sub_coupledSortedCost_rpow hρ hd hp hpr hmom (n + 1) k)
    have hfeq : ∀ z, |fW z - fD z| =
        c * |weibullCoupledSortedCost d (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2 -
          densityCoupledSortedCost ρ (Nat.floor (((n + 1 : ℕ) : ℝ) * z.1) + 1) z.2| := fun z ↦ by
      dsimp [fW, fD]
      rw [coupledTypicalWeibullQ_apply, coupledTypicalDensity_apply, ← mul_sub, abs_mul,
        abs_of_pos hc_pos]
    exact ⟨by simpa only [hfeq, abs_mul, abs_of_pos hc_pos, abs_abs, c] using hsf.1,
      by simpa only [hfeq, c] using hsf.2⟩
  have hwei_int : Integrable (fun z ↦ |fW z - fL z| ^ p) Pq ∧
      ∫ z, |fW z - fL z| ^ p ∂Pq =
        ∫ z, |c * coupledTypicalWeibull d n z - limitTypicalVar d z.1| ^ p
          ∂(uniformIooMeasure.prod (expResampleMeasure (n + 1))) := by
    let g : ℝ × ℝ → ℝ := fun q ↦ |c * q.2 - limitTypicalVar d q.1| ^ p
    have hg : Measurable g := (((measurable_const.mul measurable_snd).sub
      ((measurable_limitTypicalVar d).comp measurable_fst)).norm).pow_const p
    have hw_int : Integrable (fun z ↦ |fW z| ^ p) Pq := by
      simpa only [fW, c, coupledTypicalWeibullQ_apply] using
        (integrable_and_integral_scaled_floor_rpow (n := n) (d := d)
          (fun k _ ↦ ae_nonneg_weibullCoupledSortedCost hd k)
          (fun k _ ↦ integrable_weibullCoupledSortedCost_rpow hd hp (n + 1) k)).1
    have hlim_u : Integrable (fun u : ℝ ↦ |limitTypicalVar d u| ^ p) uniformIooMeasure := by
      refine (hasTypicalLimitLaw_limitTypicalVar.integrable_rpow hp hpd_lt).congr ?_
      rw [uniformIooMeasure_def]; filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      have hnn : 0 ≤ u / (1 - u) := div_nonneg hu.1.le (sub_nonneg.mpr hu.2.le)
      rw [limitTypicalVar_apply, limitTypicalVar_apply, div_one, Real.rpow_one,
        abs_of_nonneg (Real.rpow_nonneg hnn _), ← Real.rpow_mul hnn, one_div_mul_eq_div]
    have hlim_int : Integrable (fun z ↦ |fL z| ^ p) Pq :=
      (measurePreserving_fst (μ := uniformIooMeasure)
        (ν := quantileCouplingMeasure (n + 1))).integrable_comp_of_integrable hlim_u
    refine ⟨((hw_int.add hlim_int).const_mul ((2 : ℝ) ^ p)).mono'
      (hg.comp (measurable_fst.prodMk
        (measurable_coupledTypicalWeibullQ d n))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          show fW z - fL z = fW z + (-fL z) by ring]
        simpa [abs_neg] using abs_add_rpow_le (a := fW z) (b := -fL z) hp),
      ((identDistrib_pair_coupledTypicalWeibullQ hd n).comp hg).integral_eq⟩
  have hpoint : ∀ z, |fD z - fL z| ^ p ≤ (2 : ℝ) ^ p * (|fW z - fD z| ^ p + |fW z - fL z| ^ p) :=
    fun z ↦ by
      have h := abs_add_rpow_le (a := fD z - fW z) (b := fW z - fL z) hp
      rw [sub_add_sub_cancel] at h; rwa [abs_sub_comm (fW z)]
  have hdens_int : Integrable (fun z ↦ |fD z - fL z| ^ p) Pq :=
    ((hsub_int.1.add hwei_int.1).const_mul ((2 : ℝ) ^ p)).mono'
      ((((measurable_const.mul (measurable_coupledTypicalDensity ρ n)).sub
        ((measurable_limitTypicalVar d).comp measurable_fst)).norm.pow_const p)
        |>.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpoint z)
  exact (integral_mono hdens_int ((hsub_int.1.add hwei_int.1).const_mul _) hpoint).trans_eq <| by
    simp only [Pi.add_apply]; rw [integral_const_mul, integral_add hsub_int.1 hwei_int.1,
      hsub_int.2, hwei_int.2]

/-- **Theorem 1.1 ($p$-th moment convergence)**: for $0 < p < d$,
`HasPseudoDim ρ d`, finite $r$-th moment ($r > 2 d p / (d - p)$), and $v_n \in V_{n+1}$,
$\mathbb{E}[((n + 1)^{1/d} c(v_n))^p] \to \frac{p \pi}{d \sin(p \pi / d)}$. -/
theorem tendsto_rpow_density_matchingCost {ρ : ℝ → ℝ} (hρ : IsNonnegProbDensity ρ) {d r p : ℝ}
    (hpd : HasPseudoDim ρ d) (hp : 0 < p) (hpd_lt : p < d)
    (hr : 2 * d * p / (d - p) < r) (hmom : Integrable (fun x : ℝ ↦ |x| ^ r) (costMeasure ρ))
    (v : ∀ n : ℕ, Fin (n + 1)) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) ^ p
          ∂bipartiteCostMeasure (costMeasure ρ) (n + 1))
      atTop (𝓝 (p * Real.pi / (d * Real.sin (p * Real.pi / d)))) := by
  have hd : 0 < d := hp.trans hpd_lt
  have hpr : p < r := by
    linarith [(lt_div_iff₀ (sub_pos.mpr hpd_lt)).mpr (by nlinarith : 2 * p * (d - p) < 2 * d * p)]
  have hr0 : 0 < r := hp.trans hpr
  have hdiff_zero : Tendsto (fun n : ℕ ↦
      ∫ ω, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) ^ p
        ∂bipartiteCostMeasure (costMeasure ρ) (n + 1) -
      ∫ ω, (((n + 1 : ℕ) : ℝ) ^ (1 / d) * matchingCost ω (v n)) ^ p
        ∂bipartiteCostMeasure (TauCeti.Probability.weibullMeasure d 1) (n + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (tendsto_avg_sub_coupledSortedCost_rpow hρ hpd hp hpd_lt hr hmom).2
    have hpow_m : Measurable (fun y : ℝ ↦ (((n + 1 : ℕ) : ℝ) ^ (1 / d) * y) ^ p) :=
      (measurable_const.mul measurable_id).pow_const p
    have hD_eq :=
      ((identDistrib_matchingCost_coupledTypicalDensity hρ (v n)).comp hpow_m).integral_eq
    have hW_eq :=
      ((identDistrib_matchingCost_coupledTypicalWeibull hd (v n)).comp hpow_m).integral_eq.trans
        ((identDistrib_pair_coupledTypicalWeibullQ hd n).comp
          (hpow_m.comp measurable_snd)).integral_eq.symm
    have hD := (integrable_and_integral_scaled_floor_rpow (n := n) (d := d)
      (fun k _ ↦ ae_nonneg_densityCoupledSortedCost hρ k)
      (fun k _ ↦ integrable_densityCoupledSortedCost_rpow hρ hr0 hp hpr hmom (n + 1) k)).2
    have hW := (integrable_and_integral_scaled_floor_rpow (n := n) (d := d)
      (fun k _ ↦ ae_nonneg_weibullCoupledSortedCost hd k)
      (fun k _ ↦ integrable_weibullCoupledSortedCost_rpow hd hp (n + 1) k)).2
    simp only [Function.comp_def, coupledTypicalDensity_apply, coupledTypicalWeibullQ_apply]
      at hD_eq hW_eq
    rw [Real.norm_eq_abs, hD_eq, hW_eq, hD, hW, ← mul_sub, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), ← Finset.sum_sub_distrib]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun k _ ↦ ?_)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [← integral_sub
      (integrable_densityCoupledSortedCost_rpow hρ hr0 hp hpr hmom (n + 1) k)
      (integrable_weibullCoupledSortedCost_rpow hd hp (n + 1) k)]
    exact abs_integral_le_integral_abs.trans_eq
      (integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ abs_sub_comm _ _))
  simpa using hdiff_zero.add (tendsto_rpow_weibull_matchingCost (d := d) (p := p) hp hpd_lt v)

end Papers.arxiv_2510_22701
