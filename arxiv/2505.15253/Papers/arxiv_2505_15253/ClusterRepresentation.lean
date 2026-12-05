module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théo Leblanc, "Exponential moments for
   Hawkes processes under minimal assumptions", arXiv:2505.15253 (v1),
   https://arxiv.org/abs/2505.15253v1, DOI: https://doi.org/10.1214/24-ECP625. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_15253.ClusterSuperposition
public import Papers.arxiv_2505_15253.PredictableIntensity

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Papers.arxiv_2505_15253.ClusterLaplace
import Papers.arxiv_2505_15253.VolterraMartingale
import Papers.arxiv_2505_15253.VolterraProcess
import TauCeti.MeasureTheory.Measure.IntegerValued.Atomic
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Hawkes–Oakes Cluster Representation for Stationary Hawkes Processes (`arXiv:2505.15253v1`)

Formalizes Section 2 of Théo Leblanc, *Exponential moments for Hawkes
processes under minimal assumptions*
(`moment_exp_ECP_post_print.tex`, lines 196–251):

* **Explicit Ulam–Harris cluster point-set union**: defines `hawkesClusterPointSet` collecting all
  birth dates of type-`m` individuals across all clusters spawned by the Poisson immigrant-cluster
  configuration `Ξ`, and proves almost-sure agreement with `(hawkesClusterPointConfig Ξ m).pts`
  under `hawkesClusterProcessLaw μ h` and `SatisfiesAssumptionOne h`.
* **Backward Volterra limit & Laplace-functional uniqueness**: for any stationary multivariate
  linear Hawkes process `(N^m)_{m ∈ M}` under `SatisfiesAssumptionOne h` and any bounded
  nonnegative measurable test function `φ` supported on `(a, b]`, passes `t₀ = a - (n + 1) → -∞` in
  `integral_volterraRightM_b_eq_t₀` using `tendsto_lintegral_volterraPastHazardENN_zero` and
  monotone convergence on `volterraImmDefectENN` to equate the Laplace functional of
  `toMarkedMeasure ∘ N` with that of `toMarkedMeasure ∘ hawkesClusterPointConfig`.
* **Hawkes–Oakes cluster representation**: deduces
  `identDistrib_hawkesClusterPointConfig_of_isHawkesProcess` and
  `ae_pts_hawkesClusterPointConfig_eq_and_identDistrib`.

## Main declarations

* `hawkesClusterPointSet`, `hawkesClusterPointSet_def`, `mem_hawkesClusterPointSet`,
  `ae_pts_hawkesClusterPointConfig_eq_hawkesClusterPointSet`.
* `identDistrib_hawkesClusterPointConfig_of_isHawkesProcess`: Proposition 1.
* `ae_pts_hawkesClusterPointConfig_eq_and_identDistrib`.

## Source correspondence

Corresponds to `moment_exp_ECP_post_print.tex`:
*  (lines 210–217): `hawkesClusterPointSet`,
  `ae_pts_hawkesClusterPointConfig_eq_hawkesClusterPointSet`,
  `identDistrib_hawkesClusterPointConfig_of_isHawkesProcess`,
  `ae_pts_hawkesClusterPointConfig_eq_and_identDistrib`.
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Set TopologicalSpace
open TauCeti.Probability ProbabilityTheory
open scoped BigOperators ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2505_15253

/-! ### 1. Explicit Ulam–Harris point-set union representation -/

section ClusterPointSet

variable {M : Type*} [Fintype M] [MeasurableSpace M]

/-- Explicit Ulam–Harris point-set union of all type-`m` birth dates across all immigrant-rooted
clusters present in `Ξ : Measure ((M × ℝ) × ClusterSample M)`, matching Equation (3) of
. -/
def hawkesClusterPointSet (Ξ : Measure ((M × ℝ) × ClusterSample M)) (m : M) : Set ℝ :=
  {s : ℝ | ∃ (m' : M) (x : ℝ) (γ : ClusterSample M),
    ((m', x), γ) ∈ Ξ.positiveSingletons ∧
      ∃ u ∈ clusterTree m' γ, clusterType m' γ u = m ∧ clusterBirthDate m' x γ u = s}

/-- Defining equation for `hawkesClusterPointSet`. -/
theorem hawkesClusterPointSet_def (Ξ : Measure ((M × ℝ) × ClusterSample M)) (m : M) :
    hawkesClusterPointSet Ξ m =
      {s : ℝ | ∃ (m' : M) (x : ℝ) (γ : ClusterSample M),
        ((m', x), γ) ∈ Ξ.positiveSingletons ∧
          ∃ u ∈ clusterTree m' γ, clusterType m' γ u = m ∧ clusterBirthDate m' x γ u = s} := rfl

@[simp, grind =]
theorem mem_hawkesClusterPointSet {Ξ : Measure ((M × ℝ) × ClusterSample M)} {m : M} {s : ℝ} :
    s ∈ hawkesClusterPointSet Ξ m ↔
      ∃ (m' : M) (x : ℝ) (γ : ClusterSample M),
        ((m', x), γ) ∈ Ξ.positiveSingletons ∧
          ∃ u ∈ clusterTree m' γ, clusterType m' γ u = m ∧ clusterBirthDate m' x γ u = s :=
  Iff.rfl

omit [MeasurableSpace M] in
private lemma singleClusterMeasure_singleton_pos_iff (m₀ : M) (x : ℝ) (γ : ClusterSample M)
    (m : M) (s : ℝ) :
    0 < singleClusterMeasure m₀ x γ m {s} ↔
      ∃ u ∈ clusterTree m₀ γ, clusterType m₀ γ u = m ∧ clusterBirthDate m₀ x γ u = s := by
  classical
  rw [singleClusterMeasure_def, Measure.sum_apply _ (measurableSet_singleton s)]
  constructor
  · intro hpos
    by_contra hno
    push Not at hno
    have hzero : (∑' u : List ℕ,
        (if u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m then
          Measure.dirac (clusterBirthDate m₀ x γ u) else 0) {s}) = 0 := by
      refine tsum_eq_zero_iff.mpr fun u ↦ ?_
      split_ifs with hu
      · rw [Measure.dirac_apply' _ (measurableSet_singleton s)]
        exact Set.indicator_of_notMem
          (fun hs ↦ hno u hu.1 hu.2 (Set.mem_singleton_iff.mp hs)) _
      · rfl
    exact hpos.ne' hzero
  · rintro ⟨u, huT, hutm, hubd⟩
    have hterm : (if u ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u = m then
        Measure.dirac (clusterBirthDate m₀ x γ u) else 0) {s} = 1 := by
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨huT, hutm⟩ hnot,
        Measure.dirac_apply' _ (measurableSet_singleton s),
        Set.indicator_of_mem (Set.mem_singleton_iff.mpr hubd), Pi.one_apply]
    exact zero_lt_one.trans_le (hterm ▸ le_tsum
      (fun u' : List ℕ ↦ (if u' ∈ clusterTree m₀ γ ∧ clusterType m₀ γ u' = m then
        Measure.dirac (clusterBirthDate m₀ x γ u') else 0) {s})
      u)

/-- Under `SatisfiesAssumptionOne h`, `hawkesClusterProcessLaw μ h`-almost surely the point set
`(hawkesClusterPointConfig Ξ m).pts` equals the explicit Ulam–Harris union
`hawkesClusterPointSet Ξ m` for all `m : M`. -/
theorem ae_pts_hawkesClusterPointConfig_eq_hawkesClusterPointSet [MeasurableSingletonClass M]
    (μ : M → ℝ≥0) {h : M → M → ℝ≥0 → ℝ≥0} (hA1 : SatisfiesAssumptionOne h) :
    ∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h, ∀ m : M,
      (hawkesClusterPointConfig Ξ m).pts = hawkesClusterPointSet Ξ m := by
  let _ : DiscreteMeasurableSpace M := ⟨fun s ↦ s.toFinite.measurableSet⟩
  let _ : PolishSpace ℝ≥0 := NNReal.isClosedEmbedding_coe.polishSpace
  have _ : StandardBorelSpace M := inferInstance
  have _ : StandardBorelSpace (ClusterSample M) := inferInstance
  have _ : StandardBorelSpace ((M × ℝ) × ClusterSample M) := inferInstance
  have hprm := isPoissonRandomMeasure_hawkesClusterProcessLaw μ h
  filter_upwards [hprm.ae_sigmaFinite, hprm.ae_isIntegerValued,
    ae_isSimpleLocallyFiniteIntegerValued_hawkesClusterSuperpositionMeasure μ hA1]
    with Ξ hsig hint hsup m
  ext s
  have _ : SigmaFinite Ξ := hsig
  have hint' : Ξ.IsIntegerValued := hint
  have hmem_iff : s ∈ (hawkesClusterPointConfig Ξ m).pts ↔
      0 < (hawkesClusterPointConfig Ξ m).toMeasure {s} := by
    rw [PointConfig.toMeasure_singleton_apply]
    by_cases hs : s ∈ (hawkesClusterPointConfig Ξ m).pts
    · simp [hs]
    · simp [hs]
  rw [hmem_iff, hsup.2.2 m, hawkesClusterSuperpositionMeasure_def,
    Measure.bind_apply (measurableSet_singleton s) (measurable_singleClusterMeasure m).aemeasurable]
  conv_lhs => rhs; rw [hint'.eq_sum_smul_dirac]
  have hf_meas : Measurable fun p : (M × ℝ) × ClusterSample M ↦
      singleClusterMeasure p.1.1 p.1.2 p.2 m {s} :=
    (Measure.measurable_coe (measurableSet_singleton s)).comp (measurable_singleClusterMeasure m)
  rw [lintegral_sum_measure]
  have hterm (p : Ξ.positiveSingletons) :
      ∫⁻ x, singleClusterMeasure x.1.1 x.1.2 x.2 m {s} ∂(Ξ {p.1} • Measure.dirac p.1) =
        Ξ {p.1} * singleClusterMeasure p.1.1.1 p.1.1.2 p.1.2 m {s} := by
    rw [lintegral_smul_measure, smul_eq_mul, lintegral_dirac' _ hf_meas]
  simp_rw [hterm]
  constructor
  · intro hpos
    by_contra hno
    have hzero : (∑' p : Ξ.positiveSingletons,
        Ξ {p.1} * singleClusterMeasure p.1.1.1 p.1.1.2 p.1.2 m {s}) = 0 := by
      refine tsum_eq_zero_iff.mpr fun p ↦ ?_
      have hsc_zero : singleClusterMeasure p.1.1.1 p.1.1.2 p.1.2 m {s} = 0 := by
        by_contra hne
        exact hno ⟨p.1.1.1, p.1.1.2, p.1.2, p.2,
          (singleClusterMeasure_singleton_pos_iff p.1.1.1 p.1.1.2 p.1.2 m s).mp
            (pos_iff_ne_zero.mpr hne)⟩
      rw [hsc_zero, mul_zero]
    exact hpos.ne' hzero
  · rintro ⟨m', x, γ, hp, hu⟩
    have hmul_pos : 0 < Ξ {((m', x), γ)} * singleClusterMeasure m' x γ m {s} :=
      ENNReal.mul_pos ((Measure.mem_positiveSingletons_iff Ξ ((m', x), γ)).mp hp)
        ((singleClusterMeasure_singleton_pos_iff m' x γ m s).mpr hu).ne'
    exact hmul_pos.trans_le (le_tsum
      (fun p : Ξ.positiveSingletons ↦
        Ξ {p.1} * singleClusterMeasure p.1.1.1 p.1.1.2 p.1.2 m {s})
      ⟨((m', x), γ), hp⟩)

end ClusterPointSet

/-! ### 2. Backward Volterra limit and Hawkes–Oakes cluster representation -/

section ClusterRepresentation

private lemma one_sub_expNeg_le (x : ℝ≥0∞) : 1 - (ENNReal.expNeg x : ℝ≥0∞) ≤ x := by
  by_cases hx : x = ⊤
  · subst hx; simp
  · have hcoe : (ENNReal.expNeg x : ℝ≥0∞) = ENNReal.ofReal (Real.exp (-x.toReal)) := by
      have h1 : x = ((Real.toNNReal x.toReal : ℝ≥0) : ℝ≥0∞) := (ENNReal.ofReal_toReal hx).symm
      conv_lhs => rw [h1, ENNReal.expNeg_coe]
      rw [Real.coe_toNNReal _ ENNReal.toReal_nonneg]
      rfl
    rw [hcoe, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (Real.exp_pos _).le]
    calc ENNReal.ofReal (1 - Real.exp (-x.toReal))
        ≤ ENNReal.ofReal x.toReal :=
          ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-x.toReal)])
      _ = x := ENNReal.ofReal_toReal hx

private lemma laplaceFunctional_toMarkedMeasure_eq_hawkesClusterPointConfig {Ω M : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) (hA1 : SatisfiesAssumptionOne h)
    {a b C : ℝ} (hab : a < b) {φ : M → ℝ → ℝ}
    (hφ_m : ∀ m, Measurable (φ m)) (hφ_nn : ∀ m t, 0 ≤ φ m t)
    (hφ_le : ∀ m t, φ m t ≤ C) (hφ_supp : ∀ m t, t ∉ Set.Ioc a b → φ m t = 0) :
    P.laplaceFunctional (toMarkedMeasure ∘ N) (fun p ↦ ENNReal.ofReal (φ p.1 p.2)) =
      (hawkesClusterProcessLaw μ h).laplaceFunctional
        (toMarkedMeasure ∘ hawkesClusterPointConfig) (fun p ↦ ENNReal.ofReal (φ p.1 p.2)) := by
  have _ := hH.isProbabilityMeasure
  let _ : MeasurableSpace Ω := mΩ
  let _ : DiscreteMeasurableSpace M := ⟨fun s ↦ s.toFinite.measurableSet⟩
  have hsupp_b : ∀ m t, b < t → φ m t = 0 := fun m t ht ↦ hφ_supp m t fun hmem ↦ ht.not_ge hmem.2
  have hlhs_pt (ω : Ω) :
      (ENNReal.expNeg (∫⁻ p, ENNReal.ofReal (φ p.1 p.2)
          ∂(toMarkedMeasure ∘ N) ω) : ℝ≥0∞) =
        ENNReal.ofReal (volterraRightM μ h N φ b b ω) := by
    have hphi_eq : ∫⁻ p, ENNReal.ofReal (φ p.1 p.2) ∂toMarkedMeasure (N ω) =
        volterraPastPhiENN N φ b ω := by
      have hm_joint : Measurable fun p : M × ℝ ↦ ENNReal.ofReal (φ p.1 p.2) :=
        ENNReal.measurable_ofReal.comp
          (measurable_from_prod_countable_right (f := fun p : M × ℝ ↦ φ p.1 p.2) hφ_m)
      rw [lintegral_toMarkedMeasure (N ω) (φ := fun p : M × ℝ ↦ ENNReal.ofReal (φ p.1 p.2))
          hm_joint,
        volterraPastPhiENN_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← lintegral_indicator measurableSet_Iic]
      refine lintegral_congr fun t ↦ ?_
      by_cases ht : t ∈ Set.Iic b
      · rw [Set.indicator_of_mem ht]
      · rw [Set.indicator_of_notMem ht, hsupp_b m t (not_le.mp ht), ENNReal.ofReal_zero]
    have hhaz_b : volterraPastHazardENN h N φ b b ω = 0 := by
      rw [volterraPastHazardENN_def]
      exact Finset.sum_eq_zero fun m' _ ↦ lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall
        fun x ↦ by simp)
    have hexp_b : volterraRightExpENN μ h N φ b b ω =
        ∫⁻ p, ENNReal.ofReal (φ p.1 p.2) ∂toMarkedMeasure (N ω) := by
      rw [volterraRightExpENN_def, hhaz_b, volterraImmDefectENN_self_b, add_zero, add_zero, hphi_eq]
    rw [Function.comp_apply, ← hexp_b, volterraRightM_def, ENNReal.ofReal_coe_nnreal]
  have hM_int (t : ℝ) : Integrable (volterraRightM μ h N φ b t) P :=
    Integrable.of_bound
      (measurable_volterraRightM μ hH.measurable_kernel hH.measurable_process
        hφ_m b t).aestronglyMeasurable
      1 (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (volterraRightM_nonneg _ _ _ _ _ _ _)]
        exact volterraRightM_le_one _ _ _ _ _ _ _)
  let M_b : ℝ := ∫ ω, volterraRightM μ h N φ b b ω ∂P
  have hlhs_eq : P.laplaceFunctional (toMarkedMeasure ∘ N) (fun p ↦ ENNReal.ofReal (φ p.1 p.2)) =
      ENNReal.ofReal M_b := by
    rw [Measure.laplaceFunctional_def, lintegral_congr hlhs_pt,
      ofReal_integral_eq_lintegral_ofReal (hM_int b)
        (Eventually.of_forall fun ω ↦ volterraRightM_nonneg _ _ _ _ _ _ _)]
  let I_inf : ℝ≥0∞ :=
    ∑ m : M, (μ m : ℝ≥0∞) * ∫⁻ x in Set.Iic b, ENNReal.ofReal (clusterLaplaceDefect h φ m x)
      ∂volume
  have hrhs_eq : (hawkesClusterProcessLaw μ h).laplaceFunctional
        (toMarkedMeasure ∘ hawkesClusterPointConfig) (fun p ↦ ENNReal.ofReal (φ p.1 p.2)) =
      (ENNReal.expNeg I_inf : ℝ≥0∞) := by
    rw [laplaceFunctional_hawkesClusterPointConfig μ hA1 hφ_m]
    congr 2
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    have hdef_eq (x : ℝ) :
        1 - ∫⁻ γ, (ENNReal.expNeg (∑' u : List ℕ,
            {γ' : ClusterSample M | u ∈ clusterTree m γ'}.indicator
              (fun γ' ↦ ENNReal.ofReal (φ (clusterType m γ' u)
                (clusterBirthDate m x γ' u))) γ) : ℝ≥0∞) ∂poissonClusterMeasure h =
          ENNReal.ofReal (clusterLaplaceDefect h φ m x) := by
      have hm_g : Measurable fun γ : ClusterSample M ↦
          ((ENNReal.expNeg (clusterMarkedFunctionalENN m x φ γ) : ℝ≥0) : ℝ) :=
        NNReal.continuous_coe.measurable.comp
          (ENNReal.measurable_expNeg.comp (measurable_clusterMarkedFunctionalENN m x hφ_m))
      have hint_g : Integrable (fun γ : ClusterSample M ↦
            ((ENNReal.expNeg (clusterMarkedFunctionalENN m x φ γ) : ℝ≥0) : ℝ))
          (poissonClusterMeasure h) :=
        Integrable.of_bound hm_g.aestronglyMeasurable 1 (Eventually.of_forall fun γ ↦ by
          rw [Real.norm_of_nonneg (NNReal.coe_nonneg _)]
          exact NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
      have hlap_enn : ENNReal.ofReal (clusterLaplace h φ m x) =
          ∫⁻ γ, (ENNReal.expNeg (clusterMarkedFunctionalENN m x φ γ) : ℝ≥0∞)
            ∂poissonClusterMeasure h := by
        rw [clusterLaplace_def, ofReal_integral_eq_lintegral_ofReal hint_g
          (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _)]
        exact lintegral_congr fun _ ↦ ENNReal.ofReal_coe_nnreal
      simp_rw [← clusterMarkedFunctionalENN_def]
      rw [← hlap_enn, ← ENNReal.ofReal_one,
        ← ENNReal.ofReal_sub _ (clusterLaplace_nonneg h φ m x), clusterLaplaceDefect_def]
    simp_rw [hdef_eq]
    rw [← lintegral_indicator measurableSet_Iic]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ Set.Iic b
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx,
        clusterLaplaceDefect_eq_zero_of_support_le h hsupp_b (not_le.mp hx) m, ENNReal.ofReal_zero]
  let t₀ (n : ℕ) : ℝ := a - ((n + 1 : ℕ) : ℝ)
  have ht₀_lt_a (n : ℕ) : t₀ n < a := by
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp only [t₀]; linarith
  have ht₀_lt_b (n : ℕ) : t₀ n < b := (ht₀_lt_a n).trans hab
  have ht₀_anti : Antitone t₀ := fun i j hij ↦ by
    have hle : ((i + 1 : ℕ) : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hij 1
    dsimp only [t₀]; linarith
  have htend_imm :
      Tendsto (fun n : ℕ ↦ volterraImmDefectENN μ h φ b (t₀ n)) atTop (nhds I_inf) := by
    have hterm (m : M) :
        Tendsto (fun n : ℕ ↦
            ∫⁻ s in Set.Ioc (t₀ n) b, ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume)
          atTop
          (nhds (∫⁻ s in Set.Iic b, ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume)) := by
      let f_n (n : ℕ) (s : ℝ) : ℝ≥0∞ :=
        (Set.Ioc (t₀ n) b).indicator (fun s ↦ ENNReal.ofReal (clusterLaplaceDefect h φ m s)) s
      have hm_f (n : ℕ) : Measurable (f_n n) :=
        (ENNReal.measurable_ofReal.comp (measurable_clusterLaplaceDefect h hφ_m m)).indicator
          measurableSet_Ioc
      have hmono_f : Monotone f_n := fun i j hij s ↦ Set.indicator_le_indicator_of_subset
        (Set.Ioc_subset_Ioc_left (ht₀_anti hij)) (fun _ ↦ zero_le) s
      have hsup_f : (fun s ↦ ⨆ n : ℕ, f_n n s) =
          (Set.Iic b).indicator (fun s ↦ ENNReal.ofReal (clusterLaplaceDefect h φ m s)) := by
        ext s
        by_cases hsb : s ≤ b
        · obtain ⟨n₀, hn₀⟩ := exists_nat_gt (a - s)
          have hs_mem : s ∈ Set.Ioc (t₀ n₀) b := ⟨by
            have hle : (n₀ : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := by
              exact_mod_cast Nat.le_succ n₀
            dsimp only [t₀]; linarith, hsb⟩
          refine le_antisymm (iSup_le fun n ↦ ?_) ?_
          · by_cases hsn : s ∈ Set.Ioc (t₀ n) b
            · simp [f_n, hsn, hsb]
            · simp [f_n, hsn]
          · rw [Set.indicator_of_mem (hsb : s ∈ Set.Iic b)]
            exact (Set.indicator_of_mem hs_mem _).symm.trans_le (le_iSup (fun n ↦ f_n n s) n₀)
        · simp [f_n, hsb]
      have hsup_int :
          (∫⁻ s in Set.Iic b, ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume) =
            ⨆ n : ℕ, ∫⁻ s in Set.Ioc (t₀ n) b,
              ENNReal.ofReal (clusterLaplaceDefect h φ m s) ∂volume := by
        rw [← lintegral_indicator measurableSet_Iic, ← hsup_f, lintegral_iSup hm_f hmono_f]
        exact iSup_congr fun n ↦ lintegral_indicator measurableSet_Ioc _
      rw [hsup_int]
      exact tendsto_atTop_iSup fun i j hij ↦
        lintegral_mono' (Measure.restrict_mono (Set.Ioc_subset_Ioc_left (ht₀_anti hij)) le_rfl)
          fun _ ↦ le_rfl
    simp_rw [volterraImmDefectENN_def]
    exact tendsto_finsetSum Finset.univ fun m _ ↦
      ENNReal.Tendsto.const_mul (hterm m) (Or.inr ENNReal.coe_ne_top)
  let c (n : ℕ) : ℝ := ((ENNReal.expNeg (volterraImmDefectENN μ h φ b (t₀ n)) : ℝ≥0) : ℝ)
  let c_inf : ℝ := ((ENNReal.expNeg I_inf : ℝ≥0) : ℝ)
  have htend_c : Tendsto c atTop (nhds c_inf) :=
    (NNReal.continuous_coe.comp ENNReal.continuous_expNeg).continuousAt.tendsto.comp htend_imm
  have hM_eq_t₀ (n : ℕ) : M_b = ∫ ω, volterraRightM μ h N φ b (t₀ n) ω ∂P :=
    integral_volterraRightM_b_eq_t₀ hH hstat hA1 hφ_m hφ_nn hφ_le hφ_supp (ht₀_lt_b n)
  have hM_split (n : ℕ) (ω : Ω) :
      volterraRightM μ h N φ b (t₀ n) ω =
        ((ENNReal.expNeg (volterraPastHazardENN h N φ b (t₀ n) ω) : ℝ≥0) : ℝ) * c n := by
    have hphi_zero : volterraPastPhiENN N φ (t₀ n) ω = 0 := by
      rw [volterraPastPhiENN_def]
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [← lintegral_indicator measurableSet_Iic]
      refine lintegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x ↦ ?_)
      by_cases hx : x ∈ Set.Iic (t₀ n)
      · have hnot : x ∉ Set.Ioc a b := fun hmem ↦ (hx.trans_lt (ht₀_lt_a n)).not_gt hmem.1
        simp [hx, hφ_supp m x hnot]
      · simp [hx]
    rw [volterraRightM_def, volterraRightExpENN_def, hphi_zero, zero_add, ENNReal.expNeg_add,
      NNReal.coe_mul]
  have hMb_le_c (n : ℕ) : M_b ≤ c n := by
    rw [hM_eq_t₀ n]
    calc ∫ ω, volterraRightM μ h N φ b (t₀ n) ω ∂P
        ≤ ∫ _ : Ω, c n ∂P := by
          refine integral_mono (hM_int (t₀ n)) (integrable_const _) fun ω ↦ ?_
          rw [hM_split n ω]
          exact mul_le_of_le_one_left (NNReal.coe_nonneg _)
            (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
      _ = c n := by simp
  have hMb_le : M_b ≤ c_inf := le_of_tendsto_of_tendsto' tendsto_const_nhds htend_c hMb_le_c
  have hc_sub_le (n : ℕ) :
      ENNReal.ofReal (c n - M_b) ≤ ∫⁻ ω, volterraPastHazardENN h N φ b (t₀ n) ω ∂P := by
    have hpt (ω : Ω) : ENNReal.ofReal (c n - volterraRightM μ h N φ b (t₀ n) ω) ≤
        volterraPastHazardENN h N φ b (t₀ n) ω := by
      have hle_diff : c n - volterraRightM μ h N φ b (t₀ n) ω ≤
          1 - ((ENNReal.expNeg (volterraPastHazardENN h N φ b (t₀ n) ω) : ℝ≥0) : ℝ) := by
        rw [hM_split n ω]
        have hfac : c n - ((ENNReal.expNeg (volterraPastHazardENN h N φ b (t₀ n) ω) : ℝ≥0) : ℝ) *
              c n = c n * (1 - ((ENNReal.expNeg (volterraPastHazardENN h N φ b (t₀ n) ω) : ℝ≥0) :
                ℝ)) := by ring
        rw [hfac]
        exact mul_le_of_le_one_left
          (sub_nonneg.mpr (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _)))
          (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
      refine (ENNReal.ofReal_le_ofReal hle_diff).trans ?_
      rw [ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_one,
        ENNReal.ofReal_coe_nnreal]
      exact one_sub_expNeg_le _
    have hint_diff : Integrable (fun ω ↦ c n - volterraRightM μ h N φ b (t₀ n) ω) P :=
      (integrable_const _).sub (hM_int (t₀ n))
    have hnn_diff : ∀ᵐ ω ∂P, 0 ≤ c n - volterraRightM μ h N φ b (t₀ n) ω :=
      Eventually.of_forall fun ω ↦ by
        rw [hM_split n ω, sub_nonneg]
        exact mul_le_of_le_one_left (NNReal.coe_nonneg _)
          (NNReal.coe_le_one.mpr (ENNReal.expNeg_le_one _))
    have hint_eq : ∫ ω, (c n - volterraRightM μ h N φ b (t₀ n) ω) ∂P = c n - M_b := by
      rw [integral_sub (integrable_const _) (hM_int (t₀ n)), integral_const, probReal_univ,
        one_smul, hM_eq_t₀ n]
    rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hint_diff hnn_diff]
    exact lintegral_mono hpt
  have hφ_int (m : M) : Integrable (φ m) volume := by
    have hIoc : IntegrableOn (φ m) (Set.Ioc a b) volume :=
      IntegrableOn.of_bound (by simp [Real.volume_Ioc]) (hφ_m m).aestronglyMeasurable C
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (hφ_nn m t)]
          exact hφ_le m t)
    exact hIoc.integrable_of_forall_notMem_eq_zero fun t ht ↦ hφ_supp m t ht
  have htend_haz := tendsto_lintegral_volterraPastHazardENN_zero hH hstat hA1 hφ_m hφ_nn hφ_int a b
  have htend_ofReal : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (c n - M_b)) atTop
      (nhds (ENNReal.ofReal (c_inf - M_b))) :=
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp (htend_c.sub tendsto_const_nhds)
  have hzero_lim : ENNReal.ofReal (c_inf - M_b) = 0 :=
    tendsto_nhds_unique htend_ofReal (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds htend_haz (fun _ ↦ zero_le) hc_sub_le)
  have hc_le_Mb : c_inf ≤ M_b := sub_nonpos.mp (ENNReal.ofReal_eq_zero.mp hzero_lim)
  have hMb_eq : M_b = c_inf := le_antisymm hMb_le hc_le_Mb
  rw [hlhs_eq, hrhs_eq, hMb_eq]
  exact ENNReal.ofReal_coe_nnreal

/-- **Hawkes–Oakes cluster representation**: under
`SatisfiesAssumptionOne h`, any stationary multivariate linear Hawkes process `(N^m)_{m ∈ M}` has
the same joint distribution as the canonical cluster superposition `hawkesClusterPointConfig` under
`hawkesClusterProcessLaw μ h`. -/
theorem identDistrib_hawkesClusterPointConfig_of_isHawkesProcess {Ω M : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) (hA1 : SatisfiesAssumptionOne h) :
    IdentDistrib N hawkesClusterPointConfig P (hawkesClusterProcessLaw μ h) := by
  have _ := hH.isProbabilityMeasure
  let _ : MeasurableSpace Ω := mΩ
  let _ : DiscreteMeasurableSpace M := ⟨fun s ↦ s.toFinite.measurableSet⟩
  exact identDistrib_of_laplaceFunctional_bounded_Ioc_eq
    (measurable_pi_iff.mpr hH.measurable_process) measurable_hawkesClusterPointConfig
    fun a b C hab _ φ hφ_m hφ_nn hφ_le hφ_supp ↦
      laplaceFunctional_toMarkedMeasure_eq_hawkesClusterPointConfig hH hstat hA1
        hab hφ_m hφ_nn hφ_le hφ_supp

/-- Combined Ulam–Harris cluster-representation statement: under
`SatisfiesAssumptionOne h`, `hawkesClusterPointConfig` almost surely has points equal to the
explicit Ulam–Harris birth-date union `hawkesClusterPointSet`, and any stationary Hawkes process
`N` has the same distribution as `hawkesClusterPointConfig`. -/
theorem ae_pts_hawkesClusterPointConfig_eq_and_identDistrib {Ω M : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype M] [MeasurableSpace M] [MeasurableSingletonClass M]
    {P : Measure Ω} {ℱ : Filtration ℝ mΩ} {μ : M → ℝ≥0} {h : M → M → ℝ≥0 → ℝ≥0}
    {N : Ω → M → PointConfig ℝ} (hH : IsHawkesProcess P ℱ μ h N)
    (hstat : IsStationaryPointProcess P N) (hA1 : SatisfiesAssumptionOne h) :
    (∀ᵐ Ξ ∂hawkesClusterProcessLaw μ h, ∀ m : M,
      (hawkesClusterPointConfig Ξ m).pts = hawkesClusterPointSet Ξ m) ∧
      IdentDistrib N hawkesClusterPointConfig P (hawkesClusterProcessLaw μ h) :=
  ⟨ae_pts_hawkesClusterPointConfig_eq_hawkesClusterPointSet μ hA1,
    identDistrib_hawkesClusterPointConfig_of_isHawkesProcess hH hstat hA1⟩

end ClusterRepresentation

end Papers.arxiv_2505_15253
