module

/- Source paper attribution (adapted work):
   Title: "Functional Laws of Large Numbers for Marked Hawkes Processes and Compound Marked
     Hawkes Processes"
   Authors: Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and Anatoliy Swishchuk
   Source: arXiv:2510.24293 (arXiv:2510.24293v1), https://arxiv.org/abs/2510.24293
   Copyright © 2025 Tomasz R. Bielecki, Jacek Jakubowski, Mariusz Niewęgłowski, and
     Anatoliy Swishchuk.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
     https://creativecommons.org/licenses/by/4.0/
     Legal code (including Section 5 disclaimer of warranties, provided without warranties):
     https://creativecommons.org/licenses/by/4.0/legalcode
   Adaptation notice: This Lean 4 module is an AI-generated formalization adapted and modified
     from the source preprint above. No endorsement by the original authors is implied. -/

public import PaperLib.Probability.PointProcess.ClarkOcone.Basic
public import Papers.arxiv_2510_24293.HawkesThinning
public import TauCeti.Probability.PointProcess.Poisson.Basic

import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.PointProcess.ClarkOcone.ItoIsometry
import PaperLib.Probability.PointProcess.DifferenceCalculus
import Papers.arxiv_2510_24293.HawkesThinningMeasurability
import TauCeti.Probability.PointProcess.Poisson.IntegerValued

/-!
# Thinned Marked Hawkes Processes and Predictable Kabanov–Itô Moment Identities

Defines the thinning relation `IsMarkedHawkesThinning` between a marked point process
$N = ((T_n, X_n))_{n \ge 1}$ and a time-homogeneous Poisson random measure $\mathcal{N}(ds, dx, dz)$
of intensity $ds\,\mathbb{Q}(dx)\,dz$, identifies $N$ and $\lambda$ almost surely with their
configuration-space Picard fixed points, and establishes the zero-mean, first-moment
Fubini–Campbell, and predictable Kabanov–Itô $L^2$-isometry identities (`arXiv:2510.24293v1`,
Sections 2.3 and 3).

## Main declarations

- `IsMarkedHawkesThinning`: thinning characterization of a marked Hawkes process.
- `hawkesLiftedIntegrand`, `isPredictableConfigIntegrand_hawkesLiftedIntegrand`:
  predictable lift of test functions on $(0, T] \times \mathcal{X}$ to Poisson configuration space.
- `IsMarkedHawkesThinning.ae_pointMeasure_eq_hawkesThinnedMeasureCfg`,
  `IsMarkedHawkesThinning.ae_hawkesIntensity_eq_hawkesIntensityCfg`:
  almost-sure Picard fixed-point identification.
- `IsMarkedHawkesThinning.ae_compensated_integral_eq_poissonKabanovInt`,
  `IsMarkedHawkesThinning.integral_compensated_eq_zero`,
  `IsMarkedHawkesThinning.integral_pointMeasure_eq`,
  `IsMarkedHawkesThinning.integral_sq_compensated_eq`:
  compensated divergence representation, zero-mean identity, first-moment Fubini–Campbell
  formula, and Kabanov–Itô $L^2$-isometry.

## Source correspondence

`arXiv:2510.24293v1`:
- Section 2.3 `(2.7)`–`(2.9)`: `IsMarkedHawkesThinning`,
  `ae_pointMeasure_eq_hawkesThinnedMeasureCfg`, `ae_hawkesIntensity_eq_hawkesIntensityCfg`.
- Section 3:
  `integral_pointMeasure_eq`, `integral_compensated_eq_zero`, `integral_sq_compensated_eq`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293

section MarkedHawkesThinning

/-- A marked point process `N` is a marked Hawkes process with baseline `m`, excitation kernel `f`,
mark probability measure `Q`, and thinning Poisson random measure `𝒩` if `𝒩` has intensity
`ds ⊗ Q ⊗ dz` on `(0, ∞) × 𝒳 × (0, ∞)`, `N` is almost surely non-explosive, and `N.pointMeasure`
is almost surely the projection of `𝒩` restricted to the subgraph `{0 < z ≤ λ(s)}`. -/
def IsMarkedHawkesThinning {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
    (P : Measure Ω) (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (N : MarkedPointProcess Ω 𝒳) (𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))) : Prop :=
  IsPoissonRandomMeasure P 𝒩
    ((volume.restrict (Ioi 0)).prod (Q.prod (volume.restrict (Ioi 0)))) ∧
  (∀ᵐ ω ∂P, N.explosionTime ω = ⊤) ∧
  ∀ᵐ ω ∂P, N.pointMeasure ω =
    ((𝒩 ω).restrict (hawkesAcceptSet m f (N.pointMeasure ω))).map (fun p ↦ (p.1, p.2.1))

/-- Lifted predictable integrand on configuration space
$\mathbb{R} \times (\mathcal{X} \times \mathbb{R})$ for a test function
$g : \mathbb{R} \times \mathcal{X} \to \mathbb{R}$ on $(0, T] \times \mathcal{X}$. -/
def hawkesLiftedIntegrand {𝒳 : Type*} [MeasurableSpace 𝒳]
    (m : ℝ) (f : ℝ × 𝒳 → ℝ) (g : ℝ × 𝒳 → ℝ) (T : ℝ)
    (q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) : ℝ :=
  if 0 < q.1.1 ∧ q.1.1 ≤ T ∧ 0 < q.1.2.2 ∧
      q.1.2.2 ≤ hawkesIntensityCfg m f q.2 q.1.1 then
    g (q.1.1, q.1.2.1)
  else 0

/-- Definitional unfolding of `hawkesLiftedIntegrand`. -/
theorem hawkesLiftedIntegrand_apply {𝒳 : Type*} [MeasurableSpace 𝒳]
    (m : ℝ) (f : ℝ × 𝒳 → ℝ) (g : ℝ × 𝒳 → ℝ) (T : ℝ)
    (q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) :
    hawkesLiftedIntegrand m f g T q =
      if 0 < q.1.1 ∧ q.1.1 ≤ T ∧ 0 < q.1.2.2 ∧
          q.1.2.2 ≤ hawkesIntensityCfg m f q.2 q.1.1 then
        g (q.1.1, q.1.2.1)
      else 0 := by
  unfold hawkesLiftedIntegrand; rfl

/-- Predictability of `hawkesLiftedIntegrand m f g T` for measurable `f ≥ 0` and measurable `g`. -/
theorem isPredictableConfigIntegrand_hawkesLiftedIntegrand {𝒳 : Type*} [MeasurableSpace 𝒳]
    (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    {g : ℝ × 𝒳 → ℝ} (hg : Measurable g) (T : ℝ) :
    IsPredictableConfigIntegrand (hawkesLiftedIntegrand m f g T) := by
  have hgm : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ if p.1 ≤ T then g (p.1, p.2.1) else 0) :=
    (hg.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).ite
      (measurableSet_le measurable_fst measurable_const) measurable_const
  have heq : hawkesLiftedIntegrand m f g T =
      fun q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) ↦
        if 0 < q.1.1 ∧ 0 < q.1.2.2 ∧ q.1.2.2 ≤ hawkesIntensityCfg m f q.2 q.1.1 then
          (if q.1.1 ≤ T then g (q.1.1, q.1.2.1) else 0)
        else 0 := by
    ext ⟨p, μ⟩
    dsimp only [hawkesLiftedIntegrand]
    split_ifs <;> tauto
  rw [heq]
  exact isPredictableConfigIntegrand_hawkesThinned m hf hf₀ hgm

namespace IsMarkedHawkesThinning

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {Q : Measure 𝒳} {m : ℝ} {f : ℝ × 𝒳 → ℝ}
  {N : MarkedPointProcess Ω 𝒳} {𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))}

/-- Extraction of the Poisson random measure property of the thinning driver `𝒩`. -/
theorem isPoissonRandomMeasure (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    IsPoissonRandomMeasure P 𝒩
      ((volume.restrict (Ioi 0)).prod (Q.prod (volume.restrict (Ioi 0)))) := h.1

/-- Extraction of almost-sure non-explosion `N.explosionTime ω = ⊤`. -/
theorem ae_explosionTime_eq_top (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∀ᵐ ω ∂P, N.explosionTime ω = ⊤ := h.2.1

/-- Extraction of the thinning fixed-point equation for `N.pointMeasure`. -/
theorem ae_pointMeasure_eq_thinning_map (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∀ᵐ ω ∂P, N.pointMeasure ω =
      ((𝒩 ω).restrict (hawkesAcceptSet m f (N.pointMeasure ω))).map (fun p ↦ (p.1, p.2.1)) :=
  h.2.2

private lemma prod_restrict_Ioi_box_lt_top
    (Q : Measure 𝒳) [IsProbabilityMeasure Q] (a b : ℝ) :
    ((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ)))))
      (Ioc 0 a ×ˢ (univ ×ˢ Ioc 0 b)) < ⊤ := by
  rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
  have ha : (volume.restrict (Ioi (0 : ℝ))) (Ioc 0 a) < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt (by simp)
  have hb : (volume.restrict (Ioi (0 : ℝ))) (Ioc 0 b) < ⊤ :=
    (Measure.restrict_apply_le _ _).trans_lt (by simp)
  exact ENNReal.mul_lt_top ha hb

/-- Almost-sure identification `N.pointMeasure ω = hawkesThinnedMeasureCfg m f (𝒩 ω)` on a
countably generated mark space. -/
theorem ae_pointMeasure_eq_hawkesThinnedMeasureCfg
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∀ᵐ ω ∂P, N.pointMeasure ω = hawkesThinnedMeasureCfg m f (𝒩 ω) := by
  have hbox_fin : ∀ᵐ ω ∂P, ∀ T : ℕ, 𝒩 ω (Ioc 0 (T : ℝ) ×ˢ (univ ×ˢ Ioc 0 (T : ℝ))) < ⊤ := by
    refine ae_all_iff.mpr fun T : ℕ ↦ h.1.ae_lt_top
      (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc))
      (prod_restrict_Ioi_box_lt_top Q T T)
  filter_upwards [h.1.ae_isIntegerValued, hbox_fin, h.2.1, h.2.2] with ω hω_int hω_fin hexp hfix
  exact hawkesThinnedMeasureCfg_eq_of_fixedPoint hω_int hω_fin
    (N.isIntegerValued_pointMeasure ω)
    (fun T ↦ N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top T univ hexp)
    (N.pointMeasure_compl_Ioi_prod_univ ω) hfix

/-- Almost-sure identification of the sample-path Hawkes intensity with `hawkesIntensityCfg`. -/
theorem ae_hawkesIntensity_eq_hawkesIntensityCfg
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∀ᵐ ω ∂P, ∀ t : ℝ,
      hawkesIntensityOfMeasure m f (N.pointMeasure ω) t = hawkesIntensityCfg m f (𝒩 ω) t := by
  filter_upwards [h.ae_pointMeasure_eq_hawkesThinnedMeasureCfg] with ω hω t
  rw [hawkesIntensityCfg_def, hω]

private lemma ae_integral_hawkesLiftedIntegrand_eq
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    {g : ℝ × 𝒳 → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ t x, |g (t, x)| ≤ C)
    (T : ℝ) (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    (fun ω ↦ ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) =ᵐ[P]
      fun ω ↦ ∫ q, hawkesLiftedIntegrand m f g T (q, 𝒩 ω)
        ∂((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))) := by
  let U := hawkesLiftedIntegrand m f g T
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg T
  filter_upwards [h.ae_hawkesIntensity_eq_hawkesIntensityCfg, h.2.1] with ω hlam hexp
  have hfin_N : (N.pointMeasure ω) (Ioc 0 T ×ˢ univ) < ⊤ :=
    N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top T univ hexp
  rcases hbdd with ⟨B, hB⟩
  let Mlam : ℝ := m + max B 0 * (N.pointMeasure ω).real (Ioc 0 T ×ˢ univ)
  have hMlam_nn : 0 ≤ Mlam :=
    add_nonneg hm (mul_nonneg (le_max_right B 0) measureReal_nonneg)
  have hlam_bound : ∀ s ∈ Ioc 0 T, hawkesIntensityCfg m f (𝒩 ω) s ≤ Mlam := by
    intro s hs
    rw [← hlam s]
    have hsub : Ioo 0 s ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 T ×ˢ univ :=
      prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs.2)) Subset.rfl
    have hfin_s : (N.pointMeasure ω) (Ioo 0 s ×ˢ univ) < ⊤ :=
      (measure_mono hsub).trans_lt hfin_N
    have hle1 := hawkesIntensityOfMeasure_le_of_bdd m hf hf₀
      (fun a b ↦ (hB a b).trans (le_max_left B 0)) hs.1.le hfin_s
    have hle2 : (N.pointMeasure ω).real (Ioo 0 s ×ˢ univ) ≤
        (N.pointMeasure ω).real (Ioc 0 T ×ˢ univ) :=
      measureReal_mono hsub hfin_N.ne
    have hmul := mul_le_mul_of_nonneg_left hle2 (le_max_right B 0)
    linarith
  have hU_int_Λ : Integrable (fun q : ℝ × (𝒳 × ℝ) ↦ U (q, 𝒩 ω))
      ((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))) := by
    let S : Set (ℝ × (𝒳 × ℝ)) := Ioc 0 T ×ˢ (univ ×ˢ Ioc 0 Mlam)
    have hS : MeasurableSet S :=
      measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)
    have hS_fin : ((volume.restrict (Ioi (0 : ℝ))).prod
        (Q.prod (volume.restrict (Ioi (0 : ℝ))))) S < ⊤ :=
      prod_restrict_Ioi_box_lt_top Q T Mlam
    refine (integrableOn_const (hs := hS_fin.ne) (C := max C 0)).integrable_indicator hS
      |>.mono' ((hU_pred.measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun q ↦ ?_)
    dsimp only [U, hawkesLiftedIntegrand]
    split_ifs with hq
    · have hqS : q ∈ S :=
        ⟨⟨hq.1, hq.2.1⟩, trivial, hq.2.2.1, hq.2.2.2.trans (hlam_bound q.1 ⟨hq.1, hq.2.1⟩)⟩
      rw [indicator_of_mem hqS, Real.norm_eq_abs]
      exact (hC q.1 q.2.1).trans (le_max_left C 0)
    · rw [norm_zero]
      exact indicator_nonneg (fun _ _ ↦ le_max_right C 0) q
  rw [integral_prod _ hU_int_Λ, ← integral_indicator measurableSet_Ioc]
  have houter : (∫ s in Ioi (0 : ℝ), ∫ yz : 𝒳 × ℝ, U ((s, yz), 𝒩 ω)
      ∂(Q.prod (volume.restrict (Ioi (0 : ℝ))))) =
      ∫ s in Ioi (0 : ℝ), (Ioc 0 T).indicator
        (fun s ↦ (∫ x, g (s, x) ∂Q) * hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    by_cases hsT : s ≤ T
    · have hs_mem : s ∈ Ioc 0 T := ⟨hs, hsT⟩
      rw [indicator_of_mem hs_mem]
      have hinner_int : Integrable (fun yz : 𝒳 × ℝ ↦ U ((s, yz), 𝒩 ω))
          (Q.prod (volume.restrict (Ioi (0 : ℝ)))) := by
        have hS_yz : MeasurableSet (univ ×ˢ Ioc (0 : ℝ) Mlam : Set (𝒳 × ℝ)) :=
          MeasurableSet.univ.prod measurableSet_Ioc
        have hS_yz_fin : (Q.prod (volume.restrict (Ioi (0 : ℝ))))
            (univ ×ˢ Ioc 0 Mlam) < ⊤ := by
          rw [Measure.prod_prod, measure_univ, one_mul]
          exact (Measure.restrict_apply_le _ _).trans_lt (by simp)
        refine (integrableOn_const (hs := hS_yz_fin.ne) (C := max C 0)).integrable_indicator hS_yz
          |>.mono' ((hU_pred.measurable.comp
            ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aestronglyMeasurable)
            (Eventually.of_forall fun yz ↦ ?_)
        dsimp only [U, hawkesLiftedIntegrand]
        split_ifs with hq
        · have hyz : yz ∈ (univ ×ˢ Ioc (0 : ℝ) Mlam : Set (𝒳 × ℝ)) :=
            ⟨trivial, hq.2.2.1, hq.2.2.2.trans (hlam_bound s ⟨mem_Ioi.mp hs, hsT⟩)⟩
          rw [indicator_of_mem hyz, Real.norm_eq_abs]
          exact (hC s yz.1).trans (le_max_left C 0)
        · rw [norm_zero]
          exact indicator_nonneg (fun _ _ ↦ le_max_right C 0) yz
      rw [integral_prod _ hinner_int]
      have hlam_nn : 0 ≤ hawkesIntensityCfg m f (𝒩 ω) s := by
        rw [hawkesIntensityCfg_def]
        exact hawkesIntensityOfMeasure_nonneg hm hf₀ _ s
      have hinner_x (x : 𝒳) :
          (∫ z in Ioi (0 : ℝ), U ((s, (x, z)), 𝒩 ω)) =
            g (s, x) * hawkesIntensityOfMeasure m f (N.pointMeasure ω) s := by
        have heq_z : (fun z : ℝ ↦ U ((s, (x, z)), 𝒩 ω)) =
            (Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s)).indicator (fun _ ↦ g (s, x)) := by
          ext z
          dsimp only [U, hawkesLiftedIntegrand]
          by_cases hz : 0 < z ∧ z ≤ hawkesIntensityCfg m f (𝒩 ω) s
          · have hz_mem : z ∈ Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s) := hz
            rw [indicator_of_mem hz_mem, ite_eq_left_iff.mpr (by tauto)]
          · have hz_not : z ∉ Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s) := hz
            rw [indicator_of_notMem hz_not, ite_eq_right_iff.mpr (by tauto)]
        rw [← integral_indicator measurableSet_Ioi]
        have heq_ind : (Ioi (0 : ℝ)).indicator (fun z ↦ U ((s, (x, z)), 𝒩 ω)) =
            (Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s)).indicator (fun _ ↦ g (s, x)) := by
          ext z
          by_cases hz0 : 0 < z
          · simp [indicator_of_mem (mem_Ioi.mpr hz0), heq_z]
          · have hnot : z ∉ Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s) := fun h ↦ hz0 h.1
            simp [indicator_of_notMem (mem_Ioi.not.mpr hz0), indicator_of_notMem hnot]
        rw [heq_ind, integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul,
          Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hlam_nn, hlam s,
          mul_comm]
      simp_rw [hinner_x, integral_mul_const]
    · have hs_not : s ∉ Ioc 0 T := fun h ↦ hsT h.2
      rw [indicator_of_notMem hs_not]
      have hzero : (fun yz : 𝒳 × ℝ ↦ U ((s, yz), 𝒩 ω)) = 0 := by
        ext yz; simp [U, hawkesLiftedIntegrand, hsT]
      simp [hzero]
  rw [houter, ← integral_indicator measurableSet_Ioi, indicator_indicator,
    inter_eq_right.mpr Ioc_subset_Ioi_self]

/-- Almost-sure equality between a compensated marked Hawkes integral on $(0, T] \times \mathcal{X}$
and `poissonKabanovInt Λ (hawkesLiftedIntegrand m f g T) (𝒩 ω)`. -/
theorem ae_compensated_integral_eq_poissonKabanovInt
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    {g : ℝ × 𝒳 → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ t x, |g (t, x)| ≤ C)
    (T : ℝ) (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    (fun ω ↦ (∫ p in Ioc 0 T ×ˢ univ, g p ∂(N.pointMeasure ω)) -
        ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) =ᵐ[P]
      fun ω ↦ poissonKabanovInt
        ((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ)))))
        (hawkesLiftedIntegrand m f g T) (𝒩 ω) := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let U := hawkesLiftedIntegrand m f g T
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg T
  have hproj_m : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  filter_upwards [h.ae_hawkesIntensity_eq_hawkesIntensityCfg,
    h.ae_integral_hawkesLiftedIntegrand_eq hm hf hf₀ hbdd hg hC T, h.2.1, h.2.2] with
    ω hlam hterm2 hexp hthin
  rw [poissonKabanovInt_of_predictable hU_pred Λ (𝒩 ω)]
  have hterm1 : (∫ p in Ioc 0 T ×ˢ univ, g p ∂(N.pointMeasure ω)) =
      ∫ q, U (q, 𝒩 ω) ∂(𝒩 ω) := by
    have : SFinite (N.pointMeasure ω) :=
      ⟨⟨_, fun n ↦ by
        cases N.mark n ω with
        | none => dsimp; infer_instance
        | some x => dsimp; split_ifs <;> infer_instance, N.pointMeasure_def ω⟩⟩
    have hacc_m : MeasurableSet (hawkesAcceptSet m f (N.pointMeasure ω)) :=
      measurableSet_hawkesAcceptSet m hf (N.pointMeasure ω)
    have hfin_Ioo (s : ℝ) (_ : 0 ≤ s) : (N.pointMeasure ω) (Ioo 0 s ×ˢ univ) < ⊤ :=
      (measure_mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)).trans_lt
        (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top s univ hexp)
    rcases hbdd with ⟨B, hB⟩
    have hacc_eq := hawkesAcceptSet_eq_of_bdd hm hf hf₀ hB hfin_Ioo
    rw [← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ)]
    conv_lhs => rw [hthin]
    rw [integral_map hproj_m.aemeasurable
        ((hg.indicator (measurableSet_Ioc.prod MeasurableSet.univ)).aestronglyMeasurable),
      ← integral_indicator hacc_m]
    congr 1
    ext q
    rw [hacc_eq]
    dsimp only [U, hawkesLiftedIntegrand]
    rw [Set.indicator_apply, Set.indicator_apply]
    simp only [mem_ofPred_eq, mem_prod, mem_Ioc, mem_univ, and_true, hlam q.1]
    split_ifs <;> tauto
  rw [hterm1, hterm2]

private lemma lintegral_lintegral_Ioc_hawkesIntensityCfg_lt_top [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    {T : ℝ} {Mlam : ℝ}
    (hlam_int : ∀ t ∈ Ioc 0 T,
      Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P)
    (hMlam : ∀ t ∈ Ioc 0 T, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤ Mlam)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T,
      ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) ∂P < ⊤ := by
  have h𝒩_m : Measurable 𝒩 := h.1.measurable
  have hmeas_cfg :
      Measurable (fun q : Ω × ℝ ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 q.1) q.2)) :=
    ENNReal.measurable_ofReal.comp
      (@Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
        inferInstance inferInstance inferInstance
        (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
        (fun q ↦ (𝒩 q.1, q.2))
        (measurable_hawkesIntensityCfg m hf hf₀)
        (Measurable.prodMk (h𝒩_m.comp measurable_fst) measurable_snd))
  have hswap :
      (∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) ∂P) =
        ∫⁻ s in Ioc (0 : ℝ) T, ∫⁻ ω, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) ∂P :=
    lintegral_lintegral_swap (μ := P) (ν := volume.restrict (Ioc (0 : ℝ) T))
      hmeas_cfg.aemeasurable
  have hae_s : ∀ s ∈ Ioc 0 T,
      (∫⁻ ω, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) ∂P) ≤
        ENNReal.ofReal (max Mlam 0) := by
    intro s hs
    have hae_eq : (fun ω ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) =ᵐ[P]
        fun ω ↦ ENNReal.ofReal (hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) := by
      filter_upwards [h.ae_hawkesIntensity_eq_hawkesIntensityCfg] with ω hω
      rw [hω s]
    rw [lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal (hlam_int s hs)
        (Eventually.of_forall fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
    exact ENNReal.ofReal_le_ofReal ((hMlam s hs).trans (le_max_left Mlam 0))
  refine hswap.trans_lt ?_
  calc
    ∫⁻ s in Ioc 0 T, ∫⁻ ω, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) ∂P
        ≤ ∫⁻ _ in Ioc 0 T, ENNReal.ofReal (max Mlam 0) :=
          setLIntegral_mono' measurableSet_Ioc hae_s
    _ = ENNReal.ofReal (max Mlam 0) * ENNReal.ofReal T := by
          rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma lintegral_hawkesSubgraphIndicator_lt_top [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    {T : ℝ} {Mlam : ℝ}
    (hlam_int : ∀ t ∈ Ioc 0 T,
      Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P)
    (hMlam : ∀ t ∈ Ioc 0 T, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤ Mlam)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∫⁻ q : (ℝ × (𝒳 × ℝ)) × Ω,
      (if 0 < q.1.1 ∧ q.1.1 ≤ T ∧ 0 < q.1.2.2 ∧
          q.1.2.2 ≤ hawkesIntensityCfg m f (𝒩 q.2) q.1.1 then (1 : ℝ≥0∞) else 0)
      ∂(((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))).prod P) <
      ⊤ := by
  have h𝒩_m : Measurable 𝒩 := h.1.measurable
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  set I : (ℝ × (𝒳 × ℝ)) × Ω → ℝ≥0∞ := fun q ↦
    if 0 < q.1.1 ∧ q.1.1 ≤ T ∧ 0 < q.1.2.2 ∧
      q.1.2.2 ≤ hawkesIntensityCfg m f (𝒩 q.2) q.1.1 then 1 else 0 with hI_def
  have hI_m : Measurable I := by
    rw [hI_def]
    have hset : MeasurableSet {q : (ℝ × (𝒳 × ℝ)) × Ω |
        0 < q.1.1 ∧ q.1.1 ≤ T ∧ 0 < q.1.2.2 ∧
          q.1.2.2 ≤ hawkesIntensityCfg m f (𝒩 q.2) q.1.1} :=
      (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
        ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
          ((measurableSet_lt measurable_const
              (measurable_snd.comp (measurable_snd.comp measurable_fst))).inter
            (measurableSet_le (measurable_snd.comp (measurable_snd.comp measurable_fst))
              ((measurable_hawkesIntensityCfg m hf hf₀).comp
                ((h𝒩_m.comp measurable_snd).prodMk
                  (measurable_fst.comp measurable_fst))))))
    exact measurable_const.ite hset measurable_const
  have hinner_lam : ∀ ω, (∫⁻ p : ℝ × (𝒳 × ℝ), I (p, ω) ∂Λ) =
      ∫⁻ s in Ioc 0 T, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) := by
    intro ω
    dsimp only [Λ]
    rw [lintegral_prod (fun p : ℝ × (𝒳 × ℝ) ↦ I (p, ω))
      (hI_m.comp (measurable_id.prodMk measurable_const)).aemeasurable,
      ← lintegral_indicator measurableSet_Ioc]
    have hcongr : (∫⁻ s in Ioi (0 : ℝ),
        ∫⁻ yz : 𝒳 × ℝ, I ((s, yz), ω) ∂(Q.prod (volume.restrict (Ioi (0 : ℝ))))) =
        ∫⁻ s in Ioi (0 : ℝ), (Ioc 0 T).indicator
          (fun s ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) s := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      by_cases hsT : s ≤ T
      · rw [indicator_of_mem (mem_Ioc.mpr ⟨hs, hsT⟩)]
        have hm_s : Measurable (fun yz : 𝒳 × ℝ ↦ I ((s, yz), ω)) :=
          hI_m.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
        rw [lintegral_prod _ hm_s.aemeasurable]
        have hz_eq (x : 𝒳) : (∫⁻ z in Ioi (0 : ℝ), I ((s, (x, z)), ω)) =
            ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) := by
          rw [← lintegral_indicator measurableSet_Ioi]
          have hind : (Ioi (0 : ℝ)).indicator (fun z ↦ I ((s, (x, z)), ω)) =
              (Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s)).indicator (fun _ ↦ 1) := by
            ext z
            by_cases hz0 : 0 < z
            · rw [indicator_of_mem (mem_Ioi.mpr hz0), hI_def]; dsimp only
              by_cases hz : z ≤ hawkesIntensityCfg m f (𝒩 ω) s
              · rw [indicator_of_mem (mem_Ioc.mpr ⟨hz0, hz⟩),
                  ite_eq_left_iff.mpr (by tauto)]
              · have hnot : z ∉ Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s) := fun h ↦ hz h.2
                rw [indicator_of_notMem hnot, ite_eq_right_iff.mpr (by tauto)]
            · have hnot : z ∉ Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s) := fun h ↦ hz0 h.1
              simp [indicator_of_notMem (mem_Ioi.not.mpr hz0), indicator_of_notMem hnot]
          rw [hind, lintegral_indicator_const measurableSet_Ioc, one_mul,
            Real.volume_Ioc, sub_zero]
        simp_rw [hz_eq, lintegral_const, measure_univ, mul_one]
      · have hs_not : s ∉ Ioc 0 T := fun h ↦ hsT h.2
        rw [indicator_of_notMem hs_not]
        have hzero : ∀ yz : 𝒳 × ℝ, I ((s, yz), ω) = 0 := fun yz ↦ by
          rw [hI_def]; dsimp only; simp [hsT]
        simp_rw [hzero]
        exact lintegral_zero
    rw [hcongr, ← lintegral_indicator measurableSet_Ioi]
    congr 1; ext x; rw [indicator_indicator, inter_eq_right.mpr Ioc_subset_Ioi_self]
  rw [lintegral_prod_symm _ hI_m.aemeasurable, lintegral_congr fun ω ↦ hinner_lam ω]
  exact h.lintegral_lintegral_Ioc_hawkesIntensityCfg_lt_top hm hf hf₀ hlam_int hMlam

/-- Joint $L^1$ and $L^2$ integrability of `hawkesLiftedIntegrand m f g T` with respect to
`Λ ⊗ P`. -/
theorem integrable_and_memLp_hawkesLiftedIntegrand [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    {T : ℝ} {Mlam : ℝ}
    (hlam_int : ∀ t ∈ Ioc 0 T,
      Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P)
    (hMlam : ∀ t ∈ Ioc 0 T, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤ Mlam)
    {g : ℝ × 𝒳 → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ t x, |g (t, x)| ≤ C)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    Integrable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ hawkesLiftedIntegrand m f g T (q.1, 𝒩 q.2))
      (((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))).prod P) ∧
    MemLp (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ hawkesLiftedIntegrand m f g T (q.1, 𝒩 q.2)) 2
      (((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))).prod P) := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let U := hawkesLiftedIntegrand m f g T
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg T
  have hUm : Measurable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2)) :=
    hU_pred.measurable.comp (measurable_fst.prodMk (h.1.measurable.comp measurable_snd))
  let C₀ : ℝ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right C 0
  let I : (ℝ × (𝒳 × ℝ)) × Ω → ℝ≥0∞ := fun q ↦
    if 0 < q.1.1 ∧ q.1.1 ≤ T ∧ 0 < q.1.2.2 ∧
      q.1.2.2 ≤ hawkesIntensityCfg m f (𝒩 q.2) q.1.1 then 1 else 0
  have hI_lt : ∫⁻ q, I q ∂(Λ.prod P) < ⊤ :=
    h.lintegral_hawkesSubgraphIndicator_lt_top hm hf hf₀ hlam_int hMlam
  have hpt_enorm (q : (ℝ × (𝒳 × ℝ)) × Ω) : ‖U (q.1, 𝒩 q.2)‖ₑ ≤ ENNReal.ofReal C₀ * I q := by
    dsimp only [U, hawkesLiftedIntegrand, I]
    split_ifs with hq
    · rw [mul_one, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal ((hC q.1.1 q.1.2.1).trans (le_max_left C 0))
    · simp
  have h1 : HasFiniteIntegral (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2)) (Λ.prod P) := by
    rw [HasFiniteIntegral]
    calc
      ∫⁻ q, ‖U (q.1, 𝒩 q.2)‖ₑ ∂(Λ.prod P)
          ≤ ∫⁻ q, ENNReal.ofReal C₀ * I q ∂(Λ.prod P) := lintegral_mono hpt_enorm
      _ = ENNReal.ofReal C₀ * ∫⁻ q, I q ∂(Λ.prod P) :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_lt
  have h2 : eLpNorm (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2)) 2 (Λ.prod P) < ⊤ := by
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) ENNReal.ofNat_ne_top]
    · simp only [ENNReal.toReal_ofNat]
      have hpt_sq (q : (ℝ × (𝒳 × ℝ)) × Ω) :
          ‖U (q.1, 𝒩 q.2)‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (C₀ ^ 2) * I q := by
        rw [ENNReal.rpow_two]
        dsimp only [U, hawkesLiftedIntegrand, I]
        split_ifs with hq
        · rw [mul_one, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
          exact ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (abs_nonneg _) ((hC q.1.1 q.1.2.1).trans (le_max_left C 0)) 2)
        · simp
      calc
        ∫⁻ q, ‖U (q.1, 𝒩 q.2)‖ₑ ^ (2 : ℝ) ∂(Λ.prod P)
            ≤ ∫⁻ q, ENNReal.ofReal (C₀ ^ 2) * I q ∂(Λ.prod P) := lintegral_mono hpt_sq
        _ = ENNReal.ofReal (C₀ ^ 2) * ∫⁻ q, I q ∂(Λ.prod P) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI_lt
    · exact hUm.aestronglyMeasurable
  dsimp only [U, Λ] at h1 h2 hUm
  exact ⟨⟨hUm.aestronglyMeasurable, h1⟩, h2⟩

private lemma integral_integral_Ioc_mul_intensity_eq [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    {T : ℝ} {Mlam : ℝ}
    (hlam_int : ∀ t ∈ Ioc 0 T,
      Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P)
    (hMlam : ∀ t ∈ Ioc 0 T, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤ Mlam)
    {g : ℝ × 𝒳 → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ t x, |g (t, x)| ≤ C)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∫ ω, (∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) ∂P =
      ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
        ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P := by
  have hae_lhs : (fun ω ↦ ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
      hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) =ᵐ[P]
      fun ω ↦ ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) * hawkesIntensityCfg m f (𝒩 ω) s := by
    filter_upwards [h.ae_hawkesIntensity_eq_hawkesIntensityCfg] with ω hω
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ by rw [hω s]
  have h𝒩_m : Measurable 𝒩 := h.1.measurable
  have hg_m : Measurable (fun s : ℝ ↦ ∫ x, g (s, x) ∂Q) :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := Q)).measurable
  have hlam_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
    @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
      inferInstance inferInstance inferInstance
      (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
      (fun q ↦ (𝒩 q.1, q.2))
      (measurable_hawkesIntensityCfg m hf hf₀)
      (Measurable.prodMk (h𝒩_m.comp measurable_fst) measurable_snd)
  have hprod_meas : Measurable (fun q : Ω × ℝ ↦ (∫ x, g (q.2, x) ∂Q) *
      hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
    (hg_m.comp measurable_snd).mul hlam_m
  have hprod_int : Integrable (fun q : Ω × ℝ ↦ (∫ x, g (q.2, x) ∂Q) *
      hawkesIntensityCfg m f (𝒩 q.1) q.2)
      (P.prod (volume.restrict (Ioc (0 : ℝ) T))) := by
    refine ⟨hprod_meas.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral,
      lintegral_prod (μ := P) (ν := volume.restrict (Ioc (0 : ℝ) T))
        (fun q : Ω × ℝ ↦ ‖(∫ x, g (q.2, x) ∂Q) * hawkesIntensityCfg m f (𝒩 q.1) q.2‖ₑ)
        hprod_meas.eNorm.aemeasurable]
    have hinner_le (ω : Ω) : (∫⁻ s in Ioc (0 : ℝ) T,
        ‖(∫ x, g (s, x) ∂Q) * hawkesIntensityCfg m f (𝒩 ω) s‖ₑ) ≤
        ENNReal.ofReal (max C 0) *
          ∫⁻ s in Ioc (0 : ℝ) T, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioc fun s _ ↦ ?_
      rw [eNorm_mul, hawkesIntensityCfg_def,
        Real.eNorm_eq_ofReal (hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [Real.eNorm_eq_ofReal_abs]
      refine ENNReal.ofReal_le_ofReal ?_
      have hgi : Integrable (fun x ↦ g (s, x)) Q :=
        (integrable_const (max C 0)).mono'
          (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ by
            simpa [Real.norm_eq_abs] using (hC s x).trans (le_max_left C 0))
      calc |∫ x, g (s, x) ∂Q| ≤ ∫ x, |g (s, x)| ∂Q := abs_integral_le_integral_abs
        _ ≤ ∫ _ : 𝒳, max C 0 ∂Q :=
              integral_mono hgi.norm (integrable_const _) fun x ↦
                (hC s x).trans (le_max_left C 0)
        _ = max C 0 := by simp
    have houter_le : (∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T,
        ‖(∫ x, g (s, x) ∂Q) * hawkesIntensityCfg m f (𝒩 ω) s‖ₑ) ∂P) ≤
        ENNReal.ofReal (max C 0) * ∫⁻ ω, (∫⁻ s in Ioc (0 : ℝ) T,
          ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) ∂P := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact lintegral_mono hinner_le
    exact lt_of_le_of_lt houter_le (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (h.lintegral_lintegral_Ioc_hawkesIntensityCfg_lt_top hm hf hf₀ hlam_int hMlam))
  rw [integral_congr_ae hae_lhs,
    integral_integral_swap (μ := P) (ν := volume.restrict (Ioc (0 : ℝ) T))
      (f := fun ω s ↦ (∫ x, g (s, x) ∂Q) * hawkesIntensityCfg m f (𝒩 ω) s) hprod_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  rw [integral_const_mul]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [h.ae_hawkesIntensity_eq_hawkesIntensityCfg] with ω hω
  exact (hω s).symm

/-- Zero-mean identity for compensated marked Hawkes integrals on $(0, T] \times \mathcal{X}$. -/
theorem integral_compensated_eq_zero [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    {T : ℝ} (_hT : 0 ≤ T) {Mlam : ℝ}
    (hlam_int : ∀ t ∈ Ioc 0 T,
      Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P)
    (hMlam : ∀ t ∈ Ioc 0 T, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤ Mlam)
    {g : ℝ × 𝒳 → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ t x, |g (t, x)| ≤ C)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∫ ω, ((∫ p in Ioc 0 T ×ˢ univ, g p ∂(N.pointMeasure ω)) -
        ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) ∂P = 0 := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let U := hawkesLiftedIntegrand m f g T
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg T
  have hL1 : Integrable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2 + Measure.dirac q.1))
      (Λ.prod P) := by
    have heq_shift : (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2 + Measure.dirac q.1)) =
        fun q ↦ U (q.1, 𝒩 q.2) :=
      funext fun q ↦ eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2
        (hU_pred.measurable_apply q.1) (𝒩 q.2)
    rw [heq_shift]
    exact
      (h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀ hlam_int hMlam hg hC).1
  rw [integral_congr_ae
    (h.ae_compensated_integral_eq_poissonKabanovInt hm hf hf₀ hbdd hg hC T)]
  exact h.1.integral_poissonKabanovInt_eq_zero hU_pred.measurable hL1

/-- First-moment Fubini–Campbell identity for marked Hawkes point measures on
$(0, T] \times \mathcal{X}$. -/
theorem integral_pointMeasure_eq [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    {T : ℝ} (hT : 0 ≤ T) {Mlam : ℝ}
    (hlam_int : ∀ t ∈ Ioc 0 T,
      Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P)
    (hMlam : ∀ t ∈ Ioc 0 T, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤ Mlam)
    {g : ℝ × 𝒳 → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ t x, |g (t, x)| ≤ C)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∫ ω, (∫ p in Ioc 0 T ×ˢ univ, g p ∂(N.pointMeasure ω)) ∂P =
      ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
        ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let U := hawkesLiftedIntegrand m f g T
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg T
  have hL1 : Integrable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2 + Measure.dirac q.1))
      (Λ.prod P) := by
    have heq_shift : (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2 + Measure.dirac q.1)) =
        fun q ↦ U (q.1, 𝒩 q.2) :=
      funext fun q ↦ eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2
        (hU_pred.measurable_apply q.1) (𝒩 q.2)
    rw [heq_shift]
    exact
      (h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀ hlam_int hMlam hg hC).1
  have hL1_unshifted : Integrable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2)) (Λ.prod P) :=
    (h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀ hlam_int hMlam hg hC).1
  have hsub_zero := h.integral_compensated_eq_zero hm hf hf₀ hbdd hT hlam_int hMlam hg hC
  have hint_kab := h.1.integrable_poissonKabanovInt hU_pred.measurable hL1
  have hint_term2 : Integrable (fun ω ↦ ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
      hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) P :=
    hL1_unshifted.integral_prod_right.congr
      (h.ae_integral_hawkesLiftedIntegrand_eq hm hf hf₀ hbdd hg hC T).symm
  have hint_term1 : Integrable (fun ω ↦ ∫ p in Ioc 0 T ×ˢ univ, g p ∂(N.pointMeasure ω)) P := by
    refine (hint_kab.add hint_term2).congr ?_
    filter_upwards [h.ae_compensated_integral_eq_poissonKabanovInt hm hf hf₀ hbdd hg hC T] with
      ω hkab
    dsimp only [Pi.add_apply]; linarith
  rw [integral_sub hint_term1 hint_term2] at hsub_zero
  rw [sub_eq_zero.mp hsub_zero]
  exact h.integral_integral_Ioc_mul_intensity_eq hm hf hf₀ hlam_int hMlam hg hC

/-- Predictable Kabanov–Itô $L^2$-isometry for compensated marked Hawkes integrals on
$(0, T] \times \mathcal{X}$. -/
theorem integral_sq_compensated_eq [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    {T : ℝ} (_hT : 0 ≤ T) {Mlam : ℝ}
    (hlam_int : ∀ t ∈ Ioc 0 T,
      Integrable (fun ω ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) t) P)
    (hMlam : ∀ t ∈ Ioc 0 T, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) t ∂P ≤ Mlam)
    {g : ℝ × 𝒳 → ℝ} {C : ℝ} (hg : Measurable g) (hC : ∀ t x, |g (t, x)| ≤ C)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) :
    ∫ ω, ((∫ p in Ioc 0 T ×ˢ univ, g p ∂(N.pointMeasure ω)) -
        ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
          hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) ^ 2 ∂P =
      ∫ s in Ioc 0 T, (∫ x, (g (s, x)) ^ 2 ∂Q) *
        ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let U := hawkesLiftedIntegrand m f g T
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg T
  obtain ⟨hL1, hL2⟩ :=
    h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀ hlam_int hMlam hg hC
  have hae_sq : (fun ω ↦ ((∫ p in Ioc 0 T ×ˢ univ, g p ∂(N.pointMeasure ω)) -
      ∫ s in Ioc 0 T, (∫ x, g (s, x) ∂Q) *
        hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) ^ 2) =ᵐ[P]
      fun ω ↦ (poissonKabanovInt Λ U (𝒩 ω)) ^ 2 :=
    (h.ae_compensated_integral_eq_poissonKabanovInt hm hf hf₀ hbdd hg hC T).mono
      fun ω hω ↦ congrArg (· ^ 2) hω
  rw [integral_congr_ae hae_sq, h.1.integral_sq_poissonKabanovInt_of_predictable hU_pred hL1 hL2]
  have hUsq_eq : (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ (U (q.1, 𝒩 q.2)) ^ 2) =
      fun q ↦ hawkesLiftedIntegrand m f (fun p ↦ (g p) ^ 2) T (q.1, 𝒩 q.2) := by
    ext ⟨p, ω⟩
    dsimp only [U, hawkesLiftedIntegrand]
    split_ifs <;> simp
  rw [hUsq_eq]
  have hCsq : ∀ t x, |(g (t, x)) ^ 2| ≤ (max C 0) ^ 2 := fun t x ↦ by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hC t x).trans (le_max_left C 0)) 2
  have hL1_sq : Integrable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦
      hawkesLiftedIntegrand m f (fun p ↦ (g p) ^ 2) T (q.1, 𝒩 q.2)) (Λ.prod P) :=
    (h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀ hlam_int hMlam
      (hg.pow_const 2) hCsq).1
  rw [integral_prod_symm _ hL1_sq,
    integral_congr_ae
      (h.ae_integral_hawkesLiftedIntegrand_eq hm hf hf₀ hbdd (hg.pow_const 2) hCsq T).symm]
  exact h.integral_integral_Ioc_mul_intensity_eq hm hf hf₀ hlam_int hMlam
    (hg.pow_const 2) hCsq

end IsMarkedHawkesThinning

end MarkedHawkesThinning

end Papers.arxiv_2510_24293
