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

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_2510_24293.HawkesFirstMoment

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import PaperLib.Probability.PointProcess.ClarkOcone.ItoIsometry
import Papers.arxiv_2510_24293.HawkesThinningMeasurability
import Papers.arxiv_2510_24293.MartingaleDoob
import TauCeti.Probability.PointProcess.Poisson.Independence

/-!
# Compensated Marked Hawkes Martingales, Doob Maximal Bound, and Predictable $L^2$ Estimates

Formalizes the compensated counting martingale $M(t, A) = N(t, A) - Q(A)\int_0^t \lambda(s)\,ds$
(`(3.20)`), Doob's $L^2$ maximal inequality (`(3.31)`), and the
predictable $L^2$ bounds of Lemma 3.5 (`(3.22)` and `(3.23)`) of
`arXiv:2510.24293v1` (Section 3).

## Main declarations
- `compensatedCount`: the compensated counting process $M(t, A)$ (`(3.20)`).
- `hawkesHistoryFiltration`, `compensatedCountCfg`,
  `IsMarkedHawkesThinning.martingale_compensatedCountCfg`: martingale property of $M(\cdot, A)$
  (`(3.20)`).
- `IsMarkedHawkesThinning.integral_sq_compensatedCount_eq`,
  `IsMarkedHawkesThinning.integral_sq_compensatedCount_le`: second-moment identity
  $\mathbb{E}[M(t, A)^2] = \mathbb{E}[N(t, A)] \le Q(A) m (1 + \|R\|_{L^1}) t$.
- `IsMarkedHawkesThinning.integrable_and_integral_sSup_Icc_sq_compensatedCount_le`,
  `IsMarkedHawkesThinning.integral_sSup_Icc_sq_compensatedCount_le`: Doob $L^2$ maximal bound
  `(3.31)`.
- `IsMarkedHawkesThinning.integral_sq_predict_meanKernel_le`,
  `IsMarkedHawkesThinning.integral_sq_predict_kernel_le`: Lemma 3.5 (`(3.22)`–`(3.23)`).

## Formalization Notes
None.
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2510_24293
section HawkesMartingale

variable {Ω 𝒳 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒳]
  {P : Measure Ω} {Q : Measure 𝒳} {m : ℝ} {f : ℝ × 𝒳 → ℝ}
  {N : MarkedPointProcess Ω 𝒳} {𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))}

/-- The compensated marked counting process
$M(t, A) = N(t, A) - Q(A)\int_0^t \lambda(s)\,ds$ (`(3.20)`). -/
def compensatedCount (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) : ℝ :=
  N.count t A ω - Q.real A * ∫ s in Ioc 0 t, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s

/-- Definitional expansion of `compensatedCount`. -/
theorem compensatedCount_def (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (N : MarkedPointProcess Ω 𝒳) (t : ℝ) (A : Set 𝒳) (ω : Ω) :
    compensatedCount Q m f N t A ω = N.count t A ω -
      Q.real A * ∫ s in Ioc 0 t, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s := by rfl

/-- `compensatedCount Q m f N t A ω = 0` for `t ≤ 0`. -/
@[simp] theorem compensatedCount_of_nonpos (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (N : MarkedPointProcess Ω 𝒳) {t : ℝ} (ht : t ≤ 0) (A : Set 𝒳) (ω : Ω) :
    compensatedCount Q m f N t A ω = 0 := by
  simp [compensatedCount_def, N.count_of_nonpos ht, Ioc_eq_empty_of_le ht]

/-- Pullback of `productHistoryFiltration (𝒳 × ℝ)` along the thinning Poisson random measure `𝒩`. -/
def hawkesHistoryFiltration (𝒩 : Ω → Measure (ℝ × (𝒳 × ℝ))) (h𝒩 : Measurable 𝒩) :
    Filtration ℝ ‹MeasurableSpace Ω› where
  seq t := (productHistoryFiltration (𝒳 × ℝ) t).comap 𝒩
  mono' _ _ hij := MeasurableSpace.comap_mono ((productHistoryFiltration (𝒳 × ℝ)).mono hij)
  le' i := MeasurableSpace.comap_le_iff_le_map.mpr
    (h𝒩.mono le_rfl ((productHistoryFiltration (𝒳 × ℝ)).le i))

private def kabanovBox (t : ℝ) (n : ℕ) : Set (ℝ × (𝒳 × ℝ)) :=
  Ioc 0 (max t 0) ×ˢ (univ ×ˢ Ioc (0 : ℝ) ((n : ℝ) + 1))

private lemma measurableSet_kabanovBox (t : ℝ) (n : ℕ) :
    MeasurableSet (kabanovBox (𝒳 := 𝒳) t n) :=
  measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)

private def approxKabanov {α : Type*}
    (Λ' : Measure (ℝ × (𝒳 × ℝ))) (t : ℝ)
    (U : α × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) → ℝ)
    (a : α) (ν : Measure (ℝ × (𝒳 × ℝ))) : ℝ :=
  liminf (fun n : ℕ ↦
    ({q : α × Measure (ℝ × (𝒳 × ℝ)) | q.2 (kabanovBox t n) < ⊤}.indicator
      (fun q ↦ ∫⁻ p in kabanovBox t n, ENNReal.ofReal (U (q.1, (p, q.2))) ∂q.2) (a, ν)).toReal -
    (∫⁻ p in kabanovBox t n, ENNReal.ofReal (U (a, (p, ν + Measure.dirac p))) ∂Λ').toReal) atTop

private lemma measurable_approxKabanov {α : Type*} [MeasurableSpace α]
    [IsProbabilityMeasure Q] {Λ' : Measure (ℝ × (𝒳 × ℝ))}
    (hΛ'_le : Λ' ≤ (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ)))))
    (t : ℝ) {U : α × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) → ℝ} (hU : Measurable U) :
    Measurable (Function.uncurry (approxKabanov Λ' t U)) := by
  refine Measurable.liminf fun n ↦ Measurable.sub ?_ ?_
  · exact (Measure.measurable_indicator_lt_top_setLIntegral_param
      (measurableSet_kabanovBox (𝒳 := 𝒳) t n) (ENNReal.measurable_ofReal.comp hU)).ennreal_toReal
  · have hΛB : Λ' (kabanovBox t n) < ⊤ := by
      refine (hΛ'_le (kabanovBox t n)).trans_lt ?_
      dsimp only [kabanovBox]; rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
      exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt (by simp))
        ((Measure.restrict_apply_le _ _).trans_lt (by simp))
    have : SigmaFinite (Λ'.restrict (kabanovBox t n)) :=
      (isFiniteMeasure_restrict.mpr hΛB.ne).toSigmaFinite
    exact (ENNReal.measurable_ofReal.comp (hU.comp
      ((measurable_fst.comp measurable_snd).prodMk (measurable_fst.prodMk
        ((measurable_snd.comp measurable_snd).add
          (Measure.measurable_dirac.comp measurable_fst)))))).lintegral_prod_left'.ennreal_toReal

private lemma approxKabanov_eq_poissonKabanovInt {α : Type*} [MeasurableSpace α]
    {Λ' : Measure (ℝ × (𝒳 × ℝ))}
    (_hΛ'_le : Λ' ≤ (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ)))))
    (t : ℝ) {U : α × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) → ℝ}
    (hU : Measurable U) (hU0 : ∀ q, 0 ≤ U q)
    (hU_supp : ∀ a p ν, U (a, (p, ν)) ≠ 0 → p ∈ Ioc 0 (max t 0) ×ˢ (univ ×ˢ Ioi 0))
    (a : α) (ν : Measure (ℝ × (𝒳 × ℝ)))
    (hν_fin : ∀ n : ℕ, ν (kabanovBox t n) < ⊤)
    {M : ℝ} (hM1 : ∀ p, U (a, (p, ν)) ≠ 0 → p.2.2 ≤ M)
    (hM2 : ∀ p, U (a, (p, ν + Measure.dirac p)) ≠ 0 → p.2.2 ≤ M) :
    approxKabanov Λ' t U a ν = poissonKabanovInt Λ' (fun q ↦ U (a, q)) ν := by
  let N₀ := ⌊max M 0⌋₊
  have hev : ∀ᶠ n : ℕ in atTop,
      ({q : α × Measure (ℝ × (𝒳 × ℝ)) | q.2 (kabanovBox t n) < ⊤}.indicator
        (fun q ↦ ∫⁻ p in kabanovBox t n, ENNReal.ofReal (U (q.1, (p, q.2))) ∂q.2) (a, ν)).toReal -
      (∫⁻ p in kabanovBox t n, ENNReal.ofReal (U (a, (p, ν + Measure.dirac p))) ∂Λ').toReal =
      poissonKabanovInt Λ' (fun q ↦ U (a, q)) ν := by
    refine eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hM_le : M ≤ (n : ℝ) + 1 := by
      have h1 : max M 0 < (N₀ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (N₀ : ℝ) ≤ n := Nat.cast_le.mpr hn
      linarith [le_max_left M 0]
    have hsupp1 : ∀ p ∉ kabanovBox t n, U (a, (p, ν)) = 0 := by
      intro p hp
      by_contra hne
      have hs := hU_supp a p ν hne
      exact hp ⟨hs.1, trivial, hs.2.2, (hM1 p hne).trans hM_le⟩
    have hsupp2 : ∀ p ∉ kabanovBox t n, U (a, (p, ν + Measure.dirac p)) = 0 := by
      intro p hp
      by_contra hne
      have hs := hU_supp a p (ν + Measure.dirac p) hne
      exact hp ⟨hs.1, trivial, hs.2.2, (hM2 p hne).trans hM_le⟩
    have hind_mem : (a, ν) ∈ {q : α × Measure (ℝ × (𝒳 × ℝ)) | q.2 (kabanovBox t n) < ⊤} :=
      hν_fin n
    rw [indicator_of_mem hind_mem, poissonKabanovInt_apply]
    congr 1
    · have h1_eq : (∫⁻ p in kabanovBox t n, ENNReal.ofReal (U (a, (p, ν))) ∂ν) =
          ∫⁻ p, ENNReal.ofReal (U (a, (p, ν))) ∂ν := by
        rw [← lintegral_indicator (measurableSet_kabanovBox (𝒳 := 𝒳) t n)]
        congr 1; ext p
        by_cases hp : p ∈ kabanovBox (𝒳 := 𝒳) t n <;> simp [hp, hsupp1]
      rw [h1_eq, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun p ↦ hU0 (a, (p, ν)))
        (hU.comp (measurable_const.prodMk
          (measurable_id.prodMk measurable_const))).aestronglyMeasurable]
    · have h2_eq : (∫⁻ p in kabanovBox t n, ENNReal.ofReal (U (a, (p, ν + Measure.dirac p))) ∂Λ') =
          ∫⁻ p, ENNReal.ofReal (U (a, (p, ν + Measure.dirac p))) ∂Λ' := by
        rw [← lintegral_indicator (measurableSet_kabanovBox (𝒳 := 𝒳) t n)]
        congr 1; ext p
        by_cases hp : p ∈ kabanovBox (𝒳 := 𝒳) t n <;> simp [hp, hsupp2]
      rw [h2_eq, integral_eq_lintegral_of_nonneg_ae
        (Eventually.of_forall fun p ↦ hU0 (a, (p, ν + Measure.dirac p)))
        (hU.comp (measurable_const.prodMk (measurable_id.prodMk
          (measurable_const.add Measure.measurable_dirac)))).aestronglyMeasurable]
  dsimp only [approxKabanov]
  exact Filter.Tendsto.liminf_eq
    ((tendsto_const_nhds (x := poissonKabanovInt Λ' (fun q ↦ U (a, q)) ν)).congr'
      (hev.mono fun _ hn ↦ hn.symm))

/-- Canonical `productHistoryFiltration`-adapted modification of $M(t, A)$ on configuration
space. -/
def compensatedCountCfg (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (t : ℝ) (A : Set 𝒳) (μ : Measure (ℝ × (𝒳 × ℝ))) : ℝ :=
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let U := hawkesLiftedIntegrand m f (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t
  approxKabanov Λ t (fun q : Unit × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) ↦ U q.2) ()
    (μ.restrict (Iic t ×ˢ univ))

private lemma compensatedCountCfg_of_nonpos
    (Q : Measure 𝒳) (m : ℝ) (f : ℝ × 𝒳 → ℝ)
    (A : Set 𝒳) {t : ℝ} (ht : t ≤ 0) (μ : Measure (ℝ × (𝒳 × ℝ))) :
    compensatedCountCfg Q m f t A μ = 0 := by
  dsimp only [compensatedCountCfg, approxKabanov]
  have hbox_empty : ∀ n : ℕ, kabanovBox (𝒳 := 𝒳) t n = ∅ := fun n ↦ by
    dsimp only [kabanovBox]; rw [max_eq_right ht, Ioc_self, empty_prod]
  have hterm : ∀ n : ℕ,
      ({q : Unit × Measure (ℝ × (𝒳 × ℝ)) | q.2 (kabanovBox (𝒳 := 𝒳) t n) < ⊤}.indicator
        (fun q ↦ ∫⁻ p in kabanovBox (𝒳 := 𝒳) t n,
          ENNReal.ofReal (hawkesLiftedIntegrand m f
            (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t (p, q.2)) ∂q.2)
        ((), μ.restrict (Iic t ×ˢ univ))).toReal -
      (∫⁻ p in kabanovBox (𝒳 := 𝒳) t n,
        ENNReal.ofReal (hawkesLiftedIntegrand m f
          (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t
          (p, μ.restrict (Iic t ×ˢ univ) + Measure.dirac p))
        ∂((volume.restrict (Ioi (0 : ℝ))).prod
          (Q.prod (volume.restrict (Ioi (0 : ℝ)))))).toReal = 0 := fun n ↦ by
    simp [hbox_empty n]
  simp_rw [hterm]; exact liminf_const 0

private lemma measurable_compensatedCountCfg
    [IsProbabilityMeasure Q] (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f)
    (hf₀ : ∀ t x, 0 ≤ f (t, x)) {A : Set 𝒳} (hA : MeasurableSet A) (t : ℝ) :
    Measurable[productHistoryFiltration (𝒳 × ℝ) t] (compensatedCountCfg Q m f t A) := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg : Measurable g := measurable_const.indicator (measurable_snd hA)
  let U := hawkesLiftedIntegrand m f g t
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg t
  have happrox_m : Measurable
      (Function.uncurry (approxKabanov Λ t
        (fun q : Unit × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) ↦ U q.2))) :=
    measurable_approxKabanov (α := Unit) (Q := Q) (Λ' := Λ) le_rfl t
      (hU_pred.measurable.comp measurable_snd)
  have hdef : compensatedCountCfg Q m f t A =
      Function.uncurry (approxKabanov Λ t
        (fun q : Unit × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) ↦ U q.2)) ∘
        fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦ ((), μ.restrict (Iic t ×ˢ univ)) := rfl
  rw [hdef, productHistoryFiltration_apply]
  exact happrox_m.comp ((measurable_const (a := ())).prodMk
    (comap_measurable (fun ν : Measure (ℝ × (𝒳 × ℝ)) ↦ ν.restrict (Iic t ×ˢ univ))))

private lemma measurable_productLeftHistory_const_add {Y : Type*} [MeasurableSpace Y]
    (μ₁ : Measure (ℝ × Y)) (u : ℝ) :
    @Measurable _ _ (productLeftHistory Y u) (productLeftHistory Y u)
      (fun ν : Measure (ℝ × Y) ↦ μ₁ + ν) := by
  rw [measurable_iff_comap_le, productLeftHistory_def,
    MeasurableSpace.comap_iSup (g := fun ν ↦ μ₁ + ν)]
  refine iSup_le fun r ↦ ?_
  rw [MeasurableSpace.comap_iSup (g := fun ν ↦ μ₁ + ν)]
  refine iSup_le fun hru ↦ le_trans ?_ (le_iSup₂ r hru)
  rw [productHistoryFiltration_apply, MeasurableSpace.comap_comp]
  have heq_r : ((fun η : Measure (ℝ × Y) ↦ η.restrict (Iic r ×ˢ univ)) ∘
      fun ν ↦ μ₁ + ν) =
      (fun η ↦ μ₁.restrict (Iic r ×ˢ univ) + η) ∘
        (fun ν ↦ ν.restrict (Iic r ×ˢ univ)) := by
    ext ν; simp [Measure.restrict_add]
  rw [heq_r, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono
    (measurable_iff_comap_le.mp (measurable_const.add measurable_id))

private lemma poissonKabanovInt_sub_eq_restrict_Ioi
    (Q : Measure 𝒳) (m : ℝ) {f : ℝ × 𝒳 → ℝ} (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    {A : Set 𝒳} (hA : MeasurableSet A) {s t : ℝ} (hst : s ≤ t)
    {μ : Measure (ℝ × (𝒳 × ℝ))}
    (hint_μ : Integrable (fun p ↦
      hawkesLiftedIntegrand m f (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t (p, μ)) μ)
    (hint_Λ : Integrable (fun p ↦
      hawkesLiftedIntegrand m f (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t (p, μ))
      ((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ)))))) :
    poissonKabanovInt
        ((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ)))))
        (hawkesLiftedIntegrand m f (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t) μ -
      poissonKabanovInt
        ((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ)))))
        (hawkesLiftedIntegrand m f (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) s) μ =
      poissonKabanovInt
        (((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))).restrict
          (Ioi s ×ˢ univ))
        (fun q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) ↦
          if s < q.1.1 then
            hawkesLiftedIntegrand m f (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t
              (q.1, μ.restrict (Iic s ×ˢ univ) + q.2)
          else 0)
        (μ.restrict (Ioi s ×ˢ univ)) := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg : Measurable g := measurable_const.indicator (measurable_snd hA)
  let Ut := hawkesLiftedIntegrand m f g t
  let Us := hawkesLiftedIntegrand m f g s
  have hUt_pred : IsPredictableConfigIntegrand Ut :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg t
  have hUs_pred : IsPredictableConfigIntegrand Us :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg s
  let μ₁ := μ.restrict (Iic s ×ˢ univ)
  let μ₂ := μ.restrict (Ioi s ×ˢ univ)
  have hμ_split : μ₁ + μ₂ = μ := by
    have hcompl : (Iic s ×ˢ (univ : Set (𝒳 × ℝ)))ᶜ = Ioi s ×ˢ univ := by
      ext p; simp [mem_prod, mem_Iic, mem_Ioi]
    dsimp only [μ₁, μ₂]
    rw [← hcompl]
    exact Measure.restrict_add_restrict_compl (measurableSet_Iic.prod MeasurableSet.univ)
  let V : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) → ℝ := fun q ↦
    if s < q.1.1 then Ut (q.1, μ₁ + q.2) else 0
  have hV_pred : IsPredictableConfigIntegrand V := by
    have hV_eq : V = fun q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) ↦
        (Ioi s ×ˢ (univ : Set (𝒳 × ℝ))).indicator (fun p ↦ Ut (p, μ₁ + q.2)) q.1 := by
      ext ⟨p, ν⟩; dsimp only [V]
      by_cases hp : s < p.1 <;> simp [mem_prod, mem_Ioi, hp]
    rw [hV_eq]
    refine IsPredictableConfigIntegrand.indicator_fst
      (U := fun q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) ↦ Ut (q.1, μ₁ + q.2))
      (B := Ioi s ×ˢ (univ : Set (𝒳 × ℝ)))
      (IsPredictableConfigIntegrand.mk
        (hUt_pred.measurable.comp (measurable_fst.prodMk (measurable_const.add measurable_snd)))
        fun p ↦ (hUt_pred.measurable_apply p).comp (measurable_productLeftHistory_const_add μ₁ p.1))
      (measurableSet_Ioi.prod (MeasurableSet.univ : MeasurableSet (univ : Set (𝒳 × ℝ))))
  rw [poissonKabanovInt_of_predictable hUt_pred Λ μ,
    poissonKabanovInt_of_predictable hUs_pred Λ μ,
    poissonKabanovInt_of_predictable hV_pred (Λ.restrict (Ioi s ×ˢ univ)) μ₂]
  have hdiff_pt (p : ℝ × (𝒳 × ℝ)) : Ut (p, μ) - Us (p, μ) = V (p, μ₂) := by
    by_cases hps : p.1 ≤ s
    · have hUs_eq : Us (p, μ) = Ut (p, μ) := by
        dsimp only [Us, Ut, g]
        rw [hawkesLiftedIntegrand_apply, hawkesLiftedIntegrand_apply]
        split_ifs with h1 h2 h3
        · rfl
        · exact False.elim (h2 ⟨h1.1, h1.2.1.trans hst, h1.2.2⟩)
        · exact False.elim (h1 ⟨h3.1, hps, h3.2.2⟩)
        · rfl
      rw [hUs_eq, sub_self]
      dsimp only [V]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hps)]
    · have hsp : s < p.1 := not_le.mp hps
      have hUs0 : Us (p, μ) = 0 := by
        dsimp only [Us, g]; rw [hawkesLiftedIntegrand_apply]
        exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hps
      rw [hUs0, sub_zero]
      dsimp only [V]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hsp h, hμ_split]
  have hstep {η : Measure (ℝ × (𝒳 × ℝ))} (hη_t : Integrable (fun p ↦ Ut (p, μ)) η) :
      (∫ p, Ut (p, μ) ∂η) - (∫ p, Us (p, μ) ∂η) =
        ∫ p, V (p, μ₂) ∂(η.restrict (Ioi s ×ˢ univ)) := by
    have hη_s : Integrable (fun p ↦ Us (p, μ)) η := by
      refine hη_t.mono' (hUs_pred.measurable.comp
        (measurable_id.prodMk measurable_const)).aestronglyMeasurable
        (Eventually.of_forall fun p ↦ ?_)
      have hg_nn : 0 ≤ g (p.1, p.2.1) := by
        dsimp only [g]; by_cases hx : p.2.1 ∈ A <;> simp [hx]
      dsimp only [Us, Ut]
      rw [hawkesLiftedIntegrand_apply, hawkesLiftedIntegrand_apply]
      split_ifs with h1 h2
      · rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]
      · exact False.elim (h2 ⟨h1.1, h1.2.1.trans hst, h1.2.2⟩)
      · rw [norm_zero]; exact hg_nn
      · simp
    rw [← integral_sub hη_t hη_s, integral_congr_ae (Eventually.of_forall hdiff_pt),
      ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
    congr 1; ext p; dsimp only [V]
    by_cases hp : s < p.1 <;> simp [mem_prod, mem_Ioi, hp]
  rw [sub_sub_sub_comm, hstep hint_μ, hstep hint_Λ]

namespace IsMarkedHawkesThinning

private lemma ae_compensatedCountCfg_eq_poissonKabanovInt
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (_hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A) (t : ℝ) :
    (fun ω ↦ compensatedCountCfg Q m f t A (𝒩 ω)) =ᵐ[P] fun ω ↦
      poissonKabanovInt
        ((volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ)))))
        (hawkesLiftedIntegrand m f (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t) (𝒩 ω) := by
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg : Measurable g := measurable_const.indicator (measurable_snd hA)
  let U := hawkesLiftedIntegrand m f g t
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg t
  have hbox_fin_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, (𝒩 ω) (kabanovBox (𝒳 := 𝒳) t n) < ⊤ := by
    refine ae_all_iff.mpr fun n ↦ h.isPoissonRandomMeasure.ae_lt_top
      (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)) ?_
    dsimp only [Λ, kabanovBox]
    rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    exact ENNReal.mul_lt_top
      ((Measure.restrict_apply_le _ _).trans_lt (by simp))
      ((Measure.restrict_apply_le _ _).trans_lt (by simp))
  rcases hbdd with ⟨B, hB⟩
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  filter_upwards [h.ae_explosionTime_eq_top, h.ae_hawkesIntensity_eq_hawkesIntensityCfg,
    hbox_fin_ae] with ω hexp hlam hbox_fin
  let Mlam := m + B₀ * (N.pointMeasure ω).real (Ioc 0 (max t 0) ×ˢ univ)
  have hU_eq (p : ℝ × (𝒳 × ℝ)) : U (p, (𝒩 ω).restrict (Iic t ×ˢ univ)) = U (p, 𝒩 ω) := by
    by_cases hpt : p.1 ≤ t
    · exact eq_of_measurable_productLeftHistory (hU_pred.measurable_apply p) fun r hr ↦ by
        rw [Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ),
          prod_inter_prod, univ_inter, Iic_inter_Iic,
          min_eq_left (hr.le.trans hpt)]
    · dsimp only [U]; rw [hawkesLiftedIntegrand_apply, hawkesLiftedIntegrand_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hpt,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hpt]
  have hU_add_eq (p : ℝ × (𝒳 × ℝ)) :
      U (p, (𝒩 ω).restrict (Iic t ×ˢ univ) + Measure.dirac p) = U (p, 𝒩 ω) :=
    (eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2
      (hU_pred.measurable_apply p) _).trans (hU_eq p)
  have hM_bound (p : ℝ × (𝒳 × ℝ)) (hne : U (p, 𝒩 ω) ≠ 0) : p.2.2 ≤ Mlam := by
    dsimp only [U] at hne; rw [hawkesLiftedIntegrand_apply] at hne
    split_ifs at hne with hp
    · rw [← hlam p.1] at hp
      have hfin_N : (N.pointMeasure ω) (Ioc 0 (max t 0) ×ˢ univ) < ⊤ :=
        N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (max t 0) univ hexp
      have hsub : Ioo 0 p.1 ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 (max t 0) ×ˢ univ :=
        prod_mono (Ioo_subset_Ioc_self.trans
          (Ioc_subset_Ioc_right (hp.2.1.trans (le_max_left t 0)))) Subset.rfl
      have hfin_s : (N.pointMeasure ω) (Ioo 0 p.1 ×ˢ univ) < ⊤ :=
        (measure_mono hsub).trans_lt hfin_N
      have hle1 := hawkesIntensityOfMeasure_le_of_bdd m hf hf₀ hB' hp.1.le hfin_s
      have hle2 := measureReal_mono hsub hfin_N.ne
      have hmul := mul_le_mul_of_nonneg_left hle2 hB₀
      dsimp only [Mlam]; linarith
    · exact absurd rfl hne
  have hU0 : ∀ q : Unit × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))), 0 ≤ U q.2 := fun q ↦ by
    dsimp only [U]; rw [hawkesLiftedIntegrand_apply]
    split_ifs
    · dsimp only [g]; by_cases hx : q.2.1.2.1 ∈ A <;> simp [hx]
    · exact le_rfl
  have hU_supp : ∀ (_ : Unit) (p : ℝ × (𝒳 × ℝ)) (ν : Measure (ℝ × (𝒳 × ℝ))),
      U (p, ν) ≠ 0 → p ∈ Ioc 0 (max t 0) ×ˢ (univ ×ˢ Ioi 0) := by
    intro _ p ν hne
    dsimp only [U] at hne; rw [hawkesLiftedIntegrand_apply] at hne
    split_ifs at hne with hp
    · exact ⟨⟨hp.1, hp.2.1.trans (le_max_left t 0)⟩, trivial, hp.2.2.1⟩
    · exact absurd rfl hne
  have happrox := approxKabanov_eq_poissonKabanovInt (Q := Q) le_rfl t
    (hU_pred.measurable.comp measurable_snd) hU0 hU_supp () ((𝒩 ω).restrict (Iic t ×ˢ univ))
    (fun n ↦ (Measure.restrict_apply_le _ _).trans_lt (hbox_fin n))
    (fun p hne ↦ hM_bound p (by rwa [← hU_eq p]))
    (fun p hne ↦ hM_bound p (by rwa [← hU_add_eq p]))
  have hfun_eq : (fun q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) ↦ (U ∘ Prod.snd) ((), q)) = U := rfl
  dsimp only [compensatedCountCfg]
  rw [show (fun q : Unit × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) ↦
      hawkesLiftedIntegrand m f (fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2) t q.2) =
    U ∘ Prod.snd from rfl, happrox, hfun_eq]
  rw [poissonKabanovInt_of_predictable hU_pred Λ ((𝒩 ω).restrict (Iic t ×ˢ univ)),
    poissonKabanovInt_of_predictable hU_pred Λ (𝒩 ω)]
  have hsum : (∫ p, U (p, (𝒩 ω).restrict (Iic t ×ˢ univ)) ∂((𝒩 ω).restrict (Iic t ×ˢ univ))) =
      ∫ p, U (p, 𝒩 ω) ∂(𝒩 ω) := by
    rw [integral_congr_ae (Eventually.of_forall hU_eq),
      ← integral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    congr 1; ext p
    by_cases hpt : p.1 ≤ t
    · simp [mem_prod, mem_Iic, hpt]
    · rw [indicator_of_notMem (by simp [mem_prod, mem_Iic, hpt])]
      dsimp only [U]; rw [hawkesLiftedIntegrand_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hpt).symm
  have hcomp : (∫ p, U (p, (𝒩 ω).restrict (Iic t ×ˢ univ)) ∂Λ) = ∫ p, U (p, 𝒩 ω) ∂Λ :=
    integral_congr_ae (Eventually.of_forall hU_eq)
  rw [hsum, hcomp]

/-- Almost-sure identification of `compensatedCount Q m f N t A` with `compensatedCountCfg`
for $t \ge 0$. -/
theorem ae_compensatedCount_eq_compensatedCountCfg
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (_ht : 0 ≤ t) :
    compensatedCount Q m f N t A =ᵐ[P] fun ω ↦ compensatedCountCfg Q m f t A (𝒩 ω) := by
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg : Measurable g := measurable_const.indicator (measurable_snd hA)
  have hC : ∀ s x, |g (s, x)| ≤ 1 := fun s x ↦ by
    dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  filter_upwards [h.ae_compensated_integral_eq_poissonKabanovInt hm hf hf₀ hbdd hg hC t,
    h.ae_compensatedCountCfg_eq_poissonKabanovInt hm hf hf₀ hbdd hA t] with ω hkab hcfg
  rw [compensatedCount_def, hcfg, ← hkab]
  congr 1
  · rw [MarkedPointProcess.count_def,
      ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
      ← integral_indicator_one (MeasurableSet.prod measurableSet_Ioc hA)]
    congr 1; ext ⟨s, x⟩; dsimp only [g]
    by_cases hs : s ∈ Ioc 0 t <;> by_cases hx : x ∈ A <;> simp [hs, hx]
  · rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    have hg_int : (∫ x, g (s, x) ∂Q) = Q.real A := by
      dsimp only [g]; rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
    rw [hg_int]

/-- Integrability and $L^2(P)$ membership of `compensatedCount Q m f N t A` for $t \ge 0$. -/
theorem integrable_and_memLp_compensatedCount [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (compensatedCount Q m f N t A) P ∧
    MemLp (compensatedCount Q m f N t A) 2 P := by
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg : Measurable g := measurable_const.indicator (measurable_snd hA)
  have hC : ∀ s x, |g (s, x)| ≤ 1 := fun s x ↦ by
    dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let U := hawkesLiftedIntegrand m f g t
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀ hg t
  obtain ⟨hL1_0, hL2⟩ := h.integrable_and_memLp_hawkesLiftedIntegrand hm hf hf₀
    (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ hbdd hFi hFlt s)
    (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s) hg hC
  have hL1 : Integrable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2 + Measure.dirac q.1))
      (Λ.prod P) := by
    have heq_shift : (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ U (q.1, 𝒩 q.2 + Measure.dirac q.1)) =
        fun q ↦ U (q.1, 𝒩 q.2) :=
      funext fun q ↦ eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2
        (hU_pred.measurable_apply q.1) (𝒩 q.2)
    rwa [heq_shift]
  have hae : (fun ω ↦ poissonKabanovInt Λ U (𝒩 ω)) =ᵐ[P] compensatedCount Q m f N t A := by
    filter_upwards [h.ae_compensatedCount_eq_compensatedCountCfg hm hf hf₀ hbdd hA ht,
      h.ae_compensatedCountCfg_eq_poissonKabanovInt hm hf hf₀ hbdd hA t] with ω hω hcfg
    rw [hω, hcfg]
  exact ⟨(h.isPoissonRandomMeasure.integrable_poissonKabanovInt hU_pred.measurable hL1).congr hae,
    (h.isPoissonRandomMeasure.memLp_poissonKabanovInt_two hU_pred hL1_0 hL2).ae_eq hae⟩

/-- Zero-mean property $\mathbb{E}[M(t, A)] = 0$ (`(3.20)`). -/
theorem integral_compensatedCount_eq_zero [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, compensatedCount Q m f N t A ω ∂P = 0 := by
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg : Measurable g := measurable_const.indicator (measurable_snd hA)
  have hC : ∀ s x, |g (s, x)| ≤ 1 := fun s x ↦ by
    dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  have h0 := h.integral_compensated_eq_zero hm hf hf₀ hbdd ht
    (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ hbdd hFi hFlt s)
    (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s) hg hC
  refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans h0
  rw [compensatedCount_def, MarkedPointProcess.count_def,
    ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
    ← integral_indicator_one (MeasurableSet.prod measurableSet_Ioc hA), ← integral_const_mul]
  congr 1
  · congr 1; ext ⟨s, x⟩; dsimp only [g]
    by_cases hs : s ∈ Ioc 0 t <;> by_cases hx : x ∈ A <;> simp [hs, hx]
  · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    dsimp only [g]; rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]

/-- Second-moment identity $\mathbb{E}[M(t, A)^2] = \mathbb{E}[N(t, A)]$ (`(3.31)`). -/
theorem integral_sq_compensatedCount_eq [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (compensatedCount Q m f N t A ω) ^ 2 ∂P = ∫ ω, N.count t A ω ∂P := by
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  have hg : Measurable g := measurable_const.indicator (measurable_snd hA)
  have hC : ∀ s x, |g (s, x)| ≤ 1 := fun s x ↦ by
    dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  have hsq := h.integral_sq_compensated_eq hm hf hf₀ hbdd ht
    (fun s _ ↦ h.integrable_hawkesIntensity hm hf hf₀ hbdd hFi hFlt s)
    (fun s _ ↦ h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s) hg hC
  have hL : (∫ ω, (compensatedCount Q m f N t A ω) ^ 2 ∂P) =
      ∫ s in Ioc 0 t, (∫ x, (g (s, x)) ^ 2 ∂Q) *
        ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P := by
    refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hsq
    congr 1
    rw [compensatedCount_def, MarkedPointProcess.count_def,
      ← integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
      ← integral_indicator_one (MeasurableSet.prod measurableSet_Ioc hA), ← integral_const_mul]
    congr 1
    · congr 1; ext ⟨s, x⟩; dsimp only [g]
      by_cases hs : s ∈ Ioc 0 t <;> by_cases hx : x ∈ A <;> simp [hs, hx]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      dsimp only [g]; rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
  rw [hL, h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt hA ht,
    ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hgsq : (fun x ↦ (g (s, x)) ^ 2) = A.indicator (fun _ ↦ (1 : ℝ)) := by
    ext x; dsimp only [g]; by_cases hx : x ∈ A <;> simp [hx]
  rw [hgsq, integral_indicator_const _ hA, smul_eq_mul, mul_one]

/-- Second-moment upper bound
$\mathbb{E}[M(t, A)^2] \le Q(A) m (1 + \|R\|_{L^1}) t$ for $t \ge 0$ (`(3.31)`). -/
theorem integral_sq_compensatedCount_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A)
    {t : ℝ} (ht : 0 ≤ t) :
    ∫ ω, (compensatedCount Q m f N t A ω) ^ 2 ∂P ≤
      Q.real A * m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * t := by
  rw [h.integral_sq_compensatedCount_eq hm hf hf₀ hbdd hFi hFlt hA ht,
    h.integral_count_eq_Q_mul_integral_intensity hm hf hf₀ hbdd hFi hFlt hA ht]
  let Mlam := m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)
  have hint_elam : IntegrableOn
      (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) (Ioc 0 t) := by
    have hcfg_m : Measurable (fun q : Ω × ℝ ↦ hawkesIntensityCfg m f (𝒩 q.1) q.2) :=
      @Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
        inferInstance inferInstance inferInstance
        (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun q ↦ (𝒩 q.1, q.2))
        (measurable_hawkesIntensityCfg m hf hf₀)
        ((h.isPoissonRandomMeasure.measurable.comp measurable_fst).prodMk measurable_snd)
    have haesm : AEStronglyMeasurable
        (fun s ↦ ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P) volume :=
      (hcfg_m.stronglyMeasurable.integral_prod_left' (μ := P)).aestronglyMeasurable.congr
        (Eventually.of_forall fun s ↦ integral_congr_ae
          (h.ae_hawkesIntensity_eq_hawkesIntensityCfg.mono fun ω hω ↦ (hω s).symm))
    exact (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Mlam)).mono' haesm.restrict
      ((ae_restrict_mem measurableSet_Ioc).mono fun s _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun ω ↦
          hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
        exact h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s)
  calc
    Q.real A * ∫ s in Ioc 0 t, ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P
        ≤ Q.real A * ∫ _ in Ioc 0 t, Mlam :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_elam (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun s _ ↦
                h.integral_hawkesIntensity_le hm hf hf₀ hbdd hFi hFlt s)
            measureReal_nonneg
    _ = Q.real A * m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * t := by
          rw [setIntegral_const, smul_eq_mul]; dsimp only [Measure.real, Mlam]
          rw [Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal ht]; ring

/-- **Martingale property of the compensated marked counting process** (`(3.20)`):
`t ↦ compensatedCountCfg Q m f t A (𝒩 ω)` is a martingale with respect to
`hawkesHistoryFiltration 𝒩 h.isPoissonRandomMeasure.measurable`. -/
theorem martingale_compensatedCountCfg [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1)
    (h : IsMarkedHawkesThinning P Q m f N 𝒩) {A : Set 𝒳} (hA : MeasurableSet A) :
    Martingale (fun t ω ↦ compensatedCountCfg Q m f t A (𝒩 ω))
      (hawkesHistoryFiltration 𝒩 h.isPoissonRandomMeasure.measurable) P := by
  let ℱ := hawkesHistoryFiltration 𝒩 h.isPoissonRandomMeasure.measurable
  have hadapt : StronglyAdapted ℱ (fun t ω ↦ compensatedCountCfg Q m f t A (𝒩 ω)) := fun t ↦
    ((measurable_compensatedCountCfg (Q := Q) m hf hf₀ hA t).comp
      ((@measurable_iff_comap_le Ω (Measure (ℝ × (𝒳 × ℝ)))
        ((productHistoryFiltration (𝒳 × ℝ) t).comap 𝒩)
        (productHistoryFiltration (𝒳 × ℝ) t) 𝒩).mpr le_rfl)).stronglyMeasurable
  have hint (t : ℝ) : Integrable (fun ω ↦ compensatedCountCfg Q m f t A (𝒩 ω)) P := by
    by_cases ht : 0 ≤ t
    · exact (h.integrable_and_memLp_compensatedCount hm hf hf₀ hbdd hFi hFlt hA ht).1.congr
        (h.ae_compensatedCount_eq_compensatedCountCfg hm hf hf₀ hbdd hA ht)
    · have h0 : (fun ω ↦ compensatedCountCfg Q m f t A (𝒩 ω)) = 0 :=
        funext fun ω ↦ compensatedCountCfg_of_nonpos Q m f A (not_le.mp ht).le (𝒩 ω)
      rw [h0]; exact integrable_zero Ω ℝ P
  refine ⟨hadapt, fun i j hij ↦ ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le i) (hint j)
    (fun _ _ _ ↦ (hint i).integrableOn) (fun S hS _ ↦ ?_) (hadapt i).aestronglyMeasurable).symm
  by_cases hj : j ≤ 0
  · refine setIntegral_congr_fun (ℱ.le i S hS) fun ω _ ↦ ?_
    rw [compensatedCountCfg_of_nonpos Q m f A hj,
      compensatedCountCfg_of_nonpos Q m f A (hij.trans hj)]
  · push Not at hj
    suffices hnonneg : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → ∀ {E₀ : Set Ω}, MeasurableSet[ℱ s] E₀ →
        ∫ ω in E₀, compensatedCountCfg Q m f t A (𝒩 ω) ∂P =
          ∫ ω in E₀, compensatedCountCfg Q m f s A (𝒩 ω) ∂P by
      by_cases hi : i < 0
      · have hS0 : MeasurableSet[ℱ 0] S := ℱ.mono hi.le S hS
        calc
          ∫ ω in S, compensatedCountCfg Q m f i A (𝒩 ω) ∂P
              = ∫ ω in S, compensatedCountCfg Q m f 0 A (𝒩 ω) ∂P := by
                  simp_rw [compensatedCountCfg_of_nonpos Q m f A hi.le,
                    compensatedCountCfg_of_nonpos Q m f A le_rfl]
          _ = ∫ ω in S, compensatedCountCfg Q m f j A (𝒩 ω) ∂P :=
                (hnonneg le_rfl hj.le hS0).symm
      · push Not at hi
        exact (hnonneg hi hij hS).symm
    · rintro i j hi hij E_full hE_full
      obtain ⟨E, hE_hist, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE_full
      rw [productHistoryFiltration_apply] at hE_hist
      obtain ⟨E₀, hE₀, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hE_hist
      let 𝒩₁ : Ω → Measure (ℝ × (𝒳 × ℝ)) := fun ω ↦ (𝒩 ω).restrict (Iic i ×ˢ univ)
      let 𝒩₂ : Ω → Measure (ℝ × (𝒳 × ℝ)) := fun ω ↦ (𝒩 ω).restrict (Ioi i ×ˢ univ)
      have h𝒩₁_m : Measurable 𝒩₁ :=
        (h.isPoissonRandomMeasure.restrict (measurableSet_Iic.prod MeasurableSet.univ)).measurable
      have h𝒩₂_m : Measurable 𝒩₂ :=
        (h.isPoissonRandomMeasure.restrict (measurableSet_Ioi.prod MeasurableSet.univ)).measurable
      have hindep : IndepFun 𝒩₁ 𝒩₂ P :=
        h.isPoissonRandomMeasure.indepFun_restrict (measurableSet_Iic.prod MeasurableSet.univ)
          (measurableSet_Ioi.prod MeasurableSet.univ) (Set.disjoint_left.mpr fun ⟨r, _⟩ hr1 hr2 ↦
            (mem_Ioi.mp hr2.1).not_ge (mem_Iic.mp hr1.1))
      let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
      let Λ_i := Λ.restrict (Ioi i ×ˢ univ)
      let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
      let Uj := hawkesLiftedIntegrand m f g j
      have hUj_pred : IsPredictableConfigIntegrand Uj :=
        isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀
          (measurable_const.indicator (measurable_snd hA)) j
      let V : Measure (ℝ × (𝒳 × ℝ)) → (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) → ℝ :=
        fun μ₁ q ↦ if i < q.1.1 then Uj (q.1, μ₁ + q.2) else 0
      have hV_joint : Measurable (fun z : Measure (ℝ × (𝒳 × ℝ)) ×
          ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) ↦ V z.1 z.2) :=
        (hUj_pred.measurable.comp ((measurable_fst.comp measurable_snd).prodMk
          (measurable_fst.add (measurable_snd.comp measurable_snd)))).ite
          (measurableSet_lt measurable_const
            (measurable_fst.comp (measurable_fst.comp measurable_snd))) measurable_const
      let W : Measure (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) → ℝ :=
        Function.uncurry (approxKabanov Λ_i j (Function.uncurry V))
      have hW_m : Measurable W := measurable_approxKabanov Measure.restrict_le_self j hV_joint
      have hbox_fin_ae : ∀ᵐ ω ∂P, ∀ n : ℕ, (𝒩 ω) (kabanovBox j n) < ⊤ := by
        refine ae_all_iff.mpr fun n ↦
          h.isPoissonRandomMeasure.ae_lt_top (measurableSet_kabanovBox j n) ?_
        dsimp only [Λ, kabanovBox]; rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
        exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt (by simp))
          ((Measure.restrict_apply_le _ _).trans_lt (by simp))
      rcases hbdd with ⟨B, hB⟩
      let B₀ := max B 0
      have hB₀ : 0 ≤ B₀ := le_max_right B 0
      have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
      have hV0 : ∀ z : Measure (ℝ × (𝒳 × ℝ)) × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))),
          0 ≤ Function.uncurry V z := by
        rintro ⟨μ₁, p, ν⟩; dsimp only [Function.uncurry, V, Uj]; rw [hawkesLiftedIntegrand_apply]
        split_ifs
        · dsimp only [g]; by_cases hx : p.2.1 ∈ A <;> simp [hx]
        · exact le_rfl
        · exact le_rfl
      have hV_supp : ∀ (μ₁ : Measure (ℝ × (𝒳 × ℝ))) (p : ℝ × (𝒳 × ℝ))
          (ν : Measure (ℝ × (𝒳 × ℝ))),
          Function.uncurry V (μ₁, (p, ν)) ≠ 0 →
            p ∈ Ioc 0 (max j 0) ×ˢ (univ ×ˢ Ioi 0) := by
        intro μ₁ p ν hne
        dsimp only [Function.uncurry, V, Uj] at hne
        split_ifs at hne with hip
        · rw [hawkesLiftedIntegrand_apply] at hne
          split_ifs at hne with hp
          · exact ⟨⟨hp.1, hp.2.1.trans (le_max_left j 0)⟩, trivial, hp.2.2.1⟩
          · exact absurd rfl hne
        · exact absurd rfl hne
      have hae_W : (fun ω ↦ compensatedCountCfg Q m f j A (𝒩 ω) -
          compensatedCountCfg Q m f i A (𝒩 ω)) =ᵐ[P] fun ω ↦ W (𝒩₁ ω, 𝒩₂ ω) := by
        filter_upwards [h.ae_compensatedCountCfg_eq_poissonKabanovInt hm hf hf₀ ⟨B, hB⟩ hA j,
          h.ae_compensatedCountCfg_eq_poissonKabanovInt hm hf hf₀ ⟨B, hB⟩ hA i,
          h.ae_explosionTime_eq_top, h.ae_pointMeasure_eq_thinning_map,
          h.ae_hawkesIntensity_eq_hawkesIntensityCfg, hbox_fin_ae] with
          ω hMj hMi hexp hfix hlam hbox_fin
        rw [hMj, hMi]
        have hfin_N : (N.pointMeasure ω) (Ioc 0 j ×ˢ univ) < ⊤ :=
          N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top j univ hexp
        let Mlam := m + B₀ * (N.pointMeasure ω).real (Ioc 0 j ×ˢ univ)
        have hlam_bnd : ∀ r ∈ Ioc 0 j, hawkesIntensityCfg m f (𝒩 ω) r ≤ Mlam := by
          intro r hr; rw [← hlam r]
          have hsub : Ioo 0 r ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 j ×ˢ univ :=
            prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hr.2)) Subset.rfl
          have hfin_r : (N.pointMeasure ω) (Ioo 0 r ×ˢ univ) < ⊤ :=
            (measure_mono hsub).trans_lt hfin_N
          have hle1 := hawkesIntensityOfMeasure_le_of_bdd m hf hf₀ hB' hr.1.le hfin_r
          have hmul := mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin_N.ne) hB₀
          linarith
        have hsplit_ω : 𝒩₁ ω + 𝒩₂ ω = 𝒩 ω := by
          have hcompl : (Iic i ×ˢ (univ : Set (𝒳 × ℝ)))ᶜ = Ioi i ×ˢ univ := by
            ext p; simp [mem_prod, mem_Iic, mem_Ioi]
          dsimp only [𝒩₁, 𝒩₂]; rw [← hcompl]
          exact Measure.restrict_add_restrict_compl (measurableSet_Iic.prod MeasurableSet.univ)
        have hM_V (p : ℝ × (𝒳 × ℝ)) (hne : Function.uncurry V (𝒩₁ ω, (p, 𝒩₂ ω)) ≠ 0) :
            p.2.2 ≤ Mlam := by
          dsimp only [Function.uncurry, V, Uj] at hne
          split_ifs at hne with hip
          · rw [hawkesLiftedIntegrand_apply] at hne
            split_ifs at hne with hp
            · rw [hsplit_ω] at hp
              exact hp.2.2.2.trans (hlam_bnd p.1 ⟨hp.1, hp.2.1⟩)
            · exact absurd rfl hne
          · exact absurd rfl hne
        have hM_V_add (p : ℝ × (𝒳 × ℝ))
            (hne : Function.uncurry V (𝒩₁ ω, (p, 𝒩₂ ω + Measure.dirac p)) ≠ 0) :
            p.2.2 ≤ Mlam := by
          apply hM_V p
          dsimp only [Function.uncurry, V] at hne ⊢
          split_ifs at hne with hip
          · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hip h)]
            have heq_add : Uj (p, 𝒩₁ ω + (𝒩₂ ω + Measure.dirac p)) = Uj (p, 𝒩₁ ω + 𝒩₂ ω) := by
              rw [← add_assoc]
              exact eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2
                (hUj_pred.measurable_apply p) _
            rwa [heq_add] at hne
          · exact absurd rfl hne
        have happrox_W : W (𝒩₁ ω, 𝒩₂ ω) = poissonKabanovInt Λ_i (V (𝒩₁ ω)) (𝒩₂ ω) :=
          approxKabanov_eq_poissonKabanovInt Measure.restrict_le_self j hV_joint hV0 hV_supp
            (𝒩₁ ω) (𝒩₂ ω) (fun n ↦ (Measure.restrict_apply_le _ _).trans_lt (hbox_fin n))
            hM_V hM_V_add
        rw [happrox_W]
        have hint_Λ : Integrable (fun p ↦ Uj (p, 𝒩 ω)) Λ := by
          let S_box : Set (ℝ × (𝒳 × ℝ)) := Ioc 0 j ×ˢ (univ ×ˢ Ioc 0 Mlam)
          have hS_m : MeasurableSet S_box :=
            measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc)
          have hS_fin : Λ S_box < ⊤ := by
            dsimp only [Λ, S_box]; rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
            exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt (by simp))
              ((Measure.restrict_apply_le _ _).trans_lt (by simp))
          refine (integrableOn_const (hs := hS_fin.ne) (C := (1 : ℝ))).integrable_indicator hS_m
            |>.mono' ((hUj_pred.measurable.comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
            (Eventually.of_forall fun p ↦ ?_)
          dsimp only [Uj]; rw [hawkesLiftedIntegrand_apply]
          split_ifs with hp
          · have hpS : p ∈ S_box :=
              ⟨⟨hp.1, hp.2.1⟩, trivial, hp.2.2.1, hp.2.2.2.trans (hlam_bnd p.1 ⟨hp.1, hp.2.1⟩)⟩
            rw [indicator_of_mem hpS, Real.norm_eq_abs]
            dsimp only [g]; by_cases hx : p.2.1 ∈ A <;> simp [hx]
          · rw [norm_zero]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) p
        have hint_μ : Integrable (fun p ↦ Uj (p, 𝒩 ω)) (𝒩 ω) := by
          classical
          have hproj : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) :=
            measurable_fst.prodMk (measurable_fst.comp measurable_snd)
          have hfin_Ioo (r : ℝ) (_ : 0 ≤ r) : (N.pointMeasure ω) (Ioo 0 r ×ˢ univ) < ⊤ :=
            (measure_mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)).trans_lt
              (N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top r univ hexp)
          have hfin_acc : ((𝒩 ω).restrict (hawkesAcceptSet m f (N.pointMeasure ω)))
              ((fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) ⁻¹' (Ioc 0 j ×ˢ univ)) < ⊤ := by
            rw [← Measure.map_apply hproj (measurableSet_Ioc.prod MeasurableSet.univ), ← hfix]
            exact hfin_N
          have : SFinite (N.pointMeasure ω) := ⟨⟨_, fun n ↦ by
            cases N.mark n ω <;> dsimp <;> first | infer_instance | split_ifs <;> infer_instance,
            N.pointMeasure_def ω⟩⟩
          let S_acc : Set (ℝ × (𝒳 × ℝ)) :=
            ((fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) ⁻¹' (Ioc 0 j ×ˢ univ)) ∩
              hawkesAcceptSet m f (N.pointMeasure ω)
          have hS_acc_fin : (𝒩 ω) S_acc < ⊤ := by
            rw [Measure.restrict_apply
              (hproj (measurableSet_Ioc.prod MeasurableSet.univ))] at hfin_acc
            simpa only [S_acc] using hfin_acc
          refine ((integrable_indicator_iff
              ((hproj (measurableSet_Ioc.prod MeasurableSet.univ)).inter
                (measurableSet_hawkesAcceptSet m hf _))).mpr
              (integrableOn_const (hs := hS_acc_fin.ne) (C := (1 : ℝ))))
            |>.mono' ((hUj_pred.measurable.comp
              (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
            (Eventually.of_forall fun p ↦ ?_)
          dsimp only [Uj, S_acc]
          rw [hawkesAcceptSet_eq_of_bdd hm hf hf₀ hB' hfin_Ioo, hawkesLiftedIntegrand_apply,
            Set.indicator_apply]
          simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Ioc, mem_univ, and_true,
            mem_ofPred_eq, hlam p.1]
          by_cases hp : 0 < p.1 ∧ p.1 ≤ j ∧ 0 < p.2.2 ∧
              p.2.2 ≤ hawkesIntensityCfg m f (𝒩 ω) p.1
          · have hp' : (0 < p.1 ∧ p.1 ≤ j) ∧ 0 < p.1 ∧ 0 < p.2.2 ∧
                p.2.2 ≤ hawkesIntensityCfg m f (𝒩 ω) p.1 :=
              ⟨⟨hp.1, hp.2.1⟩, hp.1, hp.2.2.1, hp.2.2.2⟩
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hp h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hp' h), Real.norm_eq_abs]
            dsimp only [g]; by_cases hx : p.2.1 ∈ A <;> simp [hx]
          · have hp' : ¬((0 < p.1 ∧ p.1 ≤ j) ∧ 0 < p.1 ∧ 0 < p.2.2 ∧
                p.2.2 ≤ hawkesIntensityCfg m f (𝒩 ω) p.1) := fun h ↦
              hp ⟨h.1.1, h.1.2, h.2.2.1, h.2.2.2⟩
            rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hp),
              ite_eq_right_iff.mpr (fun h ↦ absurd h hp'), norm_zero]
        exact poissonKabanovInt_sub_eq_restrict_Ioi Q m hf hf₀ hA hij hint_μ hint_Λ
      have hdiff_int : Integrable (fun ω ↦ compensatedCountCfg Q m f j A (𝒩 ω) -
          compensatedCountCfg Q m f i A (𝒩 ω)) P := (hint j).sub (hint i)
      have hW_int : Integrable W ((P.map 𝒩₁).prod (P.map 𝒩₂)) := by
        rw [← (indepFun_iff_map_prod_eq_prod_map_map h𝒩₁_m.aemeasurable h𝒩₂_m.aemeasurable).mp
          hindep, integrable_map_measure hW_m.aestronglyMeasurable
          (h𝒩₁_m.prodMk h𝒩₂_m).aemeasurable]
        exact hdiff_int.congr hae_W
      have hV_L1_ae : ∀ᵐ μ₁ ∂(P.map 𝒩₁),
          Integrable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ V μ₁ (q.1, 𝒩₂ q.2)) (Λ_i.prod P) := by
        let IV : Measure (ℝ × (𝒳 × ℝ)) → (ℝ × (𝒳 × ℝ)) × Ω → ℝ≥0∞ := fun μ₁ q ↦
          if i < q.1.1 ∧ q.1.1 ≤ j ∧ 0 < q.1.2.2 ∧
              q.1.2.2 ≤ hawkesIntensityCfg m f (μ₁ + 𝒩₂ q.2) q.1.1 then 1 else 0
        have hIV_m : Measurable (Function.uncurry IV) := by
          have hcfg_add : Measurable (fun z : Measure (ℝ × (𝒳 × ℝ)) × ((ℝ × (𝒳 × ℝ)) × Ω) ↦
              hawkesIntensityCfg m f (z.1 + 𝒩₂ z.2.2) z.2.1.1) :=
            @Measurable.comp (Measure (ℝ × (𝒳 × ℝ)) × ((ℝ × (𝒳 × ℝ)) × Ω))
              (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ inferInstance inferInstance inferInstance
              (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun z ↦ (z.1 + 𝒩₂ z.2.2, z.2.1.1))
              (measurable_hawkesIntensityCfg m hf hf₀)
              ((measurable_fst.add (h𝒩₂_m.comp (measurable_snd.comp measurable_snd))).prodMk
                (measurable_fst.comp (measurable_fst.comp measurable_snd)))
          have hm_t : Measurable (fun z : Measure (ℝ × (𝒳 × ℝ)) × ((ℝ × (𝒳 × ℝ)) × Ω) ↦
              z.2.1.1) := measurable_fst.comp (measurable_fst.comp measurable_snd)
          have hm_z : Measurable (fun z : Measure (ℝ × (𝒳 × ℝ)) × ((ℝ × (𝒳 × ℝ)) × Ω) ↦
              z.2.1.2.2) :=
            measurable_snd.comp (measurable_snd.comp (measurable_fst.comp measurable_snd))
          exact measurable_const.ite
            ((measurableSet_lt measurable_const hm_t).inter
              ((measurableSet_le hm_t measurable_const).inter
                ((measurableSet_lt measurable_const hm_z).inter
                  (measurableSet_le hm_z hcfg_add)))) measurable_const
        have hton : (∫⁻ μ₁, ∫⁻ q, IV μ₁ q ∂(Λ_i.prod P) ∂(P.map 𝒩₁)) < ⊤ := by
          change (∫⁻ μ₁, ∫⁻ q, Function.uncurry IV (μ₁, q) ∂(Λ_i.prod P) ∂(P.map 𝒩₁)) < ⊤
          rw [lintegral_map (Measurable.lintegral_prod_right' hIV_m) h𝒩₁_m]
          have hsplit_ω (ω' : Ω) : 𝒩₁ ω' + 𝒩₂ ω' = 𝒩 ω' := by
            have hcompl : (Iic i ×ˢ (univ : Set (𝒳 × ℝ)))ᶜ = Ioi i ×ˢ univ := by
              ext p; simp [mem_prod, mem_Iic, mem_Ioi]
            dsimp only [𝒩₁, 𝒩₂]; rw [← hcompl]
            exact Measure.restrict_add_restrict_compl (measurableSet_Iic.prod MeasurableSet.univ)
          let Jtot : (ℝ × (𝒳 × ℝ)) × Ω → ℝ≥0∞ := fun q ↦
            if 0 < q.1.1 ∧ q.1.1 ≤ j ∧ 0 < q.1.2.2 ∧
                q.1.2.2 ≤ hawkesIntensityCfg m f (𝒩 q.2) q.1.1 then 1 else 0
          have hJtot_m : Measurable Jtot := by
            have hcfg_𝒩 : Measurable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦
                hawkesIntensityCfg m f (𝒩 q.2) q.1.1) :=
              @Measurable.comp ((ℝ × (𝒳 × ℝ)) × Ω) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
                inferInstance inferInstance inferInstance
                (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun q ↦ (𝒩 q.2, q.1.1))
                (measurable_hawkesIntensityCfg m hf hf₀)
                ((h.isPoissonRandomMeasure.measurable.comp measurable_snd).prodMk
                  (measurable_fst.comp measurable_fst))
            exact measurable_const.ite
              ((measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
                ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
                  ((measurableSet_lt measurable_const
                      (measurable_snd.comp (measurable_snd.comp measurable_fst))).inter
                    (measurableSet_le
                      (measurable_snd.comp (measurable_snd.comp measurable_fst)) hcfg_𝒩))))
              measurable_const
          have hle_tot : (∫⁻ ω, ∫⁻ q, IV (𝒩₁ ω) q ∂(Λ_i.prod P) ∂P) ≤
              ∫⁻ q, Jtot q ∂(Λ.prod P) := by
            let IV_cfg : Measure (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) → ℝ≥0∞ := fun z ↦
              ∫⁻ p, (if i < p.1 ∧ p.1 ≤ j ∧ 0 < p.2.2 ∧
                p.2.2 ≤ hawkesIntensityCfg m f (z.1 + z.2) p.1 then 1 else 0) ∂Λ_i
            have hIV_cfg_m : Measurable IV_cfg := by
              have hcfg_z : Measurable (fun w : (ℝ × (𝒳 × ℝ)) ×
                  (Measure (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) ↦
                  hawkesIntensityCfg m f (w.2.1 + w.2.2) w.1.1) :=
                @Measurable.comp ((ℝ × (𝒳 × ℝ)) ×
                    (Measure (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))))
                  (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
                  inferInstance inferInstance inferInstance
                  (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
                  (fun w ↦ (w.2.1 + w.2.2, w.1.1))
                  (measurable_hawkesIntensityCfg m hf hf₀)
                  (((measurable_fst.comp measurable_snd).add
                    (measurable_snd.comp measurable_snd)).prodMk
                    (measurable_fst.comp measurable_fst))
              have hset_z : MeasurableSet {w : (ℝ × (𝒳 × ℝ)) ×
                  (Measure (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) |
                  i < w.1.1 ∧ w.1.1 ≤ j ∧ 0 < w.1.2.2 ∧
                    w.1.2.2 ≤ hawkesIntensityCfg m f (w.2.1 + w.2.2) w.1.1} :=
                (measurableSet_lt measurable_const (measurable_fst.comp measurable_fst)).inter
                  ((measurableSet_le (measurable_fst.comp measurable_fst) measurable_const).inter
                    ((measurableSet_lt measurable_const
                        (measurable_snd.comp (measurable_snd.comp measurable_fst))).inter
                      (measurableSet_le
                        (measurable_snd.comp (measurable_snd.comp measurable_fst)) hcfg_z)))
              exact (measurable_const.ite hset_z measurable_const).lintegral_prod_left'
            have h1_eq : (∫⁻ ω, ∫⁻ q, IV (𝒩₁ ω) q ∂(Λ_i.prod P) ∂P) =
                ∫⁻ ω, IV_cfg (𝒩₁ ω, 𝒩₂ ω) ∂P := by
              have hstep1 : (∫⁻ ω, ∫⁻ q, IV (𝒩₁ ω) q ∂(Λ_i.prod P) ∂P) =
                  ∫⁻ ω, ∫⁻ ω', IV_cfg (𝒩₁ ω, 𝒩₂ ω') ∂P ∂P :=
                lintegral_congr fun ω ↦ lintegral_prod_symm (IV (𝒩₁ ω))
                  (hIV_m.comp (measurable_const.prodMk measurable_id)).aemeasurable
              have hstep2 (μ₁ : Measure (ℝ × (𝒳 × ℝ))) :
                  (∫⁻ ω', IV_cfg (μ₁, 𝒩₂ ω') ∂P) = ∫⁻ μ₂, IV_cfg (μ₁, μ₂) ∂(P.map 𝒩₂) :=
                (lintegral_map (hIV_cfg_m.comp (measurable_const.prodMk measurable_id))
                  h𝒩₂_m).symm
              rw [hstep1]; simp_rw [hstep2]
              rw [← lintegral_map (Measurable.lintegral_prod_right' hIV_cfg_m) h𝒩₁_m,
                ← lintegral_prod IV_cfg hIV_cfg_m.aemeasurable,
                ← (indepFun_iff_map_prod_eq_prod_map_map
                  h𝒩₁_m.aemeasurable h𝒩₂_m.aemeasurable).mp hindep,
                lintegral_map hIV_cfg_m (h𝒩₁_m.prodMk h𝒩₂_m)]
            rw [h1_eq, lintegral_prod_symm Jtot hJtot_m.aemeasurable]
            refine lintegral_mono fun ω ↦ (lintegral_mono' Measure.restrict_le_self le_rfl).trans
              (lintegral_mono fun p ↦ ?_)
            dsimp only [IV_cfg, Jtot]; rw [hsplit_ω ω]
            split_ifs with h1 h2
            · exact le_rfl
            · exact False.elim (h2 ⟨hi.trans_lt h1.1, h1.2.1, h1.2.2⟩)
            · simp
            · simp
          refine hle_tot.trans_lt ?_
          have hMlam : ∀ s ∈ Ioc 0 j,
              ∫ ω, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s ∂P ≤
                m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) := fun s _ ↦
            h.integral_hawkesIntensity_le hm hf hf₀ ⟨B, hB⟩ hFi hFlt s
          rw [lintegral_prod_symm _ hJtot_m.aemeasurable]
          have hinner (ω : Ω) : (∫⁻ p, Jtot (p, ω) ∂Λ) =
              ∫⁻ s in Ioc 0 j, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) := by
            dsimp only [Λ]
            rw [lintegral_prod (fun p ↦ Jtot (p, ω))
              (hJtot_m.comp (measurable_id.prodMk measurable_const)).aemeasurable,
              ← lintegral_indicator measurableSet_Ioc]
            have hcongr : (∫⁻ s in Ioi (0 : ℝ),
                ∫⁻ yz : 𝒳 × ℝ, Jtot ((s, yz), ω) ∂(Q.prod (volume.restrict (Ioi (0 : ℝ))))) =
                ∫⁻ s in Ioi (0 : ℝ), (Ioc 0 j).indicator
                  (fun s ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) s := by
              refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
              by_cases hsj : s ≤ j
              · rw [indicator_of_mem (mem_Ioc.mpr ⟨hs, hsj⟩)]
                have hm_s : Measurable (fun yz : 𝒳 × ℝ ↦ Jtot ((s, yz), ω)) :=
                  hJtot_m.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
                rw [lintegral_prod _ hm_s.aemeasurable]
                have hz_eq (x : 𝒳) : (∫⁻ z in Ioi (0 : ℝ), Jtot ((s, (x, z)), ω)) =
                    ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) := by
                  rw [← lintegral_indicator measurableSet_Ioi]
                  have hind : (Ioi (0 : ℝ)).indicator (fun z ↦ Jtot ((s, (x, z)), ω)) =
                      (Ioc 0 (hawkesIntensityCfg m f (𝒩 ω) s)).indicator (fun _ ↦ 1) := by
                    ext z; by_cases hz0 : 0 < z
                    · rw [indicator_of_mem (mem_Ioi.mpr hz0)]
                      dsimp only [Jtot]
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
              · have hs_not : s ∉ Ioc 0 j := fun h ↦ hsj h.2
                rw [indicator_of_notMem hs_not]
                have hzero : ∀ yz : 𝒳 × ℝ, Jtot ((s, yz), ω) = 0 := fun yz ↦ by
                  dsimp [Jtot]; simp [hsj]
                simp_rw [hzero]; exact lintegral_zero
            rw [hcongr, ← lintegral_indicator measurableSet_Ioi]
            congr 1; ext x; rw [indicator_indicator, inter_eq_right.mpr Ioc_subset_Ioi_self]
          rw [lintegral_congr fun ω ↦ hinner ω]
          have hmeas_cfg : Measurable
              (fun q : Ω × ℝ ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 q.1) q.2)) :=
            ENNReal.measurable_ofReal.comp
              (@Measurable.comp (Ω × ℝ) (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ
                inferInstance inferInstance inferInstance
                (fun p ↦ hawkesIntensityCfg m f p.1 p.2)
                (fun q ↦ (𝒩 q.1, q.2))
                (measurable_hawkesIntensityCfg m hf hf₀)
                (Measurable.prodMk
                  (h.isPoissonRandomMeasure.measurable.comp measurable_fst) measurable_snd))
          rw [lintegral_lintegral_swap
            (f := fun ω s ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s))
            hmeas_cfg.aemeasurable]
          have hae_s : ∀ s ∈ Ioc 0 j,
              (∫⁻ ω, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) ∂P) ≤
                ENNReal.ofReal (m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) := by
            intro s hs
            have hae_eq : (fun ω ↦ ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s)) =ᵐ[P]
                fun ω ↦ ENNReal.ofReal (hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) := by
              filter_upwards [h.ae_hawkesIntensity_eq_hawkesIntensityCfg] with ω hω
              rw [hω s]
            rw [lintegral_congr_ae hae_eq,
              ← ofReal_integral_eq_lintegral_ofReal
                (h.integrable_hawkesIntensity hm hf hf₀ ⟨B, hB⟩ hFi hFlt s)
                (Eventually.of_forall fun ω ↦ hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
            exact ENNReal.ofReal_le_ofReal (hMlam s hs)
          calc
            ∫⁻ s in Ioc 0 j, ∫⁻ ω, ENNReal.ofReal (hawkesIntensityCfg m f (𝒩 ω) s) ∂P
                ≤ ∫⁻ _ in Ioc 0 j,
                    ENNReal.ofReal (m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) :=
                  setLIntegral_mono' measurableSet_Ioc hae_s
            _ = ENNReal.ofReal (m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r)) *
                  ENNReal.ofReal j := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
            _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
        have hfin_ae := ae_lt_top (Measurable.lintegral_prod_right' hIV_m) hton.ne
        filter_upwards [hfin_ae] with μ₁ hμ₁_lt
        refine ⟨(hV_joint.comp (measurable_const.prodMk
          (measurable_fst.prodMk (h𝒩₂_m.comp measurable_snd)))).aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        refine (lintegral_mono fun q ↦ ?_).trans_lt hμ₁_lt
        dsimp only [V, Uj, IV, Function.uncurry]
        rw [hawkesLiftedIntegrand_apply]
        by_cases h1 : i < q.1.1
        · by_cases h2 : 0 < q.1.1 ∧ q.1.1 ≤ j ∧ 0 < q.1.2.2 ∧
              q.1.2.2 ≤ hawkesIntensityCfg m f (μ₁ + 𝒩₂ q.2) q.1.1
          · have h3 : i < q.1.1 ∧ q.1.1 ≤ j ∧ 0 < q.1.2.2 ∧
                q.1.2.2 ≤ hawkesIntensityCfg m f (μ₁ + 𝒩₂ q.2) q.1.1 := ⟨h1, h2.2.1, h2.2.2⟩
            rw [ite_eq_left_iff.mpr (by tauto), ite_eq_left_iff.mpr (by tauto),
              ite_eq_left_iff.mpr (by tauto),
              Real.eNorm_eq_ofReal (by dsimp only [g]; by_cases hx : q.1.2.1 ∈ A <;> simp [hx])]
            dsimp only [g]; by_cases hx : q.1.2.1 ∈ A <;> simp [hx]
          · rw [ite_eq_left_iff.mpr (by tauto), ite_eq_right_iff.mpr (by tauto), eNorm_zero]
            exact zero_le
        · rw [ite_eq_right_iff.mpr (by tauto), eNorm_zero]; exact zero_le
      let C_acc₂ : Measure (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) → ℝ≥0∞ := fun z ↦
        (hawkesThinnedMeasureCfg m f (z.1 + z.2)) (Ioc 0 (max j 0) ×ˢ univ)
      have hC_acc₂_m : Measurable C_acc₂ :=
        (Measure.measurable_coe (measurableSet_Ioc.prod MeasurableSet.univ)).comp
          ((measurable_hawkesThinnedMeasureCfg m hf).comp (measurable_fst.add measurable_snd))
      let S₂ : Set (Measure (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) := {z | C_acc₂ z < ⊤}
      have hS₂_m : MeasurableSet S₂ := measurableSet_lt hC_acc₂_m measurable_const
      have hprod_S₂_compl : ((P.map 𝒩₁).prod (P.map 𝒩₂)) S₂ᶜ = 0 := by
        rw [← (indepFun_iff_map_prod_eq_prod_map_map h𝒩₁_m.aemeasurable h𝒩₂_m.aemeasurable).mp
          hindep, Measure.map_apply (h𝒩₁_m.prodMk h𝒩₂_m) hS₂_m.compl]
        refine (ae_iff (p := fun ω ↦ C_acc₂ (𝒩₁ ω, 𝒩₂ ω) < ⊤)).mp ?_
        filter_upwards [h.ae_explosionTime_eq_top,
          h.ae_pointMeasure_eq_hawkesThinnedMeasureCfg] with ω hexp hthin
        have hsplit_ω : 𝒩₁ ω + 𝒩₂ ω = 𝒩 ω := by
          have hcompl : (Iic i ×ˢ (univ : Set (𝒳 × ℝ)))ᶜ = Ioi i ×ˢ univ := by
            ext p; simp [mem_prod, mem_Iic, mem_Ioi]
          dsimp only [𝒩₁, 𝒩₂]; rw [← hcompl]
          exact Measure.restrict_add_restrict_compl (measurableSet_Iic.prod MeasurableSet.univ)
        simp only [C_acc₂, hsplit_ω, ← hthin]
        exact N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (max j 0) univ hexp
      have hae_S₂_slices : ∀ᵐ μ₁ ∂(P.map 𝒩₁),
          (P.map 𝒩₂) (Prod.mk μ₁ ⁻¹' S₂ᶜ) = 0 := by
        have hzero_int : ∫⁻ μ₁, (P.map 𝒩₂) (Prod.mk μ₁ ⁻¹' S₂ᶜ) ∂(P.map 𝒩₁) = 0 := by
          rw [← Measure.prod_apply hS₂_m.compl, hprod_S₂_compl]
        exact (lintegral_eq_zero_iff (measurable_measure_prodMk_left hS₂_m.compl)).mp hzero_int
      have hW_inner_zero : ∀ᵐ μ₁ ∂(P.map 𝒩₁), ∫ μ₂, W (μ₁, μ₂) ∂(P.map 𝒩₂) = 0 := by
        filter_upwards [hV_L1_ae, hae_S₂_slices] with μ₁ hL1_μ₁ hslice
        change ∫ μ₂, (W ∘ Prod.mk μ₁) μ₂ ∂(P.map 𝒩₂) = 0
        rw [integral_map h𝒩₂_m.aemeasurable
          (hW_m.comp measurable_prodMk_left).aestronglyMeasurable]
        have hae_slice_P : ∀ᵐ ω ∂P, C_acc₂ (μ₁, 𝒩₂ ω) < ⊤ := by
          rw [ae_iff]
          have hpre : {ω | ¬C_acc₂ (μ₁, 𝒩₂ ω) < ⊤} = 𝒩₂ ⁻¹' (Prod.mk μ₁ ⁻¹' S₂ᶜ) := by
            ext ω; simp [S₂]
          rw [hpre, ← Measure.map_apply h𝒩₂_m (hS₂_m.compl.preimage measurable_prodMk_left),
            hslice]
        have hV_pred_μ₁ : IsPredictableConfigIntegrand (V μ₁) := by
          have hV_eq : V μ₁ = fun q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) ↦
              (Ioi i ×ˢ (univ : Set (𝒳 × ℝ))).indicator (fun p ↦ Uj (p, μ₁ + q.2)) q.1 := by
            ext ⟨p, ν⟩; dsimp only [V]
            by_cases hp : i < p.1 <;> simp [mem_prod, mem_Ioi, hp]
          rw [hV_eq]
          refine IsPredictableConfigIntegrand.indicator_fst
            (U := fun q : (ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ)) ↦ Uj (q.1, μ₁ + q.2))
            (B := Ioi i ×ˢ (univ : Set (𝒳 × ℝ))) ?_
            (measurableSet_Ioi.prod (MeasurableSet.univ : MeasurableSet (univ : Set (𝒳 × ℝ))))
          refine IsPredictableConfigIntegrand.mk ?_ ?_
          · exact hUj_pred.measurable.comp
              (measurable_fst.prodMk (measurable_const.add measurable_snd))
          · intro p
            exact (hUj_pred.measurable_apply p).comp
              (measurable_productLeftHistory_const_add μ₁ p.1)
        have hae_W_μ₁ : (fun ω ↦ W (μ₁, 𝒩₂ ω)) =ᵐ[P]
            fun ω ↦ poissonKabanovInt Λ_i (V μ₁) (𝒩₂ ω) := by
          filter_upwards [hae_slice_P, hbox_fin_ae] with ω hC_lt hbox_fin
          let M₁₂ := m + B₀ * (C_acc₂ (μ₁, 𝒩₂ ω)).toReal
          have hM_V (p : ℝ × (𝒳 × ℝ)) (hne : Function.uncurry V (μ₁, (p, 𝒩₂ ω)) ≠ 0) :
              p.2.2 ≤ M₁₂ := by
            dsimp only [Function.uncurry, V, Uj] at hne
            split_ifs at hne with hip
            · rw [hawkesLiftedIntegrand_apply] at hne
              split_ifs at hne with hp
              · have hsub : Ioo 0 p.1 ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 (max j 0) ×ˢ univ :=
                  prod_mono (Ioo_subset_Ioc_self.trans
                    (Ioc_subset_Ioc_right (hp.2.1.trans (le_max_left j 0)))) Subset.rfl
                have hfin_s : (hawkesThinnedMeasureCfg m f (μ₁ + 𝒩₂ ω)) (Ioo 0 p.1 ×ˢ univ) < ⊤ :=
                  (measure_mono hsub).trans_lt hC_lt
                have hle1 : hawkesIntensityCfg m f (μ₁ + 𝒩₂ ω) p.1 ≤
                    m + B₀ * (hawkesThinnedMeasureCfg m f (μ₁ + 𝒩₂ ω)).real
                      (Ioo 0 p.1 ×ˢ univ) := by
                  rw [hawkesIntensityCfg_def]
                  exact hawkesIntensityOfMeasure_le_of_bdd m hf hf₀ hB' hp.1.le hfin_s
                have hle2 := measureReal_mono hsub hC_lt.ne
                have hmul := mul_le_mul_of_nonneg_left hle2 hB₀
                dsimp only [M₁₂, C_acc₂, Measure.real] at hle1 hmul ⊢
                linarith [hp.2.2.2]
              · exact absurd rfl hne
            · exact absurd rfl hne
          have hM_V_add (p : ℝ × (𝒳 × ℝ))
              (hne : Function.uncurry V (μ₁, (p, 𝒩₂ ω + Measure.dirac p)) ≠ 0) :
              p.2.2 ≤ M₁₂ := by
            apply hM_V p
            have heq_add : V μ₁ (p, 𝒩₂ ω + Measure.dirac p) = V μ₁ (p, 𝒩₂ ω) :=
              eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2
                (hV_pred_μ₁.measurable_apply p) _
            dsimp only [Function.uncurry] at hne ⊢
            rwa [heq_add] at hne
          exact approxKabanov_eq_poissonKabanovInt Measure.restrict_le_self j hV_joint hV0 hV_supp
            μ₁ (𝒩₂ ω) (fun n ↦ (Measure.restrict_apply_le _ _).trans_lt (hbox_fin n))
            hM_V hM_V_add
        dsimp only [Function.comp]
        rw [integral_congr_ae hae_W_μ₁]
        have hL1_shift : Integrable (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦
            V μ₁ (q.1, 𝒩₂ q.2 + Measure.dirac q.1)) (Λ_i.prod P) := by
          have heq : (fun q : (ℝ × (𝒳 × ℝ)) × Ω ↦ V μ₁ (q.1, 𝒩₂ q.2 + Measure.dirac q.1)) =
              fun q ↦ V μ₁ (q.1, 𝒩₂ q.2) :=
            funext fun q ↦ eq_of_measurable_productLeftHistory_add_dirac le_rfl q.1.2
              (hV_pred_μ₁.measurable_apply q.1) (𝒩₂ q.2)
          rwa [heq]
        exact (h.isPoissonRandomMeasure.restrict (measurableSet_Ioi.prod MeasurableSet.univ))
          |>.integral_poissonKabanovInt_eq_zero hV_pred_μ₁.measurable hL1_shift
      have hset_diff_zero : ∫ ω in 𝒩₁ ⁻¹' E₀,
          (compensatedCountCfg Q m f j A (𝒩 ω) - compensatedCountCfg Q m f i A (𝒩 ω)) ∂P = 0 := by
        rw [setIntegral_congr_ae (h𝒩₁_m hE₀) (hae_W.mono fun ω hω _ ↦ hω)]
        have hpre : 𝒩₁ ⁻¹' E₀ = (fun ω ↦ (𝒩₁ ω, 𝒩₂ ω)) ⁻¹' (E₀ ×ˢ univ) := by ext ω; simp
        rw [hpre, ← setIntegral_map (hE₀.prod MeasurableSet.univ) hW_m.aestronglyMeasurable
          (h𝒩₁_m.prodMk h𝒩₂_m).aemeasurable,
          (indepFun_iff_map_prod_eq_prod_map_map h𝒩₁_m.aemeasurable h𝒩₂_m.aemeasurable).mp hindep,
          setIntegral_prod W (hW_int.integrableOn)]
        simp_rw [setIntegral_univ]
        rw [setIntegral_congr_ae hE₀ (hW_inner_zero.mono fun μ₁ hμ₁ _ ↦ hμ₁), integral_zero]
      have hpre_eq : 𝒩 ⁻¹' ((fun μ : Measure (ℝ × (𝒳 × ℝ)) ↦
          μ.restrict (Iic i ×ˢ univ)) ⁻¹' E₀) = 𝒩₁ ⁻¹' E₀ := rfl
      rw [integral_sub ((hint j).integrableOn) ((hint i).integrableOn),
        sub_eq_zero] at hset_diff_zero
      rwa [hpre_eq]

private lemma compensatedCountCfg_eq_compensatedCount_of_sample
    [IsProbabilityMeasure Q]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) {A : Set 𝒳} (hA : MeasurableSet A)
    {ν_N : Measure (ℝ × 𝒳)} [SFinite ν_N] {ν_P : Measure (ℝ × (𝒳 × ℝ))}
    (hfin_all : ∀ r : ℝ, 0 ≤ r → ν_N (Ioc 0 r ×ˢ univ) < ⊤)
    (hfix : ν_N = Measure.map (fun p ↦ (p.1, p.2.1)) (ν_P.restrict (hawkesAcceptSet m f ν_N)))
    (hlam : ∀ t : ℝ, hawkesIntensityOfMeasure m f ν_N t = hawkesIntensityCfg m f ν_P t)
    (hbox_all : ∀ k n : ℕ, ν_P (kabanovBox (𝒳 := 𝒳) (k : ℝ) n) < ⊤)
    {t : ℝ} (ht : 0 ≤ t) :
    compensatedCountCfg Q m f t A ν_P =
      ν_N.real (Ioc 0 t ×ˢ A) - Q.real A * ∫ s in Ioc 0 t, hawkesIntensityOfMeasure m f ν_N s := by
  let g : ℝ × 𝒳 → ℝ := fun p ↦ A.indicator (fun _ ↦ (1 : ℝ)) p.2
  rcases hbdd with ⟨B, hB⟩
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  let Λ := (volume.restrict (Ioi (0 : ℝ))).prod (Q.prod (volume.restrict (Ioi (0 : ℝ))))
  let U := hawkesLiftedIntegrand m f g t
  have hU_pred : IsPredictableConfigIntegrand U :=
    isPredictableConfigIntegrand_hawkesLiftedIntegrand m hf hf₀
      (measurable_const.indicator (measurable_snd hA)) t
  let Mlam_t := m + B₀ * ν_N.real (Ioc 0 (max t 0) ×ˢ univ)
  have hU_eq (p : ℝ × (𝒳 × ℝ)) : U (p, ν_P.restrict (Iic t ×ˢ univ)) = U (p, ν_P) := by
    by_cases hpt : p.1 ≤ t
    · exact eq_of_measurable_productLeftHistory (hU_pred.measurable_apply p) fun r hr ↦ by
        rw [Measure.restrict_restrict (measurableSet_Iic.prod MeasurableSet.univ),
          prod_inter_prod, univ_inter, Iic_inter_Iic, min_eq_left (hr.le.trans hpt)]
    · dsimp only [U]; rw [hawkesLiftedIntegrand_apply, hawkesLiftedIntegrand_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hpt,
        ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hpt]
  have hU_add_eq (p : ℝ × (𝒳 × ℝ)) :
      U (p, ν_P.restrict (Iic t ×ˢ univ) + Measure.dirac p) = U (p, ν_P) :=
    (eq_of_measurable_productLeftHistory_add_dirac le_rfl p.2
      (hU_pred.measurable_apply p) _).trans (hU_eq p)
  have hM_bound (p : ℝ × (𝒳 × ℝ)) (hne : U (p, ν_P) ≠ 0) : p.2.2 ≤ Mlam_t := by
    dsimp only [U] at hne; rw [hawkesLiftedIntegrand_apply] at hne
    split_ifs at hne with hp
    · rw [← hlam p.1] at hp
      have hfin_N : ν_N (Ioc 0 (max t 0) ×ˢ univ) < ⊤ := hfin_all (max t 0) (le_max_right t 0)
      have hsub : Ioo 0 p.1 ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 (max t 0) ×ˢ univ :=
        prod_mono (Ioo_subset_Ioc_self.trans
          (Ioc_subset_Ioc_right (hp.2.1.trans (le_max_left t 0)))) Subset.rfl
      have hle1 := hawkesIntensityOfMeasure_le_of_bdd m hf hf₀ hB' hp.1.le
        ((measure_mono hsub).trans_lt hfin_N)
      have hmul := mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin_N.ne) hB₀
      dsimp only [Mlam_t]; linarith
    · exact absurd rfl hne
  have hU0 : ∀ q : Unit × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))), 0 ≤ U q.2 := fun q ↦ by
    dsimp only [U]; rw [hawkesLiftedIntegrand_apply]
    split_ifs
    · dsimp only [g]; by_cases hx : q.2.1.2.1 ∈ A <;> simp [hx]
    · exact le_rfl
  have hU_supp : ∀ (_ : Unit) (p : ℝ × (𝒳 × ℝ)) (ν : Measure (ℝ × (𝒳 × ℝ))),
      U (p, ν) ≠ 0 → p ∈ Ioc 0 (max t 0) ×ˢ (univ ×ˢ Ioi 0) := by
    intro _ p ν hne; dsimp only [U] at hne; rw [hawkesLiftedIntegrand_apply] at hne
    split_ifs at hne with hp
    · exact ⟨⟨hp.1, hp.2.1.trans (le_max_left t 0)⟩, trivial, hp.2.2.1⟩
    · exact absurd rfl hne
  have hbox_t (n : ℕ) : (ν_P.restrict (Iic t ×ˢ univ)) (kabanovBox (𝒳 := 𝒳) t n) < ⊤ := by
    let k := ⌊max t 0⌋₊ + 1
    have hk_ge : max t 0 ≤ (k : ℝ) := by
      dsimp only [k]; push_cast; exact (Nat.lt_floor_add_one _).le
    have hsub_box : kabanovBox (𝒳 := 𝒳) t n ⊆ kabanovBox (𝒳 := 𝒳) (k : ℝ) n :=
      prod_mono (Ioc_subset_Ioc_right (hk_ge.trans (le_max_left (k : ℝ) 0))) Subset.rfl
    exact ((Measure.restrict_apply_le _ _).trans (measure_mono hsub_box)).trans_lt (hbox_all k n)
  have happrox := approxKabanov_eq_poissonKabanovInt (Q := Q) le_rfl t
    (hU_pred.measurable.comp measurable_snd) hU0 hU_supp () (ν_P.restrict (Iic t ×ˢ univ))
    hbox_t (fun p hne ↦ hM_bound p (by rwa [← hU_eq p]))
    (fun p hne ↦ hM_bound p (by rwa [← hU_add_eq p]))
  have hsum : (∫ p, U (p, ν_P.restrict (Iic t ×ˢ univ)) ∂(ν_P.restrict (Iic t ×ˢ univ))) =
      ∫ p, U (p, ν_P) ∂ν_P := by
    rw [integral_congr_ae (Eventually.of_forall hU_eq),
      ← integral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    congr 1; ext p; by_cases hpt : p.1 ≤ t
    · simp [mem_prod, mem_Iic, hpt]
    · rw [indicator_of_notMem (by simp [mem_prod, mem_Iic, hpt])]
      dsimp only [U]; rw [hawkesLiftedIntegrand_apply]
      exact (ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hpt).symm
  have hfun_eq : (U ∘ Prod.snd : Unit × ((ℝ × (𝒳 × ℝ)) × Measure (ℝ × (𝒳 × ℝ))) → ℝ) =
      fun q ↦ U q.2 := rfl
  dsimp only [compensatedCountCfg]; rw [← hfun_eq, happrox]
  dsimp only [U, g, Function.comp] at hsum ⊢
  rw [poissonKabanovInt_of_predictable hU_pred Λ (ν_P.restrict (Iic t ×ˢ univ)), hsum,
    integral_congr_ae (Eventually.of_forall hU_eq)]
  have hproj : Measurable (fun p : ℝ × (𝒳 × ℝ) ↦ (p.1, p.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hfin_Ioo (r : ℝ) (hr : 0 ≤ r) : ν_N (Ioo 0 r ×ˢ univ) < ⊤ :=
    (measure_mono (Set.prod_mono Ioo_subset_Ioc_self Subset.rfl)).trans_lt (hfin_all r hr)
  have hterm1 : (∫ p, hawkesLiftedIntegrand m f g t (p, ν_P) ∂ν_P) = ν_N.real (Ioc 0 t ×ˢ A) := by
    classical
    rw [← integral_indicator_one (MeasurableSet.prod measurableSet_Ioc hA)]
    conv_rhs => rw [hfix]
    change ∫ p, hawkesLiftedIntegrand m f g t (p, ν_P) ∂ν_P =
      ∫ x, (Ioc 0 t ×ˢ A).indicator (fun _ ↦ (1 : ℝ)) x
        ∂Measure.map (fun p ↦ (p.1, p.2.1)) (ν_P.restrict (hawkesAcceptSet m f ν_N))
    rw [integral_map hproj.aemeasurable
        ((measurable_const.indicator
          (MeasurableSet.prod measurableSet_Ioc hA)).aestronglyMeasurable),
      ← integral_indicator (measurableSet_hawkesAcceptSet m hf _)]
    congr 1; ext p
    rw [hawkesAcceptSet_eq_of_bdd hm hf hf₀ hB hfin_Ioo, hawkesLiftedIntegrand_apply,
      Set.indicator_apply, Set.indicator_apply]
    simp only [mem_ofPred_eq, mem_prod, mem_Ioc, hlam p.1]
    dsimp only [g]; by_cases hx : p.2.1 ∈ A <;> simp [hx]; split_ifs <;> tauto
  have hterm2 : (∫ p, hawkesLiftedIntegrand m f g t (p, ν_P) ∂Λ) =
      Q.real A * ∫ s in Ioc 0 t, hawkesIntensityOfMeasure m f ν_N s := by
    have hfin_N : ν_N (Ioc 0 t ×ˢ univ) < ⊤ := hfin_all t ht
    let Mlam := m + B₀ * ν_N.real (Ioc 0 t ×ˢ univ)
    have hlam_bnd : ∀ s ∈ Ioc 0 t, hawkesIntensityCfg m f ν_P s ≤ Mlam := fun s hs ↦ by
      rw [← hlam s]
      have hsub : Ioo 0 s ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 t ×ˢ univ :=
        prod_mono (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc_right hs.2)) Subset.rfl
      have hle1 := hawkesIntensityOfMeasure_le_of_bdd m hf hf₀ hB' hs.1.le
        ((measure_mono hsub).trans_lt hfin_N)
      have hmul := mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin_N.ne) hB₀
      linarith
    have hU_int : Integrable (fun p ↦ U (p, ν_P)) Λ := by
      let S_box : Set (ℝ × (𝒳 × ℝ)) := Ioc 0 t ×ˢ (univ ×ˢ Ioc 0 Mlam)
      have hS_fin : Λ S_box < ⊤ := by
        dsimp only [Λ, S_box]; rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
        exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt (by simp))
          ((Measure.restrict_apply_le _ _).trans_lt (by simp))
      refine (integrableOn_const (hs := hS_fin.ne) (C := (1 : ℝ))).integrable_indicator
        (measurableSet_Ioc.prod (MeasurableSet.univ.prod measurableSet_Ioc))
        |>.mono' ((hU_pred.measurable.comp
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
        (Eventually.of_forall fun p ↦ ?_)
      dsimp only [U]; rw [hawkesLiftedIntegrand_apply]; split_ifs with hp
      · rw [indicator_of_mem (show p ∈ S_box from ⟨⟨hp.1, hp.2.1⟩, trivial, hp.2.2.1,
          hp.2.2.2.trans (hlam_bnd p.1 ⟨hp.1, hp.2.1⟩)⟩), Real.norm_eq_abs]
        dsimp only [g]; by_cases hx : p.2.1 ∈ A <;> simp [hx]
      · rw [norm_zero]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) p
    dsimp only [Λ]; rw [integral_prod _ hU_int, ← integral_indicator measurableSet_Ioc]
    have houter : (∫ s in Ioi (0 : ℝ), ∫ yz : 𝒳 × ℝ, U ((s, yz), ν_P)
        ∂(Q.prod (volume.restrict (Ioi (0 : ℝ))))) =
        ∫ s in Ioi (0 : ℝ), (Ioc 0 t).indicator
          (fun s ↦ Q.real A * hawkesIntensityOfMeasure m f ν_N s) s := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
      by_cases hst : s ≤ t
      · rw [indicator_of_mem (mem_Ioc.mpr ⟨hs, hst⟩)]
        have hinner_int : Integrable (fun yz : 𝒳 × ℝ ↦ U ((s, yz), ν_P))
            (Q.prod (volume.restrict (Ioi (0 : ℝ)))) := by
          have hS_yz_fin : (Q.prod (volume.restrict (Ioi (0 : ℝ))))
              (univ ×ˢ Ioc 0 Mlam) < ⊤ := by
            rw [Measure.prod_prod, measure_univ, one_mul]
            exact (Measure.restrict_apply_le _ _).trans_lt (by simp)
          refine (integrableOn_const (hs := hS_yz_fin.ne) (C := (1 : ℝ))).integrable_indicator
            (MeasurableSet.univ.prod measurableSet_Ioc)
            |>.mono' (((hU_pred.measurable.comp (measurable_id.prodMk measurable_const)).comp
              (measurable_const.prodMk measurable_id)).aestronglyMeasurable)
            (Eventually.of_forall fun yz ↦ ?_)
          dsimp only [U]; rw [hawkesLiftedIntegrand_apply]; split_ifs with hp
          · rw [indicator_of_mem (show yz ∈ (univ ×ˢ Ioc (0 : ℝ) Mlam : Set (𝒳 × ℝ)) from
              ⟨trivial, hp.2.2.1, hp.2.2.2.trans (hlam_bnd s ⟨mem_Ioi.mp hs, hst⟩)⟩),
              Real.norm_eq_abs]
            dsimp only [g]; by_cases hx : yz.1 ∈ A <;> simp [hx]
          · rw [norm_zero]; exact indicator_nonneg (fun _ _ ↦ zero_le_one) yz
        rw [integral_prod _ hinner_int]
        have hz_eq (x : 𝒳) : (∫ z in Ioi (0 : ℝ), U ((s, (x, z)), ν_P)) =
            g (s, x) * hawkesIntensityOfMeasure m f ν_N s := by
          rw [← integral_indicator measurableSet_Ioi]
          have hind : (Ioi (0 : ℝ)).indicator (fun z ↦ U ((s, (x, z)), ν_P)) =
              (Ioc 0 (hawkesIntensityOfMeasure m f ν_N s)).indicator (fun _ ↦ g (s, x)) := by
            ext z; by_cases hz0 : 0 < z
            · rw [indicator_of_mem (mem_Ioi.mpr hz0)]
              dsimp only [U]; rw [hawkesLiftedIntegrand_apply, ← hlam s]
              by_cases hz : z ≤ hawkesIntensityOfMeasure m f ν_N s
              · rw [indicator_of_mem (mem_Ioc.mpr ⟨hz0, hz⟩), ite_eq_left_iff.mpr (by tauto)]
              · rw [indicator_of_notMem (show z ∉ Ioc 0 _ from fun h ↦ hz h.2),
                  ite_eq_right_iff.mpr (by tauto)]
            · simp [indicator_of_notMem (mem_Ioi.not.mpr hz0),
                indicator_of_notMem (show z ∉ Ioc 0 _ from fun h ↦ hz0 h.1)]
          rw [hind, integral_indicator_const _ measurableSet_Ioc, Measure.real,
            Real.volume_Ioc, sub_zero,
            ENNReal.toReal_ofReal (hawkesIntensityOfMeasure_nonneg hm hf₀ _ s),
            smul_eq_mul, mul_comm]
        simp_rw [hz_eq, integral_mul_const]
        congr 1; dsimp only [g]; rw [integral_indicator_const _ hA, smul_eq_mul, mul_one]
      · rw [indicator_of_notMem (show s ∉ Ioc 0 t from fun h ↦ hst h.2)]
        have hzero : ∀ yz : 𝒳 × ℝ, U ((s, yz), ν_P) = 0 := fun yz ↦ by
          dsimp only [U]; rw [hawkesLiftedIntegrand_apply]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h.2.1 hst
        simp_rw [hzero]; exact integral_zero _ _
    have hind_pull : (Ioi (0 : ℝ)).indicator
        ((Ioc 0 t).indicator fun s ↦ Q.real A * hawkesIntensityOfMeasure m f ν_N s) =
        fun s ↦ Q.real A * (Ioc 0 t).indicator (hawkesIntensityOfMeasure m f ν_N) s := by
      ext s; by_cases hs0 : 0 < s <;> by_cases hst : s ≤ t <;> simp [hs0, hst]
    rw [houter, ← integral_indicator measurableSet_Ioi, hind_pull, integral_const_mul]
  rw [hterm1, hterm2]

private lemma continuousWithinAt_compensatedCount
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) (N : MarkedPointProcess Ω 𝒳) (A : Set 𝒳) {T : ℝ}
    {ω : Ω} (hexp : N.explosionTime ω = ⊤)
    (hm_lam : Measurable (fun s ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) s))
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContinuousWithinAt (fun s ↦ compensatedCount Q m f N s A ω) (Ici t) t := by
  unfold compensatedCount
  refine (N.continuousWithinAt_Ici_count t A hexp).sub (continuousWithinAt_const.mul ?_)
  have hfin_T : (N.pointMeasure ω) (Ioc 0 (T + 1) ×ˢ univ) < ⊤ :=
    N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top (T + 1) univ hexp
  rcases hbdd with ⟨B, hB⟩
  let B₀ := max B 0
  have hB₀ : 0 ≤ B₀ := le_max_right B 0
  have hB' : ∀ a b, f (a, b) ≤ B₀ := fun a b ↦ (hB a b).trans (le_max_left B 0)
  let Mlam := m + B₀ * (N.pointMeasure ω).real (Ioc 0 (T + 1) ×ˢ univ)
  have hint_all : IntervalIntegrable
      (fun s ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) volume (-1) (T + 1) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [ht.1, ht.2])]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := Mlam)).mono'
      hm_lam.aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hawkesIntensityOfMeasure_nonneg hm hf₀ _ s)]
    by_cases hs0 : 0 ≤ s
    · have hsub : Ioo 0 s ×ˢ (univ : Set 𝒳) ⊆ Ioc 0 (T + 1) ×ˢ univ :=
        prod_mono (fun x hx ↦ ⟨hx.1, hx.2.le.trans hs.2⟩) Subset.rfl
      have hle1 := hawkesIntensityOfMeasure_le_of_bdd m hf hf₀ hB' hs0
        ((measure_mono hsub).trans_lt hfin_T)
      have hmul := mul_le_mul_of_nonneg_left (measureReal_mono hsub hfin_T.ne) hB₀
      linarith
    · rw [hawkesIntensityOfMeasure_of_neg m f _ (not_le.mp hs0)]
      dsimp only [Mlam]; linarith [mul_nonneg hB₀
        (measureReal_nonneg (μ := N.pointMeasure ω) (s := Ioc 0 (T + 1) ×ˢ univ))]
  have hcont_iv : ContinuousOn
      (fun u ↦ ∫ s in (0 : ℝ)..u, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s)
      (Icc (-1) (T + 1)) := by
    rw [← Set.uIcc_of_le (by linarith [ht.1, ht.2] : (-1 : ℝ) ≤ T + 1)]
    exact intervalIntegral.continuousOn_primitive_interval' hint_all
      (Set.mem_uIcc.mpr (Or.inl ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩))
  have hcont_at : ContinuousAt
      (fun u ↦ ∫ s in (0 : ℝ)..u, hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) t :=
    (hcont_iv.continuousWithinAt ⟨by linarith [ht.1], by linarith [ht.2]⟩).continuousAt
      (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  refine hcont_at.continuousWithinAt.congr_of_eventuallyEq
    (Eventually.mono self_mem_nhdsWithin fun u hu ↦
      (intervalIntegral.integral_of_le (ht.1.trans hu)).symm)
    (intervalIntegral.integral_of_le ht.1).symm

/-- Joint Doob $L^2$ maximal integrability and bound (`(3.31)`). -/
theorem integrable_and_integral_sSup_Icc_sq_compensatedCount_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳]
    (hm : 0 ≤ m) (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x))
    (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B) (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1) (h : IsMarkedHawkesThinning P Q m f N 𝒩)
    {A : Set 𝒳} (hA : MeasurableSet A) {T : ℝ} (hT : 0 ≤ T) :
    Integrable (fun ω ↦ sSup ((fun t ↦ (compensatedCount Q m f N t A ω) ^ 2) '' Icc 0 T)) P ∧
      ∫ ω, sSup ((fun t ↦ (compensatedCount Q m f N t A ω) ^ 2) '' Icc 0 T) ∂P ≤
        4 * (Q.real A * m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T) := by
  let M : ℝ → Ω → ℝ := fun t ω ↦ compensatedCountCfg Q m f t A (𝒩 ω)
  have hMT : MemLp (M T) 2 P :=
    (h.integrable_and_memLp_compensatedCount hm hf hf₀ hbdd hFi hFlt hA hT).2.ae_eq
      (h.ae_compensatedCount_eq_compensatedCountCfg hm hf hf₀ hbdd hA hT)
  have hbox_all_ae : ∀ᵐ ω ∂P, ∀ k n : ℕ, (𝒩 ω) (kabanovBox (𝒳 := 𝒳) (k : ℝ) n) < ⊤ := by
    refine ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun n ↦
      h.isPoissonRandomMeasure.ae_lt_top (measurableSet_kabanovBox _ _) ?_
    dsimp only [kabanovBox]; rw [Measure.prod_prod, Measure.prod_prod, measure_univ, one_mul]
    exact ENNReal.mul_lt_top ((Measure.restrict_apply_le _ _).trans_lt (by simp))
      ((Measure.restrict_apply_le _ _).trans_lt (by simp))
  have hae_all_t : ∀ᵐ ω ∂P, ∀ t : ℝ, 0 ≤ t → M t ω = compensatedCount Q m f N t A ω := by
    filter_upwards [h.ae_explosionTime_eq_top, h.ae_pointMeasure_eq_thinning_map,
      h.ae_hawkesIntensity_eq_hawkesIntensityCfg, hbox_all_ae] with ω hexp hfix hlam hbox_all t ht
    have : SFinite (N.pointMeasure ω) := ⟨⟨_, fun n ↦ by
      cases N.mark n ω <;> dsimp <;> first | infer_instance | split_ifs <;> infer_instance,
      N.pointMeasure_def ω⟩⟩
    rw [compensatedCount_def, MarkedPointProcess.count_def]
    exact compensatedCountCfg_eq_compensatedCount_of_sample (Q := Q) hm hf hf₀ hbdd hA
      (fun r _ ↦ N.pointMeasure_Ioc_prod_lt_top_of_explosionTime_eq_top r univ hexp)
      hfix hlam hbox_all ht
  have hc : ∀ᵐ ω ∂P, ∀ t ∈ Icc 0 T, ContinuousWithinAt (fun s ↦ M s ω) (Ici t) t := by
    filter_upwards [hae_all_t, h.ae_explosionTime_eq_top,
      h.ae_hawkesIntensity_eq_hawkesIntensityCfg] with ω hω hexp hlam t ht
    have hm_lam : Measurable (fun s ↦ hawkesIntensityOfMeasure m f (N.pointMeasure ω) s) := by
      rw [funext hlam]
      exact @Measurable.comp ℝ (Measure (ℝ × (𝒳 × ℝ)) × ℝ) ℝ inferInstance inferInstance
        inferInstance (fun p ↦ hawkesIntensityCfg m f p.1 p.2) (fun s ↦ (𝒩 ω, s))
        (measurable_hawkesIntensityCfg m hf hf₀) (measurable_const.prodMk measurable_id)
    refine (continuousWithinAt_compensatedCount hm hf hf₀ hbdd N A hexp hm_lam ht
      ).congr_of_eventuallyEq
      (Eventually.mono self_mem_nhdsWithin fun s hs ↦ hω s (ht.1.trans hs)) (hω t ht.1)
  have hcongr_sup : (fun ω ↦ sSup ((fun t ↦ (M t ω) ^ 2) '' Icc 0 T)) =ᵐ[P]
      fun ω ↦ sSup ((fun t ↦ (compensatedCount Q m f N t A ω) ^ 2) '' Icc 0 T) :=
    hae_all_t.mono fun ω hω ↦ congrArg sSup (Set.ext fun y ↦ by
      simp only [mem_image, mem_Icc]
      exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rwa [← hω t ht.1]⟩,
        fun ⟨t, ht, h⟩ ↦ ⟨t, ht, by rwa [hω t ht.1]⟩⟩)
  have hmart := h.martingale_compensatedCountCfg hm hf hf₀ hbdd hFi hFlt hA
  refine ⟨(integrable_sSup_Icc_sq hmart hT hMT hc).congr hcongr_sup, ?_⟩
  have heqT : ∫ ω, (M T ω) ^ 2 ∂P = ∫ ω, (compensatedCount Q m f N T A ω) ^ 2 ∂P :=
    integral_congr_ae ((h.ae_compensatedCount_eq_compensatedCountCfg hm hf hf₀ hbdd hA hT).symm.mono
      fun _ hω ↦ congrArg (· ^ 2) hω)
  rw [integral_congr_ae hcongr_sup.symm]
  exact (integral_sSup_Icc_sq_le_four_mul hmart hT hMT hc).trans (heqT ▸ mul_le_mul_of_nonneg_left
    (h.integral_sq_compensatedCount_le hm hf hf₀ hbdd hFi hFlt hA hT) (by norm_num))

/-- **Doob $L^2$ maximal bound** (`(3.31)`):
$\mathbb{E}[\sup_{t \in [0, T]} |M(t, A)|^2] \le 4 Q(A) m (1 + \|R\|_{L^1}) T$ for all $T \ge 0$. -/
theorem integral_sSup_Icc_sq_compensatedCount_le [IsProbabilityMeasure P]
    [IsProbabilityMeasure Q] [MeasurableSpace.CountablyGenerated 𝒳] (hm : 0 ≤ m)
    (hf : Measurable f) (hf₀ : ∀ t x, 0 ≤ f (t, x)) (hbdd : ∃ B, ∀ t x, f (t, x) ≤ B)
    (hFi : IntegrableOn (hawkesMeanKernel Q f) (Ici 0))
    (hFlt : ∫ t in Ici 0, hawkesMeanKernel Q f t < 1) (h : IsMarkedHawkesThinning P Q m f N 𝒩)
    {A : Set 𝒳} (hA : MeasurableSet A) {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω, sSup ((fun t ↦ (compensatedCount Q m f N t A ω) ^ 2) '' Icc 0 T) ∂P ≤
      4 * (Q.real A * m * (1 + ∫ r in Ici 0, hawkesResolvent Q f r) * T) :=
  (h.integrable_and_integral_sSup_Icc_sq_compensatedCount_le hm hf hf₀ hbdd hFi hFlt hA hT).2
end IsMarkedHawkesThinning
end HawkesMartingale
end Papers.arxiv_2510_24293
