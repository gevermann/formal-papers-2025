module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Bank, Gemma Sedrakjan, "How much
   should we care about what others know? Jump signals in optimal investment under relative
   performance concerns", arXiv:2503.16039, https://arxiv.org/abs/2503.16039. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_16039.MeanFieldEquilibriumFinite
public import Papers.arxiv_2503_16039.TwoTypeBenchmark

import Mathlib.Basic.Real.Basic

/-!
# Section 4.1–4.2 Two-Type Log-Normal Benchmark Equilibria

Section 4.1–4.2 case-study equilibrium corollaries (`main.tex` L1156–1290) of
arXiv:2503.16039v4 (Bank & Sedrakjan):

* Section 4.1 two-type log-normal model (`twoType_mfEquilibrium_exists`).
* Section 4.2 reference and alternative benchmark environments
  (`twoTypeBenchmarkRef_mfEquilibrium_exists`, `twoTypeBenchmarkAlt_mfEquilibrium_exists`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2503_16039
open scoped Papers.arxiv_2503_16039

/-! ### 3. Section 4.1–4.2 Two-Type Log-Normal Benchmark Equilibria -/

section TwoTypeEquilibriumCorollaries

scoped instance instIsProbabilityMeasureTwoTypeDistHalf :
    IsProbabilityMeasure (twoTypeDist 0.5) :=
  isProbabilityMeasure_twoTypeDist (by norm_num)

/-- Equilibrium existence for the Section 4.1 two-type log-normal model
(`main.tex` L1156–1265). -/
theorem twoType_mfEquilibrium_exists {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Bool → ℝ≥0 → Ω → ℝ}
    {N : Ω → Measure (ℝ≥0 × (ℝ × (ℝ × unitInterval)))}
    {lam : ℝ≥0} (hlam : 0 < lam)
    (hDrv : HasMeanFieldDrivers P ℱ B N (lam • twoTypeNuC.prod twoTypeNuI))
    (r kappa sigma0 kappaHat sigmaHat : ℝ) (hσ0 : 0 ≤ sigma0) (hσHat : 0 < sigmaHat)
    {pA : ℝ} (hpA : pA ∈ Set.Icc (0 : ℝ) 1)
    (x0 α θ ps ρ : Bool → ℝ) (hx0 : ∀ t, 0 < x0 t) (hα0 : ∀ t, 0 < α t) (hα1 : ∀ t, α t ≠ 1)
    (hθ0 : ∀ t, 0 ≤ θ t) (hθ1 : ∀ t, θ t ≤ 1)
    (hps : ∀ t, ps t ∈ Set.Ico (0 : ℝ) 1) (hρ : ∀ t, |ρ t| < 1)
    {aFin bFin : Bool → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1)
    (T_hor : ℝ≥0) :
    let hτ := twoType_isMeasurableTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ
      hx0 hα0 hα1 hθ0 hθ1
    let ν := lam • twoTypeNuC.prod twoTypeNuI
    let τ := twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1
    let barPhi := mfBarPhi (twoTypeDist pA) ν τ hτ.measurable_η hτ.measurable_ζ
      aFin bFin aInf bInf
    let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
    let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
    let mF0 : MeasurableSpace (Bool × Ω) :=
      (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
        (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
          (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
          (Set.prod_mono_right (Set.subset_univ _))) T_hor).comap (Prod.snd : Bool × Ω → Ω)
    ∃ π_star : Bool → ℝ → ℝ,
      @IsSignalDrivenMFEquilibrium Bool Ω (ℝ × (ℝ × unitInterval)) inferInstance mΩ inferInstance
        (twoTypeDist pA) (isProbabilityMeasure_twoTypeDist hpA) P mF0 ℱ (B false) (B true)
        hW hW0 N τ T_hor barPhi π_star := by
  have := isProbabilityMeasure_twoTypeDist hpA
  let hτ := twoType_isMeasurableTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ
    hx0 hα0 hα1 hθ0 hθ1
  have hnu_eq : twoTypeNu lam = lam • twoTypeNuC.prod twoTypeNuI := by
    ext A _; simp [twoTypeNu_def]
  have hadm : IsAdmissibleMFTypeDist (twoTypeDist pA) (lam • twoTypeNuC.prod twoTypeNuI)
      (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
      hτ.measurable_η hτ.measurable_ζ := by
    simpa only [← hnu_eq] using twoType_isAdmissibleMFTypeDist hlam hpA hσHat hps hρ
  have hne_all (t : Bool) (z : ℝ) :
      (mfBarPhi (twoTypeDist pA) (lam • twoTypeNuC.prod twoTypeNuI)
        (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
        hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf t z).Nonempty := by
    refine ⟨0, ?_⟩
    have hO : ((1 : ℝ) : EReal) ≤ mfEtaOver (lam • twoTypeNuC.prod twoTypeNuI)
        (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
        hτ.measurable_η hτ.measurable_ζ t z := by
      simp only [← hnu_eq, twoType_mfEtaOver_eq_top hlam hσHat hps hρ t z, le_top]
    have hU : mfEtaUnder (lam • twoTypeNuC.prod twoTypeNuI)
        (twoTypeParam r kappa sigma0 kappaHat sigmaHat hσ0 x0 α θ ps ρ hx0 hα0 hα1 hθ0 hθ1)
        hτ.measurable_η hτ.measurable_ζ t z ≤ ((-1 : ℝ) : EReal) := by
      simp only [← hnu_eq, twoType_mfEtaUnder_eq_neg_one hlam hσHat hps hρ t z]
      norm_num
    exact zero_mem_mfBarPhi_of_c0 haFin hbFin haInf hbInf one_pos hO hU
  exact mfEquilibrium_exists_of_hasFiniteMeasureSupport (hasFiniteMeasureSupport_twoTypeDist pA)
    hlam hDrv hτ hadm .of_discrete .of_discrete haFin hbFin haInf hbInf hne_all T_hor

private lemma hne_all_of_twoTypeDist_half_admissible (𝕋' : Measure Bool)
    {τ : Bool → InvestorType (ℝ × (ℝ × unitInterval))} (hτ : IsMeasurableTypeParam τ)
    (hadm : IsAdmissibleMFTypeDist (twoTypeDist 0.5) ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI)
      τ hτ.measurable_η hτ.measurable_ζ)
    {aFin bFin : Bool → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) (t : Bool) (z : ℝ) :
    have : IsFiniteMeasure ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) :=
      ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
    (mfBarPhi 𝕋' ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) τ
      hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf t z).Nonempty := by
  have : IsFiniteMeasure ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  obtain ⟨c₀, hc₀_pos, hae⟩ := ((isAdmissibleMFTypeDist_iff _ _ _ _ _).mp hadm).2.2.2.2.1
  have ht_pos : 0 < (twoTypeDist 0.5) {t} := by
    rw [twoTypeDist_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    cases t <;> simp <;> norm_num
  have htz : (c₀ : EReal) ≤ mfEtaOver ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) τ
      hτ.measurable_η hτ.measurable_ζ t z ∧
      mfEtaUnder ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) τ
        hτ.measurable_η hτ.measurable_ζ t z ≤ ((-c₀ : ℝ) : EReal) := by
    by_contra hnot
    refine ht_pos.ne' (measure_mono_null (fun s hs ↦ ?_) (ae_iff.mp hae))
    simp only [Set.mem_singleton_iff] at hs; subst hs
    exact fun hall ↦ hnot (hall z)
  exact ⟨0, zero_mem_mfBarPhi_of_c0 haFin hbFin haInf hbInf hc₀_pos htz.1 htz.2⟩

/-- Concrete signal-driven mean-field equilibrium existence for the Section 4.2 reference
environment `\mathtt{T}^{\mathrm{ref}}` (`main.tex` L1274–1278, `T = 1`, `λ = 10`, `p^A = 0.5`,
`θ^A = θ^B = 1.0`, `α^A = α^B = 2.0`). -/
theorem twoTypeBenchmarkRef_mfEquilibrium_exists {aFin bFin : Bool → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Bool → ℝ≥0 → Ω → ℝ)
      (N : Ω → Measure (ℝ≥0 × (ℝ × (ℝ × unitInterval))))
      (hDrv : HasMeanFieldDrivers P ℱ B N ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI))
      (π_star : Bool → ℝ → ℝ),
      let ν := (10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI
      let hτ := twoTypeBenchmarkRef_isMeasurableTypeParam
      let barPhi := mfBarPhi (twoTypeDist 0.5) ν twoTypeBenchmarkRefParam
        hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
      IsSignalDrivenMFEquilibrium (twoTypeDist 0.5) P
        ((mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
          (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
            (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
            (Set.prod_mono_right (Set.subset_univ _))) 1).comap (Prod.snd : Bool × Ω → Ω))
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false)
        (hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true)
        N twoTypeBenchmarkRefParam 1 barPhi π_star := by
  have : IsFiniteMeasure ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  have : SigmaFinite ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) := inferInstance
  obtain ⟨Ω, mΩ, P, ℱ, B, N, hDrv⟩ :=
    exists_hasMeanFieldDrivers ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI)
  have hnu_eq : twoTypeNu 10 = (10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI := by
    ext A _; simp [twoTypeNu_def]
  have hadm : IsAdmissibleMFTypeDist (twoTypeDist 0.5) ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI)
      twoTypeBenchmarkRefParam twoTypeBenchmarkRef_isMeasurableTypeParam.measurable_η
      twoTypeBenchmarkRef_isMeasurableTypeParam.measurable_ζ := by
    simpa only [← hnu_eq] using twoTypeBenchmarkRef_isAdmissibleMFTypeDist
  obtain ⟨π_star, hπ⟩ := mfEquilibrium_exists_of_hasFiniteMeasureSupport
    (hasFiniteMeasureSupport_twoTypeDist 0.5) (by norm_num : (0 : ℝ≥0) < 10) hDrv
    twoTypeBenchmarkRef_isMeasurableTypeParam hadm .of_discrete .of_discrete
    haFin hbFin haInf hbInf
    (hne_all_of_twoTypeDist_half_admissible (twoTypeDist 0.5)
      twoTypeBenchmarkRef_isMeasurableTypeParam hadm haFin hbFin haInf hbInf) 1
  exact ⟨Ω, mΩ, P, ℱ, B, N, hDrv, π_star, hπ⟩

/-- Concrete signal-driven mean-field equilibrium existence for the Section 4.2 alternative
environment `\mathtt{T}^{\mathrm{alt}}` (`main.tex` L1280–1284, `T = 1`, `λ = 10`,
`p^B = pB ∈ [0, 1]`, `p^A = 1 - pB`, Type `A` fixed at `(1, 0.5, 0.5, 1.0, 2.0)` and Type `B`
varying `(p_s^B, ρ^B, θ^B)`). -/
theorem twoTypeBenchmarkAlt_mfEquilibrium_exists {pB psB ρB θB : ℝ}
    (hpB : pB ∈ Set.Icc (0 : ℝ) 1) (hpsB : psB ∈ Set.Ico (0 : ℝ) 1) (hρB : |ρB| < 1)
    (hθB0 : 0 ≤ θB) (hθB1 : θB ≤ 1)
    {aFin bFin : Bool → ℝ} {aInf bInf : ℝ}
    (haFin : ∀ t, 0 < aFin t ∧ aFin t ≤ 1) (hbFin : ∀ t, 0 < bFin t ∧ bFin t ≤ 1)
    (haInf : 0 < aInf ∧ aInf ≤ 1) (hbInf : 0 < bInf ∧ bInf ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (ℱ : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : Bool → ℝ≥0 → Ω → ℝ)
      (N : Ω → Measure (ℝ≥0 × (ℝ × (ℝ × unitInterval))))
      (hDrv : HasMeanFieldDrivers P ℱ B N ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI))
      (π_star : Bool → ℝ → ℝ),
      let ν := (10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI
      let hτ := twoTypeBenchmarkAlt_isMeasurableTypeParam psB ρB θB hθB0 hθB1
      let barPhi := mfBarPhi (twoTypeDist (1 - pB)) ν
        (twoTypeBenchmarkAltParam psB ρB θB hθB0 hθB1)
        hτ.measurable_η hτ.measurable_ζ aFin bFin aInf bInf
      let hW := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal false
      let hW0 := hDrv.isFilteredIndepPreBrownian.coord_isFilteredPreBrownianReal true
      let mF0 : MeasurableSpace (Bool × Ω) :=
        (mfCommonFiltration P (B true) N (hDrv.isFilteredIndepPreBrownian.2.2.1 true)
          (fun s A hA ↦ hDrv.measurable_N_Ioc s (Set.Ioc 0 s ×ˢ (A ×ˢ Set.univ))
            (measurableSet_Ioc.prod (hA.prod MeasurableSet.univ))
            (Set.prod_mono_right (Set.subset_univ _))) 1).comap (Prod.snd : Bool × Ω → Ω)
      let _ := isProbabilityMeasure_twoTypeDist ⟨sub_nonneg.mpr hpB.2, by linarith [hpB.1]⟩
      IsSignalDrivenMFEquilibrium (twoTypeDist (1 - pB)) P mF0 hW hW0 N
        (twoTypeBenchmarkAltParam psB ρB θB hθB0 hθB1) 1 barPhi π_star := by
  have := isProbabilityMeasure_twoTypeDist ⟨sub_nonneg.mpr hpB.2, by linarith [hpB.1]⟩
  have : IsFiniteMeasure ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) :=
    ⟨by rw [smul_apply]; exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top _ _)⟩
  have : SigmaFinite ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI) := inferInstance
  obtain ⟨Ω, mΩ, P, ℱ, B, N, hDrv⟩ :=
    exists_hasMeanFieldDrivers ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI)
  have hnu_eq : twoTypeNu 10 = (10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI := by
    ext A _; simp [twoTypeNu_def]
  let hτ := twoTypeBenchmarkAlt_isMeasurableTypeParam psB ρB θB hθB0 hθB1
  have hadm : IsAdmissibleMFTypeDist (twoTypeDist (1 - pB))
      ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI)
      (twoTypeBenchmarkAltParam psB ρB θB hθB0 hθB1) hτ.measurable_η hτ.measurable_ζ := by
    simpa only [← hnu_eq] using
      twoTypeBenchmarkAlt_isAdmissibleMFTypeDist hpB hpsB hρB hθB0 hθB1
  have hadm_half : IsAdmissibleMFTypeDist (twoTypeDist 0.5)
      ((10 : ℝ≥0) • twoTypeNuC.prod twoTypeNuI)
      (twoTypeBenchmarkAltParam psB ρB θB hθB0 hθB1) hτ.measurable_η hτ.measurable_ζ := by
    simpa only [← hnu_eq, show (1 - 0.5 : ℝ) = 0.5 by norm_num] using
      twoTypeBenchmarkAlt_isAdmissibleMFTypeDist (pB := 0.5) (by norm_num) hpsB hρB hθB0 hθB1
  obtain ⟨π_star, hπ⟩ := mfEquilibrium_exists_of_hasFiniteMeasureSupport
    (hasFiniteMeasureSupport_twoTypeDist (1 - pB)) (by norm_num : (0 : ℝ≥0) < 10) hDrv
    hτ hadm .of_discrete .of_discrete haFin hbFin haInf hbInf
    (hne_all_of_twoTypeDist_half_admissible (twoTypeDist (1 - pB)) hτ hadm_half
      haFin hbFin haInf hbInf) 1
  exact ⟨Ω, mΩ, P, ℱ, B, N, hDrv, π_star, hπ⟩

end TwoTypeEquilibriumCorollaries

end Papers.arxiv_2503_16039

end
