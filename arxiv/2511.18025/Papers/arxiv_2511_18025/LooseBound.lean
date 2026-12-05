module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifan Luo, Meng Zhang, Jin Xu, Junting
   Chen, Jianwei Huang, "Correlated-Sequence Differential Privacy", arXiv:2511.18025 (v1),
   https://arxiv.org/abs/2511.18025, DOI: https://doi.org/10.1109/ICCCN65249.2025.11133721.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.DifferentialPrivacy.TotalVariationAmplification
public import Papers.arxiv_2511_18025.Preliminaries
public import Papers.arxiv_2511_18025.CSDP
public import Papers.arxiv_2511_18025.CSDPGeneralization
public import Papers.arxiv_2511_18025.KSensitivity
public import Papers.arxiv_2511_18025.CorrelationDegree

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Loose Privacy-Leakage Bound for CSDP (Theorem 1, Appendix B, and Errata)

This module formalizes the repaired loose privacy-leakage bound (Theorem 1, `thm:loose`, and
Appendix B) of Luo, Zhang, Xu, Chen, and Huang, *Correlated-Sequence Differential Privacy*
(`arXiv:2511.18025v1`), under standard Lean axioms, building on `KSensitivity` and
`CorrelationDegree`:

- `franMechanism_loose_csdpAt`: if $\Lambda$ has correlation degree $k$ with neighbourhood map
  `nbr`, $0 < s_1(f) \le \Delta$, $\varepsilon_C > 0$, and $\Delta_k(\Lambda, A_t) \le \Delta_k$,
  then FRAN satisfies $(\ln(1 + \Delta_k(e^{d_\le(k)\varepsilon_C} - 1)), \Lambda)$-CSDP at
  time slot $t$.
- `franMechanism_loose_csdpAt_monotone`: monotonicity of the bound in $\Delta_k$, $d_\le(k)$, and
  $\varepsilon_C$.
- `franMechanism_stale_isCSDPAt_zero`: exact $0$-CSDP in the completely stale regime
  $\Delta_k(\Lambda, A_t) = 0$.
- `theorem1_loose_bound_counterexample`: refutes the literal linear bound
  $d(k)\,\Delta_k\,\varepsilon_C$ for every $\delta \in (0, 1)$ and $\varepsilon_C > 0$.
- `theorem1_nonmonotone_xor_counterexample`: refutes both $d(k)\,\Delta_k\,\varepsilon_C$ and
  $\ln(1 + \Delta_k(e^{d(k)\varepsilon_C} - 1))$ on `xorQuery` when $d(k)$ is not replaced by
  the monotone $k$-sensitivity $d_\le(k)$.
-/

public section

namespace Papers.arxiv_2511_18025

open MeasureTheory ProbabilityTheory InformationTheory PaperLib.InformationTheory
open scoped BigOperators ENNReal

section LooseBound

private lemma pmf_apply_eq_one_of_subsingleton {α : Type*} [Subsingleton α] (p : PMF α)
    (a : α) : p a = 1 := by
  have ht := p.tsum_coe
  rwa [tsum_eq_single a (fun b hb ↦ absurd (Subsingleton.elim b a) hb)] at ht

private lemma bind_splitSubsetEquiv {𝒳 Y : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] [MeasurableSpace Y] {s : ℕ} (K : Finset (Fin s))
    (P : PMF (Fin s → 𝒳)) (μ : PMF ((i : K) → 𝒳))
    (ρ : PMF ((i : {j : Fin s // j ∉ K}) → 𝒳))
    (hfac : ∀ z_K z_c, (P.map (splitSubsetEquiv K)) (z_K, z_c) = μ z_K * ρ z_c)
    (M : (Fin s → 𝒳) → Measure Y) :
    P.toMeasure.bind M =
      ρ.toMeasure.bind fun w ↦ μ.toMeasure.bind fun z ↦
        M ((splitSubsetEquiv K).symm (z, w)) := by
  classical
  let _ := Fintype.ofFinite 𝒳
  let e := splitSubsetEquiv (𝒳 := 𝒳) K
  have he_m : Measurable e := measurable_of_countable e
  have hes_m : Measurable e.symm := measurable_of_countable e.symm
  have hMm : Measurable M := measurable_of_countable M
  have hP_map : (P.map e).toMeasure = μ.toMeasure.prod ρ.toMeasure := by
    refine Measure.ext fun E hE ↦ ?_
    rw [PMF.toMeasure_apply_fintype, Measure.prod_apply hE]
    have hlin : (∫⁻ z_K, ρ.toMeasure (Prod.mk z_K ⁻¹' E) ∂μ.toMeasure) =
        ∑ z_K, μ z_K * ∑ z_c, if (z_K, z_c) ∈ E then ρ z_c else 0 := by
      rw [lintegral_fintype]
      refine Finset.sum_congr rfl fun z_K _ ↦ ?_
      rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        PMF.toMeasure_apply_fintype, mul_comm]
      congr 1
    rw [hlin, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z_K _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z_c _ ↦ ?_
    by_cases hmem : (z_K, z_c) ∈ E
    · simp only [Set.indicator_of_mem hmem, hmem, ↓reduceIte]
      exact hfac z_K z_c
    · simp only [Set.indicator_of_notMem hmem, hmem, ↓reduceIte, mul_zero]
  have hP_eq : P.toMeasure = (μ.toMeasure.prod ρ.toMeasure).map e.symm := by
    rw [← hP_map, ← PMF.toMeasure_map e P he_m, Measure.map_map hes_m he_m]
    have hid : (e.symm ∘ e : (Fin s → 𝒳) → (Fin s → 𝒳)) = id := funext fun z ↦ e.left_inv z
    rw [hid, Measure.map_id]
  rw [hP_eq, Measure.bind_map hes_m.aemeasurable hMm.aemeasurable]
  let K' : ((i : K) → 𝒳) × ((i : {j : Fin s // j ∉ K}) → 𝒳) → Measure Y := fun p ↦ M (e.symm p)
  have hK'm : Measurable K' := hMm.comp hes_m
  have hFm : Measurable fun w ↦ μ.toMeasure.bind fun z ↦ K' (z, w) := by
    rw [Measure.measurable_measure]
    intro E hE
    have hfun : (fun w ↦ (μ.toMeasure.bind fun z ↦ K' (z, w)) E) =
        fun w ↦ ∫⁻ z, K' (z, w) E ∂μ.toMeasure := by
      ext w
      exact Measure.bind_apply hE (hK'm.comp (measurable_id.prodMk measurable_const)).aemeasurable
    rw [hfun]
    exact Measurable.lintegral_prod_left (f := fun z w ↦ K' (z, w) E)
      ((Measure.measurable_coe hE).comp hK'm)
  refine Measure.ext fun E hE ↦ ?_
  rw [Measure.bind_apply hE hK'm.aemeasurable, Measure.bind_apply hE hFm.aemeasurable,
    lintegral_prod_symm' (μ := μ.toMeasure) (ν := ρ.toMeasure) (fun p ↦ K' p E)
      ((Measure.measurable_coe hE).comp hK'm)]
  refine lintegral_congr fun w ↦ ?_
  exact (Measure.bind_apply hE
    (hK'm.comp (measurable_id.prodMk measurable_const)).aemeasurable).symm

/-- **Repaired Theorem 1 (Loose privacy-leakage bound)**: if $\Lambda$ has correlation degree
`k` with neighbourhood map `nbr`, `0 < exactSliceSensitivity 1 f ≤ Δ`, `0 < ε_C`, and
`familyAgedCorrDist Λ t A hA nbr ≤ Δ_k`, then FRAN satisfies
$(\ln(1 + \Delta_k(e^{d_\le(k)\varepsilon_C} - 1)), \Lambda)$-CSDP at time slot $t$. -/
theorem franMechanism_loose_csdpAt {𝒳 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C Δ_k : ℝ} (hs1 : 0 < exactSliceSensitivity 1 f)
    (hΔ : exactSliceSensitivity 1 f ≤ Δ) (hε : 0 < ε_C)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (k : ℕ) (nbr : Fin s → Finset (Fin s))
    (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hDeg : HasCorrelationDegree Λ t A hA k nbr)
    (hTV : familyAgedCorrDist Λ t A hA nbr ≤ Δ_k) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA)
      (Real.log (1 + Δ_k * (Real.exp (monotoneKSensitivity k f * ε_C) - 1))) Λ := by
  classical
  let _ := Classical.decEq 𝒳
  let _ := Fintype.ofFinite 𝒳
  have hΔ_pos : 0 < Δ := hs1.trans_le hΔ
  have hb_pos : 0 < Δ / ε_C := div_pos hΔ_pos hε
  have hα_nn : 0 ≤ monotoneKSensitivity k f * ε_C :=
    mul_nonneg (monotoneKSensitivity_nonneg k f) hε.le
  rw [isCSDPAt_iff]
  intro π hπ x_t x'_t hHam hx hx'
  rw [franMechanism_condOutput_eq_condAgedPMF, franMechanism_condOutput_eq_condAgedPMF]
  obtain ⟨i₀, _, hOutside⟩ := (hammingDistOne_iff x_t x'_t).mp hHam
  obtain ⟨hNbr, hDegπ⟩ := (hasCorrelationDegree_iff _ _ _ _ _ _).mp hDeg
  obtain ⟨hFac, hCompl⟩ := hDegπ π hπ i₀
  let K := nbr i₀
  have hKcard : K.card ≤ k := (hNbr i₀).2
  let ρ := (condAgedPMF π t A hA x_t hx).map
    (fun z (i : {j : Fin s // j ∉ K}) ↦ z i.1)
  let μ_K := condSubsetAgedPMF π t A hA K (fun i ↦ x_t i.1)
    (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t K hx)
  let μ'_K := condSubsetAgedPMF π t A hA K (fun i ↦ x'_t i.1)
    (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t K hx')
  have hComplEq := hCompl x_t x'_t hx hx' hOutside
  rw [bind_splitSubsetEquiv K (condAgedPMF π t A hA x_t hx) μ_K ρ (hFac x_t hx),
    bind_splitSubsetEquiv K (condAgedPMF π t A hA x'_t hx') μ'_K ρ
      (fun z_K z_c ↦ by
        have h := hFac x'_t hx' z_K z_c
        dsimp only [ρ]
        rwa [← hComplEq] at h)]
  let P : ((i : {j : Fin s // j ∉ K}) → 𝒳) → Measure (Fin d → ℝ) := fun w ↦
    μ_K.toMeasure.bind fun z ↦ laplaceMechanism f Δ ε_C ((splitSubsetEquiv K).symm (z, w))
  let Q : ((i : {j : Fin s // j ∉ K}) → 𝒳) → Measure (Fin d → ℝ) := fun w ↦
    μ'_K.toMeasure.bind fun z ↦ laplaceMechanism f Δ ε_C ((splitSubsetEquiv K).symm (z, w))
  have hPm : AEMeasurable P ρ.toMeasure := (measurable_of_countable P).aemeasurable
  have hQm : AEMeasurable Q ρ.toMeasure := (measurable_of_countable Q).aemeasurable
  have hLapProb : ∀ z, IsProbabilityMeasure (laplaceMechanism f Δ ε_C z) := fun z ↦
    isProbabilityMeasure_laplaceMechanism f hΔ_pos hε z
  have hPprob : ∀ᵐ w ∂ρ.toMeasure, IsProbabilityMeasure (P w) := ae_of_all _ fun w ↦
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (ae_of_all _ fun _ ↦ hLapProb _)
  have hQprob : ∀ᵐ w ∂ρ.toMeasure, IsProbabilityMeasure (Q w) := ae_of_all _ fun w ↦
    isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
      (ae_of_all _ fun _ ↦ hLapProb _)
  refine IsApproxIndistinguishable.bind_of_isProbabilityMeasure hPm hQm hPprob hQprob
    (ae_of_all _ fun w ↦ ?_)
  have hTV_le : probTvDist μ_K.toMeasure μ'_K.toMeasure ≤ Δ_k :=
    (probTvDist_le_familyAgedCorrDist hπ t A hA nbr i₀ _ _ _ _).trans hTV
  refine IsApproxIndistinguishable.bind_of_probTvDist_le (measurable_of_countable _)
    (fun _ ↦ hLapProb _) hα_nn hTV_le fun z z' ↦ ?_
  let u := (splitSubsetEquiv K).symm (z, w)
  let u' := (splitSubsetEquiv K).symm (z', w)
  have hHam_u : hammingDist u u' ≤ k := by
    refine le_trans (Finset.card_le_card fun j hj ↦ ?_) hKcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hjK
    exact hj (by simp [u, u', hjK])
  have hl1 : l1DistVec (f u) (f u') ≤ monotoneKSensitivity k f * Δ :=
    l1DistVec_le_monotoneKSensitivity_mul f hs1 hΔ hHam_u
  have hle : (∑ j : Fin d, |f u j - f u' j|) / (Δ / ε_C) ≤ monotoneKSensitivity k f * ε_C := by
    rw [div_le_iff₀ hb_pos]
    calc
      ∑ j : Fin d, |f u j - f u' j| = l1DistVec (f u) (f u') := (l1DistVec_apply (f u) (f u')).symm
      _ ≤ monotoneKSensitivity k f * Δ := hl1
      _ = (monotoneKSensitivity k f * ε_C) * (Δ / ε_C) := by field_simp [hε.ne']
  rw [laplaceMechanism_apply, laplaceMechanism_apply]
  exact (isApproxIndistinguishable_laplacePiMeasure hb_pos (f u) (f u')).mono hle le_rfl

/-- Monotonicity of the repaired loose privacy leakage bound in `Δ_k`, `monotoneKSensitivity`,
and `ε_C`. -/
theorem franMechanism_loose_csdpAt_monotone {𝒳 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C Δ_k₁ Δ_k₂ d_k₂ ε₂ : ℝ} (hs1 : 0 < exactSliceSensitivity 1 f)
    (hΔ : exactSliceSensitivity 1 f ≤ Δ) (hε : 0 < ε_C)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (k : ℕ) (nbr : Fin s → Finset (Fin s))
    (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hDeg : HasCorrelationDegree Λ t A hA k nbr)
    (hTV : familyAgedCorrDist Λ t A hA nbr ≤ Δ_k₁)
    (hΔ_le : Δ_k₁ ≤ Δ_k₂) (hd_le : monotoneKSensitivity k f ≤ d_k₂) (hε_le : ε_C ≤ ε₂) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA)
      (Real.log (1 + Δ_k₂ * (Real.exp (d_k₂ * ε₂) - 1))) Λ := by
  have hΔ₁_nn : 0 ≤ Δ_k₁ := (familyAgedCorrDist_nonneg Λ t A hA nbr).trans hTV
  have hd₁_nn : 0 ≤ monotoneKSensitivity k f := monotoneKSensitivity_nonneg k f
  have hprod : monotoneKSensitivity k f * ε_C ≤ d_k₂ * ε₂ :=
    mul_le_mul hd_le hε_le hε.le (hd₁_nn.trans hd_le)
  have hexp1 : 0 ≤ Real.exp (monotoneKSensitivity k f * ε_C) - 1 :=
    sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hd₁_nn hε.le))
  have hexp_le : Real.exp (monotoneKSensitivity k f * ε_C) - 1 ≤ Real.exp (d_k₂ * ε₂) - 1 :=
    sub_le_sub_right (Real.exp_le_exp.mpr hprod) 1
  have hpos1 : 0 < 1 + Δ_k₁ * (Real.exp (monotoneKSensitivity k f * ε_C) - 1) := by nlinarith
  have harg : 1 + Δ_k₁ * (Real.exp (monotoneKSensitivity k f * ε_C) - 1) ≤
      1 + Δ_k₂ * (Real.exp (d_k₂ * ε₂) - 1) := by
    have hmul : Δ_k₁ * (Real.exp (monotoneKSensitivity k f * ε_C) - 1) ≤
        Δ_k₂ * (Real.exp (d_k₂ * ε₂) - 1) :=
      mul_le_mul hΔ_le hexp_le hexp1 (hΔ₁_nn.trans hΔ_le)
    linarith
  exact (franMechanism_loose_csdpAt f hs1 hΔ hε t A hA k nbr Λ hDeg hTV).mono
    (Real.log_le_log hpos1 harg)

/-- Completely stale-data regime ($\Delta_k(\Lambda, A_t) = 0$): FRAN satisfies `0`-CSDP at
slot $t$ for every $\Delta > 0$ and $\varepsilon_C > 0$. -/
theorem franMechanism_stale_isCSDPAt_zero {𝒳 : Type*} [Finite 𝒳] [MeasurableSpace 𝒳]
    [MeasurableSingletonClass 𝒳] {s T d : ℕ} (f : (Fin s → 𝒳) → (Fin d → ℝ))
    {Δ ε_C : ℝ} (hΔ : 0 < Δ) (hε : 0 < ε_C)
    (t : Fin T) (A : Fin s → ℕ) (hA : ∀ i, A i ≤ t.1)
    (k : ℕ) (nbr : Fin s → Finset (Fin s))
    (Λ : Set (PMF (Fin T → Fin s → 𝒳)))
    (hDeg : HasCorrelationDegree Λ t A hA k nbr)
    (hZero : familyAgedCorrDist Λ t A hA nbr = 0) :
    IsCSDPAt t (franMechanism f Δ ε_C t A hA) 0 Λ := by
  classical
  let _ := Fintype.ofFinite 𝒳
  rw [isCSDPAt_iff]
  intro π hπ x_t x'_t hHam hx hx'
  rw [franMechanism_condOutput_eq_condAgedPMF, franMechanism_condOutput_eq_condAgedPMF]
  obtain ⟨i₀, _, hOutside⟩ := (hammingDistOne_iff x_t x'_t).mp hHam
  obtain ⟨_, hDegπ⟩ := (hasCorrelationDegree_iff _ _ _ _ _ _).mp hDeg
  obtain ⟨hFac, hCompl⟩ := hDegπ π hπ i₀
  let K := nbr i₀
  let ρ := (condAgedPMF π t A hA x_t hx).map
    (fun z (i : {j : Fin s // j ∉ K}) ↦ z i.1)
  let μ_K := condSubsetAgedPMF π t A hA K (fun i ↦ x_t i.1)
    (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t K hx)
  let μ'_K := condSubsetAgedPMF π t A hA K (fun i ↦ x'_t i.1)
    (subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π t K hx')
  have hComplEq := hCompl x_t x'_t hx hx' hOutside
  rw [bind_splitSubsetEquiv K (condAgedPMF π t A hA x_t hx) μ_K ρ (hFac x_t hx),
    bind_splitSubsetEquiv K (condAgedPMF π t A hA x'_t hx') μ'_K ρ
      (fun z_K z_c ↦ by
        have h := hFac x'_t hx' z_K z_c
        dsimp only [ρ]
        rwa [← hComplEq] at h)]
  let P : ((i : {j : Fin s // j ∉ K}) → 𝒳) → Measure (Fin d → ℝ) := fun w ↦
    μ_K.toMeasure.bind fun z ↦ laplaceMechanism f Δ ε_C ((splitSubsetEquiv K).symm (z, w))
  let Q : ((i : {j : Fin s // j ∉ K}) → 𝒳) → Measure (Fin d → ℝ) := fun w ↦
    μ'_K.toMeasure.bind fun z ↦ laplaceMechanism f Δ ε_C ((splitSubsetEquiv K).symm (z, w))
  have hTV0 : probTvDist μ_K.toMeasure μ'_K.toMeasure = 0 :=
    le_antisymm ((probTvDist_le_familyAgedCorrDist hπ t A hA nbr i₀ _ _ _ _).trans_eq hZero)
      (probTvDist_nonneg _ _)
  have hPQ : ∀ w, P w = Q w := fun w ↦ by
    exact (IsApproxIndistinguishable.bind_of_probTvDist_zero (K := fun z ↦
      laplaceMechanism f Δ ε_C ((splitSubsetEquiv K).symm (z, w)))
      (measurable_of_countable _)
      (fun _ ↦ isProbabilityMeasure_laplaceMechanism f hΔ hε _) hTV0).eq_of_zero_zero
  have hBindEq : ρ.toMeasure.bind P = ρ.toMeasure.bind Q :=
    congrArg (ρ.toMeasure.bind) (funext hPQ)
  rw [hBindEq]
  have _ : IsProbabilityMeasure (ρ.toMeasure.bind Q) :=
    isProbabilityMeasure_bind (measurable_of_countable Q).aemeasurable
      (ae_of_all _ fun w ↦ isProbabilityMeasure_bind (measurable_of_countable _).aemeasurable
        (ae_of_all _ fun _ ↦ isProbabilityMeasure_laplaceMechanism f hΔ hε _))
  exact isApproxIndistinguishable_zero_zero_refl _

/-- **Counterexample to literal Theorem 1 (`thm:loose`)**: for every $\delta \in (0, 1)$ and
$\varepsilon_C > 0$, there is a correlation family $\{\pi\}$ of degree $k = 1$ with aged
correlation distance $\delta$ and $1$-sensitivity $d(1) = 1$ such that FRAN achieves the tight
log-exp leakage $\ln(1 + \delta(e^{\varepsilon_C} - 1))$ yet violates the linear bound
$1 \cdot \delta \cdot \varepsilon_C$. -/
theorem theorem1_loose_bound_counterexample {δ ε_C : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hε : 0 < ε_C) :
    let f : (Fin 1 → Bool) → (Fin 1 → ℝ) := fun x _ ↦ if x 0 then 1 else 0
    let A : Fin 1 → ℕ := fun _ ↦ 1
    let hA : ∀ i : Fin 1, A i ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    let nbr : Fin 1 → Finset (Fin 1) := fun _ ↦ Finset.univ
    ∃ π : PMF (Fin 2 → Fin 1 → Bool),
      HasCorrelationDegree {π} 1 A hA 1 nbr ∧
      exactSliceSensitivity 1 f = 1 ∧
      kSensitivity 1 f = 1 ∧
      agedCorrDist π 1 A hA nbr = δ ∧
      IsCSDPAt 1 (franMechanism f 1 ε_C 1 A hA)
        (Real.log (1 + δ * (Real.exp ε_C - 1))) {π} ∧
      ¬ IsCSDPAt 1 (franMechanism f 1 ε_C 1 A hA) (1 * δ * ε_C) {π} := by
  intro f A hA nbr
  let p : (Fin 2 → Fin 1 → Bool) → ℝ≥0∞ := fun X ↦
    if X 1 0 then
      (if X 0 0 then 2⁻¹ * ENNReal.ofReal δ else 2⁻¹ * ENNReal.ofReal (1 - δ))
    else
      (if X 0 0 then 0 else 2⁻¹)
  let e : (Fin 2 → Fin 1 → Bool) ≃ Bool × Bool :=
    ⟨fun X ↦ (X 0 0, X 1 0),
     fun b u _ ↦ if u = 0 then b.1 else b.2,
     fun X ↦ by ext u i; fin_cases u <;> fin_cases i <;> rfl,
     fun b ↦ by ext <;> rfl⟩
  have hp_sum : ∑ X : Fin 2 → Fin 1 → Bool, p X = 1 := by
    have hsum : (∑ X : Fin 2 → Fin 1 → Bool, p X) = ∑ b : Bool × Bool, p (e.symm b) :=
      Fintype.sum_equiv e p (fun b ↦ p (e.symm b)) fun X ↦ by rw [e.symm_apply_apply]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, p, e, Equiv.coe_fn_symm_mk]
    norm_num
    rw [← add_assoc, ← mul_add, ← ENNReal.ofReal_add hδ₀.le (sub_nonneg.mpr hδ₁.le),
      add_sub_cancel, ENNReal.ofReal_one, mul_one, ENNReal.inv_two_add_inv_two]
  let π : PMF (Fin 2 → Fin 1 → Bool) := PMF.ofFintype p hp_sum
  have hf_sum : f = sumQuery 1 := by
    ext x j
    fin_cases j
    rw [sumQuery_apply, Fin.sum_univ_one]
  have hs1 : exactSliceSensitivity 1 f = 1 := by
    rw [hf_sum, sumQuery_exactSliceSensitivity le_rfl, Nat.cast_one]
  have hdk1 : kSensitivity 1 f = 1 := by
    rw [kSensitivity_apply, hs1, div_one]
  have hmk1 : monotoneKSensitivity 1 f = 1 := by
    rw [monotoneKSensitivity_apply, boundedSliceSensitivity_one_eq_exactSliceSensitivity_one, hs1,
      div_one]
  let x_t : Fin 1 → Bool := fun _ ↦ true
  let x_f : Fin 1 → Bool := fun _ ↦ false
  have hx_t_val : sliceMarginal π 1 x_t = 2⁻¹ := by
    rw [sliceMarginal_apply_sum]
    have hsum := Fintype.sum_equiv e
      (fun X ↦ {Y : Fin 2 → Fin 1 → Bool | Y 1 = x_t}.indicator π X)
      (fun b ↦ if b.2 = true then p (e.symm b) else 0) fun X ↦ by
      by_cases hX : X 1 = x_t
      · have hb : (e X).2 = true := congrFun hX 0
        rw [Set.indicator_of_mem hX, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]; rfl
      · have hb : (e X).2 ≠ true := fun h ↦ hX (funext fun i ↦ by fin_cases i; exact h)
        rw [Set.indicator_of_notMem hX, ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, p, e, Equiv.coe_fn_symm_mk]
    norm_num
    rw [← mul_add, ← ENNReal.ofReal_add hδ₀.le (sub_nonneg.mpr hδ₁.le)]
    simp
  have hx_f_val : sliceMarginal π 1 x_f = 2⁻¹ := by
    rw [sliceMarginal_apply_sum]
    have hsum := Fintype.sum_equiv e
      (fun X ↦ {Y : Fin 2 → Fin 1 → Bool | Y 1 = x_f}.indicator π X)
      (fun b ↦ if b.2 = false then p (e.symm b) else 0) fun X ↦ by
      by_cases hX : X 1 = x_f
      · have hb : (e X).2 = false := congrFun hX 0
        rw [Set.indicator_of_mem hX, ite_eq_left_iff.mpr (fun h ↦ absurd hb h)]; rfl
      · have hb : (e X).2 ≠ false := fun h ↦ hX (funext fun i ↦ by fin_cases i; exact h)
        rw [Set.indicator_of_notMem hX, ite_eq_right_iff.mpr (fun h ↦ absurd h hb)]
    rw [hsum, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, p, e, Equiv.coe_fn_symm_mk]
    norm_num
  have hx_t : sliceMarginal π 1 x_t ≠ 0 := by rw [hx_t_val]; simp
  have hx_f : sliceMarginal π 1 x_f ≠ 0 := by rw [hx_f_val]; simp
  have hidx : franAgedIndex 1 A hA 0 = 0 := by
    ext
    simp [franAgedIndex_val, A]
  have hAged_t : ∀ z : Fin 1 → Bool,
      condAgedPMF π 1 A hA x_t hx_t z =
        if z 0 then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ) := fun z ↦ by
    rw [condAgedPMF_apply, tsum_fintype]
    have hX_sum : ∀ b₀ : Bool,
        (∑ X : Fin 2 → Fin 1 → Bool,
          {Y : Fin 2 → Fin 1 → Bool | franAgedSnapshot 1 A hA Y = fun _ ↦ b₀}.indicator
            (condDatabasePMF π 1 x_t hx_t) X) =
          if b₀ then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ) := fun b₀ ↦ by
      let X₀ : Fin 2 → Fin 1 → Bool := e.symm (b₀, true)
      refine (Finset.sum_eq_single X₀ (fun Y _ hY ↦ ?_) (by simp)).trans ?_
      · by_cases h1 : Y 1 = x_t
        · by_cases h0 : franAgedSnapshot 1 A hA Y = fun _ ↦ b₀
          · exfalso; apply hY; ext u i; fin_cases u <;> fin_cases i
            · have h0' := congrFun h0 0
              rwa [franAgedSnapshot_apply, hidx] at h0'
            · exact congrFun h1 0
          · exact Set.indicator_of_notMem h0 _
        · by_cases h0 : franAgedSnapshot 1 A hA Y = fun _ ↦ b₀
          · rw [Set.indicator_of_mem h0, condDatabasePMF_apply_of_ne _ _ _ _ h1]
          · exact Set.indicator_of_notMem h0 _
      · have hX₀_1 : X₀ 1 = x_t := by ext i; fin_cases i; simp [X₀, e, x_t]
        have hX₀_0 : franAgedSnapshot 1 A hA X₀ = fun _ ↦ b₀ := by
          ext i; rw [Subsingleton.elim i 0, franAgedSnapshot_apply, hidx]; simp [X₀, e]
        rw [Set.indicator_of_mem hX₀_0, condDatabasePMF_apply_of_eq _ _ _ _ hX₀_1, hx_t_val]
        have hπX₀ : π X₀ = 2⁻¹ * if b₀ then ENNReal.ofReal δ else ENNReal.ofReal (1 - δ) := by
          cases b₀ <;> simp [π, p, X₀, e]
        rw [hπX₀, div_eq_mul_inv, mul_comm (2⁻¹ : ℝ≥0∞), mul_assoc,
          ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
    have hz_eq : z = fun _ ↦ z 0 := by ext i; fin_cases i; rfl
    rw [hz_eq]
    exact hX_sum (z 0)
  have hAged_f : condAgedPMF π 1 A hA x_f hx_f = PMF.pure x_f := by
    ext z
    rw [condAgedPMF_apply, tsum_fintype, PMF.pure_apply]
    let X₀ : Fin 2 → Fin 1 → Bool := e.symm (false, false)
    by_cases hz : z = x_f
    · subst hz
      refine (Finset.sum_eq_single X₀ (fun Y _ hY ↦ ?_) (by simp)).trans ?_
      · by_cases h1 : Y 1 = x_f
        · by_cases h0 : franAgedSnapshot 1 A hA Y = x_f
          · exfalso; apply hY; ext u i; fin_cases u <;> fin_cases i
            · have h0' := congrFun h0 0
              rwa [franAgedSnapshot_apply, hidx] at h0'
            · exact congrFun h1 0
          · exact Set.indicator_of_notMem h0 _
        · by_cases h0 : franAgedSnapshot 1 A hA Y = x_f
          · rw [Set.indicator_of_mem h0, condDatabasePMF_apply_of_ne _ _ _ _ h1]
          · exact Set.indicator_of_notMem h0 _
      · have hX₀_1 : X₀ 1 = x_f := by ext i; fin_cases i; simp [X₀, e, x_f]
        have hX₀_0 : franAgedSnapshot 1 A hA X₀ = x_f := by
          ext i; rw [Subsingleton.elim i 0, franAgedSnapshot_apply, hidx]; simp [X₀, e, x_f]
        rw [Set.indicator_of_mem hX₀_0, condDatabasePMF_apply_of_eq _ _ _ _ hX₀_1, hx_f_val]
        have hπX₀ : π X₀ = 2⁻¹ := by simp [π, p, X₀, e]
        rw [hπX₀, ENNReal.div_self (by simp) (by simp)]
        split_ifs with h
        · rfl
        · exact absurd rfl h
    · split_ifs
      refine Finset.sum_eq_zero fun Y _ ↦ ?_
      by_cases h0 : franAgedSnapshot 1 A hA Y = z
      · rw [Set.indicator_of_mem h0]
        by_cases h1 : Y 1 = x_f
        · rw [condDatabasePMF_apply_of_eq _ _ _ _ h1]
          have hY0 : Y 0 0 = true := by
            have hne : z 0 ≠ x_f 0 := fun h ↦ hz (funext fun i ↦ by fin_cases i; exact h)
            have hY' : Y 0 0 = z 0 := by
              have h0' := congrFun h0 0
              rwa [franAgedSnapshot_apply, hidx] at h0'
            cases hz0 : z 0 <;> simp_all [x_f]
          have hπY : π Y = 0 := by
            have hY1 : Y 1 0 = false := congrFun h1 0
            simp [π, p, hY1, hY0]
          simp [hπY]
        · exact condDatabasePMF_apply_of_ne _ _ _ _ h1
      · exact Set.indicator_of_notMem h0 _
  have hDeg : HasCorrelationDegree {π} 1 A hA 1 nbr := hasCorrelationDegree_univ {π} 1 A hA
  have hSub_eq : ∀ (x_u : Fin 1 → Bool) (hu : sliceMarginal π 1 x_u ≠ 0)
      (hxu : subsetSliceMarginal π 1 (Finset.univ : Finset (Fin 1)) (fun i ↦ x_u i.1) ≠ 0)
      (z_K : (i : (Finset.univ : Finset (Fin 1))) → Bool),
      condSubsetAgedPMF π 1 A hA Finset.univ (fun i ↦ x_u i.1) hxu z_K =
        condAgedPMF π 1 A hA x_u hu (fun j ↦ z_K ⟨j, Finset.mem_univ j⟩) := by
    intro x_u hu hxu z_K
    obtain ⟨_, hDegπ⟩ := (hasCorrelationDegree_iff _ _ _ _ _ _).mp hDeg
    have hF := (hDegπ π rfl 0).1 x_u hu z_K
      (fun i ↦ False.elim (i.2 (Finset.mem_univ i.1)))
    have _ : Subsingleton ((i : {j : Fin 1 // j ∉ (Finset.univ : Finset (Fin 1))}) → Bool) :=
      ⟨fun a b ↦ funext fun i ↦ False.elim (i.2 (Finset.mem_univ i.1))⟩
    have hOne :
        ((condAgedPMF π 1 A hA x_u hu).map
          fun z (i : {j : Fin 1 // j ∉ (Finset.univ : Finset (Fin 1))}) ↦ z i.1)
          (fun i ↦ False.elim (i.2 (Finset.mem_univ i.1))) = 1 :=
      pmf_apply_eq_one_of_subsingleton _ _
    rw [hOne, mul_one] at hF
    rw [← hF, PMF.map_apply, tsum_eq_single (fun j ↦ z_K ⟨j, Finset.mem_univ j⟩)]
    · rw [splitSubsetEquiv_apply]
      split_ifs with hEq
      · rfl
      · exfalso
        apply hEq
        apply Prod.ext
        · ext i; rfl
        · exact Subsingleton.elim _ _
    · intro z hz
      split_ifs with hEq
      · exfalso
        apply hz
        rw [splitSubsetEquiv_apply] at hEq
        ext j
        exact (congrFun (congrArg Prod.fst hEq) ⟨j, Finset.mem_univ j⟩).symm
      · rfl
  have hAgedDist : agedCorrDist π 1 A hA nbr = δ := by
    let xK_t : (i : (Finset.univ : Finset (Fin 1))) → Bool := fun i ↦ x_t i.1
    let xK_f : (i : (Finset.univ : Finset (Fin 1))) → Bool := fun i ↦ x_f i.1
    have hxK_t : subsetSliceMarginal π 1 Finset.univ xK_t ≠ 0 :=
      subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π 1 Finset.univ hx_t
    have hxK_f : subsetSliceMarginal π 1 Finset.univ xK_f ≠ 0 :=
      subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π 1 Finset.univ hx_f
    have hP_f : condSubsetAgedPMF π 1 A hA Finset.univ xK_f hxK_f = PMF.pure xK_f := by
      ext z_K
      rw [hSub_eq x_f hx_f hxK_f z_K, hAged_f, PMF.pure_apply, PMF.pure_apply]
      have heq : (fun j ↦ z_K ⟨j, Finset.mem_univ j⟩) = x_f ↔ z_K = xK_f :=
        ⟨fun h ↦ funext fun i ↦ congrFun h i.1,
         fun h ↦ funext fun j ↦ congrFun h ⟨j, Finset.mem_univ j⟩⟩
      simp [heq]
    have hTV_tf : probTvDist
        (condSubsetAgedPMF π 1 A hA Finset.univ xK_t hxK_t).toMeasure
        (condSubsetAgedPMF π 1 A hA Finset.univ xK_f hxK_f).toMeasure = δ := by
      rw [hP_f, PMF.toMeasure_pure, probTvDist_comm, probTvDist_dirac_left,
        measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        hSub_eq x_t hx_t hxK_t xK_f]
      rw [hAged_t, ite_eq_right_iff.mpr (by simp [xK_f, x_f]),
        ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁.le)]
      ring
    rw [agedCorrDist_apply]
    refine le_antisymm (Real.sSup_le ?_ hδ₀.le) ?_
    · rintro r ⟨i₀, yK, y'K, hy, hy', rfl⟩
      fin_cases i₀
      have hsub_y : ∃ u ∈ ({x_t, x_f} : Set (Fin 1 → Bool)), yK = fun i ↦ u i.1 := by
        cases h0 : yK ⟨0, Finset.mem_univ 0⟩
        · exact ⟨x_f, Or.inr rfl, funext fun i ↦ by fin_cases i; exact h0⟩
        · exact ⟨x_t, Or.inl rfl, funext fun i ↦ by fin_cases i; exact h0⟩
      have hsub_y' : ∃ u' ∈ ({x_t, x_f} : Set (Fin 1 → Bool)), y'K = fun i ↦ u' i.1 := by
        cases h0 : y'K ⟨0, Finset.mem_univ 0⟩
        · exact ⟨x_f, Or.inr rfl, funext fun i ↦ by fin_cases i; exact h0⟩
        · exact ⟨x_t, Or.inl rfl, funext fun i ↦ by fin_cases i; exact h0⟩
      rcases hsub_y with ⟨u, rfl | rfl, rfl⟩ <;> rcases hsub_y' with ⟨u', rfl | rfl, rfl⟩
      · simp [probTvDist_self, hδ₀.le]
      · simpa [xK_t, xK_f] using hTV_tf.le
      · rw [probTvDist_comm]; simpa [xK_t, xK_f] using hTV_tf.le
      · simp [probTvDist_self, hδ₀.le]
    · exact le_csSup (bddAbove_agedCorrDist π 1 A hA nbr) ⟨0, xK_t, xK_f, hxK_t, hxK_f, hTV_tf.symm⟩
  have hPos : IsCSDPAt 1 (franMechanism f 1 ε_C 1 A hA)
      (Real.log (1 + δ * (Real.exp ε_C - 1))) {π} := by
    have hfam : familyAgedCorrDist {π} 1 A hA nbr = δ := by
      rw [familyAgedCorrDist_singleton, hAgedDist]
    have hL := franMechanism_loose_csdpAt f (hs1 := by rw [hs1]; exact zero_lt_one)
      (hΔ := hs1.le) hε 1 A hA 1 nbr {π} hDeg hfam.le
    rwa [hmk1, one_mul] at hL
  refine ⟨π, hDeg, hs1, hdk1, hAgedDist, hPos, fun hNeg ↦ ?_⟩
  have hHam : HammingDistOne x_t x_f :=
    (hammingDistOne_iff _ _).mpr ⟨0, by simp [x_t, x_f], fun i hi ↦ absurd (Fin.eq_zero i) hi⟩
  let E : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (1 : ℝ)
  have hEm : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi (a := (1 : ℝ))
  have hInd := ((isCSDPAt_iff _ _ _ _).mp hNeg π rfl x_t x_f hHam hx_t hx_f)
    |>.approxIndistinguishableReal hEm
  have h1 : (condMechanismOutput π (franMechanism f 1 ε_C 1 A hA) 1 x_t hx_t).real E ≤
      Real.exp (1 * δ * ε_C) *
        (condMechanismOutput π (franMechanism f 1 ε_C 1 A hA) 1 x_f hx_f).real E := by
    simpa [add_zero] using hInd.1
  have hb : 0 < (1 : ℝ) / ε_C := one_div_pos.mpr hε
  have hLap0 : (laplaceMechanism f 1 ε_C x_f).real E = Real.exp (-ε_C) / 2 := by
    rw [laplaceMechanism_apply, measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_one]
    have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (by
      simp [f, x_f] : f x_f 0 ≤ (1 : ℝ))
    rw [measureReal_def] at hmr
    simpa [E, f, x_f, div_div_eq_mul_div] using hmr
  have hLap1 : (laplaceMechanism f 1 ε_C x_t).real E = 1 / 2 := by
    rw [laplaceMechanism_apply, measureReal_def, laplacePiMeasure_pi, Fin.prod_univ_one]
    have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (by
      simp [f, x_t] : f x_t 0 ≤ (1 : ℝ))
    rw [measureReal_def] at hmr
    simpa [E, f, x_t] using hmr
  have hLap0_enn : laplaceMechanism f 1 ε_C x_f E = ENNReal.ofReal (Real.exp (-ε_C) / 2) := by
    rw [← hLap0, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ E)]
  have hLap1_enn : laplaceMechanism f 1 ε_C x_t E = ENNReal.ofReal (1 / 2) := by
    rw [← hLap1, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ E)]
  have hOut_f : (condMechanismOutput π (franMechanism f 1 ε_C 1 A hA) 1 x_f hx_f).real E =
      Real.exp (-ε_C) / 2 := by
    rw [franMechanism_condOutput_eq_condAgedPMF, hAged_f, PMF.toMeasure_pure,
      Measure.dirac_bind (measurable_of_countable _), hLap0]
  have hOut_t : (condMechanismOutput π (franMechanism f 1 ε_C 1 A hA) 1 x_t hx_t).real E =
      δ * (1 / 2) + (1 - δ) * (Real.exp (-ε_C) / 2) := by
    rw [franMechanism_condOutput_eq_condAgedPMF, measureReal_def,
      Measure.bind_apply hEm (measurable_of_countable _).aemeasurable, lintegral_fintype]
    have hsum : (∑ z : Fin 1 → Bool,
        laplaceMechanism f 1 ε_C z E * (condAgedPMF π 1 A hA x_t hx_t).toMeasure {z}) =
        ENNReal.ofReal δ * ENNReal.ofReal (1 / 2) +
          ENNReal.ofReal (1 - δ) * ENNReal.ofReal (Real.exp (-ε_C) / 2) := by
      have hterm : ∀ z : Fin 1 → Bool,
          laplaceMechanism f 1 ε_C z E * (condAgedPMF π 1 A hA x_t hx_t).toMeasure {z} =
            (condAgedPMF π 1 A hA x_t hx_t z) * laplaceMechanism f 1 ε_C z E := fun z ↦ by
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), mul_comm]
      simp_rw [hterm]
      rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
      have hxt_eq : (Equiv.funUnique (Fin 1) Bool).symm true = x_t := rfl
      have hxf_eq : (Equiv.funUnique (Fin 1) Bool).symm false = x_f := rfl
      rw [hxt_eq, hxf_eq, hAged_t x_t, hAged_t x_f,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h Bool.false_ne_true),
        hLap1_enn, hLap0_enn]
    rw [hsum, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ₀.le,
      ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (sub_nonneg.mpr hδ₁.le),
      ENNReal.toReal_ofReal (by positivity)]
  rw [hOut_t, hOut_f] at h1
  have hmul_pos : 0 < 2 * Real.exp ε_C := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hmul_pos.le
  have hLHS : 2 * Real.exp ε_C * (δ * (1 / 2) + (1 - δ) * (Real.exp (-ε_C) / 2)) =
      1 + δ * (Real.exp ε_C - 1) := by
    have hexp : Real.exp ε_C * Real.exp (-ε_C) = 1 := by
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos ε_C).ne']
    calc
      2 * Real.exp ε_C * (δ * (1 / 2) + (1 - δ) * (Real.exp (-ε_C) / 2))
          = δ * Real.exp ε_C + (1 - δ) * (Real.exp ε_C * Real.exp (-ε_C)) := by ring
      _ = 1 + δ * (Real.exp ε_C - 1) := by rw [hexp]; ring
  have hRHS : 2 * Real.exp ε_C * (Real.exp (1 * δ * ε_C) * (Real.exp (-ε_C) / 2)) =
      Real.exp (δ * ε_C) := by
    have hexp : Real.exp ε_C * Real.exp (-ε_C) = 1 := by
      rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_pos ε_C).ne']
    calc
      2 * Real.exp ε_C * (Real.exp (1 * δ * ε_C) * (Real.exp (-ε_C) / 2))
          = Real.exp (δ * ε_C) * (Real.exp ε_C * Real.exp (-ε_C)) := by ring_nf
      _ = Real.exp (δ * ε_C) := by rw [hexp, mul_one]
  rw [hLHS, hRHS] at h2
  have hlt := Real.exp_lt_exp.mpr (mul_lt_log_one_add_mul_exp_sub_one hδ₀ hδ₁ hε.ne')
  rw [Real.exp_log (by nlinarith [Real.exp_pos ε_C])] at hlt
  linarith

/-- **Non-monotone $k$-sensitivity counterexample (`thm:loose`, `xorQuery`)**: for any
`ε_C > 0`, on `s = 2` binary users with `k = 2` and `xorQuery`, exact $k$-sensitivity gives
`kSensitivity 2 xorQuery = 0` while `monotoneKSensitivity 2 xorQuery = 1` and
`agedCorrDist = 1`. Thus FRAN satisfies `ε_C`-CSDP (the repaired Theorem 1 bound) yet violates
both the literal linear bound $d(2)\Delta_2\varepsilon_C = 0$ and the unmonotone log-exp bound
$\ln(1 + \Delta_2(e^{d(2)\varepsilon_C} - 1)) = 0$. -/
theorem theorem1_nonmonotone_xor_counterexample {ε_C : ℝ} (hε : 0 < ε_C) :
    let A : Fin 2 → ℕ := fun _ ↦ 1
    let hA : ∀ i : Fin 2, A i ≤ (1 : Fin 2).1 := fun _ ↦ le_rfl
    let nbr : Fin 2 → Finset (Fin 2) := fun _ ↦ Finset.univ
    ∃ π : PMF (Fin 2 → Fin 2 → Bool),
      HasCorrelationDegree {π} 1 A hA 2 nbr ∧
      exactSliceSensitivity 1 xorQuery = 1 ∧
      kSensitivity 2 xorQuery = 0 ∧
      monotoneKSensitivity 2 xorQuery = 1 ∧
      agedCorrDist π 1 A hA nbr = 1 ∧
      IsCSDPAt 1 (franMechanism xorQuery 1 ε_C 1 A hA) ε_C {π} ∧
      ¬ IsCSDPAt 1 (franMechanism xorQuery 1 ε_C 1 A hA)
          (kSensitivity 2 xorQuery * agedCorrDist π 1 A hA nbr * ε_C) {π} ∧
      ¬ IsCSDPAt 1 (franMechanism xorQuery 1 ε_C 1 A hA)
          (Real.log (1 + agedCorrDist π 1 A hA nbr *
            (Real.exp (kSensitivity 2 xorQuery * ε_C) - 1))) {π} := by
  intro A hA nbr
  let snap : (Fin 2 → Bool) → (Fin 2 → Bool) := fun x i ↦ if i = 0 then x 0 else false
  let p : (Fin 2 → Fin 2 → Bool) → ℝ≥0∞ := fun X ↦ if X 0 = snap (X 1) then 4⁻¹ else 0
  let e : (Fin 2 → Fin 2 → Bool) ≃ (Fin 2 → Bool) × (Fin 2 → Bool) :=
    ⟨fun X ↦ (X 0, X 1),
     fun b u ↦ if u = 0 then b.1 else b.2,
     fun X ↦ by ext u i; fin_cases u <;> rfl,
     fun b ↦ by ext <;> rfl⟩
  have hp_sum : ∑ X : Fin 2 → Fin 2 → Bool, p X = 1 := by
    have hsum : (∑ X : Fin 2 → Fin 2 → Bool, p X) =
        ∑ b : (Fin 2 → Bool) × (Fin 2 → Bool), p (e.symm b) :=
      Fintype.sum_equiv e p (fun b ↦ p (e.symm b)) fun X ↦ by rw [e.symm_apply_apply]
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    have hinner : ∀ x₁ : Fin 2 → Bool,
        (∑ x₀ : Fin 2 → Bool, p (e.symm (x₀, x₁))) = 4⁻¹ := fun x₁ ↦ by
      refine (Finset.sum_eq_single (snap x₁) (fun y _ hy ↦ ?_) (by simp)).trans ?_
      · simp [p, e, hy]
      · simp [p, e]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul]
    norm_num
    rw [ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]
  let π : PMF (Fin 2 → Fin 2 → Bool) := PMF.ofFintype p hp_sum
  have hMarg : ∀ x_t : Fin 2 → Bool, sliceMarginal π 1 x_t = 4⁻¹ := fun x_t ↦ by
    rw [sliceMarginal_apply_sum]
    have hsum := Fintype.sum_equiv e
      (fun X ↦ {Y : Fin 2 → Fin 2 → Bool | Y 1 = x_t}.indicator π X)
      (fun b ↦ if b.2 = x_t then p (e.symm b) else 0) fun X ↦ by
      by_cases hX : X 1 = x_t
      · rw [Set.indicator_of_mem hX]
        exact (ite_eq_left_iff.mpr fun h ↦ absurd hX h).symm
      · rw [Set.indicator_of_notMem hX]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hX).symm
    rw [hsum, Fintype.sum_prod_type, Finset.sum_comm]
    refine (Finset.sum_eq_single x_t (fun y _ hy ↦ ?_) (by simp)).trans ?_
    · simp [hy]
    · simp only [↓reduceIte]
      refine (Finset.sum_eq_single (snap x_t) (fun y _ hy ↦ ?_) (by simp)).trans ?_
      · simp [p, e, hy]
      · simp [p, e]
  have hx_ne : ∀ x_t : Fin 2 → Bool, sliceMarginal π 1 x_t ≠ 0 := fun x_t ↦ by
    rw [hMarg]; simp
  have hidx : ∀ i : Fin 2, franAgedIndex 1 A hA i = 0 := fun i ↦ by
    ext
    simp [franAgedIndex_val, A]
  have hAged : ∀ x_t : Fin 2 → Bool,
      condAgedPMF π 1 A hA x_t (hx_ne x_t) = PMF.pure (snap x_t) := fun x_t ↦ by
    ext z
    rw [condAgedPMF_apply, tsum_fintype, PMF.pure_apply]
    let X₀ : Fin 2 → Fin 2 → Bool := e.symm (snap x_t, x_t)
    by_cases hz : z = snap x_t
    · subst hz
      refine (Finset.sum_eq_single X₀ (fun Y _ hY ↦ ?_) (by simp)).trans ?_
      · by_cases h1 : Y 1 = x_t
        · by_cases h0 : franAgedSnapshot 1 A hA Y = snap x_t
          · exfalso; apply hY; ext u i; fin_cases u
            · have h0' := congrFun h0 i
              rwa [franAgedSnapshot_apply, hidx] at h0'
            · exact congrFun h1 i
          · exact Set.indicator_of_notMem h0 _
        · by_cases h0 : franAgedSnapshot 1 A hA Y = snap x_t
          · rw [Set.indicator_of_mem h0, condDatabasePMF_apply_of_ne _ _ _ _ h1]
          · exact Set.indicator_of_notMem h0 _
      · have hX₀_1 : X₀ 1 = x_t := rfl
        have hX₀_0 : franAgedSnapshot 1 A hA X₀ = snap x_t := by
          ext i; rw [franAgedSnapshot_apply, hidx]; simp [X₀, e]
        rw [Set.indicator_of_mem hX₀_0, condDatabasePMF_apply_of_eq _ _ _ _ hX₀_1, hMarg]
        have hπX₀ : π X₀ = 4⁻¹ := by simp [π, p, X₀, e]
        rw [hπX₀, ENNReal.div_self (by simp) (by simp)]
        split_ifs with h
        · rfl
        · exact absurd rfl h
    · split_ifs
      refine Finset.sum_eq_zero fun Y _ ↦ ?_
      by_cases h0 : franAgedSnapshot 1 A hA Y = z
      · rw [Set.indicator_of_mem h0]
        by_cases h1 : Y 1 = x_t
        · rw [condDatabasePMF_apply_of_eq _ _ _ _ h1]
          have hY0 : Y 0 ≠ snap (Y 1) := by
            have h0' : Y 0 = z := funext fun i ↦ by
              have h0i := congrFun h0 i
              rwa [franAgedSnapshot_apply, hidx] at h0i
            rw [h0', h1]; exact hz
          have hπY : π Y = 0 := by simp [π, p, hY0]
          simp [hπY]
        · exact condDatabasePMF_apply_of_ne _ _ _ _ h1
      · exact Set.indicator_of_notMem h0 _
  have hDeg : HasCorrelationDegree {π} 1 A hA 2 nbr := hasCorrelationDegree_univ {π} 1 A hA
  have hSub_eq : ∀ (x_u : Fin 2 → Bool) (hu : sliceMarginal π 1 x_u ≠ 0)
      (hxu : subsetSliceMarginal π 1 (Finset.univ : Finset (Fin 2)) (fun i ↦ x_u i.1) ≠ 0)
      (z_K : (i : (Finset.univ : Finset (Fin 2))) → Bool),
      condSubsetAgedPMF π 1 A hA Finset.univ (fun i ↦ x_u i.1) hxu z_K =
        condAgedPMF π 1 A hA x_u hu (fun j ↦ z_K ⟨j, Finset.mem_univ j⟩) := by
    intro x_u hu hxu z_K
    obtain ⟨_, hDegπ⟩ := (hasCorrelationDegree_iff _ _ _ _ _ _).mp hDeg
    have hF := (hDegπ π rfl 0).1 x_u hu z_K
      (fun i ↦ False.elim (i.2 (Finset.mem_univ i.1)))
    have _ : Subsingleton ((i : {j : Fin 2 // j ∉ (Finset.univ : Finset (Fin 2))}) → Bool) :=
      ⟨fun a b ↦ funext fun i ↦ False.elim (i.2 (Finset.mem_univ i.1))⟩
    have hOne :
        ((condAgedPMF π 1 A hA x_u hu).map
          fun z (i : {j : Fin 2 // j ∉ (Finset.univ : Finset (Fin 2))}) ↦ z i.1)
          (fun i ↦ False.elim (i.2 (Finset.mem_univ i.1))) = 1 :=
      pmf_apply_eq_one_of_subsingleton _ _
    rw [hOne, mul_one] at hF
    rw [← hF, PMF.map_apply, tsum_eq_single (fun j ↦ z_K ⟨j, Finset.mem_univ j⟩)]
    · rw [splitSubsetEquiv_apply]
      split_ifs with hEq
      · rfl
      · exfalso
        apply hEq
        apply Prod.ext
        · ext i; rfl
        · exact Subsingleton.elim _ _
    · intro z hz
      split_ifs with hEq
      · exfalso
        apply hz
        rw [splitSubsetEquiv_apply] at hEq
        ext j
        exact (congrFun (congrArg Prod.fst hEq) ⟨j, Finset.mem_univ j⟩).symm
      · rfl
  let x_t : Fin 2 → Bool := fun i ↦ if i = 0 then true else false
  let x_f : Fin 2 → Bool := fun _ ↦ false
  have hAgedDist : agedCorrDist π 1 A hA nbr = 1 := by
    let xK_t : (i : (Finset.univ : Finset (Fin 2))) → Bool := fun i ↦ x_t i.1
    let xK_f : (i : (Finset.univ : Finset (Fin 2))) → Bool := fun i ↦ x_f i.1
    have hxK_t : subsetSliceMarginal π 1 Finset.univ xK_t ≠ 0 :=
      subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π 1 Finset.univ (hx_ne x_t)
    have hxK_f : subsetSliceMarginal π 1 Finset.univ xK_f ≠ 0 :=
      subsetSliceMarginal_ne_zero_of_sliceMarginal_ne_zero π 1 Finset.univ (hx_ne x_f)
    have hP_t : condSubsetAgedPMF π 1 A hA Finset.univ xK_t hxK_t =
        PMF.pure (fun i ↦ snap x_t i.1) := by
      ext z_K
      rw [hSub_eq x_t (hx_ne x_t) hxK_t z_K, hAged x_t, PMF.pure_apply, PMF.pure_apply]
      have heq : (fun j ↦ z_K ⟨j, Finset.mem_univ j⟩) = snap x_t ↔
          z_K = fun i ↦ snap x_t i.1 :=
        ⟨fun h ↦ funext fun i ↦ congrFun h i.1,
         fun h ↦ funext fun j ↦ congrFun h ⟨j, Finset.mem_univ j⟩⟩
      simp [heq]
    have hP_f : condSubsetAgedPMF π 1 A hA Finset.univ xK_f hxK_f =
        PMF.pure (fun i ↦ snap x_f i.1) := by
      ext z_K
      rw [hSub_eq x_f (hx_ne x_f) hxK_f z_K, hAged x_f, PMF.pure_apply, PMF.pure_apply]
      have heq : (fun j ↦ z_K ⟨j, Finset.mem_univ j⟩) = snap x_f ↔
          z_K = fun i ↦ snap x_f i.1 :=
        ⟨fun h ↦ funext fun i ↦ congrFun h i.1,
         fun h ↦ funext fun j ↦ congrFun h ⟨j, Finset.mem_univ j⟩⟩
      simp [heq]
    have hne : (fun i : Finset.univ ↦ snap x_t i.1) ≠ fun i : Finset.univ ↦ snap x_f i.1 := by
      intro h
      have h0 := congrFun h ⟨0, Finset.mem_univ 0⟩
      simp [snap, x_t, x_f] at h0
    have hTV_tf : probTvDist
        (condSubsetAgedPMF π 1 A hA Finset.univ xK_t hxK_t).toMeasure
        (condSubsetAgedPMF π 1 A hA Finset.univ xK_f hxK_f).toMeasure = 1 := by
      rw [hP_t, hP_f, PMF.toMeasure_pure, PMF.toMeasure_pure, probTvDist_dirac_left,
        measureReal_def, Measure.dirac_apply' _ (measurableSet_singleton _),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne.symm)]
      simp
    refine le_antisymm (agedCorrDist_le_one π 1 A hA nbr) ?_
    rw [agedCorrDist_apply]
    exact le_csSup (bddAbove_agedCorrDist π 1 A hA nbr) ⟨0, xK_t, xK_f, hxK_t, hxK_f, hTV_tf.symm⟩
  obtain ⟨hs1, _, _, hk2, hmk2⟩ := xorQuery_nonmonotone_sensitivity
  have hPos : IsCSDPAt 1 (franMechanism xorQuery 1 ε_C 1 A hA) ε_C {π} := by
    have hfam : familyAgedCorrDist {π} 1 A hA nbr = 1 := by
      rw [familyAgedCorrDist_singleton, hAgedDist]
    have hL := franMechanism_loose_csdpAt xorQuery (hs1 := by rw [hs1]; exact zero_lt_one)
      (hΔ := hs1.le) hε 1 A hA 2 nbr {π} hDeg hfam.le
    rwa [hmk2, one_mul, add_sub_cancel, Real.log_exp, one_mul] at hL
  have hNotZero : ¬ IsCSDPAt 1 (franMechanism xorQuery 1 ε_C 1 A hA) 0 {π} := by
    intro hZero
    have hHam : HammingDistOne x_t x_f :=
      (hammingDistOne_iff _ _).mpr ⟨0, by simp [x_t, x_f], fun i hi ↦ by
        fin_cases i
        · exact absurd rfl hi
        · simp [x_t, x_f]⟩
    let E : Set (Fin 1 → ℝ) := Set.univ.pi fun _ ↦ Set.Ioi (1 : ℝ)
    have hEm : MeasurableSet E := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi (a := (1 : ℝ))
    have hInd := ((isCSDPAt_iff _ _ _ _).mp hZero π rfl x_t x_f hHam (hx_ne x_t) (hx_ne x_f))
      |>.approxIndistinguishableReal hEm
    have h1 :
        (condMechanismOutput π (franMechanism xorQuery 1 ε_C 1 A hA) 1 x_t (hx_ne x_t)).real E ≤
          Real.exp 0 *
            (condMechanismOutput π (franMechanism xorQuery 1 ε_C 1 A hA) 1 x_f
              (hx_ne x_f)).real E := by
      simpa [add_zero] using hInd.1
    have hb : 0 < (1 : ℝ) / ε_C := one_div_pos.mpr hε
    have hfx_t : xorQuery (snap x_t) 0 = 1 := by simp [xorQuery_apply, snap, x_t]
    have hfx_f : xorQuery (snap x_f) 0 = 0 := by simp [xorQuery_apply, snap, x_f]
    have hOut_t :
        (condMechanismOutput π (franMechanism xorQuery 1 ε_C 1 A hA) 1 x_t (hx_ne x_t)).real E =
          1 / 2 := by
      rw [franMechanism_condOutput_eq_condAgedPMF, hAged x_t, PMF.toMeasure_pure,
        Measure.dirac_bind (measurable_of_countable _), laplaceMechanism_apply, measureReal_def,
        laplacePiMeasure_pi, Fin.prod_univ_one, hfx_t]
      have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (le_rfl : (1 : ℝ) ≤ 1)
      rw [measureReal_def] at hmr
      simpa [E] using hmr
    have hOut_f :
        (condMechanismOutput π (franMechanism xorQuery 1 ε_C 1 A hA) 1 x_f (hx_ne x_f)).real E =
          Real.exp (-ε_C) / 2 := by
      rw [franMechanism_condOutput_eq_condAgedPMF, hAged x_f, PMF.toMeasure_pure,
        Measure.dirac_bind (measurable_of_countable _), laplaceMechanism_apply, measureReal_def,
        laplacePiMeasure_pi, Fin.prod_univ_one, hfx_f]
      have hmr := TauCeti.Probability.measureReal_Ioi_laplaceMeasure hb (zero_le_one : (0 : ℝ) ≤ 1)
      rw [measureReal_def] at hmr
      simpa [E, div_div_eq_mul_div] using hmr
    rw [hOut_t, hOut_f, Real.exp_zero, one_mul] at h1
    have hlt : Real.exp (-ε_C) < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos hε)
    linarith
  refine ⟨π, hDeg, hs1, hk2, hmk2, hAgedDist, hPos, ?_, ?_⟩
  · rwa [hk2, zero_mul, zero_mul]
  · rwa [hk2, zero_mul, Real.exp_zero, sub_self, mul_zero, add_zero, Real.log_one]

end LooseBound

end Papers.arxiv_2511_18025
