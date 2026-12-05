module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lan Wen, Aaron L. Sarvet, Jessica G. Young,
   "On treating right-censoring events like treatments", arXiv:2511.17379 (v1),
   https://arxiv.org/abs/2511.17379v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_17379.SlippageWitnesses

import Papers.arxiv_2511_17379.IdentificationM1M2
import Papers.arxiv_2511_17379.IdentificationM2Prime

/-!
# Section 7 Identity Slippage Separation, Violation, and Monotonicity Theorems

Formalizes the Section 7 (`\label{sec:identslip}`, `newmain.tex:740-741,819-831`, Figures 6--7)
analytical theorems for the longitudinal Bernoulli-sigmoid data-generating mechanism of Lan Wen,
Aaron L. Sarvet, and Jessica G. Young, *"On treating right-censoring events like treatments"*
(`arXiv:2511.17379v1`):

1. **Identifiability of $\Psi_1^g$ vs. identity slippage of $\Psi_2^g$**: for all
   $(\alpha, \gamma)$ and horizons $k \le K$, $\Psi_1^g(k)$ equals the $g$-formula functional
   (`psi1_eq_gFormula_slippage`), whereas for $\alpha \le 0$ we have $\Psi_2^g(k) \le \Psi_1^g(k)$
   (`psi2_le_psi1_slippage`) and for $\alpha < 0$ and $1 \le k$ strict inequality
   $\Psi_2^g(k) < \Psi_1^g(k)$ holds (`psi2_lt_psi1_slippage_of_neg`), causing `psi2 ≠ gFormula`
   (`psi2_ne_gFormula_slippage_of_neg`).
2. **Isolation of violated assumptions**: `CondTreatmentExchangeableNat` and
   `CondTreatmentExchangeableUncensFree` remain satisfied for all $(\alpha, \gamma, g, K)$, while
   for $\alpha < 0$ and $1 \le K$ all five $\mathcal{M}_2$/$\mathcal{M}_2'$ censoring assumptions
   fail: `RightCensoringIrrelevance`, `IsInClassM2`, `CondIndepNonObsNat`, `IsInClassM2Prime`,
   and `CondIndepNonObsFactual`.
3. **Monotonicity and strict censoring-rate gap growth**: for $\alpha \le 0$, $\Psi_2^g(k)$ is
   antitone in $\gamma$; for $\alpha < 0$ and $1 \le k$, $\Psi_2^g(k)$ is strictly decreasing in
   $\gamma$ and the identity-slippage gap $\Psi_1^g(k) - \Psi_2^g(k)$ is strictly increasing in
   $\gamma$ (`psi2_strictAnti_gamma_slippage_of_neg`, `slippageGap_strictMono_gamma_of_neg`).

## Main declarations

- `Papers.arxiv_2511_17379.psi1_eq_gFormula_slippage`,
  `Papers.arxiv_2511_17379.psi1_eq_psi2_eq_gFormula_slippage_zero`
- `Papers.arxiv_2511_17379.psi2_le_psi1_slippage`,
  `Papers.arxiv_2511_17379.psi2_lt_psi1_slippage_of_neg`,
  `Papers.arxiv_2511_17379.psi2_ne_gFormula_slippage_of_neg`
- `Papers.arxiv_2511_17379.condTreatmentExchangeableNat_slippage`,
  `Papers.arxiv_2511_17379.condTreatmentExchangeableUncensFree_slippage`
- `Papers.arxiv_2511_17379.not_rightCensoringIrrelevance_slippage_of_neg`,
  `Papers.arxiv_2511_17379.not_isInClassM2_slippage_of_neg`,
  `Papers.arxiv_2511_17379.not_condIndepNonObsNat_slippage_of_neg`,
  `Papers.arxiv_2511_17379.not_isInClassM2Prime_slippage_of_neg`,
  `Papers.arxiv_2511_17379.not_condIndepNonObsFactual_slippage_of_neg`
- `Papers.arxiv_2511_17379.psi2_antitone_gamma_slippage`,
  `Papers.arxiv_2511_17379.psi2_strictAnti_gamma_slippage_of_neg`,
  `Papers.arxiv_2511_17379.slippageGap_strictMono_gamma_of_neg`

## Source correspondence

- `newmain.tex:740-741` (Section 7): `psi1_eq_gFormula_slippage`, `psi2_lt_psi1_slippage_of_neg`,
  `psi2_ne_gFormula_slippage_of_neg`, `not_isInClassM2_slippage_of_neg`,
  `not_condIndepNonObsNat_slippage_of_neg`, `not_condIndepNonObsFactual_slippage_of_neg`.
- `newmain.tex:802-831`:
  `psi1_eq_psi2_eq_gFormula_slippage_zero`, `psi2_le_psi1_slippage`,
  `psi2_antitone_gamma_slippage`, `psi2_strictAnti_gamma_slippage_of_neg`,
  `slippageGap_strictMono_gamma_of_neg`, plus horizon-5 instances.

## Formalization Notes

None in Section 7.
-/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2511_17379

public section

/-! ### 1. Baseline-treatment noise splitting for natural treatment exchangeability -/

section NatTreatmentExchangeability

private def zeroAtSlotA0 (ω : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = slotA0 then 0 else ω i

private lemma measurable_zeroAtSlotA0 : Measurable zeroAtSlotA0 := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  by_cases hi : i = slotA0
  · simp [zeroAtSlotA0, hi, measurable_const]
  · simp [zeroAtSlotA0, hi, measurable_pi_apply i]

private lemma zeroAtSlotA0_apply_of_ne {i : ℕ} (h : i ≠ slotA0) (ω : ℕ → ℝ) :
    zeroAtSlotA0 ω i = ω i := by
  simp [zeroAtSlotA0, h]

private lemma indepFun_zeroAtSlotA0 :
    IndepFun zeroAtSlotA0 (fun ω ↦ ω slotA0) slippageMeasure := by
  have hbase : IndepFun (fun (ω : ℕ → ℝ) (i : (({slotA0}ᶜ : Set ℕ))) ↦ ω i.1)
      (fun (ω : ℕ → ℝ) (j : ({slotA0} : Set ℕ)) ↦ ω j.1) slippageMeasure :=
    iIndepFun_slippageCoord.indepFun_set {slotA0}ᶜ {slotA0} disjoint_compl_left
      (fun i ↦ measurable_pi_apply i)
  let extA : (({slotA0}ᶜ : Set ℕ) → ℝ) → (ℕ → ℝ) :=
    fun v i ↦ if hi : i = slotA0 then 0 else v ⟨i, hi⟩
  have hext : Measurable extA := by
    refine measurable_pi_iff.mpr fun i ↦ ?_
    by_cases hi : i = slotA0
    · simp [extA, hi, measurable_const]
    · simp [extA, hi, measurable_pi_apply]
  have hcomp : extA ∘ (fun (ω : ℕ → ℝ) (i : ({slotA0}ᶜ : Set ℕ)) ↦ ω i.1) = zeroAtSlotA0 := by
    ext ω i; by_cases hi : i = slotA0 <;> simp [extA, zeroAtSlotA0, hi]
  rw [← hcomp]
  exact hbase.comp hext
    (measurable_pi_apply (⟨slotA0, mem_singleton slotA0⟩ : ({slotA0} : Set ℕ)))

private lemma slippageCovAux_zeroAtSlotA0 (a₀ : Bool) :
    ∀ m ω, slippageCovAux a₀ m (zeroAtSlotA0 ω) = slippageCovAux a₀ m ω
  | 0, ω => by
      have h0 : slotL10 ≠ slotA0 := by rw [slotL10_def, slotA0_def]; omega
      have h1 : slotL20 ≠ slotA0 := by rw [slotL20_def, slotA0_def]; omega
      simp [slippageBaselineCov_apply, zeroAtSlotA0, h0, h1]
  | m + 1, ω => by
      have h1 : slotL1 (m + 1) ≠ slotA0 := by rw [slotL1_def, slotA0_def]; omega
      have h2 : slotL2 (m + 1) ≠ slotA0 := by rw [slotL2_def, slotA0_def]; omega
      simp [slippageCovAux_zeroAtSlotA0 a₀ m ω, zeroAtSlotA0_apply_of_ne h1,
        zeroAtSlotA0_apply_of_ne h2]

private lemma slippageCensAux_zeroAtSlotA0 (γ : ℝ) (a₀ : Bool) :
    ∀ m ω, slippageCensAux γ a₀ m (zeroAtSlotA0 ω) = slippageCensAux γ a₀ m ω
  | 0, _ => by simp
  | m + 1, ω => by
      have hc : slotC (m + 1) ≠ slotA0 := by rw [slotC_def, slotA0_def]; omega
      simp [slippageCensAux_zeroAtSlotA0 γ a₀ m ω, slippageCovAux_zeroAtSlotA0,
        zeroAtSlotA0_apply_of_ne hc]

private lemma slippageSurvNat_zeroAtSlotA0 (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m) :
    ∀ m ω, slippageSurvNat α γ g m (zeroAtSlotA0 ω) = slippageSurvNat α γ g m ω
  | 0, _ => by simp
  | m + 1, ω => by
      have hy : slotY (m + 1) ≠ slotA0 := by rw [slotY_def, slotA0_def]; omega
      let a₀ : Bool := g 0
      have hc := slippageCovAux_zeroAtSlotA0 a₀ m ω
      have hcs := slippageCensAux_zeroAtSlotA0 γ a₀ (m + 1) ω
      rw [slippageSurvNat_succ, slippageSurvNat_succ, slippageSurvNat_zeroAtSlotA0 α γ g m ω,
        zeroAtSlotA0_apply_of_ne hy]
      change (if slippageSurvNat α γ g m ω = true then
          decide (ω (slotY (m + 1)) ≤
            slippageSurvProb α a₀ (slippageCovAux a₀ m (zeroAtSlotA0 ω))
              (slippageCensAux γ a₀ (m + 1) (zeroAtSlotA0 ω)))
        else false) = _
      rw [hc, hcs]

private lemma condIndepOn_univ_act0_of_zeroAtSlotA0 {𝒳 : Type*} [MeasurableSpace 𝒳]
    {X : (ℕ → ℝ) → 𝒳} (hX : Measurable X) (hX_eq : ∀ ω, X (zeroAtSlotA0 ω) = X ω) :
    CondIndepOn slippageMeasure X (slippageAct 0) (histUpTo slippageCov 0) univ := by
  let W := histUpTo slippageCov 0
  let Z := slippageAct 0
  have hW : Measurable W := measurable_histUpTo measurable_slippageCov 0
  have hZ : Measurable Z := measurable_slippageAct 0
  rw [condIndepOn_iff_condIndepFun hW, condIndepFun_iff_condExp_inter_preimage_eq_mul hX hZ]
  intro A B hA hB
  let μ := slippageMeasure[|univ]
  have hXA : MeasurableSet (X ⁻¹' A) := hX hA
  have hZB : MeasurableSet (Z ⁻¹' B) := hZ hB
  filter_upwards [condExp_indicator_comap_finite_ae_eq (μ := μ) hW (hXA.inter hZB),
    condExp_indicator_comap_finite_ae_eq (μ := μ) hW hXA,
    condExp_indicator_comap_finite_ae_eq (μ := μ) hW hZB] with ω h12 h1 h2
  rw [← h12, ← h1, ← h2]
  have hμ : μ = slippageMeasure := cond_univ slippageMeasure
  simp only [hμ]
  set w := W ω
  by_cases hw0 : slippageMeasure.real (W ⁻¹' {w}) = 0
  · have hnull : slippageMeasure (W ⁻¹' {w}) = 0 :=
      (measureReal_eq_zero_iff (μ := slippageMeasure)).mp hw0
    have hn12 : slippageMeasure.real (W ⁻¹' {w} ∩ (X ⁻¹' A ∩ Z ⁻¹' B)) = 0 :=
      (measureReal_eq_zero_iff (μ := slippageMeasure)).mpr
        (measure_mono_null inter_subset_left hnull)
    have hn1 : slippageMeasure.real (W ⁻¹' {w} ∩ X ⁻¹' A) = 0 :=
      (measureReal_eq_zero_iff (μ := slippageMeasure)).mpr
        (measure_mono_null inter_subset_left hnull)
    rw [hn12, hn1, zero_div, zero_mul]
  · rw [div_mul_div_comm, div_eq_div_iff hw0 (mul_ne_zero hw0 hw0)]
    have hW_eq : ∀ x, W (zeroAtSlotA0 x) = W x := by
      intro x; funext i
      have hi0 : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi0
      have h0 : slotL10 ≠ slotA0 := by rw [slotL10_def, slotA0_def]; omega
      have h1' : slotL20 ≠ slotA0 := by rw [slotL20_def, slotA0_def]; omega
      simp [W, histUpTo_apply, slippageCov_apply, slippageCovAux_zero, slippageBaselineCov_apply,
        zeroAtSlotA0, h0, h1']
    let pA : ℝ := Real.sigmoid (1 - 2 * boolIndReal (w 0).1 + boolIndReal (w 0).2 +
      boolIndReal (w 0).1 * boolIndReal (w 0).2)
    let EV : Set (ℕ → ℝ) := W ⁻¹' {w}
    let EVX : Set (ℕ → ℝ) := EV ∩ X ⁻¹' A
    let EUZ : Set ℝ := {u : ℝ | (decide (u ≤ pA) : SlippageActSpace 0) ∈ B}
    have hEV_meas : MeasurableSet EV := hW (measurableSet_singleton w)
    have hEVX_meas : MeasurableSet EVX := hEV_meas.inter hXA
    have hEUZ_meas : MeasurableSet EUZ := by
      have hmeas : Measurable (fun u : ℝ ↦ (decide (u ≤ pA) : SlippageActSpace 0)) := by
        have h1 : (fun u : ℝ ↦ decide (u ≤ pA)) = fun u ↦ if u ≤ pA then true else false := by
          ext u; by_cases h : u ≤ pA <;> simp [h]
        exact h1 ▸ Measurable.ite measurableSet_Iic measurable_const measurable_const
      exact hmeas (MeasurableSet.of_discrete (s := B))
    have heq_W : W ⁻¹' {w} = zeroAtSlotA0 ⁻¹' EV := by
      ext x; simp only [EV, mem_preimage, hW_eq]
    have heq_X : W ⁻¹' {w} ∩ X ⁻¹' A = zeroAtSlotA0 ⁻¹' EVX := by
      ext x; simp only [EVX, EV, mem_inter_iff, mem_preimage, hW_eq, hX_eq]
    have hZ_w : ∀ x, W x = w → (Z x ∈ B ↔ x slotA0 ∈ EUZ) := by
      intro x hx
      have hcov : slippageBaselineCov x = w 0 := by
        have hx0 := congrFun hx 0
        simpa [W, histUpTo_apply] using hx0
      have hz : Z x = (decide (x slotA0 ≤ pA) : SlippageActSpace 0) := by
        dsimp only [Z, pA]
        rw [slippageAct_zero, slippageAct0_apply, hcov]
      simp only [EUZ, mem_ofPred_eq, hz]
      exact Iff.rfl
    have heq_Z : W ⁻¹' {w} ∩ Z ⁻¹' B = zeroAtSlotA0 ⁻¹' EV ∩ (fun x ↦ x slotA0) ⁻¹' EUZ := by
      ext x
      simp only [EV, mem_inter_iff, mem_preimage, mem_singleton_iff, hW_eq]
      exact ⟨fun ⟨hxW, hxB⟩ ↦ ⟨hxW, (hZ_w x hxW).mp hxB⟩,
        fun ⟨hxW, hxU⟩ ↦ ⟨hxW, (hZ_w x hxW).mpr hxU⟩⟩
    have heq_XZ : W ⁻¹' {w} ∩ (X ⁻¹' A ∩ Z ⁻¹' B) =
        zeroAtSlotA0 ⁻¹' EVX ∩ (fun x ↦ x slotA0) ⁻¹' EUZ := by
      ext x
      simp only [EVX, EV, mem_inter_iff, mem_preimage, mem_singleton_iff, hW_eq, hX_eq]
      refine ⟨fun ⟨hxW, hxA, hxB⟩ ↦ ⟨⟨hxW, hxA⟩, (hZ_w x hxW).mp hxB⟩,
        fun ⟨⟨hxW, hxA⟩, hxU⟩ ↦ ⟨hxW, hxA, (hZ_w x hxW).mpr hxU⟩⟩
    have hind1 : slippageMeasure.real (zeroAtSlotA0 ⁻¹' EV ∩ (fun x ↦ x slotA0) ⁻¹' EUZ) =
        slippageMeasure.real (zeroAtSlotA0 ⁻¹' EV) *
          slippageMeasure.real ((fun x ↦ x slotA0) ⁻¹' EUZ) := by
      simp only [measureReal_def,
        indepFun_zeroAtSlotA0.measure_inter_preimage_eq_mul _ _ hEV_meas hEUZ_meas,
        ENNReal.toReal_mul]
    have hind2 : slippageMeasure.real (zeroAtSlotA0 ⁻¹' EVX ∩ (fun x ↦ x slotA0) ⁻¹' EUZ) =
        slippageMeasure.real (zeroAtSlotA0 ⁻¹' EVX) *
          slippageMeasure.real ((fun x ↦ x slotA0) ⁻¹' EUZ) := by
      simp only [measureReal_def,
        indepFun_zeroAtSlotA0.measure_inter_preimage_eq_mul _ _ hEVX_meas hEUZ_meas,
        ENNReal.toReal_mul]
    rw [heq_XZ, heq_X, heq_Z, heq_W, hind1, hind2]
    ring

/-- Conditional treatment exchangeability for natural censoring (`CondTreatmentExchangeableNat`,
Assumption 2.2a) holds for all `(α, γ, g, K)` because `A₀` depends on `slotA0` while
`slippageSurvNat α γ g` uses fixed `g 0` and avoids `slotA0`. -/
theorem condTreatmentExchangeableNat_slippage (α γ : ℝ) (g : (m : ℕ) → SlippageActSpace m)
    (K : ℕ) :
    CondTreatmentExchangeableNat slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv α γ) (slippageSurvNat α γ) g K := by
  rw [condTreatmentExchangeableNat_iff]
  intro k hk1 _
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · simp only [Nat.sub_self,
      stratumSurvUncens_zero_eq_univ (isSurvivalProcess_slippageSurv α γ)
        (isMonotoneCensoring_slippageCens γ) g]
    refine condIndepOn_univ_act0_of_zeroAtSlotA0
      (measurable_futureFrom (measurable_slippageSurvNat α γ g) 1 K) fun ω ↦ ?_
    funext m; simp only [futureFrom_apply]
    exact slippageSurvNat_zeroAtSlotA0 α γ g m.1.1 ω
  · obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
    rw [condIndepOn_def, hm]
    exact condIndepFun_const_right _ ()

/-- Uncensored-free conditional treatment exchangeability (`CondTreatmentExchangeableUncensFree`,
Assumption 2.2b) holds for all `(α, γ, g, K)`. -/
theorem condTreatmentExchangeableUncensFree_slippage (α γ : ℝ)
    (g : (m : ℕ) → SlippageActSpace m) (K : ℕ) :
    CondTreatmentExchangeableUncensFree slippageMeasure slippageCov slippageAct
      (slippageSurv α γ) (slippageSurvNat α γ) g K := by
  rw [condTreatmentExchangeableUncensFree_iff]
  intro k hk1 hkK
  rcases eq_or_lt_of_le hk1 with rfl | hk2
  · have hadh0 : stratumSurvAdherent slippageAct (slippageSurv α γ) g 0 = univ := by
      ext ω
      simp only [mem_stratumSurvAdherent_iff, mem_univ, iff_true]
      refine ⟨fun i hi ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩
      obtain rfl : i = 0 := by omega
      simp
    have hunc0 : stratumSurvUncens slippageAct (slippageCens γ) (slippageSurv α γ) g 0 = univ :=
      stratumSurvUncens_zero_eq_univ (isSurvivalProcess_slippageSurv α γ)
        (isMonotoneCensoring_slippageCens γ) g
    have hex := (condTreatmentExchangeableNat_iff.mp
      (condTreatmentExchangeableNat_slippage α γ g K)) 1 le_rfl hkK
    simpa [Nat.sub_self, hadh0, hunc0] using hex
  · obtain ⟨m, hm⟩ : ∃ m, k - 1 = m + 1 := ⟨k - 2, by omega⟩
    rw [condIndepOn_def, hm]
    exact condIndepFun_const_right _ ()

end NatTreatmentExchangeability

/-! ### 2. Section 7 separation, assumption violations, and monotonicity in $\gamma$ -/

section SlippageGapTheorems

private lemma measureReal_lt_of_cylinder {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {E₁ E₂ C : Set Ω} (hE₁ : MeasurableSet E₁) (hE₂ : MeasurableSet E₂)
    (hsub : E₁ ⊆ E₂) (hCsub : ∀ ω ∈ C, ω ∈ E₂ ∧ ω ∉ E₁) (hCpos : 0 < P.real C) :
    P.real E₁ < P.real E₂ := by
  have hdisj : Disjoint E₁ (E₂ \ E₁) := disjoint_sdiff_self_right
  have hadd := measureReal_union (μ := P) hdisj (hE₂.diff hE₁)
  rw [union_sdiff_cancel hsub] at hadd
  have hle : P.real C ≤ P.real (E₂ \ E₁) := measureReal_mono fun ω hω ↦ hCsub ω hω
  linarith

private lemma slippageSurvProb_lower_elim (α : ℝ) (l : Bool × Bool) :
    Real.sigmoid (-1) ≤ slippageSurvProb α true l false := by
  rw [slippageSurvProb_def]
  refine Real.sigmoid_strictMono.monotone ?_
  cases l.1 <;> cases l.2 <;> norm_num

private lemma slippageSurvProb_lower_nat {α : ℝ} (hα : α ≤ 0) (l : Bool × Bool) (c : Bool) :
    Real.sigmoid (-1 + α) ≤ slippageSurvProb α true l c := by
  rw [slippageSurvProb_def]
  refine Real.sigmoid_strictMono.monotone ?_
  cases l.1 <;> cases l.2 <;> cases c <;> simp <;> linarith

/-- Under $\mathcal{M}_1$, the joint-intervention estimand $\Psi_1^g(k)$ is identified by Robins's
longitudinal $g$-formula for every $(\alpha, \gamma) \in \mathbb{R}^2$ and every $k \le K$. -/
theorem psi1_eq_gFormula_slippage (α γ : ℝ) {K k : ℕ} (hk : k ≤ K) :
    psi1 slippageMeasure (slippageSurvElim α) slippageRegime k =
      gFormula slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv α γ)
        slippageRegime k :=
  psi1_eq_gFormula_of_isInClassM1 (isSurvivalProcess_slippageSurv α γ)
    (isSurvivalProcess_slippageSurvElim α slippageRegime)
    (isMonotoneCensoring_slippageCens γ) measurable_slippageCov measurable_slippageAct
    (measurable_slippageCens γ) (measurable_slippageSurv α γ)
    (measurable_slippageSurvElim α slippageRegime) (isInClassM1_slippage α γ K) hk

/-- At $\alpha = 0$ (no direct effect of censoring on survival), $\Psi_1^g(k) = \Psi_2^g(k) =
\mathrm{gFormula}(k)$ for every $\gamma \in \mathbb{R}$ and $k \le K$ (`newmain.tex:819`). -/
theorem psi1_eq_psi2_eq_gFormula_slippage_zero (γ : ℝ) {K k : ℕ} (hk : k ≤ K) :
    psi2 slippageMeasure (slippageSurvNat 0 γ) slippageRegime k =
        gFormula slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv 0 γ)
          slippageRegime k ∧
      psi1 slippageMeasure (slippageSurvElim 0) slippageRegime k =
        psi2 slippageMeasure (slippageSurvNat 0 γ) slippageRegime k := by
  have h := psi2_eq_gFormula_of_isInClassM2 (isSurvivalProcess_slippageSurv 0 γ)
    (isSurvivalProcess_slippageSurvElim 0 slippageRegime)
    (isSurvivalProcess_slippageSurvNat 0 γ slippageRegime)
    (isMonotoneCensoring_slippageCens γ) measurable_slippageCov measurable_slippageAct
    (measurable_slippageCens γ) (measurable_slippageSurv 0 γ)
    (measurable_slippageSurvNat 0 γ slippageRegime) (isInClassM2_slippage_zero γ K) hk
  exact ⟨h.1, h.2.trans h.1.symm⟩

/-- When $\alpha \le 0$, natural-censoring survival never exceeds censoring-eliminated survival:
$\Psi_2^g(k) \le \Psi_1^g(k)$ (`newmain.tex:830`). -/
theorem psi2_le_psi1_slippage {α : ℝ} (hα : α ≤ 0) (γ : ℝ) (k : ℕ) :
    psi2 slippageMeasure (slippageSurvNat α γ) slippageRegime k ≤
      psi1 slippageMeasure (slippageSurvElim α) slippageRegime k := by
  rw [psi2_eq_measureReal (measurable_slippageSurvNat α γ slippageRegime k),
    psi1_eq_measureReal (measurable_slippageSurvElim α slippageRegime k)]
  exact measureReal_mono fun ω hω ↦ slippageSurvNat_imp_elim_of_nonpos hα γ slippageRegime hω

/-- Strict identity slippage separation (`newmain.tex:741,819-830`): whenever $\alpha < 0$ and
$1 \le k$, $\Psi_2^g(k) < \Psi_1^g(k)$ strictly for every $\gamma \in \mathbb{R}$. -/
theorem psi2_lt_psi1_slippage_of_neg {α : ℝ} (hα : α < 0) (γ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    psi2 slippageMeasure (slippageSurvNat α γ) slippageRegime k <
      psi1 slippageMeasure (slippageSurvElim α) slippageRegime k := by
  rw [psi2_eq_measureReal (measurable_slippageSurvNat α γ slippageRegime k),
    psi1_eq_measureReal (measurable_slippageSurvElim α slippageRegime k)]
  let E₁ : Set (ℕ → ℝ) := {ω | slippageSurvNat α γ slippageRegime k ω = true}
  let E₂ : Set (ℕ → ℝ) := {ω | slippageSurvElim α slippageRegime k ω = true}
  have hE₁ : MeasurableSet E₁ :=
    measurable_slippageSurvNat α γ slippageRegime k (measurableSet_singleton true)
  have hE₂ : MeasurableSet E₂ :=
    measurable_slippageSurvElim α slippageRegime k (measurableSet_singleton true)
  let pC := slippageCensProb γ true (true, true)
  let qT := slippageSurvProb α true (true, true) true
  let qF := slippageSurvProb α true (true, true) false
  let a : ℕ → ℝ := fun i ↦ if i = 8 then qT else 0
  let b : ℕ → ℝ := fun i ↦
    if i = 0 then 1 / 2
    else if i = 1 then 1 / 2
    else if i = 7 then pC
    else if i = 8 then qF
    else Real.sigmoid (-1)
  let S : Finset ℕ := {slotL10, slotL20, slotC 1} ∪ (Finset.Icc 1 k).image slotY
  let C : Set (ℕ → ℝ) := Set.pi S fun i ↦ Ioc (a i) (b i)
  have hpC_pos : 0 < pC := by dsimp only [pC]; rw [slippageCensProb_def]; exact Real.sigmoid_pos _
  have hpC_le : pC ≤ 1 := by dsimp only [pC]; rw [slippageCensProb_def]; exact Real.sigmoid_le_one _
  have hqT_nonneg : 0 ≤ qT := by
    dsimp only [qT]; rw [slippageSurvProb_def]; exact Real.sigmoid_nonneg _
  have hqTF : qT < qF := slippageSurvProb_lt_false_of_neg hα true (true, true)
  have hqF_le : qF ≤ 1 := by
    dsimp only [qF]; rw [slippageSurvProb_def]; exact Real.sigmoid_le_one _
  have hCpos : 0 < slippageMeasure.real C := by
    refine slippageMeasure_pi_Ioc_pos (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · by_cases h8 : i = 8 <;> simp [a, h8, hqT_nonneg]
    · by_cases h0 : i = 0
      · simp [a, b, h0]
      · by_cases h1 : i = 1
        · simp [a, b, h1]
        · by_cases h7 : i = 7
          · simp [a, b, h7, hpC_pos]
          · by_cases h8 : i = 8
            · simp [a, b, h8, hqTF]
            · simp [a, b, h0, h1, h7, h8, Real.sigmoid_pos]
    · by_cases h0 : i = 0
      · simp [b, h0]; norm_num
      · by_cases h1 : i = 1
        · simp [b, h1]; norm_num
        · by_cases h7 : i = 7
          · simp [b, h7, hpC_le]
          · by_cases h8 : i = 8
            · simp [b, h8, hqF_le]
            · simp [b, h0, h1, h7, h8, Real.sigmoid_le_one]
  refine measureReal_lt_of_cylinder hE₁ hE₂
    (fun ω hω ↦ slippageSurvNat_imp_elim_of_nonpos hα.le γ slippageRegime hω)
    (fun ω hω ↦ ?_) hCpos
  have hl10 : ω slotL10 ≤ 1 / 2 := by
    have hmem := hω slotL10 (by simp [S])
    have hs : slotL10 = 0 := slotL10_def
    simpa [hs, a, b] using hmem.2
  have hl20 : ω slotL20 ≤ 1 / 2 := by
    have hmem := hω slotL20 (by simp [S])
    have hs : slotL20 = 1 := slotL20_def
    simpa [hs, a, b] using hmem.2
  have hbase : slippageBaselineCov ω = (true, true) := by
    rw [slippageBaselineCov_apply, decide_eq_true hl10, decide_eq_true hl20]
  have hc1_le : ω (slotC 1) ≤ pC := by
    have hmem := hω (slotC 1) (by simp [S])
    have hs : slotC 1 = 7 := by rw [slotC_def]
    simpa [hs, a, b] using hmem.2
  have hc1 : slippageCensAux γ true 1 ω = true := by
    rw [slippageCensAux_succ, slippageCensAux_zero]
    simp [slippageCovAux_zero, hbase, pC, hc1_le]
  have hy1 : qT < ω (slotY 1) ∧ ω (slotY 1) ≤ qF := by
    have hmem := hω (slotY 1) (Finset.mem_union_right _
      (Finset.mem_image_of_mem slotY (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)))
    have hs : slotY 1 = 8 := by rw [slotY_def]
    simpa [hs, a, b] using hmem
  have hg0 : (slippageRegime 0 : Bool) = true := slippageRegime_zero
  have helim : ∀ m, 1 ≤ m → m ≤ k → slippageSurvElim α slippageRegime m ω = true := by
    intro m hm1 hmk
    induction m, hm1 using Nat.le_induction with
    | base =>
        rw [slippageSurvElim_succ, slippageSurvElim_zero]
        simp [hg0, hbase, qF, hy1.2]
    | succ j hj1 ih =>
        have hjm : slippageSurvElim α slippageRegime j ω = true := ih (by omega)
        have hmem := hω (slotY (j + 1)) (Finset.mem_union_right _
          (Finset.mem_image_of_mem slotY (Finset.mem_Icc.mpr ⟨by omega, hmk⟩)))
        have hs0 : slotY (j + 1) ≠ 0 := by rw [slotY_def]; omega
        have hs1 : slotY (j + 1) ≠ 1 := by rw [slotY_def]; omega
        have hs7 : slotY (j + 1) ≠ 7 := by rw [slotY_def]; omega
        have hs8 : slotY (j + 1) ≠ 8 := by rw [slotY_def]; omega
        have hyle : ω (slotY (j + 1)) ≤ Real.sigmoid (-1) := by
          simpa [b, hs0, hs1, hs7, hs8] using hmem.2
        rw [slippageSurvElim_succ, hjm]
        simp only [↓reduceIte, decide_eq_true_eq]
        have hprob := slippageSurvProb_lower_elim α (slippageCovAux true j ω)
        have heq : slippageSurvProb α (slippageRegime 0) (slippageCovAux (slippageRegime 0) j ω)
            false = slippageSurvProb α true (slippageCovAux true j ω) false := by
          congr 2
        rw [heq]
        exact hyle.trans hprob
  have hnat1 : slippageSurvNat α γ slippageRegime 1 ω = false := by
    rw [slippageSurvNat_succ, slippageSurvNat_zero]
    have heq : slippageSurvProb α (slippageRegime 0) (slippageCovAux (slippageRegime 0) 0 ω)
        (slippageCensAux γ (slippageRegime 0) 1 ω) = qT := by
      have h0 : (slippageRegime 0 : Bool) = true := slippageRegime_zero
      change slippageSurvProb α (slippageRegime 0 : Bool)
        (slippageCovAux (slippageRegime 0 : Bool) 0 ω)
        (slippageCensAux γ (slippageRegime 0 : Bool) 1 ω) = qT
      rw [h0, slippageCovAux_zero, hbase, hc1]
    simp only [↓reduceIte, heq, decide_eq_false_iff_not, not_le]
    exact hy1.1
  have hnatk : slippageSurvNat α γ slippageRegime k ω = false :=
    (isSurvivalProcess_slippageSurvNat α γ slippageRegime).eq_false_of_le hk hnat1
  refine ⟨helim k hk le_rfl, ?_⟩
  simp [hnatk]

/-- Identity slippage failure of the $g$-formula (`newmain.tex:741,824`): when $\alpha < 0$ and
$1 \le k \le K$, $\Psi_2^g(k)$ is strictly smaller than the $g$-formula (which identifies
$\Psi_1^g(k)$). -/
theorem psi2_ne_gFormula_slippage_of_neg {α : ℝ} (hα : α < 0) (γ : ℝ) {K k : ℕ}
    (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    psi2 slippageMeasure (slippageSurvNat α γ) slippageRegime k ≠
      gFormula slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv α γ)
        slippageRegime k := by
  rw [← psi1_eq_gFormula_slippage α γ hkK]
  exact (psi2_lt_psi1_slippage_of_neg hα γ hk1).ne

/-- Violation of right-censoring event irrelevance for $\alpha < 0$ and $1 \le k$. -/
theorem not_rightCensoringIrrelevance_slippage_of_neg {α : ℝ} (hα : α < 0) (γ : ℝ) {k : ℕ}
    (hk : 1 ≤ k) :
    ¬ RightCensoringIrrelevance slippageMeasure (slippageSurvElim α) (slippageSurvNat α γ)
      slippageRegime k := fun hirr ↦
  (psi2_lt_psi1_slippage_of_neg hα γ hk).ne' (psi1_eq_psi2_of_irrelevance hirr)

/-- When $\alpha < 0$ and $1 \le K$, the Section 7 mechanism falls outside $\mathcal{M}_2$
(`newmain.tex:741`). -/
theorem not_isInClassM2_slippage_of_neg {α : ℝ} (hα : α < 0) (γ : ℝ) {K : ℕ} (hK : 1 ≤ K) :
    ¬ IsInClassM2 slippageMeasure slippageCov slippageAct (slippageCens γ) (slippageSurv α γ)
      (slippageSurvElim α) slippageCovNat (slippageCensNat γ) (slippageSurvNat α γ)
      slippageRegime K := fun hM2 ↦
  not_rightCensoringIrrelevance_slippage_of_neg hα γ le_rfl ((isInClassM2_iff.mp hM2).1 1 le_rfl hK)

/-- When $\alpha < 0$ and $1 \le K$, counterfactual conditional independent $\Delta_k$
(`CondIndepNonObsNat`, Assumption 2.1a) fails (`newmain.tex:740-741`). -/
theorem not_condIndepNonObsNat_slippage_of_neg {α : ℝ} (hα : α < 0) (γ : ℝ) {K : ℕ}
    (hK : 1 ≤ K) :
    ¬ CondIndepNonObsNat slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv α γ) (slippageSurvNat α γ) slippageRegime K := fun hCI ↦
  psi2_ne_gFormula_slippage_of_neg hα γ le_rfl hK
    (psi2_eq_gFormula_of_nuisanceAssumptions (isSurvivalProcess_slippageSurv α γ)
      (isSurvivalProcess_slippageSurvNat α γ slippageRegime) (isMonotoneCensoring_slippageCens γ)
      measurable_slippageCov measurable_slippageAct (measurable_slippageCens γ)
      (measurable_slippageSurv α γ) (measurable_slippageSurvNat α γ slippageRegime)
      (hasSequentialPositivity_slippage α γ slippageRegime K) hCI
      (condTreatmentExchangeableNat_slippage α γ slippageRegime K)
      (isConsistentNat_slippage α γ slippageRegime K) hK)

/-- When $\alpha < 0$ and $1 \le K$, the Section 7 mechanism falls outside $\mathcal{M}_2'$
(`newmain.tex:733,740-741`). -/
theorem not_isInClassM2Prime_slippage_of_neg {α : ℝ} (hα : α < 0) (γ : ℝ) {K : ℕ}
    (hK : 1 ≤ K) :
    ¬ IsInClassM2Prime slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv α γ) slippageCovNat (slippageCensNat γ) (slippageSurvNat α γ)
      slippageRegime K := fun hM2' ↦
  psi2_ne_gFormula_slippage_of_neg hα γ le_rfl hK
    (psi2_eq_gFormula_of_isInClassM2Prime (isSurvivalProcess_slippageSurv α γ)
      (isSurvivalProcess_slippageSurvNat α γ slippageRegime) (isMonotoneCensoring_slippageCens γ)
      measurable_slippageCov measurable_slippageAct (measurable_slippageCens γ)
      (measurable_slippageSurv α γ) (measurable_slippageSurvNat α γ slippageRegime) hM2' hK)

/-- When $\alpha < 0$ and $1 \le K$, factual conditional independent $\Delta_k$
(`CondIndepNonObsFactual`, Assumption 2.1b) fails (`newmain.tex:740-741`). -/
theorem not_condIndepNonObsFactual_slippage_of_neg {α : ℝ} (hα : α < 0) (γ : ℝ) {K : ℕ}
    (hK : 1 ≤ K) :
    ¬ CondIndepNonObsFactual slippageMeasure slippageCov slippageAct (slippageCens γ)
      (slippageSurv α γ) K := fun hCI ↦
  not_isInClassM2Prime_slippage_of_neg hα γ hK
    (isInClassM2Prime_iff.mpr
      ⟨hasSequentialPositivity_slippage α γ slippageRegime K, hCI,
        condTreatmentExchangeableUncensFree_slippage α γ slippageRegime K,
        isConsistentNat_slippage α γ slippageRegime K⟩)

/-- For $\alpha \le 0$, $\Psi_2^g(k)$ is antitone in the censoring-rate parameter $\gamma$
(`newmain.tex:820-822`, Figures 6--7). -/
theorem psi2_antitone_gamma_slippage {α γ₁ γ₂ : ℝ} (hα : α ≤ 0) (hγ : γ₁ ≤ γ₂) (k : ℕ) :
    psi2 slippageMeasure (slippageSurvNat α γ₂) slippageRegime k ≤
      psi2 slippageMeasure (slippageSurvNat α γ₁) slippageRegime k := by
  rw [psi2_eq_measureReal (measurable_slippageSurvNat α γ₂ slippageRegime k),
    psi2_eq_measureReal (measurable_slippageSurvNat α γ₁ slippageRegime k)]
  exact measureReal_mono fun ω hω ↦ slippageSurvNat_antitone_gamma hα hγ slippageRegime hω

/-- Strict monotonicity of $\Psi_2^g(k)$ in the censoring-rate parameter $\gamma$
(`newmain.tex:820-822`, Figure 7): whenever $\alpha < 0$, $\gamma_1 < \gamma_2$, and $1 \le k$,
$\Psi_2^g(k; \gamma_2) < \Psi_2^g(k; \gamma_1)$. -/
theorem psi2_strictAnti_gamma_slippage_of_neg {α γ₁ γ₂ : ℝ} (hα : α < 0) (hγ : γ₁ < γ₂)
    {k : ℕ} (hk : 1 ≤ k) :
    psi2 slippageMeasure (slippageSurvNat α γ₂) slippageRegime k <
      psi2 slippageMeasure (slippageSurvNat α γ₁) slippageRegime k := by
  rw [psi2_eq_measureReal (measurable_slippageSurvNat α γ₂ slippageRegime k),
    psi2_eq_measureReal (measurable_slippageSurvNat α γ₁ slippageRegime k)]
  let E₁ : Set (ℕ → ℝ) := {ω | slippageSurvNat α γ₂ slippageRegime k ω = true}
  let E₂ : Set (ℕ → ℝ) := {ω | slippageSurvNat α γ₁ slippageRegime k ω = true}
  have hE₁ : MeasurableSet E₁ :=
    measurable_slippageSurvNat α γ₂ slippageRegime k (measurableSet_singleton true)
  have hE₂ : MeasurableSet E₂ :=
    measurable_slippageSurvNat α γ₁ slippageRegime k (measurableSet_singleton true)
  let pC₁ := slippageCensProb γ₁ true (true, true)
  let pC₂ := slippageCensProb γ₂ true (true, true)
  let qT := slippageSurvProb α true (true, true) true
  let qF := slippageSurvProb α true (true, true) false
  let a : ℕ → ℝ := fun i ↦ if i = 7 then pC₁ else if i = 8 then qT else 0
  let b : ℕ → ℝ := fun i ↦
    if i = 0 then 1 / 2
    else if i = 1 then 1 / 2
    else if i = 7 then pC₂
    else if i = 8 then qF
    else Real.sigmoid (-1 + α)
  let S : Finset ℕ := {slotL10, slotL20, slotC 1} ∪ (Finset.Icc 1 k).image slotY
  let C : Set (ℕ → ℝ) := Set.pi S fun i ↦ Ioc (a i) (b i)
  have hpC₁_nonneg : 0 ≤ pC₁ := by
    dsimp only [pC₁]; rw [slippageCensProb_def]; exact Real.sigmoid_nonneg _
  have hpC₁₂ : pC₁ < pC₂ := slippageCensProb_strictMono_gamma hγ true (true, true)
  have hpC₂_le : pC₂ ≤ 1 := by
    dsimp only [pC₂]; rw [slippageCensProb_def]; exact Real.sigmoid_le_one _
  have hqT_nonneg : 0 ≤ qT := by
    dsimp only [qT]; rw [slippageSurvProb_def]; exact Real.sigmoid_nonneg _
  have hqTF : qT < qF := slippageSurvProb_lt_false_of_neg hα true (true, true)
  have hqF_le : qF ≤ 1 := by
    dsimp only [qF]; rw [slippageSurvProb_def]; exact Real.sigmoid_le_one _
  have hCpos : 0 < slippageMeasure.real C := by
    refine slippageMeasure_pi_Ioc_pos (fun i _ ↦ ?_) (fun i _ ↦ ?_) (fun i _ ↦ ?_)
    · by_cases h7 : i = 7
      · simp [a, h7, hpC₁_nonneg]
      · by_cases h8 : i = 8 <;> simp [a, h7, h8, hqT_nonneg]
    · by_cases h0 : i = 0
      · simp [a, b, h0]
      · by_cases h1 : i = 1
        · simp [a, b, h1]
        · by_cases h7 : i = 7
          · simp [a, b, h7, hpC₁₂]
          · by_cases h8 : i = 8
            · simp [a, b, h8, hqTF]
            · simp [a, b, h0, h1, h7, h8, Real.sigmoid_pos]
    · by_cases h0 : i = 0
      · simp [b, h0]; norm_num
      · by_cases h1 : i = 1
        · simp [b, h1]; norm_num
        · by_cases h7 : i = 7
          · simp [b, h7, hpC₂_le]
          · by_cases h8 : i = 8
            · simp [b, h8, hqF_le]
            · simp [b, h0, h1, h7, h8, Real.sigmoid_le_one]
  refine measureReal_lt_of_cylinder hE₁ hE₂
    (fun ω hω ↦ slippageSurvNat_antitone_gamma hα.le hγ.le slippageRegime hω)
    (fun ω hω ↦ ?_) hCpos
  have hl10 : ω slotL10 ≤ 1 / 2 := by
    have hmem := hω slotL10 (by simp [S])
    have hs : slotL10 = 0 := slotL10_def
    simpa [hs, a, b] using hmem.2
  have hl20 : ω slotL20 ≤ 1 / 2 := by
    have hmem := hω slotL20 (by simp [S])
    have hs : slotL20 = 1 := slotL20_def
    simpa [hs, a, b] using hmem.2
  have hbase : slippageBaselineCov ω = (true, true) := by
    rw [slippageBaselineCov_apply, decide_eq_true hl10, decide_eq_true hl20]
  have hc1_bounds : pC₁ < ω (slotC 1) ∧ ω (slotC 1) ≤ pC₂ := by
    have hmem := hω (slotC 1) (by simp [S])
    have hs : slotC 1 = 7 := by rw [slotC_def]
    simpa [hs, a, b] using hmem
  have hc1_γ₁ : slippageCensAux γ₁ true 1 ω = false := by
    rw [slippageCensAux_succ, slippageCensAux_zero]
    simp [slippageCovAux_zero, hbase, pC₁, hc1_bounds.1]
  have hc1_γ₂ : slippageCensAux γ₂ true 1 ω = true := by
    rw [slippageCensAux_succ, slippageCensAux_zero]
    simp [slippageCovAux_zero, hbase, pC₂, hc1_bounds.2]
  have hy1 : qT < ω (slotY 1) ∧ ω (slotY 1) ≤ qF := by
    have hmem := hω (slotY 1) (Finset.mem_union_right _
      (Finset.mem_image_of_mem slotY (Finset.mem_Icc.mpr ⟨le_rfl, hk⟩)))
    have hs : slotY 1 = 8 := by rw [slotY_def]
    simpa [hs, a, b] using hmem
  have hnat_γ₁ : ∀ m, 1 ≤ m → m ≤ k → slippageSurvNat α γ₁ slippageRegime m ω = true := by
    intro m hm1 hmk
    induction m, hm1 using Nat.le_induction with
    | base =>
        rw [slippageSurvNat_succ, slippageSurvNat_zero]
        have heq : slippageSurvProb α (slippageRegime 0) (slippageCovAux (slippageRegime 0) 0 ω)
            (slippageCensAux γ₁ (slippageRegime 0) 1 ω) = qF := by
          have h0 : (slippageRegime 0 : Bool) = true := slippageRegime_zero
          change slippageSurvProb α (slippageRegime 0 : Bool)
            (slippageCovAux (slippageRegime 0 : Bool) 0 ω)
            (slippageCensAux γ₁ (slippageRegime 0 : Bool) 1 ω) = qF
          rw [h0, slippageCovAux_zero, hbase, hc1_γ₁]
        simp only [↓reduceIte, heq, decide_eq_true_eq]
        exact hy1.2
    | succ j hj1 ih =>
        have hjm : slippageSurvNat α γ₁ slippageRegime j ω = true := ih (by omega)
        have hmem := hω (slotY (j + 1)) (Finset.mem_union_right _
          (Finset.mem_image_of_mem slotY (Finset.mem_Icc.mpr ⟨by omega, hmk⟩)))
        have hs0 : slotY (j + 1) ≠ 0 := by rw [slotY_def]; omega
        have hs1 : slotY (j + 1) ≠ 1 := by rw [slotY_def]; omega
        have hs7 : slotY (j + 1) ≠ 7 := by rw [slotY_def]; omega
        have hs8 : slotY (j + 1) ≠ 8 := by rw [slotY_def]; omega
        have hyle : ω (slotY (j + 1)) ≤ Real.sigmoid (-1 + α) := by
          simpa [b, hs0, hs1, hs7, hs8] using hmem.2
        rw [slippageSurvNat_succ, hjm]
        simp only [↓reduceIte, decide_eq_true_eq]
        have h0 : (slippageRegime 0 : Bool) = true := slippageRegime_zero
        have heq : slippageSurvProb α (slippageRegime 0) (slippageCovAux (slippageRegime 0) j ω)
            (slippageCensAux γ₁ (slippageRegime 0) (j + 1) ω) =
            slippageSurvProb α true (slippageCovAux true j ω)
              (slippageCensAux γ₁ true (j + 1) ω) := by
          congr 2
        rw [heq]
        exact hyle.trans (slippageSurvProb_lower_nat hα.le _ _)
  have hnat_γ₂_1 : slippageSurvNat α γ₂ slippageRegime 1 ω = false := by
    rw [slippageSurvNat_succ, slippageSurvNat_zero]
    have heq : slippageSurvProb α (slippageRegime 0) (slippageCovAux (slippageRegime 0) 0 ω)
        (slippageCensAux γ₂ (slippageRegime 0) 1 ω) = qT := by
      have h0 : (slippageRegime 0 : Bool) = true := slippageRegime_zero
      change slippageSurvProb α (slippageRegime 0 : Bool)
        (slippageCovAux (slippageRegime 0 : Bool) 0 ω)
        (slippageCensAux γ₂ (slippageRegime 0 : Bool) 1 ω) = qT
      rw [h0, slippageCovAux_zero, hbase, hc1_γ₂]
    simp only [↓reduceIte, heq, decide_eq_false_iff_not, not_le]
    exact hy1.1
  have hnat_γ₂ : slippageSurvNat α γ₂ slippageRegime k ω = false :=
    (isSurvivalProcess_slippageSurvNat α γ₂ slippageRegime).eq_false_of_le hk hnat_γ₂_1
  refine ⟨hnat_γ₁ k hk le_rfl, ?_⟩
  simp [hnat_γ₂]

/-- Strict growth of the identity-slippage gap $\Psi_1^g(k) - \Psi_2^g(k)$ as censoring increases
($\gamma_1 < \gamma_2$) when $\alpha < 0$ and $1 \le k$ (`newmain.tex:820-822`, Figures 6--7). -/
theorem slippageGap_strictMono_gamma_of_neg {α γ₁ γ₂ : ℝ} (hα : α < 0) (hγ : γ₁ < γ₂)
    {k : ℕ} (hk : 1 ≤ k) :
    psi1 slippageMeasure (slippageSurvElim α) slippageRegime k -
        psi2 slippageMeasure (slippageSurvNat α γ₁) slippageRegime k <
      psi1 slippageMeasure (slippageSurvElim α) slippageRegime k -
        psi2 slippageMeasure (slippageSurvNat α γ₂) slippageRegime k :=
  sub_lt_sub_left (psi2_strictAnti_gamma_slippage_of_neg hα hγ hk) _

/-- Horizon-5 parameter-regime summary matching Section 7 (`newmain.tex:759,808,814,820,822`):
at $\alpha = -2$ and $\gamma_1 = -3 < \gamma_2 = -2$, across every $k \in \{1, \dots, 5\}$,
$\Psi_2^g(k; -2) < \Psi_2^g(k; -3) < \Psi_1^g(k) = \mathrm{gFormula}(k; -3) =
\mathrm{gFormula}(k; -2)$. -/
theorem slippage_five_negTwo_chain {k : ℕ} (hk1 : 1 ≤ k) (hk5 : k ≤ 5) :
    psi2 slippageMeasure (slippageSurvNat (-2) (-2)) slippageRegime k <
        psi2 slippageMeasure (slippageSurvNat (-2) (-3)) slippageRegime k ∧
      psi2 slippageMeasure (slippageSurvNat (-2) (-3)) slippageRegime k <
        psi1 slippageMeasure (slippageSurvElim (-2)) slippageRegime k ∧
      psi1 slippageMeasure (slippageSurvElim (-2)) slippageRegime k =
        gFormula slippageMeasure slippageCov slippageAct (slippageCens (-3))
          (slippageSurv (-2) (-3)) slippageRegime k ∧
      psi1 slippageMeasure (slippageSurvElim (-2)) slippageRegime k =
        gFormula slippageMeasure slippageCov slippageAct (slippageCens (-2))
          (slippageSurv (-2) (-2)) slippageRegime k :=
  ⟨psi2_strictAnti_gamma_slippage_of_neg (by norm_num) (by norm_num) hk1,
    psi2_lt_psi1_slippage_of_neg (by norm_num) (-3) hk1,
    psi1_eq_gFormula_slippage (-2) (-3) hk5,
    psi1_eq_gFormula_slippage (-2) (-2) hk5⟩

end SlippageGapTheorems

end

end Papers.arxiv_2511_17379
