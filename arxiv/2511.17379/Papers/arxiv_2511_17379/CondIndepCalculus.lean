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

public import Papers.arxiv_2511_17379.Assumptions

import PaperLib.Probability.Kernel.SharedCondLaw
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import TauCeti.Probability.Independence.Conditional

/-!
# Conditional Independence Calculus and Coarsening-at-Random Bundling

Establishes calculus rules for stratum-relative conditional independence `CondIndepOn` (symmetry,
product restriction under Radon--Nikodym indicators, weak union, and specialization to constant
conditioning coordinates) together with the coarsening-at-random covariate-treatment bundling
`bundledCovariate` from Section 6 of Lan Wen,
Aaron L. Sarvet, and Jessica G. Young, *"On treating right-censoring events like treatments"*
(`arXiv:2511.17379v1`).

## Main declarations

- `Papers.arxiv_2511_17379.cond_eq_withDensity_indicator`
- `Papers.arxiv_2511_17379.CondIndepOn.symm`
- `Papers.arxiv_2511_17379.condIndepOn_inter_of_condIndepOn_prod`
- `Papers.arxiv_2511_17379.condIndepOn_weak_union`
- `Papers.arxiv_2511_17379.condIndepOn_of_eq_on_cond`
- `Papers.arxiv_2511_17379.bundledCovariate`,
  `Papers.arxiv_2511_17379.condIndepOn_bundledCovariate`,
  `Papers.arxiv_2511_17379.condIndepOn_bundledCovariate_atRisk`

## Source correspondence

- `newmain.tex:715-723`: `bundledCovariate`,
  `condIndepOn_bundledCovariate`, `condIndepOn_bundledCovariate_atRisk`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal ProbabilityTheory

namespace Papers.arxiv_2511_17379

public section

private lemma condIndepFun_congr_measurableSpace {Ω₀ 𝒳 𝒵 : Type*} [mΩ₀ : MeasurableSpace Ω₀]
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [StandardBorelSpace Ω₀] {μ : Measure Ω₀}
    (hfin : IsFiniteMeasure μ) {m₁ m₂ : MeasurableSpace Ω₀} (heq : m₁ = m₂) (h₁ : m₁ ≤ mΩ₀)
    (h₂ : m₂ ≤ mΩ₀) (X : Ω₀ → 𝒳) (Z : Ω₀ → 𝒵) :
    @CondIndepFun Ω₀ m₁ mΩ₀ _ h₁ 𝒳 𝒵 _ _ X Z μ hfin ↔
      @CondIndepFun Ω₀ m₂ mΩ₀ _ h₂ 𝒳 𝒵 _ _ X Z μ hfin := by
  subst heq; rfl

private lemma condIndepFun_congr_measure {Ω₀ 𝒳 𝒵 : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [StandardBorelSpace Ω₀] {μ₁ μ₂ : Measure Ω₀}
    (hfin₁ : IsFiniteMeasure μ₁) (hfin₂ : IsFiniteMeasure μ₂) (heq : μ₁ = μ₂)
    {m : MeasurableSpace Ω₀} (hm : m ≤ mΩ₀) (X : Ω₀ → 𝒳) (Z : Ω₀ → 𝒵) :
    @CondIndepFun Ω₀ m mΩ₀ _ hm 𝒳 𝒵 _ _ X Z μ₁ hfin₁ ↔
      @CondIndepFun Ω₀ m mΩ₀ _ hm 𝒳 𝒵 _ _ X Z μ₂ hfin₂ := by
  subst heq
  cases Subsingleton.elim hfin₁ hfin₂
  rfl

section CondIndepCalculus

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω]

omit [StandardBorelSpace Ω] in
/-- Conditioning a finite measure `μ` on a measurable set `T` equals `μ.withDensity` with the
rescaled indicator weight `T.indicator (fun _ ↦ (μ T)⁻¹)`. -/
theorem cond_eq_withDensity_indicator {μ : Measure Ω} [IsFiniteMeasure μ]
    {T : Set Ω} (hT : MeasurableSet T) :
    μ[|T] = μ.withDensity (T.indicator fun _ ↦ (μ T)⁻¹) := by
  by_cases h0 : μ T = 0
  · rw [cond_eq_zero_of_meas_eq_zero h0]
    symm
    rw [withDensity_eq_zero_iff (measurable_const.indicator hT).aemeasurable]
    exact (ae_iff.mpr (by simpa [Set.indicator_apply] using h0))
  · ext E hE
    rw [cond_apply hT, withDensity_apply _ hE, lintegral_indicator hT,
      Measure.restrict_restrict hT, setLIntegral_const, mul_comm, inter_comm]

/-- Symmetry of stratum-relative conditional independence `CondIndepOn`. -/
theorem CondIndepOn.symm {𝒳 𝒵 𝒲 : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒵]
    [MeasurableSpace 𝒲] {P : Measure Ω} {X : Ω → 𝒳} {Z : Ω → 𝒵}
    {W : Ω → 𝒲} {S : Set Ω} (h : CondIndepOn P X Z W S) :
    CondIndepOn P Z X W S := by
  rw [condIndepOn_def] at h ⊢
  exact CondIndepFun.symm h

/-- Conditioning on an event of the first component of a product preserves conditional independence
of the remaining component. -/
theorem condIndepOn_inter_of_condIndepOn_prod {𝒳 𝒵₁ 𝒵₂ 𝒲 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵₁] [MeasurableSpace 𝒵₂] [MeasurableSpace 𝒲]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Z₁ : Ω → 𝒵₁} {Z₂ : Ω → 𝒵₂}
    {W : Ω → 𝒲} {S : Set Ω} {E₁ : Set 𝒵₁}
    (hCI : CondIndepOn P X (fun ω ↦ (Z₁ ω, Z₂ ω)) W S)
    (hX : Measurable X) (hZ₁ : Measurable Z₁) (hZ₂ : Measurable Z₂)
    (hW : Measurable W) (hS : MeasurableSet S) (hE₁ : MeasurableSet E₁) :
    CondIndepOn P X Z₂ W (S ∩ Z₁ ⁻¹' E₁) := by
  rw [condIndepOn_iff_condIndepFun hW] at hCI ⊢
  let μ := P[|S]
  let T := Z₁ ⁻¹' E₁
  have hT : MeasurableSet T := hZ₁ hE₁
  let ρ : 𝒵₁ → ℝ≥0∞ := E₁.indicator fun _ ↦ (μ T)⁻¹
  have hρ_comp : (T.indicator fun _ : Ω ↦ (μ T)⁻¹) = ρ ∘ Z₁ := by
    ext ω; by_cases h : Z₁ ω ∈ E₁ <;> simp [T, ρ, h]
  have heq_meas : P[|S ∩ T] = μ.withDensity (ρ ∘ Z₁) := by
    rw [← cond_cond_eq_cond_inter hS hT P, cond_eq_withDensity_indicator hT, hρ_comp]
  let hfin : IsFiniteMeasure (μ.withDensity (ρ ∘ Z₁)) := by
    rw [← heq_meas]
    infer_instance
  have hpair : (fun ω ↦ (Z₁ ω, Z₂ ω)) ⟂ᵢ[W, hW; μ.withDensity (ρ ∘ Z₁)] X :=
    CondIndepFun.withDensity_fst_left hZ₁ hZ₂ hW hX hCI.symm (measurable_const.indicator hE₁)
  have hres : X ⟂ᵢ[W, hW; μ.withDensity (ρ ∘ Z₁)] Z₂ :=
    (hpair.comp measurable_snd measurable_id).symm
  exact (condIndepFun_congr_measure inferInstance hfin heq_meas hW.comap_le X Z₂).mpr hres

/-- Weak-union rule for `CondIndepOn`: `(X, V) ⟂ Z | (W, S)` implies `X ⟂ Z | ((W, V), S)`. -/
theorem condIndepOn_weak_union {𝒳 𝒱 𝒵 𝒲 : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒱] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲]
    {P : Measure Ω} {X : Ω → 𝒳} {V : Ω → 𝒱} {Z : Ω → 𝒵}
    {W : Ω → 𝒲} {S : Set Ω}
    (hCI : CondIndepOn P (fun ω ↦ (X ω, V ω)) Z W S)
    (hX : Measurable X) (hV : Measurable V) (hZ : Measurable Z) (hW : Measurable W) :
    CondIndepOn P X Z (fun ω ↦ (W ω, V ω)) S := by
  rw [condIndepOn_iff_condIndepFun hW] at hCI
  rw [condIndepOn_iff_condIndepFun (hW.prodMk hV), condIndepFun_iff_condIndep]
  rw [condIndepFun_iff_condIndep] at hCI
  let μ := P[|S]
  let mX := MeasurableSpace.comap X inferInstance
  let mV := MeasurableSpace.comap V inferInstance
  let mZ := MeasurableSpace.comap Z inferInstance
  let mW := MeasurableSpace.comap W inferInstance
  have hmX : mX ≤ mΩ := hX.comap_le
  have hmV : mV ≤ mΩ := hV.comap_le
  have hmZ : mZ ≤ mΩ := hZ.comap_le
  have hmW : mW ≤ mΩ := hW.comap_le
  have hprod_XV : MeasurableSpace.comap (fun ω ↦ (X ω, V ω)) inferInstance = mX ⊔ mV := by
    change MeasurableSpace.comap (fun ω ↦ (X ω, V ω))
      (MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance) = mX ⊔ mV
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  have hprod_WV : MeasurableSpace.comap (fun ω ↦ (W ω, V ω)) inferInstance = mW ⊔ mV := by
    change MeasurableSpace.comap (fun ω ↦ (W ω, V ω))
      (MeasurableSpace.comap Prod.fst inferInstance ⊔
        MeasurableSpace.comap Prod.snd inferInstance) = mW ⊔ mV
    rw [MeasurableSpace.comap_sup, MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
    rfl
  rw [hprod_XV] at hCI
  have hCI_sup : @CondIndep Ω mW ((mX ⊔ mV) ⊔ mW) mZ mΩ _ hmW μ _ := by
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (sup_le (sup_le hmX hmV) hmW) hmW hmZ fun H hH ↦ ?_
    rw [sup_assoc, sup_idem]
    exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      (sup_le hmX hmV) hmW hmZ hCI hH
  have hstep := (TauCeti.Probability.condIndep_of_condIndep_of_le_of_le hmZ hmW
    (sup_le (sup_le hmX hmV) hmW) hCI_sup.symm le_sup_left
    (sup_le le_sup_right (le_sup_right.trans le_sup_left))).symm
  have hle : mX ≤ (mX ⊔ mV) ⊔ mW := le_sup_left.trans le_sup_left
  have hres := @condIndep_of_condIndep_of_le_left Ω (mW ⊔ mV) ((mX ⊔ mV) ⊔ mW) mZ mX mΩ _
    (sup_le hmW hmV) μ _ hstep hle
  have hfun : @CondIndepFun Ω (mW ⊔ mV) mΩ _ (sup_le hmW hmV) 𝒳 𝒵 _ _ X Z μ _ :=
    (condIndepFun_iff_condIndep (mW ⊔ mV) (sup_le hmW hmV) X Z μ).mpr hres
  exact (@condIndepFun_congr_measurableSpace Ω 𝒳 𝒵 mΩ _ _ _ μ _ _ _ hprod_WV.symm
    (sup_le hmW hmV) (hW.prodMk hV).comap_le X Z).mp hfun

/-- Restricting the conditioning stratum to a level set `{W₂ = w₀}` drops `W₂` from the
conditioning pair `(W₁, W₂)` while preserving `CondIndepOn`. -/
theorem condIndepOn_of_eq_on_cond {𝒳 𝒵 𝒲₁ 𝒲₂ : Type*}
    [MeasurableSpace 𝒳] [MeasurableSpace 𝒵] [MeasurableSpace 𝒲₁] [MeasurableSpace 𝒲₂]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → 𝒳} {Z : Ω → 𝒵}
    {W₁ : Ω → 𝒲₁} {W₂ : Ω → 𝒲₂} {S : Set Ω} {w₀ : 𝒲₂}
    (hCI : CondIndepOn P X Z (fun ω ↦ (W₁ ω, W₂ ω)) S)
    (hX : Measurable X) (hZ : Measurable Z) (hW₁ : Measurable W₁) (hW₂ : Measurable W₂)
    (hS : MeasurableSet S) (hw₀ : MeasurableSet ({w₀} : Set 𝒲₂)) :
    CondIndepOn P X Z W₁ (S ∩ {ω | W₂ ω = w₀}) := by
  let μ := P[|S]
  let T : Set Ω := W₂ ⁻¹' {w₀}
  have hT : MeasurableSet T := hW₂ hw₀
  rw [condIndepOn_iff_condIndepFun (hW₁.prodMk hW₂)] at hCI
  rw [condIndepOn_iff_condIndepFun hW₁]
  have hcond_eq : P[|S ∩ T] = μ[|T] := (cond_cond_eq_cond_inter hS hT P).symm
  let ν := μ[|T]
  suffices hν : X ⟂ᵢ[W₁, hW₁; ν] Z from
    (condIndepFun_congr_measure inferInstance inferInstance hcond_eq hW₁.comap_le X Z).mpr hν
  by_cases hμT : μ T = 0
  · have hν0 : ν = 0 := cond_eq_zero_of_meas_eq_zero hμT
    have hzero : X ⟂ᵢ[W₁, hW₁; (0 : Measure Ω)] Z := by
      rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hX hZ]
      intro A B _ _
      rw [Filter.EventuallyEq, ae_zero]
      exact Filter.eventually_bot
    exact (condIndepFun_congr_measure inferInstance inferInstance hν0 hW₁.comap_le X Z).mpr hzero
  · have hμT_pos : (μ T).toReal ≠ 0 := (ENNReal.toReal_pos hμT (measure_ne_top μ T)).ne'
    let m₁₂ := MeasurableSpace.comap (fun ω ↦ (W₁ ω, W₂ ω)) inferInstance
    let m₁ := MeasurableSpace.comap W₁ inferInstance
    have hce_collapse : ∀ {E : Set Ω}, MeasurableSet[mΩ] E →
        ν⟦E | m₁⟧ =ᵐ[ν] μ⟦E | m₁₂⟧ := by
      intro E hE
      obtain ⟨h, hh_sm, hh_eq⟩ :=
        (stronglyMeasurable_condExp (μ := μ) (m := m₁₂)
          (f := E.indicator fun _ ↦ (1 : ℝ))).exists_eq_measurable_comp
      let g₁ : Ω → ℝ := fun ω ↦ h (W₁ ω, w₀)
      have hg₁_sm : StronglyMeasurable[m₁] g₁ :=
        (hh_sm.comp_measurable (measurable_id.prodMk measurable_const)).comp_measurable
          (comap_measurable W₁)
      have hac : ν ≪ μ := cond_absolutelyContinuous
      have h_bdd_μ : ∀ᵐ ω ∂μ, ‖(μ⟦E | m₁₂⟧) ω‖ ≤ 1 :=
        ae_bdd_norm_condExp_of_ae_bdd_norm (Filter.Eventually.of_forall fun ω ↦ by
          simpa using norm_indicator_le_norm_self (fun _ ↦ (1 : ℝ)) ω)
      have hT_ae : ∀ᵐ ω ∂ν, ω ∈ T := ae_cond_of_forall_mem hT fun _ hω ↦ hω
      have hg₁_ae_μce : g₁ =ᵐ[ν] μ⟦E | m₁₂⟧ := by
        filter_upwards [hT_ae] with ω hω
        have hw : W₂ ω = w₀ := hω
        simp [g₁, hh_eq, Function.comp_apply, hw]
      have hg₁_int : Integrable g₁ ν := by
        refine (integrable_const (1 : ℝ)).mono' (hg₁_sm.mono hW₁.comap_le).aestronglyMeasurable ?_
        filter_upwards [hg₁_ae_μce, hac h_bdd_μ] with ω h1 h2
        rwa [h1]
      have hce_ν : ν⟦E | m₁⟧ =ᵐ[ν] g₁ := by
        refine (ae_eq_condExp_of_forall_setIntegral_eq hW₁.comap_le
          ((integrable_const 1).indicator hE) (fun _ _ _ ↦ hg₁_int.integrableOn) ?_
          hg₁_sm.aestronglyMeasurable).symm
        rintro G ⟨D, hD, rfl⟩ _
        have hcond_int : (∫ ω in W₁ ⁻¹' D, g₁ ω ∂ν) =
            (μ T).toReal⁻¹ * ∫ ω in T ∩ W₁ ⁻¹' D, (μ⟦E | m₁₂⟧) ω ∂μ := by
          rw [show ν = μ[|T] from rfl, ProbabilityTheory.cond, Measure.restrict_smul,
            Measure.restrict_restrict (hW₁ hD), integral_smul_measure, ENNReal.toReal_inv,
            smul_eq_mul, inter_comm]
          congr 1
          refine setIntegral_congr_fun (hT.inter (hW₁ hD)) fun ω hω ↦ ?_
          have hw : W₂ ω = w₀ := hω.1
          simp [g₁, hh_eq, Function.comp_apply, hw]
        have hrect : T ∩ W₁ ⁻¹' D = (fun ω ↦ (W₁ ω, W₂ ω)) ⁻¹' (D ×ˢ {w₀}) := by
          ext ω; simp [T, and_comm]
        rw [hcond_int, hrect, setIntegral_condExp (hW₁.prodMk hW₂).comap_le
          ((integrable_const 1).indicator hE) ⟨D ×ˢ {w₀}, hD.prod hw₀, rfl⟩, ← hrect,
          setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one,
          setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
        simp_rw [show ν = μ[|T] from rfl, measureReal_def]
        rw [cond_apply hT, ENNReal.toReal_mul, ENNReal.toReal_inv, inter_assoc]
      exact hce_ν.trans hg₁_ae_μce
    rw [condIndepFun_iff_condExp_inter_preimage_eq_mul hX hZ]
    intro A B hA hB
    have hCI_AB := (condIndepFun_iff_condExp_inter_preimage_eq_mul hX hZ).mp hCI A B hA hB
    have hac : ν ≪ μ := cond_absolutelyContinuous
    filter_upwards [hce_collapse ((hX hA).inter (hZ hB)), hce_collapse (hX hA),
      hce_collapse (hZ hB), hac hCI_AB] with ω hAB hA' hB' hmul
    rw [hAB, hmul, ← hA', ← hB']

end CondIndepCalculus

section BundledCovariate

variable {Ω J : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
  {ℒ 𝒜 : ℕ → Type*} [∀ m, MeasurableSpace (ℒ m)] [∀ m, MeasurableSpace (𝒜 m)]

/-- Bundled covariate-treatment process $\widetilde{\mathbf{L}}_m(\omega) =
(\mathbf{L}_m(\omega), A_m(\omega))$ treating $A_m$ as a component of $\mathbf{L}_m$. -/
def bundledCovariate {Ω' : Type*} {ℒ' 𝒜' : ℕ → Type*}
    (L : (m : ℕ) → Ω' → ℒ' m) (A : (m : ℕ) → Ω' → 𝒜' m) (m : ℕ) (ω : Ω') : ℒ' m × 𝒜' m :=
  (L m ω, A m ω)

theorem bundledCovariate_def {Ω' : Type*} {ℒ' 𝒜' : ℕ → Type*}
    (L : (m : ℕ) → Ω' → ℒ' m) (A : (m : ℕ) → Ω' → 𝒜' m) (m : ℕ) :
    bundledCovariate L A m = fun ω ↦ (L m ω, A m ω) := by rfl

@[simp, grind =]
theorem bundledCovariate_apply {Ω' : Type*} {ℒ' 𝒜' : ℕ → Type*}
    (L : (m : ℕ) → Ω' → ℒ' m) (A : (m : ℕ) → Ω' → 𝒜' m) (m : ℕ) (ω : Ω') :
    bundledCovariate L A m ω = (L m ω, A m ω) := by rfl

omit [StandardBorelSpace Ω] in
/-- Measurability of `bundledCovariate L A m` from coordinatewise measurability of `L` and `A`. -/
theorem measurable_bundledCovariate {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m}
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m)) (m : ℕ) :
    Measurable (bundledCovariate L A m) :=
  (hL m).prodMk (hA m)

/-- Coarsening-at-random representation obtained by bundling $A_m$ into $\widetilde{\mathbf{L}}_m =
(\mathbf{L}_m, A_m)$: factual conditional independence of $\Delta_k$ restricts on the prior-alive
uncensored locus $\{\overline{Y}_{k-1} = 1,\; \overline{\Delta}_{k-1} = 0\}$ to
$(\underline{Y}_k, \underline{\widetilde{\mathbf{L}}}_k) \independent \Delta_k \mid
(\overline{\widetilde{\mathbf{L}}}_{k-1}, \overline{Y}_{k-1} = 1, \overline{\Delta}_{k-1} = 0)$.
-/
theorem condIndepOn_bundledCovariate [Countable J] {P : Measure Ω} [IsFiniteMeasure P]
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    {K k : ℕ} (hFact : CondIndepNonObsFactual P L A C Y K) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    CondIndepOn P
      (fun ω ↦ (futureFrom Y k K ω, futureFrom (bundledCovariate L A) k K ω))
      (nonObsIndicator C k)
      (histUpTo (bundledCovariate L A) (k - 1))
      {ω | (∀ m < k, Y m ω = true) ∧ ∀ m < k, nonObsIndicator C m ω = false} := by
  rw [condIndepNonObsFactual_iff] at hFact
  have hk := hFact k hk1 hkK
  let bundleFut : ((i : {i : Fin (K + 1) // k ≤ i.1}) → Bool) ×
      ((i : {i : Fin (K + 1) // k ≤ i.1}) → ℒ i.1.1) ×
      ((i : {i : Fin (K + 1) // k ≤ i.1}) → 𝒜 i.1.1) →
      ((i : {i : Fin (K + 1) // k ≤ i.1}) → Bool) ×
      ((i : {i : Fin (K + 1) // k ≤ i.1}) → ℒ i.1.1 × 𝒜 i.1.1) :=
    fun ⟨fy, fl, fa⟩ ↦ (fy, fun i ↦ (fl i, fa i))
  have hbundleFut : Measurable bundleFut :=
    measurable_fst.prodMk (Measurable.of_eval fun i ↦
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
        ((measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)))
  have hk' : CondIndepOn P
      (fun ω ↦ (futureFrom Y k K ω, futureFrom (bundledCovariate L A) k K ω))
      (nonObsIndicator C k)
      (fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω))
      {ω | ∀ m < k, nonObsIndicator C m ω = false} := by
    have hcomp := hk.comp hbundleFut measurable_id
    have hL_eq : bundleFut ∘ (fun ω ↦ (futureFrom Y k K ω, futureFrom L k K ω,
        futureFrom A k K ω)) =
        fun ω ↦ (futureFrom Y k K ω, futureFrom (bundledCovariate L A) k K ω) := by
      funext ω
      exact Prod.ext rfl
        (funext fun i ↦ by simp [bundleFut, futureFrom_apply, bundledCovariate_apply])
    simpa only [hL_eq, Function.id_comp] using hcomp
  have hcomap_W : MeasurableSpace.comap
      (fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω)) inferInstance =
      MeasurableSpace.comap
        (fun ω ↦ (histUpTo (bundledCovariate L A) (k - 1) ω, histUpTo Y (k - 1) ω))
        inferInstance := by
    let φ₁ : (((i : Fin (k - 1 + 1)) → ℒ i.1) × ((i : Fin (k - 1 + 1)) → 𝒜 i.1) ×
        (Fin (k - 1 + 1) → Bool)) →
        ((i : Fin (k - 1 + 1)) → ℒ i.1 × 𝒜 i.1) × (Fin (k - 1 + 1) → Bool) :=
      fun ⟨hl, ha, hy⟩ ↦ (fun i ↦ (hl i, ha i), hy)
    let φ₂ : ((i : Fin (k - 1 + 1)) → ℒ i.1 × 𝒜 i.1) × (Fin (k - 1 + 1) → Bool) →
        (((i : Fin (k - 1 + 1)) → ℒ i.1) × ((i : Fin (k - 1 + 1)) → 𝒜 i.1) ×
        (Fin (k - 1 + 1) → Bool)) :=
      fun ⟨hla, hy⟩ ↦ ((fun i ↦ (hla i).1), (fun i ↦ (hla i).2), hy)
    have hφ₁ : Measurable φ₁ :=
      (Measurable.of_eval fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd))).prodMk
        (measurable_snd.comp measurable_snd)
    have hφ₂ : Measurable φ₂ :=
      (Measurable.of_eval fun i ↦
        measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
        ((Measurable.of_eval fun i ↦
          measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk measurable_snd)
    apply le_antisymm
    · have heq : (fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω)) =
          φ₂ ∘ fun ω ↦ (histUpTo (bundledCovariate L A) (k - 1) ω, histUpTo Y (k - 1) ω) := by
        funext ω
        exact Prod.ext (funext fun i ↦ by simp [φ₂, histUpTo_apply, bundledCovariate_apply])
          (Prod.ext (funext fun i ↦ by simp [φ₂, histUpTo_apply, bundledCovariate_apply])
            (funext fun i ↦ by simp [φ₂, histUpTo_apply]))
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφ₂.comap_le
    · have heq : (fun ω ↦ (histUpTo (bundledCovariate L A) (k - 1) ω, histUpTo Y (k - 1) ω)) =
          φ₁ ∘ fun ω ↦ (histUpTo L (k - 1) ω, histUpTo A (k - 1) ω, histUpTo Y (k - 1) ω) := by
        funext ω
        exact Prod.ext
          (funext fun i ↦ by simp [φ₁, histUpTo_apply, bundledCovariate_apply])
          (funext fun i ↦ by simp [φ₁, histUpTo_apply])
      rw [heq, ← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono hφ₁.comap_le
  rw [condIndepOn_def, hcomap_W, ← condIndepOn_def] at hk'
  have hS_meas : MeasurableSet {ω | ∀ m < k, nonObsIndicator C m ω = false} := by
    have heq : {ω | ∀ m < k, nonObsIndicator C m ω = false} =
        ⋂ i : Fin k, nonObsIndicator C i.1 ⁻¹' {false} := by
      ext ω; simp [Fin.forall_iff]
    rw [heq]
    exact MeasurableSet.iInter fun i ↦
      measurable_nonObsIndicator (hC i.1) (measurableSet_singleton false)
  let y_one : Fin (k - 1 + 1) → Bool := fun _ ↦ true
  have hres := condIndepOn_of_eq_on_cond hk'
    ((measurable_futureFrom hY k K).prodMk
      (measurable_futureFrom (measurable_bundledCovariate hL hA) k K))
    (measurable_nonObsIndicator (hC k))
    (measurable_histUpTo (measurable_bundledCovariate hL hA) (k - 1))
    (measurable_histUpTo hY (k - 1)) hS_meas (measurableSet_singleton y_one)
  have hset : {ω | ∀ m < k, nonObsIndicator C m ω = false} ∩
      {ω | histUpTo Y (k - 1) ω = y_one} =
      {ω | (∀ m < k, Y m ω = true) ∧ ∀ m < k, nonObsIndicator C m ω = false} := by
    ext ω
    simp only [mem_inter_iff, mem_ofPred_eq, funext_iff, histUpTo_apply, y_one, Fin.forall_iff]
    exact ⟨fun ⟨hCω, hYω⟩ ↦ ⟨fun m hm ↦ hYω m (by omega), hCω⟩,
      fun ⟨hYω, hCω⟩ ↦ ⟨hCω, fun m hm ↦ hYω m (by omega)⟩⟩
  rwa [hset] at hres

/-- At-risk survival specialization of `condIndepOn_bundledCovariate` under `IsSurvivalProcess Y`
and `IsMonotoneCensoring C`, conditioning on $\{Y_{k-1} = 1,\; \Delta_{k-1} = 0\}$. -/
theorem condIndepOn_bundledCovariate_atRisk [Countable J] {P : Measure Ω} [IsFiniteMeasure P]
    {L : (m : ℕ) → Ω → ℒ m} {A : (m : ℕ) → Ω → 𝒜 m} {C : ℕ → J → Ω → Bool}
    {Y : ℕ → Ω → Bool} (hY_surv : IsSurvivalProcess Y) (hC_mono : IsMonotoneCensoring C)
    (hL : ∀ m, Measurable (L m)) (hA : ∀ m, Measurable (A m))
    (hC : ∀ m j, Measurable (C m j)) (hY : ∀ m, Measurable (Y m))
    {K k : ℕ} (hFact : CondIndepNonObsFactual P L A C Y K) (hk1 : 1 ≤ k) (hkK : k ≤ K) :
    CondIndepOn P
      (fun ω ↦ (futureFrom Y k K ω, futureFrom (bundledCovariate L A) k K ω))
      (nonObsIndicator C k)
      (histUpTo (bundledCovariate L A) (k - 1))
      {ω | Y (k - 1) ω = true ∧ nonObsIndicator C (k - 1) ω = false} := by
  have hset : {ω | Y (k - 1) ω = true ∧ nonObsIndicator C (k - 1) ω = false} =
      {ω | (∀ m < k, Y m ω = true) ∧ ∀ m < k, nonObsIndicator C m ω = false} := by
    ext ω
    simp only [mem_ofPred_eq, hY_surv.true_iff_forall_le (k - 1) ω,
      hC_mono.nonObsIndicator_eq_false_iff_forall_le (k - 1) ω]
    exact ⟨fun ⟨hYω, hCω⟩ ↦ ⟨fun m hm ↦ hYω m (by omega), fun m hm ↦ hCω m (by omega)⟩,
      fun ⟨hYω, hCω⟩ ↦ ⟨fun m hm ↦ hYω m (by omega), fun m hm ↦ hCω m (by omega)⟩⟩
  rw [hset]
  exact condIndepOn_bundledCovariate hL hA hC hY hFact hk1 hkK

end BundledCovariate

end

end Papers.arxiv_2511_17379
