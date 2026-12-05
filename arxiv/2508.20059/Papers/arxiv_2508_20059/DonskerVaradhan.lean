module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Le Corre, Julien Cardinal, Ana
   Bušić, "Moment Constrained Optimal Transport for Thermostatically Controlled Loads",
   arXiv:2508.20059, https://arxiv.org/abs/2508.20059. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_20059.Defs
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Moments.Basic

import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Donsker–Varadhan Variational Duality and Fiber Log-Integrability

Formalization of the Donsker–Varadhan variational formula on canonical
`ProbabilityTheory.cgf` and `MeasureTheory.Measure.tilted` carriers, together with the
`\mu_1`-a.e. fiber positivity and fiber log-probability integrability consequences of finite-KL
initial-preserving plans in Section 3.3 of `main.tex`
(`arXiv:2508.20059`).

## Main declarations

* `Papers.arxiv_2508_20059.donskerVaradhan_le` and
  `Papers.arxiv_2508_20059.donskerVaradhan_eq_sSup`: variational identity, attainment, log
  Radon–Nikodym derivative, and uniqueness for `ProbabilityTheory.cgf` and
  `MeasureTheory.Measure.tilted`.
* `Papers.arxiv_2508_20059.positiveMassFibers_countable`: countability of the set of initial
  states carrying positive `\mu_2`-fiber mass.
* `Papers.arxiv_2508_20059.ae_fiber_pos_of_klDiv_ne_top`: `\mu_1`-almost everywhere positivity of
  `\mu_2(\{y : y_0 = x_0\})` from any finite-entropy coupling in `\mathcal{U}(\mu_1)`.
* `Papers.arxiv_2508_20059.integrable_log_fiber_of_klDiv_ne_top`: `\mu_1`-integrability of
  `\log \mu_2(\{y' : y'_0 = x_0\})` from any finite-entropy coupling in `\mathcal{U}(\mu_1)`.
-/

public section

open MeasureTheory InformationTheory Real Set
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2508_20059

section DonskerVaradhan

variable {𝒳 : Type*} [MeasurableSpace 𝒳]

private lemma cgf_one_eq_log_integral_exp (μ : Measure 𝒳) (g : 𝒳 → ℝ) :
    ProbabilityTheory.cgf g μ 1 = Real.log (∫ x, Real.exp (g x) ∂μ) := by
  simp [ProbabilityTheory.cgf, ProbabilityTheory.mgf]

/-- Donsker–Varadhan upper bound (`main.tex`):
`\int g \, dp - D_{\mathrm{KL}}(p \| \mu) \le \Lambda_\mu(g)`. -/
theorem donskerVaradhan_le (μ p : Measure 𝒳) [IsProbabilityMeasure μ] [IsProbabilityMeasure p]
    {g : 𝒳 → ℝ} (hg_p : Integrable g p) (hg_exp : Integrable (fun x ↦ Real.exp (g x)) μ)
    (hkl : klDiv p μ ≠ ∞) :
    ∫ x, g x ∂p - (klDiv p μ).toReal ≤ ProbabilityTheory.cgf g μ 1 := by
  rw [cgf_one_eq_log_integral_exp]
  have hle := TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hg_p hg_exp
  by_cases hnn : 0 ≤ ∫ x, g x ∂p - Real.log (∫ x, Real.exp (g x) ∂μ)
  · have h1 := ENNReal.toReal_mono hkl hle
    rw [ENNReal.toReal_ofReal hnn] at h1
    linarith
  · push Not at hnn
    linarith [ENNReal.toReal_nonneg (a := klDiv p μ)]

/-- Donsker–Varadhan variational formula, optimizer log-likelihood ratio, and uniqueness
(`main.tex:355-362`), expressed on `ProbabilityTheory.cgf` and
`MeasureTheory.Measure.tilted`. -/
theorem donskerVaradhan_eq_sSup (μ : Measure 𝒳) [IsProbabilityMeasure μ]
    {g : 𝒳 → ℝ} (hg_exp : Integrable (fun x ↦ Real.exp (g x)) μ)
    (hg_tilt : Integrable g (μ.tilted g)) :
    ProbabilityTheory.cgf g μ 1 = sSup {v : ℝ | ∃ p : Measure 𝒳, IsProbabilityMeasure p ∧
      Integrable g p ∧ klDiv p μ ≠ ∞ ∧ v = ∫ x, g x ∂p - (klDiv p μ).toReal} ∧
    klDiv (μ.tilted g) μ ≠ ∞ ∧
    ∫ x, g x ∂(μ.tilted g) - (klDiv (μ.tilted g) μ).toReal = ProbabilityTheory.cgf g μ 1 ∧
    (fun x ↦ Real.log ((μ.tilted g).rnDeriv μ x).toReal) =ᵐ[μ]
      (fun x ↦ g x - ProbabilityTheory.cgf g μ 1) ∧
    ∀ p : Measure 𝒳, IsProbabilityMeasure p → Integrable g p → klDiv p μ ≠ ∞ →
      ∫ x, g x ∂p - (klDiv p μ).toReal = ProbabilityTheory.cgf g μ 1 → p = μ.tilted g := by
  have hpStar : IsProbabilityMeasure (μ.tilted g) :=
    MeasureTheory.isProbabilityMeasure_tilted hg_exp
  have hpStar_ac : μ.tilted g ≪ μ := MeasureTheory.tilted_absolutelyContinuous μ g
  have hllr : llr (μ.tilted g) μ =ᵐ[μ] fun x ↦ g x - Real.log (∫ x, Real.exp (g x) ∂μ) :=
    MeasureTheory.log_rnDeriv_tilted_left_self hg_exp
  have hllr_pStar : llr (μ.tilted g) μ =ᵐ[μ.tilted g]
      fun x ↦ g x - Real.log (∫ x, Real.exp (g x) ∂μ) :=
    hllr.filter_mono hpStar_ac.ae_le
  have hllr_int : Integrable (llr (μ.tilted g) μ) (μ.tilted g) :=
    (hg_tilt.sub (integrable_const _)).congr hllr_pStar.symm
  have hpStar_kl : klDiv (μ.tilted g) μ ≠ ∞ := klDiv_ne_top hpStar_ac hllr_int
  have hval : ∫ x, g x ∂(μ.tilted g) - (klDiv (μ.tilted g) μ).toReal =
      ProbabilityTheory.cgf g μ 1 := by
    rw [toReal_klDiv_of_measure_eq hpStar_ac (by simp), integral_congr_ae hllr_pStar,
      integral_sub hg_tilt (integrable_const _), integral_const, probReal_univ, one_smul,
      cgf_one_eq_log_integral_exp]
    ring
  have hllr_cgf : (fun x ↦ Real.log ((μ.tilted g).rnDeriv μ x).toReal) =ᵐ[μ]
      (fun x ↦ g x - ProbabilityTheory.cgf g μ 1) := by
    simpa [cgf_one_eq_log_integral_exp] using MeasureTheory.log_rnDeriv_tilted_left_self hg_exp
  refine ⟨?_, hpStar_kl, hval, hllr_cgf, ?_⟩
  · refine le_antisymm ?_ ?_
    · refine le_csSup ⟨ProbabilityTheory.cgf g μ 1, ?_⟩
        ⟨μ.tilted g, hpStar, hg_tilt, hpStar_kl, hval.symm⟩
      rintro v ⟨p, hp, hgp, hkl, rfl⟩
      exact donskerVaradhan_le μ p hgp hg_exp hkl
    · refine csSup_le ⟨ProbabilityTheory.cgf g μ 1, μ.tilted g, hpStar, hg_tilt, hpStar_kl,
        hval.symm⟩ ?_
      rintro v ⟨p, hp, hgp, hkl, rfl⟩
      exact donskerVaradhan_le μ p hgp hg_exp hkl
  · intro p hp hgp hkl heq
    have hp_ac : p ≪ μ := (klDiv_ne_top_iff.mp hkl).1
    have hp_int_kl : Integrable (llr p μ) p := (klDiv_ne_top_iff.mp hkl).2
    have hp_pStar : p ≪ μ.tilted g :=
      hp_ac.trans (MeasureTheory.absolutelyContinuous_tilted hg_exp)
    have hllr_p : llr (μ.tilted g) μ =ᵐ[p] fun x ↦ g x - Real.log (∫ x, Real.exp (g x) ∂μ) :=
      hllr.filter_mono hp_ac.ae_le
    have hllr_p_int : Integrable (llr (μ.tilted g) μ) p :=
      (hgp.sub (integrable_const _)).congr hllr_p.symm
    have hchain := TauCeti.llr_add_llr hp_pStar hp_ac
    have hp_pStar_int : Integrable (llr p (μ.tilted g)) p := by
      refine (hp_int_kl.sub hllr_p_int).congr ?_
      filter_upwards [hchain] with x hx
      dsimp only [Pi.sub_apply]
      rw [← hx, Pi.add_apply]
      ring
    have hp_pStar_kl : klDiv p (μ.tilted g) ≠ ∞ := klDiv_ne_top hp_pStar hp_pStar_int
    have hsum_kl : (klDiv p μ).toReal = (klDiv p (μ.tilted g)).toReal +
        (∫ x, g x ∂p - ProbabilityTheory.cgf g μ 1) := by
      rw [toReal_klDiv_of_measure_eq hp_ac (by simp),
        toReal_klDiv_of_measure_eq hp_pStar (by simp), ← integral_congr_ae hchain, Pi.add_def,
        integral_add hp_pStar_int hllr_p_int, integral_congr_ae hllr_p,
        integral_sub hgp (integrable_const _), integral_const, probReal_univ, one_smul,
        cgf_one_eq_log_integral_exp]
    have hzero_real : (klDiv p (μ.tilted g)).toReal = 0 := by linarith
    have hzero_kl : klDiv p (μ.tilted g) = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hzero_real |>.resolve_right hp_pStar_kl
    exact (klDiv_eq_zero_iff (μ := p) (ν := μ.tilted g)).mp hzero_kl

end DonskerVaradhan

section FiberLogIntegrability

variable {𝒳 𝒳₀ : Type*} [MeasurableSpace 𝒳] [MeasurableSpace 𝒳₀] {A : ℕ}

omit [MeasurableSpace 𝒳₀] in
/-- For any probability measure `\mu_2`, the set of initial states `u` with positive fiber mass
`\mu_2(\{y : y_0 = u\}) > 0` is countable. -/
theorem positiveMassFibers_countable {initState : 𝒳 → 𝒳₀} {μ₂ : Measure 𝒳}
    [IsProbabilityMeasure μ₂] (hmeas : ∀ x₀ : 𝒳₀, MeasurableSet {y : 𝒳 | initState y = x₀}) :
    ({u : 𝒳₀ | 0 < μ₂.real {y : 𝒳 | initState y = u}}).Countable := by
  let S (n : ℕ) : Set 𝒳₀ :=
    {u : 𝒳₀ | ((n : ℝ) + 1)⁻¹ ≤ μ₂.real {y | initState y = u}}
  have hcov : {u : 𝒳₀ | 0 < μ₂.real {y : 𝒳 | initState y = u}} = ⋃ n : ℕ, S n := by
    ext u
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt (Set.mem_ofPred_eq.mp hu)
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simpa [S, one_div] using hn.le
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hu
      have hnpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      exact lt_of_lt_of_le hnpos hn
  rw [hcov]
  refine Set.countable_iUnion fun n ↦ Set.Finite.countable ?_
  have hcard : ∀ T : Finset 𝒳₀, (↑T : Set 𝒳₀) ⊆ S n → T.card ≤ n + 1 := by
    intro T hT
    have hdisj : (T : Set 𝒳₀).PairwiseDisjoint fun u ↦ {y : 𝒳 | initState y = u} := by
      intro u _ v _ huv
      change Disjoint {y : 𝒳 | initState y = u} {y : 𝒳 | initState y = v}
      rw [Set.disjoint_left]
      intro y hyu hyv
      exact huv (hyu.symm.trans hyv)
    have hsum : ∑ u ∈ T, μ₂.real {y : 𝒳 | initState y = u} =
        μ₂.real (⋃ u ∈ T, {y : 𝒳 | initState y = u}) := by
      rw [measureReal_biUnion_finset hdisj fun u _ ↦ hmeas u]
    have hle1 : ∑ u ∈ T, ((n : ℝ) + 1)⁻¹ ≤ ∑ u ∈ T, μ₂.real {y : 𝒳 | initState y = u} :=
      Finset.sum_le_sum fun u hu ↦ hT (Finset.mem_coe.mpr hu)
    have hle2 : μ₂.real (⋃ u ∈ T, {y : 𝒳 | initState y = u}) ≤ μ₂.real Set.univ :=
      measureReal_mono (Set.subset_univ _)
    simp only [Finset.sum_const, nsmul_eq_mul, probReal_univ] at hle1 hle2
    have hnpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmul : (T.card : ℝ) ≤ (n : ℝ) + 1 := by
      have := hle1.trans (hsum.trans_le hle2)
      rw [mul_inv_le_iff₀ hnpos] at this
      linarith
    exact_mod_cast hmul
  by_contra hinf
  obtain ⟨T, hT1, hT2⟩ := Set.Infinite.exists_subset_card_eq hinf (n + 2)
  have := hcard T hT1
  omega

omit [MeasurableSpace 𝒳₀] in
/-- Any coupling `\gamma_0 \in \mathcal{U}(\mu_1)` with finite relative entropy against
`\mu_1 \otimes \mu_2` forces `0 < \mu_2(\{y : y_0 = x_0\})` for `\mu_1`-almost every `x`. -/
theorem ae_fiber_pos_of_klDiv_ne_top {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    [IsProbabilityMeasure μ₂]
    (hmeas_eq : MeasurableSet {p : 𝒳 × 𝒳 | initState p.1 = initState p.2})
    {γ₀ : Measure (𝒳 × 𝒳)} (hγ₀ : γ₀ ∈ initPreservingPlans initState μ₁)
    (hkl₀ : klDiv γ₀ (μ₁.prod μ₂) ≠ ∞) :
    ∀ᵐ x ∂μ₁, 0 < μ₂.real {y : 𝒳 | initState y = initState x} := by
  let E : Set (𝒳 × 𝒳) := {p | initState p.1 = initState p.2}
  let Z₀ : Set 𝒳 := {x | μ₂ (Prod.mk x ⁻¹' E) = 0}
  have hZ₀_meas : MeasurableSet Z₀ :=
    (measurable_measure_prodMk_left hmeas_eq) (measurableSet_singleton 0)
  let B : Set (𝒳 × 𝒳) := (Z₀ ×ˢ Set.univ) ∩ E
  have hB_meas : MeasurableSet B := (hZ₀_meas.prod MeasurableSet.univ).inter hmeas_eq
  have hprod_B : (μ₁.prod μ₂) B = 0 := by
    rw [Measure.prod_apply hB_meas]
    have hslice : ∀ x, μ₂ (Prod.mk x ⁻¹' B) = 0 := by
      intro x
      by_cases hx : x ∈ Z₀
      · have hpre : Prod.mk x ⁻¹' B = Prod.mk x ⁻¹' E := by
          ext y
          simp [B, hx]
        rw [hpre]
        exact hx
      · have hpre : Prod.mk x ⁻¹' B = ∅ := by
          ext y
          simp [B, hx]
        rw [hpre, measure_empty]
    simp_rw [hslice, lintegral_zero]
  have hγ₀_ac : γ₀ ≪ μ₁.prod μ₂ := (klDiv_ne_top_iff.mp hkl₀).1
  have hγ₀_B : γ₀ B = 0 := hγ₀_ac hprod_B
  have hdiff_sub : (Z₀ ×ˢ Set.univ) \ E ⊆ {p : 𝒳 × 𝒳 | initState p.1 ≠ initState p.2} := by
    intro p ⟨_, hp2⟩
    exact hp2
  have hγ₀_diff : γ₀ ((Z₀ ×ˢ Set.univ) \ E) = 0 := measure_mono_null hdiff_sub hγ₀.2.2
  have hγ₀_Z₀ : γ₀ (Z₀ ×ˢ Set.univ) = 0 := by
    rw [← measure_sdiff_add_inter (Z₀ ×ˢ Set.univ) hmeas_eq]
    change γ₀ ((Z₀ ×ˢ Set.univ) \ E) + γ₀ B = 0
    rw [hγ₀_diff, hγ₀_B, zero_add]
  have hpre_fst : (Prod.fst ⁻¹' Z₀ : Set (𝒳 × 𝒳)) = Z₀ ×ˢ Set.univ := by ext p; simp
  have hμ₁_Z₀ : μ₁ Z₀ = 0 := by
    rw [← hγ₀.2.1, Measure.fst_apply hZ₀_meas, hpre_fst, hγ₀_Z₀]
  rw [ae_iff]
  have hsub : {x : 𝒳 | ¬ 0 < μ₂.real {y : 𝒳 | initState y = initState x}} ⊆ Z₀ := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx
    have h0 : μ₂.real {y : 𝒳 | initState y = initState x} = 0 :=
      le_antisymm (not_lt.mp hx) measureReal_nonneg
    have hμ₂_0 : μ₂ {y : 𝒳 | initState y = initState x} = 0 :=
      (measureReal_eq_zero_iff (measure_ne_top μ₂ _)).mp h0
    have hpre : Prod.mk x ⁻¹' E = {y : 𝒳 | initState y = initState x} := by
      ext y
      simp [E, eq_comm]
    change μ₂ (Prod.mk x ⁻¹' E) = 0
    rwa [hpre]
  exact measure_mono_null hsub hμ₁_Z₀

omit [MeasurableSpace 𝒳₀] in
/-- Any coupling `\gamma_0 \in \mathcal{U}(\mu_1)` with finite relative entropy against
`\mu_1 \otimes \mu_2` forces `x \mapsto \log \mu_2(\{y' : y'_0 = x_0\})` to be
`\mu_1`-integrable, without requiring pointwise positive fiber mass outside `\mathrm{supp}(\mu_1)`.
-/
theorem integrable_log_fiber_of_klDiv_ne_top {initState : 𝒳 → 𝒳₀} {μ₁ μ₂ : Measure 𝒳}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (hmeas_fiber : ∀ x₀ : 𝒳₀, MeasurableSet {y : 𝒳 | initState y = x₀})
    (hmeas_eq : MeasurableSet {p : 𝒳 × 𝒳 | initState p.1 = initState p.2})
    {γ₀ : Measure (𝒳 × 𝒳)} (hγ₀ : γ₀ ∈ initPreservingPlans initState μ₁)
    (hkl₀ : klDiv γ₀ (μ₁.prod μ₂) ≠ ∞) :
    Integrable (fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})) μ₁ := by
  obtain ⟨hγ₀_prob, hγ₀_fst, hγ₀_init⟩ := hγ₀
  let φ : 𝒳 → ℝ := fun x ↦ Real.log (μ₂.real {y' | initState y' = initState x})
  let E_eq : Set (𝒳 × 𝒳) := {p | initState p.1 = initState p.2}
  have hrew_m : (fun x ↦ μ₂ {y' | initState y' = initState x}) =
      fun x ↦ μ₂ (Prod.mk x ⁻¹' E_eq) := by
    ext x
    congr 1
    ext y
    simp [E_eq, eq_comm]
  have hφ_meas : Measurable φ :=
    Real.measurable_log.comp (ENNReal.measurable_toReal.comp
      (hrew_m ▸ measurable_measure_prodMk_left hmeas_eq))
  have hφ_nonpos : ∀ x, φ x ≤ 0 := fun x ↦
    Real.log_nonpos measureReal_nonneg ((measureReal_mono (Set.subset_univ _)).trans_eq
      probReal_univ)
  let S : Set 𝒳₀ := {u : 𝒳₀ | 0 < μ₂.real {y : 𝒳 | initState y = u}}
  have hcnt : S.Countable := positiveMassFibers_countable hmeas_fiber
  have hCount : Countable (↥S) := hcnt.to_subtype
  let R := μ₁.prod μ₂
  have hγ₀_ac : γ₀ ≪ R := (klDiv_ne_top_iff.mp hkl₀).1
  have hkl_eq : (klDiv γ₀ R).toReal = ∫ p, klFun ((γ₀.rnDeriv R p).toReal) ∂R :=
    toReal_klDiv_eq_integral_klFun hγ₀_ac
  have hkl_int : Integrable (fun p ↦ klFun ((γ₀.rnDeriv R p).toReal)) R :=
    (integrable_klFun_rnDeriv_iff hγ₀_ac).mpr ((klDiv_ne_top_iff.mp hkl₀).2)
  have hdisj_sets : ∀ u v : ↥S, u ≠ v →
      Disjoint {x : 𝒳 | initState x = u.1} {x : 𝒳 | initState x = v.1} := by
    intro u v huv
    rw [Set.disjoint_left]
    intro x hxu hxv
    exact huv (Subtype.ext (hxu.symm.trans hxv))
  have hsum_bound : ∀ T : Finset ↥S,
      ∑ u ∈ T, μ₁.real {x | initState x = u.1} *
        (-Real.log (μ₂.real {y' | initState y' = u.1})) ≤ (klDiv γ₀ R).toReal + 1 := by
    intro T
    let E (u : ↥S) : Set 𝒳 := {x | initState x = u.1}
    let F (u : ↥S) : Set (𝒳 × 𝒳) := E u ×ˢ E u
    have hE_meas : ∀ u, MeasurableSet (E u) := fun u ↦ hmeas_fiber u.1
    have hF_meas : ∀ u, MeasurableSet (F u) := fun u ↦ (hE_meas u).prod (hE_meas u)
    have hF_disj : (T : Set ↥S).PairwiseDisjoint F := by
      intro u _ v _ huv
      change Disjoint (F u) (F v)
      rw [Set.disjoint_left]
      intro p hpu hpv
      exact (Set.disjoint_left.mp (hdisj_sets u v huv)) hpu.1 hpv.1
    have hF_term : ∀ u ∈ T,
        μ₁.real (E u) * (-Real.log (μ₂.real (E u))) - μ₁.real (E u) ≤
          ∫ p in F u, klFun ((γ₀.rnDeriv R p).toReal) ∂R := by
      intro u _
      have hμ₂_pos : 0 < μ₂.real (E u) := u.2
      have hγ₀_F : γ₀.real (F u) = μ₁.real (E u) := by
        have hdiff_sub : (E u ×ˢ Set.univ) \ F u ⊆
            {p : 𝒳 × 𝒳 | initState p.1 ≠ initState p.2} := by
          intro p ⟨hp1, hp2⟩ hEq
          exact hp2 ⟨hp1.1, by change initState p.2 = u.1; rw [← hEq]; exact hp1.1⟩
        have hdiff0 : γ₀ ((E u ×ˢ Set.univ) \ F u) = 0 :=
          measure_mono_null hdiff_sub hγ₀_init
        have hsub : F u ⊆ E u ×ˢ Set.univ := Set.prod_mono_right (Set.subset_univ _)
        have heq_m : γ₀ (E u ×ˢ Set.univ) = γ₀ (F u) := by
          rw [← measure_sdiff_add_inter (E u ×ˢ Set.univ) (hF_meas u),
            Set.inter_eq_right.mpr hsub, hdiff0, zero_add]
        have hpre : (Prod.fst ⁻¹' E u : Set (𝒳 × 𝒳)) = E u ×ˢ Set.univ := by
          ext p; simp
        rw [measureReal_def, ← heq_m, ← hγ₀_fst, measureReal_def, Measure.fst_apply (hE_meas u),
          hpre]
      have hR_F : R.real (F u) = μ₁.real (E u) * μ₂.real (E u) := by
        simp [R, F, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul]
      let y₀ : ℝ := -Real.log (μ₂.real (E u))
      have hexp_y₀ : Real.exp y₀ = (μ₂.real (E u))⁻¹ := by
        dsimp only [y₀]
        rw [Real.exp_neg, Real.exp_log hμ₂_pos]
      have hpt : ∀ p, (γ₀.rnDeriv R p).toReal * y₀ - (Real.exp y₀ - 1) ≤
          klFun ((γ₀.rnDeriv R p).toReal) := fun p ↦
        TauCeti.mul_sub_exp_sub_one_le_klFun ENNReal.toReal_nonneg y₀
      have hint_rn : IntegrableOn (fun p ↦ (γ₀.rnDeriv R p).toReal) (F u) R :=
        (Measure.integrable_toReal_rnDeriv).integrableOn
      have hint_sub : IntegrableOn (fun p ↦ (γ₀.rnDeriv R p).toReal * y₀ - (Real.exp y₀ - 1))
          (F u) R :=
        (hint_rn.mul_const y₀).sub (integrableOn_const (hs := measure_ne_top R (F u)))
      have hmono := setIntegral_mono_on hint_sub (hkl_int.integrableOn) (hF_meas u)
        (fun p _ ↦ hpt p)
      rw [integral_sub (hint_rn.mul_const y₀)
          (integrableOn_const (hs := measure_ne_top R (F u))),
        integral_mul_const, Measure.setIntegral_toReal_rnDeriv hγ₀_ac (F u),
        setIntegral_const, smul_eq_mul, hγ₀_F, hR_F, hexp_y₀] at hmono
      have hsimp : (μ₁.real (E u) * μ₂.real (E u)) * ((μ₂.real (E u))⁻¹ - 1) =
          μ₁.real (E u) * (1 - μ₂.real (E u)) := by
        field_simp [hμ₂_pos.ne']
      rw [hsimp] at hmono
      have hle_mu1 : μ₁.real (E u) * (1 - μ₂.real (E u)) ≤ μ₁.real (E u) := by
        have : 1 - μ₂.real (E u) ≤ 1 := by linarith [hμ₂_pos]
        exact mul_le_of_le_one_right measureReal_nonneg this
      linarith
    have hsum_kl : ∑ u ∈ T, ∫ p in F u, klFun ((γ₀.rnDeriv R p).toReal) ∂R ≤
        (klDiv γ₀ R).toReal := by
      rw [← integral_biUnion_finset T (fun u _ ↦ hF_meas u) hF_disj
        (fun u _ ↦ hkl_int.integrableOn), hkl_eq]
      exact setIntegral_le_integral hkl_int (Filter.Eventually.of_forall fun p ↦
        klFun_nonneg ENNReal.toReal_nonneg)
    have hsum_mu1 : ∑ u ∈ T, μ₁.real (E u) ≤ 1 := by
      have hdisjE : (T : Set ↥S).PairwiseDisjoint E := fun u _ v _ huv ↦ hdisj_sets u v huv
      rw [← measureReal_biUnion_finset hdisjE fun u _ ↦ hE_meas u]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    calc ∑ u ∈ T, μ₁.real (E u) * (-Real.log (μ₂.real (E u)))
        = ∑ u ∈ T, ((μ₁.real (E u) * (-Real.log (μ₂.real (E u))) - μ₁.real (E u)) +
            μ₁.real (E u)) := Finset.sum_congr rfl fun u _ ↦ by ring
      _ = (∑ u ∈ T, (μ₁.real (E u) * (-Real.log (μ₂.real (E u))) - μ₁.real (E u))) +
            ∑ u ∈ T, μ₁.real (E u) := Finset.sum_add_distrib
      _ ≤ (∑ u ∈ T, ∫ p in F u, klFun ((γ₀.rnDeriv R p).toReal) ∂R) +
            ∑ u ∈ T, μ₁.real (E u) := add_le_add (Finset.sum_le_sum hF_term) le_rfl
      _ ≤ (klDiv γ₀ R).toReal + 1 := add_le_add hsum_kl hsum_mu1
  refine ⟨hφ_meas.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm : (fun x ↦ (‖φ x‖ₑ)) = fun x ↦ ENNReal.ofReal (-φ x) := by
    ext x
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonpos (hφ_nonpos x)]
  rw [hnorm]
  let E (u : ↥S) : Set 𝒳 := {x | initState x = u.1}
  let G : Set 𝒳 := ⋃ u : ↥S, E u
  have hG_meas : MeasurableSet G := MeasurableSet.iUnion fun u ↦ hmeas_fiber u.1
  have h_out : ∀ x ∈ Gᶜ, ENNReal.ofReal (-φ x) = 0 := by
    intro x hx
    have hnot : ¬ 0 < μ₂.real {y' | initState y' = initState x} := fun hpos ↦
      hx (Set.mem_iUnion.mpr ⟨⟨initState x, hpos⟩, rfl⟩)
    have h0 : μ₂.real {y' | initState y' = initState x} = 0 :=
      le_antisymm (not_lt.mp hnot) measureReal_nonneg
    simp [φ, h0]
  have hlin : ∫⁻ x, ENNReal.ofReal (-φ x) ∂μ₁ =
      ∑' u : ↥S, μ₁ (E u) * ENNReal.ofReal (-Real.log (μ₂.real (E u))) := by
    rw [← lintegral_add_compl _ hG_meas,
      setLIntegral_congr_fun hG_meas.compl h_out]
    simp only [lintegral_const, zero_mul, add_zero]
    rw [lintegral_iUnion (fun u : ↥S ↦ hmeas_fiber u.1) (fun u v huv ↦ hdisj_sets u v huv)]
    refine tsum_congr fun u ↦ ?_
    have hcon : ∀ x ∈ E u, ENNReal.ofReal (-φ x) = ENNReal.ofReal (-Real.log (μ₂.real (E u))) :=
      fun x hx ↦ by simp [φ, E, Set.mem_ofPred_eq.mp hx]
    rw [setLIntegral_congr_fun (hmeas_fiber u.1) hcon, setLIntegral_const, mul_comm]
  rw [hlin, tsum_eq_iSup_sum]
  have h_sup : ⨆ s : Finset ↥S,
      ∑ u ∈ s, μ₁ (E u) * ENNReal.ofReal (-Real.log (μ₂.real (E u))) ≤
      ENNReal.ofReal ((klDiv γ₀ R).toReal + 1) := by
    refine iSup_le fun T ↦ ?_
    have hmu1_ofReal (u : ↥S) : ENNReal.ofReal (μ₁.real (E u)) = μ₁ (E u) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ₁ _)]
    have hlog_nonpos (u : ↥S) : Real.log (μ₂.real (E u)) ≤ 0 :=
      Real.log_nonpos measureReal_nonneg ((measureReal_mono (Set.subset_univ _)).trans_eq
        probReal_univ)
    calc ∑ u ∈ T, μ₁ (E u) * ENNReal.ofReal (-Real.log (μ₂.real (E u)))
        = ∑ u ∈ T, ENNReal.ofReal (μ₁.real (E u) * (-Real.log (μ₂.real (E u)))) :=
            Finset.sum_congr rfl fun u _ ↦ by
              rw [ENNReal.ofReal_mul measureReal_nonneg, hmu1_ofReal u]
      _ = ENNReal.ofReal (∑ u ∈ T, μ₁.real (E u) * (-Real.log (μ₂.real (E u)))) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun u _ ↦
              mul_nonneg measureReal_nonneg (neg_nonneg.mpr (hlog_nonpos u))]
      _ ≤ ENNReal.ofReal ((klDiv γ₀ R).toReal + 1) := ENNReal.ofReal_le_ofReal (hsum_bound T)
  exact lt_of_le_of_lt h_sup ENNReal.ofReal_lt_top

end FiberLogIntegrability

end Papers.arxiv_2508_20059
