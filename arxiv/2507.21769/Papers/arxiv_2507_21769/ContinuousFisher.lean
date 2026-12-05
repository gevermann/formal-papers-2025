/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Amorino, Arnaud Gloter,
   "Factorization by extremal privacy mechanisms: new insights into efficiency",
   arXiv:2507.21769 (v2), https://arxiv.org/abs/2507.21769v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21769.ContinuousScore
public import PaperLib.Analysis.Convex.ChoquetOrder

import PaperLib.InformationTheory.FisherInformation.ExponentialFamily
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.MeasureComp
import TauCeti.MeasureTheory.Measure.Haar.EuclideanSpace

/-!
# Continuous Maximal Private Fisher Information, Convex Optimization, and Optimal Mechanisms

Formalization of Sections 4.3–4.4 and 7.2 of Amorino and Gloter (`arXiv:2507.21769v2`): Theorem 2
(`contMaxFisherInfo`, `continuous_fisher_bounds`, `continuous_fisher_small_alpha_asymp`),
Proposition 2 (`exists_maximizer_convex_extremal`), Lemma 9 (`contFisherObj`,
`not_contFisherObj_neg_homog`), Theorem 3 (`exists_optimal_extremal_mechanism_continuous`), and
`exists_continuous_fisher_witness` (standard Lean axioms).
-/

public section

open Filter MeasureTheory ProbabilityTheory InformationTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology Matrix InnerProductSpace Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 1. Maximal Private Fisher Information and Theorem 2 -/

section ContinuousMaxFisher

/-- Maximal private Fisher information `\cJ^{\text{max},\alpha}_{\theta_0}` over all `α`-LDP
Markov kernels `Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵` into Polish Borel spaces `𝒵`
(`FactorizationFisher.tex:1385–1388`). -/
@[expose] noncomputable def contMaxFisherInfo.{v} {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (P : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (θ₀ α : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ (𝒵 : Type v) (_ : TopologicalSpace 𝒵) (_ : PolishSpace 𝒵)
      (_ : MeasurableSpace 𝒵) (_ : BorelSpace 𝒵)
      (Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵),
      IsAlphaLDPKernel 𝒳 Q α ∧
      r = (fisherInfo (fun t ↦ Q ∘ₘ P t) θ₀).toReal }

/-- Definitional unfolding of `contMaxFisherInfo`. -/
lemma contMaxFisherInfo_def.{v} {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (P : ℝ → Measure (EuclideanSpace ℝ (Fin d))) (θ₀ α : ℝ) :
    contMaxFisherInfo.{v} 𝒳 P θ₀ α =
      sSup { r : ℝ | ∃ (𝒵 : Type v) (_ : TopologicalSpace 𝒵) (_ : PolishSpace 𝒵)
          (_ : MeasurableSpace 𝒵) (_ : BorelSpace 𝒵)
          (Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵),
          IsAlphaLDPKernel 𝒳 Q α ∧
          r = (fisherInfo (fun t ↦ Q ∘ₘ P t) θ₀).toReal } := rfl

private lemma sum_ulift_bool.{v} {M : Type*} [AddCommMonoid M] (f : ULift.{v} Bool → M) :
    ∑ b : ULift.{v} Bool, f b = f (ULift.up true) + f (ULift.up false) := by
  rw [← Equiv.sum_comp (Equiv.ulift.{v} (α := Bool)).symm f, Fintype.sum_bool]; rfl

private lemma density_facts {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {P₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P₀]
    {p₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hP₀ : P₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x))) :
    Integrable p₀ (domainMeasure 𝒳) ∧ ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1 := by
  have hlint : ∫⁻ x, ENNReal.ofReal (p₀ x) ∂(domainMeasure 𝒳) = 1 := by
    have h1 := measure_univ (μ := P₀)
    rwa [hP₀, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h1
  have hint : Integrable p₀ (domainMeasure 𝒳) := ⟨hp₀_meas.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_eNorm, lintegral_congr fun x ↦ Real.eNorm_eq_ofReal (hp₀_nn x), hlint]
    exact ENNReal.one_lt_top⟩
  exact ⟨hint, (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hp₀_nn) zero_le_one).mp (by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall hp₀_nn), hlint, ENNReal.ofReal_one])⟩

private lemma integrable_score_mul_density_and_zero {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ}
    {u : Lp ℝ 2 (P θ₀)} (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) :
    Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳) ∧
      Integrable (fun x ↦ |s x| * p₀ x) (domainMeasure 𝒳) ∧
      ∫ x, s x * p₀ x ∂(domainMeasure 𝒳) = 0 := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hu_int := ((Lp.memLp u).integrable one_le_two).congr hu
  rw [hPθ₀, integrable_withDensity_iff hp₀_meas.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at hu_int
  have hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳) := hu_int.congr
    (.of_forall fun x ↦ by dsimp only; rw [ENNReal.toReal_ofReal (hp₀_nn x), mul_comm])
  have hw : ∫ x, s x ∂(P θ₀) = ∫ x, s x * p₀ x ∂(domainMeasure 𝒳) := by
    rw [hPθ₀, integral_withDensity_eq_integral_toReal_smul hp₀_meas.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hp₀_nn x), mul_comm])
  exact ⟨hsp_int, hsp_int.abs.congr (.of_forall fun x ↦ by
    dsimp only; rw [abs_mul, abs_of_nonneg (hp₀_nn x)]),
    by rw [← hw, integral_congr_ae hu.symm, hP.integral_eq_zero]⟩

private lemma ae_score_eq_or_density_zero {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {P₀ : Measure (EuclideanSpace ℝ (Fin d))}
    {u : Lp ℝ 2 P₀} {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hP₀ : P₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P₀] s) :
    ∀ᵐ x ∂(domainMeasure 𝒳), u x = s x ∨ p₀ x = 0 := by
  obtain ⟨E, hsub, hE_meas, hE_null⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  rw [hP₀, withDensity_apply _ hE_meas,
    setLIntegral_eq_zero_iff' hE_meas hp₀_meas.ennreal_ofReal.aemeasurable] at hE_null
  exact hE_null.mono fun x hx ↦ by_cases
    (fun hxE : x ∈ E ↦ Or.inr (le_antisymm (ENNReal.ofReal_eq_zero.mp (hx hxE)) (hp₀_nn x)))
    fun hxE ↦ Or.inl (by_contra fun hne ↦ hxE (hsub hne))

private lemma abs_setIntegral_score_mul_density_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {s p₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_nn : ∀ x, 0 ≤ p₀ x) (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    (habs_int : Integrable (fun x ↦ |s x| * p₀ x) (domainMeasure 𝒳))
    (hsp_zero : ∫ x, s x * p₀ x ∂(domainMeasure 𝒳) = 0)
    {F : Set (EuclideanSpace ℝ (Fin d))} (hF : MeasurableSet F) :
    |∫ x in F, s x * p₀ x ∂(domainMeasure 𝒳)| ≤
      (1 / 2) * ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳) := by
  have habs_congr : ∀ S : Set (EuclideanSpace ℝ (Fin d)),
      ∫ x in S, |s x * p₀ x| ∂(domainMeasure 𝒳) = ∫ x in S, |s x| * p₀ x ∂(domainMeasure 𝒳) :=
    fun _ ↦ integral_congr_ae (.of_forall fun x ↦ by
      dsimp only; rw [abs_mul, abs_of_nonneg (hp₀_nn x)])
  have h2 : |∫ x in F, s x * p₀ x ∂(domainMeasure 𝒳)| ≤
      ∫ x in Fᶜ, |s x| * p₀ x ∂(domainMeasure 𝒳) := by
    rw [← abs_neg, show -(∫ x in F, s x * p₀ x ∂(domainMeasure 𝒳)) =
      ∫ x in Fᶜ, s x * p₀ x ∂(domainMeasure 𝒳) by linarith [integral_add_compl hF hsp_int]]
    exact abs_integral_le_integral_abs.trans_eq (habs_congr Fᶜ)
  linarith [integral_add_compl hF habs_int, abs_integral_le_integral_abs.trans_eq (habs_congr F)]

private lemma contMaxFisherInfo_nonempty.{v} {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (P : ℝ → Measure (EuclideanSpace ℝ (Fin d)))
    (θ₀ : ℝ) {α : ℝ} (hα : 0 ≤ α) :
    { r : ℝ | ∃ (𝒵 : Type v) (_ : TopologicalSpace 𝒵) (_ : PolishSpace 𝒵)
        (_ : MeasurableSpace 𝒵) (_ : BorelSpace 𝒵)
        (Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵),
        IsAlphaLDPKernel 𝒳 Q α ∧
        r = (fisherInfo (fun t ↦ Q ∘ₘ P t) θ₀).toReal }.Nonempty := by
  let _m : MeasurableSpace (ULift.{v} Bool) := borel _
  have : BorelSpace (ULift.{v} Bool) := ⟨rfl⟩
  have : PolishSpace (ULift.{v} Bool) :=
    (Homeomorph.ulift.{v} (X := Bool)).isClosedEmbedding.polishSpace
  let Q : Kernel (EuclideanSpace ℝ (Fin d)) (ULift.{v} Bool) :=
    Kernel.const (EuclideanSpace ℝ (Fin d)) (Measure.dirac (ULift.up true))
  refine ⟨_, ULift.{v} Bool, inferInstance, inferInstance, inferInstance, inferInstance, Q,
    ⟨inferInstance, fun x _ x' _ A _ ↦ ?_⟩, rfl⟩
  simp only [Q, Kernel.const_apply]
  exact le_mul_of_one_le_left bot_le
    (by simpa using ENNReal.ofReal_le_ofReal (Real.one_le_exp hα))

private lemma toReal_fisherInfo_extremalContKernel_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s)
    {α : ℝ} {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hext : μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0)
    (hnorm : extremalContNormalized 𝒳 α μ)
    (hlo : Real.exp (-α) ≤ μ.real Set.univ) (hhi : μ.real Set.univ ≤ 1) :
    (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal ≤
      ((Real.exp α - 1) ^ 2 / 4) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 := by
  have h𝒳 := h𝒳_open.measurableSet; have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  obtain ⟨hp₀_int, hp₀_one⟩ := density_facts hp₀_meas hp₀_nn hPθ₀
  obtain ⟨hsp_int, habs_int, hsp_zero⟩ :=
    integrable_score_mul_density_and_zero hP hp₀_meas hp₀_nn hPθ₀ hu
  have hsupp : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α := ae_iff.mpr hext
  have hμ_pos : 0 < μ.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hlo
  let I_abs : ℝ := ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)
  let g_cont : closedBallSet 𝒳 α → ℝ := fun r ↦
    (∫ x, s x * ofLpWeakDual 𝒳 r.1 x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 / max 1 (tildeP 𝒳 p₀ r.1)
  have hg_cont : Continuous g_cont :=
    (((continuous_contPublicScore_num hsp_int).comp continuous_subtype_val).pow 2).div
      ((continuous_const.max (continuous_tildeP hp₀_int)).comp continuous_subtype_val)
      fun r ↦ by linarith [le_max_left (1 : ℝ) (tildeP 𝒳 p₀ r.1)]
  have : CompactSpace (closedBallSet 𝒳 α) := compactSpace_closedBallSet 𝒳 α
  have hg_int : Integrable g_cont μ :=
    hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g_cont)
  have htp : ∀ r, r ∈ extremalSet 𝒳 α → 1 ≤ tildeP 𝒳 p₀ r := fun _ hrE ↦
    (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int (.of_forall hp₀_nn) hp₀_one
      (extremalSet_subset_hyperrectSet 𝒳 α hrE)).1
  have hae_eq : (fun r : closedBallSet 𝒳 α ↦ (Real.exp α - 1) ^ 2 *
      ((∫ x in contPosLevelSet 𝒳 r.1 α, s x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 /
        tildeP 𝒳 p₀ r.1)) =ᵐ[μ] g_cont := hsupp.mono fun r hrE ↦ by
    have hsc := contPublicScore_eq_posLevelSet h𝒳 hsp_int hsp_zero hrE
    rw [contPublicScore_apply] at hsc; dsimp only [g_cont]
    rw [max_eq_right (htp r.1 hrE), (div_left_inj₀ (by linarith [htp r.1 hrE])).mp hsc]; ring
  have hae_bd : ∀ᵐ r ∂μ, g_cont r ≤ ((Real.exp α - 1) ^ 2 / 4) * I_abs ^ 2 := by
    filter_upwards [hsupp, hae_eq] with r hrE hgr
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (abs_setIntegral_score_mul_density_le hp₀_nn
      hsp_int habs_int hsp_zero (measurableSet_contPosLevelSet h𝒳 r.1 α)) 2
    rw [sq_abs] at hpow; rw [← hgr]
    exact (mul_le_mul_of_nonneg_left ((div_le_self (sq_nonneg _) (htp r.1 hrE)).trans
      (by linarith : _ ≤ I_abs ^ 2 / 4)) (sq_nonneg _)).trans_eq (by ring)
  have hcoeff : 0 ≤ ((Real.exp α - 1) ^ 2 / 4) * I_abs ^ 2 := by positivity
  calc (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal
      = ∫ r : closedBallSet 𝒳 α, g_cont r ∂μ := by
          rw [toReal_fisherInfo_bind_extremalContKernel_eq_posLevelSet h𝒳 hμ_pos hsupp hnorm hP
            hp₀_meas hp₀_nn hPθ₀ hu, ← integral_const_mul, integral_congr_ae hae_eq]
    _ ≤ ((Real.exp α - 1) ^ 2 / 4) * I_abs ^ 2 :=
          (integral_mono_ae hg_int (integrable_const _) hae_bd).trans
            (by simpa [mul_comm] using mul_le_mul_of_nonneg_left hhi hcoeff)

/-- Upper bound on the Fisher information of every countable-output `α`-LDP mechanism
(`thm : equivalent alpha petit ctn`, upper bound, L2464–2537). -/
theorem toReal_fisherInfo_countableKernel_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s)
    {𝒵 : Type*} [Countable 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {α : ℝ} {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ} (hq : IsContAlphaLDP 𝒳 q α) (z₀ : 𝒵) :
    (fisherInfo (fun t ↦ countableKernel q z₀ ∘ₘ P t) θ₀).toReal ≤
      ((Real.exp α - 1) ^ 2 / 4) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 := by
  let _m : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := borel _
  have : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := ⟨rfl⟩
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  obtain ⟨μ, _, hext, hnorm, hlo, hhi, hfi_le⟩ :=
    exists_extremalContKernel_fisherInfo_le h𝒳_open h𝒳_ne hq z₀ hP hP_ac
  exact (ENNReal.toReal_mono (hP.bind (extremalContKernel 𝒳 α μ)).fisherInfo_ne_top hfi_le).trans
    (toReal_fisherInfo_extremalContKernel_le h𝒳_open hP hp₀_meas hp₀_nn hPθ₀ hu hext hnorm hlo hhi)

/-- Upper bound on the Fisher information of every standard Borel `α`-LDP Markov kernel
(`thm : equivalent alpha petit ctn`, upper bound, L2464–2537). -/
theorem toReal_fisherInfo_kernel_le {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s)
    {𝒵 : Type*} [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    {α : ℝ} {Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵} (hQ : IsAlphaLDPKernel 𝒳 Q α) :
    (fisherInfo (fun t ↦ Q ∘ₘ P t) θ₀).toReal ≤
      ((Real.exp α - 1) ^ 2 / 4) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 := by
  let _m : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := borel _
  have : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := ⟨rfl⟩
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  obtain ⟨μ, _, hext, hnorm, hlo, hhi, hfi_le⟩ :=
    exists_extremalContKernel_fisherInfo_le_kernel h𝒳_open h𝒳_ne hQ hP hP_ac
  exact (ENNReal.toReal_mono (hP.bind (extremalContKernel 𝒳 α μ)).fisherInfo_ne_top hfi_le).trans
    (toReal_fisherInfo_extremalContKernel_le h𝒳_open hP hp₀_meas hp₀_nn hPθ₀ hu hext hnorm hlo hhi)

/-- Upper bound of **Theorem 2 (`thm : equivalent alpha petit ctn`, L1392–1408, L2464–2537)**
on `contMaxFisherInfo.{v}`:
`\cJ^{\text{max},\alpha}_{\theta_0} ≤ ((e^α - 1)^2 / 4) * (∫ |s| p₀)^2` for all `α ≥ 0`. -/
theorem continuous_fisher_upper_bound.{v} {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) {α : ℝ} (hα : 0 ≤ α) :
    contMaxFisherInfo.{v} 𝒳 P θ₀ α ≤
      ((Real.exp α - 1) ^ 2 / 4) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 :=
  csSup_le (contMaxFisherInfo_nonempty.{v} 𝒳 P θ₀ hα) fun _ ⟨_, _, _, _, _, _Q, hQ, h⟩ ↦ h ▸
    toReal_fisherInfo_kernel_le h𝒳_open h𝒳_ne hP hP_ac hp₀_meas hp₀_nn hPθ₀ hu hQ

private noncomputable def twoPointFn {d : ℕ} (F : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  1 + (Real.exp α - 1) * F.indicator (fun _ ↦ (1 : ℝ)) x

private lemma twoPointFn_mem_Icc {d : ℕ} {F : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα : 0 ≤ α) (x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ twoPointFn F α x ∧ twoPointFn F α x ≤ Real.exp α := by
  by_cases hx : x ∈ F <;> simp [twoPointFn, hx, Real.one_le_exp hα]

private lemma twoPointFn_partition_sum {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (1 / (1 + Real.exp α)) * (twoPointFn { y | 0 < f y } α x +
      twoPointFn { y | f y ≤ 0 } α x) = 1 := by
  have h1e : 1 + Real.exp α ≠ 0 := by linarith [Real.exp_pos α]
  dsimp only [twoPointFn]; by_cases hx : 0 < f x
  · simp [Set.indicator, hx, hx.not_ge]; field_simp [h1e]; ring
  · simp [Set.indicator, hx, le_of_not_gt hx]; field_simp [h1e]

private lemma memLp_twoPointFn {d : ℕ} {𝒳 F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) {α : ℝ} (hα : 0 ≤ α) : MemLp (twoPointFn F α) ∞ (domainMeasure 𝒳) :=
  memLp_top_of_bound (measurable_const.add (measurable_const.mul
    (measurable_const.indicator hF))).aestronglyMeasurable (Real.exp α) (.of_forall fun x ↦ by
      have hbd := twoPointFn_mem_Icc hα (F := F) x
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hbd.1])]; exact hbd.2)

private lemma twoPointPt_mem_extremalSet {d : ℕ} {𝒳 F : Set (EuclideanSpace ℝ (Fin d))}
    (hF : MeasurableSet F) {α : ℝ} (hα : 0 ≤ α) :
    toLpWeakDual 𝒳 (memLp_twoPointFn (𝒳 := 𝒳) hF hα).toLp ∈ extremalSet 𝒳 α := by
  refine ⟨?_, ?_⟩ <;> filter_upwards [(memLp_twoPointFn (𝒳 := 𝒳) hF hα).coeFn_toLp] with x hx <;>
    rw [ofLpWeakDual_toLpWeakDual, hx] <;> by_cases hxF : x ∈ F <;>
    simp [twoPointFn, hxF, Real.one_le_exp hα]

private noncomputable def twoPointBallPt {d : ℕ} (𝒳 F : Set (EuclideanSpace ℝ (Fin d)))
    (hF : MeasurableSet F) {α : ℝ} (hα : 0 ≤ α) : closedBallSet 𝒳 α :=
  ⟨toLpWeakDual 𝒳 (memLp_twoPointFn (𝒳 := 𝒳) hF hα).toLp, hyperrectSet_subset_closedBallSet 𝒳 hα
    (extremalSet_subset_hyperrectSet 𝒳 α (twoPointPt_mem_extremalSet hF hα))⟩

private lemma ae_evalOp_twoPointBallPt {d : ℕ} {𝒳 F : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) (hF : MeasurableSet F) {α : ℝ} (hα : 0 ≤ α) :
    ∀ᵐ x ∂(domainMeasure 𝒳), evalOp 𝒳 (twoPointBallPt 𝒳 F hF hα).1 x = twoPointFn F α x := by
  filter_upwards [evalOp_ae_eq_ofLpWeakDual h𝒳 (twoPointBallPt 𝒳 F hF hα).1,
    (memLp_twoPointFn (𝒳 := 𝒳) hF hα).coeFn_toLp] with x h1 h2
  rw [h1]; change ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 (memLp_twoPointFn hF hα).toLp) x = _
  rw [ofLpWeakDual_toLpWeakDual, h2]

private noncomputable def twoPointMeasure {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (F₁ F₂ : Set (EuclideanSpace ℝ (Fin d))) (hF₁ : MeasurableSet F₁) (hF₂ : MeasurableSet F₂)
    {α : ℝ} (hα : 0 ≤ α) : Measure (closedBallSet 𝒳 α) :=
  ENNReal.ofReal (1 / (1 + Real.exp α)) •
    (Measure.dirac (twoPointBallPt 𝒳 F₁ hF₁ hα) + Measure.dirac (twoPointBallPt 𝒳 F₂ hF₂ hα))

private lemma twoPoint_measure_spec {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) {α : ℝ} (hα : 0 ≤ α) :
    let F₁ : Set (EuclideanSpace ℝ (Fin d)) := { x | 0 < (u : EuclideanSpace ℝ (Fin d) → ℝ) x }
    let F₂ : Set (EuclideanSpace ℝ (Fin d)) := { x | (u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ 0 }
    let hF₁ : MeasurableSet F₁ := u.1.measurable measurableSet_Ioi
    let hF₂ : MeasurableSet F₂ := u.1.measurable measurableSet_Iic
    let μ := twoPointMeasure 𝒳 F₁ F₂ hF₁ hF₂ hα
    IsFiniteMeasure μ ∧ μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 ∧
      extremalContNormalized 𝒳 α μ ∧ Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 ∧
      ((Real.exp α - 1) ^ 2 / (2 * Real.exp α * (1 + Real.exp α))) *
          (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 ≤
        (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal := by
  intro F₁ F₂ hF₁ hF₂ μ
  have h𝒳 := h𝒳_open.measurableSet; have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  obtain ⟨hp₀_int, hp₀_one⟩ := density_facts hp₀_meas hp₀_nn hPθ₀
  obtain ⟨hsp_int, habs_int, hsp_zero⟩ :=
    integrable_score_mul_density_and_zero hP hp₀_meas hp₀_nn hPθ₀ hu
  have he_pos := Real.exp_pos α; have h1e_pos : 0 < 1 + Real.exp α := by linarith
  let c : ℝ := 1 / (1 + Real.exp α); have hc_nn : 0 ≤ c := by positivity
  have hμ_fin : IsFiniteMeasure μ := ⟨by simp [μ, twoPointMeasure]⟩
  have hμ_ext : μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 := by
    simp [μ, twoPointMeasure, twoPointBallPt, twoPointPt_mem_extremalSet (𝒳 := 𝒳) hF₁ hα,
      twoPointPt_mem_extremalSet (𝒳 := 𝒳) hF₂ hα]
  have hhyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    (ae_iff.mpr hμ_ext).mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hμ_norm : extremalContNormalized 𝒳 α μ := by
    rw [extremalContNormalized_iff]
    filter_upwards [ae_evalOp_twoPointBallPt h𝒳 hF₁ hα,
      ae_evalOp_twoPointBallPt h𝒳 hF₂ hα] with x hx1 hx2
    have hm : StronglyMeasurable fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x :=
      ((measurable_evalOp h𝒳 α).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
    dsimp only [μ, twoPointMeasure]
    rw [integral_smul_measure, integral_add_measure (integrable_dirac' hm eNorm_lt_top)
      (integrable_dirac' hm eNorm_lt_top), integral_dirac' _ _ hm, integral_dirac' _ _ hm,
      ENNReal.toReal_ofReal hc_nn, smul_eq_mul, hx1, hx2]
    exact twoPointFn_partition_sum (u : EuclideanSpace ℝ (Fin d) → ℝ) α x
  have hmass := mass_bounds_of_extremalContNormalized h𝒳
    (domainMeasure_ne_zero_of_isOpen_nonempty h𝒳_open h𝒳_ne) hhyp hμ_norm
  have hμ_pos : 0 < μ.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hmass.1
  have hae_su : ∀ᵐ x ∂(domainMeasure 𝒳),
      s x * p₀ x = (u : EuclideanSpace ℝ (Fin d) → ℝ) x * p₀ x ∧
      |s x| * p₀ x = |(u : EuclideanSpace ℝ (Fin d) → ℝ) x| * p₀ x :=
    (ae_score_eq_or_density_zero hp₀_meas hp₀_nn hPθ₀ hu).mono
      fun _ hx ↦ by rcases hx with h | h <;> simp [h]
  have hdisj : Disjoint F₁ F₂ :=
    Set.disjoint_left.mpr fun _ (h1 : 0 < _) (h2 : _ ≤ 0) ↦ not_le_of_gt h1 h2
  have hunion : F₁ ∪ F₂ = Set.univ :=
    Set.eq_univ_of_forall fun x ↦ lt_or_ge 0 ((u : EuclideanSpace ℝ (Fin d) → ℝ) x)
  have hsplit := (setIntegral_union hdisj hF₂ hsp_int.integrableOn
    hsp_int.integrableOn).symm.trans (by rw [hunion, setIntegral_univ, hsp_zero])
  have habs_split := (setIntegral_union hdisj hF₂ habs_int.integrableOn
    habs_int.integrableOn).symm.trans (by rw [hunion, setIntegral_univ])
  have hF₁_eq : ∫ x in F₁, s x * p₀ x ∂(domainMeasure 𝒳) =
      ∫ x in F₁, |s x| * p₀ x ∂(domainMeasure 𝒳) :=
    setIntegral_congr_ae hF₁ (hae_su.mono fun _ ⟨h1, h2⟩ hx ↦ by rw [h1, h2, abs_of_pos hx])
  have hF₂_eq : ∫ x in F₂, s x * p₀ x ∂(domainMeasure 𝒳) =
      -∫ x in F₂, |s x| * p₀ x ∂(domainMeasure 𝒳) := by
    rw [← integral_neg]; exact setIntegral_congr_ae hF₂
      (hae_su.mono fun _ ⟨h1, h2⟩ hx ↦ by rw [h1, h2, abs_of_nonpos hx]; ring)
  let I_abs : ℝ := ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)
  have hF₁_int : ∫ x in F₁, s x * p₀ x ∂(domainMeasure 𝒳) = (1 / 2) * I_abs := by linarith
  have hF₂_int : ∫ x in F₂, s x * p₀ x ∂(domainMeasure 𝒳) = -((1 / 2) * I_abs) := by linarith
  have h_num : ∀ (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F),
      ∫ x, s x * ofLpWeakDual 𝒳 (twoPointBallPt 𝒳 F hF hα).1 x * p₀ x ∂(domainMeasure 𝒳) =
        (Real.exp α - 1) * ∫ x in F, s x * p₀ x ∂(domainMeasure 𝒳) := fun F hF ↦ by
    rw [integral_congr_ae ((memLp_twoPointFn (𝒳 := 𝒳) hF hα).coeFn_toLp.mono fun x hx ↦ by
      change s x * ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 (memLp_twoPointFn hF hα).toLp) x * p₀ x =
        s x * p₀ x + (Real.exp α - 1) * F.indicator (fun y ↦ s y * p₀ y) x
      rw [ofLpWeakDual_toLpWeakDual, hx, twoPointFn]; by_cases hxF : x ∈ F <;> simp [hxF]; ring),
      integral_add hsp_int ((hsp_int.indicator hF).const_mul _), hsp_zero, zero_add,
      integral_const_mul, integral_indicator hF]
  have hfi := toReal_fisherInfo_bind_extremalContKernel_eq_integral h𝒳 hμ_pos hhyp hμ_norm hP
    hp₀_meas hp₀_nn hPθ₀ hu
  have hm_obj : StronglyMeasurable fun r : closedBallSet 𝒳 α ↦
      (∫ x, s x * ofLpWeakDual 𝒳 r.1 x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 / tildeP 𝒳 p₀ r.1 :=
    ((((continuous_contPublicScore_num hsp_int).measurable.pow_const 2).div
      (continuous_tildeP hp₀_int).measurable).comp
      continuous_subtype_val.measurable).stronglyMeasurable
  dsimp only [μ, twoPointMeasure] at hfi
  rw [integral_smul_measure, integral_add_measure (integrable_dirac' hm_obj eNorm_lt_top)
    (integrable_dirac' hm_obj eNorm_lt_top), integral_dirac' _ _ hm_obj,
    integral_dirac' _ _ hm_obj, ENNReal.toReal_ofReal hc_nn, smul_eq_mul] at hfi
  have h_term : ∀ (F : Set (EuclideanSpace ℝ (Fin d))) (hF : MeasurableSet F),
      (∫ x in F, s x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 = (1 / 4) * I_abs ^ 2 →
      ((Real.exp α - 1) ^ 2 / (4 * Real.exp α)) * I_abs ^ 2 ≤
        (∫ x, s x * ofLpWeakDual 𝒳 (twoPointBallPt 𝒳 F hF hα).1 x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 /
          tildeP 𝒳 p₀ (twoPointBallPt 𝒳 F hF hα).1 := fun F hF hF_sq ↦ by
    have htp := tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int (.of_forall hp₀_nn) hp₀_one
      (extremalSet_subset_hyperrectSet 𝒳 α (twoPointPt_mem_extremalSet hF hα))
    have htp1 : 1 ≤ tildeP 𝒳 p₀ (twoPointBallPt 𝒳 F hF hα).1 := htp.1
    rw [h_num F hF, mul_pow, hF_sq]
    exact (by ring : ((Real.exp α - 1) ^ 2 / (4 * Real.exp α)) * I_abs ^ 2 =
      ((Real.exp α - 1) ^ 2 * ((1 / 4) * I_abs ^ 2)) / Real.exp α) ▸
      div_le_div_of_nonneg_left (by positivity) (by linarith [htp1]) htp.2
  refine ⟨hμ_fin, hμ_ext, hμ_norm, hmass.1, hmass.2, ?_⟩
  dsimp only [μ, twoPointMeasure]; rw [hfi]
  exact le_trans (by dsimp only [c]; field_simp [he_pos.ne', h1e_pos.ne']; ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add (h_term F₁ hF₁ (by rw [hF₁_int]; ring))
      (h_term F₂ hF₂ (by rw [hF₂_int]; ring))) hc_nn)

/-- Lower bound via the explicit 2-point extremal measure
`μ = (1 / (1 + exp α)) • (δ_{r₁} + δ_{r₂})` (`eq: qmu 28.5`, L2500–2537). -/
theorem continuous_fisher_lower_bound_extremal {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) {α : ℝ} (hα : 0 ≤ α) :
    ∃ μ : Measure (closedBallSet 𝒳 α),
      IsFiniteMeasure μ ∧ μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 ∧
      extremalContNormalized 𝒳 α μ ∧ Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 ∧
      ((Real.exp α - 1) ^ 2 / (2 * Real.exp α * (1 + Real.exp α))) *
          (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 ≤
        (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal :=
  ⟨_, twoPoint_measure_spec h𝒳_open h𝒳_ne hP hp₀_meas hp₀_nn hPθ₀ hu hα⟩

/-- Universe-polymorphic `ULift.{v} Bool` binary realization of the two-point extremal lower
bound, witnessing `contMaxFisherInfo.{v} 𝒳 P θ₀ α`. -/
theorem continuous_fisher_lower_bound_ulift.{v} {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) {α : ℝ} (hα : 0 ≤ α) :
    ∃ (𝒵 : Type v) (_ : Countable 𝒵) (_ : MeasurableSpace 𝒵) (_ : MeasurableSingletonClass 𝒵)
      (q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ) (_ : IsContAlphaLDP 𝒳 q α) (z₀ : 𝒵),
      ((Real.exp α - 1) ^ 2 / (2 * Real.exp α * (1 + Real.exp α))) *
          (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 ≤
        (fisherInfo (fun t ↦ countableKernel q z₀ ∘ₘ P t) θ₀).toReal := by
  let _mW : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := borel _
  have : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := ⟨rfl⟩
  let _mB : MeasurableSpace (ULift.{v} Bool) := ⊤
  have : MeasurableSingletonClass (ULift.{v} Bool) := ⟨fun _ ↦ trivial⟩
  have h𝒳 := h𝒳_open.measurableSet; have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  let F₁ : Set (EuclideanSpace ℝ (Fin d)) := { x | 0 < (u : EuclideanSpace ℝ (Fin d) → ℝ) x }
  let F₂ : Set (EuclideanSpace ℝ (Fin d)) := { x | (u : EuclideanSpace ℝ (Fin d) → ℝ) x ≤ 0 }
  have hF₁ : MeasurableSet F₁ := u.1.measurable measurableSet_Ioi
  have hF₂ : MeasurableSet F₂ := u.1.measurable measurableSet_Iic
  let F : Bool → Set (EuclideanSpace ℝ (Fin d)) := fun b ↦ if b then F₁ else F₂
  let μ := twoPointMeasure 𝒳 F₁ F₂ hF₁ hF₂ hα
  obtain ⟨_, hμ_ext, hμ_norm, hlo, -, hlow_ext⟩ :=
    twoPoint_measure_spec h𝒳_open h𝒳_ne hP hp₀_meas hp₀_nn hPθ₀ hu hα
  have hμ_pos : 0 < μ.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hlo
  have hhyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    (ae_iff.mpr hμ_ext).mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  let c : ℝ := 1 / (1 + Real.exp α); have hc_nn : 0 ≤ c := by positivity
  let qBin : EuclideanSpace ℝ (Fin d) → ULift.{v} Bool → ℝ :=
    fun x b ↦ c * twoPointFn (F b.down) α x
  have hqBin_ldp : IsContAlphaLDP 𝒳 qBin α := by
    refine ⟨fun x b ↦ mul_nonneg hc_nn (by linarith [(twoPointFn_mem_Icc hα (F := F b.down) x).1]),
      fun b ↦ measurable_const.mul (measurable_const.add
        (measurable_const.mul (measurable_const.indicator (by cases b.down <;> assumption)))),
      .of_forall fun x ↦ ?_, fun b ↦ .of_forall fun x ↦ .of_forall fun x' ↦ ?_⟩
    · rw [tsum_fintype, sum_ulift_bool]
      exact (mul_add _ _ _).symm.trans (twoPointFn_partition_sum _ α x)
    · calc qBin x b ≤ c * Real.exp α :=
            mul_le_mul_of_nonneg_left (twoPointFn_mem_Icc hα (F := F b.down) x).2 hc_nn
        _ = Real.exp α * (c * 1) := by ring
        _ ≤ Real.exp α * qBin x' b := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (twoPointFn_mem_Icc hα (F := F b.down) x').1 hc_nn) (Real.exp_pos α).le
  let T : ULift.{v} Bool → closedBallSet 𝒳 α := fun b ↦
    if b.down then twoPointBallPt 𝒳 F₁ hF₁ hα else twoPointBallPt 𝒳 F₂ hF₂ hα
  have hT_meas : Measurable T := measurable_of_countable T
  have hker_ae : ∀ᵐ x ∂(domainMeasure 𝒳),
      (countableKernel qBin (ULift.up true) x).map T = extremalContKernel 𝒳 α μ x := by
    filter_upwards [ae_extremalContKernel_eq_withDensity_evalOp h𝒳 hμ_pos hhyp hμ_norm,
      hqBin_ldp.2.2.1, ae_evalOp_twoPointBallPt h𝒳 hF₁ hα,
      ae_evalOp_twoPointBallPt h𝒳 hF₂ hα] with x hx_ker hx_sum hx1 hx2
    ext A hA
    rw [Measure.map_apply hT_meas hA,
      countableKernel_apply_of_tsum_eq_one (ULift.up true) hqBin_ldp.2.1 (hqBin_ldp.1 x) hx_sum,
      discretePMFMeasure_apply, tsum_fintype, sum_ulift_bool, hx_ker, withDensity_apply _ hA]
    have hm_ind : Measurable (A.indicator fun r : closedBallSet 𝒳 α ↦
        ENNReal.ofReal (evalOp 𝒳 r.1 x)) :=
      ((measurable_evalOp h𝒳 α).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
        |>.indicator hA
    rw [← lintegral_indicator hA]; dsimp only [μ, twoPointMeasure]
    rw [lintegral_smul_measure, lintegral_add_measure, lintegral_dirac' _ hm_ind,
      lintegral_dirac' _ hm_ind, smul_eq_mul, mul_add]
    have hc_inv : 0 ≤ (1 + Real.exp α)⁻¹ := by positivity
    congr 1 <;> [by_cases h1 : twoPointBallPt 𝒳 F₁ hF₁ hα ∈ A <;>
      simp [h1, T, qBin, F, c, hx1, ENNReal.ofReal_mul hc_inv];
      by_cases h2 : twoPointBallPt 𝒳 F₂ hF₂ hα ∈ A <;>
      simp [h2, T, qBin, F, c, hx2, ENNReal.ofReal_mul hc_inv]]
  have hQ_bin := hP.bind (countableKernel qBin (ULift.up true))
  have hmap_eq : ∀ᶠ t in 𝓝 θ₀,
      (countableKernel qBin (ULift.up true) ∘ₘ P t).map T = extremalContKernel 𝒳 α μ ∘ₘ P t :=
    hP_ac.mono fun t ht ↦ by
      rw [Measure.map_bind (countableKernel qBin (ULift.up true)).aemeasurable hT_meas.aemeasurable]
      exact Measure.bind_congr_right (ht.ae_le hker_ae)
  exact ⟨ULift.{v} Bool, inferInstance, inferInstance, inferInstance, qBin, hqBin_ldp,
    ULift.up true, hlow_ext.trans (ENNReal.toReal_mono hQ_bin.fisherInfo_ne_top
      (fisherInfo_congr_nhds hmap_eq ▸ hQ_bin.fisherInfo_map_le hT_meas (hQ_bin.map hT_meas)))⟩

private lemma fisherInfo_map_equiv {Ω 𝒴 : Type*} [MeasurableSpace Ω] [MeasurableSpace 𝒴]
    {Q : ℝ → Measure Ω} {θ₀ : ℝ} {v : Lp ℝ 2 (Q θ₀)}
    (hQ : HasScoreAt Q θ₀ v) (e : Ω ≃ᵐ 𝒴) :
    fisherInfo (fun t ↦ (Q t).map e) θ₀ = fisherInfo Q θ₀ := by
  have he : Measurable e := e.measurable
  have he_symm : Measurable e.symm := e.symm.measurable
  have hQm := hQ.map he
  have hround : (fun t ↦ ((Q t).map e).map e.symm) = Q := funext fun t ↦ by
    rw [Measure.map_map he_symm he, e.symm_comp_self, Measure.map_id]
  refine le_antisymm (hQ.fisherInfo_map_le he hQm) ?_
  calc fisherInfo Q θ₀
      = fisherInfo (fun t ↦ ((Q t).map e).map e.symm) θ₀ := by rw [hround]
    _ ≤ fisherInfo (fun t ↦ (Q t).map e) θ₀ := hQm.fisherInfo_map_le he_symm (hQm.map he_symm)

/-- Pushforward through `ULift` embeds any extremal mechanism `extremalContKernel 𝒳 α μ` into
the Polish-space supremum `contMaxFisherInfo.{v}` without loss of Fisher information. -/
theorem toReal_fisherInfo_extremalContKernel_le_contMaxFisherInfo.{v} {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s)
    {α : ℝ} {μ : Measure (closedBallSet 𝒳 α)}
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α)
    (hlo : Real.exp (-α) ≤ μ.real Set.univ) (hhi : μ.real Set.univ ≤ 1) :
    (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal ≤
      contMaxFisherInfo.{v} 𝒳 P θ₀ α := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have := polishSpace_closedBallSet 𝒳 α
  let e : closedBallSet 𝒳 α ≃ₜ ULift.{v} (closedBallSet 𝒳 α) :=
    (Homeomorph.ulift.{v} (X := closedBallSet 𝒳 α)).symm
  let _mU : MeasurableSpace (ULift.{v} (closedBallSet 𝒳 α)) := borel _
  have _bU : BorelSpace (ULift.{v} (closedBallSet 𝒳 α)) := ⟨rfl⟩
  have _pU : PolishSpace (ULift.{v} (closedBallSet 𝒳 α)) :=
    (Homeomorph.ulift.{v} (X := closedBallSet 𝒳 α)).isClosedEmbedding.polishSpace
  have he_meas : Measurable e := e.continuous.measurable
  have hQ_ext := isAlphaLDPKernel_extremalContKernel h𝒳_open hsupp hlo hhi
  have : IsMarkovKernel (extremalContKernel 𝒳 α μ) := hQ_ext.1
  let Q_up : Kernel (EuclideanSpace ℝ (Fin d)) (ULift.{v} (closedBallSet 𝒳 α)) :=
    (extremalContKernel 𝒳 α μ).map e
  have hQ_up_ldp : IsAlphaLDPKernel 𝒳 Q_up α := by
    refine ⟨Kernel.IsMarkovKernel.map (extremalContKernel 𝒳 α μ) he_meas, fun x hx x' hx' A hA ↦ ?_⟩
    rw [Kernel.map_apply' _ he_meas x hA, Kernel.map_apply' _ he_meas x' hA]
    exact hQ_ext.2 x hx x' hx' (e ⁻¹' A) (he_meas hA)
  have hbind_eq : (fun t ↦ Q_up ∘ₘ P t) =
      fun t ↦ (extremalContKernel 𝒳 α μ ∘ₘ P t).map e := funext fun t ↦ by
    rw [Measure.map_bind (extremalContKernel 𝒳 α μ).aemeasurable he_meas.aemeasurable]
    exact Measure.bind_congr_right (.of_forall fun x ↦
      Kernel.map_apply (extremalContKernel 𝒳 α μ) he_meas x)
  have hfi_eq : fisherInfo (fun t ↦ Q_up ∘ₘ P t) θ₀ =
      fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀ := by
    rw [hbind_eq]
    exact fisherInfo_map_equiv (hP.bind (extremalContKernel 𝒳 α μ)) e.toMeasurableEquiv
  have hbdd : BddAbove { r : ℝ | ∃ (𝒵 : Type v) (_ : TopologicalSpace 𝒵) (_ : PolishSpace 𝒵)
      (_ : MeasurableSpace 𝒵) (_ : BorelSpace 𝒵)
      (Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵),
      IsAlphaLDPKernel 𝒳 Q α ∧ r = (fisherInfo (fun t ↦ Q ∘ₘ P t) θ₀).toReal } :=
    ⟨_, fun _ ⟨_, _, _, _, _, _Q, hQ, h⟩ ↦
      h ▸ toReal_fisherInfo_kernel_le h𝒳_open h𝒳_ne hP hP_ac hp₀_meas hp₀_nn hPθ₀ hu hQ⟩
  exact contMaxFisherInfo_def.{v} 𝒳 P θ₀ α ▸
    le_csSup hbdd ⟨ULift.{v} (closedBallSet 𝒳 α), inferInstance, _pU, _mU, _bU, Q_up,
      hQ_up_ldp, by rw [hfi_eq]⟩

/-- **Theorem 2 (`thm : equivalent alpha petit ctn`, L1384–1408)**: two-sided bounds on
`contMaxFisherInfo.{v}` valid for all `α > 0`
(`\eqref{eq : encadrement Fisher ctn small alpha}`). -/
theorem continuous_fisher_bounds.{v} {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) {α : ℝ} (hα : 0 < α) :
    ((Real.exp α - 1) ^ 2 / (2 * Real.exp α * (1 + Real.exp α))) *
        (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 ≤
      contMaxFisherInfo.{v} 𝒳 P θ₀ α ∧
    contMaxFisherInfo.{v} 𝒳 P θ₀ α ≤
      ((Real.exp α - 1) ^ 2 / 4) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 := by
  refine ⟨?_, continuous_fisher_upper_bound h𝒳_open h𝒳_ne hP hP_ac hp₀_meas hp₀_nn hPθ₀ hu hα.le⟩
  let _mW : MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := borel _
  have : BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) := ⟨rfl⟩
  obtain ⟨μ, _, hext, _, hlo, hhi, hlow⟩ :=
    continuous_fisher_lower_bound_extremal h𝒳_open h𝒳_ne hP hp₀_meas hp₀_nn hPθ₀ hu hα.le
  exact hlow.trans (toReal_fisherInfo_extremalContKernel_le_contMaxFisherInfo.{v} h𝒳_open h𝒳_ne
    hP hP_ac hp₀_meas hp₀_nn hPθ₀ hu
    ((ae_iff.mpr hext).mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr) hlo hhi)

/-- **Theorem 2, asymptotic part (`thm : equivalent alpha petit ctn`, L1403–1407)**: when
`0 < ∫ |s| p₀`, `contMaxFisherInfo.{v} 𝒳 P θ₀ α / ((α ^ 2 / 4) * (∫ |s| p₀)^2) → 1` as
`α → 0⁺`. -/
theorem continuous_fisher_small_alpha_asymp.{v} {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s)
    (hI_pos : 0 < ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) :
    Tendsto (fun α : ℝ ↦ contMaxFisherInfo.{v} 𝒳 P θ₀ α /
      ((α ^ 2 / 4) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  set I_abs : ℝ := ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)
  have hslope : Tendsto (fun α : ℝ ↦ (Real.exp α - 1) / α) (𝓝[>] 0) (𝓝 1) := by
    have hd := (Real.hasDerivAt_exp (0 : ℝ)).tendsto_slope_zero
    simp only [zero_add, Real.exp_zero, smul_eq_mul] at hd
    exact (hd.mono_left (nhdsWithin_mono _ fun _ h ↦ ne_of_gt h)).congr fun α ↦ by ring
  have hfactor : Tendsto (fun α : ℝ ↦ (2 : ℝ) / (Real.exp α * (1 + Real.exp α)))
      (𝓝[>] 0) (𝓝 1) := by
    have hlim : ContinuousAt (fun α : ℝ ↦ (2 : ℝ) / (Real.exp α * (1 + Real.exp α))) 0 :=
      ContinuousAt.div continuousAt_const (Real.continuous_exp.continuousAt.mul
        (continuousAt_const.add Real.continuous_exp.continuousAt)) (by positivity)
    simpa [Real.exp_zero, show (2 : ℝ) / (1 + 1) = 1 by norm_num] using
      hlim.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa only [one_pow, one_mul] using (hslope.pow 2).mul hfactor)
    (by simpa only [one_pow] using hslope.pow 2) ?_ ?_ <;>
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
  · have hbd := (continuous_fisher_bounds.{v} h𝒳_open h𝒳_ne hP hP_ac hp₀_meas hp₀_nn hPθ₀ hu hα).1
    have he_pos := Real.exp_pos α; have h1e_pos : 0 < 1 + Real.exp α := by linarith
    rw [show ((Real.exp α - 1) / α) ^ 2 * (2 / (Real.exp α * (1 + Real.exp α))) =
        (((Real.exp α - 1) ^ 2 / (2 * Real.exp α * (1 + Real.exp α))) * I_abs ^ 2) /
          ((α ^ 2 / 4) * I_abs ^ 2) by
      field_simp [hα.ne', hI_pos.ne', he_pos.ne', h1e_pos.ne']; ring]
    exact div_le_div_of_nonneg_right hbd (by positivity)
  · have hbd := (continuous_fisher_bounds.{v} h𝒳_open h𝒳_ne hP hP_ac hp₀_meas hp₀_nn hPθ₀ hu hα).2
    rw [show ((Real.exp α - 1) / α) ^ 2 =
        (((Real.exp α - 1) ^ 2 / 4) * I_abs ^ 2) / ((α ^ 2 / 4) * I_abs ^ 2) by
      field_simp [hα.ne', hI_pos.ne']]
    exact div_le_div_of_nonneg_right hbd (by positivity)

end ContinuousMaxFisher

/-! ### 2. Convex Maximization over Extremal Measures (Proposition 2) -/

section ConvexOptimization

/-- Admissible sub-probability measures concentrated on `extremalSet 𝒳 α` satisfying the
normalization condition `extremalContNormalized 𝒳 α μ` (`\eqref{eq : optimisation pb ctn J}`). -/
@[expose] def IsAdmissibleExtremalMeasure {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (closedBallSet 𝒳 α)) : Prop :=
  μ Set.univ ≤ 1 ∧ (∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) ∧ extremalContNormalized 𝒳 α μ

/-- Definitional unfolding of `IsAdmissibleExtremalMeasure`. -/
lemma isAdmissibleExtremalMeasure_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] (μ : Measure (closedBallSet 𝒳 α)) :
    IsAdmissibleExtremalMeasure 𝒳 α μ =
      (μ Set.univ ≤ 1 ∧ (∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) ∧ extremalContNormalized 𝒳 α μ) := rfl

/-- Characterization of `IsAdmissibleExtremalMeasure`. -/
lemma isAdmissibleExtremalMeasure_iff {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] {μ : Measure (closedBallSet 𝒳 α)} :
    IsAdmissibleExtremalMeasure 𝒳 α μ ↔
      μ Set.univ ≤ 1 ∧ (∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α) ∧ extremalContNormalized 𝒳 α μ := Iff.rfl

private lemma weakDual_indicatorConstLp_eq_setIntegral' {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S) (hS_top : domainMeasure 𝒳 S ≠ ∞) :
    r (indicatorConstLp 1 hS hS_top (1 : ℝ)) = ∫ x in S, ofLpWeakDual 𝒳 r x ∂(domainMeasure 𝒳) := by
  rw [weakDual_apply_eq_integral, ← integral_indicator hS]
  exact integral_congr_ae ((indicatorConstLp_coeFn (p := (1 : ℝ≥0∞)) (μ := domainMeasure 𝒳)
    (hs := hS) (hμs := hS_top) (c := (1 : ℝ))).mono fun x hx ↦ by
    dsimp only; rw [hx]; by_cases hxS : x ∈ S <;> simp [Set.indicator, hxS])

private lemma aestronglyMeasurable_of_continuousOn_hyperrect {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → ℝ}
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α))
    {μ : Measure (closedBallSet 𝒳 α)} (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) :
    AEStronglyMeasurable (fun r : closedBallSet 𝒳 α ↦ j r.1) μ := by
  have haesm := (hj_cont.comp continuous_subtype_val.continuousOn
    fun _ hr ↦ hr).aestronglyMeasurable
    ((isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val).measurableSet (μ := μ)
  rwa [Measure.restrict_eq_self_of_ae_mem hsupp] at haesm

private lemma bddAbove_admissible_integral {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → ℝ}
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α)) :
    BddAbove { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
      IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ } := by
  obtain ⟨M, hM_bd⟩ := (isCompact_hyperrectSet 𝒳 α).bddAbove_image hj_cont.norm
  let hf1 := memLp_top_const (μ := domainMeasure 𝒳) (1 : ℝ)
  have hr1 : toLpWeakDual 𝒳 hf1.toLp ∈ hyperrectSet 𝒳 α := mem_hyperrectSet_iff.mpr
    (hf1.coeFn_toLp.mono fun _ hx ↦ by
      rw [ofLpWeakDual_toLpWeakDual, hx]; exact ⟨le_rfl, Real.one_le_exp hα⟩)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM_bd ⟨_, hr1, rfl⟩)
  refine ⟨M, ?_⟩; rintro _ ⟨μ, ⟨hμ_le, hμ_ext, _⟩, rfl⟩
  have : IsFiniteMeasure μ := ⟨hμ_le.trans_lt (by norm_num)⟩
  have hμ_K := hμ_ext.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hint := Integrable.of_bound (aestronglyMeasurable_of_continuousOn_hyperrect hj_cont hμ_K)
    M (hμ_K.mono fun r hr ↦ hM_bd ⟨r.1, hr, rfl⟩)
  exact (integral_mono_ae hint (integrable_const _)
    (hμ_K.mono fun r hr ↦ (le_abs_self _).trans
      ((Real.norm_eq_abs _).symm.trans_le (hM_bd ⟨r.1, hr, rfl⟩)))).trans
    (by simpa [mul_comm, measureReal_def] using
      mul_le_mul_of_nonneg_left (ENNReal.toReal_mono ENNReal.one_ne_top hμ_le) hM_nn)

private lemma integral_weakDual_eval_eq_of_normalized {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} (hμ_le : μ Set.univ ≤ 1)
    (hnorm : extremalContNormalized 𝒳 α μ) (φ : Lp ℝ 1 (domainMeasure 𝒳)) :
    ∫ r : closedBallSet 𝒳 α, r.1 φ ∂μ = ∫ x, φ x ∂(domainMeasure 𝒳) := by
  have : IsFiniteMeasure μ := ⟨hμ_le.trans_lt (by norm_num)⟩
  have hgi :=
    gelfandIntegral_apply (isWeakStarScalarlyIntegrable_of_closedBallSet μ measurable_id) φ
  dsimp only [id] at hgi; rw [← hgi, weakDual_apply_eq_integral]
  exact integral_congr_ae ((evalOp_gelfandIntegral_ae_eq h𝒳 μ hμ_le).mp
    (((extremalContNormalized_iff 𝒳 α).mp hnorm).mono fun _ hx3 ⟨hx1, hx2⟩ ↦ by
      dsimp only; rw [hx1, hx2, hx3, one_mul]))

/-- **Proposition 2 (`prop : maximisation pb convex multidim`, L1265–1285, L2541–2670)**:
any continuous convex functional `j` on `hyperrectSet 𝒳 α` (`0 ≤ α`) attains its supremum over
`IsAdmissibleExtremalMeasure 𝒳 α` at an admissible measure concentrated on `extremalSet 𝒳 α`. -/
theorem exists_maximizer_convex_extremal {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ} (hα : 0 ≤ α)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {j : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) → ℝ}
    (hj_cont : ContinuousOn j (hyperrectSet 𝒳 α)) (hj_conv : ConvexOn ℝ (hyperrectSet 𝒳 α) j) :
    ∃ μ_opt : Measure (closedBallSet 𝒳 α),
      IsFiniteMeasure μ_opt ∧ IsAdmissibleExtremalMeasure 𝒳 α μ_opt ∧
      sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
          IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ } =
        ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ_opt := by
  let E := WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)); let K : Set E := hyperrectSet 𝒳 α
  have hK_conv := convex_hyperrectSet 𝒳 α; have hK_comp := isCompact_hyperrectSet 𝒳 α
  have : CompactSpace K := compactSpace_hyperrectSet 𝒳 α
  have : SecondCountableTopology K := secondCountableTopology_hyperrectSet 𝒳 α
  have hf1 := memLp_top_const (μ := domainMeasure 𝒳) (1 : ℝ)
  let r₀₀ : E := toLpWeakDual 𝒳 hf1.toLp
  have hr₀_ext : r₀₀ ∈ extremalSet 𝒳 α := ⟨hf1.coeFn_toLp.mono fun _ hx ↦
    by rw [ofLpWeakDual_toLpWeakDual, hx]; exact ⟨le_rfl, Real.one_le_exp hα⟩,
    hf1.coeFn_toLp.mono fun _ hx ↦ by rw [ofLpWeakDual_toLpWeakDual, hx]; exact Or.inl rfl⟩
  let r₀ : closedBallSet 𝒳 α :=
    ⟨r₀₀, hyperrectSet_subset_closedBallSet 𝒳 hα (extremalSet_subset_hyperrectSet 𝒳 α hr₀_ext)⟩
  have hμ₀_adm : IsAdmissibleExtremalMeasure 𝒳 α (Measure.dirac r₀) := by
    refine ⟨by simp, by simp [r₀, hr₀_ext], (extremalContNormalized_iff 𝒳 α).mpr ?_⟩
    filter_upwards [evalOp_ae_eq_ofLpWeakDual h𝒳 r₀.1, hf1.coeFn_toLp] with x hx1 hx2
    have hm : StronglyMeasurable fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x :=
      ((measurable_evalOp h𝒳 α).comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
    rw [integral_dirac' _ _ hm, hx1]
    change ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 _) x = 1; rw [ofLpWeakDual_toLpWeakDual, hx2]
  let S_val : Set ℝ := { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
    IsAdmissibleExtremalMeasure 𝒳 α μ ∧ v = ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ }
  have hS_ne : S_val.Nonempty := ⟨_, Measure.dirac r₀, hμ₀_adm, rfl⟩
  have hS_bdd := bddAbove_admissible_integral hα hj_cont
  let J_star : ℝ := sSup S_val
  have hseq_ex : ∀ n : ℕ, ∃ μ : Measure (closedBallSet 𝒳 α), IsAdmissibleExtremalMeasure 𝒳 α μ ∧
      J_star - 1 / ((n : ℝ) + 1) < ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ := fun n ↦
    let ⟨_, ⟨μ, hμ_adm, rfl⟩, hv⟩ := exists_lt_of_lt_csSup hS_ne
      (sub_lt_self J_star (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)))
    ⟨μ, hμ_adm, hv⟩
  choose μseq hμseq_adm hμseq_lo using hseq_ex
  have hlo_lim : Tendsto (fun n : ℕ ↦ J_star - 1 / ((n : ℝ) + 1)) atTop (𝓝 J_star) := by
    simpa only [one_div, sub_zero] using
      (tendsto_const_nhds (x := J_star)).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlim_seq : Tendsto (fun n ↦ ∫ r : closedBallSet 𝒳 α, j r.1 ∂(μseq n)) atTop (𝓝 J_star) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
      (fun n ↦ (hμseq_lo n).le) fun n ↦ le_csSup hS_bdd ⟨μseq n, hμseq_adm n, rfl⟩
  let ιKB : K → closedBallSet 𝒳 α := fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
  have hιKB_range : Set.range ιKB = { r : closedBallSet 𝒳 α | r.1 ∈ K } :=
    Set.ext fun r ↦ ⟨fun ⟨⟨_, hy⟩, hyr⟩ ↦ hyr ▸ hy, fun hr ↦ ⟨⟨r.1, hr⟩, rfl⟩⟩
  have hιKB_closed : IsClosedEmbedding ιKB := ⟨IsEmbedding.subtypeVal.codRestrict _ _,
    hιKB_range ▸ (isClosed_hyperrectSet 𝒳 α).preimage continuous_subtype_val⟩
  have hμseq_K : ∀ n : ℕ, ∀ᵐ r ∂(μseq n), r.1 ∈ K := fun n ↦
    (hμseq_adm n).2.1.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hcomap_map : ∀ n : ℕ, ((μseq n).comap ιKB).map ιKB = μseq n := fun n ↦
    (hιKB_closed.measurableEmbedding.map_comap (μseq n)).trans
      (hιKB_range ▸ Measure.restrict_eq_self_of_ae_mem (hμseq_K n))
  have hcomap_univ_le : ∀ n : ℕ, ((μseq n).comap ιKB) Set.univ ≤ 1 := fun n ↦ by
    rw [← Set.preimage_univ (f := ιKB),
      ← Measure.map_apply hιKB_closed.continuous.measurable MeasurableSet.univ, hcomap_map n]
    exact (hμseq_adm n).1
  let pseq : ℕ → FiniteMeasure K :=
    fun n ↦ ⟨(μseq n).comap ιKB, ⟨(hcomap_univ_le n).trans_lt (by norm_num)⟩⟩
  obtain ⟨p_star, hp_star_mem, hp_star_cl⟩ :=
    (isCompact_setOfPred_finiteMeasure_le_of_compactSpace K 1).exists_clusterPt
      (f := Filter.map pseq atTop) (le_principal_iff.mpr (Filter.mem_map.mpr
        (Filter.Eventually.of_forall fun n ↦ by
          change (pseq n).mass ≤ 1
          rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_one]
          exact hcomap_univ_le n)))
  have hcl_int : ∀ (g : C(K, ℝ)) (L : ℝ),
      Tendsto (fun n ↦ ∫ r : K, g r ∂(pseq n)) atTop (𝓝 L) → ∫ r : K, g r ∂p_star = L :=
    fun g _ hlim ↦ eq_of_nhds_neBot ((MapClusterPt.continuousAt_comp
      (FiniteMeasure.continuous_integral_continuousMap g).continuousAt
      hp_star_cl).clusterPt.mono hlim)
  let jK : C(K, ℝ) := ⟨fun r : K ↦ j r.1, continuousOn_iff_continuous_domRestrict.mp hj_cont⟩
  have hjK_eq_J : ∫ r : K, jK r ∂p_star = J_star := hcl_int jK J_star (hlim_seq.congr fun n ↦ by
    have haesm := aestronglyMeasurable_of_continuousOn_hyperrect hj_cont (hμseq_K n)
    conv_lhs => rw [← hcomap_map n]
    rw [← hcomap_map n] at haesm
    exact integral_map hιKB_closed.continuous.aemeasurable haesm)
  have hp_star_eval : ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
      ∫ r : K, r.1 φ ∂p_star = ∫ x, φ x ∂(domainMeasure 𝒳) := fun φ ↦
    hcl_int ⟨fun r : K ↦ r.1 φ, (WeakDual.eval_continuous φ).comp continuous_subtype_val⟩ _
      (tendsto_const_nhds.congr fun n ↦ by
        rw [← integral_weakDual_eval_eq_of_normalized h𝒳 (hμseq_adm n).1 (hμseq_adm n).2.2 φ,
          ← hcomap_map n]
        exact integral_map hιKB_closed.continuous.aemeasurable
          ((WeakDual.eval_continuous φ).comp continuous_subtype_val).aestronglyMeasurable)
  obtain ⟨ν, hchoq, -, -, hν_compl, _⟩ :=
    Convex.exists_maximal_choquetLe_extremePoints hK_conv hK_comp p_star
  let μ_opt : Measure (closedBallSet 𝒳 α) := (ν : Measure K).map ιKB
  have hμ_opt_le : μ_opt Set.univ ≤ 1 := by
    rw [Measure.map_apply hιKB_closed.continuous.measurable MeasurableSet.univ,
      Set.preimage_univ, ← FiniteMeasure.ennreal_mass, ENNReal.coe_le_one_iff]
    exact (Convex.choquetLe_mass_eq hchoq) ▸ hp_star_mem
  have hμ_opt_fin : IsFiniteMeasure μ_opt := ⟨hμ_opt_le.trans_lt (by norm_num)⟩
  have hμ_opt_ext : ∀ᵐ r ∂μ_opt, r.1 ∈ extremalSet 𝒳 α := by
    rw [ae_iff, show { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } =
      (Subtype.val ⁻¹' extremalSet 𝒳 α)ᶜ from rfl,
      Measure.map_apply hιKB_closed.continuous.measurable
        ((measurableSet_extremalSet 𝒳 α).preimage continuous_subtype_val.measurable).compl,
      show ιKB ⁻¹' (Subtype.val ⁻¹' extremalSet 𝒳 α)ᶜ =
        ((Subtype.val : K → E) ⁻¹' K.extremePoints ℝ)ᶜ from by
        ext r; dsimp only [K, ιKB]; rw [extremePoints_hyperrectSet]; rfl]
    exact hν_compl
  have hμ_opt_eval : ∀ φ : Lp ℝ 1 (domainMeasure 𝒳),
      ∫ r : closedBallSet 𝒳 α, r.1 φ ∂μ_opt = ∫ x, φ x ∂(domainMeasure 𝒳) := fun φ ↦
    (integral_map (f := fun r : closedBallSet 𝒳 α ↦ r.1 φ) hιKB_closed.continuous.aemeasurable
      ((WeakDual.eval_continuous φ).comp continuous_subtype_val).aestronglyMeasurable).trans
      (((Convex.choquetLe_integral_strongDual_eq hchoq) (WeakDual.eval φ)).symm.trans
        (hp_star_eval φ))
  have hμ_opt_norm : extremalContNormalized 𝒳 α μ_opt := by
    rw [extremalContNormalized_iff]
    have hsc := isWeakStarScalarlyIntegrable_of_closedBallSet μ_opt measurable_id
    let b := gelfandIntegral μ_opt (fun r : closedBallSet 𝒳 α ↦ r.1)
    have hb_one : (ofLpWeakDual 𝒳 b : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[domainMeasure 𝒳]
        fun _ ↦ (1 : ℝ) :=
      MeasureTheory.ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (μ := domainMeasure 𝒳)
        (fun S _ hStop ↦ by
          have : IsFiniteMeasure ((domainMeasure 𝒳).restrict S) :=
            ⟨by rwa [Measure.restrict_apply_univ]⟩
          exact (((Lp.memLp (ofLpWeakDual 𝒳 b)).restrict S).mono_exponent
            (by simp : (1 : ℝ≥0∞) ≤ ∞)).integrable (by simp))
        (fun _ _ hStop ↦ integrableOn_const hStop.ne) fun S hS hStop ↦ by
          have hgi := gelfandIntegral_apply hsc (indicatorConstLp 1 hS hStop.ne (1 : ℝ))
          dsimp only [id] at hgi
          rw [← weakDual_indicatorConstLp_eq_setIntegral' 𝒳 b hS hStop.ne]
          dsimp only [b]
          rw [hgi, hμ_opt_eval _, integral_congr_ae indicatorConstLp_coeFn, integral_indicator hS]
    filter_upwards [evalOp_gelfandIntegral_ae_eq h𝒳 μ_opt hμ_opt_le, hb_one] with x ⟨hx1, hx2⟩ hx3
    rw [← hx2, ← hx1, hx3]
  refine ⟨μ_opt, hμ_opt_fin, ⟨hμ_opt_le, hμ_opt_ext, hμ_opt_norm⟩, le_antisymm ?_
    (le_csSup hS_bdd ⟨μ_opt, ⟨hμ_opt_le, hμ_opt_ext, hμ_opt_norm⟩, rfl⟩)⟩
  have hj_aesm := aestronglyMeasurable_of_continuousOn_hyperrect hj_cont
    (hμ_opt_ext.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr)
  calc J_star = ∫ r : K, jK r ∂p_star := hjK_eq_J.symm
    _ ≤ ∫ r : K, jK r ∂(ν : Measure K) := Convex.choquetLe_integral_le_of_convex hchoq
        (Convex.ConvexOnSubtype.of_convexOn hj_conv : Convex.ConvexOnSubtype K jK)
    _ = ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ_opt :=
        (integral_map hιKB_closed.continuous.aemeasurable hj_aesm).symm

end ConvexOptimization

/-! ### 3. Fisher Objective Functional `i(r)` (Lemma 9 and L2699 Counterexample) -/

section FisherObjective

/-- Continuous Fisher objective functional `i(r) = (∫ s r p₀)^2 / tildeP 𝒳 p₀ r`
(`\eqref{eq : def i r ctn convex}`, L1488–1492). -/
@[expose] noncomputable def contFisherObj {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) : ℝ :=
  (∫ x, s x * ofLpWeakDual 𝒳 r x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 / tildeP 𝒳 p₀ r

/-- Definitional unfolding of `contFisherObj`. -/
lemma contFisherObj_def {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) :
    contFisherObj 𝒳 p₀ s = fun r ↦
      (∫ x, s x * ofLpWeakDual 𝒳 r x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 / tildeP 𝒳 p₀ r := rfl

/-- Pointwise evaluation of `contFisherObj`. -/
@[simp]
lemma contFisherObj_apply {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    contFisherObj 𝒳 p₀ s r =
      (∫ x, s x * ofLpWeakDual 𝒳 r x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 / tildeP 𝒳 p₀ r := rfl

private lemma integral_score_mul_ofLpWeakDual_eq_tildeP {d : ℕ}
    (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (p₀ s : EuclideanSpace ℝ (Fin d) → ℝ)
    (w : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    ∫ x, s x * ofLpWeakDual 𝒳 w x * p₀ x ∂(domainMeasure 𝒳) =
      tildeP 𝒳 (fun x ↦ s x * p₀ x) w := by
  rw [tildeP_apply]; exact integral_congr_ae (.of_forall fun _ ↦ by ring)

/-- Nonnegativity of `contFisherObj 𝒳 p₀ s` on `hyperrectSet 𝒳 α`. -/
theorem contFisherObj_nonneg {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x) (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ hyperrectSet 𝒳 α) :
    0 ≤ contFisherObj 𝒳 p₀ s r :=
  div_nonneg (sq_nonneg _)
    (by linarith [(tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr).1])

/-- Level-set formula `\eqref{eq : def i r ctn extremal}` (L1494–1497) on `extremalSet 𝒳 α`. -/
theorem contFisherObj_eq_posLevelSet {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ} {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳)) (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    (hsp_zero : ∫ x, s x * p₀ x ∂(domainMeasure 𝒳) = 0)
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ extremalSet 𝒳 α) :
    contFisherObj 𝒳 p₀ s r = (Real.exp α - 1) ^ 2 *
      ((∫ x in contPosLevelSet 𝒳 r α, s x * p₀ x ∂(domainMeasure 𝒳)) ^ 2 / tildeP 𝒳 p₀ r) := by
  have hpos : 0 < tildeP 𝒳 p₀ r := lt_of_lt_of_le zero_lt_one (tildeP_mem_Icc_of_mem_hyperrectSet
    hp₀_int hp₀_nn hp₀_one (extremalSet_subset_hyperrectSet 𝒳 α hr)).1
  have hsc := (div_left_inj₀ hpos.ne').mp (by
    simpa [contPublicScore_apply] using contPublicScore_eq_posLevelSet h𝒳 hsp_int hsp_zero hr)
  rw [contFisherObj_apply, hsc]; ring

/-- Cauchy–Schwarz variance bound `(∫ |s| p₀)^2 ≤ ∫ s^2 p₀` for any probability density `p₀`. -/
lemma sq_integral_abs_mul_density_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x) (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (habs_int : Integrable (fun x ↦ |s x| * p₀ x) (domainMeasure 𝒳))
    (hsq_int : Integrable (fun x ↦ s x ^ 2 * p₀ x) (domainMeasure 𝒳)) :
    (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 ≤ ∫ x, s x ^ 2 * p₀ x ∂(domainMeasure 𝒳) := by
  let m : ℝ := ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)
  have hnn : 0 ≤ ∫ x, (s x ^ 2 * p₀ x - 2 * m * (|s x| * p₀ x) + m ^ 2 * p₀ x)
      ∂(domainMeasure 𝒳) := integral_nonneg_of_ae (hp₀_nn.mono fun x hx ↦ by
    dsimp only [Pi.zero_apply]
    rw [show s x ^ 2 * p₀ x - 2 * m * (|s x| * p₀ x) + m ^ 2 * p₀ x = (|s x| - m) ^ 2 * p₀ x
      by rw [← sq_abs (s x)]; ring]
    exact mul_nonneg (sq_nonneg _) hx)
  have hsub : Integrable (fun x ↦ s x ^ 2 * p₀ x - 2 * m * (|s x| * p₀ x)) (domainMeasure 𝒳) :=
    hsq_int.sub (habs_int.const_mul (2 * m))
  rw [integral_add hsub (hp₀_int.const_mul (m ^ 2)),
    integral_sub hsq_int (habs_int.const_mul (2 * m)), integral_const_mul, integral_const_mul,
    hp₀_one, mul_one] at hnn
  dsimp only [m] at hnn; linarith

/-- Uniform `L¹`-type upper bound on `contFisherObj` over `hyperrectSet 𝒳 α` (`L2690–2695`):
`contFisherObj 𝒳 p₀ s r ≤ exp (2 * α) * (∫ |s| p₀)^2`. -/
theorem contFisherObj_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x) (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ hyperrectSet 𝒳 α) :
    contFisherObj 𝒳 p₀ s r ≤ Real.exp (2 * α) * (∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳)) ^ 2 := by
  have hhr := mem_hyperrectSet_iff.mp hr
  have htp := (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr).1
  have habs_int : Integrable (fun x ↦ |s x| * p₀ x) (domainMeasure 𝒳) :=
    hsp_int.abs.congr (hp₀_nn.mono fun x hx ↦ by dsimp only; rw [abs_mul, abs_of_nonneg hx])
  have hnum_int : Integrable (fun x ↦ s x * ofLpWeakDual 𝒳 r x * p₀ x) (domainMeasure 𝒳) :=
    (hsp_int.bdd_mul (Lp.aestronglyMeasurable (ofLpWeakDual 𝒳 r)) (hhr.mono fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2)).congr
      (.of_forall fun _ ↦ by dsimp only; ring)
  have hnum_abs : |∫ x, s x * ofLpWeakDual 𝒳 r x * p₀ x ∂(domainMeasure 𝒳)| ≤
      Real.exp α * ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳) := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae hnum_int.abs
      (habs_int.const_mul _) ?_).trans_eq (integral_const_mul _ _))
    filter_upwards [hhr, hp₀_nn] with x hrx hpx
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hrx.1] : 0 ≤ ofLpWeakDual 𝒳 r x),
      abs_of_nonneg hpx, mul_comm (|s x|), mul_assoc]
    exact mul_le_mul_of_nonneg_right hrx.2 (mul_nonneg (abs_nonneg _) hpx)
  have hpow := pow_le_pow_left₀ (abs_nonneg _) hnum_abs 2
  rw [sq_abs, mul_pow, ← Real.exp_nat_mul] at hpow
  exact (div_le_self (sq_nonneg _) htp).trans (by simpa [contFisherObj_apply, two_mul] using hpow)

/-- Uniform `L²` upper bound on `contFisherObj` over `hyperrectSet 𝒳 α` (`L2690–2695`). -/
theorem contFisherObj_le_sq {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x) (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    (hsq_int : Integrable (fun x ↦ s x ^ 2 * p₀ x) (domainMeasure 𝒳))
    {r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))} (hr : r ∈ hyperrectSet 𝒳 α) :
    contFisherObj 𝒳 p₀ s r ≤ Real.exp (2 * α) * ∫ x, s x ^ 2 * p₀ x ∂(domainMeasure 𝒳) :=
  (contFisherObj_le hp₀_int hp₀_nn hp₀_one hsp_int hr).trans (mul_le_mul_of_nonneg_left
    (sq_integral_abs_mul_density_le hp₀_int hp₀_nn hp₀_one
      (hsp_int.abs.congr (hp₀_nn.mono fun x hx ↦ by dsimp only; rw [abs_mul, abs_of_nonneg hx]))
      hsq_int) (Real.exp_pos _).le)

/-- Weak-* continuity of `contFisherObj 𝒳 p₀ s` on `hyperrectSet 𝒳 α` (**Lemma 9**
`lem : i ctn cvx`, L2678–2703, part 2). -/
theorem continuousOn_contFisherObj_hyperrectSet {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳)) (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    ContinuousOn (contFisherObj 𝒳 p₀ s) (hyperrectSet 𝒳 α) :=
  contFisherObj_def 𝒳 p₀ s ▸ ((continuous_contPublicScore_num hsp_int).pow 2).continuousOn.div
    (continuous_tildeP hp₀_int).continuousOn
    fun _ hr ↦ by linarith [(tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr).1]

private lemma add_sq_div_add_le {a b u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (a + b) ^ 2 / (u + v) ≤ a ^ 2 / u + b ^ 2 / v := by
  rw [div_add_div _ _ hu.ne' hv.ne', div_le_div_iff₀ (by linarith) (mul_pos hu hv)]
  nlinarith [sq_nonneg (a * v - b * u)]

/-- Convexity of `contFisherObj 𝒳 p₀ s` on `hyperrectSet 𝒳 α` (**Lemma 9** `lem : i ctn cvx`,
L2678–2703, part 3), proved directly without invoking the paper's false negative-scaling identity
at L2699. -/
theorem convexOn_contFisherObj_hyperrectSet {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ} {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp₀_int : Integrable p₀ (domainMeasure 𝒳)) (hp₀_nn : ∀ᵐ x ∂(domainMeasure 𝒳), 0 ≤ p₀ x)
    (hp₀_one : ∫ x, p₀ x ∂(domainMeasure 𝒳) = 1)
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳)) :
    ConvexOn ℝ (hyperrectSet 𝒳 α) (contFisherObj 𝒳 p₀ s) := by
  refine ⟨convex_hyperrectSet 𝒳 α, fun r₁ hr₁ r₂ hr₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [show b = 1 by linarith]
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [show a = 1 by linarith]
  let f₁ := ∫ x, s x * ofLpWeakDual 𝒳 r₁ x * p₀ x ∂(domainMeasure 𝒳)
  let f₂ := ∫ x, s x * ofLpWeakDual 𝒳 r₂ x * p₀ x ∂(domainMeasure 𝒳)
  have hnum_eq : ∫ x, s x * ofLpWeakDual 𝒳 (a • r₁ + b • r₂) x * p₀ x ∂(domainMeasure 𝒳) =
      a * f₁ + b * f₂ := by
    simp only [f₁, f₂, integral_score_mul_ofLpWeakDual_eq_tildeP, tildeP_eq_weakDual_apply hsp_int,
      WeakDual.add_apply', WeakDual.smul_apply']
  have hden_eq : tildeP 𝒳 p₀ (a • r₁ + b • r₂) = a * tildeP 𝒳 p₀ r₁ + b * tildeP 𝒳 p₀ r₂ := by
    simp only [tildeP_eq_weakDual_apply hp₀_int, WeakDual.add_apply', WeakDual.smul_apply']
  have hu : 0 < a * tildeP 𝒳 p₀ r₁ := mul_pos ha_pos (lt_of_lt_of_le zero_lt_one
    (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr₁).1)
  have hv : 0 < b * tildeP 𝒳 p₀ r₂ := mul_pos hb_pos (lt_of_lt_of_le zero_lt_one
    (tildeP_mem_Icc_of_mem_hyperrectSet hp₀_int hp₀_nn hp₀_one hr₂).1)
  have halg := add_sq_div_add_le (a := a * f₁) (b := b * f₂) hu hv
  have hs1 : (a * f₁) ^ 2 / (a * tildeP 𝒳 p₀ r₁) = a * contFisherObj 𝒳 p₀ s r₁ := by
    dsimp only [f₁]; rw [contFisherObj_apply]; field_simp [ha_pos.ne']
  have hs2 : (b * f₂) ^ 2 / (b * tildeP 𝒳 p₀ r₂) = b * contFisherObj 𝒳 p₀ s r₂ := by
    dsimp only [f₂]; rw [contFisherObj_apply]; field_simp [hb_pos.ne']
  rw [contFisherObj_apply, hnum_eq, hden_eq, smul_eq_mul, smul_eq_mul]; linarith

/-- Sharp nonnegative-homogeneity repair of the scaling claim at L2699: for all `λ ≥ 0`,
`contFisherObj 𝒳 p₀ s (λ • r) = λ * contFisherObj 𝒳 p₀ s r`. -/
theorem contFisherObj_smul_of_nonneg {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_int : Integrable p₀ (domainMeasure 𝒳))
    (hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳))
    {lam : ℝ} (hlam : 0 ≤ lam) (r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) :
    contFisherObj 𝒳 p₀ s (lam • r) = lam * contFisherObj 𝒳 p₀ s r := by
  simp only [contFisherObj_apply, integral_score_mul_ofLpWeakDual_eq_tildeP,
    tildeP_eq_weakDual_apply hsp_int, tildeP_eq_weakDual_apply hp₀_int, WeakDual.smul_apply']
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp
  · rw [mul_pow, sq, mul_assoc, mul_div_mul_left _ _ hpos.ne', mul_div_assoc]

private lemma domainMeasure_unitDomainIoo_univ : domainMeasure unitDomainIoo Set.univ = 1 := by
  rw [domainMeasure_def, Measure.restrict_apply_univ,
    show unitDomainIoo = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Set.Ioo (0 : ℝ) 1 from rfl,
    (TauCeti.volume_preserving_euclideanSpace_proj (0 : Fin 1)).measure_preimage
      measurableSet_Ioo.nullMeasurableSet, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]

private lemma integral_unitDomainIoo_half_ite (a b : ℝ) :
    ∫ x : EuclideanSpace ℝ (Fin 1), (if x 0 < 1 / 2 then a else b)
        ∂(domainMeasure unitDomainIoo) = (a + b) / 2 := by
  change ∫ x in unitDomainIoo, (if x 0 < 1 / 2 then a else b) ∂volume = _
  have h1 : ∀ t ∈ Set.Ico (0 : ℝ) (1 / 2), (if t < 1 / 2 then a else b) = a :=
    fun _ ht ↦ ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  have h2 : ∀ t ∈ Set.Ico (1 / 2 : ℝ) 1, (if t < 1 / 2 then a else b) = b :=
    fun _ ht ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr ht.1)
  rw [show unitDomainIoo = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) ⁻¹' Set.Ioo (0 : ℝ) 1 from rfl,
    TauCeti.setIntegral_comp_euclideanSpace_proj_preimage
      (fun t : ℝ ↦ if t < 1 / 2 then a else b) (Set.Ioo 0 1) (0 : Fin 1),
    setIntegral_congr_set Ioo_ae_eq_Ico,
    ← Set.Ico_union_Ico_eq_Ico (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)]
  rw [setIntegral_union (Set.disjoint_left.mpr fun _ (h1 : _ ∈ Set.Ico _ _)
      (h2 : _ ∈ Set.Ico _ _) ↦ not_le.mpr h1.2 h2.1) measurableSet_Ico
    ((integrableOn_const measure_Ico_lt_top.ne).congr_fun (fun t ht ↦ (h1 t ht).symm)
      measurableSet_Ico)
    ((integrableOn_const measure_Ico_lt_top.ne).congr_fun (fun t ht ↦ (h2 t ht).symm)
      measurableSet_Ico),
    setIntegral_congr_fun measurableSet_Ico h1, setIntegral_congr_fun measurableSet_Ico h2]
  simp only [one_div, integral_const, MeasurableSet.univ, measureReal_restrict_apply,
    Set.subset_univ, inf_of_le_right, Real.volume_real_Ico, sub_zero, inv_nonneg,
    Nat.ofNat_nonneg, sup_of_le_left, smul_eq_mul]
  norm_num; ring

/-- Counterexample to `i(λ r) = |λ| i(r)` for all `λ ∈ ℝ` (L2699): on `unitDomainIoo` with
`p₀ ≡ 1`, `s = ±1`, `α = 1`, `∃ r ∈ extremalSet unitDomainIoo 1` with `0 < contFisherObj 𝒳 p₀ s r`
and `contFisherObj 𝒳 p₀ s ((-1 : ℝ) • r) ≠ |(-1 : ℝ)| * contFisherObj 𝒳 p₀ s r`. -/
theorem not_contFisherObj_neg_homog :
    let 𝒳 := unitDomainIoo
    let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
    let s : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 / 2 then -1 else 1
    ∃ r ∈ extremalSet 𝒳 1,
      0 < contFisherObj 𝒳 p₀ s r ∧
      contFisherObj 𝒳 p₀ s ((-1 : ℝ) • r) ≠ |(-1 : ℝ)| * contFisherObj 𝒳 p₀ s r := by
  intro 𝒳 p₀ s
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 / 2 then 1 else Real.exp 1
  have h0m : Measurable fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0 :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hf_memLp : MemLp f ∞ (domainMeasure 𝒳) := memLp_top_of_bound
    (Measurable.ite (measurableSet_lt h0m measurable_const) measurable_const
      measurable_const).aestronglyMeasurable (Real.exp 1) (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; dsimp only [f]; split_ifs <;>
          simp [Real.one_le_exp one_pos.le, abs_of_pos (Real.exp_pos 1)])
  let r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) := toLpWeakDual 𝒳 hf_memLp.toLp
  have hr_ext : r ∈ extremalSet 𝒳 1 := by
    refine ⟨?_, ?_⟩ <;> filter_upwards [hf_memLp.coeFn_toLp] with x hx <;>
      rw [ofLpWeakDual_toLpWeakDual, hx] <;> dsimp only [f] <;> split_ifs <;>
      simp [Real.one_le_exp one_pos.le]
  have : IsFiniteMeasure (domainMeasure 𝒳) := ⟨by rw [domainMeasure_unitDomainIoo_univ]; simp⟩
  have hp₀_int : Integrable p₀ (domainMeasure 𝒳) := integrable_const 1
  have hsp_int : Integrable (fun x ↦ s x * p₀ x) (domainMeasure 𝒳) :=
    hp₀_int.norm.mono' ((Measurable.ite (measurableSet_lt h0m measurable_const) measurable_const
      measurable_const).mul measurable_const).aestronglyMeasurable
      (.of_forall fun x ↦ by rw [Real.norm_eq_abs]; dsimp only [s, p₀]; split_ifs <;> simp)
  have hnum_r : ∫ x, s x * ofLpWeakDual 𝒳 r x * p₀ x ∂(domainMeasure 𝒳) = (Real.exp 1 - 1) / 2 := by
    rw [integral_congr_ae (hf_memLp.coeFn_toLp.mono fun x hx ↦ by
      change s x * ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 hf_memLp.toLp) x * p₀ x =
        if x 0 < 1 / 2 then (-1 : ℝ) else Real.exp 1
      rw [ofLpWeakDual_toLpWeakDual, hx]; dsimp only [s, f, p₀]; split_ifs <;> ring),
      integral_unitDomainIoo_half_ite (-1) (Real.exp 1)]; ring
  have hden_r : tildeP 𝒳 p₀ r = (1 + Real.exp 1) / 2 := by
    rw [tildeP_apply, integral_congr_ae (hf_memLp.coeFn_toLp.mono fun x hx ↦ by
      change ofLpWeakDual 𝒳 (toLpWeakDual 𝒳 hf_memLp.toLp) x * p₀ x = f x
      rw [ofLpWeakDual_toLpWeakDual, hx]; dsimp only [p₀]; ring),
      integral_unitDomainIoo_half_ite 1 (Real.exp 1)]
  have hr_pos : 0 < contFisherObj 𝒳 p₀ s r := by
    rw [contFisherObj_apply, hnum_r, hden_r]
    exact div_pos (sq_pos_of_pos (by linarith [Real.one_lt_exp_iff.mpr one_pos]))
      (by linarith [Real.exp_pos 1])
  have hneg_val : contFisherObj 𝒳 p₀ s ((-1 : ℝ) • r) = -contFisherObj 𝒳 p₀ s r := by
    simp only [contFisherObj_apply, integral_score_mul_ofLpWeakDual_eq_tildeP,
      tildeP_eq_weakDual_apply hsp_int, tildeP_eq_weakDual_apply hp₀_int, WeakDual.smul_apply',
      neg_one_mul, neg_sq, div_neg]
  refine ⟨r, hr_ext, hr_pos, ?_⟩; rw [hneg_val, abs_neg, abs_one, one_mul]; linarith

end FisherObjective

/-! ### 4. Optimal Continuous Extremal Mechanism (Theorem 3) -/

section OptimalContinuousMechanism

private lemma toReal_fisherInfo_sub_map_eq_integral_sq {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] {Q : ℝ → Measure Ω} {θ₀ : ℝ} {v : Lp ℝ 2 (Q θ₀)}
    (hQ : HasScoreAt Q θ₀ v) {T : Ω → 𝒵} (hT : Measurable T) :
    (fisherInfo Q θ₀).toReal - (fisherInfo (fun t ↦ (Q t).map T) θ₀).toReal =
      ∫ x, (v x - scoreMapOp (Q θ₀) T hT v (T x)) ^ 2 ∂(Q θ₀) := by
  have : IsProbabilityMeasure (Q θ₀) := hQ.isProbabilityMeasure
  have hQT := hQ.map hT; have : IsProbabilityMeasure ((Q θ₀).map T) := hQT.isProbabilityMeasure
  rw [hQ.toReal_fisherInfo_eq_integral_sq, hQT.toReal_fisherInfo_eq_integral_sq,
    integral_sq_eq_add_integral_sq_scoreMapOp (Q θ₀) hT v]; ring

private lemma integral_sq_sub_scoreMapOp_le_sq_of_osc {Ω 𝒵 : Type*}
    [MeasurableSpace Ω] [MeasurableSpace 𝒵] [Countable 𝒵] [MeasurableSingletonClass 𝒵]
    {Q₀ : Measure Ω} [IsProbabilityMeasure Q₀] {T : Ω → 𝒵} (hT : Measurable T) (v : Lp ℝ 2 Q₀)
    {t₀ : Ω → ℝ} (hv_ae : (v : Ω → ℝ) =ᵐ[Q₀] t₀) (P' : Ω → Prop) (hK' : ∀ᵐ x ∂Q₀, P' x) {ε : ℝ}
    (hosc : ∀ k : 𝒵, ∀ x₁ ∈ T ⁻¹' {k}, P' x₁ → ∀ x₂ ∈ T ⁻¹' {k}, P' x₂ → |t₀ x₁ - t₀ x₂| ≤ ε) :
    ∫ x, (v x - scoreMapOp Q₀ T hT v (T x)) ^ 2 ∂Q₀ ≤ ε ^ 2 := by
  let w := scoreMapOp Q₀ T hT v
  have ht₀_int : Integrable t₀ Q₀ := ((Lp.memLp v).integrable one_le_two).congr hv_ae
  have hcell_bd : ∀ k : 𝒵, 0 < Q₀.real (T ⁻¹' {k}) → ∀ x ∈ T ⁻¹' {k}, P' x →
      |t₀ x - w k| ≤ ε := fun k hk_pos x hxT hxK ↦ by
    let f_k : Lp ℝ 2 (Q₀.map T) :=
      indicatorConstLp 2 (measurableSet_singleton k) (measure_ne_top _ _) (1 : ℝ)
    have hf_ae := indicatorConstLp_coeFn (p := 2) (μ := Q₀.map T)
      (hs := measurableSet_singleton k) (hμs := measure_ne_top _ _) (c := (1 : ℝ))
    have hlhs : ∫ y, f_k y * w y ∂(Q₀.map T) = Q₀.real (T ⁻¹' {k}) * w k := by
      have hae : (fun y ↦ f_k y * w y) =ᵐ[Q₀.map T] ({k} : Set 𝒵).indicator (w : 𝒵 → ℝ) := by
        filter_upwards [hf_ae] with y hy
        dsimp only [f_k]; rw [hy]; by_cases hyk : y = k <;> simp [hyk]
      rw [integral_congr_ae hae, integral_indicator (measurableSet_singleton k),
        Measure.restrict_singleton, integral_smul_measure,
        integral_dirac' _ _ w.1.stronglyMeasurable, smul_eq_mul, ← measureReal_def,
        measureReal_def, Measure.map_apply hT (measurableSet_singleton k), ← measureReal_def]
    have hrhs : ∫ x', f_k (T x') * v x' ∂Q₀ = ∫ x' in T ⁻¹' {k}, t₀ x' ∂Q₀ := by
      have hcomp := (MeasurePreserving.quasiMeasurePreserving
        (⟨hT, rfl⟩ : MeasurePreserving T Q₀ (Q₀.map T))).ae_eq_comp hf_ae
      have hae : (fun x' ↦ f_k (T x') * v x') =ᵐ[Q₀] (T ⁻¹' {k}).indicator t₀ := by
        filter_upwards [hcomp, hv_ae] with x' hx1 hx2; dsimp only [f_k]
        rw [show (indicatorConstLp 2 (measurableSet_singleton k) (measure_ne_top _ _) (1 : ℝ) :
          𝒵 → ℝ) (T x') = ({k} : Set 𝒵).indicator (fun _ ↦ (1 : ℝ)) (T x') from hx1, hx2]
        by_cases hxk : T x' = k <;> simp [hxk, Set.mem_preimage]
      rw [integral_congr_ae hae, integral_indicator (hT (measurableSet_singleton k))]
    have hmw : Q₀.real (T ⁻¹' {k}) * w k = ∫ x' in T ⁻¹' {k}, t₀ x' ∂Q₀ :=
      hlhs.symm.trans ((integral_mul_scoreMapOp Q₀ hT f_k v).trans hrhs)
    have hae_res : ∀ᵐ x' ∂(Q₀.restrict (T ⁻¹' {k})), t₀ x - ε ≤ t₀ x' ∧ t₀ x' ≤ t₀ x + ε := by
      filter_upwards [ae_restrict_mem (hT (measurableSet_singleton k)),
        ae_restrict_of_ae hK'] with x' hx'T hx'K
      have hbd := abs_sub_le_iff.mp (hosc k x hxT hxK x' hx'T hx'K)
      exact ⟨by linarith [hbd.2], by linarith [hbd.1]⟩
    have hlo : (t₀ x - ε) * Q₀.real (T ⁻¹' {k}) ≤ Q₀.real (T ⁻¹' {k}) * w k := by
      rw [hmw, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_ae_restrict integrableOn_const ht₀_int.integrableOn
        (hae_res.mono fun _ h ↦ h.1)
    have hhi : Q₀.real (T ⁻¹' {k}) * w k ≤ (t₀ x + ε) * Q₀.real (T ⁻¹' {k}) := by
      rw [hmw, mul_comm, ← smul_eq_mul, ← setIntegral_const]
      exact setIntegral_mono_ae_restrict ht₀_int.integrableOn integrableOn_const
        (hae_res.mono fun _ h ↦ h.2)
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩ <;> nlinarith
  have hzero_cells : ∀ᵐ x ∂Q₀, 0 < Q₀.real (T ⁻¹' {T x}) := ae_iff.mpr (measure_mono_null
    (fun x (hx : ¬ 0 < Q₀.real (T ⁻¹' {T x})) ↦ Set.mem_biUnion hx rfl)
    ((measure_biUnion_null_iff (Set.to_countable { k : 𝒵 | ¬ 0 < Q₀.real (T ⁻¹' {k}) })).mpr
      fun k hk ↦ (measureReal_eq_zero_iff (measure_ne_top Q₀ _)).mp
        (le_antisymm (not_lt.mp hk) measureReal_nonneg)))
  have hae_sq : ∀ᵐ x ∂Q₀, (v x - w (T x)) ^ 2 ≤ ε ^ 2 := by
    filter_upwards [hv_ae, hK', hzero_cells] with x hvx hxK hpos
    rw [hvx]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcell_bd (T x) hpos x rfl hxK) 2
  have hint_sq : Integrable (fun x ↦ (v x - w (T x)) ^ 2) Q₀ := by
    let wT : Lp ℝ 2 Q₀ := Lp.compMeasurePreserving T ⟨hT, rfl⟩ w
    refine (Lp.memLp (v - wT)).integrable_sq.congr ?_
    filter_upwards [Lp.coeFn_sub v wT,
      Lp.coeFn_compMeasurePreserving w (⟨hT, rfl⟩ : MeasurePreserving T Q₀ (Q₀.map T))]
      with x h1 h2
    rw [h1, Pi.sub_apply, h2, Function.comp_apply]
  exact (integral_mono_ae hint_sq (integrable_const _) hae_sq).trans_eq (by simp)

/-- Quantization Fisher-information loss bound: if `contPublicScore 𝒳 p₀ s` varies by `≤ ε` on
each fiber of `T : closedBallSet 𝒳 α → 𝒵` intersected with `hyperrectSet 𝒳 α`, `map T` loses at
most `ε ^ 2` Fisher information. -/
theorem toReal_fisherInfo_sub_map_le_sq_of_osc {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ] (hμ_pos : 0 < μ.real Set.univ)
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ)
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s)
    {𝒵 : Type*} [Countable 𝒵] [MeasurableSpace 𝒵] [MeasurableSingletonClass 𝒵]
    {T : closedBallSet 𝒳 α → 𝒵} (hT : Measurable T) {ε : ℝ}
    (hosc : ∀ k : 𝒵, ∀ r₁ ∈ T ⁻¹' {k}, r₁.1 ∈ hyperrectSet 𝒳 α →
      ∀ r₂ ∈ T ⁻¹' {k}, r₂.1 ∈ hyperrectSet 𝒳 α →
      |contPublicScore 𝒳 p₀ s r₁.1 - contPublicScore 𝒳 p₀ s r₂.1| ≤ ε) :
    (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal -
        (fisherInfo (fun t ↦ (extremalContKernel 𝒳 α μ ∘ₘ P t).map T) θ₀).toReal ≤ ε ^ 2 := by
  have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have hQ := hP.bind (extremalContKernel 𝒳 α μ)
  have : IsProbabilityMeasure (extremalContKernel 𝒳 α μ ∘ₘ P θ₀) := hQ.isProbabilityMeasure
  have hQ₀_ac :=
    bind_extremalContKernel_absolutelyContinuous h𝒳 hμ_pos hsupp hnorm hp₀_meas hp₀_nn hPθ₀
  rw [toReal_fisherInfo_sub_map_eq_integral_sq hQ hT]
  exact integral_sq_sub_scoreMapOp_le_sq_of_osc hT (scoreBindOp (P θ₀) (extremalContKernel 𝒳 α μ) u)
    (hQ₀_ac (ae_score_bind_extremalContKernel_eq_contPublicScore h𝒳 hμ_pos hsupp hnorm hP
      hp₀_meas hp₀_nn hPθ₀ hu hQ)) (fun r ↦ r.1 ∈ hyperrectSet 𝒳 α) (hQ₀_ac hsupp) hosc

/-- **Theorem 3 (`thm: main opt cont`, L1509–1515, L2722–2748)**: for open nonempty `𝒳 ⊆ ℝ^d`,
`α > 0`, and DQM model `P` dominated near `θ₀` by `domainMeasure 𝒳`, `contMaxFisherInfo.{v}`
is attained by `extremalContKernel 𝒳 α μ_opt` for a normalized `μ_opt` on `extremalSet 𝒳 α`
maximizing `\eqref{eq : optimisation pb ctn}` (`I^*`), with `\cJ^{\max,\alpha}_{\theta_0} = I^*`. -/
theorem exists_optimal_extremal_mechanism_continuous.{v} {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {P : ℝ → Measure (EuclideanSpace ℝ (Fin d))} {θ₀ : ℝ} {u : Lp ℝ 2 (P θ₀)}
    (hP : HasScoreAt P θ₀ u) (hP_ac : ∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳)
    {p₀ s : EuclideanSpace ℝ (Fin d) → ℝ} (hp₀_meas : Measurable p₀) (hp₀_nn : ∀ x, 0 ≤ p₀ x)
    (hPθ₀ : P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)))
    (hu : (u : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[P θ₀] s) {α : ℝ} (hα : 0 < α) :
    ∃ μ_opt : Measure (closedBallSet 𝒳 α),
      IsFiniteMeasure μ_opt ∧ IsAdmissibleExtremalMeasure 𝒳 α μ_opt ∧
      Real.exp (-α) ≤ μ_opt.real Set.univ ∧
      sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
          IsAdmissibleExtremalMeasure 𝒳 α μ ∧
            v = ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ } =
        ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ_opt ∧
      contMaxFisherInfo.{v} 𝒳 P θ₀ α =
        (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ_opt ∘ₘ P t) θ₀).toReal ∧
      contMaxFisherInfo.{v} 𝒳 P θ₀ α =
        sSup { v : ℝ | ∃ μ : Measure (closedBallSet 𝒳 α),
          IsAdmissibleExtremalMeasure 𝒳 α μ ∧
            v = ∫ r : closedBallSet 𝒳 α, contFisherObj 𝒳 p₀ s r.1 ∂μ } := by
  have h𝒳 := h𝒳_open.measurableSet; have : IsProbabilityMeasure (P θ₀) := hP.isProbabilityMeasure
  have h𝒳_pos := domainMeasure_ne_zero_of_isOpen_nonempty h𝒳_open h𝒳_ne
  obtain ⟨hp₀_int, hp₀_one⟩ := density_facts hp₀_meas hp₀_nn hPθ₀
  obtain ⟨hsp_int, _, _⟩ := integrable_score_mul_density_and_zero hP hp₀_meas hp₀_nn hPθ₀ hu
  let j := contFisherObj 𝒳 p₀ s
  have hj_cont :=
    continuousOn_contFisherObj_hyperrectSet (α := α) hp₀_int (.of_forall hp₀_nn) hp₀_one hsp_int
  obtain ⟨μ_opt, hμ_opt_fin, ⟨hμ_opt_le, hμ_opt_ext, hμ_opt_norm⟩, hμ_opt_opt⟩ :=
    exists_maximizer_convex_extremal h𝒳 hα.le hj_cont
      (convexOn_contFisherObj_hyperrectSet hp₀_int (.of_forall hp₀_nn) hp₀_one hsp_int)
  have hμ_opt_hyp := hμ_opt_ext.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hμ_opt_mass := mass_bounds_of_extremalContNormalized h𝒳 h𝒳_pos hμ_opt_hyp hμ_opt_norm
  have hμ_opt_pos : 0 < μ_opt.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hμ_opt_mass.1
  have hJ_bdd := bddAbove_admissible_integral hα.le hj_cont
  have hI_bar : (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ_opt ∘ₘ P t) θ₀).toReal =
      ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ_opt :=
    toReal_fisherInfo_bind_extremalContKernel_eq_integral h𝒳 hμ_opt_pos hμ_opt_hyp
      hμ_opt_norm hP hp₀_meas hp₀_nn hPθ₀ hu
  have h_le : contMaxFisherInfo.{v} 𝒳 P θ₀ α ≤
      (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ_opt ∘ₘ P t) θ₀).toReal := by
    rw [contMaxFisherInfo_def]; refine csSup_le (contMaxFisherInfo_nonempty.{v} 𝒳 P θ₀ hα.le) ?_
    rintro _ ⟨_, _, _, _, _, Q, hQ, rfl⟩
    obtain ⟨μ, _, hμ_ext_null, hμ_norm, hμ_lo, hμ_hi, hfi_le⟩ :=
      exists_extremalContKernel_fisherInfo_le_kernel h𝒳_open h𝒳_ne hQ hP hP_ac
    have hμ_ext : ∀ᵐ r ∂μ, r.1 ∈ extremalSet 𝒳 α := ae_iff.mpr hμ_ext_null
    have hμ_le_one : μ Set.univ ≤ 1 := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def]
      exact (ENNReal.ofReal_le_ofReal hμ_hi).trans_eq ENNReal.ofReal_one
    have h1 := ENNReal.toReal_mono (hP.bind (extremalContKernel 𝒳 α μ)).fisherInfo_ne_top hfi_le
    have h2 : (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ ∘ₘ P t) θ₀).toReal =
        ∫ r : closedBallSet 𝒳 α, j r.1 ∂μ :=
      toReal_fisherInfo_bind_extremalContKernel_eq_integral h𝒳
        (lt_of_lt_of_le (Real.exp_pos (-α)) hμ_lo)
        (hμ_ext.mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr) hμ_norm hP hp₀_meas
        hp₀_nn hPθ₀ hu
    linarith [hμ_opt_opt ▸ le_csSup hJ_bdd ⟨μ, ⟨hμ_le_one, hμ_ext, hμ_norm⟩, rfl⟩]
  have h_ge : (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ_opt ∘ₘ P t) θ₀).toReal ≤
      contMaxFisherInfo.{v} 𝒳 P θ₀ α :=
    toReal_fisherInfo_extremalContKernel_le_contMaxFisherInfo.{v} h𝒳_open h𝒳_ne hP hP_ac hp₀_meas
      hp₀_nn hPθ₀ hu hμ_opt_hyp hμ_opt_mass.1 hμ_opt_mass.2
  have hmax_eq : contMaxFisherInfo.{v} 𝒳 P θ₀ α =
      (fisherInfo (fun t ↦ extremalContKernel 𝒳 α μ_opt ∘ₘ P t) θ₀).toReal :=
    le_antisymm h_le h_ge
  exact ⟨μ_opt, hμ_opt_fin, ⟨hμ_opt_le, hμ_opt_ext, hμ_opt_norm⟩, hμ_opt_mass.1, hμ_opt_opt,
    hmax_eq, hmax_eq.trans (hI_bar.trans hμ_opt_opt.symm)⟩

end OptimalContinuousMechanism

/-! ### 5. Non-Vacuity Witness -/

section ContinuousFisherWitness

/-- **Non-vacuity witness**: on `unitDomainIoo`, `P θ := (domainMeasure unitDomainIoo).tilted`
along `X x := if x 0 < 1/2 then -1 else 1` satisfies Theorems 2 and 3 jointly at `θ₀ = 0` with
`0 < ∫ |s| p₀` and `0 < contMaxFisherInfo.{v} 𝒳 P θ₀ α` for every `α > 0`. -/
theorem exists_continuous_fisher_witness.{v} :
    ∃ (𝒳 : Set (EuclideanSpace ℝ (Fin 1))) (P : ℝ → Measure (EuclideanSpace ℝ (Fin 1)))
      (θ₀ : ℝ) (u : Lp ℝ 2 (P θ₀)) (p₀ s : EuclideanSpace ℝ (Fin 1) → ℝ),
      IsOpen 𝒳 ∧ 𝒳.Nonempty ∧ HasScoreAt P θ₀ u ∧ (∀ᶠ t in 𝓝 θ₀, P t ≪ domainMeasure 𝒳) ∧
      Measurable p₀ ∧ (∀ x, 0 ≤ p₀ x) ∧
      P θ₀ = (domainMeasure 𝒳).withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) ∧
      (u : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[P θ₀] s ∧
      0 < ∫ x, |s x| * p₀ x ∂(domainMeasure 𝒳) ∧
      ∀ α : ℝ, 0 < α → 0 < contMaxFisherInfo.{v} 𝒳 P θ₀ α := by
  let 𝒳 := unitDomainIoo; let μ₀ := domainMeasure 𝒳
  have h𝒳_open : IsOpen 𝒳 := isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
  let x_wit : EuclideanSpace ℝ (Fin 1) :=
    (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 ↦ ℝ)).symm (1 / 2 : ℝ)
  have h𝒳_ne : 𝒳.Nonempty := ⟨x_wit, by change x_wit 0 ∈ Set.Ioo (0 : ℝ) 1; simp [x_wit]; norm_num⟩
  have : IsProbabilityMeasure μ₀ := ⟨domainMeasure_unitDomainIoo_univ⟩
  let X : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ if x 0 < 1 / 2 then -1 else 1
  have hX_meas : Measurable X :=
    Measurable.ite (measurableSet_lt (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
      measurable_const) measurable_const measurable_const
  have hExpSet : ProbabilityTheory.integrableExpSet X μ₀ = Set.univ := by
    ext t; simp only [ProbabilityTheory.integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ,
      iff_true]
    refine Integrable.of_bound (Measurable.exp (measurable_const.mul hX_meas)).aestronglyMeasurable
      (Real.exp |t|) (.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans_eq
      (by rw [abs_mul]; simp [X]; split_ifs <;> simp))
  have h0_mem : (0 : ℝ) ∈ interior (ProbabilityTheory.integrableExpSet X μ₀) := by
    rw [hExpSet, interior_univ]; trivial
  let P : ℝ → Measure (EuclideanSpace ℝ (Fin 1)) := fun t ↦ μ₀.tilted (t * X ·)
  have hP0_eq : P 0 = μ₀ := by simp [P]
  have hP : HasScoreAt P 0 (tiltedScore X μ₀ h0_mem) := hasScoreAt_tilted_mul h0_mem
  have hP_ac : ∀ᶠ t in 𝓝 (0 : ℝ), P t ≪ μ₀ :=
    .of_forall fun t ↦ MeasureTheory.tilted_absolutelyContinuous μ₀ (t * X ·)
  let p₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 1
  have hP0_dens : P 0 = μ₀.withDensity (fun x ↦ ENNReal.ofReal (p₀ x)) := by rw [hP0_eq]; simp [p₀]
  have hderiv0 : deriv (ProbabilityTheory.cgf X μ₀) 0 = 0 := by
    rw [ProbabilityTheory.deriv_cgf_zero h0_mem, show ∫ x, X x ∂μ₀ = 0 from by
      simpa [X] using integral_unitDomainIoo_half_ite (-1) 1, zero_div]
  have hu : ((tiltedScore X μ₀ h0_mem : Lp ℝ 2 (P 0)) : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[P 0] X :=
    (tiltedScore_ae_eq h0_mem).mono fun _ hx ↦ by rw [hx, hderiv0]; simp
  have hI_pos : 0 < ∫ x, |X x| * p₀ x ∂μ₀ := by
    rw [show (fun x ↦ |X x| * p₀ x) = fun _ ↦ (1 : ℝ) from funext fun x ↦ by
      dsimp only [X, p₀]; split_ifs <;> simp, integral_const, probReal_univ, smul_eq_mul, mul_one]
    exact one_pos
  refine ⟨𝒳, P, 0, tiltedScore X μ₀ h0_mem, p₀, X, h𝒳_open, h𝒳_ne, hP, hP_ac,
    measurable_const, fun _ ↦ zero_le_one, hP0_dens, hu, hI_pos, fun α hα ↦ ?_⟩
  exact lt_of_lt_of_le (by have := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα); positivity)
    (continuous_fisher_bounds.{v} h𝒳_open h𝒳_ne hP hP_ac measurable_const
      (fun _ ↦ zero_le_one) hP0_dens hu hα).1

end ContinuousFisherWitness

end Papers.arxiv_2507_21769
