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

public import Papers.arxiv_2507_21769.ContinuousFactorization
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import PaperLib.MeasureTheory.Constructions.MeasurableSelection
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Probability.Kernel.RadonNikodym
import TauCeti.Analysis.Normed.Module.WeakDual.Metric
import TauCeti.MeasureTheory.Integral.Bind
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel

/-!
# Polish-Output Factorization for General Alpha-LDP Markov Kernels

Formalization of Section 2 (`\eqref{Eq : formalism LDP usuel NI}`), Appendix A (`L2752–3197`), and
Proposition 1 (`prop : factor ctn`, `FactorizationFisher.tex:1097–1113`) from Amorino and Gloter,
*Factorization by extremal privacy mechanisms: new insights into efficiency* (`arXiv:2507.21769v2`)
for general Markov kernels `Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `IsAlphaLDPKernel`, `IsAlphaLDPKernel.nonneg_alpha`, `isAlphaLDPKernel_extremalContKernel`.
- `exists_jointlyMeasurable_density_of_isAlphaLDPKernel` (Lemma 10).
- `choquetSelector`, `measurable_choquetSelector`, `barycenter_choquetSelector`,
  `choquetSelector_ae_extremal`, `exists_choquet_kernel_of_density` (Lemma 11).
- `continuous_factorization_kernel` (Proposition 1 for general standard Borel / Polish `𝒵`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Topology TopologicalSpace
open scoped ENNReal NNReal BigOperators Topology Papers.arxiv_2507_21769

namespace Papers.arxiv_2507_21769

/-! ### 1. General Alpha-LDP Markov Kernels (`Eq : formalism LDP usuel NI`) -/

section AlphaLDPKernel

/-- An `α`-locally differentially private (`α`-LDP) Markov kernel `Q : Kernel E 𝒵` on a subset
`𝒳 ⊆ ℝ^d` (`\eqref{Eq : formalism LDP usuel NI}`, `L553–555`): `Q` is a Markov kernel satisfying
`Q x A ≤ exp α * Q x' A` for all `x, x' ∈ 𝒳` and measurable `A ⊆ 𝒵`. -/
@[expose] def IsAlphaLDPKernel {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵) (α : ℝ) : Prop :=
  IsMarkovKernel Q ∧
    ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, ∀ A : Set 𝒵, MeasurableSet A →
      Q x A ≤ ENNReal.ofReal (Real.exp α) * Q x' A

/-- Definitional unfolding of `IsAlphaLDPKernel`. -/
lemma isAlphaLDPKernel_def {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵) (α : ℝ) :
    IsAlphaLDPKernel 𝒳 Q α = (IsMarkovKernel Q ∧
      ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, ∀ A : Set 𝒵, MeasurableSet A →
        Q x A ≤ ENNReal.ofReal (Real.exp α) * Q x' A) := rfl

/-- Characterization of `IsAlphaLDPKernel`. -/
lemma isAlphaLDPKernel_iff {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵} {α : ℝ} :
    IsAlphaLDPKernel 𝒳 Q α ↔ IsMarkovKernel Q ∧
      ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, ∀ A : Set 𝒵, MeasurableSet A →
        Q x A ≤ ENNReal.ofReal (Real.exp α) * Q x' A := Iff.rfl

/-- Any `IsAlphaLDPKernel` on a nonempty domain `𝒳 ⊆ ℝ^d` automatically satisfies `0 ≤ α`. -/
theorem IsAlphaLDPKernel.nonneg_alpha {d : ℕ} {𝒵 : Type*} [MeasurableSpace 𝒵]
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_ne : 𝒳.Nonempty)
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵} {α : ℝ}
    (hQ : IsAlphaLDPKernel 𝒳 Q α) : 0 ≤ α := by
  obtain ⟨x, hx⟩ := h𝒳_ne
  have : IsMarkovKernel Q := hQ.1
  have h1 := hQ.2 x hx x hx Set.univ MeasurableSet.univ
  rw [measure_univ, mul_one, ← ENNReal.ofReal_one] at h1
  exact Real.one_le_exp_iff.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos α).le).mp h1)

/-- Every extremal continuous kernel `extremalContKernel 𝒳 α μ` built from a measure `μ` on
`closedBallSet 𝒳 α` concentrated on `hyperrectSet 𝒳 α` with `exp (-α) ≤ μ.real Set.univ ≤ 1`
satisfies `IsAlphaLDPKernel 𝒳 (extremalContKernel 𝒳 α μ) α` (`L1065–1067`). -/
theorem isAlphaLDPKernel_extremalContKernel {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α)
    (hlo : Real.exp (-α) ≤ μ.real Set.univ) (hhi : μ.real Set.univ ≤ 1) :
    IsAlphaLDPKernel 𝒳 (extremalContKernel 𝒳 α μ) α := by
  have hμ_pos : 0 < μ.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hlo
  have hinv_lo : 1 ≤ (μ.real Set.univ)⁻¹ :=
    (le_inv_comm₀ zero_lt_one hμ_pos).mpr (by simpa using hhi)
  have hinv_hi : (μ.real Set.univ)⁻¹ ≤ Real.exp α := by
    rw [show Real.exp α = (Real.exp (-α))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_anti₀ (Real.exp_pos (-α)) hlo
  refine ⟨inferInstance, fun x hx x' hx' A hA ↦ ?_⟩
  have hbd : ∀ y ∈ 𝒳, ∀ᵐ r ∂μ,
      1 ≤ extremalContDensity 𝒳 α μ y r ∧ extremalContDensity 𝒳 α μ y r ≤ Real.exp α :=
    fun y hy ↦ hsupp.mono fun r hr ↦ by
      have hev := evalOp_mem_Icc_of_mem_hyperrectSet h𝒳_open hr hy
      rw [extremalContDensity_def]; split_ifs
      · rwa [max_eq_right (by linarith [hev.1])]
      · exact ⟨hinv_lo, hinv_hi⟩
  have hupper : extremalContKernel 𝒳 α μ x A ≤ ENNReal.ofReal (Real.exp α) * μ A := by
    rw [extremalContKernel_apply_eq_withDensity h𝒳_open.measurableSet hμ_pos x,
      withDensity_apply _ hA]
    exact (setLIntegral_mono_ae' hA ((hbd x hx).mono fun r hr _ ↦
      ENNReal.ofReal_le_ofReal hr.2)).trans_eq (by rw [setLIntegral_const])
  have hlower : μ A ≤ extremalContKernel 𝒳 α μ x' A := by
    rw [extremalContKernel_apply_eq_withDensity h𝒳_open.measurableSet hμ_pos x',
      withDensity_apply _ hA]
    calc μ A = ∫⁻ _ in A, (1 : ℝ≥0∞) ∂μ := by rw [setLIntegral_const, one_mul]
      _ ≤ ∫⁻ r in A, ENNReal.ofReal (extremalContDensity 𝒳 α μ x' r) ∂μ :=
          setLIntegral_mono_ae' hA ((hbd x' hx').mono fun r hr _ ↦ by
            simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hr.1)
  exact hupper.trans (mul_le_mul_right hlower _)

/-- Convenience corollary of `isAlphaLDPKernel_extremalContKernel` under `extremalContNormalized`
on a nonempty open domain `𝒳`. -/
theorem isAlphaLDPKernel_extremalContKernel_of_normalized {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {μ : Measure (closedBallSet 𝒳 α)} [IsFiniteMeasure μ]
    (hsupp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α) (hnorm : extremalContNormalized 𝒳 α μ) :
    IsAlphaLDPKernel 𝒳 (extremalContKernel 𝒳 α μ) α :=
  have hmass := mass_bounds_of_extremalContNormalized_isOpen h𝒳_open h𝒳_ne hsupp hnorm
  isAlphaLDPKernel_extremalContKernel h𝒳_open hsupp hmass.1 hmass.2

end AlphaLDPKernel

/-! ### 2. Jointly Measurable Radon–Nikodym Density (Lemma 10, `L2786–2840`) -/

section MeasurableDensity

private lemma ac_of_forall_measurableSet_le_mul {Ω : Type*} [MeasurableSpace Ω]
    {ν₁ ν₂ : Measure Ω} {C : ℝ≥0∞}
    (hle : ∀ A : Set Ω, MeasurableSet A → ν₁ A ≤ C * ν₂ A) : ν₁ ≪ ν₂ := by
  intro A hA
  obtain ⟨B, hAB, hBm, hB0⟩ := exists_measurable_superset_of_null hA
  have hB1 : ν₁ B ≤ 0 := (hle B hBm).trans (by simp [hB0])
  exact measure_mono_null hAB (nonpos_iff_eq_zero.mp hB1)

private lemma ae_le_of_forall_setIntegral_le {Ω : Type*} [MeasurableSpace Ω]
    {ϑ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable f ϑ) (hg : Integrable g ϑ)
    (hle : ∀ A : Set Ω, MeasurableSet A → ∫ z in A, f z ∂ϑ ≤ ∫ z in A, g z ∂ϑ) :
    ∀ᵐ z ∂ϑ, f z ≤ g z := by
  let f_mk := hf.aestronglyMeasurable.mk f
  let g_mk := hg.aestronglyMeasurable.mk g
  have hf_ae : f =ᵐ[ϑ] f_mk := hf.aestronglyMeasurable.ae_eq_mk
  have hg_ae : g =ᵐ[ϑ] g_mk := hg.aestronglyMeasurable.ae_eq_mk
  let A : Set Ω := { z | g_mk z < f_mk z }
  have hA : MeasurableSet A :=
    measurableSet_lt hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hnn : 0 ≤ᵐ[ϑ.restrict A] fun z ↦ f_mk z - g_mk z :=
    ae_restrict_of_forall_mem hA fun _ hz ↦ sub_nonneg.mpr hz.le
  have hint_diff : IntegrableOn (fun z ↦ f_mk z - g_mk z) A ϑ :=
    ((hf.congr hf_ae).sub (hg.congr hg_ae)).integrableOn
  have hsupp : Function.support (fun z ↦ f_mk z - g_mk z) ∩ A = A := by
    ext z; simp only [Set.mem_inter_iff, Function.mem_support, ne_eq, sub_eq_zero,
      and_iff_right_iff_imp, A]
    exact fun hz heq ↦ hz.ne heq.symm
  have hA0 : ϑ A = 0 := by
    by_contra hne
    have hpos : 0 < ∫ z in A, (f_mk z - g_mk z) ∂ϑ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnn hint_diff, hsupp]
      exact pos_iff_ne_zero.mpr hne
    have heq_int : ∫ z in A, (f_mk z - g_mk z) ∂ϑ = (∫ z in A, f z ∂ϑ) - ∫ z in A, g z ∂ϑ := by
      rw [integral_sub (hf.congr hf_ae).integrableOn (hg.congr hg_ae).integrableOn,
        setIntegral_congr_ae hA (hf_ae.mono fun _ hz _ ↦ hz.symm),
        setIntegral_congr_ae hA (hg_ae.mono fun _ hz _ ↦ hz.symm)]
    linarith [hle A hA]
  filter_upwards [hf_ae, hg_ae,
    (ae_iff.mpr (by simpa [A] using hA0) : ∀ᵐ z ∂ϑ, ¬ (g_mk z < f_mk z))] with z hfz hgz hz
  rw [hfz, hgz]; exact not_lt.mp hz

private lemma ratio_measureReal_le {Ω : Type*} [MeasurableSpace Ω] {ν₁ ν₂ : Measure Ω}
    [IsFiniteMeasure ν₂] {A : Set Ω} {α : ℝ}
    (h : ν₁ A ≤ ENNReal.ofReal (Real.exp α) * ν₂ A) :
    ν₁.real A ≤ Real.exp α * ν₂.real A := by
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos α).le] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_lt_top.ne (measure_ne_top ν₂ A)) h

private lemma exp_neg_mul_le_of_le_exp_mul {x y α : ℝ} (h : y ≤ Real.exp α * x) :
    Real.exp (-α) * y ≤ x := by
  have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-α)).le
  rwa [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hmul

/-- **Lemma 10 (`eq : extension of BRS and measurable`, `L2786–2840`)**:
every `IsAlphaLDPKernel 𝒳 Q α` into a countably generated measurable space `𝒵` admits a
probability reference measure `ϑ` and a jointly measurable density `q : E → 𝒵 → ℝ` taking values
in `[exp (-α), exp α]` such that `Q x = ϑ.withDensity (fun z ↦ ENNReal.ofReal (q x z))` for all
`x ∈ 𝒳`, together with `ϑ`-a.e. and `(domainMeasure 𝒳)^2`-a.e. ratio bounds. -/
theorem exists_jointlyMeasurable_density_of_isAlphaLDPKernel {d : ℕ} {𝒵 : Type*}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_meas : MeasurableSet 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace 𝒵] [MeasurableSpace.CountablyGenerated 𝒵]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵} {α : ℝ}
    (hQ : IsAlphaLDPKernel 𝒳 Q α) :
    ∃ (ϑ : Measure 𝒵) (q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ),
      IsProbabilityMeasure ϑ ∧
      Measurable (Function.uncurry q) ∧
      (∀ x z, Real.exp (-α) ≤ q x z ∧ q x z ≤ Real.exp α) ∧
      (∀ x ∈ 𝒳, Q x = ϑ.withDensity (fun z ↦ ENNReal.ofReal (q x z))) ∧
      (∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, ∀ᵐ z ∂ϑ,
        Real.exp (-α) * q x' z ≤ q x z ∧ q x z ≤ Real.exp α * q x' z) ∧
      (∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ x' ∂(domainMeasure 𝒳),
        Real.exp (-α) * q x' z ≤ q x z ∧ q x z ≤ Real.exp α * q x' z) := by
  have hα : 0 ≤ α := hQ.nonneg_alpha h𝒳_ne
  obtain ⟨x₀, hx₀⟩ := h𝒳_ne
  have h1_mem : Real.exp (-α) ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ Real.exp α :=
    ⟨Real.exp_le_one_iff.mpr (by linarith), Real.one_le_exp hα⟩
  have : IsMarkovKernel Q := hQ.1
  let ϑ : Measure 𝒵 := Q x₀
  have hϑ_prob : IsProbabilityMeasure ϑ := inferInstance
  let η : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵 := Kernel.const _ ϑ
  have hQx_ac : ∀ x ∈ 𝒳, Q x ≪ ϑ := fun x hx ↦
    ac_of_forall_measurableSet_le_mul fun A hA ↦ hQ.2 x hx x₀ hx₀ A hA
  let q₀ : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ := fun x z ↦ (Q.rnDeriv η x z).toReal
  have hq₀_meas : Measurable (Function.uncurry q₀) := (Kernel.measurable_rnDeriv Q η).ennreal_toReal
  have hq₀_dens : ∀ x ∈ 𝒳, Q x = ϑ.withDensity (fun z ↦ ENNReal.ofReal (q₀ x z)) := fun x hx ↦ by
    have hwd := Kernel.withDensity_rnDeriv_eq (κ := Q) (η := η) (hQx_ac x hx)
    rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv Q η)] at hwd
    change ϑ.withDensity (Q.rnDeriv η x) = Q x at hwd
    rw [← hwd]
    exact withDensity_congr_ae ((Kernel.rnDeriv_ne_top Q η (a := x)).mono fun z hz ↦
      (ENNReal.ofReal_toReal hz).symm)
  have hq₀_int : ∀ x ∈ 𝒳, Integrable (q₀ x) ϑ := fun x hx ↦ by
    refine integrable_toReal_of_lintegral_ne_top
      (Kernel.measurable_rnDeriv_right Q η x).aemeasurable ?_
    have h1 : ∫⁻ z, Q.rnDeriv η x z ∂(η x) = Q x Set.univ :=
      Kernel.lintegral_rnDeriv (hQx_ac x hx)
    change ∫⁻ z, Q.rnDeriv η x z ∂ϑ = Q x Set.univ at h1
    rw [h1, measure_univ]; exact ENNReal.one_ne_top
  have hq₀_setInt : ∀ x ∈ 𝒳, ∀ A : Set 𝒵, MeasurableSet A →
      ∫ z in A, q₀ x z ∂ϑ = (Q x).real A := fun x hx A hA ↦ by
    have hof : ENNReal.ofReal (∫ z in A, q₀ x z ∂ϑ) = Q x A := by
      rw [ofReal_integral_eq_lintegral_ofReal (hq₀_int x hx).integrableOn
        (.of_forall fun _ ↦ ENNReal.toReal_nonneg), ← withDensity_apply _ hA, ← hq₀_dens x hx]
    have heq := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (setIntegral_nonneg hA fun _ _ ↦ ENNReal.toReal_nonneg)] at heq
  have hq₀_ae_Icc : ∀ x ∈ 𝒳, ∀ᵐ z ∂ϑ, Real.exp (-α) ≤ q₀ x z ∧ q₀ x z ≤ Real.exp α := by
    intro x hx
    refine (ae_le_of_forall_setIntegral_le (integrable_const _) (hq₀_int x hx) fun A hA ↦ ?_).and
      (ae_le_of_forall_setIntegral_le (hq₀_int x hx) (integrable_const _) fun A hA ↦ ?_)
    · rw [setIntegral_const, smul_eq_mul, hq₀_setInt x hx A hA, mul_comm]
      exact exp_neg_mul_le_of_le_exp_mul (ratio_measureReal_le (hQ.2 x₀ hx₀ x hx A hA))
    · rw [setIntegral_const, smul_eq_mul, hq₀_setInt x hx A hA, mul_comm]
      exact ratio_measureReal_le (hQ.2 x hx x₀ hx₀ A hA)
  let q₁ : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ := fun x z ↦
    if Real.exp (-α) ≤ q₀ x z ∧ q₀ x z ≤ Real.exp α then q₀ x z else 1
  have hq₁_meas : Measurable (Function.uncurry q₁) :=
    Measurable.ite ((measurableSet_le measurable_const hq₀_meas).inter
      (measurableSet_le hq₀_meas measurable_const)) hq₀_meas measurable_const
  have hq₁_bd : ∀ x z, Real.exp (-α) ≤ q₁ x z ∧ q₁ x z ≤ Real.exp α := fun x z ↦ by
    dsimp only [q₁]; split_ifs with h; exacts [h, h1_mem]
  have hq₁_ae_q₀ : ∀ x ∈ 𝒳, q₁ x =ᵐ[ϑ] q₀ x := fun x hx ↦
    (hq₀_ae_Icc x hx).mono fun z hz ↦ by simp [q₁, hz]
  have hq₁_dens : ∀ x ∈ 𝒳, Q x = ϑ.withDensity (fun z ↦ ENNReal.ofReal (q₁ x z)) := fun x hx ↦
    (hq₀_dens x hx).trans (withDensity_congr_ae ((hq₁_ae_q₀ x hx).mono fun z hz ↦ by
      dsimp only; rw [← hz]))
  have hq₁_int : ∀ x, Integrable (q₁ x) ϑ := fun x ↦
    Integrable.of_bound (hq₁_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Real.exp α) (.of_forall fun z ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (lt_of_lt_of_le (Real.exp_pos (-α))
          (hq₁_bd x z).1).le]
        exact (hq₁_bd x z).2)
  have hq₁_setInt : ∀ x ∈ 𝒳, ∀ A : Set 𝒵, MeasurableSet A →
      ∫ z in A, q₁ x z ∂ϑ = (Q x).real A := fun x hx A hA ↦
    (setIntegral_congr_ae hA ((hq₁_ae_q₀ x hx).mono fun _ hz _ ↦ hz)).trans
      (hq₀_setInt x hx A hA)
  have hq₁_ae_ratio : ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, ∀ᵐ z ∂ϑ,
      Real.exp (-α) * q₁ x' z ≤ q₁ x z ∧ q₁ x z ≤ Real.exp α * q₁ x' z := by
    intro x hx x' hx'
    refine (ae_le_of_forall_setIntegral_le ((hq₁_int x').const_mul _) (hq₁_int x)
      fun A hA ↦ ?_).and
      (ae_le_of_forall_setIntegral_le (hq₁_int x) ((hq₁_int x').const_mul _) fun A hA ↦ ?_)
    · rw [integral_const_mul, hq₁_setInt x hx A hA, hq₁_setInt x' hx' A hA]
      exact exp_neg_mul_le_of_le_exp_mul (ratio_measureReal_le (hQ.2 x' hx' x hx A hA))
    · rw [integral_const_mul, hq₁_setInt x hx A hA, hq₁_setInt x' hx' A hA]
      exact ratio_measureReal_le (hQ.2 x hx x' hx' A hA)
  let S : Set ((EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × 𝒵) :=
    { p | p.1.1 ∈ 𝒳 ∧ p.1.2 ∈ 𝒳 ∧ ¬ (Real.exp (-α) * q₁ p.1.2 p.2 ≤ q₁ p.1.1 p.2 ∧
      q₁ p.1.1 p.2 ≤ Real.exp α * q₁ p.1.2 p.2) }
  have hS_meas : MeasurableSet S := by
    have hm1 : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × 𝒵 ↦
        q₁ p.1.1 p.2 := hq₁_meas.comp (measurable_fst.fst.prodMk measurable_snd)
    have hm2 : Measurable fun p : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × 𝒵 ↦
        q₁ p.1.2 p.2 := hq₁_meas.comp (measurable_fst.snd.prodMk measurable_snd)
    exact (h𝒳_meas.preimage measurable_fst.fst).inter ((h𝒳_meas.preimage measurable_fst.snd).inter
      ((measurableSet_le (measurable_const.mul hm2) hm1).inter
        (measurableSet_le hm1 (measurable_const.mul hm2))).compl)
  have hprod0 : (((domainMeasure 𝒳).prod (domainMeasure 𝒳)).prod ϑ) S = 0 := by
    rw [Measure.prod_apply hS_meas]
    refine lintegral_eq_zero_of_ae_eq_zero (.of_forall fun ⟨x, x'⟩ ↦ ?_)
    dsimp only [Pi.zero_apply]
    by_cases hx : x ∈ 𝒳 <;> by_cases hx' : x' ∈ 𝒳
    · have hsec : Prod.mk (x, x') ⁻¹' S =
          { z | ¬ (Real.exp (-α) * q₁ x' z ≤ q₁ x z ∧ q₁ x z ≤ Real.exp α * q₁ x' z) } := by
        ext z; simp [S, hx, hx']
      rw [hsec]; exact ae_iff.mp (hq₁_ae_ratio x hx x' hx')
    all_goals
      have hsec : Prod.mk (x, x') ⁻¹' S = ∅ := by ext z; simp [S, hx, hx']
      rw [hsec, measure_empty]
  have hswap0 : (ϑ.prod ((domainMeasure 𝒳).prod (domainMeasure 𝒳))) (Prod.swap ⁻¹' S) = 0 := by
    rwa [← Measure.prod_swap, Measure.map_apply measurable_swap hS_meas] at hprod0
  have hswapS_meas : MeasurableSet (Prod.swap ⁻¹' S) := hS_meas.preimage measurable_swap
  rw [Measure.prod_apply hswapS_meas] at hswap0
  let φ_null : 𝒵 → ℝ≥0∞ := fun z ↦
    ((domainMeasure 𝒳).prod (domainMeasure 𝒳)) (Prod.mk z ⁻¹' (Prod.swap ⁻¹' S))
  have hφ_meas : Measurable φ_null := by
    have hφ_eq : φ_null = fun z ↦ ∫⁻ p, (Prod.swap ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, p)
        ∂((domainMeasure 𝒳).prod (domainMeasure 𝒳)) := funext fun z ↦ by
      have hpre : (fun p ↦ (Prod.swap ⁻¹' S).indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, p)) =
          (Prod.mk z ⁻¹' (Prod.swap ⁻¹' S)).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext p; by_cases hp : (z, p) ∈ Prod.swap ⁻¹' S <;> simp [Set.indicator, hp]
      dsimp only [φ_null]
      rw [hpre, lintegral_indicator (hswapS_meas.preimage measurable_prodMk_left), setLIntegral_one]
    rw [hφ_eq]; exact (measurable_const.indicator hswapS_meas).lintegral_prod_right'
  have hG_ae : ∀ᵐ z ∂ϑ, φ_null z = 0 := (lintegral_eq_zero_iff hφ_meas).mp hswap0
  let G : Set 𝒵 := { z | φ_null z = 0 }
  have hG_meas : MeasurableSet G := hφ_meas (measurableSet_singleton 0)
  let q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ := fun x z ↦ if z ∈ G then q₁ x z else 1
  refine ⟨ϑ, q, hϑ_prob, Measurable.ite (hG_meas.preimage measurable_snd) hq₁_meas measurable_const,
    fun x z ↦ by dsimp only [q]; split_ifs; exacts [hq₁_bd x z, h1_mem], ?_, ?_, ?_⟩
  · exact fun x hx ↦ (hq₁_dens x hx).trans (withDensity_congr_ae (hG_ae.mono fun z hz ↦ by
      have hzG : z ∈ G := hz; simp [q, hzG]))
  · exact fun x hx x' hx' ↦ (hq₁_ae_ratio x hx x' hx').mp (hG_ae.mono fun z hz h ↦ by
      have hzG : z ∈ G := hz; simpa [q, hzG] using h)
  · intro z
    by_cases hzG : z ∈ G
    · have hae_prod : ∀ᵐ p ∂((domainMeasure 𝒳).prod (domainMeasure 𝒳)),
          p ∉ Prod.mk z ⁻¹' (Prod.swap ⁻¹' S) := by
        rw [ae_iff, show { p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) |
            ¬ (p ∉ Prod.mk z ⁻¹' (Prod.swap ⁻¹' S)) } = Prod.mk z ⁻¹' (Prod.swap ⁻¹' S) from by
          ext p; simp only [Set.mem_ofPred_eq, not_not]]; exact hzG
      have hae_x : ∀ᵐ x ∂(domainMeasure 𝒳), x ∈ 𝒳 := ae_restrict_mem h𝒳_meas
      filter_upwards [Measure.ae_ae_of_ae_prod hae_prod, hae_x] with x hx_pair hx𝒳
      filter_upwards [hx_pair, hae_x] with x' hx_not hx'𝒳
      simp only [Set.mem_preimage, Prod.swap_prod_mk, S, Set.mem_ofPred_eq, not_and] at hx_not
      simpa [q, hzG] using hx_not hx𝒳 hx'𝒳
    · exact .of_forall fun _ ↦ .of_forall fun _ ↦ by simpa [q, hzG] using h1_mem

end MeasurableDensity

/-! ### 3. Borel Choquet Selector and Kernel Disintegration (Lemma 11, `L2890–3001`) -/

section BorelChoquetSelector

private lemma isOpen_eq_iUnion_isClosed_countable {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [T2Space X] [CompactSpace X] {U : Set X} (hU : IsOpen U) :
    ∃ F : ℕ → Set X, (∀ m, IsClosed (F m)) ∧ U = ⋃ m, F m := by
  classical
  let ℐ : Set (Set X) := { B ∈ TopologicalSpace.countableBasis X | closure B ⊆ U }
  have hℐ_count : ℐ.Countable := (TopologicalSpace.countable_countableBasis X).mono fun _ h ↦ h.1
  have hU_eq : U = ⋃ B ∈ ℐ, closure B := by
    ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · obtain ⟨V, hVx, hV_closed, hVU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
      obtain ⟨B, hBℬ, hxB, hBV⟩ :=
        (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp (interior_mem_nhds.mpr hVx)
      exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBℬ, (closure_minimal (hBV.trans interior_subset)
        hV_closed).trans hVU⟩, subset_closure hxB⟩
    · obtain ⟨B, hBℐ, hxB⟩ := Set.mem_iUnion₂.mp hx; exact hBℐ.2 hxB
  by_cases hℐ_ne : ℐ.Nonempty
  · obtain ⟨f, hf⟩ := hℐ_count.exists_eq_range hℐ_ne
    exact ⟨fun m ↦ closure (f m), fun _ ↦ isClosed_closure, by rw [hU_eq, hf, Set.biUnion_range]⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hℐ_ne, Set.biUnion_empty] at hU_eq
    exact ⟨fun _ ↦ ∅, fun _ ↦ isClosed_empty, by simp [hU_eq]⟩

private noncomputable def unitBallDenseSeq {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    ℕ → Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1 :=
  let _ := separableSpace_lp_domainMeasure 𝒳
  let _ := secondCountableTopology_lp_domainMeasure 𝒳
  let _ : Nonempty (Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) := ⟨⟨0, by simp⟩⟩
  TopologicalSpace.denseSeq _

private lemma denseRange_unitBallDenseSeq {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) :
    DenseRange (unitBallDenseSeq 𝒳) :=
  let _ := secondCountableTopology_lp_domainMeasure 𝒳
  let _ : Nonempty (Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) := ⟨⟨0, by simp⟩⟩
  TopologicalSpace.denseRange_denseSeq _

private noncomputable def strictConvexWeakStarFn {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (r : hyperrectSet 𝒳 α) : ℝ :=
  1 + ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
    ((r.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳))) / Real.exp α) ^ 2

private lemma hyperrectSet_eval_unitBall_abs_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (r : hyperrectSet 𝒳 α)
    (φ : Metric.closedBall (0 : Lp ℝ 1 (domainMeasure 𝒳)) 1) :
    |(r : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳))) φ| ≤ Real.exp (max α 0) := by
  have hr : r.1 ∈ closedBallSet 𝒳 (max α 0) := hyperrectSet_subset_closedBallSet_max 𝒳 α r.2
  have hnorm : ‖WeakDual.toStrongDual r.1‖ ≤ Real.exp (max α 0) := by
    simpa [closedBallSet_def, Metric.mem_closedBall, dist_zero_right] using hr
  rw [← Real.norm_eq_abs]
  have hφ : ‖(φ : Lp ℝ 1 (domainMeasure 𝒳))‖ ≤ 1 := by
    have h := φ.2
    rwa [Metric.mem_closedBall, dist_zero_right] at h
  exact ((WeakDual.toStrongDual r.1).le_opNorm _).trans
    ((mul_le_mul hnorm hφ (norm_nonneg _) (Real.exp_pos (max α 0)).le).trans_eq (mul_one _))

private lemma summable_half_pow_mul (C : ℝ) :
    Summable fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ (n + 1) := by
  have h : (fun n : ℕ ↦ C * (1 / 2 : ℝ) ^ (n + 1)) =
      fun n : ℕ ↦ (C * (1 / 2)) * (1 / 2 : ℝ) ^ n := by
    ext n; rw [pow_succ]; ring
  rw [h]
  exact summable_geometric_two.mul_left _

private lemma summable_strictConvexWeakStarFn {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (r : hyperrectSet 𝒳 α) :
    Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) *
      ((r.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳))) / Real.exp α) ^ 2 := by
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (summable_half_pow_mul ((Real.exp (max α 0) / Real.exp α) ^ 2))
  rw [mul_comm ((Real.exp (max α 0) / Real.exp α) ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h1 : |r.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳))| / Real.exp α ≤
      Real.exp (max α 0) / Real.exp α :=
    div_le_div_of_nonneg_right (hyperrectSet_eval_unitBall_abs_le r _) (Real.exp_pos α).le
  rw [← sq_abs (r.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) / Real.exp α),
    abs_div, abs_of_pos (Real.exp_pos α)]
  exact pow_le_pow_left₀ (by positivity) h1 2

private lemma strictConvexWeakStarFn_ge_one {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) (r : hyperrectSet 𝒳 α) : 1 ≤ strictConvexWeakStarFn 𝒳 α r := by
  have hnn : 0 ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) *
      ((r.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳))) / Real.exp α) ^ 2 :=
    tsum_nonneg fun _ ↦ by positivity
  rw [strictConvexWeakStarFn]; linarith

private lemma continuous_strictConvexWeakStarFn {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) : Continuous (strictConvexWeakStarFn 𝒳 α) := by
  refine continuous_const.add (continuous_tsum (fun n ↦ ?_)
    (summable_half_pow_mul ((Real.exp (max α 0) / Real.exp α) ^ 2)) fun n r ↦ ?_)
  · exact continuous_const.mul ((((WeakDual.eval_continuous
      (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳))).comp
      continuous_subtype_val).div_const (Real.exp α)).pow 2)
  · rw [Real.norm_of_nonneg (by positivity), mul_comm ((Real.exp (max α 0) / Real.exp α) ^ 2)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h1 : |r.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳))| / Real.exp α ≤
        Real.exp (max α 0) / Real.exp α :=
      div_le_div_of_nonneg_right (hyperrectSet_eval_unitBall_abs_le r _) (Real.exp_pos α).le
    rw [← sq_abs (r.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) / Real.exp α),
      abs_div, abs_of_pos (Real.exp_pos α)]
    exact pow_le_pow_left₀ (by positivity) h1 2

private lemma midpoint_sq_term_diff {a b d e : ℝ} (he : e ≠ 0) :
    (1 / 2 : ℝ) * (d * (a / e) ^ 2) + (1 / 2 : ℝ) * (d * (b / e) ^ 2) -
      d * (((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) / e) ^ 2 =
      d * (1 / 4 : ℝ) * ((a - b) / e) ^ 2 := by
  field_simp; ring

private lemma strictConvexWeakStarFn_term_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u v : hyperrectSet 𝒳 α) (n : ℕ) :
    let m : hyperrectSet 𝒳 α := ⟨(1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1,
      convex_hyperrectSet 𝒳 α u.2 v.2 (by norm_num) (by norm_num) (by norm_num)⟩
    (1 / 2 : ℝ) ^ (n + 1) *
        (m.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) / Real.exp α) ^ 2 ≤
      (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) *
          (u.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) / Real.exp α) ^ 2) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) *
          (v.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) / Real.exp α) ^ 2) := by
  intro m
  have hm_ev : m.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) =
      (1 / 2 : ℝ) * u.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) +
        (1 / 2 : ℝ) * v.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) := by simp [m]
  rw [hm_ev]
  have hid := midpoint_sq_term_diff
    (a := u.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)))
    (b := v.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)))
    (d := (1 / 2 : ℝ) ^ (n + 1)) (Real.exp_pos α).ne'
  have hsq : 0 ≤ (1 / 2 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) *
      ((u.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) -
        v.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳))) / Real.exp α) ^ 2 := by
    positivity
  linarith

private lemma strictConvexWeakStarFn_midpoint_le {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} (u v : hyperrectSet 𝒳 α) :
    let m : hyperrectSet 𝒳 α := ⟨(1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1,
      convex_hyperrectSet 𝒳 α u.2 v.2 (by norm_num) (by norm_num) (by norm_num)⟩
    strictConvexWeakStarFn 𝒳 α m ≤
      (1 / 2 : ℝ) * strictConvexWeakStarFn 𝒳 α u +
        (1 / 2 : ℝ) * strictConvexWeakStarFn 𝒳 α v := by
  intro m
  have hu := summable_strictConvexWeakStarFn 𝒳 α u
  have hv := summable_strictConvexWeakStarFn 𝒳 α v
  have hm := summable_strictConvexWeakStarFn 𝒳 α m
  simp only [strictConvexWeakStarFn]
  have hts := hm.tsum_le_tsum (strictConvexWeakStarFn_term_le u v) ((hu.mul_left _).add
    (hv.mul_left _))
  rw [(hu.mul_left (1 / 2 : ℝ)).tsum_add (hv.mul_left (1 / 2)), tsum_mul_left, tsum_mul_left]
    at hts
  linarith

private lemma strictConvexWeakStarFn_midpoint_lt {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    {α : ℝ} {u v : hyperrectSet 𝒳 α} (hne : u ≠ v) :
    let m : hyperrectSet 𝒳 α := ⟨(1 / 2 : ℝ) • u.1 + (1 / 2 : ℝ) • v.1,
      convex_hyperrectSet 𝒳 α u.2 v.2 (by norm_num) (by norm_num) (by norm_num)⟩
    strictConvexWeakStarFn 𝒳 α m <
      (1 / 2 : ℝ) * strictConvexWeakStarFn 𝒳 α u +
        (1 / 2 : ℝ) * strictConvexWeakStarFn 𝒳 α v := by
  intro m
  have hu := summable_strictConvexWeakStarFn 𝒳 α u
  have hv := summable_strictConvexWeakStarFn 𝒳 α v
  have hm := summable_strictConvexWeakStarFn 𝒳 α m
  have hex : ∃ n₀ : ℕ,
      u.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳)) ≠
        v.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳)) := by
    by_contra hall; push Not at hall
    exact (fun h ↦ hne (Subtype.ext h))
      (WeakDual.ext_of_denseRange_unitBall (denseRange_unitBallDenseSeq 𝒳) hall)
  obtain ⟨n₀, hn₀⟩ := hex
  simp only [strictConvexWeakStarFn]
  have hts : ∑' n, (1 / 2 : ℝ) ^ (n + 1) *
        (m.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) / Real.exp α) ^ 2 <
      ∑' n, ((1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) *
          (u.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) / Real.exp α) ^ 2) +
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ (n + 1) *
          (v.1 (unitBallDenseSeq 𝒳 n : Lp ℝ 1 (domainMeasure 𝒳)) / Real.exp α) ^ 2)) := by
    refine hm.tsum_lt_tsum (i := n₀) (strictConvexWeakStarFn_term_le u v) ?_
      ((hu.mul_left _).add (hv.mul_left _))
    have hm_ev : m.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳)) =
        (1 / 2 : ℝ) * u.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳)) +
          (1 / 2 : ℝ) * v.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳)) := by simp [m]
    rw [hm_ev]
    have hid := midpoint_sq_term_diff
      (a := u.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳)))
      (b := v.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳)))
      (d := (1 / 2 : ℝ) ^ (n₀ + 1)) (Real.exp_pos α).ne'
    have hdiff := sub_ne_zero.mpr hn₀
    have hpos : 0 < (1 / 2 : ℝ) ^ (n₀ + 1) * (1 / 4 : ℝ) *
        ((u.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳)) -
          v.1 (unitBallDenseSeq 𝒳 n₀ : Lp ℝ 1 (domainMeasure 𝒳))) / Real.exp α) ^ 2 :=
      mul_pos (by positivity) (sq_pos_of_ne_zero (div_ne_zero hdiff (Real.exp_pos α).ne'))
    linarith
  rw [(hu.mul_left (1 / 2 : ℝ)).tsum_add (hv.mul_left (1 / 2)), tsum_mul_left, tsum_mul_left]
    at hts
  linarith

private lemma isWeakStarScalarlyIntegrable_hyperrectSet {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : Measure (hyperrectSet 𝒳 α)) [IsFiniteMeasure μ] :
    IsWeakStarScalarlyIntegrable (Subtype.val : hyperrectSet 𝒳 α → _) μ := by
  let _ : SeparableSpace (Lp ℝ 1 (domainMeasure 𝒳)) := separableSpace_lp_domainMeasure 𝒳
  have hsm : IsWeakStarScalarlyMeasurable (Subtype.val : hyperrectSet 𝒳 α → _) :=
    measurable_iff_isWeakStarScalarlyMeasurable.mp continuous_subtype_val.measurable
  refine hsm.isWeakStarScalarlyIntegrable_of_integrable_norm
    (Integrable.of_bound hsm.measurable_norm_toStrongDual.aestronglyMeasurable
      (Real.exp (max α 0)) (.of_forall fun r ↦ ?_))
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hr : r.1 ∈ closedBallSet 𝒳 (max α 0) := hyperrectSet_subset_closedBallSet_max 𝒳 α r.2
  simpa [closedBallSet_def, Metric.mem_closedBall, dist_zero_right] using hr

private lemma gelfandIntegral_mem_hyperrectSet {d : ℕ}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : ProbabilityMeasure (hyperrectSet 𝒳 α)) :
    gelfandIntegral (μ : Measure (hyperrectSet 𝒳 α)) Subtype.val ∈ hyperrectSet 𝒳 α := by
  let b := gelfandIntegral (μ : Measure (hyperrectSet 𝒳 α)) Subtype.val
  by_contra hb
  have hdisj : Disjoint ({b} : Set (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))) (hyperrectSet 𝒳 α) :=
    Set.disjoint_singleton_left.mpr hb
  obtain ⟨T, u, v, hTb, huv, hTK⟩ := geometric_hahn_banach_compact_closed
    (convex_singleton b) isCompact_singleton (convex_hyperrectSet 𝒳 α)
    (isClosed_hyperrectSet 𝒳 α) hdisj
  obtain ⟨φ, rfl⟩ := WeakDual.exists_eq_eval T
  have hsc := isWeakStarScalarlyIntegrable_hyperrectSet (μ : Measure (hyperrectSet 𝒳 α))
  have hb_eq : WeakDual.eval φ b = ∫ r : hyperrectSet 𝒳 α, r.1 φ ∂(μ : Measure _) := by
    rw [WeakDual.eval_apply, gelfandIntegral_apply hsc φ]
  have hint : Integrable (fun r : hyperrectSet 𝒳 α ↦ r.1 φ) (μ : Measure _) := hsc φ
  have hle : v ≤ ∫ r : hyperrectSet 𝒳 α, r.1 φ ∂(μ : Measure _) := by
    calc v = ∫ _ : hyperrectSet 𝒳 α, v ∂(μ : Measure _) := by simp
      _ ≤ ∫ r : hyperrectSet 𝒳 α, r.1 φ ∂(μ : Measure _) :=
          integral_mono (integrable_const _) hint fun r ↦ (hTK r.1 r.2).le
  have hlt : WeakDual.eval φ b < u := hTb b rfl
  linarith

private noncomputable def hyperrectBarycenter {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : ProbabilityMeasure (hyperrectSet 𝒳 α)) : hyperrectSet 𝒳 α :=
  ⟨gelfandIntegral (μ : Measure (hyperrectSet 𝒳 α)) Subtype.val,
    gelfandIntegral_mem_hyperrectSet μ⟩

private lemma hyperrectBarycenter_apply {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (μ : ProbabilityMeasure (hyperrectSet 𝒳 α)) (φ : Lp ℝ 1 (domainMeasure 𝒳)) :
    (hyperrectBarycenter 𝒳 α μ).1 φ =
      ∫ r : hyperrectSet 𝒳 α, r.1 φ ∂(μ : Measure (hyperrectSet 𝒳 α)) :=
  gelfandIntegral_apply (isWeakStarScalarlyIntegrable_hyperrectSet _) φ

private noncomputable def diracProbHyperrect {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) : ProbabilityMeasure (hyperrectSet 𝒳 α) :=
  ⟨Measure.dirac b, inferInstance⟩

private lemma hyperrectBarycenter_diracProba {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) :
    hyperrectBarycenter 𝒳 α (diracProbHyperrect 𝒳 α b) = b := by
  ext φ
  rw [hyperrectBarycenter_apply]
  have hcoe : ((diracProbHyperrect 𝒳 α b : ProbabilityMeasure (hyperrectSet 𝒳 α)) :
      Measure (hyperrectSet 𝒳 α)) = Measure.dirac b := rfl
  rw [hcoe]
  exact integral_dirac' _ _ ((WeakDual.eval_continuous φ).comp
    continuous_subtype_val).stronglyMeasurable

private lemma continuous_hyperrectBarycenter {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    Continuous (hyperrectBarycenter 𝒳 α) := by
  rw [continuous_induced_rng]
  have hemb : Topology.IsEmbedding
      (DFunLike.coe : WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) →
        Lp ℝ 1 (domainMeasure 𝒳) → ℝ) :=
    DFunLike.coe_injective.isEmbedding_induced
  rw [hemb.continuous_iff, continuous_pi_iff]
  intro φ
  change Continuous fun μ : ProbabilityMeasure (hyperrectSet 𝒳 α) ↦
    (hyperrectBarycenter 𝒳 α μ).1 φ
  simp_rw [hyperrectBarycenter_apply]
  let _ : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  let f : C(hyperrectSet 𝒳 α, ℝ) :=
    ⟨fun r ↦ r.1 φ, (WeakDual.eval_continuous φ).comp continuous_subtype_val⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap f

private noncomputable def choquetOptSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) : Set (ProbabilityMeasure (hyperrectSet 𝒳 α)) :=
  { μ | hyperrectBarycenter 𝒳 α μ = b ∧
    (∫ r : hyperrectSet 𝒳 α, strictConvexWeakStarFn 𝒳 α r ∂(μ : Measure _)) =
      sSup ((fun ν : ProbabilityMeasure (hyperrectSet 𝒳 α) ↦
        ∫ r : hyperrectSet 𝒳 α, strictConvexWeakStarFn 𝒳 α r ∂(ν : Measure _)) ''
          (hyperrectBarycenter 𝒳 α ⁻¹' {b})) }

private lemma continuous_strictConvexIntegral {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    Continuous fun μ : ProbabilityMeasure (hyperrectSet 𝒳 α) ↦
      ∫ r : hyperrectSet 𝒳 α, strictConvexWeakStarFn 𝒳 α r ∂(μ : Measure _) := by
  let _ : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  let f : C(hyperrectSet 𝒳 α, ℝ) :=
    ⟨strictConvexWeakStarFn 𝒳 α, continuous_strictConvexWeakStarFn 𝒳 α⟩
  exact ProbabilityMeasure.continuous_integral_continuousMap f

private lemma choquetOptSet_nonempty {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) : (choquetOptSet 𝒳 α b).Nonempty := by
  let _ : CompactSpace (hyperrectSet 𝒳 α) := compactSpace_hyperrectSet 𝒳 α
  let S : Set (ProbabilityMeasure (hyperrectSet 𝒳 α)) := hyperrectBarycenter 𝒳 α ⁻¹' {b}
  have hS_comp : IsCompact S :=
    (isClosed_singleton.preimage (continuous_hyperrectBarycenter 𝒳 α)).isCompact
  have hS_ne : S.Nonempty := ⟨diracProbHyperrect 𝒳 α b, hyperrectBarycenter_diracProba 𝒳 α b⟩
  obtain ⟨μ, hμS, hmax⟩ := hS_comp.exists_isMaxOn hS_ne
    (continuous_strictConvexIntegral 𝒳 α).continuousOn
  refine ⟨μ, hμS, le_antisymm
    (le_csSup (hS_comp.bddAbove_image (continuous_strictConvexIntegral 𝒳 α).continuousOn)
      ⟨μ, hμS, rfl⟩) ?_⟩
  exact csSup_le (hS_ne.image _) fun _ ⟨ν, hνS, hν_eq⟩ ↦ hν_eq ▸ hmax hνS

private lemma isClosed_choquetOptSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) : IsClosed (choquetOptSet 𝒳 α b) :=
  (isClosed_singleton.preimage (continuous_hyperrectBarycenter 𝒳 α)).inter
    (isClosed_singleton.preimage (continuous_strictConvexIntegral 𝒳 α))

private lemma isEffrosMeasurable_choquetOptSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d)))
    (α : ℝ) [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    IsEffrosMeasurable (choquetOptSet 𝒳 α) := by
  let K := hyperrectSet 𝒳 α
  let P := ProbabilityMeasure K
  let _ : CompactSpace K := compactSpace_hyperrectSet 𝒳 α
  let _ : SecondCountableTopology K := secondCountableTopology_hyperrectSet 𝒳 α
  let _ : MetrizableSpace K := metrizableSpace_hyperrectSet 𝒳 α
  let _ : BorelSpace K := Subtype.borelSpace _
  let _ : CompactSpace P := inferInstance
  let _ : SecondCountableTopology P := inferInstance
  let _ : T2Space P := inferInstance
  let L : P → ℝ := fun μ ↦ ∫ r : K, strictConvexWeakStarFn 𝒳 α r ∂(μ : Measure K)
  have hL_cont : Continuous L := continuous_strictConvexIntegral 𝒳 α
  have hL_ge1 : ∀ μ : P, 1 ≤ L μ := fun μ ↦ by
    have h1 : ∫ _ : K, (1 : ℝ) ∂(μ : Measure K) ≤ L μ := integral_mono (integrable_const _)
      ((continuous_strictConvexWeakStarFn 𝒳 α).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (strictConvexWeakStarFn_ge_one 𝒳 α)
    simpa using h1
  let G : Set P → K → ℝ := fun F b ↦ sSup (L '' (F ∩ hyperrectBarycenter 𝒳 α ⁻¹' {b}))
  have hcomp_F : ∀ {F : Set P}, IsClosed F → ∀ b : K,
      IsCompact (F ∩ hyperrectBarycenter 𝒳 α ⁻¹' {b}) := fun hF b ↦
    (hF.inter (isClosed_singleton.preimage (continuous_hyperrectBarycenter 𝒳 α))).isCompact
  have hG_nonneg : ∀ {F}, IsClosed F → ∀ b, 0 ≤ G F b := fun {F} hF b ↦ by
    dsimp only [G]
    by_cases hne : (F ∩ hyperrectBarycenter 𝒳 α ⁻¹' {b}).Nonempty
    · obtain ⟨μ, hμ⟩ := hne
      exact le_trans (by linarith [hL_ge1 μ]) (le_csSup ((hcomp_F hF b).bddAbove_image
        hL_cont.continuousOn) ⟨μ, hμ, rfl⟩)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
  have hG_meas : ∀ F : Set P, IsClosed F → Measurable (G F) := fun F hF ↦ by
    refine measurable_of_Ici fun t ↦ ?_
    by_cases ht : t ≤ 0
    · have heq : G F ⁻¹' Set.Ici t = Set.univ := by ext b; simp [ht.trans (hG_nonneg hF b)]
      rw [heq]; exact MeasurableSet.univ
    · push Not at ht
      have heq : G F ⁻¹' Set.Ici t = hyperrectBarycenter 𝒳 α '' (F ∩ L ⁻¹' Set.Ici t) := by
        ext b; simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_image, Set.mem_inter_iff]
        constructor
        · intro htb
          have hne : (F ∩ hyperrectBarycenter 𝒳 α ⁻¹' {b}).Nonempty := by
            by_contra hemp
            have h0 : G F b = 0 := by
              dsimp only [G]; rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty,
                Real.sSup_empty]
            linarith
          obtain ⟨μ, ⟨hμF, hμb⟩, hmax⟩ := (hcomp_F hF b).exists_isMaxOn hne hL_cont.continuousOn
          have hL_eq : L μ = G F b := le_antisymm
            (le_csSup ((hcomp_F hF b).bddAbove_image hL_cont.continuousOn) ⟨μ, ⟨hμF, hμb⟩, rfl⟩)
            (csSup_le (hne.image _) fun _ ⟨ν, hν, hνeq⟩ ↦ hνeq ▸ hmax hν)
          exact ⟨μ, ⟨hμF, hL_eq ▸ htb⟩, hμb⟩
        · rintro ⟨μ, ⟨hμF, hμt⟩, rfl⟩
          exact hμt.trans (le_csSup ((hcomp_F hF _).bddAbove_image hL_cont.continuousOn)
            ⟨μ, ⟨hμF, rfl⟩, rfl⟩)
      rw [heq]
      exact ((hF.inter (isClosed_Ici.preimage hL_cont)).isCompact.image
        (continuous_hyperrectBarycenter 𝒳 α)).isClosed.measurableSet
  rw [isEffrosMeasurable_iff]
  intro U hU
  obtain ⟨F, hF_closed, hU_eq⟩ := isOpen_eq_iUnion_isClosed_countable hU
  rw [hU_eq, SetValuedMap.preimage_iUnion]
  refine MeasurableSet.iUnion fun m ↦ ?_
  have hpre_eq : SetValuedMap.preimage (choquetOptSet 𝒳 α) (F m) =
      { b : K | G Set.univ b ≤ G (F m) b } := by
    ext b; rw [SetValuedMap.mem_preimage_iff]
    have hGU_eq : G Set.univ b = sSup (L '' (hyperrectBarycenter 𝒳 α ⁻¹' {b})) := by
      dsimp only [G]; rw [Set.univ_inter]
    constructor
    · rintro ⟨μ, hμ_opt, hμ_F⟩
      change G Set.univ b ≤ G (F m) b
      rw [← hμ_opt.2.trans hGU_eq.symm]
      exact le_csSup ((hcomp_F (hF_closed m) b).bddAbove_image hL_cont.continuousOn)
        ⟨μ, ⟨hμ_F, hμ_opt.1⟩, rfl⟩
    · intro hle
      change G Set.univ b ≤ G (F m) b at hle
      have hne_F : (F m ∩ hyperrectBarycenter 𝒳 α ⁻¹' {b}).Nonempty := by
        by_contra hemp
        have h0 : G (F m) b = 0 := by
          dsimp only [G]
          rw [Set.not_nonempty_iff_eq_empty.mp hemp, Set.image_empty, Real.sSup_empty]
        have h1 : 1 ≤ G Set.univ b := (hL_ge1 (diracProbHyperrect 𝒳 α b)).trans
          (le_csSup ((hcomp_F isClosed_univ b).bddAbove_image hL_cont.continuousOn)
            ⟨diracProbHyperrect 𝒳 α b, ⟨Set.mem_univ _, hyperrectBarycenter_diracProba 𝒳 α b⟩,
              rfl⟩)
        linarith
      obtain ⟨μ, ⟨hμF, hμb⟩, hmax⟩ :=
        (hcomp_F (hF_closed m) b).exists_isMaxOn hne_F hL_cont.continuousOn
      have hL_eq_GF : L μ = G (F m) b := le_antisymm
        (le_csSup ((hcomp_F (hF_closed m) b).bddAbove_image hL_cont.continuousOn)
          ⟨μ, ⟨hμF, hμb⟩, rfl⟩)
        (csSup_le (hne_F.image _) fun _ ⟨ν, hν, hνeq⟩ ↦ hνeq ▸ hmax hν)
      have hL_le_GU : L μ ≤ G Set.univ b :=
        le_csSup ((hcomp_F isClosed_univ b).bddAbove_image hL_cont.continuousOn)
          ⟨μ, ⟨Set.mem_univ _, hμb⟩, rfl⟩
      exact ⟨μ, ⟨hμb, (le_antisymm hL_le_GU (hL_eq_GF ▸ hle)).trans hGU_eq⟩, hμF⟩
  rw [hpre_eq]
  exact measurableSet_le (hG_meas Set.univ isClosed_univ) (hG_meas (F m) (hF_closed m))

/-- Borel Choquet selector `hyperrectSet 𝒳 α → ProbabilityMeasure (hyperrectSet 𝒳 α)` selecting
a maximal-energy representing probability measure concentrated on `extremalSet 𝒳 α`
(`L2890–2955`). -/
noncomputable def choquetSelector {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    hyperrectSet 𝒳 α → ProbabilityMeasure (hyperrectSet 𝒳 α) :=
  let _ := polishSpace_hyperrectSet 𝒳 α
  let _ := secondCountableTopology_hyperrectSet 𝒳 α
  let _ := metrizableSpace_hyperrectSet 𝒳 α
  let _ : BorelSpace (hyperrectSet 𝒳 α) := Subtype.borelSpace _
  MeasureTheory.measurableSelection (choquetOptSet_nonempty 𝒳 α) (isClosed_choquetOptSet 𝒳 α)
    (isEffrosMeasurable_choquetOptSet 𝒳 α)

/-- Borel measurability of `choquetSelector 𝒳 α`. -/
theorem measurable_choquetSelector {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))] :
    Measurable (choquetSelector 𝒳 α) := by
  let _ := polishSpace_hyperrectSet 𝒳 α
  let _ := secondCountableTopology_hyperrectSet 𝒳 α
  let _ := metrizableSpace_hyperrectSet 𝒳 α
  let _ : BorelSpace (hyperrectSet 𝒳 α) := Subtype.borelSpace _
  exact MeasureTheory.measurable_measurableSelection (choquetOptSet_nonempty 𝒳 α)
    (isClosed_choquetOptSet 𝒳 α) (isEffrosMeasurable_choquetOptSet 𝒳 α)

private lemma choquetSelector_mem_optSet {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) : choquetSelector 𝒳 α b ∈ choquetOptSet 𝒳 α b := by
  let _ := polishSpace_hyperrectSet 𝒳 α
  let _ := secondCountableTopology_hyperrectSet 𝒳 α
  let _ := metrizableSpace_hyperrectSet 𝒳 α
  let _ : BorelSpace (hyperrectSet 𝒳 α) := Subtype.borelSpace _
  exact MeasureTheory.measurableSelection_mem (choquetOptSet_nonempty 𝒳 α)
    (isClosed_choquetOptSet 𝒳 α) (isEffrosMeasurable_choquetOptSet 𝒳 α) b

/-- Barycenter identity `gelfandIntegral (choquetSelector 𝒳 α b) Subtype.val = b.1`. -/
theorem barycenter_choquetSelector {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) :
    gelfandIntegral ((choquetSelector 𝒳 α b : ProbabilityMeasure (hyperrectSet 𝒳 α)) :
      Measure (hyperrectSet 𝒳 α)) Subtype.val = b.1 :=
  congrArg Subtype.val (choquetSelector_mem_optSet 𝒳 α b).1

private noncomputable def hyperrectDist {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (u v : hyperrectSet 𝒳 α) : ℝ :=
  closedBallSeriesDist (unitBallDenseSeq 𝒳)
    ⟨u.1, hyperrectSet_subset_closedBallSet_max 𝒳 α u.2⟩
    ⟨v.1, hyperrectSet_subset_closedBallSet_max 𝒳 α v.2⟩

private lemma continuous_hyperrectDist {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Continuous fun p : hyperrectSet 𝒳 α × hyperrectSet 𝒳 α ↦ hyperrectDist 𝒳 α p.1 p.2 :=
  (continuous_closedBallSeriesDist (unitBallDenseSeq 𝒳)).comp
    ((continuous_subtype_val.subtype_mk _).prodMap (continuous_subtype_val.subtype_mk _))

private lemma hyperrectDist_eq_zero_iff {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    {u v : hyperrectSet 𝒳 α} : hyperrectDist 𝒳 α u v = 0 ↔ u = v := by
  constructor
  · intro h0
    apply Subtype.ext
    refine WeakDual.ext_of_denseRange_unitBall (denseRange_unitBallDenseSeq 𝒳) fun n ↦ ?_
    by_contra hne
    have hsum : Summable fun m : ℕ ↦ (2 : ℝ)⁻¹ ^ (m + 1) *
        |u.1 (unitBallDenseSeq 𝒳 m) - v.1 (unitBallDenseSeq 𝒳 m)| := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
        (summable_half_pow_mul (2 * Real.exp (max α 0)))
      rw [one_div, mul_comm (2 * Real.exp (max α 0))]
      refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
      linarith [hyperrectSet_eval_unitBall_abs_le u (unitBallDenseSeq 𝒳 m),
        hyperrectSet_eval_unitBall_abs_le v (unitBallDenseSeq 𝒳 m)]
    have hpos : 0 < (2 : ℝ)⁻¹ ^ (n + 1) *
        |u.1 (unitBallDenseSeq 𝒳 n) - v.1 (unitBallDenseSeq 𝒳 n)| :=
      mul_pos (by positivity) (abs_pos.mpr (sub_ne_zero.mpr hne))
    have hle : (2 : ℝ)⁻¹ ^ (n + 1) *
        |u.1 (unitBallDenseSeq 𝒳 n) - v.1 (unitBallDenseSeq 𝒳 n)| ≤ hyperrectDist 𝒳 α u v :=
      hsum.le_tsum n fun _ _ ↦ by positivity
    linarith
  · rintro rfl; exact (tsum_congr fun _ ↦ by simp).trans tsum_zero

private noncomputable def hyperrectMid {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (p : hyperrectSet 𝒳 α × hyperrectSet 𝒳 α) : hyperrectSet 𝒳 α :=
  ⟨(1 / 2 : ℝ) • p.1.1 + (1 / 2 : ℝ) • p.2.1,
    convex_hyperrectSet 𝒳 α p.1.2 p.2.2 (by norm_num) (by norm_num) (by norm_num)⟩

private lemma continuous_hyperrectMid {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ) :
    Continuous (hyperrectMid 𝒳 α) :=
  ((continuous_const_smul (1 / 2 : ℝ)).comp continuous_subtype_val |>.comp continuous_fst |>.add
    ((continuous_const_smul (1 / 2 : ℝ)).comp continuous_subtype_val |>.comp
      continuous_snd)).subtype_mk _

private lemma choquetOptSet_ae_extremal {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) {μ : ProbabilityMeasure (hyperrectSet 𝒳 α)}
    (hμ : μ ∈ choquetOptSet 𝒳 α b) :
    (μ : Measure (hyperrectSet 𝒳 α))
      (((Subtype.val : hyperrectSet 𝒳 α → _) ⁻¹' extremalSet 𝒳 α)ᶜ) = 0 := by
  classical
  let K := hyperrectSet 𝒳 α
  let _ := compactSpace_hyperrectSet 𝒳 α
  let _ := secondCountableTopology_hyperrectSet 𝒳 α
  let _ := polishSpace_hyperrectSet 𝒳 α
  let _ : BorelSpace K := Subtype.borelSpace _
  by_contra hne0
  let D : ℕ → Set K := fun n ↦
    hyperrectMid 𝒳 α '' { p : K × K | 1 / ((n : ℝ) + 1) ≤ hyperrectDist 𝒳 α p.1 p.2 }
  have hD_closed : ∀ n : ℕ, IsClosed (D n) := fun n ↦
    ((isClosed_Ici.preimage (continuous_hyperrectDist 𝒳 α)).isCompact.image
      (continuous_hyperrectMid 𝒳 α)).isClosed
  have hcompl_sub : ((Subtype.val : K → _) ⁻¹' extremalSet 𝒳 α)ᶜ ⊆ ⋃ n : ℕ, D n := by
    intro r hr
    have hr_not_ext : r.1 ∉ (hyperrectSet 𝒳 α).extremePoints ℝ := by
      rw [extremePoints_hyperrectSet 𝒳 α]; exact hr
    have hnot : ¬ (r.1 ∈ hyperrectSet 𝒳 α ∧ ∀ x₁ ∈ hyperrectSet 𝒳 α, ∀ x₂ ∈ hyperrectSet 𝒳 α,
        r.1 ∈ openSegment ℝ x₁ x₂ → x₁ = r.1 ∧ x₂ = r.1) := by
      simpa [mem_extremePoints] using hr_not_ext
    push Not at hnot
    obtain ⟨x, hx, y, hy, ⟨a, b', ha, hb', hab, hmix⟩, hne_pair⟩ := hnot r.2
    have hxy : x ≠ y := fun heq ↦ by
      subst heq
      have hrx : x = r.1 := by
        calc x = (a + b') • x := by rw [hab, one_smul]
          _ = r.1 := by rw [add_smul]; exact hmix
      exact hne_pair hrx hrx
    let δ : ℝ := min a b' / 2
    have hδ_pos : 0 < δ := by positivity
    have hmin_a : min a b' ≤ a := min_le_left a b'
    have hmin_b : min a b' ≤ b' := min_le_right a b'
    let u₁ := (a - δ) • x + (b' + δ) • y
    let v₁ := (a + δ) • x + (b' - δ) • y
    let u : K := ⟨u₁, convex_hyperrectSet 𝒳 α hx hy (by dsimp [δ]; linarith) (by linarith)
      (by linarith)⟩
    let v : K := ⟨v₁, convex_hyperrectSet 𝒳 α hx hy (by linarith) (by dsimp [δ]; linarith)
      (by linarith)⟩
    have huv_ne : u ≠ v := fun heq ↦ by
      have hdiff : (2 * δ) • (y - x) = 0 := by
        have hsub : u₁ - v₁ = 0 := sub_eq_zero.mpr (congrArg Subtype.val heq)
        calc (2 * δ) • (y - x) = u₁ - v₁ := by dsimp only [u₁, v₁]; module
          _ = 0 := hsub
      rcases smul_eq_zero.mp hdiff with h2δ | hyx
      · linarith
      · exact hxy (sub_eq_zero.mp hyx).symm
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_of_le_of_ne (closedBallSeriesDist_nonneg _ _ _)
      (fun h0 ↦ huv_ne (hyperrectDist_eq_zero_iff.mp h0.symm)))
    refine Set.mem_iUnion.mpr ⟨n, (u, v), hn.le, Subtype.ext ?_⟩
    change (1 / 2 : ℝ) • u₁ + (1 / 2 : ℝ) • v₁ = r.1
    calc (1 / 2 : ℝ) • ((a - δ) • x + (b' + δ) • y) + (1 / 2 : ℝ) • ((a + δ) • x + (b' - δ) • y)
        = a • x + b' • y := by module
      _ = r.1 := hmix
  have hex_n : ∃ n : ℕ, (μ : Measure K) (D n) ≠ 0 := by
    by_contra hall; push Not at hall
    exact hne0 (measure_mono_null hcompl_sub (measure_iUnion_null hall))
  obtain ⟨n, hn_ne⟩ := hex_n
  let Ψ : K → Set (K × K) := fun r ↦ if r ∈ D n then
    { p : K × K | 1 / ((n : ℝ) + 1) ≤ hyperrectDist 𝒳 α p.1 p.2 ∧ hyperrectMid 𝒳 α p = r }
    else {(r, r)}
  have hΨ_ne : ∀ r : K, (Ψ r).Nonempty := fun r ↦ by
    dsimp only [Ψ]; split_ifs with hr
    · obtain ⟨p, hp1, hp2⟩ := hr; exact ⟨p, hp1, hp2⟩
    · exact ⟨(r, r), rfl⟩
  have hΨ_closed : ∀ r : K, IsClosed (Ψ r) := fun r ↦ by
    dsimp only [Ψ]; split_ifs
    · exact (isClosed_Ici.preimage (continuous_hyperrectDist 𝒳 α)).inter
        (isClosed_singleton.preimage (continuous_hyperrectMid 𝒳 α))
    · exact isClosed_singleton
  have hΨ_meas : IsEffrosMeasurable Ψ := by
    rw [isEffrosMeasurable_iff]
    intro U hU
    obtain ⟨F, hF_closed, hU_eq⟩ := isOpen_eq_iUnion_isClosed_countable hU
    have hpre : SetValuedMap.preimage Ψ U =
        (⋃ m : ℕ, hyperrectMid 𝒳 α ''
          (F m ∩ { p : K × K | 1 / ((n : ℝ) + 1) ≤ hyperrectDist 𝒳 α p.1 p.2 })) ∪
          ((D n)ᶜ ∩ { r : K | (r, r) ∈ U }) := by
      ext r; rw [SetValuedMap.mem_preimage_iff]
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_image, Set.mem_inter_iff,
        Set.mem_compl_iff, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨p, hpΨ, hpU⟩
        by_cases hrD : r ∈ D n
        · simp only [Ψ, hrD, ↓reduceIte] at hpΨ
          rw [hU_eq] at hpU; obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hpU
          exact Or.inl ⟨m, p, ⟨hm, hpΨ.1⟩, hpΨ.2⟩
        · simp only [Ψ, hrD, ↓reduceIte] at hpΨ
          rw [Set.mem_singleton_iff.mp hpΨ] at hpU; exact Or.inr ⟨hrD, hpU⟩
      · rintro (⟨m, p, ⟨hpF, hpd⟩, rfl⟩ | ⟨hrD, hrU⟩)
        · have hmD : hyperrectMid 𝒳 α p ∈ D n := ⟨p, hpd, rfl⟩
          refine ⟨p, ?_, hU_eq ▸ Set.mem_iUnion.mpr ⟨m, hpF⟩⟩
          simp only [Ψ, hmD, ↓reduceIte]; exact ⟨hpd, rfl⟩
        · exact ⟨(r, r), by simp [Ψ, hrD], hrU⟩
    rw [hpre]
    refine (MeasurableSet.iUnion fun m ↦ ((hF_closed m).inter
      (isClosed_Ici.preimage (continuous_hyperrectDist 𝒳 α))).isCompact.image
        (continuous_hyperrectMid 𝒳 α) |>.isClosed.measurableSet).union
      ((hD_closed n).measurableSet.compl.inter
        ((hU.preimage (continuous_id.prodMk continuous_id)).measurableSet))
  let σ : K → K × K := MeasureTheory.measurableSelection hΨ_ne hΨ_closed hΨ_meas
  have hσ_meas : Measurable σ :=
    MeasureTheory.measurable_measurableSelection hΨ_ne hΨ_closed hΨ_meas
  have hσ_mem : ∀ r : K, σ r ∈ Ψ r :=
    MeasureTheory.measurableSelection_mem hΨ_ne hΨ_closed hΨ_meas
  have hσ_mid : ∀ r : K, hyperrectMid 𝒳 α (σ r) = r := fun r ↦ by
    have hmem := hσ_mem r; dsimp only [Ψ] at hmem; split_ifs at hmem
    · exact hmem.2
    · rw [Set.mem_singleton_iff.mp hmem]; ext φ
      change (1 / 2 : ℝ) * r.1 φ + (1 / 2 : ℝ) * r.1 φ = r.1 φ; ring
  have hσ1 : Measurable fun r : K ↦ (σ r).1 := measurable_fst.comp hσ_meas
  have hσ2 : Measurable fun r : K ↦ (σ r).2 := measurable_snd.comp hσ_meas
  let μ₁ : Measure K := (μ : Measure K).map (fun r ↦ (σ r).1)
  let μ₂ : Measure K := (μ : Measure K).map (fun r ↦ (σ r).2)
  have hμ1_prob : IsProbabilityMeasure μ₁ :=
    ⟨by rw [Measure.map_apply hσ1 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hμ2_prob : IsProbabilityMeasure μ₂ :=
    ⟨by rw [Measure.map_apply hσ2 MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  let ν_meas : Measure K := (1 / 2 : ℝ≥0∞) • (μ₁ + μ₂)
  have hν_prob : IsProbabilityMeasure ν_meas := ⟨by
    simp only [ν_meas, smul_apply, add_apply, measure_univ, smul_eq_mul]
    rw [one_add_one_eq_two, one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]⟩
  let ν : ProbabilityMeasure K := ⟨ν_meas, hν_prob⟩
  have hint_avg : ∀ (f : K → ℝ), Continuous f → ∫ r : K, f r ∂ν_meas =
      ∫ r : K, ((1 / 2 : ℝ) * f (σ r).1 + (1 / 2 : ℝ) * f (σ r).2) ∂(μ : Measure K) := by
    intro f hf_cont
    obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).bddAbove_image
      hf_cont.norm.continuousOn
    have hfi : ∀ (ρ : Measure K) [IsFiniteMeasure ρ], Integrable f ρ := fun ρ _ ↦
      hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hiμ1 : Integrable (fun r : K ↦ f (σ r).1) (μ : Measure K) :=
      Integrable.of_bound (hf_cont.measurable.comp hσ1).aestronglyMeasurable M
        (.of_forall fun r ↦ hM ⟨(σ r).1, Set.mem_univ _, rfl⟩)
    have hiμ2 : Integrable (fun r : K ↦ f (σ r).2) (μ : Measure K) :=
      Integrable.of_bound (hf_cont.measurable.comp hσ2).aestronglyMeasurable M
        (.of_forall fun r ↦ hM ⟨(σ r).2, Set.mem_univ _, rfl⟩)
    change ∫ r : K, f r ∂((1 / 2 : ℝ≥0∞) • (μ₁ + μ₂)) = _
    rw [integral_smul_measure, integral_add_measure (hfi μ₁) (hfi μ₂),
      integral_map hσ1.aemeasurable hf_cont.aestronglyMeasurable,
      integral_map hσ2.aemeasurable hf_cont.aestronglyMeasurable,
      show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num, smul_eq_mul, mul_add,
      ← integral_const_mul, ← integral_const_mul, ← integral_add (hiμ1.const_mul _)
      (hiμ2.const_mul _)]
  have hbar_ν : hyperrectBarycenter 𝒳 α ν = b := by
    rw [← hμ.1]; ext φ; rw [hyperrectBarycenter_apply, hyperrectBarycenter_apply]
    change ∫ r : K, r.1 φ ∂ν_meas = _
    rw [hint_avg (fun r : K ↦ r.1 φ) ((WeakDual.eval_continuous φ).comp continuous_subtype_val)]
    exact integral_congr_ae (.of_forall fun r ↦ by
      simpa [hyperrectMid] using congrArg (fun x : K ↦ x.1 φ) (hσ_mid r))
  let hfn := strictConvexWeakStarFn 𝒳 α
  have hh_cont : Continuous hfn := continuous_strictConvexWeakStarFn 𝒳 α
  obtain ⟨Mh, hMh⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).bddAbove_image
    hh_cont.norm.continuousOn
  have hi_avg : Integrable (fun r : K ↦ (1 / 2 : ℝ) * hfn (σ r).1 + (1 / 2 : ℝ) * hfn (σ r).2)
      (μ : Measure K) :=
    (Integrable.of_bound (hh_cont.measurable.comp hσ1).aestronglyMeasurable Mh
      (.of_forall fun r ↦ hMh ⟨(σ r).1, Set.mem_univ _, rfl⟩) |>.const_mul _).add
      (Integrable.of_bound (hh_cont.measurable.comp hσ2).aestronglyMeasurable Mh
        (.of_forall fun r ↦ hMh ⟨(σ r).2, Set.mem_univ _, rfl⟩) |>.const_mul _)
  have hi_h : Integrable hfn (μ : Measure K) :=
    hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hdiff_nn : ∀ r : K, 0 ≤ (1 / 2 : ℝ) * hfn (σ r).1 + (1 / 2 : ℝ) * hfn (σ r).2 - hfn r :=
    fun r ↦ by
      have hle := strictConvexWeakStarFn_midpoint_le (σ r).1 (σ r).2
      change strictConvexWeakStarFn 𝒳 α (hyperrectMid 𝒳 α (σ r)) ≤ _ at hle
      rw [hσ_mid r] at hle; linarith
  have hdiff_pos_on : D n ⊆ Function.support fun r : K ↦
      (1 / 2 : ℝ) * hfn (σ r).1 + (1 / 2 : ℝ) * hfn (σ r).2 - hfn r := fun r hrD ↦ by
    have hmem := hσ_mem r; simp only [Ψ, hrD, ↓reduceIte] at hmem
    have hne_pair : (σ r).1 ≠ (σ r).2 := fun heq ↦ by
      have h0 := hyperrectDist_eq_zero_iff.mpr heq
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith [hmem.1]
    have hlt := strictConvexWeakStarFn_midpoint_lt hne_pair
    change strictConvexWeakStarFn 𝒳 α (hyperrectMid 𝒳 α (σ r)) < _ at hlt
    rw [hσ_mid r] at hlt; exact ne_of_gt (sub_pos.mpr hlt)
  have hpos_int : 0 < ∫ r : K,
      ((1 / 2 : ℝ) * hfn (σ r).1 + (1 / 2 : ℝ) * hfn (σ r).2 - hfn r) ∂(μ : Measure K) := by
    rw [integral_pos_iff_support_of_nonneg_ae (.of_forall hdiff_nn) (hi_avg.sub hi_h)]
    exact lt_of_lt_of_le (pos_iff_ne_zero.mpr hn_ne) (measure_mono hdiff_pos_on)
  rw [integral_sub hi_avg hi_h, ← hint_avg hfn hh_cont] at hpos_int
  have hS_comp : IsCompact (hyperrectBarycenter 𝒳 α ⁻¹' {b}) :=
    (isClosed_singleton.preimage (continuous_hyperrectBarycenter 𝒳 α)).isCompact
  have hle_sup := le_csSup (hS_comp.bddAbove_image
    (continuous_strictConvexIntegral 𝒳 α).continuousOn) ⟨ν, hbar_ν, rfl⟩
  have h_eq : ∫ r : K, hfn r ∂(μ : Measure K) =
      sSup ((fun ρ : ProbabilityMeasure K ↦ ∫ r : K, hfn r ∂(ρ : Measure K)) ''
        (hyperrectBarycenter 𝒳 α ⁻¹' {b})) := hμ.2
  have hν_coe : (ν : Measure K) = ν_meas := rfl
  rw [← hν_coe] at hpos_int; linarith

/-- The measure `choquetSelector 𝒳 α b` is concentrated on `extremalSet 𝒳 α`. -/
theorem choquetSelector_ae_extremal {d : ℕ} (𝒳 : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (b : hyperrectSet 𝒳 α) :
    ((choquetSelector 𝒳 α b : ProbabilityMeasure (hyperrectSet 𝒳 α)) :
      Measure (hyperrectSet 𝒳 α))
        (((Subtype.val : hyperrectSet 𝒳 α → _) ⁻¹' extremalSet 𝒳 α)ᶜ) = 0 :=
  choquetOptSet_ae_extremal 𝒳 α b (choquetSelector_mem_optSet 𝒳 α b)

/-- **Lemma 11 (`L2890–3001`)**: given a jointly measurable density `q` bounded in
`[exp (-α), exp α]` satisfying the a.e. `α`-LDP ratio bounds, `underlineQ 𝒳 q` is measurable
in `[exp (-α), exp α]` and there exists a Markov kernel `μ_k : Kernel 𝒵 (closedBallSet 𝒳 α)`
concentrated on `extremalSet 𝒳 α` such that
`q x z = (∫ r, evalOp 𝒳 r.1 x ∂(μ_k z)) * underlineQ 𝒳 q z` for `domainMeasure 𝒳`-a.e. `x`
and every `z : 𝒵`. -/
theorem exists_choquet_kernel_of_density {d : ℕ} {𝒵 : Type*}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace 𝒵]
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {α : ℝ} (hα : 0 ≤ α) {q : EuclideanSpace ℝ (Fin d) → 𝒵 → ℝ}
    (hq_meas : Measurable (Function.uncurry q))
    (hq_bd : ∀ x z, Real.exp (-α) ≤ q x z ∧ q x z ≤ Real.exp α)
    (hq_ae : ∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ x' ∂(domainMeasure 𝒳),
      Real.exp (-α) * q x' z ≤ q x z ∧ q x z ≤ Real.exp α * q x' z) :
    ∃ μ_k : Kernel 𝒵 (closedBallSet 𝒳 α),
      IsMarkovKernel μ_k ∧
      (∀ z : 𝒵, μ_k z { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0) ∧
      Measurable (underlineQ 𝒳 q) ∧
      (∀ z : 𝒵, Real.exp (-α) ≤ underlineQ 𝒳 q z ∧ underlineQ 𝒳 q z ≤ Real.exp α) ∧
      (∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳),
        q x z = (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) * underlineQ 𝒳 q z) := by
  have h𝒳 : MeasurableSet 𝒳 := h𝒳_open.measurableSet
  have h𝒳_pos : domainMeasure 𝒳 ≠ 0 := domainMeasure_ne_zero_of_isOpen_nonempty h𝒳_open h𝒳_ne
  have hne_ae : (ae (domainMeasure 𝒳)).NeBot := ae_neBot.mpr h𝒳_pos
  let c : 𝒵 → ℝ := underlineQ 𝒳 q
  have hc_eq : ∀ z : 𝒵, c z = sSup { r : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), r ≤ q x z } := fun z ↦ by
    dsimp only [c]; rw [underlineQ_def]
  have hc_bdd : ∀ z : 𝒵, BddAbove { r : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), r ≤ q x z } := fun z ↦
    ⟨Real.exp α, fun r hr ↦ by
      have hr' : ∀ᵐ x ∂(domainMeasure 𝒳), r ≤ q x z := hr
      obtain ⟨x, hx⟩ := hr'.exists; exact hx.trans (hq_bd x z).2⟩
  have hc_lo_mem : ∀ z : 𝒵, Real.exp (-α) ∈ { r : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), r ≤ q x z } :=
    fun z ↦ show ∀ᵐ x ∂(domainMeasure 𝒳), Real.exp (-α) ≤ q x z from
      .of_forall fun x ↦ (hq_bd x z).1
  have hc_mem : ∀ z : 𝒵, Real.exp (-α) ≤ c z ∧ c z ≤ Real.exp α := fun z ↦ by
    rw [hc_eq z]
    exact ⟨le_csSup (hc_bdd z) (hc_lo_mem z),
      csSup_le ⟨Real.exp (-α), hc_lo_mem z⟩ fun r hr ↦ by
        have hr' : ∀ᵐ x ∂(domainMeasure 𝒳), r ≤ q x z := hr
        obtain ⟨x, hx⟩ := hr'.exists; exact hx.trans (hq_bd x z).2⟩
  have hc_meas : Measurable c := by
    refine measurable_of_Ici fun a ↦ ?_
    have heq : c ⁻¹' Set.Ici a =
        ⋂ q' : { r : ℚ // (r : ℝ) < a },
          { z : 𝒵 | domainMeasure 𝒳 { x | q x z < (q'.1 : ℝ) } = 0 } := by
      ext z
      simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_iInter, Set.mem_ofPred_eq, Subtype.forall,
        hc_eq z]
      refine ⟨fun haz r hra ↦ ?_, fun hall ↦ ?_⟩
      · obtain ⟨r₀, hr₀, hlt⟩ := exists_lt_of_lt_csSup ⟨Real.exp (-α), hc_lo_mem z⟩
          (lt_of_lt_of_le hra haz)
        have hr₀' : ∀ᵐ x ∂(domainMeasure 𝒳), r₀ ≤ q x z := hr₀
        simpa [ae_iff] using hr₀'.mono fun _ hx ↦ not_lt.mpr (hlt.le.trans hx)
      · by_contra hlt; push Not at hlt
        obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt
        have hae : ∀ᵐ x ∂(domainMeasure 𝒳), (r : ℝ) ≤ q x z :=
          (ae_iff.mpr (by simpa using hall r hr2)).mono fun _ hx ↦ not_lt.mp hx
        linarith [le_csSup (hc_bdd z) hae]
    rw [heq]
    refine MeasurableSet.iInter fun q' ↦ ?_
    let E : Set (EuclideanSpace ℝ (Fin d) × 𝒵) := { p | q p.1 p.2 < (q'.1 : ℝ) }
    have hE_meas : MeasurableSet E := measurableSet_lt hq_meas measurable_const
    have hφ_eq : (fun z : 𝒵 ↦ domainMeasure 𝒳 { x | q x z < (q'.1 : ℝ) }) =
        fun z ↦ ∫⁻ x, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z) ∂(domainMeasure 𝒳) := by
      ext z
      have hm_sl : MeasurableSet { x | q x z < (q'.1 : ℝ) } :=
        measurableSet_lt (hq_meas.comp (measurable_id.prodMk measurable_const)) measurable_const
      have hpre : (fun x ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (x, z)) =
          { x | q x z < (q'.1 : ℝ) }.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
        ext x; by_cases hx : q x z < (q'.1 : ℝ) <;> simp [Set.indicator, E, hx]
      rw [hpre, lintegral_indicator hm_sl, setLIntegral_one]
    have hφ_meas : Measurable fun z : 𝒵 ↦ domainMeasure 𝒳 { x | q x z < (q'.1 : ℝ) } := by
      rw [hφ_eq]; exact (measurable_const.indicator hE_meas).lintegral_prod_left'
    exact hφ_meas (measurableSet_singleton 0)
  have hc_ae_le : ∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳), c z ≤ q x z := fun z ↦ by
    have hstep : ∀ n : ℕ, ∀ᵐ x ∂(domainMeasure 𝒳), c z - 1 / ((n : ℝ) + 1) ≤ q x z := fun n ↦ by
      have hlt_c : c z - 1 / ((n : ℝ) + 1) <
          sSup { r : ℝ | ∀ᵐ x ∂(domainMeasure 𝒳), r ≤ q x z } := by
        rw [← hc_eq z]; exact sub_lt_self (c z) (by positivity)
      obtain ⟨r, hr_mem, hlt⟩ := exists_lt_of_lt_csSup ⟨Real.exp (-α), hc_lo_mem z⟩ hlt_c
      exact hr_mem.mono fun _ hx ↦ hlt.le.trans hx
    filter_upwards [ae_all_iff.mpr hstep] with x hx
    by_contra hlt; push Not at hlt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt)
    linarith [hx n]
  have hc_ae_up : ∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳), q x z ≤ Real.exp α * c z := fun z ↦ by
    filter_upwards [hq_ae z] with x hx
    have hmem : Real.exp (-α) * q x z ∈ { r : ℝ | ∀ᵐ x' ∂(domainMeasure 𝒳), r ≤ q x' z } :=
      hx.mono fun _ hx' ↦ exp_neg_mul_le_of_le_exp_mul hx'.2
    have hle := le_csSup (hc_bdd z) hmem; rw [← hc_eq z] at hle
    have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos α).le
    rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
  let u : 𝒵 → EuclideanSpace ℝ (Fin d) → ℝ := fun z x ↦ q x z / c z
  have hu_meas : Measurable (Function.uncurry u) :=
    (hq_meas.comp measurable_swap).div (hc_meas.comp measurable_fst)
  have hu_bd : ∀ z : 𝒵, ∀ᵐ x ∂(domainMeasure 𝒳), 1 ≤ u z x ∧ u z x ≤ Real.exp α := fun z ↦ by
    have hcz : 0 < c z := lt_of_lt_of_le (Real.exp_pos (-α)) (hc_mem z).1
    filter_upwards [hc_ae_le z, hc_ae_up z] with x hlo hhi
    exact ⟨(one_le_div hcz).mpr hlo, (div_le_iff₀ hcz).mpr hhi⟩
  have hu_memLp : ∀ z : 𝒵, MemLp (u z) ∞ (domainMeasure 𝒳) := fun z ↦
    memLp_top_of_bound (hu_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Real.exp α) ((hu_bd z).mono fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [hx.1])]; exact hx.2)
  let v : 𝒵 → WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)) :=
    fun z ↦ toLpWeakDual 𝒳 (hu_memLp z).toLp
  have hv_mem : ∀ z : 𝒵, v z ∈ hyperrectSet 𝒳 α := fun z ↦ by
    rw [mem_hyperrectSet_iff]
    filter_upwards [hu_bd z, (hu_memLp z).coeFn_toLp] with x hbx hcoe
    rwa [ofLpWeakDual_toLpWeakDual, hcoe]
  let v_sub : 𝒵 → hyperrectSet 𝒳 α := fun z ↦ ⟨v z, hv_mem z⟩
  have hv_meas : Measurable v := by
    let _ : SeparableSpace (Lp ℝ 1 (domainMeasure 𝒳)) := separableSpace_lp_domainMeasure 𝒳
    rw [measurable_iff_isWeakStarScalarlyMeasurable]
    intro φ
    have hF_sm : StronglyMeasurable (Function.uncurry fun z : 𝒵 ↦ fun x ↦ u z x * φ x) :=
      hu_meas.stronglyMeasurable.mul ((Lp.stronglyMeasurable φ).comp_measurable measurable_snd)
    have h_int_sm := hF_sm.integral_prod_right (ν := domainMeasure 𝒳)
    have heq : (fun z : 𝒵 ↦ v z φ) = fun z : 𝒵 ↦ ∫ x, u z x * φ x ∂(domainMeasure 𝒳) := by
      ext z; rw [weakDual_apply_eq_integral]
      exact integral_congr_ae ((hu_memLp z).coeFn_toLp.mono fun x hx ↦ by
        dsimp only [v]; rw [ofLpWeakDual_toLpWeakDual, hx])
    rw [heq]; exact h_int_sm.measurable
  let ιKB : hyperrectSet 𝒳 α → closedBallSet 𝒳 α :=
    fun r ↦ ⟨r.1, hyperrectSet_subset_closedBallSet 𝒳 hα r.2⟩
  have hιKB_meas : Measurable ιKB := (continuous_subtype_val.subtype_mk _).measurable
  let sel : 𝒵 → ProbabilityMeasure (hyperrectSet 𝒳 α) := fun z ↦ choquetSelector 𝒳 α (v_sub z)
  have hsel_meas : Measurable sel := (measurable_choquetSelector 𝒳 α).comp hv_meas.subtype_mk
  let μ_k : Kernel 𝒵 (closedBallSet 𝒳 α) :=
    ⟨fun z ↦ ((sel z : ProbabilityMeasure (hyperrectSet 𝒳 α)) :
        Measure (hyperrectSet 𝒳 α)).map ιKB,
      Measure.measurable_of_measurable_coe _ fun A hA ↦ by
        simp_rw [Measure.map_apply hιKB_meas hA]
        exact (ProbabilityMeasure.measurable_iff_forall_measurableSet_apply.mp hsel_meas)
          (ιKB ⁻¹' A) (hιKB_meas hA)⟩
  have hμk_markov : IsMarkovKernel μ_k := ⟨fun z ↦
    ⟨by change (((sel z : ProbabilityMeasure _ ) : Measure _).map ιKB) Set.univ = 1
        rw [Measure.map_apply hιKB_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩⟩
  refine ⟨μ_k, hμk_markov, fun z ↦ ?_, hc_meas, hc_mem, fun z ↦ ?_⟩
  · have hmeas_bad : MeasurableSet { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } :=
      (measurableSet_extremalSet 𝒳 α).compl.preimage continuous_subtype_val.measurable
    change (((sel z : ProbabilityMeasure _ ) : Measure _).map ιKB)
      { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0
    rw [Measure.map_apply hιKB_meas hmeas_bad]
    exact choquetSelector_ae_extremal 𝒳 α (v_sub z)
  · have hb_gel : gelfandIntegral (μ_k z) (fun r : closedBallSet 𝒳 α ↦ r.1) = v z := by
      have hsc := isWeakStarScalarlyIntegrable_of_closedBallSet (μ_k z) measurable_id
      apply WeakDual.ext; intro φ
      change (gelfandIntegral (μ_k z) fun ω ↦ (id ω).1) φ = v z φ
      rw [gelfandIntegral_apply hsc φ]
      change ∫ r : closedBallSet 𝒳 α, r.1 φ ∂(((sel z : ProbabilityMeasure _) :
          Measure (hyperrectSet 𝒳 α)).map ιKB) = v z φ
      rw [integral_map (f := fun r : closedBallSet 𝒳 α ↦ r.1 φ) hιKB_meas.aemeasurable
        ((WeakDual.eval_continuous φ).comp continuous_subtype_val).aestronglyMeasurable]
      have hbar := congrArg (fun w ↦ w φ) (barycenter_choquetSelector 𝒳 α (v_sub z))
      have hsc_sub := isWeakStarScalarlyIntegrable_hyperrectSet
        ((sel z : ProbabilityMeasure (hyperrectSet 𝒳 α)) : Measure (hyperrectSet 𝒳 α))
      rwa [gelfandIntegral_apply hsc_sub φ] at hbar
    have hge := evalOp_gelfandIntegral_ae_eq h𝒳 (μ_k z) (by simp)
    rw [hb_gel] at hge
    filter_upwards [hge, (hu_memLp z).coeFn_toLp] with x ⟨h1, h2⟩ hcoe
    have hcz : 0 < c z := lt_of_lt_of_le (Real.exp_pos (-α)) (hc_mem z).1
    have hvx : ofLpWeakDual 𝒳 (v z) x = u z x := by
      dsimp only [v]; rw [ofLpWeakDual_toLpWeakDual, hcoe]
    rw [← h2, ← h1, hvx]; exact (div_mul_cancel₀ (q x z) hcz.ne').symm

end BorelChoquetSelector

/-! ### 4. Continuous Factorization for General Standard Borel / Polish `𝒵` (Prop. 1) -/

section PolishFactorization

private lemma integrable_evalOp_closedBall {d : ℕ} {𝒳 : Set (EuclideanSpace ℝ (Fin d))}
    (h𝒳 : MeasurableSet 𝒳) {α : ℝ}
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    (ν : Measure (closedBallSet 𝒳 α)) [IsFiniteMeasure ν]
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x) ν :=
  Integrable.of_bound ((measurable_evalOp h𝒳 α).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (Real.exp α)
    (.of_forall fun r ↦ by rw [Real.norm_eq_abs]; exact abs_evalOp_le_exp r.2 x)

/-- **Proposition 1 (`prop : factor ctn`, `L1097–1113`, `L3002–3197`)**:
every `α`-LDP Markov kernel `Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵` from a nonempty open
subset `𝒳 ⊆ ℝ^d` into a standard Borel space `𝒵` (in particular, any locally compact Polish
space equipped with its Borel `σ`-algebra) factorizes through an extremal continuous mechanism
`extremalContKernel 𝒳 α μ` and a Markov post-processing kernel `κ₂ : Kernel (closedBallSet 𝒳 α) 𝒵`,
where `μ` is a finite Borel measure on `closedBallSet 𝒳 α` concentrated on `extremalSet 𝒳 α`
satisfying `extremalContNormalized 𝒳 α μ` and `exp (-α) ≤ μ.real Set.univ ≤ 1`. -/
theorem continuous_factorization_kernel {d : ℕ} {𝒵 : Type*}
    {𝒳 : Set (EuclideanSpace ℝ (Fin d))} (h𝒳_open : IsOpen 𝒳) (h𝒳_ne : 𝒳.Nonempty)
    [MeasurableSpace 𝒵] [StandardBorelSpace 𝒵]
    [MeasurableSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    [BorelSpace (WeakDual ℝ (Lp ℝ 1 (domainMeasure 𝒳)))]
    {Q : Kernel (EuclideanSpace ℝ (Fin d)) 𝒵} {α : ℝ}
    (hQ : IsAlphaLDPKernel 𝒳 Q α) :
    ∃ (μ : Measure (closedBallSet 𝒳 α)) (κ₂ : Kernel (closedBallSet 𝒳 α) 𝒵),
      IsFiniteMeasure μ ∧
      IsMarkovKernel κ₂ ∧
      μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 ∧
      extremalContNormalized 𝒳 α μ ∧
      Real.exp (-α) ≤ μ.real Set.univ ∧ μ.real Set.univ ≤ 1 ∧
      (∀ᵐ x ∂(domainMeasure 𝒳), (κ₂ ∘ₖ extremalContKernel 𝒳 α μ) x = Q x) ∧
      (∀ P₀ : Measure (EuclideanSpace ℝ (Fin d)), P₀ ≪ domainMeasure 𝒳 →
        Q ∘ₘ P₀ = κ₂ ∘ₘ (extremalContKernel 𝒳 α μ ∘ₘ P₀)) := by
  have h𝒳 : MeasurableSet 𝒳 := h𝒳_open.measurableSet
  have hα : 0 ≤ α := hQ.nonneg_alpha h𝒳_ne
  have : IsMarkovKernel Q := hQ.1
  have h𝒵_ne : Nonempty 𝒵 := by
    obtain ⟨x₀, _⟩ := h𝒳_ne
    by_contra hemp
    have : IsEmpty 𝒵 := not_nonempty_iff.mp hemp
    have h0 : Q x₀ Set.univ = 0 := by simp [Set.univ_eq_empty_iff.mpr inferInstance]
    rw [measure_univ] at h0; exact one_ne_zero h0
  obtain ⟨ϑ, q, hϑ_prob, hq_meas, hq_bd, hq_dens, _, hq_ae_dom⟩ :=
    exists_jointlyMeasurable_density_of_isAlphaLDPKernel h𝒳 h𝒳_ne hQ
  obtain ⟨μ_k, hμk_markov, hμk_ext, hc_meas, hc_mem, hq_rep⟩ :=
    exists_choquet_kernel_of_density h𝒳_open h𝒳_ne hα hq_meas hq_bd hq_ae_dom
  let c : 𝒵 → ℝ := underlineQ 𝒳 q
  let ϑ_c : Measure 𝒵 := ϑ.withDensity (fun z ↦ ENNReal.ofReal (c z))
  have hϑc_fin : IsFiniteMeasure ϑ_c := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hc_mem z).2).trans_lt (by simp)⟩
  let μ : Measure (closedBallSet 𝒳 α) := μ_k ∘ₘ ϑ_c
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.bind_apply MeasurableSet.univ μ_k.aemeasurable]
    simp_rw [measure_univ, lintegral_one]; exact hϑc_fin.measure_univ_lt_top⟩
  have hμ_ext : μ { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } = 0 := by
    have hmeas_bad : MeasurableSet { r : closedBallSet 𝒳 α | r.1 ∉ extremalSet 𝒳 α } :=
      (measurableSet_extremalSet 𝒳 α).compl.preimage continuous_subtype_val.measurable
    rw [Measure.bind_apply hmeas_bad μ_k.aemeasurable]; simp_rw [hμk_ext, lintegral_zero]
  have hμ_hyp : ∀ᵐ r ∂μ, r.1 ∈ hyperrectSet 𝒳 α :=
    (ae_iff.mpr hμ_ext).mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
  have hrep_prod : ∀ᵐ x ∂(domainMeasure 𝒳), ∀ᵐ z ∂ϑ,
      q x z = (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) * c z := by
    let η_pair : Kernel (EuclideanSpace ℝ (Fin d) × 𝒵) (closedBallSet 𝒳 α) :=
      Kernel.comap μ_k Prod.snd measurable_snd
    have hF_sm : StronglyMeasurable fun p : closedBallSet 𝒳 α × (EuclideanSpace ℝ (Fin d) × 𝒵) ↦
        evalOp 𝒳 p.1.1 p.2.1 :=
      (measurable_evalOp h𝒳 α).comp (measurable_fst.prodMk measurable_snd.fst) |>.stronglyMeasurable
    have hI_meas : Measurable fun p : EuclideanSpace ℝ (Fin d) × 𝒵 ↦
        ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 p.1 ∂(μ_k p.2) := by
      change Measurable fun p : EuclideanSpace ℝ (Fin d) × 𝒵 ↦
        ∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 p.1 ∂(η_pair p)
      exact (StronglyMeasurable.integral_kernel_prod_left hF_sm).measurable
    let T : Set (EuclideanSpace ℝ (Fin d) × 𝒵) :=
      { p | q p.1 p.2 ≠ (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 p.1 ∂(μ_k p.2)) * c p.2 }
    have hT_meas : MeasurableSet T :=
      (measurableSet_eq_fun hq_meas (hI_meas.mul (hc_meas.comp measurable_snd))).compl
    have hprod0 : (ϑ.prod (domainMeasure 𝒳)) (Prod.swap ⁻¹' T) = 0 := by
      rw [Measure.prod_apply (hT_meas.preimage measurable_swap)]
      exact lintegral_eq_zero_of_ae_eq_zero (.of_forall fun z ↦ ae_iff.mp (hq_rep z))
    have hsw : ((domainMeasure 𝒳).prod ϑ) T = (ϑ.prod (domainMeasure 𝒳)) (Prod.swap ⁻¹' T) := by
      rw [← Measure.prod_swap, Measure.map_apply measurable_swap hT_meas]
    exact Measure.ae_ae_of_ae_prod (ae_iff.mpr (hsw.trans hprod0))
  have hμ_norm : extremalContNormalized 𝒳 α μ := by
    rw [extremalContNormalized_iff]
    filter_upwards [ae_restrict_mem h𝒳, hrep_prod] with x hx𝒳 hx_rep
    have hbind := Measure.integral_bind (K := μ_k) (μ := ϑ_c) μ_k.aemeasurable
      (integrable_evalOp_closedBall h𝒳 μ x)
    have hwd_int : ∫ z : 𝒵, (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) ∂ϑ_c =
        ∫ z : 𝒵, c z * (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) ∂ϑ := by
      rw [integral_withDensity_eq_integral_toReal_smul hc_meas.ennreal_ofReal
        (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      simp_rw [smul_eq_mul]
      rw [ENNReal.toReal_ofReal (lt_of_lt_of_le (Real.exp_pos (-α)) (hc_mem z).1).le]
    have hq_int : ∫ z : 𝒵, q x z ∂ϑ = 1 := by
      have hint_q : Integrable (q x) ϑ := Integrable.of_bound
        (hq_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable (Real.exp α)
        (.of_forall fun z ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (lt_of_lt_of_le (Real.exp_pos (-α))
            (hq_bd x z).1).le]; exact (hq_bd x z).2)
      have hof : ENNReal.ofReal (∫ z : 𝒵, q x z ∂ϑ) = 1 := by
        rw [ofReal_integral_eq_lintegral_ofReal hint_q (.of_forall fun z ↦
            (lt_of_lt_of_le (Real.exp_pos (-α)) (hq_bd x z).1).le),
          ← Measure.restrict_univ (μ := ϑ), ← withDensity_apply _ MeasurableSet.univ,
          ← hq_dens x hx𝒳, measure_univ]
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z ↦
        (lt_of_lt_of_le (Real.exp_pos (-α)) (hq_bd x z).1).le) zero_le_one).mp
        (hof.trans ENNReal.ofReal_one.symm)
    rw [hbind, hwd_int]
    calc ∫ z : 𝒵, c z * (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) ∂ϑ
        = ∫ z : 𝒵, q x z ∂ϑ :=
          integral_congr_ae (hx_rep.mono fun z hz ↦ by dsimp only; rw [hz, mul_comm])
      _ = 1 := hq_int
  have hmass := mass_bounds_of_extremalContNormalized_isOpen h𝒳_open h𝒳_ne hμ_hyp hμ_norm
  have hμ_pos : 0 < μ.real Set.univ := lt_of_lt_of_le (Real.exp_pos (-α)) hmass.1
  let P_joint : Measure (closedBallSet 𝒳 α × 𝒵) := (ϑ_c ⊗ₘ μ_k).map Prod.swap
  have hP_fst : P_joint.map Prod.fst = μ := by
    ext A hA
    have hpre₁ : (Prod.fst : closedBallSet 𝒳 α × 𝒵 → _) ⁻¹' A = A ×ˢ (Set.univ : Set 𝒵) := by
      ext ⟨r, z⟩; simp
    have hpre₂ : Prod.swap ⁻¹' (A ×ˢ (Set.univ : Set 𝒵)) = Set.univ ×ˢ A := by
      ext ⟨z, r⟩; simp
    rw [Measure.map_apply measurable_fst hA, hpre₁, Measure.map_apply measurable_swap
      (hA.prod MeasurableSet.univ), hpre₂, Measure.compProd_apply_prod MeasurableSet.univ hA,
      Measure.bind_apply hA μ_k.aemeasurable, setLIntegral_univ]
  let κ₂ : Kernel (closedBallSet 𝒳 α) 𝒵 := ProbabilityTheory.condDistrib Prod.snd Prod.fst P_joint
  have hdisint : μ ⊗ₘ κ₂ = P_joint := by
    rw [← hP_fst, ProbabilityTheory.compProd_map_condDistrib measurable_fst.aemeasurable
      measurable_snd.aemeasurable]; exact Measure.map_id
  have hcomp_ae : ∀ᵐ x ∂(domainMeasure 𝒳), (κ₂ ∘ₖ extremalContKernel 𝒳 α μ) x = Q x := by
    filter_upwards [ae_restrict_mem h𝒳,
      ae_extremalContKernel_eq_withDensity_evalOp h𝒳 hμ_pos hμ_hyp hμ_norm,
      hrep_prod] with x hx𝒳 hx_ker hx_rep
    ext A hA
    have hm_ev : Measurable fun r : closedBallSet 𝒳 α ↦ ENNReal.ofReal (evalOp 𝒳 r.1 x) :=
      ((measurable_evalOp h𝒳 α).comp (measurable_id.prodMk measurable_const)).ennreal_ofReal
    have hm_prod : Measurable fun p : closedBallSet 𝒳 α × 𝒵 ↦
        (A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2) * ENNReal.ofReal (evalOp 𝒳 p.1.1 x) :=
      ((measurable_const.indicator hA).comp measurable_snd).mul (hm_ev.comp measurable_fst)
    rw [Kernel.comp_apply, Measure.bind_apply hA κ₂.aemeasurable, hx_ker,
      lintegral_withDensity_eq_lintegral_mul _ hm_ev (κ₂.measurable_coe hA)]
    simp only [Pi.mul_apply]
    have hlhs : (∫⁻ r : closedBallSet 𝒳 α, ENNReal.ofReal (evalOp 𝒳 r.1 x) * κ₂ r A ∂μ) =
        ∫⁻ p : closedBallSet 𝒳 α × 𝒵,
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.2 * ENNReal.ofReal (evalOp 𝒳 p.1.1 x)
            ∂(μ ⊗ₘ κ₂) := by
      rw [Measure.lintegral_compProd hm_prod]
      exact lintegral_congr_ae (.of_forall fun r ↦ by
        simp_rw [lintegral_mul_const _ (measurable_const.indicator hA), lintegral_indicator hA,
          setLIntegral_one, mul_comm])
    have hm_swap : Measurable fun p : 𝒵 × closedBallSet 𝒳 α ↦
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * ENNReal.ofReal (evalOp 𝒳 p.2.1 x) :=
      ((measurable_const.indicator hA).comp measurable_fst).mul (hm_ev.comp measurable_snd)
    rw [hlhs, hdisint, lintegral_map hm_prod measurable_swap, show (fun a : 𝒵 × closedBallSet 𝒳 α ↦
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) a.swap.2 * ENNReal.ofReal (evalOp 𝒳 a.swap.1.1 x)) =
      fun p ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p.1 * ENNReal.ofReal (evalOp 𝒳 p.2.1 x) from rfl,
      Measure.lintegral_compProd hm_swap]
    have hinner : ∀ z : 𝒵,
        (∫⁻ r : closedBallSet 𝒳 α,
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z * ENNReal.ofReal (evalOp 𝒳 r.1 x) ∂(μ_k z)) =
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
          ENNReal.ofReal (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) := fun z ↦ by
      rw [lintegral_const_mul _ hm_ev]; congr 1
      have hsupp_k : ∀ᵐ r ∂(μ_k z), r.1 ∈ hyperrectSet 𝒳 α :=
        (ae_iff.mpr (hμk_ext z)).mono fun _ hr ↦ extremalSet_subset_hyperrectSet 𝒳 α hr
      have hnn_k : 0 ≤ᵐ[μ_k z] fun r : closedBallSet 𝒳 α ↦ evalOp 𝒳 r.1 x :=
        hsupp_k.mono fun r hr ↦ by
          dsimp only [Pi.zero_apply]
          linarith [(evalOp_mem_Icc_of_mem_hyperrectSet h𝒳_open hr hx𝒳).1]
      exact (ofReal_integral_eq_lintegral_ofReal (integrable_evalOp_closedBall h𝒳 (μ_k z) x)
        hnn_k).symm
    simp_rw [hinner]
    have hmeas_int : Measurable fun z : 𝒵 ↦
        ENNReal.ofReal (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) :=
      ((StronglyMeasurable.integral_kernel ((measurable_evalOp h𝒳 α).comp
        (measurable_id.prodMk measurable_const)).stronglyMeasurable (κ := μ_k)).measurable
        ).ennreal_ofReal
    have h_ind_eq : (fun z : 𝒵 ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) z *
        ENNReal.ofReal (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z))) =
        A.indicator fun z ↦
          ENNReal.ofReal (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) := by
      ext z; by_cases hz : z ∈ A <;> simp [Set.indicator, hz]
    rw [h_ind_eq, lintegral_withDensity_eq_lintegral_mul _ hc_meas.ennreal_ofReal
      (hmeas_int.indicator hA)]
    simp only [Pi.mul_apply]
    rw [show (fun z : 𝒵 ↦ ENNReal.ofReal (c z) * (A.indicator fun z ↦
      ENNReal.ofReal (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z))) z) = A.indicator
      (fun z ↦ ENNReal.ofReal (c z) * ENNReal.ofReal
        (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z))) from by
      ext z; by_cases hz : z ∈ A <;> simp [Set.indicator, hz], lintegral_indicator hA]
    have hae_z : ∀ᵐ z ∂(ϑ.restrict A),
        ENNReal.ofReal (c z) * ENNReal.ofReal (∫ r : closedBallSet 𝒳 α, evalOp 𝒳 r.1 x ∂(μ_k z)) =
        ENNReal.ofReal (q x z) := ae_restrict_of_ae (hx_rep.mono fun z hz ↦ by
      rw [← ENNReal.ofReal_mul (lt_of_lt_of_le (Real.exp_pos (-α)) (hc_mem z).1).le,
        mul_comm (c z), hz])
    rw [lintegral_congr_ae hae_z, hq_dens x hx𝒳, withDensity_apply _ hA]
  refine ⟨μ, κ₂, hμ_fin, inferInstance, hμ_ext, hμ_norm, hmass.1, hmass.2, hcomp_ae,
    fun P₀ hP₀ ↦ ?_⟩
  rw [Measure.bind_bind (extremalContKernel 𝒳 α μ).aemeasurable κ₂.aemeasurable]
  exact (Measure.bind_congr_right (hP₀.ae_le hcomp_ae)).symm

end PolishFactorization

end Papers.arxiv_2507_21769
