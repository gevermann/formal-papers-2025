module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathan B. Hill, "Symmetrization for high
   dimensional dependent random variables", arXiv:2506.00547v1, https://arxiv.org/abs/2506.00547v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Papers.arxiv_2506_00547.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Order.Lattice

/-!
# Bounded Dependent Symmetrization

Layer-cake and fundamental theorem of calculus expectation representations for convex losses,
together with Proposition 2.1 (`\label{prop:symm_dep_convex_bound}`) and Remarks 2.2 and 2.3 on
block-multiplier symmetrization for bounded dependent random vectors (`arXiv:2506.00547v1`).

## Main declarations

- `integral_loss_min_eq_integral_deriv`, `integral_loss_eq_integral_deriv_of_le`,
  `integral_deriv_le_integral_loss`: Fubini/FTC expectation identity and bounds for $\psi \in \Psi$
  with continuous derivative $\psi'$.
- `symmetrization_bounded_upper`, `symmetrization_bounded_lower`, `symmetrization_bounded`:
  two-sided symmetrization inequality with blocking remainder $\mathcal{R}_n$
  (`\label{prop:symm_dep_convex_bound}`).
- `boundedRemainder_rpow_eq`, `boundedRemainder_rpow_isLittleO`: polynomial loss specialization
  and asymptotic rate (Remark 2.2).
- `symmetrization_bounded_direct`, `symmetrization_exact_of_kolmogorov_zero`: direct Kolmogorov
  remainder $\breve{\mathcal{R}}_n$ and exact symmetrization under zero Kolmogorov distance
  (Remark 2.3).

## Source correspondence

`symm_convex_dep_v12.tex`: Section 2.1 (`\label{sec:dep_b}`),
Proposition 2.1 (`\label{prop:symm_dep_convex_bound}`), Remarks 2.2–2.3, and Appendix A.1
(`\label{app:proofs}`, equations `\eqref{EEpsi}`–`\eqref{EEpsi2}`).
-/

public section
noncomputable section

open MeasureTheory Real Set Filter Asymptotics
open scoped BigOperators Topology

namespace Papers.arxiv_2506_00547

/-! ### 1. Layer-Cake and FTC Expectation Representation -/

section ExpectationRepresentation

private lemma integral_indicator_const_of_nullMeasurableSet {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} (hs : NullMeasurableSet s μ) (c : ℝ) :
    ∫ ω, s.indicator (fun _ : Ω ↦ c) ω ∂μ = μ.real s * c := by
  have hae : s.indicator (fun _ : Ω ↦ c) =ᵐ[μ]
      (toMeasurable μ s).indicator (fun _ : Ω ↦ c) := by
    filter_upwards [hs.toMeasurable_ae_eq] with ω hω
    by_cases hmem : ω ∈ toMeasurable μ s
    · have hmem' : ω ∈ s := hω.mp hmem
      simp [hmem, hmem']
    · have hmem' : ω ∉ s := fun h ↦ hmem (hω.mpr h)
      simp [hmem, hmem']
  rw [integral_congr_ae hae, integral_indicator_const c (measurableSet_toMeasurable μ s),
    smul_eq_mul]
  simp only [measureReal_def, measure_toMeasurable]

private lemma integrable_loss_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {Z : Ω → ℝ} (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z)
    (hZU : ∀ᵐ ω ∂μ, Z ω ≤ U) :
    Integrable (fun ω ↦ ψ (Z ω)) μ := by
  have hcont : Continuous (fun t : ℝ ↦ ψ (max 0 t)) :=
    hψ.continuousOn_nonneg.comp_continuous (continuous_const.max continuous_id)
      (fun t ↦ le_max_left 0 t)
  have hae_eq : (fun ω ↦ ψ (max 0 (Z ω))) =ᵐ[μ] (fun ω ↦ ψ (Z ω)) := by
    filter_upwards [hZ_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    rw [max_eq_right hω0]
  refine (Integrable.of_bound (hcont.measurable.comp_aemeasurable hZ_meas).aestronglyMeasurable
    (ψ U) ?_).congr hae_eq
  filter_upwards [hZ_nonneg, hZU] with ω hω hωU
  have hω0 : (0 : ℝ) ≤ Z ω := hω
  dsimp only [Function.comp_def]
  rw [max_eq_right hω0, Real.norm_eq_abs, abs_of_nonneg (hψ.nonneg hω0)]
  exact hψ.mono_on hω0 hU hωU

private lemma intervalIntegral_deriv_scaled {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {n : ℕ} (hn : 1 ≤ n) {M : ℝ} (hM : 0 ≤ M) :
    ∫ v in (0 : ℝ)..M, ψ' (v / Real.sqrt n) = Real.sqrt n * ψ (M / Real.sqrt n) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hderiv : ∀ v ∈ uIcc (0 : ℝ) M,
      HasDerivAt (fun t ↦ Real.sqrt n * ψ (t / Real.sqrt n)) (ψ' (v / Real.sqrt n)) v := by
    intro v hv
    rw [uIcc_of_le hM] at hv
    have hv0 : 0 ≤ v / Real.sqrt n := div_nonneg hv.1 hsq_pos.le
    have hcomp := (hψ.hasDerivAt_nonneg (v / Real.sqrt n) hv0).comp v
      ((hasDerivAt_id v).div_const (Real.sqrt n))
    have hsmul := hcomp.const_mul (Real.sqrt n)
    have heq : Real.sqrt n * (ψ' (v / Real.sqrt n) * (Real.sqrt n)⁻¹) =
        ψ' (v / Real.sqrt n) := by field_simp [hsq_pos.ne']
    simpa [Function.comp_def, heq] using hsmul
  have hint : IntervalIntegrable (fun v ↦ ψ' (v / Real.sqrt n)) volume 0 M := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hM]
    exact hψ.continuousOn_deriv.comp (continuous_id.div_const _).continuousOn
      (fun v hv ↦ div_nonneg hv.1 hsq_pos.le)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [hψ.zero_eq]

/-- Fubini and fundamental theorem of calculus identity for truncated loss expectations:
for $Z \ge 0$ a.e. and $\mathcal{U} \ge 0$,
$\mathbb{E}[\psi(\min(Z, \mathcal{U}))] = n^{-1/2} \int_0^{\sqrt{n}\mathcal{U}}
\psi'(v/\sqrt{n})\,\mathbb{P}(v < \sqrt{n}\,Z)\,dv$. -/
theorem integral_loss_min_eq_integral_deriv {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : 0 ≤ U)
    {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ') {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z) :
    ∫ ω, ψ (min (Z ω) U) ∂μ =
      (Real.sqrt n)⁻¹ *
        ∫ v in (0 : ℝ)..(Real.sqrt n * U),
          ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z ω} := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsqU : 0 ≤ Real.sqrt n * U := mul_nonneg hsq_pos.le hU
  let ν : Measure ℝ := volume.restrict (Set.uIoc (0 : ℝ) (Real.sqrt n * U))
  have hν_fin : IsFiniteMeasure ν := by
    dsimp [ν]
    rw [Set.uIoc_of_le hsqU]
    infer_instance
  let S : Set (ℝ × Ω) := {p : ℝ × Ω | p.1 < Real.sqrt n * Z p.2}
  have hS_null : NullMeasurableSet S (ν.prod μ) :=
    nullMeasurableSet_lt measurable_fst.aemeasurable
      ((hZ_meas.const_mul (Real.sqrt n)).comp_snd)
  let g : ℝ × Ω → ℝ := fun p ↦ ψ' (p.1 / Real.sqrt n)
  have hcont_g : ContinuousOn (fun v : ℝ ↦ ψ' (v / Real.sqrt n))
      (Set.Icc (0 : ℝ) (Real.sqrt n * U)) :=
    hψ.continuousOn_deriv.comp (continuous_id.div_const _).continuousOn
      (fun v hv ↦ div_nonneg hv.1 hsq_pos.le)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_g
  have hg_aestrongly : AEStronglyMeasurable g (ν.prod μ) := by
    have h1 : AEStronglyMeasurable (fun v : ℝ ↦ ψ' (v / Real.sqrt n)) ν := by
      have hae : ν ≤ volume.restrict (Set.Icc (0 : ℝ) (Real.sqrt n * U)) := by
        dsimp [ν]
        rw [Set.uIoc_of_le hsqU]
        exact Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl
      exact (hcont_g.aestronglyMeasurable measurableSet_Icc).mono_measure hae
    exact h1.comp_fst
  have hae_fst : ∀ᵐ p ∂(ν.prod μ), p.1 ∈ Set.Ioc (0 : ℝ) (Real.sqrt n * U) := by
    have hv_mem : ∀ᵐ v ∂ν, v ∈ Set.Ioc (0 : ℝ) (Real.sqrt n * U) := by
      dsimp [ν]
      rw [Set.uIoc_of_le hsqU]
      exact ae_restrict_mem measurableSet_Ioc
    exact Measure.quasiMeasurePreserving_fst.ae hv_mem
  have hind_int : Integrable (S.indicator g) (ν.prod μ) := by
    refine Integrable.of_bound (hg_aestrongly.indicator₀ hS_null) (max C 0) ?_
    filter_upwards [hae_fst] with p hp
    by_cases hpS : p ∈ S
    · simp only [Set.indicator_of_mem hpS]
      exact (hC p.1 (Set.Ioc_subset_Icc_self hp)).trans (le_max_left C 0)
    · simp [Set.indicator_of_notMem hpS]
  have hswap := intervalIntegral_integral_swap
    (a := (0 : ℝ)) (b := Real.sqrt n * U) (μ := μ)
    (f := fun v ω ↦ S.indicator g (v, ω)) hind_int
  have h_lhs : ∫ v in (0 : ℝ)..(Real.sqrt n * U), ∫ ω, S.indicator g (v, ω) ∂μ =
      ∫ v in (0 : ℝ)..(Real.sqrt n * U),
        ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z ω} := by
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have hs_v : NullMeasurableSet {ω | v < Real.sqrt n * Z ω} μ :=
      nullMeasurableSet_lt aemeasurable_const (hZ_meas.const_mul (Real.sqrt n))
    have h_ind_eq : (fun ω ↦ S.indicator g (v, ω)) =
        {ω | v < Real.sqrt n * Z ω}.indicator (fun _ : Ω ↦ ψ' (v / Real.sqrt n)) := by
      ext ω; simp [S, g, Set.indicator]
    rw [h_ind_eq, integral_indicator_const_of_nullMeasurableSet hs_v, mul_comm]
  have h_rhs : ∫ ω, (∫ v in (0 : ℝ)..(Real.sqrt n * U), S.indicator g (v, ω)) ∂μ =
      Real.sqrt n * ∫ ω, ψ (min (Z ω) U) ∂μ := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hZ_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    let M : ℝ := Real.sqrt n * min (Z ω) U
    have hM0 : 0 ≤ M := mul_nonneg hsq_pos.le (le_min hω0 hU)
    have hMU : M ≤ Real.sqrt n * U := mul_le_mul_of_nonneg_left (min_le_right _ _) hsq_pos.le
    rw [intervalIntegral.integral_of_le hsqU]
    have hae_v : (fun v : ℝ ↦ S.indicator g (v, ω)) =ᵐ[volume.restrict
        (Set.Ioc 0 (Real.sqrt n * U))]
        (Set.Ioc 0 M).indicator (fun v : ℝ ↦ ψ' (v / Real.sqrt n)) := by
      have hnull_M : volume ({M} : Set ℝ) = 0 := volume_singleton
      filter_upwards [ae_restrict_mem measurableSet_Ioc,
        ae_restrict_of_ae (compl_mem_ae_iff.mpr hnull_M)] with v hv_ioc hvM
      simp only [Set.mem_singleton_iff] at hvM
      by_cases hv_lt : v < M
      · have hv_S : (v, ω) ∈ S := lt_of_lt_of_le hv_lt
          (mul_le_mul_of_nonneg_left (min_le_left _ _) hsq_pos.le)
        have hv_mem : v ∈ Set.Ioc 0 M := ⟨hv_ioc.1, hv_lt.le⟩
        simp [hv_S, hv_mem, g]
      · push Not at hv_lt
        have hv_gt : M < v := lt_of_le_of_ne hv_lt (Ne.symm hvM)
        have hv_notS : (v, ω) ∉ S := by
          simp only [S, Set.mem_ofPred_eq, not_lt]
          rcases min_choice (Z ω) U with hminZ | hminU
          · have hMeq : M = Real.sqrt n * Z ω := by simp [M, hminZ]
            linarith
          · have hMeq : M = Real.sqrt n * U := by simp [M, hminU]
            linarith [hv_ioc.2]
        have hv_notmem : v ∉ Set.Ioc 0 M := fun h ↦ not_lt_of_ge h.2 hv_gt
        simp [hv_notS, hv_notmem]
    rw [integral_congr_ae hae_v, integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Set.Ioc_subset_Ioc_right hMU),
      ← intervalIntegral.integral_of_le hM0, intervalIntegral_deriv_scaled hψ hn hM0]
    simp [M, mul_div_cancel_left₀ _ hsq_pos.ne']
  rw [h_lhs, h_rhs] at hswap
  calc ∫ ω, ψ (min (Z ω) U) ∂μ
      = (Real.sqrt n)⁻¹ * (Real.sqrt n * ∫ ω, ψ (min (Z ω) U) ∂μ) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsq_pos.ne', one_mul]
    _ = (Real.sqrt n)⁻¹ *
          ∫ v in (0 : ℝ)..(Real.sqrt n * U),
            ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z ω} := by
          rw [hswap]

/-- Exact layer-cake/FTC expectation formula when $0 \le Z \le \mathcal{U}$ almost surely. -/
theorem integral_loss_eq_integral_deriv_of_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : 0 ≤ U)
    {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ') {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z) (hZU : ∀ᵐ ω ∂μ, Z ω ≤ U) :
    ∫ ω, ψ (Z ω) ∂μ =
      (Real.sqrt n)⁻¹ *
        ∫ v in (0 : ℝ)..(Real.sqrt n * U),
          ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z ω} := by
  have hae : (fun ω ↦ ψ (Z ω)) =ᵐ[μ] (fun ω ↦ ψ (min (Z ω) U)) := by
    filter_upwards [hZU] with ω hω
    rw [min_eq_left hω]
  rw [integral_congr_ae hae]
  exact integral_loss_min_eq_integral_deriv hn hU hψ hZ_meas hZ_nonneg

/-- Truncated layer-cake/FTC lower bound for any integrable non-negative random variable $Z$. -/
theorem integral_deriv_le_integral_loss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : 0 ≤ U)
    {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ') {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z μ) (hZ_nonneg : 0 ≤ᵐ[μ] Z)
    (hint : Integrable (fun ω ↦ ψ (Z ω)) μ) :
    (Real.sqrt n)⁻¹ *
        ∫ v in (0 : ℝ)..(Real.sqrt n * U),
          ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z ω} ≤
      ∫ ω, ψ (Z ω) ∂μ := by
  rw [← integral_loss_min_eq_integral_deriv hn hU hψ hZ_meas hZ_nonneg]
  have hmin_meas : AEMeasurable (fun ω ↦ min (Z ω) U) μ := hZ_meas.min aemeasurable_const
  have hmin_nonneg : 0 ≤ᵐ[μ] (fun ω ↦ min (Z ω) U) := by
    filter_upwards [hZ_nonneg] with ω hω
    have hω0 : (0 : ℝ) ≤ Z ω := hω
    exact le_min hω0 hU
  have hmin_le : ∀ᵐ ω ∂μ, min (Z ω) U ≤ U := Filter.Eventually.of_forall fun _ ↦ min_le_right _ _
  have hint_min : Integrable (fun ω ↦ ψ (min (Z ω) U)) μ :=
    integrable_loss_of_le hU hψ hmin_meas hmin_nonneg hmin_le
  refine integral_mono_ae hint_min hint ?_
  filter_upwards [hZ_nonneg] with ω hω
  have hω0 : (0 : ℝ) ≤ Z ω := hω
  exact hψ.mono_on (le_min hω0 hU) hω0 (min_le_left _ _)

end ExpectationRepresentation

/-! ### 2. Bounded Symmetrization (Proposition 2.1 and Remarks 2.2–2.3) -/

section BoundedSymmetrization

private lemma aemeasurable_coordMaxAbs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} [NeZero p] {X : Fin p → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) :
    AEMeasurable (fun ω ↦ coordMaxAbs (fun i ↦ X i ω)) μ := by
  have hmeas : Measurable (fun v : Fin p → ℝ ↦ coordMaxAbs v) := by
    convert Finset.measurable_sup'
      (Finset.univ_nonempty : (Finset.univ : Finset (Fin p)).Nonempty)
      fun i _ ↦ measurable_norm.comp (measurable_pi_apply (X := fun _ : Fin p ↦ ℝ) i) using 1
    ext v
    simp [coordMaxAbs_def, Finset.sup'_apply]
  exact hmeas.comp_aemeasurable
    ((aemeasurable_pi_iff (X := fun _ : Fin p ↦ ℝ) (g := fun ω i ↦ X i ω)).mpr hX)

private lemma aemeasurable_sampleMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n : ℕ} {x : Fin p → Fin n → Ω → ℝ} (hx : ∀ i t, AEMeasurable (x i t) μ) (i : Fin p) :
    AEMeasurable (sampleMean x i) μ := by
  refine ((Finset.aemeasurable_sum (Finset.univ : Finset (Fin n)) fun t _ ↦ hx i t).const_mul
    ((n : ℝ)⁻¹)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [sampleMean_apply]

private lemma aemeasurable_symmSampleMean {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p N b : ℕ} {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε : ∀ l, AEMeasurable (ε l) μ) (i : Fin p) :
    AEMeasurable (symmSampleMean x ε i) μ := by
  have hblk : ∀ l : Fin N, AEMeasurable (blockSum x l i) μ := fun l ↦
    (Finset.aemeasurable_sum (Finset.univ : Finset (Fin b)) fun k _ ↦
      hx i (blockIndex l k)).congr (Filter.Eventually.of_forall fun ω ↦ by simp [blockSum_apply])
  refine ((Finset.aemeasurable_sum (Finset.univ : Finset (Fin N)) fun l _ ↦
    (hε l).mul (hblk l)).const_mul (((N * b : ℕ) : ℝ)⁻¹)).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [symmSampleMean_apply]

private lemma sampleMean_coordMaxAbs_le_of_bound {Ω : Type*} {p N b : ℕ}
    (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p] {U : ℝ}
    {x : Fin p → Fin (N * b) → Ω → ℝ} {ω : Ω}
    (hx : ∀ i t, |x i t ω| ≤ U) :
    coordMaxAbs (fun i ↦ sampleMean x i ω) ≤ U := by
  have hn : 1 ≤ N * b := Nat.mul_pos hN hb
  have hnpos : (0 : ℝ) < ((N * b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  calc coordMaxAbs (fun i ↦ sampleMean x i ω)
      ≤ ((N * b : ℕ) : ℝ)⁻¹ * ∑ t : Fin (N * b), coordMaxAbs (fun i ↦ x i t ω) :=
        coordMaxAbs_sampleMean_le x ω
    _ ≤ ((N * b : ℕ) : ℝ)⁻¹ * ∑ _t : Fin (N * b), U := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (inv_nonneg.mpr hnpos.le)
        exact (coordMaxAbs_le_iff _ _).mpr fun i ↦ hx i t
    _ = U := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact inv_mul_cancel_left₀ hnpos.ne' U

private lemma symmSampleMean_coordMaxAbs_le_of_bound {Ω : Type*} {p N b : ℕ}
    (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p] {U : ℝ}
    {x : Fin p → Fin (N * b) → Ω → ℝ} {ε : Fin N → Ω → ℝ} {ω : Ω}
    (hx : ∀ i t, |x i t ω| ≤ U) (hε : ∀ l, |ε l ω| ≤ 1) :
    coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) ≤ U := by
  have hn : 1 ≤ N * b := Nat.mul_pos hN hb
  have hnpos : (0 : ℝ) < ((N * b : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [coordMaxAbs_le_iff]
  intro i
  rw [symmSampleMean_apply, abs_mul, abs_of_nonneg (inv_nonneg.mpr hnpos.le)]
  have hsum : |∑ l : Fin N, ε l ω * blockSum x l i ω| ≤ ((N * b : ℕ) : ℝ) * U := by
    calc |∑ l : Fin N, ε l ω * blockSum x l i ω|
        ≤ ∑ l : Fin N, |ε l ω * blockSum x l i ω| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _l : Fin N, (b : ℝ) * U := by
          refine Finset.sum_le_sum fun l _ ↦ ?_
          rw [abs_mul, blockSum_apply]
          have hblk : |∑ k : Fin b, x i (blockIndex l k) ω| ≤ (b : ℝ) * U := by
            calc |∑ k : Fin b, x i (blockIndex l k) ω|
                ≤ ∑ k : Fin b, |x i (blockIndex l k) ω| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _k : Fin b, U := Finset.sum_le_sum fun k _ ↦ hx i (blockIndex l k)
              _ = (b : ℝ) * U := by simp
          calc |ε l ω| * |∑ k : Fin b, x i (blockIndex l k) ω|
              ≤ 1 * ((b : ℝ) * U) :=
                mul_le_mul (hε l) hblk (abs_nonneg _) zero_le_one
            _ = (b : ℝ) * U := one_mul _
      _ = ((N * b : ℕ) : ℝ) * U := by
          simp [Nat.cast_mul, mul_assoc]
  calc ((N * b : ℕ) : ℝ)⁻¹ * |∑ l : Fin N, ε l ω * blockSum x l i ω|
      ≤ ((N * b : ℕ) : ℝ)⁻¹ * (((N * b : ℕ) : ℝ) * U) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hnpos.le)
    _ = U := inv_mul_cancel_left₀ hnpos.ne' U

private lemma sampleMean_coordMaxAbs_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p] {U : ℝ}
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U) :
    ∀ᵐ ω ∂μ, coordMaxAbs (fun i ↦ sampleMean x i ω) ≤ U := by
  have hall : ∀ᵐ ω ∂μ, ∀ i t, |x i t ω| ≤ U :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun t ↦ hx_bound i t
  filter_upwards [hall] with ω hω
  exact sampleMean_coordMaxAbs_le_of_bound hN hb hω

private lemma symmSampleMean_coordMaxAbs_ae_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p] {U : ℝ}
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U)
    {ε : Fin N → Ω → ℝ}
    (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ 1) :
    ∀ᵐ ω ∂μ, coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) ≤ U := by
  have hall_x : ∀ᵐ ω ∂μ, ∀ i t, |x i t ω| ≤ U :=
    ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun t ↦ hx_bound i t
  have hall_ε : ∀ᵐ ω ∂μ, ∀ l, |ε l ω| ≤ 1 := ae_all_iff.mpr hε_bound
  filter_upwards [hall_x, hall_ε] with ω hωx hωε
  exact symmSampleMean_coordMaxAbs_le_of_bound hN hb hωx hωε

private lemma integral_deriv_tail_transfer {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {n : ℕ} (hn : 1 ≤ n) {U : ℝ} (hU : 0 ≤ U)
    {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {Z₁ Z₂ : Ω → ℝ} (hZ₁ : AEMeasurable Z₁ μ) (hZ₂ : AEMeasurable Z₂ μ)
    {D : ℝ} (hD : ∀ v : ℝ, 0 ≤ v →
      μ.real {ω | v < Real.sqrt n * Z₁ ω} - μ.real {ω | v < Real.sqrt n * Z₂ ω} ≤ D) :
    ((Real.sqrt n)⁻¹ *
        ∫ v in (0 : ℝ)..(Real.sqrt n * U),
          ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z₁ ω}) ≤
      ((Real.sqrt n)⁻¹ *
        ∫ v in (0 : ℝ)..(Real.sqrt n * U),
          ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z₂ ω}) +
        boundedRemainder D 0 U n ψ' := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hsqU : 0 ≤ Real.sqrt n * U := mul_nonneg hsq_pos.le hU
  have hint_deriv :
      IntervalIntegrable (fun v ↦ ψ' (v / Real.sqrt n)) volume 0 (Real.sqrt n * U) := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hsqU]
    exact hψ.continuousOn_deriv.comp (continuous_id.div_const _).continuousOn
      (fun v hv ↦ div_nonneg hv.1 hsq_pos.le)
  have hint_aux : ∀ {W : Ω → ℝ}, AEMeasurable W μ →
      IntervalIntegrable (fun v ↦ ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * W ω})
        volume 0 (Real.sqrt n * U) := by
    intro W hW
    have hcont : ContinuousOn (fun v : ℝ ↦ ψ' (v / Real.sqrt n))
        (Set.Icc 0 (Real.sqrt n * U)) :=
      hψ.continuousOn_deriv.comp (continuous_id.div_const _).continuousOn
        (fun v hv ↦ div_nonneg hv.1 hsq_pos.le)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsqU]
    have hae_meas : AEStronglyMeasurable
        (fun v ↦ ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * W ω})
        (volume.restrict (Set.Ioc 0 (Real.sqrt n * U))) := by
      have h1 : AEStronglyMeasurable (fun v : ℝ ↦ ψ' (v / Real.sqrt n))
          (volume.restrict (Set.Ioc 0 (Real.sqrt n * U))) :=
        (hcont.aestronglyMeasurable measurableSet_Icc).mono_measure
          (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      have hmono : Antitone (fun v : ℝ ↦ μ.real {ω | v < Real.sqrt n * W ω}) := by
        intro a b hab
        exact measureReal_mono (fun ω (h : b < Real.sqrt n * W ω) ↦ lt_of_le_of_lt hab h)
          (measure_ne_top μ _)
      exact h1.mul hmono.measurable.aemeasurable.aestronglyMeasurable
    refine Integrable.of_bound hae_meas (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    have hm_le : μ.real {ω | v < Real.sqrt n * W ω} ≤ 1 := by
      calc μ.real {ω | v < Real.sqrt n * W ω} ≤ μ.real Set.univ :=
            measureReal_mono (Set.subset_univ _) (measure_ne_top μ _)
        _ = 1 := probReal_univ
    calc |ψ' (v / Real.sqrt n)| * μ.real {ω | v < Real.sqrt n * W ω}
        ≤ |ψ' (v / Real.sqrt n)| * 1 :=
          mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)
      _ = |ψ' (v / Real.sqrt n)| := mul_one _
      _ ≤ C := hC v (Set.Ioc_subset_Icc_self hv)
      _ ≤ max C 0 := le_max_left C 0
  have hint1 := hint_aux hZ₁
  have hint2 := hint_aux hZ₂
  have hmono_int :
      ∫ v in (0 : ℝ)..(Real.sqrt n * U),
        ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z₁ ω} ≤
      ∫ v in (0 : ℝ)..(Real.sqrt n * U),
        (ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z₂ ω} +
          D * ψ' (v / Real.sqrt n)) := by
    refine intervalIntegral.integral_mono_on hsqU hint1 (hint2.add (hint_deriv.const_mul D)) ?_
    intro v hv
    have hd_nonneg : 0 ≤ ψ' (v / Real.sqrt n) :=
      hψ.deriv_nonneg (div_nonneg hv.1 hsq_pos.le)
    have hcdf : μ.real {ω | v < Real.sqrt n * Z₁ ω} ≤
        μ.real {ω | v < Real.sqrt n * Z₂ ω} + D := by
      linarith [hD v hv.1]
    calc ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z₁ ω}
        ≤ ψ' (v / Real.sqrt n) * (μ.real {ω | v < Real.sqrt n * Z₂ ω} + D) :=
          mul_le_mul_of_nonneg_left hcdf hd_nonneg
      _ = ψ' (v / Real.sqrt n) * μ.real {ω | v < Real.sqrt n * Z₂ ω} +
            D * ψ' (v / Real.sqrt n) := by ring
  rw [intervalIntegral.integral_add hint2 (hint_deriv.const_mul D),
    intervalIntegral.integral_const_mul] at hmono_int
  have hmul := mul_le_mul_of_nonneg_left hmono_int (inv_nonneg.mpr hsq_pos.le)
  rw [mul_add] at hmul
  have hrem : (Real.sqrt n)⁻¹ * (D * ∫ v in (0 : ℝ)..(Real.sqrt n * U), ψ' (v / Real.sqrt n)) =
      boundedRemainder D 0 U n ψ' := by
    simp [boundedRemainder_def, mul_assoc]
  rw [hrem] at hmul
  exact hmul

private lemma tail_prob_sub_le_kolmogorovMaxDist {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p n : ℕ} [NeZero p]
    {X Y : Fin p → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) μ) (hY : ∀ i, AEMeasurable (Y i) μ)
    {Z_X Z_Y : Ω → ℝ}
    (hZX_eq : ∀ ω, Real.sqrt n * Z_X ω = coordMaxAbs (fun i ↦ X i ω))
    (hZY_eq : ∀ ω, Real.sqrt n * Z_Y ω = coordMaxAbs (fun i ↦ Y i ω))
    {v : ℝ} (hv : 0 ≤ v) :
    μ.real {ω | v < Real.sqrt n * Z_X ω} - μ.real {ω | v < Real.sqrt n * Z_Y ω} ≤
      kolmogorovMaxDist μ X Y := by
  have hsetX : {ω | v < Real.sqrt n * Z_X ω} =
      {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, hZX_eq ω]
  have hsetY : {ω | v < Real.sqrt n * Z_Y ω} =
      {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v}ᶜ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, not_le, hZY_eq ω]
  have hnullX : NullMeasurableSet {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v} μ :=
    nullMeasurableSet_le (aemeasurable_coordMaxAbs hX) aemeasurable_const
  have hnullY : NullMeasurableSet {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v} μ :=
    nullMeasurableSet_le (aemeasurable_coordMaxAbs hY) aemeasurable_const
  rw [hsetX, hsetY, probReal_compl_eq_one_sub₀ hnullX, probReal_compl_eq_one_sub₀ hnullY]
  have hsub :
      (1 - μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v}) -
      (1 - μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v}) =
      μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v} -
      μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v} := by ring
  rw [hsub]
  calc μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v} -
        μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v}
      ≤ |μ.real {ω | coordMaxAbs (fun i ↦ X i ω) ≤ v} -
          μ.real {ω | coordMaxAbs (fun i ↦ Y i ω) ≤ v}| := by
        rw [abs_sub_comm]; exact le_abs_self _
    _ ≤ kolmogorovMaxDist μ X Y := abs_probReal_le_sub_le_kolmogorovMaxDist X Y hv

private lemma aemeasurable_normPartialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p n : ℕ} {x : Fin p → Fin n → Ω → ℝ} (hx : ∀ i t, AEMeasurable (x i t) μ) (i : Fin p) :
    AEMeasurable (normPartialSum x i) μ := by
  refine ((Finset.aemeasurable_sum (Finset.univ : Finset (Fin n)) fun t _ ↦ hx i t).const_mul
    ((Real.sqrt n)⁻¹)).congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [normPartialSum_apply]

private lemma aemeasurable_normBlockPartialSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p N b : ℕ} {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx : ∀ i t, AEMeasurable (x i t) μ) {ε : Fin N → Ω → ℝ}
    (hε : ∀ l, AEMeasurable (ε l) μ) (i : Fin p) :
    AEMeasurable (normBlockPartialSum x ε i) μ := by
  have hblk : ∀ l : Fin N, AEMeasurable (blockSum x l i) μ := fun l ↦
    (Finset.aemeasurable_sum (Finset.univ : Finset (Fin b)) fun k _ ↦
      hx i (blockIndex l k)).congr (Filter.Eventually.of_forall fun ω ↦ by simp [blockSum_apply])
  refine ((Finset.aemeasurable_sum (Finset.univ : Finset (Fin N)) fun l _ ↦
    (hε l).mul (hblk l)).const_mul ((Real.sqrt (N * b : ℕ))⁻¹)).congr
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  simp [normBlockPartialSum_apply]

private lemma sqrt_mul_coordMaxAbs_sampleMean {Ω : Type*} {p n : ℕ} [NeZero p]
    (x : Fin p → Fin n → Ω → ℝ) (ω : Ω) :
    Real.sqrt n * coordMaxAbs (fun i ↦ sampleMean x i ω) =
      coordMaxAbs (fun i ↦ normPartialSum x i ω) := by
  have hfun : (fun i ↦ normPartialSum x i ω) =
      fun i ↦ Real.sqrt n * sampleMean x i ω := by
    ext i; exact normPartialSum_eq_sqrt_mul_sampleMean x i ω
  rw [hfun, coordMaxAbs_const_mul, abs_of_nonneg (Real.sqrt_nonneg n)]

private lemma sqrt_mul_coordMaxAbs_symmSampleMean {Ω : Type*} {p N b : ℕ} [NeZero p]
    (x : Fin p → Fin (N * b) → Ω → ℝ) (ε : Fin N → Ω → ℝ) (ω : Ω) :
    Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) =
      coordMaxAbs (fun i ↦ normBlockPartialSum x ε i ω) := by
  have hfun : (fun i ↦ normBlockPartialSum x ε i ω) =
      fun i ↦ Real.sqrt (N * b : ℕ) * symmSampleMean x ε i ω := by
    ext i; exact normBlockPartialSum_eq_sqrt_mul_symmSampleMean x ε i ω
  rw [hfun, coordMaxAbs_const_mul, abs_of_nonneg (Real.sqrt_nonneg _)]

private lemma symmetrization_bounded_upper_of_dist_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U)
    {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_symm : Integrable (fun ω ↦ ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) μ)
    {D : ℝ} (hdist : kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε) ≤ D) :
    ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        boundedRemainder D 0 U (N * b) ψ' := by
  have hn : 1 ≤ N * b := Nat.mul_pos hN hb
  have hZX_meas := aemeasurable_coordMaxAbs (aemeasurable_sampleMean hx_meas)
  have hZY_meas := aemeasurable_coordMaxAbs (aemeasurable_symmSampleMean hx_meas hε_meas)
  have hZX_nonneg : 0 ≤ᵐ[μ] fun ω ↦ coordMaxAbs (fun i ↦ sampleMean x i ω) :=
    Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _
  have hZY_nonneg : 0 ≤ᵐ[μ] fun ω ↦ coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) :=
    Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _
  have hD : ∀ v : ℝ, 0 ≤ v →
      μ.real {ω | v < Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ sampleMean x i ω)} -
      μ.real {ω | v < Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)} ≤
        D := fun _ hv ↦
    (tail_prob_sub_le_kolmogorovMaxDist (aemeasurable_normPartialSum hx_meas)
      (aemeasurable_normBlockPartialSum hx_meas hε_meas)
      (sqrt_mul_coordMaxAbs_sampleMean x)
      (sqrt_mul_coordMaxAbs_symmSampleMean x ε) hv).trans hdist
  have h_eqX := integral_loss_eq_integral_deriv_of_le hn hU hψ hZX_meas hZX_nonneg
    (sampleMean_coordMaxAbs_ae_le hN hb hx_bound)
  have h_tr := integral_deriv_tail_transfer hn hU hψ hZX_meas hZY_meas hD
  have h_leY := integral_deriv_le_integral_loss hn hU hψ hZY_meas hZY_nonneg hint_symm
  exact h_eqX.trans_le (h_tr.trans (by gcongr))

private lemma symmetrization_bounded_lower_of_dist_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U)
    {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ 1)
    {D : ℝ} (hdist : kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε) ≤ D) :
    ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        boundedRemainder D 0 U (N * b) ψ' ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
        2 * boundedRemainder D 0 U (N * b) ψ' := by
  have hn : 1 ≤ N * b := Nat.mul_pos hN hb
  have hZX_meas := aemeasurable_coordMaxAbs (aemeasurable_sampleMean hx_meas)
  have hZY_meas := aemeasurable_coordMaxAbs (aemeasurable_symmSampleMean hx_meas hε_meas)
  have hZX_nonneg : 0 ≤ᵐ[μ] fun ω ↦ coordMaxAbs (fun i ↦ sampleMean x i ω) :=
    Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _
  have hZY_nonneg : 0 ≤ᵐ[μ] fun ω ↦ coordMaxAbs (fun i ↦ symmSampleMean x ε i ω) :=
    Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _
  have hD : ∀ v : ℝ, 0 ≤ v →
      μ.real {ω | v < Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)} -
      μ.real {ω | v < Real.sqrt (N * b : ℕ) * coordMaxAbs (fun i ↦ sampleMean x i ω)} ≤
        D := by
    intro v hv
    rw [kolmogorovMaxDist_symm μ (normPartialSum x) (normBlockPartialSum x ε)] at hdist
    exact (tail_prob_sub_le_kolmogorovMaxDist (aemeasurable_normBlockPartialSum hx_meas hε_meas)
      (aemeasurable_normPartialSum hx_meas)
      (sqrt_mul_coordMaxAbs_symmSampleMean x ε)
      (sqrt_mul_coordMaxAbs_sampleMean x) hv).trans hdist
  have h_eqY := integral_loss_eq_integral_deriv_of_le hn hU hψ hZY_meas hZY_nonneg
    (symmSampleMean_coordMaxAbs_ae_le hN hb hx_bound hε_bound)
  have h_eqX := integral_loss_eq_integral_deriv_of_le hn hU hψ hZX_meas hZX_nonneg
    (sampleMean_coordMaxAbs_ae_le hN hb hx_bound)
  have h_tr := integral_deriv_tail_transfer hn hU hψ hZY_meas hZX_meas hD
  have hstep : ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
        boundedRemainder D 0 U (N * b) ψ' := by
    rw [h_eqY, h_eqX]
    exact h_tr
  calc ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
          boundedRemainder D 0 U (N * b) ψ'
      ≤ (∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
          boundedRemainder D 0 U (N * b) ψ') +
          boundedRemainder D 0 U (N * b) ψ' := by gcongr
    _ = ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
          2 * boundedRemainder D 0 U (N * b) ψ' := by ring

/-- Upper bound of Proposition 2.1 (`\label{prop:symm_dep_convex_bound}`):
for $|x_{i,t}| \le \mathcal{U}_n$ a.s.,
$\mathbb{E}[\psi(\max_i |\bar{x}_{i,n}|)] \le
\mathbb{E}[\psi(\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n} \varepsilon_l \mathcal{S}_{n,l}(i)|)] +
\mathcal{R}_n$. -/
theorem symmetrization_bounded_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U)
    {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hint_symm : Integrable (fun ω ↦ ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) μ)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        boundedRemainder ρ ρStar U (N * b) ψ' := by
  intro ρ ρStar
  have hdist : kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε) ≤ ρ + ρStar := by
    calc kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε)
        ≤ kolmogorovMaxDist μ (normPartialSum x) XGauss +
            kolmogorovMaxDist μ XGauss (normBlockPartialSum x ε) :=
          kolmogorovMaxDist_triangle (normPartialSum x) XGauss (normBlockPartialSum x ε)
      _ = ρ + ρStar := by
          rw [kolmogorovMaxDist_symm μ XGauss (normBlockPartialSum x ε)]
  have hrem_eq : boundedRemainder (ρ + ρStar) 0 U (N * b) ψ' =
      boundedRemainder ρ ρStar U (N * b) ψ' := by
    simp [boundedRemainder_def]
  rw [← hrem_eq]
  exact symmetrization_bounded_upper_of_dist_le hN hb hU hψ hx_meas hx_bound hε_meas hint_symm hdist

/-- Lower bound of Proposition 2.1 (`\label{prop:symm_dep_convex_bound}`):
when additionally $|\varepsilon_l| \le 1$ a.s.,
$\mathbb{E}[\psi(\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n} \varepsilon_l \mathcal{S}_{n,l}(i)|)] +
\mathcal{R}_n \le \mathbb{E}[\psi(\max_i |\bar{x}_{i,n}|)] + 2\mathcal{R}_n$. -/
theorem symmetrization_bounded_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U)
    {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ 1)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        boundedRemainder ρ ρStar U (N * b) ψ' ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
        2 * boundedRemainder ρ ρStar U (N * b) ψ' := by
  intro ρ ρStar
  have hdist : kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε) ≤ ρ + ρStar := by
    calc kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε)
        ≤ kolmogorovMaxDist μ (normPartialSum x) XGauss +
            kolmogorovMaxDist μ XGauss (normBlockPartialSum x ε) :=
          kolmogorovMaxDist_triangle (normPartialSum x) XGauss (normBlockPartialSum x ε)
      _ = ρ + ρStar := by
          rw [kolmogorovMaxDist_symm μ XGauss (normBlockPartialSum x ε)]
  have hrem_eq : boundedRemainder (ρ + ρStar) 0 U (N * b) ψ' =
      boundedRemainder ρ ρStar U (N * b) ψ' := by
    simp [boundedRemainder_def]
  rw [← hrem_eq]
  exact symmetrization_bounded_lower_of_dist_le hN hb hU hψ hx_meas hx_bound hε_meas hε_bound hdist

/-- Proposition 2.1 (`\label{prop:symm_dep_convex_bound}`): two-sided symmetrization inequality
for bounded dependent random vectors with bounded multipliers $|\varepsilon_l| \le 1$ a.s.:
$\mathbb{E}\psi(\max_i |\bar{x}_{i,n}|) \le
\mathbb{E}\psi(\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n} \varepsilon_l \mathcal{S}_{n,l}(i)|) +
\mathcal{R}_n \le \mathbb{E}\psi(\max_i |\bar{x}_{i,n}|) + 2\mathcal{R}_n$. -/
theorem symmetrization_bounded {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U)
    {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ 1)
    (XGauss : Fin p → Ω → ℝ) :
    let ρ := kolmogorovMaxDist μ (normPartialSum x) XGauss
    let ρStar := kolmogorovMaxDist μ (normBlockPartialSum x ε) XGauss
    ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        boundedRemainder ρ ρStar U (N * b) ψ' ∧
    ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ +
        boundedRemainder ρ ρStar U (N * b) ψ' ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ +
        2 * boundedRemainder ρ ρStar U (N * b) ψ' := by
  have hint_symm : Integrable (fun ω ↦ ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) μ :=
    integrable_loss_of_le hU hψ
      (aemeasurable_coordMaxAbs (aemeasurable_symmSampleMean hx_meas hε_meas))
      (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _)
      (symmSampleMean_coordMaxAbs_ae_le hN hb hx_bound hε_bound)
  exact ⟨symmetrization_bounded_upper hN hb hU hψ hx_meas hx_bound hε_meas hint_symm XGauss,
    symmetrization_bounded_lower hN hb hU hψ hx_meas hx_bound hε_meas hε_bound XGauss⟩

/-- Remark 2.2 (evaluation for power loss $\psi(x) = x^q$, $q \ge 1$):
$\mathcal{R}_n = (\rho_n + \rho_n^*)\mathcal{U}_n^q$. -/
theorem boundedRemainder_rpow_eq {ρ ρStar U q : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (hU : 0 ≤ U) (hq : 1 ≤ q) :
    boundedRemainder ρ ρStar U n (fun x ↦ q * x ^ (q - 1)) = (ρ + ρStar) * U ^ q :=
  boundedRemainder_eq hn hU (hasLossDeriv_rpow hq)

/-- Remark 2.2 (asymptotic vanishing rate for $\psi(x) = x^q$, $q \ge 1$):
if $g_n > 0$ eventually and $\rho_n + \rho_n^* = o((\mathcal{U}_n^q g_n)^{-1})$, then
$\mathcal{R}_n = o(1/g_n)$. -/
theorem boundedRemainder_rpow_isLittleO {ρ ρStar U g : ℕ → ℝ} {q : ℝ}
    (hq : 1 ≤ q) (hU : ∀ n, 0 ≤ U n) (hg : ∀ᶠ n in atTop, 0 < g n)
    (hρ : (fun n ↦ ρ n + ρStar n) =o[atTop] (fun n ↦ (U n ^ q * g n)⁻¹)) :
    (fun n ↦ boundedRemainder (ρ n) (ρStar n) (U n) n (fun x ↦ q * x ^ (q - 1))) =o[atTop]
      (fun n ↦ (g n)⁻¹) := by
  rw [isLittleO_iff] at hρ ⊢
  intro c hc
  filter_upwards [hρ hc, hg, eventually_ge_atTop 1] with n hn_bound hg_pos hn1
  rw [boundedRemainder_rpow_eq hn1 (hU n) hq, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (hU n) q)]
  rcases eq_or_lt_of_le (Real.rpow_nonneg (hU n) q) with hUq0 | hUq_pos
  · rw [← hUq0, mul_zero]
    exact mul_nonneg hc.le (norm_nonneg _)
  · calc |ρ n + ρStar n| * U n ^ q
        ≤ (c * ‖(U n ^ q * g n)⁻¹‖) * U n ^ q :=
          mul_le_mul_of_nonneg_right hn_bound hUq_pos.le
      _ = c * (|(U n ^ q)⁻¹| * |(g n)⁻¹| * U n ^ q) := by
          rw [Real.norm_eq_abs, mul_inv, abs_mul]; ring
      _ = c * ‖(g n)⁻¹‖ := by
          rw [abs_of_nonneg (inv_nonneg.mpr hUq_pos.le), Real.norm_eq_abs]
          have hcancel : (U n ^ q)⁻¹ * |(g n)⁻¹| * U n ^ q = |(g n)⁻¹| := by
            calc (U n ^ q)⁻¹ * |(g n)⁻¹| * U n ^ q
                = ((U n ^ q)⁻¹ * U n ^ q) * |(g n)⁻¹| := by ring
              _ = |(g n)⁻¹| := by rw [inv_mul_cancel₀ hUq_pos.ne', one_mul]
          rw [hcancel]

/-- Remark 2.3 (direct Kolmogorov remainder $\breve{\mathcal{R}}_n$):
replaces $\rho_n + \rho_n^*$ in Proposition 2.1 by the direct Kolmogorov distance
$\sup_{z \ge 0} |\mathbb{P}(\max_i |\mathcal{X}_n(i)| \le z) -
\mathbb{P}(\max_i |\mathcal{X}_n^*(i)| \le z)|$. -/
theorem symmetrization_bounded_direct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U)
    {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ 1) :
    let Rbreve :=
      boundedRemainder (kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε))
        0 U (N * b) ψ'
    ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ + Rbreve ∧
    ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ + Rbreve ≤
      ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ + 2 * Rbreve := by
  have hint_symm : Integrable (fun ω ↦ ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω))) μ :=
    integrable_loss_of_le hU hψ
      (aemeasurable_coordMaxAbs (aemeasurable_symmSampleMean hx_meas hε_meas))
      (Filter.Eventually.of_forall fun _ ↦ coordMaxAbs_nonneg _)
      (symmSampleMean_coordMaxAbs_ae_le hN hb hx_bound hε_bound)
  exact ⟨symmetrization_bounded_upper_of_dist_le hN hb hU hψ hx_meas hx_bound hε_meas hint_symm
      le_rfl,
    symmetrization_bounded_lower_of_dist_le hN hb hU hψ hx_meas hx_bound hε_meas hε_bound le_rfl⟩

/-- Remark 2.3 (exact symmetrization when $\breve{\mathcal{R}}_n = 0$):
when $\mathcal{X}_n$ and $\mathcal{X}_n^*$ have identical coordinate-maximum law
($\sup_{z \ge 0} |\mathbb{P}(\max_i |\mathcal{X}_n(i)| \le z) -
\mathbb{P}(\max_i |\mathcal{X}_n^*(i)| \le z)| = 0$),
$\mathbb{E}\psi(\max_i |\bar{x}_{i,n}|) =
\mathbb{E}\psi(\max_i |n^{-1}\sum_{l=1}^{\mathcal{N}_n} \varepsilon_l \mathcal{S}_{n,l}(i)|)$. -/
theorem symmetrization_exact_of_kolmogorov_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {N b p : ℕ} (hN : 1 ≤ N) (hb : 1 ≤ b) [NeZero p]
    {U : ℝ} (hU : 0 ≤ U) {ψ ψ' : ℝ → ℝ} (hψ : HasLossDeriv ψ ψ')
    {x : Fin p → Fin (N * b) → Ω → ℝ}
    (hx_meas : ∀ i t, AEMeasurable (x i t) μ)
    (hx_bound : ∀ i t, ∀ᵐ ω ∂μ, |x i t ω| ≤ U)
    {ε : Fin N → Ω → ℝ}
    (hε_meas : ∀ l, AEMeasurable (ε l) μ)
    (hε_bound : ∀ l, ∀ᵐ ω ∂μ, |ε l ω| ≤ 1)
    (hzero : kolmogorovMaxDist μ (normPartialSum x) (normBlockPartialSum x ε) = 0) :
    ∫ ω, ψ (coordMaxAbs (fun i ↦ sampleMean x i ω)) ∂μ =
      ∫ ω, ψ (coordMaxAbs (fun i ↦ symmSampleMean x ε i ω)) ∂μ := by
  have hdir := symmetrization_bounded_direct hN hb hU hψ hx_meas hx_bound hε_meas hε_bound
  dsimp only at hdir
  rw [hzero] at hdir
  have hrem0 : boundedRemainder 0 0 U (N * b) ψ' = 0 := by simp [boundedRemainder_def]
  rw [hrem0, add_zero, mul_zero, add_zero] at hdir
  exact le_antisymm hdir.1 hdir.2

end BoundedSymmetrization

end Papers.arxiv_2506_00547
