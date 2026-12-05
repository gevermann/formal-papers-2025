module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max Engelstein, Ignasi Guillén-Mola,
   "Unique continuation for locally uniformly distributed measures", arXiv:2501.13869,
   https://arxiv.org/abs/2501.13869v2, DOI: https://doi.org/10.1007/s12220-025-01978-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_13869.Defs
public import Papers.arxiv_2501_13869.StrongUCP

import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

/-!
# Weak Unique Continuation for Locally Uniformly Distributed Measures

Formalizes Theorem `c:WUCP` (Weak Unique Continuation) and its proof in Section `s:WUCP`
(`arXiv:2501.13869v2`):

1. **Kirchheim--Preiss density proportionality on a flat ball**:
   - `restrict_ball_eq_smul_hausdorff_of_locallyUniformlyDistributed` and
     `measure_eq_mul_hausdorff_of_subset_ball`: if `μ` is locally uniformly distributed and
     `B(z₀, r₀) ∩ μ.support = B(z₀, r₀) ∩ P` for a $k$-dimensional affine subspace `P` with
     `z₀ ∈ μ.support` and `0 < r₀`, then Besicovitch differentiation against
     `μ.restrict B(z₀, r₀) + (μHE[k].restrict P).restrict B(z₀, r₀)` forces a constant density
     ratio `0 < K₀ < 1`, hence `μ = c • μHE[k]|_{supp μ}` on `B(z₀, r₀)` for `c = K₀/(1 - K₀) > 0`.
2. **Global small-scale uniform density and rescaling**:
   - `measure_ball_eq_of_locallyUniformlyDistributed`: using `r₁ = min r₀ 1` and `ρ = r₁ / 4`,
     locally uniformly distributed invariance propagates `μ(B(x, s)) = c w_k s^k` to all
     `x ∈ μ.support` and `0 < s ≤ ρ`.
   - Rescaling by `y ↦ ρ⁻¹ • y` produces a locally $k$-uniform measure `μ̃` that is flat on
     `B(ρ⁻¹ • z₀, 4)`, allowing `strong_unique_continuation` and
     `strong_unique_continuation_measure` to apply.
   - `connectedComponentIn_image_homeomorph`: connected components commute with homeomorphisms.
3. **Headline Weak Unique Continuation Theorems (`c:WUCP`) and non-vacuity**:
   - `weak_unique_continuation_measure`, `weak_unique_continuation`,
     `weak_unique_continuation_existsUnique`, and `weak_unique_continuation_nonvacuity_witness`.

## Source correspondence (`main.tex`, `arXiv:2501.13869v2`)

- Section `sec:intro`, Theorem `c:WUCP`: `weak_unique_continuation`,
  `weak_unique_continuation_existsUnique`.
- Section `s:WUCP`, Eq. `(eq:mu is integral limit of mu and Lebesgue)` and
  Eq. `(mu is in fact hausdorff)`:
  `restrict_ball_eq_smul_hausdorff_of_locallyUniformlyDistributed`,
  `measure_eq_mul_hausdorff_of_subset_ball`.
- Section `s:WUCP`, global uniform density and rescaled locally `k`-uniform measure `μ̃`:
  `measure_ball_eq_of_locallyUniformlyDistributed`, `weak_unique_continuation_measure`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_13869

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Pointwise Topology

section KirchheimPreissProportionality

private lemma isFiniteMeasure_restrict_ball {E : Type*} [PseudoMetricSpace E] [ProperSpace E]
    [MeasurableSpace E] {μ : Measure E} [IsLocallyFiniteMeasure μ] (z₀ : E) (r₀ : ℝ) :
    IsFiniteMeasure (μ.restrict (Metric.ball z₀ r₀)) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact _root_.MeasureTheory.measure_ball_lt_top

private lemma support_smul_of_ne_zero {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) {c : ℝ≥0∞} (hc : c ≠ 0) :
    (c • μ).support = μ.support := by
  ext x
  simp only [Measure.mem_support_iff_forall, smul_apply, smul_eq_mul, ENNReal.mul_pos_iff]
  exact ⟨fun h U hU ↦ (h U hU).2, fun h U hU ↦ ⟨pos_iff_ne_zero.mpr hc, h U hU⟩⟩

private lemma support_map_homeomorph {α β : Type*} [TopologicalSpace α] [MeasurableSpace α]
    [BorelSpace α] [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    (μ : Measure α) (e : α ≃ₜ β) :
    (μ.map e).support = e '' μ.support := by
  ext y
  have heq : (e.symm y ∈ μ.support) ↔ y ∈ (μ.map e).support := by
    rw [Measure.mem_support_iff_forall, Measure.mem_support_iff_forall]
    constructor
    · intro hx U hU
      have hpre : e ⁻¹' U ∈ 𝓝 (e.symm y) :=
        e.continuous.continuousAt.preimage_mem_nhds (by simpa using hU)
      obtain ⟨V, hVsub, hVopen, hyV⟩ := _root_.mem_nhds_iff.mp hpre
      have hVpos : 0 < μ V := hx V (hVopen.mem_nhds hyV)
      have heVopen : IsOpen (e '' V) := e.isOpenMap V hVopen
      have heVsub : e '' V ⊆ U := by
        rintro _ ⟨x, hxV, rfl⟩
        exact hVsub hxV
      calc
        0 < μ V := hVpos
        _ = μ (e ⁻¹' (e '' V)) := by rw [e.injective.preimage_image]
        _ = (μ.map e) (e '' V) :=
          (Measure.map_apply e.continuous.measurable heVopen.measurableSet).symm
        _ ≤ (μ.map e) U := measure_mono heVsub
    · intro hy U hU
      obtain ⟨V, hVsub, hVopen, hyV⟩ := _root_.mem_nhds_iff.mp hU
      have hV'open : IsOpen (e '' V) := e.isOpenMap V hVopen
      have hV'nhds : e '' V ∈ 𝓝 y := hV'open.mem_nhds ⟨e.symm y, hyV, e.apply_symm_apply y⟩
      have hpos : 0 < (μ.map e) (e '' V) := hy (e '' V) hV'nhds
      rw [Measure.map_apply e.continuous.measurable hV'open.measurableSet,
        e.injective.preimage_image] at hpos
      exact hpos.trans_le (measure_mono hVsub)
  constructor
  · intro hy
    exact ⟨e.symm y, heq.mpr hy, e.apply_symm_apply y⟩
  · rintro ⟨x, hx, rfl⟩
    exact heq.mp (by simpa using hx)

/-- **Kirchheim--Preiss local proportionality**: if `μ` is locally uniformly distributed and
`Metric.ball z₀ r₀ ∩ μ.support = Metric.ball z₀ r₀ ∩ (P : Set E)` for a $k$-dimensional affine
subspace `P` with `z₀ ∈ μ.support` and `0 < r₀`, then there exists `0 < c` such that
`μ.restrict (Metric.ball z₀ r₀) = ENNReal.ofReal c • ((μHE[k] : Measure E).restrict ((P : Set E) ∩
Metric.ball z₀ r₀))`. -/
theorem restrict_ball_eq_smul_hausdorff_of_locallyUniformlyDistributed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformlyDistributedMeasure μ)
    {P : AffineSubspace ℝ E} (hk : Module.finrank ℝ P.direction = k)
    {z₀ : E} (hz₀ : z₀ ∈ μ.support) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hflat : Metric.ball z₀ r₀ ∩ μ.support = Metric.ball z₀ r₀ ∩ (P : Set E)) :
    ∃ c : ℝ, 0 < c ∧
      μ.restrict (Metric.ball z₀ r₀) =
        ENNReal.ofReal c •
          ((μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball z₀ r₀)) := by
  have hz₀P : z₀ ∈ (P : Set E) := by
    have hmem : z₀ ∈ Metric.ball z₀ r₀ ∩ μ.support := ⟨Metric.mem_ball_self hr₀, hz₀⟩
    rw [hflat] at hmem
    exact hmem.2
  let μ₀ : Measure E := μ.restrict (Metric.ball z₀ r₀)
  let ν : Measure E := (μHE[k] : Measure E).restrict (P : Set E)
  let ν₀ : Measure E := ν.restrict (Metric.ball z₀ r₀)
  let l : Measure E := μ₀ + ν₀
  let T : Set E := Metric.ball z₀ r₀ ∩ μ.support
  have hν_unif : IsLocallyUniformMeasure k ν :=
    isLocallyUniformMeasure_euclideanHausdorffMeasure_affineSubspace P hk
  have hν_supp : ν.support = (P : Set E) := support_restrict_affineSubspace_hausdorff P hk
  have hμ_lf : IsLocallyFiniteMeasure μ := hμ.isLocallyFiniteMeasure
  have hν_lf : IsLocallyFiniteMeasure ν := hν_unif.isLocallyFiniteMeasure
  have hμ₀_fin : IsFiniteMeasure μ₀ := isFiniteMeasure_restrict_ball z₀ r₀
  have hν₀_fin : IsFiniteMeasure ν₀ := isFiniteMeasure_restrict_ball z₀ r₀
  have hl_fin : IsFiniteMeasure l := inferInstance
  have hT_meas : MeasurableSet T :=
    Metric.isOpen_ball.measurableSet.inter Measure.isClosed_support.measurableSet
  have hP_meas : MeasurableSet (P : Set E) := P.isClosed_of_finiteDimensional.measurableSet
  have hl_compl : l Tᶜ = 0 := by
    have hμ₀_compl : μ₀ Tᶜ = 0 := by
      rw [Measure.restrict_apply hT_meas.compl]
      have hsub : Tᶜ ∩ Metric.ball z₀ r₀ ⊆ μ.supportᶜ := fun y ⟨hyT, hyb⟩ hys ↦ hyT ⟨hyb, hys⟩
      exact measure_mono_null hsub Measure.measure_compl_support
    have hν₀_compl : ν₀ Tᶜ = 0 := by
      rw [Measure.restrict_apply hT_meas.compl]
      have hsub : Tᶜ ∩ Metric.ball z₀ r₀ ⊆ (P : Set E)ᶜ := fun y ⟨hyT, hyb⟩ hyP ↦ by
        apply hyT
        change y ∈ Metric.ball z₀ r₀ ∩ μ.support
        rw [hflat]
        exact ⟨hyb, hyP⟩
      have hν_compl : ν (P : Set E)ᶜ = 0 := by
        dsimp only [ν]
        rw [Measure.restrict_apply hP_meas.compl, Set.compl_inter_self, measure_empty]
      exact measure_mono_null hsub hν_compl
    simp only [l, add_apply, hμ₀_compl, hν₀_compl, add_zero]
  have hl_T : ∀ᵐ y ∂l, y ∈ T := by
    rw [ae_iff]
    exact hl_compl
  have hμ₀_le : μ₀ ≤ l := Measure.le_add_right le_rfl
  have hμ₀_ac : μ₀ ≪ l := Measure.absolutelyContinuous_of_le hμ₀_le
  let K : E → ℝ≥0∞ := μ₀.rnDeriv l
  have hμ₀_wd : μ₀ = l.withDensity K := by
    have hdec := Measure.haveLebesgueDecomposition_add μ₀ l
    rw [Measure.singularPart_eq_zero_of_ac hμ₀_ac, zero_add] at hdec
    exact hdec
  have hbes : ∀ᵐ y ∂l,
      Tendsto (fun s ↦ μ₀ (Metric.closedBall y s) / l (Metric.closedBall y s))
        (𝓝[>] 0) (𝓝 (K y)) :=
    Besicovitch.ae_tendsto_rnDeriv μ₀ l
  have hμ₀_pos : 0 < μ₀ Set.univ := by
    rw [Measure.restrict_apply_univ]
    exact (Measure.mem_support_iff_forall _).mp hz₀ (Metric.ball z₀ r₀)
      (Metric.ball_mem_nhds z₀ hr₀)
  have hfreq : ∃ᵐ y ∂l, K y ≠ 0 := by
    intro hzero
    have hae : K =ᵐ[l] 0 := by
      filter_upwards [hzero] with y hy
      simpa using hy
    have hμ₀_zero : μ₀ = 0 := by
      rw [hμ₀_wd, MeasureTheory.withDensity_congr_ae hae, MeasureTheory.withDensity_zero]
    simp [hμ₀_zero] at hμ₀_pos
  obtain ⟨y₀, hK₀_ne, hy₀T, htend₀⟩ := (hfreq.and_eventually (hl_T.and hbes)).exists
  have hK₀_le1 : K y₀ ≤ 1 := by
    refine le_of_tendsto htend₀ (Eventually.of_forall fun s ↦ ?_)
    exact ENNReal.div_le_of_le_mul' (by simpa using hμ₀_le (Metric.closedBall y₀ s))
  have hK₀_lt_top : K y₀ < ⊤ := hK₀_le1.trans_lt ENNReal.one_lt_top
  have hK_ae : K =ᵐ[l] fun _ ↦ K y₀ := by
    filter_upwards [hl_T, hbes] with y hyT htendy
    rcases hyT with ⟨hy_ball, hy_supp⟩
    rcases hy₀T with ⟨hy₀_ball, hy₀_supp⟩
    have hyP : y ∈ ν.support := by
      rw [hν_supp]
      have hmem : y ∈ Metric.ball z₀ r₀ ∩ μ.support := ⟨hy_ball, hy_supp⟩
      rw [hflat] at hmem
      exact hmem.2
    have hy₀P : y₀ ∈ ν.support := by
      rw [hν_supp]
      have hmem : y₀ ∈ Metric.ball z₀ r₀ ∩ μ.support := ⟨hy₀_ball, hy₀_supp⟩
      rw [hflat] at hmem
      exact hmem.2
    let δ : ℝ := min (min (r₀ - dist y z₀) (r₀ - dist y₀ z₀)) 1
    have hδ : 0 < δ :=
      lt_min (lt_min (sub_pos.mpr (Metric.mem_ball.mp hy_ball))
        (sub_pos.mpr (Metric.mem_ball.mp hy₀_ball))) one_pos
    have hev :
        (fun s ↦ μ₀ (Metric.closedBall y s) / l (Metric.closedBall y s)) =ᶠ[𝓝[>] 0]
          fun s ↦ μ₀ (Metric.closedBall y₀ s) / l (Metric.closedBall y₀ s) := by
      filter_upwards [Ioo_mem_nhdsGT hδ] with s ⟨hs0, hsδ⟩
      have hsy : s < r₀ - dist y z₀ :=
        hsδ.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hsy₀ : s < r₀ - dist y₀ z₀ :=
        hsδ.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hs1 : s < 1 := hsδ.trans_le (min_le_right _ _)
      have hcb_y : Metric.closedBall y s ⊆ Metric.ball z₀ r₀ := fun w hw ↦ by
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball]
        linarith [dist_triangle w y z₀]
      have hcb_y₀ : Metric.closedBall y₀ s ⊆ Metric.ball z₀ r₀ := fun w hw ↦ by
        rw [Metric.mem_closedBall] at hw
        rw [Metric.mem_ball]
        linarith [dist_triangle w y₀ z₀]
      have hμ_eq : μ₀ (Metric.closedBall y s) = μ₀ (Metric.closedBall y₀ s) := by
        rw [Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hcb_y,
          Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hcb_y₀]
        exact hμ.closedBall_eq hy_supp hy₀_supp hs0 hs1
      have hν_y : ν₀ (Metric.closedBall y s) = ν (Metric.closedBall y s) := by
        rw [Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hcb_y]
      have hν_y₀ : ν₀ (Metric.closedBall y₀ s) = ν (Metric.closedBall y₀ s) := by
        rw [Measure.restrict_apply measurableSet_closedBall, Set.inter_eq_left.mpr hcb_y₀]
      have hν_eq : ν₀ (Metric.closedBall y s) = ν₀ (Metric.closedBall y₀ s) := by
        rw [hν_y, hν_y₀, hν_unif.closedBall_eq hyP hs0 hs1,
          hν_unif.closedBall_eq hy₀P hs0 hs1]
      have hl_eq : l (Metric.closedBall y s) = l (Metric.closedBall y₀ s) := by
        simp only [l, add_apply, hμ_eq, hν_eq]
      rw [hμ_eq, hl_eq]
    exact tendsto_nhds_unique htendy (htend₀.congr' hev.symm)
  have hμ₀_smul : μ₀ = K y₀ • l := by
    rw [hμ₀_wd, MeasureTheory.withDensity_congr_ae hK_ae, MeasureTheory.withDensity_const]
  have hK₀_lt1 : K y₀ < 1 := by
    refine lt_of_le_of_ne hK₀_le1 ?_
    intro hK₁
    have htest : μ₀ Set.univ = μ₀ Set.univ + ν₀ Set.univ := by
      have h := congrArg (fun m : Measure E ↦ m Set.univ) hμ₀_smul
      simpa [l, hK₁] using h
    have hν₀_zero : ν₀ Set.univ = 0 :=
      WithTop.add_left_cancel (measure_ne_top μ₀ Set.univ) (htest.symm.trans (add_zero _).symm)
    have hν₀_pos : 0 < ν₀ Set.univ := by
      rw [Measure.restrict_apply_univ]
      exact (Measure.mem_support_iff_forall _).mp (hν_supp ▸ hz₀P)
        (Metric.ball z₀ r₀) (Metric.ball_mem_nhds z₀ hr₀)
    exact (hν₀_zero ▸ hν₀_pos).false
  let K₀ : ℝ := (K y₀).toReal
  have hK₀_pos_real : 0 < K₀ := ENNReal.toReal_pos hK₀_ne hK₀_lt_top.ne
  have hK₀_lt1_real : K₀ < 1 := by
    simpa [K₀, ENNReal.toReal_one] using ENNReal.toReal_strict_mono ENNReal.one_ne_top hK₀_lt1
  let c : ℝ := K₀ / (1 - K₀)
  have hc_pos : 0 < c := div_pos hK₀_pos_real (sub_pos.mpr hK₀_lt1_real)
  refine ⟨c, hc_pos, ?_⟩
  have hμ₀_eq_cν₀ : μ₀ = ENNReal.ofReal c • ν₀ := by
    ext A _
    have hA_eq : μ₀ A = K y₀ * (μ₀ A + ν₀ A) := by
      have h := congrArg (fun m : Measure E ↦ m A) hμ₀_smul
      simpa [l, mul_add] using h
    have hμ₀A_ne : μ₀ A ≠ ⊤ := measure_ne_top μ₀ A
    have hν₀A_ne : ν₀ A ≠ ⊤ := measure_ne_top ν₀ A
    have htoReal : (μ₀ A).toReal = K₀ * ((μ₀ A).toReal + (ν₀ A).toReal) := by
      have h := congrArg ENNReal.toReal hA_eq
      rwa [ENNReal.toReal_mul, ENNReal.toReal_add hμ₀A_ne hν₀A_ne] at h
    have h1K : (1 - K₀) * (μ₀ A).toReal = K₀ * (ν₀ A).toReal := by linarith
    have h1K_ne : 1 - K₀ ≠ 0 := sub_ne_zero.mpr hK₀_lt1_real.ne'
    have htoReal_mul : (μ₀ A).toReal = c * (ν₀ A).toReal := by
      dsimp only [c]
      rw [div_mul_eq_mul_div, ← h1K, mul_div_cancel_left₀ _ h1K_ne]
    rw [smul_apply, smul_eq_mul, ← ENNReal.ofReal_toReal hμ₀A_ne, htoReal_mul,
      ENNReal.ofReal_mul hc_pos.le, ENNReal.ofReal_toReal hν₀A_ne]
  have hν₀_res : ν₀ = (μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball z₀ r₀) := by
    dsimp only [ν₀, ν]
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, Set.inter_comm]
  rwa [hν₀_res] at hμ₀_eq_cν₀

/-- Pointwise evaluation of `restrict_ball_eq_smul_hausdorff_of_locallyUniformlyDistributed`
on measurable subsets of `Metric.ball z₀ r₀`, matching Eq. `(mu is in fact hausdorff)`. -/
theorem measure_eq_mul_hausdorff_of_subset_ball
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} {P : AffineSubspace ℝ E}
    {z₀ : E} {r₀ : ℝ} {c : ℝ}
    (hflat : Metric.ball z₀ r₀ ∩ μ.support = Metric.ball z₀ r₀ ∩ (P : Set E))
    (hres : μ.restrict (Metric.ball z₀ r₀) =
      ENNReal.ofReal c •
        ((μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball z₀ r₀)))
    {A : Set E} (hA_meas : MeasurableSet A) (hA_sub : A ⊆ Metric.ball z₀ r₀) :
    μ A = ENNReal.ofReal c * ((μHE[k] : Measure E).restrict μ.support) A := by
  have hL : μ A = (μ.restrict (Metric.ball z₀ r₀)) A := by
    rw [Measure.restrict_apply hA_meas, Set.inter_eq_left.mpr hA_sub]
  have hset : A ∩ ((P : Set E) ∩ Metric.ball z₀ r₀) = A ∩ μ.support := by
    ext y
    simp only [Set.mem_inter_iff]
    constructor
    · rintro ⟨hyA, hyP, hyb⟩
      have hmem : y ∈ Metric.ball z₀ r₀ ∩ (P : Set E) := ⟨hyb, hyP⟩
      rw [← hflat] at hmem
      exact ⟨hyA, hmem.2⟩
    · rintro ⟨hyA, hys⟩
      have hmem : y ∈ Metric.ball z₀ r₀ ∩ μ.support := ⟨hA_sub hyA, hys⟩
      rw [hflat] at hmem
      exact ⟨hyA, hmem.2, hA_sub hyA⟩
  rw [hL, hres, smul_apply, smul_eq_mul,
    Measure.restrict_apply hA_meas, Measure.restrict_apply hA_meas, hset]

end KirchheimPreissProportionality

section GlobalUniformDensityAndRescaling

/-- Global small-scale uniform density: under the assumptions and constant `c` of
`restrict_ball_eq_smul_hausdorff_of_locallyUniformlyDistributed`, setting `ρ := min r₀ 1 / 4`,
every `x ∈ μ.support` and `0 < s ≤ ρ` satisfy `μ (Metric.ball x s) = ENNReal.ofReal (c *
ballVolume k * s ^ k)`. -/
theorem measure_ball_eq_of_locallyUniformlyDistributed
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {k : ℕ} {μ : Measure E} (hμ : IsLocallyUniformlyDistributedMeasure μ)
    {P : AffineSubspace ℝ E} (hk : Module.finrank ℝ P.direction = k)
    {z₀ : E} (hz₀ : z₀ ∈ μ.support) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hflat : Metric.ball z₀ r₀ ∩ μ.support = Metric.ball z₀ r₀ ∩ (P : Set E))
    {c : ℝ} (hc : 0 < c)
    (hres : μ.restrict (Metric.ball z₀ r₀) =
      ENNReal.ofReal c •
        ((μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball z₀ r₀)))
    {x : E} (hx : x ∈ μ.support) {s : ℝ} (hs0 : 0 < s) (hsρ : s ≤ min r₀ 1 / 4) :
    μ (Metric.ball x s) = ENNReal.ofReal (c * ballVolume k * s ^ k) := by
  have hz₀P : z₀ ∈ (P : Set E) := by
    have hmem : z₀ ∈ Metric.ball z₀ r₀ ∩ μ.support := ⟨Metric.mem_ball_self hr₀, hz₀⟩
    rw [hflat] at hmem
    exact hmem.2
  have hs1 : s ≤ 1 := by
    have hle : min r₀ 1 / 4 ≤ 1 := by linarith [min_le_right r₀ 1]
    exact hsρ.trans hle
  have hsr₀ : s < r₀ := by
    have hle : min r₀ 1 / 4 ≤ r₀ / 4 := by linarith [min_le_left r₀ 1]
    linarith [hsρ.trans hle]
  have hball_sub : Metric.ball z₀ s ⊆ Metric.ball z₀ r₀ := Metric.ball_subset_ball hsr₀.le
  have hν_unif : IsLocallyUniformMeasure k ((μHE[k] : Measure E).restrict (P : Set E)) :=
    isLocallyUniformMeasure_euclideanHausdorffMeasure_affineSubspace P hk
  have hz₀_ν : z₀ ∈ ((μHE[k] : Measure E).restrict (P : Set E)).support := by
    rwa [support_restrict_affineSubspace_hausdorff P hk]
  have hν_ball :
      ((μHE[k] : Measure E).restrict ((P : Set E) ∩ Metric.ball z₀ r₀)) (Metric.ball z₀ s) =
        ENNReal.ofReal (EuclideanSpace.unitBallVolume k * s ^ k) := by
    have hsub_inter : Metric.ball z₀ s ∩ ((P : Set E) ∩ Metric.ball z₀ r₀) =
        Metric.ball z₀ s ∩ (P : Set E) := by
      ext y
      simp only [Set.mem_inter_iff]
      exact ⟨fun ⟨hys, hyP, _⟩ ↦ ⟨hys, hyP⟩, fun ⟨hys, hyP⟩ ↦ ⟨hys, hyP, hball_sub hys⟩⟩
    rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, hsub_inter,
      ← Measure.restrict_apply Metric.isOpen_ball.measurableSet]
    exact hν_unif z₀ hz₀_ν s hs0 hs1
  calc
    μ (Metric.ball x s) = μ (Metric.ball z₀ s) := (hμ x hx z₀ hz₀ s hs0 hs1).2.1
    _ = (μ.restrict (Metric.ball z₀ r₀)) (Metric.ball z₀ s) := by
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet, Set.inter_eq_left.mpr hball_sub]
    _ = ENNReal.ofReal c * ENNReal.ofReal (EuclideanSpace.unitBallVolume k * s ^ k) := by
      rw [hres, smul_apply, smul_eq_mul, hν_ball]
    _ = ENNReal.ofReal (c * ballVolume k * s ^ k) := by
      rw [← ENNReal.ofReal_mul hc.le, ballVolume_def, mul_assoc]

private noncomputable def scaleCLE {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) : E ≃L[ℝ] E where
  toFun := fun x ↦ r • x
  invFun := fun x ↦ r⁻¹ • x
  left_inv := fun x ↦ by simp [smul_smul, hr]
  right_inv := fun x ↦ by simp [smul_smul, hr]
  map_add' := fun x y ↦ smul_add r x y
  map_smul' := fun c x ↦ smul_comm r c x
  continuous_toFun := continuous_const.smul continuous_id
  continuous_invFun := continuous_const.smul continuous_id

private lemma scaleCLE_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) (x : E) : scaleCLE hr x = r • x := rfl

private lemma scaleCLE_symm_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℝ} (hr : r ≠ 0) (x : E) : (scaleCLE hr).symm x = r⁻¹ • x := rfl

private lemma preimage_scaleCLE_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} (hρ : 0 < ρ) (w : E) (r : ℝ) :
    scaleCLE (inv_ne_zero hρ.ne') ⁻¹' Metric.ball w r =
      Metric.ball ((scaleCLE (inv_ne_zero hρ.ne')).symm w) (ρ * r) := by
  ext y
  have hρ_inv : 0 < ρ⁻¹ := inv_pos.mpr hρ
  simp only [Set.mem_preimage, Metric.mem_ball, dist_eq_norm, scaleCLE_apply, scaleCLE_symm_apply,
    inv_inv]
  have hsub : ρ⁻¹ • y - w = ρ⁻¹ • (y - ρ • w) := by
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  rw [hsub, norm_smul, Real.norm_of_nonneg hρ_inv.le, inv_mul_lt_iff₀ hρ]

/-- Homeomorphisms preserve connected components of subsets: `connectedComponentIn (f '' S) (f z)
= f '' connectedComponentIn S z`. -/
theorem connectedComponentIn_image_homeomorph {α β : Type*}
    [TopologicalSpace α] [TopologicalSpace β]
    (f : α ≃ₜ β) (S : Set α) (z : α) :
    connectedComponentIn (f '' S) (f z) = f '' connectedComponentIn S z := by
  by_cases hz : z ∈ S
  · apply Set.Subset.antisymm
    · intro y hy
      have hy_symm : f.symm y ∈ connectedComponentIn S z := by
        have himg := ContinuousOn.image_connectedComponentIn_subset
          (f := f.symm) (s := f '' S) f.symm.continuous.continuousOn
          (show f z ∈ f '' S from ⟨z, hz, rfl⟩)
        have hmem : f.symm y ∈ f.symm '' connectedComponentIn (f '' S) (f z) := ⟨y, hy, rfl⟩
        have himg' := himg hmem
        simpa [Set.image_image, f.symm_apply_apply] using himg'
      exact ⟨f.symm y, hy_symm, f.apply_symm_apply y⟩
    · exact f.continuous.continuousOn.image_connectedComponentIn_subset hz
  · have hfz : f z ∉ f '' S := by
      rintro ⟨x, hx, hfx⟩
      exact hz (f.injective hfx ▸ hx)
    rw [connectedComponentIn_eq_empty hfz, connectedComponentIn_eq_empty hz, Set.image_empty]

end GlobalUniformDensityAndRescaling

section MainWeakUniqueContinuation

/-- **Weak Unique Continuation (`c:WUCP`, with Hausdorff measure identification)**: if `μ` is a
locally uniformly distributed measure on `ℝ^{n+1}`, `z₀ ∈ μ.support`, `r₀ > 0`, and
`Metric.ball z₀ r₀ ∩ μ.support = Metric.ball z₀ r₀ ∩ (P : Set _)` for a $k$-dimensional affine
subspace `P`, then there exists `0 < c` such that `connectedComponentIn μ.support z₀ = (P : Set _)`
and `μ.restrict (P : Set _) = ENNReal.ofReal c • ((μHE[k] : Measure _).restrict (P : Set _))`. -/
theorem weak_unique_continuation_measure {n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformlyDistributedMeasure μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀ : z₀ ∈ μ.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hk : Module.finrank ℝ P.direction = k)
    (hflat : Metric.ball z₀ r₀ ∩ μ.support =
      Metric.ball z₀ r₀ ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    ∃ c : ℝ, 0 < c ∧
      connectedComponentIn μ.support z₀ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      μ.restrict (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        ENNReal.ofReal c •
          ((μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  obtain ⟨c, hc_pos, hres⟩ :=
    restrict_ball_eq_smul_hausdorff_of_locallyUniformlyDistributed hμ hk hz₀ hr₀ hflat
  let r₁ : ℝ := min r₀ 1
  have hr₁_pos : 0 < r₁ := lt_min hr₀ one_pos
  have hr₁_le : r₁ ≤ r₀ := min_le_left r₀ 1
  let ρ : ℝ := r₁ / 4
  have hρ_pos : 0 < ρ := by positivity
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_inv_ne : ρ⁻¹ ≠ 0 := inv_ne_zero hρ_ne
  let T : EuclideanSpace ℝ (Fin (n + 1)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    scaleCLE hρ_inv_ne
  let T_homeo : EuclideanSpace ℝ (Fin (n + 1)) ≃ₜ EuclideanSpace ℝ (Fin (n + 1)) :=
    T.toHomeomorph
  let T_aff : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    T.toLinearEquiv.toAffineEquiv
  let α : ℝ := c⁻¹ * ρ⁻¹ ^ k
  have hα_pos : 0 < α := by positivity
  let μ_tilde : Measure (EuclideanSpace ℝ (Fin (n + 1))) :=
    ENNReal.ofReal α • (μ.map T_homeo)
  have hμ_tilde_supp : μ_tilde.support = T_homeo '' μ.support := by
    dsimp only [μ_tilde]
    rw [support_smul_of_ne_zero _ (ENNReal.ofReal_pos.mpr hα_pos).ne',
      support_map_homeomorph μ T_homeo]
  have hμ_tilde_unif : IsLocallyUniformMeasure k μ_tilde := by
    intro w hw r hr0 hr1
    rw [hμ_tilde_supp] at hw
    obtain ⟨x, hx, rfl⟩ := hw
    have hpre : T_homeo ⁻¹' Metric.ball (T_homeo x) r = Metric.ball x (ρ * r) := by
      simpa [T_homeo, T] using preimage_scaleCLE_ball hρ_pos (T (x)) r
    have hball_x : μ (Metric.ball x (ρ * r)) =
        ENNReal.ofReal (c * ballVolume k * (ρ * r) ^ k) :=
      measure_ball_eq_of_locallyUniformlyDistributed hμ hk hz₀ hr₀ hflat hc_pos hres hx
        (mul_pos hρ_pos hr0) (mul_le_of_le_one_right hρ_pos.le hr1)
    dsimp only [μ_tilde]
    rw [smul_apply, smul_eq_mul,
      Measure.map_apply T_homeo.continuous.measurable Metric.isOpen_ball.measurableSet,
      hpre, hball_x, ← ENNReal.ofReal_mul hα_pos.le]
    have hval : α * (c * ballVolume k * (ρ * r) ^ k) =
        EuclideanSpace.unitBallVolume k * r ^ k := by
      dsimp only [α]
      rw [mul_pow, inv_pow, ballVolume_def]
      field_simp [hc_pos.ne', hρ_ne]
    rw [hval]
  have hz₀_tilde : T_homeo z₀ ∈ μ_tilde.support := by
    rw [hμ_tilde_supp]
    exact ⟨z₀, hz₀, rfl⟩
  let P_tilde : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) := P.map T_aff.toAffineMap
  have hz₀P : z₀ ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hmem : z₀ ∈ Metric.ball z₀ r₀ ∩ μ.support := ⟨Metric.mem_ball_self hr₀, hz₀⟩
    rw [hflat] at hmem
    exact hmem.2
  have hz₀P_tilde : T_homeo z₀ ∈ P_tilde :=
    AffineSubspace.mem_map.mpr ⟨z₀, hz₀P, rfl⟩
  have hP_tilde_dim : Module.finrank ℝ P_tilde.direction = k := by
    dsimp only [P_tilde]
    rw [AffineSubspace.map_direction]
    change Module.finrank ℝ (Submodule.map T.toLinearEquiv.toLinearMap P.direction) = k
    rw [T.toLinearEquiv.finrank_map_eq, hk]
  have hP_tilde_coe : (P_tilde : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      T_homeo '' (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext y
    simp only [P_tilde, SetLike.mem_coe, AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap,
      T_aff, T_homeo]
    rfl
  have hball4_eq :
      μ_tilde.support ∩ Metric.ball (T_homeo z₀) 4 =
        (P_tilde : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball (T_homeo z₀) 4 := by
    have hpre4 : T_homeo ⁻¹' Metric.ball (T_homeo z₀) 4 = Metric.ball z₀ r₁ := by
      have h4 : ρ * 4 = r₁ := by dsimp only [ρ]; ring
      simpa [T_homeo, T, h4] using preimage_scaleCLE_ball hρ_pos (T z₀) 4
    have himg4 : Metric.ball (T_homeo z₀) 4 = T_homeo '' Metric.ball z₀ r₁ := by
      rw [← hpre4, T_homeo.image_preimage]
    rw [hμ_tilde_supp, hP_tilde_coe, himg4, ← Set.image_inter T_homeo.injective,
      ← Set.image_inter T_homeo.injective]
    congr 1
    calc
      μ.support ∩ Metric.ball z₀ r₁
          = (Metric.ball z₀ r₀ ∩ μ.support) ∩ Metric.ball z₀ r₁ := by
        ext y
        simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨hys, hy1⟩ ↦ ⟨⟨Metric.ball_subset_ball hr₁_le hy1, hys⟩, hy1⟩,
          fun ⟨⟨_, hys⟩, hy1⟩ ↦ ⟨hys, hy1⟩⟩
      _ = (Metric.ball z₀ r₀ ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∩
            Metric.ball z₀ r₁ := by rw [hflat]
      _ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball z₀ r₁ := by
        ext y
        simp only [Set.mem_inter_iff]
        exact ⟨fun ⟨⟨_, hyP⟩, hy1⟩ ↦ ⟨hyP, hy1⟩,
          fun ⟨hyP, hy1⟩ ↦ ⟨⟨Metric.ball_subset_ball hr₁_le hy1, hyP⟩, hy1⟩⟩
  have hH_tilde : HasVanishingMeanCurvatureAt k μ_tilde.support (T_homeo z₀) :=
    hasVanishingMeanCurvatureAt_of_inter_ball_eq_affineSubspace hP_tilde_dim hz₀P_tilde
      (by norm_num) hball4_eq
  obtain ⟨Q, _, hkQ, hQ_conn, hQ_meas⟩ :=
    strong_unique_continuation_measure hμ_tilde_unif hz₀_tilde hH_tilde
  let P' : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1))) :=
    Q.map T_aff.symm.toAffineMap
  have hP'_dim : Module.finrank ℝ P'.direction = k := by
    dsimp only [P']
    rw [AffineSubspace.map_direction]
    change Module.finrank ℝ (Submodule.map T.symm.toLinearEquiv.toLinearMap Q.direction) = k
    rw [T.symm.toLinearEquiv.finrank_map_eq, hkQ]
  have hP'_coe : (P' : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
      T_homeo.symm '' (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    ext y
    simp only [P', SetLike.mem_coe, AffineSubspace.mem_map, AffineEquiv.coe_toAffineMap,
      T_aff, T_homeo]
    rfl
  have hconn_P' :
      connectedComponentIn μ.support z₀ = (P' : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hcomp := connectedComponentIn_image_homeomorph T_homeo μ.support z₀
    rw [← hμ_tilde_supp, hQ_conn] at hcomp
    calc
      connectedComponentIn μ.support z₀
          = T_homeo.symm '' (T_homeo '' connectedComponentIn μ.support z₀) := by
        ext y
        simp
      _ = T_homeo.symm '' (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by rw [← hcomp]
      _ = (P' : Set (EuclideanSpace ℝ (Fin (n + 1)))) := hP'_coe.symm
  have hz₀P' : z₀ ∈ P' := by
    change z₀ ∈ (P' : Set (EuclideanSpace ℝ (Fin (n + 1))))
    rw [← hconn_P']
    exact mem_connectedComponentIn hz₀
  have hP_ball_sub_P' :
      (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∩ Metric.ball z₀ r₀ ⊆
        (P' : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    rw [← hconn_P']
    refine (P.convex.inter (convex_ball z₀ r₀)).isPreconnected.subset_connectedComponentIn
      ⟨hz₀P, Metric.mem_ball_self hr₀⟩ ?_
    intro y hy
    have hmem : y ∈ Metric.ball z₀ r₀ ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      ⟨hy.2, hy.1⟩
    rw [← hflat] at hmem
    exact hmem.2
  have hP_eq_P' : P = P' :=
    eq_affineSubspace_of_inter_ball_subset hk hP'_dim hz₀P hz₀P' hr₀ hP_ball_sub_P'
  have hconn_P :
      connectedComponentIn μ.support z₀ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
    hconn_P'.trans (congrArg SetLike.coe hP_eq_P'.symm)
  have hmeas_P :
      μ.restrict (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        ENNReal.ofReal c •
          ((μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
    have hQ_eq_P_tilde : (Q : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
        (P_tilde : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      have himg : T_homeo '' (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) =
          T_homeo '' (P' : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
        rw [hP_eq_P']
      rw [← hP_tilde_coe, hP'_coe] at himg
      simpa [Set.image_image] using himg.symm
    rw [hQ_eq_P_tilde] at hQ_meas
    ext A hA_meas
    have hTA_meas : MeasurableSet (T_homeo '' A) := by
      have heq : T_homeo '' A = T_homeo.symm ⁻¹' A := by
        ext y
        exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ by simpa using hx,
          fun hy ↦ ⟨T_homeo.symm y, hy, T_homeo.apply_symm_apply y⟩⟩
      rw [heq]
      exact T_homeo.symm.continuous.measurable hA_meas
    have hAP_img : T_homeo '' (A ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
        (T_homeo '' A) ∩ (P_tilde : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      rw [hP_tilde_coe, Set.image_inter T_homeo.injective]
    have hAP_meas :
        MeasurableSet (T_homeo '' (A ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))))) := by
      rw [hAP_img]
      exact hTA_meas.inter P_tilde.isClosed_of_finiteDimensional.measurableSet
    have hLHS :
        ENNReal.ofReal α * (μ.restrict (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) A =
          μ_tilde.restrict (P_tilde : Set (EuclideanSpace ℝ (Fin (n + 1)))) (T_homeo '' A) := by
      rw [Measure.restrict_apply hA_meas, Measure.restrict_apply hTA_meas, ← hAP_img]
      dsimp only [μ_tilde]
      rw [smul_apply, smul_eq_mul,
        Measure.map_apply T_homeo.continuous.measurable hAP_meas,
        T_homeo.injective.preimage_image]
    have hRHS :
        ((μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
            (P_tilde : Set (EuclideanSpace ℝ (Fin (n + 1))))) (T_homeo '' A) =
          ENNReal.ofReal (ρ⁻¹ ^ k) *
            ((μHE[k] : Measure (EuclideanSpace ℝ (Fin (n + 1)))).restrict
              (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) A := by
      rw [Measure.restrict_apply hTA_meas, Measure.restrict_apply hA_meas, ← hAP_img]
      have hsmul_set : T_homeo '' (A ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) =
          ρ⁻¹ • (A ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) := rfl
      rw [hsmul_set, Measure.euclideanHausdorffMeasure_smul₀ k hρ_inv_ne]
      have hnn : ((‖ρ⁻¹‖₊ ^ k : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (ρ⁻¹ ^ k) := by
        rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_pow, coe_nnNorm,
          Real.norm_of_nonneg (inv_pos.mpr hρ_pos).le]
      change (‖ρ⁻¹‖₊ ^ k : ℝ≥0) • _ = _
      rw [ENNReal.smul_def, smul_eq_mul, hnn]
    have h_eq_A := congrArg (fun m : Measure _ ↦ m (T_homeo '' A)) hQ_meas
    rw [← hLHS, hRHS] at h_eq_A
    have hmul := congrArg (fun t : ℝ≥0∞ ↦ ENNReal.ofReal (c * ρ ^ k) * t) h_eq_A
    have hcρ_nonneg : 0 ≤ c * ρ ^ k := by positivity
    have h1 : (c * ρ ^ k) * α = 1 := by
      dsimp only [α]
      rw [inv_pow]
      field_simp [hc_pos.ne', hρ_ne]
    have h2 : (c * ρ ^ k) * ρ⁻¹ ^ k = c := by
      rw [inv_pow]
      field_simp [hρ_ne]
    rw [← mul_assoc, ← ENNReal.ofReal_mul hcρ_nonneg, h1, ENNReal.ofReal_one, one_mul,
      ← mul_assoc, ← ENNReal.ofReal_mul hcρ_nonneg, h2] at hmul
    simpa [smul_apply, smul_eq_mul] using hmul
  exact ⟨c, hc_pos, hconn_P, hmeas_P⟩

/-- **Weak Unique Continuation (`c:WUCP`)**: if `μ` is a locally uniformly distributed measure on
`ℝ^{n+1}`, `z₀ ∈ μ.support`, `r₀ > 0`, and `Metric.ball z₀ r₀ ∩ μ.support = Metric.ball z₀ r₀ ∩
(P : Set _)` for a $k$-dimensional affine subspace `P`, then `connectedComponentIn μ.support z₀ =
P`, every connected component of `μ.support` meeting `Metric.ball z₀ r₀` equals `P`, and there is
a unique connected component of `μ.support` intersecting `Metric.ball z₀ r₀`. -/
theorem weak_unique_continuation {n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformlyDistributedMeasure μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀ : z₀ ∈ μ.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hk : Module.finrank ℝ P.direction = k)
    (hflat : Metric.ball z₀ r₀ ∩ μ.support =
      Metric.ball z₀ r₀ ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    connectedComponentIn μ.support z₀ = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) ∧
      (∀ x ∈ μ.support,
        (connectedComponentIn μ.support x ∩ Metric.ball z₀ r₀).Nonempty →
          connectedComponentIn μ.support x =
            (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) ∧
      ∃! C : Set (EuclideanSpace ℝ (Fin (n + 1))),
        (∃ x ∈ μ.support, C = connectedComponentIn μ.support x) ∧
          (C ∩ Metric.ball z₀ r₀).Nonempty := by
  obtain ⟨_, _, hconn, _⟩ := weak_unique_continuation_measure hμ hz₀ hr₀ hk hflat
  have hz₀P : z₀ ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    have hmem : z₀ ∈ Metric.ball z₀ r₀ ∩ μ.support := ⟨Metric.mem_ball_self hr₀, hz₀⟩
    rw [hflat] at hmem
    exact hmem.2
  have huniq : ∀ x ∈ μ.support,
      (connectedComponentIn μ.support x ∩ Metric.ball z₀ r₀).Nonempty →
        connectedComponentIn μ.support x = (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
    intro x _ ⟨w, hw_comp, hw_ball⟩
    have hw_supp : w ∈ μ.support := connectedComponentIn_subset _ _ hw_comp
    have hw_P : w ∈ (P : Set (EuclideanSpace ℝ (Fin (n + 1)))) := by
      have hmem : w ∈ Metric.ball z₀ r₀ ∩ μ.support := ⟨hw_ball, hw_supp⟩
      rw [hflat] at hmem
      exact hmem.2
    have hw_comp_z₀ : w ∈ connectedComponentIn μ.support z₀ := hconn.symm ▸ hw_P
    rw [connectedComponentIn_eq hw_comp, ← connectedComponentIn_eq hw_comp_z₀, hconn]
  refine ⟨hconn, huniq, ?_⟩
  refine ⟨(P : Set (EuclideanSpace ℝ (Fin (n + 1)))),
    ⟨⟨z₀, hz₀, hconn.symm⟩, ⟨z₀, hz₀P, Metric.mem_ball_self hr₀⟩⟩, ?_⟩
  rintro C ⟨⟨x, hx, rfl⟩, hC_ball⟩
  exact huniq x hx hC_ball

/-- Concise unique-component formulation of `weak_unique_continuation` matching `c:WUCP`
verbatim: there is a unique connected component of `μ.support` intersecting `Metric.ball z₀ r₀`
nontrivially, and every such component equals `(P : Set _)`. -/
theorem weak_unique_continuation_existsUnique {n k : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin (n + 1)))}
    (hμ : IsLocallyUniformlyDistributedMeasure μ)
    {z₀ : EuclideanSpace ℝ (Fin (n + 1))} (hz₀ : z₀ ∈ μ.support)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    {P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin (n + 1)))}
    (hk : Module.finrank ℝ P.direction = k)
    (hflat : Metric.ball z₀ r₀ ∩ μ.support =
      Metric.ball z₀ r₀ ∩ (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    (∃! C : Set (EuclideanSpace ℝ (Fin (n + 1))),
      (∃ x ∈ μ.support, C = connectedComponentIn μ.support x) ∧
        (C ∩ Metric.ball z₀ r₀).Nonempty) ∧
      (∀ C : Set (EuclideanSpace ℝ (Fin (n + 1))),
        (∃ x ∈ μ.support, C = connectedComponentIn μ.support x) →
        (C ∩ Metric.ball z₀ r₀).Nonempty →
          C = (P : Set (EuclideanSpace ℝ (Fin (n + 1))))) := by
  obtain ⟨_, huniq, hex⟩ := weak_unique_continuation hμ hz₀ hr₀ hk hflat
  refine ⟨hex, ?_⟩
  rintro C ⟨x, hx, rfl⟩ hC
  exact huniq x hx hC

/-- Joint non-vacuity check for `weak_unique_continuation` on a strictly locally uniformly
distributed (non locally $1$-uniform) measure in `ℝ²`: `μ = 2 • μHE[1].restrict P` on the
horizontal line `P = horizontalSubplane rfl` satisfies `IsLocallyUniformlyDistributedMeasure μ`,
`¬ IsLocallyUniformMeasure 1 μ`, `0 ∈ μ.support`, and `Metric.ball 0 1 ∩ μ.support = Metric.ball 0 1
∩ P`. -/
theorem weak_unique_continuation_nonvacuity_witness :
    IsLocallyUniformlyDistributedMeasure
      ((2 : ℝ≥0∞) • ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (horizontalSubplane (k := 1) (m := 1) (N := 2) rfl :
          Set (EuclideanSpace ℝ (Fin 2))))) ∧
    ¬ IsLocallyUniformMeasure 1
      ((2 : ℝ≥0∞) • ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (horizontalSubplane (k := 1) (m := 1) (N := 2) rfl :
          Set (EuclideanSpace ℝ (Fin 2))))) ∧
    (0 : EuclideanSpace ℝ (Fin 2)) ∈
      ((2 : ℝ≥0∞) • ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
        (horizontalSubplane (k := 1) (m := 1) (N := 2) rfl :
          Set (EuclideanSpace ℝ (Fin 2))))).support ∧
    Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        ((2 : ℝ≥0∞) • ((μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict
          (horizontalSubplane (k := 1) (m := 1) (N := 2) rfl :
            Set (EuclideanSpace ℝ (Fin 2))))).support =
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩
        (horizontalSubplane (k := 1) (m := 1) (N := 2) rfl :
          Set (EuclideanSpace ℝ (Fin 2))) := by
  let h11 : 1 + 1 = 2 := rfl
  let P : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) := horizontalSubplane h11
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
    (μHE[1] : Measure (EuclideanSpace ℝ (Fin 2))).restrict (P : Set (EuclideanSpace ℝ (Fin 2)))
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) := (2 : ℝ≥0∞) • ν
  have hk : Module.finrank ℝ P.direction = 1 := finrank_horizontalSubplane_direction h11
  have hν_unif : IsLocallyUniformMeasure 1 ν :=
    isLocallyUniformMeasure_euclideanHausdorffMeasure_affineSubspace P hk
  have hμ_distr : IsLocallyUniformlyDistributedMeasure μ :=
    hν_unif.isLocallyUniformlyDistributedMeasure.smul_pos (by norm_num) (by norm_num)
  have hν_supp : ν.support = (P : Set (EuclideanSpace ℝ (Fin 2))) :=
    support_restrict_affineSubspace_hausdorff P hk
  have hμ_supp : μ.support = (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [← hν_supp]
    exact support_smul_of_ne_zero ν (by norm_num)
  have h0P : (0 : EuclideanSpace ℝ (Fin 2)) ∈ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    simp [P]
  have h0_supp : (0 : EuclideanSpace ℝ (Fin 2)) ∈ μ.support := by
    rw [hμ_supp]
    exact h0P
  have hnot_unif : ¬ IsLocallyUniformMeasure 1 μ := by
    intro h1
    have hL : μ (Metric.ball 0 1) = 4 := by
      have hν_ball : ν (Metric.ball 0 1) = 2 := by
        have hv := hν_unif 0 (hν_supp ▸ h0P) 1 one_pos le_rfl
        simpa [EuclideanSpace.unitBallVolume_one] using hv
      dsimp only [μ]
      rw [smul_apply, smul_eq_mul, hν_ball]
      norm_num
    have hR : μ (Metric.ball 0 1) = 2 := by
      have hu := h1 0 h0_supp 1 one_pos le_rfl
      simpa [EuclideanSpace.unitBallVolume_one] using hu
    rw [hL] at hR
    norm_num at hR
  have hflat :
      Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ μ.support =
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 ∩ (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    rw [hμ_supp]
  exact ⟨hμ_distr, hnot_unif, h0_supp, hflat⟩

end MainWeakUniqueContinuation

end Papers.arxiv_2501_13869
