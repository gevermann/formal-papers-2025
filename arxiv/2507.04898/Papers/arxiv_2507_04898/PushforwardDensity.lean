module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Edmund Ross, Claudia Drygala, Leonhard
   Schwarz, Samir Kaiser, Francesca di Mare, Tobias Breiten, Hanno Gottschalk, "When do World
   Models Successfully Learn Dynamical Systems?", arXiv:2507.04898,
   https://arxiv.org/abs/2507.04898. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Covering.ApproximateDiff.FedererArea
public import PaperLib.MeasureTheory.Measure.QuasiInvariantMap
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2507_04898.DynamicalSystem

import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Flow Pushforward Density, Jacobian Bounds, and Radon–Nikodym $L^\infty$ Estimates

Formalization of the change-of-variables and Radon–Nikodym $L^\infty$ bounds from Appendix A.1
(`Content/Appendix/A_1.tex`, lines 66–76 and 101–113) and
Section 3.2 (`Theoretical_Foundations.tex`, line 213) of Ross et al., *When do World Models
Successfully Learn Dynamical Systems?* (`arXiv:2507.04898`).

## Main declarations

- **Density measure**: `absContDensityMeasure`, `absContDensityMeasure_def`,
  `absContDensityMeasure_apply`, `absContDensityMeasure_compl_eq_zero`,
  `isFiniteMeasure_absContDensityMeasure`.
- **Jacobian & volume bounds**: `lipschitzWith_flow`, `norm_fderiv_flow_le`,
  `abs_det_clm_le_of_opNorm_le`, `flowHomeomorph`, `satisfiesLusinN_flow`, `volume_image_flow_le`.
- **Radon–Nikodym $L^\infty$ & integral pushforward bounds**:
  `map_flow_neg_le_smul_absContDensityMeasure`, `exists_rnDeriv_bound_map_flow_neg`,
  `memLp_toReal_rnDeriv_map_flow_neg_top`, `eLpNormEssSup_toReal_rnDeriv_map_flow_neg_le`,
  `integral_comp_flow_neg_le`, `integral_comp_flow_neg_le_of_continuousOn`.
- **Nontrivial witness (`Fin 1`)**: `densityWitnessDomain`, `densityWitnessField`,
  `densityWitnessDensity`, `densityWitnessMeasure`, `densityWitness_pushforward_bound`.

## Source correspondence & errata

- `Theoretical_Foundations.tex:213`, `A_1.tex:66–76` (`\eqref{eq:Est_g}`), `A_1.tex:101–113`.
- Typos in `A_1.tex:71` (`d(S_\Delta^{-k})_*/d\mu`) and `A_1.tex:76` (`S(^{-k}_\Delta)_*\mu`)
  are read as $(S_\Delta^{-k})_*\mu$ matching `A_1.tex:70,72`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2507_04898

/-! ### 1. Absolutely continuous density measure on compact domains -/

section DensityMeasure

variable {n : ℕ}

/-- Measure `dμ(x) = f_μ(x) dx` supported on `X ⊆ EuclideanSpace ℝ (Fin n)` (clamping negative
values via `ENNReal.ofReal`). -/
noncomputable def absContDensityMeasure (X : Set (EuclideanSpace ℝ (Fin n)))
    (f_μ : EuclideanSpace ℝ (Fin n) → ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict X).withDensity fun x ↦ ENNReal.ofReal (f_μ x)

theorem absContDensityMeasure_def (X : Set (EuclideanSpace ℝ (Fin n)))
    (f_μ : EuclideanSpace ℝ (Fin n) → ℝ) :
    absContDensityMeasure X f_μ =
      (volume.restrict X).withDensity fun x ↦ ENNReal.ofReal (f_μ x) := by rfl

@[simp]
theorem absContDensityMeasure_apply (X : Set (EuclideanSpace ℝ (Fin n)))
    (f_μ : EuclideanSpace ℝ (Fin n) → ℝ) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) :
    absContDensityMeasure X f_μ s =
      ∫⁻ x in s, ENNReal.ofReal (f_μ x) ∂(volume.restrict X) := by
  rw [absContDensityMeasure_def, withDensity_apply _ hs]

theorem absContDensityMeasure_apply_eq_inter (X : Set (EuclideanSpace ℝ (Fin n)))
    (f_μ : EuclideanSpace ℝ (Fin n) → ℝ) {s : Set (EuclideanSpace ℝ (Fin n))}
    (hs : MeasurableSet s) :
    absContDensityMeasure X f_μ s = ∫⁻ x in s ∩ X, ENNReal.ofReal (f_μ x) ∂volume := by
  rw [absContDensityMeasure_apply X f_μ hs, Measure.restrict_restrict hs]

theorem absContDensityMeasure_compl_eq_zero {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) (f_μ : EuclideanSpace ℝ (Fin n) → ℝ) :
    absContDensityMeasure X f_μ Xᶜ = 0 := by
  rw [absContDensityMeasure_apply_eq_inter X f_μ hX.compl, compl_inter_self,
    Measure.restrict_empty, lintegral_zero_measure]

theorem ae_mem_absContDensityMeasure {X : Set (EuclideanSpace ℝ (Fin n))}
    (hX : MeasurableSet X) (f_μ : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∀ᵐ x ∂(absContDensityMeasure X f_μ), x ∈ X :=
  ae_iff.mpr (absContDensityMeasure_compl_eq_zero hX f_μ)

theorem isFiniteMeasure_absContDensityMeasure_of_bddAbove
    {X : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact X)
    {f_μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : ∀ x ∈ X, f_μ x ≤ M) :
    IsFiniteMeasure (absContDensityMeasure X f_μ) := by
  rw [absContDensityMeasure_def]
  have hle : ∫⁻ x, ENNReal.ofReal (f_μ x) ∂(volume.restrict X) ≤
      ENNReal.ofReal M * volume X := by
    calc ∫⁻ x, ENNReal.ofReal (f_μ x) ∂(volume.restrict X)
        ≤ ∫⁻ _ in X, ENNReal.ofReal M ∂volume := lintegral_mono_ae
          ((ae_restrict_mem hXc.isClosed.measurableSet).mono fun _ hx ↦
            ENNReal.ofReal_le_ofReal (hM _ hx))
      _ = ENNReal.ofReal M * volume X := by simp
  exact isFiniteMeasure_withDensity
    (hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (hXc.measure_lt_top (μ := volume)))).ne

theorem isFiniteMeasure_absContDensityMeasure {X : Set (EuclideanSpace ℝ (Fin n))}
    (hXc : IsCompact X) {f_μ : EuclideanSpace ℝ (Fin n) → ℝ} (hf_cont : ContinuousOn f_μ X) :
    IsFiniteMeasure (absContDensityMeasure X f_μ) := by
  obtain ⟨M, hM⟩ := (hXc.image_of_continuousOn hf_cont).bddAbove
  exact isFiniteMeasure_absContDensityMeasure_of_bddAbove hXc fun x hx ↦ hM ⟨x, hx, rfl⟩

end DensityMeasure

/-! ### 2. Lipschitz bound, Fréchet derivative norm, and determinant bound -/

section FlowJacobian

/-- Global Lipschitz bound `exp (L * |t|)` for the time-`t` flow from Grönwall's estimate. -/
theorem lipschitzWith_flow {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) :
    LipschitzWith (Real.exp ((L : ℝ) * |t|)).toNNReal (flow f hf t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, mul_comm]; exact dist_flow_le f hf x y t

/-- Operator-norm bound on `fderiv ℝ (flow f hf t) x` from `lipschitzWith_flow`. -/
theorem norm_fderiv_flow_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ (flow f hf t) x‖ ≤ Real.exp ((L : ℝ) * |t|) :=
  (norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_flow f hf t)).trans_eq
    (Real.coe_toNNReal _ (Real.exp_pos _).le)

/-- Hadamard-type entrywise determinant bound `|det T| ≤ n! * K^n` for `‖T‖ ≤ K` on `ℝ^n`. -/
theorem abs_det_clm_le_of_opNorm_le {n : ℕ}
    (T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) {K : ℝ} (hT : ‖T‖ ≤ K) :
    |T.toLinearMap.det| ≤ (n.factorial : ℝ) * K ^ n := by
  let b := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  have hM : ∀ i j : Fin n,
      (AbsoluteValue.abs : AbsoluteValue ℝ ℝ)
        (LinearMap.toMatrix b b T.toLinearMap i j) ≤ K := fun i j ↦ by
    rw [LinearMap.toMatrix_apply]
    change |(EuclideanSpace.basisFun (Fin n) ℝ).repr (T (b j)) i| ≤ K
    have hbj : ‖b j‖ = 1 := (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 j
    calc |(EuclideanSpace.basisFun (Fin n) ℝ).repr (T (b j)) i|
        = ‖T (b j) i‖ := by rw [EuclideanSpace.basisFun_repr, Real.norm_eq_abs]
      _ ≤ ‖T (b j)‖ := PiLp.norm_apply_le _ i
      _ ≤ ‖T‖ * ‖b j‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [hbj, mul_one]
      _ ≤ K := hT
  have hdet := Matrix.det_le (abv := AbsoluteValue.abs) hM
  rwa [LinearMap.det_toMatrix b T.toLinearMap, Fintype.card_fin, nsmul_eq_mul] at hdet

/-- Essential pointwise bound on `|(fderiv ℝ (flow f hf t) x).det|`. -/
theorem abs_det_fderiv_flow_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    |(fderiv ℝ (flow f hf t) x).toLinearMap.det| ≤
      (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n :=
  abs_det_clm_le_of_opNorm_le _ (norm_fderiv_flow_le f hf t x)

end FlowJacobian

/-! ### 3. Homeomorphism, Lusin (N), and Jacobian volume bound -/

section FlowVolume

/-- Time-`t` global flow packaged as a homeomorphism of `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def flowHomeomorph {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n) where
  toFun := flow f hf t
  invFun := flow f hf (-t)
  left_inv := flow_neg_flow f hf t
  right_inv := flow_flow_neg f hf t
  continuous_toFun := continuous_flow_apply f hf t
  continuous_invFun := continuous_flow_apply f hf (-t)

@[simp]
theorem flowHomeomorph_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    flowHomeomorph f hf t x = flow f hf t x := by rfl

@[simp]
theorem flowHomeomorph_symm_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (flowHomeomorph f hf t).symm x = flow f hf (-t) x := by rfl

theorem flow_image_eq_preimage_neg {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) (B : Set (EuclideanSpace ℝ (Fin n))) :
    flow f hf t '' B = (flow f hf (-t)) ⁻¹' B :=
  (flowHomeomorph f hf t).toEquiv.image_eq_preimage_symm B

/-- The global flow `flow f hf t` satisfies Lusin's condition (N) on `Set.univ`. -/
theorem satisfiesLusinN_flow {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ) :
    SatisfiesLusinN (flow f hf t) Set.univ := fun Z _ hZ0 ↦
  ((lipschitzWith_flow f hf t).lipschitzOnWith (s := Z)).addHaar_image_eq_zero
    volume volume le_rfl hZ0

/-- Volume distortion bound for the time-`t` flow via Rademacher's theorem and Federer's area
formula: `volume (flow f hf t '' B) ≤ n! * exp (L * |t|) ^ n * volume B`. -/
theorem volume_image_flow_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {L : ℝ≥0} (hf : LipschitzWith L f) (t : ℝ)
    {B : Set (EuclideanSpace ℝ (Fin n))} (hB : MeasurableSet B) :
    volume (flow f hf t '' B) ≤
      ENNReal.ofReal ((n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) * volume B := by
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := flow f hf t
  have hΦ_meas : AEStronglyMeasurable Φ (volume.restrict Set.univ) :=
    (continuous_flow_apply f hf t).aestronglyMeasurable
  have hae_diff : ∀ᵐ x ∂volume, DifferentiableAt ℝ Φ x :=
    (lipschitzWith_flow f hf t).ae_differentiableAt
  have hΦ_approx : ∀ᵐ x ∂(volume.restrict Set.univ), ∃ T, HasApproxDiffAtOn Φ Set.univ x T := by
    rw [Measure.restrict_univ]
    exact hae_diff.mono fun _ hx ↦ ⟨_,
      hx.hasFDerivAt.hasApproxDiffAtOn (TauCeti.interior_subset_essentialInterior (by simp))⟩
  have hdet_ae : ∀ᵐ x ∂volume, ENNReal.ofReal |(approxDeriv Φ Set.univ x).det| ≤
      ENNReal.ofReal ((n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) :=
    hae_diff.mono fun x hx ↦ by
      rw [hx.hasFDerivAt.approxDeriv_eq MeasurableSet.univ.nullMeasurableSet hΦ_meas
        (TauCeti.interior_subset_essentialInterior (by simp))]
      exact ENNReal.ofReal_le_ofReal (abs_det_fderiv_flow_le f hf t x)
  have himg_meas : MeasurableSet (Φ '' B) := by
    change MeasurableSet (flow f hf t '' B)
    rw [flow_image_eq_preimage_neg]; exact hB.preimage (continuous_flow_apply f hf (-t)).measurable
  have himg_univ : Φ '' Set.univ = Set.univ := by
    rw [Set.image_univ]; exact (flowHomeomorph f hf t).surjective.range_eq
  have henc : ∀ y : EuclideanSpace ℝ (Fin n), ((Φ ⁻¹' {y} ∩ Set.univ).encard : ℝ≥0∞) = 1 :=
    fun y ↦ by
      have hpre : Φ ⁻¹' {y} ∩ Set.univ = {flow f hf (-t) y} := by
        ext x; simp only [inter_univ, mem_preimage, mem_singleton_iff]
        exact ⟨fun hx ↦ by rw [← hx]; exact (flow_neg_flow f hf t x).symm,
          fun hx ↦ by rw [hx]; exact flow_flow_neg f hf t y⟩
      rw [hpre, Set.encard_singleton]; norm_num
  let ind : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := (Φ '' B).indicator 1
  have hind_meas : Measurable ind := measurable_const.indicator himg_meas
  have hind_comp : ∀ x, ind (Φ x) = B.indicator 1 x := fun x ↦ by
    by_cases hx : x ∈ B
    · simp [ind, hx, mem_image_of_mem Φ hx]
    · have hnx : Φ x ∉ Φ '' B := fun ⟨y, hy, hyx⟩ ↦
        hx (((flowHomeomorph f hf t).injective hyx) ▸ hy)
      simp [ind, hx, hnx]
  have harea := lintegral_comp_mul_abs_det_approxDeriv_eq_lintegral_mul_encard isOpen_univ
    hΦ_meas hΦ_approx (satisfiesLusinN_flow f hf t) hind_meas
  rw [himg_univ, Measure.restrict_univ] at harea
  simp_rw [henc, mul_one, hind_comp] at harea
  have hrhs : ∫⁻ y, ind y = volume (Φ '' B) := by
    dsimp [ind]; rw [lintegral_indicator himg_meas]; simp
  change volume (Φ '' B) ≤ _
  rw [← hrhs, ← harea, show (∫⁻ x, B.indicator 1 x *
      ENNReal.ofReal |(approxDeriv Φ Set.univ x).det|) =
      ∫⁻ x in B, ENNReal.ofReal |(approxDeriv Φ Set.univ x).det| by
    rw [← lintegral_indicator hB]
    exact lintegral_congr fun x ↦ by by_cases hx : x ∈ B <;> simp [hx]]
  exact (lintegral_mono_ae (ae_mono Measure.restrict_le_self hdet_ae)).trans_eq (by simp)

end FlowVolume

/-! ### 4. Pushforward measure domination and Radon–Nikodym $L^\infty$ bounds -/

section PushforwardRadonNikodym

/-- General change-of-variables integral bound `∫ φ (T x) ∂μ ≤ C * ∫ φ x ∂μ` from
`μ.map T ≤ ENNReal.ofReal C • μ` (`0 ≤ C`). -/
theorem integral_comp_le_of_map_le_ofReal_smul {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {T : α → α} (hT : Measurable T) {C : ℝ} (hC : 0 ≤ C)
    (hle : μ.map T ≤ ENNReal.ofReal C • μ) {φ : α → ℝ}
    (hφ_nonneg : 0 ≤ᵐ[μ] φ) (hφ_int : Integrable φ μ) :
    ∫ x, φ (T x) ∂μ ≤ C * ∫ x, φ x ∂μ := by
  calc ∫ x, φ (T x) ∂μ = ∫ y, φ y ∂(μ.map T) := (integral_map hT.aemeasurable
        (hφ_int.aestronglyMeasurable.mono_ac (Measure.absolutelyContinuous_of_le_smul hle))).symm
    _ ≤ ∫ y, φ y ∂(ENNReal.ofReal C • μ) := integral_mono_measure hle
        (Measure.smul_absolutelyContinuous.ae_le hφ_nonneg)
        (hφ_int.smul_measure ENNReal.ofReal_ne_top)
    _ = C * ∫ y, φ y ∂μ := by
        rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul]

/-- Any `ContinuousOn` function on a compact set `X` is integrable under
`absContDensityMeasure X f_μ` when `f_μ` is bounded above on `X`. -/
theorem integrable_absContDensityMeasure_of_continuousOn {n : ℕ}
    {X : Set (EuclideanSpace ℝ (Fin n))} (hXc : IsCompact X)
    {f_μ : EuclideanSpace ℝ (Fin n) → ℝ} {M : ℝ} (hM : ∀ x ∈ X, f_μ x ≤ M)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ : ContinuousOn φ X) :
    Integrable φ (absContDensityMeasure X f_μ) := by
  have hfin : IsFiniteMeasure (absContDensityMeasure X f_μ) :=
    isFiniteMeasure_absContDensityMeasure_of_bddAbove hXc hM
  have hint_on : IntegrableOn φ X (absContDensityMeasure X f_μ) := hφ.integrableOn_compact hXc
  have hX_meas : MeasurableSet X := hXc.isClosed.measurableSet
  have hadd := Measure.restrict_add_restrict_compl (μ := absContDensityMeasure X f_μ) hX_meas
  rw [Measure.restrict_eq_zero.mpr (absContDensityMeasure_compl_eq_zero hX_meas f_μ),
    add_zero] at hadd
  rwa [IntegrableOn, hadd] at hint_on

section CompactSmoothFlow

variable {n : ℕ} {X : Set (EuclideanSpace ℝ (Fin n))}
  {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} [hX : IsCompactSmoothDomain X ν]
  {L : ℝ≥0} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  (hf : LipschitzWith L f) (htan : ∀ x ∈ frontier X, ⟪f x, ν x⟫_ℝ = 0)
  {f_μ : EuclideanSpace ℝ (Fin n) → ℝ}

include hX hf htan

private lemma preimage_flow_neg_inter_eq (t : ℝ) (A : Set (EuclideanSpace ℝ (Fin n))) :
    (flow f hf (-t)) ⁻¹' A ∩ X = flow f hf t '' (A ∩ X) := by
  ext x
  refine ⟨fun ⟨hxA, hxX⟩ ↦ ⟨flow f hf (-t) x,
      ⟨hxA, flow_mem_of_tangential hf htan hxX (-t)⟩, flow_flow_neg f hf t x⟩, ?_⟩
  rintro ⟨y, ⟨hyA, hyX⟩, rfl⟩
  exact ⟨by simpa [flow_neg_flow] using hyA, flow_mem_of_tangential hf htan hyX t⟩

/-- Measure-domination inequality `(S_{-t})_* μ ≤ C_rn • μ` (`A_1.tex:105-112`) for a compact
tangential smooth domain `X` and `dμ = f_μ dx` bounded between `0 < κ_min` and `κ_max` on `X`. -/
theorem map_flow_neg_le_smul_absContDensityMeasure {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x)
    (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max) (t : ℝ) :
    (absContDensityMeasure X f_μ).map (flow f hf (-t)) ≤
      ENNReal.ofReal ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) •
        absContDensityMeasure X f_μ := by
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hX_meas : MeasurableSet X := hX.isCompact.isClosed.measurableSet
  have hflow_meas : Measurable (flow f hf (-t)) := (continuous_flow_apply f hf (-t)).measurable
  have hpre_meas : MeasurableSet ((flow f hf (-t)) ⁻¹' A) := hA.preimage hflow_meas
  have hAX_meas : MeasurableSet (A ∩ X) := hA.inter hX_meas
  have himg_meas : MeasurableSet (flow f hf t '' (A ∩ X)) := by
    rw [← preimage_flow_neg_inter_eq hf htan t A]; exact hpre_meas.inter hX_meas
  have hlow : ENNReal.ofReal κ_min * volume (A ∩ X) ≤ absContDensityMeasure X f_μ A := by
    rw [absContDensityMeasure_apply_eq_inter X f_μ hA]
    calc ENNReal.ofReal κ_min * volume (A ∩ X) = ∫⁻ _ in A ∩ X, ENNReal.ofReal κ_min := by simp
      _ ≤ ∫⁻ x in A ∩ X, ENNReal.ofReal (f_μ x) := lintegral_mono_ae
          ((ae_restrict_mem hAX_meas).mono fun _ hx ↦ ENNReal.ofReal_le_ofReal (hκ_min _ hx.2))
  have hvol_AX : volume (A ∩ X) ≤ (ENNReal.ofReal κ_min)⁻¹ * absContDensityMeasure X f_μ A := by
    calc volume (A ∩ X) = (ENNReal.ofReal κ_min)⁻¹ * (ENNReal.ofReal κ_min * volume (A ∩ X)) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hκ_min_pos).ne'
            ENNReal.ofReal_ne_top, one_mul]
      _ ≤ (ENNReal.ofReal κ_min)⁻¹ * absContDensityMeasure X f_μ A := mul_le_mul_right hlow _
  have hup : ((absContDensityMeasure X f_μ).map (flow f hf (-t))) A ≤
      ENNReal.ofReal κ_max * volume (flow f hf t '' (A ∩ X)) := by
    rw [Measure.map_apply hflow_meas hA, absContDensityMeasure_apply_eq_inter X f_μ hpre_meas,
      preimage_flow_neg_inter_eq hf htan t A]
    calc ∫⁻ x in flow f hf t '' (A ∩ X), ENNReal.ofReal (f_μ x)
        ≤ ∫⁻ _ in flow f hf t '' (A ∩ X), ENNReal.ofReal κ_max := lintegral_mono_ae
          ((ae_restrict_mem himg_meas).mono fun _ hx ↦ by
            rcases hx with ⟨y, ⟨_, hyX⟩, rfl⟩
            exact ENNReal.ofReal_le_ofReal (hκ_max _ (flow_mem_of_tangential hf htan hyX t)))
      _ = ENNReal.ofReal κ_max * volume (flow f hf t '' (A ∩ X)) := by simp
  have hJ_nn : 0 ≤ (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n := by positivity
  have hconst : ENNReal.ofReal κ_max *
      (ENNReal.ofReal ((n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) *
        (ENNReal.ofReal κ_min)⁻¹) =
      ENNReal.ofReal ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) := by
    rw [mul_comm (ENNReal.ofReal ((n.factorial : ℝ) * _)), ← mul_assoc, ← div_eq_mul_inv,
      ← ENNReal.ofReal_div_of_pos hκ_min_pos, ← ENNReal.ofReal_mul' hJ_nn, mul_assoc]
  calc ((absContDensityMeasure X f_μ).map (flow f hf (-t))) A
      ≤ ENNReal.ofReal κ_max * volume (flow f hf t '' (A ∩ X)) := hup
    _ ≤ ENNReal.ofReal κ_max *
          (ENNReal.ofReal ((n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) *
          ((ENNReal.ofReal κ_min)⁻¹ * absContDensityMeasure X f_μ A)) :=
        mul_le_mul_right ((volume_image_flow_le f hf t hAX_meas).trans
          (mul_le_mul_right hvol_AX _)) _
    _ = (ENNReal.ofReal ((κ_max / κ_min) * (n.factorial : ℝ) *
          (Real.exp ((L : ℝ) * |t|)) ^ n) • absContDensityMeasure X f_μ) A := by
        rw [← hconst, smul_apply, smul_eq_mul]; ring

/-- Reverse domination `μ ≤ C_rn • (S_{-t})_* μ`, obtained from `map_flow_neg` at `-t`. -/
theorem absContDensityMeasure_le_smul_map_flow_neg {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x)
    (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max) (t : ℝ) :
    absContDensityMeasure X f_μ ≤
      ENNReal.ofReal ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) •
        (absContDensityMeasure X f_μ).map (flow f hf (-t)) := by
  have hfwd := map_flow_neg_le_smul_absContDensityMeasure hf htan hκ_min_pos hκ_min hκ_max (-t)
  simp only [neg_neg, abs_neg] at hfwd
  have hflow_meas : Measurable (flow f hf (-t)) := (continuous_flow_apply f hf (-t)).measurable
  refine Measure.le_iff.2 fun A hA ↦ ?_
  have hpre := hfwd ((flow f hf (-t)) ⁻¹' A)
  rw [Measure.map_apply (continuous_flow_apply f hf t).measurable (hA.preimage hflow_meas),
    ← Set.preimage_comp,
    show (flow f hf (-t)) ∘ (flow f hf t) = id from funext (flow_neg_flow f hf t),
    Set.preimage_id] at hpre
  simpa only [smul_apply, Measure.map_apply hflow_meas hA] using hpre

/-- Quasi-invariance of `absContDensityMeasure X f_μ` under `flow f hf (-t)`. -/
theorem isQuasiInvariantUnder_absContDensityMeasure_flow_neg {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x)
    (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max) (t : ℝ) :
    IsQuasiInvariantUnder (absContDensityMeasure X f_μ) (flow f hf (-t)) := by
  by_cases hκ_max_pos : 0 < κ_max
  · have hC_pos : 0 < (κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n :=
      mul_pos (mul_pos (div_pos hκ_max_pos hκ_min_pos)
        (Nat.cast_pos.mpr (Nat.factorial_pos n))) (pow_pos (Real.exp_pos _) n)
    exact isQuasiInvariantUnder_of_smul_le_map_and_map_le_smul
      (continuous_flow_apply f hf (-t)).measurable (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
      (inv_smul_le_of_le_smul (ENNReal.ofReal_pos.mpr hC_pos).ne' ENNReal.ofReal_ne_top
        (absContDensityMeasure_le_smul_map_flow_neg hf htan hκ_min_pos hκ_min hκ_max t))
      (map_flow_neg_le_smul_absContDensityMeasure hf htan hκ_min_pos hκ_min hκ_max t)
  · have hX_empty : X = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hκ_max_pos (lt_of_lt_of_le hκ_min_pos ((hκ_min x hx).trans (hκ_max x hx)))
    have hμ0 : absContDensityMeasure X f_μ = 0 := by simp [absContDensityMeasure_def, hX_empty]
    rw [hμ0]; exact ⟨(continuous_flow_apply f hf (-t)).measurable, by simp⟩

/-- $L^\infty$ membership of the real-valued Radon–Nikodym derivative of `(S_{-t})_* μ` w.r.t.
`μ`. -/
theorem memLp_toReal_rnDeriv_map_flow_neg_top {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x)
    (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max) (t : ℝ) :
    MemLp (fun x ↦ (((absContDensityMeasure X f_μ).map (flow f hf (-t))).rnDeriv
      (absContDensityMeasure X f_μ) x).toReal) ∞ (absContDensityMeasure X f_μ) := by
  have : IsFiniteMeasure (absContDensityMeasure X f_μ) :=
    isFiniteMeasure_absContDensityMeasure_of_bddAbove hX.isCompact hκ_max
  exact memLp_toReal_rnDeriv_top_of_le_ofReal_smul
    (map_flow_neg_le_smul_absContDensityMeasure hf htan hκ_min_pos hκ_min hκ_max t)

/-- Essential-supremum bound `eLpNormEssSup (d(S_{-t})_*μ / dμ).toReal μ ≤ ENNReal.ofReal C_rn`. -/
theorem eLpNormEssSup_toReal_rnDeriv_map_flow_neg_le {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x)
    (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max) (t : ℝ) :
    eLpNormEssSup (fun x ↦ (((absContDensityMeasure X f_μ).map (flow f hf (-t))).rnDeriv
      (absContDensityMeasure X f_μ) x).toReal) (absContDensityMeasure X f_μ) ≤
      ENNReal.ofReal ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) := by
  have : IsFiniteMeasure (absContDensityMeasure X f_μ) :=
    isFiniteMeasure_absContDensityMeasure_of_bddAbove hX.isCompact hκ_max
  exact eLpNormEssSup_toReal_rnDeriv_le_of_le_smul
    (map_flow_neg_le_smul_absContDensityMeasure hf htan hκ_min_pos hκ_min hκ_max t)

/-- Existential packaging of the Radon–Nikodym $L^\infty$ bound for continuous positive density
`f_μ` on a nonempty compact smooth domain `X`, choosing `κ_min`, `κ_max` by compactness. -/
theorem exists_rnDeriv_bound_map_flow_neg (hXne : X.Nonempty)
    (hfμ_cont : ContinuousOn f_μ X) (hfμ_pos : ∀ x ∈ X, 0 < f_μ x) (t : ℝ) :
    ∃ C_rn : ℝ, 0 < C_rn ∧
      (absContDensityMeasure X f_μ).map (flow f hf (-t)) ≤
        ENNReal.ofReal C_rn • absContDensityMeasure X f_μ ∧
      MemLp (fun x ↦ (((absContDensityMeasure X f_μ).map (flow f hf (-t))).rnDeriv
        (absContDensityMeasure X f_μ) x).toReal) ∞ (absContDensityMeasure X f_μ) ∧
      eLpNormEssSup (fun x ↦ (((absContDensityMeasure X f_μ).map (flow f hf (-t))).rnDeriv
        (absContDensityMeasure X f_μ) x).toReal) (absContDensityMeasure X f_μ) ≤
        ENNReal.ofReal C_rn := by
  obtain ⟨x_min, hx_minX, hmin⟩ := hX.isCompact.exists_isMinOn hXne hfμ_cont
  obtain ⟨x_max, hx_maxX, hmax⟩ := hX.isCompact.exists_isMaxOn hXne hfμ_cont
  refine ⟨(f_μ x_max / f_μ x_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n,
    mul_pos (mul_pos (div_pos (hfμ_pos x_max hx_maxX) (hfμ_pos x_min hx_minX))
      (Nat.cast_pos.mpr (Nat.factorial_pos n))) (pow_pos (Real.exp_pos _) n),
    map_flow_neg_le_smul_absContDensityMeasure hf htan (hfμ_pos x_min hx_minX) hmin hmax t,
    memLp_toReal_rnDeriv_map_flow_neg_top hf htan (hfμ_pos x_min hx_minX) hmin hmax t,
    eLpNormEssSup_toReal_rnDeriv_map_flow_neg_le hf htan (hfμ_pos x_min hx_minX) hmin hmax t⟩

/-- Integral pushforward bound (`A_1.tex:66-75`, `eq:Est_g`) for `μ`-integrable functions
nonnegative on `X`. -/
theorem integral_comp_flow_neg_le {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x)
    (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max) (t : ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_nonneg : ∀ x ∈ X, 0 ≤ φ x)
    (hφ_int : Integrable φ (absContDensityMeasure X f_μ)) :
    ∫ x, φ (flow f hf (-t) x) ∂(absContDensityMeasure X f_μ) ≤
      ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) *
        ∫ x, φ x ∂(absContDensityMeasure X f_μ) := by
  by_cases hκ_max_nn : 0 ≤ κ_max
  · exact integral_comp_le_of_map_le_ofReal_smul (continuous_flow_apply f hf (-t)).measurable
      (mul_nonneg (mul_nonneg (div_nonneg hκ_max_nn hκ_min_pos.le) (Nat.cast_nonneg _))
        (pow_nonneg (Real.exp_pos _).le n))
      (map_flow_neg_le_smul_absContDensityMeasure hf htan hκ_min_pos hκ_min hκ_max t)
      ((ae_mem_absContDensityMeasure hX.isCompact.isClosed.measurableSet f_μ).mono hφ_nonneg)
      hφ_int
  · have hX_empty : X = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hκ_max_nn (le_trans hκ_min_pos.le ((hκ_min x hx).trans (hκ_max x hx)))
    have hμ0 : absContDensityMeasure X f_μ = 0 := by simp [absContDensityMeasure_def, hX_empty]
    simp [hμ0]

/-- Integral pushforward bound (`A_1.tex:66-75`, `eq:Est_g`) for functions `φ` continuous and
nonnegative on `X`. -/
theorem integral_comp_flow_neg_le_of_continuousOn {κ_min κ_max : ℝ}
    (hκ_min_pos : 0 < κ_min) (hκ_min : ∀ x ∈ X, κ_min ≤ f_μ x)
    (hκ_max : ∀ x ∈ X, f_μ x ≤ κ_max) (t : ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_cont : ContinuousOn φ X)
    (hφ_nonneg : ∀ x ∈ X, 0 ≤ φ x) :
    ∫ x, φ (flow f hf (-t) x) ∂(absContDensityMeasure X f_μ) ≤
      ((κ_max / κ_min) * (n.factorial : ℝ) * (Real.exp ((L : ℝ) * |t|)) ^ n) *
        ∫ x, φ x ∂(absContDensityMeasure X f_μ) :=
  integral_comp_flow_neg_le hf htan hκ_min_pos hκ_min hκ_max t hφ_nonneg
    (integrable_absContDensityMeasure_of_continuousOn hX.isCompact hκ_max hφ_cont)

end CompactSmoothFlow

end PushforwardRadonNikodym

/-! ### 5. Intended-domain nontrivial witness on `Fin 1` -/

section Witness

/-- Compact smooth state space `X = {x : EuclideanSpace ℝ (Fin 1) | |x₀| ≤ 1}`. -/
def densityWitnessDomain : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 1}

theorem densityWitnessDomain_def :
    densityWitnessDomain = {x : EuclideanSpace ℝ (Fin 1) | |x.ofLp 0| ≤ 1} := by rfl

@[simp]
theorem mem_densityWitnessDomain_iff (x : EuclideanSpace ℝ (Fin 1)) :
    x ∈ densityWitnessDomain ↔ |x.ofLp 0| ≤ 1 := by rfl

theorem isCompactSmoothDomain_densityWitnessDomain :
    IsCompactSmoothDomain densityWitnessDomain id := by
  rw [densityWitnessDomain_def]; exact instIsCompactSmoothDomainAbsLeOneFinOne

/-- Globally Lipschitz boundary-tangential vector field `f(x) = sin (π x₀)` on `ℝ¹`. -/
noncomputable def densityWitnessField (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![Real.sin (Real.pi * x.ofLp 0)]

theorem densityWitnessField_def (x : EuclideanSpace ℝ (Fin 1)) :
    densityWitnessField x = WithLp.toLp 2 ![Real.sin (Real.pi * x.ofLp 0)] := by rfl

@[simp]
theorem densityWitnessField_apply_zero (x : EuclideanSpace ℝ (Fin 1)) :
    (densityWitnessField x).ofLp 0 = Real.sin (Real.pi * x.ofLp 0) := by rfl

/-- Uniform continuous positive density `f_μ(x) = 1 / 2` on `densityWitnessDomain`. -/
noncomputable def densityWitnessDensity (_ : EuclideanSpace ℝ (Fin 1)) : ℝ := 1 / 2

theorem densityWitnessDensity_def (x : EuclideanSpace ℝ (Fin 1)) :
    densityWitnessDensity x = 1 / 2 := by rfl

/-- Uniform probability measure `dμ = (1 / 2) dx` on `[-1, 1] ⊆ ℝ¹`. -/
noncomputable def densityWitnessMeasure : Measure (EuclideanSpace ℝ (Fin 1)) :=
  absContDensityMeasure densityWitnessDomain densityWitnessDensity

theorem densityWitnessMeasure_def :
    densityWitnessMeasure = absContDensityMeasure densityWitnessDomain densityWitnessDensity := by
  rfl

private lemma dist_finOne_eq_abs (x y : EuclideanSpace ℝ (Fin 1)) :
    dist x y = |x.ofLp 0 - y.ofLp 0| := by
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _),
    show ‖x - y‖ ^ 2 = (x.ofLp 0 - y.ofLp 0) ^ 2 by rw [PiLp.norm_sq_eq_of_L2]; simp,
    Real.sqrt_sq_eq_abs]

private lemma closedBall_finOne_eq_witness :
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1 = densityWitnessDomain := by
  ext y; rw [Metric.mem_closedBall, dist_finOne_eq_abs, mem_densityWitnessDomain_iff]; simp

theorem lipschitzWith_densityWitnessField :
    LipschitzWith ⟨Real.pi, Real.pi_pos.le⟩ densityWitnessField := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_finOne_eq_abs, densityWitnessField_apply_zero, densityWitnessField_apply_zero,
    dist_finOne_eq_abs]
  calc |Real.sin (Real.pi * x.ofLp 0) - Real.sin (Real.pi * y.ofLp 0)|
      ≤ 1 * |Real.pi * x.ofLp 0 - Real.pi * y.ofLp 0| := by
        simpa [Real.dist_eq] using
          Real.lipschitzWith_sin.dist_le_mul (Real.pi * x.ofLp 0) (Real.pi * y.ofLp 0)
    _ = Real.pi * |x.ofLp 0 - y.ofLp 0| := by
        rw [one_mul, ← mul_sub, abs_mul, abs_of_pos Real.pi_pos]

theorem densityWitnessField_tangential :
    ∀ x ∈ frontier densityWitnessDomain, ⟪densityWitnessField x, id x⟫_ℝ = 0 := by
  intro x hx
  rw [← closedBall_finOne_eq_witness,
    frontier_closedBall (0 : EuclideanSpace ℝ (Fin 1)) one_ne_zero,
    Metric.mem_sphere, dist_finOne_eq_abs] at hx
  have hx0 : x.ofLp 0 = 1 ∨ x.ofLp 0 = -1 := by simpa [abs_eq zero_le_one] using hx
  have hf0 : densityWitnessField x = 0 := by
    ext i; fin_cases i; rcases hx0 with h1 | h1 <;> simp [h1]
  rw [hf0, inner_zero_left]

theorem isProbabilityMeasure_densityWitnessMeasure :
    IsProbabilityMeasure densityWitnessMeasure := by
  refine ⟨?_⟩
  have hvol : volume densityWitnessDomain = 2 := by
    rw [← closedBall_finOne_eq_witness, EuclideanSpace.volume_closedBall]
    have hgamma : Real.Gamma ((1 : ℝ) / 2 + 1) = (1 / 2 : ℝ) * √Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    simp only [Fintype.card_fin, Nat.cast_one, pow_one, ENNReal.ofReal_one, one_mul, hgamma]
    have hsqrt_ne : √Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    rw [show √Real.pi / ((1 / 2 : ℝ) * √Real.pi) = 2 by field_simp [hsqrt_ne]]
    norm_num
  rw [densityWitnessMeasure_def, absContDensityMeasure_apply _ _ MeasurableSet.univ,
    Measure.restrict_univ]
  simp only [densityWitnessDensity_def, lintegral_const, MeasurableSet.univ,
    Measure.restrict_apply, univ_inter, hvol]
  rw [show ENNReal.ofReal (1 / 2 : ℝ) * 2 = ENNReal.ofReal ((1 / 2 : ℝ) * 2) by
    rw [ENNReal.ofReal_mul (by norm_num)]; norm_num]
  norm_num

/-- Joint satisfiability witness confirming `IsCompactSmoothDomain`, `Nonempty`, `LipschitzWith`,
tangentiality, continuous positive probability density, quasi-invariance, and the $L^\infty$
Radon–Nikodym pushforward bound (`C_rn = exp (π * |t|)`) on `Fin 1`. -/
theorem densityWitness_pushforward_bound (t : ℝ) :
    IsCompactSmoothDomain densityWitnessDomain id ∧
      densityWitnessDomain.Nonempty ∧
      IsProbabilityMeasure densityWitnessMeasure ∧
      IsQuasiInvariantUnder densityWitnessMeasure
        (flow densityWitnessField lipschitzWith_densityWitnessField (-t)) ∧
      densityWitnessMeasure.map
          (flow densityWitnessField lipschitzWith_densityWitnessField (-t)) ≤
        ENNReal.ofReal (Real.exp (Real.pi * |t|)) • densityWitnessMeasure ∧
      MemLp (fun x ↦ ((densityWitnessMeasure.map
        (flow densityWitnessField lipschitzWith_densityWitnessField (-t))).rnDeriv
          densityWitnessMeasure x).toReal) ∞ densityWitnessMeasure := by
  have : IsCompactSmoothDomain densityWitnessDomain id :=
    isCompactSmoothDomain_densityWitnessDomain
  have hXne : densityWitnessDomain.Nonempty := ⟨0, by simp [densityWitnessDomain_def]⟩
  have hmin : ∀ x ∈ densityWitnessDomain, (1 / 2 : ℝ) ≤ densityWitnessDensity x :=
    fun _ _ ↦ le_rfl
  have hmax : ∀ x ∈ densityWitnessDomain, densityWitnessDensity x ≤ (1 / 2 : ℝ) :=
    fun _ _ ↦ le_rfl
  have hle : densityWitnessMeasure.map
        (flow densityWitnessField lipschitzWith_densityWitnessField (-t)) ≤
      ENNReal.ofReal (Real.exp (Real.pi * |t|)) • densityWitnessMeasure := by
    have h0 := map_flow_neg_le_smul_absContDensityMeasure
      lipschitzWith_densityWitnessField densityWitnessField_tangential
      (by norm_num) hmin hmax t
    rw [← densityWitnessMeasure_def] at h0
    convert h0 using 3
    simp only [one_div, ne_eq, inv_eq_zero, OfNat.ofNat_ne_zero, not_false_eq_true, div_self,
      Nat.factorial_one, Nat.cast_one, mul_one, pow_one, one_mul]; rfl
  have hqi := isQuasiInvariantUnder_absContDensityMeasure_flow_neg
    (κ_min := 1 / 2) (κ_max := 1 / 2)
    lipschitzWith_densityWitnessField densityWitnessField_tangential
    (by norm_num) hmin hmax t
  have hmem := memLp_toReal_rnDeriv_map_flow_neg_top lipschitzWith_densityWitnessField
    densityWitnessField_tangential (by norm_num) hmin hmax t
  rw [← densityWitnessMeasure_def] at hqi hmem
  exact ⟨this, hXne, isProbabilityMeasure_densityWitnessMeasure, hqi, hle, hmem⟩

end Witness

end Papers.arxiv_2507_04898
