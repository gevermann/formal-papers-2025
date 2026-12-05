module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angel Reyero-Lobo, Pierre Neuvial, Bertrand
   Thirion, "Conditional Feature Importance revisited: Double Robustness, Efficiency and
   Inference", arXiv:2501.17520, https://arxiv.org/abs/2501.17520v5. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17520.ConditionalSampling

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp

/-!
# Fixed-Calibration Sobol-CPI Orthogonality and Bias Correction (`arXiv:2501.17520`)

Monte Carlo calibration `L²` orthogonality and cross-covariance identities, the population
fixed-`nCal` quadratic-loss bias and bias-correction identities, and a
concrete bivariate Gaussian instantiation at `nCal = 2` from Angel Reyero-Lobo, Pierre Neuvial, and
Bertrand Thirion, *Conditional Feature Importance revisited: Double Robustness, Efficiency and
Inference* (`aistat_sobol-CPI.tex`, `arXiv:2501.17520`).

## Main declarations

- **Monte Carlo calibration `L²` orthogonality and cross-covariances**:
  `integral_cpiSample_sub_mul_cpiSample_sub_eq_zero`, `integral_sub_mean_cpiSample_sq_eq`,
  `integral_sub_cpiSample_sq_eq`, `integral_sub_cpiSample_mul_sub_cpiSample_eq`.
- **Population fixed-`nCal` bias and correction**:
  `integral_sobolCpi_population_sq_eq`, `integral_sobolCpi_corrected_population_eq`.
- **Concrete bivariate Gaussian calibration witness (`nCal = 2`)**:
  `bivariateGaussian_witness_sobolCpi`.

## Source correspondence

- `aistat_sobol-CPI.tex`:
  - Section 4 (lines 468–476) & Appendix F (lines 1263–1289):
    `integral_cpiSample_sub_mul_cpiSample_sub_eq_zero`, `integral_sub_mean_cpiSample_sq_eq`,
    `integral_sub_cpiSample_sq_eq`, `integral_sub_cpiSample_mul_sub_cpiSample_eq`.
  - Section 4.2 (`\label{prop:fix_n_cal}`, lines 532–546) & Appendix F (lines 1256–1299):
    `integral_sobolCpi_population_sq_eq`, `integral_sobolCpi_corrected_population_eq`,
    `bivariateGaussian_witness_sobolCpi`.

## Formalization Notes

Proposition `\label{prop:fix_n_cal}` (line 532) cites `\ref{ass:generalAssumpCondSampl}` as
"additive noise" rather than additive innovation; moreover, the population fixed-`nCal` bias
identity holds without additive noise whenever `Y ∈ L²(P)` (`integral_sobolCpi_population_sq_eq`).
For the continuity requirement on `m` in the asymptotic consistency statement, see
`Papers/arxiv_2501_17520/SobolCpiConsistency.lean` and `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal Function NNReal RealInnerProductSpace Topology

/-! ### 1. Monte Carlo calibration `L²` orthogonality and cross-covariances -/

section CalibrationOrthogonality

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ ι} {j : ι}
  {ν mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {m : EuclideanSpace ℝ ι → ℝ}
  {nCal : ℕ} {XCal : Fin nCal → Ω → EuclideanSpace ℝ ι}

omit [IsProbabilityMeasure P] in
private lemma indepFun_eval_of_indepFun_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {U : Ω → α} {V : Fin nCal → Ω → β} (hIndep : IndepFun U (fun ω k ↦ V k ω) P) (k : Fin nCal) :
    IndepFun U (V k) P :=
  hIndep.comp measurable_id (measurable_pi_apply k)

private lemma indepFun_prodMk_of_indepFun_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {U : Ω → α} {V : Fin nCal → Ω → β} (hU : Measurable U) (hV : ∀ k, Measurable (V k))
    (hIndep : IndepFun U (fun ω k ↦ V k ω) P) (hiIndep : iIndepFun V P)
    {k₁ k₂ : Fin nCal} (hk : k₁ ≠ k₂) :
    IndepFun (fun ω ↦ (U ω, V k₁ ω)) (V k₂) P := by
  have hprod : MeasurableSpace.comap (fun ω ↦ (U ω, V k₁ ω)) inferInstance =
      MeasurableSpace.comap U inferInstance ⊔ MeasurableSpace.comap (V k₁) inferInstance :=
    MeasurableSpace.comap_prodMk U (V k₁)
  rw [IndepFun_iff_Indep, hprod]
  let p1 : Set (Set Ω) := {E | ∃ A, MeasurableSet[MeasurableSpace.comap U inferInstance] A ∧
    ∃ B, MeasurableSet[MeasurableSpace.comap (V k₁) inferInstance] B ∧ E = A ∩ B}
  let p2 : Set (Set Ω) := {C | MeasurableSet[MeasurableSpace.comap (V k₂) inferInstance] C}
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
    (IndepSets.indep' (p1 := p1) (p2 := p2) ?_ ?_ ?_
      (fun _ ha _ hb _ ↦
        @MeasurableSet.inter Ω (MeasurableSpace.comap (V k₂) inferInstance) _ _ ha hb) ?_)
    fun C hC ↦ MeasurableSpace.measurableSet_generateFrom hC) ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact (hU.comap_le A hA).inter ((hV k₁).comap_le B hB)
  · intro C hC; exact (hV k₂).comap_le C hC
  · rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩ _ ⟨a₂, ha₂, b₂, hb₂, rfl⟩ _
    exact ⟨a₁ ∩ a₂, MeasurableSet.inter ha₁ ha₂, b₁ ∩ b₂, MeasurableSet.inter hb₁ hb₂,
      by ext ω; simp only [Set.mem_inter_iff]; tauto⟩
  · intro E C hEC hC2
    rcases hEC with ⟨_, ⟨sU, hsU, rfl⟩, _, ⟨s₁, hs₁, rfl⟩, rfl⟩
    rcases hC2 with ⟨s₂, hs₂, rfl⟩
    let W : Ω → Fin nCal → β := fun ω k ↦ V k ω
    have hUW := indepFun_iff_measure_inter_preimage_eq_mul.mp hIndep
    have h12 := indepFun_iff_measure_inter_preimage_eq_mul.mp (hiIndep.indepFun hk)
    have hm1 : MeasurableSet ((fun w : Fin nCal → β ↦ w k₁) ⁻¹' s₁) := (measurable_pi_apply k₁) hs₁
    have hm2 : MeasurableSet ((fun w : Fin nCal → β ↦ w k₂) ⁻¹' s₂) := (measurable_pi_apply k₂) hs₂
    have hB_eq : V k₁ ⁻¹' s₁ = W ⁻¹' ((fun w : Fin nCal → β ↦ w k₁) ⁻¹' s₁) := rfl
    have hBC_eq : V k₁ ⁻¹' s₁ ∩ V k₂ ⁻¹' s₂ =
        W ⁻¹' (((fun w : Fin nCal → β ↦ w k₁) ⁻¹' s₁) ∩ ((fun w : Fin nCal → β ↦ w k₂) ⁻¹' s₂)) :=
      rfl
    refine ae_of_all _ fun _ ↦ ?_
    simp only [Kernel.const_apply]
    rw [Set.inter_assoc, hBC_eq]
    dsimp only [W]
    rw [hUW sU _ hsU (hm1.inter hm2)]
    change P (U ⁻¹' sU) * P (V k₁ ⁻¹' s₁ ∩ V k₂ ⁻¹' s₂) = _
    rw [h12 s₁ s₂ hs₁ hs₂, ← mul_assoc, hB_eq]
    dsimp only [W]
    rw [← hUW sU _ hsU hm1]
  · refine sup_le (fun A hA ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨A, hA, Set.univ, .univ, (Set.inter_univ A).symm⟩)
      (fun B hB ↦ MeasurableSpace.measurableSet_generateFrom
        ⟨Set.univ, .univ, B, hB, (Set.univ_inter B).symm⟩)

private lemma identDistrib_cpiSample_sub {X' : Ω → EuclideanSpace ℝ ι}
    (hInn : HasAdditiveInnovation P X j ν) (hId : IdentDistrib X X' P P)
    (hIndep : IndepFun X X' P) (hX : Measurable X) (hX' : Measurable X')
    (hm : Measurable m) (hmMinus : Measurable mMinus) :
    IdentDistrib
      (fun ω ↦ m (cpiSample j ν (X ω) (X' ω)) - mMinus (dropCoord j (X ω)))
      (fun ω ↦ m (X ω) - mMinus (dropCoord j (X ω))) P P := by
  have hLaw := hasLaw_cpiSample_of_hasAdditiveInnovation hInn hId hIndep hX hX'
  have hComp := hLaw.comp (hm.sub (hmMinus.comp (measurable_dropCoord j)))
  have hL : ((m - mMinus ∘ dropCoord j) ∘ fun ω ↦ cpiSample j ν (X ω) (X' ω)) =
      fun ω ↦ m (cpiSample j ν (X ω) (X' ω)) - mMinus (dropCoord j (X ω)) := by ext ω; simp
  have hR : ((m - mMinus ∘ dropCoord j) ∘ X) =
      fun ω ↦ m (X ω) - mMinus (dropCoord j (X ω)) := by ext ω; simp
  rwa [hL, hR] at hComp

private lemma condExp_cpiSample_sub_ae_eq_zero {X' : Ω → EuclideanSpace ℝ ι}
    (hInn : HasAdditiveInnovation P X j ν)
    {γ : Type*} [MeasurableSpace γ] {W : Ω → γ} (hW : Measurable W)
    {π : γ → EuclideanSpace ℝ {l : ι // l ≠ j}} (hπ : Measurable π)
    (hZW : ∀ ω, π (W ω) = dropCoord j (X ω))
    (hId : IdentDistrib X X' P P)
    (hIndepX : IndepFun X X' P) (hIndepW : IndepFun X' W P)
    (hX : Measurable X) (hX' : Measurable X')
    (hm : Measurable m) (hmMinus : Measurable mMinus)
    (hmInt : Integrable (fun ω ↦ m (X ω)) P)
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[fun ω ↦ m (X ω) | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance]) :
    P[fun ω ↦ m (cpiSample j ν (X ω) (X' ω)) - mMinus (dropCoord j (X ω)) |
      MeasurableSpace.comap W inferInstance] =ᵐ[P] 0 := by
  let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  let res : EuclideanSpace ℝ ι → ℝ := fun x ↦ x j - ν (dropCoord j x)
  let eps' : Ω → ℝ := fun ω ↦ res (X' ω)
  let g : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ → ℝ :=
    fun p ↦ m (reassembleCoord j p.1 (ν p.1 + p.2)) - mMinus p.1
  have hZ : Measurable Z := (measurable_dropCoord j).comp hX
  have hZW_eq : Z = π ∘ W := funext fun ω ↦ (hZW ω).symm
  have hZSub : Measurable[MeasurableSpace.comap W inferInstance] Z := by
    rw [hZW_eq]; exact hπ.comp (comap_measurable W)
  have hres : Measurable res :=
    (measurable_eval_euclideanSpace j).sub (hInn.1.comp (measurable_dropCoord j))
  have heps' : Measurable eps' := hres.comp hX'
  have hg : StronglyMeasurable g :=
    ((hm.comp ((measurable_reassembleCoord j).comp
      (measurable_fst.prodMk ((hInn.1.comp measurable_fst).add measurable_snd)))).sub
      (hmMinus.comp measurable_fst)).stronglyMeasurable
  have hD_eq : (fun ω ↦ m (cpiSample j ν (X ω) (X' ω)) - mMinus (Z ω)) =
      fun ω ↦ g (Z ω, eps' ω) := by
    ext ω; simp only [g, Z, eps', res, cpiSample_def, reassembleCoord_dropCoord]
  have hmMinusInt : Integrable (fun ω ↦ mMinus (Z ω)) P :=
    integrable_condExp.congr hmMinusEq.symm
  have hCpiInt : Integrable (fun ω ↦ m (cpiSample j ν (X ω) (X' ω))) P :=
    ((hasLaw_cpiSample_of_hasAdditiveInnovation hInn hId hIndepX hX hX').comp hm).integrable_iff.mpr
      hmInt
  have hgInt : Integrable (fun ω ↦ g (Z ω, eps' ω)) P := hD_eq ▸ (hCpiInt.sub hmMinusInt)
  have hIndSub : Indep (MeasurableSpace.comap eps' inferInstance)
      (MeasurableSpace.comap W inferInstance) P := hIndepW.comp hres measurable_id
  have hIndZ : Indep (MeasurableSpace.comap eps' inferInstance)
      (MeasurableSpace.comap Z inferInstance) P :=
    (hIndepX.comp (measurable_dropCoord j) hres).symm
  have h1 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hW.comap_le hZSub heps' hIndSub hg hgInt
  have h2 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hZ.comap_le (comap_measurable Z) heps' hIndZ hg hgInt
  have hceZ : P[fun ω ↦ g (Z ω, eps' ω) | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
    rw [← hD_eq]
    have hsub := condExp_sub hCpiInt hmMinusInt (MeasurableSpace.comap Z inferInstance)
    have hpull : P[fun ω ↦ mMinus (Z ω) | MeasurableSpace.comap Z inferInstance] =
        fun ω ↦ mMinus (Z ω) :=
      condExp_of_stronglyMeasurable hZ.comap_le
        (hmMinus.stronglyMeasurable.comp_measurable (comap_measurable Z)) hmMinusInt
    have hcpi := condExp_cpiSample_eq hInn hId hIndepX hX hX' hm hmInt
    filter_upwards [hsub, hcpi, hmMinusEq] with ω hω1 hω2 hω3
    change P[fun ω' ↦ m (cpiSample j ν (X ω') (X' ω')) - mMinus (Z ω') |
        MeasurableSpace.comap Z inferInstance] ω =
      P[fun ω' ↦ m (cpiSample j ν (X ω') (X' ω')) |
        MeasurableSpace.comap Z inferInstance] ω -
      P[fun ω' ↦ mMinus (Z ω') | MeasurableSpace.comap Z inferInstance] ω at hω1
    have hpω : P[fun ω' ↦ mMinus (Z ω') | MeasurableSpace.comap Z inferInstance] ω =
        mMinus (Z ω) := congrFun hpull ω
    change P[fun ω' ↦ m (cpiSample j ν (X ω') (X' ω')) - mMinus (Z ω') |
        MeasurableSpace.comap Z inferInstance] ω = 0
    change P[fun ω' ↦ m (cpiSample j ν (X ω') (X' ω')) |
        MeasurableSpace.comap Z inferInstance] ω =
      P[fun ω' ↦ m (X ω') | MeasurableSpace.comap Z inferInstance] ω at hω2
    change mMinus (Z ω) = P[fun ω' ↦ m (X ω') | MeasurableSpace.comap Z inferInstance] ω at hω3
    linarith [hω1, hω2, hω3, hpω]
  rw [hD_eq]; exact h1.trans (h2.symm.trans hceZ)

private lemma integral_sub_mul_cpiSample_sub_eq_zero {X' : Ω → EuclideanSpace ℝ ι}
    (hInn : HasAdditiveInnovation P X j ν) (hId : IdentDistrib X X' P P)
    (hIndep : IndepFun X X' P) (hX : Measurable X) (hX' : Measurable X')
    (hm : Measurable m) (hmMinus : Measurable mMinus)
    (hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P)
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[fun ω ↦ m (X ω) | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance]) :
    ∫ ω, (m (X ω) - mMinus (dropCoord j (X ω))) *
        (m (cpiSample j ν (X ω) (X' ω)) - mMinus (dropCoord j (X ω))) ∂P = 0 := by
  let D₀ : Ω → ℝ := fun ω ↦ m (X ω) - mMinus (dropCoord j (X ω))
  let D' : Ω → ℝ := fun ω ↦ m (cpiSample j ν (X ω) (X' ω)) - mMinus (dropCoord j (X ω))
  have hD₀L2 : MemLp D₀ 2 P := hmL2.sub ((hmL2.condExp one_le_two).ae_eq hmMinusEq.symm)
  have hD'L2 : MemLp D' 2 P :=
    (identDistrib_cpiSample_sub hInn hId hIndep hX hX' hm hmMinus).symm.memLp_snd hD₀L2
  have hD₀_sm : StronglyMeasurable[MeasurableSpace.comap X inferInstance] D₀ :=
    (hm.sub (hmMinus.comp (measurable_dropCoord j))).stronglyMeasurable.comp_measurable
      (comap_measurable X)
  have hce := condExp_cpiSample_sub_ae_eq_zero hInn hX (measurable_dropCoord j) (fun _ ↦ rfl)
    hId hIndep hIndep.symm hX hX' hm hmMinus (hmL2.integrable one_le_two) hmMinusEq
  calc
    ∫ ω, D₀ ω * D' ω ∂P
        = ∫ ω, P[fun ω' ↦ D₀ ω' * D' ω' | MeasurableSpace.comap X inferInstance] ω ∂P :=
      (integral_condExp hX.comap_le).symm
    _ = ∫ ω, D₀ ω * P[D' | MeasurableSpace.comap X inferInstance] ω ∂P :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hD₀_sm
        (hD₀L2.integrable_mul hD'L2) (hD'L2.integrable one_le_two))
    _ = ∫ _, (0 : ℝ) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hce] with ω hω
      change P[D' | MeasurableSpace.comap X inferInstance] ω = 0 at hω
      rw [hω, mul_zero]
    _ = 0 := integral_zero _ _

/-- Pairwise `L²` orthogonality of centered CPI conditional calibration evaluations for distinct
calibration indices `k₁ ≠ k₂`. -/
theorem integral_cpiSample_sub_mul_cpiSample_sub_eq_zero
    (hInn : HasAdditiveInnovation P X j ν)
    (hX : Measurable X) (hXCal : ∀ k, Measurable (XCal k))
    (hm : Measurable m) (hmMinus : Measurable mMinus)
    (hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P)
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[fun ω ↦ m (X ω) | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance])
    (hId : ∀ k, IdentDistrib X (XCal k) P P) (hiIndep : iIndepFun XCal P)
    (hIndepX : IndepFun X (fun ω k ↦ XCal k ω) P) {k₁ k₂ : Fin nCal} (hk : k₁ ≠ k₂) :
    ∫ ω, (m (cpiSample j ν (X ω) (XCal k₁ ω)) - mMinus (dropCoord j (X ω))) *
        (m (cpiSample j ν (X ω) (XCal k₂ ω)) - mMinus (dropCoord j (X ω))) ∂P = 0 := by
  let D₁ : Ω → ℝ := fun ω ↦ m (cpiSample j ν (X ω) (XCal k₁ ω)) - mMinus (dropCoord j (X ω))
  let D₂ : Ω → ℝ := fun ω ↦ m (cpiSample j ν (X ω) (XCal k₂ ω)) - mMinus (dropCoord j (X ω))
  let pair₁ : Ω → EuclideanSpace ℝ ι × EuclideanSpace ℝ ι := fun ω ↦ (X ω, XCal k₁ ω)
  have hpair₁ : Measurable pair₁ := hX.prodMk (hXCal k₁)
  have hD₀L2 : MemLp (fun ω ↦ m (X ω) - mMinus (dropCoord j (X ω))) 2 P :=
    hmL2.sub ((hmL2.condExp one_le_two).ae_eq hmMinusEq.symm)
  have hD₁L2 : MemLp D₁ 2 P :=
    (identDistrib_cpiSample_sub hInn (hId k₁) (indepFun_eval_of_indepFun_pi hIndepX k₁)
      hX (hXCal k₁) hm hmMinus).symm.memLp_snd hD₀L2
  have hD₂L2 : MemLp D₂ 2 P :=
    (identDistrib_cpiSample_sub hInn (hId k₂) (indepFun_eval_of_indepFun_pi hIndepX k₂)
      hX (hXCal k₂) hm hmMinus).symm.memLp_snd hD₀L2
  have hD₁_sm : StronglyMeasurable[MeasurableSpace.comap pair₁ inferInstance] D₁ :=
    ((hm.comp (measurable_cpiSample j hInn.1)).sub
      (hmMinus.comp ((measurable_dropCoord j).comp measurable_fst))).stronglyMeasurable
      |>.comp_measurable (comap_measurable pair₁)
  have hce := condExp_cpiSample_sub_ae_eq_zero hInn hpair₁
    ((measurable_dropCoord j).comp measurable_fst) (fun _ ↦ rfl) (hId k₂)
    (indepFun_eval_of_indepFun_pi hIndepX k₂)
    (indepFun_prodMk_of_indepFun_pi hX hXCal hIndepX hiIndep hk).symm hX (hXCal k₂) hm hmMinus
    (hmL2.integrable one_le_two) hmMinusEq
  calc
    ∫ ω, D₁ ω * D₂ ω ∂P
        = ∫ ω, P[fun ω' ↦ D₁ ω' * D₂ ω' | MeasurableSpace.comap pair₁ inferInstance] ω ∂P :=
      (integral_condExp hpair₁.comap_le).symm
    _ = ∫ ω, D₁ ω * P[D₂ | MeasurableSpace.comap pair₁ inferInstance] ω ∂P :=
      integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hD₁_sm
        (hD₁L2.integrable_mul hD₂L2) (hD₂L2.integrable one_le_two))
    _ = ∫ _, (0 : ℝ) ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [hce] with ω hω
      change P[D₂ | MeasurableSpace.comap pair₁ inferInstance] ω = 0 at hω
      rw [hω, mul_zero]
    _ = 0 := integral_zero _ _

/-- Exact `L²` Monte Carlo variance identity for averaging `nCal ≥ 1` conditionally sampled
evaluations of `m` around the conditional expectation `mMinus(X^{-j})`. -/
theorem integral_sub_mean_cpiSample_sq_eq (hnCal : 1 ≤ nCal)
    (hInn : HasAdditiveInnovation P X j ν)
    (hX : Measurable X) (hXCal : ∀ k, Measurable (XCal k))
    (hm : Measurable m) (hmMinus : Measurable mMinus) (hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P)
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[fun ω ↦ m (X ω) | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance])
    (hId : ∀ k, IdentDistrib X (XCal k) P P) (hiIndep : iIndepFun XCal P)
    (hIndepX : IndepFun X (fun ω k ↦ XCal k ω) P) :
    ∫ ω, (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, m (cpiSample j ν (X ω) (XCal k ω))) -
        mMinus (dropCoord j (X ω))) ^ 2 ∂P =
      (1 / (nCal : ℝ)) * ∫ ω, (m (X ω) - mMinus (dropCoord j (X ω))) ^ 2 ∂P := by
  let D : Fin nCal → Ω → ℝ :=
    fun k ω ↦ m (cpiSample j ν (X ω) (XCal k ω)) - mMinus (dropCoord j (X ω))
  let D₀ : Ω → ℝ := fun ω ↦ m (X ω) - mMinus (dropCoord j (X ω))
  have hnCal0 : (nCal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD₀L2 : MemLp D₀ 2 P := hmL2.sub ((hmL2.condExp one_le_two).ae_eq hmMinusEq.symm)
  have hDL2 : ∀ k, MemLp (D k) 2 P := fun k ↦
    (identDistrib_cpiSample_sub hInn (hId k) (indepFun_eval_of_indepFun_pi hIndepX k)
      hX (hXCal k) hm hmMinus).symm.memLp_snd hD₀L2
  have hRewrite : (fun ω ↦
      (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, m (cpiSample j ν (X ω) (XCal k ω))) -
        mMinus (dropCoord j (X ω))) ^ 2) =
      fun ω ↦ (1 / (nCal : ℝ)) ^ 2 * ∑ k₁ : Fin nCal, ∑ k₂ : Fin nCal, D k₁ ω * D k₂ ω := by
    ext ω
    have hmean : ((1 / (nCal : ℝ)) * ∑ k : Fin nCal, m (cpiSample j ν (X ω) (XCal k ω))) -
        mMinus (dropCoord j (X ω)) = (1 / (nCal : ℝ)) * ∑ k : Fin nCal, D k ω := by
      simp only [D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hnCal0]
    rw [hmean, mul_pow, sq (∑ k : Fin nCal, D k ω), Finset.sum_mul]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
  rw [hRewrite, integral_const_mul,
    integral_finsetSum (f := fun k₁ ω ↦ ∑ k₂ : Fin nCal, D k₁ ω * D k₂ ω) _ fun k₁ _ ↦
      integrable_finsetSum (f := fun k₂ ω ↦ D k₁ ω * D k₂ ω) _ fun k₂ _ ↦
        (hDL2 k₁).integrable_mul (hDL2 k₂)]
  have hInner : ∀ k₁ : Fin nCal,
      (∫ ω, ∑ k₂ : Fin nCal, D k₁ ω * D k₂ ω ∂P) = ∫ ω, D₀ ω ^ 2 ∂P := fun k₁ ↦ by
    rw [integral_finsetSum (f := fun k₂ ω ↦ D k₁ ω * D k₂ ω) _ fun k₂ _ ↦
        (hDL2 k₁).integrable_mul (hDL2 k₂),
      Finset.sum_eq_single k₁]
    · have hIdSq := (identDistrib_cpiSample_sub hInn (hId k₁)
          (indepFun_eval_of_indepFun_pi hIndepX k₁) hX (hXCal k₁) hm hmMinus).comp
        (measurable_id'.pow_const 2)
      simp only [← sq]; exact hIdSq.integral_eq
    · intro k₂ _ hk₂
      exact integral_cpiSample_sub_mul_cpiSample_sub_eq_zero hInn hX hXCal hm hmMinus
        hmL2 hmMinusEq hId hiIndep hIndepX hk₂.symm
    · intro hmem; exact False.elim (hmem (Finset.mem_univ k₁))
  simp_rw [hInner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [D₀]; field_simp [hnCal0]

/-- Single-sample `L²` identity `E[(m(X) - m(cpiSample))^2] = 2 * E[(m(X) - mMinus(X^{-j}))^2]`
under additive innovation. -/
theorem integral_sub_cpiSample_sq_eq
    (hInn : HasAdditiveInnovation P X j ν)
    (hX : Measurable X) (hXCal : ∀ k, Measurable (XCal k))
    (hm : Measurable m) (hmMinus : Measurable mMinus) (hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P)
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[fun ω ↦ m (X ω) | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance])
    (hId : ∀ k, IdentDistrib X (XCal k) P P)
    (hIndepX : IndepFun X (fun ω k ↦ XCal k ω) P) (k : Fin nCal) :
    ∫ ω, (m (X ω) - m (cpiSample j ν (X ω) (XCal k ω))) ^ 2 ∂P =
      2 * ∫ ω, (m (X ω) - mMinus (dropCoord j (X ω))) ^ 2 ∂P := by
  let D₀ : Ω → ℝ := fun ω ↦ m (X ω) - mMinus (dropCoord j (X ω))
  let Dk : Ω → ℝ := fun ω ↦ m (cpiSample j ν (X ω) (XCal k ω)) - mMinus (dropCoord j (X ω))
  have hIndk := indepFun_eval_of_indepFun_pi hIndepX k
  have hD₀L2 : MemLp D₀ 2 P := hmL2.sub ((hmL2.condExp one_le_two).ae_eq hmMinusEq.symm)
  have hDkId := identDistrib_cpiSample_sub hInn (hId k) hIndk hX (hXCal k) hm hmMinus
  have hDkL2 : MemLp Dk 2 P := hDkId.symm.memLp_snd hD₀L2
  have hDecomp : (fun ω ↦ (m (X ω) - m (cpiSample j ν (X ω) (XCal k ω))) ^ 2) =
      fun ω ↦ (D₀ ω ^ 2 - 2 * (D₀ ω * Dk ω)) + Dk ω ^ 2 := by ext ω; dsimp [D₀, Dk]; ring
  have hD₀Sq : Integrable (fun ω ↦ D₀ ω ^ 2) P := hD₀L2.integrable_sq
  have hDkSq : Integrable (fun ω ↦ Dk ω ^ 2) P := hDkL2.integrable_sq
  have hCrossInt : Integrable (fun ω ↦ 2 * (D₀ ω * Dk ω)) P :=
    (hD₀L2.integrable_mul hDkL2).const_mul 2
  have hDkSqEq : (∫ ω, Dk ω ^ 2 ∂P) = ∫ ω, D₀ ω ^ 2 ∂P :=
    (hDkId.comp (measurable_id'.pow_const 2)).integral_eq
  rw [hDecomp,
    integral_add (f := fun ω ↦ D₀ ω ^ 2 - 2 * (D₀ ω * Dk ω)) (g := fun ω ↦ Dk ω ^ 2)
      (hD₀Sq.sub hCrossInt) hDkSq,
    integral_sub hD₀Sq hCrossInt, integral_const_mul,
    integral_sub_mul_cpiSample_sub_eq_zero hInn (hId k) hIndk hX (hXCal k) hm hmMinus hmL2
      hmMinusEq, hDkSqEq]
  dsimp [D₀]; ring

/-- Cross-covariance identity for distinct calibration indices `k₁ ≠ k₂`:
`E[(m(X) - m(cpiSample_{k₁})) * (m(X) - m(cpiSample_{k₂}))] = E[(m(X) - mMinus(X^{-j}))^2]`. -/
theorem integral_sub_cpiSample_mul_sub_cpiSample_eq
    (hInn : HasAdditiveInnovation P X j ν)
    (hX : Measurable X) (hXCal : ∀ k, Measurable (XCal k))
    (hm : Measurable m) (hmMinus : Measurable mMinus) (hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P)
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[fun ω ↦ m (X ω) | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance])
    (hId : ∀ k, IdentDistrib X (XCal k) P P) (hiIndep : iIndepFun XCal P)
    (hIndepX : IndepFun X (fun ω k ↦ XCal k ω) P) {k₁ k₂ : Fin nCal} (hk : k₁ ≠ k₂) :
    ∫ ω, (m (X ω) - m (cpiSample j ν (X ω) (XCal k₁ ω))) *
        (m (X ω) - m (cpiSample j ν (X ω) (XCal k₂ ω))) ∂P =
      ∫ ω, (m (X ω) - mMinus (dropCoord j (X ω))) ^ 2 ∂P := by
  let D₀ : Ω → ℝ := fun ω ↦ m (X ω) - mMinus (dropCoord j (X ω))
  let D₁ : Ω → ℝ := fun ω ↦ m (cpiSample j ν (X ω) (XCal k₁ ω)) - mMinus (dropCoord j (X ω))
  let D₂ : Ω → ℝ := fun ω ↦ m (cpiSample j ν (X ω) (XCal k₂ ω)) - mMinus (dropCoord j (X ω))
  have hD₀L2 : MemLp D₀ 2 P := hmL2.sub ((hmL2.condExp one_le_two).ae_eq hmMinusEq.symm)
  have hD₁L2 : MemLp D₁ 2 P :=
    (identDistrib_cpiSample_sub hInn (hId k₁) (indepFun_eval_of_indepFun_pi hIndepX k₁)
      hX (hXCal k₁) hm hmMinus).symm.memLp_snd hD₀L2
  have hD₂L2 : MemLp D₂ 2 P :=
    (identDistrib_cpiSample_sub hInn (hId k₂) (indepFun_eval_of_indepFun_pi hIndepX k₂)
      hX (hXCal k₂) hm hmMinus).symm.memLp_snd hD₀L2
  have hDecomp : (fun ω ↦ (m (X ω) - m (cpiSample j ν (X ω) (XCal k₁ ω))) *
      (m (X ω) - m (cpiSample j ν (X ω) (XCal k₂ ω)))) =
      fun ω ↦ ((D₀ ω ^ 2 - D₀ ω * D₂ ω) - D₀ ω * D₁ ω) + D₁ ω * D₂ ω := by
    ext ω; dsimp [D₀, D₁, D₂]; ring
  have h00 : Integrable (fun ω ↦ D₀ ω ^ 2) P := hD₀L2.integrable_sq
  have h01 : Integrable (fun ω ↦ D₀ ω * D₁ ω) P := hD₀L2.integrable_mul hD₁L2
  have h02 : Integrable (fun ω ↦ D₀ ω * D₂ ω) P := hD₀L2.integrable_mul hD₂L2
  have h12 : Integrable (fun ω ↦ D₁ ω * D₂ ω) P := hD₁L2.integrable_mul hD₂L2
  rw [hDecomp,
    integral_add (f := fun ω ↦ (D₀ ω ^ 2 - D₀ ω * D₂ ω) - D₀ ω * D₁ ω)
      (g := fun ω ↦ D₁ ω * D₂ ω) ((h00.sub h02).sub h01) h12,
    integral_sub (f := fun ω ↦ D₀ ω ^ 2 - D₀ ω * D₂ ω)
      (g := fun ω ↦ D₀ ω * D₁ ω) (h00.sub h02) h01,
    integral_sub h00 h02,
    integral_sub_mul_cpiSample_sub_eq_zero hInn (hId k₁)
      (indepFun_eval_of_indepFun_pi hIndepX k₁) hX (hXCal k₁) hm hmMinus hmL2 hmMinusEq,
    integral_sub_mul_cpiSample_sub_eq_zero hInn (hId k₂)
      (indepFun_eval_of_indepFun_pi hIndepX k₂) hX (hXCal k₂) hm hmMinus hmL2 hmMinusEq,
    integral_cpiSample_sub_mul_cpiSample_sub_eq_zero hInn hX hXCal hm hmMinus hmL2 hmMinusEq
      hId hiIndep hIndepX hk]
  dsimp [D₀]; ring

end CalibrationOrthogonality

/-! ### 2. Population fixed-`nCal` bias and bias-correction identities -/

section PopulationBias

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {j : ι}
  {ν mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {m : EuclideanSpace ℝ ι → ℝ}
  {nCal : ℕ} {XCal : Fin nCal → Ω → EuclideanSpace ℝ ι}

private lemma condExp_dropCoord_of_condExp_eq (hX : Measurable X)
    (hmEq : (fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance]) :
    (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[fun ω ↦ m (X ω) | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] := by
  have hm_le : MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ≤
      MeasurableSpace.comap X inferInstance := by
    change MeasurableSpace.comap (dropCoord j ∘ X) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_dropCoord j).comap_le
  exact hmMinusEq.trans
    ((condExp_congr_ae hmEq).trans (condExp_condExp_of_le hm_le hX.comap_le)).symm

/-- Population fixed-`nCal` quadratic-loss bias identity: for `nCal ≥ 1`, under additive
innovation and conditional-expectation predictors `m(X) = E[Y | X]` and `mMinus(X^{-j}) =
E[Y | X^{-j}]` with `Y ∈ L²(P)` (without requiring additive noise), the expected Sobol-CPI squared
loss difference equals `(1 + 1 / nCal) * totalSobolIndex`. -/
theorem integral_sobolCpi_population_sq_eq (hnCal : 1 ≤ nCal)
    (hInn : HasAdditiveInnovation P X j ν)
    (hX : Measurable X) (hY : Measurable Y) (hXCal : ∀ k, Measurable (XCal k))
    (hm : Measurable m) (hmMinus : Measurable mMinus) (hYL2 : MemLp Y 2 P)
    (hmEq : (fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance])
    (hId : ∀ k, IdentDistrib X (XCal k) P P) (hiIndep : iIndepFun XCal P)
    (hIndepXY : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω k ↦ XCal k ω) P) :
    ∫ ω, (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, m (cpiSample j ν (X ω) (XCal k ω)) - Y ω) ^ 2 -
        (m (X ω) - Y ω) ^ 2) ∂P =
      (1 + 1 / (nCal : ℝ)) * totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus := by
  have hmMinusM := condExp_dropCoord_of_condExp_eq hX hmEq hmMinusEq
  have hIndepX : IndepFun X (fun ω k ↦ XCal k ω) P :=
    hIndepXY.comp measurable_fst measurable_id
  have hmL2 : MemLp (fun ω ↦ m (X ω)) 2 P := (hYL2.condExp one_le_two).ae_eq hmEq.symm
  have hgL2 : MemLp (fun ω ↦ mMinus (dropCoord j (X ω))) 2 P :=
    (hYL2.condExp one_le_two).ae_eq hmMinusEq.symm
  let f : Ω → ℝ := fun ω ↦ m (X ω)
  let g : Ω → ℝ := fun ω ↦ mMinus (dropCoord j (X ω))
  let D : Fin nCal → Ω → ℝ :=
    fun k ω ↦ m (cpiSample j ν (X ω) (XCal k ω)) - mMinus (dropCoord j (X ω))
  let MBar : Ω → ℝ :=
    fun ω ↦ (1 / (nCal : ℝ)) * ∑ k : Fin nCal, m (cpiSample j ν (X ω) (XCal k ω))
  have hnCal0 : (nCal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hDL2 : ∀ k, MemLp (D k) 2 P := fun k ↦
    (identDistrib_cpiSample_sub hInn (hId k) (indepFun_eval_of_indepFun_pi hIndepX k)
      hX (hXCal k) hm hmMinus).symm.memLp_snd (hmL2.sub hgL2)
  have hMBar_sub_g_pt : ∀ ω, MBar ω - g ω = (1 / (nCal : ℝ)) * ∑ k : Fin nCal, D k ω := fun ω ↦ by
    simp only [MBar, g, D, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hnCal0]
  have hMBar_sub_g_eq : (fun ω ↦ MBar ω - g ω) =
      fun ω ↦ (1 / (nCal : ℝ)) * ∑ k : Fin nCal, D k ω := funext hMBar_sub_g_pt
  have hMBar_sub_g_L2 : MemLp (fun ω ↦ MBar ω - g ω) 2 P :=
    hMBar_sub_g_eq ▸ (memLp_finsetSum Finset.univ fun k _ ↦ hDL2 k).const_mul _
  have hMBarL2 : MemLp MBar 2 P := by
    have heq : MBar = fun ω ↦ (MBar ω - g ω) + g ω := by ext ω; ring
    exact heq ▸ hMBar_sub_g_L2.add hgL2
  have hDK_Y_orth : ∀ k : Fin nCal, ∫ ω, D k ω * (f ω - Y ω) ∂P = 0 := fun k ↦ by
    let XY : Ω → EuclideanSpace ℝ ι × ℝ := fun ω ↦ (X ω, Y ω)
    have hXY : Measurable XY := hX.prodMk hY
    have hfY_L2 : MemLp (fun ω ↦ f ω - Y ω) 2 P := hmL2.sub hYL2
    have hfY_sm : StronglyMeasurable[MeasurableSpace.comap XY inferInstance]
        (fun ω ↦ f ω - Y ω) :=
      ((hm.comp measurable_fst).sub measurable_snd).stronglyMeasurable.comp_measurable
        (comap_measurable XY)
    have hce := condExp_cpiSample_sub_ae_eq_zero hInn hXY
      ((measurable_dropCoord j).comp measurable_fst) (fun _ ↦ rfl) (hId k)
      (indepFun_eval_of_indepFun_pi hIndepX k) (indepFun_eval_of_indepFun_pi hIndepXY k).symm
      hX (hXCal k) hm hmMinus (hmL2.integrable one_le_two) hmMinusM
    have hcomm : (fun ω ↦ D k ω * (f ω - Y ω)) = fun ω ↦ (f ω - Y ω) * D k ω := by ext ω; ring
    rw [hcomm]
    calc
      ∫ ω, (f ω - Y ω) * D k ω ∂P
          = ∫ ω, P[fun ω' ↦ (f ω' - Y ω') * D k ω' |
              MeasurableSpace.comap XY inferInstance] ω ∂P :=
        (integral_condExp hXY.comap_le).symm
      _ = ∫ ω, (f ω - Y ω) * P[D k | MeasurableSpace.comap XY inferInstance] ω ∂P :=
        integral_congr_ae (condExp_mul_of_stronglyMeasurable_left hfY_sm
          (hfY_L2.integrable_mul (hDL2 k)) ((hDL2 k).integrable one_le_two))
      _ = ∫ _, (0 : ℝ) ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [hce] with ω hω
        change P[D k | MeasurableSpace.comap XY inferInstance] ω = 0 at hω
        rw [hω, mul_zero]
      _ = 0 := integral_zero _ _
  have hMBar_g_Y : ∫ ω, (MBar ω - g ω) * (f ω - Y ω) ∂P = 0 := by
    have hmul : (fun ω ↦ (MBar ω - g ω) * (f ω - Y ω)) =
        fun ω ↦ (1 / (nCal : ℝ)) * ∑ k : Fin nCal, D k ω * (f ω - Y ω) := by
      ext ω; rw [hMBar_sub_g_pt ω, mul_assoc, Finset.sum_mul]
    rw [hmul, integral_const_mul,
      integral_finsetSum (f := fun k ω ↦ D k ω * (f ω - Y ω)) _ fun k _ ↦
        (hDL2 k).integrable_mul (hmL2.sub hYL2)]
    simp [hDK_Y_orth]
  have hMBar_g_fg : ∫ ω, (MBar ω - g ω) * (g ω - f ω) ∂P = 0 := by
    have hmul : (fun ω ↦ (MBar ω - g ω) * (g ω - f ω)) =
        fun ω ↦ -(1 / (nCal : ℝ)) * ∑ k : Fin nCal, (f ω - g ω) * D k ω := by
      ext ω
      rw [hMBar_sub_g_pt ω, mul_assoc, Finset.sum_mul]
      have hsum : ∑ k : Fin nCal, D k ω * (g ω - f ω) =
          -∑ k : Fin nCal, (f ω - g ω) * D k ω := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hsum]; ring
    rw [hmul, integral_const_mul,
      integral_finsetSum (f := fun k ω ↦ (f ω - g ω) * D k ω) _ fun k _ ↦
        (hmL2.sub hgL2).integrable_mul (hDL2 k)]
    have hzk : ∀ k : Fin nCal, ∫ ω, (f ω - g ω) * D k ω ∂P = 0 := fun k ↦
      integral_sub_mul_cpiSample_sub_eq_zero hInn (hId k)
        (indepFun_eval_of_indepFun_pi hIndepX k) hX (hXCal k) hm hmMinus hmL2 hmMinusM
    simp [hzk]
  have hDecomp : (fun ω ↦ (MBar ω - Y ω) ^ 2 - (f ω - Y ω) ^ 2) =
      fun ω ↦ ((MBar ω - g ω) ^ 2 + 2 * ((MBar ω - g ω) * (g ω - f ω)) +
        2 * ((MBar ω - g ω) * (f ω - Y ω))) + ((g ω - Y ω) ^ 2 - (f ω - Y ω) ^ 2) := by
    ext ω; ring
  have hI1 : Integrable (fun ω ↦ (MBar ω - g ω) ^ 2) P := hMBar_sub_g_L2.integrable_sq
  have hI2 : Integrable (fun ω ↦ 2 * ((MBar ω - g ω) * (g ω - f ω))) P :=
    (hMBar_sub_g_L2.integrable_mul (hgL2.sub hmL2)).const_mul 2
  have hI3 : Integrable (fun ω ↦ 2 * ((MBar ω - g ω) * (f ω - Y ω))) P :=
    (hMBar_sub_g_L2.integrable_mul (hmL2.sub hYL2)).const_mul 2
  have hIgY : Integrable (fun ω ↦ (g ω - Y ω) ^ 2) P := (hgL2.sub hYL2).integrable_sq
  have hIfY : Integrable (fun ω ↦ (f ω - Y ω) ^ 2) P := (hmL2.sub hYL2).integrable_sq
  rw [hDecomp,
    integral_add
      (f := fun ω ↦ (MBar ω - g ω) ^ 2 + 2 * ((MBar ω - g ω) * (g ω - f ω)) +
        2 * ((MBar ω - g ω) * (f ω - Y ω)))
      (g := fun ω ↦ (g ω - Y ω) ^ 2 - (f ω - Y ω) ^ 2)
      ((hI1.add hI2).add hI3) (hIgY.sub hIfY),
    integral_add
      (f := fun ω ↦ (MBar ω - g ω) ^ 2 + 2 * ((MBar ω - g ω) * (g ω - f ω)))
      (g := fun ω ↦ 2 * ((MBar ω - g ω) * (f ω - Y ω)))
      (hI1.add hI2) hI3,
    integral_add hI1 hI2,
    integral_const_mul, integral_const_mul, hMBar_g_fg, hMBar_g_Y,
    integral_sub hIgY hIfY]
  have hDiff : (∫ a, (g a - Y a) ^ 2 ∂P) - ∫ a, (f a - Y a) ^ 2 ∂P =
      totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus :=
    (totalSobolIndex_def P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus).symm
  have hMean : (∫ a, (MBar a - g a) ^ 2 ∂P) =
      (1 / (nCal : ℝ)) * totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus := by
    dsimp only [MBar, g]
    rw [integral_sub_mean_cpiSample_sq_eq hnCal hInn hX hXCal hm hmMinus hmL2 hmMinusM
      hId hiIndep hIndepX, ← totalSobolIndex_sq_eq_integral_sq hX hm hmMinus hYL2 hmEq hmMinusEq]
  rw [hMean, hDiff]; ring

/-- Rescaling the population fixed-`nCal` Sobol-CPI squared loss difference by `nCal / (nCal + 1)`
yields an exact unbiased identity for `totalSobolIndex`. -/
theorem integral_sobolCpi_corrected_population_eq (hnCal : 1 ≤ nCal)
    (hInn : HasAdditiveInnovation P X j ν)
    (hX : Measurable X) (hY : Measurable Y) (hXCal : ∀ k, Measurable (XCal k))
    (hm : Measurable m) (hmMinus : Measurable mMinus) (hYL2 : MemLp Y 2 P)
    (hmEq : (fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance])
    (hmMinusEq : (fun ω ↦ mMinus (dropCoord j (X ω))) =ᵐ[P]
      P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance])
    (hId : ∀ k, IdentDistrib X (XCal k) P P) (hiIndep : iIndepFun XCal P)
    (hIndepXY : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω k ↦ XCal k ω) P) :
    ((nCal : ℝ) / ((nCal : ℝ) + 1)) *
        ∫ ω, (((1 / (nCal : ℝ)) * ∑ k : Fin nCal, m (cpiSample j ν (X ω) (XCal k ω)) - Y ω) ^ 2 -
          (m (X ω) - Y ω) ^ 2) ∂P =
      totalSobolIndex P X Y j (fun a b ↦ (a - b) ^ 2) m mMinus := by
  rw [integral_sobolCpi_population_sq_eq hnCal hInn hX hY hXCal hm hmMinus hYL2 hmEq hmMinusEq
    hId hiIndep hIndepXY, ← mul_assoc]
  have hnCal0 : (nCal : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnCal1 : (nCal : ℝ) + 1 ≠ 0 := by positivity
  have hscale : ((nCal : ℝ) / ((nCal : ℝ) + 1)) * (1 + 1 / (nCal : ℝ)) = 1 := by
    field_simp [hnCal0, hnCal1]
  rw [hscale, one_mul]

end PopulationBias

/-! ### 3. Concrete bivariate Gaussian witness at `nCal = 2` -/

section BivariateWitness

/-- Concrete instantiation on `bivariateGaussianMeasure` paired with `nCal = 2` independent
calibration draws for `Y = ⟪X, ![2, 1]⟫ + ε`: the Total Sobol Index at coordinate `0` equals `3`,
the uncorrected population expectation equals `(1 + 1 / 2) * 3 = 9 / 2`, and the bias-corrected
population expectation equals `3`. -/
theorem bivariateGaussian_witness_sobolCpi :
    let calLaw : Measure (Fin 2 → EuclideanSpace ℝ (Fin 2)) :=
      Measure.pi fun _ : Fin 2 ↦ multivariateGaussian 0 bivariateGaussianCov
    let P : Measure ((EuclideanSpace ℝ (Fin 2) × ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 2))) :=
      bivariateGaussianMeasure.prod calLaw
    let β : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let X := fun ω : (EuclideanSpace ℝ (Fin 2) × ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦ ω.1.1
    let Y := fun ω : (EuclideanSpace ℝ (Fin 2) × ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦
      ⟪ω.1.1, β⟫ + ω.1.2
    let XCal : Fin 2 → (EuclideanSpace ℝ (Fin 2) × ℝ) × (Fin 2 → EuclideanSpace ℝ (Fin 2)) →
        EuclideanSpace ℝ (Fin 2) := fun k ω ↦ ω.2 k
    let ν : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      gaussianCoordRegMean 0 0 bivariateGaussianCov
    let m : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ⟪x, β⟫
    let mMinus : EuclideanSpace ℝ {l : Fin 2 // l ≠ 0} → ℝ :=
      fun z ↦ 2 * ν z + z ⟨1, by decide⟩
    HasAdditiveInnovation P X 0 ν ∧
      HasAdditiveNoise P X Y m ∧
      totalSobolIndex P X Y 0 (fun a b ↦ (a - b) ^ 2) m mMinus = 3 ∧
      (∫ ω, (((1 / (2 : ℝ)) * ∑ k : Fin 2, m (cpiSample 0 ν (X ω) (XCal k ω)) - Y ω) ^ 2 -
          (m (X ω) - Y ω) ^ 2) ∂P) = 9 / 2 ∧
      ((2 : ℝ) / ((2 : ℝ) + 1)) *
        (∫ ω, (((1 / (2 : ℝ)) * ∑ k : Fin 2, m (cpiSample 0 ν (X ω) (XCal k ω)) - Y ω) ^ 2 -
            (m (X ω) - Y ω) ^ 2) ∂P) = 3 := by
  intro calLaw P β X Y XCal ν m mMinus
  let _ : IsProbabilityMeasure bivariateGaussianMeasure :=
    hasLaw_fst_bivariateGaussianMeasure.isProbabilityMeasure
  let _ : IsProbabilityMeasure calLaw := inferInstance
  let _ : IsProbabilityMeasure P := inferInstance
  have hFstP : HasLaw Prod.fst bivariateGaussianMeasure P :=
    ⟨measurable_fst.aemeasurable, Measure.fst_prod⟩
  have hSndP : HasLaw Prod.snd calLaw P := ⟨measurable_snd.aemeasurable, Measure.snd_prod⟩
  have hXLaw : HasLaw X (multivariateGaussian 0 bivariateGaussianCov) P :=
    hasLaw_fst_bivariateGaussianMeasure.comp hFstP
  have hEpsLaw : HasLaw (fun ω ↦ ω.1.2) (gaussianReal 0 1) P :=
    hasLaw_snd_bivariateGaussianMeasure.comp hFstP
  have hXCalLaw : ∀ k : Fin 2, HasLaw (XCal k) (multivariateGaussian 0 bivariateGaussianCov) P :=
    fun k ↦ (measurePreserving_eval
      (fun _ : Fin 2 ↦ multivariateGaussian 0 bivariateGaussianCov) k).hasLaw.comp hSndP
  have hX : Measurable X := measurable_fst.comp measurable_fst
  have hEps : Measurable (fun ω : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
      (Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦ ω.1.2) := measurable_snd.comp measurable_fst
  have hm : Measurable m := by fun_prop
  have hν : Measurable ν := measurable_gaussianCoordRegMean 0 0 bivariateGaussianCov
  have hmMinus : Measurable mMinus := (measurable_const.mul hν).add
    (measurable_eval_euclideanSpace (ι := {l : Fin 2 // l ≠ 0}) ⟨1, by decide⟩)
  have hY : Measurable Y := (hm.comp hX).add hEps
  have hXCal : ∀ k, Measurable (XCal k) := fun k ↦ (measurable_pi_apply k).comp measurable_snd
  have hInn : HasAdditiveInnovation P X 0 ν :=
    hasAdditiveInnovation_of_hasLaw_multivariateGaussian 0 hXLaw
      bivariateGaussianCov_posDef.posSemidef
  have hNoise : HasAdditiveNoise P X Y m := by
    rw [hasAdditiveNoise_iff]
    have hsub : (fun ω ↦ Y ω - m (X ω)) = fun ω ↦ ω.1.2 := by ext ω; simp [Y, m, X]
    rw [hsub]
    refine ⟨hm, ?_, hEpsLaw.integral_eq.trans integral_id_gaussianReal⟩
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s t hs ht
    have hpre1 : (fun ω : (EuclideanSpace ℝ (Fin 2) × ℝ) ×
        (Fin 2 → EuclideanSpace ℝ (Fin 2)) ↦ ω.1.2) ⁻¹' s = Prod.fst ⁻¹' (Prod.snd ⁻¹' s) := rfl
    have hpre2 : X ⁻¹' t = Prod.fst ⁻¹' (Prod.fst ⁻¹' t) := rfl
    rw [hpre1, hpre2, ← Set.preimage_inter,
      ← Measure.map_apply measurable_fst ((measurable_snd hs).inter (measurable_fst ht)),
      ← Measure.map_apply measurable_fst (measurable_snd hs),
      ← Measure.map_apply measurable_fst (measurable_fst ht), hFstP.map_eq]
    exact indepFun_iff_measure_inter_preimage_eq_mul.mp
      indepFun_fst_snd_bivariateGaussianMeasure.symm s t hs ht
  have hmXL2 : MemLp (fun ω ↦ m (X ω)) 2 P :=
    ((innerSL ℝ β).comp_memLp' (hXLaw.memLp IsGaussian.memLp_two_id)).ae_eq
      (.of_forall fun ω ↦ real_inner_comm (X ω) β)
  have hEpsL2 : MemLp (fun ω ↦ ω.1.2) 2 P := hEpsLaw.memLp (memLp_id_gaussianReal 2)
  have hYL2 : MemLp Y 2 P := hmXL2.add hEpsL2
  have hmEq : (fun ω ↦ m (X ω)) =ᵐ[P] P[Y | MeasurableSpace.comap X inferInstance] :=
    (hNoise.condExp_eq hX hY (hYL2.integrable one_le_two) (hmXL2.integrable one_le_two)).symm
  let Z := fun ω ↦ dropCoord 0 (X ω)
  let R := fun ω ↦ X ω 0 - ν (Z ω)
  have hZ : Measurable Z := (measurable_dropCoord 0).comp hX
  have hResLaw := hasLaw_gaussianResidual 0 hXLaw bivariateGaussianCov_posDef.posSemidef
  have hRL2 : MemLp R 2 P := hResLaw.memLp (memLp_id_gaussianReal 2)
  have hmSplit : ∀ x : EuclideanSpace ℝ (Fin 2), m x - mMinus (dropCoord 0 x) =
      2 * (x 0 - ν (dropCoord 0 x)) := fun x ↦ by
    simp only [m, β, mMinus, dropCoord_apply, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, starRingEnd_apply, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one]; ring
  have hmMinusL2 : MemLp (fun ω ↦ mMinus (Z ω)) 2 P := by
    have heq : (fun ω ↦ mMinus (Z ω)) = fun ω ↦ m (X ω) - 2 * R ω := by
      ext ω; linarith [hmSplit (X ω)]
    exact heq ▸ hmXL2.sub (hRL2.const_mul 2)
  have hmMinusEq : (fun ω ↦ mMinus (Z ω)) =ᵐ[P]
      P[Y | MeasurableSpace.comap Z inferInstance] := by
    have hZle : MeasurableSpace.comap Z inferInstance ≤ MeasurableSpace.comap X inferInstance := by
      change MeasurableSpace.comap (dropCoord 0 ∘ X) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono (measurable_dropCoord 0).comap_le
    have hTower : P[Y | MeasurableSpace.comap Z inferInstance] =ᵐ[P]
        P[fun ω ↦ m (X ω) | MeasurableSpace.comap Z inferInstance] :=
      (condExp_condExp_of_le hZle hX.comap_le).symm.trans (condExp_congr_ae hmEq.symm)
    have hRmeas : Measurable (fun ω ↦ 2 * R ω) :=
      measurable_const.mul (((measurable_eval_euclideanSpace 0).comp hX).sub (hν.comp hZ))
    have hRind : Indep (MeasurableSpace.comap (fun ω ↦ 2 * R ω) inferInstance)
        (MeasurableSpace.comap Z inferInstance) P :=
      hInn.2.1.comp (measurable_const.mul measurable_id) measurable_id
    have hRce : P[fun ω ↦ 2 * R ω | MeasurableSpace.comap Z inferInstance] =ᵐ[P] 0 := by
      refine (condExp_indep_eq hRmeas.comap_le hZ.comap_le
        (comap_measurable _).stronglyMeasurable hRind).trans ?_
      filter_upwards with _; rw [integral_const_mul, hInn.2.2, mul_zero]; rfl
    have hgce : P[fun ω ↦ mMinus (Z ω) | MeasurableSpace.comap Z inferInstance] =
        fun ω ↦ mMinus (Z ω) :=
      condExp_of_stronglyMeasurable hZ.comap_le
        (hmMinus.stronglyMeasurable.comp_measurable (comap_measurable Z))
        (hmMinusL2.integrable one_le_two)
    have hdecomp : (fun ω ↦ m (X ω)) = (fun ω ↦ mMinus (Z ω)) + fun ω ↦ 2 * R ω := by
      ext ω; simp only [Pi.add_apply]; linarith [hmSplit (X ω)]
    have hadd := hdecomp ▸ condExp_add (hmMinusL2.integrable one_le_two)
      ((hRL2.const_mul 2).integrable one_le_two) (MeasurableSpace.comap Z inferInstance)
    refine (hTower.trans (hadd.trans ?_)).symm
    filter_upwards [hRce] with ω hω
    simp only [Pi.add_apply, hgce]
    change P[fun ω' ↦ 2 * R ω' | MeasurableSpace.comap Z inferInstance] ω = 0 at hω
    linarith
  have hTSI : totalSobolIndex P X Y 0 (fun a b ↦ (a - b) ^ 2) m mMinus = 3 := by
    rw [totalSobolIndex_sq_eq_integral_sq hX hm hmMinus hYL2 hmEq hmMinusEq]
    have hsq : (fun ω ↦ (m (X ω) - mMinus (Z ω)) ^ 2) = fun ω ↦ 4 * R ω ^ 2 := by
      ext ω; rw [hmSplit (X ω)]; ring
    have hvarEq := variance_eq_sub hRL2
    have hvar : Var[R; P] = 3 / 4 := hResLaw.variance_eq.trans
      (by simp [gaussianCoordCondVar_bivariateGaussianCov])
    have hmean : ∫ ω, R ω ∂P = 0 := hInn.2.2
    rw [hvar, hmean] at hvarEq
    simp only [Pi.pow_apply] at hvarEq
    have hRSq : ∫ ω, R ω ^ 2 ∂P = 3 / 4 := by linarith
    change ∫ ω, (m (X ω) - mMinus (Z ω)) ^ 2 ∂P = 3
    rw [hsq, integral_const_mul, hRSq]; norm_num
  have hIdCal : ∀ k, IdentDistrib X (XCal k) P P := fun k ↦ hXLaw.identDistrib (hXCalLaw k)
  have hiIndepCal : iIndepFun XCal P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map fun k ↦ (hXCal k).aemeasurable]
    simp_rw [(hXCalLaw _).map_eq]
    exact hSndP.map_eq
  have hIndepXY : IndepFun (fun ω ↦ (X ω, Y ω)) (fun ω k ↦ XCal k ω) P :=
    indepFun_prod (measurable_fst.prodMk ((hm.comp measurable_fst).add measurable_snd))
      measurable_id
  have hPop := integral_sobolCpi_population_sq_eq (by decide : 1 ≤ 2) hInn hX hY hXCal hm hmMinus
    hYL2 hmEq hmMinusEq hIdCal hiIndepCal hIndepXY
  have hCorr := integral_sobolCpi_corrected_population_eq (by decide : 1 ≤ 2) hInn hX hY hXCal hm
    hmMinus hYL2 hmEq hmMinusEq hIdCal hiIndepCal hIndepXY
  rw [hTSI] at hPop hCorr
  exact ⟨hInn, hNoise, hTSI, by linarith, hCorr⟩

end BivariateWitness

end Papers.arxiv_2501_17520

end
