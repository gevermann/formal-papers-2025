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

public import Papers.arxiv_2501_17520.GaussianCondReg
public import Mathlib.Probability.Independence.Conditional
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.Independence.Conditional

/-!
# Empirical Conditional Sampling, Wasserstein Stability, and Null Equivalence (`arXiv:2501.17520`)

Formalization of the conditional permutation sampling validity, joint-law invariance under the
conditional null hypothesis, quantitative 2-Wasserstein convergence,
and the functional-conditional null-hypothesis equivalence from Angel Reyero-Lobo, Pierre
Neuvial, and Bertrand Thirion,
*Conditional Feature Importance revisited: Double Robustness, Efficiency and Inference*
(`aistat_sobol-CPI.tex`, `arXiv:2501.17520`).

## Main declarations

- **Empirical conditional sampling and Wasserstein convergence**:
  `hasLaw_cpiSample_of_hasAdditiveInnovation`, `condIndepFun_cpiSample_of_indepFun`,
  `condExp_cpiSample_eq`, `identDistrib_cpiSample_prod_of_condIndepFun`,
  `wassersteinEDist_two_cpiSample_le`, `tendsto_wassersteinEDist_two_cpiSample_zero_of_eLpNorm`,
  `tendsto_wassersteinEDist_two_cpiSample_zero`.
- **Functional-conditional null equivalence**:
  `HasFunctionalCondEquivalence`, `exists_measurable_dropCoord_condExp_of_condIndepFun`,
  `condIndepFun_iff_exists_measurable_dropCoord`,
  `hasFunctionalCondEquivalence_of_hasAdditiveNoise`.

## Source correspondence

- `aistat_sobol-CPI.tex`:
  - Section 3.1 (`\label{prop:empCondSamp}`, line 327) & Appendix C.2 (lines 821–843):
    `hasLaw_cpiSample_of_hasAdditiveInnovation`, `condIndepFun_cpiSample_of_indepFun`,
    `wassersteinEDist_two_cpiSample_le`, `tendsto_wassersteinEDist_two_cpiSample_zero`.
  - Section 4 (lines 468–471) & Appendix D.1 (line 855):
    `condExp_cpiSample_eq`, `identDistrib_cpiSample_prod_of_condIndepFun`.
  - Section 3.2 (`\label{ass:func_cond_equival}`, lines 347–351) & Appendix H
    (`\label{lemma:nullHyp}`, lines 1363–1381):
    `HasFunctionalCondEquivalence`, `exists_measurable_dropCoord_condExp_of_condIndepFun`,
    `condIndepFun_iff_exists_measurable_dropCoord`,
    `hasFunctionalCondEquivalence_of_hasAdditiveNoise`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-wide notes.
-/

@[expose] public section

namespace Papers.arxiv_2501_17520

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Empirical conditional sampling and Wasserstein convergence -/

section CondSampling

section CondSamplingGeneral

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]

omit [MeasurableSpace Ω] in
private lemma comap_eq_comap_eval_sup_comap_dropCoord
    {X : Ω → EuclideanSpace ℝ ι} (j : ι) :
    MeasurableSpace.comap X inferInstance =
      MeasurableSpace.comap (fun ω ↦ X ω j) inferInstance ⊔
        MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance := by
  classical
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · have hEq : X = (fun p : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ ↦
        reassembleCoord j p.1 p.2) ∘ fun ω ↦ (dropCoord j (X ω), X ω j) := by
      ext ω i
      simp only [Function.comp_apply, reassembleCoord_dropCoord]
      by_cases hi : i = j <;> simp [hi]
    have hprod : MeasurableSpace.comap (fun ω ↦ (dropCoord j (X ω), X ω j)) inferInstance =
        MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ⊔
          MeasurableSpace.comap (fun ω ↦ X ω j) inferInstance :=
      MeasurableSpace.comap_prodMk (fun ω ↦ dropCoord j (X ω)) (fun ω ↦ X ω j)
    calc
      MeasurableSpace.comap X inferInstance
          = MeasurableSpace.comap
              ((fun p : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ ↦ reassembleCoord j p.1 p.2) ∘
                fun ω ↦ (dropCoord j (X ω), X ω j)) inferInstance := by rw [← hEq]
      _ ≤ MeasurableSpace.comap (fun ω ↦ (dropCoord j (X ω), X ω j)) inferInstance := by
        rw [← MeasurableSpace.comap_comp]
        exact MeasurableSpace.comap_mono (measurable_reassembleCoord j).comap_le
      _ = MeasurableSpace.comap (fun ω ↦ X ω j) inferInstance ⊔
            MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance := by
        rw [hprod, sup_comm]
  · change MeasurableSpace.comap ((fun x : EuclideanSpace ℝ ι ↦ x j) ∘ X) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_eval_euclideanSpace j).comap_le
  · change MeasurableSpace.comap (dropCoord j ∘ X) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_dropCoord j).comap_le

/-- Under additive innovation, conditional permutation with an independent copy `X'` preserves
the marginal law of `X`. -/
theorem hasLaw_cpiSample_of_hasAdditiveInnovation {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : Ω → EuclideanSpace ℝ ι} {j : ι}
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hInn : HasAdditiveInnovation P X j ν) (hId : IdentDistrib X X' P P)
    (hIndep : IndepFun X X' P) (hX : Measurable X) (hX' : Measurable X') :
    IdentDistrib (fun ω ↦ cpiSample j ν (X ω) (X' ω)) X P P := by
  let XMinus : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  let eps : Ω → ℝ := fun ω ↦ X ω j - ν (XMinus ω)
  let eps' : Ω → ℝ := fun ω ↦ X' ω j - ν (dropCoord j (X' ω))
  let F : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ → EuclideanSpace ℝ ι :=
    fun p ↦ reassembleCoord j p.1 (ν p.1 + p.2)
  have hXMinus : Measurable XMinus := (measurable_dropCoord j).comp hX
  have hres_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦ x j - ν (dropCoord j x)) :=
    (measurable_eval_euclideanSpace j).sub (hInn.1.comp (measurable_dropCoord j))
  have heps_meas : Measurable eps := hres_meas.comp hX
  have heps'_meas : Measurable eps' := hres_meas.comp hX'
  have hepsId : IdentDistrib eps eps' P P := hId.comp hres_meas
  have hIndep' : IndepFun XMinus eps' P := hIndep.comp (measurable_dropCoord j) hres_meas
  have hPairMap : P.map (fun ω ↦ (XMinus ω, eps' ω)) = P.map (fun ω ↦ (XMinus ω, eps ω)) := by
    rw [hIndep'.map_prod_eq_prod_map_map hXMinus.aemeasurable heps'_meas.aemeasurable,
      ← hepsId.map_eq,
      ← hInn.2.1.symm.map_prod_eq_prod_map_map hXMinus.aemeasurable heps_meas.aemeasurable]
  have hF : Measurable F :=
    (measurable_reassembleCoord j).comp
      (measurable_fst.prodMk ((hInn.1.comp measurable_fst).add measurable_snd))
  have hCpiEq : (fun ω ↦ cpiSample j ν (X ω) (X' ω)) =
      F ∘ fun ω ↦ (XMinus ω, eps' ω) := by
    ext ω i
    simp only [Function.comp_apply, F, cpiSample_def, XMinus, eps', reassembleCoord_dropCoord]
  have hXEq : X = F ∘ fun ω ↦ (XMinus ω, eps ω) := by
    ext ω i
    simp only [Function.comp_apply, F, XMinus, eps, reassembleCoord_dropCoord]
    rw [add_sub_cancel, updateCoord_self_coord]
  refine ⟨((measurable_cpiSample j hInn.1).comp (hX.prodMk hX')).aemeasurable,
    hX.aemeasurable, ?_⟩
  rw [hCpiEq, ← Measure.map_map hF (hXMinus.prodMk heps'_meas), hPairMap,
    Measure.map_map hF (hXMinus.prodMk heps_meas), ← hXEq]

/-- If `(X, Y)` is independent of `X'`, then the conditional permutation sample
`cpiSample j ν (X ω) (X' ω)` is conditionally independent of `Y` given `dropCoord j (X ω)`. -/
theorem condIndepFun_cpiSample_of_indepFun [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : Ω → EuclideanSpace ℝ ι} {γ : Type*} [MeasurableSpace γ] {Y : Ω → γ}
    {j : ι} {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hν : Measurable ν) (hX : Measurable X) (hX' : Measurable X') (hY : Measurable Y)
    (hIndep : IndepFun (fun ω ↦ (X ω, Y ω)) X' P) :
    (fun ω ↦ cpiSample j ν (X ω) (X' ω)) ⟂ᵢ[fun ω ↦ dropCoord j (X ω),
      (measurable_dropCoord j).comp hX; P] Y := by
  let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  have hZ : Measurable Z := (measurable_dropCoord j).comp hX
  have hmZY : MeasurableSpace.comap Y inferInstance ⊔ MeasurableSpace.comap Z inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ (X ω, Y ω)) inferInstance := by
    refine sup_le ?_ ?_
    · change MeasurableSpace.comap (Prod.snd ∘ fun ω ↦ (X ω, Y ω)) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono measurable_snd.comap_le
    · change MeasurableSpace.comap ((dropCoord j ∘ Prod.fst) ∘ fun ω ↦ (X ω, Y ω))
        inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      exact MeasurableSpace.comap_mono ((measurable_dropCoord j).comp measurable_fst).comap_le
  have hIndZYX' : Indep (MeasurableSpace.comap Y inferInstance ⊔
      MeasurableSpace.comap Z inferInstance) (MeasurableSpace.comap X' inferInstance) P :=
    indep_of_indep_of_le_left hIndep hmZY
  have hCond : CondIndep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap Y inferInstance)
      (MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X' inferInstance)
      hZ.comap_le P := by
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq hY.comap_le hZ.comap_le
      (sup_le hZ.comap_le hX'.comap_le) fun H hH ↦ ?_
    have hInt : Integrable (H.indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const 1).indicator (sup_le hZ.comap_le hX'.comap_le H hH)
    have hSM : StronglyMeasurable[MeasurableSpace.comap Z inferInstance ⊔
        MeasurableSpace.comap X' inferInstance] (H.indicator fun _ ↦ (1 : ℝ)) :=
      stronglyMeasurable_const.indicator hH
    exact hIndZYX'.condExp_eq_of_le_of_stronglyMeasurable_sup le_sup_right
      (sup_le hY.comap_le hZ.comap_le) hX'.comap_le hSM hInt
  have hCpiLe : MeasurableSpace.comap (fun ω ↦ cpiSample j ν (X ω) (X' ω)) inferInstance ≤
      MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X' inferInstance := by
    let G : EuclideanSpace ℝ {l : ι // l ≠ j} × EuclideanSpace ℝ ι → EuclideanSpace ℝ ι :=
      fun p ↦ reassembleCoord j p.1 (ν p.1 + (p.2 j - ν (dropCoord j p.2)))
    have hG : Measurable G :=
      (measurable_reassembleCoord j).comp (measurable_fst.prodMk
        ((hν.comp measurable_fst).add
          (((measurable_eval_euclideanSpace j).comp measurable_snd).sub
            (hν.comp ((measurable_dropCoord j).comp measurable_snd)))))
    have hEq : (fun ω ↦ cpiSample j ν (X ω) (X' ω)) = G ∘ fun ω ↦ (Z ω, X' ω) := by
      ext ω i
      simp only [Function.comp_apply, G, cpiSample_def, Z, reassembleCoord_dropCoord]
    rw [hEq, ← MeasurableSpace.comap_comp]
    have hle : MeasurableSpace.comap (fun ω ↦ (Z ω, X' ω)) inferInstance ≤
        MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap X' inferInstance :=
      le_of_eq (MeasurableSpace.comap_prodMk Z X')
    exact (MeasurableSpace.comap_mono hG.comap_le).trans hle
  exact condIndep_of_condIndep_of_le_left hCond.symm hCpiLe

/-- Tower-law conditional expectation identity for the CPI sampler: under additive innovation,
conditioning `m (cpiSample j ν X X')` on `X^{-j}` equals conditioning `m (X)` on `X^{-j}` a.s. -/
theorem condExp_cpiSample_eq {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : Ω → EuclideanSpace ℝ ι} {j : ι}
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ} {m : EuclideanSpace ℝ ι → ℝ}
    (hInn : HasAdditiveInnovation P X j ν) (hId : IdentDistrib X X' P P)
    (hIndep : IndepFun X X' P) (hX : Measurable X) (hX' : Measurable X')
    (hm : Measurable m) (hmInt : Integrable (fun ω ↦ m (X ω)) P) :
    P[fun ω ↦ m (cpiSample j ν (X ω) (X' ω)) |
        MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] =ᵐ[P]
      P[fun ω ↦ m (X ω) |
        MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] := by
  let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  let res : EuclideanSpace ℝ ι → ℝ := fun x ↦ x j - ν (dropCoord j x)
  let eps : Ω → ℝ := fun ω ↦ res (X ω)
  let eps' : Ω → ℝ := fun ω ↦ res (X' ω)
  let g : EuclideanSpace ℝ {l : ι // l ≠ j} × ℝ → ℝ :=
    fun p ↦ m (reassembleCoord j p.1 (ν p.1 + p.2))
  have hZ : Measurable Z := (measurable_dropCoord j).comp hX
  have hres : Measurable res :=
    (measurable_eval_euclideanSpace j).sub (hInn.1.comp (measurable_dropCoord j))
  have heps : Measurable eps := hres.comp hX
  have heps' : Measurable eps' := hres.comp hX'
  have hg : StronglyMeasurable g :=
    (hm.comp ((measurable_reassembleCoord j).comp
      (measurable_fst.prodMk ((hInn.1.comp measurable_fst).add
        measurable_snd)))).stronglyMeasurable
  have hX_eq : (fun ω ↦ m (X ω)) = fun ω ↦ g (Z ω, eps ω) := by
    ext ω
    simp only [g, Z, eps, res, reassembleCoord_dropCoord, add_sub_cancel, updateCoord_self_coord]
  have hCpi_eq : (fun ω ↦ m (cpiSample j ν (X ω) (X' ω))) = fun ω ↦ g (Z ω, eps' ω) := by
    ext ω
    simp only [g, Z, eps', res, cpiSample_def, reassembleCoord_dropCoord]
  have hCpiInt : Integrable (fun ω ↦ g (Z ω, eps' ω)) P := by
    rw [← hCpi_eq]
    exact ((hasLaw_cpiSample_of_hasAdditiveInnovation hInn hId hIndep hX hX').comp
      hm).integrable_iff.mpr hmInt
  have hXInt' : Integrable (fun ω ↦ g (Z ω, eps ω)) P := by
    rw [← hX_eq]
    exact hmInt
  have hIndep_eps' : Indep (MeasurableSpace.comap eps' inferInstance)
      (MeasurableSpace.comap Z inferInstance) P :=
    (hIndep.comp (measurable_dropCoord j) hres).symm
  have h1 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hZ.comap_le (comap_measurable Z) heps' hIndep_eps' hg hCpiInt
  have h2 := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hZ.comap_le (comap_measurable Z) heps hInn.2.1 hg hXInt'
  have hMap : P.map eps' = P.map eps := (hId.comp hres).map_eq.symm
  rw [hCpi_eq, hX_eq]
  refine h1.trans ?_
  rw [hMap]
  exact h2.symm

/-- Joint-law invariance under the conditional null hypothesis (Appendix D.1, line 855): under
additive innovation `HasAdditiveInnovation P X j ν`, conditional independence `X^j ⟂ Y | X^{-j}`,
and an independent copy `X'` of `X` (`(X, Y) ⟂ X'`), the pair `(cpiSample j ν X X', Y)` has the
same joint distribution as `(X, Y)`. -/
theorem identDistrib_cpiSample_prod_of_condIndepFun [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : Ω → EuclideanSpace ℝ ι} {γ : Type*} [MeasurableSpace γ] {Y : Ω → γ}
    {j : ι} {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hInn : HasAdditiveInnovation P X j ν) (hId : IdentDistrib X X' P P)
    (hIndep : IndepFun (fun ω ↦ (X ω, Y ω)) X' P)
    (hX : Measurable X) (hX' : Measurable X') (hY : Measurable Y)
    (hCI : (fun ω ↦ X ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω),
      (measurable_dropCoord j).comp hX; P] Y) :
    IdentDistrib (fun ω ↦ (cpiSample j ν (X ω) (X' ω), Y ω)) (fun ω ↦ (X ω, Y ω)) P P := by
  let Z : Ω → EuclideanSpace ℝ {l : ι // l ≠ j} := fun ω ↦ dropCoord j (X ω)
  let res : EuclideanSpace ℝ ι → ℝ := fun x ↦ x j - ν (dropCoord j x)
  let eps : Ω → ℝ := fun ω ↦ res (X ω)
  let eps' : Ω → ℝ := fun ω ↦ res (X' ω)
  have hZ : Measurable Z := (measurable_dropCoord j).comp hX
  have hXj : Measurable (fun ω ↦ X ω j) := (measurable_eval_euclideanSpace j).comp hX
  have hres : Measurable res :=
    (measurable_eval_euclideanSpace j).sub (hInn.1.comp (measurable_dropCoord j))
  have heps : Measurable eps := hres.comp hX
  have heps' : Measurable eps' := hres.comp hX'
  have heps_le : MeasurableSpace.comap eps inferInstance ≤
      MeasurableSpace.comap (fun ω ↦ X ω j) inferInstance ⊔
        MeasurableSpace.comap Z inferInstance := by
    rw [← comap_eq_comap_eval_sup_comap_dropCoord j]
    change MeasurableSpace.comap (res ∘ X) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hres.comap_le
  have hCI_join : CondIndep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap (fun ω ↦ X ω j) inferInstance ⊔
        MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap Y inferInstance) hZ.comap_le P := by
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
      (sup_le hXj.comap_le hZ.comap_le) hZ.comap_le hY.comap_le fun H hH ↦ ?_
    rw [sup_assoc, sup_idem]
    exact TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep
      hXj.comap_le hZ.comap_le hY.comap_le hCI hH
  have hCI_eps : CondIndep (MeasurableSpace.comap Z inferInstance)
      (MeasurableSpace.comap eps inferInstance)
      (MeasurableSpace.comap Y inferInstance) hZ.comap_le P :=
    condIndep_of_condIndep_of_le_left hCI_join heps_le
  have hIndZY_eps : IndepFun (fun ω ↦ (Z ω, Y ω)) eps P := by
    have hprod : MeasurableSpace.comap (fun ω ↦ (Z ω, Y ω)) inferInstance =
        MeasurableSpace.comap Z inferInstance ⊔ MeasurableSpace.comap Y inferInstance :=
      MeasurableSpace.comap_prodMk Z Y
    rw [IndepFun_iff_Indep, hprod]
    let p1 : Set (Set Ω) := {A | ∃ s₁, MeasurableSet[MeasurableSpace.comap Z inferInstance] s₁ ∧
      ∃ s₂, MeasurableSet[MeasurableSpace.comap Y inferInstance] s₂ ∧ A = s₁ ∩ s₂}
    let p2 : Set (Set Ω) := {C | MeasurableSet[MeasurableSpace.comap eps inferInstance] C}
    refine indep_of_indep_of_le_left (indep_of_indep_of_le_right
      (IndepSets.indep' (p1 := p1) (p2 := p2) ?_ ?_ ?_
        (fun _ ha _ hb _ ↦
          @MeasurableSet.inter Ω (MeasurableSpace.comap eps inferInstance) _ _ ha hb) ?_)
      fun C hC ↦ MeasurableSpace.measurableSet_generateFrom hC) ?_
    · rintro _ ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      exact (hZ.comap_le s₁ hs₁).inter (hY.comap_le s₂ hs₂)
    · intro C hC
      exact heps.comap_le C hC
    · rintro _ ⟨a₁, ha₁, a₂, ha₂, rfl⟩ _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩ _
      refine ⟨a₁ ∩ b₁, MeasurableSet.inter ha₁ hb₁, a₂ ∩ b₂, MeasurableSet.inter ha₂ hb₂, ?_⟩
      ext ω
      simp only [Set.mem_inter_iff]
      tauto
    · intro A C ⟨s₁, hs₁, s₂, hs₂, hA⟩ hC
      subst hA
      have hs₁' : MeasurableSet s₁ := hZ.comap_le s₁ hs₁
      have hs₂' : MeasurableSet s₂ := hY.comap_le s₂ hs₂
      have hC' : MeasurableSet C := heps.comap_le C hC
      have hprod_ce :=
        (condIndep_iff _ _ _ hZ.comap_le heps.comap_le hY.comap_le P).mp hCI_eps C s₂ hC hs₂
      have heps_ce : P[C.indicator (fun _ ↦ (1 : ℝ)) |
          MeasurableSpace.comap Z inferInstance] =ᵐ[P] fun _ ↦ P.real C := by
        refine (condExp_indep_eq heps.comap_le hZ.comap_le
          (stronglyMeasurable_const.indicator hC) hInn.2.1).trans ?_
        filter_upwards with _
        rw [integral_indicator_const _ hC', smul_eq_mul, mul_one]
      have h1s₁ : StronglyMeasurable[MeasurableSpace.comap Z inferInstance]
          (s₁.indicator fun _ ↦ (1 : ℝ)) := stronglyMeasurable_const.indicator hs₁
      have hint_all : Integrable
          ((s₁ ∩ (C ∩ s₂)).indicator fun _ ↦ (1 : ℝ)) P :=
        (integrable_const 1).indicator (hs₁'.inter (hC'.inter hs₂'))
      have hint_C2 : Integrable ((C ∩ s₂).indicator fun _ ↦ (1 : ℝ)) P :=
        (integrable_const 1).indicator (hC'.inter hs₂')
      have hint_s2 : Integrable (s₂.indicator fun _ ↦ (1 : ℝ)) P :=
        (integrable_const 1).indicator hs₂'
      have hmul_ind : ∀ D E : Set Ω,
          ((D ∩ E).indicator fun _ ↦ (1 : ℝ)) =
            (D.indicator fun _ ↦ (1 : ℝ)) * (E.indicator fun _ ↦ (1 : ℝ)) := fun D E ↦ by
        ext ω
        by_cases hD : ω ∈ D <;> by_cases hE : ω ∈ E <;> simp [hD, hE]
      have hreal : P.real ((s₁ ∩ s₂) ∩ C) = P.real (s₁ ∩ s₂) * P.real C := by
        have hset : (s₁ ∩ s₂) ∩ C = s₁ ∩ (C ∩ s₂) := by
          ext ω; simp only [Set.mem_inter_iff]; tauto
        rw [hset]
        have hLHS : P.real (s₁ ∩ (C ∩ s₂)) =
            ∫ ω, ((s₁ ∩ (C ∩ s₂)).indicator fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_indicator_const _ (hs₁'.inter (hC'.inter hs₂')), smul_eq_mul, mul_one]
        have hRHS1 : P.real (s₁ ∩ s₂) =
            ∫ ω, ((s₁ ∩ s₂).indicator fun _ ↦ (1 : ℝ)) ω ∂P := by
          rw [integral_indicator_const _ (hs₁'.inter hs₂'), smul_eq_mul, mul_one]
        rw [hLHS, hmul_ind s₁ (C ∩ s₂)]
        calc
          ∫ ω, ((s₁.indicator fun _ ↦ (1 : ℝ)) *
              ((C ∩ s₂).indicator fun _ ↦ (1 : ℝ))) ω ∂P
              = ∫ ω, P[(s₁.indicator fun _ ↦ (1 : ℝ)) *
                  ((C ∩ s₂).indicator fun _ ↦ (1 : ℝ)) |
                  MeasurableSpace.comap Z inferInstance] ω ∂P :=
            (integral_condExp hZ.comap_le).symm
          _ = ∫ ω, (s₁.indicator fun _ ↦ (1 : ℝ)) ω *
                P[(C ∩ s₂).indicator fun _ ↦ (1 : ℝ) |
                  MeasurableSpace.comap Z inferInstance] ω ∂P :=
            integral_congr_ae (condExp_mul_of_stronglyMeasurable_left h1s₁
              (hmul_ind s₁ (C ∩ s₂) ▸ hint_all) hint_C2)
          _ = ∫ ω, P.real C * ((s₁.indicator fun _ ↦ (1 : ℝ)) ω *
                P[s₂.indicator fun _ ↦ (1 : ℝ) |
                  MeasurableSpace.comap Z inferInstance] ω) ∂P := by
            refine integral_congr_ae ?_
            filter_upwards [hprod_ce, heps_ce] with ω h1 h2
            change (s₁.indicator fun _ ↦ (1 : ℝ)) ω *
                P[(C ∩ s₂).indicator fun _ ↦ (1 : ℝ) |
                  MeasurableSpace.comap Z inferInstance] ω = _
            rw [h1]
            change (s₁.indicator fun _ ↦ (1 : ℝ)) ω *
                (P[C.indicator fun _ ↦ (1 : ℝ) | MeasurableSpace.comap Z inferInstance] ω *
                  P[s₂.indicator fun _ ↦ (1 : ℝ) | MeasurableSpace.comap Z inferInstance] ω) = _
            rw [h2]
            ring
          _ = P.real C * ∫ ω, (s₁.indicator fun _ ↦ (1 : ℝ)) ω *
                P[s₂.indicator fun _ ↦ (1 : ℝ) |
                  MeasurableSpace.comap Z inferInstance] ω ∂P :=
            integral_const_mul _ _
          _ = P.real C * ∫ ω, P[(s₁.indicator fun _ ↦ (1 : ℝ)) *
                (s₂.indicator fun _ ↦ (1 : ℝ)) |
                  MeasurableSpace.comap Z inferInstance] ω ∂P := by
            congr 1
            exact integral_congr_ae (condExp_mul_of_stronglyMeasurable_left h1s₁
              (hmul_ind s₁ s₂ ▸ (integrable_const 1).indicator (hs₁'.inter hs₂')) hint_s2).symm
          _ = P.real C * P.real (s₁ ∩ s₂) := by
            rw [integral_condExp hZ.comap_le, ← hmul_ind s₁ s₂, ← hRHS1]
          _ = P.real (s₁ ∩ s₂) * P.real C := mul_comm _ _
      have hfin1 : P ((s₁ ∩ s₂) ∩ C) ≠ ⊤ := measure_ne_top P _
      have hfin2 : P (s₁ ∩ s₂) * P C ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top P _)
        (measure_ne_top P _)
      refine ae_of_all _ fun _ ↦ ?_
      simp only [Kernel.const_apply]
      rw [← ENNReal.toReal_eq_toReal_iff' hfin1 hfin2, ENNReal.toReal_mul]
      exact hreal
    · refine sup_le ?_ ?_
      · intro s₁ hs₁
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨s₁, hs₁, Set.univ, MeasurableSet.univ, (Set.inter_univ s₁).symm⟩
      · intro s₂ hs₂
        exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, MeasurableSet.univ, s₂, hs₂, (Set.univ_inter s₂).symm⟩
  have hIndZY_eps' : IndepFun (fun ω ↦ (Z ω, Y ω)) eps' P :=
    hIndep.comp ((measurable_dropCoord j).comp measurable_fst |>.prodMk measurable_snd) hres
  have hepsId : IdentDistrib eps eps' P P := hId.comp hres
  have hMapEq : P.map (fun ω ↦ ((Z ω, Y ω), eps' ω)) =
      P.map (fun ω ↦ ((Z ω, Y ω), eps ω)) := by
    rw [hIndZY_eps'.map_prod_eq_prod_map_map (hZ.prodMk hY).aemeasurable heps'.aemeasurable,
      ← hepsId.map_eq,
      ← hIndZY_eps.map_prod_eq_prod_map_map (hZ.prodMk hY).aemeasurable heps.aemeasurable]
  let Φ : (EuclideanSpace ℝ {l : ι // l ≠ j} × γ) × ℝ → EuclideanSpace ℝ ι × γ :=
    fun q ↦ (reassembleCoord j q.1.1 (ν q.1.1 + q.2), q.1.2)
  have hΦ : Measurable Φ :=
    ((measurable_reassembleCoord j).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((hInn.1.comp (measurable_fst.comp measurable_fst)).add measurable_snd))).prodMk
      (measurable_snd.comp measurable_fst)
  have hCpi_eq : (fun ω ↦ (cpiSample j ν (X ω) (X' ω), Y ω)) =
      Φ ∘ fun ω ↦ ((Z ω, Y ω), eps' ω) := by
    ext ω
    · simp only [Function.comp_apply, Φ, cpiSample_def, Z, eps', res, reassembleCoord_dropCoord]
    · rfl
  have hXY_eq : (fun ω ↦ (X ω, Y ω)) = Φ ∘ fun ω ↦ ((Z ω, Y ω), eps ω) := by
    ext ω
    · simp only [Function.comp_apply, Φ, Z, eps, res, reassembleCoord_dropCoord,
        add_sub_cancel, updateCoord_self_coord]
    · rfl
  refine ⟨(((measurable_cpiSample j hInn.1).comp (hX.prodMk hX')).prodMk hY).aemeasurable,
    (hX.prodMk hY).aemeasurable, ?_⟩
  rw [hCpi_eq, ← Measure.map_map hΦ ((hZ.prodMk hY).prodMk heps'), hMapEq,
    Measure.map_map hΦ ((hZ.prodMk hY).prodMk heps), ← hXY_eq]

end CondSamplingGeneral

section CondSamplingWasserstein

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω]

/-- Quantitative 2-Wasserstein stability bound for the CPI conditional sampler when `ν` is
replaced by an estimate `νHat`, assuming `X` and `X'` have identical marginal distributions. -/
theorem wassersteinEDist_two_cpiSample_le {P : Measure Ω}
    {X X' : Ω → EuclideanSpace ℝ ι} {j : ι}
    {ν νHat : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hν : Measurable ν) (hνHat : Measurable νHat)
    (hX : Measurable X) (hX' : Measurable X') (hId : IdentDistrib X X' P P) :
    TauCeti.wassersteinEDist 2
        (P.map (fun ω ↦ cpiSample j ν (X ω) (X' ω)))
        (P.map (fun ω ↦ cpiSample j νHat (X ω) (X' ω))) ≤
      2 * eLpNorm (fun ω ↦ ν (dropCoord j (X ω)) - νHat (dropCoord j (X ω))) 2 P := by
  let T₁ : Ω → EuclideanSpace ℝ ι := fun ω ↦ cpiSample j ν (X ω) (X' ω)
  let T₂ : Ω → EuclideanSpace ℝ ι := fun ω ↦ cpiSample j νHat (X ω) (X' ω)
  have hT₁ : Measurable T₁ := (measurable_cpiSample j hν).comp (hX.prodMk hX')
  have hT₂ : Measurable T₂ := (measurable_cpiSample j hνHat).comp (hX.prodMk hX')
  have hCoupling : TauCeti.IsCoupling (TauCeti.graphPlan id P) P P :=
    TauCeti.isCoupling_graphPlan_id P
  have hBound := TauCeti.wassersteinEDist_map_le_eLpNorm (p := 2) hCoupling
    hT₁.aestronglyMeasurable hT₂.aestronglyMeasurable
  have hed_pair : Measurable (fun q : Ω × Ω ↦ edist (T₁ q.1) (T₂ q.2)) :=
    continuous_edist.measurable.comp ((hT₁.comp measurable_fst).prodMk (hT₂.comp measurable_snd))
  have hPlan : eLpNorm (fun q : Ω × Ω ↦ edist (T₁ q.1) (T₂ q.2)) 2 (TauCeti.graphPlan id P) =
      eLpNorm (fun ω ↦ edist (T₁ ω) (T₂ ω)) 2 P := by
    rw [TauCeti.graphPlan_def]
    exact eLpNorm_map_measure hed_pair.aestronglyMeasurable
      (measurable_id.prodMk measurable_id).aemeasurable
  let d : Ω → ℝ := fun ω ↦ ν (dropCoord j (X ω)) - νHat (dropCoord j (X ω))
  let d' : Ω → ℝ := fun ω ↦ ν (dropCoord j (X' ω)) - νHat (dropCoord j (X' ω))
  have hd_meas : Measurable (fun x : EuclideanSpace ℝ ι ↦
      ν (dropCoord j x) - νHat (dropCoord j x)) :=
    (hν.comp (measurable_dropCoord j)).sub (hνHat.comp (measurable_dropCoord j))
  have hd_id : IdentDistrib d d' P P := hId.comp hd_meas
  have hed_meas : Measurable (fun ω ↦ edist (T₁ ω) (T₂ ω)) :=
    continuous_edist.measurable.comp (hT₁.prodMk hT₂)
  have heLp_eq : eLpNorm (fun ω ↦ edist (T₁ ω) (T₂ ω)) 2 P = eLpNorm (d - d') 2 P := by
    refine eLpNorm_congr_eNorm_ae hed_meas.aestronglyMeasurable
      ((hd_meas.comp hX).sub (hd_meas.comp hX')).aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    simp only [eNorm_eq_self, Pi.sub_apply]
    rw [edist_dist, dist_cpiSample_cpiSample, Real.eNorm_eq_ofReal_abs]
  calc
    TauCeti.wassersteinEDist 2 (P.map T₁) (P.map T₂)
        ≤ eLpNorm (fun q : Ω × Ω ↦ edist (T₁ q.1) (T₂ q.2)) 2 (TauCeti.graphPlan id P) := hBound
    _ = eLpNorm (d - d') 2 P := hPlan.trans heLp_eq
    _ ≤ eLpNorm d 2 P + eLpNorm d' 2 P := eLpNorm_sub_le one_le_two
    _ = 2 * eLpNorm d 2 P := by rw [← hd_id.eLpNorm_eq 2, two_mul]

/-- If `νHat n (dropCoord j (X ·)) → ν (dropCoord j (X ·))` in `L²(P)` (`eLpNorm`), then the
2-Wasserstein distance between the true and estimated CPI sampler laws converges to `0`. -/
theorem tendsto_wassersteinEDist_two_cpiSample_zero_of_eLpNorm {P : Measure Ω}
    {X X' : Ω → EuclideanSpace ℝ ι} {j : ι}
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {νHat : ℕ → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hν : Measurable ν) (hνHat : ∀ n, Measurable (νHat n))
    (hX : Measurable X) (hX' : Measurable X') (hId : IdentDistrib X X' P P)
    (hTendsto : Tendsto
      (fun n ↦ eLpNorm (fun ω ↦ ν (dropCoord j (X ω)) - νHat n (dropCoord j (X ω))) 2 P)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
        (P.map (fun ω ↦ cpiSample j ν (X ω) (X' ω)))
        (P.map (fun ω ↦ cpiSample j (νHat n) (X ω) (X' ω))))
      atTop (𝓝 0) := by
  have h2 : Tendsto
      (fun n ↦ 2 * eLpNorm (fun ω ↦ ν (dropCoord j (X ω)) - νHat n (dropCoord j (X ω))) 2 P)
      atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hTendsto (Or.inr ENNReal.ofNat_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2 (fun _ ↦ bot_le) ?_
  intro n
  exact wassersteinEDist_two_cpiSample_le hν (hνHat n) hX hX' hId

/-- Under `HasAdditiveInnovation` and `L²(P)` consistency `E[(νHat_n(X^{-j}) - ν(X^{-j}))^2] → 0`,
the 2-Wasserstein distance between the law of `X` and the estimated CPI conditional sampler law
converges to `0`. -/
theorem tendsto_wassersteinEDist_two_cpiSample_zero {P : Measure Ω} [IsProbabilityMeasure P]
    {X X' : Ω → EuclideanSpace ℝ ι} {j : ι}
    {ν : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    {νHat : ℕ → EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ}
    (hInn : HasAdditiveInnovation P X j ν) (hνHat : ∀ n, Measurable (νHat n))
    (hId : IdentDistrib X X' P P) (hIndep : IndepFun X X' P)
    (hX : Measurable X) (hX' : Measurable X')
    (hMem : ∀ n, MemLp (fun ω ↦ νHat n (dropCoord j (X ω)) - ν (dropCoord j (X ω))) 2 P)
    (hTendsto : Tendsto
      (fun n ↦ ∫ ω, (νHat n (dropCoord j (X ω)) - ν (dropCoord j (X ω))) ^ 2 ∂P)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ TauCeti.wassersteinEDist 2
        (P.map X)
        (P.map (fun ω ↦ cpiSample j (νHat n) (X ω) (X' ω))))
      atTop (𝓝 0) := by
  have heLp : Tendsto
      (fun n ↦ eLpNorm (fun ω ↦ ν (dropCoord j (X ω)) - νHat n (dropCoord j (X ω))) 2 P)
      atTop (𝓝 0) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ ENNReal.ofReal (t ^ (1 / 2 : ℝ))) 0 :=
      (ENNReal.continuous_ofReal.comp (continuous_id.rpow_const (by norm_num))).continuousAt
    have hlim : Tendsto
        (fun n ↦ ENNReal.ofReal
          ((∫ ω, (νHat n (dropCoord j (X ω)) - ν (dropCoord j (X ω))) ^ 2 ∂P) ^ (1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
        ENNReal.ofReal_zero] using hcont.tendsto.comp hTendsto
    refine hlim.congr fun n ↦ ?_
    have hmem' : MemLp (fun ω ↦ ν (dropCoord j (X ω)) - νHat n (dropCoord j (X ω))) 2 P := by
      have hneg : (fun ω ↦ ν (dropCoord j (X ω)) - νHat n (dropCoord j (X ω))) =
          -(fun ω ↦ νHat n (dropCoord j (X ω)) - ν (dropCoord j (X ω))) := by
        ext ω; simp
      rw [hneg]
      exact (hMem n).neg
    rw [hmem'.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.norm_eq_abs, one_div]
    congr 2
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    have habs : |ν (dropCoord j (X ω)) - νHat n (dropCoord j (X ω))| ^ (2 : ℝ) =
        (νHat n (dropCoord j (X ω)) - ν (dropCoord j (X ω))) ^ 2 := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      ring
    exact habs.symm
  have hLaw := (hasLaw_cpiSample_of_hasAdditiveInnovation hInn hId hIndep hX hX').map_eq
  simpa only [hLaw] using tendsto_wassersteinEDist_two_cpiSample_zero_of_eLpNorm
    hInn.1 hνHat hX hX' hId heLp

end CondSamplingWasserstein

end CondSampling

/-! ### 2. Functional-conditional null-hypothesis equivalence -/

section NullHyp

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]

private lemma condExp_sup_eq_of_condIndep [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {mF mG mH : MeasurableSpace Ω} (hmF : mF ≤ mΩ)
    (hmG : mG ≤ mΩ) (hmH : mH ≤ mΩ)
    (hCI : CondIndep mG mF mH hmG P) {Y : Ω → ℝ} (hYm : Measurable[mH] Y)
    (hYInt : Integrable Y P) :
    P[Y | mF ⊔ mG] =ᵐ[P] P[Y | mG] := by
  refine MemLp.induction_stronglyMeasurable hmH ENNReal.one_ne_top
    (fun f : Ω → ℝ ↦ P[f | mF ⊔ mG] =ᵐ[P] P[f | mG]) ?_ ?_ ?_ ?_
    (memLp_one_iff_integrable.mpr hYInt) hYm.stronglyMeasurable.aestronglyMeasurable
  · intro c s hs _
    have hind : (s.indicator fun _ ↦ c) = fun ω ↦ c • s.indicator (fun _ ↦ (1 : ℝ)) ω := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [hω]
    rw [hind]
    refine (condExp_smul c (s.indicator fun _ ↦ (1 : ℝ)) (mF ⊔ mG)).trans ?_
    refine (EventuallyEq.const_smul
      (TauCeti.Probability.condExp_indicator_sup_eq_of_condIndep hmF hmG hmH hCI hs) c).trans ?_
    exact (condExp_smul c (s.indicator fun _ ↦ (1 : ℝ)) mG).symm
  · intro f g _ hf hg _ _ hPf hPg
    have hf1 : Integrable f P := hf.integrable le_rfl
    have hg1 : Integrable g P := hg.integrable le_rfl
    exact (condExp_add hf1 hg1 (mF ⊔ mG)).trans ((hPf.add hPg).trans (condExp_add hf1 hg1 mG).symm)
  · have hclosed :
        IsClosed {g : Lp ℝ 1 P | P[(g : Ω → ℝ) | mF ⊔ mG] =ᵐ[P] P[(g : Ω → ℝ) | mG]} := by
      let T₁ : Lp ℝ 1 P →L[ℝ] Lp ℝ 1 P := condExpL1CLM ℝ (sup_le hmF hmG) P
      let T₂ : Lp ℝ 1 P →L[ℝ] Lp ℝ 1 P := condExpL1CLM ℝ hmG P
      have hset : {g : Lp ℝ 1 P | P[(g : Ω → ℝ) | mF ⊔ mG] =ᵐ[P] P[(g : Ω → ℝ) | mG]} =
          {g : Lp ℝ 1 P | T₁ g = T₂ g} := by
        ext g
        have hgInt : Integrable (g : Ω → ℝ) P := L1.integrable_coeFn g
        have hae1 := condExp_ae_eq_condExpL1CLM (sup_le hmF hmG) hgInt
        have hae2 := condExp_ae_eq_condExpL1CLM hmG hgInt
        have hto1 : hgInt.toL1 (g : Ω → ℝ) = g := Lp.toLp_coeFn g (Lp.memLp g)
        rw [hto1] at hae1 hae2
        change P[(g : Ω → ℝ) | mF ⊔ mG] =ᵐ[P] P[(g : Ω → ℝ) | mG] ↔ T₁ g = T₂ g
        exact ⟨fun hg ↦ Lp.ext (hae1.symm.trans (hg.trans hae2)),
          fun hg ↦ hae1.trans
            ((EventuallyEq.of_eq (congrArg (fun x : Lp ℝ 1 P ↦ (x : Ω → ℝ)) hg)).trans hae2.symm)⟩
      rw [hset]
      exact isClosed_eq T₁.continuous T₂.continuous
    exact hclosed.preimage continuous_induced_dom
  · intro f g hfg _ hPf
    exact (condExp_congr_ae hfg).symm.trans (hPf.trans (condExp_congr_ae hfg))

/-- Functional and conditional equivalence (`\label{ass:func_cond_equival}`, Section 3.2):
`X^j ⟂ Y | X^{-j}` holds if and only if `m(X)` agrees almost surely with a measurable function of
`X^{-j}`. -/
def HasFunctionalCondEquivalence [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X) (Y : Ω → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) (j : ι) : Prop :=
  ((fun ω ↦ X ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω),
      (measurable_dropCoord j).comp hX; P] Y) ↔
    ∃ mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ,
      Measurable mMinus ∧
        (fun ω ↦ m (X ω)) =ᵐ[P] fun ω ↦ mMinus (dropCoord j (X ω))

/-- Definitional equality for `HasFunctionalCondEquivalence`. -/
theorem hasFunctionalCondEquivalence_def [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X) (Y : Ω → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) (j : ι) :
    HasFunctionalCondEquivalence P hX Y m j =
      (((fun ω ↦ X ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω),
          (measurable_dropCoord j).comp hX; P] Y) ↔
        ∃ mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ,
          Measurable mMinus ∧
            (fun ω ↦ m (X ω)) =ᵐ[P] fun ω ↦ mMinus (dropCoord j (X ω))) := rfl

/-- Characterization of `HasFunctionalCondEquivalence`. -/
@[simp, grind =]
theorem hasFunctionalCondEquivalence_iff [StandardBorelSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → EuclideanSpace ℝ ι} (hX : Measurable X) (Y : Ω → ℝ)
    (m : EuclideanSpace ℝ ι → ℝ) (j : ι) :
    HasFunctionalCondEquivalence P hX Y m j ↔
      (((fun ω ↦ X ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω),
          (measurable_dropCoord j).comp hX; P] Y) ↔
        ∃ mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ,
          Measurable mMinus ∧
            (fun ω ↦ m (X ω)) =ᵐ[P] fun ω ↦ mMinus (dropCoord j (X ω))) := Iff.rfl

/-- Under conditional independence `X^j ⟂ Y | X^{-j}`, the conditional expectation `E[Y | X]`
factors almost surely as a measurable function of `X^{-j}` (without assuming additive noise). -/
theorem exists_measurable_dropCoord_condExp_of_condIndepFun [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {j : ι}
    (hX : Measurable X) (hY : Measurable Y) (hYInt : Integrable Y P)
    (hCI : (fun ω ↦ X ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω),
      (measurable_dropCoord j).comp hX; P] Y) :
    ∃ mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ,
      Measurable mMinus ∧
        P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P]
          fun ω ↦ mMinus (dropCoord j (X ω)) := by
  have hXj : Measurable (fun ω ↦ X ω j) := (measurable_eval_euclideanSpace j).comp hX
  have hXMinus : Measurable (fun ω ↦ dropCoord j (X ω)) := (measurable_dropCoord j).comp hX
  have hce : P[Y | MeasurableSpace.comap X inferInstance] =ᵐ[P]
      P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] := by
    rw [comap_eq_comap_eval_sup_comap_dropCoord j]
    exact condExp_sup_eq_of_condIndep hXj.comap_le hXMinus.comap_le hY.comap_le hCI
      (comap_measurable Y) hYInt
  obtain ⟨mMinus, hmMinus_sm, hmMinus_eq⟩ :=
    (stronglyMeasurable_condExp :
      StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance]
        P[Y | MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω))
          inferInstance]).exists_eq_measurable_comp
  refine ⟨mMinus, hmMinus_sm.measurable, hce.trans ?_⟩
  exact EventuallyEq.of_eq hmMinus_eq

/-- Under additive noise `Y = m(X) + ε` (`ε ⟂ X`, `E[ε] = 0`), the conditional null hypothesis
`X^j ⟂ Y | X^{-j}` holds if and only if `m(X)` agrees almost surely with a measurable function of
`X^{-j}`. -/
theorem condIndepFun_iff_exists_measurable_dropCoord [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {m : EuclideanSpace ℝ ι → ℝ} {j : ι}
    (hNoise : HasAdditiveNoise P X Y m)
    (hX : Measurable X) (hY : Measurable Y)
    (hYInt : Integrable Y P) (hmInt : Integrable (fun ω ↦ m (X ω)) P) :
    ((fun ω ↦ X ω j) ⟂ᵢ[fun ω ↦ dropCoord j (X ω),
        (measurable_dropCoord j).comp hX; P] Y) ↔
      ∃ mMinus : EuclideanSpace ℝ {l : ι // l ≠ j} → ℝ,
        Measurable mMinus ∧
          (fun ω ↦ m (X ω)) =ᵐ[P] fun ω ↦ mMinus (dropCoord j (X ω)) := by
  have hXj : Measurable (fun ω ↦ X ω j) := (measurable_eval_euclideanSpace j).comp hX
  have hXMinus : Measurable (fun ω ↦ dropCoord j (X ω)) := (measurable_dropCoord j).comp hX
  constructor
  · intro hCI
    obtain ⟨mMinus, hmMinus, hmMinus_eq⟩ :=
      exists_measurable_dropCoord_condExp_of_condIndepFun hX hY hYInt hCI
    exact ⟨mMinus, hmMinus, (hNoise.condExp_eq hX hY hYInt hmInt).symm.trans hmMinus_eq⟩
  · rintro ⟨mMinus, hmMinus, hm_ae⟩
    let eps : Ω → ℝ := fun ω ↦ Y ω - m (X ω)
    let Y' : Ω → ℝ := fun ω ↦ mMinus (dropCoord j (X ω)) + eps ω
    have heps : Measurable eps := hY.sub (hNoise.1.comp hX)
    have hY'eq : Y =ᵐ[P] Y' := by
      filter_upwards [hm_ae] with ω hω
      dsimp [Y', eps]
      linarith
    refine TauCeti.Probability.condIndep_of_indicator_condExp_eq
      hXj.comap_le hXMinus.comap_le hY.comap_le fun H hH ↦ ?_
    obtain ⟨t, ht, rfl⟩ := hH
    have hInd_ae : (Y ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) =ᵐ[P]
        (Y' ⁻¹' t).indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [hY'eq] with ω hω
      by_cases hmem : Y ω ∈ t
      · have hmem' : Y' ω ∈ t := hω ▸ hmem
        simp [Set.indicator, hmem, hmem']
      · have hmem' : Y' ω ∉ t := hω ▸ hmem
        simp [Set.indicator, hmem, hmem']
    have hJoinLe : MeasurableSpace.comap (fun ω ↦ X ω j) inferInstance ⊔
        MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ≤
        MeasurableSpace.comap X inferInstance := by
      rw [← comap_eq_comap_eval_sup_comap_dropCoord j]
    have hIndepJoin : Indep
        (MeasurableSpace.comap (fun ω ↦ X ω j) inferInstance ⊔
          MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance)
        (MeasurableSpace.comap eps inferInstance) P :=
      indep_of_indep_of_le_left hNoise.2.1.symm hJoinLe
    have hY'meas : Measurable[MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ⊔
        MeasurableSpace.comap eps inferInstance] Y' := by
      have h1 : Measurable[MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ⊔
          MeasurableSpace.comap eps inferInstance] (fun ω ↦ mMinus (dropCoord j (X ω))) :=
        (hmMinus.comp (comap_measurable (fun ω ↦ dropCoord j (X ω)))).mono le_sup_left le_rfl
      have h2 : Measurable[MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ⊔
          MeasurableSpace.comap eps inferInstance] eps :=
        (comap_measurable eps).mono le_sup_right le_rfl
      exact h1.add h2
    have hSM : StronglyMeasurable[MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance ⊔
        MeasurableSpace.comap eps inferInstance]
        ((Y' ⁻¹' t).indicator fun _ ↦ (1 : ℝ)) :=
      stronglyMeasurable_const.indicator (hY'meas ht)
    have hInt : Integrable ((Y' ⁻¹' t).indicator fun _ ↦ (1 : ℝ)) P :=
      (integrable_const 1).indicator ((hmMinus.comp hXMinus |>.add heps) ht)
    have hDrop := hIndepJoin.condExp_eq_of_le_of_stronglyMeasurable_sup
      le_sup_right (hJoinLe.trans hX.comap_le) heps.comap_le hSM hInt
    have hDrop' : P[(Y' ⁻¹' t).indicator fun _ ↦ (1 : ℝ) |
        MeasurableSpace.comap (fun ω ↦ X ω j) inferInstance ⊔
          MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] =ᵐ[P]
        P[(Y' ⁻¹' t).indicator fun _ ↦ (1 : ℝ) |
          MeasurableSpace.comap (fun ω ↦ dropCoord j (X ω)) inferInstance] := by
      simpa only [sup_comm] using hDrop
    exact (condExp_congr_ae hInd_ae).trans
      (hDrop'.trans (condExp_congr_ae hInd_ae.symm))

/-- Additive noise (`HasAdditiveNoise`) implies `HasFunctionalCondEquivalence` (Section 3.2,
line 351). -/
theorem hasFunctionalCondEquivalence_of_hasAdditiveNoise [StandardBorelSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → EuclideanSpace ℝ ι} {Y : Ω → ℝ} {m : EuclideanSpace ℝ ι → ℝ} {j : ι}
    (hNoise : HasAdditiveNoise P X Y m)
    (hX : Measurable X) (hY : Measurable Y)
    (hYInt : Integrable Y P) (hmInt : Integrable (fun ω ↦ m (X ω)) P) :
    HasFunctionalCondEquivalence P hX Y m j := by
  rw [hasFunctionalCondEquivalence_iff]
  exact condIndepFun_iff_exists_measurable_dropCoord hNoise hX hY hYInt hmInt

end NullHyp

end Papers.arxiv_2501_17520

end
